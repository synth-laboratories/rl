import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace FrontierRL.Recover
noncomputable section

inductive Action where
  | hit
  | miss
  | wait
  deriving DecidableEq

open Action
abbrev Law := Action → ℝ
abbrev Word := List Action
abbrev Record := List (Bool × Action)

def step (s : Bool) : Action → Bool
  | hit => true
  | miss => s
  | wait => s

def reward (s : Bool) (a : Action) : ℝ := if step s a then 1 else 0

def scale (H : ℕ) : ℝ := 1 / (4 * (H : ℝ))

-- Each distribution is used at every step, including after the hit.
def table (r b : ℝ) : Law
  | hit => r + b
  | miss => r - b
  | wait => 1 - 2 * r

def expert (H : ℕ) := table (scale H) (scale H ^ 2)
def rival (H : ℕ) := table (scale H) (-(scale H ^ 2))

def mean (p : Law) (f : Action → ℝ) : ℝ :=
  p hit * f hit + p miss * f miss + p wait * f wait

def valid (p : Law) : Prop :=
  (∀ a, 0 < p a) ∧ mean p (fun _ => 1) = 1

def value (p : Law) : ℕ → Bool → ℝ
  | 0, _ => 0
  | t+1, s => mean p (fun a => reward s a + value p t (step s a))

-- Steps remaining after the forced action are indexed by t.
def deviation (p : Law) (t : ℕ) (s : Bool) (a : Action) : ℝ :=
  value p (t+1) s - (reward s a + value p t (step s a))

-- An ordered stream of nH actions determines the n full demonstrations.
def observe (H : ℕ) : ℕ → Bool → Word → Record
  | _, _, [] => []
  | k, s, a :: w =>
    (s,a) :: (if k ≤ 1 then observe H H false w else observe H (k-1) (step s a) w)

def data (H : ℕ) (w : Word) := observe H H false w

def likelihood (p : Law) : Record → ℝ
  | [] => 1
  | (_, a) :: rest => p a * likelihood p rest

-- The exact expectation over k independent actions, in their original order.
def paths (p : Law) : ℕ → (Word → ℝ) → ℝ
  | 0, f => f []
  | k+1, f => mean p (fun a => paths p k (fun w => f (a :: w)))

def strict (H : ℕ) (w : Word) : ℝ :=
  if likelihood (expert H) (data H w) < likelihood (rival H) (data H w) then 1 else 0

-- Output probability of the rival. A tie permits any value in the unit interval.
def mle (H : ℕ) (rule : Record → ℝ) : Prop :=
  ∀ d, (0 ≤ rule d ∧ rule d ≤ 1) ∧
    (likelihood (expert H) d < likelihood (rival H) d → rule d = 1) ∧
    (likelihood (rival H) d < likelihood (expert H) d → rule d = 0)

def hardGame : Prop :=
  ∀ H : ℕ, 1 ≤ H →
    valid (expert H) ∧ valid (rival H) ∧ expert H ≠ rival H ∧
    (∀ s a, 0 ≤ reward s a ∧ reward s a ≤ 1) ∧
    (∀ t : ℕ, t < H → ∀ s a, deviation (expert H) t s a ≤ 1) ∧
    1/128 < value (expert H) H false - value (rival H) H false

def strictMistake : Prop :=
  ∀ H n : ℕ, 1 ≤ H → 1 ≤ n → n ≤ H^2 →
    1/512 ≤ paths (expert H) (n*H) (strict H)

def failure : Prop :=
  ∀ H n : ℕ, 1 ≤ H → 1 ≤ n → n ≤ H^2 →
    ∀ rule : Record → ℝ, mle H rule →
      1/1024 < paths (expert H) (n*H) (fun w =>
        if 1/128 < value (expert H) H false - value (rival H) H false
        then rule (data H w) else 0)

end
end FrontierRL.Recover
namespace FrontierRL.Recover
noncomputable section
open Action

private lemma scale_bounds {H : ℕ} (hH : 1 ≤ H) :
    0 < scale H ∧ scale H ≤ 1/4 ∧ scale H * H = 1/4 := by
  have ho : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hp : 0 < (H : ℝ) := by linarith
  unfold scale
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · field_simp

private lemma valid_table {r b : ℝ} (hr : 0 < r) (hu : r ≤ 1/4)
    (hb : -r ^ 2 ≤ b) (ht : b ≤ r ^ 2) : valid (table r b) := by
  have hl : r ^ 2 < r := by nlinarith
  constructor
  · intro a
    cases a <;> simp only [table] <;> linarith
  · simp only [mean, table]
    ring

private lemma valid_both {H : ℕ} (hH : 1 ≤ H) :
    valid (expert H) ∧ valid (rival H) := by
  obtain ⟨hr, hu, _⟩ := scale_bounds hH
  exact ⟨valid_table hr hu (by nlinarith) le_rfl, valid_table hr hu le_rfl (by nlinarith)⟩

private lemma sum_one {p : Law} (hp : valid p) :
    p hit + p miss + p wait = 1 := by
  simpa only [mean, mul_one] using hp.2

private lemma reached {p : Law} (hp : valid p) (t : ℕ) :
    value p t true = (t : ℝ) := by
  induction t with
  | zero => simp [value]
  | succ t ih =>
    simp only [value, mean, reward, step, if_true, ih, Nat.cast_succ]
    nlinarith [congrArg (fun z : ℝ => z * (1 + (t : ℝ))) (sum_one hp)]

private def remaining (p : Law) (t : ℕ) : ℝ := (t : ℝ) - value p t false

private lemma remain_step {p : Law} (hp : valid p) (t : ℕ) :
    remaining p (t+1) = (1 - p hit) * (1 + remaining p t) := by
  have hw : p wait = 1 - p hit - p miss := by linarith [sum_one hp]
  simp only [remaining, value, mean, reward, step, Bool.false_eq_true, if_false, if_true,
    reached hp, hw, Nat.cast_succ]
  ring

private lemma remain_bounds {H : ℕ} {p : Law} (hp : valid p)
    (small : p hit * H ≤ 1/2) {t : ℕ} (ht : t ≤ H) :
    (t : ℝ) / 2 ≤ remaining p t ∧ remaining p t ≤ t := by
  have hpos := hp.1 hit
  have hu : 0 ≤ 1 - p hit := by linarith [sum_one hp, hp.1 miss, hp.1 wait]
  induction t with
  | zero => simp [remaining, value]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have ht' : (t : ℝ)+1 ≤ (H : ℝ) := by exact_mod_cast ht
    have htight : p hit * ((t : ℝ)+1) ≤ 1/2 :=
      le_trans (mul_le_mul_of_nonneg_left ht' hpos.le) small
    have hle : p hit ≤ 1/2 := by nlinarith [show (0:ℝ) ≤ t by positivity]
    rw [remain_step hp, Nat.cast_succ]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left h1 hu, htight, hle]
    · nlinarith only [mul_le_mul_of_nonneg_left h2 hu, hpos,
        mul_nonneg hpos.le (show (0:ℝ) ≤ t by positivity)]

private lemma small_hits {H : ℕ} (hH : 1 ≤ H) :
    expert H hit * H ≤ 1/2 ∧ rival H hit * H ≤ 1/2 := by
  obtain ⟨hr, hu, hx⟩ := scale_bounds hH
  have hs : scale H ^ 2 * H = scale H / 4 := by
    rw [sq, mul_assoc, hx]
    ring
  simp only [expert, rival, table]
  constructor <;> linarith

private lemma gain {H t : ℕ} (hH : 1 ≤ H) (ht : t ≤ H) :
    (2 * scale H ^ 2) * t * ((t : ℝ)+1) / 8 ≤
      remaining (rival H) t - remaining (expert H) t := by
  obtain ⟨hp,hq⟩ := valid_both hH
  obtain ⟨he,hs⟩ := small_hits hH
  have diff : expert H hit - rival H hit = 2 * scale H ^ 2 := by
    simp only [expert, rival, table]
    ring
  have plus := hp.1 hit
  have hu : 0 ≤ 1 - expert H hit := by
    linarith [sum_one hp, hp.1 miss, hp.1 wait]
  induction t with
  | zero => simp [remaining, value]
  | succ t ih =>
    have hrec := mul_le_mul_of_nonneg_left (ih (by omega)) hu
    have hmiss := (remain_bounds hq hs (t:=t) (by omega)).1
    have ht' : (t : ℝ)+1 ≤ (H : ℝ) := by exact_mod_cast ht
    have hbd : expert H hit * ((t : ℝ)+1) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left ht' plus.le) (by linarith)
    have htn : 0 ≤ (t : ℝ) := by positivity
    have hl : ((t:ℝ)+1)*((t:ℝ)+2)/8 ≤
        (1-expert H hit) * ((t:ℝ)*((t:ℝ)+1)/8) + (1+remaining (rival H) t) := by
      nlinarith only [htn, hmiss, mul_le_mul_of_nonneg_left hbd htn]
    rw [remain_step hq, remain_step hp, Nat.cast_succ]
    have cost := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * scale H ^ 2 by positivity)
    have identity := congrArg (fun z : ℝ => z * (1 + remaining (rival H) t)) diff
    dsimp at identity
    linarith only [cost, identity, hrec]

theorem checkedGame : hardGame := by
  intro H hH
  obtain ⟨hp,hq⟩ := valid_both hH
  obtain ⟨hr, _, hx⟩ := scale_bounds hH
  refine ⟨hp, hq, ?_, ?_, ?_, ?_⟩
  · intro same
    have hh := congrFun same hit
    simp only [expert, rival, table] at hh
    nlinarith
  · intro s a
    unfold reward
    split <;> norm_num
  · intro t ht s a
    have sm := (small_hits hH).1
    have bd := remain_bounds hp sm (t:=t) (by omega)
    have next := remain_bounds hp sm (t:=t+1) ht
    have hsum : expert H hit * (1 + remaining (expert H) t) ≤ 1/2 := by
      have ht' : (t : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast ht
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (hp.1 hit).le) sm
    have miss_cost : remaining (expert H) t + 1 - remaining (expert H) (t+1) ≤ 1 := by
      rw [remain_step hp]
      linarith
    unfold remaining at miss_cost next
    rw [Nat.cast_succ] at miss_cost next
    cases s <;> cases a <;>
      simp only [deviation, reward, step, Bool.false_eq_true, if_true, if_false, reached hp,
        Nat.cast_succ] <;> linarith [next.1, show (0:ℝ) ≤ t by positivity]
  · have hd := gain hH le_rfl
    unfold remaining at hd
    have sqr : scale H ^ 2 * (H : ℝ)^2 = (1/4 : ℝ)^2 := by
      rw [← mul_pow, hx]
    linarith only [sqr, hd, show 0 ≤ scale H ^ 2 * H by positivity]

-- Deterministic states do not contribute a policy-dependent likelihood factor.
private def mass (p : Law) : Word → ℝ
  | [] => 1
  | a :: w => p a * mass p w

private lemma likelihood_eq (p : Law) (H k : ℕ) (s : Bool) (w : Word) :
    likelihood p (observe H k s w) = mass p w := by
  induction w generalizing k s with
  | nil => rfl
  | cons a w ih =>
    rw [observe]
    split <;> simp only [likelihood, mass, ih]

private lemma mass_pos {p : Law} (hp : valid p) (w : Word) : 0 < mass p w := by
  induction w with
  | nil => exact zero_lt_one
  | cons a w ih => exact mul_pos (hp.1 a) ih

private lemma paths_const {p : Law} (hp : valid p) (k : ℕ) (r : ℝ) :
    paths p k (fun _ => r) = r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [paths, mean, ih]
    have hf := congrArg (fun z : ℝ => z * r) (sum_one hp)
    dsimp at hf
    linarith only [hf]

private lemma paths_mono {p : Law} (hp : valid p) (k : ℕ) {f g : Word → ℝ}
    (h : ∀ w, f w ≤ g w) : paths p k f ≤ paths p k g := by
  induction k generalizing f g with
  | zero => exact h []
  | succ k ih =>
    simp only [paths, mean]
    exact add_le_add
      (add_le_add
        (mul_le_mul_of_nonneg_left (ih (fun w => h (hit :: w))) (hp.1 hit).le)
        (mul_le_mul_of_nonneg_left (ih (fun w => h (miss :: w))) (hp.1 miss).le))
      (mul_le_mul_of_nonneg_left (ih (fun w => h (wait :: w))) (hp.1 wait).le)

private lemma paths_linear (p : Law) (k : ℕ) (a b : ℝ) (f g : Word → ℝ) :
    paths p k (fun w => a * f w + b * g w) = a * paths p k f + b * paths p k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [paths, mean]
    rw [ih (fun w => f (hit :: w)) (fun w => g (hit :: w)),
        ih (fun w => f (miss :: w)) (fun w => g (miss :: w)),
        ih (fun w => f (wait :: w)) (fun w => g (wait :: w))]
    ring

private def fair (H : ℕ) := table (scale H) 0

private lemma valid_fair {H : ℕ} (hH : 1 ≤ H) : valid (fair H) := by
  obtain ⟨hr, hu, _⟩ := scale_bounds hH
  exact valid_table hr hu (by nlinarith) (by nlinarith)

private def swap : Word → Word
  | [] => []
  | hit :: w => miss :: swap w
  | miss :: w => hit :: swap w
  | wait :: w => wait :: swap w

private lemma mass_swap (H : ℕ) (w : Word) :
    mass (expert H) (swap w) = mass (rival H) w ∧
    mass (rival H) (swap w) = mass (expert H) w := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons a w ih =>
    cases a <;> simp only [swap, mass, ih.1, ih.2]
    all_goals simp [expert, rival, table, sub_eq_add_neg]

private lemma paths_swap (H k : ℕ) (f : Word → ℝ) :
    paths (fair H) k (fun w => f (swap w)) = paths (fair H) k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [paths, mean, swap]
    rw [ih (fun w => f (miss :: w)), ih (fun w => f (hit :: w)),
        ih (fun w => f (wait :: w))]
    simp only [fair, table, add_zero, sub_zero]
    ring

private lemma strict_form (H : ℕ) (w : Word) :
    strict H w = if mass (expert H) w < mass (rival H) w then (1:ℝ) else 0 := by
  simp only [strict, data, likelihood_eq]

private lemma strict_bounds (H : ℕ) (w : Word) : 0 ≤ strict H w ∧ strict H w ≤ 1 := by
  rw [strict_form]
  split <;> norm_num

private lemma when_wait {H : ℕ} (hH : 1 ≤ H) (w : Word) :
    strict H (wait :: w) = strict H w := by
  have hw : rival H wait = expert H wait := rfl
  simp only [strict_form, mass, hw, mul_lt_mul_iff_right₀ ((valid_both hH).1.1 wait)]

-- Following one miss, either the suffix or its reflected version ranks the rival first.
private lemma pair_miss {H : ℕ} (hH : 1 ≤ H) (w : Word) :
    1 ≤ strict H (miss :: w) + strict H (miss :: swap w) := by
  obtain ⟨he,hs⟩ := valid_both hH
  have diff : expert H miss < rival H miss := by
    have hr := (scale_bounds hH).1
    simp only [expert, rival, table]
    nlinarith
  simp only [strict_form, mass, (mass_swap H w).1, (mass_swap H w).2]
  rcases le_total (mass (expert H) w) (mass (rival H) w) with h|h
  · have lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (he.1 miss).le)
      (mul_lt_mul_of_pos_right diff (mass_pos hs w))
    rw [if_pos lt]
    split <;> norm_num
  · have lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (he.1 miss).le)
      (mul_lt_mul_of_pos_right diff (mass_pos he w))
    rw [if_pos lt]
    split <;> norm_num

private lemma half_miss {H : ℕ} (hH : 1 ≤ H) (k : ℕ) :
    1/2 ≤ paths (fair H) k (fun w => strict H (miss :: w)) := by
  let f := fun w : Word => strict H (miss :: w)
  have hf := valid_fair hH
  have h : paths (fair H) k (fun _ => 1) ≤
      paths (fair H) k (fun w => 1 * f w + 1 * f (swap w)) := by
    apply paths_mono hf
    intro w
    simpa only [f, one_mul] using pair_miss hH w
  rw [paths_const hf, paths_linear, paths_swap H k f] at h
  change 1/2 ≤ paths (fair H) k f
  linarith

private lemma one_more {H : ℕ} (hH : 1 ≤ H) (k : ℕ) :
    scale H / 2 + (1-2*scale H) * paths (fair H) k (strict H) ≤
      paths (fair H) (k+1) (strict H) := by
  have hf := valid_fair hH
  have hm := mul_le_mul_of_nonneg_left (half_miss hH k) (scale_bounds hH).1.le
  have hn : paths (fair H) k (fun _ => 0) ≤
      paths (fair H) k (fun w => strict H (hit :: w)) :=
    paths_mono hf k (fun w => (strict_bounds H _).1)
  rw [paths_const hf] at hn
  have hpos := mul_nonneg (scale_bounds hH).1.le hn
  have h1 : fair H hit = scale H := by simp [fair, table]
  have h2 : fair H miss = scale H := by simp [fair, table]
  have h3 : fair H wait = 1-2*scale H := rfl
  simp only [paths, mean, when_wait hH, h1, h2, h3]
  linarith only [hm, hpos]

private lemma fair_bound {H : ℕ} (hH : 1 ≤ H) (k : ℕ) :
    scale H * (min k H : ℕ) / 4 ≤ paths (fair H) k (strict H) := by
  obtain ⟨hr, hu, hx⟩ := scale_bounds hH
  induction k with
  | zero =>
    simpa only [min_eq_left (Nat.zero_le H), Nat.cast_zero, mul_zero, zero_div, paths] using
      (strict_bounds H []).1
  | succ k ih =>
    apply le_trans _ (one_more hH k)
    have ha := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1-2*scale H by linarith)
    have he : scale H * (min k H : ℕ) ≤ 1/4 := by
      rw [← hx]
      apply mul_le_mul_of_nonneg_left _ hr.le
      exact_mod_cast min_le_right k H
    have d : ((min (k+1) H : ℕ) : ℝ) ≤ (min k H : ℕ) + (1:ℝ) := by
      exact_mod_cast (show min (k+1) H ≤ min k H + 1 by omega)
    linarith only [ha, mul_le_mul_of_nonneg_left he hr.le,
      mul_le_mul_of_nonneg_left d hr.le,hr]

private lemma paths_mul (p : Law) (k : ℕ) (a : ℝ) (f : Word → ℝ) :
    paths p k (fun w => a * f w) = a * paths p k f := by
  simpa only [zero_mul, add_zero] using paths_linear p k a 0 f f

private def weight (p q : Law) (w : Word) : ℝ := mass p w / mass q w

private lemma weight_cons (p q : Law) (a : Action) (w : Word) :
    weight p q (a :: w) = (p a / q a) * weight p q w := by
  simp only [weight, mass, div_mul_div_comm]

private lemma paths_change {p q : Law} (hp : valid p) (k : ℕ) (f : Word → ℝ) :
    paths p k (fun w => weight q p w * f w) = paths q k f := by
  induction k generalizing f with
  | zero => simp [paths, weight, mass]
  | succ k ih =>
    have aux (a : Action) : p a * paths p k (fun w => weight q p (a :: w) * f (a :: w)) =
        q a * paths q k (fun w => f (a :: w)) := by
      simp only [weight_cons, mul_assoc]
      rw [paths_mul p k (q a / p a), ih (fun w => f (a :: w))]
      rw [← mul_assoc, mul_div_cancel₀ _ (hp.1 a).ne']
    simp only [paths, mean, aux]

private def moment (p q : Law) : ℝ := mean p (fun a => p a / q a)

private lemma paths_moment (p q : Law) (k : ℕ) :
    paths p k (weight p q) = moment p q ^ k := by
  induction k with
  | zero => simp [paths, weight, mass]
  | succ k ih =>
    simp only [paths, mean, weight_cons]
    rw [paths_mul p k (p hit / q hit) (weight p q),
        paths_mul p k (p miss / q miss) (weight p q),
        paths_mul p k (p wait / q wait) (weight p q), ih, pow_succ]
    unfold moment mean
    ring

private lemma moment_bound {H : ℕ} (hH : 1 ≤ H) :
    moment (fair H) (expert H) ≤ 1 + 4 * scale H ^ 3 := by
  obtain ⟨hr, hu, _⟩ := scale_bounds hH
  have h1 : fair H hit / expert H hit = 1 / (1 + scale H) := by
    simp only [fair, expert, table, add_zero]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have h2 : fair H miss / expert H miss = 1 / (1 - scale H) := by
    rw [div_eq_div_iff ((valid_both hH).1.1 miss).ne' (by linarith)]
    simp only [fair, expert, table]
    ring
  have h3 : fair H wait / expert H wait = 1 :=
    div_self ((valid_both hH).1.1 wait).ne'
  simp only [moment, mean, h1, h2, h3, mul_one]
  simp only [fair, table, add_zero, sub_zero]
  have h4 : 0 < 1 - scale H := by linarith
  field_simp
  have bound : 0 ≤ 1 - 2 * scale H ^ 2 := by nlinarith
  nlinarith only [mul_nonneg bound (show 0 ≤ scale H ^ 3 by positivity)]

private lemma length_bound {H n : ℕ} (hH : 1 ≤ H) (hn : n ≤ H ^ 2) :
    ((n*H : ℕ) : ℝ) * scale H ^ 3 ≤ 1/64 := by
  have hs := (scale_bounds hH).2.2
  have len : ((n*H : ℕ) : ℝ) ≤ (H : ℝ) ^ 3 := by
    exact_mod_cast (show n * H ≤ H ^ 3 by rw [pow_succ]; exact Nat.mul_le_mul_right H hn)
  have hr := (scale_bounds hH).1
  apply le_trans (mul_le_mul_of_nonneg_right len (show 0 ≤ scale H ^ 3 by positivity))
  rw [← mul_pow, mul_comm, hs]
  norm_num

private lemma bounded_weight {H k : ℕ} (hH : 1 ≤ H)
    (hlen : (k : ℝ) * scale H ^ 3 ≤ 1/64) :
    paths (fair H) k (weight (fair H) (expert H)) ≤ 2 := by
  rw [paths_moment]
  have hr := (scale_bounds hH).1
  have hm : 0 ≤ moment (fair H) (expert H) := by
    have hp := (valid_fair hH).1
    have hq := (valid_both hH).1.1
    unfold moment mean
    exact add_nonneg (add_nonneg (mul_nonneg (hp hit).le (div_nonneg (hp hit).le (hq hit).le))
      (mul_nonneg (hp miss).le (div_nonneg (hp miss).le (hq miss).le)))
      (mul_nonneg (hp wait).le (div_nonneg (hp wait).le (hq wait).le))
  suffices moment (fair H) (expert H) ^ k ≤ 1 + 8 * k * scale H ^ 3 by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at hlen ⊢
    have hn : 0 ≤ scale H ^ 3 := by positivity
    have hl : (k : ℝ) * scale H ^ 3 ≤ 1/64 := by linarith
    have ih' := ih hl
    have hb : moment (fair H) (expert H) ^ k ≤ 2 := by linarith
    have hrule := mul_le_mul_of_nonneg_left (moment_bound hH) (pow_nonneg hm k)
    have hrem := mul_le_mul_of_nonneg_right hb hn
    rw [pow_succ]
    linarith only [hrule, hrem, ih']

private lemma compare {H : ℕ} (hH : 1 ≤ H) (w : Word) :
    strict H w ≤ 16 * (weight (expert H) (fair H) w * strict H w) +
      1/64 * weight (fair H) (expert H) w := by
  have hp := mass_pos (valid_both hH).1 w
  have hq := mass_pos (valid_fair hH) w
  unfold weight
  rw [strict_form]
  split
  · field_simp
    nlinarith only [sq_nonneg (32 * mass (expert H) w - mass (fair H) w)]
  · simp only [mul_zero, zero_add]
    positivity

theorem checkedStrict : strictMistake := by
  intro H n hH hn hlen
  have hf := fair_bound hH (n*H)
  have ht : H ≤ n*H := by simpa using Nat.mul_le_mul_right H hn
  rw [min_eq_right ht, (scale_bounds hH).2.2] at hf
  have hm := paths_mono (valid_fair hH) (n*H) (compare hH)
  rw [paths_linear (fair H) (n*H) 16 (1/64)
      (fun w => weight (expert H) (fair H) w * strict H w)
      (weight (fair H) (expert H)), paths_change (valid_fair hH)] at hm
  linarith only [hf, hm, bounded_weight hH (length_bound hH hlen)]

theorem checkedFailure : failure := by
  intro H n hH hn hlen rule hm
  have gap := (checkedGame H hH).2.2.2.2.2
  have lower : (1:ℝ)/1024 < paths (expert H) (n*H) (strict H) :=
    lt_of_lt_of_le (by norm_num) (checkedStrict H n hH hn hlen)
  apply lt_of_lt_of_le lower
  apply paths_mono (valid_both hH).1
  intro w
  rw [if_pos gap]
  unfold strict
  split
  · rename_i h
    exact (hm (data H w)).2.1 h |>.ge
  · exact (hm (data H w)).1.1

end
end FrontierRL.Recover

-- Public target comparisons and axiom reports.
example : FrontierRL.Recover.hardGame := FrontierRL.Recover.checkedGame
#print axioms FrontierRL.Recover.checkedGame
example : FrontierRL.Recover.strictMistake := FrontierRL.Recover.checkedStrict
#print axioms FrontierRL.Recover.checkedStrict
example : FrontierRL.Recover.failure := FrontierRL.Recover.checkedFailure
#print axioms FrontierRL.Recover.checkedFailure

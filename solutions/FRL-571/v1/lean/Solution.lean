import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace FrontierRL.Passive571

open Finset Real
noncomputable section

-- The auxiliary tape is a product law on binary words.
abbrev Word (n : ℕ) := Fin n → Bool

def bitMass (e : Bool) (p : ℝ) (x : Bool) : ℝ := if x = e then p else 1-p

def mass {n : ℕ} (e : Bool) (p : ℝ) (w : Word n) : ℝ :=
  ∏ i, bitMass e p (w i)

def hits {n : ℕ} (e : Bool) (w : Word n) : ℕ :=
  ∑ i, if w i = e then 1 else 0

theorem mass_nonneg {n : ℕ} (e : Bool) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (w : Word n) : 0 ≤ mass e p w := by
  apply prod_nonneg
  intro i _
  unfold bitMass
  split <;> linarith

theorem mass_total (n : ℕ) (e : Bool) (p : ℝ) :
    ∑ w : Word n, mass e p w = 1 := by
  change ∑ w : Fin n → Bool, ∏ i, bitMass e p (w i) = 1
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Bool) => bitMass e p x)]
  have hs : ∑ x : Bool, bitMass e p x = 1 := by
    cases e <;> simp [bitMass]
  simp only [hs, prod_const_one]

theorem complementary {n : ℕ} (e : Bool) (w : Word n) :
    hits e w + hits (!e) w = n := by
  unfold hits
  rw [← sum_add_distrib]
  have h (i : Fin n) : (if w i = e then 1 else 0) + (if w i = !e then 1 else 0) = 1 := by
    cases e <;> cases w i <;> decide
  simp [h]

theorem mirror {n : ℕ} (w : Word n) :
    mass true (3/4) w = mass false (1/4) w := by
  apply prod_congr rfl
  intro i _
  cases w i <;> norm_num [bitMass]

theorem tilt {n : ℕ} (e : Bool) (w : Word n) :
    mass e (1/4) w * 3 ^ hits e w = (3/4 : ℝ)^n := by
  unfold mass hits
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  have h (i : Fin n) : bitMass e (1/4) (w i) * 3 ^ (if w i = e then 1 else 0 : ℕ)
      = 3/4 := by
    unfold bitMass
    split <;> norm_num
  simp only [h, prod_const, card_univ, Fintype.card_fin]

def tailMass (e : Bool) (n b : ℕ) : ℝ :=
  ∑ w : Word n, if b ≤ hits e w then mass e (1/4) w else 0

theorem charge_tilt (e : Bool) (n b : ℕ) :
    tailMass e n b * 3^b ≤ (3/2 : ℝ)^n := by
  unfold tailMass
  rw [sum_mul]
  calc
    _ ≤ ∑ _w : Word n, (3/4 : ℝ)^n := by
      apply sum_le_sum
      intro w _
      split
      · rename_i h
        rw [← tilt e w]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h)
          (mass_nonneg e (by norm_num) (by norm_num) w)
      · simp
        positivity
    _ = _ := by
      simp only [sum_const, card_univ, Word, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
      norm_num

-- Index b = t+1, L = 2t+1, with t allowed to start at zero.
def capacity (t : ℕ) : ℝ := (3/4 : ℝ)^t / 2

theorem rare_hits (e : Bool) (t : ℕ) :
    tailMass e (2*t+1) (t+1) ≤ capacity t := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 3^(t+1) by positivity)
  refine (charge_tilt e _ _).trans (le_of_eq ?_)
  unfold capacity
  rw [pow_succ, pow_mul, pow_succ]
  calc
    _ = ((3/4 : ℝ) * 3)^t * (3/2) := by norm_num
    _ = _ := by rw [mul_pow]; ring

def reach (t : ℕ) : ℝ :=
  ∑ w : Word (2*t+1), if t+1 ≤ hits true w then mass true (3/4) w else 0

theorem good_hits (t : ℕ) : 1/2 ≤ reach t := by
  have h : reach t + tailMass false (2*t+1) (t+1) = 1 := by
    unfold reach tailMass
    rw [← sum_add_distrib]
    refine Eq.trans ?_ (mass_total (2*t+1) true (3/4))
    apply sum_congr rfl
    intro w _
    have hw := complementary true w
    simp only [Bool.not_true] at hw
    rw [mirror]
    split_ifs <;> first | omega | ring
  have h' := rare_hits false t
  unfold capacity at h'
  linarith [pow_le_one₀ (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num) (n := t)]

-- Given a fixed context, arrange the 2d early rewards as two words of length d.
-- The first contains the coordinates used by the selected trajectory atom.
def early {d : ℕ} (u : Bool) (a b : Word d) : ℝ :=
  mass u (2/3) a * mass u (2/3) b

def balanced {d : ℕ} (a b : Word d) : Prop :=
  hits true a + hits true b = d

def flip {d : ℕ} (a : Word d) : Word d := fun i => !(a i)

theorem hits_flip {d : ℕ} (a : Word d) : balanced a (flip a) := by
  have h : hits true (flip a) = hits false a := by
    apply sum_congr rfl
    intro i _
    unfold flip
    cases a i <;> rfl
  unfold balanced
  rw [h]
  exact complementary true a

theorem early_mass {d : ℕ} (u : Bool) (a : Word d) :
    mass u (2/3) a = (1/3 : ℝ)^d * 2 ^ hits u a := by
  unfold mass hits
  rw [← prod_pow_eq_pow_sum]
  have h (i : Fin d) : bitMass u (2/3) (a i) =
      (1/3) * 2 ^ (if a i = u then 1 else 0 : ℕ) := by
    unfold bitMass
    split <;> norm_num
  simp only [h, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem early_mass_floor {d : ℕ} (u : Bool) (a : Word d) :
    1 ≤ 3 ^ d * mass u (2/3) a := by
  rw [early_mass, ← mul_assoc, ← mul_pow]
  norm_num
  exact one_le_pow₀ (by norm_num)

theorem fair_prefix {d : ℕ} (a b : Word d) (h : balanced a b) :
    early true a b = early false a b := by
  have ha := complementary true a
  have hb := complementary true b
  simp only [Bool.not_true] at ha hb
  unfold balanced at h
  have he : hits true a + hits true b = hits false a + hits false b := by omega
  unfold early
  rw [early_mass, early_mass, early_mass, early_mass,
    mul_mul_mul_comm, ← pow_add (2 : ℝ), he, pow_add (2 : ℝ)]
  ring

theorem early_nonneg {d : ℕ} (u : Bool) (a b : Word d) : 0 ≤ early u a b :=
  mul_nonneg (mass_nonneg _ (by norm_num) (by norm_num) _)
    (mass_nonneg _ (by norm_num) (by norm_num) _)

theorem early_total (d : ℕ) (u : Bool) :
    ∑ a : Word d, ∑ b : Word d, early u a b = 1 := by
  simp only [early, ← mul_sum, mass_total, mul_one]

-- Tests allow fractional values, e.g. after integrating the remaining independent coins.
theorem cover_cylinder {d : ℕ} (u : Bool) (target : Word d → ℝ)
    (logger : Word d → Word d → ℝ)
    (hn : ∀ a b, 0 ≤ logger a b)
    (he : ∀ a b, balanced a b → logger a b = target a) :
    (∑ a : Word d, ∑ b : Word d, early u a b * target a) ≤
    3 ^ d * ∑ a : Word d, ∑ b : Word d, early u a b * logger a b := by
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  have ht := hn a (flip a)
  rw [he _ _ (hits_flip a)] at ht
  have hl : 0 ≤ mass u (2/3) a := mass_nonneg _ (by norm_num) (by norm_num) _
  have h₁ : ∑ b : Word d, early u a b * target a = mass u (2/3) a * target a := by
    simp only [← sum_mul, early, ← mul_sum, mass_total, mul_one]
  rw [h₁]
  calc
    _ ≤ (3 ^ d * mass u (2/3) (flip a)) * (mass u (2/3) a * target a) :=
      le_mul_of_one_le_left (mul_nonneg hl ht) (early_mass_floor _ _)
    _ = 3 ^ d * (early u a (flip a) * logger a (flip a)) := by
      rw [he _ _ (hits_flip a)]
      unfold early
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact single_le_sum (f := fun b => early u a b * logger a b)
        (fun b _ => mul_nonneg (early_nonneg _ _ _) (hn a b)) (mem_univ _)

theorem cover_three (u : Bool) (target : Word 3 → ℝ)
    (logger : Word 3 → Word 3 → ℝ)
    (hn : ∀ a b, 0 ≤ logger a b)
    (he : ∀ a b, balanced a b → logger a b = target a) :
    (∑ a : Word 3, ∑ b : Word 3, early u a b * target a) ≤
    27 * ∑ a : Word 3, ∑ b : Word 3, early u a b * logger a b := by
  have h := cover_cylinder u target logger hn he
  norm_num at h
  exact h

-- A test sees the two early words and the observed projection of the counter tape.
-- Its final argument is the rewarded action. Unused tape draws may always be hidden.
abbrev Test (d t : ℕ) := Word d → Word d → Word (2*t+1) → Bool → ℝ

structure Observable {d t : ℕ} (f : Test d t) : Prop where
  unit : ∀ a b w e, f a b w e ∈ Set.Icc (0 : ℝ) 1
  stopped : ∀ a b w, hits true w < t+1 → f a b w true = f a b w false

def score {d : ℕ} (a b : Word d) (m : Bool) (g : Bool → ℝ) : ℝ :=
  (early true a b * g (!m) + early false a b * g m) / 2

theorem cancel_balanced {d : ℕ} (a b : Word d) (g : Bool → ℝ)
    (h : balanced a b) : score a b false g = score a b true g := by
  unfold score
  rw [fair_prefix _ _ h]
  simp only [Bool.not_false, Bool.not_true]
  ring

theorem score_diff {d : ℕ} (a b : Word d) (g : Bool → ℝ)
    (hg : ∀ e, g e ∈ Set.Icc (0 : ℝ) 1) :
    |score a b false g - score a b true g| ≤ (early true a b + early false a b) / 2 := by
  have h (m : Bool) : score a b m g ∈ Set.Icc (0 : ℝ)
      ((early true a b + early false a b) / 2) := by
    unfold score
    exact ⟨div_nonneg (add_nonneg (mul_nonneg (early_nonneg _ _ _) (hg _).1)
      (mul_nonneg (early_nonneg _ _ _) (hg _).1)) (by norm_num),
      div_le_div_of_nonneg_right (add_le_add
        (mul_le_of_le_one_right (early_nonneg _ _ _) (hg _).2)
        (mul_le_of_le_one_right (early_nonneg _ _ _) (hg _).2)) (by norm_num)⟩
  exact abs_le.mpr ⟨by linarith [(h false).1, (h true).2],
    by linarith [(h false).2, (h true).1]⟩

def logRate {d : ℕ} (a b : Word d) : ℝ :=
  if hits true a + hits true b = d then 3/4 else 1/4

def experiment {d t : ℕ} (f : Test d t) (m : Bool) : ℝ :=
  ∑ a : Word d, ∑ b : Word d, ∑ w : Word (2*t+1),
    mass true (logRate a b) w * score a b m (f a b w)

theorem log_word_bound {d t : ℕ} (f : Test d t) (hf : Observable f)
    (a b : Word d) (w : Word (2*t+1)) :
    |mass true (logRate a b) w * score a b false (f a b w) -
     mass true (logRate a b) w * score a b true (f a b w)| ≤
    (if t+1 ≤ hits true w then mass true (1/4) w else 0) *
      ((early true a b + early false a b) / 2) := by
  have h : 0 ≤ (early true a b + early false a b) / 2 :=
    div_nonneg (add_nonneg (early_nonneg _ _ _) (early_nonneg _ _ _)) (by norm_num)
  have hm : 0 ≤ mass true (1/4) w := mass_nonneg _ (by norm_num) (by norm_num) _
  by_cases hr : t+1 ≤ hits true w
  · rw [if_pos hr]
    by_cases hb : balanced a b
    · rw [cancel_balanced _ _ _ hb, sub_self, abs_zero]
      exact mul_nonneg hm h
    · have hp : logRate a b = 1/4 := if_neg hb
      rw [hp, ← mul_sub, abs_mul, abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_left (score_diff _ _ _ (hf.unit a b w)) hm
  · have hne := hf.stopped a b w (lt_of_not_ge hr)
    simp only [if_neg hr, score, Bool.not_false, Bool.not_true, hne, sub_self, abs_zero, zero_mul, le_refl]

theorem passive_gap {d t : ℕ} (f : Test d t) (hf : Observable f) :
    |experiment f false - experiment f true| ≤ capacity t := by
  have h₁ : ∑ a : Word d, ∑ b : Word d,
      (early true a b + early false a b) / 2 = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, early_total]
    norm_num
  unfold experiment
  rw [← sum_sub_distrib]
  apply le_trans _ (rare_hits true t)
  calc
    _ ≤ ∑ a : Word d, ∑ b : Word d, ∑ w : Word (2*t+1),
        (if t+1 ≤ hits true w then mass true (1/4) w else 0) *
        ((early true a b + early false a b) / 2) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro a _
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro b _
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum (fun w _ => log_word_bound _ hf a b w)
    _ = _ := by
      simp only [← sum_mul, ← mul_sum, h₁, mul_one]
      rfl

-- The query action copies an early bit with probability three quarters.
def sale (r v : Bool) : ℝ := bitMass r (3/4) v

def prize {d t : ℕ} (i : Fin d) : Test d t :=
  fun a _ w v => if t+1 ≤ hits true w then sale (a i) v else 0

theorem prize_test {d t : ℕ} (i : Fin d) : Observable (prize (t := t) i) := by
  constructor
  · intro a b w v
    unfold prize sale bitMass
    split_ifs <;> constructor <;> norm_num
  · intro a b w h
    simp only [prize, if_neg (not_le_of_gt h)]

def mix {d : ℕ} (i : Fin d) (v : Bool) (j : Fin d) (x : Bool) : ℝ :=
  if j = i then sale x v else 1

theorem mix_product {d : ℕ} (i : Fin d) (v : Bool) (a : Word d) :
    ∏ j, mix i v j (a j) = sale (a i) v := by
  unfold mix
  simp

theorem match_marginal {d : ℕ} (i : Fin d) (u v : Bool) :
    ∑ a : Word d, mass u (2/3) a * sale (a i) v = if u = v then 7/12 else 5/12 := by
  let g (j : Fin d) (x : Bool) := bitMass u (2/3) x * mix i v j x
  have h (j : Fin d) : ∑ x, g j x = if j = i then (if u = v then 7/12 else 5/12) else 1 := by
    by_cases hj : j = i <;> cases u <;> cases v <;> norm_num [g, mix, hj, sale, bitMass]
  calc
    _ = ∑ a : Word d, ∏ j, g j (a j) := by
      apply sum_congr rfl
      intro a _
      simp only [g, prod_mul_distrib, mix_product, mass]
    _ = _ := by
      rw [← Fintype.prod_sum g]
      simp only [h]
      simp

def payout (t : ℕ) {d : ℕ} (i : Fin d) (m : Bool) : ℝ :=
  ∑ a : Word d, ∑ b : Word d, ∑ w : Word (2*t+1),
    mass true (3/4) w * score a b m (prize (t := t) i a b w)

theorem integrate_tape (t : ℕ) {d : ℕ} (i : Fin d) (m : Bool) (a b : Word d) :
    (∑ w : Word (2*t+1),
      mass true (3/4) w * score a b m (prize (t := t) i a b w)) =
    reach t * score a b m (sale (a i)) := by
  unfold reach
  rw [sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases h : t+1 ≤ hits true w
  · simp only [score, prize, if_pos h]
  · simp only [prize, if_neg h, score, mul_zero, add_zero, zero_div, zero_mul]

theorem payout_exact (t : ℕ) {d : ℕ} (i : Fin d) (m : Bool) :
    payout t i m = reach t * (if m then 5/12 else 7/12) := by
  have h (u v : Bool) :
      (∑ a : Word d, ∑ b : Word d, early u a b * sale (a i) v) =
      if u = v then 7/12 else 5/12 := by
    simp only [← sum_mul, early, ← mul_sum, mass_total, mul_one, match_marginal]
  unfold payout
  simp only [integrate_tape, ← mul_sum]
  congr 1
  unfold score
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  simp only [← sum_mul] at h
  rw [h, h]
  cases m <;> norm_num

theorem target_gap (t : ℕ) {d : ℕ} (i : Fin d) :
    1/12 ≤ payout t i false - payout t i true := by
  rw [payout_exact, payout_exact]
  norm_num
  linarith [good_hits t]

-- S=t+9, H=2t+8, A=Z=2, C=27 and lambda=1/2.
def scale (t : ℕ) : ℝ := ((t : ℝ)+9)*2*(2*t+8)*2*27/(1/2)

theorem scale_bounds {t : ℕ} (ht : 1 ≤ t) :
    1 ≤ scale t ∧ scale t ≤ 21600 * (t : ℝ)^2 := by
  have h : (1:ℝ) ≤ t := by exact_mod_cast ht
  unfold scale
  constructor <;> nlinarith [show (0:ℝ) ≤ (t:ℝ)^2 by positivity]

theorem polynomial_decay (K p : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℕ in Filter.atTop, K * scale t ^ p * capacity t < 1/12 := by
  let k : ℕ := ⌈p⌉₊
  have hx := tendsto_pow_const_mul_const_pow_of_lt_one (2*k)
    (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)
  have hh : Filter.Tendsto
      (fun t : ℕ => K * 21600^k / 2 * ((t:ℝ)^(2*k) * (3/4)^t)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hx.const_mul (K * 21600^k / 2)
  filter_upwards [Filter.eventually_ge_atTop 1,
    hh.eventually (gt_mem_nhds (show (0:ℝ) < 1/12 by norm_num))] with t ht he
  have hs := scale_bounds ht
  have hp : scale t ^ p ≤ (21600 * (t : ℝ)^2) ^ k := by
    calc
      _ ≤ scale t ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hs.1 (Nat.le_ceil p)
      _ ≤ _ := by
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by linarith [hs.1]) hs.2 _
  calc
    _ ≤ K * (21600 * (t:ℝ)^2)^k * capacity t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK.le)
        (by unfold capacity; positivity)
    _ = K * 21600^k / 2 * ((t:ℝ)^(2*k) * (3/4)^t) := by
      unfold capacity
      rw [mul_pow, pow_mul]
      ring
    _ < _ := he

theorem no_polynomial (K p : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ f : Test 3 t, Observable f →
    K * scale t ^ p * |experiment f false - experiment f true| <
      payout t (0 : Fin 3) false - payout t (0 : Fin 3) true := by
  filter_upwards [polynomial_decay K p hK] with t ht
  intro f hf
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le ht (target_gap t (0 : Fin 3)))
  apply mul_le_mul_of_nonneg_left (passive_gap _ hf)
  unfold scale
  positivity

theorem episode_lower {n t : ℕ} (x y : ℝ)
    (h₀ : 3/4 ≤ x) (h₁ : y ≤ 1/4) (h : |x-y| ≤ n * capacity t) :
    (4/3 : ℝ)^t ≤ n := by
  have h' : 1/2 ≤ (n:ℝ) * ((3/4)^t/2) :=
    le_trans (le_trans (by linarith : (1:ℝ)/2 ≤ x-y) (le_abs_self _)) h
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (3/4)^t by positivity)
  rw [← mul_pow, show (4/3 : ℝ)*(3/4) = 1 by norm_num, one_pow]
  linarith

-- Reveal the rewarded action only after a successful approach. Revealing the whole
-- auxiliary tape additionally allows a tester to see unused counter decisions.
abbrev Record (d t : ℕ) := Word d × Word d × Word (2*t+1) × Bool

def redact {d t : ℕ} (g : Record d t → ℝ) : Test d t :=
  fun a b w v => g (a, b, w, if t+1 ≤ hits true w then v else false)

def mean {d t : ℕ} (m : Bool) (g : Record d t → ℝ) : ℝ :=
  experiment (redact g) m

theorem redact_observable {d t : ℕ} (g : Record d t → ℝ)
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) : Observable (redact g) := by
  refine ⟨fun a b w e => hg _, ?_⟩
  intro a b w h
  simp [redact, not_le_of_gt h]

theorem mean_const (d t : ℕ) (m : Bool) (c : ℝ) :
    mean m (fun _ : Record d t => c) = c := by
  unfold mean experiment
  have h (a b : Word d) : (∑ w : Word (2*t+1),
      mass true (logRate a b) w * score a b m (redact (fun _ : Record d t => c) a b w))
      = (early true a b * c + early false a b * c) / 2 := by
    simp only [score, redact, ← sum_mul, mass_total, one_mul]
  simp only [h, div_eq_mul_inv, ← sum_mul, sum_add_distrib, early_total]
  ring

theorem mean_le {d t : ℕ} (m : Bool) (f g : Record d t → ℝ)
    (h : ∀ x, f x ≤ g x) : mean m f ≤ mean m g := by
  unfold mean experiment
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro w _
  have hp : logRate a b ∈ Set.Icc (0:ℝ) 1 := by
    unfold logRate
    split <;> constructor <;> norm_num
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _ hp.1 hp.2 _)
  unfold score
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (h _) (early_nonneg _ _ _))
    (mul_le_mul_of_nonneg_left (h _) (early_nonneg _ _ _))) (by norm_num)

theorem mean_sub {d t : ℕ} (m : Bool) (f g : Record d t → ℝ) :
    mean m (fun x => f x - g x) = mean m f - mean m g := by
  unfold mean experiment
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro w _
  unfold score redact
  ring

theorem mean_modulus {d t : ℕ} (m : Bool) (f g : Record d t → ℝ)
    (c : ℝ) (h : ∀ x, |f x - g x| ≤ c) : |mean m f - mean m g| ≤ c := by
  rw [← mean_sub]
  apply abs_le.mpr
  constructor
  · exact le_trans (mean_const d t m (-c)).symm.le
      (mean_le _ _ _ (fun x => (abs_le.mp (h x)).1))
  · exact le_trans (mean_le _ _ _ (fun x => (abs_le.mp (h x)).2)) (mean_const d t m c).le

def draws {d t : ℕ} (m : Bool) : ℕ → (List (Record d t) → ℝ) → ℝ
  | 0, g => g []
  | n+1, g => mean m (fun x => draws m n (fun xs => g (x::xs)))

theorem draws_unit {d t : ℕ} (m : Bool) (n : ℕ) (g : List (Record d t) → ℝ)
    (hg : ∀ xs, g xs ∈ Set.Icc (0:ℝ) 1) : draws m n g ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing g with
  | zero => exact hg []
  | succ n ih =>
    rw [draws]
    have h (x : Record d t) := ih (fun xs => g (x::xs)) (fun _ => hg _)
    exact ⟨(mean_const d t m 0).symm.le.trans (mean_le _ _ _ (fun x => (h x).1)),
      (mean_le _ _ _ (fun x => (h x).2)).trans (mean_const d t m 1).le⟩

theorem product_test {d t : ℕ} (n : ℕ) (g : List (Record d t) → ℝ)
    (hg : ∀ xs, g xs ∈ Set.Icc (0:ℝ) 1) :
    |draws false n g - draws true n g| ≤ n * capacity t := by
  induction n generalizing g with
  | zero => simp [draws]
  | succ n ih =>
    let f (m : Bool) (x : Record d t) := draws m n (fun xs => g (x::xs))
    have h : |mean false (f false) - mean true (f false)| ≤ capacity t :=
      passive_gap _ (redact_observable (f false)
        (fun x => draws_unit false n _ (fun xs => hg (x::xs))))
    have h' : |mean true (f false) - mean true (f true)| ≤ n * capacity t :=
      mean_modulus true _ _ _ (fun x => ih (fun xs => g (x::xs)) (fun _ => hg _))
    rw [draws, draws, Nat.cast_succ]
    refine (abs_sub_le (mean false (f false)) (mean true (f false)) (mean true (f true))).trans ?_
    linarith

theorem testing_cost {n t : ℕ} (g : List (Record 3 t) → ℝ)
    (hg : ∀ xs, g xs ∈ Set.Icc (0:ℝ) 1)
    (h₀ : 3/4 ≤ draws false n g) (h₁ : draws true n g ≤ 1/4) :
    (4/3 : ℝ)^t ≤ n :=
  episode_lower _ _ h₀ h₁ (product_test n _ hg)

theorem midpoint {t : ℕ} (base estimate : ℝ) (m : Bool)
    (h : |estimate - (base + payout t (0 : Fin 3) m)| ≤ 1/36) :
    (base + (payout t (0 : Fin 3) false + payout t (0 : Fin 3) true) / 2 < estimate) ↔
      m = false := by
  have ha := abs_le.mp h
  have hg := target_gap t (0 : Fin 3)
  cases m <;> simp only [Bool.true_eq_false, iff_false, iff_true] <;> linarith

end

-- Target comparisons and dependency checks.
example : ∀ {n : ℕ} (e : Bool) {p : ℝ} (_hp : 0 ≤ p) (_hp' : p ≤ 1) (w : Word n), 0 ≤ mass e p w := FrontierRL.Passive571.mass_nonneg
#print axioms FrontierRL.Passive571.mass_nonneg
example : ∀ (n : ℕ) (e : Bool) (p : ℝ), ∑ w : Word n, mass e p w = 1 := FrontierRL.Passive571.mass_total
#print axioms FrontierRL.Passive571.mass_total
example : ∀ {n : ℕ} (e : Bool) (w : Word n), hits e w + hits (!e) w = n := FrontierRL.Passive571.complementary
#print axioms FrontierRL.Passive571.complementary
example : ∀ {n : ℕ} (w : Word n), mass true (3/4) w = mass false (1/4) w := FrontierRL.Passive571.mirror
#print axioms FrontierRL.Passive571.mirror
example : ∀ {n : ℕ} (e : Bool) (w : Word n), mass e (1/4) w * 3 ^ hits e w = (3/4 : ℝ)^n := FrontierRL.Passive571.tilt
#print axioms FrontierRL.Passive571.tilt
example : ∀ (e : Bool) (n b : ℕ), tailMass e n b * 3^b ≤ (3/2 : ℝ)^n := FrontierRL.Passive571.charge_tilt
#print axioms FrontierRL.Passive571.charge_tilt
example : ∀ (e : Bool) (t : ℕ), tailMass e (2*t+1) (t+1) ≤ capacity t := FrontierRL.Passive571.rare_hits
#print axioms FrontierRL.Passive571.rare_hits
example : ∀ (t : ℕ), 1/2 ≤ reach t := FrontierRL.Passive571.good_hits
#print axioms FrontierRL.Passive571.good_hits
example : ∀ {d : ℕ} (a : Word d), balanced a (flip a) := FrontierRL.Passive571.hits_flip
#print axioms FrontierRL.Passive571.hits_flip
example : ∀ {d : ℕ} (u : Bool) (a : Word d), mass u (2/3) a = (1/3 : ℝ)^d * 2 ^ hits u a := FrontierRL.Passive571.early_mass
#print axioms FrontierRL.Passive571.early_mass
example : ∀ {d : ℕ} (u : Bool) (a : Word d), 1 ≤ 3 ^ d * mass u (2/3) a := FrontierRL.Passive571.early_mass_floor
#print axioms FrontierRL.Passive571.early_mass_floor
example : ∀ {d : ℕ} (a b : Word d) (_h : balanced a b), early true a b = early false a b := FrontierRL.Passive571.fair_prefix
#print axioms FrontierRL.Passive571.fair_prefix
example : ∀ {d : ℕ} (u : Bool) (a b : Word d), 0 ≤ early u a b := FrontierRL.Passive571.early_nonneg
#print axioms FrontierRL.Passive571.early_nonneg
example : ∀ (d : ℕ) (u : Bool), ∑ a : Word d, ∑ b : Word d, early u a b = 1 := FrontierRL.Passive571.early_total
#print axioms FrontierRL.Passive571.early_total
example : ∀ {d : ℕ} (u : Bool) (target : Word d → ℝ) (logger : Word d → Word d → ℝ) (_hn : ∀ a b, 0 ≤ logger a b) (_he : ∀ a b, balanced a b → logger a b = target a), (∑ a : Word d, ∑ b : Word d, early u a b * target a) ≤ 3 ^ d * ∑ a : Word d, ∑ b : Word d, early u a b * logger a b := FrontierRL.Passive571.cover_cylinder
#print axioms FrontierRL.Passive571.cover_cylinder
example : ∀ (u : Bool) (target : Word 3 → ℝ) (logger : Word 3 → Word 3 → ℝ) (_hn : ∀ a b, 0 ≤ logger a b) (_he : ∀ a b, balanced a b → logger a b = target a), (∑ a : Word 3, ∑ b : Word 3, early u a b * target a) ≤ 27 * ∑ a : Word 3, ∑ b : Word 3, early u a b * logger a b := FrontierRL.Passive571.cover_three
#print axioms FrontierRL.Passive571.cover_three
example : ∀ {d : ℕ} (a b : Word d) (g : Bool → ℝ) (_h : balanced a b), score a b false g = score a b true g := FrontierRL.Passive571.cancel_balanced
#print axioms FrontierRL.Passive571.cancel_balanced
example : ∀ {d : ℕ} (a b : Word d) (g : Bool → ℝ) (_hg : ∀ e, g e ∈ Set.Icc (0 : ℝ) 1), |score a b false g - score a b true g| ≤ (early true a b + early false a b) / 2 := FrontierRL.Passive571.score_diff
#print axioms FrontierRL.Passive571.score_diff
example : ∀ {d t : ℕ} (f : Test d t) (_hf : Observable f) (a b : Word d) (w : Word (2*t+1)), |mass true (logRate a b) w * score a b false (f a b w) - mass true (logRate a b) w * score a b true (f a b w)| ≤ (if t+1 ≤ hits true w then mass true (1/4) w else 0) * ((early true a b + early false a b) / 2) := FrontierRL.Passive571.log_word_bound
#print axioms FrontierRL.Passive571.log_word_bound
example : ∀ {d t : ℕ} (f : Test d t) (_hf : Observable f), |experiment f false - experiment f true| ≤ capacity t := FrontierRL.Passive571.passive_gap
#print axioms FrontierRL.Passive571.passive_gap
example : ∀ {d t : ℕ} (i : Fin d), Observable (prize (t := t) i) := FrontierRL.Passive571.prize_test
#print axioms FrontierRL.Passive571.prize_test
example : ∀ {d : ℕ} (i : Fin d) (v : Bool) (a : Word d), ∏ j, mix i v j (a j) = sale (a i) v := FrontierRL.Passive571.mix_product
#print axioms FrontierRL.Passive571.mix_product
example : ∀ {d : ℕ} (i : Fin d) (u v : Bool), ∑ a : Word d, mass u (2/3) a * sale (a i) v = if u = v then 7/12 else 5/12 := FrontierRL.Passive571.match_marginal
#print axioms FrontierRL.Passive571.match_marginal
example : ∀ (t : ℕ) {d : ℕ} (i : Fin d) (m : Bool) (a b : Word d), (∑ w : Word (2*t+1), mass true (3/4) w * score a b m (prize (t := t) i a b w)) = reach t * score a b m (sale (a i)) := FrontierRL.Passive571.integrate_tape
#print axioms FrontierRL.Passive571.integrate_tape
example : ∀ (t : ℕ) {d : ℕ} (i : Fin d) (m : Bool), payout t i m = reach t * (if m then 5/12 else 7/12) := FrontierRL.Passive571.payout_exact
#print axioms FrontierRL.Passive571.payout_exact
example : ∀ (t : ℕ) {d : ℕ} (i : Fin d), 1/12 ≤ payout t i false - payout t i true := FrontierRL.Passive571.target_gap
#print axioms FrontierRL.Passive571.target_gap
example : ∀ {t : ℕ} (_ht : 1 ≤ t), 1 ≤ scale t ∧ scale t ≤ 21600 * (t : ℝ)^2 := FrontierRL.Passive571.scale_bounds
#print axioms FrontierRL.Passive571.scale_bounds
example : ∀ (K p : ℝ) (_hK : 0 < K), ∀ᶠ t : ℕ in Filter.atTop, K * scale t ^ p * capacity t < 1/12 := FrontierRL.Passive571.polynomial_decay
#print axioms FrontierRL.Passive571.polynomial_decay
example : ∀ (K p : ℝ) (_hK : 0 < K), ∀ᶠ t : ℕ in Filter.atTop, ∀ f : Test 3 t, Observable f → K * scale t ^ p * |experiment f false - experiment f true| < payout t (0 : Fin 3) false - payout t (0 : Fin 3) true := FrontierRL.Passive571.no_polynomial
#print axioms FrontierRL.Passive571.no_polynomial
example : ∀ {n t : ℕ} (x y : ℝ) (_h₀ : 3/4 ≤ x) (_h₁ : y ≤ 1/4) (_h : |x-y| ≤ n * capacity t), (4/3 : ℝ)^t ≤ n := FrontierRL.Passive571.episode_lower
#print axioms FrontierRL.Passive571.episode_lower
example : ∀ {d t : ℕ} (g : Record d t → ℝ) (_hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1), Observable (redact g) := FrontierRL.Passive571.redact_observable
#print axioms FrontierRL.Passive571.redact_observable
example : ∀ (d t : ℕ) (m : Bool) (c : ℝ), mean m (fun _ : Record d t => c) = c := FrontierRL.Passive571.mean_const
#print axioms FrontierRL.Passive571.mean_const
example : ∀ {d t : ℕ} (m : Bool) (f g : Record d t → ℝ) (_h : ∀ x, f x ≤ g x), mean m f ≤ mean m g := FrontierRL.Passive571.mean_le
#print axioms FrontierRL.Passive571.mean_le
example : ∀ {d t : ℕ} (m : Bool) (f g : Record d t → ℝ), mean m (fun x => f x - g x) = mean m f - mean m g := FrontierRL.Passive571.mean_sub
#print axioms FrontierRL.Passive571.mean_sub
example : ∀ {d t : ℕ} (m : Bool) (f g : Record d t → ℝ) (c : ℝ) (_h : ∀ x, |f x - g x| ≤ c), |mean m f - mean m g| ≤ c := FrontierRL.Passive571.mean_modulus
#print axioms FrontierRL.Passive571.mean_modulus
example : ∀ {d t : ℕ} (m : Bool) (n : ℕ) (g : List (Record d t) → ℝ) (_hg : ∀ xs, g xs ∈ Set.Icc (0:ℝ) 1), draws m n g ∈ Set.Icc (0:ℝ) 1 := FrontierRL.Passive571.draws_unit
#print axioms FrontierRL.Passive571.draws_unit
example : ∀ {d t : ℕ} (n : ℕ) (g : List (Record d t) → ℝ) (_hg : ∀ xs, g xs ∈ Set.Icc (0:ℝ) 1), |draws false n g - draws true n g| ≤ n * capacity t := FrontierRL.Passive571.product_test
#print axioms FrontierRL.Passive571.product_test
example : ∀ {n t : ℕ} (g : List (Record 3 t) → ℝ) (_hg : ∀ xs, g xs ∈ Set.Icc (0:ℝ) 1) (_h₀ : 3/4 ≤ draws false n g) (_h₁ : draws true n g ≤ 1/4), (4/3 : ℝ)^t ≤ n := FrontierRL.Passive571.testing_cost
#print axioms FrontierRL.Passive571.testing_cost
example : ∀ {t : ℕ} (base estimate : ℝ) (m : Bool) (_h : |estimate - (base + payout t (0 : Fin 3) m)| ≤ 1/36), (base + (payout t (0 : Fin 3) false + payout t (0 : Fin 3) true) / 2 < estimate) ↔ m = false := FrontierRL.Passive571.midpoint
#print axioms FrontierRL.Passive571.midpoint

end FrontierRL.Passive571

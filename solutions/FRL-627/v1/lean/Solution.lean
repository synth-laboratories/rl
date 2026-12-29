import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adapting to error on a fixed list of arms

The first comparison is pathwise. Subtract the same optimal reward from all
indices. The score of an option depends on the observations at its own calls.
We keep the index of a new option implicit through the selection predicate.

The second argument works on binary decision trees. The number of calls of
a tested arm is compared under the reference law and an alternative. Both
the probability of a branch and all future action choices are accounted for.
-/

open Finset
namespace FixedFeatures
noncomputable section

structure Run (k : ℕ) where
  pick : ℕ → Fin k
  cost : Fin k → ℕ → ℝ
  noise : Fin k → ℕ → ℝ
  credit : Fin k → ℝ
  price : Fin k → ℝ

def calls {k : ℕ} (r : Run k) (i : Fin k) : ℕ → ℕ
  | 0 => 0
  | t+1 => calls r i t + if r.pick t = i then 1 else 0

def score {k : ℕ} (r : Run k) (i : Fin k) (s : ℕ) : ℝ :=
  (r.noise i s - r.cost i s + r.credit i + 1 / r.price i) / (s : ℝ) - r.price i

def Selects {k : ℕ} (r : Run k) (n : ℕ) : Prop :=
  ∀ t, t < n → 0 < calls r (r.pick t) t →
    ∀ j, 0 < calls r j t ∧ score r j (calls r j t) ≤ score r (r.pick t) (calls r (r.pick t) t)

def advance_stmt : Prop :=
  ∀ {k : ℕ} (r : Run k) (i : Fin k) (t : ℕ),
    calls r i (t+1) = calls r i t + if r.pick t = i then 1 else 0

theorem advance : advance_stmt := by
  intro k r i t
  rw [calls]

def calls_mono_stmt : Prop :=
  ∀ {k : ℕ} (r : Run k) (i : Fin k) {s t : ℕ}, s ≤ t → calls r i s ≤ calls r i t

theorem calls_mono : calls_mono_stmt := by
  intro k r i s t h
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    rw [advance]
    exact ih.trans (Nat.le_add_right _ _)

def total_calls_stmt : Prop :=
  ∀ {k : ℕ} (r : Run k) (t : ℕ), ∑ i, (calls r i t : ℝ) = (t : ℝ)

theorem total_calls : total_calls_stmt := by
  intro k r t
  induction t with
  | zero => simp [calls]
  | succ t ih =>
    have h (i : Fin k) : (calls r i (t+1) : ℝ) = (calls r i t : ℝ) +
        if r.pick t = i then (1 : ℝ) else 0 := by
      rw [advance]
      split <;> simp
    simp [h, sum_add_distrib, ih]

def picked_once_stmt : Prop :=
  ∀ {k : ℕ} (r : Run k) (t : ℕ),
    calls r (r.pick t) (t+1) = calls r (r.pick t) t + 1

theorem picked_once : picked_once_stmt := by
  intro k r t
  rw [advance, if_pos rfl]

def unchanged_stmt : Prop :=
  ∀ {k : ℕ} (r : Run k) (i : Fin k) (t : ℕ),
    r.pick t ≠ i → calls r i (t+1) = calls r i t

theorem unchanged : unchanged_stmt := by
  intro k r i t h
  rw [advance, if_neg h, add_zero]

structure Envelope {k : ℕ} (r : Run k) (n : ℕ) (j : Fin k)
    (b z u : ℝ) (v : Fin k → ℝ) : Prop where
  follows : Selects r n
  start : ∀ i, r.cost i 0 = 0
  per_call : ∀ i s, s < calls r i n → r.cost i (s+1) ≤ r.cost i s + 1
  credit_ok : ∀ i, 0 ≤ r.credit i
  price_ok : ∀ i, 0 < r.price i
  base_ok : 0 ≤ b
  excess_ok : 0 ≤ z
  left_ok : 0 ≤ u
  right_ok : ∀ i, 0 ≤ v i
  reference : ∀ s, s ≤ calls r j n → r.cost j s ≤ r.credit j + (s : ℝ) * (b+z)
  lower : ∀ s, 0 < s → s ≤ calls r j n → -r.noise j s ≤ 1/r.price j + (s : ℝ)*u
  upper : ∀ i s, s ≤ calls r i n → r.noise i s ≤ (s : ℝ)*r.price i + v i

def slope {k : ℕ} (r : Run k) (j : Fin k) (b z u : ℝ) := b + z + u + r.price j

def allowance {k : ℕ} (r : Run k) (v : Fin k → ℝ) (i : Fin k) :=
  1 + r.credit i + 1/r.price i + v i

def charge {k : ℕ} (r : Run k) (j : Fin k) (v : Fin k → ℝ) (i : Fin k) :=
  if i = j then r.credit j else allowance r v i

def slope_nonneg_stmt : Prop :=
  ∀ {k : ℕ} {r : Run k} {n j b z u v}, Envelope r n j b z u v → 0 ≤ slope r j b z u

theorem slope_nonneg : slope_nonneg_stmt := by
  intro k r n j b z u v h
  exact add_nonneg (add_nonneg (add_nonneg h.base_ok h.excess_ok) h.left_ok) (h.price_ok j).le

def allowance_one_stmt : Prop :=
  ∀ {k : ℕ} {r : Run k} {n j b z u v}, Envelope r n j b z u v →
    ∀ i, 1 ≤ allowance r v i

theorem allowance_one : allowance_one_stmt := by
  intro k r n j b z u v h i
  unfold allowance
  linarith only [h.credit_ok i, h.right_ok i, one_div_pos.mpr (h.price_ok i)]

def score_floor_stmt : Prop :=
  ∀ {k : ℕ} {r : Run k} {n j b z u v}, Envelope r n j b z u v →
    ∀ s, 0 < s → s ≤ calls r j n → -slope r j b z u ≤ score r j s

theorem score_floor : score_floor_stmt := by
  intro k r n j b z u v h s hs hc
  have hp : 0 < (s : ℝ) := by exact_mod_cast hs
  unfold score slope
  rw [le_sub_iff_add_le, le_div_iff₀ hp]
  linarith only [h.reference s hc, h.lower s hs hc]

def competitive_score_stmt : Prop :=
  ∀ {k : ℕ} {r : Run k} {n j b z u v}, Envelope r n j b z u v →
    ∀ t, t < n → 0 < calls r (r.pick t) t →
      -slope r j b z u ≤ score r (r.pick t) (calls r (r.pick t) t)

theorem competitive_score : competitive_score_stmt := by
  intro k r n j b z u v h t ht hp
  obtain ⟨hc, hs⟩ := h.follows t ht hp j
  exact (score_floor h _ hc (calls_mono r j ht.le)).trans hs

def before_call_stmt : Prop :=
  ∀ {k : ℕ} {r : Run k} {n j b z u v}, Envelope r n j b z u v →
    ∀ i s, 0 < s → s ≤ calls r i n → -slope r j b z u ≤ score r i s →
      r.cost i s + 1 ≤ allowance r v i + (s : ℝ) * slope r j b z u

theorem before_call : before_call_stmt := by
  intro k r n j b z u v h i s hs hc hi
  have hp : 0 < (s : ℝ) := by exact_mod_cast hs
  unfold score at hi
  rw [le_sub_iff_add_le, le_div_iff₀ hp] at hi
  unfold allowance
  linarith only [hi, h.upper i s hc]

def after_call_stmt : Prop :=
  ∀ {k : ℕ} {r : Run k} {n j b z u v}, Envelope r n j b z u v →
    ∀ t, t < n →
      r.cost (r.pick t) (calls r (r.pick t) (t+1)) ≤ allowance r v (r.pick t) +
        (calls r (r.pick t) (t+1) : ℝ) * slope r j b z u

theorem after_call : after_call_stmt := by
  intro k r n j b z u v h t ht
  have hc := calls_mono r (r.pick t) (show t+1 ≤ n from ht)
  rw [picked_once] at hc ⊢
  have hm := h.per_call (r.pick t) _ hc
  rw [Nat.cast_add, Nat.cast_one]
  rcases Nat.eq_zero_or_pos (calls r (r.pick t) t) with hz|hp
  · rw [hz, h.start] at hm
    rw [hz, Nat.cast_zero]
    linarith only [hm, slope_nonneg h, allowance_one h (r.pick t)]
  · have hs := before_call h (r.pick t) _ hp (calls_mono r _ ht.le)
      (competitive_score h t ht hp)
    linarith only [hm, hs, slope_nonneg h]

def option_loss_stmt : Prop :=
  ∀ {k : ℕ} {r : Run k} {n j b z u v}, Envelope r n j b z u v →
    ∀ i t, t ≤ n → r.cost i (calls r i t) ≤ allowance r v i +
      (calls r i t : ℝ) * slope r j b z u

theorem option_loss : option_loss_stmt := by
  intro k r n j b z u v h i t
  induction t with
  | zero =>
    intro _
    simp only [calls, h.start, Nat.cast_zero, zero_mul, add_zero]
    exact zero_le_one.trans (allowance_one h i)
  | succ t ih =>
    intro ht
    by_cases he : r.pick t = i
    · subst i
      exact after_call h t ht
    · rw [unchanged r i t he]
      exact ih (Nat.le_of_succ_le ht)

def comparator_loss_stmt : Prop :=
  ∀ {k : ℕ} {r : Run k} {n j b z u v}, Envelope r n j b z u v →
    r.cost j (calls r j n) ≤ r.credit j + (calls r j n : ℝ) * slope r j b z u

theorem comparator_loss : comparator_loss_stmt := by
  intro k r n j b z u v h
  refine (h.reference _ le_rfl).trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_left (by
    unfold slope
    linarith only [h.left_ok, h.price_ok j]) (Nat.cast_nonneg _)

def component_bound_stmt : Prop :=
  ∀ {k : ℕ} {r : Run k} {n j b z u v}, Envelope r n j b z u v →
    ∀ i, r.cost i (calls r i n) ≤ charge r j v i + (calls r i n : ℝ) * slope r j b z u

theorem component_bound : component_bound_stmt := by
  intro k r n j b z u v h i
  unfold charge
  split
  · subst i
    exact comparator_loss h
  · exact option_loss h i n le_rfl

/-- One run, one arbitrary comparator. The other options need no accuracy assumption. -/
def master_bound_stmt : Prop :=
  ∀ {k : ℕ} {r : Run k} {n j b z u v}, Envelope r n j b z u v →
    ∑ i, r.cost i (calls r i n) ≤
      (∑ i, charge r j v i) + (n : ℝ) * (b + z + u + r.price j)

theorem master_bound : master_bound_stmt := by
  intro k r n j b z u v h
  calc
    _ ≤ ∑ i, (charge r j v i + (calls r i n : ℝ) * slope r j b z u) :=
      sum_le_sum (fun i _ => component_bound h i)
    _ = _ := by unfold slope; rw [sum_add_distrib, ← sum_mul, total_calls]

/-! Finite averaging with fixed prices. The distribution may correlate
the estimates, noises and selection counts in an arbitrary way. -/

def avg {m : ℕ} (p f : Fin m → ℝ) : ℝ := ∑ w, p w * f w

def avg_mono_stmt : Prop :=
  ∀ {m : ℕ} {p f g : Fin m → ℝ}, (∀ w, 0 ≤ p w) → (∀ w, f w ≤ g w) →
    avg p f ≤ avg p g

theorem avg_mono : avg_mono_stmt := by
  intro m p f g hp hf
  exact sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hf w) (hp w))

def avg_add_stmt : Prop :=
  ∀ {m : ℕ} (p f g : Fin m → ℝ),
    avg p (fun w => f w + g w) = avg p f + avg p g

theorem avg_add : avg_add_stmt := by
  intro m p f g
  simp only [avg, mul_add, sum_add_distrib]

def avg_const_stmt : Prop :=
  ∀ {m : ℕ} {p : Fin m → ℝ}, ∑ w, p w = 1 → ∀ a : ℝ, avg p (fun _ => a) = a

theorem avg_const : avg_const_stmt := by
  intro m p hp a
  unfold avg
  rw [← sum_mul, hp, one_mul]

def avg_scale_stmt : Prop :=
  ∀ {m : ℕ} (p f : Fin m → ℝ) (a : ℝ),
    avg p (fun w => a * f w) = a * avg p f

theorem avg_scale : avg_scale_stmt := by
  intro m p f a
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  ring

def avg_sum_stmt : Prop :=
  ∀ {m k : ℕ} (p : Fin m → ℝ) (f : Fin m → Fin k → ℝ),
    avg p (fun w => ∑ i, f w i) = ∑ i, avg p (fun w => f w i)

theorem avg_sum : avg_sum_stmt := by
  intro m k p f
  simp only [avg, mul_sum]
  rw [sum_comm]

def fee {k : ℕ} (a l : Fin k → ℝ) (j i : Fin k) :=
  if i = j then a j else 1 + a i + 3/(2*l i)

def mean_fee_stmt : Prop :=
  ∀ {k m : ℕ} {p : Fin m → ℝ}, ∑ w, p w = 1 →
    ∀ (r : Fin m → Run k) (a l : Fin k → ℝ) (v : Fin m → Fin k → ℝ) (j : Fin k),
    (∀ w, (r w).credit = a) → (∀ w, (r w).price = l) →
    (∀ i, 0 < l i) → (∀ i, avg p (fun w => v w i) ≤ 1/(2*l i)) →
    ∀ i, avg p (fun w => charge (r w) j (v w) i) ≤ fee a l j i

theorem mean_fee : mean_fee_stmt := by
  intro k m p hp r a l v j ha hl hpos hv i
  by_cases he : i = j
  · simp only [charge, fee, if_pos he, ha]
    exact (avg_const hp _).le
  · simp only [charge, fee, if_neg he, allowance, ha, hl]
    rw [avg_add, avg_const hp]
    have heq : 1/l i + 1/(2*l i) = 3/(2*l i) := by
      have h := hpos i
      field_simp
      ring
    linarith only [hv i, heq]

def averaged_master_stmt : Prop :=
  ∀ {k m : ℕ} {p : Fin m → ℝ}, (∀ w, 0 ≤ p w) → ∑ w, p w = 1 →
    ∀ {r : Fin m → Run k} {n : ℕ} {j : Fin k} {b : ℝ} {z u : Fin m → ℝ}
      {v : Fin m → Fin k → ℝ} {a l : Fin k → ℝ},
    (∀ w, Envelope (r w) n j b (z w) (u w) (v w)) →
    (∀ w, (r w).credit = a) → (∀ w, (r w).price = l) →
    (∀ i, 0 < l i) → avg p u ≤ l j / 2 → (∀ i, avg p (fun w => v w i) ≤ 1/(2*l i)) →
    avg p (fun w => ∑ i, (r w).cost i (calls (r w) i n)) ≤
      (∑ i, fee a l j i) + (n : ℝ) * (b + avg p z + 3*l j/2)

theorem averaged_master : averaged_master_stmt := by
  intro k m p hp hm r n j b z u v a l h ha hl hpos hu hv
  have hleft : avg p (fun w => ∑ i, charge (r w) j (v w) i) ≤ ∑ i, fee a l j i := by
    rw [avg_sum]
    exact sum_le_sum (fun i _ => mean_fee hm r a l v j ha hl hpos hv i)
  have hright : avg p (fun w => (n : ℝ) * (b + z w + u w + (r w).price j)) ≤
      (n : ℝ) * (b + avg p z + 3*l j/2) := by
    simp only [hl]
    rw [avg_scale]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    rw [avg_add, avg_add, avg_add, avg_const hm, avg_const hm]
    linarith only [hu]
  calc
    _ ≤ avg p (fun w => (∑ i, charge (r w) j (v w) i) +
          (n : ℝ) * (b + z w + u w + (r w).price j)) :=
      avg_mono hp (fun w => master_bound (h w))
    _ ≤ _ := by rw [avg_add]; exact add_le_add hleft hright

/-- Two options. The second play pays a unit gap. Both are new at their selection. -/
def trial : Run 2 where
  pick t := if t = 0 then 0 else 1
  cost i s := if i = 0 then 0 else (s : ℝ)
  noise _ _ := 0
  credit _ := 0
  price _ := 1

def trial_envelope_stmt : Prop :=
  Envelope trial 2 0 0 0 0 (fun _ => 0)

theorem trial_envelope : trial_envelope_stmt := by
  constructor
  · intro t ht hp
    have h : t = 0 ∨ t = 1 := by omega
    rcases h with rfl|rfl <;> norm_num [calls, trial] at hp
  · intro i
    simp [trial]
  · intro i s _
    fin_cases i <;> norm_num [trial]
  · intro i
    exact le_rfl
  · intro i
    exact zero_lt_one
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · intro i
    exact le_rfl
  · intro s _
    simp [trial]
  · intro s _ _
    norm_num [trial]
  · intro i s _
    simp [trial]

def trial_paid_stmt : Prop :=
  ∑ i, trial.cost i (calls trial i 2) = 1

theorem trial_paid : trial_paid_stmt := by
  norm_num [trial_paid_stmt, Fin.sum_univ_two, trial, calls]

/-! A change of binary observations at an adaptively selected arm. -/

def interior (p : ℝ) := 0 < p ∧ 0 < 1-p

def mix (p x y : ℝ) := p*x + (1-p)*y

def kl (p q : ℝ) :=
  p * (Real.log p - Real.log q) + (1-p) * (Real.log (1-p) - Real.log (1-q))

def potential (n x : ℝ) := 2*n*(Real.log (2*n) - Real.log (2*n-x))

def mix_const_stmt : Prop := ∀ p x : ℝ, mix p x x = x

theorem mix_const : mix_const_stmt := by
  intro p x
  unfold mix
  ring

def mix_shift_stmt : Prop := ∀ p x y a : ℝ, mix p (a+x) (a+y) = a + mix p x y

theorem mix_shift : mix_shift_stmt := by
  intro p x y a
  unfold mix
  ring

def mix_mono_stmt : Prop :=
  ∀ {p x y u v : ℝ}, interior p → x ≤ u → y ≤ v → mix p x y ≤ mix p u v

theorem mix_mono : mix_mono_stmt := by
  intro p x y u v h hx hy
  exact add_le_add (mul_le_mul_of_nonneg_left hx h.1.le) (mul_le_mul_of_nonneg_left hy h.2.le)

def mix_box_stmt : Prop :=
  ∀ {p x y lo hi : ℝ}, interior p → lo ≤ x → x ≤ hi → lo ≤ y → y ≤ hi →
    lo ≤ mix p x y ∧ mix p x y ≤ hi

theorem mix_box : mix_box_stmt := by
  intro p x y lo hi h hx hx' hy hy'
  exact ⟨(mix_const p lo).symm.le.trans (mix_mono h hx hy),
    (mix_mono h hx' hy').trans (mix_const p hi).le⟩

def log_plane_stmt : Prop :=
  ∀ {a b : ℝ}, 0 < a → 0 < b → a * (Real.log b - Real.log a) ≤ b - a

theorem log_plane : log_plane_stmt := by
  intro a b ha hb
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have g := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub a (b/a), mul_div_cancel₀ _ ha.ne', mul_one] at g
  exact g

def potential_lower_stmt : Prop :=
  ∀ {n x : ℝ}, 0 < n → x ≤ n → x ≤ potential n x

theorem potential_lower : potential_lower_stmt := by
  intro n x hn hx
  have h := log_plane (by linarith : 0 < 2*n) (by linarith : 0 < 2*n-x)
  unfold potential
  linarith only [h]

def potential_upper_stmt : Prop :=
  ∀ {n x : ℝ}, 0 < n → 0 ≤ x → x ≤ n → potential n x ≤ 2*x

theorem potential_upper : potential_upper_stmt := by
  intro n x hn hx hn'
  have h := log_plane (by linarith : 0 < 2*n-x) (by linarith : 0 < 2*n)
  have hz := Real.log_le_log (by linarith : 0 < 2*n-x) (by linarith : 2*n-x ≤ 2*n)
  have g := mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hz)
  unfold potential
  linarith only [h, g]

def branch_log_stmt : Prop :=
  ∀ {p q a c : ℝ}, 0 < p → 0 < q → 0 < a → 0 < c →
    c * (p * (Real.log q + Real.log a - Real.log p - Real.log c)) ≤ q*a-p*c

theorem branch_log : branch_log_stmt := by
  intro p q a c hp hq ha hc
  have h := log_plane (mul_pos hp hc) (mul_pos hq ha)
  rw [Real.log_mul hp.ne' hc.ne', Real.log_mul hq.ne' ha.ne'] at h
  linarith only [h]

def shifted_log_sum_stmt : Prop :=
  ∀ {p q a b : ℝ}, interior p → interior q → 0 < a → 0 < b →
    mix p (Real.log a) (Real.log b) ≤ Real.log (mix q a b) + kl p q

theorem shifted_log_sum : shifted_log_sum_stmt := by
  intro p q a b hp hq ha hb
  have hc : 0 < mix q a b := add_pos (mul_pos hq.1 ha) (mul_pos hq.2 hb)
  have h := branch_log hp.1 hq.1 ha hc
  have g := branch_log hp.2 hq.2 hb hc
  have hc' : mix q a b = q*a + (1-q)*b := rfl
  apply le_of_mul_le_mul_left _ hc
  unfold kl
  rw [show mix p (Real.log a) (Real.log b) =
    p * Real.log a + (1-p) * Real.log b by rfl]
  linarith only [h, g, hc']

def potential_step_stmt : Prop :=
  ∀ {p q n x y : ℝ}, interior p → interior q → 0 < n → x ≤ n → y ≤ n →
    potential n (mix q x y) ≤ mix p (potential n x) (potential n y) + 2*n*kl p q

theorem potential_step : potential_step_stmt := by
  intro p q n x y hp hq hn hx hy
  have h := shifted_log_sum hp hq (by linarith : 0 < 2*n-x) (by linarith : 0 < 2*n-y)
  have hs : mix q (2*n-x) (2*n-y) = 2*n - mix q x y := by unfold mix; ring
  rw [hs] at h
  have g := mul_le_mul_of_nonneg_left h hn.le
  unfold potential
  unfold mix at g ⊢
  linarith only [g]

def kl_quadratic_stmt : Prop :=
  ∀ {p q : ℝ}, interior p → interior q → q*(1-q)*kl p q ≤ (p-q)^2

theorem kl_quadratic : kl_quadratic_stmt := by
  intro p q hp hq
  have h := mul_le_mul_of_nonneg_left (log_plane hq.1 hp.1) (mul_pos hp.1 hq.2).le
  have g := mul_le_mul_of_nonneg_left (log_plane hq.2 hp.2) (mul_pos hp.2 hq.1).le
  unfold kl
  linarith only [h, g]

def kl_zero_stmt : Prop := ∀ p : ℝ, kl p p = 0

theorem kl_zero : kl_zero_stmt := by
  intro p
  simp [kl]

def bit_kl_stmt : Prop :=
  ∀ {d : ℝ}, 0 ≤ d → d ≤ 1/2 → kl (1/4) (1/4+d) ≤ 8*d^2

theorem bit_kl : bit_kl_stmt := by
  intro d hd hu
  have hp : interior (1/4) := by norm_num [interior]
  have hq : interior (1/4+d) := by constructor <;> linarith
  have h := kl_quadratic hp hq
  have g : 1/8 ≤ (1/4+d)*(1-(1/4+d)) := by
    linarith only [mul_nonneg hd (sub_nonneg.mpr hu)]
  apply le_of_mul_le_mul_left _ (mul_pos hq.1 hq.2)
  linarith only [h, mul_le_mul_of_nonneg_right g (sq_nonneg d)]

/-! A special arm and k candidates. The distinguished arm is represented
by none. A node's left child is taken on an upper observation. -/

abbrev Arm (k : ℕ) := Option (Fin k)

def hit {k : ℕ} (i : Fin k) (a : Arm k) : ℝ := if a = some i then 1 else 0

def baseline {k : ℕ} (d : ℝ) (a : Arm k) : ℝ := if a = none then d else 0

def altered {k : ℕ} (d : ℝ) (i : Fin k) (a : Arm k) := baseline d a + 2*d*hit i a

def prob (x : ℝ) := 1/4 + x/2

def small (d : ℝ) := 0 < d ∧ d ≤ 1/2

def hit_values_stmt : Prop := ∀ {k} (i : Fin k) (a : Arm k), hit i a = 0 ∨ hit i a = 1

theorem hit_values : hit_values_stmt := by
  intro k i a
  unfold hit
  split <;> simp

def hit_box_stmt : Prop := ∀ {k} (i : Fin k) (a : Arm k), 0 ≤ hit i a ∧ hit i a ≤ 1

theorem hit_box : hit_box_stmt := by
  intro k i a
  rcases hit_values i a with h|h <;> rw [h] <;> norm_num

def special_pay_stmt : Prop :=
  ∀ {k} (d : ℝ) (i : Fin k), baseline d (none : Arm k) = d ∧ altered d i none = d

theorem special_pay : special_pay_stmt := by
  intro k d i
  simp [altered, baseline, hit]

def candidate_pay_stmt : Prop :=
  ∀ {k} (d : ℝ) (i j : Fin k), baseline d (some j) = 0 ∧
    altered d i (some j) = if j = i then 2*d else 0

theorem candidate_pay : candidate_pay_stmt := by
  intro k d i j
  by_cases h : j = i <;> simp [altered, baseline, hit, h]

def pay_range_stmt : Prop :=
  ∀ {k d}, small d → ∀ (i : Fin k) (a : Arm k),
    0 ≤ baseline d a ∧ baseline d a ≤ 1 ∧ 0 ≤ altered d i a ∧ altered d i a ≤ 1

theorem pay_range : pay_range_stmt := by
  rintro k d ⟨hl, hu⟩ i (_|j)
  · rw [(special_pay d i).1, (special_pay d i).2]
    constructor
    · exact hl.le
    exact ⟨by linarith, hl.le, by linarith⟩
  · rw [(candidate_pay d i j).1, (candidate_pay d i j).2]
    split <;> exact ⟨le_rfl, zero_le_one, by linarith, by linarith⟩

def prob_range_stmt : Prop := ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → interior (prob x)

theorem prob_range : prob_range_stmt := by
  intro x hl hu
  unfold prob interior
  constructor <;> linarith

def binary_mean_stmt : Prop := ∀ x : ℝ, mix (prob x) (3/2) (-1/2) = x

theorem binary_mean : binary_mean_stmt := by
  intro x
  unfold mix prob
  ring

def cost_of_change_stmt : Prop :=
  ∀ {k d}, small d → ∀ (i : Fin k) (a : Arm k),
    kl (prob (baseline d a)) (prob (altered d i a)) ≤ 8*d^2*hit i a

theorem cost_of_change : cost_of_change_stmt := by
  intro k d hd i a
  by_cases h : a = some i
  · subst a
    rw [(candidate_pay d i i).1, (candidate_pay d i i).2, if_pos rfl,
      show hit i (some i) = 1 by simp [hit], mul_one]
    rw [show prob 0 = 1/4 by unfold prob; ring,
        show prob (2*d) = 1/4 + d by unfold prob; ring]
    exact bit_kl hd.1.le hd.2
  · have he : hit i a = 0 := if_neg h
    simp [altered, he, kl]

inductive Tree (k : ℕ)
  | leaf
  | node (a : Arm k) (yes no : Tree k)

inductive Full {k : ℕ} : Tree k → ℕ → Prop
  | stop : Full .leaf 0
  | step (a : Arm k) {l r : Tree k} {t : ℕ} :
      Full l t → Full r t → Full (.node a l r) (t+1)

/-- Total expected additive payoff. Its branch law always uses the vector μ. -/
def total {k} (μ f : Arm k → ℝ) : Tree k → ℝ
  | .leaf => 0
  | .node a l r => f a + mix (prob (μ a)) (total μ f l) (total μ f r)

def box {k} (μ : Arm k → ℝ) := ∀ a, 0 ≤ μ a ∧ μ a ≤ 1

def two_boxes_stmt : Prop :=
  ∀ {k d}, small d → ∀ i : Fin k, box (baseline (k := k) d) ∧ box (altered d i)

theorem two_boxes : two_boxes_stmt := by
  intro k d hd i
  constructor
  · intro a
    exact ⟨(pay_range hd i a).1, (pay_range hd i a).2.1⟩
  · intro a
    exact (pay_range hd i a).2.2

def tree_range_stmt : Prop :=
  ∀ {k t} {T : Tree k} {μ f : Arm k → ℝ}, Full T t → box μ → box f →
    0 ≤ total μ f T ∧ total μ f T ≤ (t : ℝ)

theorem tree_range : tree_range_stmt := by
  intro k t T μ f h hμ hf
  induction h with
  | stop => simp [total]
  | @step a l r t _ _ hl hr =>
    have hp := prob_range (hμ a).1 (hμ a).2
    have hm := mix_box hp hl.1 hl.2 hr.1 hr.2
    rw [total, Nat.cast_add, Nat.cast_one]
    exact ⟨add_nonneg (hf a).1 hm.1, by linarith only [(hf a).2, hm.2]⟩

def tree_mono_stmt : Prop :=
  ∀ {k} {μ f g : Arm k → ℝ}, box μ → (∀ a, f a ≤ g a) →
    ∀ T : Tree k, total μ f T ≤ total μ g T

theorem tree_mono : tree_mono_stmt := by
  intro k μ f g hb h T
  induction T with
  | leaf => exact le_rfl
  | node a l r hl hr =>
    rw [total, total]
    exact add_le_add (h a) (mix_mono (prob_range (hb a).1 (hb a).2) hl hr)

def score_combine_stmt : Prop :=
  ∀ {p x y b c r z : ℝ}, interior p →
    x ≤ 2*(r+b)+z*b → y ≤ 2*(r+c)+z*c →
    mix p x y ≤ 2*(r+mix p b c)+z*mix p b c

theorem score_combine : score_combine_stmt := by
  intro p x y b c r z hp hx hy
  have h := mix_mono hp hx hy
  unfold mix at h ⊢
  linarith only [h]

/-- Assemble the comparison on two child histories, charging this call once. -/
def fork_test_stmt : Prop :=
  ∀ {p q n d h a x y b c : ℝ}, interior p → interior q → 0 < n →
    kl p q ≤ 8*d^2*h →
    a+h+x ≤ n → a+h+y ≤ n →
    potential n (a+h+x) ≤ 2*(a+h+b)+16*n*d^2*b →
    potential n (a+h+y) ≤ 2*(a+h+c)+16*n*d^2*c →
    potential n (a+(h+mix q x y)) ≤ 2*(a+(h+mix p b c))+16*n*d^2*(h+mix p b c)

theorem fork_test : fork_test_stmt := by
  intro p q n d h a x y b c hp hq hn hk hx hy hx' hy'
  have hs := potential_step hp hq hn hx hy
  rw [mix_shift] at hs
  have hc := score_combine hp hx' hy'
  have he := mul_le_mul_of_nonneg_left hk hn.le
  rw [← add_assoc a h (mix q x y)]
  linarith only [hs, hc, he]

def shifted_count_stmt : Prop :=
  ∀ {k d n}, small d → 0 < (n : ℝ) →
    ∀ {t} {T : Tree k}, Full T t → ∀ (i : Fin k) (a : ℝ), 0 ≤ a → a+(t : ℝ) ≤ n →
      potential n (a + total (altered d i) (hit i) T) ≤
        2*(a + total (baseline d) (hit i) T) + 16*n*d^2*total (baseline d) (hit i) T

theorem shifted_count : shifted_count_stmt := by
  intro k d n hd hn t T h
  induction h with
  | stop =>
    intro i a ha htop
    rw [Nat.cast_zero, add_zero] at htop
    simpa only [total, add_zero, mul_zero] using potential_upper hn ha htop
  | @step arm l r t hl hr il ir =>
    intro i a ha htop
    rw [Nat.cast_add, Nat.cast_one] at htop
    obtain ⟨h₀,h₁⟩ := two_boxes hd i
    have hf : box (hit i) := hit_box i
    have hp := prob_range (h₀ arm).1 (h₀ arm).2
    have hq := prob_range (h₁ arm).1 (h₁ arm).2
    have ht : a + hit i arm + (t : ℝ) ≤ n := by linarith only [htop, (hf arm).2]
    have ha' := add_nonneg ha (hf arm).1
    have hx := (tree_range hl h₁ hf).2
    have hy := (tree_range hr h₁ hf).2
    simp only [total]
    exact fork_test hp hq hn (cost_of_change hd i arm)
      (by linarith only [ht, hx]) (by linarith only [ht, hy])
      (il i _ ha' ht) (ir i _ ha' ht)

def count_comparison_stmt : Prop :=
  ∀ {k d n} {T : Tree k}, small d → 0 < n → Full T n →
    ∀ i : Fin k, total (altered d i) (hit i) T ≤
      (2+16*(n : ℝ)*d^2)*total (baseline d) (hit i) T

theorem count_comparison : count_comparison_stmt := by
  intro k d n T hd hn ht i
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc := shifted_count hd hn' ht i 0 le_rfl (by rw [zero_add])
  rw [zero_add, zero_add] at hc
  have htop := (tree_range ht (two_boxes hd i).2 (hit_box i)).2
  linarith only [potential_lower hn' htop, hc]

/-! Convert the count comparison into expected losses. -/

def baseLoss {k} (d : ℝ) (a : Arm k) := d - baseline d a
def altLoss {k} (d : ℝ) (i : Fin k) (a : Arm k) := 2*d - altered d i a

def disjoint_stmt : Prop :=
  ∀ {k} (d : ℝ) (a : Arm k), baseLoss d a = d * ∑ i : Fin k, hit i a

theorem disjoint : disjoint_stmt := by
  intro k d a
  cases a with
  | none => simp [baseLoss, baseline, hit]
  | some j => simp [baseLoss, baseline, hit]

def missed_gap_stmt : Prop :=
  ∀ {k d}, small d → ∀ (i : Fin k) (a : Arm k),
    d * (1-hit i a) ≤ altLoss d i a

theorem missed_gap : missed_gap_stmt := by
  intro k d hd i a
  have h : baseline d a ≤ d := by
    unfold baseline
    split
    · exact le_rfl
    · exact hd.1.le
  by_cases he : a = some i
  · subst a
    simp [hit, altLoss, altered, baseline]
  · rw [altLoss, altered, show hit i a = 0 by exact if_neg he]
    linarith only [h]

def total_scale_stmt : Prop :=
  ∀ {k} (μ f : Arm k → ℝ) (z : ℝ) (T : Tree k),
    total μ (fun a => z*f a) T = z * total μ f T

theorem total_scale : total_scale_stmt := by
  intro k μ f z T
  induction T with
  | leaf => simp [total]
  | node a l r il ir =>
    simp only [total, il, ir, mix]
    ring

def tree_sum_stmt : Prop :=
  ∀ {k m} (μ : Arm k → ℝ) (f : Fin m → Arm k → ℝ) (T : Tree k),
    total μ (fun a => ∑ i, f i a) T = ∑ i, total μ (f i) T

theorem tree_sum : tree_sum_stmt := by
  intro k m μ f T
  induction T with
  | leaf => simp [total]
  | node a l r il ir =>
    simp only [total, il, ir, mix, mul_sum, sum_add_distrib]

def complement_total_stmt : Prop :=
  ∀ {k t} {T : Tree k}, Full T t → ∀ (μ f : Arm k → ℝ),
    total μ (fun a => 1 - f a) T = (t : ℝ) - total μ f T

theorem complement_total : complement_total_stmt := by
  intro k t T ht μ f
  induction ht with
  | stop => simp [total]
  | step a hl hr il ir =>
    simp only [total, il, ir, Nat.cast_add, Nat.cast_one, mix]
    ring

def reference_loss_stmt : Prop :=
  ∀ {k} (T : Tree k) (d : ℝ),
    total (baseline d) (baseLoss d) T = d * ∑ i : Fin k, total (baseline d) (hit i) T

theorem reference_loss : reference_loss_stmt := by
  intro k T d
  have h : (baseLoss (k := k) d) = fun a => d * ∑ i, hit i a := funext (disjoint d)
  rw [h, total_scale, tree_sum]

def alternative_loss_stmt : Prop :=
  ∀ {k n d} {T : Tree k}, small d → Full T n → ∀ i : Fin k,
    d * ((n : ℝ) - total (altered d i) (hit i) T) ≤ total (altered d i) (altLoss d i) T

theorem alternative_loss : alternative_loss_stmt := by
  intro k n d T hd ht i
  have h := tree_mono (two_boxes hd i).2 (missed_gap hd i) T
  rw [total_scale, complement_total ht] at h
  exact h

def reference_average_stmt : Prop :=
  ∀ {k m} (p : Fin m → ℝ) (T : Fin m → Tree k) (d : ℝ),
    avg p (fun w => total (baseline d) (baseLoss d) (T w)) =
    d * ∑ i : Fin k, avg p (fun w => total (baseline d) (hit i) (T w))

theorem reference_average : reference_average_stmt := by
  intro k m p T d
  have h : (fun w => total (baseline d) (baseLoss d) (T w)) =
      fun w => d * ∑ i : Fin k, total (baseline d) (hit i) (T w) :=
    funext fun w => reference_loss (T w) d
  rw [h, avg_scale, avg_sum]

def tested_average_stmt : Prop :=
  ∀ {k m d n} {p : Fin m → ℝ} {T : Fin m → Tree k},
    (∀ w, 0 ≤ p w) → small d → 0 < n → (∀ w, Full (T w) n) → ∀ i : Fin k,
    avg p (fun w => total (altered d i) (hit i) (T w)) ≤
      (2+16*(n : ℝ)*d^2)*avg p (fun w => total (baseline d) (hit i) (T w))

theorem tested_average : tested_average_stmt := by
  intro k m d n p T hp hd hn ht i
  rw [← avg_scale]
  exact avg_mono hp (fun w => count_comparison hd hn (ht w) i)

def alternative_average_stmt : Prop :=
  ∀ {k m d n} {p : Fin m → ℝ} {T : Fin m → Tree k},
    (∀ w, 0 ≤ p w) → ∑ w, p w = 1 → small d → (∀ w, Full (T w) n) → ∀ i : Fin k,
    d * ((n : ℝ) - avg p (fun w => total (altered d i) (hit i) (T w))) ≤
      avg p (fun w => total (altered d i) (altLoss d i) (T w))

theorem alternative_average : alternative_average_stmt := by
  intro k m d n p T hp hm hd ht i
  have h := avg_mono hp (fun w => alternative_loss hd (ht w) i)
  rw [avg_scale] at h
  have e : ∀ f : Fin m → ℝ, avg p (fun w => (n : ℝ)-f w) = (n : ℝ) - avg p f := by
    intro f
    unfold avg
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hm, one_mul]
  rw [e] at h
  exact h

def small_coordinate_stmt : Prop :=
  ∀ {k : ℕ} {d B : ℝ}, 0 < k → (f : Fin k → ℝ) → d * ∑ i, f i ≤ B →
    ∃ i, (k : ℝ)*d*f i ≤ B

theorem small_coordinate : small_coordinate_stmt := by
  intro k d B hk f h
  by_contra hx
  have hn : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩, mem_univ _⟩
  have ht : ∑ _ : Fin k, B < ∑ i, (k : ℝ)*d*f i :=
    sum_lt_sum_of_nonempty hn (fun i _ => lt_of_not_ge (fun g => hx ⟨i,g⟩))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, mul_assoc] at ht
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k))) ht

def half_pulls_stmt : Prop :=
  ∀ {M n d B c : ℝ}, 1 ≤ M → 0 < n → 0 < d → M*d*c ≤ B →
    B ≤ n*d/8 → d*B ≤ M/64 → (2+16*n*d^2)*c ≤ n/2

theorem half_pulls : half_pulls_stmt := by
  intro M n d B c hM hn hd hb hs ht
  have hm : 0 < M := by linarith only [hM]
  have hc : 2*c ≤ n/4 := by
    apply le_of_mul_le_mul_left _ (mul_pos hm hd)
    linarith only [hb, hs, mul_le_mul_of_nonneg_right hM (mul_pos hn hd).le]
  have hc' : 16*n*d^2*c ≤ n/4 := by
    have h1 := mul_le_mul_of_nonneg_left hb hd.le
    have h2 := mul_le_mul_of_nonneg_left (h1.trans ht) hn.le
    apply le_of_mul_le_mul_left _ hm
    linarith only [h2]
  linarith only [hc, hc']

/-- Arbitrary finite mixing of full trees. The choice of arm occurs after
averaging over the learner's randomness. The learner may branch at every bit. -/
def no_free_fallback_stmt : Prop :=
  ∀ {k m n : ℕ} {d B : ℝ} {p : Fin m → ℝ} {T : Fin m → Tree k},
    0 < k → 0 < n → small d → (∀ w, 0 ≤ p w) → ∑ w, p w = 1 →
    (∀ w, Full (T w) n) →
    avg p (fun w => total (baseline d) (baseLoss d) (T w)) ≤ B →
    B ≤ (n : ℝ)*d/8 → d*B ≤ (k : ℝ)/64 →
    ∃ i : Fin k, (n : ℝ)*d/2 ≤ avg p (fun w => total (altered d i) (altLoss d i) (T w))

theorem no_free_fallback : no_free_fallback_stmt := by
  intro k m n d B p T hk hn hd hp hm ht hb hs htst
  rw [reference_average] at hb
  obtain ⟨i, hi⟩ := small_coordinate hk _ hb
  have hm' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := half_pulls hm' hn' hd.1 hi hs htst
  have ha := (tested_average hp hd hn ht i).trans h
  refine ⟨i, le_trans ?_ (alternative_average hp hm hd ht i)⟩
  linarith only [mul_le_mul_of_nonneg_left ha hd.1.le]

def adaptation_barrier_stmt : Prop :=
  ∀ {k m n : ℕ} {d : ℝ} {p : Fin m → ℝ} {T : Fin m → Tree k},
    0 < k → 0 < n → small d → (∀ w, 0 ≤ p w) → ∑ w, p w = 1 →
    (∀ w, Full (T w) n) →
    d * avg p (fun w => total (baseline d) (baseLoss d) (T w)) ≤ (k : ℝ)/64 →
    (n : ℝ)*d/8 ≤ avg p (fun w => total (baseline d) (baseLoss d) (T w)) ∨
      ∃ i : Fin k, (n : ℝ)*d/2 ≤ avg p (fun w => total (altered d i) (altLoss d i) (T w))

theorem adaptation_barrier : adaptation_barrier_stmt := by
  intro k m n d p T hk hn hd hp hm ht hb
  rcases le_total ((n : ℝ)*d/8) (avg p (fun w => total (baseline d) (baseLoss d) (T w))) with h|h
  · exact Or.inl h
  · exact Or.inr (no_free_fallback hk hn hd hp hm ht le_rfl h hb)

/-- The reference has zero loss if the learner always uses the special arm. -/
def constantTree {k : ℕ} (a : Arm k) : ℕ → Tree k
  | 0 => .leaf
  | n+1 => .node a (constantTree a n) (constantTree a n)

def constant_total_stmt : Prop :=
  ∀ {k} (a : Arm k) (n : ℕ) (μ f : Arm k → ℝ),
    total μ f (constantTree a n) = (n : ℝ)*f a

theorem constant_total : constant_total_stmt := by
  intro k a n μ f
  induction n with
  | zero => simp [constantTree, total]
  | succ n ih =>
    rw [constantTree, total, mix_const, ih, Nat.cast_add, Nat.cast_one]
    ring

def constant_full_stmt : Prop :=
  ∀ {k} (a : Arm k) (n : ℕ), Full (constantTree a n) n ∧
    ∀ (μ : Arm k → ℝ) (b : Arm k),
      total μ (fun z => if z = b then 1 else 0) (constantTree a n) =
        if a = b then (n : ℝ) else 0

theorem constant_full : constant_full_stmt := by
  intro k a n
  constructor
  · induction n with
    | zero => exact Full.stop
    | succ n ih => exact Full.step a ih ih
  · intro μ b
    rw [constant_total]
    by_cases h : a = b <;> simp [h]

def loss_witness_stmt : Prop :=
  ∀ {k} (i : Fin k) (n : ℕ) (d : ℝ),
    total (baseline d) (baseLoss d) (constantTree (k := k) none n) = 0 ∧
    total (altered d i) (altLoss d i) (constantTree none n) = (n : ℝ)*d

theorem loss_witness : loss_witness_stmt := by
  intro k i n d
  rw [constant_total, constant_total, baseLoss, altLoss, (special_pay d i).1, (special_pay d i).2]
  constructor <;> ring

/-! A common feature table for the reference and all alternatives.
Use one special coordinate and r more coordinates for the candidates. -/

abbrev Vec (r : ℕ) := Fin r → ℝ
abbrev Point (r : ℕ) := ℝ × Vec r

def dot {r} (v w : Vec r) : ℝ := ∑ c, v c*w c

def predict {r} (x y : Point r) := x.1*y.1 + dot x.2 y.2

def features {k r} (v : Fin k → Vec r) : Arm k → Point r
  | none => (1, fun _ => 0)
  | some i => (0,v i)

def clean {r} (d : ℝ) : Point r := (d, fun _ => 0)
def tilt {r} (d : ℝ) (w : Vec r) : Point r := (d, fun c => 2*d*w c)

def Close {k r} (X : Arm k → Point r) (μ : Arm k → ℝ) (e : ℝ) :=
  ∃ θ : Point r, ∀ a, |predict (X a) θ - μ a| ≤ e

def Fits {k r} (v : Fin k → Vec r) (ρ : ℝ) : Prop :=
  (∀ i, dot (v i) (v i) = 1) ∧ (∀ i j, i ≠ j → |dot (v i) (v j)| ≤ ρ)

def feature_norm_stmt : Prop :=
  ∀ {k r ρ} {v : Fin k → Vec r}, Fits v ρ →
    ∀ a, predict (features v a) (features v a) = 1

theorem feature_norm : feature_norm_stmt := by
  intro k r ρ v hv a
  cases a with
  | none => simp [features, predict, dot]
  | some i => simp [features, predict, hv.1 i]

def clean_model_stmt : Prop :=
  ∀ {k r} (v : Fin k → Vec r) (d : ℝ), Close (features v) (baseline d) 0

theorem clean_model : clean_model_stmt := by
  intro k r v d
  refine ⟨clean d, ?_⟩
  intro a
  cases a <;> simp [features, predict, clean, baseline, dot]

def off_diagonal_stmt : Prop :=
  ∀ {k r} (v : Fin k → Vec r) (d : ℝ) (i j : Fin k),
    predict (features v (some j)) (tilt d (v i)) = 2*d*dot (v j) (v i)

theorem off_diagonal : off_diagonal_stmt := by
  intro k r v d i j
  simp only [predict, features, tilt, dot, zero_mul, zero_add, mul_sum]
  apply sum_congr rfl
  intro c _
  ring

def tilted_model_stmt : Prop :=
  ∀ {k r d ρ} {v : Fin k → Vec r}, Fits v ρ → 0 ≤ ρ → small d →
    ∀ i, Close (features v) (altered d i) (2*d*ρ)

theorem tilted_model : tilted_model_stmt := by
  intro k r d ρ v hv hρ hd i
  have h : 0 ≤ 2*d := mul_nonneg (by norm_num) hd.1.le
  have hm := mul_nonneg h hρ
  refine ⟨tilt d (v i), ?_⟩
  intro a
  cases a with
  | none =>
    rw [(special_pay d i).2]
    simpa [predict, features, tilt, dot] using hm
  | some j =>
    rw [off_diagonal, (candidate_pay d i j).2]
    by_cases he : j = i
    · subst j
      simpa [hv.1 i] using hm
    · rw [if_neg he, sub_zero, abs_mul, abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_left (hv.2 j i he) h

def hard_alternative_stmt : Prop :=
  ∀ {k m n r} {d B ρ : ℝ} {p : Fin m → ℝ} {T : Fin m → Tree k}
    {v : Fin k → Vec r}, 0 < k → 0 < n → small d → Fits v ρ → 0 ≤ ρ →
    (∀ w, 0 ≤ p w) → ∑ w, p w = 1 → (∀ w, Full (T w) n) →
    avg p (fun w => total (baseline d) (baseLoss d) (T w)) ≤ B →
    B ≤ (n : ℝ)*d/8 → d*B ≤ (k : ℝ)/64 →
    (∀ a, predict (features v a) (features v a) = 1) ∧
    Close (features v) (baseline d) 0 ∧
    ∃ i : Fin k, Close (features v) (altered d i) (2*d*ρ) ∧
      (n : ℝ)*d/2 ≤ avg p (fun w => total (altered d i) (altLoss d i) (T w))

theorem hard_alternative : hard_alternative_stmt := by
  intro k m n r d B ρ p T v hk hn hd hv hρ hp hm ht hb hs he
  obtain ⟨i,h⟩ := no_free_fallback hk hn hd hp hm ht hb hs he
  exact ⟨feature_norm hv, clean_model v d, i, tilted_model hv hρ hd i, h⟩

def zero_features_stmt : Prop :=
  ∀ {k r d}, small d → ∀ i : Fin k,
    Close (features (fun _ => (fun _ => 0 : Vec r))) (altered d i) (2*d)

theorem zero_features : zero_features_stmt := by
  intro k r d hd i
  refine ⟨clean d, ?_⟩
  intro a
  have h := hd.1
  cases a with
  | none =>
    rw [(special_pay d i).2]
    simp [features, predict, clean, dot]
    linarith
  | some j =>
    rw [(candidate_pay d i j).2]
    by_cases he : j = i <;>
      simp [features, predict, clean, dot, he, abs_of_pos (show 0 < 2*d by positivity)]
    linarith

/-- Largest absolute feature is enough in dimension one when the means
are nonnegative. Express a second row as the multiple c of that row. -/
def scalar_choice_stmt : Prop :=
  ∀ {x y c t e : ℝ}, 0 ≤ x → 0 ≤ e → |c| ≤ 1 →
    |t-x| ≤ e → |c*t-y| ≤ e → y-x ≤ 2*e

theorem scalar_choice : scalar_choice_stmt := by
  intro x y c t e hx _ hc ht hy
  have h := mul_le_mul_of_nonneg_right (abs_le.mp hc).2 hx
  have hm : |c*(t-x)| ≤ e := by
    rw [abs_mul]
    exact (mul_le_mul hc ht (abs_nonneg _) zero_le_one).trans_eq (one_mul e)
  linarith only [(abs_le.mp hy).1, (abs_le.mp hm).2, h]

/-! The statistical threshold belongs in the prediction error even
when the excess noise is zero. The factor eight below is attained. -/

def prediction_error_stmt : Prop :=
  ∀ {s t q b z : ℝ}, 0 ≤ z → |s| ≤ b → max (|t|-q) 0 ≤ z →
    |s+t| ≤ q+(b+z)

theorem prediction_error : prediction_error_stmt := by
  intro s t q b z _ hb hz
  have h := (le_max_left (|t|-q) 0).trans hz
  linarith only [abs_add_le s t, hb, h]

def retention_stmt : Prop :=
  ∀ {q w x y px py : ℝ}, w ≤ q → y ≤ x →
    |px-x| ≤ q+w → |py-y| ≤ q+w → py-px ≤ 4*q

theorem retention : retention_stmt := by
  intro q w x y px py hw h hx hy
  linarith only [hw, h, (abs_le.mp hx).1, (abs_le.mp hy).2]

def survivor_stmt : Prop :=
  ∀ {q w x y px py : ℝ}, w ≤ q →
    |px-x| ≤ q+w → |py-y| ≤ q+w → px-py ≤ 4*q → x-y ≤ 8*q

theorem survivor : survivor_stmt := by
  intro q w x y px py hw hx hy h
  linarith only [hw, h, (abs_le.mp hx).1, (abs_le.mp hy).2]

def tight_threshold_stmt : Prop :=
  ∀ {q : ℝ}, 0 < q → 8*q ≤ 1 → ∃ x y px py : ℝ,
    0 ≤ y ∧ x ≤ 1 ∧ |px-x| = q+q ∧ |py-y| = q+q ∧ px-py = 4*q ∧ x-y = 8*q

theorem tight_threshold : tight_threshold_stmt := by
  intro q h hu
  refine ⟨8*q, 0, 6*q, 2*q, le_rfl, hu, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_neg (by linarith : 6*q-8*q < 0)]
    ring
  · rw [abs_of_pos (by linarith : 0 < 2*q-0)]
    ring
  · ring
  · ring

def phase_ratio_stmt : Prop :=
  ∀ {p q a c f : ℝ}, 0 ≤ f → 2*c ≤ a → q^2 = f*a →
    p^2 = 2*f*(a+4*c) → p^2 ≤ 6*q^2

theorem phase_ratio : phase_ratio_stmt := by
  intro p q a c f hf ha hq hp
  linarith only [hq, hp, mul_le_mul_of_nonneg_left ha hf]

def crossing_stmt : Prop :=
  ∀ {p q w g : ℝ}, 0 ≤ q → q < w → p^2 ≤ 6*q^2 → g ≤ 8*p → g ≤ 24*w

theorem crossing : crossing_stmt := by
  intro p q w g hq hw h hg
  have hp : p ≤ 3*q := by
    by_contra hn
    have hc := lt_of_not_ge hn
    have hc' : 0 < p + 3*q := by linarith
    linarith only [mul_pos (sub_pos.mpr hc) hc', h, sq_nonneg q]
  linarith only [hg, hp, hw]

def phase_payment_stmt : Prop :=
  ∀ {p m g q : ℝ}, 0 ≤ p → p ≤ 2*m → 0 ≤ q → g ≤ 8*q → p*g ≤ 16*m*q

theorem phase_payment : phase_payment_stmt := by
  intro p m g q hp hm hq hg
  linarith only [mul_le_mul_of_nonneg_left hg hp, mul_le_mul_of_nonneg_right hm hq]

def dyadic_allowance_stmt : Prop :=
  ∀ {s h b : ℝ}, h ≤ 2*s → 0 ≤ b → 24*b*h ≤ s*(48*b)

theorem dyadic_allowance : dyadic_allowance_stmt := by
  intro s h b hh hb
  linarith only [mul_le_mul_of_nonneg_left hh hb]

/-! Pricing and finite-horizon saturation. -/

def excess_fourth_stmt : Prop :=
  ∀ {a w : ℝ}, 0 < a → 0 ≤ w → max (w-a) 0 ≤ min w (w^4/a^3)

theorem excess_fourth : excess_fourth_stmt := by
  intro a w ha hw
  refine le_min (max_le (by linarith) hw) (max_le ?_ (by positivity))
  by_cases h : w < a
  · exact le_trans (sub_nonpos.mpr h.le) (by positivity)
  · have ha' : a ≤ w := le_of_not_gt h
    have hp := pow_le_pow_left₀ ha.le ha' 3
    apply (le_div_iff₀ (by positivity : 0 < a^3)).2
    linarith only [mul_le_mul_of_nonneg_left hp hw, pow_nonneg ha.le 4]

def no_extra_charge_stmt : Prop :=
  ∀ {K n B : ℝ}, 0 < B → 0 ≤ n → B ≤ K → n ≤ K*n/B

theorem no_extra_charge : no_extra_charge_stmt := by
  intro K n B hb hn hk
  apply (le_div_iff₀ hb).2
  linarith only [mul_le_mul_of_nonneg_right hk hn]

def balanced_price_stmt : Prop :=
  ∀ {K n B : ℝ}, 0 < B → B^2 ≤ K*n → B ≤ K*n/B

theorem balanced_price : balanced_price_stmt := by
  intro K n B h hb
  exact (le_div_iff₀ h).2 (by linarith only [hb])

def literal_fee_stmt : Prop :=
  ∀ {K B : ℝ}, 0 < K → 0 < B → K * (1+3/(2*(K/B))) = K + 3*B/2

theorem literal_fee : literal_fee_stmt := by
  intro K B hk hb
  field_simp

def structured_fee_stmt : Prop :=
  ∀ {n B : ℝ}, 0 < n → 0 < B → ∀ a : ℝ, 1+a+3/(2*(B/n)) = 1+a+3*n/(2*B)

theorem structured_fee : structured_fee_stmt := by
  intro n B hn hb a
  field_simp

def fallback_terms_stmt : Prop :=
  ∀ {K n B : ℝ}, 1 ≤ K → 0 ≤ n → 0 < B → K ≤ B → B^2 ≤ K*n →
    3*K*n/(2*B) + K + 3*n/(2*B) + 3*B/2 ≤ 6*(K*n/B)

theorem fallback_terms : fallback_terms_stmt := by
  intro K n B hk hn hb hkb h
  have hs := mul_le_mul_of_nonneg_right hkb hb.le
  have ht := mul_le_mul_of_nonneg_right hk hn
  have hp := mul_pos (by linarith : 0 < K) hb
  field_simp
  linarith only [hs, ht, h, hp, mul_nonneg (by linarith : 0 ≤ K) hn]

def both_comparisons_stmt : Prop :=
  ∀ {R n s B e K : ℝ}, 0 ≤ B →
    R ≤ n → R ≤ s + 4*B + e → R ≤ s + 6*(K*n/B) →
    R ≤ min n (s + 4*B + min e (6*(K*n/B)))

theorem both_comparisons : both_comparisons_stmt := by
  intro R n s B e K hb h ha hf
  refine le_min h ?_
  rcases le_total e (6*(K*n/B)) with he|he
  · rw [min_eq_left he]
    exact ha
  · rw [min_eq_right he]
    linarith only [hf, hb]

def multiplier_alternatives_stmt : Prop :=
  ∀ {q A H n c : ℝ}, 0 < q → 0 < A → 0 < H →
    c * min n (H^2/(q*A)) ≤ q*H → c*n ≤ q*H ∨ c*H ≤ q^2*A

theorem multiplier_alternatives : multiplier_alternatives_stmt := by
  intro q A H n c hq ha hh h
  rcases le_total n (H^2/(q*A)) with he|he
  · rw [min_eq_left he] at h
    exact Or.inl h
  · right
    rw [min_eq_right he, ← mul_div_assoc, div_le_iff₀ (mul_pos hq ha)] at h
    apply le_of_mul_le_mul_left _ hh
    linarith only [h]

def balanced_ratio_stmt : Prop :=
  ∀ {B A H : ℝ}, 0 < A → 0 < B → B^2 = A*H → B/A = H/B

theorem balanced_ratio : balanced_ratio_stmt := by
  intro B A H ha hb h
  exact (div_eq_div_iff ha.ne' hb.ne').2 (by linarith only [h])

/-! A disjoint set of tests on one reference distribution.
The hypothesis on x and y is the squared Pinsker estimate from (3). -/

def unit_toll_stmt : Prop :=
  ∀ {n d B x y : ℝ}, 0 < n → 0 < d → 0 < B → d*n = 4*B → n ≤ B^2 →
    3*n/4 ≤ y → (y-x)^2 ≤ n^2*d^2*x → n/(64*B) ≤ d*x

theorem unit_toll : unit_toll_stmt := by
  intro n d B x y hn _ hb hgap hB hy hs
  have hdx : 1 ≤ 16*d^2*x := by
    rcases le_total (n/2) x with he|he
    · have h := mul_le_mul_of_nonneg_left he (sq_nonneg d)
      have hh : n ≤ d^2*n^2 := by
        have heq := congrArg (fun z : ℝ => z^2) hgap
        linarith only [heq, hB, hn]
      apply le_of_mul_le_mul_left _ hn
      linarith only [mul_le_mul_of_nonneg_left h hn.le, hh, hn]
    · have h := mul_self_le_mul_self (by linarith : 0 ≤ n/4) (by linarith : n/4 ≤ y-x)
      apply le_of_mul_le_mul_left _ (pow_pos hn 2)
      linarith only [h, hs]
  apply (div_le_iff₀ (by positivity : 0 < 64*B)).2
  linarith only [mul_le_mul_of_nonneg_left hdx hn.le,
    congrArg (fun z : ℝ => 16*d*x*z) hgap]

def add_tolls_stmt : Prop :=
  ∀ {m : ℕ} {n R : ℝ} (d B x y : Fin m → ℝ),
    0 < n → (∀ i, 0 < d i) → (∀ i, 0 < B i) →
    (∀ i, d i*n = 4*B i) → (∀ i, n ≤ (B i)^2) →
    (∀ i, 3*n/4 ≤ y i) → (∀ i, (y i-x i)^2 ≤ n^2*(d i)^2*x i) →
    ∑ i, d i*x i ≤ R → ∑ i, n/(64*B i) ≤ R

theorem add_tolls : add_tolls_stmt := by
  intro m n R d B x y hn hd hb he hB hy hs hr
  exact le_trans (sum_le_sum fun i _ =>
    unit_toll hn (hd i) (hb i) (he i) (hB i) (hy i) (hs i)) hr

def coherence_radius_stmt : Prop :=
  ∀ {d n B e ρ : ℝ}, 0 < n → d*n = 4*B → 8*ρ*B ≤ n*e → 2*d*ρ ≤ e

theorem coherence_radius : coherence_radius_stmt := by
  intro d n B e ρ hn hg hr
  apply le_of_mul_le_mul_left _ hn
  linarith only [hr, congrArg (fun z : ℝ => 2*ρ*z) hg]

end

end FixedFeatures

-- Public statement comparisons and dependency reports.
example : FixedFeatures.advance_stmt := FixedFeatures.advance
#print axioms FixedFeatures.advance
example : FixedFeatures.calls_mono_stmt := FixedFeatures.calls_mono
#print axioms FixedFeatures.calls_mono
example : FixedFeatures.total_calls_stmt := FixedFeatures.total_calls
#print axioms FixedFeatures.total_calls
example : FixedFeatures.picked_once_stmt := FixedFeatures.picked_once
#print axioms FixedFeatures.picked_once
example : FixedFeatures.unchanged_stmt := FixedFeatures.unchanged
#print axioms FixedFeatures.unchanged
example : FixedFeatures.slope_nonneg_stmt := FixedFeatures.slope_nonneg
#print axioms FixedFeatures.slope_nonneg
example : FixedFeatures.allowance_one_stmt := FixedFeatures.allowance_one
#print axioms FixedFeatures.allowance_one
example : FixedFeatures.score_floor_stmt := FixedFeatures.score_floor
#print axioms FixedFeatures.score_floor
example : FixedFeatures.competitive_score_stmt := FixedFeatures.competitive_score
#print axioms FixedFeatures.competitive_score
example : FixedFeatures.before_call_stmt := FixedFeatures.before_call
#print axioms FixedFeatures.before_call
example : FixedFeatures.after_call_stmt := FixedFeatures.after_call
#print axioms FixedFeatures.after_call
example : FixedFeatures.option_loss_stmt := FixedFeatures.option_loss
#print axioms FixedFeatures.option_loss
example : FixedFeatures.comparator_loss_stmt := FixedFeatures.comparator_loss
#print axioms FixedFeatures.comparator_loss
example : FixedFeatures.component_bound_stmt := FixedFeatures.component_bound
#print axioms FixedFeatures.component_bound
example : FixedFeatures.master_bound_stmt := FixedFeatures.master_bound
#print axioms FixedFeatures.master_bound
example : FixedFeatures.avg_mono_stmt := FixedFeatures.avg_mono
#print axioms FixedFeatures.avg_mono
example : FixedFeatures.avg_add_stmt := FixedFeatures.avg_add
#print axioms FixedFeatures.avg_add
example : FixedFeatures.avg_const_stmt := FixedFeatures.avg_const
#print axioms FixedFeatures.avg_const
example : FixedFeatures.avg_scale_stmt := FixedFeatures.avg_scale
#print axioms FixedFeatures.avg_scale
example : FixedFeatures.avg_sum_stmt := FixedFeatures.avg_sum
#print axioms FixedFeatures.avg_sum
example : FixedFeatures.mean_fee_stmt := FixedFeatures.mean_fee
#print axioms FixedFeatures.mean_fee
example : FixedFeatures.averaged_master_stmt := FixedFeatures.averaged_master
#print axioms FixedFeatures.averaged_master
example : FixedFeatures.trial_envelope_stmt := FixedFeatures.trial_envelope
#print axioms FixedFeatures.trial_envelope
example : FixedFeatures.trial_paid_stmt := FixedFeatures.trial_paid
#print axioms FixedFeatures.trial_paid
example : FixedFeatures.mix_const_stmt := FixedFeatures.mix_const
#print axioms FixedFeatures.mix_const
example : FixedFeatures.mix_shift_stmt := FixedFeatures.mix_shift
#print axioms FixedFeatures.mix_shift
example : FixedFeatures.mix_mono_stmt := FixedFeatures.mix_mono
#print axioms FixedFeatures.mix_mono
example : FixedFeatures.mix_box_stmt := FixedFeatures.mix_box
#print axioms FixedFeatures.mix_box
example : FixedFeatures.log_plane_stmt := FixedFeatures.log_plane
#print axioms FixedFeatures.log_plane
example : FixedFeatures.potential_lower_stmt := FixedFeatures.potential_lower
#print axioms FixedFeatures.potential_lower
example : FixedFeatures.potential_upper_stmt := FixedFeatures.potential_upper
#print axioms FixedFeatures.potential_upper
example : FixedFeatures.branch_log_stmt := FixedFeatures.branch_log
#print axioms FixedFeatures.branch_log
example : FixedFeatures.shifted_log_sum_stmt := FixedFeatures.shifted_log_sum
#print axioms FixedFeatures.shifted_log_sum
example : FixedFeatures.potential_step_stmt := FixedFeatures.potential_step
#print axioms FixedFeatures.potential_step
example : FixedFeatures.kl_quadratic_stmt := FixedFeatures.kl_quadratic
#print axioms FixedFeatures.kl_quadratic
example : FixedFeatures.kl_zero_stmt := FixedFeatures.kl_zero
#print axioms FixedFeatures.kl_zero
example : FixedFeatures.bit_kl_stmt := FixedFeatures.bit_kl
#print axioms FixedFeatures.bit_kl
example : FixedFeatures.hit_values_stmt := FixedFeatures.hit_values
#print axioms FixedFeatures.hit_values
example : FixedFeatures.hit_box_stmt := FixedFeatures.hit_box
#print axioms FixedFeatures.hit_box
example : FixedFeatures.special_pay_stmt := FixedFeatures.special_pay
#print axioms FixedFeatures.special_pay
example : FixedFeatures.candidate_pay_stmt := FixedFeatures.candidate_pay
#print axioms FixedFeatures.candidate_pay
example : FixedFeatures.pay_range_stmt := FixedFeatures.pay_range
#print axioms FixedFeatures.pay_range
example : FixedFeatures.prob_range_stmt := FixedFeatures.prob_range
#print axioms FixedFeatures.prob_range
example : FixedFeatures.binary_mean_stmt := FixedFeatures.binary_mean
#print axioms FixedFeatures.binary_mean
example : FixedFeatures.cost_of_change_stmt := FixedFeatures.cost_of_change
#print axioms FixedFeatures.cost_of_change
example : FixedFeatures.two_boxes_stmt := FixedFeatures.two_boxes
#print axioms FixedFeatures.two_boxes
example : FixedFeatures.tree_range_stmt := FixedFeatures.tree_range
#print axioms FixedFeatures.tree_range
example : FixedFeatures.tree_mono_stmt := FixedFeatures.tree_mono
#print axioms FixedFeatures.tree_mono
example : FixedFeatures.score_combine_stmt := FixedFeatures.score_combine
#print axioms FixedFeatures.score_combine
example : FixedFeatures.fork_test_stmt := FixedFeatures.fork_test
#print axioms FixedFeatures.fork_test
example : FixedFeatures.shifted_count_stmt := FixedFeatures.shifted_count
#print axioms FixedFeatures.shifted_count
example : FixedFeatures.count_comparison_stmt := FixedFeatures.count_comparison
#print axioms FixedFeatures.count_comparison
example : FixedFeatures.disjoint_stmt := FixedFeatures.disjoint
#print axioms FixedFeatures.disjoint
example : FixedFeatures.missed_gap_stmt := FixedFeatures.missed_gap
#print axioms FixedFeatures.missed_gap
example : FixedFeatures.total_scale_stmt := FixedFeatures.total_scale
#print axioms FixedFeatures.total_scale
example : FixedFeatures.tree_sum_stmt := FixedFeatures.tree_sum
#print axioms FixedFeatures.tree_sum
example : FixedFeatures.complement_total_stmt := FixedFeatures.complement_total
#print axioms FixedFeatures.complement_total
example : FixedFeatures.reference_loss_stmt := FixedFeatures.reference_loss
#print axioms FixedFeatures.reference_loss
example : FixedFeatures.alternative_loss_stmt := FixedFeatures.alternative_loss
#print axioms FixedFeatures.alternative_loss
example : FixedFeatures.reference_average_stmt := FixedFeatures.reference_average
#print axioms FixedFeatures.reference_average
example : FixedFeatures.tested_average_stmt := FixedFeatures.tested_average
#print axioms FixedFeatures.tested_average
example : FixedFeatures.alternative_average_stmt := FixedFeatures.alternative_average
#print axioms FixedFeatures.alternative_average
example : FixedFeatures.small_coordinate_stmt := FixedFeatures.small_coordinate
#print axioms FixedFeatures.small_coordinate
example : FixedFeatures.half_pulls_stmt := FixedFeatures.half_pulls
#print axioms FixedFeatures.half_pulls
example : FixedFeatures.no_free_fallback_stmt := FixedFeatures.no_free_fallback
#print axioms FixedFeatures.no_free_fallback
example : FixedFeatures.adaptation_barrier_stmt := FixedFeatures.adaptation_barrier
#print axioms FixedFeatures.adaptation_barrier
example : FixedFeatures.constant_total_stmt := FixedFeatures.constant_total
#print axioms FixedFeatures.constant_total
example : FixedFeatures.constant_full_stmt := FixedFeatures.constant_full
#print axioms FixedFeatures.constant_full
example : FixedFeatures.loss_witness_stmt := FixedFeatures.loss_witness
#print axioms FixedFeatures.loss_witness
example : FixedFeatures.feature_norm_stmt := FixedFeatures.feature_norm
#print axioms FixedFeatures.feature_norm
example : FixedFeatures.clean_model_stmt := FixedFeatures.clean_model
#print axioms FixedFeatures.clean_model
example : FixedFeatures.off_diagonal_stmt := FixedFeatures.off_diagonal
#print axioms FixedFeatures.off_diagonal
example : FixedFeatures.tilted_model_stmt := FixedFeatures.tilted_model
#print axioms FixedFeatures.tilted_model
example : FixedFeatures.hard_alternative_stmt := FixedFeatures.hard_alternative
#print axioms FixedFeatures.hard_alternative
example : FixedFeatures.zero_features_stmt := FixedFeatures.zero_features
#print axioms FixedFeatures.zero_features
example : FixedFeatures.scalar_choice_stmt := FixedFeatures.scalar_choice
#print axioms FixedFeatures.scalar_choice
example : FixedFeatures.prediction_error_stmt := FixedFeatures.prediction_error
#print axioms FixedFeatures.prediction_error
example : FixedFeatures.retention_stmt := FixedFeatures.retention
#print axioms FixedFeatures.retention
example : FixedFeatures.survivor_stmt := FixedFeatures.survivor
#print axioms FixedFeatures.survivor
example : FixedFeatures.tight_threshold_stmt := FixedFeatures.tight_threshold
#print axioms FixedFeatures.tight_threshold
example : FixedFeatures.phase_ratio_stmt := FixedFeatures.phase_ratio
#print axioms FixedFeatures.phase_ratio
example : FixedFeatures.crossing_stmt := FixedFeatures.crossing
#print axioms FixedFeatures.crossing
example : FixedFeatures.phase_payment_stmt := FixedFeatures.phase_payment
#print axioms FixedFeatures.phase_payment
example : FixedFeatures.dyadic_allowance_stmt := FixedFeatures.dyadic_allowance
#print axioms FixedFeatures.dyadic_allowance
example : FixedFeatures.excess_fourth_stmt := FixedFeatures.excess_fourth
#print axioms FixedFeatures.excess_fourth
example : FixedFeatures.no_extra_charge_stmt := FixedFeatures.no_extra_charge
#print axioms FixedFeatures.no_extra_charge
example : FixedFeatures.balanced_price_stmt := FixedFeatures.balanced_price
#print axioms FixedFeatures.balanced_price
example : FixedFeatures.literal_fee_stmt := FixedFeatures.literal_fee
#print axioms FixedFeatures.literal_fee
example : FixedFeatures.structured_fee_stmt := FixedFeatures.structured_fee
#print axioms FixedFeatures.structured_fee
example : FixedFeatures.fallback_terms_stmt := FixedFeatures.fallback_terms
#print axioms FixedFeatures.fallback_terms
example : FixedFeatures.both_comparisons_stmt := FixedFeatures.both_comparisons
#print axioms FixedFeatures.both_comparisons
example : FixedFeatures.multiplier_alternatives_stmt := FixedFeatures.multiplier_alternatives
#print axioms FixedFeatures.multiplier_alternatives
example : FixedFeatures.balanced_ratio_stmt := FixedFeatures.balanced_ratio
#print axioms FixedFeatures.balanced_ratio
example : FixedFeatures.unit_toll_stmt := FixedFeatures.unit_toll
#print axioms FixedFeatures.unit_toll
example : FixedFeatures.add_tolls_stmt := FixedFeatures.add_tolls
#print axioms FixedFeatures.add_tolls
example : FixedFeatures.coherence_radius_stmt := FixedFeatures.coherence_radius
#print axioms FixedFeatures.coherence_radius

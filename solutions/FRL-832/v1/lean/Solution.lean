import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push


/-!
# Noisy zero-sum matrix games

Section 1 works with the two individual deviations in the proposed answer.
All tests are stated for arbitrary finite types of actions. Both coordinates
use the same row convention, with the negative transpose for the second.

The statements concern the cost functional, information designs and the
sampling arguments. A separate direct lower bound integrates the conditional
losses of adaptive query trees against an arbitrary law of the internal seed.
The general stochastic results are proved in the manuscript.
-/

open Finset
open scoped Classical

namespace MatrixGames
noncomputable section

structure Mix (I : Type) [Fintype I] where
  p : I → ℝ
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

abbrev Game (I J : Type) := I → J → ℝ

section
variable {I J : Type} [Fintype I] [Fintype J]

def opp (A : Game I J) : Game J I := fun j i => -A i j

def against (A : Game I J) (y : Mix J) (i : I) : ℝ := ∑ j, y.p j * A i j

def pay (A : Game I J) (x : Mix I) (y : Mix J) : ℝ := ∑ i, x.p i * against A y i

def slack (e : ℝ) (A : Game I J) (x : Mix I) (y : Mix J) (i : I) : ℝ :=
  e + pay A x y - against A y i

def Inside (e : ℝ) (A : Game I J) (x : Mix I) (y : Mix J) : Prop :=
  (∀ i, 0 < slack e A x y i) ∧ ∀ j, 0 < slack e (opp A) y x j

def penalty (e : ℝ) (A : Game I J) (x : Mix I) (y : Mix J) : ℝ :=
  ∑ i, ((1 - x.p i) / slack e A x y i)^2

def D (e : ℝ) (A : Game I J) (x : Mix I) (y : Mix J) : ℝ :=
  penalty e A x y + penalty e (opp A) y x

def seen (x : Mix I) (y : Mix J) (i : I) (j : J) : ℝ :=
  if x.p i ≠ 0 ∨ y.p j ≠ 0 then 1 else 0

def S (x : Mix I) (y : Mix J) : ℝ := ∑ i, ∑ j, seen x y i j

def price (e L : ℝ) (A : Game I J) (x : Mix I) (y : Mix J) : ℝ :=
  S x y + L * D e A x y

def prices (e L : ℝ) (A : Game I J) : Set ℝ :=
  {t | ∃ x : Mix I, ∃ y : Mix J, Inside e A x y ∧ t = price e L A x y}

def profile (e L : ℝ) (A : Game I J) := sInf (prices e L A)

def point (i : I) : Mix I where
  p r := if r = i then 1 else 0
  nn _ := by split <;> norm_num
  total := by simp

def le_one_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (x : Mix I) (i : I), x.p i ≤ 1

theorem le_one : le_one_stmt := by
  intro I _ x i
  exact (single_le_sum (s := univ) (f := x.p) (fun j _ => x.nn j) (mem_univ i)).trans_eq x.total

def point_pay_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Game I J) i y,
    pay A (point i) y = against A y i

theorem point_pay : point_pay_stmt := by
  intro I J _ _ A i y
  simp [pay, point]

def pure_against_stmt : Prop :=
  ∀ {I J : Type} [Fintype J] (A : Game I J) j i,
    against A (point j) i = A i j

theorem pure_against : pure_against_stmt := by
  intro I J _ A j i
  simp [against, point]

def flip_pay_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Game I J) x y,
    pay (opp A) y x = - pay A x y

theorem flip_pay : flip_pay_stmt := by
  intro I J _ _ A x y
  unfold pay against opp
  simp only [mul_sum, ← sum_neg_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def nonnegative_costs_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (e : ℝ) (A : Game I J) x y,
    0 ≤ S x y ∧ 0 ≤ penalty e A x y ∧ 0 ≤ penalty e (opp A) y x ∧ 0 ≤ D e A x y

theorem nonnegative_costs : nonnegative_costs_stmt := by
  intro I J _ _ e A x y
  have h : 0 ≤ penalty e A x y := sum_nonneg fun _ _ => sq_nonneg _
  have g : 0 ≤ penalty e (opp A) y x := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_,h,g,add_nonneg h g⟩
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold seen; split <;> norm_num

def bounded_prices_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (e L : ℝ) (A : Game I J), 0 ≤ L →
    BddBelow (prices e L A)

theorem bounded_prices : bounded_prices_stmt := by
  intro I J _ _ e L A h
  use 0
  rintro _ ⟨x,y,_,rfl⟩
  obtain ⟨s,_,_,d⟩ := nonnegative_costs e A x y
  exact add_nonneg s (mul_nonneg h d)

def profile_upper_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {e L : ℝ} {A : Game I J} {x y},
    0 ≤ L → Inside e A x y → profile e L A ≤ price e L A x y

theorem profile_upper : profile_upper_stmt := by
  intro I J _ _ e L A x y h z
  exact csInf_le (bounded_prices e L A h) ⟨x,y,z,rfl⟩

def seen_bounds_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (x : Mix I) (y : Mix J),
    Fintype.card I * (∑ j, if y.p j = 0 then (0:ℝ) else 1) ≤ S x y ∧
    S x y ≤ (Fintype.card I : ℝ) * Fintype.card J

theorem seen_bounds : seen_bounds_stmt := by
  intro I J _ _ x y
  constructor
  · calc
      _ = ∑ _i : I, ∑ j, if y.p j = 0 then (0:ℝ) else 1 := by simp
      _ ≤ S x y := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        by_cases hj : y.p j = 0
        · simp only [hj, if_true]
          unfold seen
          split <;> norm_num
        simp [seen, hj]
  calc
    S x y ≤ ∑ _i : I, ∑ _j : J, (1:ℝ) := by
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by unfold seen; split <;> norm_num
    _ = _ := by simp

end

/-! ## Payoff coefficients and support -/

def unit (I : Type) (i r : I) : ℝ := if r = i then 1 else 0

section
variable {I J : Type} [Fintype I] [Fintype J]

def coeff (x : Mix I) (y : Mix J) (i r : I) (j : J) : ℝ :=
  (unit I i r - x.p r) * y.p j

def normOne (c : Game I J) : ℝ := ∑ i, ∑ j, |c i j|

def score (c A : Game I J) : ℝ := ∑ i, ∑ j, c i j * A i j

def score_gain_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Game I J) x y i,
    score (coeff x y i) A = against A y i - pay A x y

theorem score_gain : score_gain_stmt := by
  intro I J _ _ A x y i
  calc
    score (coeff x y i) A = ∑ r, (unit I i r - x.p r) * against A y r := by
      unfold score coeff against
      simp only [mul_sum, mul_assoc]
    _ = _ := by simp [sub_mul, sum_sub_distrib, unit, pay]

def one_sided_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (x : Mix I) i r,
    |unit I i r - x.p r| = x.p r + unit I i r * (1 - 2*x.p i)

theorem one_sided : one_sided_stmt := by
  intro I _ x i r
  by_cases h : r = i
  · subst r
    rw [show unit I i i = 1 by simp [unit], abs_of_nonneg (sub_nonneg.mpr (le_one x i))]
    ring
  simp [unit, h, abs_of_nonneg (x.nn r)]

def gain_norm_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (x : Mix I) (y : Mix J) i,
    normOne (coeff x y i) = 2 * (1 - x.p i)

theorem gain_norm : gain_norm_stmt := by
  intro I J _ _ x y i
  have h (r : I) : (∑ j, |coeff x y i r j|) = |unit I i r - x.p r| := by
    unfold coeff
    simp only [abs_mul, abs_of_nonneg (y.nn _), ← mul_sum, y.total, mul_one]
  simp only [normOne, h, one_sided x i, sum_add_distrib, x.total]
  simp [unit]
  ring

def gain_center_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (x : Mix I) (y : Mix J) i,
    (∑ j, coeff x y i i j) = 1 - x.p i

theorem gain_center : gain_center_stmt := by
  intro I J _ _ x y i
  simp [coeff, ← mul_sum, y.total, unit]

def covered_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (x : Mix I) (y : Mix J) r j,
    (∃ i, coeff x y i r j ≠ 0) → y.p j ≠ 0

theorem covered : covered_stmt := by
  rintro I J _ _ x y r j ⟨i,h⟩ hj
  exact h (by simp [coeff, hj])

def exposed_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nontrivial I]
    (x : Mix I) (y : Mix J) r j, y.p j ≠ 0 → ∃ i, coeff x y i r j ≠ 0

theorem exposed : exposed_stmt := by
  intro I J _ _ _ x y r j hj
  by_cases h : x.p r = 0
  · exact ⟨r, by simp [coeff, unit, h, hj]⟩
  obtain ⟨i,hi⟩ := exists_ne r
  exact ⟨i, by simp [coeff, unit, Ne.symm hi, h, hj]⟩

def influence_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nontrivial I] [Nontrivial J]
    (x : Mix I) (y : Mix J) r j,
    seen x y r j = 1 ↔ (∃ b, coeff y x b j r ≠ 0) ∨ (∃ a, coeff x y a r j ≠ 0)

theorem influence : influence_stmt := by
  intro I J _ _ _ _ x y r j
  have e : (seen x y r j = 1) ↔ (x.p r ≠ 0 ∨ y.p j ≠ 0) := by
    by_cases h : x.p r = 0 <;> simp [seen, h]
  exact e.trans (or_congr ⟨exposed y x j r, covered y x j r⟩
    ⟨exposed x y r j, covered x y r j⟩)

def shifted (A : Game I J) (f : I → ℝ) (g : J → ℝ) : Game I J :=
  fun i j => A i j + f i - g j

def shift_answer_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Game I J) f g (y : Mix J) i,
    against (shifted A f g) y i = against A y i + f i - ∑ j, y.p j * g j

theorem shift_answer : shift_answer_stmt := by
  intro I J _ _ A f g y i
  simp only [against, shifted, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, y.total, one_mul]

def shift_slack_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Game I J) e f g x y i,
    slack e (shifted A f g) x y i =
    slack e A x y i - f i + ∑ r, x.p r * f r

theorem shift_slack : shift_slack_stmt := by
  intro I J _ _ A e f g x y i
  simp only [slack, pay, shift_answer A f g y, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, x.total, one_mul]
  ring

def shift_other_stmt : Prop :=
  ∀ {I J : Type} (A : Game I J) f g,
    opp (shifted A f g) = shifted (opp A) g f

theorem shift_other : shift_other_stmt := by
  intro I J A f g
  funext j i
  unfold opp shifted
  ring

end

/-! ## A family with changing optimal certificates -/

abbrev Rows (k : ℕ) := Option (Fin k × Fin k)
abbrev Cols (k : ℕ) := Option (Fin k)

def arena (k : ℕ) : Game (Rows k) (Cols k)
  | none, none => 0
  | none, some _ => 1
  | some r, j => -1 - (k : ℝ)^2 * unit (Cols k) (some r.1) j

def anchor (k : ℕ) : Mix (Rows k) := point none
def sharp (k : ℕ) : Mix (Cols k) := point none

def spread (k : ℕ) (hk : 2 ≤ k) : Mix (Cols k) where
  p j := match j with
    | none => 7/8
    | some _ => 1/(8*(k:ℝ))
  nn j := by cases j <;> positivity
  total := by
    have h : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [Fintype.sum_option]
    simp
    field_simp
    ring

def strict_origin_stmt : Prop :=
  ∀ k, arena k none none = 0 ∧
    (∀ i : Fin k × Fin k, arena k (some i) none < arena k none none) ∧
    ∀ j : Fin k, arena k none none < arena k none (some j)

theorem strict_origin : strict_origin_stmt := by
  intro k
  simp [arena, unit]

def other_mass_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (x : Mix (Option I)),
    (∑ i, x.p (some i)) = 1 - x.p none

theorem other_mass : other_mass_stmt := by
  intro I _ x
  have h := x.total
  rw [Fintype.sum_option] at h
  linarith only [h]

def first_payoff_stmt : Prop :=
  ∀ {k} (y : Mix (Cols k)), against (arena k) y none = 1 - y.p none

theorem first_payoff : first_payoff_stmt := by
  intro k y
  rw [against, Fintype.sum_option]
  simpa [arena] using other_mass y

def group_payoff_stmt : Prop :=
  ∀ {k} (y : Mix (Cols k)) (r : Fin k × Fin k),
    against (arena k) y (some r) = -1 - (k:ℝ)^2 * y.p (some r.1)

theorem group_payoff : group_payoff_stmt := by
  intro k y r
  unfold against
  simp only [arena, mul_sub, sum_sub_distrib, ← sum_mul, y.total, one_mul]
  simp [unit, mul_comm]

def opt_column_stmt : Prop :=
  ∀ {k} (x : Mix (Rows k)), against (opp (arena k)) x none = 1 - x.p none

theorem opt_column : opt_column_stmt := by
  intro k x
  rw [against, Fintype.sum_option]
  simpa [arena, opp, unit] using other_mass x

def column_floor_stmt : Prop :=
  ∀ {k} (x : Mix (Rows k)) j, -1 ≤ against (opp (arena k)) x (some j)

theorem column_floor : column_floor_stmt := by
  intro k x j
  calc
    -1 = ∑ i, x.p i * (-1) := by simp [x.total]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (x.nn _)
      cases i with
      | none => simp [opp, arena]
      | some i =>
        have h : 0 ≤ (k:ℝ)^2 * unit (Cols k) (some i.1) (some j) := by
          unfold unit
          split <;> positivity
        simp only [opp, arena]
        linarith only [h]

def envelope_stmt : Prop :=
  ∀ {k} {x : Mix (Rows k)} {y : Mix (Cols k)},
    Inside (1/4) (arena k) x y →
    -(1/4) ≤ pay (arena k) x y ∧ pay (arena k) x y ≤ 1/4 ∧
    1/2 ≤ y.p none ∧ ∀ j, y.p (some j) ≤ 1/2

theorem envelope : envelope_stmt := by
  intro k x y z
  have h := z.1 none
  have g := z.2 none
  rw [slack, first_payoff] at h
  rw [slack, opt_column, flip_pay] at g
  have a := le_one x none
  have b := le_one y none
  refine ⟨by linarith only [h,b],by linarith only [g,a],by linarith only [g,h,a],?_⟩
  intro j
  have t : y.p (some j) ≤ ∑ l, y.p (some l) :=
    single_le_sum (f := fun l => y.p (some l)) (fun _ _ => y.nn _) (mem_univ j)
  rw [other_mass] at t
  linarith only [g,h,a,t]

def anchor_pay_stmt : Prop :=
  ∀ {k} (y : Mix (Cols k)), pay (arena k) (anchor k) y = 1 - y.p none

theorem anchor_pay : anchor_pay_stmt := by
  intro k y
  rw [anchor, point_pay, first_payoff]

def anchor_slacks_stmt : Prop :=
  ∀ {k} (y : Mix (Cols k)),
    slack (1/4) (arena k) (anchor k) y none = 1/4 ∧
    (∀ r : Fin k × Fin k, slack (1/4) (arena k) (anchor k) y (some r) =
      9/4 - y.p none + (k:ℝ)^2 * y.p (some r.1)) ∧
    slack (1/4) (opp (arena k)) y (anchor k) none = y.p none - 3/4 ∧
    ∀ j, slack (1/4) (opp (arena k)) y (anchor k) (some j) = y.p none + 1/4

theorem anchor_slacks : anchor_slacks_stmt := by
  intro k y
  simp only [slack, flip_pay (arena k) (anchor k) y, anchor_pay y, first_payoff y, group_payoff y]
  simp only [anchor, pure_against (opp (arena k)) none, opp, arena]
  refine ⟨by ring,?_,by ring,?_⟩
  · intro r
    ring
  intro j
  ring

def anchor_valid_stmt : Prop :=
  ∀ {k} (y : Mix (Cols k)), 3/4 < y.p none → Inside (1/4) (arena k) (anchor k) y

theorem anchor_valid : anchor_valid_stmt := by
  intro k y h
  obtain ⟨a,b,c,d⟩ := anchor_slacks y
  constructor
  · rintro (_ | r)
    · rw [a]; norm_num
    rw [b]
    exact add_pos_of_pos_of_nonneg (by linarith only [le_one y none])
      (mul_nonneg (sq_nonneg _) (y.nn _))
  rintro (_ | j)
  · rw [c]
    exact sub_pos.mpr h
  rw [d]
  linarith only [h]

def mass (z : ℝ) : ℝ := if z = 0 then 0 else 1

def breadth {k} (y : Mix (Cols k)) := ∑ j, mass (y.p (some j))

def breadth_cost_stmt : Prop :=
  ∀ {k} (x : Mix (Rows k)) (y : Mix (Cols k)), (k:ℝ)^2 * breadth y ≤ S x y

theorem breadth_cost : breadth_cost_stmt := by
  intro k x y
  have t := (seen_bounds x y).1
  change _ * (∑ j, mass (y.p j)) ≤ _ at t
  rw [Fintype.sum_option] at t
  have z (a : ℝ) : 0 ≤ mass a := by unfold mass; split <;> norm_num
  apply le_trans _ t
  apply mul_le_mul
  · simp [Rows, sq]
  · exact le_add_of_nonneg_left (z _)
  · exact sum_nonneg fun j _ => z _
  · positivity

def slack_below_stmt : Prop :=
  ∀ {a t : ℝ}, 0 < t → t ≤ 3/2 → a^2 ≤ (9/4) * (a/t)^2

theorem slack_below : slack_below_stmt := by
  intro a t h l
  have g : t^2 ≤ 9/4 := by nlinarith only [h,l]
  calc
    a^2 = t^2 * (a/t)^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right g (sq_nonneg _)

def missing_tax_stmt : Prop :=
  ∀ {k} {x : Mix (Rows k)} {y : Mix (Cols k)}, Inside (1/4) (arena k) x y →
    ∀ r : Fin k × Fin k, (3/4) * (1 - mass (y.p (some r.1))) ≤
      x.p (some r) + (9/4) *
        ((1 - x.p (some r)) / slack (1/4) (arena k) x y (some r))^2

theorem missing_tax : missing_tax_stmt := by
  intro k x y z r
  by_cases g : y.p (some r.1) = 0
  · have h : slack (1/4) (arena k) x y (some r) ≤ 3/2 := by
      rw [slack, group_payoff, g]
      linarith only [(envelope z).2.1]
    have b := slack_below (a := 1 - x.p (some r)) (z.1 _) h
    simp only [mass, g, if_true]
    nlinarith only [b, sq_nonneg (x.p (some r) - 1/2)]
  simp only [mass, if_neg g, sub_self, mul_zero]
  exact add_nonneg (x.nn _) (by positivity)

def missing_cost_stmt : Prop :=
  ∀ {k} {x : Mix (Rows k)} {y : Mix (Cols k)}, Inside (1/4) (arena k) x y →
    (3/4) * (k:ℝ) * (k - breadth y) ≤ 1 + (9/4) * D (1/4) (arena k) x y

theorem missing_cost : missing_cost_stmt := by
  intro k x y z
  have a : (∑ r : Fin k × Fin k, (3/4:ℝ) * (1 - mass (y.p (some r.1)))) =
      (3/4) * (k:ℝ) * (k - breadth y) := by
    rw [Fintype.sum_prod_type]
    simp [breadth, ← mul_sum, sum_sub_distrib]
    ring
  have h := sum_le_sum (s := univ) fun r _ => missing_tax z r
  rw [a, sum_add_distrib, ← mul_sum, other_mass] at h
  obtain ⟨_,_,hp,_⟩ := nonnegative_costs (1/4) (arena k) x y
  unfold D penalty
  rw [Fintype.sum_option]
  have hx := x.nn none
  unfold penalty at hp
  linarith only [h,hx,hp,sq_nonneg ((1-x.p none)/slack (1/4) (arena k) x y none)]

def column_tax_stmt : Prop :=
  ∀ {k} {x : Mix (Rows k)} {y : Mix (Cols k)}, Inside (1/4) (arena k) x y →
    ∀ j, (1/9:ℝ) ≤ ((1 - y.p (some j)) / slack (1/4) (opp (arena k)) y x (some j))^2

theorem column_tax : column_tax_stmt := by
  intro k x y z j
  obtain ⟨l,_,_,m⟩ := envelope z
  have h : slack (1/4) (opp (arena k)) y x (some j) ≤ 3/2 := by
    rw [slack, flip_pay]
    linarith only [l,column_floor x j]
  have b := slack_below (a := 1 - y.p (some j)) (z.2 _) h
  nlinarith only [b, m j, sq_nonneg (1/2 - y.p (some j))]

def column_cost_stmt : Prop :=
  ∀ {k} {x : Mix (Rows k)} {y : Mix (Cols k)}, Inside (1/4) (arena k) x y →
    (k:ℝ)/9 ≤ D (1/4) (arena k) x y

theorem column_cost : column_cost_stmt := by
  intro k x y z
  have h := sum_le_sum (s := univ) fun j _ => column_tax z j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hp := (nonnegative_costs (1/4) (arena k) x y).2.1
  unfold D
  apply le_add_of_nonneg_of_le hp
  rw [penalty, Fintype.sum_option]
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  linarith only [h]

def dichotomy_stmt : Prop :=
  ∀ {k} {x : Mix (Rows k)} {y : Mix (Cols k)}, 2 ≤ k → Inside (1/4) (arena k) x y →
    (k:ℝ)^3/2 ≤ S x y ∨ (k:ℝ)^2/18 ≤ D (1/4) (arena k) x y

theorem dichotomy : dichotomy_stmt := by
  intro k x y hk z
  rcases le_total ((k:ℝ)/2) (breadth y) with h | h
  · left
    exact le_trans (by ring_nf; exact le_refl _) ((mul_le_mul_of_nonneg_left h
      (sq_nonneg (k:ℝ))).trans (breadth_cost x y))
  right
  have a : (2:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith only [missing_cost z, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k), a]

def curve (k L : ℝ) := min (k^2*L) (k^3 + k*L)

def point_lower_stmt : Prop :=
  ∀ {k} {x : Mix (Rows k)} {y : Mix (Cols k)} {L : ℝ}, 2 ≤ k → 1 ≤ L →
    Inside (1/4) (arena k) x y → curve k L ≤ 18 * price (1/4) L (arena k) x y

theorem point_lower : point_lower_stmt := by
  intro k x y L hk h z
  have b : 0 ≤ L := by linarith only [h]
  unfold price curve
  rcases dichotomy hk z with l | l
  · apply min_le_of_right_le
    linarith only [l, mul_le_mul_of_nonneg_left (column_cost z) b, show 0 ≤ (k:ℝ)^3 by positivity,
      show 0 ≤ (k:ℝ)*L by positivity]
  apply min_le_of_left_le
  linarith only [mul_le_mul_of_nonneg_left l b,(nonnegative_costs (1/4) (arena k) x y).1]

def origin_size_stmt : Prop :=
  ∀ k, S (anchor k) (sharp k) = (k:ℝ)^2 + k + 1

theorem origin_size : origin_size_stmt := by
  intro k
  unfold S
  rw [Fintype.sum_option]
  have h (r : Fin k × Fin k) :
      (∑ j, seen (anchor k) (sharp k) (some r) j) = 1 := by
    rw [Fintype.sum_option]
    simp [anchor, sharp, seen, point, Rows, Cols]
  have h0 (j) : seen (anchor k) (sharp k) none j = 1 := by
    simp [seen, anchor, point]
  simp [h0, h]
  ring

def penalty_bound_stmt : Prop :=
  ∀ {a b c : ℝ}, 0 ≤ a → 0 < b → a ≤ c*b → (a/b)^2 ≤ c^2

theorem penalty_bound : penalty_bound_stmt := by
  intro a b c l h u
  exact pow_le_pow_left₀ (div_nonneg l h.le) ((div_le_iff₀ h).mpr u) 2

def anchor_row_budget_stmt : Prop :=
  ∀ {k} {y : Mix (Cols k)} {c : ℝ}, 3/4 < y.p none →
    (∀ i, 1 ≤ c * (9/4 - y.p none + (k:ℝ)^2 * y.p (some i))) →
    penalty (1/4) (arena k) (anchor k) y ≤ (k:ℝ)^2 * c^2

theorem anchor_row_budget : anchor_row_budget_stmt := by
  intro k y c h bound
  have q := anchor_valid y h
  have zero : 1 - (anchor k).p none = 0 := by simp [anchor, point]
  rw [penalty, Fintype.sum_option, zero, zero_div, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add]
  have m : (k:ℝ)^2 * c^2 = ∑ _r : Fin k × Fin k, c^2 := by simp [sq]
  rw [m]
  apply sum_le_sum
  intro r _
  have e : 1 - (anchor k).p (some r) = 1 := by simp [anchor, point]
  rw [e]
  apply penalty_bound (by norm_num) (q.1 _)
  rw [(anchor_slacks y).2.1]
  exact bound r.1

def anchor_column_budget_stmt : Prop :=
  ∀ {k} {y : Mix (Cols k)}, 3/4 < y.p none →
    penalty (1/4) (opp (arena k)) y (anchor k) ≤
    ((1 - y.p none)/(y.p none - 3/4))^2 + k

theorem anchor_column_budget : anchor_column_budget_stmt := by
  intro k y h
  obtain ⟨_,_,a,b⟩ := anchor_slacks y
  rw [penalty, Fintype.sum_option, a]
  apply add_le_add le_rfl
  have m : (∑ _i : Fin k, (1:ℝ)^2) = k := by simp
  apply le_trans _ m.le
  apply sum_le_sum
  intro i _
  rw [b]
  apply penalty_bound (sub_nonneg.mpr (le_one y _))
  · linarith only [h]
  linarith only [h,y.nn (some i)]

def sharp_cost_stmt : Prop :=
  ∀ k, Inside (1/4) (arena k) (anchor k) (sharp k) ∧
    D (1/4) (arena k) (anchor k) (sharp k) ≤ (k:ℝ)^2 + k

theorem sharp_cost : sharp_cost_stmt := by
  intro k
  have h : 3/4 < (sharp k).p none := by norm_num [sharp, point]
  refine ⟨anchor_valid _ h, add_le_add ?_ ?_⟩
  · have g := anchor_row_budget (c := 1) h (by
      intro i
      have gp := mul_nonneg (sq_nonneg (k:ℝ)) ((sharp k).nn (some i))
      linarith only [gp,le_one (sharp k) none])
    simpa using g
  have g := anchor_column_budget h
  simpa [sharp, point] using g

def spread_cost_stmt : Prop :=
  ∀ k (hk : 2 ≤ k), Inside (1/4) (arena k) (anchor k) (spread k hk) ∧
    D (1/4) (arena k) (anchor k) (spread k hk) ≤ 65 + (k:ℝ)

theorem spread_cost : spread_cost_stmt := by
  intro k hk
  have h : 3/4 < (spread k hk).p none := by norm_num [spread]
  have a : (2:ℝ) ≤ k := by exact_mod_cast hk
  have p : 0 < (k:ℝ) := by linarith only [a]
  have g := anchor_row_budget (c := 8/(k:ℝ)) h (by
    intro i
    change 1 ≤ 8/(k:ℝ) * (9/4 - 7/8 + (k:ℝ)^2 * (1/(8*(k:ℝ))))
    field_simp
    linarith only [p])
  have t : (k:ℝ)^2 * (8/(k:ℝ))^2 = 64 := by field_simp; norm_num
  rw [t] at g
  have f := anchor_column_budget h
  rw [show (spread k hk).p none = 7/8 from rfl] at f
  refine ⟨anchor_valid _ h, ?_⟩
  unfold D
  linarith only [g,f]

def pure_upper_stmt : Prop :=
  ∀ {k : ℕ} {L : ℝ}, 2 ≤ k → 1 ≤ L →
    profile (1/4) L (arena k) ≤ 5 * ((k:ℝ)^2 * L)

theorem pure_upper : pure_upper_stmt := by
  intro k L hk h
  have a : (2:ℝ) ≤ k := by exact_mod_cast hk
  have b : 0 ≤ L := by linarith only [h]
  obtain ⟨v,d⟩ := sharp_cost k
  apply le_trans (profile_upper b v)
  rw [price, origin_size]
  have g : (k:ℝ)^2 + k + 1 ≤ 3 * k^2 := by nlinarith only [a]
  have f : D (1/4) (arena k) (anchor k) (sharp k) ≤ 2 * (k:ℝ)^2 := by nlinarith only [a,d]
  linarith only [mul_le_mul_of_nonneg_left f b,g,mul_le_mul_of_nonneg_right h (sq_nonneg (k:ℝ))]

def dense_upper_stmt : Prop :=
  ∀ {k : ℕ} {L : ℝ}, 2 ≤ k → 1 ≤ L →
    profile (1/4) L (arena k) ≤ 34 * ((k:ℝ)^3 + k * L)

theorem dense_upper : dense_upper_stmt := by
  intro k L hk h
  have a : (2:ℝ) ≤ k := by exact_mod_cast hk
  have b : 0 ≤ L := by linarith only [h]
  obtain ⟨v,d⟩ := spread_cost k hk
  apply le_trans (profile_upper b v)
  have u := (seen_bounds (anchor k) (spread k hk)).2
  simp [Rows, Cols] at u
  have s : S (anchor k) (spread k hk) ≤ 4*(k:ℝ)^3 := by
    calc
      _ ≤ _ := u
      _ ≤ 2*(k:ℝ)^2 * (2*k) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · nlinarith only [a]
        linarith only [a]
      _ = _ := by ring
  have f : 65 + (k:ℝ) ≤ 34*k := by linarith only [a]
  unfold price
  linarith only [s,mul_le_mul_of_nonneg_left (d.trans f) b,show 0 ≤ (k:ℝ)^3 by positivity]

def switching_profile_stmt : Prop :=
  ∀ {k : ℕ} {L : ℝ}, 2 ≤ k → 1 ≤ L →
    curve k L / 18 ≤ profile (1/4) L (arena k) ∧
    profile (1/4) L (arena k) ≤ 34 * curve k L

theorem switching_profile : switching_profile_stmt := by
  intro k L hk h
  have a : (2:ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · apply le_csInf
    · exact ⟨_,anchor k,sharp k,(sharp_cost k).1,rfl⟩
    rintro _ ⟨x,y,v,rfl⟩
    linarith only [point_lower hk h v]
  rw [curve, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 34)]
  refine le_min ?_ (dense_upper hk h)
  have b : 0 ≤ L := by linarith only [h]
  linarith only [pure_upper hk h,mul_nonneg (sq_nonneg (k:ℝ)) b]

/-! Three confidence levels force a polynomial distortion. -/

def Fit (k : ℕ) (u B a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧
  (∀ L : ℝ, u ≤ L → L ≤ (k:ℝ)^2 →
    a*L + b ≤ B * profile (1/4) L (arena k) ∧
    profile (1/4) L (arena k) ≤ B * (a*L + b))

def distortion_stmt : Prop :=
  ∀ {k : ℕ} {u B a b : ℝ}, 2 ≤ k → 1 ≤ u → u ≤ k → 0 ≤ B → Fit k u B a b →
    (k:ℝ) ≤ 1314 * B^2 * u

theorem distortion : distortion_stmt := by
  rintro k u B a b hk hu uk hB ⟨ha,hb,h⟩
  have p : (2:ℝ) ≤ k := by exact_mod_cast hk
  have g : 0 < (k:ℝ) := by linarith only [p]
  have q : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith only [p]
  have f : b ≤ 5*B*k^2*u := by
    have z := ((h u le_rfl (uk.trans q)).1.trans
      (mul_le_mul_of_nonneg_left (pure_upper hk hu) hB))
    linarith only [z,mul_nonneg ha (show 0 ≤ u by linarith only [hu])]
  have s : a*k ≤ 68 * B * k^2 := by
    have z := (h _ (uk.trans q) le_rfl).1.trans
      (mul_le_mul_of_nonneg_left (dense_upper hk (show (1:ℝ) ≤ (k:ℝ)^2 by
        linarith only [p,q])) hB)
    apply (mul_le_mul_iff_left₀ g).mp
    linarith only [hb,z]
  have t : (k:ℝ)^3 ≤ 18 * (B*(a*k+b)) := by
    have lo := (switching_profile hk (show (1:ℝ) ≤ (k:ℝ) by linarith only [p])).1
    have e : curve k k = (k:ℝ)^3 := by
      unfold curve
      rw [min_eq_left (by nlinarith only [sq_nonneg (k:ℝ)])]
      ring
    rw [e] at lo
    linarith only [lo,(h _ uk q).2]
  have v : a*k+b ≤ 73*B*k^2*u := by
    linarith only [s,f,mul_le_mul_of_nonneg_right hu (show 0 ≤ B*(k:ℝ)^2 by positivity)]
  apply (mul_le_mul_iff_left₀ (show 0 < (k:ℝ)^2 by positivity)).mp
  linarith only [t,mul_le_mul_of_nonneg_left v hB]

open Filter Topology

def beats_logs_stmt : Prop :=
  ∀ (m : ℕ) (C : ℝ), 0 < C → ∀ᶠ k : ℕ in atTop, C * Real.log k ^ m < k

theorem beats_logs : beats_logs_stmt := by
  intro m C hC
  have t : Tendsto (fun k : ℕ => Real.log k ^ m / (k:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [t.eventually (gt_mem_nhds (one_div_pos.mpr hC)),
    eventually_gt_atTop 0] with k h hk
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  have g := (div_lt_div_iff₀ p hC).mp h
  linarith only [g]

def threshold (k : ℕ) : ℝ :=
  16 * (1 + Real.log ((Fintype.card (Rows k) : ℝ) + Fintype.card (Cols k)))

def high_confidence_stmt : Prop :=
  ∀ {k : ℕ}, 3 ≤ k → 1 ≤ Real.log k → threshold k ≤ 64 * Real.log k

theorem high_confidence : high_confidence_stmt := by
  intro k hk h
  have b : (3:ℝ) ≤ k := by exact_mod_cast hk
  have p : 0 < (k:ℝ) := by linarith only [b]
  have s : (Fintype.card (Rows k) : ℝ) + Fintype.card (Cols k) = (k:ℝ)^2 + k + 2 := by
    simp [Rows, Cols]
    ring
  have g : (k:ℝ)^2 + k + 2 ≤ (k:ℝ)^3 := by
    nlinarith only [b, mul_le_mul_of_nonneg_right b (sq_nonneg (k:ℝ)),sq_nonneg ((k:ℝ)-2)]
  have t := Real.log_le_log (by positivity) g
  rw [Real.log_pow] at t
  norm_num at t
  rw [threshold, s]
  linarith only [h,t]

def no_affine_stmt : Prop :=
  ∀ (p : ℕ) (C : ℝ), 0 < C →
    ∀ᶠ k : ℕ in atTop, threshold k ≤ 64 * Real.log k ∧ 64 * Real.log k ≤ k ∧
      ¬∃ a b, Fit k (64 * Real.log k) (C * Real.log k ^ p) a b

theorem no_affine : no_affine_stmt := by
  intro p C hC
  have t := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [beats_logs (p*2+1) (1314*C^2*64) (by positivity),
    beats_logs 1 64 (by norm_num), eventually_ge_atTop 3,
    t.eventually (eventually_ge_atTop 1)] with k h m hk l
  change 1 ≤ Real.log k at l
  rw [pow_one] at m
  refine ⟨high_confidence hk l, m.le, ?_⟩
  rintro ⟨a,b,f⟩
  have hl : 0 < Real.log k := by linarith only [l]
  have g := distortion (by omega : 2 ≤ k) (by linarith only [l]) m.le
    (by positivity : 0 ≤ C * Real.log k ^ p) f
  rw [pow_succ (Real.log k) (p*2), pow_mul (Real.log k)] at h
  linarith only [g,h]

/-! ## Information cost for general finite games

A design assigns a nonnegative real budget to each entry. Use positive
budgets to avoid exceptional denominators, with arbitrarily small extra
mass on unused entries. A flip of a design transposes it without negation.
-/

section
variable {I J : Type} [Fintype I] [Fintype J]

def flip (w : Game I J) : Game J I := fun j i => w i j
def size (w : Game I J) : ℝ := ∑ i, ∑ j, w i j
def Active (w : Game I J) := ∀ i j, 0 < w i j
def variance (w c : Game I J) : ℝ := ∑ i, ∑ j, c i j ^ 2 / w i j

def Meets (e : ℝ) (A : Game I J) (x : Mix I) (y : Mix J) (w : Game I J) :=
  ∀ i, 2 * variance w (coeff x y i) ≤ (slack e A x y i)^2

def Design (e : ℝ) (A : Game I J) (x : Mix I) (y : Mix J) (w : Game I J) :=
  Active w ∧ Inside e A x y ∧ Meets e A x y w ∧ Meets e (opp A) y x (flip w)

def flip_size_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (w : Game I J), size (flip w) = size w

theorem flip_size : flip_size_stmt := by
  intro I J _ _ w
  exact sum_comm

def variance_lower_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {w : Game I J}, Active w →
    ∀ (x : Mix I) y i,
      (1-x.p i)^2 ≤ variance w (coeff x y i) * ∑ j, w i j

theorem variance_lower : variance_lower_stmt := by
  intro I J _ _ w hw x y i
  have h := sq_sum_div_le_sum_sq_div univ (coeff x y i i) (g := w i) (fun j _ => hw i j)
  rw [gain_center] at h
  have e := (div_le_iff₀ (show 0 < ∑ j, w i j from
    sum_pos (fun j _ => hw i j) (by
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      have g := y.total
      rw [hem, sum_empty] at g
      norm_num at g))).mp h
  apply le_trans e
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun j _ => (hw i j).le)
  apply single_le_sum (s := univ) (f := fun r => ∑ j, coeff x y i r j ^ 2 / w r j)
    _ (mem_univ i)
  intro r _
  exact sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw r j).le

def one_budget_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {e : ℝ} {A : Game I J} {x y w},
    Active w → (∀ i, 0 < slack e A x y i) → Meets e A x y w →
    2 * penalty e A x y ≤ size w

theorem one_budget : one_budget_stmt := by
  intro I J _ _ e A x y w hw h hm
  rw [penalty, mul_sum]
  apply sum_le_sum
  intro i _
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos (h i))]
  have b := mul_le_mul_of_nonneg_right (hm i) (sum_nonneg (s := univ)
    (fun j _ => (hw i j).le))
  linarith only [b, variance_lower hw x y i]

def budget_lower_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {e : ℝ} {A : Game I J} {x y w},
    Design e A x y w → D e A x y ≤ size w

theorem budget_lower : budget_lower_stmt := by
  rintro I J _ _ e A x y w ⟨hw,h,a,b⟩
  have g := one_budget hw h.1 a
  have f := one_budget (show Active (flip w) from fun j i => hw i j) h.2 b
  rw [flip_size] at f
  unfold D
  linarith only [g,f]

def portion (c : Game I J) (s : ℝ) : Game I J :=
  fun i j => 2 * |c i j| * normOne c / s^2

def charge (e : ℝ) (A : Game I J) (x : Mix I) (y : Mix J) : Game I J :=
  fun i j => ∑ r, portion (coeff x y r) (slack e A x y r) i j

def quota (e : ℝ) (A : Game I J) (x : Mix I) (y : Mix J) : Game I J :=
  fun i j => charge e A x y i j + charge e (opp A) y x j i

def portion_size_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (c : Game I J) (s : ℝ),
    size (portion c s) = 2 * (normOne c / s)^2

theorem portion_size : portion_size_stmt := by
  intro I J _ _ c s
  unfold size portion
  simp only [← sum_div, ← sum_mul, ← mul_sum]
  unfold normOne
  ring

def charge_size_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (e : ℝ) (A : Game I J) x y,
    size (charge e A x y) = 8 * penalty e A x y

theorem charge_size : charge_size_stmt := by
  intro I J _ _ e A x y
  have h (i : I) : (∑ j, charge e A x y i j) =
      ∑ r, ∑ j, portion (coeff x y r) (slack e A x y r) i j := sum_comm
  unfold size
  simp only [h]
  rw [sum_comm, penalty, mul_sum]
  apply sum_congr rfl
  intro r _
  rw [← size, portion_size, gain_norm]
  ring

def quota_size_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (e : ℝ) (A : Game I J) x y,
    size (quota e A x y) = 8 * D e A x y

theorem quota_size : quota_size_stmt := by
  intro I J _ _ e A x y
  simp only [size, quota, sum_add_distrib]
  change size (charge e A x y) + size (flip (charge e (opp A) y x)) = _
  rw [flip_size, charge_size, charge_size, D, mul_add]

def portion_nn_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (c : Game I J) s i j, 0 ≤ portion c s i j

theorem portion_nn : portion_nn_stmt := by
  intro I J _ _ c s i j
  have h : 0 ≤ normOne c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  unfold portion
  positivity

def charge_nn_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (e : ℝ) (A : Game I J) x y i j,
    0 ≤ charge e A x y i j

theorem charge_nn : charge_nn_stmt := by
  intro I J _ _ e A x y i j
  exact sum_nonneg fun r _ => portion_nn _ _ _ _

def quota_nn_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (e : ℝ) (A : Game I J) x y i j,
    0 ≤ quota e A x y i j

theorem quota_nn : quota_nn_stmt := by
  intro I J _ _ e A x y i j
  exact add_nonneg (charge_nn _ _ _ _ _ _) (charge_nn _ _ _ _ _ _)

end

def entry_allocation_stmt : Prop :=
  ∀ {a s w c : ℝ}, 0 < s → 0 ≤ w → 2 * |c| * a / s^2 ≤ w →
    2 * (c^2/w) * a ≤ |c| * s^2

theorem entry_allocation : entry_allocation_stmt := by
  intro a s w c hs hw h
  rcases hw.eq_or_lt with g | g
  · rw [← g, div_zero, mul_zero, zero_mul]
    positivity
  have b := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hs)).mp h)
    (abs_nonneg c)
  have q : |c| * |c| = c^2 := by rw [← sq, sq_abs]
  apply (mul_le_mul_iff_left₀ g).mp
  calc
    2 * (c ^ 2 / w) * a * w = 2 * c^2 * a := by field_simp
    _ = |c| * (2 * |c| * a) := by rw [← q]; ring
    _ ≤ _ := b
    _ = |c| * s^2 * w := by ring

def element_norm_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (c : Game I J) i j, |c i j| ≤ normOne c

theorem element_norm : element_norm_stmt := by
  intro I J _ _ c i j
  exact le_trans (single_le_sum (s := univ) (f := fun t => |c i t|)
    (fun _ _ => abs_nonneg _) (mem_univ j))
    (single_le_sum (s := univ) (f := fun r => ∑ t, |c r t|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))

def allocated_test_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (c : Game I J) {w : Game I J} {s : ℝ},
    0 < s → (∀ i j, portion c s i j ≤ w i j) → 2 * variance w c ≤ s^2

theorem allocated_test : allocated_test_stmt := by
  intro I J _ _ c w s hs hw
  by_cases hp : 0 < normOne c
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [mul_comm (s^2) (normOne c)]
    unfold variance
    simp only [mul_sum, sum_mul]
    change _ ≤ (∑ i, ∑ j, |c i j|) * s^2
    simp only [sum_mul]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact entry_allocation hs ((portion_nn _ _ _ _).trans (hw i j)) (hw i j)
  have hz : c = (fun _ _ => 0) := by
    funext i j
    apply abs_eq_zero.mp
    exact le_antisymm ((element_norm c i j).trans (not_lt.mp hp)) (abs_nonneg _)
  simp [variance, hz, sq_nonneg]

def enough_for_gain_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {e : ℝ} {A : Game I J} {x y w},
    (∀ i, 0 < slack e A x y i) → (∀ i j, charge e A x y i j ≤ w i j) →
    Meets e A x y w

theorem enough_for_gain : enough_for_gain_stmt := by
  intro I J _ _ e A x y w h hw r
  apply allocated_test _ (h r)
  intro i j
  apply le_trans _ (hw i j)
  exact single_le_sum (s := univ) (f := fun l =>
    portion (coeff x y l) (slack e A x y l) i j)
    (fun _ _ => portion_nn _ _ _ _) (mem_univ r)

def pooled_design_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {e : ℝ} {A : Game I J} {x y w},
    Inside e A x y → Active w → (∀ i j, quota e A x y i j ≤ w i j) → Design e A x y w

theorem pooled_design : pooled_design_stmt := by
  intro I J _ _ e A x y w h hw u
  refine ⟨hw,h,enough_for_gain h.1 ?_,enough_for_gain h.2 ?_⟩
  · intro i j
    exact (le_add_of_nonneg_right (charge_nn _ _ _ _ _ _)).trans (u i j)
  intro j i
  exact (le_add_of_nonneg_left (charge_nn _ _ _ _ _ _)).trans (u i j)

def approximation_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {e : ℝ} {A : Game I J} {x y},
    Inside e A x y → ∀ d : ℝ, 0 < d →
    ∃ w, Design e A x y w ∧ size w ≤ 8 * D e A x y + d

theorem approximation : approximation_stmt := by
  intro I J _ _ e A x y h d hd
  let p : ℝ := (Fintype.card I : ℝ) * Fintype.card J
  have hp : 0 ≤ p := by unfold p; positivity
  let u := d/(p+1)
  have hu : 0 < u := div_pos hd (by linarith only [hp])
  let w := fun i j => quota e A x y i j + u
  refine ⟨w,pooled_design h (fun i j => add_pos_of_nonneg_of_pos (quota_nn _ _ _ _ _ _) hu)
    (fun _ _ => le_add_of_nonneg_right hu.le),?_⟩
  have q : p*u ≤ d := by
    rw [show p*u = p*d/(p+1) by unfold u; ring]
    apply (div_le_iff₀ (by linarith only [hp])).mpr
    linarith only [hd]
  calc
    size w = size (quota e A x y) + p*u := by
      simp [size, w, sum_add_distrib, p, mul_assoc]
    _ ≤ _ := by rw [quota_size]; exact add_le_add le_rfl q

section
variable {I J : Type} [Fintype I] [Fintype J]

def budgetSet (e : ℝ) (A : Game I J) : Set ℝ :=
  {b | ∃ x y w, Design e A x y w ∧ b = size w}

def gapSet (e : ℝ) (A : Game I J) : Set ℝ :=
  {b | ∃ x y, Inside e A x y ∧ b = D e A x y}

def gamma (e : ℝ) (A : Game I J) : ℝ := sInf (budgetSet e A)

def budget_compare_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {e : ℝ} {A : Game I J},
    (∃ x y, Inside e A x y) →
    sInf (gapSet e A) ≤ gamma e A ∧ gamma e A ≤ 8 * sInf (gapSet e A)

theorem budget_compare : budget_compare_stmt := by
  rintro I J _ _ e A ⟨x,y,h⟩
  obtain ⟨w,hw,_⟩ := approximation h 1 one_pos
  have lb : BddBelow (gapSet e A) := by
    use 0
    rintro _ ⟨r,s,_,rfl⟩
    exact (nonnegative_costs e A r s).2.2.2
  have low : BddBelow (budgetSet e A) := by
    use 0
    rintro _ ⟨r,s,t,hq,rfl⟩
    exact (nonnegative_costs e A r s).2.2.2.trans (budget_lower hq)
  constructor
  · apply le_csInf (show (budgetSet e A).Nonempty from ⟨_,x,y,w,hw,rfl⟩)
    rintro _ ⟨r,s,t,hq,rfl⟩
    exact le_trans (csInf_le lb ⟨r,s,hq.2.1,rfl⟩) (budget_lower hq)
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 8)]
  apply le_csInf (show (gapSet e A).Nonempty from ⟨_,x,y,h,rfl⟩)
  rintro _ ⟨r,s,v,rfl⟩
  by_contra! bad
  obtain ⟨t,g,b⟩ := approximation v ((gamma e A - 8*D e A r s)/2) (by linarith only [bad])
  have a : gamma e A ≤ size t := csInf_le low ⟨r,s,t,g,rfl⟩
  linarith only [a,b,bad]

end

/-! ## Rounding the common validation batch only once -/

section
variable {I J : Type} [Fintype I] [Fintype J]

def batch (e u : ℝ) (A : Game I J) (x : Mix I) (y : Mix J) : Game I J :=
  fun i j => ↑⌈4 * u * quota e A x y i j⌉₊

def support_zero_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (e : ℝ) (A : Game I J) (x : Mix I)
    (y : Mix J) i j, y.p j = 0 → charge e A x y i j = 0

theorem support_zero : support_zero_stmt := by
  intro I J _ _ e A x y i j h
  simp [charge, portion, coeff, h]

def rounding_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (e u : ℝ) (A : Game I J) x y,
    0 ≤ u → size (batch e u A x y) ≤ S x y + 32*u*D e A x y

theorem rounding : rounding_stmt := by
  intro I J _ _ e u A x y hu
  have h (i : I) (j : J) : batch e u A x y i j ≤
      seen x y i j + 4*u*quota e A x y i j := by
    rw [seen, batch]
    split
    · rw [add_comm]
      apply le_of_lt
      exact Nat.ceil_lt_add_one (mul_nonneg (by positivity) (quota_nn _ _ _ _ _ _))
    next hz =>
      push Not at hz
      simp [quota, support_zero e A x y i j hz.2, support_zero e (opp A) y x j i hz.1]
  calc
    _ ≤ ∑ i, ∑ j, (seen x y i j + 4*u*quota e A x y i j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = S x y + 4*u*size (quota e A x y) := by
      simp only [sum_add_distrib, S, size, mul_sum]
    _ = _ := by rw [quota_size]; ring

def batch_variance_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {w c : Game I J} {s v : ℝ},
    0 < s → 0 < v → (∀ i j, v * portion c s i j ≤ w i j) →
    (∀ i j, c i j ≠ 0 → 0 < w i j) ∧ 2 * v * variance w c ≤ s^2

theorem batch_variance : batch_variance_stmt := by
  intro I J _ _ w c s v hs hv h
  constructor
  · intro i j hn
    have a : 0 < normOne c := (abs_pos.mpr hn).trans_le (element_norm c i j)
    exact lt_of_lt_of_le (mul_pos hv (by unfold portion; positivity)) (h i j)
  have q : ∀ i j, portion c s i j ≤ w i j / v := by
    intro i j
    rw [le_div_iff₀ hv, mul_comm]
    exact h i j
  have g := allocated_test c hs (w := fun i j => w i j / v) q
  have d : variance (fun i j => w i j / v) c = v * variance w c := by
    simp only [variance, mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [d, ← mul_assoc] at g
  exact g

def row_batch_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {e u : ℝ} {A : Game I J} {x y},
    Inside e A x y → 0 < u → ∀ r,
    (∀ i j, coeff x y r i j ≠ 0 → 0 < batch e u A x y i j) ∧
    8*u*variance (batch e u A x y) (coeff x y r) ≤ slack e A x y r ^ 2

theorem row_batch : row_batch_stmt := by
  intro I J _ _ e u A x y h hu r
  rw [show 8*u = 2*(4*u) by ring]
  apply batch_variance (h.1 r) (by positivity)
  intro i j
  apply le_trans _ (Nat.le_ceil _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (le_add_of_nonneg_right (charge_nn e (opp A) y x j i))
  exact single_le_sum (s := univ) (f := fun t =>
    portion (coeff x y t) (slack e A x y t) i j) (fun _ _ => portion_nn _ _ _ _) (mem_univ r)

def transpose_batch_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (e u : ℝ) (A : Game I J) x y,
    batch e u (opp A) y x = flip (batch e u A x y)

theorem transpose_batch : transpose_batch_stmt := by
  intro I J _ _ e u A x y
  have h : opp (opp A) = A := by funext i j; simp [opp]
  funext j i
  simp only [batch, flip, quota, h, add_comm]

def column_batch_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {e u : ℝ} {A : Game I J} {x y},
    Inside e A x y → 0 < u → ∀ r,
    (∀ j i, coeff y x r j i ≠ 0 → 0 < batch e u A x y i j) ∧
    8*u*variance (flip (batch e u A x y)) (coeff y x r) ≤ slack e (opp A) y x r ^ 2

theorem column_batch : column_batch_stmt := by
  intro I J _ _ e u A x y h hu r
  have hg : Inside e (opp A) y x := by
    have f : opp (opp A) = A := by funext i j; simp [opp]
    exact ⟨h.2,by rw [f]; exact h.1⟩
  have b := row_batch hg hu r
  rw [transpose_batch] at b
  exact b

end

/-! ## Exact distance to a unilateral alternative -/

section
variable {I J : Type} [Fintype I] [Fintype J]

def energy (w h : Game I J) : ℝ := ∑ i, ∑ j, w i j * h i j ^ 2

def displace (w c : Game I J) (s : ℝ) : Game I J :=
  fun i j => (s / variance w c) * (c i j / w i j)

def polar_bound_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {w : Game I J}, Active w →
    ∀ (h c : Game I J) (r : ℝ), 2*r*score c h ≤ energy w h + r^2 * variance w c

theorem polar_bound : polar_bound_stmt := by
  intro I J _ _ w hw h c r
  simp only [score, energy, variance, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply (mul_le_mul_iff_left₀ (hw i j)).mp
  have p := hw i j
  field_simp
  nlinarith only [sq_nonneg (w i j * h i j - r * c i j)]

def lower_distance_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {w c : Game I J} {s : ℝ},
    Active w → 0 < variance w c → 0 ≤ s → ∀ h, s ≤ score c h →
    s^2 / variance w c ≤ energy w h

theorem lower_distance : lower_distance_stmt := by
  intro I J _ _ w c s hw hv hs h t
  have a := polar_bound hw h c (s/variance w c)
  have b := mul_le_mul_of_nonneg_left t (show 0 ≤ 2*(s/variance w c) by positivity)
  have g := b.trans a
  field_simp at g ⊢
  linarith only [g]

def shift_score_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {w c : Game I J},
    0 < variance w c → ∀ s, score c (displace w c s) = s

theorem shift_score : shift_score_stmt := by
  intro I J _ _ w c hv s
  calc
    _ = (s / variance w c) * variance w c := by
      unfold score displace
      conv => rhs; rhs; unfold variance
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := div_mul_cancel₀ _ hv.ne'

def shift_energy_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {w c : Game I J},
    Active w → 0 < variance w c → ∀ s, energy w (displace w c s) = s^2 / variance w c

theorem shift_energy : shift_energy_stmt := by
  intro I J _ _ w c hw hv s
  calc
    _ = (s / variance w c)^2 * variance w c := by
      unfold energy displace
      conv => rhs; rhs; unfold variance
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      have p := hw i j
      field_simp
    _ = _ := by field_simp

def score_add_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (c A h : Game I J),
    score c (A+h) = score c A + score c h

theorem score_add : score_add_stmt := by
  intro I J _ _ c A h
  simp [score, mul_add, sum_add_distrib]

def perturbed_slack_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A h : Game I J) e x y i,
    slack e (A+h) x y i = slack e A x y i - score (coeff x y i) h

theorem perturbed_slack : perturbed_slack_stmt := by
  intro I J _ _ A h e x y i
  have b := score_add (coeff x y i) A h
  rw [score_gain, score_gain] at b
  unfold slack
  linarith only [b]

def alternative_cost_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {A w : Game I J} {e x y i},
    Active w → 0 < variance w (coeff x y i) → 0 ≤ slack e A x y i →
    (∀ h, slack e (A+h) x y i ≤ 0 →
      (slack e A x y i)^2 / variance w (coeff x y i) ≤ energy w h) ∧
    ∀ d : ℝ, 0 < d → ∃ h, slack e (A+h) x y i = -d ∧
      energy w h = (slack e A x y i+d)^2 / variance w (coeff x y i)

theorem alternative_cost : alternative_cost_stmt := by
  intro I J _ _ A w e x y i hw hv hs
  constructor
  · intro h bad
    rw [perturbed_slack] at bad
    exact lower_distance hw hv hs h (sub_nonpos.mp bad)
  intro d _
  use displace w (coeff x y i) (slack e A x y i+d)
  rw [perturbed_slack, shift_score hv]
  exact ⟨by ring, shift_energy hw hv _⟩

def score_robust_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {A h : Game I J} {b : ℝ},
    (∀ r j, |h r j| ≤ b) → ∀ e x y i,
    |slack e (A+h) x y i - slack e A x y i| ≤ 2 * (1 - x.p i) * b

theorem score_robust : score_robust_stmt := by
  intro I J _ _ A h b hb e x y i
  rw [perturbed_slack, sub_right_comm, sub_self, zero_sub, abs_neg,
    ← gain_norm x y i]
  unfold score normOne
  simp only [sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro r _
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb r j) (abs_nonneg _)

end

/-! ## A lower bound on actual adaptive query trees

Take any censoring horizon and freeze the learner's random tape.
A leaf gives a recommendation or records censoring. A query branches
on its real observation. The inductive type allows arbitrary well-founded
trees. We only use finite sums of conditional errors for a fixed seed.
-/

def Valid {I J : Type} [Fintype I] [Fintype J] (e : ℝ) (A : Game I J)
    (x : Mix I) (y : Mix J) :=
  (∀ i, 0 ≤ slack e A x y i) ∧ (∀ j, 0 ≤ slack e (opp A) y x j)

structure Report (I J : Type) [Fintype I] [Fintype J] where
  issued : Bool
  x : Mix I
  y : Mix J

inductive Tree (I J : Type) [Fintype I] [Fintype J] where
  | leaf (z : Report I J)
  | ask (i : I) (j : J) (next : ℝ → Tree I J)

abbrev Mask (I J : Type) := I → J → Prop

section
variable {I J : Type} [Fintype I] [Fintype J]

def reply (A : Game I J) : Tree I J → Report I J
  | .leaf z => z
  | .ask i j next => reply A (next (A i j))

def count (A : Game I J) (m : Mask I J) : Tree I J → ℕ
  | .leaf _ => 0
  | .ask i j next => (if m i j then 1 else 0) + count A m (next (A i j))

def maskAll (I J : Type) : Mask I J := fun _ _ => True
def cell (i : I) (j : J) : Mask I J := fun r s => i = r ∧ j = s
def line (i : I) (J : Type) : Mask I J := fun r _ => i = r

def plays (A : Game I J) (t : Tree I J) := count A (maskAll I J) t

def visits (A : Game I J) (t : Tree I J) (i : I) (j : J) : ℝ := count A (cell i j) t
def pulls (A : Game I J) (t : Tree I J) (i : I) : ℝ := count A (line i J) t

def rejected (A : Game I J) (z : Report I J) : ℝ :=
  if z.issued = true ∧ ¬Valid (1/4) A z.x z.y then 1 else 0

def trials (A B : Game I J) (m : Mask I J) (d p : ℝ) : Tree I J → ℝ
  | .leaf z => rejected B z
  | .ask i j next =>
    if m i j then
      p * trials A B m d p (next (A i j)) +
      (1-p) * trials A B m d p (next (A i j + d))
    else trials A B m d p (next (A i j))

def trial_nn_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A B : Game I J) m d {p : ℝ},
    0 ≤ p → p ≤ 1 → ∀ t, 0 ≤ trials A B m d p t

theorem trial_nn : trial_nn_stmt := by
  intro I J _ _ A B m d p h g t
  induction t with
  | leaf z => rw [trials]; unfold rejected; split <;> norm_num
  | ask i j next ih =>
    rw [trials]
    split
    · exact add_nonneg (mul_nonneg h (ih _)) (mul_nonneg (sub_nonneg.mpr g) (ih _))
    exact ih _

def matched_path_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A B : Game I J) m d {p : ℝ},
    0 ≤ p → p ≤ 1 → ∀ t,
    p ^ count A m t * rejected B (reply A t) ≤ trials A B m d p t

theorem matched_path : matched_path_stmt := by
  intro I J _ _ A B m d p h g t
  induction t with
  | leaf z => simp [trials, reply, count]
  | ask i j next ih =>
    rw [reply, count, trials]
    by_cases test : m i j
    · rw [if_pos test, if_pos test, pow_add, pow_one, mul_assoc]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (ih _) h)
        (mul_nonneg (sub_nonneg.mpr g) (trial_nn A B m d h g _))
    simpa only [if_neg test, zero_add] using ih (A i j)

def pulls_total_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Game I J) t,
    (∑ i, pulls A t i) = plays A t

theorem pulls_total : pulls_total_stmt := by
  intro I J _ _ A t
  induction t with
  | leaf z => simp [pulls, plays, count]
  | ask i j next ih =>
    unfold pulls plays at *
    simp [count, maskAll, line, sum_add_distrib] at ih ⊢
    exact ih _

def visits_total_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Game I J) t i,
    (∑ j, visits A t i j) = pulls A t i

theorem visits_total : visits_total_stmt := by
  intro I J _ _ A t i
  induction t with
  | leaf z => simp [visits, pulls, count]
  | ask r s next ih =>
    unfold visits pulls at *
    by_cases e : i = r
    · simp [count, line, cell, sum_add_distrib, e] at ih ⊢
      exact ih _
    simp [count, line, cell, e] at ih ⊢
    exact ih _

def all_visits_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Game I J) t,
    (∑ i, ∑ j, visits A t i j) = plays A t

theorem all_visits : all_visits_stmt := by
  intro I J _ _ A t
  simp only [visits_total A t]
  exact pulls_total A t

end

def valid_upper_stmt : Prop :=
  ∀ {k : ℕ} {x : Mix (Rows k)} {y : Mix (Cols k)}, Valid (1/4) (arena k) x y →
    pay (arena k) x y ≤ 1/4

theorem valid_upper : valid_upper_stmt := by
  intro k x y h
  have t := h.2 none
  rw [slack, flip_pay, opt_column] at t
  linarith only [t, le_one x none]

def pushAt {I J : Type} (a : I) (b : J) (v : ℝ) : Game I J :=
  fun i j => if a = i ∧ b = j then v else 0

def push_score_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (c : Game I J) a b v,
    score c (pushAt a b v) = c a b * v

theorem push_score : push_score_stmt := by
  intro I J _ _ c a b v
  rw [score, sum_eq_single a]
  · simp [pushAt]
  · intro r _ g
    simp [pushAt, Ne.symm g]
  simp

abbrev Pair (k : ℕ) := Fin k × Fin k

def spike {k} (r : Pair k) (j : Fin k) : Game (Rows k) (Cols k) :=
  arena k + pushAt (some r) (some j) (64*(k:ℝ)^4)

def raised {k} (r : Pair k) : Game (Rows k) (Cols k) :=
  shifted (arena k) (fun i => if i = some r then 15/8 else 0) (fun _ => 0)

def spike_bad_stmt : Prop :=
  ∀ {k} {x : Mix (Rows k)} {y : Mix (Cols k)} {r : Pair k} {j : Fin k},
    8 ≤ k → Valid (1/4) (arena k) x y → x.p (some r) ≤ 1/8 →
    1/(16*(k:ℝ)^2) < y.p (some j) → ¬Valid (1/4) (spike r j) x y

theorem spike_bad : spike_bad_stmt := by
  intro k x y r j hk hz light big h
  have a : (8:ℝ) ≤ k := by exact_mod_cast hk
  have g : 0 < (k:ℝ) := by linarith only [a]
  have t := h.1 (some r)
  rw [spike, perturbed_slack, push_score, slack, group_payoff] at t
  have c : coeff x y (some r) (some r) (some j) * (64*(k:ℝ)^4) ≥ (7/2) * (k:ℝ)^2 := by
    rw [coeff, show unit (Rows k) (some r) (some r) = 1 by simp [unit]]
    calc
      _ ≤ (7/8) * (1/(16*(k:ℝ)^2)) * (64*(k:ℝ)^4) := by
        apply le_of_eq
        field_simp
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (by linarith only [light]) big.le (by positivity)
          (sub_nonneg.mpr (le_one _ _))
  have u := mul_le_mul_of_nonneg_left (le_one y (some r.1)) (sq_nonneg (k:ℝ))
  nlinarith only [valid_upper hz,t,c,u,a]

def raised_bad_stmt : Prop :=
  ∀ {k} {x : Mix (Rows k)} {y : Mix (Cols k)} {r : Pair k},
    8 ≤ k → Valid (1/4) (arena k) x y → x.p (some r) ≤ 1/8 →
    y.p (some r.1) ≤ 1/(16*(k:ℝ)^2) → ¬Valid (1/4) (raised r) x y

theorem raised_bad : raised_bad_stmt := by
  intro k x y r hk hz light small h
  have a : (8:ℝ) ≤ k := by exact_mod_cast hk
  have g : 0 < (k:ℝ) := by linarith only [a]
  have t := h.1 (some r)
  rw [raised, shift_slack, slack, group_payoff] at t
  simp only [↓reduceIte, mul_ite, mul_zero, sum_ite_eq', mem_univ] at t
  have b := (le_div_iff₀ (show 0 < 16*(k:ℝ)^2 by positivity)).mp small
  linarith only [valid_upper hz,t,light,b]

abbrev Case (k : ℕ) := Option (Pair k × Cols k)
abbrev Rule (k : ℕ) := Tree (Rows k) (Cols k)

def risk {k} (t : Rule k) : Case k → ℝ
  | none => rejected (arena k) (reply (arena k) t)
  | some (r, none) => trials (arena k) (raised r) (line (some r) (Cols k)) 2 (1/16) t
  | some (r, some j) =>
      trials (arena k) (spike r j) (cell (some r) (some j)) (64*(k:ℝ)^4) 0 t

def toll {k} : Case k → ℝ
  | none => 1
  | some (_, none) => 16 ^ (k / 8)
  | some (_, some _) => 1

def regular {k} (t : Rule k) := ∀ b, toll b * risk t b < 1

def regular_valid_stmt : Prop :=
  ∀ {k} {t : Rule k}, regular t → (reply (arena k) t).issued = true →
    Valid (1/4) (arena k) (reply (arena k) t).x (reply (arena k) t).y

theorem regular_valid : regular_valid_stmt := by
  intro k t q d
  by_contra f
  have z := q none
  rw [risk, toll, rejected, if_pos ⟨d,f⟩, one_mul] at z
  exact lt_irrefl _ z

def spike_visit_stmt : Prop :=
  ∀ {k} {t : Rule k} {r : Pair k} {j : Fin k},
    regular t → (reply (arena k) t).issued = true →
    ¬Valid (1/4) (spike r j) (reply (arena k) t).x (reply (arena k) t).y →
    1 ≤ visits (arena k) t (some r) (some j)

theorem spike_visit : spike_visit_stmt := by
  intro k t r j q d h
  have b := q (some (r,some j))
  rw [toll, one_mul, risk] at b
  have c := matched_path (arena k) (spike r j) (cell (some r) (some j)) (64*(k:ℝ)^4)
    (le_refl (0:ℝ)) zero_le_one t
  have nz : count (arena k) (cell (some r) (some j)) t ≠ 0 := by
    intro e
    rw [e, pow_zero, rejected, if_pos ⟨d,h⟩, one_mul] at c
    exact not_lt.mpr c b
  unfold visits
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr nz)

def raised_pulls_stmt : Prop :=
  ∀ {k} {t : Rule k} {r : Pair k},
    regular t → (reply (arena k) t).issued = true →
    ¬Valid (1/4) (raised r) (reply (arena k) t).x (reply (arena k) t).y →
    (k:ℝ) ≤ 8 * pulls (arena k) t (some r)

theorem raised_pulls : raised_pulls_stmt := by
  intro k t r q d h
  have b := q (some (r,none))
  rw [toll, risk, one_div] at b
  let l := line (some r) (Cols k)
  have c := matched_path (arena k) (raised r) l 2
    (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) t
  rw [rejected, if_pos ⟨d,h⟩, mul_one, one_div, inv_pow] at c
  have e : k / 8 < count (arena k) l t := by
    by_contra! g
    have a : (16:ℝ)^(k/8) * ((16:ℝ)^count (arena k) l t)⁻¹ ≥ 1 := by
      rw [← div_eq_mul_inv]
      exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) g)
    exact (not_lt.mpr (a.trans (mul_le_mul_of_nonneg_left c (by positivity)))) b
  change (k:ℝ) ≤ 8 * (count (arena k) l t : ℝ)
  exact_mod_cast (by omega : k ≤ 8 * count (arena k) l t)

def path_charge_stmt : Prop :=
  ∀ {k} {t : Rule k}, 8 ≤ k → regular t → (reply (arena k) t).issued = true →
    ∀ (g l j : Fin k),
      1 ≤ 8*(reply (arena k) t).x.p (some (g,l)) +
        8*(reply (arena k) t).x.p (some (j,l)) +
        visits (arena k) t (some (g,l)) (some j) +
        (8/(k:ℝ))*pulls (arena k) t (some (j,l))

theorem path_charge : path_charge_stmt := by
  intro k t hk q d g l j
  let z := reply (arena k) t
  have p : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn : 0 ≤ (8/(k:ℝ))*pulls (arena k) t (some (j,l)) := by
    unfold pulls
    positivity
  have hv : 0 ≤ visits (arena k) t (some (g,l)) (some j) := by
    unfold visits
    positivity
  have hz := regular_valid q d
  by_cases h : 1/(16*(k:ℝ)^2) < z.y.p (some j)
  · by_cases light : z.x.p (some (g,l)) ≤ 1/8
    · have a := spike_visit q d (spike_bad hk hz light h)
      linarith only [a, hn, z.x.nn (some (g,l)), z.x.nn (some (j,l))]
    linarith only [light, hn, hv, z.x.nn (some (j,l))]
  by_cases light : z.x.p (some (j,l)) ≤ 1/8
  · have a := raised_pulls q d (raised_bad hk hz light (le_of_not_gt h))
    have b : 1 ≤ (8/(k:ℝ))*pulls (arena k) t (some (j,l)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ p, one_mul]
      exact a
    linarith only [b, hv, z.x.nn (some (g,l)), z.x.nn (some (j,l))]
  linarith only [light, hn, hv, z.x.nn (some (g,l))]

def path_work_stmt : Prop :=
  ∀ {k} {t : Rule k}, 8 ≤ k → regular t → (reply (arena k) t).issued = true →
    (k:ℝ)^3 ≤ 12 * (plays (arena k) t : ℝ)

theorem path_work : path_work_stmt := by
  intro k t hk hr hd
  let A := arena k
  let z := reply A t
  let v := visits A t
  let m := pulls A t
  let T : ℝ := plays A t
  have p : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have x : (∑ r : Pair k, z.x.p (some r)) ≤ 1 := by
    rw [other_mass]
    linarith only [z.x.nn none]
  have mv : (∑ r : Pair k, m (some r)) ≤ T := by
    have e := pulls_total A t
    rw [Fintype.sum_option] at e
    change m none + (∑ r : Pair k, m (some r)) = T at e
    have n : 0 ≤ m none := by unfold m pulls; positivity
    linarith only [e,n]
  have vv : (∑ r : Pair k, ∑ j : Fin k, v (some r) (some j)) ≤ T := by
    apply le_trans _ mv
    apply sum_le_sum
    intro r _
    have e := visits_total A t (some r)
    rw [Fintype.sum_option] at e
    change v (some r) none + (∑ j : Fin k, v (some r) (some j)) = m (some r) at e
    have n : 0 ≤ v (some r) none := by unfold v visits; positivity
    linarith only [e,n]
  have h : (∑ r : Pair k, ∑ j : Fin k, (1:ℝ)) ≤
      ∑ r : Pair k, ∑ j : Fin k,
        (8*z.x.p (some r) + 8*z.x.p (some (j,r.2)) +
          v (some r) (some j) + (8/(k:ℝ))*m (some (j,r.2))) :=
    sum_le_sum fun r _ => sum_le_sum fun j _ => path_charge hk hr hd r.1 r.2 j
  have symm (f : Pair k → ℝ) :
      (∑ r : Pair k, ∑ j : Fin k, f (j,r.2)) = (k:ℝ) * ∑ r, f r := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_comm (f := fun l j => f (j,l))]
  have first : (∑ r : Pair k, ∑ _j : Fin k, z.x.p (some r)) =
      (k:ℝ) * ∑ r : Pair k, z.x.p (some r) := by
    simp [← mul_sum]
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [first, symm (fun r => z.x.p (some r)), symm (fun r => m (some r))] at h
  have e : (8/(k:ℝ)) * ((k:ℝ) * ∑ r : Pair k, m (some r)) =
      8 * ∑ r : Pair k, m (some r) := by field_simp
  rw [e] at h
  have lhs : (∑ _r : Pair k, ∑ _j : Fin k, (1:ℝ)) = (k:ℝ)^3 := by
    simp [Pair]
    ring
  rw [lhs] at h
  have a : (8:ℝ) ≤ k := by exact_mod_cast hk
  have cubic : (64:ℝ) * k ≤ (k:ℝ)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show (64:ℝ) ≤ (k:ℝ)^2 by
      nlinarith only [a]) p.le, p]
  change (k:ℝ)^3 ≤ 12*T
  have b : (k:ℝ) * (∑ r : Pair k, z.x.p (some r)) ≤ k := by
    simpa using mul_le_mul_of_nonneg_left x p.le
  linarith only [h,vv,mv,cubic,b]

def censorRisk {k} (t : Rule k) : ℝ :=
  if (reply (arena k) t).issued then 0 else 1

def path_risk_stmt : Prop :=
  ∀ {k} (t : Rule k), 8 ≤ k →
    1 ≤ 12/(k:ℝ)^3 * (plays (arena k) t : ℝ) +
      censorRisk t + ∑ b : Case k, toll b * risk t b

theorem path_risk : path_risk_stmt := by
  intro k t hk
  have p : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hc : 0 ≤ censorRisk t := by unfold censorRisk; split <;> norm_num
  have hw : 0 ≤ 12/(k:ℝ)^3 * (plays (arena k) t : ℝ) := by positivity
  have hn (b : Case k) : 0 ≤ toll b * risk t b := by
    cases b with
    | none =>
      simp only [toll, risk, one_mul]
      unfold rejected
      split <;> norm_num
    | some a =>
      obtain ⟨r,j⟩ := a
      cases j
      · exact mul_nonneg (by change 0 ≤ (16:ℝ)^(k/8); positivity)
          (trial_nn _ _ _ _ (by norm_num) (by norm_num) _)
      · exact mul_nonneg zero_le_one
          (trial_nn _ _ _ _ (by norm_num) (by norm_num) _)
  by_cases hd : (reply (arena k) t).issued = true
  · by_cases h : regular t
    · have z := path_work hk h hd
      have b : 1 ≤ 12/(k:ℝ)^3 * (plays (arena k) t : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
        exact z
      linarith only [b,hc,sum_nonneg (s := univ) (fun b _ => hn b)]
    unfold regular at h
    push Not at h
    obtain ⟨b,hb⟩ := h
    have q := single_le_sum (s := univ) (f := fun b => toll b * risk t b)
      (fun b _ => hn b) (mem_univ b)
    linarith only [q,hb,hc,hw]
  have h : censorRisk t = 1 := by simp [censorRisk,hd]
  linarith only [h,hw,sum_nonneg (s := univ) (fun b _ => hn b)]

open MeasureTheory

def expected_work_stmt : Prop :=
  ∀ {k : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
     (policy : Ω → Rule k) (δ β : ℝ), 8 ≤ k →
    Integrable (fun a => (plays (arena k) (policy a) : ℝ)) μ →
    Integrable (fun a => censorRisk (policy a)) μ →
    (∀ b : Case k, Integrable (fun a => risk (policy a) b) μ) →
    (∫ a, censorRisk (policy a) ∂μ) ≤ β →
    (∀ b : Case k, (∫ a, risk (policy a) b ∂μ) ≤ δ) →
    1 ≤ 12/(k:ℝ)^3 * (∫ a, (plays (arena k) (policy a) : ℝ) ∂μ) +
      β + δ * ∑ b : Case k, toll b

theorem expected_work : expected_work_stmt := by
  intro k Ω _ μ _ policy δ β hk ht hc hr hβ hδ
  let a : ℝ := 12/(k:ℝ)^3
  have h (b : Case k) : 0 ≤ toll b := by
    cases b with
    | none => exact zero_le_one
    | some t =>
      obtain ⟨r,j⟩ := t
      cases j
      · change 0 ≤ (16:ℝ)^(k/8)
        positivity
      · exact zero_le_one
  have hi := integral_mono (integrable_const (1:ℝ))
    (((ht.const_mul a).add hc).add
      (integrable_finset_sum univ (fun b _ => (hr b).const_mul (toll b))))
    (fun x => path_risk (policy x) hk)
  rw [integral_add' ((ht.const_mul a).add hc)
    (integrable_finset_sum univ (fun b _ => (hr b).const_mul (toll b))),
    integral_add' (ht.const_mul a) hc, integral_const_mul,
    integral_finset_sum univ (fun b _ => (hr b).const_mul (toll b))] at hi
  simp only [integral_const_mul, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul] at hi
  have e : (∑ b : Case k, toll b * ∫ x, risk (policy x) b ∂μ) ≤
      δ * ∑ b : Case k, toll b := by
    rw [mul_sum]
    exact sum_le_sum fun b _ => by
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hδ b) (h b)
  exact hi.trans (add_le_add (add_le_add le_rfl hβ) e)

end

end MatrixGames

-- Public statement comparisons and dependency reports.
example : MatrixGames.le_one_stmt := MatrixGames.le_one
#print axioms MatrixGames.le_one
example : MatrixGames.point_pay_stmt := MatrixGames.point_pay
#print axioms MatrixGames.point_pay
example : MatrixGames.pure_against_stmt := MatrixGames.pure_against
#print axioms MatrixGames.pure_against
example : MatrixGames.flip_pay_stmt := MatrixGames.flip_pay
#print axioms MatrixGames.flip_pay
example : MatrixGames.nonnegative_costs_stmt := MatrixGames.nonnegative_costs
#print axioms MatrixGames.nonnegative_costs
example : MatrixGames.bounded_prices_stmt := MatrixGames.bounded_prices
#print axioms MatrixGames.bounded_prices
example : MatrixGames.profile_upper_stmt := MatrixGames.profile_upper
#print axioms MatrixGames.profile_upper
example : MatrixGames.seen_bounds_stmt := MatrixGames.seen_bounds
#print axioms MatrixGames.seen_bounds
example : MatrixGames.score_gain_stmt := MatrixGames.score_gain
#print axioms MatrixGames.score_gain
example : MatrixGames.one_sided_stmt := MatrixGames.one_sided
#print axioms MatrixGames.one_sided
example : MatrixGames.gain_norm_stmt := MatrixGames.gain_norm
#print axioms MatrixGames.gain_norm
example : MatrixGames.gain_center_stmt := MatrixGames.gain_center
#print axioms MatrixGames.gain_center
example : MatrixGames.covered_stmt := MatrixGames.covered
#print axioms MatrixGames.covered
example : MatrixGames.exposed_stmt := MatrixGames.exposed
#print axioms MatrixGames.exposed
example : MatrixGames.influence_stmt := MatrixGames.influence
#print axioms MatrixGames.influence
example : MatrixGames.shift_answer_stmt := MatrixGames.shift_answer
#print axioms MatrixGames.shift_answer
example : MatrixGames.shift_slack_stmt := MatrixGames.shift_slack
#print axioms MatrixGames.shift_slack
example : MatrixGames.shift_other_stmt := MatrixGames.shift_other
#print axioms MatrixGames.shift_other
example : MatrixGames.strict_origin_stmt := MatrixGames.strict_origin
#print axioms MatrixGames.strict_origin
example : MatrixGames.other_mass_stmt := MatrixGames.other_mass
#print axioms MatrixGames.other_mass
example : MatrixGames.first_payoff_stmt := MatrixGames.first_payoff
#print axioms MatrixGames.first_payoff
example : MatrixGames.group_payoff_stmt := MatrixGames.group_payoff
#print axioms MatrixGames.group_payoff
example : MatrixGames.opt_column_stmt := MatrixGames.opt_column
#print axioms MatrixGames.opt_column
example : MatrixGames.column_floor_stmt := MatrixGames.column_floor
#print axioms MatrixGames.column_floor
example : MatrixGames.envelope_stmt := MatrixGames.envelope
#print axioms MatrixGames.envelope
example : MatrixGames.anchor_pay_stmt := MatrixGames.anchor_pay
#print axioms MatrixGames.anchor_pay
example : MatrixGames.anchor_slacks_stmt := MatrixGames.anchor_slacks
#print axioms MatrixGames.anchor_slacks
example : MatrixGames.anchor_valid_stmt := MatrixGames.anchor_valid
#print axioms MatrixGames.anchor_valid
example : MatrixGames.breadth_cost_stmt := MatrixGames.breadth_cost
#print axioms MatrixGames.breadth_cost
example : MatrixGames.slack_below_stmt := MatrixGames.slack_below
#print axioms MatrixGames.slack_below
example : MatrixGames.missing_tax_stmt := MatrixGames.missing_tax
#print axioms MatrixGames.missing_tax
example : MatrixGames.missing_cost_stmt := MatrixGames.missing_cost
#print axioms MatrixGames.missing_cost
example : MatrixGames.column_tax_stmt := MatrixGames.column_tax
#print axioms MatrixGames.column_tax
example : MatrixGames.column_cost_stmt := MatrixGames.column_cost
#print axioms MatrixGames.column_cost
example : MatrixGames.dichotomy_stmt := MatrixGames.dichotomy
#print axioms MatrixGames.dichotomy
example : MatrixGames.point_lower_stmt := MatrixGames.point_lower
#print axioms MatrixGames.point_lower
example : MatrixGames.origin_size_stmt := MatrixGames.origin_size
#print axioms MatrixGames.origin_size
example : MatrixGames.penalty_bound_stmt := MatrixGames.penalty_bound
#print axioms MatrixGames.penalty_bound
example : MatrixGames.anchor_row_budget_stmt := MatrixGames.anchor_row_budget
#print axioms MatrixGames.anchor_row_budget
example : MatrixGames.anchor_column_budget_stmt := MatrixGames.anchor_column_budget
#print axioms MatrixGames.anchor_column_budget
example : MatrixGames.sharp_cost_stmt := MatrixGames.sharp_cost
#print axioms MatrixGames.sharp_cost
example : MatrixGames.spread_cost_stmt := MatrixGames.spread_cost
#print axioms MatrixGames.spread_cost
example : MatrixGames.pure_upper_stmt := MatrixGames.pure_upper
#print axioms MatrixGames.pure_upper
example : MatrixGames.dense_upper_stmt := MatrixGames.dense_upper
#print axioms MatrixGames.dense_upper
example : MatrixGames.switching_profile_stmt := MatrixGames.switching_profile
#print axioms MatrixGames.switching_profile
example : MatrixGames.distortion_stmt := MatrixGames.distortion
#print axioms MatrixGames.distortion
example : MatrixGames.beats_logs_stmt := MatrixGames.beats_logs
#print axioms MatrixGames.beats_logs
example : MatrixGames.high_confidence_stmt := MatrixGames.high_confidence
#print axioms MatrixGames.high_confidence
example : MatrixGames.no_affine_stmt := MatrixGames.no_affine
#print axioms MatrixGames.no_affine
example : MatrixGames.flip_size_stmt := MatrixGames.flip_size
#print axioms MatrixGames.flip_size
example : MatrixGames.variance_lower_stmt := MatrixGames.variance_lower
#print axioms MatrixGames.variance_lower
example : MatrixGames.one_budget_stmt := MatrixGames.one_budget
#print axioms MatrixGames.one_budget
example : MatrixGames.budget_lower_stmt := MatrixGames.budget_lower
#print axioms MatrixGames.budget_lower
example : MatrixGames.portion_size_stmt := MatrixGames.portion_size
#print axioms MatrixGames.portion_size
example : MatrixGames.charge_size_stmt := MatrixGames.charge_size
#print axioms MatrixGames.charge_size
example : MatrixGames.quota_size_stmt := MatrixGames.quota_size
#print axioms MatrixGames.quota_size
example : MatrixGames.portion_nn_stmt := MatrixGames.portion_nn
#print axioms MatrixGames.portion_nn
example : MatrixGames.charge_nn_stmt := MatrixGames.charge_nn
#print axioms MatrixGames.charge_nn
example : MatrixGames.quota_nn_stmt := MatrixGames.quota_nn
#print axioms MatrixGames.quota_nn
example : MatrixGames.entry_allocation_stmt := MatrixGames.entry_allocation
#print axioms MatrixGames.entry_allocation
example : MatrixGames.element_norm_stmt := MatrixGames.element_norm
#print axioms MatrixGames.element_norm
example : MatrixGames.allocated_test_stmt := MatrixGames.allocated_test
#print axioms MatrixGames.allocated_test
example : MatrixGames.enough_for_gain_stmt := MatrixGames.enough_for_gain
#print axioms MatrixGames.enough_for_gain
example : MatrixGames.pooled_design_stmt := MatrixGames.pooled_design
#print axioms MatrixGames.pooled_design
example : MatrixGames.approximation_stmt := MatrixGames.approximation
#print axioms MatrixGames.approximation
example : MatrixGames.budget_compare_stmt := MatrixGames.budget_compare
#print axioms MatrixGames.budget_compare
example : MatrixGames.support_zero_stmt := MatrixGames.support_zero
#print axioms MatrixGames.support_zero
example : MatrixGames.rounding_stmt := MatrixGames.rounding
#print axioms MatrixGames.rounding
example : MatrixGames.batch_variance_stmt := MatrixGames.batch_variance
#print axioms MatrixGames.batch_variance
example : MatrixGames.row_batch_stmt := MatrixGames.row_batch
#print axioms MatrixGames.row_batch
example : MatrixGames.transpose_batch_stmt := MatrixGames.transpose_batch
#print axioms MatrixGames.transpose_batch
example : MatrixGames.column_batch_stmt := MatrixGames.column_batch
#print axioms MatrixGames.column_batch
example : MatrixGames.polar_bound_stmt := MatrixGames.polar_bound
#print axioms MatrixGames.polar_bound
example : MatrixGames.lower_distance_stmt := MatrixGames.lower_distance
#print axioms MatrixGames.lower_distance
example : MatrixGames.shift_score_stmt := MatrixGames.shift_score
#print axioms MatrixGames.shift_score
example : MatrixGames.shift_energy_stmt := MatrixGames.shift_energy
#print axioms MatrixGames.shift_energy
example : MatrixGames.score_add_stmt := MatrixGames.score_add
#print axioms MatrixGames.score_add
example : MatrixGames.perturbed_slack_stmt := MatrixGames.perturbed_slack
#print axioms MatrixGames.perturbed_slack
example : MatrixGames.alternative_cost_stmt := MatrixGames.alternative_cost
#print axioms MatrixGames.alternative_cost
example : MatrixGames.score_robust_stmt := MatrixGames.score_robust
#print axioms MatrixGames.score_robust
example : MatrixGames.trial_nn_stmt := MatrixGames.trial_nn
#print axioms MatrixGames.trial_nn
example : MatrixGames.matched_path_stmt := MatrixGames.matched_path
#print axioms MatrixGames.matched_path
example : MatrixGames.pulls_total_stmt := MatrixGames.pulls_total
#print axioms MatrixGames.pulls_total
example : MatrixGames.visits_total_stmt := MatrixGames.visits_total
#print axioms MatrixGames.visits_total
example : MatrixGames.all_visits_stmt := MatrixGames.all_visits
#print axioms MatrixGames.all_visits
example : MatrixGames.valid_upper_stmt := MatrixGames.valid_upper
#print axioms MatrixGames.valid_upper
example : MatrixGames.push_score_stmt := MatrixGames.push_score
#print axioms MatrixGames.push_score
example : MatrixGames.spike_bad_stmt := MatrixGames.spike_bad
#print axioms MatrixGames.spike_bad
example : MatrixGames.raised_bad_stmt := MatrixGames.raised_bad
#print axioms MatrixGames.raised_bad
example : MatrixGames.regular_valid_stmt := MatrixGames.regular_valid
#print axioms MatrixGames.regular_valid
example : MatrixGames.spike_visit_stmt := MatrixGames.spike_visit
#print axioms MatrixGames.spike_visit
example : MatrixGames.raised_pulls_stmt := MatrixGames.raised_pulls
#print axioms MatrixGames.raised_pulls
example : MatrixGames.path_charge_stmt := MatrixGames.path_charge
#print axioms MatrixGames.path_charge
example : MatrixGames.path_work_stmt := MatrixGames.path_work
#print axioms MatrixGames.path_work
example : MatrixGames.path_risk_stmt := MatrixGames.path_risk
#print axioms MatrixGames.path_risk
example : MatrixGames.expected_work_stmt := MatrixGames.expected_work
#print axioms MatrixGames.expected_work

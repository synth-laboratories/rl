import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-! Exact discounted planning and simultaneous policy selection.
An action index may be padded with copies of admissible actions.
The kernel stores the discounted transition rows. -/

open Finset Filter
open scoped Topology
open scoped Classical

namespace CommonPolicies
noncomputable section

structure Model (S A : Type) [Fintype S] where
  B : S → A → S → ℝ
  r : S → A → ℝ
  positive : ∀ i a j, 0 ≤ B i a j
  loss : ∀ i a, ∑ j, B i a j < 1

section Discount
variable {S A : Type} [Fintype S]

def discounted (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)
    (p : ∀ i a j, 0 ≤ P i a j) (q : ∀ i a, ∑ j, P i a j = 1)
    (g : 0 ≤ γ) (h : γ < 1) : Model S A where
  B i a j := γ * P i a j
  r := r
  positive i a j := mul_nonneg g (p i a j)
  loss i a := by rw [← mul_sum, q, mul_one]; exact h

def score (M : Model S A) (v : S → ℝ) (i : S) (a : A) :=
  M.r i a + ∑ j, M.B i a j * v j

def feasible (M : Model S A) (v : S → ℝ) : Prop :=
  ∀ i a, score M v i a ≤ v i

def evaluated (M : Model S A) (π : S → A) (v : S → ℝ) : Prop :=
  ∀ i, score M v i (π i) = v i

def optimal (M : Model S A) (π : S → A) : Prop :=
  ∃ v, evaluated M π v ∧ feasible M v

def discounted_score_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (P : S → A → S → ℝ) (r : S → A → ℝ)
    (γ : ℝ) (p : ∀ i a j, 0 ≤ P i a j) (q : ∀ i a, ∑ j, P i a j = 1)
    (g : 0 ≤ γ) (h : γ < 1) (v : S → ℝ) (i : S) (a : A),
    score (discounted P r γ p q g h) v i a = r i a + γ * ∑ j, P i a j * v j

theorem discounted_score : discounted_score_stmt := by
  intro S A _ P r γ p q g h v i a
  simp only [score, discounted, mul_sum, mul_assoc]

def comparison_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (M : Model S A)
    (π : S → A) (v w : S → ℝ),
    (∀ i, v i ≤ score M v i (π i)) →
    (∀ i, score M w i (π i) ≤ w i) → v ≤ w

theorem comparison : comparison_stmt := by
  intro S A _ M π v w hv hw i
  by_contra! bad
  obtain ⟨s, _, hs⟩ := exists_max_image univ (fun j => v j - w j) ⟨i, mem_univ _⟩
  have hp : 0 < v s - w s := lt_of_lt_of_le (sub_pos.mpr bad) (hs i (mem_univ _))
  have ha : (∑ j, M.B s (π s) j * v j) - (∑ j, M.B s (π s) j * w j) <
      v s - w s := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ j, M.B s (π s) j * (v s - w s) := by
        exact sum_le_sum fun j hj => by
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (hs j hj) (M.positive s (π s) j)
      _ = (∑ j, M.B s (π s) j) * (v s - w s) := (sum_mul _ _ _).symm
      _ < _ := mul_lt_of_lt_one_left hp (M.loss s (π s))
  have h1 := hv s
  have h2 := hw s
  unfold score at h1 h2
  linarith

def evaluated_unique_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (M : Model S A)
    (π : S → A) (v w : S → ℝ),
    evaluated M π v → evaluated M π w → v = w

theorem evaluated_unique : evaluated_unique_stmt := by
  intro S A _ M π v w hv hw
  exact le_antisymm
    (comparison M π v w (fun i => (hv i).ge) (fun i => (hw i).le))
    (comparison M π w v (fun i => (hw i).ge) (fun i => (hv i).le))

def optimal_iff_tight_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (M : Model S A) (π σ : S → A) (v : S → ℝ),
    evaluated M π v → feasible M v → (optimal M σ ↔ evaluated M σ v)

theorem optimal_iff_tight : optimal_iff_tight_stmt := by
  intro S A _ M π σ v e f
  constructor
  · rintro ⟨w, h, g⟩
    have eq : v = w := le_antisymm
      (comparison M π v w (fun i => (e i).ge) (fun i => g _ _))
      (comparison M σ w v (fun i => (h i).ge) (fun i => f _ _))
    exact eq.symm ▸ h
  · exact fun h => ⟨v, h, f⟩

end Discount

section Flow

structure Certificate {S A : Type} [Fintype S] [Fintype A]
    (M : Model S A) (v : S → ℝ) (y : S → A → ℝ) : Prop where
  primal : feasible M v
  dual : ∀ i a, 0 ≤ y i a
  slack : ∀ i a, y i a * (v i - score M v i a) = 0
  flow : ∀ j, ∑ a, y j a = 1 + ∑ i, ∑ a, M.B i a j * y i a

def positive_row_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A]
    {M : Model S A} {v : S → ℝ} {y : S → A → ℝ},
    Certificate M v y → ∀ i, ∃ a, 0 < y i a

theorem positive_row : positive_row_stmt := by
  intro S A _ _ M v y c i
  have h : 0 ≤ ∑ j, ∑ a, M.B j a i * y j a :=
    sum_nonneg fun j _ => sum_nonneg fun a _ => mul_nonneg (M.positive j a i) (c.dual j a)
  by_contra! he
  have a : ∑ b, y i b ≤ 0 := sum_nonpos fun b _ => he b
  linarith [c.flow i]

def recover_policy_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A]
    {M : Model S A} {v : S → ℝ} {y : S → A → ℝ},
    Certificate M v y → ∃ π : S → A, (∀ i, 0 < y i (π i)) ∧
      evaluated M π v ∧ optimal M π ∧
      (∀ σ : S → A, optimal M σ ↔ evaluated M σ v)

theorem recover_policy : recover_policy_stmt := by
  intro S A _ _ M v y c
  choose π hp using positive_row c
  have e : evaluated M π v := by
    intro i
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (c.slack i (π i))).resolve_left
      (hp i).ne')).symm
  exact ⟨π, hp, e, ⟨v, e, c.primal⟩, fun σ => optimal_iff_tight M π σ v e c.primal⟩

def strict_support_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A]
    {M : Model S A} {v : S → ℝ} {y : S → A → ℝ},
    Certificate M v y → (∀ i a, 0 < y i a + (v i - score M v i a)) →
    ∀ σ, optimal M σ ↔ ∀ i, 0 < y i (σ i)

theorem strict_support : strict_support_stmt := by
  intro S A _ _ M v y c h σ
  obtain ⟨π, _, _, _, ht⟩ := recover_policy c
  rw [ht σ]
  constructor
  · intro e i
    simpa only [e i, sub_self, add_zero] using h i (σ i)
  · intro p i
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (c.slack i (σ i))).resolve_left
      (p i).ne')).symm

def least_vector_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A]
    {M : Model S A} {v : S → ℝ} {y : S → A → ℝ},
    Certificate M v y → ∀ x, feasible M x → v ≤ x ∧
      ∑ i, v i ≤ ∑ i, x i ∧ ((∑ i, v i) = ∑ i, x i ↔ v = x)

theorem least_vector : least_vector_stmt := by
  intro S A _ _ M v y c x h
  obtain ⟨π, _, e, _, _⟩ := recover_policy c
  have l := comparison M π v x (fun i => (e i).ge) (fun i => h _ _)
  refine ⟨l, sum_le_sum (fun i _ => l i), ?_⟩
  constructor
  · intro eq
    funext i
    by_contra bad
    exact (sum_lt_sum (fun j _ => l j) ⟨i, mem_univ _, lt_of_le_of_ne (l i) bad⟩).ne eq
  · rintro rfl
    rfl

def flow_identity_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A]
    {M : Model S A} {v : S → ℝ} {y : S → A → ℝ},
    Certificate M v y → ∀ x : S → ℝ, (∑ i, x i) =
      ∑ i, ∑ a, y i a * (x i - ∑ j, M.B i a j * x j)

theorem flow_identity : flow_identity_stmt := by
  intro S A _ _ M v y c x
  have balance (j : S) : x j =
      (∑ a, y j a * x j) - ∑ i, ∑ a, y i a * (M.B i a j * x j) := by
    have k := congrArg (fun z : ℝ => z * x j) (c.flow j)
    simp only [add_mul, sum_mul, one_mul] at k
    rw [k]
    simp only [mul_left_comm (y _ _) (M.B _ _ _), mul_assoc]
    ring
  simp only [mul_sub, mul_sum, sum_sub_distrib]
  conv_lhs => arg 2; ext j; rw [balance j]
  rw [sum_sub_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

def duality_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A]
    {M : Model S A} {v : S → ℝ} {y : S → A → ℝ},
    Certificate M v y → (∑ i, v i) = ∑ i, ∑ a, y i a * M.r i a

theorem duality : duality_stmt := by
  intro S A _ _ M v y c
  rw [flow_identity c v]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  have h := c.slack i a
  unfold score at h
  linear_combination h

end Flow

section Values
variable {S A : Type} [Fintype S]

def system (M : Model S A) (π : S → A) : Matrix S S ℝ :=
  1 - Matrix.of (fun i => M.B i (π i))

def value (M : Model S A) (π : S → A) : S → ℝ :=
  ((system M π)⁻¹).mulVec (fun i => M.r i (π i))

lemma system_apply (M : Model S A) (π : S → A) (v : S → ℝ) (i : S) :
    (system M π).mulVec v i = v i - ∑ j, M.B i (π i) j * v j := by
  rw [system, Matrix.sub_mulVec, Matrix.one_mulVec]
  rfl

def policy_det_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (M : Model S A) (π : S → A), (system M π).det ≠ 0

theorem policy_det : policy_det_stmt := by
  intro S A _ M π
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  let M' : Model S A := { M with r := fun i _ => (system M π).mulVec v i }
  apply evaluated_unique M' π
  · intro i
    change (system M π).mulVec v i + (∑ j, M.B i (π i) j * v j) = v i
    rw [system_apply, sub_add_cancel]
  · intro i
    change (system M π).mulVec v i + (∑ j, M.B i (π i) j * w j) = w i
    rw [h, system_apply, sub_add_cancel]

def policy_solution_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (M : Model S A) (π : S → A),
    (system M π).mulVec (value M π) = (fun i => M.r i (π i))

theorem policy_solution : policy_solution_stmt := by
  intro S A _ M π
  unfold value
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (policy_det M π)),
    Matrix.one_mulVec]

def policy_value_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (M : Model S A) (π : S → A),
    evaluated M π (value M π)

theorem policy_value : policy_value_stmt := by
  intro S A _ M π i
  have h := congrFun (policy_solution M π) i
  rw [system_apply] at h
  unfold score
  exact (sub_eq_iff_eq_add.mp h).symm

def optimal_feasible_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (M : Model S A) (π : S → A),
    optimal M π ↔ feasible M (value M π)

theorem optimal_feasible : optimal_feasible_stmt := by
  intro S A _ M π
  constructor
  · rintro ⟨v, e, f⟩
    rw [evaluated_unique M π _ v (policy_value M π) e]
    exact f
  · exact fun f => ⟨value M π, policy_value M π, f⟩

def policy_order_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (M : Model S A) (π σ : S → A),
    optimal M π → value M σ ≤ value M π

theorem policy_order : policy_order_stmt := by
  intro S A _ M π σ h
  exact comparison M σ _ _ (fun i => (policy_value M σ i).ge)
    (fun i => (optimal_feasible M π).mp h i (σ i))

def exists_optimal_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (M : Model S A), ∃ π, optimal M π

theorem exists_optimal : exists_optimal_stmt := by
  intro S A _ _ _ M
  obtain ⟨π, _, hp⟩ := exists_max_image univ
    (fun π : S → A => ∑ i, value M π i) univ_nonempty
  refine ⟨π, (optimal_feasible M π).mpr ?_⟩
  intro i a
  by_contra! bad
  let σ := Function.update π i a
  have up : ∀ j, value M π j ≤ score M (value M π) j (σ j) := by
    intro j
    by_cases hj : j = i
    · simpa [σ, hj] using bad.le
    · simpa [σ, hj] using (policy_value M π j).ge
  have h := comparison M σ (value M π) (value M σ) up
    (fun j => (policy_value M σ j).le)
  have eq : value M π = value M σ := by
    funext j
    by_contra ne
    have hlt := sum_lt_sum (fun k _ => h k) ⟨j, mem_univ _, lt_of_le_of_ne (h j) ne⟩
    exact (not_lt_of_ge (hp σ (mem_univ _))) hlt
  have e := policy_value M σ i
  rw [← eq, show σ i = a from Function.update_self ..] at e
  exact bad.ne e.symm

def bellman_lp_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (M : Model S A) (v : S → ℝ),
    (feasible M v ∧ ∀ w : S → ℝ, feasible M w → ∑ i, v i ≤ ∑ i, w i) ↔
      (feasible M v ∧ ∃ π, evaluated M π v)

theorem bellman_lp : bellman_lp_stmt := by
  intro S A _ _ _ M v
  constructor
  · rintro ⟨fv, low⟩
    obtain ⟨π, w, e, f⟩ := exists_optimal M
    have h := comparison M π w v (fun i => (e i).ge) (fun i => fv _ _)
    have eq : w = v := by
      funext j
      by_contra ne
      have hlt := sum_lt_sum (fun k _ => h k) ⟨j, mem_univ _, lt_of_le_of_ne (h j) ne⟩
      exact (not_lt_of_ge (low w f)) hlt
    exact ⟨fv, π, eq ▸ e⟩
  · rintro ⟨fv, π, e⟩
    exact ⟨fv, fun w f => sum_le_sum fun i _ =>
      comparison M π v w (fun j => (e j).ge) (fun j => f _ _) i⟩

end Values

/-! Policy comparisons on polynomial curves. The model only has to
interpolate its polynomial coefficients on the closed parameter segment. -/

structure PathData {S A : Type} [Fintype S] (F : ℝ → Model S A) where
  B : S → A → S → Polynomial ℝ
  r : S → A → Polynomial ℝ
  kernel : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i a j, (B i a j).eval t = (F t).B i a j
  reward : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i a, (r i a).eval t = (F t).r i a

section Path
variable {S A : Type} [Fintype S] {F : ℝ → Model S A}

def polyMatrix (D : PathData F) (π : S → A) : Matrix S S (Polynomial ℝ) :=
  1 - Matrix.of (fun i => D.B i (π i))

def numerator (D : PathData F) (π : S → A) :=
  (polyMatrix D π).adjugate.mulVec (fun i => D.r i (π i))

def gapPoly (D : PathData F) (π : S → A) (i : S) (a : A) :=
  (polyMatrix D π).det * (numerator D π i -
    (D.r i a * (polyMatrix D π).det + ∑ j, D.B i a j * numerator D π j))

lemma path_matrix (D : PathData F) (π : S → A) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Polynomial.evalRingHom t).mapMatrix (polyMatrix D π) = system (F t) π := by
  unfold polyMatrix system
  rw [map_sub, map_one]
  congr 1
  ext i j
  exact D.kernel t ht i (π i) j

def determinant_path_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] {F : ℝ → Model S A}
    (D : PathData F) (π : S → A) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    (polyMatrix D π).det.eval t = (system (F t) π).det

theorem determinant_path : determinant_path_stmt := by
  intro S A _ F D π t ht
  change Polynomial.evalRingHom t _ = _
  rw [RingHom.map_det, path_matrix D π t ht]

def cramer_path_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] {F : ℝ → Model S A}
    (D : PathData F) (π : S → A) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    ∀ i, (numerator D π i).eval t = (system (F t) π).det * value (F t) π i

theorem cramer_path : cramer_path_stmt := by
  intro S A _ F D π t ht i
  let f := Polynomial.evalRingHom t
  change f ((polyMatrix D π).adjugate.mulVec (fun k => D.r k (π k)) i) = _
  rw [RingHom.map_mulVec]
  have ha : (polyMatrix D π).adjugate.map f = (system (F t) π).adjugate := by
    change f.mapMatrix _ = _
    rw [RingHom.map_adjugate, path_matrix D π t ht]
  have hr : f ∘ (fun k => D.r k (π k)) = (system (F t) π).mulVec (value (F t) π) := by
    rw [policy_solution]
    funext j
    exact D.reward t ht j (π j)
  rw [ha, hr, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

def gap_path_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] {F : ℝ → Model S A}
    (D : PathData F) (π : S → A) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    ∀ i a, (gapPoly D π i a).eval t =
      (system (F t) π).det ^ 2 * (value (F t) π i - score (F t) (value (F t) π) i a)

theorem gap_path : gap_path_stmt := by
  intro S A _ F D π t ht i a
  have eva : Polynomial.eval t (∑ j, D.B i a j * numerator D π j) =
      ∑ j, Polynomial.eval t (D.B i a j * numerator D π j) :=
    map_sum (Polynomial.evalRingHom t) _ _
  unfold gapPoly score
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, eva,
    determinant_path D π t ht, cramer_path D π t ht, D.reward t ht, D.kernel t ht]
  have s : (∑ j, (F t).B i a j * ((system (F t) π).det * value (F t) π j)) =
      (system (F t) π).det * (∑ j, (F t).B i a j * value (F t) π j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [s]
  ring

def path_test_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] {F : ℝ → Model S A}
    (D : PathData F) (π : S → A) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    (optimal (F t) π ↔ ∀ i a, 0 ≤ (gapPoly D π i a).eval t)

theorem path_test : path_test_stmt := by
  intro S A _ F D π t ht
  rw [optimal_feasible]
  unfold feasible
  simp_rw [gap_path D π t ht, mul_nonneg_iff_of_pos_left
    (sq_pos_of_ne_zero (policy_det (F t) π)), sub_nonneg]

end Path

section Local
variable {S A : Type} [Fintype S] [Fintype A]

def choices (M : Model S A) : Finset (S → A) := univ.filter (optimal M)

@[simp] lemma mem_choices {M : Model S A} {π : S → A} :
    π ∈ choices M ↔ optimal M π := by simp [choices]

def local_refinement_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] {F : ℝ → Model S A},
    PathData F → ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      choices (F t) ⊆ choices (F 0)

theorem local_refinement : local_refinement_stmt := by
  intro S A _ _ F D
  have h (π : S → A) : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      optimal (F t) π → optimal (F 0) π := by
    by_cases hp : optimal (F 0) π
    · exact Eventually.of_forall fun _ _ _ => hp
    rw [path_test D π 0 ⟨le_rfl, zero_le_one⟩] at hp
    push_neg at hp
    obtain ⟨i, a, ha⟩ := hp
    have e : ∀ᶠ t in 𝓝 (0 : ℝ), (gapPoly D π i a).eval t < 0 :=
      (gapPoly D π i a).continuous.continuousAt.eventually (gt_mem_nhds ha)
    exact e.mono fun t ht ht' H =>
      (ht.not_ge ((path_test D π t ht').mp H i a)).elim
  filter_upwards [eventually_all.mpr h] with t ht hseg π hπ
  exact mem_choices.mpr (ht π hseg (mem_choices.mp hπ))

def disappearing_poly_stmt : Prop :=
  ∀ p : Polynomial ℝ,
    (∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → p.eval t = 0) → p = 0

theorem disappearing_poly : disappearing_poly_stmt := by
  intro p hp
  obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff.mp hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.Ioo_infinite (lt_min he zero_lt_one)).mono
  intro y hy
  have hl : 0 < y := hy.1
  have hu := lt_min_iff.mp hy.2
  exact hε (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hl] using hu.1)
    ⟨hl.le, hu.2.le⟩

def continuation_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] {F : ℝ → Model S A} (π σ : S → A),
    PathData F →
    (∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      optimal (F t) π ∧ optimal (F t) σ) →
    value (F 1) π = value (F 1) σ

theorem continuation : continuation_stmt := by
  intro S A _ F π σ D h
  have vanish (i : S) : gapPoly D π i (σ i) = 0 := by
    apply disappearing_poly
    filter_upwards [h] with t ht hseg
    obtain ⟨hπ, hσ⟩ := ht hseg
    have hv := (optimal_iff_tight (F t) π σ _ (policy_value (F t) π)
      ((optimal_feasible (F t) π).mp hπ)).mp hσ
    rw [gap_path D π t hseg, hv i, sub_self, mul_zero]
  apply evaluated_unique (F 1) σ _ _ _ (policy_value (F 1) σ)
  intro i
  have he : (gapPoly D π i (σ i)).eval 1 = 0 := by rw [vanish i, Polynomial.eval_zero]
  rw [gap_path D π 1 ⟨zero_le_one, le_rfl⟩] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (pow_ne_zero _ (policy_det (F 1) π)))).symm

def same_value_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (M : Model S A) (π σ : S → A),
    value M π = value M σ → (optimal M π ↔ optimal M σ)

theorem same_value : same_value_stmt := by
  intro S A _ M π σ e
  rw [optimal_feasible, optimal_feasible, e]

end Local

/-! The inclusion-minimal sets of optimal policies give disjoint
witnesses. This proof uses polynomial continuation along each segment.
It needs neither connectedness of the individual optimality sets nor
a finite grid of model parameters. -/

section Families
variable {S A X : Type} [Fintype S] [Fintype A]

def joined (M : X → Model S A) : Prop :=
  ∀ x y : X, ∃ c : ℝ → X, c 0 = x ∧ c 1 = y ∧ Nonempty (PathData (M ∘ c))

def witness (M : X → Model S A) (x : X) : Prop :=
  ∀ π ∈ choices (M x), ∀ σ ∈ choices (M x), ∀ y, value (M y) π = value (M y) σ

def refines (M : X → Model S A) (z x : X) : Prop :=
  choices (M z) ⊆ choices (M x)

def minimal_essential_stmt : Prop :=
  ∀ {S A X : Type} [Fintype S] [Fintype A] (M : X → Model S A),
    joined M → ∀ z, (∀ y, refines M y z → refines M z y) → witness M z

theorem minimal_essential : minimal_essential_stmt := by
  intro S A X _ _ M h z low π hp σ hs y
  obtain ⟨c, c0, c1, ⟨D⟩⟩ := h z y
  have e : value ((M ∘ c) 1) π = value ((M ∘ c) 1) σ := by
    apply continuation π σ D
    filter_upwards [local_refinement D] with t ht hseg
    have hz : refines M (c t) z := by
      simpa only [Function.comp_apply, c0, refines] using ht hseg
    exact ⟨mem_choices.mp (low _ hz hp), mem_choices.mp (low _ hz hs)⟩
  simpa only [Function.comp_apply, c1] using e

def refine_witness_stmt : Prop :=
  ∀ {S A X : Type} [Fintype S] [Fintype A] (M : X → Model S A),
    joined M → ∀ x, ∃ z, witness M z ∧ refines M z x

theorem refine_witness : refine_witness_stmt := by
  intro S A X _ _ M h x
  let F : Finset (Finset (S → A)) :=
    (choices (M x)).powerset.filter (fun U => ∃ y, choices (M y) = U)
  have hx : choices (M x) ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), x, rfl⟩
  obtain ⟨U, hU, low⟩ := exists_min_image F Finset.card ⟨_, hx⟩
  obtain ⟨hsub, z, rfl⟩ := mem_filter.mp hU
  refine ⟨z, minimal_essential M h z ?_, mem_powerset.mp hsub⟩
  intro y hy
  have hyF : choices (M y) ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans hy (mem_powerset.mp hsub)), y, rfl⟩
  have he := Finset.eq_of_subset_of_card_le hy (low _ hyF)
  exact he.ge

def disjoint_choices_stmt : Prop :=
  ∀ {S A X : Type} [Fintype S] [Fintype A] (M : X → Model S A) (x y : X),
    witness M x → witness M y →
    (choices (M x) = choices (M y) ∨ Disjoint (choices (M x)) (choices (M y)))

theorem disjoint_choices : disjoint_choices_stmt := by
  intro S A X _ _ M x y hx hy
  by_cases d : Disjoint (choices (M x)) (choices (M y))
  · exact Or.inr d
  obtain ⟨π, hp, hq⟩ := Finset.not_disjoint_iff.mp d
  left
  ext σ
  exact ⟨fun hs => mem_choices.mpr ((same_value (M y) π σ (hx π hp σ hs y)).mp
    (mem_choices.mp hq)), fun hs => mem_choices.mpr ((same_value (M x) π σ
    (hy π hq σ hs x)).mp (mem_choices.mp hp))⟩

def pair_test_stmt : Prop :=
  ∀ {S A X : Type} [Fintype S] [Fintype A] [Nonempty A] (M : X → Model S A),
    joined M → ((∃ π, ∀ x, optimal (M x) π) ↔
      ∀ x y, ∃ σ, optimal (M x) σ ∧ optimal (M y) σ)

theorem pair_test : pair_test_stmt := by
  intro S A X _ _ _ M h
  constructor
  · rintro ⟨π, hp⟩ x y
    exact ⟨π, hp x, hp y⟩
  · intro hpair
    cases isEmpty_or_nonempty X with
    | inl he => exact ⟨Classical.arbitrary _, fun x => isEmptyElim x⟩
    | inr hex =>
      obtain ⟨x⟩ := hex
      obtain ⟨z, hz, _⟩ := refine_witness M h x
      obtain ⟨π, hp⟩ := exists_optimal (M z)
      refine ⟨π, fun y => ?_⟩
      obtain ⟨σ, hσ, hy⟩ := hpair z y
      exact (same_value (M y) π σ (hz π (mem_choices.mpr hp) σ (mem_choices.mpr hσ) y)).mpr hy

end Families

section Packing
variable {S A X : Type} [Fintype S] [Fintype A]

def menu (M : X → Model S A) (L : Finset (S → A)) : Prop :=
  ∀ x, ∃ π ∈ L, optimal (M x) π

def incompatible (M : X → Model S A) (W : Finset X) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, x ≠ y → Disjoint (choices (M x)) (choices (M y))

def essentialSets (M : X → Model S A) : Finset (Finset (S → A)) :=
  univ.filter fun U => ∃ x, witness M x ∧ choices (M x) = U

@[simp] lemma mem_essential {M : X → Model S A} {U : Finset (S → A)} :
    U ∈ essentialSets M ↔ ∃ x, witness M x ∧ choices (M x) = U := by
  simp only [essentialSets, mem_filter, mem_univ, true_and]

def packing_bound_stmt : Prop :=
  ∀ {S A X : Type} [Fintype S] [Fintype A] [Nonempty A] (M : X → Model S A)
    (W : Finset X) (L : Finset (S → A)),
    incompatible M W → menu M L → W.card ≤ L.card

theorem packing_bound : packing_bound_stmt := by
  intro S A X _ _ _ M W L sep cov
  choose f hf hv using cov
  apply card_le_card_of_injOn f (fun x _ => hf x)
  intro x hx y hy e
  by_contra h
  have h1 := mem_choices.mpr (hv x)
  have h2 : f x ∈ choices (M y) := e.symm ▸ mem_choices.mpr (hv y)
  exact Finset.disjoint_left.mp (sep x hx y hy h) h1 h2

def covering_witnesses_stmt : Prop :=
  ∀ {S A X : Type} [Fintype S] [Fintype A] [Nonempty A]
    (M : X → Model S A), joined M →
    ∃ L, menu M L ∧ L.card ≤ (essentialSets M).card

theorem covering_witnesses : covering_witnesses_stmt := by
  intro S A X _ _ _ M join
  have hp (U : Finset (S → A)) (hU : U ∈ essentialSets M) : ∃ π, π ∈ U := by
    obtain ⟨x, _, rfl⟩ := mem_essential.mp hU
    obtain ⟨π, h⟩ := exists_optimal (M x)
    exact ⟨π, mem_choices.mpr h⟩
  choose! f hf using hp
  refine ⟨(essentialSets M).image f, ?_, card_image_le⟩
  intro x
  obtain ⟨y, hy, sub⟩ := refine_witness M join x
  have h := mem_essential.mpr ⟨y, hy, rfl⟩
  exact ⟨_, mem_image_of_mem f h, mem_choices.mp (sub (hf _ h))⟩

def packing_witnesses_stmt : Prop :=
  ∀ {S A X : Type} [Fintype S] [Fintype A] [Nonempty X]
    (M : X → Model S A),
    ∃ W, incompatible M W ∧ W.card = (essentialSets M).card

theorem packing_witnesses : packing_witnesses_stmt := by
  intro S A X _ _ _ M
  have hp (U : Finset (S → A)) (hU : U ∈ essentialSets M) :=
    mem_essential.mp hU
  choose! f hf he using hp
  refine ⟨(essentialSets M).image f, ?_, card_image_iff.mpr ?_⟩
  · intro x hx y hy hne
    obtain ⟨U, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨V, hv, rfl⟩ := mem_image.mp hy
    refine (disjoint_choices M _ _ (hf U hu) (hf V hv)).resolve_left ?_
    intro h
    rw [he U hu, he V hv] at h
    exact hne (congrArg f h)
  · intro U hu V hv h
    exact (he U hu).symm.trans ((congrArg (fun x => choices (M x)) h).trans (he V hv))

def menu_minimax_stmt : Prop :=
  ∀ {S A X : Type} [Fintype S] [Fintype A] [Nonempty A] [Nonempty X]
    (M : X → Model S A), joined M →
    ∃ (L : Finset (S → A)) (W : Finset X),
      menu M L ∧ incompatible M W ∧ L.card = (essentialSets M).card ∧
      W.card = L.card ∧ (∀ K, menu M K → L.card ≤ K.card) ∧
      (∀ Z, incompatible M Z → Z.card ≤ W.card)

theorem menu_minimax : menu_minimax_stmt := by
  intro S A X _ _ _ _ M join
  obtain ⟨L, cov, ub⟩ := covering_witnesses M join
  obtain ⟨W, inc, eq⟩ := packing_witnesses M
  have lower := packing_bound M W L inc cov
  have size : W.card = L.card := le_antisymm lower (ub.trans eq.ge)
  refine ⟨L, W, cov, inc, size.symm.trans eq, size, ?_, ?_⟩
  · intro K hK
    exact size ▸ packing_bound M W K inc hK
  · intro Z hZ
    rw [size]
    exact packing_bound M Z L hZ cov

end Packing

section Box
variable {I S A : Type} [Fintype S]

def Cube (I : Type) := {x : I → ℝ // ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}

instance instCubeNonempty (I : Type) : Nonempty (Cube I) :=
  ⟨⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩⟩⟩

def coordinate (x : Cube I) : I → ℝ := x.val

def segment (x y : Cube I) (t : ℝ) : Cube I :=
  if h : t ∈ Set.Icc (0 : ℝ) 1 then
    ⟨fun j => (1-t) * coordinate x j + t * coordinate y j, fun j => by
      have ht := h.1
      have hs := sub_nonneg.mpr h.2
      have hx : coordinate x j ∈ Set.Icc (0 : ℝ) 1 := x.property j
      have hy : coordinate y j ∈ Set.Icc (0 : ℝ) 1 := y.property j
      refine ⟨add_nonneg (mul_nonneg hs hx.1) (mul_nonneg ht hy.1), ?_⟩
      calc
        _ ≤ (1 - t) * 1 + t * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hx.2 hs) (mul_le_mul_of_nonneg_left hy.2 ht)
        _ = 1 := by ring⟩
  else x

def restrictLine (x y : Cube I) : MvPolynomial I ℝ →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j =>
    (1 - Polynomial.X) * Polynomial.C (coordinate x j) +
      Polynomial.X * Polynomial.C (coordinate y j))

def restrict_eval_stmt : Prop :=
  ∀ {I : Type} (x y : Cube I) (p : MvPolynomial I ℝ) (t : ℝ),
    t ∈ Set.Icc (0 : ℝ) 1 → (restrictLine x y p).eval t =
      MvPolynomial.eval (coordinate (segment x y t)) p

theorem restrict_eval : restrict_eval_stmt := by
  intro I x y p t h
  have ident : (Polynomial.evalRingHom t).comp (Polynomial.C : ℝ →+* Polynomial ℝ) =
      RingHom.id ℝ := by
    ext a
    exact Polynomial.eval_C
  change Polynomial.evalRingHom t (restrictLine x y p) = _
  unfold restrictLine MvPolynomial.eval
  rw [MvPolynomial.map_eval₂Hom, ident]
  congr 2
  funext j
  simp [segment, h, coordinate]
  exact mul_comm _ _

structure PolynomialData {I S A : Type} [Fintype S] (M : Cube I → Model S A) where
  B : S → A → S → MvPolynomial I ℝ
  r : S → A → MvPolynomial I ℝ
  kernel : ∀ x i a j, MvPolynomial.eval (coordinate x) (B i a j) = (M x).B i a j
  reward : ∀ x i a, MvPolynomial.eval (coordinate x) (r i a) = (M x).r i a

def box_joined_stmt : Prop :=
  ∀ {I S A : Type} [Fintype S] (M : Cube I → Model S A),
    PolynomialData M → joined M

theorem box_joined : box_joined_stmt := by
  intro I S A _ M D x y
  refine ⟨segment x y, ?_, ?_, ⟨?_⟩⟩
  · change (segment x y 0 : {x : I → ℝ // _}) = x
    apply Subtype.ext
    funext j
    simp [segment, coordinate]
  · change (segment x y 1 : {x : I → ℝ // _}) = y
    apply Subtype.ext
    funext j
    simp [segment, coordinate]
  · refine ⟨fun i a j => restrictLine x y (D.B i a j), fun i a => restrictLine x y (D.r i a),
        ?_, ?_⟩
    · intro t ht i a j
      exact (restrict_eval x y _ t ht).trans (D.kernel _ i a j)
    · intro t ht i a
      exact (restrict_eval x y _ t ht).trans (D.reward _ i a)

def box_minimax_stmt : Prop :=
  ∀ {I S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (M : Cube I → Model S A), PolynomialData M →
    ∃ (L : Finset (S → A)) (W : Finset (Cube I)),
      menu M L ∧ incompatible M W ∧ W.card = L.card ∧
      (∀ K, menu M K → L.card ≤ K.card) ∧
      (∀ Z, incompatible M Z → Z.card ≤ W.card)

theorem box_minimax : box_minimax_stmt := by
  intro I S A _ _ _ M D
  obtain ⟨L, W, m, w, _, eq, lo, hi⟩ := menu_minimax M (box_joined M D)
  exact ⟨L, W, m, w, eq, lo, hi⟩

end Box

section Shifts
variable {S A J : Type} [Fintype S] [Fintype J]

def replacePay (M : Model S A) (r : S → A → ℝ) : Model S A := { M with r := r }

def shifted (M : Model S A) (f : J → S → A → ℝ) (z : J → ℝ) : Model S A :=
  replacePay M (fun i a => M.r i a + ∑ j, z j * f j i a)

def slackAt (M : Model S A) (π : S → A) (i : S) (a : A) :=
  value M π i - score M (value M π) i a

def allGaps_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (M : Model S A) (π : S → A),
    optimal M π ↔ ∀ i a, 0 ≤ slackAt M π i a

theorem allGaps : allGaps_stmt := by
  intro S A _ M π
  rw [optimal_feasible]
  simp only [slackAt, sub_nonneg, feasible]

def distribute_stmt : Prop :=
  ∀ {J S : Type} [Fintype S] [Fintype J] (B : S → ℝ) (z : J → ℝ)
    (v : S → ℝ) (u : J → S → ℝ),
    (∑ i, B i * (v i + ∑ j, z j * u j i)) =
      (∑ i, B i * v i) + ∑ j, z j * ∑ i, B i * u j i

theorem distribute : distribute_stmt := by
  intro J S _ _ B z v u
  simp only [mul_add, mul_sum, sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

def shift_value_stmt : Prop :=
  ∀ {S A J : Type} [Fintype S] [Fintype J] (M : Model S A)
    (π : S → A) (f : J → S → A → ℝ) (z : J → ℝ) (i : S),
    value (shifted M f z) π i = value M π i +
      ∑ j, z j * value (replacePay M (f j)) π i

theorem shift_value : shift_value_stmt := by
  intro S A J _ _ M π f z i
  exact distribute (fun k => (system M π)⁻¹ i k) z
    (fun k => M.r k (π k)) (fun j k => f j k (π k))

def shift_slack_stmt : Prop :=
  ∀ {S A J : Type} [Fintype S] [Fintype J] (M : Model S A)
    (π : S → A) (f : J → S → A → ℝ) (z : J → ℝ) (i : S) (a : A),
    slackAt (shifted M f z) π i a = slackAt M π i a +
      ∑ j, z j * slackAt (replacePay M (f j)) π i a

theorem shift_slack : shift_slack_stmt := by
  intro S A J _ _ M π f z i a
  simp only [slackAt, score, shift_value M π f z]
  change value M π i + (∑ j, z j * value (replacePay M (f j)) π i) -
      (M.r i a + (∑ j, z j * f j i a) +
        ∑ k, M.B i a k * (value M π k +
          ∑ j, z j * value (replacePay M (f j)) π k)) = _
  rw [distribute (M.B i a) z (value M π) (fun j => value (replacePay M (f j)) π)]
  simp only [replacePay, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  ring

def extreme (ρ c : ℝ) := if c < 0 then ρ else -ρ

def extreme_attains_stmt : Prop :=
  ∀ ρ c : ℝ, 0 ≤ ρ → |extreme ρ c| ≤ ρ ∧ extreme ρ c * c = -(ρ * |c|)

theorem extreme_attains : extreme_attains_stmt := by
  intro ρ c h
  unfold extreme
  split
  · rename_i hc
    rw [abs_of_neg hc, abs_of_nonneg h, mul_neg, neg_neg]
    exact ⟨le_rfl, rfl⟩
  · rename_i hc
    rw [abs_of_nonneg (le_of_not_gt hc), abs_neg, abs_of_nonneg h, neg_mul]
    exact ⟨le_rfl, rfl⟩

def worst_box_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (c : J → ℝ) (g ρ : ℝ), 0 ≤ ρ →
    ((∀ z : J → ℝ, (∀ j, |z j| ≤ ρ) → 0 ≤ g + ∑ j, z j * c j) ↔
      ρ * ∑ j, |c j| ≤ g)

theorem worst_box : worst_box_stmt := by
  intro J _ c g ρ h
  rw [mul_sum]
  constructor
  · intro ok
    have e := ok (fun j => extreme ρ (c j)) (fun j => (extreme_attains ρ (c j) h).1)
    simp_rw [fun j => (extreme_attains ρ (c j) h).2, sum_neg_distrib] at e
    linarith
  · intro b z hz
    have lower : -(∑ j, ρ * |c j|) ≤ ∑ j, z j * c j := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun j _ => ?_
      have k : |z j * c j| ≤ ρ * |c j| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hz j) (abs_nonneg _)
      exact (abs_le.mp k).1
    linarith

end Shifts

section Radius
variable {S A X J : Type} [Fintype S] [Fintype J]

def common (M : X → Model S A) (f : X → J → S → A → ℝ) (π : S → A) (ρ : ℝ) :=
  ∀ x z, (∀ j, |z j| ≤ ρ) → optimal (shifted (M x) (f x) z) π

def sensitivity (M : Model S A) (f : J → S → A → ℝ) (π : S → A) (i : S) (a : A) :=
  ∑ j, |slackAt (replacePay M (f j)) π i a|

def common_test_stmt : Prop :=
  ∀ {S A X J : Type} [Fintype S] [Fintype J] (M : X → Model S A)
    (f : X → J → S → A → ℝ) (π : S → A) (ρ : ℝ), 0 ≤ ρ →
    (common M f π ρ ↔ ∀ x i a,
      ρ * sensitivity (M x) (f x) π i a ≤ slackAt (M x) π i a)

theorem common_test : common_test_stmt := by
  intro S A X J _ _ M f π ρ h
  constructor
  · intro c x i a
    apply (worst_box (fun j => slackAt (replacePay (M x) (f x j)) π i a)
      (slackAt (M x) π i a) ρ h).mp
    intro z hz
    rw [← shift_slack (M x) π (f x) z i a]
    exact (allGaps _ _).mp (c x z hz) i a
  · intro test x z hz
    apply (allGaps _ _).mpr
    intro i a
    rw [shift_slack (M x) π (f x) z i a]
    exact (worst_box (fun j => slackAt (replacePay (M x) (f x j)) π i a)
      (slackAt (M x) π i a) ρ h).mpr (test x i a) z hz

def common_selector_stmt : Prop :=
  ∀ {S A X J : Type} [Fintype S] [Fintype A] [Nonempty A] [Fintype J]
    (M : X → Model S A) (f : X → J → S → A → ℝ),
    ∃ π, ∀ ρ : ℝ, 0 ≤ ρ → ((∃ σ, common M f σ ρ) ↔ common M f π ρ)

theorem common_selector : common_selector_stmt := by
  intro S A X J _ _ _ _ M f
  suffices e : ∃ π, ∀ ρ : ℝ, 0 ≤ ρ → (∃ σ, common M f σ ρ) → common M f π ρ by
    obtain ⟨π, hπ⟩ := e
    exact ⟨π, fun ρ h => ⟨hπ ρ h, fun t => ⟨π, t⟩⟩⟩
  by_contra! bad
  choose r _ valid fail using bad
  obtain ⟨π, _, hr⟩ := exists_max_image univ r univ_nonempty
  obtain ⟨σ, hs⟩ := valid π
  apply fail σ
  intro x z hz
  exact hs x z fun j => (hz j).trans (hr σ (mem_univ _))

def simultaneous_radius_stmt : Prop :=
  ∀ {S A X J : Type} [Fintype S] [Fintype A] [Nonempty A] [Fintype J]
    (M : X → Model S A) (f : X → J → S → A → ℝ),
    ∃ π, ∀ ρ : ℝ, 0 ≤ ρ →
      ((∃ σ, common M f σ ρ) ↔ ∀ x i a,
        ρ * sensitivity (M x) (f x) π i a ≤ slackAt (M x) π i a)

theorem simultaneous_radius : simultaneous_radius_stmt := by
  intro S A X J _ _ _ _ M f
  obtain ⟨π, h⟩ := common_selector M f
  exact ⟨π, fun ρ b => (h ρ b).trans (common_test M f π ρ b)⟩

def ratios (M : X → Model S A) (f : X → J → S → A → ℝ) (π : S → A) : Set ℝ :=
  {r | ∃ x i a, 0 < sensitivity (M x) (f x) π i a ∧
    r = slackAt (M x) π i a / sensitivity (M x) (f x) π i a}

def interval_endpoint_stmt : Prop :=
  ∀ {S A X J : Type} [Fintype S] [Fintype J]
    (M : X → Model S A) (f : X → J → S → A → ℝ) (π : S → A),
    common M f π 0 → (ratios M f π).Nonempty →
    ∀ ρ : ℝ, 0 ≤ ρ → (common M f π ρ ↔ ρ ≤ sInf (ratios M f π))

theorem interval_endpoint : interval_endpoint_stmt := by
  intro S A X J _ _ M f π h0 hne ρ hρ
  have nonneg (x : X) (i : S) (a : A) : 0 ≤ slackAt (M x) π i a := by
    simpa only [zero_mul] using (common_test M f π 0 le_rfl).mp h0 x i a
  have bdd : BddBelow (ratios M f π) := by
    refine ⟨0, ?_⟩
    rintro r ⟨x, i, a, hp, rfl⟩
    exact div_nonneg (nonneg x i a) hp.le
  rw [common_test M f π ρ hρ]
  constructor
  · intro c
    refine le_csInf hne ?_
    rintro r ⟨x, i, a, hp, rfl⟩
    exact (le_div_iff₀ hp).mpr (c x i a)
  · intro h x i a
    by_cases hp : 0 < sensitivity (M x) (f x) π i a
    · exact (le_div_iff₀ hp).mp (h.trans (csInf_le bdd ⟨x, i, a, hp, rfl⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hρ (le_of_not_gt hp)).trans (nonneg x i a)

end Radius

/-! A constant-width sequence of Bellman updates with a different
strictly optimal control word for every branch of the tent map. -/

section Layers

structure Layer where
  u : ℝ
  v : ℝ
  d : ℝ

def first (l : Layer) := l.u / 2
def second (l : Layer) := l.v / 2 + l.d / 4

def next (l : Layer) : Layer :=
  ⟨(l.u + l.v + l.d) / 4, max (first l) (second l), l.d / 8⟩

def inverseBranch (b : Bool) (y : ℝ) : ℝ := if b then 1 - y / 2 else y / 2

def parameter : List Bool → ℝ
  | [] => 1 / 2
  | b :: w => inverseBranch b (parameter w)

def strictWord : Layer → List Bool → Prop
  | _, [] => True
  | l, b :: w => (if b then second l < first l else first l < second l) ∧
      strictWord (next l) w

def parameters_inside_stmt : Prop :=
  ∀ w : List Bool, 0 < parameter w ∧ parameter w < 1

theorem parameters_inside : parameters_inside_stmt := by
  intro w
  induction w with
  | nil => norm_num [parameter]
  | cons b w h =>
    cases b <;> simp only [parameter, inverseBranch, Bool.false_eq_true, if_true, if_false] <;>
      constructor <;> linarith [h.1, h.2]

def layer_inverse_stmt : Prop :=
  ∀ (l : Layer) (b : Bool) (y : ℝ), 0 < l.d → 0 < y → y < 1 →
    l.u - l.v = l.d * inverseBranch b y →
    (if b then second l < first l else first l < second l) ∧
      (next l).u - (next l).v = (next l).d * y

theorem layer_inverse : layer_inverse_stmt := by
  intro l b y hd _ hy h
  have k := mul_lt_mul_of_pos_left hy hd
  cases b
  · simp only [inverseBranch, Bool.false_eq_true, if_false] at h
    have e : first l < second l := by
      unfold first second
      linarith
    refine ⟨e, ?_⟩
    simp only [next, max_eq_right e.le]
    unfold second
    linarith
  · simp only [inverseBranch, if_true] at h
    have e : second l < first l := by
      unfold first second
      linarith
    refine ⟨e, ?_⟩
    simp only [next, max_eq_left e.le]
    unfold first
    linarith

def realize_word_stmt : Prop :=
  ∀ (w : List Bool) (l : Layer), 0 < l.d → l.u - l.v = l.d * parameter w →
    strictWord l w

theorem realize_word : realize_word_stmt := by
  intro w
  induction w with
  | nil => exact fun _ _ _ => True.intro
  | cons b w ih =>
    intro l hd h
    have hp := parameters_inside w
    obtain ⟨hw, hn⟩ := layer_inverse l b (parameter w) hd hp.1 hp.2 h
    exact ⟨hw, ih (next l) (div_pos hd (by norm_num)) hn⟩

def unique_word_stmt : Prop :=
  ∀ (a b : List Bool) (l : Layer),
    a.length = b.length → strictWord l a → strictWord l b → a = b

theorem unique_word : unique_word_stmt := by
  intro a
  induction a with
  | nil =>
    intro b _ eq _ _
    cases b with
    | nil => rfl
    | cons => simp at eq
  | cons a w ih =>
    intro b l eq hw hv
    cases b with
    | nil => simp at eq
    | cons b v =>
      rw [List.length_cons, List.length_cons, Nat.succ.injEq] at eq
      rw [strictWord] at hw hv
      have hab : a = b := by
        cases a <;> cases b
        · rfl
        · exact (lt_asymm (show first l < second l from hw.1)
            (show second l < first l from hv.1)).elim
        · exact (lt_asymm (show second l < first l from hw.1)
            (show first l < second l from hv.1)).elim
        · rfl
      exact congrArg₂ List.cons hab (ih v (next l) eq hw.2 hv.2)

def inputLayer (t : ℝ) : Layer := ⟨t, 0, 1⟩

def all_words_stmt : Prop :=
  ∀ n : ℕ, ∃ T : Finset ℝ, T.card = 2 ^ n ∧
    (∀ t ∈ T, 0 < t ∧ t < 1) ∧
    ∀ w : List Bool, w.length = n → ∃ t ∈ T, strictWord (inputLayer t) w

theorem all_words : all_words_stmt := by
  intro n
  let f := fun w : Fin n → Bool => parameter (List.ofFn w)
  have reach (w : List Bool) : strictWord (inputLayer (parameter w)) w :=
    realize_word w _ zero_lt_one (by simp [inputLayer])
  have inj : Function.Injective f := by
    intro u v h
    have he : strictWord (inputLayer (f u)) (List.ofFn v) := by
      rw [h]
      exact reach (List.ofFn v)
    apply List.ofFn_injective
    exact unique_word _ _ (inputLayer (f u)) (by simp) (reach (List.ofFn u)) he
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fun]
    simp
  · intro t ht
    obtain ⟨w, _, rfl⟩ := mem_image.mp ht
    exact parameters_inside (List.ofFn w)
  · intro w hw
    subst n
    exact ⟨parameter w, mem_image.mpr ⟨w.get, mem_univ _, by simp [f]⟩, reach w⟩

end Layers

end

end CommonPolicies

-- Public statement comparisons and dependency reports.
example : CommonPolicies.discounted_score_stmt := CommonPolicies.discounted_score
#print axioms CommonPolicies.discounted_score
example : CommonPolicies.comparison_stmt := CommonPolicies.comparison
#print axioms CommonPolicies.comparison
example : CommonPolicies.evaluated_unique_stmt := CommonPolicies.evaluated_unique
#print axioms CommonPolicies.evaluated_unique
example : CommonPolicies.optimal_iff_tight_stmt := CommonPolicies.optimal_iff_tight
#print axioms CommonPolicies.optimal_iff_tight
example : CommonPolicies.positive_row_stmt := CommonPolicies.positive_row
#print axioms CommonPolicies.positive_row
example : CommonPolicies.recover_policy_stmt := CommonPolicies.recover_policy
#print axioms CommonPolicies.recover_policy
example : CommonPolicies.strict_support_stmt := CommonPolicies.strict_support
#print axioms CommonPolicies.strict_support
example : CommonPolicies.least_vector_stmt := CommonPolicies.least_vector
#print axioms CommonPolicies.least_vector
example : CommonPolicies.flow_identity_stmt := CommonPolicies.flow_identity
#print axioms CommonPolicies.flow_identity
example : CommonPolicies.duality_stmt := CommonPolicies.duality
#print axioms CommonPolicies.duality
example : CommonPolicies.policy_det_stmt := CommonPolicies.policy_det
#print axioms CommonPolicies.policy_det
example : CommonPolicies.policy_solution_stmt := CommonPolicies.policy_solution
#print axioms CommonPolicies.policy_solution
example : CommonPolicies.policy_value_stmt := CommonPolicies.policy_value
#print axioms CommonPolicies.policy_value
example : CommonPolicies.optimal_feasible_stmt := CommonPolicies.optimal_feasible
#print axioms CommonPolicies.optimal_feasible
example : CommonPolicies.policy_order_stmt := CommonPolicies.policy_order
#print axioms CommonPolicies.policy_order
example : CommonPolicies.exists_optimal_stmt := CommonPolicies.exists_optimal
#print axioms CommonPolicies.exists_optimal
example : CommonPolicies.bellman_lp_stmt := CommonPolicies.bellman_lp
#print axioms CommonPolicies.bellman_lp
example : CommonPolicies.determinant_path_stmt := CommonPolicies.determinant_path
#print axioms CommonPolicies.determinant_path
example : CommonPolicies.cramer_path_stmt := CommonPolicies.cramer_path
#print axioms CommonPolicies.cramer_path
example : CommonPolicies.gap_path_stmt := CommonPolicies.gap_path
#print axioms CommonPolicies.gap_path
example : CommonPolicies.path_test_stmt := CommonPolicies.path_test
#print axioms CommonPolicies.path_test
example : CommonPolicies.local_refinement_stmt := CommonPolicies.local_refinement
#print axioms CommonPolicies.local_refinement
example : CommonPolicies.disappearing_poly_stmt := CommonPolicies.disappearing_poly
#print axioms CommonPolicies.disappearing_poly
example : CommonPolicies.continuation_stmt := CommonPolicies.continuation
#print axioms CommonPolicies.continuation
example : CommonPolicies.same_value_stmt := CommonPolicies.same_value
#print axioms CommonPolicies.same_value
example : CommonPolicies.minimal_essential_stmt := CommonPolicies.minimal_essential
#print axioms CommonPolicies.minimal_essential
example : CommonPolicies.refine_witness_stmt := CommonPolicies.refine_witness
#print axioms CommonPolicies.refine_witness
example : CommonPolicies.disjoint_choices_stmt := CommonPolicies.disjoint_choices
#print axioms CommonPolicies.disjoint_choices
example : CommonPolicies.pair_test_stmt := CommonPolicies.pair_test
#print axioms CommonPolicies.pair_test
example : CommonPolicies.packing_bound_stmt := CommonPolicies.packing_bound
#print axioms CommonPolicies.packing_bound
example : CommonPolicies.covering_witnesses_stmt := CommonPolicies.covering_witnesses
#print axioms CommonPolicies.covering_witnesses
example : CommonPolicies.packing_witnesses_stmt := CommonPolicies.packing_witnesses
#print axioms CommonPolicies.packing_witnesses
example : CommonPolicies.menu_minimax_stmt := CommonPolicies.menu_minimax
#print axioms CommonPolicies.menu_minimax
example : CommonPolicies.restrict_eval_stmt := CommonPolicies.restrict_eval
#print axioms CommonPolicies.restrict_eval
example : CommonPolicies.box_joined_stmt := CommonPolicies.box_joined
#print axioms CommonPolicies.box_joined
example : CommonPolicies.box_minimax_stmt := CommonPolicies.box_minimax
#print axioms CommonPolicies.box_minimax
example : CommonPolicies.allGaps_stmt := CommonPolicies.allGaps
#print axioms CommonPolicies.allGaps
example : CommonPolicies.distribute_stmt := CommonPolicies.distribute
#print axioms CommonPolicies.distribute
example : CommonPolicies.shift_value_stmt := CommonPolicies.shift_value
#print axioms CommonPolicies.shift_value
example : CommonPolicies.shift_slack_stmt := CommonPolicies.shift_slack
#print axioms CommonPolicies.shift_slack
example : CommonPolicies.extreme_attains_stmt := CommonPolicies.extreme_attains
#print axioms CommonPolicies.extreme_attains
example : CommonPolicies.worst_box_stmt := CommonPolicies.worst_box
#print axioms CommonPolicies.worst_box
example : CommonPolicies.common_test_stmt := CommonPolicies.common_test
#print axioms CommonPolicies.common_test
example : CommonPolicies.common_selector_stmt := CommonPolicies.common_selector
#print axioms CommonPolicies.common_selector
example : CommonPolicies.simultaneous_radius_stmt := CommonPolicies.simultaneous_radius
#print axioms CommonPolicies.simultaneous_radius
example : CommonPolicies.interval_endpoint_stmt := CommonPolicies.interval_endpoint
#print axioms CommonPolicies.interval_endpoint
example : CommonPolicies.parameters_inside_stmt := CommonPolicies.parameters_inside
#print axioms CommonPolicies.parameters_inside
example : CommonPolicies.layer_inverse_stmt := CommonPolicies.layer_inverse
#print axioms CommonPolicies.layer_inverse
example : CommonPolicies.realize_word_stmt := CommonPolicies.realize_word
#print axioms CommonPolicies.realize_word
example : CommonPolicies.unique_word_stmt := CommonPolicies.unique_word
#print axioms CommonPolicies.unique_word
example : CommonPolicies.all_words_stmt := CommonPolicies.all_words
#print axioms CommonPolicies.all_words

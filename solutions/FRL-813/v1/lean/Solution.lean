import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Classical

namespace H19_05

/-!
# Finite-Precision Bit-Model Memory Lower Bounds for Linear Slabs in ℝ^d (d ≥ 2)

Lean 4.24.0 + Mathlib formalization of the zero-probabilistic-method bit-model
memory lower bounds resolving the open problem of Knoblauch & Diethe
(`arXiv:2612.28835v1`, Section 6.4, p. 9):

1. **Knoblauch–Diethe Continual Learning Framework (Definitions 2.1–2.4 & Theorem 4.3 / Corollary 4.4):**
   `CLSetting`, `CLAlgorithm`, `WeaklyOptimal`, `SeparatedBy`, `PairwiseSeparated`,
   `state_separation_theorem`, `run_injective_of_pairwise_separated`, and
   `state_space_card_ge_of_pairwise_separated`.
2. **Lemma 1 (Exact Half-Space Realization for κ = RL/ε ≥ 3/2):**
   Every real or lattice half-space meeting `[-R, R]^d` is realized identically on all of
   `[-R, R]^d` (and hence on `Θ_b`) by a single admissible linear slab `(x, y) ∈ Q_{L, ε}`.
3. **Remark 1 (Exact κ ≤ 1 Threshold & Homogeneous Slabs):**
   When `RL/ε ≤ 1` (or for zero-target slabs `y = 0`), the memoryless constant algorithm
   `θ_t ≡ 0` with `I = Unit` (`0` bits of auxiliary memory) is weakly (in fact literally) optimal.
4. **Non-Nested ≠ Separated Counterexample (Theorem 1 Illustration):**
   Explicit non-nested linear slabs on `[-1, 1]^2` whose union is convex and which cannot
   be separated by any future history of linear slabs.
5. **Lemma 2 (Universal Exposed-Edge Separation):**
   Any `M` exposed lattice pairs with strict supporting margin yield `2^M` pairwise-separated
   histories of linear slabs on both `Θ_b` and `[-R, R]^d`.
6. **Theorem 4 (Explicit Integer Paraboloid Memory Lower Bound for ALL d ≥ 2):**
   Using `p_x = (x, ‖x‖₂^2)` with exact `+1/2` separation margin over all of `ℝ^d`, every
   weakly optimal continual learner on `(Θ_b, Q_{L, ε})` requires at least `2^{M_par}` states
   and `log₂ |Θ_b × I| ≥ c_d · 2^{((d - 1)/2) b}` bits for an explicit `c_d > 0`, transferring
   verbatim to continuous `Θ = [-R, R]^d` (Theorem 6(2)).
7. **Theorem 6(1) (Continuous-Parameter Impossibility at Horizon T = 1):**
   On continuous `Θ = [-R, R]^d` with `Q_{L, ε}`, open-upper-semicircle non-convexity witnesses
   yield arbitrarily large pairwise-separated families of length `1`, so no weakly optimal
   algorithm can have a finite reachable state space even at `T = 1`.
-/

/-! ## Section 1: Knoblauch & Diethe Framework (Definitions 2.1–2.4 & Theorem 4.3) -/

/-- Definition 2.1: Continual learning setting `(Θ, P, C, Q)`. -/
structure CLSetting (Θ P : Type*) where
  C : Θ → P → Bool
  admissible : Set P

/-- Feasible parameter set `SAT(P̂) = {θ ∈ Θ : C(θ, P̂) = 1}` for a single task. -/
def CLSetting.SAT {Θ P : Type*} (S : CLSetting Θ P) (p : P) : Set Θ :=
  {θ | S.C θ p = true}

/-- Feasible parameter set `SAT(H)` for a finite task history `H`. -/
def CLSetting.SATHistory {Θ P : Type*} (S : CLSetting Θ P) : List P → Set Θ
  | [] => Set.univ
  | p :: ps => S.SAT p ∩ S.SATHistory ps

/-- Admissibility of every task in a finite history `H`. -/
def CLSetting.AdmissibleHistory {Θ P : Type*} (S : CLSetting Θ P) (H : List P) : Prop :=
  ∀ p ∈ H, p ∈ S.admissible

lemma CLSetting.SATHistory_append {Θ P : Type*} (S : CLSetting Θ P) (H₁ H₂ : List P) :
    S.SATHistory (H₁ ++ H₂) = S.SATHistory H₁ ∩ S.SATHistory H₂ := by
  induction H₁ with
  | nil => simp [CLSetting.SATHistory]
  | cons p ps ih =>
    simp [CLSetting.SATHistory, ih, Set.inter_assoc]

lemma CLSetting.mem_SATHistory_iff {Θ P : Type*} (S : CLSetting Θ P) (H : List P) (θ : Θ) :
    θ ∈ S.SATHistory H ↔ ∀ p ∈ H, θ ∈ S.SAT p := by
  induction H with
  | nil => simp [CLSetting.SATHistory]
  | cons p ps ih =>
    simp [CLSetting.SATHistory, ih]

lemma CLSetting.admissibleHistory_append {Θ P : Type*} (S : CLSetting Θ P) {H₁ H₂ : List P}
    (h₁ : S.AdmissibleHistory H₁) (h₂ : S.AdmissibleHistory H₂) :
    S.AdmissibleHistory (H₁ ++ H₂) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact h₁ p hp
  · exact h₂ p hp

/-- Definition 2.2: Continual learning algorithm `A = (Â_θ, Â_I, θ₀, I₀)`. -/
structure CLAlgorithm (Θ P I : Type*) where
  theta0 : Θ
  info0 : I
  updateTheta : Θ → I → P → Θ
  updateInfo : Θ → I → P → I

/-- Single update step `(θ_{t-1}, I_{t-1}) ↦ (θ_t, I_t)` on task `p`. -/
def CLAlgorithm.step {Θ P I : Type*} (A : CLAlgorithm Θ P I) (s : Θ × I) (p : P) : Θ × I :=
  let θ' := A.updateTheta s.1 s.2 p
  (θ', A.updateInfo θ' s.2 p)

/-- Run algorithm `A` starting from state `s` over a task history `H`. -/
def CLAlgorithm.runFrom {Θ P I : Type*} (A : CLAlgorithm Θ P I) (s : Θ × I) : List P → Θ × I
  | [] => s
  | p :: ps => A.runFrom (A.step s p) ps

/-- State `A(H) = (θ_t, I_t) ∈ Θ × I` reached after processing history `H`. -/
def CLAlgorithm.run {Θ P I : Type*} (A : CLAlgorithm Θ P I) (H : List P) : Θ × I :=
  A.runFrom (A.theta0, A.info0) H

lemma CLAlgorithm.runFrom_append {Θ P I : Type*} (A : CLAlgorithm Θ P I)
    (s : Θ × I) (H₁ H₂ : List P) :
    A.runFrom s (H₁ ++ H₂) = A.runFrom (A.runFrom s H₁) H₂ := by
  induction H₁ generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (A.step s p)

lemma CLAlgorithm.run_append {Θ P I : Type*} (A : CLAlgorithm Θ P I) (H₁ H₂ : List P) :
    A.run (H₁ ++ H₂) = A.runFrom (A.run H₁) H₂ :=
  A.runFrom_append (A.theta0, A.info0) H₁ H₂

/-- Definition 2.4: Weak optimality (feasibility (i') on satisfiable histories + extensionality (ii)). -/
def WeaklyOptimal {Θ P I : Type*} (S : CLSetting Θ P) (A : CLAlgorithm Θ P I) : Prop :=
  (∀ H : List P, S.AdmissibleHistory H → (S.SATHistory H).Nonempty →
    (A.run H).1 ∈ S.SATHistory H) ∧
  (∀ (θ' : Θ) (i' : I) (p q : P), p ∈ S.admissible → q ∈ S.admissible →
    S.SAT p = S.SAT q →
    A.updateTheta θ' i' p = A.updateTheta θ' i' q ∧
    A.updateInfo θ' i' p = A.updateInfo θ' i' q)

/-- Separation witness `G` separating histories `H` and `H'`. -/
def SeparatedBy {Θ P : Type*} (S : CLSetting Θ P) (H H' G : List P) : Prop :=
  S.AdmissibleHistory G ∧
  (S.SATHistory H ∩ S.SATHistory G).Nonempty ∧
  (S.SATHistory H' ∩ S.SATHistory G).Nonempty ∧
  S.SATHistory H ∩ S.SATHistory H' ∩ S.SATHistory G = ∅

/-- Two histories are separated if some admissible suffix `G` separates them. -/
def Separated {Θ P : Type*} (S : CLSetting Θ P) (H H' : List P) : Prop :=
  ∃ G : List P, SeparatedBy S H H' G

/-- A family of admissible histories is pairwise separated. -/
def PairwiseSeparated {Θ P ι : Type*} (S : CLSetting Θ P) (H : ι → List P) : Prop :=
  (∀ i, S.AdmissibleHistory (H i)) ∧
  (∀ i j, i ≠ j → Separated S (H i) (H j))

/-- Knoblauch–Diethe Theorem 4.3 (State-Separation Theorem):
If a weakly optimal algorithm reaches the same state after `H` and `H'`, then any admissible
suffix `G` consistent with both `H` and `H'` must also be consistent with `H ∩ H'`. -/
theorem state_separation_theorem {Θ P I : Type*} (S : CLSetting Θ P) (A : CLAlgorithm Θ P I)
    (hopt : WeaklyOptimal S A) {H H' G : List P}
    (hH : S.AdmissibleHistory H) (hH' : S.AdmissibleHistory H') (hG : S.AdmissibleHistory G)
    (hstate : A.run H = A.run H')
    (hHG : (S.SATHistory H ∩ S.SATHistory G).Nonempty)
    (hH'G : (S.SATHistory H' ∩ S.SATHistory G).Nonempty) :
    (S.SATHistory H ∩ S.SATHistory H' ∩ S.SATHistory G).Nonempty := by
  have hrun : A.run (H ++ G) = A.run (H' ++ G) := by
    rw [A.run_append, A.run_append, hstate]
  have hsat1 : (A.run (H ++ G)).1 ∈ S.SATHistory H ∩ S.SATHistory G := by
    rw [← S.SATHistory_append]
    exact hopt.1 (H ++ G) (S.admissibleHistory_append hH hG) (by rwa [S.SATHistory_append])
  have hsat2 : (A.run (H ++ G)).1 ∈ S.SATHistory H' ∩ S.SATHistory G := by
    rw [hrun, ← S.SATHistory_append]
    exact hopt.1 (H' ++ G) (S.admissibleHistory_append hH' hG) (by rwa [S.SATHistory_append])
  exact ⟨(A.run (H ++ G)).1, ⟨hsat1.1, hsat2.1⟩, hsat1.2⟩

/-- Injective state encoding on any pairwise-separated family of histories. -/
theorem run_injective_of_pairwise_separated {Θ P I ι : Type*}
    (S : CLSetting Θ P) (A : CLAlgorithm Θ P I) (hopt : WeaklyOptimal S A)
    {H : ι → List P} (hsep : PairwiseSeparated S H) :
    Function.Injective (fun i => A.run (H i)) := by
  intro i j hij
  by_contra hne
  rcases hsep.2 i j hne with ⟨G, hG, h1, h2, hempty⟩
  have hnonempty := state_separation_theorem S A hopt (hsep.1 i) (hsep.1 j) hG hij h1 h2
  rw [hempty] at hnonempty
  exact Set.not_nonempty_empty hnonempty

/-- Knoblauch–Diethe Corollary 4.4: `|Θ × I| ≥ |H_sep|` for any pairwise-separated family. -/
theorem state_space_card_ge_of_pairwise_separated {Θ P I ι : Type*}
    [Fintype ι] [Fintype Θ] [Fintype I]
    (S : CLSetting Θ P) (A : CLAlgorithm Θ P I) (hopt : WeaklyOptimal S A)
    {H : ι → List P} (hsep : PairwiseSeparated S H) :
    Fintype.card ι ≤ Fintype.card (Θ × I) :=
  Fintype.card_le_of_injective _ (run_injective_of_pairwise_separated S A hopt hsep)

/-- Finite-reachable-state version (for continuous parameter spaces with finite reachable states). -/
theorem reachable_finset_card_ge_of_pairwise_separated {Θ P I ι : Type*} [Fintype ι]
    (S : CLSetting Θ P) (A : CLAlgorithm Θ P I) (hopt : WeaklyOptimal S A)
    {H : ι → List P} (hsep : PairwiseSeparated S H)
    (reach : Finset (Θ × I)) (hreach : ∀ i, A.run (H i) ∈ reach) :
    Fintype.card ι ≤ reach.card := by
  have hinj := run_injective_of_pairwise_separated S A hopt hsep
  let f : ι → reach := fun i => ⟨A.run (H i), hreach i⟩
  have hf : Function.Injective f := fun i j h => hinj (congrArg Subtype.val h)
  simpa using Fintype.card_le_of_injective f hf

/-! ## Section 2: Euclidean Vectors, Linear Slabs, and the b-Bit Parameter Grid Θ_b -/

/-- Standard inner product `uᵀ v` on `ℝ^d`. -/
def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ i : Fin d, u i * v i

/-- `ℓ₁` norm `‖u‖₁` on `ℝ^d`. -/
def l1Norm {d : ℕ} (u : Fin d → ℝ) : ℝ := ∑ i : Fin d, |u i|

/-- Squared `ℓ₂` norm `‖u‖₂²` on `ℝ^d`. -/
def l2NormSq {d : ℕ} (u : Fin d → ℝ) : ℝ := ∑ i : Fin d, (u i) ^ 2

/-- `ℓ₂` norm `‖u‖₂` on `ℝ^d`. -/
noncomputable def l2Norm {d : ℕ} (u : Fin d → ℝ) : ℝ := Real.sqrt (l2NormSq u)

lemma dot_comm {d : ℕ} (u v : Fin d → ℝ) : dot u v = dot v u := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dot_smul_left {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    dot (fun i => c * u i) v = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma dot_smul_right {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    dot u (fun i => c * v i) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_add_left {d : ℕ} (u v w : Fin d → ℝ) :
    dot (fun i => u i + v i) w = dot u w + dot v w := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma dot_add_right {d : ℕ} (u v w : Fin d → ℝ) :
    dot u (fun i => v i + w i) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

lemma dot_sub_left {d : ℕ} (u v w : Fin d → ℝ) :
    dot (fun i => u i - v i) w = dot u w - dot v w := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma dot_sub_right {d : ℕ} (u v w : Fin d → ℝ) :
    dot u (fun i => v i - w i) = dot u v - dot u w := by
  rw [dot_comm, dot_sub_left, dot_comm v u, dot_comm w u]

lemma dot_neg_left {d : ℕ} (u v : Fin d → ℝ) :
    dot (fun i => -u i) v = -dot u v := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma dot_zero_left {d : ℕ} (v : Fin d → ℝ) : dot (fun _ => 0) v = 0 := by
  simp [dot]

lemma dot_self_eq_l2NormSq {d : ℕ} (u : Fin d → ℝ) : dot u u = l2NormSq u := by
  unfold dot l2NormSq
  refine Finset.sum_congr rfl fun i _ => by ring

lemma l1Norm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ l1Norm u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l2NormSq_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ l2NormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma l2Norm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ l2Norm u :=
  Real.sqrt_nonneg _

lemma l1Norm_neg {d : ℕ} (u : Fin d → ℝ) : l1Norm (fun i => -u i) = l1Norm u := by
  unfold l1Norm
  refine Finset.sum_congr rfl fun i _ => abs_neg _

lemma l1Norm_smul {d : ℕ} (c : ℝ) (u : Fin d → ℝ) :
    l1Norm (fun i => c * u i) = |c| * l1Norm u := by
  unfold l1Norm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => abs_mul c (u i)

lemma l1Norm_pos_of_ne_zero {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) : 0 < l1Norm u := by
  have hex : ∃ i : Fin d, u i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  have hle : |u i₀| ≤ l1Norm u :=
    Finset.single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le (abs_pos.mpr hi₀) hle

lemma l2NormSq_pos_of_ne_zero {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) : 0 < l2NormSq u := by
  have hex : ∃ i : Fin d, u i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  have hle : (u i₀) ^ 2 ≤ l2NormSq u :=
    Finset.single_le_sum (f := fun i => (u i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀) hle

lemma l2Norm_pos_of_ne_zero {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) : 0 < l2Norm u :=
  Real.sqrt_pos.mpr (l2NormSq_pos_of_ne_zero hu)

lemma l2NormSq_le_l1Norm_sq {d : ℕ} (u : Fin d → ℝ) : l2NormSq u ≤ (l1Norm u) ^ 2 := by
  unfold l2NormSq l1Norm
  have hterm : ∀ i : Fin d, (u i) ^ 2 ≤ |u i| * ∑ j : Fin d, |u j| := by
    intro i
    have h1 : |u i| ≤ ∑ j : Fin d, |u j| :=
      Finset.single_le_sum (f := fun j => |u j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    calc
      (u i) ^ 2 = |u i| * |u i| := by rw [← sq, sq_abs]
      _ ≤ |u i| * ∑ j : Fin d, |u j| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  calc
    ∑ i : Fin d, (u i) ^ 2 ≤ ∑ i : Fin d, |u i| * ∑ j : Fin d, |u j| :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : Fin d, |u i|) ^ 2 := by rw [← Finset.sum_mul, sq]

lemma l2Norm_le_l1Norm {d : ℕ} (u : Fin d → ℝ) : l2Norm u ≤ l1Norm u := by
  unfold l2Norm
  calc
    Real.sqrt (l2NormSq u) ≤ Real.sqrt ((l1Norm u) ^ 2) := Real.sqrt_le_sqrt (l2NormSq_le_l1Norm_sq u)
    _ = l1Norm u := Real.sqrt_sq (l1Norm_nonneg u)

lemma abs_dot_le_l1Norm_mul_bound {d : ℕ} (a θ : Fin d → ℝ) {B : ℝ}
    (hθ : ∀ i, |θ i| ≤ B) : |dot a θ| ≤ l1Norm a * B := by
  unfold dot l1Norm
  calc
    |∑ i : Fin d, a i * θ i| ≤ ∑ i : Fin d, |a i * θ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |a i| * |θ i| := by
      refine Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ i : Fin d, |a i| * B :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hθ i) (abs_nonneg _)
    _ = (∑ i : Fin d, |a i|) * B := by rw [Finset.sum_mul]

lemma abs_dot_le_l2Norm_mul_l2Norm {d : ℕ} (u v : Fin d → ℝ) :
    |dot u v| ≤ l2Norm u * l2Norm v := by
  have hsq : (dot u v) ^ 2 ≤ l2NormSq u * l2NormSq v := by
    by_cases hv : l2NormSq v = 0
    · have hv0 : ∀ i : Fin d, v i = 0 := by
        intro i
        have hle : (v i) ^ 2 ≤ l2NormSq v :=
          Finset.single_le_sum (f := fun j => (v j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have : (v i) ^ 2 = 0 := le_antisymm (hv ▸ hle) (sq_nonneg _)
        exact sq_eq_zero_iff.mp this
      have hdot0 : dot u v = 0 := by
        unfold dot
        exact Finset.sum_eq_zero fun i _ => by rw [hv0 i, mul_zero]
      rw [hdot0, hv, mul_zero]
      norm_num
    · have hvpos : 0 < l2NormSq v := lt_of_le_of_ne (l2NormSq_nonneg v) (Ne.symm hv)
      have hquad : 0 ≤ ∑ i : Fin d, (l2NormSq v * u i - dot u v * v i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexpand : ∑ i : Fin d, (l2NormSq v * u i - dot u v * v i) ^ 2 =
          l2NormSq v * (l2NormSq u * l2NormSq v - (dot u v) ^ 2) := by
        have h1 : ∀ i : Fin d, (l2NormSq v * u i - dot u v * v i) ^ 2 =
            (l2NormSq v) ^ 2 * (u i) ^ 2 - 2 * l2NormSq v * dot u v * (u i * v i) +
              (dot u v) ^ 2 * (v i) ^ 2 := fun i => by ring
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
        change (l2NormSq v) ^ 2 * l2NormSq u - 2 * l2NormSq v * dot u v * dot u v +
            (dot u v) ^ 2 * l2NormSq v = _
        ring
      rw [hexpand] at hquad
      nlinarith
  have h1 : |dot u v| = Real.sqrt ((dot u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1, l2Norm, l2Norm, ← Real.sqrt_mul (l2NormSq_nonneg u)]
  exact Real.sqrt_le_sqrt hsq

lemma l2Norm_le_sqrt_dim_mul_bound {d : ℕ} (u : Fin d → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ i, |u i| ≤ B) : l2Norm u ≤ Real.sqrt d * B := by
  have hsq : l2NormSq u ≤ (d : ℝ) * B ^ 2 := by
    unfold l2NormSq
    calc
      ∑ i : Fin d, (u i) ^ 2 ≤ ∑ _i : Fin d, B ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : |u i| ^ 2 ≤ B ^ 2 := by nlinarith [hu i, abs_nonneg (u i)]
        simpa [sq_abs] using h1
      _ = (d : ℝ) * B ^ 2 := by simp
  unfold l2Norm
  calc
    Real.sqrt (l2NormSq u) ≤ Real.sqrt ((d : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * Real.sqrt (B ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (B ^ 2)
    _ = Real.sqrt d * B := by rw [Real.sqrt_sq hB]

/-- Linear regression slab task `(x, y) ∈ ℝ^d × ℝ`. -/
abbrev SlabTask (d : ℕ) := (Fin d → ℝ) × ℝ

/-- Admissible linear slabs `Q_{L, ε} = {(x, y) : ‖x‖₂ ≤ L, |y| ≤ RL}`. -/
def admissibleSlabs (d : ℕ) (R L : ℝ) : Set (SlabTask d) :=
  {p | l2Norm p.1 ≤ L ∧ |p.2| ≤ R * L}

/-- Continuous parameter box `[-R, R]^d`. -/
abbrev ContinuousBox (d : ℕ) (R : ℝ) := {θ : Fin d → ℝ // ∀ i : Fin d, |θ i| ≤ R}

/-- Continuous-parameter linear-slab CL setting `([-R, R]^d, Q_{L, ε})`. -/
noncomputable def continuousSlabSetting (d : ℕ) (R L ε : ℝ) :
    CLSetting (ContinuousBox d R) (SlabTask d) where
  C θ p := decide (|p.2 - dot θ.1 p.1| ≤ ε)
  admissible := admissibleSlabs d R L

lemma continuousSlabSetting_mem_SAT {d : ℕ} {R L ε : ℝ}
    (θ : ContinuousBox d R) (p : SlabTask d) :
    θ ∈ (continuousSlabSetting d R L ε).SAT p ↔ |p.2 - dot θ.1 p.1| ≤ ε := by
  simp [CLSetting.SAT, continuousSlabSetting]

/-- Grid half-width `N = 2^{b-1}`. -/
def gridRadius (b : ℕ) : ℕ := 2 ^ (b - 1)

lemma gridRadius_pos (b : ℕ) : 0 < gridRadius b := by
  unfold gridRadius
  positivity

/-- Finite integer lattice cube `Λ_N^d = {-N, …, N}^d` indexed by `Fin (2*N+1)`. -/
abbrev LatticeCube (d N : ℕ) := Fin d → Fin (2 * N + 1)

/-- Integer coordinate in `{-N, …, N}` associated to an index in `Fin (2*N+1)`. -/
def latticeCoord (N : ℕ) (k : Fin (2 * N + 1)) : ℤ := (k : ℤ) - (N : ℤ)

/-- Real grid point `(R / N) · z ∈ (R / N) Λ_N^d ⊆ [-R, R]^d`. -/
noncomputable def gridPoint {d : ℕ} (R : ℝ) (N : ℕ) (z : LatticeCube d N) : Fin d → ℝ :=
  fun i => (R / (N : ℝ)) * (latticeCoord N (z i) : ℝ)

/-- The `b`-bit fixed-point parameter grid `Θ_b = (R / 2^{b-1}) {-2^{b-1}, …, 2^{b-1}}^d`. -/
def ThetaBitSet (d b : ℕ) (R : ℝ) : Set (Fin d → ℝ) :=
  Set.range (gridPoint (d := d) R (gridRadius b))

/-- Subtype of `b`-bit quantized parameters `Θ_b ⊂ [-R, R]^d`. -/
abbrev ThetaBit (d b : ℕ) (R : ℝ) := {θ : Fin d → ℝ // θ ∈ ThetaBitSet d b R}

noncomputable instance instFintypeThetaBit (d b : ℕ) (R : ℝ) : Fintype (ThetaBit d b R) :=
  (Set.finite_range (gridPoint (d := d) R (gridRadius b))).fintype

/-- Embedding of an integer vector `z ∈ [-N, N]^d` into `ThetaBit d b R`. -/
noncomputable def intVecToThetaBit {d b : ℕ} (R : ℝ) (z : Fin d → ℤ)
    (hz : ∀ i, -(gridRadius b : ℤ) ≤ z i ∧ z i ≤ (gridRadius b : ℤ)) : ThetaBit d b R := by
  let N := gridRadius b
  let idx : LatticeCube d N := fun i =>
    ⟨(z i + N).toNat, by
      have h1 : 0 ≤ z i + (N : ℤ) := by linarith [(hz i).1]
      have h2 : z i + (N : ℤ) ≤ 2 * (N : ℤ) := by linarith [(hz i).2]
      omega⟩
  refine ⟨gridPoint R N idx, ⟨idx, rfl⟩⟩

lemma intVecToThetaBit_val {d b : ℕ} (R : ℝ) (z : Fin d → ℤ)
    (hz : ∀ i, -(gridRadius b : ℤ) ≤ z i ∧ z i ≤ (gridRadius b : ℤ)) (i : Fin d) :
    (intVecToThetaBit R z hz).1 i = (R / (gridRadius b : ℝ)) * (z i : ℝ) := by
  unfold intVecToThetaBit gridPoint latticeCoord
  have h1 : 0 ≤ z i + (gridRadius b : ℤ) := by linarith [(hz i).1]
  have hcast : (((z i + (gridRadius b : ℤ)).toNat : ℤ) - (gridRadius b : ℤ)) = z i := by
    rw [Int.toNat_of_nonneg h1]
    ring
  dsimp only
  congr 1
  exact_mod_cast hcast

lemma thetaBit_in_box {d b : ℕ} {R : ℝ} (hR : 0 < R) (θ : ThetaBit d b R) :
    ∀ i : Fin d, |θ.1 i| ≤ R := by
  rcases θ.2 with ⟨z, hz⟩
  intro i
  rw [← hz]
  unfold gridPoint latticeCoord
  have hNpos : (0 : ℝ) < (gridRadius b : ℝ) := Nat.cast_pos.mpr (gridRadius_pos b)
  have hRdiv : 0 ≤ R / (gridRadius b : ℝ) := div_nonneg hR.le hNpos.le
  rw [abs_mul, abs_of_nonneg hRdiv]
  have hbound : |(((z i : ℤ) - (gridRadius b : ℤ) : ℤ) : ℝ)| ≤ (gridRadius b : ℝ) := by
    have hk : (z i : ℕ) ≤ 2 * gridRadius b := Nat.lt_succ_iff.mp (z i).2
    have hkR : (z i : ℝ) ≤ 2 * (gridRadius b : ℝ) := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ (z i : ℝ) := Nat.cast_nonneg _
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
    constructor <;> linarith
  calc
    R / (gridRadius b : ℝ) * |(((z i : ℤ) - (gridRadius b : ℤ) : ℤ) : ℝ)|
        ≤ R / (gridRadius b : ℝ) * (gridRadius b : ℝ) :=
          mul_le_mul_of_nonneg_left hbound hRdiv
    _ = R := div_mul_cancel₀ R hNpos.ne'

/-- Natural inclusion `Θ_b ↪ [-R, R]^d`. -/
def thetaBitToBox {d b : ℕ} {R : ℝ} (hR : 0 < R) (θ : ThetaBit d b R) : ContinuousBox d R :=
  ⟨θ.1, thetaBit_in_box hR θ⟩

/-- Finite-precision `b`-bit linear-slab CL setting `(Θ_b, Q_{L, ε})` (Model 1). -/
noncomputable def bitSlabSetting (d b : ℕ) (R L ε : ℝ) :
    CLSetting (ThetaBit d b R) (SlabTask d) where
  C θ p := decide (|p.2 - dot θ.1 p.1| ≤ ε)
  admissible := admissibleSlabs d R L

lemma bitSlabSetting_mem_SAT {d b : ℕ} {R L ε : ℝ}
    (θ : ThetaBit d b R) (p : SlabTask d) :
    θ ∈ (bitSlabSetting d b R L ε).SAT p ↔ |p.2 - dot θ.1 p.1| ≤ ε := by
  simp [CLSetting.SAT, bitSlabSetting]

/-! ## Section 3: Lemma 1 (Exact Half-Space Realization) & Remark 1 (κ ≤ 1 Optimality) -/

/-- Explicit half-space realization scaling `γ > 0` from Lemma 1. -/
noncomputable def halfspaceGamma {d : ℕ} (R L ε : ℝ) (a : Fin d → ℝ) : ℝ :=
  min (L / l1Norm a) (ε / (2 * (l1Norm a * R + 1)))

/-- Explicit linear slab `(x, y)` realizing the half-space `{θ : aᵀ θ ≤ c}` on `[-R, R]^d`. -/
noncomputable def halfspaceSlab {d : ℕ} (R L ε : ℝ) (a : Fin d → ℝ) (c : ℝ) : SlabTask d :=
  let γ := halfspaceGamma R L ε a
  (fun i => γ * a i, γ * c - ε)

/-- **Lemma 1 (Exact Half-Space Realization Lemma, real coordinates):**
Whenever `κ = RL/ε ≥ 3/2`, every real half-space `{aᵀ θ ≤ c}` meeting `[-R, R]^d`
(i.e. `a ≠ 0` and `|c| ≤ ‖a‖₁ R`) is realized identically on ALL of `[-R, R]^d`
by the explicit admissible slab `halfspaceSlab R L ε a c ∈ Q_{L, ε}`. -/
theorem halfspace_realization_real {d : ℕ} {R L ε : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hε : 0 < ε) (hκ : (3 : ℝ) / 2 ≤ R * L / ε)
    (a : Fin d → ℝ) (ha : a ≠ 0) (c : ℝ) (hc : |c| ≤ l1Norm a * R) :
    halfspaceSlab R L ε a c ∈ admissibleSlabs d R L ∧
    ∀ θ : Fin d → ℝ, (∀ i, |θ i| ≤ R) →
      (|(halfspaceSlab R L ε a c).2 - dot θ (halfspaceSlab R L ε a c).1| ≤ ε ↔
        dot a θ ≤ c) := by
  have ha1 : 0 < l1Norm a := l1Norm_pos_of_ne_zero ha
  have hden : 0 < 2 * (l1Norm a * R + 1) := by nlinarith
  have hγ_pos : 0 < halfspaceGamma R L ε a := by
    unfold halfspaceGamma
    exact lt_min (div_pos hL ha1) (div_pos hε hden)
  have hγ_le1 : halfspaceGamma R L ε a ≤ L / l1Norm a := min_le_left _ _
  have hγ_le2 : halfspaceGamma R L ε a ≤ ε / (2 * (l1Norm a * R + 1)) := min_le_right _ _
  have hκ' : (3 : ℝ) / 2 * ε ≤ R * L := by
    have := mul_le_mul_of_nonneg_right hκ hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at this
  have hγ_mul_M : halfspaceGamma R L ε a * (l1Norm a * R) < ε / 2 := by
    have h1 : halfspaceGamma R L ε a * (l1Norm a * R)
        ≤ ε / (2 * (l1Norm a * R + 1)) * (l1Norm a * R) :=
      mul_le_mul_of_nonneg_right hγ_le2 (by nlinarith)
    have h2 : ε / (2 * (l1Norm a * R + 1)) * (l1Norm a * R) < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  constructor
  · -- Admissibility: ‖x‖₂ ≤ L and |y| ≤ RL
    constructor
    · calc
        l2Norm (halfspaceSlab R L ε a c).1 ≤ l1Norm (halfspaceSlab R L ε a c).1 :=
          l2Norm_le_l1Norm _
        _ = |halfspaceGamma R L ε a| * l1Norm a := l1Norm_smul _ _
        _ = halfspaceGamma R L ε a * l1Norm a := by rw [abs_of_pos hγ_pos]
        _ ≤ (L / l1Norm a) * l1Norm a := mul_le_mul_of_nonneg_right hγ_le1 ha1.le
        _ = L := div_mul_cancel₀ L ha1.ne'
    · have hγc : |halfspaceGamma R L ε a * c| < ε / 2 := by
        rw [abs_mul, abs_of_pos hγ_pos]
        calc
          halfspaceGamma R L ε a * |c| ≤ halfspaceGamma R L ε a * (l1Norm a * R) :=
            mul_le_mul_of_nonneg_left hc hγ_pos.le
          _ < ε / 2 := hγ_mul_M
      have hy : |halfspaceGamma R L ε a * c - ε| ≤ |halfspaceGamma R L ε a * c| + |ε| :=
        abs_sub _ _
      rw [abs_of_pos hε] at hy
      change |halfspaceGamma R L ε a * c - ε| ≤ R * L
      linarith
  · -- Exact feasible set equivalence on all of [-R, R]^d
    intro θ hθ
    have hdot_eq : dot θ (halfspaceSlab R L ε a c).1 = halfspaceGamma R L ε a * dot a θ := by
      change dot θ (fun i => halfspaceGamma R L ε a * a i) = _
      rw [dot_smul_right, dot_comm]
    rw [hdot_eq]
    have hθ_bound : |dot a θ| ≤ l1Norm a * R := abs_dot_le_l1Norm_mul_bound a θ hθ
    have hlower : halfspaceGamma R L ε a * c - ε - ε < halfspaceGamma R L ε a * dot a θ := by
      have hdiff : halfspaceGamma R L ε a * (c - dot a θ) < ε := by
        have hcd : c - dot a θ ≤ 2 * (l1Norm a * R) := by
          have h1 := (abs_le.mp hc).2
          have h2 := (abs_le.mp hθ_bound).1
          linarith
        calc
          halfspaceGamma R L ε a * (c - dot a θ)
              ≤ halfspaceGamma R L ε a * (2 * (l1Norm a * R)) :=
                mul_le_mul_of_nonneg_left hcd hγ_pos.le
          _ = 2 * (halfspaceGamma R L ε a * (l1Norm a * R)) := by ring
          _ < 2 * (ε / 2) := by linarith
          _ = ε := by ring
      linarith
    change |(halfspaceGamma R L ε a * c - ε) - halfspaceGamma R L ε a * dot a θ| ≤ ε ↔ dot a θ ≤ c
    rw [abs_le]
    constructor
    · intro h
      have hmul : halfspaceGamma R L ε a * dot a θ ≤ halfspaceGamma R L ε a * c := by linarith [h.1]
      exact le_of_mul_le_mul_left hmul hγ_pos
    · intro hle
      have hmul : halfspaceGamma R L ε a * dot a θ ≤ halfspaceGamma R L ε a * c :=
        mul_le_mul_of_nonneg_left hle hγ_pos.le
      constructor <;> linarith

/-- Explicit slab realizing a lattice-coordinate half-space `{z : aᵀ z ≤ c}` on `[-N, N]^d`. -/
noncomputable def latticeHalfspaceSlab {d : ℕ} (R L ε : ℝ) (N : ℕ) (a : Fin d → ℝ) (c : ℝ) :
    SlabTask d :=
  halfspaceSlab R L ε a ((R / (N : ℝ)) * c)

/-- **Lemma 1 (Lattice-coordinate form):**
For `|c| ≤ ‖a‖₁ N`, `latticeHalfspaceSlab R L ε N a c ∈ Q_{L, ε}` and its feasible set on ALL of
`[-R, R]^d` equals `{θ : aᵀ ((N/R) θ) ≤ c}` (and on `Θ_b`, `{z : aᵀ z ≤ c}`). -/
theorem halfspace_realization_lattice {d : ℕ} {R L ε : ℝ} {N : ℕ}
    (hR : 0 < R) (hL : 0 < L) (hε : 0 < ε) (hN : 0 < N) (hκ : (3 : ℝ) / 2 ≤ R * L / ε)
    (a : Fin d → ℝ) (ha : a ≠ 0) (c : ℝ) (hc : |c| ≤ l1Norm a * (N : ℝ)) :
    latticeHalfspaceSlab R L ε N a c ∈ admissibleSlabs d R L ∧
    ∀ θ : Fin d → ℝ, (∀ i, |θ i| ≤ R) →
      (|(latticeHalfspaceSlab R L ε N a c).2 - dot θ (latticeHalfspaceSlab R L ε N a c).1| ≤ ε ↔
        dot a (fun i => ((N : ℝ) / R) * θ i) ≤ c) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hRN : 0 < R / (N : ℝ) := div_pos hR hNR
  have hc' : |(R / (N : ℝ)) * c| ≤ l1Norm a * R := by
    rw [abs_mul, abs_of_pos hRN]
    calc
      (R / (N : ℝ)) * |c| ≤ (R / (N : ℝ)) * (l1Norm a * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hc hRN.le
      _ = l1Norm a * R := by field_simp [hNR.ne']
  obtain ⟨hadm, hiff⟩ := halfspace_realization_real hR hL hε hκ a ha ((R / (N : ℝ)) * c) hc'
  refine ⟨hadm, fun θ hθ => ?_⟩
  unfold latticeHalfspaceSlab
  rw [hiff θ hθ, dot_smul_right]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (div_pos hNR hR).le
    have hcancel : (N : ℝ) / R * (R / (N : ℝ) * c) = c := by field_simp [hR.ne', hNR.ne']
    rwa [hcancel] at hmul
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hRN.le
    have hcancel : R / (N : ℝ) * ((N : ℝ) / R * dot a θ) = dot a θ := by
      field_simp [hR.ne', hNR.ne']
    rwa [hcancel] at hmul

/-- Zero parameter vector `0 ∈ Θ_b`. -/
noncomputable def zeroThetaBit (d b : ℕ) (R : ℝ) : ThetaBit d b R :=
  intVecToThetaBit R (fun _ => 0) (fun _ => ⟨neg_nonpos.mpr (Int.natCast_nonneg _), Int.natCast_nonneg _⟩)

lemma zeroThetaBit_val (d b : ℕ) (R : ℝ) : (zeroThetaBit d b R).1 = fun _ => 0 := by
  ext i
  simp [zeroThetaBit, intVecToThetaBit_val]

/-- Memoryless constant algorithm `θ_t ≡ 0` with `0` bits of auxiliary memory (`I = Unit`). -/
noncomputable def zeroBitAlgorithm (d b : ℕ) (R : ℝ) :
    CLAlgorithm (ThetaBit d b R) (SlabTask d) Unit where
  theta0 := zeroThetaBit d b R
  info0 := ()
  updateTheta _ _ _ := zeroThetaBit d b R
  updateInfo _ _ _ := ()

lemma zeroBitAlgorithm_run (d b : ℕ) (R : ℝ) (H : List (SlabTask d)) :
    (zeroBitAlgorithm d b R).run H = (zeroThetaBit d b R, ()) := by
  unfold CLAlgorithm.run
  suffices ∀ (s : ThetaBit d b R × Unit), s = (zeroThetaBit d b R, ()) →
      (zeroBitAlgorithm d b R).runFrom s H = (zeroThetaBit d b R, ()) from this _ rfl
  induction H with
  | nil => intro s hs; exact hs
  | cons p ps ih =>
    intro s hs
    exact ih _ rfl

/-- **Remark 1 (Exact κ ≤ 1 0-bit optimality):**
Whenever `κ = RL/ε ≤ 1`, the memoryless constant algorithm `θ_t ≡ 0` with `0` bits of
auxiliary memory (`|I| = 1`, `log₂ |I| = 0`) is weakly (and literally) optimal in every dimension. -/
theorem kappa_le_one_zero_bit_optimal {d b : ℕ} {R L ε : ℝ}
    (hε : 0 < ε) (hκ : R * L / ε ≤ 1) :
    WeaklyOptimal (bitSlabSetting d b R L ε) (zeroBitAlgorithm d b R) ∧
    Fintype.card Unit = 1 ∧ Real.logb 2 (Fintype.card Unit : ℝ) = 0 := by
  have hRL : R * L ≤ ε := by
    have := mul_le_mul_of_nonneg_right hκ hε.le
    rwa [div_mul_cancel₀ _ hε.ne', one_mul] at this
  refine ⟨⟨?_, ?_⟩, Fintype.card_unit, by simp⟩
  · intro H hH _
    rw [zeroBitAlgorithm_run, CLSetting.mem_SATHistory_iff]
    intro p hp
    rw [bitSlabSetting_mem_SAT, zeroThetaBit_val, dot_zero_left, sub_zero]
    exact (hH p hp).2.trans hRL
  · intro _ _ _ _ _ _ _
    exact ⟨rfl, rfl⟩

/-- **Remark 1(2) (Homogeneous / zero-target slabs `y = 0` require 0 auxiliary memory):**
If admissible tasks have zero target `y = 0`, then `θ_t ≡ 0` is literally optimal for every `ε > 0`. -/
noncomputable def homogeneousSlabSetting (d b : ℕ) (R L ε : ℝ) :
    CLSetting (ThetaBit d b R) (SlabTask d) where
  C θ p := decide (|p.2 - dot θ.1 p.1| ≤ ε)
  admissible := {p | l2Norm p.1 ≤ L ∧ p.2 = 0}

theorem homogeneous_slabs_zero_bit_optimal {d b : ℕ} {R L ε : ℝ} (hε : 0 < ε) :
    WeaklyOptimal (homogeneousSlabSetting d b R L ε) (zeroBitAlgorithm d b R) ∧
    Fintype.card Unit = 1 ∧ Real.logb 2 (Fintype.card Unit : ℝ) = 0 := by
  refine ⟨⟨?_, ?_⟩, Fintype.card_unit, by simp⟩
  · intro H hH _
    rw [zeroBitAlgorithm_run, CLSetting.mem_SATHistory_iff]
    intro p hp
    simp only [CLSetting.SAT, homogeneousSlabSetting, Set.mem_setOf_eq, decide_eq_true_eq,
      zeroThetaBit_val, dot_zero_left, sub_zero, (hH p hp).2, abs_zero]
    exact hε.le
  · intro _ _ _ _ _ _ _
    exact ⟨rfl, rfl⟩

/-! ## Section 4: Non-Nested ≠ Separated Counterexample (Theorem 1 Illustration) -/

/-- Counterexample from Section 2.2: in `[-1, 1]^2`, the two linear-slab half-spaces
`P₁ = {θ₀ + θ₁ ≤ 3/2}` and `P₂ = {θ₀ + θ₁ ≥ -3/2}` are non-nested, yet their union
equals `[-1, 1]^2` (convex), and NO admissible slab history separates them! -/
theorem non_nested_not_separated_counterexample {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hκ : (3 : ℝ) / 2 ≤ 1 * L / ε) :
    let S := continuousSlabSetting 2 1 L ε
    let a₁ : Fin 2 → ℝ := fun _ => 1
    let a₂ : Fin 2 → ℝ := fun _ => -1
    let p₁ := halfspaceSlab 1 L ε a₁ ((3 : ℝ) / 2)
    let p₂ := halfspaceSlab 1 L ε a₂ ((3 : ℝ) / 2)
    p₁ ∈ S.admissible ∧ p₂ ∈ S.admissible ∧
    (∃ θ ∈ S.SAT p₁, θ ∉ S.SAT p₂) ∧
    (∃ θ ∈ S.SAT p₂, θ ∉ S.SAT p₁) ∧
    S.SAT p₁ ∪ S.SAT p₂ = Set.univ ∧
    ¬ Separated S [p₁] [p₂] := by
  intro S a₁ a₂ p₁ p₂
  have ha₁ : a₁ ≠ 0 := fun h => by have := congrFun h 0; norm_num [a₁] at this
  have ha₂ : a₂ ≠ 0 := fun h => by have := congrFun h 0; norm_num [a₂] at this
  have h1a₁ : l1Norm a₁ = 2 := by simp [l1Norm, a₁]
  have h1a₂ : l1Norm a₂ = 2 := by simp [l1Norm, a₂]
  have hc₁ : |(3 : ℝ) / 2| ≤ l1Norm a₁ * 1 := by rw [h1a₁]; norm_num
  have hc₂ : |(3 : ℝ) / 2| ≤ l1Norm a₂ * 1 := by rw [h1a₂]; norm_num
  obtain ⟨hadm₁, hiff₁⟩ := halfspace_realization_real one_pos hL hε hκ a₁ ha₁ ((3 : ℝ) / 2) hc₁
  obtain ⟨hadm₂, hiff₂⟩ := halfspace_realization_real one_pos hL hε hκ a₂ ha₂ ((3 : ℝ) / 2) hc₂
  have hSAT₁ : ∀ θ : ContinuousBox 2 1, θ ∈ S.SAT p₁ ↔ θ.1 0 + θ.1 1 ≤ 3 / 2 := by
    intro θ
    rw [continuousSlabSetting_mem_SAT, hiff₁ θ.1 θ.2]
    simp [dot, a₁, Fin.sum_univ_two]
  have hSAT₂ : ∀ θ : ContinuousBox 2 1, θ ∈ S.SAT p₂ ↔ -(3 / 2 : ℝ) ≤ θ.1 0 + θ.1 1 := by
    intro θ
    rw [continuousSlabSetting_mem_SAT, hiff₂ θ.1 θ.2]
    simp only [dot, a₂, Fin.sum_univ_two, neg_mul, one_mul]
    constructor <;> intro h <;> linarith
  refine ⟨hadm₁, hadm₂, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun _ => -1, fun _ => by norm_num⟩, ?_, ?_⟩
    · rw [hSAT₁]; norm_num
    · rw [hSAT₂]; norm_num
  · refine ⟨⟨fun _ => 1, fun _ => by norm_num⟩, ?_, ?_⟩
    · rw [hSAT₂]; norm_num
    · rw [hSAT₁]; norm_num
  · ext θ
    simp only [Set.mem_union, Set.mem_univ, iff_true, hSAT₁, hSAT₂]
    rcases le_or_gt (θ.1 0 + θ.1 1) (3 / 2 : ℝ) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro ⟨G, _, ⟨θ₁, hθ₁H, hθ₁G⟩, ⟨θ₂, hθ₂H, hθ₂G⟩, hempty⟩
    have h1 : θ₁.1 0 + θ₁.1 1 ≤ 3 / 2 := (hSAT₁ θ₁).mp hθ₁H.1
    have h2 : -(3 / 2 : ℝ) ≤ θ₂.1 0 + θ₂.1 1 := (hSAT₂ θ₂).mp hθ₂H.1
    by_cases h1' : -(3 / 2 : ℝ) ≤ θ₁.1 0 + θ₁.1 1
    · have : θ₁ ∈ S.SATHistory [p₁] ∩ S.SATHistory [p₂] ∩ S.SATHistory G :=
        ⟨⟨hθ₁H, ⟨(hSAT₂ θ₁).mpr h1', trivial⟩⟩, hθ₁G⟩
      rw [hempty] at this
      exact this
    · by_cases h2' : θ₂.1 0 + θ₂.1 1 ≤ 3 / 2
      · have : θ₂ ∈ S.SATHistory [p₁] ∩ S.SATHistory [p₂] ∩ S.SATHistory G :=
          ⟨⟨⟨(hSAT₁ θ₂).mpr h2', trivial⟩, hθ₂H⟩, hθ₂G⟩
        rw [hempty] at this
        exact this
      · push_neg at h1' h2'
        let s₁ := θ₁.1 0 + θ₁.1 1
        let s₂ := θ₂.1 0 + θ₂.1 1
        have hs : 0 < s₂ - s₁ := by linarith
        let t : ℝ := -s₁ / (s₂ - s₁)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hs.le
        have ht1 : t ≤ 1 := (div_le_one hs).mpr (by linarith)
        let z : ContinuousBox 2 1 :=
          ⟨fun i => (1 - t) * θ₁.1 i + t * θ₂.1 i, fun i => by
            calc
              |(1 - t) * θ₁.1 i + t * θ₂.1 i|
                  ≤ |(1 - t) * θ₁.1 i| + |t * θ₂.1 i| := abs_add_le _ _
              _ = (1 - t) * |θ₁.1 i| + t * |θ₂.1 i| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
              _ ≤ (1 - t) * 1 + t * 1 := by
                nlinarith [θ₁.2 i, θ₂.2 i]
              _ = 1 := by ring⟩
        have hz_sum : z.1 0 + z.1 1 = 0 := by
          have : z.1 0 + z.1 1 = (1 - t) * s₁ + t * s₂ := by simp [z, s₁, s₂]; ring
          rw [this]
          have : (1 - t) * s₁ + t * s₂ = s₁ + t * (s₂ - s₁) := by ring
          rw [this]
          simp only [t]
          rw [div_mul_cancel₀ _ hs.ne']
          ring
        have hzG : z ∈ S.SATHistory G := by
          rw [CLSetting.mem_SATHistory_iff]
          intro q hq
          have hq1 : |q.2 - dot θ₁.1 q.1| ≤ ε :=
            (continuousSlabSetting_mem_SAT θ₁ q).mp ((CLSetting.mem_SATHistory_iff S G θ₁).mp hθ₁G q hq)
          have hq2 : |q.2 - dot θ₂.1 q.1| ≤ ε :=
            (continuousSlabSetting_mem_SAT θ₂ q).mp ((CLSetting.mem_SATHistory_iff S G θ₂).mp hθ₂G q hq)
          rw [continuousSlabSetting_mem_SAT]
          have hdotz : q.2 - dot z.1 q.1 = (1 - t) * (q.2 - dot θ₁.1 q.1) + t * (q.2 - dot θ₂.1 q.1) := by
            have : dot z.1 q.1 = (1 - t) * dot θ₁.1 q.1 + t * dot θ₂.1 q.1 := by
              simp [z, dot, Fin.sum_univ_two]; ring
            rw [this]; ring
          rw [hdotz]
          calc
            |(1 - t) * (q.2 - dot θ₁.1 q.1) + t * (q.2 - dot θ₂.1 q.1)|
                ≤ |(1 - t) * (q.2 - dot θ₁.1 q.1)| + |t * (q.2 - dot θ₂.1 q.1)| := abs_add_le _ _
            _ = (1 - t) * |q.2 - dot θ₁.1 q.1| + t * |q.2 - dot θ₂.1 q.1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
            _ ≤ (1 - t) * ε + t * ε := by nlinarith
            _ = ε := by ring
        have hz_in : z ∈ S.SATHistory [p₁] ∩ S.SATHistory [p₂] ∩ S.SATHistory G :=
          ⟨⟨⟨(hSAT₁ z).mpr (by linarith), trivial⟩, ⟨(hSAT₂ z).mpr (by linarith), trivial⟩⟩, hzG⟩
        rw [hempty] at hz_in
        exact hz_in

/-! ## Section 5: Lemma 2 (Universal Exposed-Edge Separation) -/

/-- A family of `M` pairwise vertex-disjoint exposed lattice edges `[p_m, q_m] ⊆ [-N, N]^d`
with supporting functionals `(ν_m, γ_m)` strictly separating each edge from all other endpoints. -/
structure ExposedLatticeEdges (d N M : ℕ) where
  p : Fin M → Fin d → ℤ
  q : Fin M → Fin d → ℤ
  ν : Fin M → Fin d → ℝ
  γ : Fin M → ℝ
  p_in_box : ∀ m i, -(N : ℤ) ≤ p m i ∧ p m i ≤ (N : ℤ)
  q_in_box : ∀ m i, -(N : ℤ) ≤ q m i ∧ q m i ≤ (N : ℤ)
  endpoints_ne : ∀ m, p m ≠ q m
  ν_ne_zero : ∀ m, ν m ≠ 0
  p_on_face : ∀ m, dot (ν m) (fun i => (p m i : ℝ)) = γ m
  q_on_face : ∀ m, dot (ν m) (fun i => (q m i : ℝ)) = γ m
  other_p_strict : ∀ m j, j ≠ m → γ m < dot (ν m) (fun i => (p j i : ℝ))
  other_q_strict : ∀ m j, j ≠ m → γ m < dot (ν m) (fun i => (q j i : ℝ))

/-- **Lemma 2 (Universal Exposed-Edge Separation Lemma):**
Any `M` pairwise vertex-disjoint exposed lattice edges in `Λ_N^d` (`N = 2^{b-1}`)
yield `2^M` histories of length `M` of linear slabs in `Q_{L, ε}` that are pairwise separated
by a single slab on BOTH `Θ_b` and `[-R, R]^d` whenever `κ = RL/ε ≥ 3/2`. -/
theorem universal_exposed_edge_separation {d b M : ℕ} {R L ε : ℝ}
    (hd : 1 ≤ d) (hR : 0 < R) (hL : 0 < L) (hε : 0 < ε) (hκ : (3 : ℝ) / 2 ≤ R * L / ε)
    (E : ExposedLatticeEdges d (gridRadius b) M) :
    ∃ (H : (Fin M → Bool) → List (SlabTask d)),
      (∀ σ, (H σ).length = M) ∧
      PairwiseSeparated (bitSlabSetting d b R L ε) H ∧
      PairwiseSeparated (continuousSlabSetting d R L ε) H := by
  let N := gridRadius b
  have hNpos : 0 < N := gridRadius_pos b
  have hNRpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_d : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  -- Real coordinate views of endpoints
  let pR : Fin M → Fin d → ℝ := fun m i => (E.p m i : ℝ)
  let qR : Fin M → Fin d → ℝ := fun m i => (E.q m i : ℝ)
  have hp_box : ∀ m i, |pR m i| ≤ (N : ℝ) := fun m i => by
    rw [abs_le]
    dsimp only [pR, N]
    exact ⟨by exact_mod_cast (E.p_in_box m i).1, by exact_mod_cast (E.p_in_box m i).2⟩
  have hq_box : ∀ m i, |qR m i| ≤ (N : ℝ) := fun m i => by
    rw [abs_le]
    dsimp only [qR, N]
    exact ⟨by exact_mod_cast (E.q_in_box m i).1, by exact_mod_cast (E.q_in_box m i).2⟩
  -- For each m, construct the three half-space slabs (F_{p_m}^+, F_{q_m}^+, G_m)
  have hedge : ∀ m : Fin M,
      ∃ (fp fq g : SlabTask d),
        fp ∈ admissibleSlabs d R L ∧
        fq ∈ admissibleSlabs d R L ∧
        g ∈ admissibleSlabs d R L ∧
        (intVecToThetaBit R (E.q m) (E.q_in_box m) ∈ (bitSlabSetting d b R L ε).SAT fp) ∧
        (intVecToThetaBit R (E.p m) (E.p_in_box m) ∈ (bitSlabSetting d b R L ε).SAT fq) ∧
        (intVecToThetaBit R (E.p m) (E.p_in_box m) ∈ (bitSlabSetting d b R L ε).SAT g) ∧
        (intVecToThetaBit R (E.q m) (E.q_in_box m) ∈ (bitSlabSetting d b R L ε).SAT g) ∧
        (∀ j, j ≠ m →
          intVecToThetaBit R (E.p j) (E.p_in_box j) ∈ (bitSlabSetting d b R L ε).SAT fp ∧
          intVecToThetaBit R (E.q j) (E.q_in_box j) ∈ (bitSlabSetting d b R L ε).SAT fp ∧
          intVecToThetaBit R (E.p j) (E.p_in_box j) ∈ (bitSlabSetting d b R L ε).SAT fq ∧
          intVecToThetaBit R (E.q j) (E.q_in_box j) ∈ (bitSlabSetting d b R L ε).SAT fq) ∧
        (∀ θ : ContinuousBox d R,
          ¬ (θ ∈ (continuousSlabSetting d R L ε).SAT fp ∧
             θ ∈ (continuousSlabSetting d R L ε).SAT fq ∧
             θ ∈ (continuousSlabSetting d R L ε).SAT g)) := by
    intro m
    let diff : Fin d → ℝ := fun i => qR m i - pR m i
    have hdiff_ne : diff ≠ 0 := by
      intro h
      apply E.endpoints_ne m
      ext i
      have hi : qR m i - pR m i = 0 := congrFun h i
      have hi' : (E.q m i : ℝ) = (E.p m i : ℝ) := by linarith
      exact_mod_cast hi'.symm
    let Lm : ℝ := l2Norm diff
    have hLm_pos : 0 < Lm := l2Norm_pos_of_ne_zero hdiff_ne
    have hLm_le : Lm ≤ 2 * Real.sqrt d * (N : ℝ) := by
      have hbd : ∀ i, |diff i| ≤ 2 * (N : ℝ) := fun i => by
        calc
          |qR m i - pR m i| ≤ |qR m i| + |pR m i| := abs_sub _ _
          _ ≤ (N : ℝ) + (N : ℝ) := add_le_add (hq_box m i) (hp_box m i)
          _ = 2 * (N : ℝ) := by ring
      have := l2Norm_le_sqrt_dim_mul_bound diff (by positivity) hbd
      linarith
    let um : Fin d → ℝ := fun i => diff i / Lm
    have hum_norm : l2Norm um = 1 := by
      unfold l2Norm l2NormSq
      have hsum : ∑ i : Fin d, (diff i / Lm) ^ 2 = (∑ i : Fin d, (diff i) ^ 2) / Lm ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => div_pow _ _ 2
      rw [hsum, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hLm_pos.le]
      exact div_self hLm_pos.ne'
    have hum_dot_diff : dot um diff = Lm := by
      have h1 : dot um diff = l2NormSq diff / Lm := by
        unfold dot l2NormSq
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by simp [um]; ring
      rw [h1]
      have hsq : l2NormSq diff = Lm ^ 2 := (Real.sq_sqrt (l2NormSq_nonneg diff)).symm
      rw [hsq, sq, mul_div_cancel_right₀ Lm hLm_pos.ne']
    -- Choose positive tilt τ_m small enough for all j ≠ m
    have hτ_exists : ∃ τ : ℝ, 0 < τ ∧
        ∀ j : Fin M, j ≠ m →
          τ * (4 * Real.sqrt d * (N : ℝ)) ≤ dot (E.ν m) (pR j) - E.γ m ∧
          τ * (4 * Real.sqrt d * (N : ℝ)) ≤ dot (E.ν m) (qR j) - E.γ m := by
      let S_other : Finset (Fin M) := Finset.univ.erase m
      by_cases hne : S_other.Nonempty
      · let margins : Finset ℝ :=
          S_other.image (fun j => min (dot (E.ν m) (pR j) - E.γ m) (dot (E.ν m) (qR j) - E.γ m))
        have hm_ne : margins.Nonempty := hne.image _
        let Δ := margins.min' hm_ne
        have hΔ_pos : 0 < Δ := by
          rw [Finset.lt_min'_iff]
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
          exact lt_min (sub_pos.mpr (E.other_p_strict m j hjm))
                       (sub_pos.mpr (E.other_q_strict m j hjm))
        refine ⟨Δ / (4 * Real.sqrt d * (N : ℝ)), div_pos hΔ_pos (by positivity), fun j hjm => ?_⟩
        rw [div_mul_cancel₀ _ (by positivity)]
        have hjmem : j ∈ S_other := Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩
        have hle : Δ ≤ min (dot (E.ν m) (pR j) - E.γ m) (dot (E.ν m) (qR j) - E.γ m) :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ hjmem)
        exact ⟨le_trans hle (min_le_left _ _), le_trans hle (min_le_right _ _)⟩
      · refine ⟨1, one_pos, fun j hjm => ?_⟩
        exfalso
        exact hne ⟨j, Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩⟩
    rcases hτ_exists with ⟨τ, hτ_pos, hτ_bound⟩
    let am : Fin d → ℝ := fun i => E.ν m i + τ * um i
    let bm : Fin d → ℝ := fun i => E.ν m i - τ * um i
    have ham_diff : dot am diff = τ * Lm := by
      have : dot am diff = dot (E.ν m) diff + τ * dot um diff := by
        simp only [am]
        rw [dot_add_left, dot_smul_left]
      have hν_diff : dot (E.ν m) diff = 0 := by
        simp only [diff]
        rw [dot_sub_right, E.q_on_face m, E.p_on_face m, sub_self]
      rw [this, hν_diff, hum_dot_diff, zero_add]
    have hbm_diff : dot bm diff = -(τ * Lm) := by
      have : dot bm diff = dot (E.ν m) diff - τ * dot um diff := by
        simp only [bm]
        rw [dot_sub_left, dot_smul_left]
      have hν_diff : dot (E.ν m) diff = 0 := by
        simp only [diff]
        rw [dot_sub_right, E.q_on_face m, E.p_on_face m, sub_self]
      rw [this, hν_diff, hum_dot_diff, zero_sub]
    have ham_ne : am ≠ 0 := by
      intro h
      have : dot am diff = 0 := by rw [h]; exact dot_zero_left diff
      linarith [mul_pos hτ_pos hLm_pos]
    have hbm_ne : bm ≠ 0 := by
      intro h
      have : dot bm diff = 0 := by rw [h]; exact dot_zero_left diff
      linarith [mul_pos hτ_pos hLm_pos]
    let cp : ℝ := dot am (pR m) + (3 / 4 : ℝ) * τ * Lm
    let cq : ℝ := dot bm (qR m) + (3 / 4 : ℝ) * τ * Lm
    have ham_pq : dot am (qR m) - dot am (pR m) = τ * Lm := by
      rw [← dot_sub_right]; exact ham_diff
    have hbm_pq : dot bm (pR m) - dot bm (qR m) = τ * Lm := by
      have : dot bm (pR m) - dot bm (qR m) = -dot bm diff := by
        simp only [diff]; rw [dot_sub_right]; ring
      rw [this, hbm_diff, neg_neg]
    have hcp_bound : |-cp| ≤ l1Norm (fun i => -am i) * (N : ℝ) := by
      rw [abs_neg, l1Norm_neg, abs_le]
      have hp_b := abs_le.mp (abs_dot_le_l1Norm_mul_bound am (pR m) (hp_box m))
      have hq_b := abs_le.mp (abs_dot_le_l1Norm_mul_bound am (qR m) (hq_box m))
      dsimp only [cp]
      constructor <;> linarith [mul_pos hτ_pos hLm_pos]
    have hcq_bound : |-cq| ≤ l1Norm (fun i => -bm i) * (N : ℝ) := by
      rw [abs_neg, l1Norm_neg, abs_le]
      have hp_b := abs_le.mp (abs_dot_le_l1Norm_mul_bound bm (pR m) (hp_box m))
      have hq_b := abs_le.mp (abs_dot_le_l1Norm_mul_bound bm (qR m) (hq_box m))
      dsimp only [cq]
      constructor <;> linarith [mul_pos hτ_pos hLm_pos]
    have hγ_bound : |E.γ m| ≤ l1Norm (E.ν m) * (N : ℝ) := by
      rw [← E.p_on_face m]
      exact abs_dot_le_l1Norm_mul_bound (E.ν m) (pR m) (hp_box m)
    let fp := latticeHalfspaceSlab R L ε N (fun i => -am i) (-cp)
    let fq := latticeHalfspaceSlab R L ε N (fun i => -bm i) (-cq)
    let g := latticeHalfspaceSlab R L ε N (E.ν m) (E.γ m)
    have hneg_am : (fun i => -am i) ≠ 0 := fun h => ham_ne (funext fun i => by
      have := congrFun h i; simp only [Pi.zero_apply] at this ⊢; linarith)
    have hneg_bm : (fun i => -bm i) ≠ 0 := fun h => hbm_ne (funext fun i => by
      have := congrFun h i; simp only [Pi.zero_apply] at this ⊢; linarith)
    obtain ⟨hfp_adm, hfp_iff⟩ := halfspace_realization_lattice hR hL hε hNpos hκ _ hneg_am (-cp) hcp_bound
    obtain ⟨hfq_adm, hfq_iff⟩ := halfspace_realization_lattice hR hL hε hNpos hκ _ hneg_bm (-cq) hcq_bound
    obtain ⟨hg_adm, hg_iff⟩ := halfspace_realization_lattice hR hL hε hNpos hκ (E.ν m) (E.ν_ne_zero m) (E.γ m) hγ_bound
    -- Helper: scaling `intVecToThetaBit` back by `N / R` recovers the integer vector in `ℝ^d`
    have hscale_int : ∀ (z : Fin d → ℤ) (hz : ∀ i, -(N : ℤ) ≤ z i ∧ z i ≤ (N : ℤ)),
        (fun i => ((N : ℝ) / R) * (intVecToThetaBit R z hz).1 i) = fun i => (z i : ℝ) := by
      intro z hz
      ext i
      rw [intVecToThetaBit_val]
      dsimp only [N]
      have hNne : ((gridRadius b : ℕ) : ℝ) ≠ 0 := hNRpos.ne'
      field_simp [hR.ne', hNne]
    -- Check other endpoints lie in F_{p_m}^+ and F_{q_m}^+
    have hother_in : ∀ (w : Fin d → ℝ), (∀ i, |w i| ≤ (N : ℝ)) →
        τ * (4 * Real.sqrt d * (N : ℝ)) ≤ dot (E.ν m) w - E.γ m →
        cp ≤ dot am w ∧ cq ≤ dot bm w := by
      intro w hw hgap
      have hwp_le : |dot um (fun i => w i - pR m i)| ≤ 2 * Real.sqrt d * (N : ℝ) := by
        have hbd : ∀ i, |w i - pR m i| ≤ 2 * (N : ℝ) := fun i => by
          calc
            |w i - pR m i| ≤ |w i| + |pR m i| := abs_sub _ _
            _ ≤ (N : ℝ) + (N : ℝ) := add_le_add (hw i) (hp_box m i)
            _ = 2 * (N : ℝ) := by ring
        calc
          |dot um (fun i => w i - pR m i)| ≤ l2Norm um * l2Norm (fun i => w i - pR m i) :=
            abs_dot_le_l2Norm_mul_l2Norm _ _
          _ = l2Norm (fun i => w i - pR m i) := by rw [hum_norm, one_mul]
          _ ≤ Real.sqrt d * (2 * (N : ℝ)) := l2Norm_le_sqrt_dim_mul_bound _ (by positivity) hbd
          _ = 2 * Real.sqrt d * (N : ℝ) := by ring
      have hwq_le : |dot um (fun i => w i - qR m i)| ≤ 2 * Real.sqrt d * (N : ℝ) := by
        have hbd : ∀ i, |w i - qR m i| ≤ 2 * (N : ℝ) := fun i => by
          calc
            |w i - qR m i| ≤ |w i| + |qR m i| := abs_sub _ _
            _ ≤ (N : ℝ) + (N : ℝ) := add_le_add (hw i) (hq_box m i)
            _ = 2 * (N : ℝ) := by ring
        calc
          |dot um (fun i => w i - qR m i)| ≤ l2Norm um * l2Norm (fun i => w i - qR m i) :=
            abs_dot_le_l2Norm_mul_l2Norm _ _
          _ = l2Norm (fun i => w i - qR m i) := by rw [hum_norm, one_mul]
          _ ≤ Real.sqrt d * (2 * (N : ℝ)) := l2Norm_le_sqrt_dim_mul_bound _ (by positivity) hbd
          _ = 2 * Real.sqrt d * (N : ℝ) := by ring
      have h1 : dot am w - dot am (pR m) =
          (dot (E.ν m) w - E.γ m) + τ * dot um (fun i => w i - pR m i) := by
        have : dot am w - dot am (pR m) = dot am (fun i => w i - pR m i) := by
          rw [dot_sub_right]
        rw [this]
        simp only [am]
        rw [dot_add_left, dot_smul_left, dot_sub_right, E.p_on_face m]
      have h2 : dot bm w - dot bm (qR m) =
          (dot (E.ν m) w - E.γ m) - τ * dot um (fun i => w i - qR m i) := by
        have : dot bm w - dot bm (qR m) = dot bm (fun i => w i - qR m i) := by
          rw [dot_sub_right]
        rw [this]
        simp only [bm]
        rw [dot_sub_left, dot_smul_left, dot_sub_right, E.q_on_face m]
      have hwp1 := (abs_le.mp hwp_le).1
      have hwq2 := (abs_le.mp hwq_le).2
      constructor
      · simp only [cp]
        nlinarith
      · simp only [cq]
        nlinarith
    refine ⟨fp, fq, g, hfp_adm, hfq_adm, hg_adm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [bitSlabSetting_mem_SAT, hfp_iff _ (thetaBit_in_box hR _), hscale_int, dot_neg_left]
      change -dot am (qR m) ≤ -cp
      dsimp only [cp]
      linarith [mul_pos hτ_pos hLm_pos]
    · rw [bitSlabSetting_mem_SAT, hfq_iff _ (thetaBit_in_box hR _), hscale_int, dot_neg_left]
      change -dot bm (pR m) ≤ -cq
      dsimp only [cq]
      linarith [mul_pos hτ_pos hLm_pos]
    · rw [bitSlabSetting_mem_SAT, hg_iff _ (thetaBit_in_box hR _), hscale_int]
      exact (E.p_on_face m).le
    · rw [bitSlabSetting_mem_SAT, hg_iff _ (thetaBit_in_box hR _), hscale_int]
      exact (E.q_on_face m).le
    · intro j hjm
      obtain ⟨hp_in, hq_in⟩ := hother_in (pR j) (hp_box j) (hτ_bound j hjm).1
      obtain ⟨hp_in', hq_in'⟩ := hother_in (qR j) (hq_box j) (hτ_bound j hjm).2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [bitSlabSetting_mem_SAT, hfp_iff _ (thetaBit_in_box hR _), hscale_int, dot_neg_left]
        linarith
      · rw [bitSlabSetting_mem_SAT, hfp_iff _ (thetaBit_in_box hR _), hscale_int, dot_neg_left]
        linarith
      · rw [bitSlabSetting_mem_SAT, hfq_iff _ (thetaBit_in_box hR _), hscale_int, dot_neg_left]
        linarith
      · rw [bitSlabSetting_mem_SAT, hfq_iff _ (thetaBit_in_box hR _), hscale_int, dot_neg_left]
        linarith
    · intro θ ⟨h1, h2, h3⟩
      let w : Fin d → ℝ := fun i => ((N : ℝ) / R) * θ.1 i
      have h1' : cp ≤ dot am w := by
        have := (hfp_iff θ.1 θ.2).mp ((continuousSlabSetting_mem_SAT θ fp).mp h1)
        rw [dot_neg_left] at this
        linarith
      have h2' : cq ≤ dot bm w := by
        have := (hfq_iff θ.1 θ.2).mp ((continuousSlabSetting_mem_SAT θ fq).mp h2)
        rw [dot_neg_left] at this
        linarith
      have h3' : dot (E.ν m) w ≤ E.γ m :=
        (hg_iff θ.1 θ.2).mp ((continuousSlabSetting_mem_SAT θ g).mp h3)
      have hsum_w : dot am w + dot bm w = 2 * dot (E.ν m) w := by
        have : dot am w = dot (E.ν m) w + τ * dot um w := by
          simp only [am]; rw [dot_add_left, dot_smul_left]
        have : dot bm w = dot (E.ν m) w - τ * dot um w := by
          simp only [bm]; rw [dot_sub_left, dot_smul_left]
        linarith
      have hsum_c : dot am (pR m) + dot bm (qR m) = 2 * E.γ m - τ * Lm := by
        have h1a : dot am (pR m) = E.γ m + τ * dot um (pR m) := by
          simp only [am]; rw [dot_add_left, dot_smul_left, E.p_on_face m]
        have h2b : dot bm (qR m) = E.γ m - τ * dot um (qR m) := by
          simp only [bm]; rw [dot_sub_left, dot_smul_left, E.q_on_face m]
        have hsub : dot um (qR m) - dot um (pR m) = Lm := by
          rw [← dot_sub_right]; exact hum_dot_diff
        rw [h1a, h2b, ← hsub]
        ring
      have : 2 * dot (E.ν m) w ≥ 2 * E.γ m + (1 / 2 : ℝ) * τ * Lm := by
        simp only [cp, cq] at h1' h2'
        linarith
      linarith [mul_pos hτ_pos hLm_pos]
  -- Extract the chosen slabs for each m : Fin M
  choose fp fq g hfp_adm hfq_adm hg_adm hq_fp hp_fq hp_g hq_g hother hempty using hedge
  let H : (Fin M → Bool) → List (SlabTask d) :=
    fun σ => List.ofFn (fun m : Fin M => if σ m then fq m else fp m)
  have hlen : ∀ σ, (H σ).length = M := fun σ => List.length_ofFn
  have hadm : ∀ σ, ∀ t ∈ H σ, t ∈ admissibleSlabs d R L := by
    intro σ t ht
    rcases List.mem_ofFn.mp ht with ⟨m, rfl⟩
    by_cases hσ : σ m
    · simp [hσ, hfq_adm m]
    · simp [hσ, hfp_adm m]
  -- Pairwise separation helper valid on both Θ_b and [-R, R]^d
  have hbit_witness : ∀ (σ : Fin M → Bool) (m : Fin M),
      (σ m = false → intVecToThetaBit R (E.q m) (E.q_in_box m) ∈
        (bitSlabSetting d b R L ε).SATHistory (H σ) ∩ (bitSlabSetting d b R L ε).SATHistory [g m]) ∧
      (σ m = true → intVecToThetaBit R (E.p m) (E.p_in_box m) ∈
        (bitSlabSetting d b R L ε).SATHistory (H σ) ∩ (bitSlabSetting d b R L ε).SATHistory [g m]) := by
    intro σ m
    constructor
    · intro hσm
      refine ⟨?_, ⟨hq_g m, trivial⟩⟩
      rw [CLSetting.mem_SATHistory_iff]
      intro t ht
      rcases List.mem_ofFn.mp ht with ⟨j, rfl⟩
      by_cases hjm : j = m
      · subst hjm; simp [hσm, hq_fp j]
      · by_cases hσj : σ j
        · simp [hσj, (hother j m (Ne.symm hjm)).2.2.2]
        · simp [hσj, (hother j m (Ne.symm hjm)).2.1]
    · intro hσm
      refine ⟨?_, ⟨hp_g m, trivial⟩⟩
      rw [CLSetting.mem_SATHistory_iff]
      intro t ht
      rcases List.mem_ofFn.mp ht with ⟨j, rfl⟩
      by_cases hjm : j = m
      · subst hjm; simp [hσm, hp_fq j]
      · by_cases hσj : σ j
        · simp [hσj, (hother j m (Ne.symm hjm)).2.2.1]
        · simp [hσj, (hother j m (Ne.symm hjm)).1]
  have hsep_bit : PairwiseSeparated (bitSlabSetting d b R L ε) H := by
    refine ⟨hadm, fun σ₁ σ₂ hne => ?_⟩
    have hex : ∃ m : Fin M, σ₁ m ≠ σ₂ m := by
      by_contra h
      push_neg at h
      exact hne (funext h)
    rcases hex with ⟨m, hm⟩
    refine ⟨[g m], fun t ht => by simp at ht; rw [ht]; exact hg_adm m, ?_, ?_, ?_⟩
    · cases h1 : σ₁ m
      · exact ⟨_, (hbit_witness σ₁ m).1 h1⟩
      · exact ⟨_, (hbit_witness σ₁ m).2 h1⟩
    · cases h2 : σ₂ m
      · exact ⟨_, (hbit_witness σ₂ m).1 h2⟩
      · exact ⟨_, (hbit_witness σ₂ m).2 h2⟩
    · ext θ
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hθ1, hθ2⟩, hθg⟩
      have h1 : (if σ₁ m then fq m else fp m) ∈ H σ₁ := List.mem_ofFn.mpr ⟨m, rfl⟩
      have h2 : (if σ₂ m then fq m else fp m) ∈ H σ₂ := List.mem_ofFn.mpr ⟨m, rfl⟩
      have hs1 := (CLSetting.mem_SATHistory_iff _ _ _).mp hθ1 _ h1
      have hs2 := (CLSetting.mem_SATHistory_iff _ _ _).mp hθ2 _ h2
      have hsg := hθg.1
      have hbox : ∀ p, θ ∈ (bitSlabSetting d b R L ε).SAT p →
          thetaBitToBox hR θ ∈ (continuousSlabSetting d R L ε).SAT p := by
        intro p hp
        rw [continuousSlabSetting_mem_SAT]
        exact (bitSlabSetting_mem_SAT θ p).mp hp
      cases hσ1 : σ₁ m <;> cases hσ2 : σ₂ m
      · exact hm (hσ1.trans hσ2.symm)
      · simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
        exact hempty m (thetaBitToBox hR θ) ⟨hbox _ hs1, hbox _ hs2, hbox _ hsg⟩
      · simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
        exact hempty m (thetaBitToBox hR θ) ⟨hbox _ hs2, hbox _ hs1, hbox _ hsg⟩
      · exact hm (hσ1.trans hσ2.symm)
  have hsep_cont : PairwiseSeparated (continuousSlabSetting d R L ε) H := by
    have hlift : ∀ (θ : ThetaBit d b R) (L' : List (SlabTask d)),
        θ ∈ (bitSlabSetting d b R L ε).SATHistory L' →
        thetaBitToBox hR θ ∈ (continuousSlabSetting d R L ε).SATHistory L' := by
      intro θ L' hθ
      rw [CLSetting.mem_SATHistory_iff] at hθ ⊢
      intro p hp
      rw [continuousSlabSetting_mem_SAT]
      exact (bitSlabSetting_mem_SAT θ p).mp (hθ p hp)
    refine ⟨hadm, fun σ₁ σ₂ hne => ?_⟩
    have hex : ∃ m : Fin M, σ₁ m ≠ σ₂ m := by
      by_contra h
      push_neg at h
      exact hne (funext h)
    rcases hex with ⟨m, hm⟩
    refine ⟨[g m], fun t ht => by simp at ht; rw [ht]; exact hg_adm m, ?_, ?_, ?_⟩
    · cases h1 : σ₁ m
      · have hw := (hbit_witness σ₁ m).1 h1
        exact ⟨thetaBitToBox hR _, hlift _ _ hw.1, hlift _ _ hw.2⟩
      · have hw := (hbit_witness σ₁ m).2 h1
        exact ⟨thetaBitToBox hR _, hlift _ _ hw.1, hlift _ _ hw.2⟩
    · cases h2 : σ₂ m
      · have hw := (hbit_witness σ₂ m).1 h2
        exact ⟨thetaBitToBox hR _, hlift _ _ hw.1, hlift _ _ hw.2⟩
      · have hw := (hbit_witness σ₂ m).2 h2
        exact ⟨thetaBitToBox hR _, hlift _ _ hw.1, hlift _ _ hw.2⟩
    · ext θ
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hθ1, hθ2⟩, hθg⟩
      have h1 : (if σ₁ m then fq m else fp m) ∈ H σ₁ := List.mem_ofFn.mpr ⟨m, rfl⟩
      have h2 : (if σ₂ m then fq m else fp m) ∈ H σ₂ := List.mem_ofFn.mpr ⟨m, rfl⟩
      have hs1 := (CLSetting.mem_SATHistory_iff _ _ _).mp hθ1 _ h1
      have hs2 := (CLSetting.mem_SATHistory_iff _ _ _).mp hθ2 _ h2
      have hsg := hθg.1
      cases hσ1 : σ₁ m <;> cases hσ2 : σ₂ m
      · exact hm (hσ1.trans hσ2.symm)
      · simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
        exact hempty m θ ⟨hs1, hs2, hsg⟩
      · simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
        exact hempty m θ ⟨hs2, hs1, hsg⟩
      · exact hm (hσ1.trans hσ2.symm)
  exact ⟨H, hlen, hsep_bit, hsep_cont⟩

/-- Direct memory lower bound from Lemma 2 + Corollary 4.4:
`M` exposed lattice edges force `|Θ_b × I| ≥ 2^M` and `log₂ |Θ_b × I| ≥ M` bits. -/
theorem exposed_edges_memory_lower_bound {d b M : ℕ} {R L ε : ℝ} {I : Type*} [Fintype I]
    (hd : 1 ≤ d) (hR : 0 < R) (hL : 0 < L) (hε : 0 < ε) (hκ : (3 : ℝ) / 2 ≤ R * L / ε)
    (E : ExposedLatticeEdges d (gridRadius b) M)
    (A : CLAlgorithm (ThetaBit d b R) (SlabTask d) I)
    (hopt : WeaklyOptimal (bitSlabSetting d b R L ε) A) :
    2 ^ M ≤ Fintype.card (ThetaBit d b R × I) ∧
    (M : ℝ) ≤ Real.logb 2 (Fintype.card (ThetaBit d b R × I) : ℝ) := by
  obtain ⟨H, _, hsep_bit, _⟩ := universal_exposed_edge_separation hd hR hL hε hκ E
  have hcard : 2 ^ M ≤ Fintype.card (ThetaBit d b R × I) := by
    have hle := state_space_card_ge_of_pairwise_separated (bitSlabSetting d b R L ε) A hopt hsep_bit
    simpa [Fintype.card_fun] using hle
  have hcardR : (2 : ℝ) ^ M ≤ (Fintype.card (ThetaBit d b R × I) : ℝ) := by exact_mod_cast hcard
  have hlog : (M : ℝ) ≤ Real.logb 2 (Fintype.card (ThetaBit d b R × I) : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcardR
    have h2 : Real.logb 2 ((2 : ℝ) ^ M) = (M : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    rwa [h2] at h1
  exact ⟨hcard, hlog⟩

/-! ## Section 6: Theorem 4 (Explicit Integer Paraboloid Memory Lower Bound for ALL d ≥ 2) -/

/-- Paraboloid grid side `K = ⌊√(N / (d - 1))⌋` with `N = 2^{b-1}`. -/
def paraboloidK (d b : ℕ) : ℕ := Nat.sqrt (gridRadius b / (d - 1))

/-- Number of disjoint adjacent pairs `M_par = ⌊(K + 1) / 2⌋ · (K + 1)^{d - 2}`. -/
def paraboloidM (d b : ℕ) : ℕ := ((paraboloidK d b + 1) / 2) * (paraboloidK d b + 1) ^ (d - 2)

/-- Explicit dimension-only constant `c_d = 1 / (3 · (2 (d - 1))^{(d - 1)/2}) > 0`. -/
noncomputable def paraboloidConst (d : ℕ) : ℝ :=
  (3 * ((2 * ((d - 1 : ℕ) : ℝ)) ^ (((d - 1 : ℕ) : ℝ) / 2)))⁻¹

lemma paraboloidConst_pos {d : ℕ} (hd : 2 ≤ d) : 0 < paraboloidConst d := by
  unfold paraboloidConst
  have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Index type of the `M_par` disjoint adjacent paraboloid pairs `(x, x + e₁)`. -/
abbrev ParaboloidPairIdx (d b : ℕ) :=
  Fin ((paraboloidK d b + 1) / 2) × (Fin (d - 2) → Fin (paraboloidK d b + 1))

lemma card_paraboloidPairIdx (d b : ℕ) :
    Fintype.card (ParaboloidPairIdx d b) = paraboloidM d b := by
  simp [ParaboloidPairIdx, paraboloidM]

/-- Lift `x : Fin (d - 1) → ℕ` to the integer paraboloid point `p_x = (x, ‖x‖₂²) ∈ ℤ^d`. -/
def paraboloidPoint {d : ℕ} (x : Fin (d - 1) → ℕ) : Fin d → ℤ :=
  fun i =>
    if h : i.1 < d - 1 then
      (x ⟨i.1, h⟩ : ℤ)
    else
      ∑ j : Fin (d - 1), (x j : ℤ) ^ 2

/-- Base coordinate vector `x ∈ {0, …, K}^{d-1}` for pair index `idx` (with even first coordinate). -/
def paraboloidBaseX {d b : ℕ} (idx : ParaboloidPairIdx d b) : Fin (d - 1) → ℕ :=
  fun j =>
    if j.1 = 0 then
      2 * idx.1.1
    else
      if h2 : j.1 - 1 < d - 2 then
        (idx.2 ⟨j.1 - 1, h2⟩).1
      else 0

/-- Adjacent coordinate vector `x' = x + e₁ ∈ {0, …, K}^{d-1}` for pair index `idx`. -/
def paraboloidShiftX {d b : ℕ} (idx : ParaboloidPairIdx d b) : Fin (d - 1) → ℕ :=
  fun j =>
    if j.1 = 0 then
      2 * idx.1.1 + 1
    else
      paraboloidBaseX idx j

/-- Explicit integer normal `a_F(x) = (2x, -1)` for the vertex-cutting half-space `F_x`. -/
def paraboloidFNormal {d : ℕ} (x : Fin (d - 1) → ℕ) : Fin d → ℝ :=
  fun i => if h : i.1 < d - 1 then 2 * (x ⟨i.1, h⟩ : ℝ) else -1

/-- Explicit integer RHS `c_F(x) = ‖x‖₂² - 1` for `F_x = {w : a_F(x)ᵀ w ≤ c_F(x)}`. -/
def paraboloidFRhs {d : ℕ} (x : Fin (d - 1) → ℕ) : ℝ :=
  (∑ j : Fin (d - 1), (x j : ℝ) ^ 2) - 1

/-- Explicit integer normal `a_G(x, x') = (-(x + x'), 1)` for the test half-space `G_{x, x'}`. -/
def paraboloidGNormal {d : ℕ} (x x' : Fin (d - 1) → ℕ) : Fin d → ℝ :=
  fun i => if h : i.1 < d - 1 then -((x ⟨i.1, h⟩ : ℝ) + (x' ⟨i.1, h⟩ : ℝ)) else 1

/-- Explicit integer RHS `c_G(x, x') = -xᵀ x'` for `G_{x, x'} = {w : a_Gᵀ w ≤ c_G}`. -/
def paraboloidGRhs {d : ℕ} (x x' : Fin (d - 1) → ℕ) : ℝ :=
  -(∑ j : Fin (d - 1), (x j : ℝ) * (x' j : ℝ))

lemma sum_split_last {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℝ) :
    ∑ i : Fin d, f i =
      (∑ j : Fin (d - 1), f ⟨j.1, by omega⟩) + f ⟨d - 1, by omega⟩ := by
  have h1 : d = (d - 1) + 1 := by omega
  let e : Fin ((d - 1) + 1) ≃ Fin d := finCongr h1.symm
  rw [← Equiv.sum_comp e f, Fin.sum_univ_castSucc]
  congr 1

lemma paraboloid_F_eval_at_point {d : ℕ} (hd : 2 ≤ d) (x y : Fin (d - 1) → ℕ) :
    paraboloidFRhs x - dot (paraboloidFNormal x) (fun i => (paraboloidPoint y i : ℝ)) =
      (∑ j : Fin (d - 1), ((y j : ℝ) - (x j : ℝ)) ^ 2) - 1 := by
  unfold dot paraboloidFRhs
  rw [sum_split_last hd]
  have hlast : ¬ (d - 1 < d - 1) := lt_irrefl _
  simp only [paraboloidFNormal, paraboloidPoint, hlast, ↓reduceDIte, Int.cast_sum, Int.cast_pow,
    Int.cast_natCast, Fin.is_lt, neg_one_mul]
  have hcomb :
      (∑ j : Fin (d - 1), (x j : ℝ) ^ 2) - 1 -
          ((∑ j : Fin (d - 1), 2 * (x j : ℝ) * (y j : ℝ)) +
            -(∑ j : Fin (d - 1), (y j : ℝ) ^ 2)) =
        (∑ j : Fin (d - 1), ((y j : ℝ) - (x j : ℝ)) ^ 2) - 1 := by
    have hsum : ∑ j : Fin (d - 1), ((y j : ℝ) - (x j : ℝ)) ^ 2 =
        (∑ j : Fin (d - 1), (y j : ℝ) ^ 2) - (∑ j : Fin (d - 1), 2 * (x j : ℝ) * (y j : ℝ)) +
          (∑ j : Fin (d - 1), (x j : ℝ) ^ 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  exact hcomb

lemma paraboloid_G_eval_at_left {d : ℕ} (hd : 2 ≤ d) (x x' : Fin (d - 1) → ℕ) :
    dot (paraboloidGNormal x x') (fun i => (paraboloidPoint x i : ℝ)) = paraboloidGRhs x x' := by
  unfold dot paraboloidGRhs
  rw [sum_split_last hd]
  have hlast : ¬ (d - 1 < d - 1) := lt_irrefl _
  simp only [paraboloidGNormal, paraboloidPoint, hlast, ↓reduceDIte, Int.cast_sum, Int.cast_pow,
    Int.cast_natCast, Fin.is_lt, one_mul]
  have hterm : ∑ j : Fin (d - 1), -((x j : ℝ) + (x' j : ℝ)) * (x j : ℝ) =
      -(∑ j : Fin (d - 1), (x j : ℝ) ^ 2) - ∑ j : Fin (d - 1), (x j : ℝ) * (x' j : ℝ) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

lemma paraboloid_G_eval_at_right {d : ℕ} (hd : 2 ≤ d) (x x' : Fin (d - 1) → ℕ) :
    dot (paraboloidGNormal x x') (fun i => (paraboloidPoint x' i : ℝ)) = paraboloidGRhs x x' := by
  unfold dot paraboloidGRhs
  rw [sum_split_last hd]
  have hlast : ¬ (d - 1 < d - 1) := lt_irrefl _
  simp only [paraboloidGNormal, paraboloidPoint, hlast, ↓reduceDIte, Int.cast_sum, Int.cast_pow,
    Int.cast_natCast, Fin.is_lt, one_mul]
  have hterm : ∑ j : Fin (d - 1), -((x j : ℝ) + (x' j : ℝ)) * (x' j : ℝ) =
      -(∑ j : Fin (d - 1), (x' j : ℝ) ^ 2) - ∑ j : Fin (d - 1), (x j : ℝ) * (x' j : ℝ) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Exact `+1/2` algebraic separation margin over ALL of `ℝ^d` for adjacent paraboloid pairs! -/
theorem paraboloid_exact_half_margin {d : ℕ} (hd : 2 ≤ d) (x x' : Fin (d - 1) → ℕ)
    (hadj : ∑ j : Fin (d - 1), ((x' j : ℝ) - (x j : ℝ)) ^ 2 = 1)
    (w : Fin d → ℝ)
    (h1 : dot (paraboloidFNormal x) w ≤ paraboloidFRhs x)
    (h2 : dot (paraboloidFNormal x') w ≤ paraboloidFRhs x') :
    paraboloidGRhs x x' + (1 / 2 : ℝ) ≤ dot (paraboloidGNormal x x') w := by
  have hsum_dot : dot (paraboloidFNormal x) w + dot (paraboloidFNormal x') w =
      -2 * dot (paraboloidGNormal x x') w := by
    unfold dot
    rw [sum_split_last hd, sum_split_last hd, sum_split_last hd]
    have hlast : ¬ (d - 1 < d - 1) := lt_irrefl _
    simp only [paraboloidFNormal, paraboloidGNormal, hlast, ↓reduceDIte, Fin.is_lt,
      neg_one_mul, one_mul]
    have hfin : ∑ j : Fin (d - 1), 2 * (x j : ℝ) * w ⟨j.1, by omega⟩ +
        ∑ j : Fin (d - 1), 2 * (x' j : ℝ) * w ⟨j.1, by omega⟩ =
        -2 * ∑ j : Fin (d - 1), -((x j : ℝ) + (x' j : ℝ)) * w ⟨j.1, by omega⟩ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hsum_rhs : paraboloidFRhs x + paraboloidFRhs x' =
      -2 * paraboloidGRhs x x' - 1 := by
    unfold paraboloidFRhs paraboloidGRhs
    have hsq : ∑ j : Fin (d - 1), (x j : ℝ) ^ 2 + ∑ j : Fin (d - 1), (x' j : ℝ) ^ 2 -
        2 * ∑ j : Fin (d - 1), (x j : ℝ) * (x' j : ℝ) =
        ∑ j : Fin (d - 1), ((x' j : ℝ) - (x j : ℝ)) ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  linarith

/-- Quantitative lower bound `M_par ≥ c_d · 2^{((d - 1)/2) b}` for all `d ≥ 2` and `2^{b-1} ≥ d - 1`. -/
theorem paraboloidM_ge_exp {d b : ℕ} (hd : 2 ≤ d) (hb : d - 1 ≤ gridRadius b) :
    paraboloidConst d * (2 : ℝ) ^ ((((d - 1 : ℕ) : ℝ) / 2) * (b : ℝ)) ≤
      (paraboloidM d b : ℝ) := by
  have hd1_pos : 0 < d - 1 := by omega
  have hd1R_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd1_pos
  have hN_pos : (0 : ℝ) < (gridRadius b : ℝ) := Nat.cast_pos.mpr (gridRadius_pos b)
  let K := paraboloidK d b
  have hK_ge1 : 1 ≤ K := by
    unfold K paraboloidK
    have hdiv : 1 ≤ gridRadius b / (d - 1) := (Nat.le_div_iff_mul_le hd1_pos).mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  -- (d - 1) * (K + 1)^2 > N
  have hK_upper : gridRadius b < (d - 1) * (K + 1) ^ 2 := by
    have h1 : gridRadius b / (d - 1) < (K + 1) ^ 2 := by
      simpa [sq, K, paraboloidK] using Nat.lt_succ_sqrt (gridRadius b / (d - 1))
    have h2 : gridRadius b / (d - 1) + 1 ≤ (K + 1) ^ 2 := h1
    have h3 : gridRadius b < (d - 1) * (gridRadius b / (d - 1) + 1) := by
      have hdm := Nat.div_add_mod (gridRadius b) (d - 1)
      have hmod := Nat.mod_lt (gridRadius b) hd1_pos
      nlinarith
    exact lt_of_lt_of_le h3 (Nat.mul_le_mul_left (d - 1) h2)
  have hK_upperR : (gridRadius b : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ 2 := by
    rw [div_le_iff₀ hd1R_pos]
    have hcast : (gridRadius b : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hK_upper.le
    linarith
  -- ⌊(K + 1) / 2⌋ ≥ (K + 1) / 3 since K + 1 ≥ 2
  have hfloor : ((K + 1 : ℕ) : ℝ) / 3 ≤ (((K + 1) / 2 : ℕ) : ℝ) := by
    have hnat : K + 1 ≤ 3 * ((K + 1) / 2) := by omega
    have hcast : ((K + 1 : ℕ) : ℝ) ≤ 3 * (((K + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hM_ge : ((K + 1 : ℕ) : ℝ) ^ (d - 1) / 3 ≤ (paraboloidM d b : ℝ) := by
    unfold paraboloidM
    have hd_split : d - 1 = 1 + (d - 2) := by omega
    have hpow : ((K + 1 : ℕ) : ℝ) ^ (d - 1) =
        ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (d - 2) := by
      conv_lhs => rw [hd_split, pow_add, pow_one]
    rw [hpow, Nat.cast_mul, Nat.cast_pow]
    have hnn : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ (d - 2) := by positivity
    calc
      ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (d - 2) / 3
          = (((K + 1 : ℕ) : ℝ) / 3) * ((K + 1 : ℕ) : ℝ) ^ (d - 2) := by ring
      _ ≤ (((K + 1) / 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (d - 2) :=
            mul_le_mul_of_nonneg_right hfloor hnn
  -- Compare (K + 1)^{d - 1} against (N / (d - 1))^{(d - 1) / 2}
  have hrpow : ((gridRadius b : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (((d - 1 : ℕ) : ℝ) / 2) ≤
      ((K + 1 : ℕ) : ℝ) ^ (d - 1) := by
    have hnn : 0 ≤ (gridRadius b : ℝ) / ((d - 1 : ℕ) : ℝ) := div_nonneg hN_pos.le hd1R_pos.le
    have hmono := Real.rpow_le_rpow hnn hK_upperR (by positivity : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) / 2)
    have hrhs : (((K + 1 : ℕ) : ℝ) ^ (2 : ℕ)) ^ (((d - 1 : ℕ) : ℝ) / 2) =
        ((K + 1 : ℕ) : ℝ) ^ (d - 1) := by
      rw [← Real.rpow_natCast ((K + 1 : ℕ) : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat]
      have hexp : (2 : ℝ) * (((d - 1 : ℕ) : ℝ) / 2) = ((d - 1 : ℕ) : ℝ) := by ring
      rw [hexp, Real.rpow_natCast]
    rwa [hrhs] at hmono
  -- Relate N = 2^{b-1} to 2^b / 2 (note b ≥ 1 follows from d - 1 ≤ 2^{b-1} or handle b = 0 separately)
  have hN_eq : (2 : ℝ) ^ (b : ℝ) / (2 * ((d - 1 : ℕ) : ℝ)) ≤
      (gridRadius b : ℝ) / ((d - 1 : ℕ) : ℝ) := by
    by_cases hb0 : b = 0
    · subst hb0
      simp only [gridRadius, Nat.zero_sub, pow_zero, Nat.cast_one, Nat.cast_zero, Real.rpow_zero]
      have : (1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ)) ≤ 1 / ((d - 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hd1R_pos]; linarith
      exact this
    · have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
      have h2 : (gridRadius b : ℝ) = (2 : ℝ) ^ (b : ℝ) / 2 := by
        unfold gridRadius
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (b - 1)]
        have hsub : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by simpa using Nat.cast_sub hb1
        rw [hsub, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      rw [h2]
      apply le_of_eq
      ring
  have hmain_rpow :
      paraboloidConst d * (2 : ℝ) ^ ((((d - 1 : ℕ) : ℝ) / 2) * (b : ℝ)) ≤
        ((gridRadius b : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (((d - 1 : ℕ) : ℝ) / 2) / 3 := by
    have hbase : ((2 : ℝ) ^ (b : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) ^ (((d - 1 : ℕ) : ℝ) / 2) ≤
        ((gridRadius b : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (((d - 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hN_eq (by positivity)
    have hsplit : ((2 : ℝ) ^ (b : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) ^ (((d - 1 : ℕ) : ℝ) / 2) =
        (2 : ℝ) ^ ((((d - 1 : ℕ) : ℝ) / 2) * (b : ℝ)) /
          (2 * ((d - 1 : ℕ) : ℝ)) ^ (((d - 1 : ℕ) : ℝ) / 2) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2
      ring
    rw [hsplit] at hbase
    unfold paraboloidConst
    have hrew : (3 * (2 * ((d - 1 : ℕ) : ℝ)) ^ (((d - 1 : ℕ) : ℝ) / 2))⁻¹ *
        (2 : ℝ) ^ ((((d - 1 : ℕ) : ℝ) / 2) * (b : ℝ)) =
        ((2 : ℝ) ^ ((((d - 1 : ℕ) : ℝ) / 2) * (b : ℝ)) /
          (2 * ((d - 1 : ℕ) : ℝ)) ^ (((d - 1 : ℕ) : ℝ) / 2)) / 3 := by
      rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hbase (by norm_num)
  linarith [div_le_div_of_nonneg_right hrpow (by norm_num : (0 : ℝ) ≤ 3)]

/-- **Theorem 4 (Explicit Integer Paraboloid Separated Family for ALL d ≥ 2):**
Constructs an explicit family of `2^{M_par}` histories of length `M_par` of linear slabs in
`Q_{L, ε}` pairwise separated on BOTH `Θ_b` and `[-R, R]^d` by a single slab. -/
theorem paraboloid_separated_histories {d b : ℕ} {R L ε : ℝ}
    (hd : 2 ≤ d)
    (hR : 0 < R) (hL : 0 < L) (hε : 0 < ε) (hκ : (3 : ℝ) / 2 ≤ R * L / ε) :
    ∃ (H : (ParaboloidPairIdx d b → Bool) → List (SlabTask d)),
      (∀ σ, (H σ).length = paraboloidM d b) ∧
      PairwiseSeparated (bitSlabSetting d b R L ε) H ∧
      PairwiseSeparated (continuousSlabSetting d R L ε) H := by
  let N := gridRadius b
  let K := paraboloidK d b
  have hNpos : 0 < N := gridRadius_pos b
  have hNRpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hKsq : (d - 1) * K ^ 2 ≤ N := by
    have h1 : K ^ 2 ≤ N / (d - 1) := by simpa [sq, K, paraboloidK] using Nat.sqrt_le (N / (d - 1))
    exact (Nat.mul_le_mul_left (d - 1) h1).trans (Nat.mul_div_le N (d - 1))
  have hK_le_N : K ≤ N := by
    have hd1 : 1 ≤ d - 1 := by omega
    calc
      K ≤ K * K := Nat.le_mul_self K
      _ = K ^ 2 := (sq K).symm
      _ ≤ (d - 1) * K ^ 2 := Nat.le_mul_of_pos_left _ hd1
      _ ≤ N := hKsq
  -- Box bounds for any x : Fin (d - 1) → ℕ with all entries ≤ K
  have hpoint_in_box : ∀ (x : Fin (d - 1) → ℕ), (∀ j, x j ≤ K) →
      ∀ i : Fin d, -(N : ℤ) ≤ paraboloidPoint x i ∧ paraboloidPoint x i ≤ (N : ℤ) := by
    intro x hx i
    unfold paraboloidPoint
    split_ifs with hi
    · constructor
      · linarith [Int.natCast_nonneg (x ⟨i.1, hi⟩), Int.natCast_nonneg N]
      · exact_mod_cast (hx ⟨i.1, hi⟩).trans hK_le_N
    · constructor
      · have hnn : (0 : ℤ) ≤ ∑ j : Fin (d - 1), (x j : ℤ) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith [Int.natCast_nonneg N]
      · have hsum : ∑ j : Fin (d - 1), (x j : ℤ) ^ 2 ≤ ((d - 1 : ℕ) : ℤ) * (K : ℤ) ^ 2 := by
          calc
            ∑ j : Fin (d - 1), (x j : ℤ) ^ 2 ≤ ∑ _j : Fin (d - 1), (K : ℤ) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hxj : (x j : ℤ) ≤ (K : ℤ) := by exact_mod_cast hx j
              nlinarith [Int.natCast_nonneg (x j)]
            _ = ((d - 1 : ℕ) : ℤ) * (K : ℤ) ^ 2 := by simp
        have hcast : ((d - 1 : ℕ) : ℤ) * (K : ℤ) ^ 2 ≤ (N : ℤ) := by exact_mod_cast hKsq
        exact hsum.trans hcast
  -- Bounds for paraboloidBaseX and paraboloidShiftX
  have hbase_le : ∀ (idx : ParaboloidPairIdx d b) (j : Fin (d - 1)), paraboloidBaseX idx j ≤ K := by
    intro idx j
    unfold paraboloidBaseX
    split_ifs with h0 h2
    · have := idx.1.2
      omega
    · exact Nat.lt_succ_iff.mp (idx.2 ⟨j.1 - 1, h2⟩).2
    · exact Nat.zero_le K
  have hshift_le : ∀ (idx : ParaboloidPairIdx d b) (j : Fin (d - 1)), paraboloidShiftX idx j ≤ K := by
    intro idx j
    unfold paraboloidShiftX
    split_ifs with h0
    · have := idx.1.2
      omega
    · exact hbase_le idx j
  -- Disjointness / injectivity of base and shift vectors
  have hdisj_base_shift : ∀ idx₁ idx₂ : ParaboloidPairIdx d b,
      paraboloidBaseX idx₁ ≠ paraboloidShiftX idx₂ := by
    intro idx₁ idx₂ h
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [paraboloidBaseX, paraboloidShiftX, ↓reduceIte] at h0
    omega
  have hinj_base : Function.Injective (paraboloidBaseX (d := d) (b := b)) := by
    intro idx₁ idx₂ h
    ext
    · have h0 := congrFun h ⟨0, by omega⟩
      simp only [paraboloidBaseX, ↓reduceIte] at h0
      omega
    · rename_i k
      have hk : k.1 + 1 < d - 1 := by omega
      have h1 := congrFun h ⟨k.1 + 1, hk⟩
      have hne0 : ¬ (k.1 + 1 = 0) := by omega
      simp only [paraboloidBaseX, hne0, ↓reduceIte, Nat.add_sub_cancel, k.2, ↓reduceDIte] at h1
      exact h1
  have hinj_shift : Function.Injective (paraboloidShiftX (d := d) (b := b)) := by
    intro idx₁ idx₂ h
    ext
    · have h0 := congrFun h ⟨0, by omega⟩
      simp only [paraboloidShiftX, ↓reduceIte] at h0
      omega
    · rename_i k
      have hk : k.1 + 1 < d - 1 := by omega
      have h1 := congrFun h ⟨k.1 + 1, hk⟩
      have hne0 : ¬ (k.1 + 1 = 0) := by omega
      simp only [paraboloidShiftX, paraboloidBaseX, hne0, ↓reduceIte, Nat.add_sub_cancel, k.2,
        ↓reduceDIte] at h1
      exact h1
  -- Adjacency norm = 1 for every pair (x₀, x₁)
  have hadj : ∀ idx : ParaboloidPairIdx d b,
      ∑ j : Fin (d - 1), ((paraboloidShiftX idx j : ℝ) - (paraboloidBaseX idx j : ℝ)) ^ 2 = 1 := by
    intro idx
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [paraboloidShiftX, paraboloidBaseX, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    · intro j _ hj
      have hne0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      simp [paraboloidShiftX, hne0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Helper: integer half-space F_x realized via Lemma 1
  have hF_realize : ∀ (x : Fin (d - 1) → ℕ), (∀ j, x j ≤ K) →
      latticeHalfspaceSlab R L ε N (paraboloidFNormal x) (paraboloidFRhs x) ∈ admissibleSlabs d R L ∧
      ∀ θ : Fin d → ℝ, (∀ i, |θ i| ≤ R) →
        (|(latticeHalfspaceSlab R L ε N (paraboloidFNormal x) (paraboloidFRhs x)).2 -
          dot θ (latticeHalfspaceSlab R L ε N (paraboloidFNormal x) (paraboloidFRhs x)).1| ≤ ε ↔
          dot (paraboloidFNormal x) (fun i => ((N : ℝ) / R) * θ i) ≤ paraboloidFRhs x) := by
    intro x hx
    have ha_ne : paraboloidFNormal x ≠ 0 := by
      intro h
      have hlast := congrFun h ⟨d - 1, by omega⟩
      simp [paraboloidFNormal] at hlast
    have hl1_ge1 : 1 ≤ l1Norm (paraboloidFNormal x) := by
      have hle : |paraboloidFNormal x ⟨d - 1, by omega⟩| ≤ l1Norm (paraboloidFNormal x) :=
        Finset.single_le_sum (f := fun i => |paraboloidFNormal x i|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      simpa [paraboloidFNormal] using hle
    have hc_bound : |paraboloidFRhs x| ≤ l1Norm (paraboloidFNormal x) * (N : ℝ) := by
      have hsum_nn : 0 ≤ ∑ j : Fin (d - 1), (x j : ℝ) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsum_le : ∑ j : Fin (d - 1), (x j : ℝ) ^ 2 ≤ (N : ℝ) := by
        have h1 : ∑ j : Fin (d - 1), (x j : ℝ) ^ 2 ≤ ((d - 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 := by
          calc
            ∑ j : Fin (d - 1), (x j : ℝ) ^ 2 ≤ ∑ _j : Fin (d - 1), (K : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hxj : (x j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hx j
              nlinarith [Nat.cast_nonneg (α := ℝ) (x j)]
            _ = ((d - 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 := by simp
        have h2 : ((d - 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hKsq
        exact h1.trans h2
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      have habs : |paraboloidFRhs x| ≤ (N : ℝ) := by
        unfold paraboloidFRhs
        rw [abs_le]
        constructor <;> linarith
      nlinarith
    exact halfspace_realization_lattice hR hL hε hNpos hκ _ ha_ne _ hc_bound
  -- Helper: integer test half-space G_{x, x'} realized via Lemma 1
  have hG_realize : ∀ (idx : ParaboloidPairIdx d b),
      let x := paraboloidBaseX idx
      let x' := paraboloidShiftX idx
      latticeHalfspaceSlab R L ε N (paraboloidGNormal x x') (paraboloidGRhs x x') ∈
          admissibleSlabs d R L ∧
      ∀ θ : Fin d → ℝ, (∀ i, |θ i| ≤ R) →
        (|(latticeHalfspaceSlab R L ε N (paraboloidGNormal x x') (paraboloidGRhs x x')).2 -
          dot θ (latticeHalfspaceSlab R L ε N (paraboloidGNormal x x') (paraboloidGRhs x x')).1| ≤ ε ↔
          dot (paraboloidGNormal x x') (fun i => ((N : ℝ) / R) * θ i) ≤ paraboloidGRhs x x') := by
    intro idx
    let x := paraboloidBaseX idx
    let x' := paraboloidShiftX idx
    have ha_ne : paraboloidGNormal x x' ≠ 0 := by
      intro h
      have hlast := congrFun h ⟨d - 1, by omega⟩
      simp [paraboloidGNormal] at hlast
    have hc_bound : |paraboloidGRhs x x'| ≤ l1Norm (paraboloidGNormal x x') * (N : ℝ) := by
      rw [← paraboloid_G_eval_at_left hd x x']
      refine abs_dot_le_l1Norm_mul_bound _ _ fun i => ?_
      have hb' := hpoint_in_box x (hbase_le idx) i
      rw [abs_le]
      exact ⟨by exact_mod_cast hb'.1, by exact_mod_cast hb'.2⟩
    exact halfspace_realization_lattice hR hL hε hNpos hκ _ ha_ne _ hc_bound
  -- Helper: scaling `intVecToThetaBit` back by `N / R`
  have hscale_int : ∀ (z : Fin d → ℤ) (hz : ∀ i, -(N : ℤ) ≤ z i ∧ z i ≤ (N : ℤ)),
      (fun i => ((N : ℝ) / R) * (intVecToThetaBit R z hz).1 i) = fun i => (z i : ℝ) := by
    intro z hz
    ext i
    rw [intVecToThetaBit_val]
    dsimp only [N]
    have hNne : ((gridRadius b : ℕ) : ℝ) ≠ 0 := hNRpos.ne'
    field_simp [hR.ne', hNne]
  -- Membership of p_y in F_x when y ≠ x
  have hF_mem_of_ne : ∀ (x y : Fin (d - 1) → ℕ) (hx : ∀ j, x j ≤ K) (hy : ∀ j, y j ≤ K), y ≠ x →
      intVecToThetaBit R (paraboloidPoint y) (hpoint_in_box y hy) ∈
        (bitSlabSetting d b R L ε).SAT
          (latticeHalfspaceSlab R L ε N (paraboloidFNormal x) (paraboloidFRhs x)) := by
    intro x y hx hy hne
    rw [bitSlabSetting_mem_SAT, (hF_realize x hx).2 _ (thetaBit_in_box hR _), hscale_int]
    have hdiff := paraboloid_F_eval_at_point hd x y
    have hex : ∃ j : Fin (d - 1), y j ≠ x j := by
      by_contra h
      push_neg at h
      exact hne (funext h)
    rcases hex with ⟨j₀, hj₀⟩
    have hj_ge1 : (1 : ℝ) ≤ ((y j₀ : ℝ) - (x j₀ : ℝ)) ^ 2 := by
      have hneZ : (y j₀ : ℤ) ≠ (x j₀ : ℤ) := fun h => hj₀ (by exact_mod_cast h)
      have h1 : (1 : ℤ) ≤ ((y j₀ : ℤ) - (x j₀ : ℤ)) ^ 2 := by
        have hsub : (y j₀ : ℤ) - (x j₀ : ℤ) ≠ 0 := sub_ne_zero.mpr hneZ
        have hpos : (0 : ℤ) < ((y j₀ : ℤ) - (x j₀ : ℤ)) ^ 2 := sq_pos_of_ne_zero hsub
        omega
      exact_mod_cast h1
    have hsum_ge1 : (1 : ℝ) ≤ ∑ j : Fin (d - 1), ((y j : ℝ) - (x j : ℝ)) ^ 2 :=
      le_trans hj_ge1
        (Finset.single_le_sum (f := fun j => ((y j : ℝ) - (x j : ℝ)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀))
    linarith
  -- Enumerate pair indices via Fin M_par
  let eIdx : Fin (paraboloidM d b) ≃ ParaboloidPairIdx d b :=
    (Fintype.equivFinOfCardEq (card_paraboloidPairIdx d b)).symm
  let slabF : (Fin (d - 1) → ℕ) → SlabTask d :=
    fun x => latticeHalfspaceSlab R L ε N (paraboloidFNormal x) (paraboloidFRhs x)
  let slabG : ParaboloidPairIdx d b → SlabTask d :=
    fun idx => latticeHalfspaceSlab R L ε N
      (paraboloidGNormal (paraboloidBaseX idx) (paraboloidShiftX idx))
      (paraboloidGRhs (paraboloidBaseX idx) (paraboloidShiftX idx))
  let H : (ParaboloidPairIdx d b → Bool) → List (SlabTask d) :=
    fun σ => List.ofFn (fun m : Fin (paraboloidM d b) =>
      let idx := eIdx m
      slabF (if σ idx then paraboloidShiftX idx else paraboloidBaseX idx))
  have hadm : ∀ σ, ∀ t ∈ H σ, t ∈ admissibleSlabs d R L := by
    intro σ t ht
    rcases List.mem_ofFn.mp ht with ⟨m, rfl⟩
    by_cases hσ : σ (eIdx m)
    · simp only [hσ, ↓reduceIte]; exact (hF_realize _ (hshift_le _)).1
    · simp only [hσ, Bool.false_eq_true, ↓reduceIte]; exact (hF_realize _ (hbase_le _)).1
  have hbit_witness : ∀ (σ : ParaboloidPairIdx d b → Bool) (idx : ParaboloidPairIdx d b),
      (σ idx = false →
        intVecToThetaBit R (paraboloidPoint (paraboloidShiftX idx))
          (hpoint_in_box _ (hshift_le idx)) ∈
          (bitSlabSetting d b R L ε).SATHistory (H σ) ∩
            (bitSlabSetting d b R L ε).SATHistory [slabG idx]) ∧
      (σ idx = true →
        intVecToThetaBit R (paraboloidPoint (paraboloidBaseX idx))
          (hpoint_in_box _ (hbase_le idx)) ∈
          (bitSlabSetting d b R L ε).SATHistory (H σ) ∩
            (bitSlabSetting d b R L ε).SATHistory [slabG idx]) := by
    intro σ idx
    constructor
    · intro hσ
      refine ⟨?_, ⟨?_, trivial⟩⟩
      · rw [CLSetting.mem_SATHistory_iff]
        intro t ht
        rcases List.mem_ofFn.mp ht with ⟨m, rfl⟩
        by_cases hσm : σ (eIdx m)
        · simp only [hσm, ↓reduceIte]
          have hne_idx : eIdx m ≠ idx := fun heq => by rw [heq, hσ] at hσm; contradiction
          exact hF_mem_of_ne _ _ (hshift_le _) (hshift_le _)
            (fun h => hne_idx (hinj_shift h.symm))
        · simp only [hσm, Bool.false_eq_true, ↓reduceIte]
          exact hF_mem_of_ne _ _ (hbase_le _) (hshift_le _)
            (fun h => hdisj_base_shift (eIdx m) idx h.symm)
      · rw [bitSlabSetting_mem_SAT, (hG_realize idx).2 _ (thetaBit_in_box hR _), hscale_int]
        exact (paraboloid_G_eval_at_right hd _ _).le
    · intro hσ
      refine ⟨?_, ⟨?_, trivial⟩⟩
      · rw [CLSetting.mem_SATHistory_iff]
        intro t ht
        rcases List.mem_ofFn.mp ht with ⟨m, rfl⟩
        by_cases hσm : σ (eIdx m)
        · simp only [hσm, ↓reduceIte]
          exact hF_mem_of_ne _ _ (hshift_le _) (hbase_le _)
            (fun h => hdisj_base_shift idx (eIdx m) h)
        · simp only [hσm, Bool.false_eq_true, ↓reduceIte]
          have hne_idx : eIdx m ≠ idx := fun heq => by rw [heq, hσ] at hσm; simp at hσm
          exact hF_mem_of_ne _ _ (hbase_le _) (hbase_le _)
            (fun h => hne_idx (hinj_base h.symm))
      · rw [bitSlabSetting_mem_SAT, (hG_realize idx).2 _ (thetaBit_in_box hR _), hscale_int]
        exact (paraboloid_G_eval_at_left hd _ _).le
  -- Emptiness on all of ContinuousBox d R via exact +1/2 margin
  have hempty : ∀ (idx : ParaboloidPairIdx d b) (θ : ContinuousBox d R),
      ¬ (θ ∈ (continuousSlabSetting d R L ε).SAT (slabF (paraboloidBaseX idx)) ∧
         θ ∈ (continuousSlabSetting d R L ε).SAT (slabF (paraboloidShiftX idx)) ∧
         θ ∈ (continuousSlabSetting d R L ε).SAT (slabG idx)) := by
    intro idx θ ⟨h1, h2, h3⟩
    have h1' := (hF_realize _ (hbase_le idx)).2 θ.1 θ.2 |>.mp ((continuousSlabSetting_mem_SAT θ _).mp h1)
    have h2' := (hF_realize _ (hshift_le idx)).2 θ.1 θ.2 |>.mp ((continuousSlabSetting_mem_SAT θ _).mp h2)
    have h3' := (hG_realize idx).2 θ.1 θ.2 |>.mp ((continuousSlabSetting_mem_SAT θ _).mp h3)
    have hmarg := paraboloid_exact_half_margin hd _ _ (hadj idx) _ h1' h2'
    linarith
  have hmem_H : ∀ (σ : ParaboloidPairIdx d b → Bool) (idx : ParaboloidPairIdx d b),
      slabF (if σ idx then paraboloidShiftX idx else paraboloidBaseX idx) ∈ H σ := by
    intro σ idx
    refine List.mem_ofFn.mpr ⟨eIdx.symm idx, ?_⟩
    simp
  have hsep_bit : PairwiseSeparated (bitSlabSetting d b R L ε) H := by
    refine ⟨hadm, fun σ₁ σ₂ hne => ?_⟩
    have hex : ∃ idx, σ₁ idx ≠ σ₂ idx := by
      by_contra h; push_neg at h; exact hne (funext h)
    rcases hex with ⟨idx, hidx⟩
    refine ⟨[slabG idx], fun t ht => by simp at ht; rw [ht]; exact (hG_realize idx).1, ?_, ?_, ?_⟩
    · cases h1 : σ₁ idx
      · exact ⟨_, (hbit_witness σ₁ idx).1 h1⟩
      · exact ⟨_, (hbit_witness σ₁ idx).2 h1⟩
    · cases h2 : σ₂ idx
      · exact ⟨_, (hbit_witness σ₂ idx).1 h2⟩
      · exact ⟨_, (hbit_witness σ₂ idx).2 h2⟩
    · ext θ
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hθ1, hθ2⟩, hθg⟩
      have hs1 := (CLSetting.mem_SATHistory_iff _ _ _).mp hθ1 _ (hmem_H σ₁ idx)
      have hs2 := (CLSetting.mem_SATHistory_iff _ _ _).mp hθ2 _ (hmem_H σ₂ idx)
      have hsg := hθg.1
      have hbox : ∀ p, θ ∈ (bitSlabSetting d b R L ε).SAT p →
          thetaBitToBox hR θ ∈ (continuousSlabSetting d R L ε).SAT p := by
        intro p hp
        rw [continuousSlabSetting_mem_SAT]
        exact (bitSlabSetting_mem_SAT θ p).mp hp
      cases hσ1 : σ₁ idx <;> cases hσ2 : σ₂ idx
      · exact hidx (hσ1.trans hσ2.symm)
      · simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
        exact hempty idx (thetaBitToBox hR θ) ⟨hbox _ hs1, hbox _ hs2, hbox _ hsg⟩
      · simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
        exact hempty idx (thetaBitToBox hR θ) ⟨hbox _ hs2, hbox _ hs1, hbox _ hsg⟩
      · exact hidx (hσ1.trans hσ2.symm)
  have hsep_cont : PairwiseSeparated (continuousSlabSetting d R L ε) H := by
    have hlift : ∀ (θ : ThetaBit d b R) (L' : List (SlabTask d)),
        θ ∈ (bitSlabSetting d b R L ε).SATHistory L' →
        thetaBitToBox hR θ ∈ (continuousSlabSetting d R L ε).SATHistory L' := by
      intro θ L' hθ
      rw [CLSetting.mem_SATHistory_iff] at hθ ⊢
      intro p hp
      rw [continuousSlabSetting_mem_SAT]
      exact (bitSlabSetting_mem_SAT θ p).mp (hθ p hp)
    refine ⟨hadm, fun σ₁ σ₂ hne => ?_⟩
    have hex : ∃ idx, σ₁ idx ≠ σ₂ idx := by
      by_contra h; push_neg at h; exact hne (funext h)
    rcases hex with ⟨idx, hidx⟩
    refine ⟨[slabG idx], fun t ht => by simp at ht; rw [ht]; exact (hG_realize idx).1, ?_, ?_, ?_⟩
    · cases h1 : σ₁ idx
      · have hw := (hbit_witness σ₁ idx).1 h1
        exact ⟨thetaBitToBox hR _, hlift _ _ hw.1, hlift _ _ hw.2⟩
      · have hw := (hbit_witness σ₁ idx).2 h1
        exact ⟨thetaBitToBox hR _, hlift _ _ hw.1, hlift _ _ hw.2⟩
    · cases h2 : σ₂ idx
      · have hw := (hbit_witness σ₂ idx).1 h2
        exact ⟨thetaBitToBox hR _, hlift _ _ hw.1, hlift _ _ hw.2⟩
      · have hw := (hbit_witness σ₂ idx).2 h2
        exact ⟨thetaBitToBox hR _, hlift _ _ hw.1, hlift _ _ hw.2⟩
    · ext θ
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hθ1, hθ2⟩, hθg⟩
      have hs1 := (CLSetting.mem_SATHistory_iff _ _ _).mp hθ1 _ (hmem_H σ₁ idx)
      have hs2 := (CLSetting.mem_SATHistory_iff _ _ _).mp hθ2 _ (hmem_H σ₂ idx)
      have hsg := hθg.1
      cases hσ1 : σ₁ idx <;> cases hσ2 : σ₂ idx
      · exact hidx (hσ1.trans hσ2.symm)
      · simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
        exact hempty idx θ ⟨hs1, hs2, hsg⟩
      · simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
        exact hempty idx θ ⟨hs2, hs1, hsg⟩
      · exact hidx (hσ1.trans hσ2.symm)
  exact ⟨H, fun _ => List.length_ofFn, hsep_bit, hsep_cont⟩

/-- **Theorem 4 (Explicit Integer Paraboloid Memory Lower Bound for ALL d ≥ 2):**
For every `d ≥ 2`, `b` with `2^{b-1} ≥ d - 1`, and `κ = RL/ε ≥ 3/2`, every weakly optimal
continual learner on `(Θ_b, Q_{L, ε})` satisfies:
1. `2^{M_par} ≤ |Θ_b × I|`, and
2. `log₂ |Θ_b × I| ≥ M_par ≥ c_d · 2^{((d - 1)/2) b}` bits for the explicit constant `c_d > 0`. -/
theorem theorem4_paraboloid_memory_lower_bound {d b : ℕ} {R L ε : ℝ} {I : Type*} [Fintype I]
    (hd : 2 ≤ d) (hb : d - 1 ≤ gridRadius b)
    (hR : 0 < R) (hL : 0 < L) (hε : 0 < ε) (hκ : (3 : ℝ) / 2 ≤ R * L / ε)
    (A : CLAlgorithm (ThetaBit d b R) (SlabTask d) I)
    (hopt : WeaklyOptimal (bitSlabSetting d b R L ε) A) :
    2 ^ paraboloidM d b ≤ Fintype.card (ThetaBit d b R × I) ∧
    (paraboloidM d b : ℝ) ≤ Real.logb 2 (Fintype.card (ThetaBit d b R × I) : ℝ) ∧
    paraboloidConst d * (2 : ℝ) ^ ((((d - 1 : ℕ) : ℝ) / 2) * (b : ℝ)) ≤
      Real.logb 2 (Fintype.card (ThetaBit d b R × I) : ℝ) := by
  obtain ⟨H, _, hsep_bit, _⟩ := paraboloid_separated_histories hd hR hL hε hκ
  have hcard : 2 ^ paraboloidM d b ≤ Fintype.card (ThetaBit d b R × I) := by
    have hle := state_space_card_ge_of_pairwise_separated (bitSlabSetting d b R L ε) A hopt hsep_bit
    simpa [Fintype.card_fun, card_paraboloidPairIdx] using hle
  have hcardR : (2 : ℝ) ^ paraboloidM d b ≤ (Fintype.card (ThetaBit d b R × I) : ℝ) := by
    exact_mod_cast hcard
  have hlog : (paraboloidM d b : ℝ) ≤ Real.logb 2 (Fintype.card (ThetaBit d b R × I) : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcardR
    have h2 : Real.logb 2 ((2 : ℝ) ^ paraboloidM d b) = (paraboloidM d b : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    rwa [h2] at h1
  exact ⟨hcard, hlog, (paraboloidM_ge_exp hd hb).trans hlog⟩

/-- **Theorem 6(2) (Exact Transfer to Continuous `[-R, R]^d`):**
The identical `2^{M_par}` lower bound and `c_d · 2^{((d-1)/2) b}` bit lower bound hold verbatim
for every finite-state weakly optimal continual learner on continuous `Θ = [-R, R]^d`. -/
theorem theorem6_continuous_transfer_paraboloid {d b : ℕ} {R L ε : ℝ} {I : Type*}
    (hd : 2 ≤ d) (hb : d - 1 ≤ gridRadius b)
    (hR : 0 < R) (hL : 0 < L) (hε : 0 < ε) (hκ : (3 : ℝ) / 2 ≤ R * L / ε)
    (A : CLAlgorithm (ContinuousBox d R) (SlabTask d) I)
    (hopt : WeaklyOptimal (continuousSlabSetting d R L ε) A)
    (reach : Finset (ContinuousBox d R × I))
    (hreach : ∀ H, (continuousSlabSetting d R L ε).AdmissibleHistory H → A.run H ∈ reach) :
    2 ^ paraboloidM d b ≤ reach.card ∧
    paraboloidConst d * (2 : ℝ) ^ ((((d - 1 : ℕ) : ℝ) / 2) * (b : ℝ)) ≤
      Real.logb 2 (reach.card : ℝ) := by
  obtain ⟨H, _, _, hsep_cont⟩ := paraboloid_separated_histories hd hR hL hε hκ
  have hcard : 2 ^ paraboloidM d b ≤ reach.card := by
    have hle := reachable_finset_card_ge_of_pairwise_separated
      (continuousSlabSetting d R L ε) A hopt hsep_cont reach (fun σ => hreach (H σ) (hsep_cont.1 σ))
    simpa [Fintype.card_fun, card_paraboloidPairIdx] using hle
  have hcardR : (2 : ℝ) ^ paraboloidM d b ≤ (reach.card : ℝ) := by exact_mod_cast hcard
  have hlog : (paraboloidM d b : ℝ) ≤ Real.logb 2 (reach.card : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcardR
    have h2 : Real.logb 2 ((2 : ℝ) ^ paraboloidM d b) = (paraboloidM d b : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    rwa [h2] at h1
  exact ⟨hcard, (paraboloidM_ge_exp hd hb).trans hlog⟩

/-! ## Section 7: Theorem 6(1) (No Finite-State Algorithm on Continuous [-R, R]^d at T = 1) -/

/-- Open-upper-semicircle unit vector `u_k = (cos φ_k, sin φ_k, 0, …, 0)` with
`φ_k = (k + 1) π / (M + 1) ∈ (0, π)`. -/
noncomputable def semicircleUnit {d : ℕ} (M : ℕ) (k : Fin M) : Fin d → ℝ :=
  fun i =>
    if i.1 = 0 then
      Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))
    else if i.1 = 1 then
      Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))
    else 0

lemma dot_semicircleUnit {d : ℕ} (hd : 2 ≤ d) (M : ℕ) (i j : Fin M) :
    dot (semicircleUnit (d := d) M i) (semicircleUnit (d := d) M j) =
      Real.cos ((((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)) -
                (((i.1 + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))) := by
  let φ : Fin M → ℝ := fun k => ((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)
  have hsum : dot (semicircleUnit (d := d) M i) (semicircleUnit (d := d) M j) =
      Real.cos (φ i) * Real.cos (φ j) + Real.sin (φ i) * Real.sin (φ j) := by
    unfold dot
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    rw [Finset.sum_eq_add i0 i1 h01]
    · simp [semicircleUnit, i0, i1, φ]
    · intro k _ ⟨hk0, hk1⟩
      have hne0 : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
      have hne1 : k.1 ≠ 1 := fun h => hk1 (Fin.ext h)
      simp [semicircleUnit, hne0, hne1]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, Real.cos_sub]
  ring

lemma semicircle_pair_witness {d : ℕ} {R L ε : ℝ}
    (hd : 2 ≤ d) (hR : 0 < R) (hL : 0 < L) (hε : 0 < ε) (hκ : (3 : ℝ) / 2 ≤ R * L / ε)
    (M : ℕ) (i j : Fin M) (hij : i.1 < j.1) :
    let u := semicircleUnit (d := d) M
    let S := continuousSlabSetting d R L ε
    let hi := halfspaceSlab R L ε (u i) 0
    let hj := halfspaceSlab R L ε (u j) 0
    ∃ (p q : ContinuousBox d R) (g : SlabTask d),
      g ∈ admissibleSlabs d R L ∧
      p ∈ S.SATHistory [hi] ∧
      q ∈ S.SATHistory [hj] ∧
      p ∈ S.SAT g ∧
      q ∈ S.SAT g ∧
      (∀ θ : ContinuousBox d R, θ ∈ S.SATHistory [hi] → θ ∈ S.SATHistory [hj] → θ ∉ S.SAT g) ∧
      (∃ z : ContinuousBox d R,
        z.1 = (1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • q.1 ∧
        z ∉ S.SATHistory [hi] ∧
        z ∉ S.SATHistory [hj]) := by
  intro u S hi hj
  have hu_ne : ∀ k, u k ≠ 0 := by
    intro k h
    have hdot := dot_semicircleUnit hd M k k
    rw [sub_self, Real.cos_zero] at hdot
    have hzero : dot (u k) (u k) = 0 := by rw [h]; exact dot_zero_left _
    linarith
  have hSAT_u : ∀ (k : Fin M) (θ : ContinuousBox d R),
      θ ∈ S.SATHistory [halfspaceSlab R L ε (u k) 0] ↔ dot (u k) θ.1 ≤ 0 := by
    intro k θ
    have hu_slab := halfspace_realization_real hR hL hε hκ (u k) (hu_ne k) 0
      (by rw [abs_zero]; exact mul_nonneg (l1Norm_nonneg _) hR.le)
    simp only [S, CLSetting.SATHistory, Set.mem_inter_iff, Set.mem_univ, and_true,
      continuousSlabSetting_mem_SAT]
    exact hu_slab.2 θ.1 θ.2
  let α := dot (u i) (u j)
  have hdiff_range : 0 < (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)) -
                         (((i.1 + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)) ∧
      (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)) -
      (((i.1 + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)) < Real.pi := by
    have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
    have hijR : ((i.1 + 1 : ℕ) : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_lt_add_right hij 1
    have hsub_lt : ((j.1 + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ) < ((M + 1 : ℕ) : ℝ) := by
      have hlt : j.1 + 1 < M + 1 := Nat.add_lt_add_right j.2 1
      have hltR : ((j.1 + 1 : ℕ) : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
      have hi_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      linarith
    constructor
    · have hrew : (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)) -
          (((i.1 + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)) =
          (((j.1 + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) * Real.pi / ((M + 1 : ℕ) : ℝ) := by ring
      rw [hrew]
      exact div_pos (mul_pos (by linarith) Real.pi_pos) hM1
    · have hrew : (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)) -
          (((i.1 + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)) =
          ((((j.1 + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) / ((M + 1 : ℕ) : ℝ)) * Real.pi := by ring
      rw [hrew]
      have hlt1 : (((j.1 + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) / ((M + 1 : ℕ) : ℝ) < 1 :=
        (div_lt_one hM1).mpr hsub_lt
      nlinarith [Real.pi_pos]
  have hα_lt1 : α < 1 := by
    have hcos := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hdiff_range.1.le, hdiff_range.2.le⟩ hdiff_range.1
    rw [Real.cos_zero] at hcos
    change dot (u i) (u j) < 1
    rw [dot_semicircleUnit hd M i j]
    exact hcos
  have hα_gt_neg1 : -1 < α := by
    have hcos := Real.strictAntiOn_cos ⟨hdiff_range.1.le, hdiff_range.2.le⟩
      (Set.right_mem_Icc.mpr Real.pi_pos.le) hdiff_range.2
    rw [Real.cos_pi] at hcos
    change -1 < dot (u i) (u j)
    rw [dot_semicircleUnit hd M i j]
    exact hcos
  have hu_self : ∀ k, dot (u k) (u k) = 1 := fun k => by
    rw [dot_semicircleUnit hd M k k, sub_self, Real.cos_zero]
  let v : Fin d → ℝ := fun m => u i m + u j m
  let w : Fin d → ℝ := fun m => u j m - u i m
  have huiv : dot (u i) v = 1 + α := by
    simp only [v]; rw [dot_add_right, hu_self i]
  have hujv : dot (u j) v = 1 + α := by
    simp only [v]; rw [dot_add_right, dot_comm (u j) (u i), hu_self j]; ring
  have huiw : dot (u i) w = -(1 - α) := by
    simp only [w]; rw [dot_sub_right, hu_self i]; ring
  have hujw : dot (u j) w = 1 - α := by
    simp only [w]; rw [dot_sub_right, dot_comm (u j) (u i), hu_self j]
  have hvv : dot v v = 2 * (1 + α) := by
    simp only [v]; rw [dot_add_left]; linarith
  have hvw : dot v w = 0 := by
    simp only [v]; rw [dot_add_left]; linarith
  let t : ℝ := (1 + α) / (1 - α) + 1
  have ht_pos : 0 < t := by
    have : 0 < (1 + α) / (1 - α) := div_pos (by linarith) (by linarith)
    linarith
  let η : ℝ := R / (2 + 2 * t)
  have hη_pos : 0 < η := div_pos hR (by linarith)
  have hu_abs_le1 : ∀ (k : Fin M) (m : Fin d), |u k m| ≤ 1 := by
    intro k m
    unfold u semicircleUnit
    split_ifs
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
    · simp
  let p : ContinuousBox d R :=
    ⟨fun m => η * (v m + t * w m), fun m => by
      have hv2 : |v m| ≤ 2 := by
        calc
          |u i m + u j m| ≤ |u i m| + |u j m| := abs_add_le _ _
          _ ≤ 1 + 1 := add_le_add (hu_abs_le1 i m) (hu_abs_le1 j m)
          _ = 2 := by ring
      have hw2 : |w m| ≤ 2 := by
        calc
          |u j m - u i m| ≤ |u j m| + |u i m| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hu_abs_le1 j m) (hu_abs_le1 i m)
          _ = 2 := by ring
      rw [abs_mul, abs_of_pos hη_pos]
      calc
        η * |v m + t * w m| ≤ η * (|v m| + |t * w m|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hη_pos.le
        _ = η * (|v m| + t * |w m|) := by rw [abs_mul, abs_of_pos ht_pos]
        _ ≤ η * (2 + t * 2) := mul_le_mul_of_nonneg_left (by nlinarith) hη_pos.le
        _ = R := by simp only [η]; field_simp [(by linarith : (2 : ℝ) + 2 * t ≠ 0)]⟩
  let q : ContinuousBox d R :=
    ⟨fun m => η * (v m - t * w m), fun m => by
      have hv2 : |v m| ≤ 2 := by
        calc
          |u i m + u j m| ≤ |u i m| + |u j m| := abs_add_le _ _
          _ ≤ 1 + 1 := add_le_add (hu_abs_le1 i m) (hu_abs_le1 j m)
          _ = 2 := by ring
      have hw2 : |w m| ≤ 2 := by
        calc
          |u j m - u i m| ≤ |u j m| + |u i m| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hu_abs_le1 j m) (hu_abs_le1 i m)
          _ = 2 := by ring
      rw [abs_mul, abs_of_pos hη_pos]
      calc
        η * |v m - t * w m| ≤ η * (|v m| + |t * w m|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hη_pos.le
        _ = η * (|v m| + t * |w m|) := by rw [abs_mul, abs_of_pos ht_pos]
        _ ≤ η * (2 + t * 2) := mul_le_mul_of_nonneg_left (by nlinarith) hη_pos.le
        _ = R := by simp only [η]; field_simp [(by linarith : (2 : ℝ) + 2 * t ≠ 0)]⟩
  let z : ContinuousBox d R :=
    ⟨fun m => η * v m, fun m => by
      have hv2 : |v m| ≤ 2 := by
        calc
          |u i m + u j m| ≤ |u i m| + |u j m| := abs_add_le _ _
          _ ≤ 1 + 1 := add_le_add (hu_abs_le1 i m) (hu_abs_le1 j m)
          _ = 2 := by ring
      rw [abs_mul, abs_of_pos hη_pos]
      have hle : η * 2 ≤ R := by
        simp only [η]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 + 2 * t)]
        nlinarith
      nlinarith⟩
  let δ : ℝ := η * (1 + α)
  have hδ_pos : 0 < δ := mul_pos hη_pos (by linarith)
  have hnegv_ne : (fun m => -v m) ≠ 0 := by
    intro h
    have hv0 : v = 0 := funext fun m => by
      have := congrFun h m; simp only [Pi.zero_apply] at this ⊢; linarith
    have : dot v v = 0 := by rw [hv0]; exact dot_zero_left _
    linarith
  have hδ_bound : |-δ| ≤ l1Norm (fun m => -v m) * R := by
    rw [abs_neg, abs_of_pos hδ_pos, l1Norm_neg]
    have hdotz : dot v z.1 = 2 * δ := by
      simp only [z, δ]; rw [dot_smul_right, hvv]; ring
    have hbd := abs_dot_le_l1Norm_mul_bound v z.1 z.2
    rw [hdotz, abs_of_pos (by linarith)] at hbd
    linarith
  let g := halfspaceSlab R L ε (fun m => -v m) (-δ)
  obtain ⟨hg_adm, hg_iff⟩ := halfspace_realization_real hR hL hε hκ _ hnegv_ne (-δ) hδ_bound
  have ht_eq : t * (1 - α) = 1 + α + (1 - α) := by
    simp only [t]
    rw [add_mul, div_mul_cancel₀ _ (by linarith), one_mul]
  have hp_Hi : p ∈ S.SATHistory [hi] := by
    rw [hSAT_u i p]
    have : dot (u i) p.1 = η * (dot (u i) v + t * dot (u i) w) := by
      simp only [p]; rw [dot_smul_right, dot_add_right, dot_smul_right]
    rw [this, huiv, huiw]
    have : (1 + α) + t * -(1 - α) = -(1 - α) := by linarith
    rw [this]
    nlinarith
  have hq_Hj : q ∈ S.SATHistory [hj] := by
    rw [hSAT_u j q]
    have : dot (u j) q.1 = η * (dot (u j) v - t * dot (u j) w) := by
      simp only [q]; rw [dot_smul_right, dot_sub_right, dot_smul_right]
    rw [this, hujv, hujw]
    have : (1 + α) - t * (1 - α) = -(1 - α) := by linarith
    rw [this]
    nlinarith
  have hp_g : p ∈ S.SAT g := by
    rw [continuousSlabSetting_mem_SAT, hg_iff p.1 p.2, dot_neg_left]
    have : dot v p.1 = 2 * δ := by
      simp only [p, δ]; rw [dot_smul_right, dot_add_right, dot_smul_right, hvv, hvw]; ring
    linarith
  have hq_g : q ∈ S.SAT g := by
    rw [continuousSlabSetting_mem_SAT, hg_iff q.1 q.2, dot_neg_left]
    have : dot v q.1 = 2 * δ := by
      simp only [q, δ]; rw [dot_smul_right, dot_sub_right, dot_smul_right, hvv, hvw]; ring
    linarith
  refine ⟨p, q, g, hg_adm, hp_Hi, hq_Hj, hp_g, hq_g, ?_, z, ?_, ?_, ?_⟩
  · intro θ hθi hθj hθg
    have h1 := (hSAT_u i θ).mp hθi
    have h2 := (hSAT_u j θ).mp hθj
    have h3 := (hg_iff θ.1 θ.2).mp ((continuousSlabSetting_mem_SAT θ g).mp hθg)
    rw [dot_neg_left] at h3
    have hsum : dot v θ.1 = dot (u i) θ.1 + dot (u j) θ.1 := dot_add_left _ _ _
    linarith
  · ext m; simp only [z, p, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [hSAT_u i z]
    have : dot (u i) z.1 = δ := by simp only [z, δ]; rw [dot_smul_right, huiv]
    linarith
  · rw [hSAT_u j z]
    have : dot (u j) z.1 = δ := by simp only [z, δ]; rw [dot_smul_right, hujv]
    linarith

/-- Open-upper-semicircle non-convexity and `T = 1` pairwise separation of `M` linear slabs
on continuous `[-R, R]^d` (`d ≥ 2`). -/
theorem semicircle_T1_separated_family {d : ℕ} {R L ε : ℝ}
    (hd : 2 ≤ d) (hR : 0 < R) (hL : 0 < L) (hε : 0 < ε) (hκ : (3 : ℝ) / 2 ≤ R * L / ε)
    (M : ℕ) :
    ∃ (H : Fin M → List (SlabTask d)),
      (∀ k, (H k).length = 1) ∧
      (∀ i j, i ≠ j →
        ¬ Convex ℝ ((continuousSlabSetting d R L ε).SATHistory (H i) ∪
                    (continuousSlabSetting d R L ε).SATHistory (H j) |>.image Subtype.val)) ∧
      PairwiseSeparated (continuousSlabSetting d R L ε) H := by
  let u : Fin M → Fin d → ℝ := semicircleUnit M
  have hu_ne : ∀ k, u k ≠ 0 := by
    intro k h
    have hdot := dot_semicircleUnit hd M k k
    rw [sub_self, Real.cos_zero] at hdot
    have hzero : dot (u k) (u k) = 0 := by rw [h]; exact dot_zero_left _
    linarith
  have hu_adm : ∀ k, halfspaceSlab R L ε (u k) 0 ∈ admissibleSlabs d R L := fun k =>
    (halfspace_realization_real hR hL hε hκ (u k) (hu_ne k) 0
      (by rw [abs_zero]; exact mul_nonneg (l1Norm_nonneg _) hR.le)).1
  let H : Fin M → List (SlabTask d) := fun k => [halfspaceSlab R L ε (u k) 0]
  refine ⟨H, fun _ => rfl, ?_, ?_⟩
  · intro i j hne hconv
    have hord : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hord with hlt | hlt
    · obtain ⟨p, q, _, _, hp, hq, _, _, _, z, hz_mid, hzi, hzj⟩ :=
        semicircle_pair_witness hd hR hL hε hκ M i j hlt
      have hp_mem : p.1 ∈ Subtype.val '' ((continuousSlabSetting d R L ε).SATHistory (H i) ∪
          (continuousSlabSetting d R L ε).SATHistory (H j)) := ⟨p, Or.inl hp, rfl⟩
      have hq_mem : q.1 ∈ Subtype.val '' ((continuousSlabSetting d R L ε).SATHistory (H i) ∪
          (continuousSlabSetting d R L ε).SATHistory (H j)) := ⟨q, Or.inr hq, rfl⟩
      have hz_mem := hconv hp_mem hq_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      rw [← hz_mid] at hz_mem
      rcases hz_mem with ⟨z', hz'mem, hz'eq⟩
      have hz_eq : z' = z := Subtype.ext hz'eq
      subst hz_eq
      exact hz'mem.elim hzi hzj
    · obtain ⟨p, q, _, _, hp, hq, _, _, _, z, hz_mid, hzj, hzi⟩ :=
        semicircle_pair_witness hd hR hL hε hκ M j i hlt
      have hp_mem : p.1 ∈ Subtype.val '' ((continuousSlabSetting d R L ε).SATHistory (H i) ∪
          (continuousSlabSetting d R L ε).SATHistory (H j)) := ⟨p, Or.inr hp, rfl⟩
      have hq_mem : q.1 ∈ Subtype.val '' ((continuousSlabSetting d R L ε).SATHistory (H i) ∪
          (continuousSlabSetting d R L ε).SATHistory (H j)) := ⟨q, Or.inl hq, rfl⟩
      have hz_mem := hconv hp_mem hq_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      rw [← hz_mid] at hz_mem
      rcases hz_mem with ⟨z', hz'mem, hz'eq⟩
      have hz_eq : z' = z := Subtype.ext hz'eq
      subst hz_eq
      exact hz'mem.elim hzi hzj
  · refine ⟨fun k t ht => by simp [H] at ht; rw [ht]; exact hu_adm k, fun i j hne => ?_⟩
    have hord : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hord with hlt | hlt
    · obtain ⟨p, q, g, hg_adm, hp, hq, hpg, hqg, hempty, _⟩ :=
        semicircle_pair_witness hd hR hL hε hκ M i j hlt
      refine ⟨[g], fun t ht => by simp at ht; rw [ht]; exact hg_adm,
        ⟨p, hp, hpg, trivial⟩, ⟨q, hq, hqg, trivial⟩, ?_⟩
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, h3⟩
      exact hempty θ h1 h2 h3.1
    · obtain ⟨p, q, g, hg_adm, hp, hq, hpg, hqg, hempty, _⟩ :=
        semicircle_pair_witness hd hR hL hε hκ M j i hlt
      refine ⟨[g], fun t ht => by simp at ht; rw [ht]; exact hg_adm,
        ⟨q, hq, hqg, trivial⟩, ⟨p, hp, hpg, trivial⟩, ?_⟩
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, h3⟩
      exact hempty θ h2 h1 h3.1

/-- **Theorem 6(1) (No Finite-State Weakly Optimal Algorithm on Continuous `[-R, R]^d`, even at `T = 1`):**
For every `d ≥ 2` and `κ = RL/ε ≥ 3/2`, no weakly optimal CL algorithm on `([-R, R]^d, Q_{L, ε})`
can map all admissible length-`1` histories into any finite set of states `S_fin ⊆ Θ × I`. -/
theorem theorem6_no_finite_state_continuous_T1 {d : ℕ} {R L ε : ℝ} {I : Type*}
    (hd : 2 ≤ d) (hR : 0 < R) (hL : 0 < L) (hε : 0 < ε) (hκ : (3 : ℝ) / 2 ≤ R * L / ε)
    (A : CLAlgorithm (ContinuousBox d R) (SlabTask d) I)
    (hopt : WeaklyOptimal (continuousSlabSetting d R L ε) A) :
    ¬ (Set.Finite {s : ContinuousBox d R × I |
        ∃ H : List (SlabTask d),
          H.length = 1 ∧ (continuousSlabSetting d R L ε).AdmissibleHistory H ∧ A.run H = s}) := by
  intro hfin
  let reach : Finset (ContinuousBox d R × I) := hfin.toFinset
  obtain ⟨H, hlen, _, hsep⟩ := semicircle_T1_separated_family hd hR hL hε hκ (reach.card + 1)
  have hle := reachable_finset_card_ge_of_pairwise_separated
    (continuousSlabSetting d R L ε) A hopt hsep reach
    (fun k => hfin.mem_toFinset.mpr ⟨H k, hlen k, hsep.1 k, rfl⟩)
  simp only [Fintype.card_fin] at hle
  omega

end H19_05

-- Public axiom reports for verification (alphabetical order matching targets.json).
#print axioms H19_05.exposed_edges_memory_lower_bound
#print axioms H19_05.halfspace_realization_lattice
#print axioms H19_05.halfspace_realization_real
#print axioms H19_05.homogeneous_slabs_zero_bit_optimal
#print axioms H19_05.kappa_le_one_zero_bit_optimal
#print axioms H19_05.non_nested_not_separated_counterexample
#print axioms H19_05.paraboloidM_ge_exp
#print axioms H19_05.paraboloid_exact_half_margin
#print axioms H19_05.paraboloid_separated_histories
#print axioms H19_05.semicircle_T1_separated_family
#print axioms H19_05.state_separation_theorem
#print axioms H19_05.state_space_card_ge_of_pairwise_separated
#print axioms H19_05.theorem4_paraboloid_memory_lower_bound
#print axioms H19_05.theorem6_continuous_transfer_paraboloid
#print axioms H19_05.theorem6_no_finite_state_continuous_T1
#print axioms H19_05.universal_exposed_edge_separation

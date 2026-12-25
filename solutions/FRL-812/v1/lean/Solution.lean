import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact Necessary and Sufficient Geometric Conditions for Benign vs. Harmful Sample Replay
# in Continual Linear Regression (`H19-04`, Mahdaviyeh et al., CoLLAs 2025)

Standalone Lean 4.24.0 + Mathlib formalization of the flagship theorems:
- **Proposition 1.2**: Exact `T = 2` master replay identity and rank-1 variance-forgetting
  decomposition `ΔF̄(u) = Var_u(Λ) - E_u[Λ(1 - Λ)]`.
- **Theorem 1**: Exact `T = 2` necessary and sufficient condition for universal benign replay
  (all-rank benignness ↔ rank-1 benignness ↔ principal-angle spread `θ_max - θ_min ≤ π/4`
  ↔ exact pairwise eigenvalue criterion), plus explicit rank-1 harmful witness whenever
  `θ_max - θ_min > π/4`.
- **Theorem 2**: Global optimality and pointwise `w⋆`-benignness of the top-`m` spectral coreset
  maximizing `f(λ_i) = λ_i(1 - λ_i)` over all rank-`m` orthogonal projections.
- **Theorem 5**: Multi-task (`T ≥ 3`) master replay identity, exact rank-1 spectral decomposition
  via an eigenbasis of `PiU C_t PiU`, and universal rank-1 reduction.
- **Theorem 8(2)**: Causal online spectral coreset Loewner dominance `(I - Piu) D_t (I - Piu) ⪯ D_t`
  for unit eigenvectors of `D_t` (and commuting orthogonal projections), plus Loewner trace and
  congruence monotonicity.
-/

open scoped Matrix BigOperators

namespace H19_04

/-! ## Core Definitions -/

/-- An orthogonal projection matrix on `ℝⁿ`: symmetric and idempotent. -/
def IsOrthProj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P

/-- A real symmetric positive semidefinite matrix. -/
def IsPSD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Aᵀ = A ∧ ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (A *ᵥ x)

/-- The Loewner partial order `A ⪯ B` (`B - A` is symmetric PSD). -/
def LoewnerLE {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPSD (B - A)

/-- Unit Euclidean norm predicate on `ℝⁿ`. -/
def IsUnitVec {n : ℕ} (u : Fin n → ℝ) : Prop :=
  dotProduct u u = 1

/-- Rank-1 outer product `u uᵀ`. -/
def rankOneProj {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec u u

/-- Per-mode forgetting function `f(x) = x (1 - x)`. -/
def fQuad (x : ℝ) : ℝ := x * (1 - x)

/-- Exact `T = 2` isotropic forgetting change functional on active operator `A₀`. -/
def deltaF2 {n : ℕ} (A₀ PiU : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  2 * (PiU * (A₀ * A₀)).trace - (PiU * A₀).trace - ((PiU * A₀ * PiU) * (PiU * A₀ * PiU)).trace

/-- Rank-1 `T = 2` isotropic forgetting change functional along vector `u`. -/
def deltaF2Rank1 {n : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ :=
  2 * dotProduct u ((A₀ * A₀) *ᵥ u) - dotProduct u (A₀ *ᵥ u) - (dotProduct u (A₀ *ᵥ u)) ^ 2

/-- Multi-task (`T ≥ 2`) isotropic forgetting change functional `Δ_t F̄_T(U)`. -/
def deltaFT {n : ℕ} (C D PiU : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (PiU * C * PiU * D).trace - (PiU * (C * D + D * C)).trace

/-- Rank-1 multi-task isotropic forgetting change functional `Δ_t F̄_T(u)`. -/
def deltaFTRank1 {n : ℕ} (C D : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ :=
  dotProduct u (C *ᵥ u) * dotProduct u (D *ᵥ u) - dotProduct u ((C * D + D * C) *ᵥ u)

/-! ## Elementary Matrix, Outer-Product, and Trace Helpers -/

section MatrixHelpers

private lemma dotProduct_comm_real {n : ℕ} (x y : Fin n → ℝ) :
    dotProduct x y = dotProduct y x := by
  simp [dotProduct, mul_comm]

private lemma dotProduct_self_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ dotProduct x x := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma dotProduct_self_eq_zero {n : ℕ} {x : Fin n → ℝ} (h : dotProduct x x = 0) :
    x = 0 := by
  funext i
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ x j * x j :=
    fun j _ => mul_self_nonneg (x j)
  have hi : x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

private lemma dotProduct_single_self {n : ℕ} (a : Fin n) :
    dotProduct (Pi.single a (1 : ℝ)) (Pi.single a (1 : ℝ)) = 1 := by
  unfold dotProduct
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma dotProduct_mulVec_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = A) (x y : Fin n → ℝ) :
    dotProduct x (A *ᵥ y) = dotProduct (A *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec]
  have h1 : x ᵥ* A = A *ᵥ x := by
    rw [← Matrix.vecMul_transpose, hA]
  rw [h1]

private lemma rankOneProj_transpose {n : ℕ} (u : Fin n → ℝ) :
    (rankOneProj u)ᵀ = rankOneProj u := by
  ext i j
  simp [rankOneProj, Matrix.vecMulVec_apply, mul_comm]

private lemma rankOneProj_mulVec {n : ℕ} (u x : Fin n → ℝ) :
    rankOneProj u *ᵥ x = dotProduct u x • u := by
  ext i
  simp only [rankOneProj, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma rankOneProj_mul_rankOneProj {n : ℕ} (u v : Fin n → ℝ) :
    rankOneProj u * rankOneProj v = dotProduct u v • Matrix.vecMulVec u v := by
  ext i j
  simp only [rankOneProj, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma rankOneProj_isOrthProj {n : ℕ} {u : Fin n → ℝ} (hu : IsUnitVec u) :
    IsOrthProj (rankOneProj u) := by
  refine ⟨rankOneProj_transpose u, ?_⟩
  rw [rankOneProj_mul_rankOneProj, hu, one_smul]
  rfl

private lemma trace_rankOneProj_mul {n : ℕ} (u : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (rankOneProj u * M).trace = dotProduct u (M *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneProj,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma trace_rankOneProj {n : ℕ} {u : Fin n → ℝ} (hu : IsUnitVec u) :
    (rankOneProj u).trace = 1 := by
  rw [← Matrix.mul_one (rankOneProj u), trace_rankOneProj_mul, Matrix.one_mulVec]
  exact hu

private lemma rankOneProj_mul_matrix_mul_rankOneProj {n : ℕ}
    (u : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    rankOneProj u * M * rankOneProj u = dotProduct u (M *ᵥ u) • rankOneProj u := by
  ext i j
  simp only [Matrix.mul_apply, rankOneProj, Matrix.vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec]
  have lhs_eq :
      ∑ k : Fin n, (∑ l : Fin n, u i * u l * M l k) * (u k * u j) =
      (u i * u j) * ∑ l : Fin n, u l * ∑ k : Fin n, M l k * u k := by
    calc
      ∑ k : Fin n, (∑ l : Fin n, u i * u l * M l k) * (u k * u j)
          = ∑ k : Fin n, ∑ l : Fin n, (u i * u j) * (u l * (M l k * u k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
      _ = ∑ l : Fin n, ∑ k : Fin n, (u i * u j) * (u l * (M l k * u k)) := Finset.sum_comm
      _ = (u i * u j) * ∑ l : Fin n, u l * ∑ k : Fin n, M l k * u k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [lhs_eq]
  ring

private lemma trace_rankOneProj_mul_self_sq {n : ℕ}
    {u : Fin n → ℝ} (hu : IsUnitVec u) (M : Matrix (Fin n) (Fin n) ℝ) :
    ((rankOneProj u * M * rankOneProj u) * (rankOneProj u * M * rankOneProj u)).trace =
      (dotProduct u (M *ᵥ u)) ^ 2 := by
  rw [rankOneProj_mul_matrix_mul_rankOneProj, Matrix.smul_mul, Matrix.mul_smul,
    (rankOneProj_isOrthProj hu).2, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    trace_rankOneProj hu]
  ring

private lemma trace_mul_transpose_self_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ (Bᵀ * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (B j i)

private lemma orthProj_diag_bounds {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthProj Q) (i : Fin n) :
    0 ≤ Q i i ∧ Q i i ≤ 1 := by
  have h1 : Q i i = ∑ j : Fin n, (Q i j) ^ 2 := by
    have hsq := congr_fun (congr_fun hQ.2 i) i
    simp only [Matrix.mul_apply] at hsq
    rw [← hsq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsym : Q j i = Q i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQ.1 i) j
    rw [hsym, sq]
  have h0 : 0 ≤ Q i i := by
    rw [h1]
    exact Finset.sum_nonneg fun j _ => sq_nonneg (Q i j)
  have hcomp : IsOrthProj (1 - Q) := by
    refine ⟨by rw [Matrix.transpose_sub, Matrix.transpose_one, hQ.1], ?_⟩
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hQ.2]
    abel
  have h2 : (1 - Q) i i = ∑ j : Fin n, ((1 - Q) i j) ^ 2 := by
    have hsq := congr_fun (congr_fun hcomp.2 i) i
    simp only [Matrix.mul_apply] at hsq
    rw [← hsq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsym : (1 - Q) j i = (1 - Q) i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hcomp.1 i) j
    rw [hsym, sq]
  have hle : 0 ≤ 1 - Q i i := by
    have : (1 - Q) i i = 1 - Q i i := by simp
    rw [← this, h2]
    exact Finset.sum_nonneg fun j _ => sq_nonneg ((1 - Q) i j)
  exact ⟨h0, by linarith⟩

private lemma orth_conj_isOrthProj {n : ℕ} {Q PiU : Matrix (Fin n) (Fin n) ℝ}
    (hQQT : Q * Qᵀ = 1) (hPi : IsOrthProj PiU) :
    IsOrthProj (Qᵀ * PiU * Q) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPi.1, Matrix.mul_assoc]
  · calc
      (Qᵀ * PiU * Q) * (Qᵀ * PiU * Q)
          = Qᵀ * PiU * (Q * Qᵀ) * PiU * Q := by simp [Matrix.mul_assoc]
      _ = Qᵀ * (PiU * PiU) * Q := by rw [hQQT]; simp [Matrix.mul_assoc]
      _ = Qᵀ * PiU * Q := by rw [hPi.2]

private lemma orth_conj_trace {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℝ}
    (hQQT : Q * Qᵀ = 1) :
    (Qᵀ * M * Q).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, hQQT, Matrix.one_mul]

private lemma trace_orth_conj_mul {n : ℕ} (Q M PiU : Matrix (Fin n) (Fin n) ℝ) :
    (PiU * (Q * M * Qᵀ)).trace = ((Qᵀ * PiU * Q) * M).trace := by
  calc
    (PiU * (Q * M * Qᵀ)).trace = ((Q * M * Qᵀ) * PiU).trace := Matrix.trace_mul_comm _ _
    _ = ((Q * M) * (Qᵀ * PiU)).trace := by simp [Matrix.mul_assoc]
    _ = ((Qᵀ * PiU) * (Q * M)).trace := Matrix.trace_mul_comm _ _
    _ = ((Qᵀ * PiU * Q) * M).trace := by simp [Matrix.mul_assoc]

private lemma orth_conj_deltaF2 {n : ℕ} {Q D PiU : Matrix (Fin n) (Fin n) ℝ}
    (hQTQ : Qᵀ * Q = 1) (hQQT : Q * Qᵀ = 1) :
    deltaF2 (Q * D * Qᵀ) PiU = deltaF2 D (Qᵀ * PiU * Q) := by
  unfold deltaF2
  have h1 : (Q * D * Qᵀ) * (Q * D * Qᵀ) = Q * (D * D) * Qᵀ := by
    calc
      (Q * D * Qᵀ) * (Q * D * Qᵀ) = Q * D * (Qᵀ * Q) * D * Qᵀ := by simp [Matrix.mul_assoc]
      _ = Q * (D * D) * Qᵀ := by rw [hQTQ]; simp [Matrix.mul_assoc]
  have ht1 : (PiU * ((Q * D * Qᵀ) * (Q * D * Qᵀ))).trace =
      ((Qᵀ * PiU * Q) * (D * D)).trace := by
    rw [h1, trace_orth_conj_mul]
  have ht2 : (PiU * (Q * D * Qᵀ)).trace = ((Qᵀ * PiU * Q) * D).trace :=
    trace_orth_conj_mul Q D PiU
  have hM : PiU * (Q * D * Qᵀ) * PiU = Q * ((Qᵀ * PiU * Q) * D * (Qᵀ * PiU * Q)) * Qᵀ := by
    calc
      PiU * (Q * D * Qᵀ) * PiU
          = (Q * Qᵀ) * PiU * (Q * D * Qᵀ) * PiU * (Q * Qᵀ) := by
            rw [hQQT, Matrix.one_mul, Matrix.mul_one]
      _ = Q * ((Qᵀ * PiU * Q) * D * (Qᵀ * PiU * Q)) * Qᵀ := by simp [Matrix.mul_assoc]
  have ht3 : ((PiU * (Q * D * Qᵀ) * PiU) * (PiU * (Q * D * Qᵀ) * PiU)).trace =
      (((Qᵀ * PiU * Q) * D * (Qᵀ * PiU * Q)) * ((Qᵀ * PiU * Q) * D * (Qᵀ * PiU * Q))).trace := by
    set X := (Qᵀ * PiU * Q) * D * (Qᵀ * PiU * Q)
    rw [hM]
    calc
      (Q * X * Qᵀ * (Q * X * Qᵀ)).trace = (Q * (X * (Qᵀ * Q) * X) * Qᵀ).trace := by
        simp [Matrix.mul_assoc]
      _ = (Q * (X * X) * Qᵀ).trace := by rw [hQTQ]; simp [Matrix.mul_assoc]
      _ = (Qᵀ * Q * (X * X)).trace := by
        rw [Matrix.trace_mul_cycle]
      _ = (X * X).trace := by rw [hQTQ, Matrix.one_mul]
  rw [ht1, ht2, ht3]

private lemma dotProduct_conj_mulVec {n : ℕ} (Q D : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    dotProduct u ((Q * D * Qᵀ) *ᵥ u) = dotProduct (Qᵀ *ᵥ u) (D *ᵥ (Qᵀ *ᵥ u)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hq : u ᵥ* Q = Qᵀ *ᵥ u := by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rw [hq]

private lemma orth_conj_deltaF2Rank1 {n : ℕ} {Q D : Matrix (Fin n) (Fin n) ℝ}
    (hQTQ : Qᵀ * Q = 1) (u : Fin n → ℝ) :
    deltaF2Rank1 (Q * D * Qᵀ) u = deltaF2Rank1 D (Qᵀ *ᵥ u) := by
  unfold deltaF2Rank1
  have hsq : (Q * D * Qᵀ) * (Q * D * Qᵀ) = Q * (D * D) * Qᵀ := by
    calc
      (Q * D * Qᵀ) * (Q * D * Qᵀ) = Q * D * (Qᵀ * Q) * D * Qᵀ := by simp [Matrix.mul_assoc]
      _ = Q * (D * D) * Qᵀ := by rw [hQTQ]; simp [Matrix.mul_assoc]
  rw [hsq, dotProduct_conj_mulVec, dotProduct_conj_mulVec]

private lemma orth_mulVec_isUnitVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQQT : Q * Qᵀ = 1) {u : Fin n → ℝ} (hu : IsUnitVec u) :
    IsUnitVec (Qᵀ *ᵥ u) := by
  unfold IsUnitVec
  have h1 : dotProduct (Qᵀ *ᵥ u) (Qᵀ *ᵥ u) = dotProduct u ((Q * Qᵀ) *ᵥ u) := by
    symm
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hq : u ᵥ* Q = Qᵀ *ᵥ u := by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    rw [hq]
  rw [h1, hQQT, Matrix.one_mulVec]
  exact hu

private lemma orth_mulVec_isUnitVec' {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQTQ : Qᵀ * Q = 1) {u : Fin n → ℝ} (hu : IsUnitVec u) :
    IsUnitVec (Q *ᵥ u) := by
  have h := orth_mulVec_isUnitVec (Q := Qᵀ) (by simpa using hQTQ) hu
  simpa using h

end MatrixHelpers

/-! ## Self-Contained Real Symmetric Spectral Theorem (Rayleigh Quotient + Householder) -/

section SpectralTheorem

private lemma quad_le_zero_implies_linear_zero {c d : ℝ}
    (h : ∀ t : ℝ, 2 * t * c + t ^ 2 * d ≤ 0) : c = 0 := by
  by_contra hc
  set t : ℝ := c / (|d| + 1)
  have hden : (0 : ℝ) < |d| + 1 := by positivity
  have hbound := h t
  have h1 : -(t ^ 2 * |d|) ≤ t ^ 2 * d := by
    have : -|d| ≤ d := neg_abs_le d
    nlinarith [sq_nonneg t]
  have h2 : 0 < 2 * t * c - t ^ 2 * |d| := by
    have hpos_c2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hnum : 0 < c ^ 2 * (|d| + 2) := by positivity
    have hden2 : 0 < (|d| + 1) ^ 2 := by positivity
    have hcalc : 2 * t * c - t ^ 2 * |d| = c ^ 2 * (|d| + 2) / (|d| + 1) ^ 2 := by
      dsimp [t]
      field_simp [ne_of_gt hden]
      ring
    rw [hcalc]
    exact div_pos hnum hden2
  linarith

private lemma exists_unit_eigenvector {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hM : Mᵀ = M) :
    ∃ (v : Fin (n + 1) → ℝ) (lam : ℝ), IsUnitVec v ∧ M *ᵥ v = lam • v := by
  let S : Set (Fin (n + 1) → ℝ) := {x | dotProduct x x = 1}
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun x : Fin (n + 1) → ℝ => dotProduct x x) := by
      unfold dotProduct
      exact continuous_finset_sum _ fun i _ =>
        (continuous_apply i).mul (continuous_apply i)
    exact isClosed_singleton.preimage hcont
  have hS_sub : S ⊆ Metric.closedBall (0 : Fin (n + 1) → ℝ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hle : (x i) ^ 2 ≤ ∑ j : Fin (n + 1), (x j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hsum : ∑ j : Fin (n + 1), (x j) ^ 2 = 1 := by
      simpa [dotProduct, sq] using hx
    have hsq : (x i) ^ 2 ≤ 1 := by linarith
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (x i), abs_nonneg (x i)]
  have hS_compact : IsCompact S := (isCompact_closedBall 0 1).of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := ⟨Pi.single 0 (1 : ℝ), dotProduct_single_self 0⟩
  have hq_cont : Continuous (fun x : Fin (n + 1) → ℝ => dotProduct x (M *ᵥ x)) := by
    unfold dotProduct Matrix.mulVec
    exact continuous_finset_sum _ fun i _ =>
      (continuous_apply i).mul
        (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j))
  obtain ⟨v, hvS, hvMax⟩ := hS_compact.exists_isMaxOn hS_nonempty hq_cont.continuousOn
  have hv_unit : dotProduct v v = 1 := hvS
  set lam : ℝ := dotProduct v (M *ᵥ v)
  have horth : ∀ w : Fin (n + 1) → ℝ, dotProduct w v = 0 → dotProduct w (M *ᵥ v) = 0 := by
    intro w hwv
    have hquad : ∀ t : ℝ,
        2 * t * dotProduct w (M *ᵥ v) + t ^ 2 * (dotProduct w (M *ᵥ w) - lam * dotProduct w w) ≤ 0 := by
      intro t
      set y : Fin (n + 1) → ℝ := v + t • w
      have hyy : dotProduct y y = 1 + t ^ 2 * dotProduct w w := by
        simp only [y, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hv_unit, hwv, dotProduct_comm_real v w]
        ring
      have hyy_pos : 0 < dotProduct y y := by
        rw [hyy]
        have := dotProduct_self_nonneg w
        nlinarith [sq_nonneg t]
      set s : ℝ := Real.sqrt (dotProduct y y)
      have hs_sq : s ^ 2 = dotProduct y y := Real.sq_sqrt (le_of_lt hyy_pos)
      set u : Fin (n + 1) → ℝ := s⁻¹ • y
      have huS : u ∈ S := by
        change dotProduct (s⁻¹ • y) (s⁻¹ • y) = 1
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have : s⁻¹ * (s⁻¹ * dotProduct y y) = dotProduct y y / s ^ 2 := by ring
        rw [this, hs_sq, div_self (ne_of_gt hyy_pos)]
      have hmax : dotProduct u (M *ᵥ u) ≤ lam := hvMax huS
      have hqu : dotProduct u (M *ᵥ u) = dotProduct y (M *ᵥ y) / dotProduct y y := by
        simp only [u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [← hs_sq]
        ring
      rw [hqu, div_le_iff₀ hyy_pos] at hmax
      have hqexp : dotProduct y (M *ᵥ y) =
          lam + 2 * t * dotProduct w (M *ᵥ v) + t ^ 2 * dotProduct w (M *ᵥ w) := by
        simp only [y, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hsym : dotProduct v (M *ᵥ w) = dotProduct w (M *ᵥ v) := by
          rw [dotProduct_mulVec_symm hM, dotProduct_comm_real]
        rw [hsym]
        dsimp [lam]
        ring
      rw [hqexp, hyy] at hmax
      linarith
    exact quad_le_zero_implies_linear_zero hquad
  refine ⟨v, lam, hv_unit, ?_⟩
  set r : Fin (n + 1) → ℝ := M *ᵥ v - lam • v
  have hrv : dotProduct r v = 0 := by
    simp only [r, sub_dotProduct, smul_dotProduct, smul_eq_mul, hv_unit,
      dotProduct_comm_real (M *ᵥ v) v]
    dsimp [lam]
    ring
  have hrMv : dotProduct r (M *ᵥ v) = 0 := horth r hrv
  have hrr : dotProduct r r = 0 := by
    simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hrMv, hrv]
    ring
  have hr0 : r = 0 := dotProduct_self_eq_zero hrr
  exact sub_eq_zero.mp hr0

private lemma exists_householder {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : IsUnitVec v) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Hᵀ = H ∧ H * H = 1 ∧ H *ᵥ Pi.single 0 (1 : ℝ) = v := by
  set e0 : Fin (n + 1) → ℝ := Pi.single 0 (1 : ℝ)
  have he0 : dotProduct e0 e0 = 1 := dotProduct_single_self 0
  have hvv : dotProduct v v = 1 := hv
  by_cases hve : v = e0
  · refine ⟨1, Matrix.transpose_one, Matrix.mul_one 1, ?_⟩
    rw [Matrix.one_mulVec, hve]
  · set w : Fin (n + 1) → ℝ := v - e0
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hve
    have hww_ne : dotProduct w w ≠ 0 := fun h => hw_ne (dotProduct_self_eq_zero h)
    have hww_eq : dotProduct w w = -2 * dotProduct w e0 := by
      simp only [w, sub_dotProduct, dotProduct_sub, hvv, he0, dotProduct_comm_real v e0]
      ring
    set c : ℝ := 2 / dotProduct w w
    set H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := 1 - c • rankOneProj w
    refine ⟨H, ?_, ?_, ?_⟩
    · simp only [H, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
        rankOneProj_transpose]
    · simp only [H, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, rankOneProj_mul_rankOneProj, smul_smul]
      have hcoef : c * (c * dotProduct w w) = c + c := by
        dsimp [c]
        field_simp [hww_ne]
        ring
      change 1 - c • rankOneProj w - (c • rankOneProj w - (c * (c * dotProduct w w)) • rankOneProj w) = 1
      rw [hcoef, add_smul]
      abel
    · simp only [H, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, rankOneProj_mulVec,
        smul_smul]
      have hcoeff : c * dotProduct w e0 = -1 := by
        dsimp [c]
        rw [hww_eq]
        have hwe0 : dotProduct w e0 ≠ 0 := by
          intro h0
          apply hww_ne
          rw [hww_eq, h0]
          ring
        field_simp [hwe0]
      rw [hcoeff, neg_one_smul]
      simp [w]

private lemma exists_orth_diag :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ), Mᵀ = M →
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ M = Q * Matrix.diagonal lam * Qᵀ
  | 0, M, _ => by
      refine ⟨1, Fin.elim0, Matrix.one_mul 1, Matrix.one_mul 1, ?_⟩
      ext i
      exact Fin.elim0 i
  | n + 1, M, hM => by
      obtain ⟨v, lam0, hv_unit, hv_eig⟩ := exists_unit_eigenvector M hM
      obtain ⟨H, hHT, hHH, hHe0⟩ := exists_householder v hv_unit
      set e0 : Fin (n + 1) → ℝ := Pi.single 0 (1 : ℝ)
      set M1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Hᵀ * M * H
      have hM1T : M1ᵀ = M1 := by
        simp only [M1, Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.mul_assoc]
      have hM1_col0 : ∀ i : Fin (n + 1), M1 i 0 = lam0 * e0 i := by
        have hv1 : M1 *ᵥ e0 = lam0 • e0 := by
          calc
            M1 *ᵥ e0 = Hᵀ *ᵥ (M *ᵥ (H *ᵥ e0)) := by
              simp only [M1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
            _ = Hᵀ *ᵥ (M *ᵥ v) := by rw [hHe0]
            _ = Hᵀ *ᵥ (lam0 • v) := by rw [hv_eig]
            _ = lam0 • (Hᵀ *ᵥ (H *ᵥ e0)) := by rw [Matrix.mulVec_smul, hHe0]
            _ = lam0 • ((H * H) *ᵥ e0) := by rw [hHT, Matrix.mulVec_mulVec]
            _ = lam0 • e0 := by rw [hHH, Matrix.one_mulVec]
        intro i
        have hi := congr_fun hv1 i
        have hlhs : (M1 *ᵥ e0) i = M1 i 0 := by
          simp only [Matrix.mulVec, dotProduct, e0]
          rw [Finset.sum_eq_single (0 : Fin (n + 1))]
          · simp
          · intro b _ hb0; simp [hb0]
          · intro h0; exact absurd (Finset.mem_univ 0) h0
        rw [hlhs] at hi
        simpa [Pi.smul_apply, smul_eq_mul] using hi
      have hM1_row0 : ∀ j : Fin (n + 1), M1 0 j = lam0 * e0 j := by
        intro j
        have hsym : M1 0 j = M1 j 0 := by
          simpa [Matrix.transpose_apply] using congr_fun (congr_fun hM1T j) 0
        rw [hsym, hM1_col0 j]
      set M' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => M1 i.succ j.succ
      have hM'T : M'ᵀ = M' := by
        ext i j
        exact congr_fun (congr_fun hM1T i.succ) j.succ
      obtain ⟨Q', lam', hQ'TQ', hQ'Q'T, hM'eq⟩ := exists_orth_diag M' hM'T
      let Qhat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases (1 : ℝ) (fun _ => 0) j)
            (fun i' => Fin.cases (0 : ℝ) (fun j' => Q' i' j') j) i
      let lam : Fin (n + 1) → ℝ := Fin.cons lam0 lam'
      have hQhatTQ : Qhatᵀ * Qhat = 1 := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [Qhat, Matrix.mul_apply, Fin.sum_univ_succ]
        · simp [Qhat, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j').symm]
        · simp [Qhat, Matrix.mul_apply, Fin.sum_univ_succ]
        · have hij := congr_fun (congr_fun hQ'TQ' i') j'
          simpa [Qhat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using hij
      have hQhatQT : Qhat * Qhatᵀ = 1 := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [Qhat, Matrix.mul_apply, Fin.sum_univ_succ]
        · simp [Qhat, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j').symm]
        · simp [Qhat, Matrix.mul_apply, Fin.sum_univ_succ]
        · have hij := congr_fun (congr_fun hQ'Q'T i') j'
          simpa [Qhat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using hij
      have hM1_eq : M1 = Qhat * Matrix.diagonal lam * Qhatᵀ := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · rw [hM1_col0 0]
          simp [e0, Qhat, lam, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply]
        · rw [hM1_row0 j'.succ]
          simp [e0, Qhat, lam, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply]
        · rw [hM1_col0 i'.succ]
          simp [e0, Qhat, lam, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply]
        · have hij := congr_fun (congr_fun hM'eq i') j'
          simpa [M', Qhat, lam, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] using hij
      refine ⟨H * Qhat, lam, ?_, ?_, ?_⟩
      · calc
          (H * Qhat)ᵀ * (H * Qhat) = Qhatᵀ * (Hᵀ * H) * Qhat := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
          _ = Qhatᵀ * Qhat := by rw [hHT, hHH, Matrix.mul_one]
          _ = 1 := hQhatTQ
      · calc
          (H * Qhat) * (H * Qhat)ᵀ = H * (Qhat * Qhatᵀ) * Hᵀ := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
          _ = H * H := by rw [hQhatQT, Matrix.mul_one, hHT]
          _ = 1 := hHH
      · calc
          M = (H * H) * M * (H * H) := by rw [hHH, Matrix.one_mul, Matrix.mul_one]
          _ = H * (Hᵀ * M * H) * Hᵀ := by rw [hHT]; simp [Matrix.mul_assoc]
          _ = H * (Qhat * Matrix.diagonal lam * Qhatᵀ) * Hᵀ := by rw [← hM1_eq]
          _ = (H * Qhat) * Matrix.diagonal lam * (H * Qhat)ᵀ := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]

end SpectralTheorem

/-! ## Pillar 1: Proposition 1.2 — Exact `T = 2` Master Replay Identity & Rank-1 Variance Identity -/

/-- Target statement for Proposition 1.2 (Master Replay Identity, `T = 2`). -/
def Prop1_2_MasterReplayIdentity : Prop :=
  ∀ {n : ℕ} (P₁ P₂ PiU : Matrix (Fin n) (Fin n) ℝ),
    IsOrthProj P₁ → IsOrthProj P₂ → IsOrthProj PiU →
    P₂ * PiU = PiU →
    let Pi₁ := (1 : Matrix (Fin n) (Fin n) ℝ) - P₁
    let P₂_tilde := P₂ - PiU
    let A₀ := P₂ * P₁ * P₂
    (Pi₁ * P₂_tilde * P₁ * P₂_tilde).trace - (Pi₁ * P₂ * P₁ * P₂).trace = deltaF2 A₀ PiU

theorem prop1_2_master_replay_identity : Prop1_2_MasterReplayIdentity := by
  intro n P₁ P₂ PiU hP₁ hP₂ hPiU hSub
  dsimp only
  set Pi₁ : Matrix (Fin n) (Fin n) ℝ := 1 - P₁
  set P₂t : Matrix (Fin n) (Fin n) ℝ := P₂ - PiU
  set A₀ : Matrix (Fin n) (Fin n) ℝ := P₂ * P₁ * P₂
  have hSubR : PiU * P₂ = PiU := by
    have h := congr_arg Matrix.transpose hSub
    rw [Matrix.transpose_mul, hPiU.1, hP₂.1] at h
    exact h
  have hP₂t_sq : P₂t * P₂t = P₂t := by
    dsimp [P₂t]
    rw [sub_mul, mul_sub, mul_sub, hP₂.2, hSub, hSubR, hPiU.2]
    abel
  have hP₂t_P₂ : P₂t * P₂ = P₂t := by
    dsimp [P₂t]; rw [sub_mul, hP₂.2, hSubR]
  have hP₂_P₂t : P₂ * P₂t = P₂t := by
    dsimp [P₂t]; rw [mul_sub, hP₂.2, hSub]
  have hP₂A₀ : P₂ * A₀ = A₀ := by
    dsimp [A₀]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP₂.2]
  have hA₀P₂ : A₀ * P₂ = A₀ := by
    dsimp [A₀]; rw [Matrix.mul_assoc, hP₂.2]
  have hM_eq : P₂t * P₁ * P₂t = P₂t * A₀ * P₂t := by
    dsimp [A₀]
    calc
      P₂t * P₁ * P₂t = (P₂t * P₂) * P₁ * (P₂ * P₂t) := by rw [hP₂t_P₂, hP₂_P₂t]
      _ = P₂t * (P₂ * P₁ * P₂) * P₂t := by simp [Matrix.mul_assoc]
  have hBase : (Pi₁ * P₂ * P₁ * P₂).trace = A₀.trace - (A₀ * A₀).trace := by
    have h1 : (Pi₁ * P₂ * P₁ * P₂).trace = (P₂ * P₁ * P₂).trace - (P₁ * P₂ * P₁ * P₂).trace := by
      dsimp [Pi₁]
      rw [sub_mul, sub_mul, sub_mul, Matrix.one_mul, Matrix.trace_sub]
    have h2 : (P₁ * P₂ * P₁ * P₂).trace = (A₀ * A₀).trace := by
      dsimp [A₀]
      calc
        (P₁ * P₂ * P₁ * P₂).trace = ((P₁ * P₂ * P₁) * (P₂ * P₂)).trace := by rw [hP₂.2]
        _ = (P₂ * (P₁ * P₂ * P₁) * P₂).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
            simp [Matrix.mul_assoc]
        _ = ((P₂ * P₁ * (P₂ * P₂)) * (P₁ * P₂)).trace := by
            rw [hP₂.2]; simp [Matrix.mul_assoc]
        _ = ((P₂ * P₁ * P₂) * (P₂ * P₁ * P₂)).trace := by simp [Matrix.mul_assoc]
    rw [h1, h2]
  have hNew : (Pi₁ * P₂t * P₁ * P₂t).trace =
      (P₂t * A₀ * P₂t).trace - ((P₂t * A₀ * P₂t) * (P₂t * A₀ * P₂t)).trace := by
    have h1 : (Pi₁ * P₂t * P₁ * P₂t).trace = (P₂t * P₁ * P₂t).trace - (P₁ * P₂t * P₁ * P₂t).trace := by
      dsimp [Pi₁]
      rw [sub_mul, sub_mul, sub_mul, Matrix.one_mul, Matrix.trace_sub]
    have h2 : (P₁ * P₂t * P₁ * P₂t).trace = ((P₂t * P₁ * P₂t) * (P₂t * P₁ * P₂t)).trace := by
      calc
        (P₁ * P₂t * P₁ * P₂t).trace = ((P₁ * P₂t * P₁) * (P₂t * P₂t)).trace := by rw [hP₂t_sq]
        _ = (P₂t * (P₁ * P₂t * P₁) * P₂t).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
            simp [Matrix.mul_assoc]
        _ = ((P₂t * P₁ * (P₂t * P₂t)) * (P₁ * P₂t)).trace := by
            rw [hP₂t_sq]; simp [Matrix.mul_assoc]
        _ = ((P₂t * P₁ * P₂t) * (P₂t * P₁ * P₂t)).trace := by simp [Matrix.mul_assoc]
    rw [h1, h2, hM_eq]
  have hT1 : (P₂t * A₀ * P₂t).trace = A₀.trace - (PiU * A₀).trace := by
    have hcyc : (P₂t * A₀ * P₂t).trace = (P₂t * A₀).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP₂t_sq]
    rw [hcyc]
    dsimp [P₂t]
    rw [sub_mul, hP₂A₀, Matrix.trace_sub]
  have hT2 : ((P₂t * A₀ * P₂t) * (P₂t * A₀ * P₂t)).trace =
      (A₀ * A₀).trace - 2 * (PiU * (A₀ * A₀)).trace + ((PiU * A₀ * PiU) * (PiU * A₀ * PiU)).trace := by
    have hred : ((P₂t * A₀ * P₂t) * (P₂t * A₀ * P₂t)).trace = (P₂t * A₀ * P₂t * A₀).trace := by
      calc
        ((P₂t * A₀ * P₂t) * (P₂t * A₀ * P₂t)).trace
            = (((P₂t * A₀ * P₂t) * (P₂t * A₀)) * P₂t).trace := by simp [Matrix.mul_assoc]
        _ = (P₂t * ((P₂t * A₀ * P₂t) * (P₂t * A₀))).trace := Matrix.trace_mul_comm _ _
        _ = ((P₂t * P₂t) * A₀ * (P₂t * P₂t) * A₀).trace := by simp [Matrix.mul_assoc]
        _ = (P₂t * A₀ * P₂t * A₀).trace := by rw [hP₂t_sq]
    rw [hred]
    have hexp : P₂t * A₀ * P₂t * A₀ =
        A₀ * A₀ - A₀ * (PiU * A₀) - PiU * (A₀ * A₀) + PiU * A₀ * PiU * A₀ := by
      have htmp : PiU * A₀ * P₂ = PiU * A₀ := by rw [Matrix.mul_assoc, hA₀P₂]
      simp only [P₂t, sub_mul, mul_sub, hP₂A₀, hA₀P₂, htmp]
      simp only [Matrix.mul_assoc]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    have hc1 : (A₀ * (PiU * A₀)).trace = (PiU * (A₀ * A₀)).trace := by
      rw [Matrix.trace_mul_comm A₀ (PiU * A₀), Matrix.mul_assoc]
    have hc2 : (PiU * A₀ * PiU * A₀).trace = ((PiU * A₀ * PiU) * (PiU * A₀ * PiU)).trace := by
      calc
        (PiU * A₀ * PiU * A₀).trace
            = ((PiU * PiU) * A₀ * (PiU * PiU) * A₀).trace := by rw [hPiU.2]
        _ = (PiU * (PiU * A₀ * PiU * PiU * A₀)).trace := by simp [Matrix.mul_assoc]
        _ = ((PiU * A₀ * PiU * PiU * A₀) * PiU).trace := by rw [Matrix.trace_mul_comm]
        _ = ((PiU * A₀ * PiU) * (PiU * A₀ * PiU)).trace := by simp [Matrix.mul_assoc]
    rw [hc1, hc2]
    ring
  rw [hNew, hBase, hT1, hT2]
  unfold deltaF2
  ring

/-- Target statement for Proposition 1.2(3) (Rank-1 Variance–Forgetting Decomposition). -/
def Prop1_2_Rank1VarianceIdentity : Prop :=
  (∀ {n : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ),
      IsUnitVec u → deltaF2 A₀ (rankOneProj u) = deltaF2Rank1 A₀ u) ∧
  (∀ {k : ℕ} (lam u : Fin k → ℝ),
      IsUnitVec u →
      let p : Fin k → ℝ := fun i => (u i) ^ 2
      let μ : ℝ := ∑ i : Fin k, p i * lam i
      deltaF2Rank1 (Matrix.diagonal lam) u =
        (∑ i : Fin k, p i * (lam i - μ) ^ 2) - ∑ i : Fin k, p i * fQuad (lam i))

theorem prop1_2_rank1_variance_identity : Prop1_2_Rank1VarianceIdentity := by
  constructor
  · intro n A₀ u hu
    unfold deltaF2 deltaF2Rank1
    rw [trace_rankOneProj_mul, trace_rankOneProj_mul, trace_rankOneProj_mul_self_sq hu]
  · intro k lam u hu
    dsimp only
    set p : Fin k → ℝ := fun i => (u i) ^ 2
    set μ : ℝ := ∑ i : Fin k, p i * lam i
    have hp_sum : ∑ i : Fin k, p i = 1 := by
      simpa [p, IsUnitVec, dotProduct, sq] using hu
    have hE1 : dotProduct u (Matrix.diagonal lam *ᵥ u) = μ := by
      simp only [dotProduct, Matrix.mulVec_diagonal, μ, p]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hE2 : dotProduct u ((Matrix.diagonal lam * Matrix.diagonal lam) *ᵥ u) =
        ∑ i : Fin k, p i * (lam i) ^ 2 := by
      rw [Matrix.diagonal_mul_diagonal]
      simp only [dotProduct, Matrix.mulVec_diagonal, p]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hVar : ∑ i : Fin k, p i * (lam i - μ) ^ 2 =
        (∑ i : Fin k, p i * (lam i) ^ 2) - μ ^ 2 := by
      have hexp : ∀ i : Fin k, p i * (lam i - μ) ^ 2 =
          p i * (lam i) ^ 2 - 2 * μ * (p i * lam i) + μ ^ 2 * p i := fun i => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hp_sum]
      dsimp [μ]
      ring
    have hEf : ∑ i : Fin k, p i * fQuad (lam i) =
        μ - ∑ i : Fin k, p i * (lam i) ^ 2 := by
      have hexp : ∀ i : Fin k, p i * fQuad (lam i) =
          p i * lam i - p i * (lam i) ^ 2 := fun i => by unfold fQuad; ring
      simp_rw [hexp, Finset.sum_sub_distrib]
      dsimp [μ]
    unfold deltaF2Rank1
    rw [hE1, hE2, hVar, hEf]
    ring

/-! ## Pillar 4: Theorem 5 — Multi-Task (`T ≥ 3`) Master Formula, Spectral Decomposition, & Universal Rank-1 Reduction -/

/-- Target statement for Theorem 5(1) (Multi-Task Master Replay Formula). -/
def Theorem5_MultitaskMasterFormula : Prop :=
  ∀ {n : ℕ} (P_t PiU G Sig : Matrix (Fin n) (Fin n) ℝ),
    IsOrthProj P_t → IsOrthProj PiU → P_t * PiU = PiU →
    let P_t_tilde := P_t - PiU
    let C_t := P_t * G * P_t
    let D_t := P_t * Sig * P_t
    (P_t_tilde * G * P_t_tilde * Sig).trace - (P_t * G * P_t * Sig).trace = deltaFT C_t D_t PiU

theorem theorem5_multitask_master_formula : Theorem5_MultitaskMasterFormula := by
  intro n P_t PiU G Sig hPt hPiU hSub
  dsimp only
  set P_t' : Matrix (Fin n) (Fin n) ℝ := P_t - PiU
  set C_t : Matrix (Fin n) (Fin n) ℝ := P_t * G * P_t
  set D_t : Matrix (Fin n) (Fin n) ℝ := P_t * Sig * P_t
  have hSubR : PiU * P_t = PiU := by
    have h := congr_arg Matrix.transpose hSub
    rw [Matrix.transpose_mul, hPiU.1, hPt.1] at h
    exact h
  have hPt'_P : P_t' * P_t = P_t' := by dsimp [P_t']; rw [sub_mul, hPt.2, hSubR]
  have hP_Pt' : P_t * P_t' = P_t' := by dsimp [P_t']; rw [mul_sub, hPt.2, hSub]
  have hPtC : P_t * C_t = C_t := by
    dsimp [C_t]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPt.2]
  have hCPt : C_t * P_t = C_t := by
    dsimp [C_t]; rw [Matrix.mul_assoc, hPt.2]
  have hBase : (P_t * G * P_t * Sig).trace = (C_t * D_t).trace := by
    dsimp [C_t, D_t]
    calc
      (P_t * G * P_t * Sig).trace = ((P_t * P_t) * G * (P_t * P_t) * Sig).trace := by rw [hPt.2]
      _ = (P_t * (P_t * G * P_t * P_t * Sig)).trace := by simp [Matrix.mul_assoc]
      _ = ((P_t * G * P_t * P_t * Sig) * P_t).trace := by rw [Matrix.trace_mul_comm]
      _ = ((P_t * G * P_t) * (P_t * Sig * P_t)).trace := by simp [Matrix.mul_assoc]
  have hNew : (P_t' * G * P_t' * Sig).trace = (P_t' * C_t * P_t' * D_t).trace := by
    dsimp [C_t, D_t]
    calc
      (P_t' * G * P_t' * Sig).trace
          = ((P_t * P_t' * P_t) * G * (P_t * P_t' * P_t) * Sig).trace := by
            rw [hP_Pt', hPt'_P]
      _ = (P_t * (P_t' * (P_t * G * P_t) * P_t' * P_t * Sig)).trace := by simp [Matrix.mul_assoc]
      _ = ((P_t' * (P_t * G * P_t) * P_t' * P_t * Sig) * P_t).trace := by rw [Matrix.trace_mul_comm]
      _ = (P_t' * (P_t * G * P_t) * P_t' * (P_t * Sig * P_t)).trace := by simp [Matrix.mul_assoc]
  have hExpand : P_t' * C_t * P_t' * D_t =
      C_t * D_t - C_t * PiU * D_t - PiU * C_t * D_t + PiU * C_t * PiU * D_t := by
    have h1 : PiU * C_t * P_t = PiU * C_t := by rw [Matrix.mul_assoc, hCPt]
    simp only [P_t', sub_mul, mul_sub, hPtC, hCPt, h1]
    abel
  rw [hNew, hBase, hExpand, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
  have hcyc : (C_t * PiU * D_t).trace = (PiU * (D_t * C_t)).trace := by
    calc
      (C_t * PiU * D_t).trace = (D_t * (C_t * PiU)).trace := Matrix.trace_mul_comm _ _
      _ = ((D_t * C_t) * PiU).trace := by simp [Matrix.mul_assoc]
      _ = (PiU * (D_t * C_t)).trace := Matrix.trace_mul_comm _ _
  have hsum : (PiU * (C_t * D_t + D_t * C_t)).trace =
      (PiU * C_t * D_t).trace + (C_t * PiU * D_t).trace := by
    rw [mul_add, Matrix.trace_add, hcyc, ← Matrix.mul_assoc]
  unfold deltaFT
  rw [hsum]
  ring

private lemma symmetric_shift_strict_pos {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ α : ℝ, ∀ x : Fin n → ℝ, dotProduct x x ≤ dotProduct x ((C + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) := by
  let α : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |C i j|
  refine ⟨α, fun x => ?_⟩
  have hbound : |dotProduct x (C *ᵥ x)| ≤ (∑ i : Fin n, ∑ j : Fin n, |C i j|) * dotProduct x x := by
    have h1 : |dotProduct x (C *ᵥ x)| ≤ ∑ i : Fin n, ∑ j : Fin n, |C i j| * (|x i| * |x j|) := by
      unfold dotProduct Matrix.mulVec
      calc
        |∑ i : Fin n, x i * ∑ j : Fin n, C i j * x j|
            ≤ ∑ i : Fin n, |x i * ∑ j : Fin n, C i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |x i| * |∑ j : Fin n, C i j * x j| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i : Fin n, |x i| * ∑ j : Fin n, |C i j * x j| := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
        _ = ∑ i : Fin n, ∑ j : Fin n, |C i j| * (|x i| * |x j|) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul]; ring
    have h2 : ∑ i : Fin n, ∑ j : Fin n, |C i j| * (|x i| * |x j|) ≤
        (∑ i : Fin n, ∑ j : Fin n, |C i j|) * dotProduct x x := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have hxy : |x i| * |x j| ≤ dotProduct x x := by
        have hxi : (x i) ^ 2 ≤ dotProduct x x := by
          simpa [dotProduct, sq] using
            Finset.single_le_sum (fun k _ => mul_self_nonneg (x k)) (Finset.mem_univ i)
        have hxj : (x j) ^ 2 ≤ dotProduct x x := by
          simpa [dotProduct, sq] using
            Finset.single_le_sum (fun k _ => mul_self_nonneg (x k)) (Finset.mem_univ j)
        have hsq : |x i| * |x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
          nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
        linarith
      exact mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
    exact h1.trans h2
  have hge : -(∑ i : Fin n, ∑ j : Fin n, |C i j|) * dotProduct x x ≤ dotProduct x (C *ᵥ x) := by
    have := neg_abs_le (dotProduct x (C *ᵥ x))
    linarith
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  dsimp [α]
  linarith

/-- Target statement for Theorem 5(2) (Exact Rank-1 Spectral Decomposition of `Δ_t F̄_T(U)`). -/
def Theorem5_SpectralDecomposition : Prop :=
  ∀ {n : ℕ} (C D PiU : Matrix (Fin n) (Fin n) ℝ),
    Cᵀ = C → Dᵀ = D → IsOrthProj PiU →
    ∃ (J : Finset (Fin n)) (u : Fin n → Fin n → ℝ),
      (J.card : ℝ) = PiU.trace ∧
      (∀ a ∈ J, IsUnitVec (u a)) ∧
      (∀ a ∈ J, ∀ b ∈ J, a ≠ b → dotProduct (u a) (u b) = 0) ∧
      (∀ a ∈ J, PiU *ᵥ u a = u a) ∧
      (∀ a ∈ J, (PiU * C * PiU) *ᵥ u a = dotProduct (u a) (C *ᵥ u a) • u a) ∧
      PiU = ∑ a ∈ J, rankOneProj (u a) ∧
      deltaFT C D PiU = ∑ a ∈ J, deltaFTRank1 C D (u a)

theorem theorem5_spectral_decomposition : Theorem5_SpectralDecomposition := by
  intro n C D PiU hCT _hDT hPiU
  obtain ⟨α, hα⟩ := symmetric_shift_strict_pos C
  set M₀ : Matrix (Fin n) (Fin n) ℝ := PiU * (C + α • (1 : Matrix (Fin n) (Fin n) ℝ)) * PiU
  have hM₀T : M₀ᵀ = M₀ := by
    simp only [M₀, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, hCT, hPiU.1, Matrix.mul_assoc]
  obtain ⟨Q, mu, hQTQ, hQQT, hM₀eq⟩ := exists_orth_diag M₀ hM₀T
  let u : Fin n → Fin n → ℝ := fun a i => Q i a
  have hu_dot : ∀ a b : Fin n, dotProduct (u a) (u b) = if a = b then 1 else 0 := by
    intro a b
    have hab := congr_fun (congr_fun hQTQ a) b
    simpa [u, Matrix.mul_apply, dotProduct, Matrix.one_apply] using hab
  have hu_unit : ∀ a : Fin n, IsUnitVec (u a) := fun a => by simpa using hu_dot a a
  have hI_sum : (1 : Matrix (Fin n) (Fin n) ℝ) = ∑ a : Fin n, rankOneProj (u a) := by
    ext i j
    have hij := congr_fun (congr_fun hQQT i) j
    rw [← hij]
    simp [Matrix.mul_apply, Matrix.sum_apply, rankOneProj, Matrix.vecMulVec_apply, u]
  have hM₀_sum : M₀ = ∑ a : Fin n, mu a • rankOneProj (u a) := by
    rw [hM₀eq]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.sum_apply,
      Matrix.smul_apply, rankOneProj, Matrix.vecMulVec_apply, smul_eq_mul, u]
    trans ∑ a : Fin n, Q i a * mu a * Q j a
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · refine Finset.sum_congr rfl fun a _ => ?_
      ring
  have hM₀_eig : ∀ a : Fin n, M₀ *ᵥ u a = mu a • u a := by
    intro a
    rw [hM₀_sum, Matrix.sum_mulVec]
    rw [Finset.sum_eq_single a]
    · rw [Matrix.smul_mulVec, rankOneProj_mulVec, hu_unit a, one_smul]
    · intro b _ hba
      rw [Matrix.smul_mulVec, rankOneProj_mulVec, hu_dot b a, if_neg hba, zero_smul, smul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hPiM₀ : PiU * M₀ = M₀ := by
    dsimp [M₀]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPiU.2]
  have hM₀_split : M₀ = PiU * C * PiU + α • PiU := by
    dsimp [M₀]
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPiU.2]
  have hPiu_nonzero : ∀ a : Fin n, mu a ≠ 0 → PiU *ᵥ u a = u a := by
    intro a hmu
    have h1 : mu a • (PiU *ᵥ u a) = mu a • u a := by
      rw [← Matrix.mulVec_smul, ← hM₀_eig a, Matrix.mulVec_mulVec, hPiM₀, hM₀_eig a]
    exact smul_right_injective _ hmu h1
  have hPiu_zero : ∀ a : Fin n, mu a = 0 → PiU *ᵥ u a = 0 := by
    intro a hmu
    set z : Fin n → ℝ := PiU *ᵥ u a
    have hquad : dotProduct z ((C + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z) = 0 := by
      have h1 : dotProduct (u a) (M₀ *ᵥ u a) = 0 := by
        rw [hM₀_eig a, hmu, zero_smul, dotProduct_zero]
      have h2 : dotProduct (u a) (M₀ *ᵥ u a) =
          dotProduct z ((C + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z) := by
        dsimp [M₀, z]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          dotProduct_mulVec_symm hPiU.1]
      linarith
    have hzz_le : dotProduct z z ≤ 0 := by
      have := hα z
      linarith
    have hzz_eq : dotProduct z z = 0 := le_antisymm hzz_le (dotProduct_self_nonneg z)
    exact dotProduct_self_eq_zero hzz_eq
  let J : Finset (Fin n) := Finset.univ.filter fun a => mu a ≠ 0
  have hPi_sum : PiU = ∑ a ∈ J, rankOneProj (u a) := by
    calc
      PiU = PiU * 1 := (Matrix.mul_one PiU).symm
      _ = PiU * ∑ a : Fin n, rankOneProj (u a) := by rw [hI_sum]
      _ = ∑ a : Fin n, PiU * rankOneProj (u a) := Matrix.mul_sum _ _ _
      _ = ∑ a : Fin n, Matrix.vecMulVec (PiU *ᵥ u a) (u a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          ext i j
          simp only [Matrix.mul_apply, rankOneProj, Matrix.vecMulVec_apply, Matrix.mulVec,
            dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = ∑ a ∈ J, Matrix.vecMulVec (PiU *ᵥ u a) (u a) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h : mu a ≠ 0
          · simp [h]
          · push_neg at h
            simp only [h, hPiu_zero a h]
            ext i j; simp [Matrix.vecMulVec_apply]
      _ = ∑ a ∈ J, rankOneProj (u a) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have hmu : mu a ≠ 0 := (Finset.mem_filter.mp ha).2
          rw [hPiu_nonzero a hmu]
          rfl
  have hcard : (J.card : ℝ) = PiU.trace := by
    rw [hPi_sum, Matrix.trace_sum]
    have h1 : ∀ a ∈ J, (rankOneProj (u a)).trace = 1 := fun a _ => trace_rankOneProj (hu_unit a)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have heig_C : ∀ a ∈ J, (PiU * C * PiU) *ᵥ u a = dotProduct (u a) (C *ᵥ u a) • u a := by
    intro a ha
    have hmu : mu a ≠ 0 := (Finset.mem_filter.mp ha).2
    have hPiua : PiU *ᵥ u a = u a := hPiu_nonzero a hmu
    have h1 : (PiU * C * PiU) *ᵥ u a = (mu a - α) • u a := by
      have hsub : PiU * C * PiU = M₀ - α • PiU := by rw [hM₀_split]; abel
      rw [hsub, Matrix.sub_mulVec, Matrix.smul_mulVec, hM₀_eig a, hPiua, sub_smul]
    have hval : dotProduct (u a) (C *ᵥ u a) = mu a - α := by
      have h2 : dotProduct (u a) ((PiU * C * PiU) *ᵥ u a) = mu a - α := by
        rw [h1, dotProduct_smul, smul_eq_mul, hu_unit a, mul_one]
      have h3 : dotProduct (u a) ((PiU * C * PiU) *ᵥ u a) = dotProduct (u a) (C *ᵥ u a) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPiua,
          dotProduct_mulVec_symm hPiU.1, hPiua]
      linarith
    rw [hval, h1]
  have hPiCPi_sum : PiU * C * PiU = ∑ a ∈ J, dotProduct (u a) (C *ᵥ u a) • rankOneProj (u a) := by
    calc
      PiU * C * PiU = PiU * C * (PiU * PiU) := by rw [hPiU.2]
      _ = (PiU * C * PiU) * PiU := by simp [Matrix.mul_assoc]
      _ = (PiU * C * PiU) * ∑ a ∈ J, rankOneProj (u a) := by rw [hPi_sum]
      _ = ∑ a ∈ J, (PiU * C * PiU) * rankOneProj (u a) := Matrix.mul_sum _ _ _
      _ = ∑ a ∈ J, dotProduct (u a) (C *ᵥ u a) • rankOneProj (u a) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          ext i j
          have hvec := congr_fun (heig_C a ha) i
          simp only [Pi.smul_apply, smul_eq_mul] at hvec
          change ∑ k : Fin n, (PiU * C * PiU) i k * u a k = dotProduct (u a) (C *ᵥ u a) * u a i at hvec
          simp only [Matrix.mul_apply, rankOneProj, Matrix.vecMulVec_apply, Matrix.smul_apply,
            smul_eq_mul]
          calc
            ∑ k : Fin n, (PiU * C * PiU) i k * (u a k * u a j)
                = (∑ k : Fin n, (PiU * C * PiU) i k * u a k) * u a j := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
            _ = (dotProduct (u a) (C *ᵥ u a) * u a i) * u a j := by rw [hvec]
            _ = dotProduct (u a) (C *ᵥ u a) * (u a i * u a j) := by ring
  have hdelta : deltaFT C D PiU = ∑ a ∈ J, deltaFTRank1 C D (u a) := by
    unfold deltaFT deltaFTRank1
    have ht1 : (PiU * C * PiU * D).trace =
        ∑ a ∈ J, dotProduct (u a) (C *ᵥ u a) * dotProduct (u a) (D *ᵥ u a) := by
      rw [hPiCPi_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_rankOneProj_mul]
    have ht2 : (PiU * (C * D + D * C)).trace =
        ∑ a ∈ J, dotProduct (u a) ((C * D + D * C) *ᵥ u a) := by
      rw [hPi_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [trace_rankOneProj_mul]
    rw [ht1, ht2, Finset.sum_sub_distrib]
  refine ⟨J, u, hcard, ?_, ?_, ?_, heig_C, hPi_sum, hdelta⟩
  · intro a _; exact hu_unit a
  · intro a _ b _ hab; rw [hu_dot a b, if_neg hab]
  · intro a ha; exact hPiu_nonzero a (Finset.mem_filter.mp ha).2

/-- Target statement for Theorem 5(3) (Universal Rank-1 Reduction for All `T ≥ 2`). -/
def Theorem5_UniversalRank1Reduction : Prop :=
  ∀ {n : ℕ} (C D : Matrix (Fin n) (Fin n) ℝ),
    Cᵀ = C → Dᵀ = D →
    ((∀ PiU : Matrix (Fin n) (Fin n) ℝ, IsOrthProj PiU → deltaFT C D PiU ≤ 0) ↔
      (∀ u : Fin n → ℝ, IsUnitVec u → deltaFTRank1 C D u ≤ 0))

theorem theorem5_universal_rank1_reduction : Theorem5_UniversalRank1Reduction := by
  intro n C D hCT hDT
  constructor
  · intro hAll u hu
    have h1 := hAll (rankOneProj u) (rankOneProj_isOrthProj hu)
    have hEq : deltaFT C D (rankOneProj u) = deltaFTRank1 C D u := by
      unfold deltaFT deltaFTRank1
      rw [rankOneProj_mul_matrix_mul_rankOneProj, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, trace_rankOneProj_mul, trace_rankOneProj_mul]
    linarith
  · intro hRank1 PiU hPiU
    obtain ⟨J, u, _, hu_unit, _, _, _, _, hdecomp⟩ :=
      theorem5_spectral_decomposition C D PiU hCT hDT hPiU
    rw [hdecomp]
    exact Finset.sum_nonpos fun a ha => hRank1 (u a) (hu_unit a ha)

/-! ## Pillar 2: Theorem 1 — Exact `T = 2` IFF (`θ_max - θ_min ≤ π/4`) & Explicit Witness -/

section Theorem1Helpers

private lemma deltaF2_eq_deltaFT {n : ℕ} {A₀ PiU : Matrix (Fin n) (Fin n) ℝ}
    (hPiU : IsOrthProj PiU) :
    deltaF2 A₀ PiU = deltaFT (1 - A₀) A₀ PiU := by
  unfold deltaF2 deltaFT
  have h1 : PiU * (1 - A₀) * PiU * A₀ = PiU * A₀ - PiU * A₀ * PiU * A₀ := by
    rw [mul_sub, Matrix.mul_one, sub_mul, sub_mul, hPiU.2]
  have h2 : (PiU * A₀ * PiU * A₀).trace = ((PiU * A₀ * PiU) * (PiU * A₀ * PiU)).trace := by
    calc
      (PiU * A₀ * PiU * A₀).trace
          = ((PiU * PiU) * A₀ * (PiU * PiU) * A₀).trace := by rw [hPiU.2]
      _ = (PiU * (PiU * A₀ * PiU * PiU * A₀)).trace := by simp [Matrix.mul_assoc]
      _ = ((PiU * A₀ * PiU * PiU * A₀) * PiU).trace := by rw [Matrix.trace_mul_comm]
      _ = ((PiU * A₀ * PiU) * (PiU * A₀ * PiU)).trace := by simp [Matrix.mul_assoc]
  have h3 : (1 - A₀) * A₀ + A₀ * (1 - A₀) = (2 : ℝ) • A₀ - (2 : ℝ) • (A₀ * A₀) := by
    rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, two_smul, two_smul]
    abel
  rw [h1, Matrix.trace_sub, h2, h3, mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma deltaF2Rank1_eq_deltaFTRank1 {n : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    {u : Fin n → ℝ} (hu : IsUnitVec u) :
    deltaF2Rank1 A₀ u = deltaFTRank1 (1 - A₀) A₀ u := by
  unfold deltaF2Rank1 deltaFTRank1
  have h1 : dotProduct u ((1 - A₀) *ᵥ u) = 1 - dotProduct u (A₀ *ᵥ u) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hu]
  have h2 : (1 - A₀) * A₀ + A₀ * (1 - A₀) = (2 : ℝ) • A₀ - (2 : ℝ) • (A₀ * A₀) := by
    rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, two_smul, two_smul]
    abel
  rw [h1, h2, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma fQuad_cos_sq (θ : ℝ) :
    fQuad ((Real.cos θ) ^ 2) = (Real.sin (2 * θ)) ^ 2 / 4 := by
  unfold fQuad
  rw [Real.sin_two_mul]
  have hsc : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [hsc]
  ring

private lemma cos_sq_le_half_iff {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    (Real.cos θ) ^ 2 ≤ 1 / 2 ↔ Real.pi / 4 ≤ θ := by
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩
  have hcos_pi4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsq_pi4 : (Real.cos (Real.pi / 4)) ^ 2 = 1 / 2 := by
    rw [hcos_pi4]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    calc
      (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2) ^ 2 / 4 := by ring
      _ = 1 / 2 := by rw [h2]; norm_num
  have hcos_pi4_nonneg : 0 ≤ Real.cos (Real.pi / 4) := by rw [hcos_pi4]; positivity
  constructor
  · intro hle
    have hcos_le : Real.cos θ ≤ Real.cos (Real.pi / 4) := by
      nlinarith [hsq_pi4]
    by_contra hlt
    push_neg at hlt
    have hstrict := Real.strictAntiOn_cos ⟨h0, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
    linarith
  · intro hge
    have hcos_le : Real.cos θ ≤ Real.cos (Real.pi / 4) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨h0, by linarith [Real.pi_pos]⟩ hge
    nlinarith [hsq_pi4]

private lemma half_le_cos_sq_iff {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    1 / 2 ≤ (Real.cos θ) ^ 2 ↔ θ ≤ Real.pi / 4 := by
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩
  have hcos_pi4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsq_pi4 : (Real.cos (Real.pi / 4)) ^ 2 = 1 / 2 := by
    rw [hcos_pi4]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    calc
      (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2) ^ 2 / 4 := by ring
      _ = 1 / 2 := by rw [h2]; norm_num
  have hcos_pi4_nonneg : 0 ≤ Real.cos (Real.pi / 4) := by rw [hcos_pi4]; positivity
  constructor
  · intro hge
    have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos θ := by
      nlinarith [hsq_pi4]
    by_contra hlt
    push_neg at hlt
    have hstrict := Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨h0, by linarith [Real.pi_pos]⟩ hlt
    linarith
  · intro hle
    have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos θ :=
      Real.strictAntiOn_cos.antitoneOn ⟨h0, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
    nlinarith [hsq_pi4]

private lemma straddling_angle_iff {θ₁ θ₂ : ℝ}
    (h10 : 0 ≤ θ₁) (h1lt : θ₁ < Real.pi / 4)
    (h2gt : Real.pi / 4 < θ₂) (h2pi : θ₂ ≤ Real.pi / 2) :
    1 / 4 ≤ fQuad ((Real.cos θ₁) ^ 2) + fQuad ((Real.cos θ₂) ^ 2) ↔
      θ₂ - θ₁ ≤ Real.pi / 4 := by
  rw [fQuad_cos_sq θ₁, fQuad_cos_sq θ₂]
  have hcos1_pos : 0 < Real.cos (2 * θ₁) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin2_eq : Real.sin (2 * θ₂) = Real.cos (2 * θ₂ - Real.pi / 2) := by
    rw [Real.cos_sub_pi_div_two]
  have hcos2_nonneg : 0 ≤ Real.cos (2 * θ₂ - Real.pi / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hkey : (1 / 4 : ℝ) ≤ (Real.sin (2 * θ₁)) ^ 2 / 4 + (Real.sin (2 * θ₂)) ^ 2 / 4 ↔
      (Real.cos (2 * θ₁)) ^ 2 ≤ (Real.cos (2 * θ₂ - Real.pi / 2)) ^ 2 := by
    rw [← hsin2_eq]
    have hsc := Real.sin_sq_add_cos_sq (2 * θ₁)
    constructor <;> intro h <;> linarith
  rw [hkey]
  have hsq_iff : (Real.cos (2 * θ₁)) ^ 2 ≤ (Real.cos (2 * θ₂ - Real.pi / 2)) ^ 2 ↔
      Real.cos (2 * θ₁) ≤ Real.cos (2 * θ₂ - Real.pi / 2) := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hsq_iff]
  have hm1 : 2 * θ₁ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hm2 : 2 * θ₂ - Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [Real.pi_pos]⟩
  constructor
  · intro hcos
    by_contra hgt
    push_neg at hgt
    have hstrict := Real.strictAntiOn_cos hm1 hm2 (by linarith)
    linarith
  · intro hle
    exact Real.strictAntiOn_cos.antitoneOn hm2 hm1 (by linarith)

private lemma diag_rank1_le_zero_of_bounds {k : ℕ} {lam : Fin k → ℝ} {a b : ℝ}
    (hb0 : 0 ≤ b) (ha1 : a ≤ 1)
    (hbounds : ∀ i : Fin k, b ≤ lam i ∧ lam i ≤ a)
    (hcond : a ≤ 1 / 2 ∨ 1 / 2 ≤ b ∨ 1 / 4 ≤ fQuad a + fQuad b)
    (u : Fin k → ℝ) (hu : IsUnitVec u) :
    deltaF2Rank1 (Matrix.diagonal lam) u ≤ 0 := by
  set p : Fin k → ℝ := fun i => (u i) ^ 2
  set μ : ℝ := ∑ i : Fin k, p i * lam i
  have hp_nonneg : ∀ i : Fin k, 0 ≤ p i := fun i => sq_nonneg (u i)
  have hp_sum : ∑ i : Fin k, p i = 1 := by
    simpa [p, IsUnitVec, dotProduct, sq] using hu
  have hE1 : dotProduct u (Matrix.diagonal lam *ᵥ u) = μ := by
    simp only [dotProduct, Matrix.mulVec_diagonal, μ, p]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hE2 : dotProduct u ((Matrix.diagonal lam * Matrix.diagonal lam) *ᵥ u) =
      ∑ i : Fin k, p i * (lam i) ^ 2 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [dotProduct, Matrix.mulVec_diagonal, p]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hμ_ge : b ≤ μ := by
    calc
      b = ∑ i : Fin k, p i * b := by rw [← Finset.sum_mul, hp_sum, one_mul]
      _ ≤ ∑ i : Fin k, p i * lam i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbounds i).1 (hp_nonneg i)
  have hμ_le : μ ≤ a := by
    calc
      μ = ∑ i : Fin k, p i * lam i := rfl
      _ ≤ ∑ i : Fin k, p i * a :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbounds i).2 (hp_nonneg i)
      _ = a := by rw [← Finset.sum_mul, hp_sum, one_mul]
  have hE2_le : ∑ i : Fin k, p i * (lam i) ^ 2 ≤ (a + b) * μ - a * b := by
    have hpt : ∀ i : Fin k, p i * (lam i) ^ 2 ≤ p i * ((a + b) * lam i - a * b) := by
      intro i
      have hbd := hbounds i
      have hprod : 0 ≤ (lam i - b) * (a - lam i) := mul_nonneg (by linarith) (by linarith)
      have hsq : (lam i) ^ 2 ≤ (a + b) * lam i - a * b := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (hp_nonneg i)
    calc
      ∑ i : Fin k, p i * (lam i) ^ 2
          ≤ ∑ i : Fin k, p i * ((a + b) * lam i - a * b) :=
            Finset.sum_le_sum fun i _ => hpt i
      _ = ∑ i : Fin k, ((a + b) * (p i * lam i) - a * b * p i) :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = (a + b) * μ - a * b := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum, mul_one]
  unfold deltaF2Rank1
  rw [hE1, hE2]
  have hq : 2 * (∑ i : Fin k, p i * (lam i) ^ 2) - μ - μ ^ 2 ≤
      -(μ ^ 2) + (2 * a + 2 * b - 1) * μ - 2 * a * b := by linarith
  have hb1 : b ≤ 1 := by linarith
  have ha0 : 0 ≤ a := by linarith
  rcases hcond with ha_half | hb_half | hf_sum
  · have hid : -(μ ^ 2) + (2 * a + 2 * b - 1) * μ - 2 * a * b =
        -((μ - b) * ((μ - b) + (1 - 2 * a))) - b * (1 - b) := by ring
    have hnonneg1 : 0 ≤ (μ - b) * ((μ - b) + (1 - 2 * a)) :=
      mul_nonneg (by linarith) (by linarith)
    have hnonneg2 : 0 ≤ b * (1 - b) := mul_nonneg hb0 (by linarith)
    linarith
  · have hid : -(μ ^ 2) + (2 * a + 2 * b - 1) * μ - 2 * a * b =
        -((a - μ) * ((a - μ) + (2 * b - 1))) - a * (1 - a) := by ring
    have hnonneg1 : 0 ≤ (a - μ) * ((a - μ) + (2 * b - 1)) :=
      mul_nonneg (by linarith) (by linarith)
    have hnonneg2 : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
    linarith
  · have hid : -(μ ^ 2) + (2 * a + 2 * b - 1) * μ - 2 * a * b =
        (1 / 4 - fQuad a - fQuad b) - (μ - (a + b - 1 / 2)) ^ 2 := by
      unfold fQuad; ring
    have hsq : 0 ≤ (μ - (a + b - 1 / 2)) ^ 2 := sq_nonneg _
    linarith

private lemma exists_diag_harmful_witness {k : ℕ} (lam : Fin k → ℝ)
    {i j : Fin k} (hli : 1 / 2 < lam i) (hlj : lam j < 1 / 2) :
    let t : ℝ := (lam i - 1 / 2) / (lam i - lam j)
    let w : Fin k → ℝ :=
      Real.sqrt t • (Pi.single i (1 : ℝ) : Fin k → ℝ) +
        Real.sqrt (1 - t) • (Pi.single j (1 : ℝ) : Fin k → ℝ)
    IsUnitVec w ∧ deltaF2Rank1 (Matrix.diagonal lam) w = 1 / 4 - fQuad (lam i) - fQuad (lam j) := by
  have hij : i ≠ j := by intro h; rw [h] at hli; linarith
  have hden : 0 < lam i - lam j := by linarith
  set t : ℝ := (lam i - 1 / 2) / (lam i - lam j)
  have ht_pos : 0 < t := div_pos (by linarith) hden
  have ht_lt1 : t < 1 := by
    rw [div_lt_one hden]; linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  set w : Fin k → ℝ :=
    Real.sqrt t • (Pi.single i (1 : ℝ) : Fin k → ℝ) +
      Real.sqrt (1 - t) • (Pi.single j (1 : ℝ) : Fin k → ℝ)
  have hwi : w i = Real.sqrt t := by
    simp [w, hij]
  have hwj : w j = Real.sqrt (1 - t) := by
    simp [w, hij.symm]
  have hw_other : ∀ r : Fin k, r ≠ i → r ≠ j → w r = 0 := by
    intro r hri hrj
    simp [w, hri, hrj]
  have hsum_w : ∀ g : Fin k → ℝ, ∑ r : Fin k, (w r) ^ 2 * g r = t * g i + (1 - t) * g j := by
    intro g
    have hsplit : ∑ r : Fin k, (w r) ^ 2 * g r =
        ∑ r ∈ ({i, j} : Finset (Fin k)), (w r) ^ 2 * g r := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [hw_other r hr.1 hr.2]
      ring
    rw [hsplit, Finset.sum_pair hij, hwi, hwj, Real.sq_sqrt (le_of_lt ht_pos),
      Real.sq_sqrt (le_of_lt h1mt_pos)]
  have hw_unit : IsUnitVec w := by
    unfold IsUnitVec dotProduct
    have h1 := hsum_w (fun _ => (1 : ℝ))
    simp only [mul_one, sq] at h1
    linarith
  have hE1 : dotProduct w (Matrix.diagonal lam *ᵥ w) = lam i + lam j - 1 / 2 := by
    have h1 : dotProduct w (Matrix.diagonal lam *ᵥ w) = ∑ r : Fin k, (w r) ^ 2 * lam r := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [h1, hsum_w lam]
    dsimp [t]
    field_simp [ne_of_gt hden]
    ring
  have hE2 : dotProduct w ((Matrix.diagonal lam * Matrix.diagonal lam) *ᵥ w) =
      t * (lam i) ^ 2 + (1 - t) * (lam j) ^ 2 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : dotProduct w (Matrix.diagonal (fun r => lam r * lam r) *ᵥ w) =
        ∑ r : Fin k, (w r) ^ 2 * (lam r) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [h1, hsum_w (fun r => (lam r) ^ 2)]
  refine ⟨hw_unit, ?_⟩
  unfold deltaF2Rank1 fQuad
  rw [hE1, hE2]
  dsimp [t]
  field_simp [ne_of_gt hden]
  ring

end Theorem1Helpers

/-- Target statement for Theorem 1 (Explicit Harmful Rank-1 Witness when `θ_max - θ_min > π/4`). -/
def Theorem1_ExplicitHarmfulWitness : Prop :=
  ∀ {k : ℕ} (θ : Fin k → ℝ) (Q A₀ : Matrix (Fin k) (Fin k) ℝ),
    (∀ r, 0 ≤ θ r ∧ θ r ≤ Real.pi / 2) →
    Qᵀ * Q = 1 → Q * Qᵀ = 1 →
    A₀ = Q * Matrix.diagonal (fun r => (Real.cos (θ r)) ^ 2) * Qᵀ →
    ∀ i j : Fin k, Real.pi / 4 < θ j - θ i →
    let lam : Fin k → ℝ := fun r => (Real.cos (θ r)) ^ 2
    let t : ℝ := (lam i - 1 / 2) / (lam i - lam j)
    let u : Fin k → ℝ :=
      Q *ᵥ (Real.sqrt t • (Pi.single i (1 : ℝ) : Fin k → ℝ) +
        Real.sqrt (1 - t) • (Pi.single j (1 : ℝ) : Fin k → ℝ))
    IsUnitVec u ∧
      deltaF2Rank1 A₀ u = 1 / 4 - fQuad (lam i) - fQuad (lam j) ∧
      0 < deltaF2Rank1 A₀ u

theorem theorem1_explicit_harmful_witness : Theorem1_ExplicitHarmfulWitness := by
  intro k θ Q A₀ hθ hQTQ hQQT hA₀ i j hspread
  dsimp only
  set lam : Fin k → ℝ := fun r => (Real.cos (θ r)) ^ 2
  have hi0 := (hθ i).1
  have hipi := (hθ i).2
  have hj0 := (hθ j).1
  have hjpi := (hθ j).2
  have hi_lt : θ i < Real.pi / 4 := by linarith
  have hj_gt : Real.pi / 4 < θ j := by linarith
  have hli : 1 / 2 < lam i := by
    by_contra hle
    push_neg at hle
    have := (cos_sq_le_half_iff hi0 hipi).mp hle
    linarith
  have hlj : lam j < 1 / 2 := by
    by_contra hge
    push_neg at hge
    have := (half_le_cos_sq_iff hj0 hjpi).mp hge
    linarith
  obtain ⟨hw_unit, hw_val⟩ := exists_diag_harmful_witness lam hli hlj
  set t : ℝ := (lam i - 1 / 2) / (lam i - lam j)
  set w : Fin k → ℝ :=
    Real.sqrt t • (Pi.single i (1 : ℝ) : Fin k → ℝ) +
      Real.sqrt (1 - t) • (Pi.single j (1 : ℝ) : Fin k → ℝ)
  set u : Fin k → ℝ := Q *ᵥ w
  have hu_unit : IsUnitVec u := orth_mulVec_isUnitVec' hQTQ hw_unit
  have hQT_u : Qᵀ *ᵥ u = w := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, hQTQ, Matrix.one_mulVec]
  have hval : deltaF2Rank1 A₀ u = 1 / 4 - fQuad (lam i) - fQuad (lam j) := by
    rw [hA₀, orth_conj_deltaF2Rank1 hQTQ, hQT_u]
    exact hw_val
  have hpos : 0 < 1 / 4 - fQuad (lam i) - fQuad (lam j) := by
    by_contra hle
    push_neg at hle
    have hiff := (straddling_angle_iff hi0 hi_lt hj_gt hjpi).mp (by linarith)
    linarith
  exact ⟨hu_unit, hval, by linarith⟩

/-- Target statement for Theorem 1 (Exact `T = 2` Necessary and Sufficient Characterization). -/
def Theorem1_ExactT2IFF : Prop :=
  ∀ {k : ℕ} (θ : Fin k → ℝ) (Q A₀ : Matrix (Fin k) (Fin k) ℝ),
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) →
    Qᵀ * Q = 1 → Q * Qᵀ = 1 →
    A₀ = Q * Matrix.diagonal (fun i => (Real.cos (θ i)) ^ 2) * Qᵀ →
    ((∀ PiU : Matrix (Fin k) (Fin k) ℝ, IsOrthProj PiU → deltaF2 A₀ PiU ≤ 0) ↔
      (∀ u : Fin k → ℝ, IsUnitVec u → deltaF2Rank1 A₀ u ≤ 0)) ∧
    ((∀ u : Fin k → ℝ, IsUnitVec u → deltaF2Rank1 A₀ u ≤ 0) ↔
      (∀ i j : Fin k, θ j - θ i ≤ Real.pi / 4)) ∧
    ((∀ i j : Fin k, θ j - θ i ≤ Real.pi / 4) ↔
      (∀ i j : Fin k,
        ((Real.cos (θ i)) ^ 2 ≤ 1 / 2 ∧ (Real.cos (θ j)) ^ 2 ≤ 1 / 2) ∨
        (1 / 2 ≤ (Real.cos (θ i)) ^ 2 ∧ 1 / 2 ≤ (Real.cos (θ j)) ^ 2) ∨
        1 / 4 ≤ fQuad ((Real.cos (θ i)) ^ 2) + fQuad ((Real.cos (θ j)) ^ 2)))

theorem theorem1_exact_t2_iff : Theorem1_ExactT2IFF := by
  intro k θ Q A₀ hθ hQTQ hQQT hA₀
  set lam : Fin k → ℝ := fun i => (Real.cos (θ i)) ^ 2
  have hA₀T : A₀ᵀ = A₀ := by
    rw [hA₀, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have h1mA₀T : (1 - A₀)ᵀ = 1 - A₀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hA₀T]
  have h_all_rank1 :
      (∀ PiU : Matrix (Fin k) (Fin k) ℝ, IsOrthProj PiU → deltaF2 A₀ PiU ≤ 0) ↔
      (∀ u : Fin k → ℝ, IsUnitVec u → deltaF2Rank1 A₀ u ≤ 0) := by
    have h5 := theorem5_universal_rank1_reduction (1 - A₀) A₀ h1mA₀T hA₀T
    constructor
    · intro hAll u hu
      rw [deltaF2Rank1_eq_deltaFTRank1 A₀ hu]
      refine h5.mp ?_ u hu
      intro PiU hPiU
      rw [← deltaF2_eq_deltaFT hPiU]
      exact hAll PiU hPiU
    · intro hR1 PiU hPiU
      rw [deltaF2_eq_deltaFT hPiU]
      refine h5.mpr ?_ PiU hPiU
      intro u hu
      rw [← deltaF2Rank1_eq_deltaFTRank1 A₀ hu]
      exact hR1 u hu
  have h_spread_alg :
      (∀ i j : Fin k, θ j - θ i ≤ Real.pi / 4) ↔
      (∀ i j : Fin k,
        (lam i ≤ 1 / 2 ∧ lam j ≤ 1 / 2) ∨
        (1 / 2 ≤ lam i ∧ 1 / 2 ≤ lam j) ∨
        1 / 4 ≤ fQuad (lam i) + fQuad (lam j)) := by
    constructor
    · intro hsp i j
      by_cases h1 : lam i ≤ 1 / 2 ∧ lam j ≤ 1 / 2
      · exact Or.inl h1
      by_cases h2 : 1 / 2 ≤ lam i ∧ 1 / 2 ≤ lam j
      · exact Or.inr (Or.inl h2)
      right; right
      have hi0 := (hθ i).1; have hipi := (hθ i).2
      have hj0 := (hθ j).1; have hjpi := (hθ j).2
      by_cases hij : lam j < 1 / 2 ∧ 1 / 2 < lam i
      · have hi_lt : θ i < Real.pi / 4 := by
          by_contra hge; push_neg at hge
          have := (cos_sq_le_half_iff hi0 hipi).mpr hge; linarith
        have hj_gt : Real.pi / 4 < θ j := by
          by_contra hle; push_neg at hle
          have := (half_le_cos_sq_iff hj0 hjpi).mpr hle; linarith
        exact (straddling_angle_iff hi0 hi_lt hj_gt hjpi).mpr (hsp i j)
      · have hji : lam i < 1 / 2 ∧ 1 / 2 < lam j := by
          rcases lt_or_ge (lam i) (1 / 2) with hia | hib <;>
            rcases lt_or_ge (lam j) (1 / 2) with hja | hjb
          · exact absurd ⟨le_of_lt hia, le_of_lt hja⟩ h1
          · rcases eq_or_lt_of_le hjb with hjeq | hjgt
            · exact absurd ⟨le_of_lt hia, le_of_eq hjeq.symm⟩ h1
            · exact ⟨hia, hjgt⟩
          · rcases eq_or_lt_of_le hib with hieq | higt
            · exact absurd ⟨le_of_eq hieq.symm, le_of_lt hja⟩ h1
            · exact absurd ⟨hja, higt⟩ hij
          · exact absurd ⟨hib, hjb⟩ h2
        have hj_lt : θ j < Real.pi / 4 := by
          by_contra hge; push_neg at hge
          have := (cos_sq_le_half_iff hj0 hjpi).mpr hge; linarith
        have hi_gt : Real.pi / 4 < θ i := by
          by_contra hle; push_neg at hle
          have := (half_le_cos_sq_iff hi0 hipi).mpr hle; linarith
        have hres := (straddling_angle_iff hj0 hj_lt hi_gt hipi).mpr (hsp j i)
        linarith
    · intro halg i j
      have hi0 := (hθ i).1; have hipi := (hθ i).2
      have hj0 := (hθ j).1; have hjpi := (hθ j).2
      rcases halg i j with ⟨hia, hja⟩ | ⟨hib, hjb⟩ | hf
      · have hi_ge := (cos_sq_le_half_iff hi0 hipi).mp hia
        linarith
      · have hj_le := (half_le_cos_sq_iff hj0 hjpi).mp hjb
        linarith
      · by_cases hi_lt : θ i < Real.pi / 4
        · by_cases hj_gt : Real.pi / 4 < θ j
          · exact (straddling_angle_iff hi0 hi_lt hj_gt hjpi).mp hf
          · linarith
        · linarith
  have h_rank1_spread :
      (∀ u : Fin k → ℝ, IsUnitVec u → deltaF2Rank1 A₀ u ≤ 0) ↔
      (∀ i j : Fin k, θ j - θ i ≤ Real.pi / 4) := by
    constructor
    · intro hR1 i j
      by_contra hgt
      push_neg at hgt
      obtain ⟨hu_unit, _, hu_pos⟩ :=
        theorem1_explicit_harmful_witness θ Q A₀ hθ hQTQ hQQT hA₀ i j hgt
      have hle := hR1 _ hu_unit
      linarith
    · intro hsp u hu
      have halg := h_spread_alg.mp hsp
      rcases k with _ | k'
      · exact absurd hu (by simp [IsUnitVec, dotProduct])
      · have hne : (Finset.univ : Finset (Fin (k' + 1))).Nonempty := Finset.univ_nonempty
        obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ lam hne
        obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ lam hne
        have hbounds : ∀ r : Fin (k' + 1), lam imin ≤ lam r ∧ lam r ≤ lam imax :=
          fun r => ⟨himin r (Finset.mem_univ r), himax r (Finset.mem_univ r)⟩
        have hb0 : 0 ≤ lam imin := sq_nonneg _
        have ha1 : lam imax ≤ 1 := by
          dsimp [lam]
          have hsc := Real.sin_sq_add_cos_sq (θ imax)
          nlinarith [sq_nonneg (Real.sin (θ imax))]
        have hcond : lam imax ≤ 1 / 2 ∨ 1 / 2 ≤ lam imin ∨
            1 / 4 ≤ fQuad (lam imax) + fQuad (lam imin) := by
          rcases halg imax imin with ⟨h1, _⟩ | ⟨_, h2⟩ | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        rw [hA₀, orth_conj_deltaF2Rank1 hQTQ]
        exact diag_rank1_le_zero_of_bounds hb0 ha1 hbounds hcond (Qᵀ *ᵥ u)
          (orth_mulVec_isUnitVec hQQT hu)
  exact ⟨h_all_rank1, h_rank1_spread, h_spread_alg⟩

/-! ## Pillar 3: Theorem 2 — Globally Optimal Rank-`m` Coreset (`T = 2`) -/

section Theorem2Helpers

private lemma deltaF2_ge_neg_trace_fQuad {n : ℕ} {A₀ PiU : Matrix (Fin n) (Fin n) ℝ}
    (hA₀ : A₀ᵀ = A₀) (hPiU : IsOrthProj PiU) :
    -(PiU * (A₀ - A₀ * A₀)).trace ≤ deltaF2 A₀ PiU := by
  set B : Matrix (Fin n) (Fin n) ℝ := (1 - PiU) * A₀ * PiU
  have hBTB : (Bᵀ * B).trace = (PiU * (A₀ * A₀)).trace - ((PiU * A₀ * PiU) * (PiU * A₀ * PiU)).trace := by
    have hBT : Bᵀ = PiU * A₀ * (1 - PiU) := by
      dsimp [B]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub,
        Matrix.transpose_one, hPiU.1, hA₀, Matrix.mul_assoc]
    have hcomp_sq : (1 - PiU) * (1 - PiU) = 1 - PiU := by
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPiU.2]; abel
    have hprod : Bᵀ * B = PiU * A₀ * A₀ * PiU - (PiU * A₀ * PiU) * (PiU * A₀ * PiU) := by
      rw [hBT]
      dsimp [B]
      calc
        PiU * A₀ * (1 - PiU) * ((1 - PiU) * A₀ * PiU)
            = PiU * A₀ * ((1 - PiU) * (1 - PiU)) * A₀ * PiU := by simp [Matrix.mul_assoc]
        _ = PiU * A₀ * (1 - PiU) * A₀ * PiU := by rw [hcomp_sq]
        _ = PiU * A₀ * A₀ * PiU - PiU * A₀ * PiU * A₀ * PiU := by
            rw [mul_sub, Matrix.mul_one, sub_mul, sub_mul]
        _ = PiU * A₀ * A₀ * PiU - (PiU * A₀ * PiU) * (PiU * A₀ * PiU) := by
            have hsq : PiU * A₀ * PiU * A₀ * PiU = (PiU * A₀ * PiU) * (PiU * A₀ * PiU) := by
              calc
                PiU * A₀ * PiU * A₀ * PiU = PiU * A₀ * (PiU * PiU) * A₀ * PiU := by rw [hPiU.2]
                _ = (PiU * A₀ * PiU) * (PiU * A₀ * PiU) := by simp [Matrix.mul_assoc]
            rw [hsq]
    rw [hprod, Matrix.trace_sub]
    have hcyc : (PiU * A₀ * A₀ * PiU).trace = (PiU * (A₀ * A₀)).trace := by
      rw [Matrix.trace_mul_comm]
      calc
        (PiU * (PiU * A₀ * A₀)).trace = ((PiU * PiU) * (A₀ * A₀)).trace := by simp [Matrix.mul_assoc]
        _ = (PiU * (A₀ * A₀)).trace := by rw [hPiU.2]
    rw [hcyc]
  have hnonneg : 0 ≤ (Bᵀ * B).trace := trace_mul_transpose_self_nonneg B
  have htr : (PiU * (A₀ - A₀ * A₀)).trace = (PiU * A₀).trace - (PiU * (A₀ * A₀)).trace := by
    rw [mul_sub, Matrix.trace_sub]
  unfold deltaF2
  linarith

private lemma ky_fan_top_m_sum_le {k : ℕ} (v w : Fin k → ℝ) (I : Finset (Fin k))
    (hw : ∀ i : Fin k, 0 ≤ w i ∧ w i ≤ 1)
    (hw_sum : ∑ i : Fin k, w i = (I.card : ℝ))
    (hI_top : ∀ i ∈ I, ∀ j ∉ I, v j ≤ v i) :
    ∑ i : Fin k, w i * v i ≤ ∑ i ∈ I, v i := by
  by_cases hI : I.Nonempty
  · obtain ⟨i₀, hi₀I, hi₀_min⟩ := Finset.exists_min_image I v hI
    set t : ℝ := v i₀
    have hge_t : ∀ i ∈ I, 0 ≤ v i - t := fun i hi => by linarith [hi₀_min i hi]
    have hle_t : ∀ j ∉ I, v j - t ≤ 0 := fun j hj => by linarith [hI_top i₀ hi₀I j hj]
    have hdiff : (∑ i : Fin k, w i * v i) - ∑ i ∈ I, v i =
        (∑ i ∈ I, (w i - 1) * (v i - t)) + ∑ j ∈ Iᶜ, w j * (v j - t) := by
      have hsplit1 : ∑ i : Fin k, w i * (v i - t) =
          (∑ i ∈ I, w i * (v i - t)) + ∑ j ∈ Iᶜ, w j * (v j - t) :=
        (Finset.sum_add_sum_compl I (fun i => w i * (v i - t))).symm
      have h1 : ∑ i : Fin k, w i * (v i - t) = (∑ i : Fin k, w i * v i) - t * (I.card : ℝ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum]
        ring
      have h2 : ∑ i ∈ I, (v i - t) = (∑ i ∈ I, v i) - t * (I.card : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      have h3 : (∑ i ∈ I, w i * (v i - t)) - ∑ i ∈ I, (v i - t) =
          ∑ i ∈ I, (w i - 1) * (v i - t) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hterm1 : ∑ i ∈ I, (w i - 1) * (v i - t) ≤ 0 :=
      Finset.sum_nonpos fun i hi =>
        mul_nonpos_of_nonpos_of_nonneg (by linarith [(hw i).2]) (hge_t i hi)
    have hterm2 : ∑ j ∈ Iᶜ, w j * (v j - t) ≤ 0 :=
      Finset.sum_nonpos fun j hj =>
        mul_nonpos_of_nonneg_of_nonpos (hw j).1 (hle_t j (Finset.mem_compl.mp hj))
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    subst hI
    simp only [Finset.card_empty, Nat.cast_zero, Finset.sum_empty] at hw_sum ⊢
    have hw0 : ∀ i : Fin k, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hw j).1)).mp hw_sum i (Finset.mem_univ i)
    simp [hw0]

end Theorem2Helpers

/-- Target statement for Theorem 2 (Globally Optimal Rank-`m` Coreset at `T = 2`). -/
def Theorem2_GloballyOptimalCoreset : Prop :=
  ∀ {k : ℕ} (lam : Fin k → ℝ) (Q A₀ : Matrix (Fin k) (Fin k) ℝ)
    (I_star : Finset (Fin k)),
    (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) →
    Qᵀ * Q = 1 → Q * Qᵀ = 1 →
    A₀ = Q * Matrix.diagonal lam * Qᵀ →
    (∀ i ∈ I_star, ∀ j ∉ I_star, fQuad (lam j) ≤ fQuad (lam i)) →
    let Pi_star := Q * Matrix.diagonal (fun i => if i ∈ I_star then (1 : ℝ) else 0) * Qᵀ
    IsOrthProj Pi_star ∧
      Pi_star.trace = (I_star.card : ℝ) ∧
      deltaF2 A₀ Pi_star = -(∑ i ∈ I_star, fQuad (lam i)) ∧
      deltaF2 A₀ Pi_star ≤ 0 ∧
      (∀ PiU : Matrix (Fin k) (Fin k) ℝ,
        IsOrthProj PiU → PiU.trace = (I_star.card : ℝ) →
        deltaF2 A₀ Pi_star ≤ deltaF2 A₀ PiU) ∧
      (∀ y : Fin k → ℝ,
        dotProduct y (((1 - Pi_star) * (1 - A₀) * (1 - Pi_star)) *ᵥ y) ≤
          dotProduct y ((1 - A₀) *ᵥ y))

theorem theorem2_globally_optimal_coreset : Theorem2_GloballyOptimalCoreset := by
  intro k lam Q A₀ I_star hlam hQTQ hQQT hA₀ htop
  dsimp only
  let ind : Fin k → ℝ := fun i => if i ∈ I_star then 1 else 0
  set D_ind : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal ind
  set D_lam : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal lam
  set Pi_star : Matrix (Fin k) (Fin k) ℝ := Q * D_ind * Qᵀ
  have hD_ind_proj : IsOrthProj D_ind := by
    refine ⟨Matrix.diagonal_transpose ind, ?_⟩
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; dsimp [ind]; split_ifs <;> norm_num
  have hPi_star_proj : IsOrthProj Pi_star := by
    have h := orth_conj_isOrthProj (Q := Qᵀ) (by simpa using hQTQ) hD_ind_proj
    simpa [Pi_star] using h
  have hPi_star_trace : Pi_star.trace = (I_star.card : ℝ) := by
    have h1 : Pi_star.trace = D_ind.trace := by
      have h := orth_conj_trace (Q := Qᵀ) (M := D_ind) (by simpa using hQTQ)
      simpa [Pi_star] using h
    rw [h1, Matrix.trace_diagonal]
    simp [ind]
  have hPi_star_val : deltaF2 A₀ Pi_star = -(∑ i ∈ I_star, fQuad (lam i)) := by
    rw [hA₀, orth_conj_deltaF2 hQTQ hQQT]
    have hconj : Qᵀ * Pi_star * Q = D_ind := by
      dsimp [Pi_star]
      calc
        Qᵀ * (Q * D_ind * Qᵀ) * Q = (Qᵀ * Q) * D_ind * (Qᵀ * Q) := by simp [Matrix.mul_assoc]
        _ = D_ind := by rw [hQTQ, Matrix.one_mul, Matrix.mul_one]
    rw [hconj]
    unfold deltaF2
    dsimp [D_ind, D_lam]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Matrix.trace_diagonal, Matrix.trace_diagonal]
    have hsum :
        2 * (∑ i : Fin k, ind i * (lam i * lam i)) -
          (∑ i : Fin k, ind i * lam i) -
          (∑ i : Fin k, ind i * lam i * ind i * (ind i * lam i * ind i)) =
        -(∑ i : Fin k, ind i * fQuad (lam i)) := by
      have hterm : ∀ i : Fin k,
          2 * (ind i * (lam i * lam i)) - ind i * lam i -
            ind i * lam i * ind i * (ind i * lam i * ind i) =
          -(ind i * fQuad (lam i)) := by
        intro i; dsimp [ind, fQuad]; split_ifs <;> ring
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hterm i
    rw [hsum]
    congr 1
    simp [ind]
  have hPi_star_nonpos : deltaF2 A₀ Pi_star ≤ 0 := by
    rw [hPi_star_val]
    have hnonneg : 0 ≤ ∑ i ∈ I_star, fQuad (lam i) :=
      Finset.sum_nonneg fun i _ => by
        unfold fQuad
        exact mul_nonneg (hlam i).1 (by linarith [(hlam i).2])
    linarith
  have hopt : ∀ PiU : Matrix (Fin k) (Fin k) ℝ,
      IsOrthProj PiU → PiU.trace = (I_star.card : ℝ) →
      deltaF2 A₀ Pi_star ≤ deltaF2 A₀ PiU := by
    intro PiU hPiU htrU
    rw [hPi_star_val, hA₀, orth_conj_deltaF2 hQTQ hQQT]
    set P : Matrix (Fin k) (Fin k) ℝ := Qᵀ * PiU * Q
    have hP_proj : IsOrthProj P := orth_conj_isOrthProj hQQT hPiU
    have hP_tr : P.trace = (I_star.card : ℝ) := by
      rw [orth_conj_trace hQQT, htrU]
    have hD_sym : D_lamᵀ = D_lam := Matrix.diagonal_transpose lam
    have hlb := deltaF2_ge_neg_trace_fQuad hD_sym hP_proj
    have htr_f : (P * (D_lam - D_lam * D_lam)).trace = ∑ i : Fin k, P i i * fQuad (lam i) := by
      have hdiag : D_lam - D_lam * D_lam = Matrix.diagonal (fun i => fQuad (lam i)) := by
        dsimp [D_lam]
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases h : i = j
        · subst h; simp [fQuad]; ring
        · simp [h]
      rw [hdiag]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hkf : ∑ i : Fin k, P i i * fQuad (lam i) ≤ ∑ i ∈ I_star, fQuad (lam i) :=
      ky_fan_top_m_sum_le (fun i => fQuad (lam i)) (fun i => P i i) I_star
        (fun i => orthProj_diag_bounds hP_proj i)
        (by simpa [Matrix.trace, Matrix.diag_apply] using hP_tr)
        htop
    linarith
  have hpointwise : ∀ y : Fin k → ℝ,
      dotProduct y (((1 - Pi_star) * (1 - A₀) * (1 - Pi_star)) *ᵥ y) ≤
        dotProduct y ((1 - A₀) *ᵥ y) := by
    intro y
    have hcomm : Pi_star * (1 - A₀) = (1 - A₀) * Pi_star := by
      rw [hA₀]
      have h1 : (1 : Matrix (Fin k) (Fin k) ℝ) - Q * D_lam * Qᵀ =
          Q * Matrix.diagonal (fun i => 1 - lam i) * Qᵀ := by
        have hdiag1 : (1 : Matrix (Fin k) (Fin k) ℝ) = Q * Matrix.diagonal (fun _ => (1 : ℝ)) * Qᵀ := by
          rw [Matrix.diagonal_one, Matrix.mul_one, hQQT]
        rw [hdiag1, ← sub_mul, ← mul_sub]
        congr 2
        ext i j; by_cases h : i = j <;> simp [D_lam, h]
      rw [h1]
      dsimp [Pi_star]
      calc
        Q * D_ind * Qᵀ * (Q * Matrix.diagonal (fun i => 1 - lam i) * Qᵀ)
            = Q * (D_ind * (Qᵀ * Q) * Matrix.diagonal (fun i => 1 - lam i)) * Qᵀ := by
              simp [Matrix.mul_assoc]
        _ = Q * (D_ind * Matrix.diagonal (fun i => 1 - lam i)) * Qᵀ := by
              rw [hQTQ, Matrix.mul_one]
        _ = Q * (Matrix.diagonal (fun i => 1 - lam i) * D_ind) * Qᵀ := by
              dsimp [D_ind]
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have hfun : (fun i => ind i * (1 - lam i)) = (fun i => (1 - lam i) * ind i) := by
                funext i; ring
              rw [hfun]
        _ = Q * (Matrix.diagonal (fun i => 1 - lam i) * (Qᵀ * Q) * D_ind) * Qᵀ := by
              rw [hQTQ, Matrix.mul_one]
        _ = Q * Matrix.diagonal (fun i => 1 - lam i) * Qᵀ * (Q * D_ind * Qᵀ) := by
              simp [Matrix.mul_assoc]
    have hdiff : (1 - A₀) - (1 - Pi_star) * (1 - A₀) * (1 - Pi_star) =
        Pi_star * (1 - A₀) * Pi_star := by
      set M : Matrix (Fin k) (Fin k) ℝ := 1 - A₀
      have hcomm' : Pi_star * M = M * Pi_star := hcomm
      have h3 : M * Pi_star * Pi_star = M * Pi_star := by rw [Matrix.mul_assoc, hPi_star_proj.2]
      calc
        M - (1 - Pi_star) * M * (1 - Pi_star)
            = M - (M - Pi_star * M - (M * Pi_star - Pi_star * M * Pi_star)) := by
              simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
        _ = Pi_star * M + M * Pi_star - Pi_star * M * Pi_star := by abel
        _ = M * Pi_star + M * Pi_star - M * Pi_star * Pi_star := by rw [hcomm']
        _ = M * Pi_star := by rw [h3]; abel
        _ = M * Pi_star * Pi_star := h3.symm
        _ = Pi_star * M * Pi_star := by rw [hcomm']
    have hpsd : 0 ≤ dotProduct y ((Pi_star * (1 - A₀) * Pi_star) *ᵥ y) := by
      set z : Fin k → ℝ := Pi_star *ᵥ y
      have hz : dotProduct y ((Pi_star * (1 - A₀) * Pi_star) *ᵥ y) =
          dotProduct z ((1 - A₀) *ᵥ z) := by
        calc
          dotProduct y ((Pi_star * (1 - A₀) * Pi_star) *ᵥ y)
              = dotProduct y (Pi_star *ᵥ ((1 - A₀) *ᵥ (Pi_star *ᵥ y))) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = dotProduct z ((1 - A₀) *ᵥ z) := by
                rw [dotProduct_mulVec_symm hPi_star_proj.1]
      rw [hz, hA₀]
      set w : Fin k → ℝ := Qᵀ *ᵥ z
      have hw : dotProduct z ((1 - Q * D_lam * Qᵀ) *ᵥ z) =
          ∑ i : Fin k, (w i) ^ 2 * (1 - lam i) := by
        have h1 : dotProduct z ((1 - Q * D_lam * Qᵀ) *ᵥ z) =
            dotProduct z z - dotProduct z ((Q * D_lam * Qᵀ) *ᵥ z) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        have hzz : dotProduct z z = dotProduct w w := by
          dsimp [w]
          have h2 : dotProduct (Qᵀ *ᵥ z) (Qᵀ *ᵥ z) = dotProduct z ((Q * Qᵀ) *ᵥ z) := by
            symm
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            have hq : z ᵥ* Q = Qᵀ *ᵥ z := by
              rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
            rw [hq]
          rw [h2, hQQT, Matrix.one_mulVec]
        have hq : dotProduct z ((Q * D_lam * Qᵀ) *ᵥ z) = dotProduct w (D_lam *ᵥ w) :=
          dotProduct_conj_mulVec Q D_lam z
        rw [h1, hzz, hq]
        simp only [dotProduct, D_lam, Matrix.mulVec_diagonal, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hw]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (by linarith [(hlam i).2])
    have hsub : dotProduct y ((1 - A₀) *ᵥ y) -
        dotProduct y (((1 - Pi_star) * (1 - A₀) * (1 - Pi_star)) *ᵥ y) =
        dotProduct y ((Pi_star * (1 - A₀) * Pi_star) *ᵥ y) := by
      rw [← dotProduct_sub, ← Matrix.sub_mulVec, hdiff]
    linarith
  exact ⟨hPi_star_proj, hPi_star_trace, hPi_star_val, hPi_star_nonpos, hopt, hpointwise⟩

/-! ## Pillar 5: Theorem 8(2) — Causal Online Spectral Coreset Loewner Dominance -/

/-- Target statement for Theorem 8(2) (Commuting Orthogonal Projection Loewner Dominance). -/
def Theorem8_2_CommutingProjLoewner : Prop :=
  ∀ {n : ℕ} (D PiU : Matrix (Fin n) (Fin n) ℝ),
    IsPSD D → IsOrthProj PiU → PiU * D = D * PiU →
    LoewnerLE ((1 - PiU) * D * (1 - PiU)) D

theorem theorem8_2_commuting_proj_loewner : Theorem8_2_CommutingProjLoewner := by
  intro n D PiU hD hPiU hcomm
  unfold LoewnerLE IsPSD
  have hdiff : D - (1 - PiU) * D * (1 - PiU) = PiU * D * PiU := by
    have h3 : D * PiU * PiU = D * PiU := by rw [Matrix.mul_assoc, hPiU.2]
    calc
      D - (1 - PiU) * D * (1 - PiU)
          = D - (D - PiU * D - (D * PiU - PiU * D * PiU)) := by
            simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
      _ = PiU * D + D * PiU - PiU * D * PiU := by abel
      _ = D * PiU + D * PiU - D * PiU * PiU := by rw [hcomm]
      _ = D * PiU := by rw [h3]; abel
      _ = D * PiU * PiU := h3.symm
      _ = PiU * D * PiU := by rw [hcomm]
  rw [hdiff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, hPiU.1, hD.1, Matrix.mul_assoc]
  · intro x
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_symm hPiU.1]
    exact hD.2 (PiU *ᵥ x)

/-- Target statement for Theorem 8(2) (Rank-1 Unit Eigenvector Loewner Dominance). -/
def Theorem8_2_EigenvectorLoewner : Prop :=
  ∀ {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (μ : ℝ),
    IsPSD D → IsUnitVec u → D *ᵥ u = μ • u →
    let Piu := rankOneProj u
    IsOrthProj Piu ∧ Piu * D = D * Piu ∧ LoewnerLE ((1 - Piu) * D * (1 - Piu)) D

theorem theorem8_2_eigenvector_loewner : Theorem8_2_EigenvectorLoewner := by
  intro n D u μ hD hu heig
  dsimp only
  set Piu : Matrix (Fin n) (Fin n) ℝ := rankOneProj u
  have hPiu : IsOrthProj Piu := rankOneProj_isOrthProj hu
  have hcomm : Piu * D = D * Piu := by
    have hright : D * Piu = μ • Piu := by
      ext i j
      have hi := congr_fun heig i
      simp only [Matrix.mul_apply, Piu, rankOneProj, Matrix.vecMulVec_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, Pi.smul_apply] at hi ⊢
      calc
        ∑ k : Fin n, D i k * (u k * u j) = (∑ k : Fin n, D i k * u k) * u j := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = (μ * u i) * u j := by rw [hi]
        _ = μ * (u i * u j) := by ring
    have hleft : Piu * D = μ • Piu := by
      have h := congr_arg Matrix.transpose hright
      rw [Matrix.transpose_mul, Matrix.transpose_smul, hD.1, hPiu.1] at h
      exact h
    rw [hleft, hright]
  exact ⟨hPiu, hcomm, theorem8_2_commuting_proj_loewner D Piu hD hPiu hcomm⟩

/-- Target statement for Theorem 8(2) (Loewner Congruence & PSD Trace Monotonicity). -/
def Theorem8_2_LoewnerTraceMonotonicity : Prop :=
  (∀ {n : ℕ} (P A B : Matrix (Fin n) (Fin n) ℝ),
      LoewnerLE A B → LoewnerLE (Pᵀ * A * P) (Pᵀ * B * P)) ∧
  (∀ {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ),
      IsPSD M → LoewnerLE A B → (M * A).trace ≤ (M * B).trace)

theorem theorem8_2_loewner_trace_monotonicity : Theorem8_2_LoewnerTraceMonotonicity := by
  constructor
  · intro n P A B hAB
    unfold LoewnerLE IsPSD at hAB ⊢
    have hsub : Pᵀ * B * P - Pᵀ * A * P = Pᵀ * (B - A) * P := by
      rw [mul_sub, sub_mul]
    rw [hsub]
    refine ⟨?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAB.1,
        Matrix.mul_assoc]
    · intro x
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have h1 : x ᵥ* Pᵀ = P *ᵥ x := Matrix.vecMul_transpose P x
      rw [h1]
      exact hAB.2 (P *ᵥ x)
  · intro n M A B hM hAB
    obtain ⟨Q, lam, hQTQ, _, hMeq⟩ := exists_orth_diag M hM.1
    let q : Fin n → Fin n → ℝ := fun a i => Q i a
    have hlam_nonneg : ∀ a : Fin n, 0 ≤ lam a := by
      intro a
      have hq_nonneg := hM.2 (q a)
      have hval : dotProduct (q a) (M *ᵥ q a) = lam a := by
        rw [hMeq, dotProduct_conj_mulVec]
        have hqT : Qᵀ *ᵥ q a = Pi.single a (1 : ℝ) := by
          ext b
          have hba := congr_fun (congr_fun hQTQ b) a
          simpa [q, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
            Pi.single_apply, eq_comm] using hba
        rw [hqT]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      linarith
    have hM_sum : M = ∑ a : Fin n, lam a • rankOneProj (q a) := by
      rw [hMeq]
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.sum_apply,
        Matrix.smul_apply, rankOneProj, Matrix.vecMulVec_apply, smul_eq_mul, q]
      trans ∑ a : Fin n, Q i a * lam a * Q j a
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hka; simp [hka]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · refine Finset.sum_congr rfl fun a _ => by ring
    have hdiff_nonneg : 0 ≤ (M * (B - A)).trace := by
      rw [hM_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_nonneg fun a _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_rankOneProj_mul]
      exact mul_nonneg (hlam_nonneg a) (hAB.2 (q a))
    rw [mul_sub, Matrix.trace_sub] at hdiff_nonneg
    linarith

end H19_04

-- Public target comparisons and axiom reports.
example : H19_04.Prop1_2_MasterReplayIdentity := H19_04.prop1_2_master_replay_identity
#print axioms H19_04.prop1_2_master_replay_identity
example : H19_04.Prop1_2_Rank1VarianceIdentity := H19_04.prop1_2_rank1_variance_identity
#print axioms H19_04.prop1_2_rank1_variance_identity
example : H19_04.Theorem1_ExplicitHarmfulWitness := H19_04.theorem1_explicit_harmful_witness
#print axioms H19_04.theorem1_explicit_harmful_witness
example : H19_04.Theorem1_ExactT2IFF := H19_04.theorem1_exact_t2_iff
#print axioms H19_04.theorem1_exact_t2_iff
example : H19_04.Theorem2_GloballyOptimalCoreset := H19_04.theorem2_globally_optimal_coreset
#print axioms H19_04.theorem2_globally_optimal_coreset
example : H19_04.Theorem5_MultitaskMasterFormula := H19_04.theorem5_multitask_master_formula
#print axioms H19_04.theorem5_multitask_master_formula
example : H19_04.Theorem5_SpectralDecomposition := H19_04.theorem5_spectral_decomposition
#print axioms H19_04.theorem5_spectral_decomposition
example : H19_04.Theorem5_UniversalRank1Reduction := H19_04.theorem5_universal_rank1_reduction
#print axioms H19_04.theorem5_universal_rank1_reduction
example : H19_04.Theorem8_2_CommutingProjLoewner := H19_04.theorem8_2_commuting_proj_loewner
#print axioms H19_04.theorem8_2_commuting_proj_loewner
example : H19_04.Theorem8_2_EigenvectorLoewner := H19_04.theorem8_2_eigenvector_loewner
#print axioms H19_04.theorem8_2_eigenvector_loewner
example : H19_04.Theorem8_2_LoewnerTraceMonotonicity := H19_04.theorem8_2_loewner_trace_monotonicity
#print axioms H19_04.theorem8_2_loewner_trace_monotonicity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
set_option autoImplicit false

namespace FrontierRL.Coordinates

open scoped Matrix
noncomputable section

def signature {I A : Type} (d : A → I → ℝ) (i : I) : A → ℝ := fun a => d a i

abbrev BlockKey {I A : Type} (d : A → I → ℝ) : Type :=
  Set.range (signature d) × Bool

def bit (b : Bool) : ℝ := if b then 1 else 0

def jointSpace {I A : Type} [Fintype I] [DecidableEq I]
    (d : A → I → ℝ) (x : A → ℝ) : Submodule ℝ (EuclideanSpace ℝ I) :=
  ⨅ a, LinearMap.ker ((Matrix.diagonal (d a)).toEuclideanLin - x a • LinearMap.id)

def jointBlock {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ) (key : BlockKey d) :
    Submodule ℝ (EuclideanSpace ℝ I) :=
  LinearMap.ker (P.toEuclideanLin - bit key.2 • LinearMap.id) ⊓
    jointSpace d key.1.val

abbrev BlockIndex {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ) : Type :=
  Σ key : BlockKey d, Fin (Module.finrank ℝ (jointBlock P d key))

def indexedAdaptedBasis : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ),
    P.transpose = P → P * P = P →
    (∀ a, P * Matrix.diagonal (d a) = Matrix.diagonal (d a) * P) →
    ∃ (B : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (index : I ≃ BlockIndex P d),
      ∀ j, B j ∈ jointBlock P d (index j).1

def adaptedBasis : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ),
    P.transpose = P → P * P = P →
    (∀ a, P * Matrix.diagonal (d a) = Matrix.diagonal (d a) * P) →
    ∃ (B : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (key : I → BlockKey d),
      ∀ j, B j ∈ jointBlock P d (key j)

def conjugate {I : Type} [Fintype I] (U M : Matrix I I ℝ) : Matrix I I ℝ :=
  U.transpose * M * U

def adaptedCoordinates : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ),
    P.transpose = P → P * P = P →
    (∀ a, P * Matrix.diagonal (d a) = Matrix.diagonal (d a) * P) →
    ∃ (U : Matrix I I ℝ) (key : I → BlockKey d),
      U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
      conjugate U P = Matrix.diagonal (fun j => bit (key j).2) ∧
      ∀ a, conjugate U (Matrix.diagonal (d a)) = Matrix.diagonal (fun j => (key j).1.val a)

def indexedAdaptedCoordinates : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ),
    P.transpose = P → P * P = P →
    (∀ a, P * Matrix.diagonal (d a) = Matrix.diagonal (d a) * P) →
    ∃ (U : Matrix I I ℝ) (index : I ≃ BlockIndex P d),
      U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
      conjugate U P = Matrix.diagonal (fun j => bit (index j).1.2) ∧
      ∀ a, conjugate U (Matrix.diagonal (d a)) = Matrix.diagonal (fun j => (index j).1.1.val a)

def margin {A : Type} [Fintype A] (x y : A → ℝ) : ℝ := ∑ a, x a * (x a - y a)

def score {I A : Type} [Fintype I] [Fintype A]
    (T : A → Matrix I I ℝ) (P : Matrix I I ℝ) : ℝ :=
  ∑ a, Matrix.trace (P * T a * P * T a)

def fixedTraceLocalMaximum {I A : Type} [Fintype I] [Fintype A]
    (T : A → Matrix I I ℝ) (P : Matrix I I ℝ) : Prop :=
  ∃ r > 0, ∀ Q : Matrix I I ℝ, Q.transpose = Q → Q * Q = Q →
    Q.trace = P.trace → (∀ j l, |Q j l - P j l| < r) → score T Q ≤ score T P

def originalIndexedCoordinates : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, conjugate O (T a) = Matrix.diagonal (d a)) →
    P.transpose = P → P * P = P → (∀ a, P * T a = T a * P) →
    ∃ (U : Matrix I I ℝ) (index : I ≃ BlockIndex (conjugate O P) d),
      U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
      conjugate U P = Matrix.diagonal (fun j => bit (index j).1.2) ∧
      ∀ a, conjugate U (T a) = Matrix.diagonal (fun j => (index j).1.1.val a)

def originalAdaptedCoordinates : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, conjugate O (T a) = Matrix.diagonal (d a)) →
    P.transpose = P → P * P = P → (∀ a, P * T a = T a * P) →
    ∃ (U : Matrix I I ℝ) (key : I → BlockKey d),
      U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
      conjugate U P = Matrix.diagonal (fun j => bit (key j).2) ∧
      ∀ a, conjugate U (T a) = Matrix.diagonal (fun j => (key j).1.val a)

end
end FrontierRL.Coordinates

namespace FrontierRL.Coordinates

open scoped Matrix
open Set Finset
noncomputable section

private theorem blockMembership {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ) (key : BlockKey d) (v : EuclideanSpace ℝ I) :
    v ∈ jointBlock P d key ↔
      P.toEuclideanLin v = bit key.2 • v ∧
        ∀ a, (Matrix.diagonal (d a)).toEuclideanLin v = key.1.val a • v := by
  simp only [jointBlock, jointSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

private theorem euclideanProduct {I : Type} [Fintype I] [DecidableEq I]
    (M N : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    M.toEuclideanLin (N.toEuclideanLin v) = (M * N).toEuclideanLin v := by
  simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

private theorem symmetricEuclidean {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (sym : M.transpose = M) (x y : EuclideanSpace ℝ I) :
    inner ℝ (M.toEuclideanLin x) y = inner ℝ x (M.toEuclideanLin y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanLin_apply,
    star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sym]

private theorem distinctEigenOrthogonality {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (sym : M.transpose = M) (x y : EuclideanSpace ℝ I)
    (a b : ℝ) (hx : M.toEuclideanLin x = a • x) (hy : M.toEuclideanLin y = b • y)
    (different : a ≠ b) : inner ℝ x y = 0 := by
  have h := symmetricEuclidean M sym x y
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right] at h
  have zero : (a - b) * inner ℝ x y = 0 := by nlinarith only [h]
  exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr different)

theorem checkedBlocksOrthogonal {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ) (sym : P.transpose = P) :
    OrthogonalFamily ℝ (fun k => jointBlock P d k) fun k =>
      (jointBlock P d k).subtypeₗᵢ := by
  intro k l different x y
  have hx := (blockMembership P d k x.val).mp x.property
  have hy := (blockMembership P d l y.val).mp y.property
  change inner ℝ x.val y.val = 0
  by_cases h : k.1 = l.1
  · have bitsDifferent : k.2 ≠ l.2 := fun eq => different (Prod.ext h eq)
    have valuesDifferent : bit k.2 ≠ bit l.2 := by
      cases hK : k.2 <;> cases hL : l.2 <;> simp [bit, hK, hL] at bitsDifferent ⊢
    exact distinctEigenOrthogonality P sym _ _ _ _ hx.1 hy.1 valuesDifferent
  · have signatureDifferent : k.1.val ≠ l.1.val := fun eq => h (Subtype.ext eq)
    obtain ⟨a, ha⟩ := Function.ne_iff.mp signatureDifferent
    exact distinctEigenOrthogonality (Matrix.diagonal (d a)) (by simp)
      _ _ _ _ (hx.2 a) (hy.2 a) ha

private theorem coordinateEigenvector {I A : Type} [Fintype I] [DecidableEq I]
    (d : A → I → ℝ) (a : A) (i : I) :
    (Matrix.diagonal (d a)).toEuclideanLin (EuclideanSpace.basisFun I ℝ i) =
      d a i • EuclideanSpace.basisFun I ℝ i := by
  rw [EuclideanSpace.basisFun_apply, Matrix.toEuclideanLin_apply, EuclideanSpace.ofLp_single,
    Matrix.diagonal_mulVec_single, mul_one]
  apply WithLp.ofLp_injective
  simp only [WithLp.ofLp_toLp, WithLp.ofLp_smul, EuclideanSpace.ofLp_single]
  ext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

private theorem jointMembership {I A : Type} [Fintype I] [DecidableEq I]
    (d : A → I → ℝ) (x : A → ℝ) (v : EuclideanSpace ℝ I) :
    v ∈ jointSpace d x ↔ ∀ a, (Matrix.diagonal (d a)).toEuclideanLin v = x a • v := by
  simp only [jointSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

private theorem projectedComponents {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ) (x : Set.range (signature d))
    (idem : P * P = P)
    (commutes : ∀ a, P * Matrix.diagonal (d a) = Matrix.diagonal (d a) * P)
    (e : EuclideanSpace ℝ I) (inside : e ∈ jointSpace d x.val) :
    let u := P.toEuclideanLin e
    u ∈ jointBlock P d (x, true) ∧ e - u ∈ jointBlock P d (x, false) := by
  intro u
  let v := e - u
  have eEigen := (jointMembership d x.val e).mp inside
  have pU : P.toEuclideanLin u = u := by
    dsimp only [u]
    rw [euclideanProduct, idem]
  have pV : P.toEuclideanLin v = 0 := by
    dsimp only [v]
    rw [map_sub, pU]
    change u - u = 0
    exact sub_self u
  have dU (a : A) : (Matrix.diagonal (d a)).toEuclideanLin u = x.val a • u := by
    dsimp only [u]
    rw [euclideanProduct, ← commutes a, ← euclideanProduct, eEigen, map_smul]
  have dV (a : A) : (Matrix.diagonal (d a)).toEuclideanLin v = x.val a • v := by
    dsimp only [v]
    rw [map_sub, eEigen, dU, smul_sub]
  refine ⟨(blockMembership P d _ _).mpr ⟨by simpa [bit] using pU, dU⟩,
    (blockMembership P d _ _).mpr ⟨?_, dV⟩⟩
  change P.toEuclideanLin v = bit false • v
  rw [show bit false = 0 by rfl, zero_smul]
  exact pV

theorem checkedJointDimension {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ) (x : Set.range (signature d))
    (idem : P * P = P)
    (commutes : ∀ a, P * Matrix.diagonal (d a) = Matrix.diagonal (d a) * P) :
    Module.finrank ℝ (jointSpace d x.val) =
      Module.finrank ℝ (jointBlock P d (x, true)) + Module.finrank ℝ (jointBlock P d (x, false)) := by
  have jointSum : jointBlock P d (x, true) ⊔ jointBlock P d (x, false) =
      jointSpace d x.val := by
    apply le_antisymm (sup_le inf_le_right inf_le_right)
    intro v hv
    obtain ⟨hRetained, hOmitted⟩ := projectedComponents P d x idem commutes v hv
    exact Submodule.mem_sup.mpr
      ⟨P.toEuclideanLin v, hRetained, v - P.toEuclideanLin v, hOmitted, by abel⟩
  have overlap : jointBlock P d (x, true) ⊓ jointBlock P d (x, false) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v h
    have retained := ((blockMembership P d _ _).mp h.1).1
    have omitted := ((blockMembership P d _ _).mp h.2).1
    simp only [bit, Bool.false_eq_true, ↓reduceIte, one_smul, zero_smul] at retained omitted
    exact retained.symm.trans omitted
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, jointSum, overlap, finrank_bot, add_zero]

theorem checkedBlocksSpan {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ)
    (idem : P * P = P)
    (commutes : ∀ a, P * Matrix.diagonal (d a) = Matrix.diagonal (d a) * P) :
    (⨆ key, jointBlock P d key) = ⊤ := by
  let B := (EuclideanSpace.basisFun I ℝ).toBasis
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let e := EuclideanSpace.basisFun I ℝ i
  let u := P.toEuclideanLin e
  let v := e - u
  let tag : Set.range (signature d) := ⟨signature d i, i, rfl⟩
  have eIn : e ∈ jointSpace d tag.val :=
    (jointMembership d tag.val e).mpr fun a => coordinateEigenvector d a i
  obtain ⟨belongsU, belongsV⟩ := projectedComponents P d tag idem commutes e eIn
  change e ∈ ⨆ key, jointBlock P d key
  have split : e = u + v := by dsimp only [v]; abel
  rw [split]
  exact Submodule.add_mem _ (le_iSup (jointBlock P d) (tag, true) belongsU)
    (le_iSup (jointBlock P d) (tag, false) belongsV)

theorem checkedIndexedBasis : indexedAdaptedBasis := by
  intro I A _ _ P d sym idem commutes
  classical
  letI : Fintype (Set.range (signature d)) := (Set.finite_range (signature d)).fintype
  have orthogonal := checkedBlocksOrthogonal P d sym
  have internal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    orthogonal.independent (checkedBlocksSpan P d idem commutes)
  let blockBasis (k : BlockKey d) := stdOrthonormalBasis ℝ (jointBlock P d k)
  let collected : OrthonormalBasis (BlockIndex P d) ℝ (EuclideanSpace ℝ I) :=
    internal.collectedOrthonormalBasis orthogonal blockBasis
  have dimension : Module.finrank ℝ (EuclideanSpace ℝ I) = Fintype.card I :=
    finrank_euclideanSpace
  have card : Fintype.card (BlockIndex P d) = Fintype.card I :=
    (Module.finrank_eq_card_basis collected.toBasis).symm.trans dimension
  let e := Fintype.equivOfCardEq card
  refine ⟨collected.reindex e, e.symm, ?_⟩
  intro j
  simpa only [collected, OrthonormalBasis.reindex_apply] using
    internal.collectedOrthonormalBasis_mem orthogonal blockBasis (e.symm j)

theorem checkedAdaptedBasis : adaptedBasis := by
  intro I A _ _ P d sym idem commutes
  obtain ⟨B, e, member⟩ := checkedIndexedBasis P d sym idem commutes
  exact ⟨B, (fun j => (e j).1), member⟩

end
end FrontierRL.Coordinates

namespace FrontierRL.Coordinates

open scoped Matrix
noncomputable section

private theorem conjugateFromColumns {I : Type} [Fintype I] [DecidableEq I]
    (U M : Matrix I I ℝ) (σ : I → ℝ) (orth : U.transpose * U = 1)
    (columns : ∀ j, M *ᵥ U.col j = σ j • U.col j) :
    conjugate U M = Matrix.diagonal σ := by
  have columnEquality : M * U = U * Matrix.diagonal σ := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (M *ᵥ U.col j) i = U i j * σ j
    rw [columns]
    exact mul_comm _ _
  rw [conjugate, Matrix.mul_assoc, columnEquality, ← Matrix.mul_assoc, orth, Matrix.one_mul]

private theorem coordinatesForBasis {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ)
    (B : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (key : I → BlockKey d)
    (member : ∀ j, B j ∈ jointBlock P d (key j)) :
    ∃ U : Matrix I I ℝ, U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
      conjugate U P = Matrix.diagonal (fun j => bit (key j).2) ∧
      ∀ a, conjugate U (Matrix.diagonal (d a)) = Matrix.diagonal (fun j => (key j).1.val a) := by
  let E := EuclideanSpace.basisFun I ℝ
  let U := E.toBasis.toMatrix B.toBasis
  have leftOrth : U.transpose * U = 1 := by
    simpa only [U, Matrix.conjTranspose_eq_transpose_of_trivial] using
      E.toMatrix_orthonormalBasis_conjTranspose_mul_self B
  have rightOrth : U * U.transpose = 1 := by
    simpa only [U, Matrix.conjTranspose_eq_transpose_of_trivial] using
      E.toMatrix_orthonormalBasis_self_mul_conjTranspose B
  have col (j : I) : U.col j = WithLp.ofLp (B j) := rfl
  refine ⟨U, leftOrth, rightOrth, ?_, ?_⟩
  · apply conjugateFromColumns U P _ leftOrth
    intro j
    have eigen := ((blockMembership P d _ _).mp (member j)).1
    simpa only [col, Matrix.ofLp_toEuclideanLin_apply, WithLp.ofLp_smul] using
      congrArg WithLp.ofLp eigen
  · intro a
    apply conjugateFromColumns U (Matrix.diagonal (d a)) _ leftOrth
    intro j
    have eigen := ((blockMembership P d _ _).mp (member j)).2 a
    simpa only [col, Matrix.ofLp_toEuclideanLin_apply, WithLp.ofLp_smul] using
      congrArg WithLp.ofLp eigen

theorem checkedIndexedCoordinates : indexedAdaptedCoordinates := by
  intro I A _ _ P d sym idem commutes
  obtain ⟨B, index, member⟩ := checkedIndexedBasis P d sym idem commutes
  obtain ⟨U, hLeft, hRight, hP, hT⟩ := coordinatesForBasis P d B (fun j => (index j).1) member
  exact ⟨U, index, hLeft, hRight, hP, hT⟩

theorem checkedAdaptedCoordinates : adaptedCoordinates := by
  intro I A _ _ P d sym idem commutes
  obtain ⟨U, index, hLeft, hRight, hP, hT⟩ := checkedIndexedCoordinates P d sym idem commutes
  exact ⟨U, (fun j => (index j).1), hLeft, hRight, hP, hT⟩

end
end FrontierRL.Coordinates

namespace FrontierRL.Coordinates

open Set Filter Topology
noncomputable section

private theorem conjugateProduct {I : Type} [Fintype I] [DecidableEq I]
    (U M N : Matrix I I ℝ) (orth : U * U.transpose = 1) :
    conjugate U (M * N) = conjugate U M * conjugate U N := by
  symm
  calc
    _ = U.transpose * M * (U * U.transpose) * N * U := by
      simp only [conjugate, Matrix.mul_assoc]
    _ = _ := by rw [orth, Matrix.mul_one]; simp only [conjugate, Matrix.mul_assoc]

private theorem conjugateTranspose {I : Type} [Fintype I] (U M : Matrix I I ℝ) :
    (conjugate U M).transpose = conjugate U M.transpose := by
  simp only [conjugate, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private theorem conjugateTrace {I : Type} [Fintype I] [DecidableEq I]
    (U M : Matrix I I ℝ) (orth : U * U.transpose = 1) :
    (conjugate U M).trace = M.trace := by
  rw [conjugate, Matrix.trace_mul_cycle, orth, Matrix.one_mul]

private theorem conjugateInverse {I : Type} [Fintype I] [DecidableEq I]
    (U M : Matrix I I ℝ) (orth : U * U.transpose = 1) :
    conjugate U.transpose (conjugate U M) = M := by
  calc
    _ = (U * U.transpose) * M * (U * U.transpose) := by
      simp only [conjugate, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = _ := by rw [orth, Matrix.one_mul, Matrix.mul_one]

private theorem conjugateCompose {I : Type} [Fintype I]
    (O U M : Matrix I I ℝ) : conjugate U (conjugate O M) = conjugate (O * U) M := by
  simp only [conjugate, Matrix.transpose_mul, Matrix.mul_assoc]

theorem checkedOriginalIndexedCoordinates : originalIndexedCoordinates := by
  intro I A _ _ T P O d oLeft oRight known pSym pIdem commute
  have sym : (conjugate O P).transpose = conjugate O P := by rw [conjugateTranspose, pSym]
  have idem : conjugate O P * conjugate O P = conjugate O P := by
    rw [← conjugateProduct O _ _ oRight, pIdem]
  have commutes (a : A) :
      conjugate O P * Matrix.diagonal (d a) = Matrix.diagonal (d a) * conjugate O P := by
    rw [← known a, ← conjugateProduct O _ _ oRight, ← conjugateProduct O _ _ oRight, commute a]
  obtain ⟨U, index, left, right, project, actions⟩ :=
    checkedIndexedCoordinates (conjugate O P) d sym idem commutes
  refine ⟨O * U, index, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc U.transpose, ← Matrix.mul_assoc O.transpose,
      oLeft, Matrix.one_mul, left]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc O, ← Matrix.mul_assoc U, right,
      Matrix.one_mul, oRight]
  · exact (conjugateCompose O U P).symm.trans project
  · intro a
    rw [← conjugateCompose, known a]
    exact actions a

theorem checkedOriginalAdaptedCoordinates : originalAdaptedCoordinates := by
  intro I A _ _ T P O d oLeft oRight known pSym pIdem commute
  obtain ⟨U, index, left, right, project, actions⟩ :=
    checkedOriginalIndexedCoordinates T P O d oLeft oRight known pSym pIdem commute
  exact ⟨U, (fun j => (index j).1), left, right, project, actions⟩

theorem checkedScoreTransfer {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (U P : Matrix I I ℝ) (orth : U * U.transpose = 1) :
    score (fun a => conjugate U (T a)) (conjugate U P) = score T P := by
  unfold score
  apply Finset.sum_congr rfl
  intro a _
  change (conjugate U P * conjugate U (T a) * conjugate U P * conjugate U (T a)).trace = _
  simp_rw [← conjugateProduct U _ _ orth]
  exact conjugateTrace U _ orth

private theorem coordinateNeighborhood {I : Type} [Fintype I]
    (P : Matrix I I ℝ) (f : Matrix I I ℝ → Prop) :
    (∀ᶠ Q in 𝓝 P, f Q) ↔ ∃ r > 0, ∀ Q, (∀ j l, |Q j l - P j l| < r) → f Q := by
  let g : I → I → ℝ := fun i j => P i j
  let S : Set (I → I → ℝ) := {Q | f Q}
  constructor
  · intro h
    have hs : S ∈ 𝓝 g := h
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨r, hr, fun Q near => hsub ?_⟩
    change dist (fun i j => Q i j) g < r
    exact (dist_pi_lt_iff hr).mpr fun i => (dist_pi_lt_iff hr).mpr fun j => by
      rw [Real.dist_eq]; exact near i j
  · rintro ⟨r, hr, inside⟩
    have ball : Metric.ball g r ∈ 𝓝 g := Metric.ball_mem_nhds g hr
    change S ∈ 𝓝 g
    exact Filter.mem_of_superset ball fun Q near => inside Q fun j l => by
      have bound := (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp near) j
      simpa only [Real.dist_eq, g] using (dist_pi_lt_iff hr).mp bound l

private theorem localMaximumEventually {I A : Type} [Fintype I] [Fintype A]
    (T : A → Matrix I I ℝ) (P : Matrix I I ℝ) :
    fixedTraceLocalMaximum T P ↔
      ∀ᶠ Q in 𝓝 P, Q.transpose = Q → Q * Q = Q → Q.trace = P.trace → score T Q ≤ score T P := by
  rw [coordinateNeighborhood]
  constructor
  · rintro ⟨r, hr, cmp⟩
    exact ⟨r, hr, fun Q near sym idem traceEq => cmp Q sym idem traceEq near⟩
  · rintro ⟨r, hr, cmp⟩
    exact ⟨r, hr, fun Q sym idem traceEq near => cmp Q near sym idem traceEq⟩

private theorem conjugateContinuous {I : Type} [Fintype I] (U : Matrix I I ℝ) :
    Continuous (conjugate U) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

private theorem maximumTransferForward {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (U P : Matrix I I ℝ)
    (leftOrth : U.transpose * U = 1) (rightOrth : U * U.transpose = 1)
    (localMax : fixedTraceLocalMaximum T P) :
    fixedTraceLocalMaximum (fun a => conjugate U (T a)) (conjugate U P) := by
  have leftReverse : U.transpose * U.transpose.transpose = 1 := by
    simpa only [Matrix.transpose_transpose] using leftOrth
  apply (localMaximumEventually _ _).mpr
  have tend : Tendsto (conjugate U.transpose) (𝓝 (conjugate U P)) (𝓝 P) := by
    simpa only [conjugateInverse U P rightOrth] using
      ((conjugateContinuous (U.transpose)).continuousAt (x := conjugate U P)).tendsto
  filter_upwards [tend.eventually ((localMaximumEventually T P).mp localMax)] with Q hQ
  intro sym idem traceEq
  have symOld : (conjugate U.transpose Q).transpose = conjugate U.transpose Q := by
    rw [conjugateTranspose, sym]
  have idemOld : conjugate U.transpose Q * conjugate U.transpose Q = conjugate U.transpose Q := by
    rw [← conjugateProduct U.transpose _ _ leftReverse, idem]
  have traceOld : (conjugate U.transpose Q).trace = P.trace :=
    (conjugateTrace U.transpose Q leftReverse).trans (traceEq.trans (conjugateTrace U P rightOrth))
  have maximum := hQ symOld idemOld traceOld
  have leftEq := checkedScoreTransfer T U (conjugate U.transpose Q) rightOrth
  rw [show conjugate U (conjugate U.transpose Q) = Q by
    simpa only [Matrix.transpose_transpose] using conjugateInverse U.transpose Q leftReverse] at leftEq
  rw [leftEq, checkedScoreTransfer T U P rightOrth]
  exact maximum

theorem checkedMaximumTransfer {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (U P : Matrix I I ℝ)
    (leftOrth : U.transpose * U = 1) (rightOrth : U * U.transpose = 1) :
    fixedTraceLocalMaximum T P ↔
      fixedTraceLocalMaximum (fun a => conjugate U (T a)) (conjugate U P) := by
  refine ⟨maximumTransferForward T U P leftOrth rightOrth, ?_⟩
  intro h
  have backward := maximumTransferForward
    (fun a => conjugate U (T a)) U.transpose (conjugate U P)
      (by simpa only [Matrix.transpose_transpose] using rightOrth)
      (by simpa only [Matrix.transpose_transpose] using leftOrth) h
  simpa only [conjugateInverse U _ rightOrth] using backward

theorem checkedAdaptedMaximum {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ)
    (oLeft : O.transpose * O = 1) (oRight : O * O.transpose = 1)
    (known : ∀ a, conjugate O (T a) = Matrix.diagonal (d a))
    (pSym : P.transpose = P) (pIdem : P * P = P) (commute : ∀ a, P * T a = T a * P) :
    ∃ (U : Matrix I I ℝ) (key : I → BlockKey d),
      U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
      conjugate U P = Matrix.diagonal (fun j => bit (key j).2) ∧
      (∀ a, conjugate U (T a) = Matrix.diagonal (fun j => (key j).1.val a)) ∧
      (fixedTraceLocalMaximum T P ↔ fixedTraceLocalMaximum
        (fun a => Matrix.diagonal (fun j => (key j).1.val a))
        (Matrix.diagonal (fun j => bit (key j).2))) := by
  obtain ⟨U, key, left, right, proj, action⟩ :=
    checkedOriginalAdaptedCoordinates T P O d oLeft oRight known pSym pIdem commute
  exact ⟨U, key, left, right, proj, action, by
    simpa only [proj, action] using checkedMaximumTransfer T U P left right⟩

end
end FrontierRL.Coordinates

namespace FrontierRL.Coordinates

noncomputable section

theorem checkedBlockPresence {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ)
    (index : I ≃ BlockIndex P d) (key : BlockKey d) :
    (∃ j, (index j).1 = key) ↔ 0 < Module.finrank ℝ (jointBlock P d key) := by
  constructor
  · rintro ⟨j, hj⟩
    have positive : 0 < Module.finrank ℝ (jointBlock P d (index j).1) :=
      Nat.zero_lt_of_lt (index j).2.isLt
    rw [hj] at positive
    exact positive
  · intro positive
    let column : BlockIndex P d := ⟨key, ⟨0, positive⟩⟩
    exact ⟨index.symm column, by simp [column]⟩

theorem checkedPairTestTransfer {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (P : Matrix I I ℝ) (d : A → I → ℝ) (index : I ≃ BlockIndex P d) :
    (∀ i j, bit (index i).1.2 = 1 → bit (index j).1.2 = 0 →
      (index i).1.1.val ≠ (index j).1.1.val →
      0 < margin (index i).1.1.val (index j).1.1.val) ↔
    (∀ x y : Set.range (signature d),
      0 < Module.finrank ℝ (jointBlock P d (x, true)) →
      0 < Module.finrank ℝ (jointBlock P d (y, false)) →
      x ≠ y → 0 < margin x.val y.val) := by
  constructor
  · intro coordinate x y retained omitted different
    obtain ⟨i, hi⟩ := (checkedBlockPresence P d index (x, true)).mpr retained
    obtain ⟨j, hj⟩ := (checkedBlockPresence P d index (y, false)).mpr omitted
    have distinctValues : x.val ≠ y.val := fun h => different (Subtype.ext h)
    have h := coordinate i j (by rw [hi]; simp [bit]) (by rw [hj]; simp [bit])
      (by rw [hi, hj]; exact distinctValues)
    simpa only [hi, hj] using h
  · intro blocks i j retained omitted different
    let x := (index i).1.1
    let y := (index j).1.1
    have hi : (index i).1.2 = true := by
      cases h : (index i).1.2 <;> simp [bit, h] at retained ⊢
    have hj : (index j).1.2 = false := by
      cases h : (index j).1.2 <;> simp [bit, h] at omitted ⊢
    exact blocks x y ((checkedBlockPresence P d index _).mp ⟨i, Prod.ext rfl hi⟩)
      ((checkedBlockPresence P d index _).mp ⟨j, Prod.ext rfl hj⟩)
      (fun eq => different (congrArg Subtype.val eq))

end
end FrontierRL.Coordinates

set_option autoImplicit false

namespace FrontierRL.Invariant

open Finset
noncomputable section

def slopeEnergy {A : Type} [Fintype A] (x b : A → ℝ) : ℝ :=
  ∑ a, (x a - b a) ^ 2

def crossEnergy {A K : Type} [Fintype A] [Fintype K] (c : A → K → ℝ) : ℝ :=
  ∑ a, ∑ k, c a k ^ 2

def compressionScore {A K : Type} [Fintype A] [Fintype K]
    (x b : A → ℝ) (c : A → K → ℝ) (t : ℝ) : ℝ :=
  (∑ a, (t * x a + (1 - t) * b a) ^ 2) + 2 * (1 - t) * crossEnergy c

-- A local maximum relative to the open interval where the rotated frame is defined.
def InteriorMax (score : ℝ → ℝ) (p : ℝ) : Prop :=
  0 < p ∧ p < 1 ∧
    ∃ radius > 0, ∀ t, 0 < t → t < 1 → |t - p| < radius → score t ≤ score p

def compressionNecessity : Prop :=
  ∀ {A K : Type} [Fintype A] [Fintype K]
    (x b : A → ℝ) (c : A → K → ℝ) (p : ℝ),
    InteriorMax (compressionScore x b c) p →
    (∀ a, b a = x a) ∧ (∀ a k, c a k = 0)

-- The coordinate axis i is an eigenvector of every operator in this chart.
def diagonalForm {I : Type} [Fintype I] (d left right : I → ℝ) : ℝ :=
  ∑ j, left j * d j * right j

def mixedColumn {I : Type} [DecidableEq I] (i : I) (α β : ℝ) (v : I → ℝ) (j : I) : ℝ :=
  α * (if j = i then 1 else 0) + β * v j

-- The orthonormal frame construction supplies this joint representation;
-- the algebraic consequence below needs only the stated entry identities.
structure SplitFrame {I : Type} [Fintype I] [DecidableEq I] (K : Type) [Fintype K]
    (P : Matrix I I ℝ) (i : I) where
  α : ℝ
  β : ℝ
  v : I → ℝ
  w : K → I → ℝ
  normalized : α ^ 2 + β ^ 2 = 1
  axisV : v i = 0
  axisW : ∀ k, w k i = 0
  projectorEntries : ∀ j l,
    P j l = mixedColumn i α β v j * mixedColumn i α β v l + ∑ k, w k j * w k l

def diagonalNecessity : Prop :=
  ∀ {I A K : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype K]
    (P : Matrix I I ℝ) (d : A → I → ℝ),
    P.transpose = P → P * P = P →
    (∀ i, 0 < P i i → P i i < 1 →
      ∃ frame : SplitFrame K P i,
        InteriorMax
          (compressionScore (fun a => d a i)
            (fun a => diagonalForm (d a) frame.v frame.v)
            (fun a k => diagonalForm (d a) (frame.w k) frame.v))
          (frame.α ^ 2)) →
    ∀ a, P * Matrix.diagonal (d a) = Matrix.diagonal (d a) * P

def frameMatrix {I K : Type} (u : I → ℝ) (w : K → I → ℝ) : Matrix I (Option K) ℝ :=
  fun j k => k.elim (u j) (fun l => w l j)

def projectorScore {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (d : A → I → ℝ) (P : Matrix I I ℝ) : ℝ :=
  ∑ a, Matrix.trace (P * Matrix.diagonal (d a) * P * Matrix.diagonal (d a))

def fixedScore {I A K : Type} [Fintype I] [Fintype A] [Fintype K]
    (d : A → I → ℝ) (w : K → I → ℝ) : ℝ :=
  ∑ a, ∑ k, ∑ l, diagonalForm (d a) (w k) (w l) ^ 2

def exactScoreExpansion : Prop :=
  ∀ {I A K : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype K]
    (d : A → I → ℝ) (i : I) (α β t : ℝ) (v : I → ℝ) (w : K → I → ℝ),
    v i = 0 → (∀ k, w k i = 0) → α ^ 2 = t → β ^ 2 = 1 - t →
    let B := frameMatrix (mixedColumn i α β v) w
    projectorScore d (B * B.transpose) =
      compressionScore (fun a => d a i)
        (fun a => diagonalForm (d a) v v)
        (fun a k => diagonalForm (d a) (w k) v) t + fixedScore d w

-- Finite-coordinate neighborhood for the symmetric projectors of fixed trace.
def LocalProjectorMaximum {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (d : A → I → ℝ) (P : Matrix I I ℝ) : Prop :=
  ∃ radius > 0, ∀ Q : Matrix I I ℝ, Q.transpose = Q → Q * Q = Q →
    Q.trace = P.trace → (∀ j l, |Q j l - P j l| < radius) →
    projectorScore d Q ≤ projectorScore d P

structure OrthogonalSplit {I : Type} [Fintype I] [DecidableEq I] (K : Type)
    [Fintype K] [DecidableEq K] (P : Matrix I I ℝ) (i : I)
    extends SplitFrame K P i where
  αNonneg : 0 ≤ α
  βNonneg : 0 ≤ β
  vUnit : diagonalForm (fun _ => 1) v v = 1
  residualOrthogonal : ∀ k, diagonalForm (fun _ => 1) (w k) v = 0
  residualGram : ∀ k l, diagonalForm (fun _ => 1) (w k) (w l) = if k = l then 1 else 0

def localProjectorNecessity : Prop :=
  ∀ {I A K : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype K] [DecidableEq K]
    (P : Matrix I I ℝ) (d : A → I → ℝ),
    P.transpose = P → P * P = P →
    (∀ i, 0 < P i i → P i i < 1 → Nonempty (OrthogonalSplit K P i)) →
    LocalProjectorMaximum d P →
    ∀ a, P * Matrix.diagonal (d a) = Matrix.diagonal (d a) * P

def rotatedProjection {I K : Type} [Fintype K] [DecidableEq I] [Fintype I]
    {P : Matrix I I ℝ} {i : I} (frame : SplitFrame K P i) (t : ℝ) : Matrix I I ℝ :=
  let B := frameMatrix (mixedColumn i (Real.sqrt t) (Real.sqrt (1 - t)) frame.v) frame.w
  B * B.transpose

def unrestrictedLocalProjectorNecessity : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (P : Matrix I I ℝ) (d : A → I → ℝ),
    P.transpose = P → P * P = P → LocalProjectorMaximum d P →
    ∀ a, P * Matrix.diagonal (d a) = Matrix.diagonal (d a) * P

end
end FrontierRL.Invariant

namespace FrontierRL.Invariant

open Finset
noncomputable section

private theorem squareSumNonneg {I : Type} [Fintype I] (f : I → ℝ) :
    0 ≤ ∑ i, f i ^ 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg (f i)

private theorem squareSumZero {I : Type} [Fintype I] (f : I → ℝ)
    (h : (∑ i, f i ^ 2) = 0) (i : I) : f i = 0 := by
  have leSum : f i ^ 2 ≤ ∑ j, f j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (f j)) (Finset.mem_univ i)
  rw [h] at leSum
  exact sq_eq_zero_iff.mp (le_antisymm leSum (sq_nonneg (f i)))

private theorem centeredSquare (x b p r : ℝ) :
    ((p + r) * x + (1 - (p + r)) * b) ^ 2 +
      ((p - r) * x + (1 - (p - r)) * b) ^ 2 =
    2 * (p * x + (1 - p) * b) ^ 2 + (2 * r ^ 2) * (x - b) ^ 2 := by
  ring

private theorem scoreMidpoint {A K : Type} [Fintype A] [Fintype K]
    (x b : A → ℝ) (c : A → K → ℝ) (p r : ℝ) :
    compressionScore x b c (p + r) + compressionScore x b c (p - r) =
      2 * compressionScore x b c p + (2 * r ^ 2) * slopeEnergy x b := by
  unfold compressionScore slopeEnergy
  calc
    _ = (∑ a, (((p + r) * x a + (1 - (p + r)) * b a) ^ 2 +
                  ((p - r) * x a + (1 - (p - r)) * b a) ^ 2)) +
        4 * (1 - p) * crossEnergy c := by
      rw [Finset.sum_add_distrib]
      ring
    _ = _ := by
      simp_rw [centeredSquare]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

private theorem scoreWithEqualSlope {A K : Type} [Fintype A] [Fintype K]
    (x : A → ℝ) (c : A → K → ℝ) (t : ℝ) :
    compressionScore x x c t = (∑ a, x a ^ 2) + 2 * (1 - t) * crossEnergy c := by
  unfold compressionScore
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

theorem checkedCompression : compressionNecessity := by
  intro A K _ _ x b c p hmax
  obtain ⟨pPos, pLt, radius, radiusPos, bound⟩ := hmax
  let r := min radius (min p (1 - p)) / 2
  have rPos : 0 < r := div_pos (lt_min radiusPos (lt_min pPos (by linarith))) (by norm_num)
  have rRad : r < radius := by
    have h := min_le_left radius (min p (1 - p))
    dsimp [r]
    linarith
  have rP : r < p := by
    have h := (min_le_right radius (min p (1 - p))).trans (min_le_left p (1 - p))
    dsimp [r]
    linarith
  have rOne : r < 1 - p := by
    have h := (min_le_right radius (min p (1 - p))).trans (min_le_right p (1 - p))
    dsimp [r]
    linarith
  have left : compressionScore x b c (p - r) ≤ compressionScore x b c p := by
    apply bound _ (by linarith) (by linarith)
    rw [show p - r - p = -r by ring, abs_neg, abs_of_pos rPos]
    exact rRad
  have right : compressionScore x b c (p + r) ≤ compressionScore x b c p := by
    apply bound _ (by linarith) (by linarith)
    rw [show p + r - p = r by ring, abs_of_pos rPos]
    exact rRad
  have factorPos : 0 < 2 * r ^ 2 := by positivity
  have productNonpos : (2 * r ^ 2) * slopeEnergy x b ≤ 0 := by
    linarith [scoreMidpoint x b c p r]
  have curvatureZero : slopeEnergy x b = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right productNonpos factorPos)
      (squareSumNonneg (fun a => x a - b a))
  have slopeZero : ∀ a, b a = x a := by
    intro a
    exact (sub_eq_zero.mp (squareSumZero (fun j => x j - b j) curvatureZero a)).symm
  have equalSlope : b = x := funext slopeZero
  rw [equalSlope, scoreWithEqualSlope, scoreWithEqualSlope] at left
  have crossNonneg : 0 ≤ crossEnergy c :=
    Finset.sum_nonneg fun a _ => squareSumNonneg (c a)
  have slopeProduct : (2 * r) * crossEnergy c ≤ 0 := by nlinarith only [left]
  have crossZero : crossEnergy c = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right slopeProduct (by positivity)) crossNonneg
  refine ⟨slopeZero, ?_⟩
  intro a k
  have leTotal : (∑ j, c a j ^ 2) ≤ crossEnergy c :=
    Finset.single_le_sum (fun j _ => squareSumNonneg (c j)) (Finset.mem_univ a)
  rw [crossZero] at leTotal
  exact squareSumZero (c a) (le_antisymm leTotal (squareSumNonneg (c a))) k

theorem checkedCommutation {I : Type} [Fintype I] [DecidableEq I]
    (P T : Matrix I I ℝ) (pSym : P.transpose = P) (tSym : T.transpose = T)
    (compression : P * T * P = P * T) : P * T = T * P := by
  have transposed := congrArg Matrix.transpose compression
  simp only [Matrix.transpose_mul, pSym, tSym] at transposed
  calc
    P * T = P * T * P := compression.symm
    _ = P * (T * P) := Matrix.mul_assoc P T P
    _ = T * P := transposed

end
end FrontierRL.Invariant

namespace FrontierRL.Invariant

open Finset
noncomputable section

private theorem projectionSquares {I : Type} [Fintype I]
    (P : Matrix I I ℝ) (pSym : P.transpose = P) (pIdem : P * P = P) (i : I) :
    (∑ j, P j i ^ 2) = P i i := by
  have symmetry (j : I) : P j i = P i j := congrFun (congrFun pSym i) j
  have idempotence : (P * P) i i = P i i := congrFun (congrFun pIdem i) i
  rw [Matrix.mul_apply] at idempotence
  calc
    _ = ∑ j, P i j * P j i := Finset.sum_congr rfl fun j _ => by
      rw [← symmetry j, pow_two]
    _ = P i i := idempotence

private theorem unitEndpointColumn {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (pSym : P.transpose = P) (pIdem : P * P = P)
    (i : I) (h : P i i = 1) (j : I) : P j i = if j = i then 1 else 0 := by
  by_cases hij : j = i
  · simpa [hij] using h
  · rw [if_neg hij]
    have hSum := Finset.sum_erase_add (s := Finset.univ) (fun l => P l i ^ 2)
      (Finset.mem_univ i)
    simp only [projectionSquares P pSym pIdem i, h, one_pow] at hSum
    have leSum : P j i ^ 2 ≤ ∑ l ∈ (Finset.univ.erase i), P l i ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg (P l i))
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg (P j i)))

private theorem formSymmetric {I : Type} [Fintype I] (d f g : I → ℝ) :
    diagonalForm d f g = diagonalForm d g f :=
  Finset.sum_congr rfl fun j _ => by ring

private theorem mixedSelf {I : Type} [Fintype I] [DecidableEq I]
    (d v : I → ℝ) (i : I) (α β : ℝ) (axisV : v i = 0) :
    diagonalForm d (mixedColumn i α β v) (mixedColumn i α β v) =
      α ^ 2 * d i + β ^ 2 * diagonalForm d v v := by
  let u := mixedColumn i α β v
  have entry (l : I) :
      u l * d l * u l = (if l = i then α ^ 2 * d i else 0) +
        β ^ 2 * (v l * d l * v l) := by
    by_cases h : l = i
    · subst l
      simp [u, mixedColumn, axisV]
      ring
    · simp [u, mixedColumn, h]
      ring
  change diagonalForm d u u = _
  unfold diagonalForm
  simp_rw [entry]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

private theorem mixedCross {I : Type} [Fintype I] [DecidableEq I]
    (d v w : I → ℝ) (i : I) (α β : ℝ) (axisW : w i = 0) :
    diagonalForm d w (mixedColumn i α β v) = β * diagonalForm d w v := by
  let u := mixedColumn i α β v
  have entry (l : I) : w l * d l * u l = β * (w l * d l * v l) := by
    by_cases h : l = i
    · subst l
      simp [axisW]
    · simp [u, mixedColumn, h]
      ring
  change diagonalForm d w u = _
  unfold diagonalForm
  simp_rw [entry]
  rw [← Finset.mul_sum]

-- Expand one column of the compression using the explicit projector entries.
theorem checkedSplitColumn {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    (P : Matrix I I ℝ) (i : I) (frame : SplitFrame K P i) (d : I → ℝ)
    (same : diagonalForm d frame.v frame.v = d i)
    (crossZero : ∀ k, diagonalForm d (frame.w k) frame.v = 0) (j : I) :
    (P * Matrix.diagonal d * P) j i = (P * Matrix.diagonal d) j i := by
  let u := mixedColumn i frame.α frame.β frame.v
  have hcol (l : I) : P l i = frame.α * u l := by
    rw [frame.projectorEntries l i]
    simp [u, mixedColumn, frame.axisV, frame.axisW, mul_comm]
  have hDiag : diagonalForm d u u = d i := by
    change diagonalForm d (mixedColumn i frame.α frame.β frame.v) _ = _
    rw [mixedSelf d frame.v i frame.α frame.β frame.axisV, same,
      ← add_mul, frame.normalized, one_mul]
  have hCross (k : K) : diagonalForm d (frame.w k) u = 0 := by
    change diagonalForm d (frame.w k) (mixedColumn i frame.α frame.β frame.v) = _
    rw [mixedCross d frame.v (frame.w k) i frame.α frame.β (frame.axisW k),
      crossZero k, mul_zero]
  have term (l : I) :
      P j l * d l * P l i = frame.α *
        (u j * (u l * d l * u l) +
          ∑ k, frame.w k j * (frame.w k l * d l * u l)) := by
    rw [hcol l, frame.projectorEntries j l]
    change (u j * u l + ∑ k, frame.w k j * frame.w k l) * d l * (frame.α * u l) = _
    have distribute : (∑ k, frame.w k j * frame.w k l) * (d l * u l) =
        ∑ k, frame.w k j * (frame.w k l * d l * u l) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [← distribute]
    ring
  have swap :
      (∑ l, ∑ k, frame.w k j * (frame.w k l * d l * u l)) =
        ∑ k, frame.w k j * diagonalForm d (frame.w k) u := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, diagonalForm]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  simp_rw [term]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, swap]
  change frame.α * (u j * diagonalForm d u u +
      ∑ k, frame.w k j * diagonalForm d (frame.w k) u) = P j i * d i
  simp_rw [hDiag, hCross, mul_zero, Finset.sum_const_zero, add_zero, hcol j]
  ring

theorem checkedDiagonalNecessity : diagonalNecessity := by
  intro I A K _ _ _ _ P d pSym pIdem available a
  apply checkedCommutation P (Matrix.diagonal (d a)) pSym (by simp)
  ext j i
  have hSquares := projectionSquares P pSym pIdem i
  have nonneg : 0 ≤ P i i := hSquares ▸ squareSumNonneg (fun j => P j i)
  have entryLe : P i i ^ 2 ≤ P i i := hSquares ▸
    Finset.single_le_sum (fun j _ => sq_nonneg (P j i)) (Finset.mem_univ i)
  have leOne : P i i ≤ 1 := by
    by_contra! h
    nlinarith [mul_pos (lt_trans zero_lt_one h) (sub_pos.mpr h)]
  by_cases h0 : P i i = 0
  · have zeroColumn (l : I) : P l i = 0 :=
      squareSumZero (fun l => P l i) (hSquares.trans h0) l
    rw [Matrix.mul_apply]
    simp [zeroColumn]
  · by_cases h1 : P i i = 1
    · rw [Matrix.mul_apply]
      simp_rw [unitEndpointColumn P pSym pIdem i h1, mul_ite, mul_one, mul_zero]
      simp
    · obtain ⟨frame, hMax⟩ :=
        available i (lt_of_le_of_ne nonneg (Ne.symm h0)) (lt_of_le_of_ne leOne h1)
      obtain ⟨same, crossZero⟩ := checkedCompression _ _ _ _ hMax
      exact checkedSplitColumn P i frame (d a) (same a) (crossZero a) j

end
end FrontierRL.Invariant

namespace FrontierRL.Invariant

open Finset
noncomputable section

private theorem oneScoreExpansion {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    (d : I → ℝ) (i : I) (α β t : ℝ) (v : I → ℝ) (w : K → I → ℝ)
    (axisV : v i = 0) (axisW : ∀ k, w k i = 0)
    (αSquare : α ^ 2 = t) (βSquare : β ^ 2 = 1 - t) :
    let u := mixedColumn i α β v
    let B := frameMatrix u w
    Matrix.trace ((B * B.transpose) * Matrix.diagonal d *
        (B * B.transpose) * Matrix.diagonal d) =
      (t * d i + (1 - t) * diagonalForm d v v) ^ 2 +
        2 * (1 - t) * (∑ k, diagonalForm d (w k) v ^ 2) +
        ∑ k, ∑ l, diagonalForm d (w k) (w l) ^ 2 := by
  intro u B
  let D := Matrix.diagonal d
  let C := B.transpose * D * B
  let col (k : Option K) : I → ℝ := k.elim u w
  have compressed (k l : Option K) : C k l = diagonalForm d (col k) (col l) := by
    change (B.transpose * D * B) k l = _
    rw [Matrix.mul_apply]
    simp only [D, Matrix.mul_diagonal, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro j _
    cases k <;> cases l <;> rfl
  have traceCompression :
      Matrix.trace ((B * B.transpose) * D * (B * B.transpose) * D) = Matrix.trace (C * C) := by
    dsimp [C]
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm B (B.transpose * D * B * B.transpose * D)
  rw [traceCompression]
  change (∑ k, ∑ l, C k l * C l k) = _
  calc
    _ = ∑ k : Option K, ∑ l : Option K, diagonalForm d (col k) (col l) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [compressed, compressed, formSymmetric d (col l) (col k), pow_two]
    _ = _ := by
      have self : diagonalForm d u u = t * d i + (1 - t) * diagonalForm d v v := by
        change diagonalForm d (mixedColumn i α β v) _ = _
        rw [mixedSelf d v i α β axisV, αSquare, βSquare]
      have across (k : K) : diagonalForm d (w k) u = β * diagonalForm d (w k) v :=
        mixedCross d v (w k) i α β (axisW k)
      have acrossReverse (k : K) : diagonalForm d u (w k) = β * diagonalForm d (w k) v :=
        (formSymmetric d u (w k)).trans (across k)
      have squares :
          (∑ k, (β * diagonalForm d (w k) v) ^ 2) =
            (1 - t) * ∑ k, diagonalForm d (w k) v ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, βSquare]
      simp only [Fintype.sum_option, col, Option.elim_none, Option.elim_some]
      rw [Finset.sum_add_distrib]
      simp_rw [self, across, acrossReverse]
      rw [squares]
      ring

theorem checkedExactScore : exactScoreExpansion := by
  intro I A K _ _ _ _ d i α β t v w axisV axisW αSquare βSquare B
  unfold projectorScore compressionScore crossEnergy fixedScore
  calc
    _ = ∑ a, ((t * d a i + (1 - t) * diagonalForm (d a) v v) ^ 2 +
        2 * (1 - t) * (∑ k, diagonalForm (d a) (w k) v ^ 2) +
        ∑ k, ∑ l, diagonalForm (d a) (w k) (w l) ^ 2) := by
      exact Finset.sum_congr rfl fun a _ =>
        oneScoreExpansion (d a) i α β t v w axisV axisW αSquare βSquare
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

end
end FrontierRL.Invariant

namespace FrontierRL.Invariant

open Finset Filter Topology
noncomputable section

private theorem frameGram {I K : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] {P : Matrix I I ℝ} {i : I}
    (frame : OrthogonalSplit K P i) (α β : ℝ) (norm : α ^ 2 + β ^ 2 = 1) :
    let B := frameMatrix (mixedColumn i α β frame.v) frame.w
    B.transpose * B = 1 := by
  intro B
  let u := mixedColumn i α β frame.v
  let col (k : Option K) : I → ℝ := k.elim u frame.w
  have form (k l : Option K) : (B.transpose * B) k l =
      diagonalForm (fun _ => 1) (col k) (col l) := by
    rw [Matrix.mul_apply]
    unfold diagonalForm
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.transpose_apply, mul_one]
    cases k <;> cases l <;> rfl
  have unit : diagonalForm (fun _ => 1) u u = 1 := by
    change diagonalForm (fun _ => 1) (mixedColumn i α β frame.v) _ = _
    rw [mixedSelf _ _ _ _ _ frame.axisV, frame.vUnit, mul_one, mul_one, norm]
  have cross (k : K) : diagonalForm (fun _ => 1) (frame.w k) u = 0 := by
    change diagonalForm (fun _ => 1) (frame.w k) (mixedColumn i α β frame.v) = _
    rw [mixedCross _ _ _ _ _ _ (frame.axisW k), frame.residualOrthogonal k, mul_zero]
  ext k l
  rw [form]
  cases k <;> cases l
  · simpa [col, Matrix.one_apply] using unit
  · simpa [col, Matrix.one_apply, formSymmetric (fun _ => 1) u] using cross _
  · simpa [col, Matrix.one_apply] using cross _
  · simpa [col, Matrix.one_apply] using frame.residualGram _ _

private theorem reconstructedEntries {I K : Type} [Fintype K]
    (u : I → ℝ) (w : K → I → ℝ) (j l : I) :
    let B := frameMatrix u w
    (B * B.transpose) j l = u j * u l + ∑ k, w k j * w k l := by
  intro B
  rw [Matrix.mul_apply, Fintype.sum_option]
  rfl

private theorem localAlongCertifiedSplit {I A K : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [Fintype K] {P : Matrix I I ℝ} {i : I}
    (d : A → I → ℝ) (frame : SplitFrame K P i) (αNonneg : 0 ≤ frame.α)
    (βNonneg : 0 ≤ frame.β) (traceValue : ℝ)
    (admissible : ∀ t, 0 < t → t < 1 →
      rotatedProjection frame t * rotatedProjection frame t = rotatedProjection frame t ∧
        (rotatedProjection frame t).trace = traceValue)
    (pPos : 0 < P i i) (pLt : P i i < 1) (localMax : LocalProjectorMaximum d P) :
    InteriorMax
      (compressionScore (fun a => d a i)
        (fun a => diagonalForm (d a) frame.v frame.v)
        (fun a k => diagonalForm (d a) (frame.w k) frame.v))
      (frame.α ^ 2) := by
  let p := frame.α ^ 2
  let u (t : ℝ) := mixedColumn i (Real.sqrt t) (Real.sqrt (1 - t)) frame.v
  let B (t : ℝ) := frameMatrix (u t) frame.w
  let Q := rotatedProjection frame
  let scalar := compressionScore (fun a => d a i)
    (fun a => diagonalForm (d a) frame.v frame.v)
    (fun a k => diagonalForm (d a) (frame.w k) frame.v)
  have diagonal : P i i = p := by
    rw [frame.projectorEntries i i]
    simp [p, mixedColumn, frame.axisV, frame.axisW, pow_two]
  rw [diagonal] at pPos pLt
  have base : Q p = P := by
    have βSq : 1 - p = frame.β ^ 2 := by
      dsimp [p]
      linarith [frame.normalized]
    ext j l
    change (B p * (B p).transpose) j l = P j l
    rw [reconstructedEntries (u p) frame.w, frame.projectorEntries j l]
    dsimp [u, p]
    rw [Real.sqrt_sq αNonneg]
    have βRoot : Real.sqrt (1 - frame.α ^ 2) = frame.β :=
      βSq ▸ Real.sqrt_sq βNonneg
    rw [βRoot]
  have exactScore (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      projectorScore d (Q t) = scalar t + fixedScore d frame.w :=
    checkedExactScore d i (Real.sqrt t) (Real.sqrt (1 - t)) t frame.v frame.w
      frame.axisV frame.axisW (Real.sq_sqrt ht0.le) (Real.sq_sqrt (sub_nonneg.mpr ht1.le))
  obtain ⟨radius, radPos, maximal⟩ := localMax
  have uContinuous (j : I) : Continuous fun t : ℝ => u t j := by
    dsimp [u, mixedColumn]
    exact (Real.continuous_sqrt.mul continuous_const).add
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul continuous_const)
  have entryContinuous (j l : I) : Continuous fun t : ℝ => Q t j l := by
    have hEntry (t : ℝ) : Q t j l = u t j * u t l + ∑ k, frame.w k j * frame.w k l :=
      reconstructedEntries (u t) frame.w j l
    simp_rw [hEntry]
    exact ((uContinuous j).mul (uContinuous l)).add continuous_const
  have nearAt (j l : I) : ∀ᶠ t in 𝓝 p, |Q t j l - P j l| < radius := by
    have h := (entryContinuous j l).continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds (Q p j l) radPos)
    rw [base] at h
    simpa only [Metric.mem_ball, Real.dist_eq] using h
  have near : ∀ᶠ t in 𝓝 p, ∀ j l, |Q t j l - P j l| < radius :=
    Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr (nearAt j)
  obtain ⟨δ, δPos, close⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨pPos, pLt, δ, δPos, ?_⟩
  intro t tPos tLt tNear
  have qSym : (Q t).transpose = Q t := by simp [Q, rotatedProjection, Matrix.transpose_mul]
  have qIdem := (admissible t tPos tLt).1
  have rankTrace : (Q t).trace = P.trace := by
    rw [← base, (admissible t tPos tLt).2, (admissible p pPos pLt).2]
  have comparison := maximal (Q t) qSym qIdem rankTrace (close (by simpa [Real.dist_eq] using tNear))
  rw [← base, exactScore t tPos tLt, exactScore p pPos pLt] at comparison
  exact (add_le_add_iff_right _).mp comparison

private theorem localAlongSplit {I A K : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [Fintype K] [DecidableEq K] {P : Matrix I I ℝ} {i : I}
    (d : A → I → ℝ) (frame : OrthogonalSplit K P i)
    (pPos : 0 < P i i) (pLt : P i i < 1) (localMax : LocalProjectorMaximum d P) :
    InteriorMax
      (compressionScore (fun a => d a i)
        (fun a => diagonalForm (d a) frame.v frame.v)
        (fun a k => diagonalForm (d a) (frame.w k) frame.v))
      (frame.α ^ 2) := by
  refine localAlongCertifiedSplit d frame.toSplitFrame frame.αNonneg frame.βNonneg
    (Fintype.card (Option K)) ?_ pPos pLt localMax
  intro t tPos tLt
  let B := frameMatrix (mixedColumn i (Real.sqrt t) (Real.sqrt (1 - t)) frame.v) frame.w
  have gram : B.transpose * B = 1 := by
    apply frameGram frame
    rw [Real.sq_sqrt tPos.le, Real.sq_sqrt (sub_nonneg.mpr tLt.le)]
    ring
  change (B * B.transpose) * (B * B.transpose) = B * B.transpose ∧
    (B * B.transpose).trace = _
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B.transpose, gram, Matrix.one_mul]
  · rw [Matrix.trace_mul_comm, gram, Matrix.trace_one]

theorem checkedLocalProjector : localProjectorNecessity := by
  intro I A K _ _ _ _ _ P d pSym pIdem frames localMax
  apply checkedDiagonalNecessity (K := K) P d pSym pIdem
  intro i pPos pLt
  obtain ⟨frame⟩ := frames i pPos pLt
  exact ⟨frame.toSplitFrame, localAlongSplit d frame pPos pLt localMax⟩

end
end FrontierRL.Invariant

namespace FrontierRL.Invariant

noncomputable section

theorem checkedJointBlocks {I A : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : A → I → ℝ)
    (commutes : ∀ a, P * Matrix.diagonal (d a) = Matrix.diagonal (d a) * P)
    (j i : I) (distinct : ∃ a, d a j ≠ d a i) : P j i = 0 := by
  obtain ⟨a, unequal⟩ := distinct
  have entry : (P * Matrix.diagonal (d a)) j i = (Matrix.diagonal (d a) * P) j i :=
    congrFun (congrFun (commutes a) j) i
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at entry
  have factor : (d a j - d a i) * P j i = 0 := by nlinarith only [entry]
  exact (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr unequal)

end
end FrontierRL.Invariant

namespace FrontierRL.Invariant

open Finset
noncomputable section

private theorem formOne {I : Type} [Fintype I] (u v : I → ℝ) :
    diagonalForm (fun _ => 1) u v = u ⬝ᵥ v := by
  simp [diagonalForm, dotProduct]

open scoped Matrix

private theorem normalizedInverseScale {I : Type} [Fintype I] (u : I → ℝ) (r : ℝ)
    (h : u ⬝ᵥ u = r ^ 2) (hr : r ≠ 0) : (r⁻¹ • u) ⬝ᵥ (r⁻¹ • u) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, h]
  change r⁻¹ * (r⁻¹ * r ^ 2) = 1
  field_simp

private theorem rankOneAction {I : Type} [Fintype I] (u z : I → ℝ) :
    Matrix.vecMulVec u u *ᵥ z = (u ⬝ᵥ z) • u := by
  rw [Matrix.vecMulVec_mulVec]
  funext j
  change u j * (u ⬝ᵥ z) = (u ⬝ᵥ z) * u j
  exact mul_comm _ _

private theorem rankOneIdempotent {I : Type} [Fintype I] (u : I → ℝ) (unit : u ⬝ᵥ u = 1) :
    Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := by
  rw [Matrix.vecMulVec_mul_vecMulVec, unit, one_smul]

private theorem mixedColumnAsVector {I : Type} [DecidableEq I] (i : I)
    (α β : ℝ) (v : I → ℝ) :
    mixedColumn i α β v = α • (Pi.single i 1 : I → ℝ) + β • v := by
  funext j
  change α * (if j = i then 1 else 0) + β * v j =
    α * (Pi.single i 1 : I → ℝ) j + β * v j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

-- Replace the orthonormal completion with the columns of the residual projector.
-- The columns can be redundant because only their sum of outer products is used.
private theorem canonicalSplit {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (sym : P.transpose = P) (idem : P * P = P)
    (i : I) (pPos : 0 < P i i) (pLt : P i i < 1) :
    ∃ frame : SplitFrame I P i, 0 ≤ frame.α ∧ 0 ≤ frame.β ∧
      ∃ traceValue : ℝ, ∀ t, 0 < t → t < 1 →
        rotatedProjection frame t * rotatedProjection frame t = rotatedProjection frame t ∧
          (rotatedProjection frame t).trace = traceValue := by
  let p := P i i
  let α := Real.sqrt p
  let β := Real.sqrt (1 - p)
  let e : I → ℝ := Pi.single i 1
  let u : I → ℝ := α⁻¹ • (P *ᵥ e)
  let beforeScale : I → ℝ := u - α • e
  let v : I → ℝ := β⁻¹ • beforeScale
  let U := Matrix.vecMulVec u u
  let R := P - U
  have αPos : 0 < α := Real.sqrt_pos.2 pPos
  have βPos : 0 < β := Real.sqrt_pos.2 (sub_pos.2 pLt)
  have αSq : α ^ 2 = p := Real.sq_sqrt pPos.le
  have βSq : β ^ 2 = 1 - p := Real.sq_sqrt (sub_nonneg.2 pLt.le)
  have eIndex : e i = 1 := by simp [e]
  have uIndex : u i = α := by
    change α⁻¹ * (P *ᵥ e) i = α
    rw [show P *ᵥ e = P.col i from Matrix.mulVec_single_one P i]
    change α⁻¹ * p = α
    rw [← αSq, pow_two, ← mul_assoc, inv_mul_cancel₀ αPos.ne', one_mul]
  have pAxis : P *ᵥ e = α • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ αPos.ne', one_smul]
  have pUnit : (P *ᵥ e) ⬝ᵥ (P *ᵥ e) = α ^ 2 := by
    rw [show P *ᵥ e = P.col i from Matrix.mulVec_single_one P i]
    simpa [dotProduct, Matrix.col, pow_two, p, αSq] using projectionSquares P sym idem i
  have uUnit : u ⬝ᵥ u = 1 := normalizedInverseScale (P *ᵥ e) α pUnit αPos.ne'
  have pFix : P *ᵥ u = u := by
    change P *ᵥ (α⁻¹ • (P *ᵥ e)) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, idem]
  have uDotE : u ⬝ᵥ e = α := by rw [dotProduct_single_one, uIndex]
  have eDotU : e ⬝ᵥ u = α := by simp [e, single_dotProduct, uIndex]
  have eUnit : e ⬝ᵥ e = 1 := by simp [e]
  have vAxis : v i = 0 := by
    change β⁻¹ * (u i - α * e i) = 0
    rw [uIndex, eIndex, mul_one, sub_self, mul_zero]
  have beforeUnit : beforeScale ⬝ᵥ beforeScale = β ^ 2 := by
    dsimp [beforeScale]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      uUnit, uDotE, eDotU, eUnit, smul_eq_mul]
    rw [βSq, ← αSq]
    ring
  have vUnit : v ⬝ᵥ v = 1 := normalizedInverseScale beforeScale β beforeUnit βPos.ne'
  have originalMix : mixedColumn i α β v = u := by
    rw [mixedColumnAsVector]
    change α • e + β • (β⁻¹ • beforeScale) = u
    rw [smul_smul, mul_inv_cancel₀ βPos.ne', one_smul]
    change α • e + (u - α • e) = u
    abel
  have outerSym : U.transpose = U := Matrix.transpose_vecMulVec u u
  have outerIdem : U * U = U := rankOneIdempotent u uUnit
  have leftFix : P * U = U := by
    change P * Matrix.vecMulVec u u = _
    rw [Matrix.mul_vecMulVec, pFix]
  have rightFix : U * P = U := by
    simpa only [Matrix.transpose_mul, sym, outerSym] using congrArg Matrix.transpose leftFix
  have rSym : R.transpose = R := by
    change (P - U).transpose = P - U
    rw [Matrix.transpose_sub, sym, outerSym]
  have rIdem : R * R = R := by
    change (P - U) * (P - U) = P - U
    simp only [sub_mul, mul_sub, idem, leftFix, rightFix, outerIdem, sub_self, sub_zero]
  have rKillsU : R *ᵥ u = 0 := by
    change (P - Matrix.vecMulVec u u) *ᵥ u = 0
    rw [Matrix.sub_mulVec, pFix, rankOneAction, uUnit, one_smul, sub_self]
  have rKillsE : R *ᵥ e = 0 := by
    change (P - Matrix.vecMulVec u u) *ᵥ e = 0
    rw [Matrix.sub_mulVec, pAxis, rankOneAction, uDotE, sub_self]
  have rKillsV : R *ᵥ v = 0 := by
    change R *ᵥ (β⁻¹ • (u - α • e)) = 0
    simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, rKillsU, rKillsE, smul_zero, sub_self]
  let w (k : I) (j : I) := R j k
  have wAxis (k : I) : w k i = 0 := by
    have colZero : R *ᵥ e = 0 := rKillsE
    rw [show R *ᵥ e = R.col i from Matrix.mulVec_single_one R i] at colZero
    calc
      w k i = R k i := congrFun (congrFun rSym k) i
      _ = 0 := congrFun colZero k
  have rows (j l : I) : (∑ k, w k j * w k l) = R j l := by
    change (R * R.transpose) j l = R j l
    rw [rSym, rIdem]
  let frame : SplitFrame I P i :=
    { α := α
      β := β
      v := v
      w := w
      normalized := by rw [αSq, βSq]; ring
      axisV := vAxis
      axisW := wAxis
      projectorEntries := by
        intro j l
        rw [originalMix, rows]
        change P j l = U j l + (P j l - U j l)
        ring }
  refine ⟨frame, αPos.le, βPos.le, R.trace + 1, ?_⟩
  intro t tPos tLt
  let z := mixedColumn i (Real.sqrt t) (Real.sqrt (1 - t)) v
  let Z := Matrix.vecMulVec z z
  have representation : rotatedProjection frame t = R + Z := by
    ext j l
    change (frameMatrix z w * (frameMatrix z w).transpose) j l = _
    rw [reconstructedEntries, rows]
    change z j * z l + R j l = R j l + z j * z l
    exact add_comm _ _
  have zUnit : z ⬝ᵥ z = 1 := by
    rw [← formOne]
    change diagonalForm (fun _ => 1)
      (mixedColumn i (Real.sqrt t) (Real.sqrt (1 - t)) v) _ = _
    rw [mixedSelf _ _ _ _ _ vAxis, formOne, vUnit, Real.sq_sqrt tPos.le,
      Real.sq_sqrt (sub_nonneg.2 tLt.le), mul_one, mul_one]
    ring
  have rKillsZ : R *ᵥ z = 0 := by
    change R *ᵥ mixedColumn i (Real.sqrt t) (Real.sqrt (1 - t)) v = 0
    rw [mixedColumnAsVector]
    change R *ᵥ (Real.sqrt t • e + Real.sqrt (1 - t) • v) = 0
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, rKillsE, rKillsV, smul_zero, add_zero]
  have zSym : Z.transpose = Z := Matrix.transpose_vecMulVec z z
  have zIdem : Z * Z = Z := rankOneIdempotent z zUnit
  have leftZero : R * Z = 0 := by
    change R * Matrix.vecMulVec z z = 0
    rw [Matrix.mul_vecMulVec, rKillsZ, Matrix.zero_vecMulVec]
  have rightZero : Z * R = 0 := by
    simpa only [Matrix.transpose_mul, rSym, zSym, Matrix.transpose_zero]
      using congrArg Matrix.transpose leftZero
  rw [representation]
  constructor
  · simp only [add_mul, mul_add, rIdem, zIdem, leftZero, rightZero, add_zero, zero_add]
  · rw [Matrix.trace_add, show Z.trace = z ⬝ᵥ z from Matrix.trace_vecMulVec z z, zUnit]

theorem checkedUnrestrictedLocalProjector : unrestrictedLocalProjectorNecessity := by
  intro I A _ _ _ P d pSym pIdem localMax
  apply checkedDiagonalNecessity (K := I) P d pSym pIdem
  intro i pPos pLt
  obtain ⟨frame, αNonneg, βNonneg, traceValue, admissible⟩ :=
    canonicalSplit P pSym pIdem i pPos pLt
  exact ⟨frame,
    localAlongCertifiedSplit d frame αNonneg βNonneg traceValue admissible pPos pLt localMax⟩

end
end FrontierRL.Invariant

set_option autoImplicit false

namespace FrontierRL.Margins

open Finset Filter
open scoped Topology
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

def mass (x : A → ℝ) : ℝ := ∑ a, x a ^ 2

def margin (x y : A → ℝ) : ℝ := ∑ a, x a * (x a - y a)

def separation (x y : A → ℝ) : ℝ := ∑ a, (x a - y a) ^ 2

def col (d : A → I → ℝ) (i : I) (a : A) : ℝ := d a i

def pairCondition (d : A → I → ℝ) (p : I → ℝ) : Prop :=
  ∀ i j, p i = 1 → p j = 0 → col d i ≠ col d j → 0 < margin (col d i) (col d j)

def bits (p : I → ℝ) : Prop := ∀ i, p i = 0 ∨ p i = 1

def score (d : A → I → ℝ) (Q : Matrix I I ℝ) : ℝ :=
  ∑ a, Matrix.trace (Q * Matrix.diagonal (d a) * Q * Matrix.diagonal (d a))

def localMaximum (d : A → I → ℝ) (P : Matrix I I ℝ) : Prop :=
  ∃ radius > 0, ∀ Q : Matrix I I ℝ, Q.transpose = Q → Q * Q = Q →
    Q.trace = P.trace → (∀ j l, |Q j l - P j l| < radius) → score d Q ≤ score d P

def pairGain (x y : A → ℝ) (s : ℝ) : ℝ :=
  mass (fun a => (1 - s) * x a + s * y a) - mass x

def pairTest : Prop :=
  ∀ {A : Type} [Fintype A] (x y : A → ℝ) (s : ℝ),
    pairGain x y s = -2 * s * margin x y + s ^ 2 * separation x y ∧
    (x ≠ y → margin x y ≤ 0 → 0 < s → 0 < pairGain x y s)

def localGap : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (d : A → I → ℝ) (p : I → ℝ), bits p → pairCondition d p →
    ∀ᶠ Q in 𝓝 (Matrix.diagonal p), Q.transpose = Q → Q * Q = Q →
      score d Q ≤ score d (Matrix.diagonal p) ∧
      (score d Q = score d (Matrix.diagonal p) ↔
        ∀ i j, col d i ≠ col d j → Q i j = 0)

def sufficiency : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (d : A → I → ℝ) (p : I → ℝ), bits p → pairCondition d p →
    localMaximum d (Matrix.diagonal p)

def classification : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (d : A → I → ℝ) (p : I → ℝ), bits p →
    (localMaximum d (Matrix.diagonal p) ↔ pairCondition d p)

def globalClassification : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (d : A → I → ℝ) (p : I → ℝ), bits p →
    ((∀ Q : Matrix I I ℝ, Q.transpose = Q → Q * Q = Q →
        Q.trace = (Matrix.diagonal p).trace → score d Q ≤ score d (Matrix.diagonal p)) ↔
      ∀ i j, p i = 1 → p j = 0 → mass (col d j) ≤ mass (col d i))

end
end FrontierRL.Margins

namespace FrontierRL.Margins

open Finset Filter
open scoped Topology
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

private theorem sep_pos {x y : A → ℝ} (hne : x ≠ y) : 0 < separation x y := by
  have ex : ∃ a, x a ≠ y a := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨a, ha⟩ := ex
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))
    (single_le_sum (f := fun i => (x i - y i) ^ 2) (fun i _ => sq_nonneg _) (mem_univ a))

theorem checkedPairTest : pairTest := by
  intro A _ x y s
  have eq : pairGain x y s = -2 * s * margin x y + s ^ 2 * separation x y := by
    unfold pairGain mass margin separation
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  refine ⟨eq, ?_⟩
  intro hne hm hs
  rw [eq]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg_of_nonpos_of_nonpos (by linarith) hm)
    (mul_pos (sq_pos_of_pos hs) (sep_pos hne))

private theorem margin_identity (x y : A → ℝ) :
    separation x y + (mass x - mass y) = 2 * margin x y := by
  unfold separation mass margin
  rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem sep_comm (x y : A → ℝ) : separation x y = separation y x :=
  sum_congr rfl (fun _ _ => by ring)

private def center (d : A → I → ℝ) (Q : Matrix I I ℝ) : ℝ :=
  ∑ i, mass (col d i) * Q i i

omit [Fintype I] [DecidableEq I] in
private theorem sym_entry {Q : Matrix I I ℝ} (h : Q.transpose = Q) (i j : I) :
    Q j i = Q i j := by
  change Q.transpose i j = Q i j
  rw [h]

omit [DecidableEq I] in
private theorem diag_row {Q : Matrix I I ℝ} (hs : Q.transpose = Q)
    (hq : Q * Q = Q) (i : I) : Q i i = ∑ j, Q i j ^ 2 := by
  calc
    _ = (Q * Q) i i := by rw [hq]
    _ = _ := by
      rw [Matrix.mul_apply]
      exact sum_congr rfl (fun j _ => by rw [sym_entry hs i j, pow_two])

private theorem trace_expand (d : A → I → ℝ) (Q : Matrix I I ℝ)
    (hs : Q.transpose = Q) :
    score d Q = ∑ i, ∑ j, (∑ a, d a i * d a j) * Q i j ^ 2 := by
  unfold score
  calc
    _ = ∑ a, ∑ i, ∑ j, d a i * d a j * Q i j ^ 2 := by
      refine sum_congr rfl ?_
      intro a _
      unfold Matrix.trace
      refine sum_congr rfl ?_
      intro i _
      change (Q * Matrix.diagonal (d a) * Q * Matrix.diagonal (d a)) i i = _
      rw [Matrix.mul_diagonal, Matrix.mul_apply, sum_mul]
      refine sum_congr rfl ?_
      intro j _
      rw [Matrix.mul_diagonal, sym_entry hs i j]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro i _
      rw [sum_comm]
      simp_rw [sum_mul]

private theorem trace_defect (d : A → I → ℝ) (Q : Matrix I I ℝ)
    (hs : Q.transpose = Q) (hq : Q * Q = Q) :
    center d Q - score d Q =
      ∑ i, ∑ j, (separation (col d i) (col d j) / 2) * Q i j ^ 2 := by
  have row : center d Q = ∑ i, ∑ j, mass (col d i) * Q i j ^ 2 := by
    unfold center
    exact sum_congr rfl (fun i _ => by rw [diag_row hs hq i, mul_sum])
  have rev : center d Q = ∑ i, ∑ j, mass (col d j) * Q i j ^ 2 := by
    rw [row, sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [sym_entry hs i j]))
  calc
    _ = center d Q / 2 + (center d Q / 2 - score d Q) := by ring
    _ = _ := by
      conv_lhs => lhs; rw [row]
      conv_lhs => rhs; lhs; rw [rev]
      rw [trace_expand d Q hs]
      rw [div_eq_mul_inv, div_eq_mul_inv, sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      simp_rw [show ∀ (v : I → ℝ), (∑ j, v j) * (2 : ℝ)⁻¹ = ∑ j, v j * 2⁻¹ from
        fun _ => sum_mul .., ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
      have h : separation (col d i) (col d j) =
          mass (col d i) + mass (col d j) - 2 * ∑ a, d a i * d a j := by
        unfold separation mass col
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl (fun _ _ => by ring)
      rw [h]
      ring

private def signal (d : A → I → ℝ) (i : I) := mass (col d i)

private def edge (d : A → I → ℝ) (Q : Matrix I I ℝ) (i j : I) : ℝ := by
  classical
  exact if col d i = col d j then 0 else Q i j

omit [Fintype I] [DecidableEq I] in
private theorem edge_eq (d : A → I → ℝ) (Q : Matrix I I ℝ) (i j : I)
    (h : col d i = col d j) : edge d Q i j = 0 := by
  classical
  exact if_pos h

omit [Fintype I] [DecidableEq I] in
private theorem edge_ne (d : A → I → ℝ) (Q : Matrix I I ℝ) (i j : I)
    (h : col d i ≠ col d j) : edge d Q i j = Q i j := by
  classical
  exact if_neg h

omit [Fintype I] [DecidableEq I] in
private theorem edge_sym (d : A → I → ℝ) (Q : Matrix I I ℝ) (hs : Q.transpose = Q) (i j : I) :
    edge d Q j i = edge d Q i j := by
  by_cases he : col d i = col d j
  · rw [edge_eq d Q i j he, edge_eq d Q j i he.symm]
  · rw [edge_ne d Q i j he, edge_ne d Q j i (Ne.symm he), sym_entry hs]

private def reflect (p : I → ℝ) (i : I) := 2 * p i - 1

private def turn (p : I → ℝ) (Q : Matrix I I ℝ) := Q + Matrix.diagonal p - 1

omit [Fintype I] in
private theorem turn_edge (d : A → I → ℝ) (p : I → ℝ) (Q : Matrix I I ℝ) (i j : I) :
    (signal d i - signal d j) * turn p Q i j =
    (signal d i - signal d j) * edge d Q i j := by
  by_cases he : col d i = col d j
  · simp [signal, he]
  · have hne : i ≠ j := fun h => he (congrArg (col d) h)
    rw [edge_ne d Q i j he]
    simp [turn, hne]

omit [Fintype I] [DecidableEq I] in
private theorem diag_zero (d : A → I → ℝ) (Q : Matrix I I ℝ) (i j : I) :
    separation (col d i) (col d j) / 2 * Q i j ^ 2 =
    separation (col d i) (col d j) / 2 * edge d Q i j ^ 2 := by
  by_cases he : col d i = col d j
  · simp [separation, he]
  · rw [edge_ne d Q i j he]

omit [Fintype I] in
private theorem turn_center (p : I → ℝ) :
    turn p (Matrix.diagonal p) = Matrix.diagonal (reflect p) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [turn, reflect]
    ring
  · simp [turn, hij]

private theorem diag_square (p : I → ℝ) (hp : bits p) :
    Matrix.diagonal p * Matrix.diagonal p = Matrix.diagonal p := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rcases hp i with h | h <;> simp [h]

private theorem reflect_square (p : I → ℝ) (hp : bits p) :
    Matrix.diagonal (reflect p) * Matrix.diagonal (reflect p) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rcases hp i with h | h <;> norm_num [reflect, h]

private theorem diagonal_score (d : A → I → ℝ) (p : I → ℝ) (hp : bits p) :
    score d (Matrix.diagonal p) = center d (Matrix.diagonal p) := by
  have h := trace_defect d (Matrix.diagonal p) (by simp) (diag_square p hp)
  have zero : center d (Matrix.diagonal p) - score d (Matrix.diagonal p) = 0 := by
    rw [h]
    refine sum_eq_zero (fun i _ => sum_eq_zero (fun j _ => ?_))
    by_cases e : i = j
    · simp [e, separation]
    · simp [e]
  exact (sub_eq_zero.mp zero).symm

private theorem turn_intertwine (p : I → ℝ) (hp : bits p) (Q : Matrix I I ℝ)
    (hq : Q * Q = Q) : Q * turn p Q = turn p Q * Matrix.diagonal p := by
  unfold turn
  rw [mul_sub, mul_add, hq, mul_one, sub_mul, add_mul, diag_square p hp, one_mul]
  abel

private theorem center_diff (d : A → I → ℝ) (p : I → ℝ) (hp : bits p)
    (Q V : Matrix I I ℝ) (hq : Q * Q = Q)
    (hu : turn p Q * V = 1) (hv : V * turn p Q = 1) :
    center d Q - center d (Matrix.diagonal p) =
    ∑ i, ∑ j, p j * edge d Q i j * ((signal d i - signal d j) * V j i) := by
  have inter : turn p Q * Matrix.diagonal p * V = Q := by
    rw [← turn_intertwine p hp Q hq, mul_assoc, hu, mul_one]
  have first : center d Q =
      ∑ i, ∑ j, signal d i * (turn p Q i j * p j * V j i) := by
    calc
      _ = center d (turn p Q * Matrix.diagonal p * V) := by rw [inter]
      _ = _ := by
        unfold center
        refine sum_congr rfl (fun i _ => ?_)
        rw [Matrix.mul_apply, mul_sum]
        exact sum_congr rfl (fun j _ => by rw [Matrix.mul_diagonal]; rfl)
  have second : center d (Matrix.diagonal p) =
      ∑ i, ∑ j, signal d j * (turn p Q i j * p j * V j i) := by
    rw [sum_comm]
    unfold center
    refine sum_congr rfl (fun j _ => ?_)
    have unit : (∑ i, V j i * turn p Q i j) = 1 := by
      rw [← Matrix.mul_apply, hv, Matrix.one_apply_eq]
    rw [Matrix.diagonal_apply_eq]
    calc
      _ = signal d j * p j * (∑ i, V j i * turn p Q i j) := by rw [unit, mul_one]; rfl
      _ = _ := by rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  rw [first, second, ← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  linear_combination (p j * V j i) * turn_edge d p Q i j

private def interaction (d : A → I → ℝ) (p : I → ℝ) (V : Matrix I I ℝ)
    (a b : I × I) : ℝ :=
  p a.2 * V a.2 b.1 * (signal d b.1 - signal d b.2) * V b.2 a.1

private theorem commute_inverse (d : A → I → ℝ) (p : I → ℝ)
    (Q V : Matrix I I ℝ) (hu : turn p Q * V = 1) (hv : V * turn p Q = 1) (i j : I) :
    (signal d i - signal d j) * V j i =
      ∑ k, ∑ l, V j k * ((signal d k - signal d l) * edge d Q k l) * V l i := by
  let B := Matrix.diagonal (signal d)
  let U := turn p Q
  have mid : V * (B * U - U * B) * V = V * B - B * V := by
    rw [mul_sub, sub_mul, ← mul_assoc V U, show V * U = 1 from hv, one_mul,
      ← mul_assoc V B, mul_assoc (V * B), show U * V = 1 from hu, mul_one]
  have el (k l : I) : (B * U - U * B) k l =
      (signal d k - signal d l) * edge d Q k l := by
    rw [← turn_edge d p Q k l]
    unfold B U
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  calc
    _ = (V * B - B * V) j i := by
      unfold B
      rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    _ = _ := by
      rw [← mid, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply (M := V) (N := B * U - U * B), sum_mul, el]
      rw [sum_comm]

private def flowForm (d : A → I → ℝ) (p : I → ℝ) (Q V : Matrix I I ℝ) : ℝ :=
  ∑ a : I × I, ∑ b : I × I,
    interaction d p V a b * edge d Q a.1 a.2 * edge d Q b.1 b.2

private theorem center_flow (d : A → I → ℝ) (p : I → ℝ) (hp : bits p)
    (Q V : Matrix I I ℝ) (hq : Q * Q = Q)
    (hu : turn p Q * V = 1) (hv : V * turn p Q = 1) :
    center d Q - center d (Matrix.diagonal p) = flowForm d p Q V := by
  rw [center_diff d p hp Q V hq hu hv]
  unfold flowForm
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [commute_inverse d p Q V hu hv i j, Fintype.sum_prod_type]
  simp_rw [mul_sum]
  refine sum_congr rfl (fun k _ => sum_congr rfl (fun l _ => ?_))
  unfold interaction
  dsimp
  ring

private def shift (d : A → I → ℝ) (p : I → ℝ) (i j : I) :=
  p j * reflect p j * reflect p i * (signal d j - signal d i)

private theorem flow_origin (d : A → I → ℝ) (p : I → ℝ)
    (Q : Matrix I I ℝ) (hs : Q.transpose = Q) :
    flowForm d p Q (Matrix.diagonal (reflect p)) =
      ∑ i, ∑ j, shift d p i j * edge d Q i j ^ 2 := by
  unfold flowForm
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [sum_eq_single (j, i)]
  · unfold interaction shift
    dsimp
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, edge_sym d Q hs i j]
    ring
  · rintro ⟨k, l⟩ _ h
    by_cases hk : j = k
    · subst k
      have hl : l ≠ i := fun e => h (by rw [e])
      simp [interaction, hl]
    · simp [interaction, hk]
  · simp

private def coefficient (d : A → I → ℝ) (p : I → ℝ) (a : I × I) : ℝ :=
  (separation (col d a.1) (col d a.2) - shift d p a.1 a.2 - shift d p a.2 a.1) / 2

omit [Fintype I] [DecidableEq I] in
private theorem weight_pos (d : A → I → ℝ) (p : I → ℝ) (hp : bits p)
    (hc : pairCondition d p) (i j : I) (hne : col d i ≠ col d j) :
    0 < coefficient d p (i, j) := by
  have hs := sep_pos hne
  have hi := margin_identity (col d i) (col d j)
  have hj := margin_identity (col d j) (col d i)
  rw [sep_comm (col d j)] at hj
  unfold coefficient shift reflect signal
  dsimp
  rcases hp i with e | e <;> rcases hp j with f | f
  · rw [e, f]; linarith
  · rw [e, f]; linarith [hc j i f e (Ne.symm hne)]
  · rw [e, f]; linarith [hc i j e f hne]
  · rw [e, f]; linarith

private def mainTerm (d : A → I → ℝ) (p : I → ℝ) (Q : Matrix I I ℝ) :=
  ∑ a : I × I, coefficient d p a * edge d Q a.1 a.2 ^ 2

private theorem separate_loss (d : A → I → ℝ) (p : I → ℝ)
    (Q : Matrix I I ℝ) (hs : Q.transpose = Q) (hq : Q * Q = Q) :
    center d Q - score d Q - flowForm d p Q (Matrix.diagonal (reflect p)) =
      mainTerm d p Q := by
  have lhs : center d Q - score d Q =
      ∑ i, ∑ j, (separation (col d i) (col d j) / 2) * edge d Q i j ^ 2 := by
    rw [trace_defect d Q hs hq]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => diag_zero d Q i j))
  have rev : flowForm d p Q (Matrix.diagonal (reflect p)) =
      ∑ i, ∑ j, shift d p j i * edge d Q i j ^ 2 := by
    rw [flow_origin d p Q hs, sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [edge_sym d Q hs i j]))
  let t := flowForm d p Q (Matrix.diagonal (reflect p))
  calc
    _ = center d Q - score d Q - (t + t) * (2 : ℝ)⁻¹ := by unfold t; ring
    _ = _ := by
      unfold t mainTerm
      conv_lhs => rhs; lhs; lhs; rw [rev]
      rw [flow_origin d p Q hs, lhs, Fintype.sum_prod_type,
        ← sum_add_distrib, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← sum_add_distrib, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl (fun j _ => ?_)
      unfold coefficient
      dsimp
      ring

private def err (d : A → I → ℝ) (p : I → ℝ) (V : Matrix I I ℝ) (a b : I × I) :=
  interaction d p V a b - interaction d p (Matrix.diagonal (reflect p)) a b

private def discrepancy (d : A → I → ℝ) (p : I → ℝ) (Q V : Matrix I I ℝ) :=
  ∑ a : I × I, ∑ b : I × I, err d p V a b * edge d Q a.1 a.2 * edge d Q b.1 b.2

private theorem err_difference (d : A → I → ℝ) (p : I → ℝ) (Q V : Matrix I I ℝ) :
    discrepancy d p Q V = flowForm d p Q V - flowForm d p Q (Matrix.diagonal (reflect p)) := by
  unfold discrepancy err flowForm
  simp_rw [sub_mul, sum_sub_distrib]

private theorem full_loss (d : A → I → ℝ) (p : I → ℝ) (hp : bits p)
    (Q V : Matrix I I ℝ) (hs : Q.transpose = Q) (hq : Q * Q = Q)
    (hu : turn p Q * V = 1) (hv : V * turn p Q = 1) :
    score d (Matrix.diagonal p) - score d Q = mainTerm d p Q - discrepancy d p Q V := by
  rw [diagonal_score d p hp, ← separate_loss d p Q hs hq, err_difference,
    ← center_flow d p hp Q V hq hu hv]
  ring

private def rowCost {J : Type} [Fintype J] (E : J → J → ℝ) (a : J) :=
  ∑ b, (|E a b| + |E b a|)

private theorem interaction_bound (r x y : ℝ) : r * x * y ≤ |r| * (x ^ 2 + y ^ 2) := by
  have s : |x| * |y| ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| - |y|), sq_nonneg x, sq_nonneg y]
  calc
    _ ≤ |r * x * y| := le_abs_self _
    _ = |r| * (|x| * |y|) := by rw [abs_mul, abs_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left s (abs_nonneg r)

private theorem bound_form {J : Type} [Fintype J] (E : J → J → ℝ) (X : J → ℝ) :
    (∑ i, ∑ j, E i j * X i * X j) ≤ ∑ i, rowCost E i * X i ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ j, |E i j| * (X i ^ 2 + X j ^ 2) :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => interaction_bound ..))
    _ = (∑ i, ∑ j, |E i j| * X i ^ 2) + ∑ i, ∑ j, |E i j| * X j ^ 2 := by
      simp_rw [mul_add, sum_add_distrib]
    _ = _ := by
      conv_lhs => rhs; rw [sum_comm]
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      unfold rowCost
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by rw [add_mul])

private theorem inv_at_base (p : I → ℝ) (hp : bits p) :
    (turn p (Matrix.diagonal p))⁻¹ = Matrix.diagonal (reflect p) ∧
    (turn p (Matrix.diagonal p)).det ≠ 0 := by
  rw [turn_center]
  refine ⟨Matrix.inv_eq_left_inv (reflect_square p hp), ?_⟩
  have h := congrArg Matrix.det (reflect_square p hp)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact fun hz => by simp [hz] at h

private theorem inv_near (p : I → ℝ) (hp : bits p) :
    (∀ᶠ Q in 𝓝 (Matrix.diagonal p), IsUnit (turn p Q).det) ∧
    Tendsto (fun Q => (turn p Q)⁻¹) (𝓝 (Matrix.diagonal p)) (𝓝 (Matrix.diagonal (reflect p))) := by
  have ht : Continuous (turn p) :=
    (continuous_id.add continuous_const).sub continuous_const
  have hn := (inv_at_base p hp).2
  constructor
  · have ha := (ht.matrix_det.continuousAt (x := Matrix.diagonal p)).tendsto.eventually_ne hn
    exact ha.mono fun Q h => isUnit_iff_ne_zero.mpr h
  · have hb : ContinuousAt Ring.inverse (turn p (Matrix.diagonal p)).det := by
      have hf : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
      rw [hf]
      exact continuousAt_inv₀ hn
    rw [← (inv_at_base p hp).1]
    exact (continuousAt_matrix_inv _ hb).tendsto.comp ht.continuousAt.tendsto

private theorem row_limit (d : A → I → ℝ) (p : I → ℝ) (hp : bits p) (a : I × I) :
    Tendsto (fun Q => rowCost (err d p (turn p Q)⁻¹) a)
      (𝓝 (Matrix.diagonal p)) (𝓝 0) := by
  let S := Matrix.diagonal (reflect p)
  have elem (i j : I) : Tendsto (fun Q => (turn p Q)⁻¹ i j)
      (𝓝 (Matrix.diagonal p)) (𝓝 (S i j)) := by
    have c : Continuous (fun T : Matrix I I ℝ => T i j) := continuous_id.matrix_elem i j
    exact c.continuousAt.tendsto.comp (inv_near p hp).2
  have el (b c : I × I) : Tendsto (fun Q => err d p (turn p Q)⁻¹ b c)
      (𝓝 (Matrix.diagonal p)) (𝓝 0) := by
    have t : Tendsto (fun Q => interaction d p (turn p Q)⁻¹ b c)
        (𝓝 (Matrix.diagonal p)) (𝓝 (interaction d p S b c)) := by
      exact (((tendsto_const_nhds.mul (elem b.2 c.1)).mul tendsto_const_nhds).mul (elem c.2 b.1))
    simpa only [sub_self] using t.sub (tendsto_const_nhds (x := interaction d p S b c))
  have h (b : I × I) : Tendsto (fun Q => |err d p (turn p Q)⁻¹ a b| + |err d p (turn p Q)⁻¹ b a|)
      (𝓝 (Matrix.diagonal p)) (𝓝 0) := by
    simpa using (el a b).abs.add (el b a).abs
  simpa only [sum_const_zero] using tendsto_finset_sum univ (fun b _ => h b)

private theorem gap_lower (d : A → I → ℝ) (p : I → ℝ) (hp : bits p)
    (Q V : Matrix I I ℝ) (hs : Q.transpose = Q) (hq : Q * Q = Q)
    (hu : turn p Q * V = 1) (hv : V * turn p Q = 1) :
    (∑ a : I × I, (coefficient d p a - rowCost (err d p V) a) * edge d Q a.1 a.2 ^ 2) ≤
      score d (Matrix.diagonal p) - score d Q := by
  rw [full_loss d p hp Q V hs hq hu hv]
  simp_rw [sub_mul, sum_sub_distrib]
  exact sub_le_sub_left (bound_form (err d p V) (fun a => edge d Q a.1 a.2)) _

theorem checkedLocalGap : localGap := by
  intro I A _ _ _ d p hp hc
  have small :
      ∀ᶠ Q in 𝓝 (Matrix.diagonal p), ∀ a : I × I, col d a.1 ≠ col d a.2 →
        rowCost (err d p (turn p Q)⁻¹) a < coefficient d p a := by
    apply eventually_all.mpr
    rintro ⟨i,j⟩
    by_cases h : col d i = col d j
    · exact Eventually.of_forall (fun _ hh => (hh h).elim)
    · exact ((row_limit d p hp (i,j)).eventually_lt_const
        (weight_pos d p hp hc i j h)).mono (fun _ hlt _ => hlt)
  refine ((inv_near p hp).1.and small).mono ?_
  intro Q h hs hq
  let V := (turn p Q)⁻¹
  have hu := Matrix.mul_nonsing_inv (turn p Q) h.1
  have hv := Matrix.nonsing_inv_mul (turn p Q) h.1
  let cost (a : I × I) := (coefficient d p a - rowCost (err d p V) a) * edge d Q a.1 a.2 ^ 2
  have nonneg (a : I × I) : 0 ≤ cost a := by
    by_cases he : col d a.1 = col d a.2
    · simp [cost, edge_eq d Q _ _ he]
    · exact mul_nonneg (sub_nonneg.mpr (h.2 a he).le) (sq_nonneg _)
  have bound : (∑ a, cost a) ≤ score d (Matrix.diagonal p) - score d Q :=
    gap_lower d p hp Q V hs hq hu hv
  refine ⟨sub_nonneg.mp (le_trans (sum_nonneg (fun a _ => nonneg a)) bound), ?_⟩
  constructor
  · intro eq i j he
    have hcost := le_trans (single_le_sum (f := cost) (fun a _ => nonneg a)
      (mem_univ (i, j))) bound
    rw [eq, sub_self] at hcost
    by_contra hn
    have hex : edge d Q i j ≠ 0 := by rw [edge_ne d Q i j he]; exact hn
    exact (not_lt_of_ge hcost) (mul_pos (sub_pos.mpr (h.2 (i,j) he)) (sq_pos_of_ne_zero hex))
  · intro hedge
    have hz (i j : I) : edge d Q i j = 0 := by
      by_cases he : col d i = col d j
      · exact edge_eq d Q i j he
      · rw [edge_ne d Q i j he, hedge i j he]
    have eq := full_loss d p hp Q V hs hq hu hv
    apply Eq.symm
    apply sub_eq_zero.mp
    simpa only [mainTerm, discrepancy, hz, zero_pow (by decide : 2 ≠ 0), mul_zero,
      sum_const_zero, sub_self] using eq

omit [DecidableEq I] in
private theorem radius_of_eventual {P : Matrix I I ℝ} {f : Matrix I I ℝ → Prop}
    (h : ∀ᶠ Q in 𝓝 P, f Q) :
    ∃ r > 0, ∀ Q, (∀ i j, |Q i j - P i j| < r) → f Q := by
  let S : Set (I → I → ℝ) := {Q | f Q}
  let g : I → I → ℝ := fun i j => P i j
  have hs : S ∈ 𝓝 g := h
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r,hr,fun Q he => hsub ?_⟩
  change dist (fun i j => Q i j) g < r
  exact (dist_pi_lt_iff hr).mpr fun i => (dist_pi_lt_iff hr).mpr fun j => by
    rw [Real.dist_eq]
    exact he i j

theorem checkedSufficiency : sufficiency := by
  intro I A _ _ _ d p hp hc
  obtain ⟨r,hr,hu⟩ := radius_of_eventual (checkedLocalGap d p hp hc)
  exact ⟨r,hr,fun Q hs hq _ hnear => (hu Q hnear hs hq).1⟩

private def residual (p : I → ℝ) (i k : I) : ℝ := if k = i then 0 else p k

private def axis (i j : I) (s : ℝ) (k : I) : ℝ :=
  if k = i then Real.sqrt (1 - s) else if k = j then Real.sqrt s else 0

private def outer (u : I → ℝ) : Matrix I I ℝ := Matrix.of fun k l => u k * u l

private def replaceLine (r u : I → ℝ) : Matrix I I ℝ :=
  Matrix.diagonal r + outer u

omit [Fintype I] in
private theorem residual_bits (p : I → ℝ) (hp : bits p) (i : I) :
    bits (residual p i) := by
  intro k
  by_cases h : k = i
  · exact Or.inl (if_pos h)
  · simpa [residual, h] using hp k

omit [Fintype I] in
private theorem residual_axis (p : I → ℝ) (i j : I) (hj : p j = 0) (s : ℝ) (k : I) :
    residual p i k * axis i j s k = 0 := by
  by_cases h : k = i
  · simp [residual, h]
  by_cases g : k = j
  · subst k; simp [residual, h, hj]
  simp [axis, h, g]

private theorem axis_sum (i j : I) (hne : i ≠ j) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (w : I → ℝ) :
    (∑ k, w k * axis i j s k ^ 2) = (1 - s) * w i + s * w j := by
  have el (k : I) : w k * axis i j s k ^ 2 =
      (if k = i then (1 - s) * w i else 0) + (if k = j then s * w j else 0) := by
    by_cases hi : k = i
    · subst k
      simp [axis, hne, Real.sq_sqrt (sub_nonneg.mpr h1)]
      ring
    by_cases hj : k = j
    · subst k
      simp [axis, hi, Real.sq_sqrt h0]
      ring
    simp [axis, hi, hj]
  simp_rw [el, sum_add_distrib]
  simp

private theorem axis_unit (i j : I) (hne : i ≠ j) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (∑ k, axis i j s k ^ 2) = 1 := by
  simpa using axis_sum i j hne s h0 h1 (fun _ => 1)

omit [Fintype I] in
private theorem replace_sym (r u : I → ℝ) : (replaceLine r u).transpose = replaceLine r u := by
  ext k l
  by_cases h : k = l
  · subst l; rfl
  simp [replaceLine, outer, h, Ne.symm h, mul_comm]

private theorem replace_idem (r u : I → ℝ) (hr : bits r)
    (hu : ∑ k, u k ^ 2 = 1) (hz : ∀ k, r k * u k = 0) :
    replaceLine r u * replaceLine r u = replaceLine r u := by
  have left : Matrix.diagonal r * outer u = 0 := by
    ext k l
    rw [Matrix.diagonal_mul]
    change r k * (u k * u l) = 0
    rw [← mul_assoc, hz, zero_mul]
  have right : outer u * Matrix.diagonal r = 0 := by
    ext k l
    rw [Matrix.mul_diagonal]
    change u k * u l * r l = 0
    rw [mul_assoc, mul_comm (u l), hz, mul_zero]
  have middle : outer u * outer u = outer u := by
    ext k l
    rw [Matrix.mul_apply]
    change (∑ z, u k * u z * (u z * u l)) = u k * u l
    calc
      _ = u k * u l * (∑ z, u z ^ 2) := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [hu, mul_one]
  unfold replaceLine
  rw [mul_add, add_mul, add_mul, diag_square r hr, right, left, middle, add_zero, zero_add]

omit [DecidableEq I] in
private theorem outer_trace (u : I → ℝ) : (outer u).trace = ∑ k, u k ^ 2 := by
  unfold Matrix.trace
  exact sum_congr rfl (fun k _ => by simp [Matrix.diag, outer, pow_two])

private theorem replace_trace (r u : I → ℝ) (hu : ∑ k, u k ^ 2 = 1) :
    (replaceLine r u).trace = (Matrix.diagonal r).trace + 1 := by
  rw [replaceLine, Matrix.trace_add, outer_trace, hu]

omit [Fintype I] in
private theorem recover (p : I → ℝ) (i j : I) (hi : p i = 1) :
    replaceLine (residual p i) (axis i j 0) = Matrix.diagonal p := by
  ext k l
  by_cases h : k = l
  · subst l
    by_cases hki : k = i
    · subst k; simp [replaceLine, outer, residual, axis, hi]
    simp [replaceLine, outer, residual, axis, hki]
  by_cases hki : k = i
  · subst k
    simp [replaceLine, outer, axis, h, Ne.symm h]
  simp [replaceLine, outer, axis, h, hki]

private theorem replace_score (d : A → I → ℝ) (r u : I → ℝ)
    (hz : ∀ k, r k * u k = 0) :
    score d (replaceLine r u) = score d (Matrix.diagonal r) +
      mass (fun a => ∑ i, d a i * u i ^ 2) := by
  have cross (i j : I) : replaceLine r u i j ^ 2 =
      Matrix.diagonal r i j ^ 2 + (u i * u j) ^ 2 := by
    by_cases h : i = j
    · subst j
      change (Matrix.diagonal r i i + u i * u i) ^ 2 = _
      rw [Matrix.diagonal_apply_eq]
      linear_combination (2 * u i) * hz i
    · simp [replaceLine, outer, h]
  have aform : (∑ i, ∑ j, (∑ a, d a i * d a j) * (u i * u j) ^ 2) =
      mass (fun a => ∑ i, d a i * u i ^ 2) := by
    unfold mass
    calc
      _ = ∑ i, ∑ j, ∑ a, d a i * u i ^ 2 * (d a j * u j ^ 2) := by
        refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
        rw [sum_mul]
        exact sum_congr rfl (fun _ _ => by ring)
      _ = _ := by
        simp_rw [show ∀ i, (∑ j, ∑ a, d a i * u i ^ 2 * (d a j * u j ^ 2)) =
                  ∑ a, ∑ j, d a i * u i ^ 2 * (d a j * u j ^ 2) from fun _ => sum_comm]
        rw [sum_comm]
        refine sum_congr rfl (fun a _ => ?_)
        rw [pow_two, sum_mul]
        exact sum_congr rfl (fun i _ => (mul_sum ..).symm)
  rw [trace_expand d _ (replace_sym r u), trace_expand d (Matrix.diagonal r) (by simp), ← aform]
  simp_rw [cross, mul_add, sum_add_distrib]

private theorem turn_score (d : A → I → ℝ) (p : I → ℝ) (i j : I)
    (hi : p i = 1) (hj : p j = 0) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    score d (replaceLine (residual p i) (axis i j s)) - score d (Matrix.diagonal p) =
      pairGain (col d i) (col d j) s := by
  have ne : i ≠ j := fun h => zero_ne_one (hj.symm.trans ((congrArg p h.symm).trans hi))
  have form (t : ℝ) (h : 0 ≤ t) (g : t ≤ 1) :
      score d (replaceLine (residual p i) (axis i j t)) =
        score d (Matrix.diagonal (residual p i)) +
        mass (fun a => (1 - t) * d a i + t * d a j) := by
    rw [replace_score d (residual p i) (axis i j t) (residual_axis p i j hj t)]
    simp_rw [axis_sum i j ne t h g]
  have base := form 0 le_rfl zero_le_one
  rw [recover p i j hi] at base
  rw [base, form s h0 h1, add_sub_add_left_eq_sub]
  simp [pairGain, col]
  rfl

private theorem nearby_axis (p : I → ℝ) (i j : I) (hi : p i = 1) (r : ℝ) (hr : 0 < r) :
    ∃ s, 0 < s ∧ s ≤ 1 ∧ ∀ k l,
      |replaceLine (residual p i) (axis i j s) k l - Matrix.diagonal p k l| < r := by
  have axisCont (k : I) : Continuous (fun s : ℝ => axis i j s k) := by
    by_cases hk : k = i
    · simp only [axis, if_pos hk]
      exact (continuous_const.sub continuous_id).sqrt
    by_cases h : k = j
    · simp only [axis, if_neg hk, if_pos h]
      exact continuous_id.sqrt
    simp only [axis, if_neg hk, if_neg h]
    exact continuous_const
  have ball : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k l,
      |replaceLine (residual p i) (axis i j s) k l - Matrix.diagonal p k l| < r := by
    refine eventually_all.mpr (fun k => eventually_all.mpr (fun l => ?_))
    have c : Continuous (fun s : ℝ =>
        |replaceLine (residual p i) (axis i j s) k l - Matrix.diagonal p k l|) :=
      (Continuous.sub (continuous_const.add ((axisCont k).mul (axisCont l))) continuous_const).abs
    exact (c.continuousAt (x := 0)).tendsto.eventually_lt_const
      (by simpa [recover p i j hi] using hr)
  obtain ⟨t,ht,he⟩ := Metric.mem_nhds_iff.mp ball
  let s := min (t / 2) 1
  have hs : 0 < s := lt_min (half_pos ht) zero_lt_one
  have hst : s < t := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ht)
  refine ⟨s,hs,min_le_right _ _, he ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
  exact hst

theorem checkedClassification : classification := by
  intro I A _ _ _ d p hp
  refine ⟨?_, checkedSufficiency d p hp⟩
  rintro ⟨r,hr,hlocal⟩ i j hi hj hne
  by_contra! hwrong
  have ne : i ≠ j := fun h => hne (congrArg (col d) h)
  obtain ⟨s,hs,h1,hnear⟩ := nearby_axis p i j hi r hr
  have hu := axis_unit i j ne s hs.le h1
  have tr : (replaceLine (residual p i) (axis i j s)).trace = (Matrix.diagonal p).trace := by
    rw [replace_trace _ _ hu, ← recover p i j hi,
      replace_trace _ _ (axis_unit i j ne 0 le_rfl zero_le_one)]
  have le := hlocal _ (replace_sym _ _) (replace_idem _ _ (residual_bits p hp i)
    hu (residual_axis p i j hj s)) tr hnear
  have gain := (checkedPairTest (col d i) (col d j) s).2 hne hwrong hs
  rw [← turn_score d p i j hi hj s hs.le h1] at gain
  exact (not_lt_of_ge le) (sub_pos.mp gain)


private theorem center_optimal (d : A → I → ℝ) (p : I → ℝ) (hp : bits p)
    (horder : ∀ i j, p i = 1 → p j = 0 → mass (col d j) ≤ mass (col d i))
    (Q : Matrix I I ℝ) (hs : Q.transpose = Q) (hq : Q * Q = Q)
    (ht : Q.trace = (Matrix.diagonal p).trace) :
    center d Q ≤ center d (Matrix.diagonal p) := by
  classical
  let dropped := univ.filter fun j => p j = 0
  have barrier : ∃ t : ℝ, (∀ i, p i = 1 → t ≤ signal d i) ∧
      (∀ i, p i = 0 → signal d i ≤ t) := by
    by_cases h : dropped.Nonempty
    · obtain ⟨j, hj, hmax⟩ := exists_max_image dropped (signal d) h
      exact ⟨signal d j, fun i hi => horder i j hi (mem_filter.mp hj).2,
        fun i hi => hmax i (mem_filter.mpr ⟨mem_univ i, hi⟩)⟩
    · exact ⟨0, fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _),
        fun i hi => (h ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩).elim⟩
  obtain ⟨t, hon, hoff⟩ := barrier
  have each (i : I) : (signal d i - t) * Q i i ≤ (signal d i - t) * p i := by
    have hne : 0 ≤ Q i i := by
      rw [diag_row hs hq i]
      exact sum_nonneg (fun _ _ => sq_nonneg _)
    have hbound : Q i i ^ 2 ≤ Q i i :=
      (single_le_sum (f := fun j => Q i j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq
        (diag_row hs hq i).symm
    rcases hp i with h|h
    · rw [h, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hoff i h)) hne
    · rw [h]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Q i i - 1)])
        (sub_nonneg.mpr (hon i h))
  have hsum := sum_le_sum (s := univ) (fun i _ => each i)
  have eq : (∑ i, Q i i) = ∑ i, p i := by
    simpa [Matrix.trace] using ht
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, eq] at hsum
  simpa [center, signal] using (sub_le_sub_iff_right _).mp hsum

theorem checkedGlobal : globalClassification := by
  intro I A _ _ _ d p hp
  constructor
  · intro h i j hi hj
    have ne : i ≠ j := fun h => zero_ne_one (hj.symm.trans ((congrArg p h.symm).trans hi))
    have hu := axis_unit i j ne 1 zero_le_one le_rfl
    have tr : (replaceLine (residual p i) (axis i j 1)).trace = (Matrix.diagonal p).trace := by
      rw [replace_trace _ _ hu, ← recover p i j hi,
        replace_trace _ _ (axis_unit i j ne 0 le_rfl zero_le_one)]
    have le := h _ (replace_sym _ _) (replace_idem _ _ (residual_bits p hp i)
      hu (residual_axis p i j hj 1)) tr
    have hgain := sub_nonpos.mpr le
    rw [turn_score d p i j hi hj 1 zero_le_one le_rfl] at hgain
    simpa [pairGain] using hgain
  · intro horder Q hs hq ht
    have hbound : 0 ≤ center d Q - score d Q := by
      rw [trace_defect d Q hs hq]
      refine sum_nonneg (fun i _ => sum_nonneg (fun j _ => mul_nonneg ?_ (sq_nonneg _)))
      exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num)
    rw [diagonal_score d p hp]
    exact (sub_nonneg.mp hbound).trans (center_optimal d p hp horder Q hs hq ht)

end
end FrontierRL.Margins

set_option autoImplicit false

namespace FrontierRL.Composition

open Set
noncomputable section

-- This is the strict test on the original joint signatures. The rank expression
-- sees each joint eigenspace once, even if several columns carry its signature.
def strictRetainedOmitted {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (Q : Matrix I I ℝ) (d : A → I → ℝ) : Prop :=
  ∀ x y : Set.range (Coordinates.signature d),
    0 < Module.finrank ℝ (Coordinates.jointBlock Q d (x, true)) →
    Module.finrank ℝ (Coordinates.jointBlock Q d (y, true)) <
      Module.finrank ℝ (Coordinates.jointSpace d y.val) →
    x ≠ y → 0 < Coordinates.margin x.val y.val

def structuralClassification : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) →
    P.transpose = P → P * P = P →
    (Coordinates.fixedTraceLocalMaximum T P ↔
      (∀ a, P * T a = T a * P) ∧ strictRetainedOmitted (Coordinates.conjugate O P) d)

def fixedTraceGlobalMaximum {I A : Type} [Fintype I] [Fintype A]
    (T : A → Matrix I I ℝ) (P : Matrix I I ℝ) : Prop :=
  ∀ Q : Matrix I I ℝ, Q.transpose = Q → Q * Q = Q → Q.trace = P.trace →
    Coordinates.score T Q ≤ Coordinates.score T P

def retainedMassDominates {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (Q : Matrix I I ℝ) (d : A → I → ℝ) : Prop :=
  ∀ x y : Set.range (Coordinates.signature d),
    0 < Module.finrank ℝ (Coordinates.jointBlock Q d (x, true)) →
    Module.finrank ℝ (Coordinates.jointBlock Q d (y, true)) <
      Module.finrank ℝ (Coordinates.jointSpace d y.val) →
    Margins.mass y.val ≤ Margins.mass x.val

def globalStructuralClassification : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) →
    P.transpose = P → P * P = P →
    (fixedTraceGlobalMaximum T P ↔
      (∀ a, P * T a = T a * P) ∧ retainedMassDominates (Coordinates.conjugate O P) d)

end
end FrontierRL.Composition

namespace FrontierRL.Composition

open Set
noncomputable section

private theorem movedProjector {I : Type} [Fintype I] [DecidableEq I]
    (P O : Matrix I I ℝ) (right : O * O.transpose = 1)
    (sym : P.transpose = P) (idem : P * P = P) :
    (Coordinates.conjugate O P).transpose = Coordinates.conjugate O P ∧
      Coordinates.conjugate O P * Coordinates.conjugate O P = Coordinates.conjugate O P := by
  constructor
  · rw [Coordinates.conjugateTranspose, sym]
  · rw [← Coordinates.conjugateProduct O _ _ right, idem]

private theorem commutationTransfer {I A : Type} [Fintype I] [DecidableEq I]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ)
    (right : O * O.transpose = 1)
    (known : ∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) :
    (∀ a, P * T a = T a * P) ↔
      ∀ a, Coordinates.conjugate O P * Matrix.diagonal (d a) =
        Matrix.diagonal (d a) * Coordinates.conjugate O P := by
  constructor
  · intro h a
    rw [← known a, ← Coordinates.conjugateProduct O _ _ right,
      ← Coordinates.conjugateProduct O _ _ right, h a]
  · intro h a
    have mapped := h a
    rw [← known a, ← Coordinates.conjugateProduct O _ _ right,
      ← Coordinates.conjugateProduct O _ _ right] at mapped
    simpa only [Coordinates.conjugateInverse O _ right] using
      congrArg (Coordinates.conjugate O.transpose) mapped

private theorem omittedCount {I A : Type} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (d : A → I → ℝ) (y : Set.range (Coordinates.signature d))
    (idem : Q * Q = Q)
    (commutes : ∀ a, Q * Matrix.diagonal (d a) = Matrix.diagonal (d a) * Q) :
    (0 < Module.finrank ℝ (Coordinates.jointBlock Q d (y, false))) ↔
      Module.finrank ℝ (Coordinates.jointBlock Q d (y, true)) <
        Module.finrank ℝ (Coordinates.jointSpace d y.val) := by
  rw [Coordinates.checkedJointDimension Q d y idem commutes]
  omega

private theorem marginCriterionTransfer {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (Q : Matrix I I ℝ) (d : A → I → ℝ) (index : I ≃ Coordinates.BlockIndex Q d)
    (idem : Q * Q = Q)
    (commutes : ∀ a, Q * Matrix.diagonal (d a) = Matrix.diagonal (d a) * Q) :
    Margins.pairCondition (fun a j => (index j).1.1.val a)
      (fun j => Coordinates.bit (index j).1.2) ↔ strictRetainedOmitted Q d := by
  have pairTest :
      Margins.pairCondition (fun a j => (index j).1.1.val a)
          (fun j => Coordinates.bit (index j).1.2) ↔
        ∀ x y : Set.range (Coordinates.signature d),
          0 < Module.finrank ℝ (Coordinates.jointBlock Q d (x, true)) →
          0 < Module.finrank ℝ (Coordinates.jointBlock Q d (y, false)) →
          x ≠ y → 0 < Coordinates.margin x.val y.val :=
    Coordinates.checkedPairTestTransfer Q d index
  refine pairTest.trans ?_
  unfold strictRetainedOmitted
  constructor
  · intro h x y hx hy distinct
    exact h x y hx ((omittedCount Q d y idem commutes).mpr hy) distinct
  · intro h x y hx hy distinct
    exact h x y hx ((omittedCount Q d y idem commutes).mp hy) distinct

private theorem maximalityUnderCommutation {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ)
    (oLeft : O.transpose * O = 1) (oRight : O * O.transpose = 1)
    (known : ∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a))
    (pSym : P.transpose = P) (pIdem : P * P = P) (commutes : ∀ a, P * T a = T a * P) :
    Coordinates.fixedTraceLocalMaximum T P ↔ strictRetainedOmitted (Coordinates.conjugate O P) d := by
  let Q := Coordinates.conjugate O P
  obtain ⟨U, index, uLeft, uRight, projection, actions⟩ :=
    Coordinates.checkedOriginalIndexedCoordinates T P O d oLeft oRight known pSym pIdem commutes
  let p (j : I) := Coordinates.bit (index j).1.2
  let eigenvalues (a : A) (j : I) := (index j).1.1.val a
  have bits : Margins.bits p := by
    intro j
    cases h : (index j).1.2 <;> simp [p, Coordinates.bit, h]
  have movedMax : Coordinates.fixedTraceLocalMaximum T P ↔
      Margins.localMaximum eigenvalues (Matrix.diagonal p) := by
    change Coordinates.fixedTraceLocalMaximum T P ↔
      Coordinates.fixedTraceLocalMaximum (fun a => Matrix.diagonal (eigenvalues a)) (Matrix.diagonal p)
    simpa only [projection, actions] using Coordinates.checkedMaximumTransfer T U P uLeft uRight
  have pBits := Margins.checkedClassification eigenvalues p bits
  have criterion := marginCriterionTransfer Q d index (movedProjector P O oRight pSym pIdem).2
    ((commutationTransfer T P O d oRight known).mp commutes)
  exact movedMax.trans (pBits.trans criterion)

theorem checkedStructuralClassification : structuralClassification := by
  intro I A _ _ _ T P O d oLeft oRight known pSym pIdem
  constructor
  · intro hMax
    obtain ⟨sym, idem⟩ := movedProjector P O oRight pSym pIdem
    have diagonalMaximum : Invariant.LocalProjectorMaximum d (Coordinates.conjugate O P) := by
      change Coordinates.fixedTraceLocalMaximum (fun a => Matrix.diagonal (d a))
        (Coordinates.conjugate O P)
      simpa only [known] using (Coordinates.checkedMaximumTransfer T O P oLeft oRight).mp hMax
    have diagonalCommutes :=
      Invariant.checkedUnrestrictedLocalProjector (Coordinates.conjugate O P) d sym idem diagonalMaximum
    have commutes := (commutationTransfer T P O d oRight known).mpr diagonalCommutes
    exact ⟨commutes,
      (maximalityUnderCommutation T P O d oLeft oRight known pSym pIdem commutes).mp hMax⟩
  · rintro ⟨commutes, criterion⟩
    exact (maximalityUnderCommutation T P O d oLeft oRight known pSym pIdem commutes).mpr criterion

end
end FrontierRL.Composition

namespace FrontierRL.Composition

open Set
noncomputable section

private theorem globalTransferForward {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (U P : Matrix I I ℝ)
    (left : U.transpose * U = 1) (right : U * U.transpose = 1)
    (maximum : fixedTraceGlobalMaximum T P) :
    fixedTraceGlobalMaximum (fun a => Coordinates.conjugate U (T a)) (Coordinates.conjugate U P) := by
  intro Q Qsym Qidem Qtrace
  have reverseOrth : U.transpose * U.transpose.transpose = 1 := by
    simpa only [Matrix.transpose_transpose] using left
  obtain ⟨sym, idem⟩ := movedProjector Q U.transpose reverseOrth Qsym Qidem
  have trace : (Coordinates.conjugate U.transpose Q).trace = P.trace :=
    (Coordinates.conjugateTrace U.transpose Q reverseOrth).trans
      (Qtrace.trans (Coordinates.conjugateTrace U P right))
  have maximumOld := maximum _ sym idem trace
  have transfer := Coordinates.checkedScoreTransfer T U (Coordinates.conjugate U.transpose Q) right
  have reverseQ : Coordinates.conjugate U (Coordinates.conjugate U.transpose Q) = Q := by
    simpa only [Matrix.transpose_transpose] using Coordinates.conjugateInverse U.transpose Q reverseOrth
  rw [reverseQ] at transfer
  rw [transfer, Coordinates.checkedScoreTransfer T U P right]
  exact maximumOld

theorem checkedGlobalMaximumTransfer {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (U P : Matrix I I ℝ)
    (left : U.transpose * U = 1) (right : U * U.transpose = 1) :
    fixedTraceGlobalMaximum T P ↔
      fixedTraceGlobalMaximum (fun a => Coordinates.conjugate U (T a)) (Coordinates.conjugate U P) := by
  refine ⟨globalTransferForward T U P left right, ?_⟩
  intro maximum
  have backwards := globalTransferForward (fun a => Coordinates.conjugate U (T a))
    U.transpose (Coordinates.conjugate U P)
    (by simpa only [Matrix.transpose_transpose] using right)
    (by simpa only [Matrix.transpose_transpose] using left) maximum
  simpa only [Coordinates.conjugateInverse U _ right] using backwards

theorem checkedMassCriterionTransfer {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (Q : Matrix I I ℝ) (d : A → I → ℝ) (index : I ≃ Coordinates.BlockIndex Q d)
    (idem : Q * Q = Q)
    (commutes : ∀ a, Q * Matrix.diagonal (d a) = Matrix.diagonal (d a) * Q) :
    (∀ i j, Coordinates.bit (index i).1.2 = 1 → Coordinates.bit (index j).1.2 = 0 →
      Margins.mass (index j).1.1.val ≤ Margins.mass (index i).1.1.val) ↔
      retainedMassDominates Q d := by
  constructor
  · intro coordinate x y hx hy
    obtain ⟨i, hi⟩ := (Coordinates.checkedBlockPresence Q d index (x, true)).mpr hx
    obtain ⟨j, hj⟩ := (Coordinates.checkedBlockPresence Q d index (y, false)).mpr
      ((omittedCount Q d y idem commutes).mpr hy)
    have bound := coordinate i j (by rw [hi]; simp [Coordinates.bit])
      (by rw [hj]; simp [Coordinates.bit])
    simpa only [hi, hj] using bound
  · intro block i j hi hj
    have retained : (index i).1.2 = true := by
      cases h : (index i).1.2 <;> simp [Coordinates.bit, h] at hi ⊢
    have omitted : (index j).1.2 = false := by
      cases h : (index j).1.2 <;> simp [Coordinates.bit, h] at hj ⊢
    let x := (index i).1.1
    let y := (index j).1.1
    have hx := (Coordinates.checkedBlockPresence Q d index (x, true)).mp
      ⟨i, Prod.ext rfl retained⟩
    have hy := (Coordinates.checkedBlockPresence Q d index (y, false)).mp
      ⟨j, Prod.ext rfl omitted⟩
    exact block x y hx ((omittedCount Q d y idem commutes).mp hy)

private theorem globalUnderCommutation {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ)
    (oLeft : O.transpose * O = 1) (oRight : O * O.transpose = 1)
    (known : ∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a))
    (pSym : P.transpose = P) (pIdem : P * P = P) (commutes : ∀ a, P * T a = T a * P) :
    fixedTraceGlobalMaximum T P ↔ retainedMassDominates (Coordinates.conjugate O P) d := by
  let Q := Coordinates.conjugate O P
  obtain ⟨U, index, uLeft, uRight, projection, actions⟩ :=
    Coordinates.checkedOriginalIndexedCoordinates T P O d oLeft oRight known pSym pIdem commutes
  let p (j : I) := Coordinates.bit (index j).1.2
  let eigenvalues (a : A) (j : I) := (index j).1.1.val a
  have bits : Margins.bits p := by
    intro j
    cases h : (index j).1.2 <;> simp [p, Coordinates.bit, h]
  have movedMax : fixedTraceGlobalMaximum T P ↔
      fixedTraceGlobalMaximum (fun a => Matrix.diagonal (eigenvalues a)) (Matrix.diagonal p) := by
    simpa only [projection, actions] using checkedGlobalMaximumTransfer T U P uLeft uRight
  exact movedMax.trans ((Margins.checkedGlobal eigenvalues p bits).trans
    (checkedMassCriterionTransfer Q d index (movedProjector P O oRight pSym pIdem).2
      ((commutationTransfer T P O d oRight known).mp commutes)))

theorem checkedGlobalClassification : globalStructuralClassification := by
  intro I A _ _ _ T P O d oLeft oRight known pSym pIdem
  constructor
  · intro hGlobal
    have hLocal : Coordinates.fixedTraceLocalMaximum T P :=
      ⟨1, zero_lt_one, fun Q sym idem trace _ => hGlobal Q sym idem trace⟩
    have commutes :=
      ((checkedStructuralClassification T P O d oLeft oRight known pSym pIdem).mp hLocal).1
    exact ⟨commutes,
      (globalUnderCommutation T P O d oLeft oRight known pSym pIdem commutes).mp hGlobal⟩
  · rintro ⟨commutes, ordering⟩
    exact (globalUnderCommutation T P O d oLeft oRight known pSym pIdem commutes).mpr ordering

theorem checkedSuboptimalLocal {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ)
    (oLeft : O.transpose * O = 1) (oRight : O * O.transpose = 1)
    (known : ∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a))
    (pSym : P.transpose = P) (pIdem : P * P = P)
    (localMax : Coordinates.fixedTraceLocalMaximum T P) :
    (¬ fixedTraceGlobalMaximum T P) ↔
      ∃ x y : Set.range (Coordinates.signature d),
        0 < Module.finrank ℝ (Coordinates.jointBlock (Coordinates.conjugate O P) d (x, true)) ∧
        Module.finrank ℝ (Coordinates.jointBlock (Coordinates.conjugate O P) d (y, true)) <
          Module.finrank ℝ (Coordinates.jointSpace d y.val) ∧
        Margins.mass x.val < Margins.mass y.val := by
  have commute :=
    ((checkedStructuralClassification T P O d oLeft oRight known pSym pIdem).mp localMax).1
  rw [globalUnderCommutation T P O d oLeft oRight known pSym pIdem commute]
  constructor
  · intro h
    unfold retainedMassDominates at h
    push_neg at h
    exact h
  · rintro ⟨x, y, hx, hy, inversion⟩ ordered
    exact (not_le_of_gt inversion) (ordered x y hx hy)

end
end FrontierRL.Composition

set_option autoImplicit false

namespace FrontierRL.Overlap

open Finset Filter
open scoped Topology
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

def mass (x : A → ℝ) : ℝ := ∑ a, x a ^ 2

def margin (x y : A → ℝ) : ℝ := ∑ a, x a * (x a - y a)

def separation (x y : A → ℝ) : ℝ := ∑ a, (x a - y a) ^ 2

def col (d : A → I → ℝ) (i : I) (a : A) : ℝ := d a i

def pairCondition (d : A → I → ℝ) (p : I → ℝ) : Prop :=
  ∀ i j, p i = 1 → p j = 0 → col d i ≠ col d j → 0 < margin (col d i) (col d j)

def bits (p : I → ℝ) : Prop := ∀ i, p i = 0 ∨ p i = 1


def weighted (d : A → I → ℝ) (Q : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => (∑ a, d a i * d a j) * Q i j

def speed (d : A → I → ℝ) (Q : Matrix I I ℝ) : Matrix I I ℝ :=
  (1 - Q) * weighted d Q * Q + Q * weighted d Q * (1 - Q)

def interaction (d : A → I → ℝ) (p : I → ℝ) (Q : Matrix I I ℝ) : ℝ :=
  ∑ i, ∑ j, margin (col d i) (col d j) * Q i j * (∑ k, Q i k * (p k - p j) * Q k j)

def driftIdentity : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (d : A → I → ℝ)
     (p : I → ℝ) (Q : Matrix I I ℝ), Q.transpose = Q → Q * Q = Q →
     Matrix.trace (Matrix.diagonal p * speed d Q) = 2 * interaction d p Q

def localDrift : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (d : A → I → ℝ) (p : I → ℝ), bits p → pairCondition d p →
    ∀ᶠ Q in 𝓝 (Matrix.diagonal p), Q.transpose = Q → Q * Q = Q →
      0 ≤ Matrix.trace (Matrix.diagonal p * speed d Q) ∧
      (Matrix.trace (Matrix.diagonal p * speed d Q) = 0 ↔
        ∀ i j, col d i ≠ col d j → Q i j = 0)
end
end FrontierRL.Overlap

namespace FrontierRL.Overlap

open Finset Filter
open scoped Topology
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

omit [Fintype I] [DecidableEq I] in
private theorem flip {Q : Matrix I I ℝ} (h : Q.transpose = Q) (i j : I) :
    Q j i = Q i j := by
  change Q.transpose i j = Q i j
  rw [h]

omit [Fintype I] [DecidableEq I] in
private theorem weight_symm (d : A → I → ℝ) (Q : Matrix I I ℝ) (hs : Q.transpose = Q) :
    (weighted d Q).transpose = weighted d Q := by
  ext i j
  simp only [Matrix.transpose_apply, weighted, Matrix.of_apply, flip hs i j]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem projected_trace (p : I → ℝ) (W Q B : Matrix I I ℝ)
    (hw : W.transpose = W) (hs : Q.transpose = Q) (hq : Q * Q = Q) :
    Matrix.trace (Matrix.diagonal p * ((1 - Q) * W * Q + Q * W * (1 - Q))) =
    2 * Matrix.trace ((Q * Matrix.diagonal p * Q - Q * Matrix.diagonal p) * (Q * B - W)) := by
  let P := Matrix.diagonal p
  have hp : P.transpose = P := by simp [P]
  have eq : Matrix.trace (P * (Q * W * (1 - Q))) =
      Matrix.trace (P * ((1 - Q) * W * Q)) := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, hp, Matrix.transpose_mul,
        Matrix.transpose_mul, hw, hs, Matrix.transpose_sub, Matrix.transpose_one, hs,
        Matrix.trace_mul_comm _ P, Matrix.mul_assoc (1 - Q) W Q]
  have one : Matrix.trace (P * ((1 - Q) * W * Q)) =
      Matrix.trace ((Q * P * Q - Q * P) * (Q * B - W)) := by
    have zero : (Q * P * Q - Q * P) * Q = 0 := by
      rw [sub_mul, Matrix.mul_assoc (Q * P), hq, sub_self]
    rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_sub (Q * P * Q - Q * P),
      ← Matrix.mul_assoc (Q * P * Q - Q * P), zero, zero_mul, zero_sub, ← neg_mul,
      neg_sub, Matrix.mul_sub, mul_one]
  change Matrix.trace (P * _) = 2 * Matrix.trace ((Q * P * Q - Q * P) * (Q * B - W))
  rw [mul_add, Matrix.trace_add, eq, one, two_mul]

private theorem product_entry (p : I → ℝ) (Q : Matrix I I ℝ) (hq : Q * Q = Q)
    (i j : I) :
    (Q * Matrix.diagonal p * Q - Q * Matrix.diagonal p) i j =
      ∑ k, Q i k * (p k - p j) * Q k j := by
  have sum : (∑ k, Q i k * Q k j) = Q i j := by rw [← Matrix.mul_apply, hq]
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_diagonal]
  simp_rw [Matrix.mul_diagonal, mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  conv_lhs => lhs; rw [← sum]
  rw [sum_mul]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem measure_entry (d : A → I → ℝ) (Q : Matrix I I ℝ) (hs : Q.transpose = Q)
    (i j : I) :
    (Q * Matrix.diagonal (fun l => mass (col d l)) - weighted d Q) j i =
      margin (col d i) (col d j) * Q i j := by
  rw [Matrix.sub_apply, Matrix.mul_diagonal]
  simp only [weighted, Matrix.of_apply, flip hs i j, mass, col, margin]
  rw [mul_sum, sum_mul, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem checkedDriftIdentity : driftIdentity := by
  intro I A _ _ _ d p Q hs hq
  rw [speed, projected_trace p _ _ (Matrix.diagonal (fun l => mass (col d l)))
    (weight_symm d Q hs) hs hq]
  congr 1
  unfold Matrix.trace interaction
  refine sum_congr rfl (fun i _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl (fun j _ => ?_)
  rw [product_entry p Q hq, measure_entry d Q hs, mul_comm]


private def diff (p : I → ℝ) (Q : Matrix I I ℝ) := Q - Matrix.diagonal p

private def radius (p : I → ℝ) (Q : Matrix I I ℝ) (i j : I) : ℝ :=
  ∑ k, (|diff p Q i k| + |diff p Q k j|)

private def errorBudget (d : A → I → ℝ) (p : I → ℝ) (Q : Matrix I I ℝ) : ℝ :=
  ∑ i, ∑ j, |margin (col d i) (col d j)| * radius p Q i j

private def dominates (d : A → I → ℝ) (Q : Matrix I I ℝ) (m : ℝ) : Prop :=
  ∀ i j, col d i ≠ col d j → |Q i j| ≤ m

omit [Fintype I] in
private theorem off_entry (p : I → ℝ) (Q : Matrix I I ℝ) {i j : I}
    (h : i ≠ j) : diff p Q i j = Q i j := by
  simp [diff, h]

omit [Fintype I] in
private theorem small_product (d : A → I → ℝ) (p : I → ℝ) (Q : Matrix I I ℝ) {m : ℝ}
    (hm : dominates d Q m) {i j : I} (hne : col d i ≠ col d j) (k : I) :
    |diff p Q i k| * |diff p Q k j| ≤ (|diff p Q i k| + |diff p Q k j|) * m := by
  by_cases h : col d i = col d k
  · have hk : col d k ≠ col d j := fun e => hne (h.trans e)
    have hkj : |diff p Q k j| ≤ m := by
      rw [off_entry p Q (fun e => hk (congrArg (col d) e))]
      exact hm _ _ hk
    exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) hkj (abs_nonneg _) (by positivity)
  · have hik : |diff p Q i k| ≤ m := by
      rw [off_entry p Q (fun e => h (congrArg (col d) e))]
      exact hm _ _ h
    rw [mul_comm]
    exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) hik (abs_nonneg _) (by positivity)

private theorem same_bit (d : A → I → ℝ) (p : I → ℝ) (hp : bits p)
    (Q : Matrix I I ℝ) (hq : Q * Q = Q) {m : ℝ} (hm : dominates d Q m)
    {i j : I} (hne : col d i ≠ col d j) (he : p i = p j) :
    |Q i j| ≤ radius p Q i j * m := by
  have ij : i ≠ j := fun e => hne (congrArg (col d) e)
  have eq : |(diff p Q * diff p Q) i j| = |Q i j| := by
    unfold diff
    rw [sub_mul, mul_sub, mul_sub, hq, Matrix.sub_apply, Matrix.sub_apply,
      Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul,
      Matrix.diagonal_apply_ne _ ij, ← he]
    rcases hp i with h|h <;> simp [h]
  rw [← eq, Matrix.mul_apply, radius, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k _ => ?_))
  rw [abs_mul]
  exact small_product d p Q hm hne k

private theorem diff_expansion (p : I → ℝ) (Q : Matrix I I ℝ) (i j : I) :
    (∑ k, Q i k * (p k - p j) * Q k j) =
      p i * (p i - p j) * Q i j +
        ∑ k, diff p Q i k * (p k - p j) * diff p Q k j := by
  have eq (k : I) : Q i k * (p k - p j) * Q k j =
      (if i = k then p i * (p i - p j) * Q k j else 0) +
      diff p Q i k * (p k - p j) * diff p Q k j := by
    by_cases h : i = k
    · subst k
      by_cases e : i = j
      · subst j
        simp
      · rw [off_entry p Q e]
        simp [diff]
        ring
    · rw [if_neg h, zero_add, off_entry p Q h]
      by_cases e : k = j
      · subst k
        simp
      · rw [off_entry p Q e]
  simp_rw [eq]
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _)]

private theorem diff_bound (d : A → I → ℝ) (p : I → ℝ) (hp : bits p)
    (Q : Matrix I I ℝ) {m : ℝ} (hm : dominates d Q m)
    {i j : I} (hne : col d i ≠ col d j) :
    |∑ k, diff p Q i k * (p k - p j) * diff p Q k j| ≤ radius p Q i j * m := by
  rw [radius, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k _ => ?_))
  have h : |p k - p j| ≤ 1 := by
    rcases hp k with e|e <;> rcases hp j with f|f <;> rw [e,f] <;> norm_num
  rw [abs_mul, abs_mul]
  refine le_trans ?_ (small_product d p Q hm hne k)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) h) (abs_nonneg _)


private def mainCoeff (d : A → I → ℝ) (p : I → ℝ) (i j : I) : ℝ :=
  margin (col d i) (col d j) * p i * (p i - p j)

omit [Fintype I] [DecidableEq I] in
private theorem main_nonneg (d : A → I → ℝ) (p : I → ℝ) (hp : bits p)
    (ha : pairCondition d p) (i j : I) : 0 ≤ mainCoeff d p i j := by
  unfold mainCoeff
  rcases hp i with h|h
  · simp [h]
  rcases hp j with k|k
  · by_cases e : col d i = col d j
    · simp [e, margin]
    · simpa [h,k] using (ha i j h k e).le
  · simp [h,k]

private theorem control_error (d : A → I → ℝ) (p : I → ℝ) (hp : bits p)
    (Q : Matrix I I ℝ) {m : ℝ} (hm : dominates d Q m) (hm0 : 0 ≤ m) :
    (∑ i, ∑ j, mainCoeff d p i j * Q i j ^ 2) ≤
      interaction d p Q + errorBudget d p Q * m ^ 2 := by
  unfold errorBudget interaction
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum (fun i _ => ?_)
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum (fun j _ => ?_)
  by_cases hne : col d i = col d j
  · simp [mainCoeff, hne, margin]
  let rem := ∑ k, diff p Q i k * (p k - p j) * diff p Q k j
  let g := margin (col d i) (col d j)
  have hb : |g * Q i j * rem| ≤ |g| * radius p Q i j * m ^ 2 := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ |g| * m * (radius p Q i j * m) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hm i j hne) (abs_nonneg _))
          (diff_bound d p hp Q hm hne) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have neg := le_trans (neg_le_abs (g * Q i j * rem)) hb
  rw [diff_expansion]
  change g * p i * (p i - p j) * Q i j ^ 2 ≤ g * Q i j *
    (p i * (p i - p j) * Q i j + rem) + |g| * radius p Q i j * m ^ 2
  linarith only [neg]

private theorem regular_near (d : A → I → ℝ) (p : I → ℝ) (ha : pairCondition d p) :
    ∀ᶠ Q in 𝓝 (Matrix.diagonal p), ∀ i j,
       radius p Q i j < 1 ∧ (p i = 1 → p j = 0 → col d i ≠ col d j →
         errorBudget d p Q < margin (col d i) (col d j)) := by
  have entry (i j : I) : Continuous (fun Q : Matrix I I ℝ => |diff p Q i j|) :=
    ((continuous_id.matrix_elem i j).sub continuous_const).abs
  have rad (i j : I) : Continuous (fun Q => radius p Q i j) :=
    continuous_finset_sum _ (fun k _ => (entry i k).add (entry k j))
  have err : Continuous (fun Q => errorBudget d p Q) :=
    continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun j _ =>
      continuous_const.mul (rad i j)))
  refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
  have small : ∀ᶠ Q in 𝓝 (Matrix.diagonal p), radius p Q i j < 1 :=
    (rad i j).continuousAt.tendsto.eventually_lt_const (by simp [radius, diff])
  by_cases h : p i = 1 ∧ p j = 0 ∧ col d i ≠ col d j
  · have bound : ∀ᶠ Q in 𝓝 (Matrix.diagonal p),
        errorBudget d p Q < margin (col d i) (col d j) :=
      err.continuousAt.tendsto.eventually_lt_const (by
        simpa [errorBudget, radius, diff] using ha i j h.1 h.2.1 h.2.2)
    exact (small.and bound).mono (fun _ hh => ⟨hh.1, fun _ _ _ => hh.2⟩)
  · exact small.mono (fun _ hs => ⟨hs, fun a b e => (h ⟨a,b,e⟩).elim⟩)


private theorem cross_witness (d : A → I → ℝ) (p : I → ℝ) (hp : bits p)
    (Q : Matrix I I ℝ) (hs : Q.transpose = Q) (hq : Q * Q = Q)
    (hr : ∀ i j, radius p Q i j < 1)
    (h : ¬ ∀ i j, col d i ≠ col d j → Q i j = 0) :
    ∃ i j, p i = 1 ∧ p j = 0 ∧ col d i ≠ col d j ∧
      0 < |Q i j| ∧ dominates d Q |Q i j| := by
  classical
  push_neg at h
  obtain ⟨a, b, hab, hn⟩ := h
  let choices := univ.filter fun k : I × I => col d k.1 ≠ col d k.2
  have first : (a, b) ∈ choices := mem_filter.mpr ⟨mem_univ _, hab⟩
  obtain ⟨⟨i,j⟩, he, hmax⟩ := exists_max_image choices
    (fun k => |Q k.1 k.2|) ⟨(a,b), first⟩
  have hne : col d i ≠ col d j := (mem_filter.mp he).2
  have hm : dominates d Q |Q i j| :=
    fun l r hlr => hmax (l,r) (mem_filter.mpr ⟨mem_univ _,hlr⟩)
  have pos : 0 < |Q i j| := lt_of_lt_of_le (abs_pos.mpr hn) (hm a b hab)
  have notSame : p i ≠ p j := by
    intro hbit
    have bound := same_bit d p hp Q hq hm hne hbit
    exact (not_lt_of_ge bound) (mul_lt_of_lt_one_left pos (hr i j))
  rcases hp i with f|f <;> rcases hp j with g|g
  · exact (notSame (f.trans g.symm)).elim
  · exact ⟨j,i,g,f,Ne.symm hne,by rw [flip hs i j]; exact pos,by rw [flip hs i j]; exact hm⟩
  · exact ⟨i,j,f,g,hne,pos,hm⟩
  · exact (notSame (f.trans g.symm)).elim

omit [DecidableEq I] in
private theorem strong_term (d : A → I → ℝ) (p : I → ℝ) (hp : bits p)
    (ha : pairCondition d p) (Q : Matrix I I ℝ) {i j : I} (hi : p i = 1) (hj : p j = 0) :
    margin (col d i) (col d j) * |Q i j| ^ 2 ≤
    ∑ k, ∑ l, mainCoeff d p k l * Q k l ^ 2 := by
  have nn (k l : I) : 0 ≤ mainCoeff d p k l * Q k l ^ 2 :=
    mul_nonneg (main_nonneg d p hp ha k l) (sq_nonneg _)
  have eq : margin (col d i) (col d j) * |Q i j| ^ 2 =
      mainCoeff d p i j * Q i j ^ 2 := by simp [mainCoeff,hi,hj]
  rw [eq]
  refine le_trans ?_ (single_le_sum (f := fun k => ∑ l, mainCoeff d p k l * Q k l ^ 2)
    (fun k _ => sum_nonneg (fun l _ => nn k l)) (mem_univ i))
  exact single_le_sum (fun l _ => nn i l) (mem_univ j)

theorem checkedLocalDrift : localDrift := by
  intro I A _ _ _ d p hp ha
  refine (regular_near d p ha).mono (fun Q hb hs hq => ?_)
  rw [checkedDriftIdentity d p Q hs hq]
  by_cases h : ∀ i j, col d i ≠ col d j → Q i j = 0
  · have z : interaction d p Q = 0 := by
      unfold interaction
      refine sum_eq_zero (fun i _ => sum_eq_zero (fun j _ => ?_))
      by_cases e : col d i = col d j
      · simp [e, margin]
      · simp [h i j e]
    exact ⟨by simp [z], ⟨fun _ => h, fun _ => by simp [z]⟩⟩
  obtain ⟨i,j,hi,hj,hne,hpos,hm⟩ := cross_witness d p hp Q hs hq (fun i j => (hb i j).1) h
  have lower := (strong_term d p hp ha Q hi hj).trans (control_error d p hp Q hm hpos.le)
  have strict := mul_lt_mul_of_pos_right ((hb i j).2 hi hj hne) (sq_pos_of_pos hpos)
  have pos : 0 < 2 * interaction d p Q := by linarith only [lower, strict]
  exact ⟨pos.le, ⟨fun e => (pos.ne' e).elim, fun c => (h c).elim⟩⟩

end
end FrontierRL.Overlap

set_option autoImplicit false

namespace FrontierRL.Descent

open Set
noncomputable section

def distanceSq {I : Type} [Fintype I] (Q P : Matrix I I ℝ) : ℝ :=
  Matrix.trace ((Q - P).transpose * (Q - P))

def frobeniusDistance {I : Type} [Fintype I] (Q P : Matrix I I ℝ) : ℝ :=
  Real.sqrt (distanceSq Q P)

def coordinateDistance {I : Type} [Fintype I] (Q P : Matrix I I ℝ) : ℝ :=
  dist (fun i j => Q i j) (fun i j => P i j)

def projectionAtTrace {I : Type} [Fintype I] (μ : ℝ) (P : Matrix I I ℝ) : Prop :=
  P.transpose = P ∧ P * P = P ∧ P.trace = μ

def EntryDerivative {I : Type} (path : ℝ → Matrix I I ℝ)
    (V : Matrix I I ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => path s i j) (V i j) t

structure ForwardFlow {I : Type} [Fintype I] (μ : ℝ)
    (velocity : Matrix I I ℝ → Matrix I I ℝ) where
  path : Matrix I I ℝ → ℝ → Matrix I I ℝ
  starts : ∀ Q, projectionAtTrace μ Q → path Q 0 = Q
  continuous : ∀ Q, projectionAtTrace μ Q → ContinuousOn (path Q) (Ici 0)
  preserves : ∀ Q, projectionAtTrace μ Q → ∀ t, 0 ≤ t → projectionAtTrace μ (path Q t)
  derivative : ∀ Q, projectionAtTrace μ Q → ∀ t, 0 < t →
    EntryDerivative (path Q) (velocity (path Q t)) t

def LyapunovStableFor {I : Type} [Fintype I] {μ : ℝ}
    {velocity : Matrix I I ℝ → Matrix I I ℝ}
    (distance : Matrix I I ℝ → Matrix I I ℝ → ℝ)
    (flow : ForwardFlow μ velocity) (center : Matrix I I ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ Q, projectionAtTrace μ Q → distance Q center < δ →
    ∀ t, 0 ≤ t → distance (flow.path Q t) center < ε

def radialSign {I : Type} [Fintype I] (μ : ℝ) (P : Matrix I I ℝ)
    (velocity : Matrix I I ℝ → Matrix I I ℝ) (r : ℝ) : Prop :=
  ∀ Q, projectionAtTrace μ Q → frobeniusDistance Q P < r →
    0 ≤ (P * velocity Q).trace

def elementaryStability : Prop :=
  ∀ {I : Type} [Fintype I] (μ : ℝ) (P : Matrix I I ℝ)
    (velocity : Matrix I I ℝ → Matrix I I ℝ) (flow : ForwardFlow μ velocity) (r : ℝ),
    projectionAtTrace μ P → 0 < r → radialSign μ P velocity r →
    LyapunovStableFor frobeniusDistance flow P

def actionD {I A : Type} [Fintype I] [Fintype A]
    (T : A → Matrix I I ℝ) (Q : Matrix I I ℝ) : Matrix I I ℝ :=
  ∑ a, T a * Q * T a

def projectorVelocity {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (Q : Matrix I I ℝ) : Matrix I I ℝ :=
  (1 - Q) * actionD T Q * Q + Q * actionD T Q * (1 - Q)

def changeBasis {I : Type} [Fintype I] (U P : Matrix I I ℝ) : Matrix I I ℝ :=
  U.transpose * P * U

end
end FrontierRL.Descent

namespace FrontierRL.Descent

open Finset Set Filter Topology
noncomputable section

theorem checkedDistanceSum {I : Type} [Fintype I] (Q P : Matrix I I ℝ) :
    distanceSq Q P = ∑ i, ∑ j, (Q i j - P i j) ^ 2 := by
  change (∑ j, ∑ i, (Q i j - P i j) * (Q i j - P i j)) = _
  simp only [← pow_two]
  exact Finset.sum_comm

private theorem distanceSqNonnegative {I : Type} [Fintype I] (Q P : Matrix I I ℝ) :
    0 ≤ distanceSq Q P := by
  rw [checkedDistanceSum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private theorem continuousSq {I : Type} [Fintype I] (P : Matrix I I ℝ) :
    Continuous (fun Q => distanceSq Q P) := by
  unfold distanceSq
  have c : Continuous (fun Q : Matrix I I ℝ => Q - P) := continuous_id.sub continuous_const
  exact (c.matrix_transpose.matrix_mul c).matrix_trace

private theorem continuousDistance {I : Type} [Fintype I] (P : Matrix I I ℝ) :
    Continuous (fun Q => frobeniusDistance Q P) :=
  Real.continuous_sqrt.comp (continuousSq P)

theorem checkedDistanceTrace {I : Type} [Fintype I] (Q P : Matrix I I ℝ)
    (qSym : Q.transpose = Q) (qIdem : Q * Q = Q)
    (pSym : P.transpose = P) (pIdem : P * P = P) :
    distanceSq Q P = Q.trace + P.trace - 2 * (P * Q).trace := by
  unfold distanceSq
  rw [Matrix.transpose_sub, qSym, pSym, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    qIdem, pIdem, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm Q P]
  ring

private theorem derivativeTraceProduct {I : Type} [Fintype I]
    (P : Matrix I I ℝ) (path : ℝ → Matrix I I ℝ) (V : Matrix I I ℝ) (t : ℝ)
    (entry : EntryDerivative path V t) :
    HasDerivAt (fun s => (P * path s).trace) (P * V).trace t := by
  change HasDerivAt (fun s => ∑ i, ∑ j, P i j * path s j i) (∑ i, ∑ j, P i j * V j i) t
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (entry j i).const_mul (P i j)

theorem checkedDistanceDerivative {I : Type} [Fintype I]
    (μ : ℝ) (P : Matrix I I ℝ) (path : ℝ → Matrix I I ℝ) (V : Matrix I I ℝ) (t : ℝ)
    (center : projectionAtTrace μ P) (projectors : ∀ᶠ s in 𝓝 t, projectionAtTrace μ (path s))
    (entry : EntryDerivative path V t) :
    HasDerivAt (fun s => distanceSq (path s) P) (-2 * (P * V).trace) t := by
  have model : HasDerivAt (fun s => μ + P.trace - 2 * (P * path s).trace)
      (-2 * (P * V).trace) t := by
    simpa only [zero_sub, neg_mul] using
      (hasDerivAt_const t (μ + P.trace)).sub ((derivativeTraceProduct P path V t entry).const_mul 2)
  apply model.congr_of_eventuallyEq
  filter_upwards [projectors] with s hs
  rw [checkedDistanceTrace (path s) P hs.1 hs.2.1 center.1 center.2.1, hs.2.2]

private theorem trajectoryDerivative {I : Type} [Fintype I] {μ : ℝ}
    {velocity : Matrix I I ℝ → Matrix I I ℝ} (flow : ForwardFlow μ velocity)
    (P : Matrix I I ℝ) (center : projectionAtTrace μ P)
    (Q : Matrix I I ℝ) (start : projectionAtTrace μ Q) (t : ℝ) (positive : 0 < t) :
    HasDerivAt (fun s => distanceSq (flow.path Q s) P)
      (-2 * (P * velocity (flow.path Q t)).trace) t := by
  have eventuallyPositive : ∀ᶠ s in 𝓝 t, s ∈ Set.Ioi (0 : ℝ) := Ioi_mem_nhds positive
  have projectors : ∀ᶠ s in 𝓝 t, projectionAtTrace μ (flow.path Q s) :=
    eventuallyPositive.mono fun s hs => flow.preserves Q start s hs.le
  exact checkedDistanceDerivative μ P (flow.path Q) _ t center projectors
    (flow.derivative Q start t positive)

private theorem firstHit (f : ℝ → ℝ) (a b level : ℝ) (order : a ≤ b)
    (cont : ContinuousOn f (Icc a b)) (start : f a < level) (finish : level ≤ f b) :
    ∃ t ∈ Icc a b, f t = level ∧ ∀ s ∈ Ico a t, f s < level := by
  have closed : IsClosed (Icc a b ∩ f ⁻¹' ({level} : Set ℝ)) :=
    cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have compact : IsCompact (Icc a b ∩ f ⁻¹' ({level} : Set ℝ)) :=
    isCompact_Icc.of_isClosed_subset closed inter_subset_left
  obtain ⟨u, hu, value⟩ := intermediate_value_Icc order cont ⟨start.le, finish⟩
  obtain ⟨t, ht, least⟩ := compact.exists_isLeast ⟨u, hu, value⟩
  refine ⟨t, ht.1, ht.2, ?_⟩
  intro s hs
  by_contra! overshoot
  have contTo : ContinuousOn f (Icc a s) :=
    cont.mono fun _ hx => ⟨hx.1, (hx.2.trans hs.2.le).trans ht.1.2⟩
  obtain ⟨v, hv, hval⟩ := intermediate_value_Icc hs.1 contTo ⟨start.le, overshoot⟩
  have early : t ≤ v := least ⟨⟨hv.1, (hv.2.trans hs.2.le).trans ht.1.2⟩, hval⟩
  exact (not_lt_of_ge (early.trans hv.2)) hs.2

-- As long as the entire segment stays in the sign neighborhood, the
-- Frobenius distance is nonincreasing on that segment.
theorem checkedSegmentMonotonicity {I : Type} [Fintype I] {μ : ℝ}
    {velocity : Matrix I I ℝ → Matrix I I ℝ} (flow : ForwardFlow μ velocity)
    (P Q : Matrix I I ℝ) (center : projectionAtTrace μ P)
    (start : projectionAtTrace μ Q) (r a b : ℝ)
    (sign : radialSign μ P velocity r) (timeNonneg : 0 ≤ a)
    (timeOrder : a ≤ b)
    (stays : ∀ t ∈ Icc a b, frobeniusDistance (flow.path Q t) P < r) :
    frobeniusDistance (flow.path Q b) P ≤ frobeniusDistance (flow.path Q a) P := by
  let f (t : ℝ) := distanceSq (flow.path Q t) P
  let slope (t : ℝ) := -2 * (P * velocity (flow.path Q t)).trace
  have cont : ContinuousOn f (Icc a b) :=
    (continuousSq P).comp_continuousOn ((flow.continuous Q start).mono
      (fun _ ht => timeNonneg.trans ht.1))
  have deriv (t : ℝ) (ht : t ∈ interior (Icc a b)) :
      HasDerivWithinAt f (slope t) (interior (Icc a b)) t := by
    rw [interior_Icc] at ht
    exact (trajectoryDerivative flow P center Q start t (timeNonneg.trans_lt ht.1)).hasDerivWithinAt
  have nonpos (t : ℝ) (ht : t ∈ interior (Icc a b)) : slope t ≤ 0 := by
    rw [interior_Icc] at ht
    have tNonneg := timeNonneg.trans ht.1.le
    have radial := sign (flow.path Q t) (flow.preserves Q start t tNonneg)
      (stays t ⟨ht.1.le, ht.2.le⟩)
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2 : ℝ) ≤ 0) radial
  have descending := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) cont deriv nonpos
  exact Real.sqrt_le_sqrt (descending (left_mem_Icc.mpr timeOrder)
    (right_mem_Icc.mpr timeOrder) timeOrder)

theorem checkedNoFirstExit {I : Type} [Fintype I] {μ : ℝ}
    {velocity : Matrix I I ℝ → Matrix I I ℝ} (flow : ForwardFlow μ velocity)
    (P Q : Matrix I I ℝ) (center : projectionAtTrace μ P)
    (start : projectionAtTrace μ Q) (r δ T : ℝ)
    (sign : radialSign μ P velocity r) (small : δ < r)
    (near : frobeniusDistance Q P < δ) (timeNonneg : 0 ≤ T) :
    frobeniusDistance (flow.path Q T) P < δ := by
  by_contra! exits
  let f (t : ℝ) := frobeniusDistance (flow.path Q t) P
  have continuous : ContinuousOn f (Icc 0 T) :=
    (continuousDistance P).comp_continuousOn
      ((flow.continuous Q start).mono (fun _ ht => ht.1))
  have inside : f 0 < δ := by
    change frobeniusDistance (flow.path Q 0) P < δ
    rw [flow.starts Q start]
    exact near
  obtain ⟨t, ht, value, before⟩ := firstHit f 0 T δ timeNonneg continuous inside exits
  have stays (s : ℝ) (hs : s ∈ Icc 0 t) : f s < r := by
    rcases lt_or_eq_of_le hs.2 with lt | eq
    · exact (before s ⟨hs.1, lt⟩).trans small
    · exact ((congrArg f eq).trans value).symm ▸ small
  have monotone := checkedSegmentMonotonicity flow P Q center start r 0 t sign le_rfl ht.1 stays
  change f t ≤ f 0 at monotone
  rw [value] at monotone
  exact (not_lt_of_ge monotone) inside

theorem checkedElementaryStability : elementaryStability := by
  intro I _ μ P velocity flow r center rPos sign ε εPos
  let δ := min ε r / 2
  have minPos : 0 < min ε r := lt_min εPos rPos
  have δPos : 0 < δ := half_pos minPos
  have smaller : δ < min ε r := half_lt_self minPos
  refine ⟨δ, δPos, ?_⟩
  intro Q start near t timeNonneg
  exact (checkedNoFirstExit flow P Q center start r δ t sign
    (smaller.trans_le (min_le_right _ _)) near timeNonneg).trans
      (smaller.trans_le (min_le_left _ _))

theorem checkedNoRadialIncrease {I : Type} [Fintype I] {μ : ℝ}
    {velocity : Matrix I I ℝ → Matrix I I ℝ} (flow : ForwardFlow μ velocity)
    (P Q : Matrix I I ℝ) (center : projectionAtTrace μ P)
    (start : projectionAtTrace μ Q) (r : ℝ) (sign : radialSign μ P velocity r)
    (near : frobeniusDistance Q P < r) :
    AntitoneOn (fun t => frobeniusDistance (flow.path Q t) P) (Ici 0) := by
  intro a ha b _ hab
  let δ := (frobeniusDistance Q P + r) / 2
  have δLo : frobeniusDistance Q P < δ := by dsimp [δ]; linarith
  have δHi : δ < r := by dsimp [δ]; linarith
  exact checkedSegmentMonotonicity flow P Q center start r a b sign ha hab fun t ht =>
    (checkedNoFirstExit flow P Q center start r δ t sign δHi δLo (ha.trans ht.1)).trans δHi

end
end FrontierRL.Descent

namespace FrontierRL.Descent

open Finset
noncomputable section

theorem checkedMetricComparison {I : Type} [Fintype I] (Q P : Matrix I I ℝ) :
    coordinateDistance Q P ≤ frobeniusDistance Q P ∧
      frobeniusDistance Q P ≤ (Fintype.card I : ℝ) * coordinateDistance Q P := by
  let ρ := coordinateDistance Q P
  have ρNonneg : 0 ≤ ρ := dist_nonneg
  have coordinates (i j : I) : |Q i j - P i j| ≤ ρ := by
    have outer := (dist_pi_le_iff ρNonneg).mp (show coordinateDistance Q P ≤ ρ from le_rfl) i
    have inner := (dist_pi_le_iff ρNonneg).mp outer j
    simpa only [Real.dist_eq] using inner
  have distNonneg : 0 ≤ frobeniusDistance Q P := Real.sqrt_nonneg _
  constructor
  · change dist (fun i j => Q i j) (fun i j => P i j) ≤ frobeniusDistance Q P
    apply (dist_pi_le_iff distNonneg).mpr
    intro i
    apply (dist_pi_le_iff distNonneg).mpr
    intro j
    rw [Real.dist_eq]
    have row : (Q i j - P i j) ^ 2 ≤ ∑ l, (Q i l - P i l) ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg (Q i l - P i l)) (Finset.mem_univ j)
    have total : (∑ l, (Q i l - P i l) ^ 2) ≤ distanceSq Q P := by
      rw [checkedDistanceSum]
      exact Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg (Q k l - P k l)) (Finset.mem_univ i)
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) distNonneg
    rw [sq_abs, frobeniusDistance, Real.sq_sqrt (distanceSqNonnegative Q P)]
    exact row.trans total
  · have upper : distanceSq Q P ≤ ((Fintype.card I : ℝ) * ρ) ^ 2 := by
      rw [checkedDistanceSum]
      calc
        _ ≤ ∑ _ : I, ∑ _ : I, ρ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          simpa only [sq_abs] using
            pow_le_pow_left₀ (abs_nonneg (Q i j - P i j)) (coordinates i j) 2
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    have bound := Real.sqrt_le_sqrt upper
    rw [Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) ρNonneg)] at bound
    exact bound

theorem checkedEquivalentStability {I : Type} [Fintype I] {μ : ℝ}
    {velocity : Matrix I I ℝ → Matrix I I ℝ}
    (flow : ForwardFlow μ velocity) (P : Matrix I I ℝ) :
    LyapunovStableFor frobeniusDistance flow P ↔ LyapunovStableFor coordinateDistance flow P := by
  let c : ℝ := (Fintype.card I : ℝ) + 1
  have cPos : 0 < c := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have upper (Q : Matrix I I ℝ) : frobeniusDistance Q P ≤ c * coordinateDistance Q P := by
    exact (checkedMetricComparison Q P).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  constructor
  · intro stable ε εPos
    obtain ⟨δ, δPos, stays⟩ := stable ε εPos
    refine ⟨δ / c, div_pos δPos cPos, ?_⟩
    intro Q start near t timeNonneg
    have nearF := (upper Q).trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ cPos).mp near)
    exact (checkedMetricComparison (flow.path Q t) P).1.trans_lt (stays Q start nearF t timeNonneg)
  · intro stable ε εPos
    obtain ⟨δ, δPos, stays⟩ := stable (ε / c) (div_pos εPos cPos)
    refine ⟨δ, δPos, ?_⟩
    intro Q start near t timeNonneg
    have nearC := (checkedMetricComparison Q P).1.trans_lt near
    have later := (lt_div_iff₀ cPos).mp (stays Q start nearC t timeNonneg)
    exact (upper (flow.path Q t)).trans_lt (by simpa only [mul_comm] using later)

theorem checkedCoordinateStability {I : Type} [Fintype I] (μ : ℝ) (P : Matrix I I ℝ)
    (velocity : Matrix I I ℝ → Matrix I I ℝ) (flow : ForwardFlow μ velocity) (r : ℝ)
    (center : projectionAtTrace μ P) (rPos : 0 < r) (sign : radialSign μ P velocity r) :
    LyapunovStableFor coordinateDistance flow P :=
  (checkedEquivalentStability flow P).mp
    (checkedElementaryStability μ P velocity flow r center rPos sign)

theorem checkedDiagonalD {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (d : A → I → ℝ) (Q : Matrix I I ℝ) (i j : I) :
    actionD (fun a => Matrix.diagonal (d a)) Q i j = (∑ a, d a i * d a j) * Q i j := by
  simp only [actionD, Matrix.sum_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem changeBasisMul {I : Type} [Fintype I] [DecidableEq I]
    (U M N : Matrix I I ℝ) (right : U * U.transpose = 1) :
    changeBasis U (M * N) = changeBasis U M * changeBasis U N := by
  symm
  calc
    _ = U.transpose * M * (U * U.transpose) * N * U := by
      simp only [changeBasis, Matrix.mul_assoc]
    _ = _ := by
      rw [right, Matrix.mul_one]
      simp only [changeBasis, Matrix.mul_assoc]

theorem checkedVelocityChangeBasis {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (U Q : Matrix I I ℝ)
    (left : U.transpose * U = 1) (right : U * U.transpose = 1) :
    changeBasis U (projectorVelocity T Q) =
      projectorVelocity (fun a => changeBasis U (T a)) (changeBasis U Q) := by
  have unitSub : changeBasis U (1 - Q) = 1 - changeBasis U Q := by
    unfold changeBasis
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, left]
  have dChange : changeBasis U (actionD T Q) =
      actionD (fun a => changeBasis U (T a)) (changeBasis U Q) := by
    calc
      _ = ∑ a, changeBasis U (T a * Q * T a) := by
        simp only [changeBasis, actionD, Matrix.mul_sum, Matrix.sum_mul]
      _ = _ := by
        unfold actionD
        apply Finset.sum_congr rfl
        intro a _
        rw [changeBasisMul U _ _ right, changeBasisMul U _ _ right]
  calc
    _ = changeBasis U ((1 - Q) * actionD T Q * Q) +
          changeBasis U (Q * actionD T Q * (1 - Q)) := by
      simp only [changeBasis, projectorVelocity, Matrix.mul_add, Matrix.add_mul]
    _ = _ := by
      simp only [projectorVelocity, changeBasisMul U _ _ right, unitSub, dChange]

theorem checkedFrobeniusChangeBasis {I : Type} [Fintype I] [DecidableEq I]
    (U Q P : Matrix I I ℝ) (right : U * U.transpose = 1) :
    frobeniusDistance (changeBasis U Q) (changeBasis U P) = frobeniusDistance Q P := by
  have subChange : changeBasis U Q - changeBasis U P = changeBasis U (Q - P) := by
    simp only [changeBasis, Matrix.mul_sub, Matrix.sub_mul]
  have transChange : (changeBasis U (Q - P)).transpose = changeBasis U (Q - P).transpose := by
    simp only [changeBasis, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have traceChange (M : Matrix I I ℝ) : (changeBasis U M).trace = M.trace := by
    rw [changeBasis, Matrix.trace_mul_cycle, right, Matrix.one_mul]
  unfold frobeniusDistance distanceSq
  rw [subChange, transChange, ← changeBasisMul U _ _ right, traceChange]

end
end FrontierRL.Descent

namespace FrontierRL.Descent

noncomputable section

private theorem traceChangeBasis {I : Type} [Fintype I] [DecidableEq I]
    (U Q : Matrix I I ℝ) (right : U * U.transpose = 1) :
    (changeBasis U Q).trace = Q.trace := by
  rw [changeBasis, Matrix.trace_mul_cycle, right, Matrix.one_mul]

theorem checkedProjectorClassChangeBasis {I : Type} [Fintype I] [DecidableEq I]
    (μ : ℝ) (U Q : Matrix I I ℝ) (right : U * U.transpose = 1)
    (admissible : projectionAtTrace μ Q) : projectionAtTrace μ (changeBasis U Q) := by
  refine ⟨?_, ?_, (traceChangeBasis U Q right).trans admissible.2.2⟩
  · simp only [changeBasis, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, admissible.1]
  · rw [← changeBasisMul U _ _ right, admissible.2.1]

theorem checkedRadialSignFromBasis {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (μ r : ℝ) (T : A → Matrix I I ℝ) (U P : Matrix I I ℝ)
    (left : U.transpose * U = 1) (right : U * U.transpose = 1)
    (sign : radialSign μ (changeBasis U P)
      (projectorVelocity fun a => changeBasis U (T a)) r) :
    radialSign μ P (projectorVelocity T) r := by
  intro Q admissible near
  have transformedNear : frobeniusDistance (changeBasis U Q) (changeBasis U P) < r := by
    rw [checkedFrobeniusChangeBasis U Q P right]
    exact near
  have transferred := sign (changeBasis U Q) (checkedProjectorClassChangeBasis μ U Q right admissible)
    transformedNear
  rw [← checkedVelocityChangeBasis T U Q left right, ← changeBasisMul U _ _ right,
    traceChangeBasis U _ right] at transferred
  exact transferred

theorem checkedAdaptedSignStability {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (μ r : ℝ) (T : A → Matrix I I ℝ) (U P : Matrix I I ℝ)
    (flow : ForwardFlow μ (projectorVelocity T))
    (center : projectionAtTrace μ P) (rPos : 0 < r)
    (left : U.transpose * U = 1) (right : U * U.transpose = 1)
    (sign : radialSign μ (changeBasis U P)
      (projectorVelocity fun a => changeBasis U (T a)) r) :
    LyapunovStableFor frobeniusDistance flow P :=
  checkedElementaryStability μ P (projectorVelocity T) flow r center rPos
    (checkedRadialSignFromBasis μ r T U P left right sign)

end
end FrontierRL.Descent

namespace FrontierRL.Descent

open Set
noncomputable section

theorem checkedVelocityTraceZero {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (Q : Matrix I I ℝ) (idem : Q * Q = Q) :
    (projectorVelocity T Q).trace = 0 := by
  have right : Q * (1 - Q) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, idem, sub_self]
  have left : (1 - Q) * Q = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, idem, sub_self]
  have first : ((1 - Q) * actionD T Q * Q).trace = 0 := by
    rw [Matrix.trace_mul_cycle (1 - Q) (actionD T Q) Q, right, Matrix.zero_mul, Matrix.trace_zero]
  have second : (Q * actionD T Q * (1 - Q)).trace = 0 := by
    rw [Matrix.trace_mul_cycle Q (actionD T Q) (1 - Q), left, Matrix.zero_mul, Matrix.trace_zero]
  rw [projectorVelocity, Matrix.trace_add, first, second, add_zero]

theorem checkedTraceConservation {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (path : ℝ → Matrix I I ℝ)
    (cont : ContinuousOn path (Ici 0))
    (idem : ∀ s, 0 ≤ s → path s * path s = path s)
    (derivative : ∀ s, 0 < s → EntryDerivative path (projectorVelocity T (path s)) s)
    (t : ℝ) (tNonneg : 0 ≤ t) :
    (path t).trace = (path 0).trace := by
  have traceCont : ContinuousOn (fun s => (path s).trace) (Icc 0 t) :=
    (continuous_id.matrix_trace).comp_continuousOn (cont.mono (fun _ hs => hs.1))
  have df (s : ℝ) (hs : s ∈ interior (Icc 0 t)) :
      HasDerivWithinAt (fun r => (path r).trace) ((fun _ : ℝ => (0 : ℝ)) s) (interior (Icc 0 t)) s := by
    have positive : 0 < s := (by simpa only [interior_Icc] using hs : s ∈ Ioo 0 t).1
    have h := derivativeTraceProduct (1 : Matrix I I ℝ) path _ s (derivative s positive)
    simp only [Matrix.one_mul, checkedVelocityTraceZero T (path s) (idem s positive.le)] at h
    exact h.hasDerivWithinAt
  have up := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) traceCont df (fun _ _ => le_rfl)
  have down := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) traceCont df (fun _ _ => le_rfl)
  exact le_antisymm (down (left_mem_Icc.mpr tNonneg) (right_mem_Icc.mpr tNonneg) tNonneg)
    (up (left_mem_Icc.mpr tNonneg) (right_mem_Icc.mpr tNonneg) tNonneg)

-- A constructor from already-supplied paths. Only preservation of symmetry and
-- idempotence is needed here; the vector field supplies conservation of trace.
def checkedForwardFlowFromProjectorPaths {I A : Type}
    [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (μ : ℝ) (path : Matrix I I ℝ → ℝ → Matrix I I ℝ)
    (starts : ∀ Q, projectionAtTrace μ Q → path Q 0 = Q)
    (cont : ∀ Q, projectionAtTrace μ Q → ContinuousOn (path Q) (Ici 0))
    (projectors : ∀ Q, projectionAtTrace μ Q → ∀ t, 0 ≤ t →
      (path Q t).transpose = path Q t ∧ path Q t * path Q t = path Q t)
    (derivative : ∀ Q, projectionAtTrace μ Q → ∀ t, 0 < t →
      EntryDerivative (path Q) (projectorVelocity T (path Q t)) t) :
    ForwardFlow μ (projectorVelocity T) where
  path := path
  starts := starts
  continuous := cont
  preserves := by
    intro Q start t ht
    obtain ⟨sym, idem⟩ := projectors Q start t ht
    have trace := checkedTraceConservation T (path Q) (cont Q start)
      (fun s hs => (projectors Q start s hs).2) (derivative Q start) t ht
    rw [starts Q start, start.2.2] at trace
    exact ⟨sym, idem, trace⟩
  derivative := derivative

end
end FrontierRL.Descent

set_option autoImplicit false

namespace FrontierRL.Sufficient

open Set

def stabilityFromCriterion : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ)
    (flow : Descent.ForwardFlow P.trace (Descent.projectorVelocity T)),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) →
    P.transpose = P → P * P = P →
    (∀ a, P * T a = T a * P) →
    Composition.strictRetainedOmitted (Coordinates.conjugate O P) d →
    Descent.LyapunovStableFor Descent.frobeniusDistance flow P

def stabilityFromLocalMaximum : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ)
    (flow : Descent.ForwardFlow P.trace (Descent.projectorVelocity T)),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) →
    P.transpose = P → P * P = P →
    Coordinates.fixedTraceLocalMaximum T P →
    Descent.LyapunovStableFor Descent.frobeniusDistance flow P

end FrontierRL.Sufficient

namespace FrontierRL.Sufficient

open Set Filter
open scoped Topology
noncomputable section

private theorem diagonalVelocity {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (d : A → I → ℝ) (Q : Matrix I I ℝ) :
    Descent.projectorVelocity (fun a => Matrix.diagonal (d a)) Q = Overlap.speed d Q := by
  have weighted : Descent.actionD (fun a => Matrix.diagonal (d a)) Q = Overlap.weighted d Q := by
    ext i j
    exact Descent.checkedDiagonalD d Q i j
  simp only [Descent.projectorVelocity, Overlap.speed, weighted]

theorem checkedDiagonalRadialRadius {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (μ : ℝ) (d : A → I → ℝ) (p : I → ℝ)
    (bits : Overlap.bits p) (pair : Overlap.pairCondition d p) :
    ∃ r > 0, Descent.radialSign μ (Matrix.diagonal p)
      (Descent.projectorVelocity fun a => Matrix.diagonal (d a)) r := by
  let D : Matrix I I ℝ := Matrix.diagonal p
  let centered : I → I → ℝ := fun i j => D i j
  have eventually : ∀ᶠ Q : I → I → ℝ in 𝓝 centered,
      (Matrix.of Q).transpose = Matrix.of Q → Matrix.of Q * Matrix.of Q = Matrix.of Q →
        0 ≤ (D * Overlap.speed d (Matrix.of Q)).trace :=
    (Overlap.checkedLocalDrift d p bits pair).mono fun _ h hs hi => (h hs hi).1
  obtain ⟨r, pos, sign⟩ := Metric.eventually_nhds_iff.mp eventually
  refine ⟨r, pos, ?_⟩
  intro Q valid near
  have distNear : dist (fun i j => Q i j) centered < r :=
    (Descent.checkedMetricComparison Q D).1.trans_lt near
  rw [diagonalVelocity]
  exact sign distNear valid.1 valid.2.1

theorem checkedAdaptedRadialRadius {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (μ : ℝ) (T : A → Matrix I I ℝ) (P U : Matrix I I ℝ) (d : A → I → ℝ) (p : I → ℝ)
    (uLeft : U.transpose * U = 1) (uRight : U * U.transpose = 1)
    (projector : Coordinates.conjugate U P = Matrix.diagonal p)
    (actions : ∀ a, Coordinates.conjugate U (T a) = Matrix.diagonal (d a))
    (bits : Overlap.bits p) (pair : Overlap.pairCondition d p) :
    ∃ r > 0, Descent.radialSign μ P (Descent.projectorVelocity T) r := by
  obtain ⟨r, pos, sign⟩ := checkedDiagonalRadialRadius μ d p bits pair
  refine ⟨r, pos, Descent.checkedRadialSignFromBasis μ r T U P uLeft uRight ?_⟩
  change Descent.radialSign μ (Coordinates.conjugate U P)
    (Descent.projectorVelocity fun a => Coordinates.conjugate U (T a)) r
  simpa only [projector, actions] using sign

theorem checkedOriginalRadialRadius {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (μ : ℝ) (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ)
    (oLeft : O.transpose * O = 1) (oRight : O * O.transpose = 1)
    (known : ∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a))
    (pSym : P.transpose = P) (pIdem : P * P = P)
    (commutes : ∀ a, P * T a = T a * P)
    (criterion : Composition.strictRetainedOmitted (Coordinates.conjugate O P) d) :
    ∃ r > 0, Descent.radialSign μ P (Descent.projectorVelocity T) r := by
  obtain ⟨U, index, uLeft, uRight, projection, actions⟩ :=
    Coordinates.checkedOriginalIndexedCoordinates T P O d oLeft oRight known pSym pIdem commutes
  let p (j : I) := Coordinates.bit (index j).1.2
  let eigenvalues (a : A) (j : I) := (index j).1.1.val a
  have bits : Overlap.bits p := by
    intro j
    cases h : (index j).1.2 <;> simp [p, Coordinates.bit, h]
  have diagonalIdem := (Composition.movedProjector P O oRight pSym pIdem).2
  have diagonalCommutes := (Composition.commutationTransfer T P O d oRight known).mp commutes
  have pair : Margins.pairCondition eigenvalues p :=
    (Composition.marginCriterionTransfer (Coordinates.conjugate O P) d index
      diagonalIdem diagonalCommutes).mpr criterion
  exact checkedAdaptedRadialRadius μ T P U eigenvalues p uLeft uRight projection actions bits pair

theorem checkedStableFromCriterion : stabilityFromCriterion := by
  intro I A _ _ _ T P O d flow oLeft oRight known pSym pIdem commutes criterion
  obtain ⟨r, pos, sign⟩ := checkedOriginalRadialRadius P.trace T P O d oLeft oRight known
    pSym pIdem commutes criterion
  exact Descent.checkedElementaryStability P.trace P (Descent.projectorVelocity T) flow r
    ⟨pSym, pIdem, rfl⟩ pos sign

theorem checkedStableFromLocalMaximum : stabilityFromLocalMaximum := by
  intro I A _ _ _ T P O d flow oLeft oRight known pSym pIdem maximum
  obtain ⟨commutes, criterion⟩ :=
    (Composition.checkedStructuralClassification T P O d oLeft oRight known pSym pIdem).mp maximum
  exact checkedStableFromCriterion T P O d flow oLeft oRight known pSym pIdem commutes criterion

end
end FrontierRL.Sufficient

set_option autoImplicit false

namespace FrontierRL.MixedEscape

noncomputable section

def distanceSq {I : Type} [Fintype I] (Q P : Matrix I I ℝ) : ℝ :=
  ((Q - P) * (Q - P)).trace

def HasQuadraticWitness {I : Type} [Fintype I]
    (score : Matrix I I ℝ → ℝ) (P : Matrix I I ℝ) : Prop :=
  ∃ a > 0, ∀ r > 0, ∃ Q : Matrix I I ℝ,
    Q.transpose = Q ∧ Q * Q = Q ∧ Q.trace = P.trace ∧
    0 < distanceSq Q P ∧ distanceSq Q P < r ∧ a * distanceSq Q P < score Q - score P

def diagonalWitness : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (d : A → I → ℝ) (P : Matrix I I ℝ),
    P.transpose = P → P * P = P →
    (∃ a, P * Matrix.diagonal (d a) ≠ Matrix.diagonal (d a) * P) →
    HasQuadraticWitness (Invariant.projectorScore d) P

def originalWitness : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) →
    P.transpose = P → P * P = P →
    (∃ a, P * T a ≠ T a * P) →
    HasQuadraticWitness (Coordinates.score T) P

end
end FrontierRL.MixedEscape

namespace FrontierRL.MixedEscape

open Finset
noncomputable section

private theorem smallStep (p ε : ℝ) (hp : 0 < p) (hp' : p < 1) (hε : 0 < ε) :
    ∃ h, 0 < h ∧ h < ε ∧ h < p ∧ h < 1 - p := by
  let m := min ε (min p (1 - p))
  have mPos : 0 < m := lt_min hε (lt_min hp (sub_pos.mpr hp'))
  have small : m / 2 < m := half_lt_self mPos
  exact ⟨m / 2, half_pos mPos, small.trans_le (min_le_left _ _),
    small.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    small.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩

theorem checkedCompressionDichotomy {A K : Type} [Fintype A] [Fintype K]
    (x b : A → ℝ) (c : A → K → ℝ) (p : ℝ) (pPos : 0 < p) (pLt : p < 1) :
    Invariant.InteriorMax (Invariant.compressionScore x b c) p ∨
      ∃ g > 0, ∀ ε > 0, ∃ t, 0 < t ∧ t < 1 ∧ 0 < |t - p| ∧ |t - p| < ε ∧
        g * (t - p) ^ 2 < Invariant.compressionScore x b c t - Invariant.compressionScore x b c p := by
  let S := Invariant.slopeEnergy x b
  let C := Invariant.crossEnergy c
  by_cases hS : 0 < S
  · refine Or.inr ⟨S / 2, half_pos hS, ?_⟩
    intro ε εPos
    obtain ⟨h, hPos, hε, hp, hp'⟩ := smallStep p ε pPos pLt εPos
    have plusAbs : |p + h - p| = h := by rw [add_sub_cancel_left, abs_of_pos hPos]
    have minusAbs : |p - h - p| = h := by rw [show p - h - p = -h by ring, abs_neg, abs_of_pos hPos]
    have gain : (S / 2) * h ^ 2 <
        (Invariant.compressionScore x b c (p + h) - Invariant.compressionScore x b c p) ∨
      (S / 2) * h ^ 2 <
        (Invariant.compressionScore x b c (p - h) - Invariant.compressionScore x b c p) := by
      by_contra! bounded
      have product : 0 < S * h ^ 2 := mul_pos hS (sq_pos_of_pos hPos)
      have midpoint := Invariant.scoreMidpoint x b c p h
      change _ = _ + (2 * h ^ 2) * S at midpoint
      nlinarith only [bounded.1, bounded.2, midpoint, product]
    rcases gain with right | left
    · refine ⟨p + h, by linarith, by linarith, by simpa only [plusAbs] using hPos, by simpa only [plusAbs] using hε, ?_⟩
      rwa [add_sub_cancel_left]
    · refine ⟨p - h, by linarith, by linarith, by simpa only [minusAbs] using hPos, by simpa only [minusAbs] using hε, ?_⟩
      rwa [show p - h - p = -h by ring, neg_sq]
  have zeroSlope : S = 0 := le_antisymm (le_of_not_gt hS)
    (Invariant.squareSumNonneg (fun a => x a - b a))
  have same : b = x := by
    funext a
    exact (sub_eq_zero.mp (Invariant.squareSumZero (fun j => x j - b j) zeroSlope a)).symm
  subst b
  by_cases hC : 0 < C
  · refine Or.inr ⟨C, hC, ?_⟩
    intro ε εPos
    obtain ⟨h, hPos, hε, hp, _⟩ := smallStep p ε pPos pLt εPos
    have minusAbs : |p - h - p| = h := by rw [show p - h - p = -h by ring, abs_neg, abs_of_pos hPos]
    refine ⟨p - h, by linarith, by linarith, by simpa only [minusAbs] using hPos, by simpa only [minusAbs] using hε, ?_⟩
    have hLtOne : h < 1 := hp.trans pLt
    have strict := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hLtOne hPos) hC
    rw [Invariant.scoreWithEqualSlope, Invariant.scoreWithEqualSlope]
    change C * (p - h - p) ^ 2 < _ + 2 * (1 - (p - h)) * C - (_ + 2 * (1 - p) * C)
    rw [show p - h - p = -h by ring, neg_sq]
    nlinarith only [strict, mul_pos hC hPos]
  have zeroCross : C = 0 := le_antisymm (le_of_not_gt hC)
    (Finset.sum_nonneg fun a _ => Invariant.squareSumNonneg (c a))
  refine Or.inl ⟨pPos, pLt, 1, zero_lt_one, fun t _ _ _ => ?_⟩
  rw [Invariant.scoreWithEqualSlope, Invariant.scoreWithEqualSlope]
  change _ + 2 * (1 - t) * C ≤ _ + 2 * (1 - p) * C
  simp only [zeroCross, mul_zero, add_zero, le_refl]

private theorem rootProductBound (t p : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hp : 0 < p) (hp' : p < 1) :
    |Real.sqrt (t * (1 - t)) - Real.sqrt (p * (1 - p))| ≤
      |t - p| / Real.sqrt (p * (1 - p)) := by
  let rt := Real.sqrt (t * (1 - t))
  let rp := Real.sqrt (p * (1 - p))
  have rtNonneg : 0 ≤ rt := Real.sqrt_nonneg _
  have rpPos : 0 < rp := Real.sqrt_pos.2 (mul_pos hp (sub_pos.2 hp'))
  have product : (rt - rp) * (rt + rp) = (t - p) * (1 - t - p) := by
    calc
      _ = rt ^ 2 - rp ^ 2 := by ring
      _ = _ := by
        dsimp [rt, rp]
        rw [Real.sq_sqrt (mul_nonneg ht.le (sub_nonneg.2 ht'.le)),
          Real.sq_sqrt (mul_nonneg hp.le (sub_nonneg.2 hp'.le))]
        ring
  have tail : |1 - t - p| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  apply (le_div_iff₀ rpPos).2
  change |rt - rp| * rp ≤ |t - p|
  calc
    _ ≤ |rt - rp| * (rt + rp) := by gcongr; exact le_add_of_nonneg_left rtNonneg
    _ = |(rt - rp) * (rt + rp)| := by
      rw [abs_mul, abs_of_nonneg (add_nonneg rtNonneg rpPos.le)]
    _ = |t - p| * |1 - t - p| := by rw [product, abs_mul]
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) tail

private theorem entryFormula {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    {P : Matrix I I ℝ} {i : I} (frame : Invariant.SplitFrame K P i)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) (j l : I) :
    let e (k : I) : ℝ := if k = i then 1 else 0
    Invariant.rotatedProjection frame t j l =
      t * (e j * e l) + (1 - t) * (frame.v j * frame.v l) +
        Real.sqrt (t * (1 - t)) * (e j * frame.v l + frame.v j * e l) +
        ∑ k, frame.w k j * frame.w k l := by
  intro e
  rw [Invariant.rotatedProjection, Invariant.reconstructedEntries]
  simp only [Invariant.mixedColumn]
  change (Real.sqrt t * e j + Real.sqrt (1 - t) * frame.v j) *
      (Real.sqrt t * e l + Real.sqrt (1 - t) * frame.v l) + _ = _
  rw [Real.sqrt_mul ht.le]
  have tSq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have endSq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.2 ht'.le)
  linear_combination (e j * e l) * tSq + (frame.v j * frame.v l) * endSq

private theorem curveCenter {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    {P : Matrix I I ℝ} {i : I} (frame : Invariant.SplitFrame K P i)
    (αNonneg : 0 ≤ frame.α) (βNonneg : 0 ≤ frame.β) :
    Invariant.rotatedProjection frame (frame.α ^ 2) = P := by
  have βSq : 1 - frame.α ^ 2 = frame.β ^ 2 := by linarith [frame.normalized]
  ext j l
  rw [Invariant.rotatedProjection, Invariant.reconstructedEntries, frame.projectorEntries j l,
    Real.sqrt_sq αNonneg, βSq, Real.sqrt_sq βNonneg]

private theorem baseCoordinate {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    {P : Matrix I I ℝ} {i : I} (frame : Invariant.SplitFrame K P i) :
    P i i = frame.α ^ 2 := by
  rw [frame.projectorEntries]
  simp [Invariant.mixedColumn, frame.axisV, frame.axisW, pow_two]

private theorem curveSymmetric {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    {P : Matrix I I ℝ} {i : I} (frame : Invariant.SplitFrame K P i) (t : ℝ) :
    (Invariant.rotatedProjection frame t).transpose = Invariant.rotatedProjection frame t := by
  simp [Invariant.rotatedProjection, Matrix.transpose_mul]

private theorem squaredTraceEntries {I : Type} [Fintype I]
    {Q P : Matrix I I ℝ} (qSym : Q.transpose = Q) (pSym : P.transpose = P) :
    distanceSq Q P = ∑ j, ∑ l, (Q j l - P j l) ^ 2 := by
  unfold distanceSq Matrix.trace
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  have qEntry : Q l j = Q j l := congrFun (congrFun qSym j) l
  have pEntry : P l j = P j l := congrFun (congrFun pSym j) l
  simp only [Matrix.sub_apply, qEntry, pEntry, pow_two]

end
end FrontierRL.MixedEscape

namespace FrontierRL.MixedEscape

open Finset
noncomputable section

theorem checkedCurveDistanceQuadratic {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    {P : Matrix I I ℝ} {i : I} (frame : Invariant.SplitFrame K P i)
    (pSym : P.transpose = P) (αNonneg : 0 ≤ frame.α) (βNonneg : 0 ≤ frame.β)
    (pPos : 0 < P i i) (pLt : P i i < 1) :
    ∃ C > 0, ∀ t, 0 < t → t < 1 →
      (t - P i i) ^ 2 ≤ distanceSq (Invariant.rotatedProjection frame t) P ∧
      distanceSq (Invariant.rotatedProjection frame t) P ≤ C * (t - P i i) ^ 2 := by
  let p := P i i
  let Q := Invariant.rotatedProjection frame
  have center : Q p = P := by
    change Invariant.rotatedProjection frame (P i i) = P
    rw [baseCoordinate frame]
    exact curveCenter frame αNonneg βNonneg
  let e (j : I) : ℝ := if j = i then 1 else 0
  let L (j l : I) : ℝ := |e j * e l - frame.v j * frame.v l| +
    |e j * frame.v l + frame.v j * e l| / Real.sqrt (p * (1 - p))
  let C : ℝ := 1 + ∑ j, ∑ l, L j l ^ 2
  have CPos : 0 < C := by
    dsimp only [C]
    have nonneg : 0 ≤ ∑ j, ∑ l, L j l ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  refine ⟨C, CPos, ?_⟩
  intro t ht ht'
  have deltaBound (j l : I) : |Q t j l - P j l| ≤ |t - p| * L j l := by
    have pEntry : P j l = Q p j l := congrFun (congrFun center.symm j) l
    have difference : Q t j l - P j l =
        (t - p) * (e j * e l - frame.v j * frame.v l) +
          (Real.sqrt (t * (1 - t)) - Real.sqrt (p * (1 - p))) *
            (e j * frame.v l + frame.v j * e l) := by
      rw [pEntry]
      change Invariant.rotatedProjection frame t j l - Invariant.rotatedProjection frame p j l = _
      rw [entryFormula frame t ht ht', entryFormula frame p pPos pLt]
      change t * (e j * e l) + (1 - t) * (frame.v j * frame.v l) + _ + _ -
        (p * (e j * e l) + (1 - p) * (frame.v j * frame.v l) + _ + _) = _
      ring
    rw [difference]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ |t - p| * |e j * e l - frame.v j * frame.v l| +
          (|t - p| / Real.sqrt (p * (1 - p))) * |e j * frame.v l + frame.v j * e l| :=
        add_le_add_left (mul_le_mul_of_nonneg_right (rootProductBound t p ht ht' pPos pLt)
          (abs_nonneg _)) _
      _ = _ := by unfold L; ring
  have diag : Q t i i = t := by
    change Invariant.rotatedProjection frame t i i = t
    rw [entryFormula frame t ht ht']
    simp [frame.axisV, frame.axisW]
  change (t - p) ^ 2 ≤ distanceSq (Q t) P ∧ distanceSq (Q t) P ≤ C * (t - p) ^ 2
  rw [squaredTraceEntries (curveSymmetric frame t) pSym]
  constructor
  · calc
      (t - p) ^ 2 = (Q t i i - P i i) ^ 2 := by rw [diag]
      _ ≤ ∑ l, (Q t i l - P i l) ^ 2 :=
        Finset.single_le_sum (fun l _ => sq_nonneg (Q t i l - P i l)) (Finset.mem_univ i)
      _ ≤ ∑ j, ∑ l, (Q t j l - P j l) ^ 2 :=
        Finset.single_le_sum (fun j _ => sum_nonneg (fun l _ => sq_nonneg
          (Q t j l - P j l))) (Finset.mem_univ i)
  · calc
      _ ≤ ∑ j, ∑ l, (t - p) ^ 2 * L j l ^ 2 := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
        have bound := pow_le_pow_left₀ (abs_nonneg _) (deltaBound j l) 2
        rwa [sq_abs, mul_pow, sq_abs] at bound
      _ = (∑ j, ∑ l, L j l ^ 2) * (t - p) ^ 2 := by
        simp_rw [← Finset.mul_sum]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        dsimp only [C]
        linarith

theorem checkedDiagonalQuadraticWitness : diagonalWitness := by
  intro I A _ _ _ d P pSym pIdem hNot
  by_contra noWitness
  obtain ⟨a, noncommutes⟩ := hNot
  apply noncommutes
  apply Invariant.checkedDiagonalNecessity (K := I) P d pSym pIdem ?_ a
  intro i pPos pLt
  obtain ⟨frame, αNonneg, βNonneg, traceValue, admissible⟩ :=
    Invariant.canonicalSplit P pSym pIdem i pPos pLt
  let p := frame.α ^ 2
  let Q := Invariant.rotatedProjection frame
  let scalar := Invariant.compressionScore (fun a => d a i)
    (fun a => Invariant.diagonalForm (d a) frame.v frame.v)
    (fun a k => Invariant.diagonalForm (d a) (frame.w k) frame.v)
  have pEq : P i i = p := baseCoordinate frame
  have pPos' : 0 < p := pEq ▸ pPos
  have pLt' : p < 1 := pEq ▸ pLt
  have base : Q p = P := curveCenter frame αNonneg βNonneg
  have scoreAt (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      Invariant.projectorScore d (Q t) = scalar t + Invariant.fixedScore d frame.w :=
    Invariant.checkedExactScore d i (Real.sqrt t) (Real.sqrt (1 - t)) t frame.v frame.w
      frame.axisV frame.axisW (Real.sq_sqrt ht.le) (Real.sq_sqrt (sub_nonneg.2 ht'.le))
  have dichotomy : Invariant.InteriorMax scalar p ∨
      ∃ g > 0, ∀ ε > 0, ∃ t, 0 < t ∧ t < 1 ∧ 0 < |t - p| ∧ |t - p| < ε ∧
        g * (t - p) ^ 2 < scalar t - scalar p :=
    checkedCompressionDichotomy _ _ _ p pPos' pLt'
  rcases dichotomy with localMax | ⟨g, gPos, ascend⟩
  · exact ⟨frame, localMax⟩
  exfalso
  apply noWitness
  obtain ⟨C, CPos, bounds⟩ :=
    checkedCurveDistanceQuadratic frame pSym αNonneg βNonneg pPos pLt
  refine ⟨g / C, div_pos gPos CPos, ?_⟩
  intro r rPos
  let ε := min 1 (r / C)
  have εPos : 0 < ε := lt_min zero_lt_one (div_pos rPos CPos)
  obtain ⟨t, ht, ht', punctured, close, gain⟩ := ascend ε εPos
  obtain ⟨lo, hi⟩ := bounds t ht ht'
  rw [pEq] at lo hi
  have sqPos : 0 < (t - p) ^ 2 := sq_pos_of_ne_zero (abs_pos.mp punctured)
  have belowOne : |t - p| < 1 := close.trans_le (min_le_left _ _)
  have belowRadius : |t - p| < r / C := close.trans_le (min_le_right _ _)
  have squareSmall : (t - p) ^ 2 ≤ |t - p| := by
    rw [← sq_abs]
    nlinarith only [mul_nonneg (abs_nonneg (t - p)) (sub_nonneg.mpr belowOne.le)]
  have radius : distanceSq (Q t) P < r := by
    apply hi.trans_lt
    simpa only [mul_comm C] using (lt_div_iff₀ CPos).mp (squareSmall.trans_lt belowRadius)
  have traceEq : (Q t).trace = P.trace :=
    (admissible t ht ht').2.trans (((congrArg Matrix.trace base).symm).trans
      (admissible p pPos' pLt').2).symm
  refine ⟨Q t, curveSymmetric frame t, (admissible t ht ht').1, traceEq, sqPos.trans_le lo,
    radius, ?_⟩
  have weighted : (g / C) * distanceSq (Q t) P ≤ g * (t - p) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hi (div_nonneg gPos.le CPos.le)).trans_eq ?_
    field_simp
  have baseScore : Invariant.projectorScore d P = scalar p + Invariant.fixedScore d frame.w :=
    (congrArg (Invariant.projectorScore d) base).symm.trans (scoreAt p pPos' pLt')
  have scoreGain : Invariant.projectorScore d (Q t) - Invariant.projectorScore d P =
      scalar t - scalar p := by
    rw [scoreAt t ht ht', baseScore]
    ring
  exact weighted.trans_lt (scoreGain.symm ▸ gain)

private theorem distanceChangeBasis {I : Type} [Fintype I] [DecidableEq I]
    (U Q P : Matrix I I ℝ) (orth : U * U.transpose = 1) :
    distanceSq (Coordinates.conjugate U Q) (Coordinates.conjugate U P) = distanceSq Q P := by
  have subtract : Coordinates.conjugate U Q - Coordinates.conjugate U P =
      Coordinates.conjugate U (Q - P) := by
    simp only [Coordinates.conjugate, Matrix.mul_sub, Matrix.sub_mul]
  unfold distanceSq
  rw [subtract, ← Coordinates.conjugateProduct U _ _ orth, Coordinates.conjugateTrace U _ orth]

theorem checkedOriginalQuadraticWitness : originalWitness := by
  intro I A _ _ _ T P O d oLeft oRight known pSym pIdem hNot
  let D := Coordinates.conjugate O P
  have dSym : D.transpose = D := by
    change (Coordinates.conjugate O P).transpose = _
    rw [Coordinates.conjugateTranspose, pSym]
  have dIdem : D * D = D := by
    change Coordinates.conjugate O P * Coordinates.conjugate O P = _
    rw [← Coordinates.conjugateProduct O _ _ oRight, pIdem]
  obtain ⟨b, bad⟩ := hNot
  have noncommutes : D * Matrix.diagonal (d b) ≠ Matrix.diagonal (d b) * D := by
    intro h
    change Coordinates.conjugate O P * Matrix.diagonal (d b) =
      Matrix.diagonal (d b) * Coordinates.conjugate O P at h
    rw [← known b, ← Coordinates.conjugateProduct O _ _ oRight,
      ← Coordinates.conjugateProduct O _ _ oRight] at h
    apply bad
    simpa only [Coordinates.conjugateInverse O _ oRight] using
      (congrArg (Coordinates.conjugate O.transpose) h)
  obtain ⟨a, aPos, witness⟩ := checkedDiagonalQuadraticWitness d D dSym dIdem ⟨b, noncommutes⟩
  refine ⟨a, aPos, ?_⟩
  intro r rPos
  obtain ⟨R, rSym, rIdem, traceEq, nonzero, near, gain⟩ := witness r rPos
  let Q := Coordinates.conjugate O.transpose R
  have reverseOrth : O.transpose * O.transpose.transpose = 1 := by simpa only
    [Matrix.transpose_transpose] using oLeft
  have qSym : Q.transpose = Q := by
    change (Coordinates.conjugate O.transpose R).transpose = _
    rw [Coordinates.conjugateTranspose, rSym]
  have qIdem : Q * Q = Q := by
    change Coordinates.conjugate O.transpose R * Coordinates.conjugate O.transpose R = _
    rw [← Coordinates.conjugateProduct O.transpose _ _ reverseOrth, rIdem]
  have qTrace : Q.trace = P.trace :=
    (Coordinates.conjugateTrace O.transpose R reverseOrth).trans
      (traceEq.trans (Coordinates.conjugateTrace O P oRight))
  have changeQ : Coordinates.conjugate O Q = R := by
    simpa only [Matrix.transpose_transpose] using
      Coordinates.conjugateInverse O.transpose R reverseOrth
  have distEq : distanceSq R D = distanceSq Q P := by
    rw [← changeQ]
    exact distanceChangeBasis O Q P oRight
  have scoreEq (M : Matrix I I ℝ) :
      Invariant.projectorScore d (Coordinates.conjugate O M) = Coordinates.score T M := by
    simpa only [known] using Coordinates.checkedScoreTransfer T O M oRight
  have qScore : Invariant.projectorScore d R = Coordinates.score T Q := changeQ ▸ scoreEq Q
  rw [distEq, qScore, scoreEq P] at gain
  exact ⟨Q, qSym, qIdem, qTrace, distEq ▸ nonzero, distEq ▸ near, gain⟩

end
end FrontierRL.MixedEscape

set_option autoImplicit false

namespace FrontierRL.Radial

open Finset Filter
open scoped Topology
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

def actionD (T : A → Matrix I I ℝ) (X : Matrix I I ℝ) : Matrix I I ℝ :=
  ∑ a, T a * X * T a

def speed (T : A → Matrix I I ℝ) (Q : Matrix I I ℝ) : Matrix I I ℝ :=
  (1 - Q) * actionD T Q * Q + Q * actionD T Q * (1 - Q)

def score (T : A → Matrix I I ℝ) (P : Matrix I I ℝ) : ℝ :=
  ∑ a, Matrix.trace (P * T a * P * T a)

def radialIdentity : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P Q : Matrix I I ℝ), P * P = P → Q * Q = Q →
    speed T P = 0 →
    let E := Q - P
    (E * speed T Q).trace - (score T Q - score T P) =
      -2 * (E * E * E * actionD T P).trace +
        ((1 - (Q + Q)) * (E * E) * actionD T E).trace

def radialBound : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P : Matrix I I ℝ), P.transpose = P → P * P = P →
    speed T P = 0 → ∃ C ≥ 0, ∀ Q : Matrix I I ℝ, Q.transpose = Q → Q * Q = Q →
    |((Q - P) * speed T Q).trace - (score T Q - score T P)| ≤
      C * Real.sqrt (((Q - P) * (Q - P)).trace) ^ 3

end
end FrontierRL.Radial

namespace FrontierRL.Radial

open Finset Filter
open scoped Topology
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

private def tangent (Q X : Matrix I I ℝ) : Matrix I I ℝ :=
  (1 - Q) * X * Q + Q * X * (1 - Q)

private theorem adjoint (Q X Y : Matrix I I ℝ) :
    (X * tangent Q Y).trace = (tangent Q X * Y).trace := by
  simp only [tangent, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  rw [Matrix.trace_mul_cycle' X _ Q, Matrix.trace_mul_cycle' X _ (1 - Q)]
  simp only [Matrix.mul_assoc, add_comm]

private theorem normal (P Q : Matrix I I ℝ) (hp : P * P = P) (hq : Q * Q = Q) :
    tangent Q (Q - P) = (Q - P) + (1 - (Q + Q)) * ((Q - P) * (Q - P)) := by
  have qq (Y : Matrix I I ℝ) : Q * (Q * Y) = Q * Y := by rw [← Matrix.mul_assoc, hq]
  simp only [tangent, sub_mul, mul_sub, add_mul, one_mul, mul_one,
    Matrix.mul_assoc, qq, hp, hq]
  abel

omit [DecidableEq I] in
private theorem d_sub (T : A → Matrix I I ℝ) (Q P : Matrix I I ℝ) :
    actionD T (Q - P) = actionD T Q - actionD T P := by
  simp only [actionD, Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib]

omit [DecidableEq I] in
private theorem swap (T : A → Matrix I I ℝ) (Q P : Matrix I I ℝ) :
    (Q * actionD T P).trace = (P * actionD T Q).trace := by
  simp only [actionD, Matrix.mul_sum, Matrix.trace_sum]
  refine sum_congr rfl fun a _ => ?_
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Q * T a) (P * T a)

omit [DecidableEq I] in
private theorem trace_score (T : A → Matrix I I ℝ) (P : Matrix I I ℝ) :
    (P * actionD T P).trace = score T P := by
  simp only [actionD, score, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_assoc]

theorem checkedRadialIdentity : radialIdentity := by
  intro I A _ _ _ T P Q hp hq hs
  let E := Q - P
  let W := (1 - (Q + Q)) * (E * E)
  let Z := (1 - (P + P)) * (E * E)
  have tn : tangent P (P - Q) = -E + Z := by
    rw [normal Q P hq hp, ← neg_sub Q P, neg_mul_neg]
  have ss : tangent P (actionD T P) = 0 := hs
  have zero := adjoint P (P - Q) (actionD T P)
  rw [ss, mul_zero, Matrix.trace_zero, tn, add_mul, neg_mul,
    Matrix.trace_add, Matrix.trace_neg] at zero
  have delta : W - Z = -(E * E * E) - E * E * E := by
    rw [show W - Z = ((1 - (Q + Q)) - (1 - (P + P))) * (E * E) by rw [sub_mul]]
    rw [show (1 : Matrix I I ℝ) - (Q + Q) - (1 - (P + P)) = -E - E by unfold E; abel]
    rw [sub_mul, neg_mul, Matrix.mul_assoc E E E]
  have tdelta := congrArg (fun X : Matrix I I ℝ => (X * actionD T P).trace) delta
  simp only [sub_mul, neg_mul, Matrix.trace_sub, Matrix.trace_neg] at tdelta
  change (E * tangent Q (actionD T Q)).trace - (score T Q - score T P) =
    -2 * (E * E * E * actionD T P).trace + (W * actionD T E).trace
  rw [adjoint, show tangent Q E = E + W from normal P Q hp hq,
    add_mul, Matrix.trace_add, d_sub, mul_sub W, Matrix.trace_sub]
  have cross : (E * actionD T P).trace = (P * actionD T Q).trace - score T P := by
    unfold E
    rw [sub_mul, Matrix.trace_sub, swap, trace_score]
  have main : (E * actionD T Q).trace = score T Q - (P * actionD T Q).trace := by
    unfold E
    rw [sub_mul, Matrix.trace_sub, trace_score]
  linarith only [main, zero, tdelta, cross]


private def Bound (X : Matrix I I ℝ) (r : ℝ) : Prop := ∀ i j, |X i j| ≤ r

omit [DecidableEq I] in
private theorem row_le (X : Matrix I I ℝ) (hx : X.transpose = X) (i j : I) :
    X i j ^ 2 ≤ (X * X) i i := by
  simp only [Matrix.mul_apply]
  have flip (k : I) : X k i = X i k := by
    change X.transpose i k = _
    rw [hx]
  have eq : (∑ k, X i k * X k i) = ∑ k, X i k ^ 2 :=
    sum_congr rfl fun k _ => by rw [flip k, sq]
  rw [eq]
  exact single_le_sum (fun k _ => sq_nonneg (X i k)) (mem_univ j)

omit [DecidableEq I] in
private theorem variable_bound (E : Matrix I I ℝ) (he : E.transpose = E) :
    Bound E (Real.sqrt (E * E).trace) := by
  intro i j
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine (row_le E he i j).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply]
  exact single_le_sum (fun k _ => (sq_nonneg _).trans (row_le E he k k)) (mem_univ i)

omit [DecidableEq I] in
private theorem unit_bound (Q : Matrix I I ℝ) (hs : Q.transpose = Q) (hq : Q * Q = Q) :
    Bound Q 1 := by
  intro i j
  have h := row_le Q hs i i
  have g := row_le Q hs i j
  rw [hq] at h g
  have hi : Q i i ≤ 1 := by nlinarith only [h, sq_nonneg (Q i i - 1)]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (Q i j + 1)], by nlinarith [sq_nonneg (Q i j - 1)]⟩

omit [Fintype I] in
private theorem reflection (Q : Matrix I I ℝ) (hq : Bound Q 1) :
    Bound (1 - (Q + Q)) 3 := by
  intro i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply]
  have h := abs_le.mp (hq i j)
  split <;> apply abs_le.mpr <;> constructor <;> linarith

private theorem sum_bound {J : Type} [Fintype J] (f : J → ℝ) (M : ℝ) (h : ∀ j, |f j| ≤ M) :
    |∑ j, f j| ≤ (Fintype.card J : ℝ) * M := by
  refine (abs_sum_le_sum_abs f univ).trans ?_
  simpa only [card_univ, nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun j => |f j|) M (fun i _ => h i)

omit [DecidableEq I] in
private theorem Bound.mul {X Y : Matrix I I ℝ} {u v : ℝ}
    (hx : Bound X u) (hy : Bound Y v) :
    Bound (X * Y) (Fintype.card I * (u * v)) := by
  intro i j
  rw [Matrix.mul_apply]
  refine sum_bound _ _ fun k => ?_
  rw [abs_mul]
  exact mul_le_mul (hx i k) (hy k j) (abs_nonneg _) ((abs_nonneg _).trans (hx i k))

omit [DecidableEq I] in
private theorem Bound.trace {X : Matrix I I ℝ} {u : ℝ} (h : Bound X u) :
    |X.trace| ≤ Fintype.card I * u := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact sum_bound _ _ fun i => h i i

omit [DecidableEq I] in
private theorem action_bound (T : A → Matrix I I ℝ) :
    ∃ b ≥ 0, ∀ X : Matrix I I ℝ, ∀ r : ℝ, Bound X r → Bound (actionD T X) (b * r) := by
  let c := ∑ a, ∑ i, ∑ j, |T a i j|
  let n : ℝ := Fintype.card I
  let k : ℝ := Fintype.card A
  have t (a : A) : Bound (T a) c := by
    intro i j
    unfold c
    exact le_trans (single_le_sum (f := fun l => |T a i l|) (fun _ _ => abs_nonneg _) (mem_univ j))
      (le_trans (single_le_sum (f := fun i => ∑ l, |T a i l|) (fun _ _ => by positivity) (mem_univ i))
      (single_le_sum (f := fun a => ∑ i, ∑ l, |T a i l|) (fun _ _ => by positivity) (mem_univ a)))
  refine ⟨k * n ^ 2 * c ^ 2, by unfold c k n; positivity, ?_⟩
  intro X r hx i j
  simp only [actionD, Matrix.sum_apply]
  have h (a : A) : |(T a * X * T a) i j| ≤ n * (n * (c * r) * c) :=
    ((t a).mul hx |>.mul (t a)) i j
  refine (sum_bound _ _ h).trans (le_of_eq ?_)
  unfold n k
  ring


theorem checkedRadialBound : radialBound := by
  intro I A _ _ _ T P hs hp hv
  obtain ⟨b, hb, hd⟩ := action_bound T
  let n : ℝ := Fintype.card I
  refine ⟨5 * n ^ 4 * b, by unfold n; positivity, ?_⟩
  intro Q ht hq
  let E := Q - P
  let r := Real.sqrt (E * E).trace
  have e : Bound E r := variable_bound E (by rw [show E = Q - P by rfl,
    Matrix.transpose_sub, ht, hs])
  have first : |(E * E * E * actionD T P).trace| ≤ n ^ 4 * b * r ^ 3 := by
    have h := ((((e.mul e).mul e)).mul (hd P 1 (unit_bound P hs hp))).trace
    exact h.trans (le_of_eq (by unfold n; ring))
  have second : |((1 - (Q + Q)) * (E * E) * actionD T E).trace| ≤
      3 * n ^ 4 * b * r ^ 3 := by
    have h := (((reflection Q (unit_bound Q ht hq)).mul (e.mul e)).mul (hd E r e)).trace
    exact h.trans (le_of_eq (by unfold n; ring))
  rw [checkedRadialIdentity T P Q hp hq hv]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change 2 * |(E * E * E * actionD T P).trace| +
      |((1 - (Q + Q)) * (E * E) * actionD T E).trace| ≤ 5 * n ^ 4 * b * r ^ 3
  linarith only [first, second]

end
end FrontierRL.Radial

set_option autoImplicit false

namespace FrontierRL.EscapeFlow

open Set

structure ScalarTrajectory (U V L dV : ℝ → ℝ) (C a : ℝ) : Prop where
  coefficientNonnegative : 0 ≤ C
  ratePositive : 0 < a
  radiusContinuous : ContinuousOn U (Ici 0)
  scoreContinuous : ContinuousOn V (Ici 0)
  radiusNonnegative : ∀ t, 0 ≤ t → 0 ≤ U t
  scoreAtZeroRadius : ∀ t, 0 ≤ t → U t = 0 → V t = 0
  radiusDerivative : ∀ t, 0 < t → HasDerivAt U (2 * L t) t
  scoreDerivative : ∀ t, 0 < t → HasDerivAt V (dV t) t
  scoreSpeedBound : ∀ t, 0 < t → 2 * L t ^ 2 ≤ dV t * U t
  radialError : ∀ t, 0 ≤ t → |L t - V t| ≤ C * Real.sqrt (U t) ^ 3
  smallRadius : ∀ t, 0 ≤ t → 6 * C * Real.sqrt (U t) ≤ a
  initialAscent : a * U 0 < V 0

def radialGrowth : Prop :=
  ∀ (U V L dV : ℝ → ℝ) (C a : ℝ), ScalarTrajectory U V L dV C a →
    ∀ t, 0 ≤ t → U 0 + a * U 0 * t ≤ U t

def escape : Prop :=
  ∀ (U V L dV : ℝ → ℝ) (C a bound : ℝ), ScalarTrajectory U V L dV C a →
    (∀ t, 0 ≤ t → U t ≤ bound) → False

end FrontierRL.EscapeFlow

namespace FrontierRL.EscapeFlow

open Set
noncomputable section

private def chetaev (U V : ℝ → ℝ) (C a t : ℝ) : ℝ :=
  V t - a * U t + 2 * C * U t ^ (3 / 2 : ℝ)

private theorem monotoneInterval {f slope : ℝ → ℝ} {T : ℝ}
    (cont : ContinuousOn f (Icc 0 T))
    (has : ∀ t ∈ Ioo 0 T, HasDerivAt f (slope t) t)
    (sign : ∀ t ∈ Ioo 0 T, 0 ≤ slope t) : MonotoneOn f (Icc 0 T) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) cont
  · intro t ht
    exact (has t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt
  · intro t ht
    exact sign t (by simpa only [interior_Icc] using ht)

private theorem intervalGrowth {f slope : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (cont : ContinuousOn f (Icc 0 T))
    (has : ∀ t ∈ Ioo 0 T, HasDerivAt f (slope t) t)
    (sign : ∀ t ∈ Ioo 0 T, 0 ≤ slope t) : f 0 ≤ f T :=
  monotoneInterval cont has sign (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT

private theorem positiveRadius {U V L dV : ℝ → ℝ} {C a t : ℝ}
    (path : ScalarTrajectory U V L dV C a) (ht : 0 ≤ t)
    (hW : 0 < chetaev U V C a t) : 0 < U t := by
  have hn := path.radiusNonnegative t ht
  by_contra! h
  have hz := le_antisymm h hn
  simp [chetaev, hz, path.scoreAtZeroRadius t ht hz,
    Real.zero_rpow (show (3 / 2 : ℝ) ≠ 0 by norm_num)] at hW

private theorem chetaevDerivative {U V L dV : ℝ → ℝ} {C a t : ℝ}
    (path : ScalarTrajectory U V L dV C a) (ht : 0 < t) (hu : 0 < U t) :
    HasDerivAt (chetaev U V C a)
      (dV t - a * (2 * L t) + 2 * C * (3 * L t * Real.sqrt (U t))) t := by
  have hd := path.radiusDerivative t ht
  have hpow := (Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl hu.ne')).comp t hd
  have hpow' : HasDerivAt (fun s => U s ^ (3 / 2 : ℝ))
      (3 * L t * Real.sqrt (U t)) t := by
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hpow
    convert hpow using 1
    ring
  exact ((path.scoreDerivative t ht).sub (hd.const_mul a)).add (hpow'.const_mul (2 * C))

private theorem pointwise {U V L dV : ℝ → ℝ} {C a t : ℝ}
    (path : ScalarTrajectory U V L dV C a) (ht : 0 < t)
    (hW : 0 < chetaev U V C a t) :
    a * U t ≤ 2 * L t ∧
    0 ≤ dV t - a * (2 * L t) + 2 * C * (3 * L t * Real.sqrt (U t)) := by
  have hu := positiveRadius path ht.le hW
  have hpow : U t ^ (3 / 2 : ℝ) = U t * Real.sqrt (U t) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hcube : Real.sqrt (U t) ^ 3 = U t * Real.sqrt (U t) := by
    rw [pow_succ, Real.sq_sqrt hu.le]
  have herr := (abs_le.mp (path.radialError t ht.le)).1
  rw [hcube] at herr
  unfold chetaev at hW
  rw [hpow] at hW
  have hsmall := mul_le_mul_of_nonneg_right (path.smallRadius t ht.le) hu.le
  have hradial : a * U t ≤ 2 * L t := by nlinarith only [herr, hW, hsmall]
  have hL : 0 ≤ 2 * L t := (mul_nonneg path.ratePositive.le hu.le).trans hradial
  have hresidual : 0 ≤ L t - a * U t + 3 * C * U t * Real.sqrt (U t) := by
    linarith only [herr, hW]
  have hscaled := mul_nonneg hL hresidual
  refine ⟨hradial, ?_⟩
  apply (mul_nonneg_iff_of_pos_right hu).mp
  nlinarith only [hscaled, path.scoreSpeedBound t ht]

private theorem chetaevPositive {U V L dV : ℝ → ℝ} {C a T : ℝ}
    (path : ScalarTrajectory U V L dV C a) (hT : 0 ≤ T) :
    0 < chetaev U V C a T := by
  let W := chetaev U V C a
  have initial : 0 < W 0 := by
    have extra : 0 ≤ 2 * C * U 0 ^ (3 / 2 : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) path.coefficientNonnegative)
        (Real.rpow_nonneg (path.radiusNonnegative 0 le_rfl) _)
    dsimp [W, chetaev]
    linarith only [path.initialAscent, extra]
  have cont : ContinuousOn W (Ici 0) := by
    have powCont := (Real.continuous_rpow_const (q := 3 / 2) (by norm_num)).comp_continuousOn
      path.radiusContinuous
    exact (path.scoreContinuous.sub (continuousOn_const.mul path.radiusContinuous)).add
      (continuousOn_const.mul powCont)
  have contT : ContinuousOn W (Icc 0 T) := cont.mono fun _ ht => ht.1
  change 0 < W T
  by_contra! hbad
  have closed : IsClosed (Icc 0 T ∩ W ⁻¹' Iic 0) :=
    contT.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨s, hs, least⟩ :=
    (isCompact_Icc.of_isClosed_subset closed inter_subset_left).exists_isLeast
      ⟨T, ⟨hT, le_rfl⟩, hbad⟩
  have before (u : ℝ) (hu : u ∈ Ioo 0 s) : 0 < W u := by
    by_contra! huBad
    exact (not_lt_of_ge (least ⟨⟨hu.1.le, hu.2.le.trans hs.1.2⟩, huBad⟩)) hu.2
  have contS : ContinuousOn W (Icc 0 s) := cont.mono fun _ ht => ht.1
  have gain := intervalGrowth hs.1.1 contS
    (fun u hu => chetaevDerivative path hu.1 (positiveRadius path hu.1.le (before u hu)))
    (fun u hu => (pointwise path hu.1 (before u hu)).2)
  exact (not_lt_of_ge (gain.trans hs.2)) initial

theorem checkedRadialGrowth : radialGrowth := by
  intro U V L dV C a path T hT
  have cont : ContinuousOn U (Icc 0 T) := path.radiusContinuous.mono fun _ ht => ht.1
  have monotone := monotoneInterval cont (fun t ht => path.radiusDerivative t ht.1)
    (fun t ht => (mul_nonneg path.ratePositive.le (path.radiusNonnegative t ht.1.le)).trans
      (pointwise path ht.1 (chetaevPositive path ht.1.le)).1)
  let k := a * U 0
  let adjusted (t : ℝ) := U t - k * t
  have contAdjusted : ContinuousOn adjusted (Icc 0 T) :=
    cont.sub ((continuous_const.mul continuous_id).continuousOn)
  have derivative (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt adjusted (2 * L t - k) t := by
    have line : HasDerivAt (fun s : ℝ => k * s) k t := by
      simpa using (hasDerivAt_id t).const_mul k
    exact (path.radiusDerivative t ht.1).sub line
  have sign (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 ≤ 2 * L t - k := by
    have htClosed : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have lower := monotone (left_mem_Icc.mpr hT) htClosed ht.1.le
    have hradial := (pointwise path ht.1 (chetaevPositive path ht.1.le)).1
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left lower path.ratePositive.le).trans hradial)
  have endGain := intervalGrowth hT contAdjusted derivative sign
  dsimp [adjusted, k] at endGain
  linarith only [endGain]

theorem checkedEscape : escape := by
  intro U V L dV C a bound path hbound
  have initialPositive : 0 < U 0 := by
    have hn := path.radiusNonnegative 0 le_rfl
    by_contra! h
    have hz := le_antisymm h hn
    have score := path.initialAscent
    simp [hz, path.scoreAtZeroRadius 0 le_rfl hz] at score
  have coefficient : 0 < a * U 0 := mul_pos path.ratePositive initialPositive
  let t := (bound - U 0 + 1) / (a * U 0)
  have ht : 0 ≤ t := div_nonneg (by linarith only [hbound 0 le_rfl]) coefficient.le
  have hgrowth := checkedRadialGrowth U V L dV C a path t ht
  have exactTime : a * U 0 * t = bound - U 0 + 1 := by
    dsimp only [t]
    exact mul_div_cancel₀ _ coefficient.ne'
  rw [exactTime] at hgrowth
  linarith only [hgrowth, hbound t ht]

end
end FrontierRL.EscapeFlow

set_option autoImplicit false

namespace FrontierRL.EscapeApply

def witnessInstability : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P : Matrix I I ℝ)
    (flow : FrontierRL.Descent.ForwardFlow P.trace (FrontierRL.Descent.projectorVelocity T)),
    (∀ a, (T a).transpose = T a) → P.transpose = P → P * P = P →
    FrontierRL.Descent.projectorVelocity T P = 0 →
    FrontierRL.MixedEscape.HasQuadraticWitness (FrontierRL.Coordinates.score T) P →
    ¬ FrontierRL.Descent.LyapunovStableFor FrontierRL.Descent.frobeniusDistance flow P

end FrontierRL.EscapeApply

namespace FrontierRL.EscapeApply

open Finset Filter Set
open FrontierRL.Descent
noncomputable section

variable {I A : Type} [Fintype I] [Fintype A]

private theorem entryMul {X Y : ℝ → Matrix I I ℝ} {U V : Matrix I I ℝ} {t : ℝ}
    (hX : EntryDerivative X U t) (hY : EntryDerivative Y V t) :
    EntryDerivative (fun s => X s * Y s) (U * Y t + X t * V) t := by
  intro i j
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => (hX i k).mul (hY k j))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using h

omit [Fintype I] in
private theorem entryConst (X : Matrix I I ℝ) (t : ℝ) :
    EntryDerivative (fun _ => X) 0 t := fun i j => hasDerivAt_const t (X i j)

private theorem traceDerivative {X : ℝ → Matrix I I ℝ} {W : Matrix I I ℝ} {t : ℝ}
    (h : EntryDerivative X W t) : HasDerivAt (fun s => (X s).trace) W.trace t := by
  exact HasDerivAt.fun_sum fun i _ => h i i

private theorem squaredTraceDerivative {X : ℝ → Matrix I I ℝ}
    {W : Matrix I I ℝ} {t : ℝ} (h : EntryDerivative X W t) :
    HasDerivAt (fun s => (X s * X s).trace) (2 * (W * X t).trace) t := by
  have derived := traceDerivative (entryMul h h)
  simpa only [Matrix.trace_add, Matrix.trace_mul_comm (X t) W, two_mul] using derived

private theorem scoreDerivative {X : ℝ → Matrix I I ℝ} {W : Matrix I I ℝ} {t : ℝ}
    (T : A → Matrix I I ℝ) (h : EntryDerivative X W t) :
    HasDerivAt (fun s => Coordinates.score T (X s)) (2 * (W * actionD T (X t)).trace) t := by
  have hterm (act : A) : HasDerivAt (fun s => (X s * T act * X s * T act).trace)
      (2 * (W * (T act * X t * T act)).trace) t := by
    have combined : EntryDerivative (fun s => X s * T act) (W * T act) t := by
      simpa only [Matrix.mul_zero, add_zero] using entryMul h (entryConst (T act) t)
    simpa only [Matrix.mul_assoc] using squaredTraceDerivative combined
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun act _ => hterm act)
  simpa only [Coordinates.score, actionD, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum] using hsum

private theorem scoreContinuous (T : A → Matrix I I ℝ) : Continuous (Coordinates.score T) := by
  unfold Coordinates.score
  exact continuous_finset_sum _ fun act _ =>
    (((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id).matrix_mul
      (continuous_const (y := T act))).matrix_trace

private theorem traceRotate (S D Q Z : Matrix I I ℝ) :
    (S * D * Q * Z).trace = (D * (Q * Z * S)).trace := by
  calc
    (S * D * Q * Z).trace = (S * (D * (Q * Z))).trace := by simp only [Matrix.mul_assoc]
    _ = ((D * (Q * Z)) * S).trace := Matrix.trace_mul_comm _ _
    _ = (D * (Q * Z * S)).trace := by simp only [Matrix.mul_assoc]

private theorem traceProjection [DecidableEq I] (Q D : Matrix I I ℝ) (q : Q * Q = Q) :
    let F := (1 - Q) * D * Q + Q * D * (1 - Q)
    (F * D).trace = (F * F).trace := by
  let S : Matrix I I ℝ := 1 - Q
  have qS : Q * S = 0 := by simp [S, Matrix.mul_sub, q]
  have sQ : S * Q = 0 := by simp [S, Matrix.sub_mul, q]
  have s : S * S = S := by simp [S, Matrix.mul_sub, Matrix.sub_mul, q]
  let proj (M : Matrix I I ℝ) := S * M * Q + Q * M * S
  have flip (M N : Matrix I I ℝ) : (proj M * N).trace = (M * proj N).trace := by
    simp only [proj, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, traceRotate]
    exact add_comm _ _
  have joint (B C D E G : Matrix I I ℝ) : B * (C * D * E) * G = (B * C) * D * (E * G) := by
    simp only [Matrix.mul_assoc]
  have fixed : proj (proj D) = proj D := by
    simp only [proj, Matrix.mul_add, Matrix.add_mul, joint, q, s, qS, sQ,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  change (proj D * D).trace = (proj D * proj D).trace
  rw [flip D D, flip D (proj D), fixed]

private theorem velocitySymmetry [DecidableEq I] (T : A → Matrix I I ℝ)
    (hT : ∀ a, (T a).transpose = T a) (Q : Matrix I I ℝ) (hQ : Q.transpose = Q) :
    (projectorVelocity T Q).transpose = projectorVelocity T Q := by
  have dSym : (actionD T Q).transpose = actionD T Q := by
    simp only [actionD, Matrix.transpose_sum, Matrix.transpose_mul, hT, hQ, Matrix.mul_assoc]
  simp only [projectorVelocity, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_one, dSym, hQ, Matrix.mul_assoc]
  exact add_comm _ _

private theorem traceEntries (X Y : Matrix I I ℝ) (hY : Y.transpose = Y) :
    (X * Y).trace = ∑ ij : I × I, X ij.1 ij.2 * Y ij.1 ij.2 := by
  have entries (i j : I) : Y j i = Y i j := congrFun (congrFun hY i) j
  change (∑ i, ∑ j, X i j * Y j i) = _
  rw [Fintype.sum_prod_type]
  simp only [entries]

private theorem traceSquares (X : Matrix I I ℝ) (hX : X.transpose = X) :
    (X * X).trace = ∑ ij : I × I, X ij.1 ij.2 ^ 2 := by
  rw [traceEntries X X hX]
  simp only [pow_two]

private theorem traceSquaredCauchy (X Y : Matrix I I ℝ) (hX : X.transpose = X)
    (hY : Y.transpose = Y) : (X * Y).trace ^ 2 ≤ (Y * Y).trace * (X * X).trace := by
  rw [traceEntries X Y hY, traceSquares X hX, traceSquares Y hY, mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ij : I × I => X ij.1 ij.2)
    (fun ij : I × I => Y ij.1 ij.2)

private theorem zeroOfTraceSquare (X : Matrix I I ℝ) (hX : X.transpose = X)
    (zeroTrace : (X * X).trace = 0) : X = 0 := by
  rw [traceSquares X hX] at zeroTrace
  have allZero := (Finset.sum_eq_zero_iff_of_nonneg (fun ij _ =>
    sq_nonneg (X ij.1 ij.2))).mp zeroTrace
  ext i j
  exact sq_eq_zero_iff.mp (allZero (i, j) (Finset.mem_univ _))

set_option maxHeartbeats 500000 in
private theorem projectorSmallBall [DecidableEq I] (T : A → Matrix I I ℝ)
    (P : Matrix I I ℝ) (flow : ForwardFlow P.trace (projectorVelocity T))
    (hT : ∀ a, (T a).transpose = T a) (hP : P.transpose = P)
    (hIdem : P * P = P) (stationary : projectorVelocity T P = 0)
    (radial : Radial.radialBound) (a : ℝ) (hA : 0 < a)
    (witness : ∀ r > 0, ∃ Q : Matrix I I ℝ,
      Q.transpose = Q ∧ Q * Q = Q ∧ Q.trace = P.trace ∧
      0 < MixedEscape.distanceSq Q P ∧ MixedEscape.distanceSq Q P < r ∧
      a * MixedEscape.distanceSq Q P < Coordinates.score T Q - Coordinates.score T P)
    (stable : LyapunovStableFor frobeniusDistance flow P) : False := by
  obtain ⟨C, hC, radial⟩ := radial T P hP hIdem stationary
  let r := a / (6 * (C + 1))
  have denomPos : 0 < 6 * (C + 1) := by linarith only [hC]
  have rPos : 0 < r := div_pos hA denomPos
  obtain ⟨δ, hδ, stays⟩ := stable r rPos
  obtain ⟨Q, qSym, qIdem, qTrace, _, close, startGain⟩ := witness (δ ^ 2) (sq_pos_of_pos hδ)
  have admissible : projectionAtTrace P.trace Q := ⟨qSym, qIdem, qTrace⟩
  have frobeniusEq (Y : Matrix I I ℝ) (sym : Y.transpose = Y) :
      frobeniusDistance Y P = Real.sqrt (MixedEscape.distanceSq Y P) := by
    unfold frobeniusDistance distanceSq MixedEscape.distanceSq
    rw [Matrix.transpose_sub, sym, hP]
  have near : frobeniusDistance Q P < δ := by
    rw [frobeniusEq Q qSym]
    exact (Real.sqrt_lt' hδ).2 close
  let X := flow.path Q
  let E (t : ℝ) := X t - P
  let F (t : ℝ) := projectorVelocity T (X t)
  let U (t : ℝ) := MixedEscape.distanceSq (X t) P
  let V (t : ℝ) := Coordinates.score T (X t) - Coordinates.score T P
  let L (t : ℝ) := (E t * F t).trace
  let dV (t : ℝ) := 2 * (F t * actionD T (X t)).trace
  have preserved (t : ℝ) (ht : 0 ≤ t) : projectionAtTrace P.trace (X t) :=
    flow.preserves Q admissible t ht
  have eSym (t : ℝ) (ht : 0 ≤ t) : (E t).transpose = E t := by
    change (X t - P).transpose = X t - P
    rw [Matrix.transpose_sub, (preserved t ht).1, hP]
  have hstays (t : ℝ) (ht : 0 ≤ t) : Real.sqrt (U t) < r := by
    rw [← frobeniusEq (X t) (preserved t ht).1]
    exact stays Q admissible near t ht
  have hU : ContinuousOn U (Ici 0) := by
    have c : Continuous (fun Y : Matrix I I ℝ => Y - P) := continuous_id.sub continuous_const
    exact ((c.matrix_mul c).matrix_trace).comp_continuousOn (flow.continuous Q admissible)
  have hV : ContinuousOn V (Ici 0) :=
    ((scoreContinuous T).comp_continuousOn (flow.continuous Q admissible)).sub continuousOn_const
  have uNonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ U t := by
    change 0 ≤ (E t * E t).trace
    rw [traceSquares (E t) (eSym t ht)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have uZero (t : ℝ) (ht : 0 ≤ t) (hz : U t = 0) : V t = 0 := by
    have eZero := zeroOfTraceSquare (E t) (eSym t ht) hz
    have xEq : X t = P := sub_eq_zero.mp eZero
    simp [V, xEq]
  have hDU (t : ℝ) (ht : 0 < t) : HasDerivAt U (2 * L t) t := by
    have hd : EntryDerivative E (F t) t := fun i j =>
      (flow.derivative Q admissible t ht i j).sub_const (P i j)
    change HasDerivAt (fun s => (E s * E s).trace) (2 * (E t * F t).trace) t
    rw [Matrix.trace_mul_comm (E t) (F t)]
    exact squaredTraceDerivative hd
  have hDV (t : ℝ) (ht : 0 < t) : HasDerivAt V (dV t) t :=
    (scoreDerivative T (flow.derivative Q admissible t ht)).sub_const (Coordinates.score T P)
  have speedBound (t : ℝ) (ht : 0 < t) : 2 * L t ^ 2 ≤ dV t * U t := by
    have energy : (F t * actionD T (X t)).trace = (F t * F t).trace :=
      traceProjection (X t) (actionD T (X t)) (preserved t ht.le).2.1
    have cauchy := traceSquaredCauchy (E t) (F t) (eSym t ht.le)
      (velocitySymmetry T hT (X t) (preserved t ht.le).1)
    change L t ^ 2 ≤ (F t * F t).trace * U t at cauchy
    dsimp only [dV]
    rw [energy, mul_assoc]
    exact mul_le_mul_of_nonneg_left cauchy (by norm_num)
  have small (t : ℝ) (ht : 0 ≤ t) : 6 * C * Real.sqrt (U t) ≤ a := by
    have exactScale : 6 * (C + 1) * r = a := mul_div_cancel₀ _ denomPos.ne'
    have hle := mul_le_mul_of_nonneg_left (hstays t ht).le denomPos.le
    have hn := Real.sqrt_nonneg (U t)
    linarith only [hle, exactScale, hn]
  have initial : a * U 0 < V 0 := by
    dsimp only [U, V, X]
    rwa [flow.starts Q admissible]
  have path : EscapeFlow.ScalarTrajectory U V L dV C a := {
    coefficientNonnegative := hC
    ratePositive := hA
    radiusContinuous := hU
    scoreContinuous := hV
    radiusNonnegative := uNonneg
    scoreAtZeroRadius := uZero
    radiusDerivative := hDU
    scoreDerivative := hDV
    scoreSpeedBound := speedBound
    radialError := fun t ht => radial (X t) (preserved t ht).1 (preserved t ht).2.1
    smallRadius := small
    initialAscent := initial }
  exact EscapeFlow.checkedEscape U V L dV C a (r ^ 2) path
    (fun t ht => ((Real.sqrt_lt' rPos).1 (hstays t ht)).le)

private theorem withRadialBound (radial : Radial.radialBound) : witnessInstability := by
  intro I A _ _ _ T P flow hT hP hIdem stationary witness stable
  obtain ⟨a, hA, witness⟩ := witness
  exact projectorSmallBall T P flow hT hP hIdem stationary radial a hA witness stable

theorem checkedWitnessInstability : witnessInstability :=
  withRadialBound Radial.checkedRadialBound

end
end FrontierRL.EscapeApply

set_option autoImplicit false

namespace FrontierRL.Stationary

open FrontierRL.Descent

def stableImpliesStationary : Prop :=
  ∀ {I : Type} [Fintype I] {μ : ℝ} {velocity : Matrix I I ℝ → Matrix I I ℝ}
    (flow : ForwardFlow μ velocity) (P : Matrix I I ℝ), projectionAtTrace μ P →
    LyapunovStableFor frobeniusDistance flow P → velocity P = 0

def stableImpliesCommutation : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ)
    (flow : ForwardFlow P.trace (projectorVelocity T)),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) →
    P.transpose = P → P * P = P → LyapunovStableFor frobeniusDistance flow P →
    ∀ a, P * T a = T a * P

end FrontierRL.Stationary

namespace FrontierRL.Stationary

open Set Filter Topology FrontierRL.Descent
noncomputable section

private theorem centerFixed {I : Type} [Fintype I] {μ : ℝ}
    {velocity : Matrix I I ℝ → Matrix I I ℝ} (flow : ForwardFlow μ velocity)
    (P : Matrix I I ℝ) (center : projectionAtTrace μ P)
    (stable : LyapunovStableFor frobeniusDistance flow P) (t : ℝ) (ht : 0 ≤ t) :
    flow.path P t = P := by
  have self : frobeniusDistance P P = 0 := by simp [frobeniusDistance, distanceSq]
  have allSmall (ε : ℝ) (positive : 0 < ε) : frobeniusDistance (flow.path P t) P < ε := by
    obtain ⟨δ, hδ, stays⟩ := stable ε positive
    exact stays P center (self.symm ▸ hδ) t ht
  have nonpositive : frobeniusDistance (flow.path P t) P ≤ 0 := by
    by_contra! positive
    exact (lt_irrefl _) (allSmall _ positive)
  have coordZero : coordinateDistance (flow.path P t) P = 0 :=
    le_antisymm ((checkedMetricComparison _ _).1.trans nonpositive) dist_nonneg
  have functionsEq : (fun i j => flow.path P t i j) = (fun i j => P i j) :=
    dist_eq_zero.mp coordZero
  exact Matrix.ext fun i j => congrFun (congrFun functionsEq i) j

theorem checkedStableImpliesStationary : stableImpliesStationary := by
  intro I _ μ velocity flow P center stable
  have fixed (t : ℝ) (ht : 0 ≤ t) := centerFixed flow P center stable t ht
  have later : ∀ᶠ s : ℝ in 𝓝 1, 0 < s := Ioi_mem_nhds zero_lt_one
  ext i j
  have event : (fun s => flow.path P s i j) =ᶠ[𝓝 1] (fun _ => P i j) :=
    later.mono fun s hs => by
      change flow.path P s i j = P i j
      rw [fixed s hs.le]
  have constantDerivative : HasDerivAt (fun s => flow.path P s i j) 0 1 :=
    (hasDerivAt_const 1 (P i j)).congr_of_eventuallyEq event
  have actual := flow.derivative P center 1 zero_lt_one i j
  rw [fixed 1 zero_le_one] at actual
  exact actual.unique constantDerivative

private theorem symmetryFromBasis {I A : Type} [Fintype I] [DecidableEq I]
    (T : A → Matrix I I ℝ) (O : Matrix I I ℝ) (d : A → I → ℝ)
    (right : O * O.transpose = 1)
    (known : ∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) :
    ∀ a, (T a).transpose = T a := by
  intro a
  have reconstruct : T a = O * Matrix.diagonal (d a) * O.transpose := by
    calc
      T a = (O * O.transpose) * T a * (O * O.transpose) := by
        rw [right, Matrix.one_mul, Matrix.mul_one]
      _ = O * Coordinates.conjugate O (T a) * O.transpose := by
        simp only [Coordinates.conjugate, Matrix.mul_assoc]
      _ = _ := by rw [known a]
  conv =>
    lhs
    rw [reconstruct, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, ← Matrix.mul_assoc]
  exact reconstruct.symm

theorem checkedStableImpliesCommutation : stableImpliesCommutation := by
  intro I A _ _ _ T P O d flow left right known pSym pIdem stable
  have center : projectionAtTrace P.trace P := ⟨pSym, pIdem, rfl⟩
  have stationary := checkedStableImpliesStationary flow P center stable
  have hT := symmetryFromBasis T O d right known
  by_contra! noncommuting
  have witness := MixedEscape.checkedOriginalQuadraticWitness T P O d left right known
    pSym pIdem noncommuting
  exact EscapeApply.checkedWitnessInstability T P flow hT pSym pIdem stationary witness stable

end
end FrontierRL.Stationary

set_option autoImplicit false

namespace FrontierRL.Axes

def frozenAxis : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (d : A → I → ℝ) (μ : ℝ)
    (flow : Descent.ForwardFlow μ (Descent.projectorVelocity (fun a => Matrix.diagonal (d a))))
    (Q : Matrix I I ℝ), Descent.projectionAtTrace μ Q → ∀ k : I, Q k k = 0 ∨ Q k k = 1 →
    ∀ t, 0 ≤ t → ∀ l, flow.path Q t k l = Q k l

end FrontierRL.Axes

namespace FrontierRL.Axes

open Finset Set Filter Topology Descent
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

private theorem vanish (f df : ℝ → ℝ) (K : ℝ) (h0 : f 0 = 0)
    (hc : ContinuousOn f (Ici 0)) (hf : ∀ t, 0 < t → HasDerivAt f (df t) t)
    (hs : ∀ t, 0 < t → df t ≤ K * f t) (hn : ∀ t, 0 ≤ t → 0 ≤ f t) :
    ∀ t, 0 ≤ t → f t = 0 := by
  intro t ht
  let s := fun u => (df u + f u * -K) * Real.exp (-K * u)
  have ha : AntitoneOn (fun u => f u * Real.exp (-K * u)) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := s) (convex_Ici 0)
      (hc.mul (by fun_prop))
    · intro x hx
      have hp : 0 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
      have he := ((hasDerivAt_id' x).const_mul (-K)).exp
      have g := (hf x hp).mul he
      have hs' : s x = df x * Real.exp (-K * x) + f x * (Real.exp (-K * x) * (-K * 1)) := by
        unfold s
        ring
      rw [hs']
      exact g.hasDerivWithinAt
    · intro x hx
      have hp : 0 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs x hp]) (Real.exp_pos _).le
  have h := ha (left_mem_Ici) (mem_Ici.mpr ht) ht
  dsimp only at h
  rw [h0, zero_mul] at h
  exact le_antisymm (nonpos_of_mul_nonpos_left h (Real.exp_pos _)) (hn t ht)

omit [Fintype I] [DecidableEq I] in
private theorem flip {Q : Matrix I I ℝ} (h : Q.transpose = Q) (i j : I) :
    Q j i = Q i j := by
  change Q.transpose i j = Q i j
  rw [h]

omit [DecidableEq I] in
private theorem row {X : Matrix I I ℝ} (hx : X.transpose = X) (hp : X * X = X) (i j : I) :
    X i j ^ 2 ≤ X i i := by
  have h : (∑ k, X i k ^ 2) = X i i := by
    convert congrArg (fun M : Matrix I I ℝ => M i i) hp using 1
    simp only [Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [flip hx i k, sq]
  exact (single_le_sum (f := fun k => X i k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans h.le

omit [DecidableEq I] in
private theorem diag {X : Matrix I I ℝ} (hx : X.transpose = X) (hp : X * X = X) (i : I) :
    0 ≤ X i i ∧ X i i ≤ 1 := by
  have h := row hx hp i i
  exact ⟨(sq_nonneg _).trans h, by nlinarith only [sq_nonneg (X i i - 1), h]⟩

omit [DecidableEq I] in
private theorem unit {X : Matrix I I ℝ} (hx : X.transpose = X) (hp : X * X = X) (i j : I) :
    |X i j| ≤ 1 := by
  have h := (row hx hp i j).trans (diag hx hp i).2
  exact abs_le.mpr ⟨by nlinarith only [h, sq_nonneg (X i j + 1)],
    by nlinarith only [h, sq_nonneg (X i j - 1)]⟩

private theorem perp {X : Matrix I I ℝ} (hx : X.transpose = X) (hp : X * X = X) :
    (1 - X).transpose = 1 - X ∧ (1 - X) * (1 - X) = 1 - X := by
  constructor
  · rw [Matrix.transpose_sub, Matrix.transpose_one, hx]
  · rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]

private theorem sum_bound {J : Type} [Fintype J] (f : J → ℝ) (M : ℝ) (h : ∀ j, |f j| ≤ M) :
    |∑ j, f j| ≤ (Fintype.card J : ℝ) * M := by
  refine (abs_sum_le_sum_abs f univ).trans ?_
  simpa only [card_univ, nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun j => |f j|) M (fun i _ => h i)

private def coeff (d : A → I → ℝ) (i j : I) := ∑ a, d a i * d a j
private def mass (d : A → I → ℝ) := ∑ i, ∑ j, |coeff d i j|

omit [DecidableEq I] in
private theorem coeffBound (d : A → I → ℝ) (i j : I) : |coeff d i j| ≤ mass d :=
  le_trans (single_le_sum (f := fun j => |coeff d i j|) (fun _ _ => abs_nonneg _) (mem_univ j))
    (single_le_sum (f := fun i => ∑ j, |coeff d i j|) (fun _ _ => by positivity) (mem_univ i))

private theorem entry (d : A → I → ℝ) (Q : Matrix I I ℝ) (i j : I) :
    actionD (fun a => Matrix.diagonal (d a)) Q i j = coeff d i j * Q i j := by
  simp only [coeff, actionD, Matrix.sum_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring


private def rate (d : A → I → ℝ) :=
  2 * ((Fintype.card I : ℝ) * mass d + (Fintype.card I : ℝ)^2 * mass d)

private theorem overlap_bound {B Q : Matrix I I ℝ} (hb : B.transpose = B) (hp : B * B = B)
    (hq : Q.transpose = Q) (he : Q * Q = Q) (cases : Q = B ∨ Q = 1 - B) (k i : I) :
    |B k i * Q i k| ≤ B k k := by
  by_cases h : i = k
  · subst i
    rw [abs_mul]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (unit hq he k k))
      (abs_of_nonneg (diag hb hp k).1).le
  rcases cases with hq' | hq'
  · rw [hq', flip hb k i, ← sq, abs_of_nonneg (sq_nonneg _)]
    exact row hb hp k i
  · rw [hq', Matrix.sub_apply, Matrix.one_apply, if_neg h, zero_sub, flip hb k i,
      mul_neg, abs_neg, ← sq, abs_of_nonneg (sq_nonneg _)]
    exact row hb hp k i

private theorem block_bound (d : A → I → ℝ) {B Q : Matrix I I ℝ}
    (hb : B.transpose = B) (hp : B * B = B) (hq : Q.transpose = Q) (he : Q * Q = Q)
    (cases : Q = B ∨ Q = 1 - B) (k : I) :
    let W := actionD (fun a => Matrix.diagonal (d a)) Q
    |((1 - B) * W * B + B * W * (1 - B)) k k| ≤ rate d * B k k := by
  intro W
  have hs : W.transpose = W := by
    ext i j
    dsimp only [W]
    rw [Matrix.transpose_apply, entry, entry, flip hq i j]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have m : 0 ≤ mass d := by unfold mass; positivity
  have wc (i j : I) : |W i j| ≤ mass d := by
    unfold W
    rw [entry, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (unit hq he i j)).trans (coeffBound d i j)
  have pair (i j : I) : |B k i * B j k| ≤ B k k := by
    rw [flip hb k j]
    have left := row hb hp k i
    have right := row hb hp k j
    exact abs_le.mpr ⟨by nlinarith only [left,right,sq_nonneg (B k i + B k j)],
      by nlinarith only [left,right,sq_nonneg (B k i - B k j)]⟩
  let n : ℝ := Fintype.card I
  have cross : |(B * W) k k| ≤ n * (mass d * B k k) := by
    rw [Matrix.mul_apply]
    refine sum_bound _ _ fun i => ?_
    unfold W
    rw [entry, mul_left_comm, abs_mul]
    exact mul_le_mul (coeffBound d i k) (overlap_bound hb hp hq he cases k i)
      (abs_nonneg _) m
  have dbl : |(B * W * B) k k| ≤ n * (n * (mass d * B k k)) := by
    rw [Matrix.mul_apply]
    refine sum_bound _ _ fun j => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine sum_bound _ _ fun i => ?_
    rw [mul_comm (B k i), mul_assoc, abs_mul]
    exact mul_le_mul (wc i j) (pair i j) (abs_nonneg _) m
  have sw : (W * B) k k = (B * W) k k := by
    change (W * B).transpose k k = _
    rw [Matrix.transpose_mul, hs, hb]
  rw [sub_mul, one_mul, sub_mul, mul_sub, mul_one,
    Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, sw]
  have ad := abs_sub ((B * W) k k) ((B * W * B) k k)
  refine (abs_add_le _ _).trans ?_
  unfold rate
  unfold n at *
  linarith only [cross, dbl, ad]

omit [DecidableEq I] in
private theorem zero_row {B : Matrix I I ℝ} (hb : B.transpose = B) (hp : B * B = B)
    {k : I} (h : B k k = 0) (l : I) : B k l = 0 := by
  have u := row hb hp k l
  exact sq_eq_zero_iff.mp (le_antisymm (u.trans h.le) (sq_nonneg _))

private theorem one_row {B : Matrix I I ℝ} (hb : B.transpose = B) (hp : B * B = B)
    {k : I} (h : B k k = 1) (l : I) : B k l = (1 : Matrix I I ℝ) k l := by
  obtain ⟨hs, he⟩ := perp hb hp
  have g := zero_row hs he (k := k) (by rw [Matrix.sub_apply, Matrix.one_apply_eq, h, sub_self]) l
  rw [Matrix.sub_apply] at g
  exact (sub_eq_zero.mp g).symm

theorem checkedFrozenAxis : frozenAxis := by
  intro I A _ _ _ d μ flow Q hQ k hk t ht l
  let V := projectorVelocity (fun a => Matrix.diagonal (d a))
  let X := flow.path Q
  have start : X 0 = Q := flow.starts Q hQ
  have proj (u : ℝ) (hu : 0 ≤ u) : (X u).transpose = X u ∧ X u * X u = X u := by
    have g := flow.preserves Q hQ u hu
    exact ⟨g.1, g.2.1⟩
  have deriv (u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun s => X s k k) (V (X u) k k) u :=
    flow.derivative Q hQ u hu k k
  have cont : ContinuousOn (fun s => X s k k) (Set.Ici 0) :=
    (show Continuous (fun Y : Matrix I I ℝ => Y k k) by fun_prop).comp_continuousOn
      (show ContinuousOn X (Set.Ici 0) from flow.continuous Q hQ)
  obtain ⟨hs, he⟩ := proj t ht
  rcases hk with h0 | h1
  · have zz : X t k k = 0 := by
      refine vanish (fun s => X s k k) (fun s => V (X s) k k) (rate d)
        (by dsimp only; rw [start, h0]) cont deriv ?_ ?_ t ht
      · intro u hu
        obtain ⟨sy, pr⟩ := proj u hu.le
        have g := block_bound d sy pr sy pr (Or.inl rfl) k
        exact (le_abs_self _).trans g
      · intro u hu
        obtain ⟨sy, pr⟩ := proj u hu
        exact (diag sy pr k).1
    exact (zero_row hs he zz l).trans (zero_row hQ.1 hQ.2.1 h0 l).symm
  · have zz : 1 - X t k k = 0 := by
      refine vanish (fun s => 1 - X s k k) (fun s => -V (X s) k k) (rate d)
        (by dsimp only; rw [start, h1, sub_self]) (continuousOn_const.sub cont)
          (fun u hu => (deriv u hu).const_sub 1) ?_ ?_ t ht
      · intro u hu
        obtain ⟨sy, pr⟩ := proj u hu.le
        obtain ⟨ss, pp⟩ := perp sy pr
        have g := block_bound d ss pp sy pr (Or.inr (by rw [sub_sub_cancel])) k
        dsimp only at g
        rw [sub_sub_cancel, add_comm, Matrix.sub_apply, Matrix.one_apply_eq] at g
        exact (neg_le_abs _).trans g
      · intro u hu
        obtain ⟨sy, pr⟩ := proj u hu
        exact sub_nonneg.mpr (diag sy pr k).2
    exact (one_row hs he (sub_eq_zero.mp zz).symm l).trans (one_row hQ.1 hQ.2.1 h1 l).symm

end
end FrontierRL.Axes

set_option autoImplicit false

namespace FrontierRL.PlaneFlow

noncomputable section

abbrev diagonalActions {I A : Type} [DecidableEq I] (d : A → I → ℝ) :
    A → Matrix I I ℝ := fun a => Matrix.diagonal (d a)

abbrev DiagonalFlow {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (d : A → I → ℝ) (μ : ℝ) :=
  Descent.ForwardFlow μ (Descent.projectorVelocity (diagonalActions d))

def scalarVelocity (Δ m s : ℝ) : ℝ := 2 * s * (1 - s) * (Δ * s - m)

def diagonalPairInstability : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (d : A → I → ℝ) (p : I → ℝ) (flow : DiagonalFlow d (Matrix.diagonal p).trace)
    (i j : I), Margins.bits p → p i = 1 → p j = 0 →
    Margins.col d i ≠ Margins.col d j →
    Margins.margin (Margins.col d i) (Margins.col d j) ≤ 0 →
    ¬ Descent.LyapunovStableFor Descent.frobeniusDistance flow (Matrix.diagonal p)

end
end FrontierRL.PlaneFlow

namespace FrontierRL.PlaneFlow

open Finset Set
noncomputable section

theorem checkedForwardLinearLower
    (s v : ℝ → ℝ) (c : ℝ) (cont : ContinuousOn s (Ici 0))
    (deriv : ∀ t, 0 < t → HasDerivAt s (v t) t)
    (lower : ∀ t, 0 < t → c ≤ v t) (t : ℝ) (tNonneg : 0 ≤ t) :
    s 0 + c * t ≤ s t := by
  let f (r : ℝ) := s r - c * r
  have fCont : ContinuousOn f (Icc 0 t) :=
    (cont.sub ((continuous_const.mul continuous_id).continuousOn)).mono fun _ hx => hx.1
  have fDeriv (r : ℝ) (hr : r ∈ interior (Icc 0 t)) :
      HasDerivWithinAt f (v r - c) (interior (Icc 0 t)) r := by
    have rPos : 0 < r := (by simpa only [interior_Icc] using hr : r ∈ Ioo 0 t).1
    simpa only [mul_one] using
      ((deriv r rPos).sub ((hasDerivAt_id r).const_mul c)).hasDerivWithinAt
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) fCont fDeriv
    (fun r hr => sub_nonneg.mpr (lower r (by
      exact (by simpa only [interior_Icc] using hr : r ∈ Ioo 0 t).1)))
  have compare := mono (left_mem_Icc.mpr tNonneg) (right_mem_Icc.mpr tNonneg) tNonneg
  dsimp [f] at compare
  linarith

theorem checkedScalarEscape (s : ℝ → ℝ) (Δ m : ℝ) (ΔPos : 0 < Δ) (mNonpos : m ≤ 0)
    (cont : ContinuousOn s (Ici 0)) (start : 0 < s 0)
    (range : ∀ t, 0 ≤ t → 0 ≤ s t ∧ s t ≤ 1)
    (deriv : ∀ t, 0 < t → HasDerivAt s (scalarVelocity Δ m (s t)) t) :
    ∃ t ≥ 0, 1 / 2 ≤ s t := by
  have nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ scalarVelocity Δ m (s t) := by
    obtain ⟨lo, hi⟩ := range t ht.le
    unfold scalarVelocity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) lo) (sub_nonneg.2 hi))
      (sub_nonneg.mpr (mNonpos.trans (mul_nonneg ΔPos.le lo)))
  have rise (t : ℝ) (ht : 0 ≤ t) : s 0 ≤ s t := by
    simpa using checkedForwardLinearLower s _ 0 cont deriv nonneg t ht
  by_contra! trapped
  let c := Δ * s 0 ^ 2
  have cPos : 0 < c := mul_pos ΔPos (sq_pos_of_pos start)
  have positiveRate (t : ℝ) (ht : 0 < t) : c ≤ scalarVelocity Δ m (s t) := by
    have low : s 0 ≤ s t := rise t ht.le
    have large : 1 ≤ 2 * (1 - s t) := by linarith [trapped t ht.le]
    have nonnegS : 0 ≤ s t := (range t ht.le).1
    have nonnegΔs : 0 ≤ Δ * s t := mul_nonneg ΔPos.le nonnegS
    have factor : Δ * s t ≤ Δ * s t - m := by linarith
    calc
      c ≤ Δ * (s t) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ start.le low 2) ΔPos.le
      _ = 1 * (s t * (Δ * s t)) := by ring
      _ ≤ (2 * (1 - s t)) * (s t * (Δ * s t - m)) :=
        mul_le_mul large (mul_le_mul_of_nonneg_left factor nonnegS)
          (mul_nonneg nonnegS nonnegΔs) (by linarith)
      _ = _ := by unfold scalarVelocity; ring
  let t := 1 / c
  have ht : 0 ≤ t := (one_div_pos.mpr cPos).le
  have growth := checkedForwardLinearLower s _ c cont deriv positiveRate t ht
  have timeProduct : c * t = 1 := by dsimp only [t]; field_simp
  rw [timeProduct] at growth
  linarith [trapped t ht]

private theorem sumPair {I : Type} [Fintype I] [DecidableEq I]
    (i j : I) (distinct : i ≠ j) (f : I → ℝ)
    (outside : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    (∑ k, f k) = f i + f j := by
  calc
    _ = ∑ k, ((if k = i then f i else 0) + (if k = j then f j else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hi : k = i
      · subst k; simp [distinct]
      by_cases hj : k = j
      · subst k; simp [hi]
      simp [hi, hj, outside k hi hj]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private def coeff {I A : Type} [Fintype A] (d : A → I → ℝ) (i j : I) : ℝ :=
  ∑ a, d a i * d a j

private theorem coeffSym {I A : Type} [Fintype A] (d : A → I → ℝ) (i j : I) :
    coeff d i j = coeff d j i := Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem coeffMargin {I A : Type} [Fintype A] (d : A → I → ℝ) (i j : I) :
    Margins.margin (Margins.col d i) (Margins.col d j) = coeff d i i - coeff d i j := by
  unfold Margins.margin Margins.col coeff
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem coeffSeparation {I A : Type} [Fintype A] (d : A → I → ℝ) (i j : I) :
    Margins.separation (Margins.col d i) (Margins.col d j) =
      coeff d i i + coeff d j j - 2 * coeff d i j := by
  unfold Margins.separation Margins.col coeff
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem planeProjectorIdentities {I : Type} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (X : Matrix I I ℝ) (i j : I) (distinct : i ≠ j)
    (pi : p i = 1) (pj : p j = 0)
    (admissible : Descent.projectionAtTrace (Matrix.diagonal p).trace X)
    (outside : ∀ k, k ≠ i → k ≠ j → ∀ l, X k l = Matrix.diagonal p k l) :
    X i i = 1 - X j j ∧ X i j ^ 2 = X j j * (1 - X j j) := by
  have hSym (k l : I) : X l k = X k l := congrFun (congrFun admissible.1 k) l
  have offCol (k : I) (ki : k ≠ i) (kj : k ≠ j) : X k j = 0 := by
    rw [outside k ki kj j, Matrix.diagonal_apply_ne p kj]
  have traceSum : (∑ k, (X k k - Matrix.diagonal p k k)) = 0 := by
    rw [Finset.sum_sub_distrib]
    change X.trace - (Matrix.diagonal p).trace = 0
    rw [admissible.2.2, sub_self]
  have sumEq := sumPair i j distinct (fun k => X k k - Matrix.diagonal p k k)
    (fun k ki kj => sub_eq_zero.mpr (outside k ki kj k))
  rw [traceSum] at sumEq
  simp only [Matrix.diagonal_apply_eq, pi, pj] at sumEq
  have diag : X i i = 1 - X j j := by linarith only [sumEq]
  have idemEntry : (X * X) j j = X j j := congrFun (congrFun admissible.2.1 j) j
  rw [Matrix.mul_apply, sumPair i j distinct (fun k => X j k * X k j)
    (fun k ki kj => by change X j k * X k j = 0; rw [offCol k ki kj, mul_zero])] at idemEntry
  change X j i * X i j + X j j * X j j = X j j at idemEntry
  rw [hSym i j] at idemEntry
  exact ⟨diag, by nlinarith only [idemEntry]⟩

theorem checkedPlaneVelocity {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (d : A → I → ℝ) (p : I → ℝ) (X : Matrix I I ℝ) (i j : I) (distinct : i ≠ j)
    (pi : p i = 1) (pj : p j = 0)
    (admissible : Descent.projectionAtTrace (Matrix.diagonal p).trace X)
    (outside : ∀ k, k ≠ i → k ≠ j → ∀ l, X k l = Matrix.diagonal p k l) :
    Descent.projectorVelocity (diagonalActions d) X j j =
      scalarVelocity (Margins.separation (Margins.col d i) (Margins.col d j))
        (Margins.margin (Margins.col d i) (Margins.col d j)) (X j j) := by
  obtain ⟨diag, square⟩ := planeProjectorIdentities p X i j distinct pi pj admissible outside
  have hSym (k l : I) : X l k = X k l := congrFun (congrFun admissible.1 k) l
  have offCol (k : I) (ki : k ≠ i) (kj : k ≠ j) : X k j = 0 := by
    rw [outside k ki kj j, Matrix.diagonal_apply_ne p kj]
  let D := Descent.actionD (diagonalActions d) X
  have weighted (k l : I) : D k l = coeff d k l * X k l := Descent.checkedDiagonalD d X k l
  have dx (k : I) : (D * X) k j = D k i * X i j + D k j * X j j := by
    rw [Matrix.mul_apply]
    exact sumPair i j distinct _ fun l li lj => by rw [offCol l li lj, mul_zero]
  have dxEntry : (D * X) j j = coeff d i j * X i j ^ 2 + coeff d j j * X j j ^ 2 := by
    rw [dx, weighted j i, weighted j j, hSym i j, coeffSym d j i]
    ring
  have xdEntry : (X * D) j j = coeff d i j * X i j ^ 2 + coeff d j j * X j j ^ 2 := by
    rw [Matrix.mul_apply, sumPair i j distinct (fun k => X j k * D k j)
      (fun k ki kj => by
        change X j k * _ = 0
        rw [← hSym j k, offCol k ki kj, zero_mul])]
    rw [weighted i j, weighted j j, hSym i j]
    ring
  have xdxEntry : (X * D * X) j j =
      coeff d i i * X i i * X i j ^ 2 + 2 * coeff d i j * X j j * X i j ^ 2 +
        coeff d j j * X j j ^ 3 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply,
      sumPair i j distinct (fun k => X j k * (D * X) k j)
        (fun k ki kj => by
        change X j k * _ = 0
        rw [← hSym j k, offCol k ki kj, zero_mul])]
    rw [dx i, dx j, weighted i i, weighted i j, weighted j i, weighted j j,
      hSym i j, coeffSym d j i]
    ring
  have velocity : Descent.projectorVelocity (diagonalActions d) X =
      D * X + X * D - (X * D * X + X * D * X) := by
    change (1 - X) * D * X + X * D * (1 - X) = _
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [velocity]
  simp only [Matrix.add_apply, Matrix.sub_apply, dxEntry, xdEntry, xdxEntry]
  rw [diag, square, coeffSeparation, coeffMargin]
  unfold scalarVelocity
  ring

private theorem pairDistinct {I : Type} (p : I → ℝ) (i j : I)
    (pi : p i = 1) (pj : p j = 0) : i ≠ j := by
  intro equal
  rw [equal, pj] at pi
  exact zero_ne_one pi

private theorem entryAbsLeFrobenius {I : Type} [Fintype I]
    (Q P : Matrix I I ℝ) (k l : I) :
    |Q k l - P k l| ≤ Descent.frobeniusDistance Q P := by
  let r := Descent.coordinateDistance Q P
  have rNonneg : 0 ≤ r := dist_nonneg
  have outer := (dist_pi_le_iff rNonneg).mp (show Descent.coordinateDistance Q P ≤ r from le_rfl) k
  have inner := (dist_pi_le_iff rNonneg).mp outer l
  exact (by simpa only [Real.dist_eq] using inner : |Q k l - P k l| ≤ r).trans
    (Descent.checkedMetricComparison Q P).1

theorem checkedPairUnstableFromFrozenAxes (freeze : Axes.frozenAxis) : diagonalPairInstability := by
  intro I A _ _ _ d p flow i j bits pi pj distinctSig marginNonpos stable
  let P := Matrix.diagonal p
  have distinct := pairDistinct p i j pi pj
  obtain ⟨δ, δPos, stays⟩ := stable (1 / 2) (by norm_num)
  let n : ℝ := Fintype.card I
  have nNonneg : 0 ≤ n := Nat.cast_nonneg _
  let r := δ / (n + 1)
  have den : 0 < n + 1 := by linarith
  have rPos : 0 < r := div_pos δPos den
  obtain ⟨u, uPos, uAtMostOne, near⟩ := Margins.nearby_axis p i j pi r rPos
  let W (s : ℝ) := Margins.replaceLine (Margins.residual p i) (Margins.axis i j s)
  let Q := W u
  have qSym : Q.transpose = Q := Margins.replace_sym _ _
  have qIdem : Q * Q = Q := Margins.replace_idem _ _ (Margins.residual_bits p bits i)
    (Margins.axis_unit i j distinct u uPos.le uAtMostOne) (Margins.residual_axis p i j pj u)
  have qTrace : Q.trace = P.trace := by
    calc
      Q.trace = (Matrix.diagonal (Margins.residual p i)).trace + 1 :=
        Margins.replace_trace _ _ (Margins.axis_unit i j distinct u uPos.le uAtMostOne)
      _ = (W 0).trace :=
        (Margins.replace_trace _ _ (Margins.axis_unit i j distinct 0 le_rfl zero_le_one)).symm
      _ = P.trace := congrArg Matrix.trace (Margins.recover p i j pi)
  have valid : Descent.projectionAtTrace P.trace Q := ⟨qSym, qIdem, qTrace⟩
  have coordNear : Descent.coordinateDistance Q P < r := by
    unfold Descent.coordinateDistance
    exact (dist_pi_lt_iff rPos).2 fun k => (dist_pi_lt_iff rPos).2 fun l => by
      simpa only [Real.dist_eq] using near k l
  have normNear : Descent.frobeniusDistance Q P < δ := by
    have upper : n * r < δ := by
      have step : r * n < r * (n + 1) := mul_lt_mul_of_pos_left (by linarith) rPos
      have exactValue : r * (n + 1) = δ := by dsimp only [r]; field_simp
      simpa only [mul_comm n r, exactValue] using step
    exact ((Descent.checkedMetricComparison Q P).2.trans
      (mul_le_mul_of_nonneg_left coordNear.le nNonneg)).trans_lt upper
  have initialOutside (k : I) (ki : k ≠ i) (kj : k ≠ j) (l : I) : Q k l = P k l := by
    change (Margins.replaceLine (Margins.residual p i) (Margins.axis i j u)) k l =
      Matrix.diagonal p k l
    simp only [Margins.replaceLine, Margins.outer, Matrix.add_apply, Matrix.of_apply,
      Margins.axis, if_neg ki, if_neg kj, zero_mul, add_zero]
    by_cases kl : k = l
    · subst l; simp [Margins.residual, ki]
    · simp [Matrix.diagonal_apply_ne, kl]
  have outside (t : ℝ) (ht : 0 ≤ t) (k : I) (ki : k ≠ i) (kj : k ≠ j) (l : I) :
      flow.path Q t k l = P k l := by
    have qkk : Q k k = p k := (initialOutside k ki kj k).trans (Matrix.diagonal_apply_eq p k)
    have pure : Q k k = 0 ∨ Q k k = 1 := qkk.symm ▸ bits k
    exact (freeze d P.trace flow Q valid k pure t ht l).trans (initialOutside k ki kj l)
  let s (t : ℝ) := flow.path Q t j j
  have cont : ContinuousOn s (Ici 0) :=
    (continuous_id.matrix_elem j j).comp_continuousOn (flow.continuous Q valid)
  have start : 0 < s 0 := by
    change 0 < flow.path Q 0 j j
    rw [flow.starts Q valid]
    have qjj : Q j j = u := by
      change Margins.replaceLine (Margins.residual p i) (Margins.axis i j u) j j = u
      simp [Margins.replaceLine, Margins.outer, Margins.residual, Margins.axis, distinct.symm, pj,
        ← pow_two, Real.sq_sqrt uPos.le]
    rw [qjj]
    exact uPos
  have range (t : ℝ) (ht : 0 ≤ t) : 0 ≤ s t ∧ s t ≤ 1 := by
    have h := (planeProjectorIdentities p (flow.path Q t) i j distinct pi pj
      (flow.preserves Q valid t ht) (outside t ht)).2
    have product : 0 ≤ s t * (1 - s t) := h ▸ sq_nonneg (flow.path Q t i j)
    constructor
    · by_contra! negative
      exact (not_lt_of_ge product) (mul_neg_of_neg_of_pos negative (by linarith))
    · by_contra! large
      exact (not_lt_of_ge product) (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  have derivative (t : ℝ) (ht : 0 < t) :
      HasDerivAt s (scalarVelocity (Margins.separation (Margins.col d i) (Margins.col d j))
        (Margins.margin (Margins.col d i) (Margins.col d j)) (s t)) t := by
    have diff := flow.derivative Q valid t ht j j
    rw [checkedPlaneVelocity d p (flow.path Q t) i j distinct pi pj
      (flow.preserves Q valid t ht.le) (outside t ht.le)] at diff
    exact diff
  obtain ⟨t, ht, escapes⟩ := checkedScalarEscape s _ _ (Margins.sep_pos distinctSig)
    marginNonpos cont start range derivative
  have close := stays Q valid normNear t ht
  have entry := entryAbsLeFrobenius (flow.path Q t) P j j
  change |s t - P j j| ≤ Descent.frobeniusDistance (flow.path Q t) P at entry
  have omitted : P j j = 0 := (Matrix.diagonal_apply_eq p j).trans pj
  rw [omitted, sub_zero, abs_of_nonneg (range t ht).1] at entry
  exact (not_lt_of_ge (escapes.trans entry)) close

theorem checkedPairUnstable : diagonalPairInstability :=
  checkedPairUnstableFromFrozenAxes Axes.checkedFrozenAxis

end
end FrontierRL.PlaneFlow

set_option autoImplicit false

namespace FrontierRL.LiftPlane

open FrontierRL.Descent

def stableImpliesStrictMargin : Prop :=
  PlaneFlow.diagonalPairInstability →
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ)
    (flow : ForwardFlow P.trace (projectorVelocity T)),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) →
    P.transpose = P → P * P = P → (∀ a, P * T a = T a * P) →
    LyapunovStableFor frobeniusDistance flow P →
    Composition.strictRetainedOmitted (Coordinates.conjugate O P) d

end FrontierRL.LiftPlane

namespace FrontierRL.LiftPlane

open Set FrontierRL.Descent
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

private theorem reverseOrthogonality (U : Matrix I I ℝ) (left : U.transpose * U = 1) :
    U.transpose * U.transpose.transpose = 1 := by
  simpa only [Matrix.transpose_transpose] using left

private theorem forwardInverse (U Q : Matrix I I ℝ) (left : U.transpose * U = 1) :
    changeBasis U (changeBasis U.transpose Q) = Q := by
  calc
    changeBasis U (changeBasis U.transpose Q) = (U.transpose * U) * Q * (U.transpose * U) := by
      simp only [changeBasis, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Q := by rw [left, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq I] in
private theorem changeBasisContinuous (U : Matrix I I ℝ) : Continuous (changeBasis U) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

omit [DecidableEq I] in
private theorem changeBasisDerivative (U : Matrix I I ℝ) {path : ℝ → Matrix I I ℝ}
    {velocity : Matrix I I ℝ} {t : ℝ} (hd : EntryDerivative path velocity t) :
    EntryDerivative (fun s => changeBasis U (path s)) (changeBasis U velocity) t := by
  intro i j
  exact HasDerivAt.fun_sum fun k _ =>
    (HasDerivAt.fun_sum fun l _ => (hd l k).const_mul (U.transpose i l)).mul_const (U k j)

def conjugatedFlow (T : A → Matrix I I ℝ) (U : Matrix I I ℝ) {μ : ℝ}
    (flow : ForwardFlow μ (projectorVelocity T))
    (left : U.transpose * U = 1) (right : U * U.transpose = 1) :
    ForwardFlow μ (projectorVelocity fun a => changeBasis U (T a)) := by
  let back := changeBasis U.transpose
  have backPreserves (Q : Matrix I I ℝ) (start : projectionAtTrace μ Q) :
      projectionAtTrace μ (back Q) :=
    checkedProjectorClassChangeBasis μ U.transpose Q (reverseOrthogonality U left) start
  refine {
    path := fun Q t => changeBasis U (flow.path (back Q) t)
    starts := ?_
    continuous := ?_
    preserves := ?_
    derivative := ?_ }
  · intro Q start
    rw [flow.starts (back Q) (backPreserves Q start)]
    exact forwardInverse U Q left
  · intro Q start
    exact (changeBasisContinuous U).comp_continuousOn (flow.continuous (back Q) (backPreserves Q start))
  · intro Q start t ht
    exact checkedProjectorClassChangeBasis μ U _ right
      (flow.preserves (back Q) (backPreserves Q start) t ht)
  · intro Q start t ht
    have derivative := changeBasisDerivative U (flow.derivative (back Q) (backPreserves Q start) t ht)
    rwa [checkedVelocityChangeBasis T U (flow.path (back Q) t) left right] at derivative

theorem checkedTransportStability (T : A → Matrix I I ℝ) (U P : Matrix I I ℝ) {μ : ℝ}
    (flow : ForwardFlow μ (projectorVelocity T))
    (left : U.transpose * U = 1) (right : U * U.transpose = 1)
    (stable : LyapunovStableFor frobeniusDistance flow P) :
    LyapunovStableFor frobeniusDistance (conjugatedFlow T U flow left right) (changeBasis U P) := by
  intro ε hε
  obtain ⟨δ, hδ, stays⟩ := stable ε hε
  refine ⟨δ, hδ, ?_⟩
  intro Q start near t ht
  let back := changeBasis U.transpose
  have backStart : projectionAtTrace μ (back Q) :=
    checkedProjectorClassChangeBasis μ U.transpose Q (reverseOrthogonality U left) start
  have backNear : frobeniusDistance (back Q) P < δ := by
    rw [← checkedFrobeniusChangeBasis U (back Q) P right, forwardInverse U Q left]
    exact near
  change frobeniusDistance (changeBasis U (flow.path (back Q) t)) (changeBasis U P) < ε
  rw [checkedFrobeniusChangeBasis U _ _ right]
  exact stays (back Q) backStart backNear t ht

private theorem transportAtCenter (T : A → Matrix I I ℝ) (U P : Matrix I I ℝ)
    (flow : ForwardFlow P.trace (projectorVelocity T))
    (left : U.transpose * U = 1) (right : U * U.transpose = 1)
    (stable : LyapunovStableFor frobeniusDistance flow P) :
    ∃ transported : ForwardFlow (changeBasis U P).trace
        (projectorVelocity (fun a => changeBasis U (T a))),
      LyapunovStableFor frobeniusDistance transported (changeBasis U P) := by
  rw [Descent.traceChangeBasis U P right]
  exact ⟨conjugatedFlow T U flow left right, checkedTransportStability T U P flow left right stable⟩

theorem checkedStableImpliesStrictMargin : stableImpliesStrictMargin := by
  intro plane I A _ _ _ T P O d flow oLeft oRight known pSym pIdem commutes stable
  let Q := Coordinates.conjugate O P
  obtain ⟨U, index, uLeft, uRight, projection, actions⟩ :=
    Coordinates.checkedOriginalIndexedCoordinates T P O d oLeft oRight known pSym pIdem commutes
  let p (j : I) := Coordinates.bit (index j).1.2
  let eig (a : A) (j : I) := (index j).1.1.val a
  have projectionEq : changeBasis U P = Matrix.diagonal p := projection
  have actionEq : (fun a => changeBasis U (T a)) = PlaneFlow.diagonalActions eig := funext actions
  let hasStableFlow (M : Matrix I I ℝ) (S : A → Matrix I I ℝ) : Prop :=
    ∃ moved : ForwardFlow M.trace (projectorVelocity S),
      LyapunovStableFor frobeniusDistance moved M
  have transported : hasStableFlow (Matrix.diagonal p) (PlaneFlow.diagonalActions eig) := by
    rw [← projectionEq, ← actionEq]
    exact transportAtCenter T U P flow uLeft uRight stable
  obtain ⟨moved, movedStable⟩ := transported
  have bits : Margins.bits p := by
    intro j
    cases h : (index j).1.2 <;> simp [p, Coordinates.bit, h]
  have pairTest : Margins.pairCondition eig p := by
    intro i j hi hj distinct
    by_contra! negative
    exact (plane eig p moved i j bits hi hj distinct negative) movedStable
  have blockTest := (Coordinates.checkedPairTestTransfer Q d index).mp pairTest
  have qIdem : Q * Q = Q := by
    exact (checkedProjectorClassChangeBasis P.trace O P oRight ⟨pSym, pIdem, rfl⟩).2.1
  have qCommutes (a : A) : Q * Matrix.diagonal (d a) = Matrix.diagonal (d a) * Q := by
    change Coordinates.conjugate O P * Matrix.diagonal (d a) =
      Matrix.diagonal (d a) * Coordinates.conjugate O P
    rw [← known a, ← Coordinates.conjugateProduct O _ _ oRight,
      ← Coordinates.conjugateProduct O _ _ oRight, commutes a]
  change Composition.strictRetainedOmitted Q d
  intro x y retained available distinct
  have omitted : 0 < Module.finrank ℝ (Coordinates.jointBlock Q d (y, false)) := by
    rw [Coordinates.checkedJointDimension Q d y qIdem qCommutes] at available
    omega
  exact blockTest x y retained omitted distinct

end
end FrontierRL.LiftPlane

set_option autoImplicit false

namespace FrontierRL.ProjectorTheorem

open Set FrontierRL.Descent

def strictlySuboptimal {I A : Type} [Fintype I] [Fintype A]
    (T : A → Matrix I I ℝ) (P : Matrix I I ℝ) : Prop :=
  ∃ Q : Matrix I I ℝ, projectionAtTrace P.trace Q ∧ Coordinates.score T P < Coordinates.score T Q

def solution {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P : Matrix I I ℝ)
    (flow : ForwardFlow P.trace (projectorVelocity T)) : Prop :=
  LyapunovStableFor frobeniusDistance flow P ∧ strictlySuboptimal T P

def retainedMassInversion {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (Q : Matrix I I ℝ) (d : A → I → ℝ) : Prop :=
  ∃ x y : Set.range (Coordinates.signature d),
    0 < Module.finrank ℝ (Coordinates.jointBlock Q d (x, true)) ∧
    Module.finrank ℝ (Coordinates.jointBlock Q d (y, true)) <
      Module.finrank ℝ (Coordinates.jointSpace d y.val) ∧
    Margins.mass x.val < Margins.mass y.val

def stabilityClassification : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ)
    (flow : ForwardFlow P.trace (projectorVelocity T)),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) →
    P.transpose = P → P * P = P →
    (LyapunovStableFor frobeniusDistance flow P ↔
      (∀ a, P * T a = T a * P) ∧ Composition.strictRetainedOmitted (Coordinates.conjugate O P) d)

def stabilityLocalMaximum : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ)
    (flow : ForwardFlow P.trace (projectorVelocity T)),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) →
    P.transpose = P → P * P = P →
    (LyapunovStableFor frobeniusDistance flow P ↔ Coordinates.fixedTraceLocalMaximum T P)

def solutionClassification : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ)
    (flow : ForwardFlow P.trace (projectorVelocity T)),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) →
    P.transpose = P → P * P = P →
    (solution T P flow ↔
      (∀ a, P * T a = T a * P) ∧
      Composition.strictRetainedOmitted (Coordinates.conjugate O P) d ∧
      retainedMassInversion (Coordinates.conjugate O P) d)

end FrontierRL.ProjectorTheorem

namespace FrontierRL.ProjectorTheorem

open FrontierRL.Descent

private theorem suboptimalIffNotGlobal {I A : Type} [Fintype I] [Fintype A]
    (T : A → Matrix I I ℝ) (P : Matrix I I ℝ) :
    strictlySuboptimal T P ↔ ¬ Composition.fixedTraceGlobalMaximum T P := by
  constructor
  · rintro ⟨Q, ⟨qSym, qIdem, qTrace⟩, higher⟩ maximum
    exact (not_lt_of_ge (maximum Q qSym qIdem qTrace)) higher
  · intro notMaximum
    unfold Composition.fixedTraceGlobalMaximum at notMaximum
    push_neg at notMaximum
    simpa only [strictlySuboptimal, projectionAtTrace, and_assoc] using notMaximum

theorem checkedStabilityClassification : stabilityClassification := by
  intro I A _ _ _ T P O d flow left right known pSym pIdem
  constructor
  · intro stable
    have commutes := Stationary.checkedStableImpliesCommutation T P O d flow
      left right known pSym pIdem stable
    exact ⟨commutes,
      LiftPlane.checkedStableImpliesStrictMargin PlaneFlow.checkedPairUnstable T P O d flow
        left right known pSym pIdem commutes stable⟩
  · rintro ⟨commutes, strict⟩
    exact Sufficient.checkedStableFromCriterion T P O d flow left right known pSym pIdem
      commutes strict

theorem checkedStabilityLocalMaximum : stabilityLocalMaximum := by
  intro I A _ _ _ T P O d flow left right known pSym pIdem
  exact (checkedStabilityClassification T P O d flow left right known pSym pIdem).trans
    (Composition.checkedStructuralClassification T P O d left right known pSym pIdem).symm

theorem checkedRetainedMassInversion {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (Q : Matrix I I ℝ) (d : A → I → ℝ) :
    retainedMassInversion Q d ↔ ¬ Composition.retainedMassDominates Q d := by
  constructor
  · rintro ⟨x, y, retained, available, inversion⟩ dominates
    exact (not_le_of_gt inversion) (dominates x y retained available)
  · intro notDominates
    unfold Composition.retainedMassDominates at notDominates
    push_neg at notDominates
    exact notDominates

theorem checkedSolutionClassification : solutionClassification := by
  intro I A _ _ _ T P O d flow left right known pSym pIdem
  have stableTest := checkedStabilityClassification T P O d flow left right known pSym pIdem
  have localTest := checkedStabilityLocalMaximum T P O d flow left right known pSym pIdem
  have suboptimalTest (stable : LyapunovStableFor frobeniusDistance flow P) :
      strictlySuboptimal T P ↔ retainedMassInversion (Coordinates.conjugate O P) d :=
    (suboptimalIffNotGlobal T P).trans
      (Composition.checkedSuboptimalLocal T P O d left right known pSym pIdem (localTest.mp stable))
  constructor
  · rintro ⟨stable, suboptimal⟩
    obtain ⟨commutes, margins⟩ := stableTest.mp stable
    exact ⟨commutes, margins, (suboptimalTest stable).mp suboptimal⟩
  · rintro ⟨commutes, margins, inversion⟩
    have stable := stableTest.mpr ⟨commutes, margins⟩
    exact ⟨stable, (suboptimalTest stable).mpr inversion⟩

end FrontierRL.ProjectorTheorem

set_option autoImplicit false

namespace FrontierRL.Frames

open Finset
noncomputable section

def projection {I K : Type} [Fintype K] (Φ : Matrix I K ℝ) : Matrix I I ℝ :=
  Φ * Φ.transpose

def compression {I K : Type} [Fintype I] (T : Matrix I I ℝ) (Φ : Matrix I K ℝ) :
    Matrix K K ℝ :=
  Φ.transpose * T * Φ

def frameScore {I K A : Type} [Fintype I] [Fintype K] [Fintype A]
    (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ) : ℝ :=
  ∑ a, Matrix.trace (compression (T a) Φ * compression (T a) Φ)

def projectorScore {I A : Type} [Fintype I] [Fintype A]
    (T : A → Matrix I I ℝ) (P : Matrix I I ℝ) : ℝ :=
  ∑ a, Matrix.trace (P * T a * P * T a)

def ambientField {I K A : Type} [Fintype I] [Fintype K] [Fintype A]
    (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ) : Matrix I K ℝ :=
  ∑ a, T a * Φ * compression (T a) Φ

def frameField {I K A : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype A]
    (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ) : Matrix I K ℝ :=
  (1 - projection Φ) * ambientField T Φ

def horizontalGradient {I K A : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype A]
    (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ) : Matrix I K ℝ :=
  (4 : ℝ) • frameField T Φ

def frobeniusPair {I K : Type} [Fintype I] [Fintype K]
    (U V : Matrix I K ℝ) : ℝ :=
  Matrix.trace (U.transpose * V)

def frobeniusNorm {I K : Type} [Fintype I] [Fintype K] (U : Matrix I K ℝ) : ℝ :=
  Real.sqrt (frobeniusPair U U)

def EntryDerivative {I K : Type} (γ : ℝ → Matrix I K ℝ)
    (D : Matrix I K ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => γ s i j) (D i j) t

def projectorVelocity {I K : Type} [Fintype K] (Φ D : Matrix I K ℝ) : Matrix I I ℝ :=
  D * Φ.transpose + Φ * D.transpose

def ambientDerivativeIdentity : Prop :=
  ∀ {I K A : Type} [Fintype I] [Fintype K] [Fintype A]
    (T : A → Matrix I I ℝ) (γ : ℝ → Matrix I K ℝ) (D : Matrix I K ℝ) (t : ℝ),
    (∀ a, (T a).transpose = T a) → EntryDerivative γ D t →
    HasDerivAt (fun s => frameScore T (γ s)) (4 * frobeniusPair D (ambientField T (γ t))) t

def horizontalDerivativeIdentity : Prop :=
  ∀ {I K A : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype A]
    (T : A → Matrix I I ℝ) (γ : ℝ → Matrix I K ℝ) (D : Matrix I K ℝ) (t : ℝ),
    (∀ a, (T a).transpose = T a) → EntryDerivative γ D t → (γ t).transpose * D = 0 →
    HasDerivAt (fun s => frameScore T (γ s)) (4 * frobeniusPair D (frameField T (γ t))) t

end
end FrontierRL.Frames

namespace FrontierRL.Frames

open Finset
noncomputable section

private theorem derivativeTranspose {I K : Type} (γ : ℝ → Matrix I K ℝ)
    (D : Matrix I K ℝ) (t : ℝ) (h : EntryDerivative γ D t) :
    EntryDerivative (fun s => (γ s).transpose) D.transpose t :=
  fun i j => h j i

private theorem derivativeMatrixMul {I J K : Type} [Fintype J]
    (γ : ℝ → Matrix I J ℝ) (η : ℝ → Matrix J K ℝ)
    (D : Matrix I J ℝ) (E : Matrix J K ℝ) (t : ℝ)
    (hγ : EntryDerivative γ D t) (hη : EntryDerivative η E t) :
    EntryDerivative (fun s => γ s * η s) (D * η t + γ t * E) t := by
  intro i k
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hγ i j).fun_mul (hη j k)

private theorem derivativeTrace {I : Type} [Fintype I] (γ : ℝ → Matrix I I ℝ)
    (D : Matrix I I ℝ) (t : ℝ) (hγ : EntryDerivative γ D t) :
    HasDerivAt (fun s => (γ s).trace) D.trace t :=
  HasDerivAt.fun_sum fun i _ => hγ i i

private theorem derivativeCompression {I K : Type} [Fintype I]
    (T : Matrix I I ℝ) (γ : ℝ → Matrix I K ℝ) (D : Matrix I K ℝ) (t : ℝ)
    (hγ : EntryDerivative γ D t) :
    EntryDerivative (fun s => compression T (γ s))
      (D.transpose * T * γ t + (γ t).transpose * T * D) t := by
  have hConst : EntryDerivative (fun _ => T) 0 t :=
    fun i j => hasDerivAt_const t (T i j)
  have hLeft : EntryDerivative (fun s => (γ s).transpose * T) (D.transpose * T) t := by
    simpa only [Matrix.mul_zero, add_zero] using derivativeMatrixMul _ _ _ _ _
      (derivativeTranspose γ D t hγ) hConst
  exact derivativeMatrixMul _ _ _ _ _ hLeft hγ

private theorem derivativeOfCompressionTrace {I K : Type} [Fintype I] [Fintype K]
    (T : Matrix I I ℝ) (γ : ℝ → Matrix I K ℝ) (D : Matrix I K ℝ) (t : ℝ)
    (sym : T.transpose = T) (hγ : EntryDerivative γ D t) :
    HasDerivAt (fun s => (compression T (γ s) * compression T (γ s)).trace)
      (4 * frobeniusPair D (T * γ t * compression T (γ t))) t := by
  let Φ := γ t
  let C := compression T Φ
  let X := D.transpose * T * Φ
  let B := X + X.transpose
  have symC : C.transpose = C := by
    simp only [C, compression, Matrix.transpose_mul, Matrix.transpose_transpose, sym,
      Matrix.mul_assoc]
  have trPair : (X.transpose * C).trace = (X * C).trace := calc
    _ = ((X.transpose * C).transpose).trace := (Matrix.trace_transpose _).symm
    _ = (C * X).trace := by rw [Matrix.transpose_mul, symC, Matrix.transpose_transpose]
    _ = (X * C).trace := Matrix.trace_mul_comm _ _
  have dC : EntryDerivative (fun s => compression T (γ s)) B t := by
    simpa only [B, X, Φ, Matrix.transpose_mul, Matrix.transpose_transpose, sym, Matrix.mul_assoc]
      using derivativeCompression T γ D t hγ
  have deriv := derivativeTrace _ _ _ (derivativeMatrixMul _ _ _ _ _ dC dC)
  have trBound : (B * C + C * B).trace = 4 * frobeniusPair D (T * Φ * C) := calc
    _ = 2 * (B * C).trace := by
      rw [Matrix.trace_add, Matrix.trace_mul_comm C B]
      ring
    _ = 4 * (X * C).trace := by
      dsimp only [B]
      rw [Matrix.add_mul, Matrix.trace_add, trPair]
      ring
    _ = _ := by simp only [X, frobeniusPair, Matrix.mul_assoc]
  rw [← trBound]
  exact deriv

theorem checkedAmbientDerivative : ambientDerivativeIdentity := by
  intro I K A _ _ _ T γ D t sym hγ
  unfold frameScore
  have deriv := HasDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => derivativeOfCompressionTrace (T a) γ D t (sym a) hγ)
  change HasDerivAt _ (4 * frobeniusPair D (ambientField T (γ t))) t
  simpa only [ambientField, frobeniusPair, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    using deriv

theorem checkedScoreProjection {I K A : Type} [Fintype I] [Fintype K] [Fintype A]
    (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ) :
    frameScore T Φ = projectorScore T (projection Φ) := by
  unfold frameScore projectorScore
  apply Finset.sum_congr rfl
  intro a _
  symm
  simpa only [projection, compression, Matrix.mul_assoc] using
    Matrix.trace_mul_comm Φ (Φ.transpose * T a * Φ * Φ.transpose * T a)

private theorem transposeHorizontal {I K : Type} [Fintype I]
    (Φ D : Matrix I K ℝ) (h : Φ.transpose * D = 0) : D.transpose * Φ = 0 := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero]
    using congrArg Matrix.transpose h

theorem checkedHorizontalDerivative : horizontalDerivativeIdentity := by
  intro I K A _ _ _ _ T γ D t sym hγ horizontal
  have pairing :
      frobeniusPair D (frameField T (γ t)) = frobeniusPair D (ambientField T (γ t)) := by
    unfold frobeniusPair frameField projection
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, transposeHorizontal _ _ horizontal, Matrix.zero_mul, sub_zero]
  rw [pairing]
  exact checkedAmbientDerivative T γ D t sym hγ

theorem checkedHorizontalField {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A]
    (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ) (orth : Φ.transpose * Φ = 1) :
    Φ.transpose * frameField T Φ = 0 := by
  unfold frameField projection
  rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, orth, Matrix.one_mul, sub_self, Matrix.zero_mul]

theorem checkedProjectorVelocity {I K : Type} [Fintype K]
    (γ : ℝ → Matrix I K ℝ) (D : Matrix I K ℝ) (t : ℝ)
    (hγ : EntryDerivative γ D t) :
    EntryDerivative (fun s => projection (γ s)) (projectorVelocity (γ t) D) t := by
  exact derivativeMatrixMul _ _ _ _ _ hγ (derivativeTranspose γ D t hγ)

theorem checkedProjectorRecovery {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (Φ D : Matrix I K ℝ) (orth : Φ.transpose * Φ = 1) (horizontal : Φ.transpose * D = 0) :
    projectorVelocity Φ D * Φ = D := by
  unfold projectorVelocity
  rw [Matrix.add_mul, Matrix.mul_assoc D, Matrix.mul_assoc Φ, orth, Matrix.mul_one,
    transposeHorizontal Φ D horizontal, Matrix.mul_zero, add_zero]

end
end FrontierRL.Frames

namespace FrontierRL.Frames

open Finset
noncomputable section

private theorem rotatedCompression {I K : Type} [Fintype I] [Fintype K]
    (T : Matrix I I ℝ) (Φ : Matrix I K ℝ) (Q : Matrix K K ℝ) :
    compression T (Φ * Q) = Q.transpose * compression T Φ * Q := by
  simp only [compression, Matrix.transpose_mul, Matrix.mul_assoc]

theorem checkedRightEquivariance {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A]
    (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ) (Q : Matrix K K ℝ)
    (orth : Q * Q.transpose = 1) :
    projection (Φ * Q) = projection Φ ∧
      frameField T (Φ * Q) = frameField T Φ * Q ∧ frameScore T (Φ * Q) = frameScore T Φ := by
  have cancel {J : Type} [Fintype J] (V : Matrix K J ℝ) : Q * (Q.transpose * V) = V := by
    rw [← Matrix.mul_assoc, orth, Matrix.one_mul]
  have pEq : projection (Φ * Q) = projection Φ := by
    simp only [projection, Matrix.transpose_mul, Matrix.mul_assoc, cancel]
  have gEq : ambientField T (Φ * Q) = ambientField T Φ * Q := by
    unfold ambientField
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    simp only [rotatedCompression, Matrix.mul_assoc, cancel]
  refine ⟨pEq, ?_, ?_⟩
  · simp only [frameField, pEq, gEq, Matrix.mul_assoc]
  · rw [checkedScoreProjection T (Φ * Q), checkedScoreProjection T Φ, pEq]

theorem checkedRightOrthonormal {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (Φ : Matrix I K ℝ) (Q : Matrix K K ℝ) (frameOrth : Φ.transpose * Φ = 1)
    (rightOrth : Q.transpose * Q = 1) :
    (Φ * Q).transpose * (Φ * Q) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc Q.transpose, ← Matrix.mul_assoc Φ.transpose,
    frameOrth, Matrix.one_mul, rightOrth]

private theorem pairSelfNonnegative {I K : Type} [Fintype I] [Fintype K]
    (D : Matrix I K ℝ) : 0 ≤ frobeniusPair D D := by
  change 0 ≤ ∑ j, ∑ i, D i j * D i j
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => mul_self_nonneg (D i j)

theorem checkedProjectorMetricSquared {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (Φ D : Matrix I K ℝ) (orth : Φ.transpose * Φ = 1) (horizontal : Φ.transpose * D = 0) :
    frobeniusPair (projectorVelocity Φ D) (projectorVelocity Φ D) = 2 * frobeniusPair D D := by
  let V := projectorVelocity Φ D
  have transposeV : V.transpose = V := by
    simp only [V, projectorVelocity, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, add_comm]
  have first : (D * Φ.transpose) * (D * Φ.transpose) = 0 := by
    rw [Matrix.mul_assoc D, ← Matrix.mul_assoc Φ.transpose, horizontal,
      Matrix.zero_mul, Matrix.mul_zero]
  have second : (D * Φ.transpose) * (Φ * D.transpose) = D * D.transpose := by
    rw [Matrix.mul_assoc D, ← Matrix.mul_assoc Φ.transpose, orth, Matrix.one_mul]
  have third : (Φ * D.transpose) * (D * Φ.transpose) = Φ * (D.transpose * D) * Φ.transpose := by
    simp only [Matrix.mul_assoc]
  have fourth : (Φ * D.transpose) * (Φ * D.transpose) = 0 := by
    rw [Matrix.mul_assoc Φ, ← Matrix.mul_assoc D.transpose,
      transposeHorizontal Φ D horizontal, Matrix.zero_mul, Matrix.mul_zero]
  have square : V * V = D * D.transpose + Φ * (D.transpose * D) * Φ.transpose := by
    simp only [V, projectorVelocity, Matrix.add_mul, Matrix.mul_add, first, second, third,
      fourth, zero_add, add_zero]
    exact add_comm _ _
  change (V.transpose * V).trace = 2 * (D.transpose * D).trace
  rw [transposeV, square, Matrix.trace_add, Matrix.trace_mul_comm D D.transpose,
    Matrix.trace_mul_cycle Φ, orth, Matrix.one_mul]
  ring

theorem checkedProjectorMetric {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (Φ D : Matrix I K ℝ) (orth : Φ.transpose * Φ = 1) (horizontal : Φ.transpose * D = 0) :
    frobeniusNorm (projectorVelocity Φ D) = Real.sqrt 2 * frobeniusNorm D := by
  unfold frobeniusNorm
  rw [checkedProjectorMetricSquared Φ D orth horizontal, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]

end
end FrontierRL.Frames

namespace FrontierRL.Frames

open Filter Topology
noncomputable section

private theorem derivativeAffine {I K : Type}
    (Φ D : Matrix I K ℝ) (t : ℝ) : EntryDerivative (fun s : ℝ => Φ + s • D) D t := by
  intro i j
  change HasDerivAt (fun s : ℝ => Φ i j + s * D i j) (D i j) t
  simpa using ((hasDerivAt_id t).mul_const (D i j)).const_add (Φ i j)

theorem checkedFrameTangent {I K : Type} [Fintype I] [DecidableEq K]
    (γ : ℝ → Matrix I K ℝ) (D : Matrix I K ℝ) (t : ℝ)
    (hγ : EntryDerivative γ D t)
    (orth : ∀ᶠ s in 𝓝 t, (γ s).transpose * γ s = 1) :
    D.transpose * γ t + (γ t).transpose * D = 0 := by
  have deriv := derivativeMatrixMul _ _ _ _ _ (derivativeTranspose γ D t hγ) hγ
  ext i j
  have event : (fun s => ((γ s).transpose * γ s) i j) =ᶠ[𝓝 t]
      (fun _ => (1 : Matrix K K ℝ) i j) :=
    orth.mono fun _ hs => congrFun (congrFun hs i) j
  exact (deriv i j).unique ((hasDerivAt_const t _).congr_of_eventuallyEq event)

private theorem pairScale {I K : Type} [Fintype I] [Fintype K]
    (c : ℝ) (D : Matrix I K ℝ) :
    frobeniusPair (c • D) (c • D) = c ^ 2 * frobeniusPair D D := by
  simp only [frobeniusPair, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  ring

private theorem pairScaleRight {I K : Type} [Fintype I] [Fintype K]
    (c : ℝ) (D V : Matrix I K ℝ) :
    frobeniusPair D (c • V) = c * frobeniusPair D V := by
  simp only [frobeniusPair, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem checkedAffineGradient {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [Fintype A] (T : A → Matrix I I ℝ) (Φ D : Matrix I K ℝ)
    (sym : ∀ a, (T a).transpose = T a) (horizontal : Φ.transpose * D = 0) :
    HasDerivAt (fun s : ℝ => frameScore T (Φ + s • D))
      (frobeniusPair D (horizontalGradient T Φ)) 0 := by
  rw [horizontalGradient, pairScaleRight]
  have deriv := checkedHorizontalDerivative T (fun s : ℝ => Φ + s • D) D 0 sym
    (derivativeAffine Φ D 0) (by simpa using horizontal)
  simpa only [zero_smul, add_zero] using deriv

theorem checkedGradientHorizontal {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (orth : Φ.transpose * Φ = 1) :
    Φ.transpose * horizontalGradient T Φ = 0 := by
  rw [horizontalGradient, Matrix.mul_smul, checkedHorizontalField T Φ orth, smul_zero]

theorem checkedGradientSpeed {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [Fintype A] (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ) :
    frobeniusNorm (horizontalGradient T Φ) = 4 * frobeniusNorm (frameField T Φ) := by
  unfold horizontalGradient frobeniusNorm
  rw [pairScale, Real.sqrt_mul (sq_nonneg (4 : ℝ)), Real.sqrt_sq (by norm_num : 0 ≤ (4 : ℝ))]

theorem checkedProjectorAscent {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A]
    (T : A → Matrix I I ℝ) (γ : ℝ → Matrix I K ℝ) (t : ℝ)
    (sym : ∀ a, (T a).transpose = T a) (orth : (γ t).transpose * γ t = 1)
    (flow : EntryDerivative γ (frameField T (γ t)) t) :
    HasDerivAt (fun s => projectorScore T (projection (γ s)))
      (frobeniusNorm (horizontalGradient T (γ t)) ^ 2 / 4) t := by
  have scoreEq : (fun s => projectorScore T (projection (γ s))) = (fun s => frameScore T (γ s)) :=
    funext fun s => (checkedScoreProjection T (γ s)).symm
  rw [scoreEq]
  have h := checkedHorizontalDerivative T γ (frameField T (γ t)) t sym flow
    (checkedHorizontalField T (γ t) orth)
  rw [frobeniusNorm, Real.sq_sqrt (pairSelfNonnegative _), horizontalGradient, pairScale]
  convert h using 1
  ring

end
end FrontierRL.Frames

namespace FrontierRL.Frames

noncomputable section

private theorem projectionFixesFrame {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (Φ : Matrix I K ℝ) (orth : Φ.transpose * Φ = 1) :
    projection Φ * Φ = Φ := by
  rw [projection, Matrix.mul_assoc, orth, Matrix.mul_one]

theorem checkedSameProjectorFrames {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (Φ Ψ : Matrix I K ℝ) (orthΦ : Φ.transpose * Φ = 1) (orthΨ : Ψ.transpose * Ψ = 1)
    (same : projection Φ = projection Ψ) :
    ∃ Q : Matrix K K ℝ, Q.transpose * Q = 1 ∧ Q * Q.transpose = 1 ∧ Ψ = Φ * Q := by
  let Q := Φ.transpose * Ψ
  have factor : Φ * Q = Ψ := calc
    Φ * Q = projection Φ * Ψ := (Matrix.mul_assoc Φ Φ.transpose Ψ).symm
    _ = Ψ := by rw [same, projectionFixesFrame Ψ orthΨ]
  have reverse : Ψ * (Ψ.transpose * Φ) = Φ := calc
    _ = projection Ψ * Φ := (Matrix.mul_assoc Ψ Ψ.transpose Φ).symm
    _ = Φ := by rw [← same, projectionFixesFrame Φ orthΦ]
  refine ⟨Q, ?_, ?_, factor.symm⟩
  · calc
      Q.transpose * Q = Ψ.transpose * (Φ * Q) := by
        simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [factor, orthΨ]
  · calc
      Q * Q.transpose = Φ.transpose * (Ψ * (Ψ.transpose * Φ)) := by
        simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [reverse, orthΦ]

theorem checkedRightProjectorVelocity {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (Φ D : Matrix I K ℝ) (Q : Matrix K K ℝ) (orth : Q * Q.transpose = 1) :
    projectorVelocity (Φ * Q) (D * Q) = projectorVelocity Φ D := by
  have cancel (V : Matrix K I ℝ) : Q * (Q.transpose * V) = V := by
    rw [← Matrix.mul_assoc, orth, Matrix.one_mul]
  simp only [projectorVelocity, Matrix.transpose_mul, Matrix.mul_assoc, cancel]

theorem checkedProjectorFieldDescends {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] (T : A → Matrix I I ℝ) (Φ Ψ : Matrix I K ℝ)
    (orthΦ : Φ.transpose * Φ = 1) (orthΨ : Ψ.transpose * Ψ = 1)
    (same : projection Φ = projection Ψ) :
    projectorVelocity Φ (frameField T Φ) = projectorVelocity Ψ (frameField T Ψ) := by
  obtain ⟨Q, _, ortho, representation⟩ := checkedSameProjectorFrames Φ Ψ orthΦ orthΨ same
  rw [representation, (checkedRightEquivariance T Φ Q ortho).2.1,
    checkedRightProjectorVelocity Φ (frameField T Φ) Q ortho]

theorem checkedTangentReduction {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    [DecidableEq K] (Φ D : Matrix I K ℝ) (orth : Φ.transpose * Φ = 1)
    (tangent : D.transpose * Φ + Φ.transpose * D = 0) :
    let H : Matrix I K ℝ := (1 - projection Φ) * D
    Φ.transpose * H = (0 : Matrix K K ℝ) ∧ projectorVelocity Φ H = projectorVelocity Φ D := by
  intro H
  constructor
  · change Φ.transpose * ((1 - Φ * Φ.transpose) * D) = (0 : Matrix K K ℝ)
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, orth, Matrix.one_mul, sub_self, Matrix.zero_mul]
  · let W := Φ.transpose * D
    have decomposition : H = D - Φ * W := by
      change (1 - Φ * Φ.transpose) * D = _
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    have skew : W + W.transpose = 0 := by
      simpa only [W, Matrix.transpose_mul, Matrix.transpose_transpose, add_comm] using tangent
    calc
      projectorVelocity Φ H = projectorVelocity Φ D - Φ * (W + W.transpose) * Φ.transpose := by
        rw [decomposition]
        simp only [projectorVelocity, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub,
          Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel
      _ = _ := by rw [skew, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

end
end FrontierRL.Frames

set_option autoImplicit false

namespace FrontierRL.FullFrames

open Set

noncomputable section

def OrthonormalFrame {I K : Type} [Fintype I] [DecidableEq K]
    (Φ : Matrix I K ℝ) : Prop := Φ.transpose * Φ = 1

structure FrameForwardFlow {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] (T : A → Matrix I I ℝ) where
  path : Matrix I K ℝ → ℝ → Matrix I K ℝ
  starts : ∀ Φ, OrthonormalFrame Φ → path Φ 0 = Φ
  continuous : ∀ Φ, OrthonormalFrame Φ → ContinuousOn (path Φ) (Ici 0)
  preserves : ∀ Φ, OrthonormalFrame Φ → ∀ t, 0 ≤ t → OrthonormalFrame (path Φ t)
  derivative : ∀ Φ, OrthonormalFrame Φ → ∀ t, 0 < t →
    Frames.EntryDerivative (path Φ) (Frames.frameField T (path Φ t)) t

def FrameLyapunovStableFor {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] {T : A → Matrix I I ℝ}
    (flow : FrameForwardFlow (K := K) T) (center : Matrix I K ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ Φ, OrthonormalFrame Φ →
    Descent.frobeniusDistance (Frames.projection Φ) (Frames.projection center) < δ →
    ∀ t, 0 ≤ t →
      Descent.frobeniusDistance (Frames.projection (flow.path Φ t)) (Frames.projection center) < ε

def FrameBelowBest {I K A : Type} [Fintype I] [DecidableEq K]
    [Fintype K] [Fintype A] (T : A → Matrix I I ℝ) (center : Matrix I K ℝ) : Prop :=
  ∃ Φ : Matrix I K ℝ, OrthonormalFrame Φ ∧ Frames.frameScore T center < Frames.frameScore T Φ

def ProjectionPathsAgree {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] {T : A → Matrix I I ℝ}
    (frame : FrameForwardFlow (K := K) T)
    (projector : Descent.ForwardFlow (Fintype.card K : ℝ) (Descent.projectorVelocity T)) : Prop :=
  ∀ Φ, OrthonormalFrame Φ → ∀ t, 0 ≤ t →
    Frames.projection (frame.path Φ t) = projector.path (Frames.projection Φ) t

def ProjectorPathsUnique {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (μ : ℝ) : Prop :=
  ∀ P, Descent.projectionAtTrace μ P →
    ∀ X Y : ℝ → Matrix I I ℝ, X 0 = P → Y 0 = P →
      ContinuousOn X (Ici 0) → ContinuousOn Y (Ici 0) →
      (∀ t, 0 ≤ t → Descent.projectionAtTrace μ (X t)) →
      (∀ t, 0 ≤ t → Descent.projectionAtTrace μ (Y t)) →
      (∀ t, 0 < t → Descent.EntryDerivative X (Descent.projectorVelocity T (X t)) t) →
      (∀ t, 0 < t → Descent.EntryDerivative Y (Descent.projectorVelocity T (Y t)) t) →
      ∀ t, 0 ≤ t → X t = Y t

def frameSurjectivity : Prop :=
  ∀ {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (P : Matrix I I ℝ), Descent.projectionAtTrace (Fintype.card K : ℝ) P →
    ∃ Φ : Matrix I K ℝ, OrthonormalFrame Φ ∧ Frames.projection Φ = P

end
end FrontierRL.FullFrames

namespace FrontierRL.FullFrames

open Finset Set
open scoped Matrix
noncomputable section

private theorem projectionSymmetric {I K : Type} [Fintype K] (Φ : Matrix I K ℝ) :
    (Frames.projection Φ).transpose = Frames.projection Φ := by
  simp only [Frames.projection, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem checkedFrameProjectsAtRank {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (Φ : Matrix I K ℝ) (orth : OrthonormalFrame Φ) :
    Descent.projectionAtTrace (Fintype.card K : ℝ) (Frames.projection Φ) := by
  refine ⟨projectionSymmetric Φ, ?_, ?_⟩
  · unfold Frames.projection
    rw [Matrix.mul_assoc Φ Φ.transpose, ← Matrix.mul_assoc Φ.transpose, orth, Matrix.one_mul]
  · rw [Frames.projection, Matrix.trace_mul_comm, orth, Matrix.trace_one]

set_option maxHeartbeats 500000 in
private theorem orthonormalProjectionLift {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (sym : P.transpose = P) (idem : P * P = P) :
    ∃ (n : ℕ) (Φ : Matrix I (Fin n) ℝ), OrthonormalFrame Φ ∧ Frames.projection Φ = P := by
  let E := EuclideanSpace ℝ I
  let F := P.toEuclideanLin
  let U : Submodule ℝ E := LinearMap.range F
  have fIdem : IsIdempotentElem F := by
    change F * F = F
    apply LinearMap.ext
    intro x
    change P.toEuclideanLin (P.toEuclideanLin x) = P.toEuclideanLin x
    rw [Coordinates.euclideanProduct, idem]
  have fSym : F.IsSymmetric := Coordinates.symmetricEuclidean P sym
  obtain ⟨hasProjection, projector⟩ :=
    LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp
      (show F.IsSymmetricProjection from ⟨fIdem, fSym⟩)
  letI : U.HasOrthogonalProjection := hasProjection
  let n := Module.finrank ℝ U
  let B : OrthonormalBasis (Fin n) ℝ U := stdOrthonormalBasis ℝ U
  let Φ : Matrix I (Fin n) ℝ := fun i j => (B j : E) i
  refine ⟨n, Φ, ?_, ?_⟩
  · change Φ.transpose * Φ = 1
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ i, (B k : E) i * (B l : E) i) = _
    calc
      _ = inner ℝ (B k : E) (B l : E) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := B.inner_eq_ite k l
  · ext i j
    let e := EuclideanSpace.basisFun I ℝ j
    let eval : E →ₗ[ℝ] ℝ :=
      (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (I → ℝ)).toLinearMap
    let evalSub := eval.comp U.subtype
    have h := congrArg evalSub (B.orthogonalProjection_eq_sum e)
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    have coordinate (k : Fin n) : inner ℝ (B k : E) e = Φ j k :=
      EuclideanSpace.inner_basisFun_real I (B k : E) j
    simp_rw [coordinate] at h
    have pEntry : (F e) i = P i j := by
      change (P.toEuclideanLin (EuclideanSpace.basisFun I ℝ j)) i = P i j
      rw [EuclideanSpace.basisFun_apply, Matrix.toEuclideanLin_apply, EuclideanSpace.ofLp_single,
        Matrix.mulVec_single_one]
      rfl
    have expansion : (F e) i = ∑ k, Φ j k * Φ i k := by
      rw [projector]
      exact h
    rw [Frames.projection, Matrix.mul_apply]
    change (∑ k, Φ i k * Φ j k) = P i j
    rw [← pEntry, expansion]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem checkedFrameSurjectivity : frameSurjectivity := by
  intro I K _ _ _ _ P valid
  obtain ⟨n, Ψ, orth, projection⟩ := orthonormalProjectionLift P valid.1 valid.2.1
  have traceEq : (n : ℝ) = Fintype.card K := by
    have trace := (checkedFrameProjectsAtRank Ψ orth).2.2
    rw [projection, valid.2.2, Fintype.card_fin] at trace
    exact trace.symm
  have cardEq : Fintype.card K = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact_mod_cast traceEq.symm
  let index := Fintype.equivOfCardEq cardEq
  let Φ : Matrix I K ℝ := fun i k => Ψ i (index k)
  refine ⟨Φ, ?_, ?_⟩
  · change Φ.transpose * Φ = 1
    ext k l
    have gram := congrFun (congrFun orth (index k)) (index l)
    change ∑ i, Ψ i (index k) * Ψ i (index l) = (1 : Matrix (Fin n) (Fin n) ℝ) (index k) (index l) at gram
    change ∑ i, Ψ i (index k) * Ψ i (index l) = (1 : Matrix K K ℝ) k l
    simpa only [Matrix.one_apply, index.apply_eq_iff_eq] using gram
  · ext i j
    change ∑ k, Ψ i (index k) * Ψ j (index k) = P i j
    rw [Equiv.sum_comp index (fun k => Ψ i k * Ψ j k)]
    exact congrFun (congrFun projection i) j

theorem checkedFrameVelocityProjection {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [Fintype A] (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (sym : ∀ a, (T a).transpose = T a) :
    Frames.projectorVelocity Φ (Frames.frameField T Φ) =
      Descent.projectorVelocity T (Frames.projection Φ) := by
  let P := Frames.projection Φ
  let D := Descent.actionD T P
  have ambient : Frames.ambientField T Φ = D * Φ := by
    unfold Frames.ambientField D Descent.actionD
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    simp only [P, Frames.projection, Frames.compression, Matrix.mul_assoc]
  have field : Frames.frameField T Φ = (1 - P) * D * Φ := by
    rw [Frames.frameField, ambient, Matrix.mul_assoc]
  have pSym : P.transpose = P := projectionSymmetric Φ
  have dSym : D.transpose = D := by
    unfold D Descent.actionD
    simp only [Matrix.transpose_sum, Matrix.transpose_mul, sym, pSym, Matrix.mul_assoc]
  rw [Frames.projectorVelocity, field]
  simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, pSym, dSym]
  change ((1 - P) * D * Φ) * Φ.transpose + Φ * (Φ.transpose * (D * (1 - P))) =
    (1 - P) * D * P + P * D * (1 - P)
  simp only [P, Frames.projection, Matrix.mul_assoc]

theorem checkedProjectedFramePath {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] (T : A → Matrix I I ℝ)
    (sym : ∀ a, (T a).transpose = T a) (flow : FrameForwardFlow (K := K) T)
    (Φ : Matrix I K ℝ) (orth : OrthonormalFrame Φ) :
    let γ := fun t => Frames.projection (flow.path Φ t)
    γ 0 = Frames.projection Φ ∧
    ContinuousOn γ (Ici 0) ∧
    (∀ t, 0 ≤ t → Descent.projectionAtTrace (Fintype.card K : ℝ) (γ t)) ∧
    (∀ t, 0 < t → Descent.EntryDerivative γ (Descent.projectorVelocity T (γ t)) t) := by
  intro γ
  refine ⟨congrArg Frames.projection (flow.starts Φ orth), ?_, ?_, ?_⟩
  · have continuousProjection : Continuous (Frames.projection : Matrix I K ℝ → Matrix I I ℝ) :=
      continuous_id.matrix_mul continuous_id.matrix_transpose
    exact continuousProjection.comp_continuousOn (flow.continuous Φ orth)
  · intro t ht
    exact checkedFrameProjectsAtRank (flow.path Φ t) (flow.preserves Φ orth t ht)
  · intro t ht
    have derivative := Frames.checkedProjectorVelocity (flow.path Φ) _ t (flow.derivative Φ orth t ht)
    rw [checkedFrameVelocityProjection T (flow.path Φ t) sym] at derivative
    exact derivative

theorem checkedProjectionPathsAgreeOfUnique {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] (T : A → Matrix I I ℝ)
    (sym : ∀ a, (T a).transpose = T a) (frame : FrameForwardFlow (K := K) T)
    (projector : Descent.ForwardFlow (Fintype.card K : ℝ) (Descent.projectorVelocity T))
    (unique : ProjectorPathsUnique T (Fintype.card K : ℝ)) : ProjectionPathsAgree frame projector := by
  intro Φ orth
  let P := Frames.projection Φ
  have valid := checkedFrameProjectsAtRank Φ orth
  obtain ⟨start, cont, preserves, deriv⟩ := checkedProjectedFramePath T sym frame Φ orth
  exact unique P valid (fun t => Frames.projection (frame.path Φ t)) (projector.path P)
    start (projector.starts P valid) cont (projector.continuous P valid)
    preserves (projector.preserves P valid) deriv (projector.derivative P valid)

theorem checkedFrameStabilityIff {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] (T : A → Matrix I I ℝ)
    (frame : FrameForwardFlow (K := K) T)
    (projector : Descent.ForwardFlow (Fintype.card K : ℝ) (Descent.projectorVelocity T))
    (agree : ProjectionPathsAgree frame projector) (center : Matrix I K ℝ) :
    FrameLyapunovStableFor frame center ↔
      Descent.LyapunovStableFor Descent.frobeniusDistance projector (Frames.projection center) := by
  constructor
  · intro stable ε pos
    obtain ⟨δ, δPos, stays⟩ := stable ε pos
    refine ⟨δ, δPos, ?_⟩
    intro P valid near t ht
    obtain ⟨Φ, orth, lift⟩ := checkedFrameSurjectivity P valid
    have nearΦ : Descent.frobeniusDistance (Frames.projection Φ) (Frames.projection center) < δ :=
      lift.symm ▸ near
    simpa only [agree Φ orth t ht, lift] using stays Φ orth nearΦ t ht
  · intro stable ε pos
    obtain ⟨δ, δPos, stays⟩ := stable ε pos
    refine ⟨δ, δPos, ?_⟩
    intro Φ orth near t ht
    rw [agree Φ orth t ht]
    exact stays _ (checkedFrameProjectsAtRank Φ orth) near t ht

private def chooseFrameAtTrace {I K : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (P : Matrix I I ℝ) : Matrix I K ℝ := by
  classical
  exact if valid : Descent.projectionAtTrace (Fintype.card K : ℝ) P then
    Classical.choose (checkedFrameSurjectivity (K := K) P valid)
  else 0

private theorem chooseFrameAtTraceSpec {I K : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (P : Matrix I I ℝ)
    (valid : Descent.projectionAtTrace (Fintype.card K : ℝ) P) :
    OrthonormalFrame (chooseFrameAtTrace (K := K) P) ∧
      Frames.projection (chooseFrameAtTrace (K := K) P) = P := by
  classical
  simp only [chooseFrameAtTrace, dif_pos valid]
  exact Classical.choose_spec (checkedFrameSurjectivity (K := K) P valid)

def checkedInducedProjectorFlow {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] (T : A → Matrix I I ℝ)
    (sym : ∀ a, (T a).transpose = T a) (frame : FrameForwardFlow (K := K) T) :
    Descent.ForwardFlow (Fintype.card K : ℝ) (Descent.projectorVelocity T) where
  path P t := Frames.projection (frame.path (chooseFrameAtTrace (K := K) P) t)
  starts P valid := by
    obtain ⟨orth, lift⟩ := chooseFrameAtTraceSpec (K := K) P valid
    exact (checkedProjectedFramePath T sym frame _ orth).1.trans lift
  continuous P valid := (checkedProjectedFramePath T sym frame _
    (chooseFrameAtTraceSpec (K := K) P valid).1).2.1
  preserves P valid := (checkedProjectedFramePath T sym frame _
    (chooseFrameAtTraceSpec (K := K) P valid).1).2.2.1
  derivative P valid := (checkedProjectedFramePath T sym frame _
    (chooseFrameAtTraceSpec (K := K) P valid).1).2.2.2

theorem checkedFrameStabilityIffInduced {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] (T : A → Matrix I I ℝ)
    (sym : ∀ a, (T a).transpose = T a) (frame : FrameForwardFlow (K := K) T)
    (unique : ProjectorPathsUnique T (Fintype.card K : ℝ)) (center : Matrix I K ℝ) :
    FrameLyapunovStableFor frame center ↔
      Descent.LyapunovStableFor Descent.frobeniusDistance
        (checkedInducedProjectorFlow T sym frame) (Frames.projection center) :=
  checkedFrameStabilityIff T frame (checkedInducedProjectorFlow T sym frame)
    (checkedProjectionPathsAgreeOfUnique T sym frame _ unique) center

theorem checkedFrameBelowBestIff {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] (T : A → Matrix I I ℝ) (center : Matrix I K ℝ)
    (orth : OrthonormalFrame center) :
    FrameBelowBest T center ↔ ¬ Composition.fixedTraceGlobalMaximum T (Frames.projection center) := by
  have centerTrace := (checkedFrameProjectsAtRank center orth).2.2
  constructor
  · rintro ⟨Φ, frameOrth, improves⟩ maximum
    obtain ⟨sym, idem, trace⟩ := checkedFrameProjectsAtRank Φ frameOrth
    have h := maximum (Frames.projection Φ) sym idem (trace.trans centerTrace.symm)
    rw [Frames.checkedScoreProjection T center, Frames.checkedScoreProjection T Φ] at improves
    exact (not_lt_of_ge h) improves
  · intro notMaximum
    by_contra noImproves
    apply notMaximum
    intro Q sym idem trace
    apply le_of_not_gt
    intro better
    obtain ⟨Φ, frameOrth, lift⟩ := checkedFrameSurjectivity Q ⟨sym, idem, trace.trans centerTrace⟩
    apply noImproves
    refine ⟨Φ, frameOrth, ?_⟩
    rw [Frames.checkedScoreProjection T Φ, Frames.checkedScoreProjection T center, lift]
    exact better

end
end FrontierRL.FullFrames

set_option autoImplicit false

namespace FrontierRL.Uniqueness

def projectorUniqueness : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (μ : ℝ), FullFrames.ProjectorPathsUnique T μ

end FrontierRL.Uniqueness

namespace FrontierRL.Uniqueness

open Finset Set Filter Topology Descent
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

private theorem scalar_zero (f df : ℝ → ℝ) (K : ℝ) (h0 : f 0 = 0)
    (hc : ContinuousOn f (Ici 0)) (hf : ∀ t, 0 < t → HasDerivAt f (df t) t)
    (hs : ∀ t, 0 < t → df t ≤ K * f t) (hn : ∀ t, 0 ≤ t → 0 ≤ f t) :
    ∀ t, 0 ≤ t → f t = 0 := by
  intro t ht
  let s := fun u => (df u + f u * -K) * Real.exp (-K * u)
  have ha : AntitoneOn (fun u => f u * Real.exp (-K * u)) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := s) (convex_Ici 0)
      (hc.mul (by fun_prop))
    · intro x hx
      have hp : 0 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
      have he := ((hasDerivAt_id' x).const_mul (-K)).exp
      have g := (hf x hp).mul he
      have hs' : s x = df x * Real.exp (-K * x) + f x * (Real.exp (-K * x) * (-K * 1)) := by
        unfold s
        ring
      rw [hs']
      exact g.hasDerivWithinAt
    · intro x hx
      have hp : 0 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs x hp]) (Real.exp_pos _).le
  have h := ha (left_mem_Ici) (mem_Ici.mpr ht) ht
  dsimp only at h
  rw [h0, zero_mul] at h
  exact le_antisymm (nonpos_of_mul_nonpos_left h (Real.exp_pos _)) (hn t ht)

omit [Fintype I] [DecidableEq I] in
private theorem flip {Q : Matrix I I ℝ} (h : Q.transpose = Q) (i j : I) :
    Q j i = Q i j := by
  change Q.transpose i j = Q i j
  rw [h]

omit [DecidableEq I] in
private theorem row {X : Matrix I I ℝ} (hx : X.transpose = X) (hp : X * X = X) (i j : I) :
    X i j ^ 2 ≤ X i i := by
  have h : (∑ k, X i k ^ 2) = X i i := by
    convert congrArg (fun M : Matrix I I ℝ => M i i) hp using 1
    simp only [Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [flip hx i k, sq]
  exact (single_le_sum (f := fun k => X i k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans h.le

omit [DecidableEq I] in
private theorem diag {X : Matrix I I ℝ} (hx : X.transpose = X) (hp : X * X = X) (i : I) :
    0 ≤ X i i ∧ X i i ≤ 1 := by
  have h := row hx hp i i
  exact ⟨(sq_nonneg _).trans h, by nlinarith only [sq_nonneg (X i i - 1), h]⟩

omit [DecidableEq I] in
private theorem unitBound {X : Matrix I I ℝ} (hx : X.transpose = X) (hp : X * X = X) (i j : I) :
    |X i j| ≤ 1 := by
  have h := (row hx hp i j).trans (diag hx hp i).2
  exact abs_le.mpr ⟨by nlinarith only [h, sq_nonneg (X i j + 1)],
    by nlinarith only [h, sq_nonneg (X i j - 1)]⟩

private theorem sum_bound {J : Type} [Fintype J] (f : J → ℝ) (M : ℝ) (h : ∀ j, |f j| ≤ M) :
    |∑ j, f j| ≤ (Fintype.card J : ℝ) * M := by
  refine (abs_sum_le_sum_abs f univ).trans ?_
  simpa only [card_univ, nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun j => |f j|) M (fun i _ => h i)


private def E2 (P Q : Matrix I I ℝ) : ℝ := ∑ i, ∑ j, (P i j - Q i j) ^ 2

omit [DecidableEq I] in
private theorem e2nonneg (P Q : Matrix I I ℝ) : 0 ≤ E2 P Q := by
  unfold E2
  positivity

omit [DecidableEq I] in
private theorem sqBound (P Q : Matrix I I ℝ) (i j : I) :
    |P i j - Q i j| ≤ Real.sqrt (E2 P Q) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact le_trans (single_le_sum (f := fun j => (P i j - Q i j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j))
    (single_le_sum (f := fun i => ∑ j, (P i j - Q i j)^2)
      (fun _ _ => by positivity) (mem_univ i))

private def Good (f : Matrix I I ℝ → ℝ) : Prop :=
  ∃ c ≥ 0, ∀ P : Matrix I I ℝ, P.transpose = P → P * P = P →
    |f P| ≤ c ∧ ∀ Q : Matrix I I ℝ, Q.transpose = Q → Q * Q = Q →
      |f P - f Q| ≤ c * Real.sqrt (E2 P Q)

omit [DecidableEq I] in
private theorem constants (a : ℝ) : Good (I := I) (fun _ => a) := by
  refine ⟨|a|, abs_nonneg _, fun _ _ _ => ⟨le_rfl, fun _ _ _ => ?_⟩⟩
  rw [sub_self, abs_zero]
  positivity

omit [DecidableEq I] in
private theorem component (i j : I) : Good (I := I) (fun Q => Q i j) := by
  refine ⟨1, zero_le_one, fun P hs hp => ⟨unitBound hs hp i j, fun Q _ _ => ?_⟩⟩
  rw [one_mul]
  exact sqBound P Q i j

omit [DecidableEq I] in
private theorem Good.add {f g : Matrix I I ℝ → ℝ} (hf : Good f) (hg : Good g) :
    Good (fun P => f P + g P) := by
  obtain ⟨c, hc, a⟩ := hf
  obtain ⟨d, hd, b⟩ := hg
  refine ⟨c+d, add_nonneg hc hd, fun P hs hp => ?_⟩
  obtain ⟨f1, f2⟩ := a P hs hp
  obtain ⟨g1, g2⟩ := b P hs hp
  refine ⟨(abs_add_le _ _).trans (add_le_add f1 g1), fun Q ht hq => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (f2 Q ht hq) (g2 Q ht hq))

omit [DecidableEq I] in
private theorem Good.mul {f g : Matrix I I ℝ → ℝ} (hf : Good f) (hg : Good g) :
    Good (fun P => f P * g P) := by
  obtain ⟨c, hc, a⟩ := hf
  obtain ⟨d, hd, b⟩ := hg
  refine ⟨2*c*d, by positivity, fun P hs hp => ?_⟩
  obtain ⟨f1, f2⟩ := a P hs hp
  obtain ⟨g1, g2⟩ := b P hs hp
  constructor
  · rw [abs_mul]
    exact (mul_le_mul f1 g1 (abs_nonneg _) hc).trans
      (by nlinarith only [mul_nonneg hc hd])
  intro Q ht hq
  rw [show f P * g P - f Q * g Q = (f P - f Q) * g P + f Q * (g P - g Q) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (f2 Q ht hq) g1 (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul (a Q ht hq).1 (g2 Q ht hq) (abs_nonneg _) hc
  exact (add_le_add h1 h2).trans (le_of_eq (by ring))

omit [DecidableEq I] in
private theorem sum_good {J : Type} (s : Finset J) (f : J → Matrix I I ℝ → ℝ)
    (h : ∀ j, Good (f j)) : Good (fun P => ∑ j ∈ s, f j P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constants (I := I) 0)
  | @insert a s hn ih =>
    simp_rw [Finset.sum_insert hn]
    exact (h a).add ih

private def Field (f : Matrix I I ℝ → Matrix I I ℝ) : Prop :=
  ∀ i j, Good (fun X => f X i j)

omit [DecidableEq I] in
private theorem Field.mul {f g : Matrix I I ℝ → Matrix I I ℝ} (hf : Field f) (hg : Field g) :
    Field (fun P => f P * g P) := by
  intro i j
  simp_rw [Matrix.mul_apply]
  exact sum_good univ _ (fun k => (hf i k).mul (hg k j))

private theorem velocity (T : A → Matrix I I ℝ) : Field (projectorVelocity T) := by
  have act (a : A) : Field (fun _ => T a) := fun i j => constants _
  have idf : Field (fun Q : Matrix I I ℝ => Q) := component
  have om : Field (fun Q : Matrix I I ℝ => 1 - Q) := by
    intro i j
    simp_rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (constants _).add ?_
    simpa only [neg_one_mul] using (constants (-1)).mul (component i j)
  have middle : Field (actionD T) := by
    intro i j
    simp_rw [actionD, Matrix.sum_apply]
    exact sum_good univ _ fun a => (((act a).mul idf).mul (act a)) i j
  intro i j
  simp_rw [projectorVelocity, Matrix.add_apply]
  exact (((om.mul middle).mul idf) i j).add (((idf.mul middle).mul om) i j)


theorem checkedProjectorPathsUnique : projectorUniqueness := by
  intro I A _ _ _ T μ P _ X Y hx hy cx cy px py dx dy
  let V := projectorVelocity T
  let U := fun t => E2 (X t) (Y t)
  let dU := fun t => ∑ i, ∑ j, 2 * (X t i j - Y t i j) * (V (X t) i j - V (Y t) i j)
  have cU : ContinuousOn U (Set.Ici 0) := by
    have c : Continuous (fun Z : Matrix I I ℝ => (Z.transpose * Z).trace) :=
      (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_trace
    have d : U = fun t => ((X t - Y t).transpose * (X t - Y t)).trace := by
      funext t
      change (∑ i, ∑ j, (X t i j - Y t i j) ^ 2) =
        ∑ j, ∑ i, (X t i j - Y t i j) * (X t i j - Y t i j)
      simp only [← pow_two]
      exact Finset.sum_comm
    rw [d]
    exact c.comp_continuousOn (cx.sub cy)
  have derivative (t : ℝ) (ht : 0 < t) : HasDerivAt U (dU t) t := by
    unfold U dU E2
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    simpa only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 by rfl, pow_one, Pi.sub_apply, V] using
      (((dx t ht i j).sub (dy t ht i j)).pow 2)
  choose c cc bounds using (show ∀ i j, Good (fun B => V B i j) from velocity T)
  let C := ∑ i, ∑ j, 2 * c i j
  have rate (t : ℝ) (ht : 0 < t) : dU t ≤ C * U t := by
    have sx := px t ht.le
    have sy := py t ht.le
    unfold C dU
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    have h1 : |2 * (X t i j - Y t i j)| ≤ 2 * Real.sqrt (U t) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (sqBound _ _ _ _) (by positivity)
    have h2 := (bounds i j (X t) sx.1 sx.2.1).2 (Y t) sy.1 sy.2.1
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    change 2 * Real.sqrt (U t) * (c i j * Real.sqrt (U t)) = 2 * c i j * U t
    have e : Real.sqrt (U t) ^ 2 = U t := Real.sq_sqrt (e2nonneg _ _)
    rw [show 2 * Real.sqrt (U t) * (c i j * Real.sqrt (U t)) =
        2 * c i j * (Real.sqrt (U t) ^ 2) by ring, e]
  have zero : U 0 = 0 := by simp [U, E2, hx, hy]
  intro t ht
  have z := scalar_zero U dU C zero cU derivative rate (fun _ _ => e2nonneg _ _) t ht
  ext i j
  have le : |X t i j - Y t i j| ≤ Real.sqrt (U t) := sqBound _ _ _ _
  rw [z, Real.sqrt_zero] at le
  exact sub_eq_zero.mp (abs_nonpos_iff.mp le)

end
end FrontierRL.Uniqueness

set_option autoImplicit false

namespace FrontierRL.SmoothFrames

abbrev FrameSpace (I K : Type) := I → K → ℝ

abbrev toPi {I K : Type} (Φ : Matrix I K ℝ) : FrameSpace I K := fun i k => Φ i k

def orthonormalFrames {I K : Type} [Fintype I] [DecidableEq K] : Set (FrameSpace I K) :=
  {x | (Matrix.of x).transpose * Matrix.of x = 1}

noncomputable def frameFieldPi {I K A : Type} [Fintype I] [DecidableEq I] [Fintype K]
    [Fintype A] (T : A → Matrix I I ℝ) (x : FrameSpace I K) : FrameSpace I K :=
  toPi (Frames.frameField T (Matrix.of x))

end FrontierRL.SmoothFrames

namespace FrontierRL.SmoothFrames

open Finset Set
noncomputable section

theorem checkedFrameDerivativeIff {I K : Type} [Fintype I] [Fintype K]
    (Φ : ℝ → Matrix I K ℝ) (V : Matrix I K ℝ) (t : ℝ) :
    Frames.EntryDerivative Φ V t ↔ HasDerivAt (fun s => toPi (Φ s)) (toPi V) t := by
  rw [hasDerivAt_pi]
  simp only [hasDerivAt_pi]
  rfl

theorem checkedFrameContinuityIff {I K X : Type} [TopologicalSpace X]
    (Φ : X → Matrix I K ℝ) (s : Set X) :
    ContinuousOn Φ s ↔ ContinuousOn (fun x => toPi (Φ x)) s :=
  Iff.rfl

theorem checkedOrthonormalFramesCompact {I K : Type} [Fintype I] [DecidableEq K] :
    IsCompact (orthonormalFrames (I := I) (K := K)) := by
  let rowBox : Set (K → ℝ) := {x | ∀ k, x k ∈ Icc (-1 : ℝ) 1}
  let box : Set (FrameSpace I K) := {x | ∀ i, x i ∈ rowBox}
  have rowCompact : IsCompact rowBox := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have boxCompact : IsCompact box := isCompact_pi_infinite (fun _ => rowCompact)
  have closed : IsClosed (orthonormalFrames (I := I) (K := K)) := by
    have matrixOfContinuous : Continuous (Matrix.of : FrameSpace I K → Matrix I K ℝ) :=
      continuous_id
    exact isClosed_eq (matrixOfContinuous.matrix_transpose.matrix_mul matrixOfContinuous)
      (continuous_const : Continuous (fun _ : FrameSpace I K => (1 : Matrix K K ℝ)))
  apply boxCompact.of_isClosed_subset closed
  intro x hx i k
  have gram : (Matrix.of x).transpose * Matrix.of x = (1 : Matrix K K ℝ) := hx
  have entry := congrFun (congrFun gram k) k
  have sumSq : (∑ l, x l k ^ 2) = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Matrix.of_apply, pow_two] using entry
  have single : x i k ^ 2 ≤ ∑ l, x l k ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (x l k)) (Finset.mem_univ i)
  rw [sumSq] at single
  change -1 ≤ x i k ∧ x i k ≤ 1
  exact ⟨by nlinarith only [single, sq_nonneg (x i k + 1)],
    by nlinarith only [single, sq_nonneg (x i k - 1)]⟩

private def SmoothEntries {X I K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → Matrix I K ℝ) : Prop :=
  ∀ i k, ContDiff ℝ 1 (fun x => f x i k)

private theorem smoothConst {X I K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : Matrix I K ℝ) : SmoothEntries (fun _ : X => M) :=
  fun _ _ => contDiff_const

private theorem smoothTranspose {X I K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → Matrix I K ℝ} (hF : SmoothEntries F) :
    SmoothEntries (fun x => (F x).transpose) :=
  fun k i => hF i k

private theorem smoothMul {X I J K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype J]
    {F : X → Matrix I J ℝ} {G : X → Matrix J K ℝ} (hF : SmoothEntries F) (hG : SmoothEntries G) :
    SmoothEntries (fun x => F x * G x) := by
  intro i k
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun j _ => (hF i j).mul (hG j k)

private theorem smoothSub {X I K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F G : X → Matrix I K ℝ} (hF : SmoothEntries F) (hG : SmoothEntries G) :
    SmoothEntries (fun x => F x - G x) :=
  fun i k => (hF i k).sub (hG i k)

private theorem smoothSum {X I K A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype A] {f : A → X → Matrix I K ℝ} (smooth : ∀ a, SmoothEntries (f a)) :
    SmoothEntries (fun x => ∑ a, f a x) := by
  intro i k
  simp only [Matrix.sum_apply]
  exact ContDiff.sum fun a _ => smooth a i k

theorem checkedFrameFieldC1 {I K A : Type} [Fintype I] [DecidableEq I] [Fintype K]
    [Fintype A] (T : A → Matrix I I ℝ) : ContDiff ℝ 1 (frameFieldPi (K := K) T) := by
  let X := FrameSpace I K
  let variableFrame : X → Matrix I K ℝ := Matrix.of
  have variableSmooth : SmoothEntries variableFrame :=
    fun i k => contDiff_apply_apply ℝ ℝ i k
  have projectorSmooth : SmoothEntries (fun x => Frames.projection (variableFrame x)) :=
    smoothMul variableSmooth (smoothTranspose variableSmooth)
  have compressionSmooth (a : A) :
      SmoothEntries (fun x => Frames.compression (T a) (variableFrame x)) :=
    smoothMul (smoothMul (smoothTranspose variableSmooth) (smoothConst (T a))) variableSmooth
  have ambientSmooth : SmoothEntries (fun x => Frames.ambientField T (variableFrame x)) :=
    smoothSum fun a => smoothMul (smoothMul (smoothConst (T a)) variableSmooth) (compressionSmooth a)
  have fieldSmooth : SmoothEntries (fun x => Frames.frameField T (variableFrame x)) :=
    smoothMul (smoothSub (smoothConst (1 : Matrix I I ℝ)) projectorSmooth) ambientSmooth
  exact contDiff_pi.2 fun i => contDiff_pi.2 fun k => fieldSmooth i k

end
end FrontierRL.SmoothFrames

set_option autoImplicit false

namespace FrontierRL.FrameClassification

open Set
noncomputable section

def averageFrameScore {I K A : Type} [Fintype I] [Fintype K] [Fintype A]
    (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ) : ℝ :=
  (∑ a, Frames.frobeniusPair (Frames.compression (T a) Φ) (Frames.compression (T a) Φ)) /
    (Fintype.card A : ℝ)

def frameScoreValues {I K A : Type} [Fintype I] [Fintype K] [DecidableEq K] [Fintype A]
    (T : A → Matrix I I ℝ) : Set ℝ :=
  {r | ∃ Φ : Matrix I K ℝ, FullFrames.OrthonormalFrame Φ ∧ averageFrameScore T Φ = r}

def bestFrameScore {I K A : Type} [Fintype I] [Fintype K] [DecidableEq K] [Fintype A]
    (T : A → Matrix I I ℝ) : ℝ :=
  sSup (frameScoreValues (K := K) T)

def stableSuboptimalEquilibrium {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] (T : A → Matrix I I ℝ)
    (flow : FullFrames.FrameForwardFlow (K := K) T) (Φ : Matrix I K ℝ) : Prop :=
  Frames.frameField T Φ = 0 ∧ FullFrames.FrameLyapunovStableFor flow Φ ∧
    averageFrameScore T Φ < bestFrameScore (K := K) T

def solutionClassification : Prop :=
  ∀ {I K A : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype A] [Nonempty A] (T : A → Matrix I I ℝ) (O : Matrix I I ℝ) (d : A → I → ℝ)
    (flow : FullFrames.FrameForwardFlow (K := K) T) (Φ : Matrix I K ℝ),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) →
    FullFrames.OrthonormalFrame Φ →
    let P := Frames.projection Φ
    stableSuboptimalEquilibrium T flow Φ ↔
      (∀ a, P * T a = T a * P) ∧
      Composition.strictRetainedOmitted (Coordinates.conjugate O P) d ∧
      ProjectorTheorem.retainedMassInversion (Coordinates.conjugate O P) d

end
end FrontierRL.FrameClassification

namespace FrontierRL.FrameClassification

open Set
noncomputable section

private theorem continuousAverageFrameScore {I K A : Type} [Fintype I] [Fintype K] [Fintype A]
    (T : A → Matrix I I ℝ) :
    Continuous (fun x : SmoothFrames.FrameSpace I K => averageFrameScore T (Matrix.of x)) := by
  let X := SmoothFrames.FrameSpace I K
  have input : Continuous (Matrix.of : X → Matrix I K ℝ) := continuous_id
  have compression (a : A) :
      Continuous (fun x : X => Frames.compression (T a) (Matrix.of x)) :=
    (input.matrix_transpose.matrix_mul continuous_const).matrix_mul input
  have summand (a : A) : Continuous (fun x : X =>
      Frames.frobeniusPair (Frames.compression (T a) (Matrix.of x))
        (Frames.compression (T a) (Matrix.of x))) :=
    ((compression a).matrix_transpose.matrix_mul (compression a)).matrix_trace
  unfold averageFrameScore
  exact (continuous_finset_sum _ fun a _ => summand a).div_const _

theorem checkedBestFrameScoreAttained {I K A : Type} [Fintype I] [Fintype K] [DecidableEq K]
    [Fintype A] (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (orth : FullFrames.OrthonormalFrame Φ) :
    IsGreatest (frameScoreValues (K := K) T) (bestFrameScore (K := K) T) := by
  have nonempty : (SmoothFrames.orthonormalFrames (I := I) (K := K)).Nonempty :=
    ⟨SmoothFrames.toPi Φ, orth⟩
  obtain ⟨x, hx, maximal⟩ := SmoothFrames.checkedOrthonormalFramesCompact.exists_isMaxOn nonempty
    (continuousAverageFrameScore (K := K) T).continuousOn
  have greatest : IsGreatest (frameScoreValues (K := K) T) (averageFrameScore T (Matrix.of x)) := by
    refine ⟨⟨Matrix.of x, hx, rfl⟩, ?_⟩
    rintro _ ⟨Ψ, psi, rfl⟩
    exact isMaxOn_iff.mp maximal (SmoothFrames.toPi Ψ) psi
  unfold bestFrameScore
  rw [greatest.csSup_eq]
  exact greatest

theorem checkedAverageScoreFormula {I K A : Type} [Fintype I] [Fintype K] [Fintype A]
    (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ) (sym : ∀ a, (T a).transpose = T a) :
    averageFrameScore T Φ = Frames.frameScore T Φ / (Fintype.card A : ℝ) := by
  unfold averageFrameScore Frames.frameScore
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have cSym : (Frames.compression (T a) Φ).transpose = Frames.compression (T a) Φ := by
    simp only [Frames.compression, Matrix.transpose_mul, Matrix.transpose_transpose,
      sym, Matrix.mul_assoc]
  rw [Frames.frobeniusPair, cSym]

theorem checkedAverageBelowBestIff {I K A : Type} [Fintype I] [Fintype K] [DecidableEq K]
    [Fintype A] [Nonempty A] (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (sym : ∀ a, (T a).transpose = T a) (orth : FullFrames.OrthonormalFrame Φ) :
    averageFrameScore T Φ < bestFrameScore (K := K) T ↔ FullFrames.FrameBelowBest T Φ := by
  have pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have best := checkedBestFrameScoreAttained T Φ orth
  constructor
  · intro below
    obtain ⟨Ψ, psi, attains⟩ := best.1
    rw [← attains, checkedAverageScoreFormula T Φ sym, checkedAverageScoreFormula T Ψ sym] at below
    exact ⟨Ψ, psi, (div_lt_div_iff_of_pos_right pos).mp below⟩
  · rintro ⟨Ψ, psi, higher⟩
    have higherAverage : averageFrameScore T Φ < averageFrameScore T Ψ := by
      rw [checkedAverageScoreFormula T Φ sym, checkedAverageScoreFormula T Ψ sym]
      exact (div_lt_div_iff_of_pos_right pos).mpr higher
    exact higherAverage.trans_le (best.2 ⟨Ψ, psi, rfl⟩)

theorem checkedFrameEquilibriumIffProjector {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (sym : ∀ a, (T a).transpose = T a) (orth : FullFrames.OrthonormalFrame Φ) :
    Frames.frameField T Φ = 0 ↔ Descent.projectorVelocity T (Frames.projection Φ) = 0 := by
  rw [← FullFrames.checkedFrameVelocityProjection T Φ sym]
  constructor
  · intro zero
    rw [zero, Frames.projectorVelocity, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.mul_zero, add_zero]
  · intro stationary
    have recover := Frames.checkedProjectorRecovery Φ (Frames.frameField T Φ) orth
      (Frames.checkedHorizontalField T Φ orth)
    rw [stationary, Matrix.zero_mul] at recover
    exact recover.symm

theorem checkedStableFrameIsEquilibrium {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] (T : A → Matrix I I ℝ)
    (flow : FullFrames.FrameForwardFlow (K := K) T) (Φ : Matrix I K ℝ)
    (sym : ∀ a, (T a).transpose = T a) (orth : FullFrames.OrthonormalFrame Φ)
    (stable : FullFrames.FrameLyapunovStableFor flow Φ) : Frames.frameField T Φ = 0 := by
  let projector := FullFrames.checkedInducedProjectorFlow T sym flow
  have stableProjector :=
    (FullFrames.checkedFrameStabilityIffInduced T sym flow
      (Uniqueness.checkedProjectorPathsUnique T _) Φ).mp stable
  have stationary :=
    Stationary.checkedStableImpliesStationary projector (Frames.projection Φ)
      (FullFrames.checkedFrameProjectsAtRank Φ orth) stableProjector
  exact (checkedFrameEquilibriumIffProjector T Φ sym orth).mpr stationary

private theorem projectorSolutionAtTrace {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (T : A → Matrix I I ℝ) (P O : Matrix I I ℝ) (d : A → I → ℝ) (μ : ℝ)
    (flow : Descent.ForwardFlow μ (Descent.projectorVelocity T))
    (left : O.transpose * O = 1) (right : O * O.transpose = 1)
    (known : ∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a))
    (valid : Descent.projectionAtTrace μ P) :
    (Descent.LyapunovStableFor Descent.frobeniusDistance flow P ∧
      ProjectorTheorem.strictlySuboptimal T P) ↔
      (∀ a, P * T a = T a * P) ∧
      Composition.strictRetainedOmitted (Coordinates.conjugate O P) d ∧
      ProjectorTheorem.retainedMassInversion (Coordinates.conjugate O P) d := by
  obtain ⟨pSym, pIdem, trace⟩ := valid
  subst μ
  exact ProjectorTheorem.checkedSolutionClassification T P O d flow left right known pSym pIdem

theorem checkedFrameSolutionClassification : solutionClassification := by
  intro I K A _ _ _ _ _ _ T O d flow Φ left right known orth P
  have sym := Stationary.symmetryFromBasis T O d right known
  let projector := FullFrames.checkedInducedProjectorFlow T sym flow
  have stability := FullFrames.checkedFrameStabilityIffInduced T sym flow
    (Uniqueness.checkedProjectorPathsUnique T _) Φ
  have suboptimal : averageFrameScore T Φ < bestFrameScore (K := K) T ↔
      ProjectorTheorem.strictlySuboptimal T P :=
    (checkedAverageBelowBestIff T Φ sym orth).trans
      ((FullFrames.checkedFrameBelowBestIff T Φ orth).trans
        (ProjectorTheorem.suboptimalIffNotGlobal T P).symm)
  have projectorClass := projectorSolutionAtTrace T P O d (Fintype.card K : ℝ)
    projector left right known (FullFrames.checkedFrameProjectsAtRank Φ orth)
  constructor
  · rintro ⟨_, stable, below⟩
    exact projectorClass.mp ⟨stability.mp stable, suboptimal.mp below⟩
  · intro criterion
    obtain ⟨projectorStable, projectorBelow⟩ := projectorClass.mpr criterion
    have stable := stability.mpr projectorStable
    exact ⟨checkedStableFrameIsEquilibrium T flow Φ sym orth stable, stable,
      suboptimal.mpr projectorBelow⟩

end
end FrontierRL.FrameClassification

set_option autoImplicit false

namespace FrontierRL.InvariantFlow

open Set

noncomputable section

def gramError {I K : Type} [Fintype I] [DecidableEq K] (Φ : Matrix I K ℝ) : Matrix K K ℝ :=
  Φ.transpose * Φ - 1

def gramCoefficient {I K A : Type} [Fintype I] [Fintype K] [Fintype A]
    (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ) : Matrix K K ℝ :=
  Φ.transpose * Frames.ambientField T Φ

def linearGramVelocity {K : Type} [Fintype K] (B G : Matrix K K ℝ) : Matrix K K ℝ :=
  -(B.transpose * G + G * B)

def frameOrthonormalityPersists : Prop :=
  ∀ {I K A : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype A]
    (T : A → Matrix I I ℝ) (Φ : ℝ → Matrix I K ℝ) (h : ℝ),
    ContinuousOn Φ (Icc 0 h) → (Φ 0).transpose * Φ 0 = 1 →
    (∀ t ∈ Ioo 0 h, Frames.EntryDerivative Φ (Frames.frameField T (Φ t)) t) →
    ∀ t ∈ Icc 0 h, (Φ t).transpose * Φ t = 1

end
end FrontierRL.InvariantFlow

namespace FrontierRL.InvariantFlow

open Finset Set
noncomputable section

theorem checkedGramErrorDerivative {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] (T : A → Matrix I I ℝ)
    (Φ : ℝ → Matrix I K ℝ) (t : ℝ)
    (ode : Frames.EntryDerivative Φ (Frames.frameField T (Φ t)) t) :
    Frames.EntryDerivative (fun u => gramError (Φ u))
      (linearGramVelocity (gramCoefficient T (Φ t)) (gramError (Φ t))) t := by
  let X := Φ t
  let F := Frames.frameField T X
  let G := gramError X
  let B := gramCoefficient T X
  have symG : G.transpose = G := by
    simp only [G, gramError, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_one]
  have left : X.transpose * F = -(G * B) := by
    unfold F Frames.frameField Frames.projection G gramError B gramCoefficient
    rw [← Matrix.mul_assoc X.transpose, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    abel
  have right : F.transpose * X = -(B.transpose * G) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose, symG]
      using congrArg Matrix.transpose left
  have diff := Frames.derivativeMatrixMul (fun u => (Φ u).transpose) Φ F.transpose F t
    (Frames.derivativeTranspose Φ F t ode) ode
  change Frames.EntryDerivative (fun u => (Φ u).transpose * Φ u) (F.transpose * X + X.transpose * F) t at diff
  rw [right, left, ← neg_add] at diff
  intro i j
  exact (diff i j).sub_const ((1 : Matrix K K ℝ) i j)

private theorem vanishOnInterval (f v : ℝ → ℝ) (C h : ℝ) (zero : f 0 = 0)
    (cont : ContinuousOn f (Icc 0 h))
    (diff : ∀ t ∈ Ioo 0 h, HasDerivAt f (v t) t)
    (upper : ∀ t ∈ Ioo 0 h, v t ≤ C * f t)
    (nonneg : ∀ t ∈ Icc 0 h, 0 ≤ f t) :
    ∀ t ∈ Icc 0 h, f t = 0 := by
  let weight (t : ℝ) := Real.exp (-C * t)
  let deriv (t : ℝ) := (v t - C * f t) * weight t
  have mono : AntitoneOn (fun t => f t * weight t) (Icc 0 h) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv) (convex_Icc 0 h)
      (cont.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))
    · intro t interior
      have inside : t ∈ Ioo 0 h := by simpa only [interior_Icc] using interior
      have exponential := ((hasDerivAt_id' t).const_mul (-C)).exp
      have hDiff := (diff t inside).mul exponential
      have expand : deriv t = v t * weight t + f t * (weight t * (-C * 1)) := by
        unfold deriv
        ring
      rw [expand]
      exact hDiff.hasDerivWithinAt
    · intro t interior
      have inside : t ∈ Ioo 0 h := by simpa only [interior_Icc] using interior
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (upper t inside)) (Real.exp_pos _).le
  intro t ht
  have decrease := mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  change f t * weight t ≤ f 0 * weight 0 at decrease
  rw [zero, zero_mul] at decrease
  exact le_antisymm (nonpos_of_mul_nonpos_left decrease (Real.exp_pos _)) (nonneg t ht)

private def energy {K : Type} [Fintype K] (G : Matrix K K ℝ) : ℝ :=
  ∑ i, ∑ j, G i j ^ 2

private def energyVelocity {K : Type} [Fintype K] (G V : Matrix K K ℝ) : ℝ :=
  ∑ i, ∑ j, 2 * G i j * V i j

private theorem entrySqLeEnergy {K : Type} [Fintype K] (G : Matrix K K ℝ) (i j : K) :
    G i j ^ 2 ≤ energy G :=
  (Finset.single_le_sum (fun k _ => sq_nonneg (G i k)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg (G k l)))
      (Finset.mem_univ i))

private theorem crossLeEnergy {K : Type} [Fintype K] (G : Matrix K K ℝ) (i j k l : K) :
    |G i j * G k l| ≤ energy G := by
  rw [abs_mul]
  have ijBound := entrySqLeEnergy G i j
  have klBound := entrySqLeEnergy G k l
  nlinarith only [ijBound, klBound, sq_nonneg (|G i j| - |G k l|), sq_abs (G i j), sq_abs (G k l)]

private theorem coefficientBoundOnInterval {K : Type} [Fintype K]
    (B : ℝ → Matrix K K ℝ) (h : ℝ) (cont : ContinuousOn B (Icc 0 h)) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 h, ∀ i j, |B t i j| ≤ M := by
  let f (t : ℝ) := ∑ i, ∑ j, |B t i j|
  have contf : ContinuousOn f (Icc 0 h) :=
    continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
      ((continuous_id.matrix_elem i j).comp_continuousOn cont).abs
  obtain ⟨bound, hbound⟩ := isCompact_Icc.bddAbove_image contf
  refine ⟨max bound 0, le_max_right _ _, ?_⟩
  intro t ht i j
  have entry : |B t i j| ≤ f t :=
    (Finset.single_le_sum (fun k _ => abs_nonneg (B t i k)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => abs_nonneg (B t k l)))
        (Finset.mem_univ i))
  exact entry.trans ((hbound (mem_image_of_mem f ht)).trans (le_max_left _ _))

private theorem energyDerivative {K : Type} [Fintype K] (G : ℝ → Matrix K K ℝ)
    (V : Matrix K K ℝ) (t : ℝ) (entry : Frames.EntryDerivative G V t) :
    HasDerivAt (fun u => energy (G u)) (energyVelocity (G t) V) t := by
  unfold energy energyVelocity
  refine HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => ?_))
  have h := (entry i j).fun_mul (entry i j)
  have factor : V i j * G t i j + G t i j * V i j = 2 * G t i j * V i j := by ring
  rw [factor] at h
  simpa only [pow_two] using h

private theorem energyVelocityBound {K : Type} [Fintype K] (B G : Matrix K K ℝ)
    (M : ℝ) (mNonneg : 0 ≤ M) (bounded : ∀ i j, |B i j| ≤ M) :
    energyVelocity G (linearGramVelocity B G) ≤
      (4 * (Fintype.card K : ℝ) ^ 3 * M) * energy G := by
  let E := energy G
  have negateBound (a b c d : K) (x y : K) :
      -(B x y * (G a b * G c d)) ≤ M * E := by
    calc
      _ ≤ |B x y * (G a b * G c d)| := neg_le_abs _
      _ = |B x y| * |G a b * G c d| := abs_mul _ _
      _ ≤ _ := mul_le_mul (bounded x y) (crossLeEnergy G a b c d) (abs_nonneg _) mNonneg
  have pointwise (i j k : K) :
      2 * G i j * -(B k i * G k j + G i k * B k j) ≤ 4 * M * E := by
    calc
      _ = 2 * (-(B k i * (G i j * G k j)) + -(B k j * (G i j * G i k))) := by ring
      _ ≤ 2 * (M * E + M * E) := mul_le_mul_of_nonneg_left
        (add_le_add (negateBound i j k j k i) (negateBound i j i k k j)) (by norm_num)
      _ = _ := by ring
  have expand : energyVelocity G (linearGramVelocity B G) =
      ∑ i, ∑ j, ∑ k, 2 * G i j * -(B k i * G k j + G i k * B k j) := by
    unfold energyVelocity linearGramVelocity
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.mul_sum]
  calc
    _ = _ := expand
    _ ≤ ∑ _ : K, ∑ _ : K, ∑ _ : K, 4 * M * E :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        pointwise i j k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem checkedZeroLinearGramODE {K : Type} [Fintype K] (B G : ℝ → Matrix K K ℝ)
    (h : ℝ) (hB : ContinuousOn B (Icc 0 h)) (hG : ContinuousOn G (Icc 0 h))
    (zero : G 0 = 0)
    (ode : ∀ t ∈ Ioo 0 h, Frames.EntryDerivative G (linearGramVelocity (B t) (G t)) t) :
    ∀ t ∈ Icc 0 h, G t = 0 := by
  obtain ⟨M, mNonneg, bounded⟩ := coefficientBoundOnInterval B h hB
  let f (t : ℝ) := energy (G t)
  let v (t : ℝ) := energyVelocity (G t) (linearGramVelocity (B t) (G t))
  let C : ℝ := 4 * (Fintype.card K : ℝ) ^ 3 * M
  have fZero : f 0 = 0 := by simp [f, zero, energy]
  have fCont : ContinuousOn f (Icc 0 h) :=
    continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
      ((continuous_id.matrix_elem i j).comp_continuousOn hG).pow 2
  have fDiff (t : ℝ) (ht : t ∈ Ioo 0 h) : HasDerivAt f (v t) t :=
    energyDerivative G _ t (ode t ht)
  have upper (t : ℝ) (ht : t ∈ Ioo 0 h) : v t ≤ C * f t :=
    energyVelocityBound (B t) (G t) M mNonneg (bounded t ⟨ht.1.le, ht.2.le⟩)
  have nonneg (t : ℝ) (_ : t ∈ Icc 0 h) : 0 ≤ f t :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro t ht
  have vanishes := vanishOnInterval f v C h fZero fCont fDiff upper nonneg t ht
  ext i j
  have bound := entrySqLeEnergy (G t) i j
  change (G t i j) ^ 2 ≤ f t at bound
  rw [vanishes] at bound
  exact sq_eq_zero_iff.mp (le_antisymm bound (sq_nonneg _))

private theorem continuousCoefficient {I K A : Type} [Fintype I] [Fintype K] [Fintype A]
    (T : A → Matrix I I ℝ) : Continuous (gramCoefficient (K := K) T) := by
  unfold gramCoefficient
  apply continuous_id.matrix_transpose.matrix_mul
  unfold Frames.ambientField
  apply continuous_finset_sum
  intro a _
  exact (continuous_const.matrix_mul continuous_id).matrix_mul
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)

theorem checkedFrameOrthonormalityPersists : frameOrthonormalityPersists := by
  intro I K A _ _ _ _ _ T Φ h cont orth ode t ht
  let G := fun u => gramError (Φ u)
  let B := fun u => gramCoefficient T (Φ u)
  have hGram : Continuous (gramError : Matrix I K ℝ → Matrix K K ℝ) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).sub continuous_const
  have contG : ContinuousOn G (Icc 0 h) := hGram.comp_continuousOn cont
  have contB : ContinuousOn B (Icc 0 h) := (continuousCoefficient T).comp_continuousOn cont
  have zero : G 0 = 0 := sub_eq_zero.mpr orth
  have gramODE (u : ℝ) (inside : u ∈ Ioo 0 h) :
      Frames.EntryDerivative G (linearGramVelocity (B u) (G u)) u :=
    checkedGramErrorDerivative T Φ u (ode u inside)
  exact sub_eq_zero.mp (checkedZeroLinearGramODE B G h contB contG zero gramODE t ht)

end
end FrontierRL.InvariantFlow

set_option autoImplicit false

namespace FrontierRL.Existence

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def solvesOn (F : E → E) (path : ℝ → E) (h : ℝ) : Prop :=
  ∀ t ∈ Icc 0 h, HasDerivWithinAt path (F (path t)) (Icc 0 h) t

def invariantForLocal (F : E → E) (S : Set E) : Prop :=
  ∀ x ∈ S, ∀ h > 0, ∀ path : ℝ → E, path 0 = x → solvesOn F path h → MapsTo path (Icc 0 h) S

structure ForwardSolution (F : E → E) (S : Set E) (x : E) (path : ℝ → E) : Prop where
  starts : path 0 = x
  continuous : ContinuousOn path (Ici 0)
  preserves : MapsTo path (Ici 0) S
  derivative : ∀ t > 0, HasDerivAt path (F (path t)) t

end FrontierRL.Existence

namespace FrontierRL.Existence

open Set Filter Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def patch (left right : ℝ → E) (b : ℝ) (t : ℝ) : E :=
  if t ≤ b then left t else right (t - b)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem patchAfter {left right : ℝ → E} {b t : ℝ} (join : right 0 = left b)
    (ht : b ≤ t) : patch left right b t = right (t - b) := by
  rcases ht.eq_or_lt with eq | lt
  · subst t
    simp [patch, join]
  · exact if_neg lt.not_ge

private theorem patchSolve (F : E → E) {left right : ℝ → E} {b h : ℝ}
    (hb : 0 ≤ b) (hh : 0 ≤ h) (join : right 0 = left b)
    (lSolves : solvesOn F left b) (rSolves : solvesOn F right h) :
    solvesOn F (patch left right b) (b + h) := by
  let path := patch left right b
  have hbEnd : b ≤ b + h := by linarith
  have onLeft (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivWithinAt path (F (path t)) (Icc 0 b) t := by
    have eq : EqOn path left (Icc 0 b) := fun s hs => if_pos hs.2
    rw [eq ht]
    exact (lSolves t ht).congr_of_mem eq ht
  have onRight (t : ℝ) (ht : t ∈ Icc b (b+h)) :
      HasDerivWithinAt path (F (path t)) (Icc b (b+h)) t := by
    have maps : MapsTo (fun s : ℝ => s - b) (Icc b (b+h)) (Icc 0 h) := by
      intro s hs
      exact ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    have shift : HasDerivWithinAt (fun s : ℝ => s - b) 1 (Icc b (b+h)) t :=
      ((hasDerivAt_id t).sub_const b).hasDerivWithinAt
    have derivative := (rSolves (t-b) (maps ht)).scomp t shift maps
    have eq : EqOn path (fun s => right (s-b)) (Icc b (b+h)) := fun s hs => patchAfter join hs.1
    rw [eq ht]
    exact (by simpa only [Function.comp_apply, one_smul] using derivative :
      HasDerivWithinAt (fun s => right (s-b)) (F (right (t-b))) (Icc b (b+h)) t).congr_of_mem eq ht
  intro t ht
  by_cases hlt : t < b
  · apply (onLeft t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)))
      (fun _ hs => ⟨hs.1.1, hs.2.le⟩)
  by_cases hgt : b < t
  · apply (onRight t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)))
      (fun _ hs => ⟨hs.2.le, hs.1.2⟩)
  have eq : t = b := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
  subst t
  rw [← Icc_union_Icc_eq_Icc hb hbEnd]
  exact (onLeft b ⟨hb, le_rfl⟩).union (onRight b ⟨le_rfl, hbEnd⟩)

private def endTime (h : ℝ) (n : ℕ) : ℝ := (n : ℝ) * h + h

private theorem endTimeSucc (h : ℝ) (n : ℕ) : endTime h (n + 1) = endTime h n + h := by
  simp only [endTime, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem endTimeNonneg {h : ℝ} (hh : 0 ≤ h) (n : ℕ) : 0 ≤ endTime h n :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg n) hh) hh

private def stages (localPath : E → ℝ → E) (h : ℝ) (x : E) : ℕ → ℝ → E
  | 0 => localPath x
  | n + 1 => patch (stages localPath h x n)
      (localPath (stages localPath h x n (endTime h n))) (endTime h n)

private theorem stageValid (F : E → E) (S : Set E) (localPath : E → ℝ → E)
    {h : ℝ} (hh : 0 ≤ h)
    (family : ∀ x ∈ S, localPath x 0 = x ∧ MapsTo (localPath x) (Icc 0 h) S ∧ solvesOn F (localPath x) h)
    {x : E} (hx : x ∈ S) (n : ℕ) :
    stages localPath h x n 0 = x ∧
    MapsTo (stages localPath h x n) (Icc 0 (endTime h n)) S ∧
    solvesOn F (stages localPath h x n) (endTime h n) := by
  induction n with
  | zero => simpa only [stages, endTime, Nat.cast_zero, zero_mul, zero_add] using family x hx
  | succ n ih =>
    let b := endTime h n
    let old := stages localPath h x n
    let next := localPath (old b)
    have hb : 0 ≤ b := endTimeNonneg hh n
    have present : old b ∈ S := ih.2.1 ⟨hb, le_rfl⟩
    obtain ⟨join, inside, solve⟩ := family (old b) present
    change patch old next b 0 = x ∧
      MapsTo (patch old next b) (Icc 0 (endTime h (n + 1))) S ∧
      solvesOn F (patch old next b) (endTime h (n + 1))
    rw [endTimeSucc]
    refine ⟨?_, ?_, patchSolve F hb hh join ih.2.2 solve⟩
    · rw [show patch old next b 0 = old 0 from if_pos hb]
      exact ih.1
    · intro t ht
      by_cases early : t ≤ b
      · rw [show patch old next b t = old t from if_pos early]
        exact ih.2.1 ⟨ht.1, early⟩
      · have late : b ≤ t := le_of_lt (lt_of_not_ge early)
        rw [patchAfter join late]
        exact inside ⟨sub_nonneg.mpr late, by linarith [ht.2]⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem stageAgrees (localPath : E → ℝ → E) {h : ℝ} (hh : 0 ≤ h) (x : E)
    {n m : ℕ} (order : n ≤ m) :
    EqOn (stages localPath h x m) (stages localPath h x n) (Icc 0 (endTime h n)) := by
  induction m, order using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ m order ih =>
    have hnm : endTime h n ≤ endTime h m := by
      unfold endTime
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr order) hh) h
    intro t ht
    have htm : t ≤ endTime h m := ht.2.trans hnm
    change patch (stages localPath h x m) _ _ t = stages localPath h x n t
    rw [show patch (stages localPath h x m) _ (endTime h m) t = stages localPath h x m t from
      if_pos htm]
    exact ih ht

theorem checkedGlobalOfUniformLocal (F : E → E) (S : Set E) (h : ℝ) (hh : 0 < h)
    (localPath : E → ℝ → E)
    (family : ∀ x ∈ S, localPath x 0 = x ∧ MapsTo (localPath x) (Icc 0 h) S ∧ solvesOn F (localPath x) h) :
    ∀ x ∈ S, ∃ path, ForwardSolution F S x path := by
  classical
  intro x hx
  have cover (t : ℝ) : ∃ n : ℕ, t < endTime h n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / h)
    have early := (div_lt_iff₀ hh).mp hn
    exact ⟨n, early.trans (lt_add_of_pos_right _ hh)⟩
  let pick (t : ℝ) := Classical.choose (cover t)
  have pickSpec (t : ℝ) : t < endTime h (pick t) := Classical.choose_spec (cover t)
  let path (t : ℝ) := stages localPath h x (pick t) t
  have agrees (n : ℕ) : EqOn path (stages localPath h x n) (Icc 0 (endTime h n)) := by
    intro t ht
    change stages localPath h x (pick t) t = stages localPath h x n t
    rcases le_total n (pick t) with big | small
    · exact stageAgrees localPath hh.le x big ht
    · exact (stageAgrees localPath hh.le x small ⟨ht.1, (pickSpec t).le⟩).symm
  have valid (n : ℕ) := stageValid F S localPath hh.le family hx n
  have within (t : ℝ) (ht : t ∈ Ici 0) : HasDerivWithinAt path (F (path t)) (Ici 0) t := by
    let n := pick t
    have htStage : t ∈ Icc 0 (endTime h n) := ⟨ht, (pickSpec t).le⟩
    have hd := (valid n).2.2 t htStage
    rw [← agrees n htStage] at hd
    apply (hd.congr_of_mem (agrees n) htStage).mono_of_mem_nhdsWithin
    exact mem_of_superset
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (pickSpec t))))
      (fun _ hs => ⟨hs.1, hs.2.le⟩)
  refine ⟨path, ⟨(valid (pick 0)).1, (fun t ht => (within t ht).continuousWithinAt), ?_, ?_⟩⟩
  · intro t ht
    exact (valid (pick t)).2.1 ⟨ht, (pickSpec t).le⟩
  · intro t ht
    exact (within t ht.le).hasDerivAt (Ici_mem_nhds ht)

end
end FrontierRL.Existence

namespace FrontierRL.Existence

open Set Metric
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]

theorem checkedUniformLocalFamily (F : E → E) (S : Set E) (hF : ContDiff ℝ 1 F)
    (hS : IsCompact S) :
    ∃ h > 0, ∃ localPath : E → ℝ → E, ∀ x ∈ S, localPath x 0 = x ∧ solvesOn F (localPath x) h := by
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  let r : ℝ≥0 := ⟨max R 0, le_max_right _ _⟩
  let a : ℝ≥0 := r + 1
  have compactBall : IsCompact (closedBall (0 : E) a) := isCompact_closedBall _ _
  have inner (x : E) (hx : x ∈ S) : x ∈ closedBall (0 : E) r := by
    rw [mem_closedBall, dist_zero_right]
    exact (hR x hx).trans (le_max_left _ _)
  obtain ⟨B, hB⟩ := compactBall.exists_bound_of_continuousOn hF.continuous.continuousOn
  let L : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have bounded (x : E) (hx : x ∈ closedBall (0 : E) a) : ‖F x‖ ≤ L :=
    (hB x hx).trans (le_max_left _ _)
  obtain ⟨D, hD⟩ := compactBall.exists_bound_of_continuousOn
    (hF.continuous_fderiv (le_refl 1)).continuousOn
  let K : ℝ≥0 := ⟨max D 0, le_max_right _ _⟩
  have boundDeriv (x : E) (hx : x ∈ closedBall (0 : E) a) : ‖fderiv ℝ F x‖₊ ≤ K := by
    exact_mod_cast (hD x hx).trans (le_max_left D 0)
  have lipschitz : LipschitzOnWith K F (closedBall (0 : E) a) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => hF.differentiable (le_refl 1) x)
      boundDeriv (convex_closedBall _ _)
  let h : ℝ := 1 / ((L : ℝ) + 1)
  have denom : 0 < (L : ℝ) + 1 := add_pos_of_nonneg_of_pos L.coe_nonneg zero_lt_one
  have hPos : 0 < h := one_div_pos.mpr denom
  let start : Icc (0 : ℝ) h := ⟨0, ⟨le_rfl, hPos.le⟩⟩
  have scaled : (L : ℝ) * h ≤ 1 := by
    dsimp only [h]
    rw [mul_one_div, div_le_one denom]
    linarith
  have htime : (L : ℝ) * max (h - (start : ℝ)) ((start : ℝ) - 0) ≤ (a : ℝ) - (r : ℝ) := by
    change (L : ℝ) * max (h - 0) (0 - 0) ≤ (a : ℝ) - (r : ℝ)
    simpa only [sub_zero, max_eq_left hPos.le, a, NNReal.coe_add, NNReal.coe_one, add_sub_cancel_left] using scaled
  have picard : IsPicardLindelof (fun _ => F) start (0 : E) a r L K :=
    IsPicardLindelof.of_time_independent bounded lipschitz htime
  obtain ⟨localPath, family⟩ := picard.exists_forall_mem_closedBall_eq_forall_mem_Icc_hasDerivWithinAt
  exact ⟨h, hPos, localPath, fun x hx => family x (inner x hx)⟩

theorem checkedGlobalOfCompact (F : E → E) (S : Set E) (hF : ContDiff ℝ 1 F)
    (hS : IsCompact S) (invariance : invariantForLocal F S) :
    ∀ x ∈ S, ∃ path, ForwardSolution F S x path := by
  obtain ⟨h, hh, localPath, family⟩ := checkedUniformLocalFamily F S hF hS
  apply checkedGlobalOfUniformLocal F S h hh localPath
  intro x hx
  obtain ⟨starts, solves⟩ := family x hx
  exact ⟨starts, invariance x hx h hh (localPath x) starts solves, solves⟩

end
end FrontierRL.Existence

set_option autoImplicit false

namespace FrontierRL.GlobalFrames

def frameForwardExistence : Prop :=
  ∀ {I K A : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype A]
    (T : A → Matrix I I ℝ), Nonempty (FullFrames.FrameForwardFlow (K := K) T)

end FrontierRL.GlobalFrames

namespace FrontierRL.GlobalFrames

open Set FrontierRL.SmoothFrames
noncomputable section

variable {I K A : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype A]

theorem checkedFrameInvariant (T : A → Matrix I I ℝ) :
    Existence.invariantForLocal (frameFieldPi (K := K) T) (orthonormalFrames (I := I)) := by
  intro x hx h _ trajectory starts solves
  let Φ (t : ℝ) : Matrix I K ℝ := Matrix.of (trajectory t)
  have cont : ContinuousOn Φ (Icc 0 h) :=
    (checkedFrameContinuityIff Φ (Icc 0 h)).mpr fun t ht => (solves t ht).continuousWithinAt
  have orthonormal : (Φ 0).transpose * Φ 0 = 1 := by
    dsimp only [Φ]
    rw [starts]
    exact hx
  have derivative (t : ℝ) (ht : t ∈ Ioo 0 h) :
      Frames.EntryDerivative Φ (Frames.frameField T (Φ t)) t :=
    (checkedFrameDerivativeIff Φ (Frames.frameField T (Φ t)) t).mpr
      ((solves t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  exact InvariantFlow.checkedFrameOrthonormalityPersists T Φ h cont orthonormal derivative

private structure FrameTrajectory (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (trajectory : ℝ → Matrix I K ℝ) : Prop where
  starts : trajectory 0 = Φ
  continuous : ContinuousOn trajectory (Ici 0)
  preserves : ∀ t, 0 ≤ t → FullFrames.OrthonormalFrame (trajectory t)
  derivative : ∀ t, 0 < t → Frames.EntryDerivative (trajectory) (Frames.frameField T (trajectory t)) t

private theorem existsFrameTrajectory (T : A → Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (hΦ : FullFrames.OrthonormalFrame Φ) : ∃ trajectory, FrameTrajectory T Φ trajectory := by
  have initial : toPi Φ ∈ orthonormalFrames := hΦ
  obtain ⟨forward, solution⟩ := Existence.checkedGlobalOfCompact (frameFieldPi T) orthonormalFrames
    (checkedFrameFieldC1 T) checkedOrthonormalFramesCompact (checkedFrameInvariant T) (toPi Φ) initial
  let trajectory (t : ℝ) : Matrix I K ℝ := Matrix.of (forward t)
  refine ⟨trajectory, ?_, ?_, ?_, ?_⟩
  · change Matrix.of (forward 0) = Φ
    rw [solution.starts]
    rfl
  · exact (checkedFrameContinuityIff trajectory (Ici 0)).mpr solution.continuous
  · intro t ht
    exact solution.preserves ht
  · intro t ht
    exact (checkedFrameDerivativeIff trajectory (Frames.frameField T (trajectory t)) t).mpr
      (solution.derivative t ht)

def frameForwardFlow (T : A → Matrix I I ℝ) : FullFrames.FrameForwardFlow (K := K) T := by
  classical
  let path (Φ : Matrix I K ℝ) : ℝ → Matrix I K ℝ :=
    if hΦ : FullFrames.OrthonormalFrame Φ then Classical.choose (existsFrameTrajectory T Φ hΦ)
    else fun _ => Φ
  have valid (Φ : Matrix I K ℝ) (hΦ : FullFrames.OrthonormalFrame Φ) : FrameTrajectory T Φ (path Φ) := by
    simpa only [path, dif_pos hΦ] using Classical.choose_spec (existsFrameTrajectory T Φ hΦ)
  exact {
    path := path
    starts := fun Φ hΦ => (valid Φ hΦ).starts
    continuous := fun Φ hΦ => (valid Φ hΦ).continuous
    preserves := fun Φ hΦ => (valid Φ hΦ).preserves
    derivative := fun Φ hΦ => (valid Φ hΦ).derivative }

theorem checkedFrameForwardExistence : frameForwardExistence := by
  intro I K A _ _ _ _ _ T
  exact ⟨frameForwardFlow (K := K) T⟩

end
end FrontierRL.GlobalFrames

set_option autoImplicit false
namespace FrontierRL.Prediction

open FullFrames FrameClassification

-- Stationarity, column-space stability for the forward ODE and strict score loss.
-- The forward system has solutions for every admissible initial frame.
def classification : Prop :=
  ∀ {I K A : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype A] [Nonempty A] (T : A → Matrix I I ℝ) (O : Matrix I I ℝ)
    (d : A → I → ℝ) (Φ : Matrix I K ℝ),
    O.transpose * O = 1 → O * O.transpose = 1 →
    (∀ a, Coordinates.conjugate O (T a) = Matrix.diagonal (d a)) →
    OrthonormalFrame Φ →
    let P := Frames.projection Φ
    Nonempty (FrameForwardFlow (K := K) T) ∧
    ∀ flow : FrameForwardFlow (K := K) T,
      (Frames.frameField T Φ = 0 ∧ FrameLyapunovStableFor flow Φ ∧
        averageFrameScore T Φ < bestFrameScore (K := K) T) ↔
      (∀ a, P * T a = T a * P) ∧
      Composition.strictRetainedOmitted (Coordinates.conjugate O P) d ∧
      ProjectorTheorem.retainedMassInversion (Coordinates.conjugate O P) d

theorem checkedClassification : classification := by
  intro I K A _ _ _ _ _ _ T O d Φ hO hO' hT hΦ
  exact ⟨GlobalFrames.checkedFrameForwardExistence T,
    fun flow => checkedFrameSolutionClassification T O d flow Φ hO hO' hT hΦ⟩

end FrontierRL.Prediction

example : FrontierRL.ProjectorTheorem.solutionClassification := FrontierRL.ProjectorTheorem.checkedSolutionClassification
#print axioms FrontierRL.ProjectorTheorem.checkedSolutionClassification
example : FrontierRL.FrameClassification.solutionClassification := FrontierRL.FrameClassification.checkedFrameSolutionClassification
#print axioms FrontierRL.FrameClassification.checkedFrameSolutionClassification
example : FrontierRL.GlobalFrames.frameForwardExistence := FrontierRL.GlobalFrames.checkedFrameForwardExistence
#print axioms FrontierRL.GlobalFrames.checkedFrameForwardExistence
example : FrontierRL.Prediction.classification := FrontierRL.Prediction.checkedClassification
#print axioms FrontierRL.Prediction.checkedClassification

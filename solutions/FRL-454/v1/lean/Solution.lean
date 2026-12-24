import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.BootstrappedTD454

open scoped Matrix
noncomputable section

-- Section 1: Explicit (n = 3, d = 2) counterexample model and core definitions.

def gamma : ℝ := 4 / 5

def P_mat : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 1, 0],
    ![0, 19 / 20, 1 / 20],
    ![0, 0, 1]]

def Xi_mat : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • 1

def G_mat : Matrix (Fin 3) (Fin 3) ℝ := 1

def L_mat : Matrix (Fin 3) (Fin 3) ℝ := 1 - gamma • P_mat

def V_eig : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 20, 1],
    ![1, 19, 0],
    ![1, 0, 0]]

def eigVals : Fin 3 → ℝ := ![1, 19 / 20, 0]

def v1 : Fin 3 → ℝ := fun i => V_eig i 0
def v2 : Fin 3 → ℝ := fun i => V_eig i 1
def v3 : Fin 3 → ℝ := fun i => V_eig i 2

def e1 : Fin 3 → ℝ := ![1, 0, 0]
def e2 : Fin 3 → ℝ := ![0, 1, 0]
def e3 : Fin 3 → ℝ := ![0, 0, 1]

def u_U : Fin 3 → ℝ := (1 / Real.sqrt 762) • ![-19, 20, -1]

def Pi_U : Matrix (Fin 3) (Fin 3) ℝ := 1 - Matrix.vecMulVec u_U u_U

def Pi_V : Matrix (Fin 3) (Fin 3) ℝ := 1 - Matrix.vecMulVec e3 e3

def FullColRank (Φ : Matrix (Fin 3) (Fin 2) ℝ) : Prop :=
  LinearIndependent ℝ (fun j : Fin 2 => fun i : Fin 3 => Φ i j)

def tdHead (Φ : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  (Φᵀ * Xi_mat * L_mat * Φ)⁻¹ * Φᵀ * Xi_mat

def tdRHS (Φ : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  (-2 : ℝ) • (Xi_mat * (L_mat * Φ * tdHead Φ - 1) * (tdHead Φ)ᵀ)

def orthProj (Φ : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Φ * (Φᵀ * Φ)⁻¹ * Φᵀ

def crossVec (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1,
    a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

def col0 (Φ : Matrix (Fin 3) (Fin 2) ℝ) : Fin 3 → ℝ := fun i => Φ i 0
def col1 (Φ : Matrix (Fin 3) (Fin 2) ℝ) : Fin 3 → ℝ := fun i => Φ i 1

def unitNormal (Φ : Matrix (Fin 3) (Fin 2) ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (Φᵀ * Φ).det)⁻¹ • crossVec (col0 Φ) (col1 Φ)

def xVec (Φ : Matrix (Fin 3) (Fin 2) ℝ) : Fin 2 → ℝ :=
  ![unitNormal Φ 0, unitNormal Φ 1]

def xNormSq (Φ : Matrix (Fin 3) (Fin 2) ℝ) : ℝ :=
  (xVec Φ 0) ^ 2 + (xVec Φ 1) ^ 2

def xNorm (Φ : Matrix (Fin 3) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (xNormSq Φ)

def topBlock (Φ : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Φ 0 0, Φ 0 1],
    ![Φ 1 0, Φ 1 1]]

def botRow (Φ : Matrix (Fin 3) (Fin 2) ℝ) : Fin 2 → ℝ :=
  ![Φ 2 0, Φ 2 1]

def L11 : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, -4 / 5],
    ![0, 6 / 25]]

def L11_inv : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 10 / 3],
    ![0, 25 / 6]]

def L12 : Fin 2 → ℝ := ![0, -1 / 25]

def mu1 : ℝ := 1 / 5

def G0_mat : Matrix (Fin 2) (Fin 2) ℝ := L11ᵀ - mu1 • 1

def AVT_mat : Matrix (Fin 2) (Fin 2) ℝ := L11_inv * L11_invᵀ * G0_mat

def K_mat : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![6, -3],
    ![-3, 2]]

def K_tilde : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![6, -3, 0],
    ![-3, 2, 0],
    ![0, 0, 0]]

def Q_lyap : Matrix (Fin 2) (Fin 2) ℝ := -(K_mat * AVT_mat + AVT_matᵀ * K_mat)

def u3FromX (x : Fin 2 → ℝ) : ℝ := Real.sqrt (1 - (x 0 ^ 2 + x 1 ^ 2))

def Ltilde (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  L11 - (1 / u3FromX x) • Matrix.vecMulVec L12 x +
    (mu1 / (u3FromX x) ^ 2) • Matrix.vecMulVec x x

def E1Mat (Φ : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  topBlock Φ * (Φᵀ * Φ)⁻¹ * (topBlock Φ)⁻¹

def E2Mat (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + (1 / (u3FromX x) ^ 2) • Matrix.vecMulVec x x

def fVec (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  G0_mat.mulVec x - (dotProduct L12 x / u3FromX x) • x

def lyapV (Φ : Matrix (Fin 3) (Fin 2) ℝ) : ℝ :=
  (K_tilde * (1 - orthProj Φ)).trace

def frobSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2

def frobNorm (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (frobSq A)

def delta_c : ℝ := 1 / 2000
def r_c : ℝ := 1 / 4000
def rho_c : ℝ := r_c ^ 2 / 3

def badOpenSet : Set (Matrix (Fin 3) (Fin 2) ℝ) :=
  {Φ | 0 < (topBlock Φ).det ∧ frobNorm (Φᵀ * Φ - 1) < delta_c ∧ lyapV Φ < rho_c}

def Phi_star : Matrix (Fin 3) (Fin 2) ℝ :=
  ![![1, 0],
    ![0, 1],
    ![0, 0]]

abbrev eucCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

-- Section 2: Model verification and Assumption 1.

lemma L_mat_eq : L_mat = ![![1, -4 / 5, 0], ![0, 6 / 25, -1 / 25], ![0, 0, 1 / 5]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [L_mat, gamma, P_mat]

lemma P_nonneg : ∀ i j, 0 ≤ P_mat i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [P_mat]

lemma P_row_sum : ∀ i, ∑ j : Fin 3, P_mat i j = 1 := by
  intro i
  fin_cases i
  · simp [Fin.sum_univ_three, P_mat]
  · simp [Fin.sum_univ_three, P_mat]; norm_num
  · simp [Fin.sum_univ_three, P_mat]

lemma gamma_mem_Ioo : 0 < gamma ∧ gamma < 1 := by
  norm_num [gamma]

lemma V_eig_det : V_eig.det = -19 := by
  rw [Matrix.det_fin_three]
  simp [V_eig]

lemma V_eig_det_ne_zero : V_eig.det ≠ 0 := by
  rw [V_eig_det]
  norm_num

lemma P_diag : P_mat * V_eig = V_eig * Matrix.diagonal eigVals := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, P_mat, V_eig, eigVals, Matrix.diagonal] <;>
    norm_num

lemma spectral_gap : (1 : ℝ) > 19 / 20 ∧ (19 / 20 : ℝ) > 0 := by
  norm_num

lemma L_quad_sos (z : Fin 3 → ℝ) :
    dotProduct z (L_mat.mulVec z) =
      (z 0 - 2 / 5 * z 1) ^ 2 + 2 / 25 * (z 1 - 1 / 4 * z 2) ^ 2 + 39 / 200 * (z 2) ^ 2 := by
  rw [L_mat_eq]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

lemma L_quad_pos {z : Fin 3 → ℝ} (hz : z ≠ 0) : 0 < dotProduct z (L_mat.mulVec z) := by
  rw [L_quad_sos]
  by_contra hle
  push_neg at hle
  have h1 : 0 ≤ (z 0 - 2 / 5 * z 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 / 25 * (z 1 - 1 / 4 * z 2) ^ 2 := by positivity
  have h3 : 0 ≤ 39 / 200 * (z 2) ^ 2 := by positivity
  have hz2_sq : (z 2) ^ 2 = 0 := by nlinarith
  have hz2 : z 2 = 0 := sq_eq_zero_iff.mp hz2_sq
  have hz1_sq : (z 1 - 1 / 4 * z 2) ^ 2 = 0 := by nlinarith
  have hz1 : z 1 = 0 := by
    have := sq_eq_zero_iff.mp hz1_sq
    linarith
  have hz0_sq : (z 0 - 2 / 5 * z 1) ^ 2 = 0 := by nlinarith
  have hz0 : z 0 = 0 := by
    have := sq_eq_zero_iff.mp hz0_sq
    linarith
  apply hz
  ext i
  fin_cases i <;> assumption

lemma fullColRank_iff_mulVec_injective (Φ : Matrix (Fin 3) (Fin 2) ℝ) :
    FullColRank Φ ↔ Function.Injective Φ.mulVec := by
  constructor
  · intro hΦ w1 w2 hw
    have hsub : Φ.mulVec (w1 - w2) = 0 := by
      rw [Matrix.mulVec_sub, hw, sub_self]
    have hlin : ∑ j : Fin 2, (w1 - w2) j • (fun i : Fin 3 => Φ i j) = 0 := by
      ext i
      have hi := congrFun hsub i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hi
    have h0 : ∀ j : Fin 2, (w1 - w2) j = 0 := by
      intro j
      exact Fintype.linearIndependent_iff.mp hΦ (w1 - w2) hlin j
    ext j
    have := h0 j
    exact sub_eq_zero.mp this
  · intro hinj
    rw [FullColRank, Fintype.linearIndependent_iff]
    intro g hg j
    have hmul : Φ.mulVec g = Φ.mulVec 0 := by
      ext i
      have hi := congrFun hg i
      simp only [Matrix.mulVec_zero, Pi.zero_apply]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hi
    have hg0 : g = 0 := hinj hmul
    simp [hg0]

lemma fullColRank_mulVec_ne_zero {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ)
    {w : Fin 2 → ℝ} (hw : w ≠ 0) : Φ.mulVec w ≠ 0 := by
  intro h
  apply hw
  apply (fullColRank_iff_mulVec_injective Φ).mp hΦ
  rw [h, Matrix.mulVec_zero]

lemma lagrange_cross_sq (Φ : Matrix (Fin 3) (Fin 2) ℝ) :
    dotProduct (crossVec (col0 Φ) (col1 Φ)) (crossVec (col0 Φ) (col1 Φ)) = (Φᵀ * Φ).det := by
  rw [Matrix.det_fin_two]
  simp [crossVec, col0, col1, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
  ring

lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma gram_det_pos_of_fullColRank {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ) :
    0 < (Φᵀ * Φ).det := by
  rw [← lagrange_cross_sq]
  have hnonneg : 0 ≤ dotProduct (crossVec (col0 Φ) (col1 Φ)) (crossVec (col0 Φ) (col1 Φ)) :=
    dotProduct_self_nonneg _
  rcases eq_or_lt_of_le hnonneg with heq | hpos
  · exfalso
    have hsum : (crossVec (col0 Φ) (col1 Φ) 0) ^ 2 + (crossVec (col0 Φ) (col1 Φ) 1) ^ 2 +
        (crossVec (col0 Φ) (col1 Φ) 2) ^ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using heq.symm
    have hc0 : Φ 1 0 * Φ 2 1 - Φ 2 0 * Φ 1 1 = 0 := by
      have : (crossVec (col0 Φ) (col1 Φ) 0) ^ 2 = 0 := by nlinarith
      simpa [crossVec, col0, col1] using sq_eq_zero_iff.mp this
    have hc1 : Φ 2 0 * Φ 0 1 - Φ 0 0 * Φ 2 1 = 0 := by
      have : (crossVec (col0 Φ) (col1 Φ) 1) ^ 2 = 0 := by nlinarith
      simpa [crossVec, col0, col1] using sq_eq_zero_iff.mp this
    have hc2 : Φ 0 0 * Φ 1 1 - Φ 1 0 * Φ 0 1 = 0 := by
      have : (crossVec (col0 Φ) (col1 Φ) 2) ^ 2 = 0 := by nlinarith
      simpa [crossVec, col0, col1] using sq_eq_zero_iff.mp this
    by_cases h0 : col0 Φ = 0
    · have := fullColRank_mulVec_ne_zero hΦ (w := ![1, 0]) (by intro h; have := congrFun h 0; norm_num at this)
      apply this
      ext i
      have hi : Φ i 0 = 0 := congrFun h0 i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hi]
    · have hex : ∃ i : Fin 3, Φ i 0 ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply h0
        ext i
        exact hall i
      obtain ⟨i0, hi0⟩ := hex
      let w : Fin 2 → ℝ := ![Φ i0 1, -Φ i0 0]
      have hw : w ≠ 0 := by
        intro h
        have := congrFun h 1
        simp [w] at this
        exact hi0 this
      apply fullColRank_mulVec_ne_zero hΦ hw
      ext i
      fin_cases i0 <;> fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w] <;> linarith
  · exact hpos

lemma fullColRank_of_gram_det_ne_zero {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hdet : (Φᵀ * Φ).det ≠ 0) : FullColRank Φ := by
  rw [fullColRank_iff_mulVec_injective]
  intro w1 w2 hw
  have h1 : (Φᵀ * Φ).mulVec w1 = (Φᵀ * Φ).mulVec w2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw]
  have hu : IsUnit (Φᵀ * Φ).det := isUnit_iff_ne_zero.mpr hdet
  have h2 := congrArg (fun v => (Φᵀ * Φ)⁻¹.mulVec v) h1
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using h2

lemma fullColRank_of_topBlock_det_ne_zero {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hdet : (topBlock Φ).det ≠ 0) : FullColRank Φ := by
  apply fullColRank_of_gram_det_ne_zero
  rw [← lagrange_cross_sq]
  have h2 : crossVec (col0 Φ) (col1 Φ) 2 = (topBlock Φ).det := by
    rw [Matrix.det_fin_two]
    simp [crossVec, col0, col1, topBlock]
    ring
  have hpos : 0 < dotProduct (crossVec (col0 Φ) (col1 Φ)) (crossVec (col0 Φ) (col1 Φ)) := by
    simp only [dotProduct, Fin.sum_univ_three]
    have hsq : 0 < crossVec (col0 Φ) (col1 Φ) 2 * crossVec (col0 Φ) (col1 Φ) 2 := by
      rw [h2]
      exact mul_self_pos.mpr hdet
    nlinarith [mul_self_nonneg (crossVec (col0 Φ) (col1 Φ) 0),
      mul_self_nonneg (crossVec (col0 Φ) (col1 Φ) 1)]
  exact ne_of_gt hpos

lemma det_mul_mul_L_ne_zero {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ) :
    (Φᵀ * L_mat * Φ).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hquad : dotProduct (Φ.mulVec w) (L_mat.mulVec (Φ.mulVec w)) = 0 := by
    have h1 : dotProduct w ((Φᵀ * L_mat * Φ).mulVec w) = 0 := by
      rw [hw_ker, dotProduct_zero]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose] at h1
    exact h1
  have hpos := L_quad_pos (fullColRank_mulVec_ne_zero hΦ hw_ne)
  linarith

lemma assumption1_holds {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ) :
    IsUnit (Φᵀ * Xi_mat * L_mat * Φ).det := by
  have heq : Φᵀ * Xi_mat * L_mat * Φ = (1 / 3 : ℝ) • (Φᵀ * L_mat * Φ) := by
    simp [Xi_mat, Matrix.mul_smul, Matrix.smul_mul]
  rw [heq, Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero]
  have hne := det_mul_mul_L_ne_zero hΦ
  exact mul_ne_zero (by norm_num) hne

-- Section 3: Projectors Pi_U, Pi_V, orthProj and exact Euclidean operator norm distance.

lemma u_U_dot_self : dotProduct u_U u_U = 1 := by
  have h762 : (Real.sqrt 762) ^ 2 = 762 := Real.sq_sqrt (by norm_num)
  simp [u_U, dotProduct, Fin.sum_univ_three]
  field_simp
  nlinarith

lemma u_U_ne_zero : u_U ≠ 0 := by
  intro h
  have := u_U_dot_self
  rw [h, dotProduct_zero] at this
  norm_num at this

lemma e3_dot_self : dotProduct e3 e3 = 1 := by
  simp [e3, dotProduct, Fin.sum_univ_three]

lemma e3_ne_zero : e3 ≠ 0 := by
  intro h
  have := congrFun h 2
  simp [e3] at this

lemma mulVec_vecMulVec_eq {n : ℕ} (a b x : Fin n → ℝ) :
    (Matrix.vecMulVec a b).mulVec x = (dotProduct b x) • a := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

lemma vecMulVec_mul_vecMulVec {n : ℕ} (a b c d : Fin n → ℝ) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (dotProduct b c) • Matrix.vecMulVec a d := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm,
    mul_left_comm]

lemma orthProj_of_unit_symm (u : Fin 3 → ℝ) :
    (1 - Matrix.vecMulVec u u)ᵀ = 1 - Matrix.vecMulVec u u := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]

lemma orthProj_of_unit_idem {u : Fin 3 → ℝ} (hu : dotProduct u u = 1) :
    (1 - Matrix.vecMulVec u u) * (1 - Matrix.vecMulVec u u) = 1 - Matrix.vecMulVec u u := by
  rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, vecMulVec_mul_vecMulVec, hu, one_smul]
  abel

lemma Pi_U_symm : Pi_Uᵀ = Pi_U := orthProj_of_unit_symm u_U

lemma Pi_U_idem : Pi_U * Pi_U = Pi_U := orthProj_of_unit_idem u_U_dot_self

lemma Pi_V_symm : Pi_Vᵀ = Pi_V := orthProj_of_unit_symm e3

lemma Pi_V_idem : Pi_V * Pi_V = Pi_V := orthProj_of_unit_idem e3_dot_self

lemma u_U_dot_v1 : dotProduct u_U v1 = 0 := by
  simp [u_U, v1, V_eig, dotProduct, Fin.sum_univ_three]
  ring

lemma u_U_dot_v2 : dotProduct u_U v2 = 0 := by
  simp [u_U, v2, V_eig, dotProduct, Fin.sum_univ_three]
  ring

lemma Pi_U_mulVec_v1 : Pi_U.mulVec v1 = v1 := by
  rw [Pi_U, Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_vecMulVec_eq, u_U_dot_v1, zero_smul,
    sub_zero]

lemma Pi_U_mulVec_v2 : Pi_U.mulVec v2 = v2 := by
  rw [Pi_U, Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_vecMulVec_eq, u_U_dot_v2, zero_smul,
    sub_zero]

lemma Pi_U_mulVec_u_U : Pi_U.mulVec u_U = 0 := by
  rw [Pi_U, Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_vecMulVec_eq, u_U_dot_self, one_smul,
    sub_self]

lemma Pi_U_range : LinearMap.range Pi_U.mulVecLin = Submodule.span ℝ ({v1, v2} : Set (Fin 3 → ℝ)) := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    have hdot : dotProduct u_U (Pi_U.mulVec x) = 0 := by
      have h1 : dotProduct u_U (Pi_U.mulVec x) = dotProduct (Pi_U.mulVec u_U) x := by
        rw [Matrix.dotProduct_mulVec]
        nth_rw 1 [← Pi_U_symm]
        rw [Matrix.vecMul_transpose]
      rw [h1, Pi_U_mulVec_u_U, zero_dotProduct]
    have hlin : -19 * (Pi_U.mulVec x 0) + 20 * (Pi_U.mulVec x 1) - (Pi_U.mulVec x 2) = 0 := by
      have hsq : Real.sqrt 762 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hd : (1 / Real.sqrt 762) * (-19 * Pi_U.mulVec x 0 + 20 * Pi_U.mulVec x 1 - Pi_U.mulVec x 2) = 0 := by
        have hdot' : (1 / Real.sqrt 762) * (-19 * Pi_U.mulVec x 0 + 20 * Pi_U.mulVec x 1 - Pi_U.mulVec x 2) =
            dotProduct u_U (Pi_U.mulVec x) := by
          simp [u_U, dotProduct, Fin.sum_univ_three]
          ring
        rw [hdot', hdot]
      exact (mul_eq_zero.mp hd).resolve_left (by positivity)
    let a : ℝ := Pi_U.mulVec x 2
    let b : ℝ := (Pi_U.mulVec x 1 - Pi_U.mulVec x 2) / 19
    have heq : Pi_U.mulVec x = a • v1 + b • v2 := by
      ext i
      fin_cases i
      · simp [a, b, v1, v2, V_eig]; linarith
      · simp [a, b, v1, v2, V_eig]
      · simp [a, b, v1, v2, V_eig]
    change Pi_U.mulVec x ∈ Submodule.span ℝ ({v1, v2} : Set (Fin 3 → ℝ))
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    intro y hy
    rcases hy with rfl | rfl
    · exact ⟨v1, Pi_U_mulVec_v1⟩
    · exact ⟨v2, Pi_U_mulVec_v2⟩

lemma Pi_V_mulVec_e1 : Pi_V.mulVec e1 = e1 := by
  ext i
  fin_cases i <;> simp [Pi_V, e1, e3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma Pi_V_mulVec_e2 : Pi_V.mulVec e2 = e2 := by
  ext i
  fin_cases i <;> simp [Pi_V, e2, e3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma Pi_V_mulVec_e3 : Pi_V.mulVec e3 = 0 := by
  rw [Pi_V, Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_vecMulVec_eq, e3_dot_self, one_smul,
    sub_self]

lemma Pi_V_mulVec_v2 : Pi_V.mulVec v2 = v2 := by
  ext i
  fin_cases i <;> simp [Pi_V, v2, V_eig, e3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma Pi_V_mulVec_v3 : Pi_V.mulVec v3 = v3 := by
  ext i
  fin_cases i <;> simp [Pi_V, v3, V_eig, e3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma Pi_V_range : LinearMap.range Pi_V.mulVecLin = Submodule.span ℝ ({e1, e2} : Set (Fin 3 → ℝ)) := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    have heq : Pi_V.mulVec x = (Pi_V.mulVec x 0) • e1 + (Pi_V.mulVec x 1) • e2 := by
      ext i
      fin_cases i <;> simp [Pi_V, e1, e2, e3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change Pi_V.mulVec x ∈ Submodule.span ℝ ({e1, e2} : Set (Fin 3 → ℝ))
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    intro y hy
    rcases hy with rfl | rfl
    · exact ⟨e1, Pi_V_mulVec_e1⟩
    · exact ⟨e2, Pi_V_mulVec_e2⟩

lemma euc_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = dotProduct (WithLp.ofLp v) (WithLp.ofLp v) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  simp only [sq]
  rfl

lemma euc_norm_eq_sqrt_dot {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ = Real.sqrt (dotProduct (WithLp.ofLp v) (WithLp.ofLp v)) := by
  rw [← Real.sqrt_sq (norm_nonneg v), euc_norm_sq]

lemma eucCLM_apply_ofLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp (eucCLM A v) = A.mulVec (WithLp.ofLp v) := rfl

lemma opNorm_proj_sub_proj {u1 u2 : Fin 3 → ℝ}
    (h1 : dotProduct u1 u1 = 1) (h2 : dotProduct u2 u2 = 1) :
    ‖eucCLM ((1 - Matrix.vecMulVec u1 u1) - (1 - Matrix.vecMulVec u2 u2))‖ =
      Real.sqrt (1 - (dotProduct u1 u2) ^ 2) := by
  set D : Matrix (Fin 3) (Fin 3) ℝ := (1 - Matrix.vecMulVec u1 u1) - (1 - Matrix.vecMulVec u2 u2)
  have hD : D = Matrix.vecMulVec u2 u2 - Matrix.vecMulVec u1 u1 := by
    simp only [D]
    abel
  set c : ℝ := dotProduct u1 u2
  set s : ℝ := Real.sqrt (1 - c ^ 2)
  have hc_sq_le : c ^ 2 ≤ 1 := by
    have hnonneg : 0 ≤ dotProduct (u1 - c • u2) (u1 - c • u2) := dotProduct_self_nonneg _
    have hexp : dotProduct (u1 - c • u2) (u1 - c • u2) = 1 - c ^ 2 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, h1, h2, dotProduct_comm u2 u1]
      simp only [c, smul_eq_mul]
      ring
    linarith
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  by_cases hcs : 1 - c ^ 2 = 0
  · have hdiff0 : dotProduct (u1 - c • u2) (u1 - c • u2) = 0 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, h1, h2, dotProduct_comm u2 u1]
      simp only [c, smul_eq_mul]
      linarith
    have hu_eq : u1 = c • u2 := by
      have hsum : (u1 0 - c * u2 0) ^ 2 + (u1 1 - c * u2 1) ^ 2 + (u1 2 - c * u2 2) ^ 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three, sq] using hdiff0
      ext i
      fin_cases i
      · have : (u1 0 - c * u2 0) ^ 2 = 0 := by nlinarith
        simpa [sub_eq_zero] using sq_eq_zero_iff.mp this
      · have : (u1 1 - c * u2 1) ^ 2 = 0 := by nlinarith
        simpa [sub_eq_zero] using sq_eq_zero_iff.mp this
      · have : (u1 2 - c * u2 2) ^ 2 = 0 := by nlinarith
        simpa [sub_eq_zero] using sq_eq_zero_iff.mp this
    have hD0 : D = 0 := by
      rw [hD, hu_eq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.zero_apply]
      have hc2 : c ^ 2 = 1 := by linarith
      calc u2 i * u2 j - c * u2 i * (c * u2 j) = (1 - c ^ 2) * (u2 i * u2 j) := by ring
        _ = 0 := by rw [hcs, zero_mul]
    rw [hD0]
    simp only [eucCLM, map_zero, norm_zero]
    simp [s, hcs]
  · have hpos : 0 < 1 - c ^ 2 := lt_of_le_of_ne (by linarith) (Ne.symm hcs)
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ hs_nonneg
      intro v
      set x : Fin 3 → ℝ := WithLp.ofLp v
      set a : ℝ := dotProduct u1 x
      set b : ℝ := dotProduct u2 x
      have hDv : D.mulVec x = b • u2 - a • u1 := by
        rw [hD, Matrix.sub_mulVec, mulVec_vecMulVec_eq, mulVec_vecMulVec_eq]
      have hDv_sq : ‖eucCLM D v‖ ^ 2 = a ^ 2 + b ^ 2 - 2 * c * a * b := by
        rw [euc_norm_sq, eucCLM_apply_ofLp, hDv, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          h1, h2, dotProduct_comm u2 u1]
        simp only [c, smul_eq_mul]
        ring
      let w : Fin 3 → ℝ := (1 - c ^ 2) • x - (a - c * b) • u1 - (b - c * a) • u2
      have hw_nonneg : 0 ≤ dotProduct w w := dotProduct_self_nonneg _
      have hw_u1 : dotProduct w u1 = 0 := by
        simp only [w, sub_dotProduct, smul_dotProduct, h1, dotProduct_comm u2 u1,
          dotProduct_comm x u1, smul_eq_mul]
        change (1 - c ^ 2) * a - (a - c * b) * 1 - (b - c * a) * c = 0
        ring
      have hw_u2 : dotProduct w u2 = 0 := by
        simp only [w, sub_dotProduct, smul_dotProduct, h2, dotProduct_comm x u2, smul_eq_mul]
        change (1 - c ^ 2) * b - (a - c * b) * c - (b - c * a) * 1 = 0
        ring
      have hw_x : dotProduct w x = (1 - c ^ 2) * dotProduct x x - (a ^ 2 + b ^ 2 - 2 * c * a * b) := by
        simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul]
        change (1 - c ^ 2) * dotProduct x x - (a - c * b) * a - (b - c * a) * b = _
        ring
      have hw_sq : dotProduct w w =
          (1 - c ^ 2) * ((1 - c ^ 2) * dotProduct x x - (a ^ 2 + b ^ 2 - 2 * c * a * b)) := by
        have h1' : dotProduct w w = (1 - c ^ 2) * dotProduct w x -
            (a - c * b) * dotProduct w u1 - (b - c * a) * dotProduct w u2 := by
          simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        rw [h1', hw_u1, hw_u2, hw_x]
        ring
      have hineq : ‖eucCLM D v‖ ^ 2 ≤ (s * ‖v‖) ^ 2 := by
        rw [mul_pow, hs_sq, hDv_sq, euc_norm_sq]
        nlinarith
      nlinarith [norm_nonneg (eucCLM D v), mul_nonneg hs_nonneg (norm_nonneg v)]
    · let v0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 u2
      have hv0_norm : ‖v0‖ = 1 := by
        rw [euc_norm_eq_sqrt_dot]
        change Real.sqrt (dotProduct u2 u2) = 1
        rw [h2, Real.sqrt_one]
      have hDv0 : ‖eucCLM D v0‖ = s := by
        rw [euc_norm_eq_sqrt_dot, eucCLM_apply_ofLp]
        change Real.sqrt (dotProduct (D.mulVec u2) (D.mulVec u2)) = s
        have hm : D.mulVec u2 = u2 - c • u1 := by
          rw [hD, Matrix.sub_mulVec, mulVec_vecMulVec_eq, mulVec_vecMulVec_eq, h2, one_smul]
        rw [hm, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          smul_dotProduct, dotProduct_smul, h1, h2, dotProduct_comm u2 u1]
        simp only [c, s, smul_eq_mul]
        congr 1
        ring
      have hle := ContinuousLinearMap.le_opNorm (eucCLM D) v0
      rw [hv0_norm, mul_one, hDv0] at hle
      exact hle

lemma dist_PiV_PiU : ‖eucCLM (Pi_V - Pi_U)‖ = Real.sqrt (761 / 762) := by
  rw [Pi_V, Pi_U, opNorm_proj_sub_proj e3_dot_self u_U_dot_self]
  have hdot : dotProduct e3 u_U = -1 / Real.sqrt 762 := by
    simp [e3, u_U, dotProduct, Fin.sum_univ_three]
    ring
  rw [hdot]
  have h762 : (Real.sqrt 762) ^ 2 = 762 := Real.sq_sqrt (by norm_num)
  congr 1
  field_simp
  nlinarith

lemma sqrt_761_762_pos : 0 < Real.sqrt (761 / 762) := by
  exact Real.sqrt_pos.mpr (by norm_num)

-- Orthogonality and projector characterization of orthProj Φ and unitNormal Φ.

lemma crossVec_dot_left (a b : Fin 3 → ℝ) : dotProduct (crossVec a b) a = 0 := by
  simp [crossVec, dotProduct, Fin.sum_univ_three]
  ring

lemma crossVec_dot_right (a b : Fin 3 → ℝ) : dotProduct (crossVec a b) b = 0 := by
  simp [crossVec, dotProduct, Fin.sum_univ_three]
  ring

lemma unitNormal_dot_self {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ) :
    dotProduct (unitNormal Φ) (unitNormal Φ) = 1 := by
  have hdet : 0 < (Φᵀ * Φ).det := gram_det_pos_of_fullColRank hΦ
  have hsq : (Real.sqrt (Φᵀ * Φ).det) ^ 2 = (Φᵀ * Φ).det := Real.sq_sqrt hdet.le
  rw [unitNormal, smul_dotProduct, dotProduct_smul, lagrange_cross_sq]
  simp only [smul_eq_mul]
  have hne : Real.sqrt (Φᵀ * Φ).det ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdet)
  field_simp
  exact hsq.symm

lemma transpose_mulVec_unitNormal (Φ : Matrix (Fin 3) (Fin 2) ℝ) :
    Φᵀ.mulVec (unitNormal Φ) = 0 := by
  ext j
  fin_cases j <;>
    simp [unitNormal, crossVec, col0, col1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

lemma inv_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A⁻¹ = (A.det)⁻¹ • ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]] := by
  rw [Matrix.inv_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Ring.inverse_eq_inv']

lemma orthProj_mul_self {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ) :
    orthProj Φ * Φ = Φ := by
  have hu : IsUnit (Φᵀ * Φ).det := isUnit_iff_ne_zero.mpr (ne_of_gt (gram_det_pos_of_fullColRank hΦ))
  calc orthProj Φ * Φ = Φ * ((Φᵀ * Φ)⁻¹ * (Φᵀ * Φ)) := by simp [orthProj, Matrix.mul_assoc]
    _ = Φ := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

lemma orthProj_eq_one_sub_vecMulVec {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ) :
    orthProj Φ = 1 - Matrix.vecMulVec (unitNormal Φ) (unitNormal Φ) := by
  set u := unitNormal Φ
  set Q : Matrix (Fin 3) (Fin 3) ℝ := 1 - Matrix.vecMulVec u u
  have hu1 : dotProduct u u = 1 := unitNormal_dot_self hΦ
  have hΦu : Φᵀ.mulVec u = 0 := transpose_mulVec_unitNormal Φ
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    match j with
    | ⟨0, _⟩ => Φ i 0
    | ⟨1, _⟩ => Φ i 1
    | ⟨2, _⟩ => u i
  have hM_det : M.det = Real.sqrt (Φᵀ * Φ).det := by
    have hdet_pos : 0 < (Φᵀ * Φ).det := gram_det_pos_of_fullColRank hΦ
    have hsq : (Real.sqrt (Φᵀ * Φ).det) ^ 2 = (Φᵀ * Φ).det := Real.sq_sqrt hdet_pos.le
    have hsqrt_ne : Real.sqrt (Φᵀ * Φ).det ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdet_pos)
    have hcf : M.det = dotProduct (crossVec (col0 Φ) (col1 Φ)) u := by
      rw [Matrix.det_fin_three]
      simp [M, crossVec, col0, col1, dotProduct, Fin.sum_univ_three]
      ring
    rw [hcf]
    change dotProduct (crossVec (col0 Φ) (col1 Φ))
      ((Real.sqrt (Φᵀ * Φ).det)⁻¹ • crossVec (col0 Φ) (col1 Φ)) = Real.sqrt (Φᵀ * Φ).det
    rw [dotProduct_smul, lagrange_cross_sq, smul_eq_mul]
    field_simp [hsqrt_ne]
    exact hsq.symm
  have hM_unit : IsUnit M.det := by
    rw [hM_det, isUnit_iff_ne_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (gram_det_pos_of_fullColRank hΦ))
  have hP_col : ∀ j : Fin 2, (orthProj Φ).mulVec (fun i => Φ i j) = fun i => Φ i j := by
    intro j
    have h := orthProj_mul_self hΦ
    ext i
    have hij := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij
  have hQ_col : ∀ j : Fin 2, Q.mulVec (fun i => Φ i j) = fun i => Φ i j := by
    intro j
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_vecMulVec_eq]
    have hdot : dotProduct u (fun i => Φ i j) = 0 := by
      have hj := congrFun hΦu j
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
    rw [hdot, zero_smul, sub_zero]
  have hP_u : (orthProj Φ).mulVec u = 0 := by
    rw [orthProj, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hΦu,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hQ_u : Q.mulVec u = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_vecMulVec_eq, hu1, one_smul, sub_self]
  have hPM : orthProj Φ * M = Q * M := by
    ext i j
    fin_cases j
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, M] using
        congrFun ((hP_col 0).trans (hQ_col 0).symm) i
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, M] using
        congrFun ((hP_col 1).trans (hQ_col 1).symm) i
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, M] using
        congrFun (hP_u.trans hQ_u.symm) i
  calc orthProj Φ = orthProj Φ * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv _ hM_unit, Matrix.mul_one]
    _ = (orthProj Φ * M) * M⁻¹ := by rw [Matrix.mul_assoc]
    _ = (Q * M) * M⁻¹ := by rw [hPM]
    _ = Q * (M * M⁻¹) := by rw [Matrix.mul_assoc]
    _ = Q := by rw [Matrix.mul_nonsing_inv _ hM_unit, Matrix.mul_one]

lemma orthProj_symm {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ) :
    (orthProj Φ)ᵀ = orthProj Φ := by
  rw [orthProj_eq_one_sub_vecMulVec hΦ]
  exact orthProj_of_unit_symm _

lemma orthProj_idem {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ) :
    orthProj Φ * orthProj Φ = orthProj Φ := by
  rw [orthProj_eq_one_sub_vecMulVec hΦ]
  exact orthProj_of_unit_idem (unitNormal_dot_self hΦ)

lemma dist_orthProj_PiV {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ) :
    ‖eucCLM (orthProj Φ - Pi_V)‖ = xNorm Φ := by
  rw [orthProj_eq_one_sub_vecMulVec hΦ, Pi_V,
    opNorm_proj_sub_proj (unitNormal_dot_self hΦ) e3_dot_self]
  have h1 := unitNormal_dot_self hΦ
  have hdot : dotProduct (unitNormal Φ) e3 = unitNormal Φ 2 := by
    simp [e3, dotProduct, Fin.sum_univ_three]
  rw [hdot, xNorm, xNormSq]
  congr 1
  simp only [xVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [dotProduct, Fin.sum_univ_three] at h1
  linarith

-- Section 4: ODE simplification, Gram conservation, and exact normal-vector ODE (Lemma 3).

lemma inv_smul_fin_two (c : ℝ) (hc : c ≠ 0) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  rw [inv_fin_two, inv_fin_two, Matrix.det_smul, Fintype.card_fin]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hc]

lemma det_Xi_L_iff (Φ : Matrix (Fin 3) (Fin 2) ℝ) :
    IsUnit (Φᵀ * Xi_mat * L_mat * Φ).det ↔ IsUnit (Φᵀ * L_mat * Φ).det := by
  have heq : Φᵀ * Xi_mat * L_mat * Φ = (1 / 3 : ℝ) • (Φᵀ * L_mat * Φ) := by
    simp [Xi_mat, Matrix.mul_smul, Matrix.smul_mul]
  rw [heq, Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  constructor
  · intro h h0
    apply h
    rw [h0, mul_zero]
  · intro h
    exact mul_ne_zero (by norm_num) h

lemma tdHead_eq_inv_mul_transpose (Φ : Matrix (Fin 3) (Fin 2) ℝ) :
    tdHead Φ = (Φᵀ * L_mat * Φ)⁻¹ * Φᵀ := by
  have heq : Φᵀ * Xi_mat * L_mat * Φ = (1 / 3 : ℝ) • (Φᵀ * L_mat * Φ) := by
    simp [Xi_mat, Matrix.mul_smul, Matrix.smul_mul]
  rw [tdHead, heq, inv_smul_fin_two (1 / 3) (by norm_num)]
  simp only [Xi_mat, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  norm_num

lemma tdRHS_eq_neg_two_thirds (Φ : Matrix (Fin 3) (Fin 2) ℝ) :
    tdRHS Φ = -(2 / 3 : ℝ) • ((L_mat * Φ * tdHead Φ - 1) * (tdHead Φ)ᵀ) := by
  simp only [tdRHS, Xi_mat, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  norm_num

lemma tdRHS_simpl (Φ : Matrix (Fin 3) (Fin 2) ℝ) :
    tdRHS Φ = (2 / 3 : ℝ) •
      ((Φ - L_mat * Φ * (Φᵀ * L_mat * Φ)⁻¹ * (Φᵀ * Φ)) * ((Φᵀ * L_mat * Φ)⁻¹)ᵀ) := by
  rw [tdRHS_eq_neg_two_thirds, tdHead_eq_inv_mul_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  set A := Φᵀ * L_mat * Φ
  have h1 : (L_mat * Φ * (A⁻¹ * Φᵀ) - 1) * (Φ * A⁻¹ᵀ) =
      (L_mat * Φ * A⁻¹ * (Φᵀ * Φ) - Φ) * A⁻¹ᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [h1]
  have h2 : (L_mat * Φ * A⁻¹ * (Φᵀ * Φ) - Φ) * A⁻¹ᵀ =
      -((Φ - L_mat * Φ * A⁻¹ * (Φᵀ * Φ)) * A⁻¹ᵀ) := by
    rw [← Matrix.neg_mul, neg_sub]
  rw [h2, smul_neg, neg_smul, neg_neg]

lemma transpose_mul_tdRHS {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hA : IsUnit (Φᵀ * Xi_mat * L_mat * Φ).det) :
    Φᵀ * tdRHS Φ = 0 := by
  have hAu : IsUnit (Φᵀ * L_mat * Φ).det := (det_Xi_L_iff Φ).mp hA
  rw [tdRHS_simpl, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_sub]
  have hcancel : Φᵀ * (L_mat * Φ * (Φᵀ * L_mat * Φ)⁻¹ * (Φᵀ * Φ)) = Φᵀ * Φ := by
    calc Φᵀ * (L_mat * Φ * (Φᵀ * L_mat * Φ)⁻¹ * (Φᵀ * Φ))
        = ((Φᵀ * L_mat * Φ) * (Φᵀ * L_mat * Φ)⁻¹) * (Φᵀ * Φ) := by simp [Matrix.mul_assoc]
      _ = 1 * (Φᵀ * Φ) := by rw [Matrix.mul_nonsing_inv _ hAu]
      _ = Φᵀ * Φ := Matrix.one_mul _
  rw [hcancel, sub_self, Matrix.zero_mul, smul_zero]

lemma tdRHS_orthProj_form {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ) :
    tdRHS Φ = -(2 / 3 : ℝ) •
      ((1 - orthProj Φ) * L_mat * Φ * (Φᵀ * L_mat * Φ)⁻¹ * (Φᵀ * Φ) *
        ((Φᵀ * L_mat * Φ)⁻¹)ᵀ) := by
  have hAu : IsUnit (Φᵀ * L_mat * Φ).det := isUnit_iff_ne_zero.mpr (det_mul_mul_L_ne_zero hΦ)
  have hMu : IsUnit (Φᵀ * Φ).det := isUnit_iff_ne_zero.mpr (ne_of_gt (gram_det_pos_of_fullColRank hΦ))
  set A := Φᵀ * L_mat * Φ
  set M := Φᵀ * Φ
  have hleft : (1 - orthProj Φ) * L_mat * Φ * A⁻¹ * M = L_mat * Φ * A⁻¹ * M - Φ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul]
    have h1 : orthProj Φ * L_mat * Φ * A⁻¹ * M = Φ := by
      calc orthProj Φ * L_mat * Φ * A⁻¹ * M
          = Φ * M⁻¹ * (A * A⁻¹) * M := by simp [orthProj, A, M, Matrix.mul_assoc]
        _ = Φ * M⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * M := by rw [Matrix.mul_nonsing_inv _ hAu]
        _ = Φ * (M⁻¹ * M) := by rw [Matrix.mul_one, Matrix.mul_assoc]
        _ = Φ * (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [Matrix.nonsing_inv_mul _ hMu]
        _ = Φ := Matrix.mul_one _
    rw [h1]
  rw [hleft, tdRHS_simpl]
  have h2 : (L_mat * Φ * A⁻¹ * M - Φ) * A⁻¹ᵀ = -((Φ - L_mat * Φ * A⁻¹ * M) * A⁻¹ᵀ) := by
    rw [← Matrix.neg_mul, neg_sub]
  rw [h2, smul_neg, neg_smul, neg_neg]

abbrev EntryDeriv (Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ) (dΦ : Matrix (Fin 3) (Fin 2) ℝ) (t : ℝ) :
    Prop :=
  HasDerivAt (fun s i j => Φ s i j) (fun i j => dΦ i j) t

lemma entryDeriv_iff (Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ) (dΦ : Matrix (Fin 3) (Fin 2) ℝ) (t : ℝ) :
    EntryDeriv Φ dΦ t ↔ ∀ i j, HasDerivAt (fun s => Φ s i j) (dΦ i j) t := by
  rw [EntryDeriv, hasDerivAt_pi]
  constructor
  · intro h i j
    exact (hasDerivAt_pi.mp (h i)) j
  · intro h i
    exact hasDerivAt_pi.mpr (h i)

lemma hasDerivAt_gram_entry {Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ} {dΦ : Matrix (Fin 3) (Fin 2) ℝ}
    {t : ℝ} (hd : EntryDeriv Φ dΦ t) (a b : Fin 2) :
    HasDerivAt (fun s => ((Φ s)ᵀ * Φ s) a b) ((dΦᵀ * Φ t + (Φ t)ᵀ * dΦ) a b) t := by
  have hent := (entryDeriv_iff Φ dΦ t).mp hd
  have hsum : HasDerivAt (fun s => ∑ k : Fin 3, Φ s k a * Φ s k b)
      (∑ k : Fin 3, (dΦ k a * Φ t k b + Φ t k a * dΦ k b)) t := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (hent k a).mul (hent k b)
  convert hsum using 1
  simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

lemma hasDerivAt_gram_zero {Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ} {t : ℝ}
    (hA : IsUnit ((Φ t)ᵀ * Xi_mat * L_mat * Φ t).det)
    (hd : EntryDeriv Φ (tdRHS (Φ t)) t) (a b : Fin 2) :
    HasDerivAt (fun s => ((Φ s)ᵀ * Φ s) a b) 0 t := by
  have h := hasDerivAt_gram_entry hd a b
  have h0 : (Φ t)ᵀ * tdRHS (Φ t) = 0 := transpose_mul_tdRHS hA
  have h0t : (tdRHS (Φ t))ᵀ * Φ t = 0 := by
    have := congrArg Matrix.transpose h0
    simpa [Matrix.transpose_mul] using this
  rw [h0, h0t, add_zero, Matrix.zero_apply] at h
  exact h

lemma gram_conserved_on_Icc {Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ} {a b : ℝ}
    (hA : ∀ t ∈ Set.Icc a b, IsUnit ((Φ t)ᵀ * Xi_mat * L_mat * Φ t).det)
    (hd : ∀ t ∈ Set.Icc a b, EntryDeriv Φ (tdRHS (Φ t)) t)
    {t0 t : ℝ} (ht0 : t0 ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    (Φ t)ᵀ * Φ t = (Φ t0)ᵀ * Φ t0 := by
  ext i j
  let g : ℝ → ℝ := fun s => ((Φ s)ᵀ * Φ s) i j
  have hdg : ∀ x ∈ Set.Icc a b, HasDerivAt g 0 x :=
    fun x hx => hasDerivAt_gram_zero (hA x hx) (hd x hx) i j
  have hconst : ∀ p q : ℝ, p ∈ Set.Icc a b → q ∈ Set.Icc a b → p < q → g q = g p := by
    intro p q hp hq hpq
    have hcont : ContinuousOn g (Set.Icc p q) := fun x hx =>
      (hdg x ⟨hp.1.trans hx.1, hx.2.trans hq.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo p q, HasDerivAt g 0 x := fun x hx =>
      hdg x ⟨hp.1.trans hx.1.le, hx.2.le.trans hq.2⟩
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hpq hcont hdiff
    have hsub : g q - g p = 0 := by
      have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
      exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith
  rcases lt_trichotomy t t0 with hlt | rfl | hgt
  · exact (hconst t t0 ht ht0 hlt).symm
  · rfl
  · exact hconst t0 t ht0 ht hgt

lemma gram_conserved_Ici {Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ}
    (hsol : ∀ t ≥ 0, FullColRank (Φ t) ∧ EntryDeriv Φ (tdRHS (Φ t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    (Φ t)ᵀ * Φ t = (Φ 0)ᵀ * Φ 0 := by
  exact gram_conserved_on_Icc
    (fun s hs => assumption1_holds (hsol s hs.1).1)
    (fun s hs => (hsol s hs.1).2)
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩

lemma hasDerivAt_gram_det_zero {Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ} {t : ℝ}
    (hA : IsUnit ((Φ t)ᵀ * Xi_mat * L_mat * Φ t).det)
    (hd : EntryDeriv Φ (tdRHS (Φ t)) t) :
    HasDerivAt (fun s => ((Φ s)ᵀ * Φ s).det) 0 t := by
  have hg := hasDerivAt_gram_zero hA hd
  have hdet : (fun s => ((Φ s)ᵀ * Φ s).det) =
      fun s => ((Φ s)ᵀ * Φ s) 0 0 * ((Φ s)ᵀ * Φ s) 1 1 -
        ((Φ s)ᵀ * Φ s) 0 1 * ((Φ s)ᵀ * Φ s) 1 0 := by
    ext s
    exact Matrix.det_fin_two _
  rw [hdet]
  have h1 := ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  simpa using h1

lemma exists_hasDerivAt_unitNormal {Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ} {t : ℝ}
    (hΦ : FullColRank (Φ t)) (hd : EntryDeriv Φ (tdRHS (Φ t)) t) :
    ∃ du : Fin 3 → ℝ, ∀ i, HasDerivAt (fun s => unitNormal (Φ s) i) (du i) t := by
  have hdet_pos : 0 < ((Φ t)ᵀ * Φ t).det := gram_det_pos_of_fullColRank hΦ
  have hdet_d : HasDerivAt (fun s => ((Φ s)ᵀ * Φ s).det) 0 t :=
    hasDerivAt_gram_det_zero (assumption1_holds hΦ) hd
  have hsqrt_d : HasDerivAt (fun s => Real.sqrt ((Φ s)ᵀ * Φ s).det) 0 t := by
    have hcomp := (Real.hasDerivAt_sqrt (ne_of_gt hdet_pos)).comp t hdet_d
    simpa using hcomp
  have hinv_d : HasDerivAt (fun s => (Real.sqrt ((Φ s)ᵀ * Φ s).det)⁻¹) 0 t := by
    have hne : Real.sqrt ((Φ t)ᵀ * Φ t).det ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdet_pos)
    have hi := hsqrt_d.inv hne
    simpa using hi
  have hent := (entryDeriv_iff Φ (tdRHS (Φ t)) t).mp hd
  have hc0 : HasDerivAt (fun s => crossVec (col0 (Φ s)) (col1 (Φ s)) 0)
      ((tdRHS (Φ t) 1 0 * Φ t 2 1 + Φ t 1 0 * tdRHS (Φ t) 2 1) -
       (tdRHS (Φ t) 2 0 * Φ t 1 1 + Φ t 2 0 * tdRHS (Φ t) 1 1)) t := by
    simpa [crossVec, col0, col1] using
      ((hent 1 0).mul (hent 2 1)).sub ((hent 2 0).mul (hent 1 1))
  have hc1 : HasDerivAt (fun s => crossVec (col0 (Φ s)) (col1 (Φ s)) 1)
      ((tdRHS (Φ t) 2 0 * Φ t 0 1 + Φ t 2 0 * tdRHS (Φ t) 0 1) -
       (tdRHS (Φ t) 0 0 * Φ t 2 1 + Φ t 0 0 * tdRHS (Φ t) 2 1)) t := by
    simpa [crossVec, col0, col1] using
      ((hent 2 0).mul (hent 0 1)).sub ((hent 0 0).mul (hent 2 1))
  have hc2 : HasDerivAt (fun s => crossVec (col0 (Φ s)) (col1 (Φ s)) 2)
      ((tdRHS (Φ t) 0 0 * Φ t 1 1 + Φ t 0 0 * tdRHS (Φ t) 1 1) -
       (tdRHS (Φ t) 1 0 * Φ t 0 1 + Φ t 1 0 * tdRHS (Φ t) 0 1)) t := by
    simpa [crossVec, col0, col1] using
      ((hent 0 0).mul (hent 1 1)).sub ((hent 1 0).mul (hent 0 1))
  refine ⟨fun i => (Real.sqrt ((Φ t)ᵀ * Φ t).det)⁻¹ *
    ![((tdRHS (Φ t) 1 0 * Φ t 2 1 + Φ t 1 0 * tdRHS (Φ t) 2 1) -
       (tdRHS (Φ t) 2 0 * Φ t 1 1 + Φ t 2 0 * tdRHS (Φ t) 1 1)),
      ((tdRHS (Φ t) 2 0 * Φ t 0 1 + Φ t 2 0 * tdRHS (Φ t) 0 1) -
       (tdRHS (Φ t) 0 0 * Φ t 2 1 + Φ t 0 0 * tdRHS (Φ t) 2 1)),
      ((tdRHS (Φ t) 0 0 * Φ t 1 1 + Φ t 0 0 * tdRHS (Φ t) 1 1) -
       (tdRHS (Φ t) 1 0 * Φ t 0 1 + Φ t 1 0 * tdRHS (Φ t) 0 1))] i, ?_⟩
  intro i
  fin_cases i
  · simpa [unitNormal] using hinv_d.mul hc0
  · simpa [unitNormal] using hinv_d.mul hc1
  · simpa [unitNormal] using hinv_d.mul hc2

lemma hasDerivAt_unitNormal_eq {Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ} {t : ℝ}
    (hΦ : FullColRank (Φ t)) (hd : EntryDeriv Φ (tdRHS (Φ t)) t) :
    let Φ0 := Φ t
    let M0 := Φ0ᵀ * Φ0
    let A0 := Φ0ᵀ * L_mat * Φ0
    let u0 := unitNormal Φ0
    HasDerivAt (fun s => unitNormal (Φ s))
      ((2 / 3 : ℝ) • (Φ0 * M0⁻¹ * A0⁻¹ * M0 * A0⁻¹ᵀ * Φ0ᵀ * L_matᵀ).mulVec u0) t := by
  intro Φ0 M0 A0 u0
  obtain ⟨du, hdu⟩ := exists_hasDerivAt_unitNormal hΦ hd
  have hdet_pos : 0 < M0.det := gram_det_pos_of_fullColRank hΦ
  have hdet_cont : ContinuousAt (fun s => ((Φ s)ᵀ * Φ s).det) t :=
    (hasDerivAt_gram_det_zero (assumption1_holds hΦ) hd).continuousAt
  have hev_pos : ∀ᶠ s in nhds t, 0 < ((Φ s)ᵀ * Φ s).det :=
    hdet_cont.eventually (Ioi_mem_nhds hdet_pos)
  have hev_dot : (fun s => dotProduct (unitNormal (Φ s)) (unitNormal (Φ s))) =ᶠ[nhds t]
      (fun _ => (1 : ℝ)) := by
    filter_upwards [hev_pos] with s hs
    exact unitNormal_dot_self (fullColRank_of_gram_det_ne_zero (ne_of_gt hs))
  have hdot_d0 : HasDerivAt (fun s => dotProduct (unitNormal (Φ s)) (unitNormal (Φ s))) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev_dot
  have hdot_d1 : HasDerivAt (fun s => dotProduct (unitNormal (Φ s)) (unitNormal (Φ s)))
      (2 * dotProduct u0 du) t := by
    have hsum : HasDerivAt (fun s => ∑ i : Fin 3, unitNormal (Φ s) i * unitNormal (Φ s) i)
        (∑ i : Fin 3, (du i * u0 i + u0 i * du i)) t :=
      HasDerivAt.fun_sum fun i _ => (hdu i).mul (hdu i)
    convert hsum using 1
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have hu_du : dotProduct u0 du = 0 := by
    have := hdot_d0.unique hdot_d1
    linarith
  have hent := (entryDeriv_iff Φ (tdRHS Φ0) t).mp hd
  have hΦ_du : Φ0ᵀ.mulVec du = -(tdRHS Φ0)ᵀ.mulVec u0 := by
    ext j
    have hzero : (fun s => ((Φ s)ᵀ.mulVec (unitNormal (Φ s))) j) = fun _ => (0 : ℝ) := by
      ext s
      simp [transpose_mulVec_unitNormal]
    have hd0 : HasDerivAt (fun s => ((Φ s)ᵀ.mulVec (unitNormal (Φ s))) j) 0 t := by
      rw [hzero]
      exact hasDerivAt_const t 0
    have hd1 : HasDerivAt (fun s => ((Φ s)ᵀ.mulVec (unitNormal (Φ s))) j)
        (((tdRHS Φ0)ᵀ.mulVec u0 + Φ0ᵀ.mulVec du) j) t := by
      have hsum : HasDerivAt (fun s => ∑ i : Fin 3, Φ s i j * unitNormal (Φ s) i)
          (∑ i : Fin 3, (tdRHS Φ0 i j * u0 i + Φ0 i j * du i)) t :=
        HasDerivAt.fun_sum fun i _ => (hent i j).mul (hdu i)
      convert hsum using 1
      simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
    have heq := hd0.unique hd1
    simp only [Pi.add_apply, Pi.neg_apply] at heq ⊢
    linarith
  have hrhs_u : -(tdRHS Φ0)ᵀ.mulVec u0 =
      (2 / 3 : ℝ) • (A0⁻¹ * M0 * A0⁻¹ᵀ * Φ0ᵀ * L_matᵀ).mulVec u0 := by
    have hform := tdRHS_orthProj_form hΦ
    rw [orthProj_eq_one_sub_vecMulVec hΦ, sub_sub_cancel] at hform
    have htform : (tdRHS Φ0)ᵀ = -(2 / 3 : ℝ) •
        (A0⁻¹ * M0 * A0⁻¹ᵀ * Φ0ᵀ * L_matᵀ * Matrix.vecMulVec u0 u0) := by
      rw [hform, Matrix.transpose_smul]
      congr 1
      have hvt : (Matrix.vecMulVec u0 u0)ᵀ = Matrix.vecMulVec u0 u0 := by
        ext i j
        simp [Matrix.vecMulVec_apply, mul_comm]
      calc (Matrix.vecMulVec u0 u0 * L_mat * Φ0 * A0⁻¹ * M0 * A0⁻¹ᵀ)ᵀ
          = A0⁻¹ * (M0ᵀ * (A0⁻¹ᵀ * (Φ0ᵀ * (L_matᵀ * (Matrix.vecMulVec u0 u0)ᵀ)))) := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = A0⁻¹ * M0 * A0⁻¹ᵀ * Φ0ᵀ * L_matᵀ * Matrix.vecMulVec u0 u0 := by
              have hMt : M0ᵀ = M0 := by simp [M0, Matrix.transpose_mul]
              rw [hMt, hvt]
              simp [Matrix.mul_assoc]
    rw [htform, Matrix.smul_mulVec, neg_smul, neg_neg,
      ← Matrix.mulVec_mulVec, mulVec_vecMulVec_eq, unitNormal_dot_self hΦ, one_smul]
  have hdu_eq : du = (2 / 3 : ℝ) • (Φ0 * M0⁻¹ * A0⁻¹ * M0 * A0⁻¹ᵀ * Φ0ᵀ * L_matᵀ).mulVec u0 := by
    have hproj_du : (orthProj Φ0).mulVec du = du := by
      rw [orthProj_eq_one_sub_vecMulVec hΦ, Matrix.sub_mulVec, Matrix.one_mulVec,
        mulVec_vecMulVec_eq, hu_du, zero_smul, sub_zero]
    calc du = (orthProj Φ0).mulVec du := hproj_du.symm
      _ = (Φ0 * M0⁻¹).mulVec (Φ0ᵀ.mulVec du) := by
          rw [orthProj, Matrix.mulVec_mulVec]
      _ = (Φ0 * M0⁻¹).mulVec ((2 / 3 : ℝ) • (A0⁻¹ * M0 * A0⁻¹ᵀ * Φ0ᵀ * L_matᵀ).mulVec u0) := by
          rw [hΦ_du, hrhs_u]
      _ = (2 / 3 : ℝ) • (Φ0 * M0⁻¹ * A0⁻¹ * M0 * A0⁻¹ᵀ * Φ0ᵀ * L_matᵀ).mulVec u0 := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          simp [Matrix.mul_assoc]
  rw [← hdu_eq]
  exact hasDerivAt_pi.mpr hdu

-- Block decomposition identities for Lemma 3.

lemma u3_eq_topBlock_det_div (Φ : Matrix (Fin 3) (Fin 2) ℝ) :
    unitNormal Φ 2 = (Real.sqrt (Φᵀ * Φ).det)⁻¹ * (topBlock Φ).det := by
  have hd : (topBlock Φ).det = Φ 0 0 * Φ 1 1 - Φ 0 1 * Φ 1 0 := by
    rw [Matrix.det_fin_two]
    simp [topBlock]
  rw [hd]
  change (Real.sqrt (Φᵀ * Φ).det)⁻¹ * (Φ 0 0 * Φ 1 1 - Φ 1 0 * Φ 0 1) =
    (Real.sqrt (Φᵀ * Φ).det)⁻¹ * (Φ 0 0 * Φ 1 1 - Φ 0 1 * Φ 1 0)
  ring

lemma topBlock_det_pos_of_u3_pos {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hΦ : FullColRank Φ) (hu3 : 0 < unitNormal Φ 2) :
    0 < (topBlock Φ).det := by
  have hdet_pos : 0 < (Φᵀ * Φ).det := gram_det_pos_of_fullColRank hΦ
  have hsqrt_pos : 0 < Real.sqrt (Φᵀ * Φ).det := Real.sqrt_pos.mpr hdet_pos
  rw [u3_eq_topBlock_det_div] at hu3
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hsqrt_pos)).mp hu3

lemma u3FromX_eq_u3 {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hΦ : FullColRank Φ) (hu3 : 0 < unitNormal Φ 2) :
    u3FromX (xVec Φ) = unitNormal Φ 2 := by
  have h1 := unitNormal_dot_self hΦ
  have hsq : 1 - (xVec Φ 0 ^ 2 + xVec Φ 1 ^ 2) = (unitNormal Φ 2) ^ 2 := by
    simp only [xVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [dotProduct, Fin.sum_univ_three] at h1
    linarith
  rw [u3FromX, hsq, Real.sqrt_sq hu3.le]

lemma botRow_eq_neg_div_u3_mul {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hu3 : unitNormal Φ 2 ≠ 0) :
    botRow Φ = -(1 / unitNormal Φ 2) • (topBlock Φ)ᵀ.mulVec (xVec Φ) := by
  have h0 := transpose_mulVec_unitNormal Φ
  ext j
  have hj := congrFun h0 j
  fin_cases j <;>
    (simp [botRow, topBlock, xVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three] at hj ⊢;
     field_simp [hu3];
     linarith)

lemma topBlock_gram_inv_topBlock_transpose {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ) :
    topBlock Φ * (Φᵀ * Φ)⁻¹ * (topBlock Φ)ᵀ = 1 - Matrix.vecMulVec (xVec Φ) (xVec Φ) := by
  have hproj := orthProj_eq_one_sub_vecMulVec hΦ
  ext i j
  have hij := congrFun (congrFun hproj ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
  fin_cases i <;> fin_cases j <;>
    (simp [orthProj, topBlock, xVec, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two] at hij ⊢;
     linarith)

lemma one_sub_xx_mul_E2 {x : Fin 2 → ℝ} (hu3 : u3FromX x ≠ 0)
    (hx_lt : x 0 ^ 2 + x 1 ^ 2 < 1) :
    (1 - Matrix.vecMulVec x x) * E2Mat x = 1 := by
  have hsq : (u3FromX x) ^ 2 = 1 - (x 0 ^ 2 + x 1 ^ 2) := Real.sq_sqrt (by linarith)
  have hdot : dotProduct x x = x 0 ^ 2 + x 1 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_two, sq]
  rw [E2Mat, mul_add, mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
    vecMulVec_mul_vecMulVec, hdot]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  have hu3_sq : (u3FromX x) ^ 2 ≠ 0 := pow_ne_zero 2 hu3
  by_cases hij : i = j <;>
    (simp [hij]; field_simp [hu3_sq]; rw [hsq]; ring)

lemma topBlock_inv_transpose_gram_inv {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hΦ : FullColRank Φ) (hu3 : 0 < unitNormal Φ 2) :
    ((topBlock Φ)⁻¹)ᵀ * (Φᵀ * Φ) * (topBlock Φ)⁻¹ = E2Mat (xVec Φ) := by
  have hBu : IsUnit (topBlock Φ).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (topBlock_det_pos_of_u3_pos hΦ hu3))
  have hBtu : IsUnit ((topBlock Φ)ᵀ).det := by rwa [Matrix.det_transpose]
  have hMu : IsUnit (Φᵀ * Φ).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (gram_det_pos_of_fullColRank hΦ))
  have h1 := topBlock_gram_inv_topBlock_transpose hΦ
  have hu3_eq := u3FromX_eq_u3 hΦ hu3
  have hx_lt : xVec Φ 0 ^ 2 + xVec Φ 1 ^ 2 < 1 := by
    have hd := unitNormal_dot_self hΦ
    simp only [dotProduct, Fin.sum_univ_three] at hd
    simp only [xVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_pos_of_pos hu3]
  have hE2 := one_sub_xx_mul_E2 (by rw [hu3_eq]; exact ne_of_gt hu3) hx_lt
  set B := topBlock Φ
  set M := Φᵀ * Φ
  have hprod : (B * M⁻¹ * Bᵀ) * (B⁻¹ᵀ * M * B⁻¹) = 1 := by
    have hBBt : Bᵀ * B⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hBu, Matrix.transpose_one]
    calc (B * M⁻¹ * Bᵀ) * (B⁻¹ᵀ * M * B⁻¹)
        = B * M⁻¹ * (Bᵀ * B⁻¹ᵀ) * M * B⁻¹ := by simp [Matrix.mul_assoc]
      _ = B * M⁻¹ * 1 * M * B⁻¹ := by rw [hBBt]
      _ = B * (M⁻¹ * M) * B⁻¹ := by simp [Matrix.mul_assoc]
      _ = B * 1 * B⁻¹ := by rw [Matrix.nonsing_inv_mul _ hMu]
      _ = B * B⁻¹ := by rw [Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ hBu
  have hE2_left : E2Mat (xVec Φ) * (1 - Matrix.vecMulVec (xVec Φ) (xVec Φ)) = 1 := by
    have hsym : ((1 - Matrix.vecMulVec (xVec Φ) (xVec Φ)) * E2Mat (xVec Φ))ᵀ = 1ᵀ :=
      congrArg Matrix.transpose hE2
    have hE2t : (E2Mat (xVec Φ))ᵀ = E2Mat (xVec Φ) := by
      ext i j
      simp [E2Mat, Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
    have h1t : (1 - Matrix.vecMulVec (xVec Φ) (xVec Φ))ᵀ = 1 - Matrix.vecMulVec (xVec Φ) (xVec Φ) := by
      ext i j
      simp [Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
    rwa [Matrix.transpose_mul, hE2t, h1t, Matrix.transpose_one] at hsym
  calc B⁻¹ᵀ * M * B⁻¹ = 1 * (B⁻¹ᵀ * M * B⁻¹) := (Matrix.one_mul _).symm
    _ = (E2Mat (xVec Φ) * (1 - Matrix.vecMulVec (xVec Φ) (xVec Φ))) * (B⁻¹ᵀ * M * B⁻¹) := by
        rw [hE2_left]
    _ = E2Mat (xVec Φ) * ((B * M⁻¹ * Bᵀ) * (B⁻¹ᵀ * M * B⁻¹)) := by
        rw [← h1, Matrix.mul_assoc]
    _ = E2Mat (xVec Φ) * 1 := by rw [hprod]
    _ = E2Mat (xVec Φ) := Matrix.mul_one _

lemma gram_L_eq_block {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hΦ : FullColRank Φ) (hu3 : 0 < unitNormal Φ 2) :
    Φᵀ * L_mat * Φ = (topBlock Φ)ᵀ * Ltilde (xVec Φ) * topBlock Φ := by
  have hu3_ne : unitNormal Φ 2 ≠ 0 := ne_of_gt hu3
  have hu3_eq := u3FromX_eq_u3 hΦ hu3
  have hbot := botRow_eq_neg_div_u3_mul hu3_ne
  have hΦ20 : Φ 2 0 = -(1 / unitNormal Φ 2) * (Φ 0 0 * xVec Φ 0 + Φ 1 0 * xVec Φ 1) := by
    have := congrFun hbot 0
    simpa [botRow, topBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hΦ21 : Φ 2 1 = -(1 / unitNormal Φ 2) * (Φ 0 1 * xVec Φ 0 + Φ 1 1 * xVec Φ 1) := by
    have := congrFun hbot 1
    simpa [botRow, topBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  ext i j
  rw [L_mat_eq, Ltilde, hu3_eq]
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Matrix.vecMulVec_apply, topBlock, L11, L12, mu1, Fin.sum_univ_two,
      Fin.sum_univ_three, hΦ20, hΦ21];
     field_simp [hu3_ne];
     ring)

lemma Ltilde_det_isUnit {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hΦ : FullColRank Φ) (hu3 : 0 < unitNormal Φ 2) :
    IsUnit (Ltilde (xVec Φ)).det := by
  have hAu : IsUnit (Φᵀ * L_mat * Φ).det := isUnit_iff_ne_zero.mpr (det_mul_mul_L_ne_zero hΦ)
  rw [gram_L_eq_block hΦ hu3, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hAu
  rw [isUnit_iff_ne_zero] at hAu ⊢
  intro h0
  apply hAu
  rw [h0, mul_zero, zero_mul]

lemma transpose_mulVec_L_transpose_u {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hΦ : FullColRank Φ) (hu3 : 0 < unitNormal Φ 2) :
    Φᵀ.mulVec (L_matᵀ.mulVec (unitNormal Φ)) = (topBlock Φ)ᵀ.mulVec (fVec (xVec Φ)) := by
  have hu3_ne : unitNormal Φ 2 ≠ 0 := ne_of_gt hu3
  have hu3_eq := u3FromX_eq_u3 hΦ hu3
  have hbot := botRow_eq_neg_div_u3_mul hu3_ne
  have hΦ20 : Φ 2 0 = -(1 / unitNormal Φ 2) * (Φ 0 0 * xVec Φ 0 + Φ 1 0 * xVec Φ 1) := by
    have := congrFun hbot 0
    simpa [botRow, topBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hΦ21 : Φ 2 1 = -(1 / unitNormal Φ 2) * (Φ 0 1 * xVec Φ 0 + Φ 1 1 * xVec Φ 1) := by
    have := congrFun hbot 1
    simpa [botRow, topBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hx0 : xVec Φ 0 = unitNormal Φ 0 := rfl
  have hx1 : xVec Φ 1 = unitNormal Φ 1 := rfl
  ext j
  rw [L_mat_eq, fVec, hu3_eq, G0_mat]
  fin_cases j <;>
    (simp [Matrix.mulVec, dotProduct, topBlock, L11, L12, mu1, Fin.sum_univ_two,
      Fin.sum_univ_three, hΦ20, hΦ21, hx0, hx1];
     field_simp [hu3_ne];
     ring)

lemma hasDerivAt_xVec_exact {Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ} {t : ℝ}
    (hΦ : FullColRank (Φ t)) (hd : EntryDeriv Φ (tdRHS (Φ t)) t)
    (hu3 : 0 < unitNormal (Φ t) 2) :
    HasDerivAt (fun s => xVec (Φ s))
      ((2 / 3 : ℝ) •
        (E1Mat (Φ t) * (Ltilde (xVec (Φ t)))⁻¹ * E2Mat (xVec (Φ t)) *
          ((Ltilde (xVec (Φ t)))⁻¹)ᵀ).mulVec (fVec (xVec (Φ t)))) t := by
  set Φ0 := Φ t
  set M0 := Φ0ᵀ * Φ0
  set A0 := Φ0ᵀ * L_mat * Φ0
  set B := topBlock Φ0
  set x := xVec Φ0
  set Lt := Ltilde x
  have hdu := hasDerivAt_unitNormal_eq hΦ hd
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (ne_of_gt (topBlock_det_pos_of_u3_pos hΦ hu3))
  have hBtu : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  have hLtu : IsUnit Lt.det := Ltilde_det_isUnit hΦ hu3
  have hAu : IsUnit A0.det := isUnit_iff_ne_zero.mpr (det_mul_mul_L_ne_zero hΦ)
  have hA_fac : A0 = Bᵀ * Lt * B := gram_L_eq_block hΦ hu3
  have hA_inv : A0⁻¹ = B⁻¹ * Lt⁻¹ * B⁻¹ᵀ := by
    have hmul : A0 * (B⁻¹ * Lt⁻¹ * B⁻¹ᵀ) = 1 := by
      have hB_inv_t : Bᵀ * B⁻¹ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hBu, Matrix.transpose_one]
      calc A0 * (B⁻¹ * Lt⁻¹ * B⁻¹ᵀ)
          = Bᵀ * Lt * (B * B⁻¹) * Lt⁻¹ * B⁻¹ᵀ := by rw [hA_fac]; simp [Matrix.mul_assoc]
        _ = Bᵀ * (Lt * Lt⁻¹) * B⁻¹ᵀ := by rw [Matrix.mul_nonsing_inv _ hBu, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = Bᵀ * B⁻¹ᵀ := by rw [Matrix.mul_nonsing_inv _ hLtu, Matrix.mul_one]
        _ = 1 := hB_inv_t
    calc A0⁻¹ = A0⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A0⁻¹ * (A0 * (B⁻¹ * Lt⁻¹ * B⁻¹ᵀ)) := by rw [hmul]
      _ = (A0⁻¹ * A0) * (B⁻¹ * Lt⁻¹ * B⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 * (B⁻¹ * Lt⁻¹ * B⁻¹ᵀ) := by rw [Matrix.nonsing_inv_mul _ hAu]
      _ = B⁻¹ * Lt⁻¹ * B⁻¹ᵀ := Matrix.one_mul _
  have hA_inv_t : A0⁻¹ᵀ = B⁻¹ * Lt⁻¹ᵀ * B⁻¹ᵀ := by
    rw [hA_inv]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have htop_mul : ∀ w : Fin 2 → ℝ,
      ![(Φ0.mulVec w) 0, (Φ0.mulVec w) 1] = B.mulVec w := by
    intro w
    ext i
    fin_cases i <;> simp [B, topBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hE2 : B⁻¹ᵀ * M0 * B⁻¹ = E2Mat x := topBlock_inv_transpose_gram_inv hΦ hu3
  have hf : Φ0ᵀ.mulVec (L_matᵀ.mulVec (unitNormal Φ0)) = Bᵀ.mulVec (fVec x) :=
    transpose_mulVec_L_transpose_u hΦ hu3
  have hvec_eq :
      ![((2 / 3 : ℝ) • (Φ0 * M0⁻¹ * A0⁻¹ * M0 * A0⁻¹ᵀ * Φ0ᵀ * L_matᵀ).mulVec (unitNormal Φ0)) 0,
        ((2 / 3 : ℝ) • (Φ0 * M0⁻¹ * A0⁻¹ * M0 * A0⁻¹ᵀ * Φ0ᵀ * L_matᵀ).mulVec (unitNormal Φ0)) 1] =
      (2 / 3 : ℝ) • (E1Mat Φ0 * Lt⁻¹ * E2Mat x * Lt⁻¹ᵀ).mulVec (fVec x) := by
    have hstep1 :
        (Φ0 * M0⁻¹ * A0⁻¹ * M0 * A0⁻¹ᵀ * Φ0ᵀ * L_matᵀ).mulVec (unitNormal Φ0) =
        Φ0.mulVec ((M0⁻¹ * A0⁻¹ * M0 * A0⁻¹ᵀ).mulVec (Bᵀ.mulVec (fVec x))) := by
      rw [← hf]
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hstep1]
    have htop2 := htop_mul ((M0⁻¹ * A0⁻¹ * M0 * A0⁻¹ᵀ).mulVec (Bᵀ.mulVec (fVec x)))
    have hsm : ![(2 / 3 : ℝ) * (Φ0.mulVec ((M0⁻¹ * A0⁻¹ * M0 * A0⁻¹ᵀ).mulVec (Bᵀ.mulVec (fVec x)))) 0,
        (2 / 3 : ℝ) * (Φ0.mulVec ((M0⁻¹ * A0⁻¹ * M0 * A0⁻¹ᵀ).mulVec (Bᵀ.mulVec (fVec x)))) 1] =
        (2 / 3 : ℝ) • B.mulVec ((M0⁻¹ * A0⁻¹ * M0 * A0⁻¹ᵀ).mulVec (Bᵀ.mulVec (fVec x))) := by
      rw [← htop2]
      ext i
      fin_cases i <;> simp
    change ![(2 / 3 : ℝ) * (Φ0.mulVec ((M0⁻¹ * A0⁻¹ * M0 * A0⁻¹ᵀ).mulVec (Bᵀ.mulVec (fVec x)))) 0,
        (2 / 3 : ℝ) * (Φ0.mulVec ((M0⁻¹ * A0⁻¹ * M0 * A0⁻¹ᵀ).mulVec (Bᵀ.mulVec (fVec x)))) 1] = _
    rw [hsm]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA_inv_t, hA_inv]
    have hBB : B⁻¹ᵀ * Bᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hBu, Matrix.transpose_one]
    have hmat : B * (M0⁻¹ * (B⁻¹ * Lt⁻¹ * B⁻¹ᵀ) * M0 * (B⁻¹ * Lt⁻¹ᵀ * B⁻¹ᵀ)) * Bᵀ =
        E1Mat Φ0 * Lt⁻¹ * E2Mat x * Lt⁻¹ᵀ := by
      calc B * (M0⁻¹ * (B⁻¹ * Lt⁻¹ * B⁻¹ᵀ) * M0 * (B⁻¹ * Lt⁻¹ᵀ * B⁻¹ᵀ)) * Bᵀ
          = (B * M0⁻¹ * B⁻¹) * Lt⁻¹ * (B⁻¹ᵀ * M0 * B⁻¹) * Lt⁻¹ᵀ * (B⁻¹ᵀ * Bᵀ) := by
              simp [Matrix.mul_assoc]
        _ = E1Mat Φ0 * Lt⁻¹ * E2Mat x * Lt⁻¹ᵀ * 1 := by rw [hE2, hBB]; rfl
        _ = E1Mat Φ0 * Lt⁻¹ * E2Mat x * Lt⁻¹ᵀ := Matrix.mul_one _
    rw [hmat]
  rw [← hvec_eq]
  rw [hasDerivAt_pi]
  intro i
  have hpi := hasDerivAt_pi.mp hdu
  fin_cases i
  · exact hpi 0
  · exact hpi 1

-- Section 5: Quadratic SOS bounds (Lemma 4) and Lyapunov contraction (Lemma 5).

lemma lyapV_eq_quad {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ) :
    lyapV Φ = dotProduct (xVec Φ) (K_mat.mulVec (xVec Φ)) := by
  rw [lyapV, orthProj_eq_one_sub_vecMulVec hΦ, sub_sub_cancel]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, K_tilde, K_mat,
    xVec, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

lemma K_sos_lower (x : Fin 2 → ℝ) :
    (1 / 3 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤ dotProduct x (K_mat.mulVec x) := by
  have h : dotProduct x (K_mat.mulVec x) - (1 / 3 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) =
      (1 / 51 : ℝ) * ((17 * x 0 - 9 * x 1) ^ 2 + 4 * x 1 ^ 2) := by
    simp [K_mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  nlinarith [sq_nonneg (17 * x 0 - 9 * x 1), sq_nonneg (x 1)]

lemma K_sos_upper (x : Fin 2 → ℝ) :
    dotProduct x (K_mat.mulVec x) ≤ 8 * (x 0 ^ 2 + x 1 ^ 2) := by
  have h : 8 * (x 0 ^ 2 + x 1 ^ 2) - dotProduct x (K_mat.mulVec x) =
      2 * (x 0 + 3 / 2 * x 1) ^ 2 + 3 / 2 * x 1 ^ 2 := by
    simp [K_mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  nlinarith [sq_nonneg (x 0 + 3 / 2 * x 1), sq_nonneg (x 1)]

lemma L11_mul_L11_inv : L11 * L11_inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, L11, L11_inv, Fin.sum_univ_two]

lemma L11_inv_mul_L11 : L11_inv * L11 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, L11, L11_inv, Fin.sum_univ_two]

lemma G0_mat_eq : G0_mat = ![![4 / 5, 0], ![-4 / 5, 1 / 25]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [G0_mat, L11, mu1]

lemma AVT_mat_eq : AVT_mat = ![![-64 / 45, 5 / 9], ![-25 / 9, 25 / 36]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [AVT_mat, L11_inv, G0_mat_eq, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)

lemma Q_lyap_eq : Q_lyap = ![![2 / 5, 7 / 180], ![7 / 180, 5 / 9]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Q_lyap, K_mat, AVT_mat_eq, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)

lemma Q_lyap_sos (x : Fin 2 → ℝ) :
    (13 / 36 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤ dotProduct x (Q_lyap.mulVec x) := by
  have h : dotProduct x (Q_lyap.mulVec x) - (13 / 36 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) =
      (7 / 180 : ℝ) * (x 0 + x 1) ^ 2 + (7 / 45 : ℝ) * x 1 ^ 2 := by
    rw [Q_lyap_eq]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]

-- 2D Euclidean vector norm and operator norm helpers.

def vecNorm2 (x : Fin 2 → ℝ) : ℝ := Real.sqrt (dotProduct x x)

def opNorm2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ‖eucCLM A‖

lemma vecNorm2_nonneg (x : Fin 2 → ℝ) : 0 ≤ vecNorm2 x := Real.sqrt_nonneg _

lemma vecNorm2_sq (x : Fin 2 → ℝ) : (vecNorm2 x) ^ 2 = dotProduct x x :=
  Real.sq_sqrt (dotProduct_self_nonneg x)

lemma vecNorm2_sq_coords (x : Fin 2 → ℝ) : (vecNorm2 x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [vecNorm2_sq]
  simp [dotProduct, Fin.sum_univ_two, sq]

lemma vecNorm2_eq_euc (x : Fin 2 → ℝ) : vecNorm2 x = ‖WithLp.toLp 2 x‖ := by
  rw [vecNorm2, euc_norm_eq_sqrt_dot]
  rfl

lemma vecNorm2_xVec (Φ : Matrix (Fin 3) (Fin 2) ℝ) : vecNorm2 (xVec Φ) = xNorm Φ := by
  rw [vecNorm2, xNorm, xNormSq]
  congr 1
  simp [dotProduct, Fin.sum_univ_two, sq]

lemma abs_dotProduct_le_vecNorm2 (a b : Fin 2 → ℝ) :
    |dotProduct a b| ≤ vecNorm2 a * vecNorm2 b := by
  have hcs : (dotProduct a b) ^ 2 ≤ dotProduct a a * dotProduct b b := by
    have hdiff : dotProduct a a * dotProduct b b - (dotProduct a b) ^ 2 =
        (a 0 * b 1 - a 1 * b 0) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two]
      ring
    nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0)]
  have hsq : |dotProduct a b| ^ 2 ≤ (vecNorm2 a * vecNorm2 b) ^ 2 := by
    rw [sq_abs, mul_pow, vecNorm2_sq, vecNorm2_sq]
    exact hcs
  nlinarith [abs_nonneg (dotProduct a b), mul_nonneg (vecNorm2_nonneg a) (vecNorm2_nonneg b)]

lemma vecNorm2_add_le (a b : Fin 2 → ℝ) : vecNorm2 (a + b) ≤ vecNorm2 a + vecNorm2 b := by
  have h1 : vecNorm2 (a + b) = ‖WithLp.toLp 2 a + WithLp.toLp 2 b‖ := by
    rw [vecNorm2_eq_euc]
    rfl
  rw [h1, vecNorm2_eq_euc, vecNorm2_eq_euc]
  exact norm_add_le _ _

lemma vecNorm2_smul (c : ℝ) (x : Fin 2 → ℝ) : vecNorm2 (c • x) = |c| * vecNorm2 x := by
  rw [vecNorm2_eq_euc, vecNorm2_eq_euc]
  change ‖c • WithLp.toLp 2 x‖ = |c| * ‖WithLp.toLp 2 x‖
  rw [norm_smul, Real.norm_eq_abs]

lemma opNorm2_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ opNorm2 A := norm_nonneg _

lemma opNorm2_mulVec_le (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    vecNorm2 (A.mulVec x) ≤ opNorm2 A * vecNorm2 x := by
  rw [vecNorm2_eq_euc, vecNorm2_eq_euc, opNorm2]
  exact ContinuousLinearMap.le_opNorm (eucCLM A) (WithLp.toLp 2 x)

lemma opNorm2_le_of_mulVec {A : Matrix (Fin 2) (Fin 2) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : Fin 2 → ℝ, vecNorm2 (A.mulVec x) ≤ C * vecNorm2 x) :
    opNorm2 A ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  have hv := h (WithLp.ofLp v)
  simpa [vecNorm2_eq_euc, eucCLM_apply_ofLp] using hv

lemma opNorm2_mul_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    opNorm2 (A * B) ≤ opNorm2 A * opNorm2 B := by
  apply opNorm2_le_of_mulVec (mul_nonneg (opNorm2_nonneg A) (opNorm2_nonneg B))
  intro x
  rw [← Matrix.mulVec_mulVec]
  calc vecNorm2 (A.mulVec (B.mulVec x)) ≤ opNorm2 A * vecNorm2 (B.mulVec x) := opNorm2_mulVec_le A _
    _ ≤ opNorm2 A * (opNorm2 B * vecNorm2 x) :=
        mul_le_mul_of_nonneg_left (opNorm2_mulVec_le B x) (opNorm2_nonneg A)
    _ = (opNorm2 A * opNorm2 B) * vecNorm2 x := by ring

lemma opNorm2_add_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    opNorm2 (A + B) ≤ opNorm2 A + opNorm2 B := by
  have heq : eucCLM (A + B) = eucCLM A + eucCLM B := by
    ext v i
    simp [eucCLM]
  rw [opNorm2, opNorm2, opNorm2, heq]
  exact norm_add_le _ _

lemma opNorm2_neg (A : Matrix (Fin 2) (Fin 2) ℝ) : opNorm2 (-A) = opNorm2 A := by
  have heq : eucCLM (-A) = -(eucCLM A) := by
    ext v i
    simp [eucCLM]
  rw [opNorm2, opNorm2, heq, norm_neg]

lemma opNorm2_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    opNorm2 (c • A) = |c| * opNorm2 A := by
  have heq : eucCLM (c • A) = c • eucCLM A := by
    ext v i
    simp [eucCLM]
  rw [opNorm2, opNorm2, heq, norm_smul, Real.norm_eq_abs]

lemma opNorm2_one_le : opNorm2 1 ≤ 1 := by
  apply opNorm2_le_of_mulVec zero_le_one
  intro x
  simp

lemma opNorm2_transpose_le (A : Matrix (Fin 2) (Fin 2) ℝ) : opNorm2 Aᵀ ≤ opNorm2 A := by
  apply opNorm2_le_of_mulVec (opNorm2_nonneg A)
  intro v
  have hsq : (vecNorm2 (Aᵀ.mulVec v)) ^ 2 ≤ (opNorm2 A * vecNorm2 v) * vecNorm2 (Aᵀ.mulVec v) := by
    have hdot : dotProduct (Aᵀ.mulVec v) (Aᵀ.mulVec v) = dotProduct v (A.mulVec (Aᵀ.mulVec v)) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have h1 : dotProduct (Aᵀ.mulVec v) (Aᵀ.mulVec v) ≤
        vecNorm2 v * vecNorm2 (A.mulVec (Aᵀ.mulVec v)) := by
      rw [hdot]
      exact (le_abs_self _).trans (abs_dotProduct_le_vecNorm2 _ _)
    have h2 : vecNorm2 (A.mulVec (Aᵀ.mulVec v)) ≤ opNorm2 A * vecNorm2 (Aᵀ.mulVec v) :=
      opNorm2_mulVec_le A _
    rw [vecNorm2_sq]
    calc dotProduct (Aᵀ.mulVec v) (Aᵀ.mulVec v)
        ≤ vecNorm2 v * vecNorm2 (A.mulVec (Aᵀ.mulVec v)) := h1
      _ ≤ vecNorm2 v * (opNorm2 A * vecNorm2 (Aᵀ.mulVec v)) :=
          mul_le_mul_of_nonneg_left h2 (vecNorm2_nonneg v)
      _ = (opNorm2 A * vecNorm2 v) * vecNorm2 (Aᵀ.mulVec v) := by ring
  by_cases h0 : vecNorm2 (Aᵀ.mulVec v) = 0
  · rw [h0]
    exact mul_nonneg (opNorm2_nonneg A) (vecNorm2_nonneg v)
  · have hpos : 0 < vecNorm2 (Aᵀ.mulVec v) :=
      lt_of_le_of_ne (vecNorm2_nonneg _) (Ne.symm h0)
    nlinarith

lemma opNorm2_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) : opNorm2 Aᵀ = opNorm2 A :=
  le_antisymm (opNorm2_transpose_le A) (by simpa using opNorm2_transpose_le Aᵀ)

lemma opNorm2_le_frob (A : Matrix (Fin 2) (Fin 2) ℝ) : opNorm2 A ≤ frobNorm A := by
  have hf_nonneg : 0 ≤ frobNorm A := Real.sqrt_nonneg _
  have hf_sq : (frobNorm A) ^ 2 = frobSq A := by
    apply Real.sq_sqrt
    simp only [frobSq, Fin.sum_univ_two]
    positivity
  apply opNorm2_le_of_mulVec hf_nonneg
  intro x
  have hsq : (vecNorm2 (A.mulVec x)) ^ 2 ≤ (frobNorm A * vecNorm2 x) ^ 2 := by
    rw [vecNorm2_sq, mul_pow, hf_sq, vecNorm2_sq]
    have hdiff : frobSq A * dotProduct x x - dotProduct (A.mulVec x) (A.mulVec x) =
        (A 0 0 * x 1 - A 0 1 * x 0) ^ 2 + (A 1 0 * x 1 - A 1 1 * x 0) ^ 2 := by
      simp [frobSq, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    nlinarith [sq_nonneg (A 0 0 * x 1 - A 0 1 * x 0), sq_nonneg (A 1 0 * x 1 - A 1 1 * x 0)]
  nlinarith [vecNorm2_nonneg (A.mulVec x), mul_nonneg hf_nonneg (vecNorm2_nonneg x)]

lemma opNorm2_vecMulVec_le (a b : Fin 2 → ℝ) :
    opNorm2 (Matrix.vecMulVec a b) ≤ vecNorm2 a * vecNorm2 b := by
  apply opNorm2_le_of_mulVec (mul_nonneg (vecNorm2_nonneg a) (vecNorm2_nonneg b))
  intro x
  rw [mulVec_vecMulVec_eq, vecNorm2_smul]
  calc |dotProduct b x| * vecNorm2 a
      ≤ (vecNorm2 b * vecNorm2 x) * vecNorm2 a :=
        mul_le_mul_of_nonneg_right (abs_dotProduct_le_vecNorm2 b x) (vecNorm2_nonneg a)
    _ = vecNorm2 a * vecNorm2 b * vecNorm2 x := by ring

lemma opNorm2_le_of_frobSq_le {A : Matrix (Fin 2) (Fin 2) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : frobSq A ≤ C ^ 2) : opNorm2 A ≤ C := by
  calc opNorm2 A ≤ frobNorm A := opNorm2_le_frob A
    _ = Real.sqrt (frobSq A) := rfl
    _ ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt h
    _ = C := Real.sqrt_sq hC

lemma opNorm2_L11_inv : opNorm2 L11_inv ≤ 11 / 2 := by
  apply opNorm2_le_of_frobSq_le (by norm_num)
  simp [frobSq, L11_inv, Fin.sum_univ_two]
  norm_num

lemma opNorm2_G0 : opNorm2 G0_mat ≤ 6 / 5 := by
  apply opNorm2_le_of_frobSq_le (by norm_num)
  rw [G0_mat_eq]
  simp [frobSq, Fin.sum_univ_two]
  norm_num

lemma opNorm2_AVT : opNorm2 AVT_mat ≤ 7 / 2 := by
  apply opNorm2_le_of_frobSq_le (by norm_num)
  rw [AVT_mat_eq]
  simp [frobSq, Fin.sum_univ_two]
  norm_num

lemma opNorm2_K : opNorm2 K_mat ≤ 8 := by
  apply opNorm2_le_of_frobSq_le (by norm_num)
  simp [frobSq, K_mat, Fin.sum_univ_two]
  norm_num

-- Lemma 5: Explicit perturbation bounds and Lyapunov derivative contraction.

lemma u3_bounds_of_xNorm_le {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hΦ : FullColRank Φ) (hu3 : 0 < unitNormal Φ 2) (hx : xNorm Φ ≤ r_c) :
    81 / 100 ≤ (unitNormal Φ 2) ^ 2 ∧ 9 / 10 ≤ unitNormal Φ 2 ∧
      xNorm Φ / unitNormal Φ 2 ≤ 1 / 3600 := by
  have hx_nonneg : 0 ≤ xNorm Φ := Real.sqrt_nonneg _
  have h1 := unitNormal_dot_self hΦ
  have hxsq : xNormSq Φ = (xNorm Φ) ^ 2 := by
    rw [xNorm, Real.sq_sqrt]
    unfold xNormSq
    positivity
  have hu3_sq : (unitNormal Φ 2) ^ 2 = 1 - (xNorm Φ) ^ 2 := by
    rw [← hxsq]
    simp only [xNormSq, xVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [dotProduct, Fin.sum_univ_three] at h1
    linarith
  have hxsq_le : (xNorm Φ) ^ 2 ≤ r_c ^ 2 := by nlinarith
  have h81 : (81 / 100 : ℝ) ≤ (unitNormal Φ 2) ^ 2 := by
    rw [hu3_sq]
    unfold r_c at hxsq_le
    linarith
  have h910 : (9 / 10 : ℝ) ≤ unitNormal Φ 2 := by
    nlinarith
  have hratio : xNorm Φ / unitNormal Φ 2 ≤ 1 / 3600 := by
    rw [div_le_iff₀ hu3]
    unfold r_c at hx
    linarith
  exact ⟨h81, h910, hratio⟩

lemma symm_posDef_cauchy_schwarz {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hMs : Mᵀ = M) (hMpos : ∀ v : Fin 2 → ℝ, 0 ≤ dotProduct v (M.mulVec v))
    (a b : Fin 2 → ℝ) :
    (dotProduct a (M.mulVec b)) ^ 2 ≤
      dotProduct a (M.mulVec a) * dotProduct b (M.mulVec b) := by
  set A := dotProduct a (M.mulVec a)
  set B := dotProduct a (M.mulVec b)
  set C := dotProduct b (M.mulVec b)
  have hA : 0 ≤ A := hMpos a
  have hC : 0 ≤ C := hMpos b
  have hba : dotProduct b (M.mulVec a) = B := by
    rw [Matrix.dotProduct_mulVec]
    nth_rw 1 [← hMs]
    rw [Matrix.vecMul_transpose, dotProduct_comm]
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * B * t + C * t ^ 2 := by
    intro t
    have h0 := hMpos (a + t • b)
    have hexp : dotProduct (a + t • b) (M.mulVec (a + t • b)) = A + 2 * B * t + C * t ^ 2 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hba]
      simp only [A, B, C, smul_eq_mul]
      ring
    linarith
  by_cases hC0 : C = 0
  · have hB0 : B = 0 := by
      by_contra hBne
      have h1 := hquad (-A / (2 * B) - B)
      rw [hC0, zero_mul, add_zero] at h1
      have hsimp : A + 2 * B * (-A / (2 * B) - B) = -2 * B ^ 2 := by
        field_simp [hBne]
        ring
      nlinarith [sq_pos_of_ne_zero hBne]
    rw [hB0, hC0]
    norm_num
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have h1 := hquad (-B / C)
    have hsimp : A + 2 * B * (-B / C) + C * (-B / C) ^ 2 = (A * C - B ^ 2) / C := by
      field_simp [hC0]
      ring
    rw [hsimp, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

lemma E1_bound {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hΦ : FullColRank Φ) (hM : frobNorm (Φᵀ * Φ - 1) ≤ delta_c)
    (hu3 : 0 < unitNormal Φ 2) (hx : xNorm Φ ≤ r_c) :
    opNorm2 (E1Mat Φ - 1) ≤ 1 / 1000 := by
  set M0 := Φᵀ * Φ
  set dM := M0 - 1
  set B := topBlock Φ
  have hMu : IsUnit M0.det := isUnit_iff_ne_zero.mpr (ne_of_gt (gram_det_pos_of_fullColRank hΦ))
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (ne_of_gt (topBlock_det_pos_of_u3_pos hΦ hu3))
  have hM0s : M0ᵀ = M0 := by simp [M0, Matrix.transpose_mul]
  have hdM_op : opNorm2 dM ≤ delta_c := (opNorm2_le_frob dM).trans hM
  have hdelta_lt : delta_c < 1 := by unfold delta_c; norm_num
  have h1md : 0 < 1 - delta_c := by linarith
  have h1pd : 0 < 1 + delta_c := by unfold delta_c; norm_num
  have hquad_M0 : ∀ v : Fin 2 → ℝ,
      (1 - delta_c) * dotProduct v v ≤ dotProduct v (M0.mulVec v) ∧
      dotProduct v (M0.mulVec v) ≤ (1 + delta_c) * dotProduct v v := by
    intro v
    have hsplit : dotProduct v (M0.mulVec v) = dotProduct v v + dotProduct v (dM.mulVec v) := by
      have hM0_eq : M0 = 1 + dM := by simp [dM]
      rw [hM0_eq, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    have habs : |dotProduct v (dM.mulVec v)| ≤ delta_c * dotProduct v v := by
      calc |dotProduct v (dM.mulVec v)| ≤ vecNorm2 v * vecNorm2 (dM.mulVec v) :=
            abs_dotProduct_le_vecNorm2 _ _
        _ ≤ vecNorm2 v * (opNorm2 dM * vecNorm2 v) :=
            mul_le_mul_of_nonneg_left (opNorm2_mulVec_le dM v) (vecNorm2_nonneg v)
        _ ≤ vecNorm2 v * (delta_c * vecNorm2 v) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdM_op (vecNorm2_nonneg v)) (vecNorm2_nonneg v)
        _ = delta_c * (vecNorm2 v) ^ 2 := by ring
        _ = delta_c * dotProduct v v := by rw [vecNorm2_sq]
    rw [abs_le] at habs
    constructor <;> linarith
  have hM0_inv_op : opNorm2 M0⁻¹ ≤ 1 / (1 - delta_c) := by
    apply opNorm2_le_of_mulVec (by positivity)
    intro y
    set z := M0⁻¹.mulVec y
    have hMz : M0.mulVec z = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mulVec]
    have hlow : (1 - delta_c) * vecNorm2 z ≤ vecNorm2 y := by
      have h1 : z = y - dM.mulVec z := by
        have hM0_eq : M0 = 1 + dM := by simp [dM]
        rw [← hMz, hM0_eq, Matrix.add_mulVec, Matrix.one_mulVec]
        abel
      have htri : vecNorm2 z ≤ vecNorm2 y + vecNorm2 (dM.mulVec z) := by
        have hneg : vecNorm2 (-(dM.mulVec z)) = vecNorm2 (dM.mulVec z) := by
          have : -(dM.mulVec z) = (-1 : ℝ) • dM.mulVec z := by ext i; simp
          rw [this, vecNorm2_smul]
          norm_num
        nth_rw 1 [h1]
        rw [sub_eq_add_neg, ← hneg]
        exact vecNorm2_add_le y (-(dM.mulVec z))
      have hdmz : vecNorm2 (dM.mulVec z) ≤ delta_c * vecNorm2 z :=
        (opNorm2_mulVec_le dM z).trans (mul_le_mul_of_nonneg_right hdM_op (vecNorm2_nonneg z))
      linarith
    rw [one_div_mul_eq_div, le_div_iff₀ h1md]
    linarith
  have hM0_inv_sub : opNorm2 (M0⁻¹ - 1) ≤ delta_c / (1 - delta_c) := by
    have heq : M0⁻¹ - 1 = -(M0⁻¹ * dM) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul _ hMu]
      abel
    rw [heq, opNorm2_neg]
    calc opNorm2 (M0⁻¹ * dM) ≤ opNorm2 M0⁻¹ * opNorm2 dM := opNorm2_mul_le _ _
      _ ≤ (1 / (1 - delta_c)) * delta_c :=
          mul_le_mul hM0_inv_op hdM_op (opNorm2_nonneg _) (by positivity)
      _ = delta_c / (1 - delta_c) := by ring
  have hM0_inv_quad : ∀ w : Fin 2 → ℝ,
      (1 / (1 + delta_c)) * dotProduct w w ≤ dotProduct w (M0⁻¹.mulVec w) ∧
      dotProduct w (M0⁻¹.mulVec w) ≤ (1 / (1 - delta_c)) * dotProduct w w := by
    intro w
    constructor
    · have hcs := symm_posDef_cauchy_schwarz hM0s
        (fun v => (mul_nonneg h1md.le (dotProduct_self_nonneg v)).trans (hquad_M0 v).1)
        (M0⁻¹.mulVec w) w
      have hleft : dotProduct (M0⁻¹.mulVec w) (M0.mulVec w) = dotProduct w w := by
        rw [Matrix.dotProduct_mulVec]
        nth_rw 2 [← hM0s]
        rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu,
          Matrix.one_mulVec]
      have haa : dotProduct (M0⁻¹.mulVec w) (M0.mulVec (M0⁻¹.mulVec w)) =
          dotProduct w (M0⁻¹.mulVec w) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mulVec, dotProduct_comm]
      rw [hleft, haa] at hcs
      have hbb : dotProduct w (M0.mulVec w) ≤ (1 + delta_c) * dotProduct w w := (hquad_M0 w).2
      have hww : 0 ≤ dotProduct w w := dotProduct_self_nonneg w
      by_cases hww0 : dotProduct w w = 0
      · rw [hww0, mul_zero]
        have hnonneg : 0 ≤ dotProduct w (M0⁻¹.mulVec w) := by
          rw [← haa]
          exact (mul_nonneg h1md.le (dotProduct_self_nonneg _)).trans (hquad_M0 _).1
        exact hnonneg
      · have hww_pos : 0 < dotProduct w w := lt_of_le_of_ne hww (Ne.symm hww0)
        have hnonneg : 0 ≤ dotProduct w (M0⁻¹.mulVec w) := by
          rw [← haa]
          exact (mul_nonneg h1md.le (dotProduct_self_nonneg _)).trans (hquad_M0 _).1
        have hmul : (dotProduct w w) ^ 2 ≤
            dotProduct w (M0⁻¹.mulVec w) * ((1 + delta_c) * dotProduct w w) :=
          hcs.trans (mul_le_mul_of_nonneg_left hbb hnonneg)
        rw [one_div_mul_eq_div, div_le_iff₀ h1pd]
        nlinarith
    · calc dotProduct w (M0⁻¹.mulVec w) ≤ vecNorm2 w * vecNorm2 (M0⁻¹.mulVec w) :=
            (le_abs_self _).trans (abs_dotProduct_le_vecNorm2 _ _)
        _ ≤ vecNorm2 w * (opNorm2 M0⁻¹ * vecNorm2 w) :=
            mul_le_mul_of_nonneg_left (opNorm2_mulVec_le M0⁻¹ w) (vecNorm2_nonneg w)
        _ ≤ vecNorm2 w * ((1 / (1 - delta_c)) * vecNorm2 w) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hM0_inv_op (vecNorm2_nonneg w)) (vecNorm2_nonneg w)
        _ = (1 / (1 - delta_c)) * (vecNorm2 w) ^ 2 := by ring
        _ = (1 / (1 - delta_c)) * dotProduct w w := by rw [vecNorm2_sq]
  have hB_id : B * M0⁻¹ * Bᵀ = 1 - Matrix.vecMulVec (xVec Φ) (xVec Φ) :=
    topBlock_gram_inv_topBlock_transpose hΦ
  have hx_dot : dotProduct (xVec Φ) (xVec Φ) = 1 - (unitNormal Φ 2) ^ 2 := by
    have h1 := unitNormal_dot_self hΦ
    simp only [xVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 ⊢
    linarith
  have hB_op : opNorm2 B ≤ Real.sqrt (1 + delta_c) := by
    rw [← opNorm2_transpose]
    apply opNorm2_le_of_mulVec (Real.sqrt_nonneg _)
    intro v
    set w := Bᵀ.mulVec v
    have hquad_w : dotProduct w (M0⁻¹.mulVec w) =
        dotProduct v v - (dotProduct (xVec Φ) v) ^ 2 := by
      have h1 : dotProduct w (M0⁻¹.mulVec w) = dotProduct v ((B * M0⁻¹ * Bᵀ).mulVec v) := by
        have hBt : w = v ᵥ* B := by
          change Bᵀ.mulVec v = v ᵥ* B
          rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
        calc dotProduct w (M0⁻¹.mulVec w)
            = dotProduct (v ᵥ* B) (M0⁻¹.mulVec (Bᵀ.mulVec v)) := by nth_rw 1 [hBt]
          _ = dotProduct v (B.mulVec (M0⁻¹.mulVec (Bᵀ.mulVec v))) :=
                (Matrix.dotProduct_mulVec v B _).symm
          _ = dotProduct v ((B * M0⁻¹ * Bᵀ).mulVec v) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hB_id, Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_vecMulVec_eq, dotProduct_sub,
        dotProduct_smul, dotProduct_comm v (xVec Φ), smul_eq_mul, sq]
    have hle : (1 / (1 + delta_c)) * dotProduct w w ≤ dotProduct v v := by
      calc (1 / (1 + delta_c)) * dotProduct w w ≤ dotProduct w (M0⁻¹.mulVec w) := (hM0_inv_quad w).1
        _ = dotProduct v v - (dotProduct (xVec Φ) v) ^ 2 := hquad_w
        _ ≤ dotProduct v v := by nlinarith [sq_nonneg (dotProduct (xVec Φ) v)]
    have hsq : (vecNorm2 w) ^ 2 ≤ (Real.sqrt (1 + delta_c) * vecNorm2 v) ^ 2 := by
      rw [vecNorm2_sq, mul_pow, Real.sq_sqrt h1pd.le, vecNorm2_sq]
      rw [one_div_mul_eq_div, div_le_iff₀ h1pd] at hle
      linarith
    nlinarith [vecNorm2_nonneg w, mul_nonneg (Real.sqrt_nonneg (1 + delta_c)) (vecNorm2_nonneg v)]
  have hBinv_op : opNorm2 B⁻¹ ≤ 1 / (unitNormal Φ 2 * Real.sqrt (1 - delta_c)) := by
    rw [← opNorm2_transpose]
    apply opNorm2_le_of_mulVec (by positivity)
    intro y
    set v := B⁻¹ᵀ.mulVec y
    have hBtv : Bᵀ.mulVec v = y := by
      have hBBt : Bᵀ * B⁻¹ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hBu, Matrix.transpose_one]
      rw [Matrix.mulVec_mulVec, hBBt, Matrix.one_mulVec]
    have hquad_y : dotProduct y (M0⁻¹.mulVec y) =
        dotProduct v v - (dotProduct (xVec Φ) v) ^ 2 := by
      have h1 : dotProduct y (M0⁻¹.mulVec y) = dotProduct v ((B * M0⁻¹ * Bᵀ).mulVec v) := by
        have hBt : Bᵀ.mulVec v = v ᵥ* B := by
          rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
        calc dotProduct y (M0⁻¹.mulVec y)
            = dotProduct (Bᵀ.mulVec v) (M0⁻¹.mulVec (Bᵀ.mulVec v)) := by rw [← hBtv]
          _ = dotProduct (v ᵥ* B) (M0⁻¹.mulVec (Bᵀ.mulVec v)) := by rw [hBt]
          _ = dotProduct v (B.mulVec (M0⁻¹.mulVec (Bᵀ.mulVec v))) :=
                (Matrix.dotProduct_mulVec v B _).symm
          _ = dotProduct v ((B * M0⁻¹ * Bᵀ).mulVec v) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hB_id, Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_vecMulVec_eq, dotProduct_sub,
        dotProduct_smul, dotProduct_comm v (xVec Φ), smul_eq_mul, sq]
    have hcs_xv : (dotProduct (xVec Φ) v) ^ 2 ≤ (1 - (unitNormal Φ 2) ^ 2) * dotProduct v v := by
      have h := abs_dotProduct_le_vecNorm2 (xVec Φ) v
      have hsq : (dotProduct (xVec Φ) v) ^ 2 ≤ (vecNorm2 (xVec Φ) * vecNorm2 v) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (dotProduct (xVec Φ) v),
          mul_nonneg (vecNorm2_nonneg (xVec Φ)) (vecNorm2_nonneg v)]
      rw [mul_pow, vecNorm2_sq, vecNorm2_sq, hx_dot] at hsq
      exact hsq
    have hge : (unitNormal Φ 2) ^ 2 * dotProduct v v ≤ (1 / (1 - delta_c)) * dotProduct y y := by
      calc (unitNormal Φ 2) ^ 2 * dotProduct v v
          ≤ dotProduct v v - (dotProduct (xVec Φ) v) ^ 2 := by linarith
        _ = dotProduct y (M0⁻¹.mulVec y) := hquad_y.symm
        _ ≤ (1 / (1 - delta_c)) * dotProduct y y := (hM0_inv_quad y).2
    have hden_pos : 0 < unitNormal Φ 2 * Real.sqrt (1 - delta_c) := by positivity
    have hsq : (vecNorm2 v) ^ 2 ≤
        ((1 / (unitNormal Φ 2 * Real.sqrt (1 - delta_c))) * vecNorm2 y) ^ 2 := by
      rw [vecNorm2_sq, mul_pow, one_div_pow, mul_pow, Real.sq_sqrt h1md.le, vecNorm2_sq]
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      rw [one_div_mul_eq_div, le_div_iff₀ h1md] at hge
      linarith
    nlinarith [vecNorm2_nonneg v,
      mul_nonneg (show 0 ≤ 1 / (unitNormal Φ 2 * Real.sqrt (1 - delta_c)) by positivity)
        (vecNorm2_nonneg y)]
  have hE1_eq : E1Mat Φ - 1 = B * (M0⁻¹ - 1) * B⁻¹ := by
    rw [E1Mat, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hBu]
  have hdelta_nn : 0 ≤ delta_c := by unfold delta_c; norm_num
  have hE1_le : opNorm2 (E1Mat Φ - 1) ≤
      Real.sqrt (1 + delta_c) * (delta_c / (1 - delta_c)) *
        (1 / (unitNormal Φ 2 * Real.sqrt (1 - delta_c))) := by
    rw [hE1_eq]
    calc opNorm2 (B * (M0⁻¹ - 1) * B⁻¹)
        ≤ opNorm2 (B * (M0⁻¹ - 1)) * opNorm2 B⁻¹ := opNorm2_mul_le _ _
      _ ≤ (opNorm2 B * opNorm2 (M0⁻¹ - 1)) * opNorm2 B⁻¹ :=
          mul_le_mul_of_nonneg_right (opNorm2_mul_le _ _) (opNorm2_nonneg _)
      _ ≤ (Real.sqrt (1 + delta_c) * (delta_c / (1 - delta_c))) *
            (1 / (unitNormal Φ 2 * Real.sqrt (1 - delta_c))) := by
          apply mul_le_mul
          · exact mul_le_mul hB_op hM0_inv_sub (opNorm2_nonneg _) (Real.sqrt_nonneg _)
          · exact hBinv_op
          · exact opNorm2_nonneg _
          · exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hdelta_nn h1md.le)
  have h81 := (u3_bounds_of_xNorm_le hΦ hu3 hx).1
  have hrhs_sq :
      (Real.sqrt (1 + delta_c) * (delta_c / (1 - delta_c)) *
        (1 / (unitNormal Φ 2 * Real.sqrt (1 - delta_c)))) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h1pd.le, one_div_pow, mul_pow, Real.sq_sqrt h1md.le]
    have hden_pos : 0 < (unitNormal Φ 2) ^ 2 * (1 - delta_c) := by positivity
    rw [mul_one_div, div_le_iff₀ hden_pos]
    unfold delta_c at hden_pos ⊢
    nlinarith
  have hrhs_nonneg : 0 ≤ Real.sqrt (1 + delta_c) * (delta_c / (1 - delta_c)) *
      (1 / (unitNormal Φ 2 * Real.sqrt (1 - delta_c))) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hdelta_nn h1md.le))
      (div_nonneg zero_le_one (mul_nonneg hu3.le (Real.sqrt_nonneg _)))
  have hrhs_le : Real.sqrt (1 + delta_c) * (delta_c / (1 - delta_c)) *
      (1 / (unitNormal Φ 2 * Real.sqrt (1 - delta_c))) ≤ 1 / 1000 := by
    nlinarith
  exact hE1_le.trans hrhs_le

lemma Ltilde_inv_bound {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hΦ : FullColRank Φ) (hu3 : 0 < unitNormal Φ 2) (hx : xNorm Φ ≤ r_c) :
    opNorm2 ((Ltilde (xVec Φ))⁻¹ - L11_inv) ≤ 1 / 2500 ∧
      opNorm2 (Ltilde (xVec Φ))⁻¹ ≤ 6 := by
  set x := xVec Φ
  set u3 := unitNormal Φ 2
  have hu3_eq : u3FromX x = u3 := u3FromX_eq_u3 hΦ hu3
  have hratio : vecNorm2 x / u3 ≤ 1 / 3600 := by
    rw [vecNorm2_xVec]
    exact (u3_bounds_of_xNorm_le hΦ hu3 hx).2.2
  have hratio_nonneg : 0 ≤ vecNorm2 x / u3 := div_nonneg (vecNorm2_nonneg x) hu3.le
  set dL := Ltilde x - L11
  have hdL_eq : dL = (-(1 / u3)) • Matrix.vecMulVec L12 x +
      (mu1 / u3 ^ 2) • Matrix.vecMulVec x x := by
    simp only [dL, Ltilde, hu3_eq, sub_eq_add_neg, neg_smul]
    abel
  have hL12_norm : vecNorm2 L12 = 1 / 25 := by
    rw [vecNorm2]
    have h : dotProduct L12 L12 = (1 / 25 : ℝ) ^ 2 := by
      simp [L12, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  have hdL_op : opNorm2 dL ≤ 1 / 80000 := by
    rw [hdL_eq]
    have h1 : opNorm2 ((-(1 / u3)) • Matrix.vecMulVec L12 x) ≤ (1 / 25) * (vecNorm2 x / u3) := by
      rw [opNorm2_smul, abs_neg, abs_of_pos (one_div_pos.mpr hu3)]
      calc (1 / u3) * opNorm2 (Matrix.vecMulVec L12 x)
          ≤ (1 / u3) * (vecNorm2 L12 * vecNorm2 x) :=
            mul_le_mul_of_nonneg_left (opNorm2_vecMulVec_le L12 x) (by positivity)
        _ = (1 / 25) * (vecNorm2 x / u3) := by rw [hL12_norm]; ring
    have h2 : opNorm2 ((mu1 / u3 ^ 2) • Matrix.vecMulVec x x) ≤
        (1 / 5) * (vecNorm2 x / u3) ^ 2 := by
      rw [opNorm2_smul, abs_of_pos (by unfold mu1; positivity)]
      calc (mu1 / u3 ^ 2) * opNorm2 (Matrix.vecMulVec x x)
          ≤ (mu1 / u3 ^ 2) * (vecNorm2 x * vecNorm2 x) :=
            mul_le_mul_of_nonneg_left (opNorm2_vecMulVec_le x x) (by unfold mu1; positivity)
        _ = (1 / 5) * (vecNorm2 x / u3) ^ 2 := by unfold mu1; ring
    have h3 : opNorm2 ((-(1 / u3)) • Matrix.vecMulVec L12 x +
        (mu1 / u3 ^ 2) • Matrix.vecMulVec x x) ≤
        (1 / 25) * (vecNorm2 x / u3) + (1 / 5) * (vecNorm2 x / u3) ^ 2 :=
      (opNorm2_add_le _ _).trans (add_le_add h1 h2)
    have h4 : (1 / 25 : ℝ) * (vecNorm2 x / u3) + (1 / 5) * (vecNorm2 x / u3) ^ 2 ≤ 1 / 80000 := by
      nlinarith
    exact h3.trans h4
  have hLtu : IsUnit (Ltilde x).det := Ltilde_det_isUnit hΦ hu3
  have hres : (Ltilde x)⁻¹ - L11_inv = -(L11_inv * dL * (Ltilde x)⁻¹) := by
    have hmul : L11_inv * dL * (Ltilde x)⁻¹ = L11_inv - (Ltilde x)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, L11_inv_mul_L11, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hLtu, Matrix.mul_one]
    rw [hmul]
    abel
  have hdiff_le : opNorm2 ((Ltilde x)⁻¹ - L11_inv) ≤
      opNorm2 L11_inv * opNorm2 dL * (opNorm2 L11_inv + opNorm2 ((Ltilde x)⁻¹ - L11_inv)) := by
    nth_rw 1 [hres]
    rw [opNorm2_neg]
    have hsplit : opNorm2 (Ltilde x)⁻¹ ≤ opNorm2 L11_inv + opNorm2 ((Ltilde x)⁻¹ - L11_inv) := by
      have : (Ltilde x)⁻¹ = L11_inv + ((Ltilde x)⁻¹ - L11_inv) := by abel
      nth_rw 1 [this]
      exact opNorm2_add_le _ _
    calc opNorm2 (L11_inv * dL * (Ltilde x)⁻¹)
        ≤ opNorm2 (L11_inv * dL) * opNorm2 (Ltilde x)⁻¹ := opNorm2_mul_le _ _
      _ ≤ (opNorm2 L11_inv * opNorm2 dL) * opNorm2 (Ltilde x)⁻¹ :=
          mul_le_mul_of_nonneg_right (opNorm2_mul_le _ _) (opNorm2_nonneg _)
      _ ≤ (opNorm2 L11_inv * opNorm2 dL) * (opNorm2 L11_inv + opNorm2 ((Ltilde x)⁻¹ - L11_inv)) :=
          mul_le_mul_of_nonneg_left hsplit (mul_nonneg (opNorm2_nonneg _) (opNorm2_nonneg _))
  have hη : opNorm2 L11_inv * opNorm2 dL ≤ 11 / 160000 := by
    have := mul_le_mul opNorm2_L11_inv hdL_op (opNorm2_nonneg _) (by norm_num)
    linarith
  have h1 : opNorm2 ((Ltilde x)⁻¹ - L11_inv) ≤ 1 / 2500 := by
    set a := opNorm2 L11_inv
    set b := opNorm2 dL
    set c := opNorm2 ((Ltilde x)⁻¹ - L11_inv)
    have ha : a ≤ 11 / 2 := opNorm2_L11_inv
    have hnn_a : 0 ≤ a := opNorm2_nonneg _
    have hnn_c : 0 ≤ c := opNorm2_nonneg _
    have hab_nn : 0 ≤ a * b := mul_nonneg hnn_a (opNorm2_nonneg _)
    have hstep1 : c ≤ (11 / 160000 : ℝ) * (11 / 2 + c) := by
      calc c ≤ (a * b) * (a + c) := hdiff_le
        _ ≤ (11 / 160000 : ℝ) * (11 / 2 + c) :=
            mul_le_mul hη (add_le_add_right ha c) (add_nonneg hnn_a hnn_c) (by norm_num)
    linarith
  have h2 : opNorm2 (Ltilde x)⁻¹ ≤ 6 := by
    have : (Ltilde x)⁻¹ = L11_inv + ((Ltilde x)⁻¹ - L11_inv) := by abel
    rw [this]
    have := (opNorm2_add_le L11_inv ((Ltilde x)⁻¹ - L11_inv)).trans (add_le_add opNorm2_L11_inv h1)
    linarith
  exact ⟨h1, h2⟩

lemma E2_f_bounds {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hΦ : FullColRank Φ) (hu3 : 0 < unitNormal Φ 2) (hx : xNorm Φ ≤ r_c) :
    opNorm2 (E2Mat (xVec Φ) - 1) ≤ 1 / 10000000 ∧
      opNorm2 (E2Mat (xVec Φ)) ≤ 101 / 100 ∧
      vecNorm2 (fVec (xVec Φ) - G0_mat.mulVec (xVec Φ)) ≤ (1 / 90000) * vecNorm2 (xVec Φ) ∧
      vecNorm2 (fVec (xVec Φ)) ≤ (5 / 4) * vecNorm2 (xVec Φ) := by
  set x := xVec Φ
  set u3 := unitNormal Φ 2
  have hu3_eq : u3FromX x = u3 := u3FromX_eq_u3 hΦ hu3
  have hratio : vecNorm2 x / u3 ≤ 1 / 3600 := by
    rw [vecNorm2_xVec]
    exact (u3_bounds_of_xNorm_le hΦ hu3 hx).2.2
  have hratio_nn : 0 ≤ vecNorm2 x / u3 := div_nonneg (vecNorm2_nonneg x) hu3.le
  have hE2_sub : opNorm2 (E2Mat x - 1) ≤ 1 / 10000000 := by
    have heq : E2Mat x - 1 = (1 / u3 ^ 2) • Matrix.vecMulVec x x := by
      simp [E2Mat, hu3_eq]
    rw [heq, opNorm2_smul, abs_of_pos (by positivity)]
    have h1 : (1 / u3 ^ 2) * opNorm2 (Matrix.vecMulVec x x) ≤ (vecNorm2 x / u3) ^ 2 := by
      calc (1 / u3 ^ 2) * opNorm2 (Matrix.vecMulVec x x)
          ≤ (1 / u3 ^ 2) * (vecNorm2 x * vecNorm2 x) :=
            mul_le_mul_of_nonneg_left (opNorm2_vecMulVec_le x x) (by positivity)
        _ = (vecNorm2 x / u3) ^ 2 := by ring
    nlinarith
  have hE2_le : opNorm2 (E2Mat x) ≤ 101 / 100 := by
    have heq : E2Mat x = 1 + (E2Mat x - 1) := by abel
    rw [heq]
    have := (opNorm2_add_le 1 (E2Mat x - 1)).trans (add_le_add opNorm2_one_le hE2_sub)
    linarith
  have hL12_norm : vecNorm2 L12 = 1 / 25 := by
    rw [vecNorm2]
    have h : dotProduct L12 L12 = (1 / 25 : ℝ) ^ 2 := by
      simp [L12, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  have hf_sub : vecNorm2 (fVec x - G0_mat.mulVec x) ≤ (1 / 90000) * vecNorm2 x := by
    have heq : fVec x - G0_mat.mulVec x = (-(dotProduct L12 x / u3)) • x := by
      simp only [fVec, hu3_eq, sub_sub_cancel_left, neg_smul]
    rw [heq, vecNorm2_smul, abs_neg, abs_div, abs_of_pos hu3]
    have hcs : |dotProduct L12 x| ≤ (1 / 25) * vecNorm2 x := by
      simpa [hL12_norm] using abs_dotProduct_le_vecNorm2 L12 x
    have hdiv : |dotProduct L12 x| / u3 ≤ (1 / 25) * (vecNorm2 x / u3) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hcs hu3.le
    calc |dotProduct L12 x| / u3 * vecNorm2 x
        ≤ ((1 / 25) * (vecNorm2 x / u3)) * vecNorm2 x :=
          mul_le_mul_of_nonneg_right hdiv (vecNorm2_nonneg x)
      _ ≤ (1 / 90000) * vecNorm2 x := by
          apply mul_le_mul_of_nonneg_right _ (vecNorm2_nonneg x)
          linarith
  have hf_le : vecNorm2 (fVec x) ≤ (5 / 4) * vecNorm2 x := by
    have heq : fVec x = G0_mat.mulVec x + (fVec x - G0_mat.mulVec x) := by abel
    rw [heq]
    have hG0 : vecNorm2 (G0_mat.mulVec x) ≤ (6 / 5) * vecNorm2 x :=
      (opNorm2_mulVec_le G0_mat x).trans (mul_le_mul_of_nonneg_right opNorm2_G0 (vecNorm2_nonneg x))
    have htri := vecNorm2_add_le (G0_mat.mulVec x) (fVec x - G0_mat.mulVec x)
    linarith [vecNorm2_nonneg x]
  exact ⟨hE2_sub, hE2_le, hf_sub, hf_le⟩

lemma remainder_bound {Φ : Matrix (Fin 3) (Fin 2) ℝ}
    (hΦ : FullColRank Φ) (hM : frobNorm (Φᵀ * Φ - 1) ≤ delta_c)
    (hu3 : 0 < unitNormal Φ 2) (hx : xNorm Φ ≤ r_c) :
    vecNorm2 ((E1Mat Φ * (Ltilde (xVec Φ))⁻¹ * E2Mat (xVec Φ) *
      ((Ltilde (xVec Φ))⁻¹)ᵀ).mulVec (fVec (xVec Φ)) - AVT_mat.mulVec (xVec Φ)) ≤
      (11 / 1000) * vecNorm2 (xVec Φ) := by
  set x := xVec Φ
  set E1 := E1Mat Φ
  set Li := (Ltilde x)⁻¹
  set E2 := E2Mat x
  set g := (Li * E2 * Liᵀ).mulVec (fVec x)
  have hE1 := E1_bound hΦ hM hu3 hx
  obtain ⟨hLi_sub, hLi_le⟩ := Ltilde_inv_bound hΦ hu3 hx
  obtain ⟨hE2_sub, hE2_le, hf_sub, hf_le⟩ := E2_f_bounds hΦ hu3 hx
  have hLit_sub : opNorm2 (Liᵀ - L11_invᵀ) ≤ 1 / 2500 := by
    rw [← Matrix.transpose_sub, opNorm2_transpose]
    exact hLi_sub
  have hLit_le : opNorm2 Liᵀ ≤ 6 := by
    rw [opNorm2_transpose]
    exact hLi_le
  have hL11t : opNorm2 L11_invᵀ ≤ 11 / 2 := by
    rw [opNorm2_transpose]
    exact opNorm2_L11_inv
  have htele : g - AVT_mat.mulVec x =
      ((Li - L11_inv) * E2 * Liᵀ).mulVec (fVec x) +
      (L11_inv * (E2 - 1) * Liᵀ).mulVec (fVec x) +
      (L11_inv * (Liᵀ - L11_invᵀ)).mulVec (fVec x) +
      (L11_inv * L11_invᵀ).mulVec (fVec x - G0_mat.mulVec x) := by
    simp only [g, AVT_mat, Matrix.mulVec_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mulVec,
      Matrix.mul_one, Matrix.mulVec_mulVec]
    abel
  have ht1 : vecNorm2 (((Li - L11_inv) * E2 * Liᵀ).mulVec (fVec x)) ≤
      (1 / 2500) * (101 / 100) * 6 * (5 / 4) * vecNorm2 x := by
    have hop : opNorm2 ((Li - L11_inv) * E2 * Liᵀ) ≤ (1 / 2500) * (101 / 100) * 6 := by
      calc opNorm2 ((Li - L11_inv) * E2 * Liᵀ)
          ≤ opNorm2 ((Li - L11_inv) * E2) * opNorm2 Liᵀ := opNorm2_mul_le _ _
        _ ≤ (opNorm2 (Li - L11_inv) * opNorm2 E2) * opNorm2 Liᵀ :=
            mul_le_mul_of_nonneg_right (opNorm2_mul_le _ _) (opNorm2_nonneg _)
        _ ≤ ((1 / 2500) * (101 / 100)) * 6 := by
            apply mul_le_mul _ hLit_le (opNorm2_nonneg _) (by norm_num)
            exact mul_le_mul hLi_sub hE2_le (opNorm2_nonneg _) (by norm_num)
    calc vecNorm2 (((Li - L11_inv) * E2 * Liᵀ).mulVec (fVec x))
        ≤ opNorm2 ((Li - L11_inv) * E2 * Liᵀ) * vecNorm2 (fVec x) := opNorm2_mulVec_le _ _
      _ ≤ ((1 / 2500) * (101 / 100) * 6) * ((5 / 4) * vecNorm2 x) :=
          mul_le_mul hop hf_le (vecNorm2_nonneg _) (by norm_num)
      _ = (1 / 2500) * (101 / 100) * 6 * (5 / 4) * vecNorm2 x := by ring
  have ht2 : vecNorm2 ((L11_inv * (E2 - 1) * Liᵀ).mulVec (fVec x)) ≤
      (11 / 2) * (1 / 10000000) * 6 * (5 / 4) * vecNorm2 x := by
    have hop : opNorm2 (L11_inv * (E2 - 1) * Liᵀ) ≤ (11 / 2) * (1 / 10000000) * 6 := by
      calc opNorm2 (L11_inv * (E2 - 1) * Liᵀ)
          ≤ opNorm2 (L11_inv * (E2 - 1)) * opNorm2 Liᵀ := opNorm2_mul_le _ _
        _ ≤ (opNorm2 L11_inv * opNorm2 (E2 - 1)) * opNorm2 Liᵀ :=
            mul_le_mul_of_nonneg_right (opNorm2_mul_le _ _) (opNorm2_nonneg _)
        _ ≤ ((11 / 2) * (1 / 10000000)) * 6 := by
            apply mul_le_mul _ hLit_le (opNorm2_nonneg _) (by norm_num)
            exact mul_le_mul opNorm2_L11_inv hE2_sub (opNorm2_nonneg _) (by norm_num)
    calc vecNorm2 ((L11_inv * (E2 - 1) * Liᵀ).mulVec (fVec x))
        ≤ opNorm2 (L11_inv * (E2 - 1) * Liᵀ) * vecNorm2 (fVec x) := opNorm2_mulVec_le _ _
      _ ≤ ((11 / 2) * (1 / 10000000) * 6) * ((5 / 4) * vecNorm2 x) :=
          mul_le_mul hop hf_le (vecNorm2_nonneg _) (by norm_num)
      _ = (11 / 2) * (1 / 10000000) * 6 * (5 / 4) * vecNorm2 x := by ring
  have ht3 : vecNorm2 ((L11_inv * (Liᵀ - L11_invᵀ)).mulVec (fVec x)) ≤
      (11 / 2) * (1 / 2500) * (5 / 4) * vecNorm2 x := by
    have hop : opNorm2 (L11_inv * (Liᵀ - L11_invᵀ)) ≤ (11 / 2) * (1 / 2500) :=
      (opNorm2_mul_le _ _).trans (mul_le_mul opNorm2_L11_inv hLit_sub (opNorm2_nonneg _) (by norm_num))
    calc vecNorm2 ((L11_inv * (Liᵀ - L11_invᵀ)).mulVec (fVec x))
        ≤ opNorm2 (L11_inv * (Liᵀ - L11_invᵀ)) * vecNorm2 (fVec x) := opNorm2_mulVec_le _ _
      _ ≤ ((11 / 2) * (1 / 2500)) * ((5 / 4) * vecNorm2 x) :=
          mul_le_mul hop hf_le (vecNorm2_nonneg _) (by norm_num)
      _ = (11 / 2) * (1 / 2500) * (5 / 4) * vecNorm2 x := by ring
  have ht4 : vecNorm2 ((L11_inv * L11_invᵀ).mulVec (fVec x - G0_mat.mulVec x)) ≤
      (11 / 2) * (11 / 2) * (1 / 90000) * vecNorm2 x := by
    have hop : opNorm2 (L11_inv * L11_invᵀ) ≤ (11 / 2) * (11 / 2) :=
      (opNorm2_mul_le _ _).trans (mul_le_mul opNorm2_L11_inv hL11t (opNorm2_nonneg _) (by norm_num))
    calc vecNorm2 ((L11_inv * L11_invᵀ).mulVec (fVec x - G0_mat.mulVec x))
        ≤ opNorm2 (L11_inv * L11_invᵀ) * vecNorm2 (fVec x - G0_mat.mulVec x) := opNorm2_mulVec_le _ _
      _ ≤ ((11 / 2) * (11 / 2)) * ((1 / 90000) * vecNorm2 x) :=
          mul_le_mul hop hf_sub (vecNorm2_nonneg _) (by norm_num)
      _ = (11 / 2) * (11 / 2) * (1 / 90000) * vecNorm2 x := by ring
  have hg_sub : vecNorm2 (g - AVT_mat.mulVec x) ≤ (7 / 1000) * vecNorm2 x := by
    rw [htele]
    have htri1 := vecNorm2_add_le
      (((Li - L11_inv) * E2 * Liᵀ).mulVec (fVec x) + (L11_inv * (E2 - 1) * Liᵀ).mulVec (fVec x) +
        (L11_inv * (Liᵀ - L11_invᵀ)).mulVec (fVec x))
      ((L11_inv * L11_invᵀ).mulVec (fVec x - G0_mat.mulVec x))
    have htri2 := vecNorm2_add_le
      (((Li - L11_inv) * E2 * Liᵀ).mulVec (fVec x) + (L11_inv * (E2 - 1) * Liᵀ).mulVec (fVec x))
      ((L11_inv * (Liᵀ - L11_invᵀ)).mulVec (fVec x))
    have htri3 := vecNorm2_add_le
      (((Li - L11_inv) * E2 * Liᵀ).mulVec (fVec x))
      ((L11_inv * (E2 - 1) * Liᵀ).mulVec (fVec x))
    linarith [vecNorm2_nonneg x]
  have hg_le : vecNorm2 g ≤ (7 / 2 + 7 / 1000) * vecNorm2 x := by
    have heq : g = AVT_mat.mulVec x + (g - AVT_mat.mulVec x) := by abel
    rw [heq]
    have hA : vecNorm2 (AVT_mat.mulVec x) ≤ (7 / 2) * vecNorm2 x :=
      (opNorm2_mulVec_le AVT_mat x).trans (mul_le_mul_of_nonneg_right opNorm2_AVT (vecNorm2_nonneg x))
    have htri := vecNorm2_add_le (AVT_mat.mulVec x) (g - AVT_mat.mulVec x)
    linarith
  have hfinal_eq :
      (E1 * Li * E2 * Liᵀ).mulVec (fVec x) - AVT_mat.mulVec x =
      (E1 - 1).mulVec g + (g - AVT_mat.mulVec x) := by
    have h1 : (E1 * Li * E2 * Liᵀ).mulVec (fVec x) = E1.mulVec g := by
      simp [g, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  rw [hfinal_eq]
  have htri := vecNorm2_add_le ((E1 - 1).mulVec g) (g - AVT_mat.mulVec x)
  have hterm : vecNorm2 ((E1 - 1).mulVec g) ≤ (1 / 1000) * ((7 / 2 + 7 / 1000) * vecNorm2 x) :=
    (opNorm2_mulVec_le (E1 - 1) g).trans (mul_le_mul hE1 hg_le (vecNorm2_nonneg g) (by norm_num))
  linarith [vecNorm2_nonneg x]

lemma lyapV_deriv_le {Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ} {t : ℝ}
    (hΦ : FullColRank (Φ t)) (hd : EntryDeriv Φ (tdRHS (Φ t)) t)
    (hM : frobNorm ((Φ t)ᵀ * Φ t - 1) ≤ delta_c)
    (hu3 : 0 < unitNormal (Φ t) 2) (hx : xNorm (Φ t) ≤ r_c) :
    ∃ d : ℝ, HasDerivAt (fun s => lyapV (Φ s)) d t ∧
      d ≤ -(1 / 9 : ℝ) * (xNorm (Φ t)) ^ 2 ∧
      d ≤ -(1 / 72 : ℝ) * lyapV (Φ t) := by
  set x := xVec (Φ t)
  set rhs : Fin 2 → ℝ :=
    (E1Mat (Φ t) * (Ltilde x)⁻¹ * E2Mat x * ((Ltilde x)⁻¹)ᵀ).mulVec (fVec x)
  set xdot : Fin 2 → ℝ := (2 / 3 : ℝ) • rhs
  have hxd : HasDerivAt (fun s => xVec (Φ s)) xdot t := hasDerivAt_xVec_exact hΦ hd hu3
  have hxd0 : HasDerivAt (fun s => xVec (Φ s) 0) (xdot 0) t := (hasDerivAt_pi.mp hxd) 0
  have hxd1 : HasDerivAt (fun s => xVec (Φ s) 1) (xdot 1) t := (hasDerivAt_pi.mp hxd) 1
  have hdet_pos : 0 < ((Φ t)ᵀ * Φ t).det := gram_det_pos_of_fullColRank hΦ
  have hdet_cont : ContinuousAt (fun s => ((Φ s)ᵀ * Φ s).det) t :=
    (hasDerivAt_gram_det_zero (assumption1_holds hΦ) hd).continuousAt
  have hev_pos : ∀ᶠ s in nhds t, 0 < ((Φ s)ᵀ * Φ s).det :=
    hdet_cont.eventually (Ioi_mem_nhds hdet_pos)
  have hev_eq : (fun s => lyapV (Φ s)) =ᶠ[nhds t]
      (fun s => dotProduct (xVec (Φ s)) (K_mat.mulVec (xVec (Φ s)))) := by
    filter_upwards [hev_pos] with s hs
    exact lyapV_eq_quad (fullColRank_of_gram_det_ne_zero (ne_of_gt hs))
  have hquad_d : HasDerivAt (fun s => dotProduct (xVec (Φ s)) (K_mat.mulVec (xVec (Φ s))))
      (2 * dotProduct x (K_mat.mulVec xdot)) t := by
    have hfun : (fun s => dotProduct (xVec (Φ s)) (K_mat.mulVec (xVec (Φ s)))) =
        fun s => 6 * (xVec (Φ s) 0 * xVec (Φ s) 0) - 6 * (xVec (Φ s) 0 * xVec (Φ s) 1) +
          2 * (xVec (Φ s) 1 * xVec (Φ s) 1) := by
      ext s
      simp [K_mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hfun]
    have h1 := ((hxd0.mul hxd0).const_mul 6).sub ((hxd0.mul hxd1).const_mul 6)
    have h2 := h1.add ((hxd1.mul hxd1).const_mul 2)
    convert h2 using 1
    simp [K_mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hV_d : HasDerivAt (fun s => lyapV (Φ s)) (2 * dotProduct x (K_mat.mulVec xdot)) t :=
    hquad_d.congr_of_eventuallyEq hev_eq
  have hbound : 2 * dotProduct x (K_mat.mulVec xdot) ≤ -(1 / 9 : ℝ) * (xNorm (Φ t)) ^ 2 := by
    have hsym_Q : 2 * dotProduct x (K_mat.mulVec (AVT_mat.mulVec x)) =
        -dotProduct x (Q_lyap.mulVec x) := by
      have hK_symm : K_matᵀ = K_mat := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [K_mat]
      rw [Q_lyap, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add]
      have hswap : dotProduct x ((AVT_matᵀ * K_mat).mulVec x) =
          dotProduct x (K_mat.mulVec (AVT_mat.mulVec x)) := by
        have h1 : K_mat.mulVec x = x ᵥ* K_mat := by
          rw [← Matrix.vecMul_transpose, hK_symm]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          dotProduct_comm, h1, ← Matrix.dotProduct_mulVec]
      rw [← Matrix.mulVec_mulVec, hswap]
      ring
    have hdecomp : 2 * dotProduct x (K_mat.mulVec xdot) =
        (2 / 3 : ℝ) * (-dotProduct x (Q_lyap.mulVec x) +
          2 * dotProduct x (K_mat.mulVec (rhs - AVT_mat.mulVec x))) := by
      have h1 : xdot = (2 / 3 : ℝ) • (AVT_mat.mulVec x + (rhs - AVT_mat.mulVec x)) := by
        simp [xdot]
      rw [h1, Matrix.mulVec_smul, Matrix.mulVec_add, dotProduct_smul, dotProduct_add, smul_eq_mul]
      linarith [hsym_Q]
    have hrem := remainder_bound hΦ hM hu3 hx
    have hKrem : dotProduct x (K_mat.mulVec (rhs - AVT_mat.mulVec x)) ≤
        8 * (11 / 1000) * (vecNorm2 x) ^ 2 := by
      refine (le_abs_self _).trans ?_
      calc |dotProduct x (K_mat.mulVec (rhs - AVT_mat.mulVec x))|
          ≤ vecNorm2 x * vecNorm2 (K_mat.mulVec (rhs - AVT_mat.mulVec x)) :=
            abs_dotProduct_le_vecNorm2 _ _
        _ ≤ vecNorm2 x * (opNorm2 K_mat * vecNorm2 (rhs - AVT_mat.mulVec x)) :=
            mul_le_mul_of_nonneg_left (opNorm2_mulVec_le K_mat _) (vecNorm2_nonneg x)
        _ ≤ vecNorm2 x * (8 * ((11 / 1000) * vecNorm2 x)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul opNorm2_K hrem (vecNorm2_nonneg _) (by norm_num)) (vecNorm2_nonneg x)
        _ = 8 * (11 / 1000) * (vecNorm2 x) ^ 2 := by ring
    have hQ := Q_lyap_sos x
    rw [← vecNorm2_sq_coords] at hQ
    have hxn : (vecNorm2 x) ^ 2 = (xNorm (Φ t)) ^ 2 := by rw [vecNorm2_xVec]
    rw [hdecomp, ← hxn]
    nlinarith [sq_nonneg (vecNorm2 x)]
  refine ⟨2 * dotProduct x (K_mat.mulVec xdot), hV_d, hbound, ?_⟩
  have hupper := K_sos_upper x
  rw [← lyapV_eq_quad hΦ, ← vecNorm2_sq_coords, vecNorm2_xVec] at hupper
  linarith

-- Section 6: Openness, positive 6D Lebesgue measure, global existence,
-- positive invariance, exponential decay, and failure of convergence to U.

-- 6A. Openness and strictly positive 6D Lebesgue measure of badOpenSet.

lemma continuous_matrix_entry (i : Fin 3) (j : Fin 2) :
    Continuous (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => Φ i j) :=
  (continuous_apply j).comp (continuous_apply i)

lemma continuous_topBlock_det :
    Continuous (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => (topBlock Φ).det) := by
  have heq : (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => (topBlock Φ).det) =
      fun Φ => Φ 0 0 * Φ 1 1 - Φ 0 1 * Φ 1 0 := by
    ext Φ
    rw [Matrix.det_fin_two]
    simp [topBlock]
  rw [heq]
  exact ((continuous_matrix_entry 0 0).mul (continuous_matrix_entry 1 1)).sub
    ((continuous_matrix_entry 0 1).mul (continuous_matrix_entry 1 0))

lemma continuous_gram_entry (a b : Fin 2) :
    Continuous (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => (Φᵀ * Φ) a b) := by
  have heq : (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => (Φᵀ * Φ) a b) =
      fun Φ => ∑ k : Fin 3, Φ k a * Φ k b := by
    ext Φ
    simp [Matrix.mul_apply]
  rw [heq]
  exact continuous_finset_sum _ fun k _ =>
    (continuous_matrix_entry k a).mul (continuous_matrix_entry k b)

lemma continuous_gram_det :
    Continuous (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => (Φᵀ * Φ).det) := by
  have heq : (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => (Φᵀ * Φ).det) =
      fun Φ => (Φᵀ * Φ) 0 0 * (Φᵀ * Φ) 1 1 - (Φᵀ * Φ) 0 1 * (Φᵀ * Φ) 1 0 := by
    ext Φ
    exact Matrix.det_fin_two _
  rw [heq]
  exact ((continuous_gram_entry 0 0).mul (continuous_gram_entry 1 1)).sub
    ((continuous_gram_entry 0 1).mul (continuous_gram_entry 1 0))

lemma continuous_frobNorm_gram_sub_one :
    Continuous (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => frobNorm (Φᵀ * Φ - 1)) := by
  unfold frobNorm frobSq
  apply Real.continuous_sqrt.comp
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  have h1 : Continuous (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => ((Φᵀ * Φ - 1 : Matrix (Fin 2) (Fin 2) ℝ) i j)) := by
    have heq : (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => ((Φᵀ * Φ - 1 : Matrix (Fin 2) (Fin 2) ℝ) i j)) =
        fun Φ => (Φᵀ * Φ) i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      ext Φ; rfl
    rw [heq]
    exact (continuous_gram_entry i j).sub continuous_const
  exact h1.pow 2

lemma lyapV_eq_rational {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : FullColRank Φ) :
    lyapV Φ =
      ((Φᵀ * Φ).det)⁻¹ *
        (6 * (crossVec (col0 Φ) (col1 Φ) 0) ^ 2 -
          6 * crossVec (col0 Φ) (col1 Φ) 0 * crossVec (col0 Φ) (col1 Φ) 1 +
          2 * (crossVec (col0 Φ) (col1 Φ) 1) ^ 2) := by
  rw [lyapV_eq_quad hΦ]
  have hdet : 0 < (Φᵀ * Φ).det := gram_det_pos_of_fullColRank hΦ
  have hsq : (Real.sqrt (Φᵀ * Φ).det) ^ 2 = (Φᵀ * Φ).det := Real.sq_sqrt hdet.le
  have hinv_sq : (Real.sqrt (Φᵀ * Φ).det)⁻¹ * (Real.sqrt (Φᵀ * Φ).det)⁻¹ = ((Φᵀ * Φ).det)⁻¹ := by
    rw [← mul_inv, ← sq, hsq]
  simp only [K_mat, xVec, unitNormal, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
  linear_combination
    (6 * (crossVec (col0 Φ) (col1 Φ) 0) ^ 2 -
      6 * crossVec (col0 Φ) (col1 Φ) 0 * crossVec (col0 Φ) (col1 Φ) 1 +
      2 * (crossVec (col0 Φ) (col1 Φ) 1) ^ 2) * hinv_sq

lemma continuousOn_lyapV_topBlock_pos :
    ContinuousOn lyapV {Φ : Matrix (Fin 3) (Fin 2) ℝ | 0 < (topBlock Φ).det} := by
  let g : Matrix (Fin 3) (Fin 2) ℝ → ℝ := fun Φ =>
    ((Φᵀ * Φ).det)⁻¹ *
      (6 * (crossVec (col0 Φ) (col1 Φ) 0) ^ 2 -
        6 * crossVec (col0 Φ) (col1 Φ) 0 * crossVec (col0 Φ) (col1 Φ) 1 +
        2 * (crossVec (col0 Φ) (col1 Φ) 1) ^ 2)
  have hc0 : Continuous (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => crossVec (col0 Φ) (col1 Φ) 0) := by
    change Continuous (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => Φ 1 0 * Φ 2 1 - Φ 2 0 * Φ 1 1)
    exact ((continuous_matrix_entry 1 0).mul (continuous_matrix_entry 2 1)).sub
      ((continuous_matrix_entry 2 0).mul (continuous_matrix_entry 1 1))
  have hc1 : Continuous (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => crossVec (col0 Φ) (col1 Φ) 1) := by
    change Continuous (fun Φ : Matrix (Fin 3) (Fin 2) ℝ => Φ 2 0 * Φ 0 1 - Φ 0 0 * Φ 2 1)
    exact ((continuous_matrix_entry 2 0).mul (continuous_matrix_entry 0 1)).sub
      ((continuous_matrix_entry 0 0).mul (continuous_matrix_entry 2 1))
  have hnum : Continuous (fun Φ : Matrix (Fin 3) (Fin 2) ℝ =>
      6 * (crossVec (col0 Φ) (col1 Φ) 0) ^ 2 -
        6 * crossVec (col0 Φ) (col1 Φ) 0 * crossVec (col0 Φ) (col1 Φ) 1 +
        2 * (crossVec (col0 Φ) (col1 Φ) 1) ^ 2) := by
    exact (((continuous_const.mul (hc0.pow 2)).sub
      ((continuous_const.mul hc0).mul hc1)).add (continuous_const.mul (hc1.pow 2)))
  have hg : ContinuousOn g {Φ : Matrix (Fin 3) (Fin 2) ℝ | 0 < (topBlock Φ).det} := by
    intro Φ hΦ
    have hdet_ne : (Φᵀ * Φ).det ≠ 0 :=
      ne_of_gt (gram_det_pos_of_fullColRank (fullColRank_of_topBlock_det_ne_zero (ne_of_gt hΦ)))
    exact ((continuous_gram_det.continuousAt.inv₀ hdet_ne).mul hnum.continuousAt).continuousWithinAt
  exact hg.congr fun Φ hΦ => lyapV_eq_rational (fullColRank_of_topBlock_det_ne_zero (ne_of_gt hΦ))

lemma badOpenSet_isOpen : IsOpen badOpenSet := by
  let U1 : Set (Matrix (Fin 3) (Fin 2) ℝ) := {Φ | 0 < (topBlock Φ).det}
  let U2 : Set (Matrix (Fin 3) (Fin 2) ℝ) := {Φ | frobNorm (Φᵀ * Φ - 1) < delta_c}
  have hU1 : IsOpen U1 := isOpen_lt continuous_const continuous_topBlock_det
  have hU2 : IsOpen U2 := isOpen_lt continuous_frobNorm_gram_sub_one continuous_const
  have hU3 : IsOpen (U1 ∩ lyapV ⁻¹' Set.Iio rho_c) :=
    continuousOn_lyapV_topBlock_pos.isOpen_inter_preimage hU1 isOpen_Iio
  have heq : badOpenSet = (U1 ∩ lyapV ⁻¹' Set.Iio rho_c) ∩ U2 := by
    ext Φ
    simp [badOpenSet, U1, U2]
    tauto
  rw [heq]
  exact hU3.inter hU2

lemma badOpenSet_subset_fullColRank {Φ : Matrix (Fin 3) (Fin 2) ℝ} (hΦ : Φ ∈ badOpenSet) :
    FullColRank Φ :=
  fullColRank_of_topBlock_det_ne_zero (ne_of_gt hΦ.1)

lemma Phi_star_gram : Phi_starᵀ * Phi_star = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Phi_star, Matrix.mul_apply, Fin.sum_univ_three]

lemma Phi_star_mem_badOpenSet : Phi_star ∈ badOpenSet := by
  have htop : (topBlock Phi_star).det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [topBlock, Phi_star]
  have hrank : FullColRank Phi_star := fullColRank_of_topBlock_det_ne_zero (by rw [htop]; norm_num)
  have hfrob : frobNorm (Phi_starᵀ * Phi_star - 1) = 0 := by
    rw [Phi_star_gram, sub_self]
    unfold frobNorm frobSq
    simp
  have hlyap : lyapV Phi_star = 0 := by
    rw [lyapV_eq_rational hrank]
    simp [crossVec, col0, col1, Phi_star]
  refine ⟨by rw [htop]; norm_num, ?_, ?_⟩
  · rw [hfrob]; unfold delta_c; norm_num
  · rw [hlyap]; unfold rho_c r_c; norm_num

lemma badOpenSet_preimage_isOpen :
    IsOpen (Matrix.of ⁻¹' badOpenSet : Set (Fin 3 → Fin 2 → ℝ)) :=
  badOpenSet_isOpen

lemma badOpenSet_measure_pos :
    0 < MeasureTheory.volume (Matrix.of ⁻¹' badOpenSet : Set (Fin 3 → Fin 2 → ℝ)) := by
  apply IsOpen.measure_pos MeasureTheory.volume badOpenSet_preimage_isOpen
  exact ⟨Matrix.of.symm Phi_star, Phi_star_mem_badOpenSet⟩

-- 6B. Global existence and rank preservation for every full-column-rank initialization.

abbrev MatSpace : Type := Fin 3 → Fin 2 → ℝ

def tdField (X : MatSpace) : MatSpace := fun i j => tdRHS (Matrix.of X) i j

def detNonzeroSet : Set MatSpace :=
  {X | ((Matrix.of X)ᵀ * Xi_mat * L_mat * Matrix.of X).det ≠ 0}

lemma coord_contDiff (i : Fin 3) (j : Fin 2) :
    ContDiff ℝ 1 (fun X : MatSpace => X i j) := by
  let L : MatSpace →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 2 → ℝ) i)
  exact L.contDiff

lemma contDiffAt_matMul {p q r : ℕ} {f : MatSpace → Matrix (Fin p) (Fin q) ℝ}
    {g : MatSpace → Matrix (Fin q) (Fin r) ℝ} {X : MatSpace}
    (hf : ∀ i k, ContDiffAt ℝ 1 (fun Y => f Y i k) X)
    (hg : ∀ k j, ContDiffAt ℝ 1 (fun Y => g Y k j) X) :
    ∀ i j, ContDiffAt ℝ 1 (fun Y => (f Y * g Y) i j) X := by
  intro i j
  have heq : (fun Y => (f Y * g Y) i j) = fun Y => ∑ k : Fin q, f Y i k * g Y k j := by
    ext Y; simp [Matrix.mul_apply]
  rw [heq]
  exact ContDiffAt.sum fun k _ => (hf i k).mul (hg k j)

lemma continuous_matMul {p q r : ℕ} {f : MatSpace → Matrix (Fin p) (Fin q) ℝ}
    {g : MatSpace → Matrix (Fin q) (Fin r) ℝ}
    (hf : ∀ i k, Continuous (fun Y => f Y i k))
    (hg : ∀ k j, Continuous (fun Y => g Y k j)) :
    ∀ i j, Continuous (fun Y => (f Y * g Y) i j) := by
  intro i j
  have heq : (fun Y => (f Y * g Y) i j) = fun Y => ∑ k : Fin q, f Y i k * g Y k j := by
    ext Y; simp [Matrix.mul_apply]
  rw [heq]
  exact continuous_finset_sum _ fun k _ => (hf i k).mul (hg k j)

lemma detNonzeroSet_isOpen : IsOpen detNonzeroSet := by
  have hcont : Continuous (fun X : MatSpace => ((Matrix.of X)ᵀ * Xi_mat * L_mat * Matrix.of X).det) := by
    have hPhi : ∀ i j, Continuous (fun X : MatSpace => Matrix.of X i j) :=
      fun i j => (coord_contDiff i j).continuous
    have hPhiT : ∀ i j, Continuous (fun X : MatSpace => (Matrix.of X)ᵀ i j) :=
      fun i j => hPhi j i
    have h1 := continuous_matMul (g := fun _ => Xi_mat) hPhiT (fun _ _ => continuous_const)
    have h2 := continuous_matMul (g := fun _ => L_mat) h1 (fun _ _ => continuous_const)
    have hent := continuous_matMul h2 hPhi
    have hdet : (fun X : MatSpace => ((Matrix.of X)ᵀ * Xi_mat * L_mat * Matrix.of X).det) =
        fun X => ((Matrix.of X)ᵀ * Xi_mat * L_mat * Matrix.of X) 0 0 *
            ((Matrix.of X)ᵀ * Xi_mat * L_mat * Matrix.of X) 1 1 -
          ((Matrix.of X)ᵀ * Xi_mat * L_mat * Matrix.of X) 0 1 *
            ((Matrix.of X)ᵀ * Xi_mat * L_mat * Matrix.of X) 1 0 := by
      ext X
      exact Matrix.det_fin_two _
    rw [hdet]
    exact ((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))
  exact isOpen_compl_singleton.preimage hcont

lemma tdField_contDiffOn : ContDiffOn ℝ 1 tdField detNonzeroSet := by
  intro X hX
  have hcd_Phi : ∀ i j, ContDiffAt ℝ 1 (fun Y : MatSpace => Matrix.of Y i j) X :=
    fun i j => (coord_contDiff i j).contDiffAt
  have hcd_PhiT : ∀ i j, ContDiffAt ℝ 1 (fun Y : MatSpace => (Matrix.of Y)ᵀ i j) X :=
    fun i j => hcd_Phi j i
  have hcd_LPhi : ∀ i j, ContDiffAt ℝ 1 (fun Y : MatSpace => (L_mat * Matrix.of Y) i j) X :=
    contDiffAt_matMul (fun _ _ => contDiffAt_const) hcd_Phi
  have hcd_A : ∀ a b : Fin 2, ContDiffAt ℝ 1
      (fun Y : MatSpace => ((Matrix.of Y)ᵀ * L_mat * Matrix.of Y) a b) X :=
    contDiffAt_matMul (contDiffAt_matMul hcd_PhiT (fun _ _ => contDiffAt_const)) hcd_Phi
  have hcd_detA : ContDiffAt ℝ 1
      (fun Y : MatSpace => ((Matrix.of Y)ᵀ * L_mat * Matrix.of Y).det) X := by
    have heq : (fun Y : MatSpace => ((Matrix.of Y)ᵀ * L_mat * Matrix.of Y).det) =
        fun Y => ((Matrix.of Y)ᵀ * L_mat * Matrix.of Y) 0 0 *
            ((Matrix.of Y)ᵀ * L_mat * Matrix.of Y) 1 1 -
          ((Matrix.of Y)ᵀ * L_mat * Matrix.of Y) 0 1 *
            ((Matrix.of Y)ᵀ * L_mat * Matrix.of Y) 1 0 := by
      ext Y
      exact Matrix.det_fin_two _
    rw [heq]
    exact ((hcd_A 0 0).mul (hcd_A 1 1)).sub ((hcd_A 0 1).mul (hcd_A 1 0))
  have hdetA_ne : ((Matrix.of X)ᵀ * L_mat * Matrix.of X).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((det_Xi_L_iff (Matrix.of X)).mp (isUnit_iff_ne_zero.mpr hX))
  have hcd_inv_det : ContDiffAt ℝ 1
      (fun Y : MatSpace => (((Matrix.of Y)ᵀ * L_mat * Matrix.of Y).det)⁻¹) X :=
    hcd_detA.inv hdetA_ne
  have hcd_Ainv : ∀ a b : Fin 2, ContDiffAt ℝ 1
      (fun Y : MatSpace => ((Matrix.of Y)ᵀ * L_mat * Matrix.of Y)⁻¹ a b) X := by
    intro a b
    have heq : (fun Y : MatSpace => ((Matrix.of Y)ᵀ * L_mat * Matrix.of Y)⁻¹ a b) =
        fun Y => (((Matrix.of Y)ᵀ * L_mat * Matrix.of Y).det)⁻¹ *
          (![![((Matrix.of Y)ᵀ * L_mat * Matrix.of Y) 1 1,
               -((Matrix.of Y)ᵀ * L_mat * Matrix.of Y) 0 1],
             ![-((Matrix.of Y)ᵀ * L_mat * Matrix.of Y) 1 0,
               ((Matrix.of Y)ᵀ * L_mat * Matrix.of Y) 0 0]] : Matrix (Fin 2) (Fin 2) ℝ) a b := by
      ext Y
      rw [inv_fin_two]
      rfl
    rw [heq]
    fin_cases a <;> fin_cases b
    · exact hcd_inv_det.mul (hcd_A 1 1)
    · exact hcd_inv_det.mul (hcd_A 0 1).neg
    · exact hcd_inv_det.mul (hcd_A 1 0).neg
    · exact hcd_inv_det.mul (hcd_A 0 0)
  have hcd_AinvT : ∀ a b : Fin 2, ContDiffAt ℝ 1
      (fun Y : MatSpace => (((Matrix.of Y)ᵀ * L_mat * Matrix.of Y)⁻¹)ᵀ a b) X :=
    fun a b => hcd_Ainv b a
  have hcd_M : ∀ a b : Fin 2, ContDiffAt ℝ 1
      (fun Y : MatSpace => ((Matrix.of Y)ᵀ * Matrix.of Y) a b) X :=
    contDiffAt_matMul hcd_PhiT hcd_Phi
  have hcd_prod : ∀ i j, ContDiffAt ℝ 1
      (fun Y : MatSpace =>
        ((Matrix.of Y - L_mat * Matrix.of Y * ((Matrix.of Y)ᵀ * L_mat * Matrix.of Y)⁻¹ *
          ((Matrix.of Y)ᵀ * Matrix.of Y)) *
          (((Matrix.of Y)ᵀ * L_mat * Matrix.of Y)⁻¹)ᵀ) i j) X := by
    have hcd_term := contDiffAt_matMul (contDiffAt_matMul hcd_LPhi hcd_Ainv) hcd_M
    have hcd_diff : ∀ i j, ContDiffAt ℝ 1
        (fun Y : MatSpace =>
          (Matrix.of Y - L_mat * Matrix.of Y * ((Matrix.of Y)ᵀ * L_mat * Matrix.of Y)⁻¹ *
            ((Matrix.of Y)ᵀ * Matrix.of Y)) i j) X :=
      fun i j => (hcd_Phi i j).sub (hcd_term i j)
    exact contDiffAt_matMul hcd_diff hcd_AinvT
  have hcd_F : ContDiffAt ℝ 1 tdField X := by
    rw [contDiffAt_pi]
    intro i
    rw [contDiffAt_pi]
    intro j
    have heq : (fun Y : MatSpace => tdField Y i j) =
        fun Y => (2 / 3 : ℝ) *
          ((Matrix.of Y - L_mat * Matrix.of Y * ((Matrix.of Y)ᵀ * L_mat * Matrix.of Y)⁻¹ *
            ((Matrix.of Y)ᵀ * Matrix.of Y)) *
            (((Matrix.of Y)ᵀ * L_mat * Matrix.of Y)⁻¹)ᵀ) i j := by
      ext Y
      simp only [tdField, tdRHS_simpl, Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    exact contDiffAt_const.mul (hcd_prod i j)
  exact hcd_F.contDiffWithinAt

lemma gramFiber_isCompact (M0 : Matrix (Fin 2) (Fin 2) ℝ) :
    IsCompact {X : MatSpace | (Matrix.of X)ᵀ * Matrix.of X = M0} := by
  let S : Set MatSpace := {X : MatSpace | (Matrix.of X)ᵀ * Matrix.of X = M0}
  have hclosed : IsClosed S := by
    have hcont : Continuous (fun X : MatSpace => (Matrix.of X)ᵀ * Matrix.of X) := by
      change Continuous (fun X : Matrix (Fin 3) (Fin 2) ℝ => Xᵀ * X)
      exact continuous_pi fun a => continuous_pi fun b => continuous_gram_entry a b
    exact isClosed_singleton.preimage hcont
  let R : ℝ := Real.sqrt (max (max (M0 0 0) (M0 1 1)) 0) + 1
  have hsub : S ⊆ Metric.closedBall (0 : MatSpace) R := by
    intro X hX
    rw [Metric.mem_closedBall, dist_zero_right]
    have hR : 0 ≤ R := by positivity
    rw [pi_norm_le_iff_of_nonneg hR]
    intro i
    rw [pi_norm_le_iff_of_nonneg hR]
    intro j
    rw [Real.norm_eq_abs]
    have hsq_le : (X i j) ^ 2 ≤ M0 j j := by
      have hdiag : ((Matrix.of X)ᵀ * Matrix.of X) j j = M0 j j :=
        congrFun (congrFun hX j) j
      have hsum : ∑ k : Fin 3, (X k j) ^ 2 = M0 j j := by
        simpa [Matrix.mul_apply, sq] using hdiag
      have hmem : (X i j) ^ 2 ≤ ∑ k : Fin 3, (X k j) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (X k j)) (Finset.mem_univ i)
      linarith
    have hmax : M0 j j ≤ max (max (M0 0 0) (M0 1 1)) 0 := by
      fin_cases j
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
    have habs : |X i j| ≤ Real.sqrt (max (max (M0 0 0) (M0 1 1)) 0) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hsq_le.trans hmax)
    linarith
  exact (isCompact_closedBall (0 : MatSpace) R).of_isClosed_subset hclosed hsub

lemma stitch_local_solutions {S : Set MatSpace} {h : ℝ} (hh_pos : 0 < h)
    (hlocal : ∀ y ∈ S, ∃ α : ℝ → MatSpace,
      α 0 = y ∧
      (∀ s ∈ Set.Ioo (-h) h, HasDerivAt α (tdField (α s)) s) ∧
      (∀ s ∈ Set.Icc (-(h / 2)) (h / 2), α s ∈ S))
    {x0 : MatSpace} (hx0 : x0 ∈ S) :
    ∃ sol : ℝ → MatSpace,
      sol 0 = x0 ∧ ∀ t ≥ 0, sol t ∈ S ∧ HasDerivAt sol (tdField (sol t)) t := by
  classical
  let δ : ℝ := h / 2
  have hδ_pos : 0 < δ := half_pos hh_pos
  let loc : MatSpace → ℝ → MatSpace := fun y =>
    if hy : y ∈ S then Classical.choose (hlocal y hy) else fun _ => y
  have hloc0 : ∀ y (hy : y ∈ S), loc y 0 = y := fun y hy => by
    simp only [loc, dif_pos hy]
    exact (Classical.choose_spec (hlocal y hy)).1
  have hloc_d : ∀ y (hy : y ∈ S), ∀ s ∈ Set.Ioo (-h) h,
      HasDerivAt (loc y) (tdField (loc y s)) s := fun y hy => by
    simp only [loc, dif_pos hy]
    exact (Classical.choose_spec (hlocal y hy)).2.1
  have hloc_S : ∀ y (hy : y ∈ S), ∀ s ∈ Set.Icc (-δ) δ, loc y s ∈ S := fun y hy => by
    simp only [loc, dif_pos hy]
    exact (Classical.choose_spec (hlocal y hy)).2.2
  let anchor : ℕ → MatSpace := Nat.rec x0 (fun _ y => loc y δ)
  have hanchor_S : ∀ n : ℕ, anchor n ∈ S := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih => exact hloc_S (anchor n) ih δ ⟨by linarith, le_rfl⟩
  let sol : ℝ → MatSpace := fun t =>
    if t < 0 then loc (anchor 0) t
    else loc (anchor ⌊t / δ⌋₊) (t - (⌊t / δ⌋₊ : ℝ) * δ)
  have hsol_at_zero : sol 0 = x0 := by
    have h0 : sol 0 = loc (anchor 0) 0 := by simp [sol]
    rw [h0, hloc0 _ (hanchor_S 0)]
    rfl
  have hsol_S : ∀ t ≥ 0, sol t ∈ S := by
    intro t ht
    have hnot : ¬ t < 0 := not_lt.mpr ht
    simp only [sol, if_neg hnot]
    have hdiv_nn : 0 ≤ t / δ := div_nonneg ht hδ_pos.le
    have hlo : (⌊t / δ⌋₊ : ℝ) * δ ≤ t := (le_div_iff₀ hδ_pos).mp (Nat.floor_le hdiv_nn)
    have hhi : t < ((⌊t / δ⌋₊ : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (t / δ))
    exact hloc_S (anchor ⌊t / δ⌋₊) (hanchor_S _) _ ⟨by linarith, by linarith⟩
  have hsol_deriv : ∀ t ≥ 0, HasDerivAt sol (tdField (sol t)) t := by
    intro t ht
    set n : ℕ := ⌊t / δ⌋₊
    have hdiv_nn : 0 ≤ t / δ := div_nonneg ht hδ_pos.le
    have hlo : (n : ℝ) * δ ≤ t := (le_div_iff₀ hδ_pos).mp (Nat.floor_le hdiv_nn)
    have hhi : t < ((n : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (t / δ))
    have hsol_t : sol t = loc (anchor n) (t - (n : ℝ) * δ) := by
      simp [sol, not_lt.mpr ht, n]
    by_cases ht0 : t = 0
    · subst ht0
      have hev : sol =ᶠ[nhds (0 : ℝ)] loc (anchor 0) := by
        filter_upwards [Ioo_mem_nhds (show -δ < 0 by linarith) hδ_pos] with s hs
        by_cases hlt : s < 0
        · simp [sol, hlt]
        · have hs_nn : 0 ≤ s := not_lt.mp hlt
          have hfl : ⌊s / δ⌋₊ = 0 := by
            rw [Nat.floor_eq_iff (div_nonneg hs_nn hδ_pos.le)]
            exact ⟨by simpa using div_nonneg hs_nn hδ_pos.le,
              by simpa using (div_lt_iff₀ hδ_pos).mpr (by linarith [hs.2])⟩
          simp [sol, hlt, hfl]
      have hd0 : HasDerivAt (loc (anchor 0)) (tdField (loc (anchor 0) 0)) 0 :=
        hloc_d (anchor 0) (hanchor_S 0) 0 ⟨by linarith, hh_pos⟩
      have heq0 : sol 0 = loc (anchor 0) 0 := by simp [sol]
      rw [heq0]
      exact hd0.congr_of_eventuallyEq hev
    · rcases lt_or_eq_of_le hlo with hlt_lo | heq_lo
      · have hev : sol =ᶠ[nhds t] fun s => loc (anchor n) (s - (n : ℝ) * δ) := by
          filter_upwards [Ioo_mem_nhds hlt_lo hhi] with s hs
          have hs_pos : 0 < s := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le) hs.1
          have hfl : ⌊s / δ⌋₊ = n := by
            rw [Nat.floor_eq_iff (div_nonneg hs_pos.le hδ_pos.le)]
            exact ⟨(le_div_iff₀ hδ_pos).mpr hs.1.le, (div_lt_iff₀ hδ_pos).mpr hs.2⟩
          simp [sol, not_lt.mpr hs_pos.le, hfl]
        have hloc_dt : HasDerivAt (loc (anchor n)) (tdField (loc (anchor n) (t - (n : ℝ) * δ)))
            (t - (n : ℝ) * δ) :=
          hloc_d (anchor n) (hanchor_S n) (t - (n : ℝ) * δ)
            ⟨by dsimp only [δ] at *; linarith, by dsimp only [δ] at *; linarith⟩
        have hcomp : HasDerivAt (fun s => loc (anchor n) (s - (n : ℝ) * δ))
            (tdField (loc (anchor n) (t - (n : ℝ) * δ))) t :=
          hloc_dt.comp_sub_const t ((n : ℝ) * δ)
        rw [hsol_t]
        exact hcomp.congr_of_eventuallyEq hev
      · have hn_ne : n ≠ 0 := by
          intro h0
          apply ht0
          rw [← heq_lo, h0]
          simp
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
        have hm_eq : n = m + 1 := hm
        have ht_eq : t = ((m : ℝ) + 1) * δ := by
          rw [← heq_lo, hm_eq]
          push_cast
          ring
        have hsub0 : t - ((m + 1 : ℕ) : ℝ) * δ = 0 := by
          rw [← hm_eq, heq_lo, sub_self]
        have hsub_δ : t - (m : ℝ) * δ = δ := by linarith [ht_eq]
        have hsol_seam : sol t = anchor (m + 1) := by
          rw [hsol_t, heq_lo, sub_self, hm_eq]
          exact hloc0 (anchor (m + 1)) (hanchor_S (m + 1))
        have hright : HasDerivWithinAt sol (tdField (sol t)) (Set.Ici t) t := by
          have hev : sol =ᶠ[nhdsWithin t (Set.Ici t)]
              fun s => loc (anchor (m + 1)) (s - ((m + 1 : ℕ) : ℝ) * δ) := by
            have hlt_up : t < ((m + 1 : ℕ) : ℝ) * δ + δ := by
              rw [← hm_eq]; linarith [heq_lo]
            have hmem : Set.Ico t (((m + 1 : ℕ) : ℝ) * δ + δ) ∈ nhdsWithin t (Set.Ici t) := by
              have : Set.Ico t (((m + 1 : ℕ) : ℝ) * δ + δ) =
                  Set.Ici t ∩ Set.Iio (((m + 1 : ℕ) : ℝ) * δ + δ) := rfl
              rw [this]
              exact inter_mem_nhdsWithin (Set.Ici t) (Iio_mem_nhds hlt_up)
            filter_upwards [hmem] with s hs
            have hs_nn : 0 ≤ s := ht.trans hs.1
            have hfl : ⌊s / δ⌋₊ = m + 1 := by
              rw [Nat.floor_eq_iff (div_nonneg hs_nn hδ_pos.le)]
              constructor
              · exact (le_div_iff₀ hδ_pos).mpr (by rw [← hm_eq]; exact heq_lo.le.trans hs.1)
              · exact (div_lt_iff₀ hδ_pos).mpr (by linarith [hs.2])
            simp [sol, not_lt.mpr hs_nn, hfl]
          have hd0 : HasDerivAt (loc (anchor (m + 1))) (tdField (anchor (m + 1)))
              (t - ((m + 1 : ℕ) : ℝ) * δ) := by
            rw [hsub0]
            have h0 := hloc_d (anchor (m + 1)) (hanchor_S (m + 1)) 0 ⟨by linarith, hh_pos⟩
            rwa [hloc0 (anchor (m + 1)) (hanchor_S (m + 1))] at h0
          have hcomp : HasDerivAt (fun s => loc (anchor (m + 1)) (s - ((m + 1 : ℕ) : ℝ) * δ))
              (tdField (anchor (m + 1))) t :=
            hd0.comp_sub_const t (((m + 1 : ℕ) : ℝ) * δ)
          have hval : sol t = loc (anchor (m + 1)) (t - ((m + 1 : ℕ) : ℝ) * δ) := by
            rw [hsol_seam, hsub0, hloc0 (anchor (m + 1)) (hanchor_S (m + 1))]
          rw [hsol_seam]
          exact hcomp.hasDerivWithinAt.congr_of_eventuallyEq hev hval
        have hleft : HasDerivWithinAt sol (tdField (sol t)) (Set.Iic t) t := by
          have hev : sol =ᶠ[nhdsWithin t (Set.Iic t)]
              fun s => loc (anchor m) (s - (m : ℝ) * δ) := by
            have hlt_lo : (m : ℝ) * δ < t := by linarith [ht_eq]
            have hmem : Set.Ioc ((m : ℝ) * δ) t ∈ nhdsWithin t (Set.Iic t) := by
              have : Set.Ioc ((m : ℝ) * δ) t = Set.Iic t ∩ Set.Ioi ((m : ℝ) * δ) := by
                ext s; simp [and_comm]
              rw [this]
              exact inter_mem_nhdsWithin (Set.Iic t) (Ioi_mem_nhds hlt_lo)
            filter_upwards [hmem] with s hs
            rcases lt_or_eq_of_le hs.2 with hlt_t | rfl
            · have hs_pos : 0 < s := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg m) hδ_pos.le) hs.1
              have hfl : ⌊s / δ⌋₊ = m := by
                rw [Nat.floor_eq_iff (div_nonneg hs_pos.le hδ_pos.le)]
                exact ⟨(le_div_iff₀ hδ_pos).mpr hs.1.le, (div_lt_iff₀ hδ_pos).mpr (by linarith [ht_eq])⟩
              simp [sol, not_lt.mpr hs_pos.le, hfl]
            · rw [hsub_δ, hsol_seam]
          have hdδ : HasDerivAt (loc (anchor m)) (tdField (anchor (m + 1))) (t - (m : ℝ) * δ) := by
            rw [hsub_δ]
            exact hloc_d (anchor m) (hanchor_S m) δ
              ⟨by dsimp only [δ]; linarith, by dsimp only [δ]; linarith⟩
          have hcomp : HasDerivAt (fun s => loc (anchor m) (s - (m : ℝ) * δ))
              (tdField (anchor (m + 1))) t :=
            hdδ.comp_sub_const t ((m : ℝ) * δ)
          have hval : sol t = loc (anchor m) (t - (m : ℝ) * δ) := by
            rw [hsub_δ, hsol_seam]
          rw [hsol_seam]
          exact hcomp.hasDerivWithinAt.congr_of_eventuallyEq hev hval
        have hunion := hleft.union hright
        rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        exact hunion
  exact ⟨sol, hsol_at_zero, fun t ht => ⟨hsol_S t ht, hsol_deriv t ht⟩⟩

lemma exists_global_solution (Φ0 : Matrix (Fin 3) (Fin 2) ℝ) (hΦ0 : FullColRank Φ0) :
    ∃ Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ,
      Φ 0 = Φ0 ∧ ∀ t ≥ 0, FullColRank (Φ t) ∧ EntryDeriv Φ (tdRHS (Φ t)) t := by
  set M0 : Matrix (Fin 2) (Fin 2) ℝ := Φ0ᵀ * Φ0
  set S : Set MatSpace := {X : MatSpace | (Matrix.of X)ᵀ * Matrix.of X = M0}
  have hM0_det : 0 < M0.det := gram_det_pos_of_fullColRank hΦ0
  have hS_rank : ∀ X ∈ S, FullColRank (Matrix.of X) := by
    intro X hX
    apply fullColRank_of_gram_det_ne_zero
    rw [hX]
    exact ne_of_gt hM0_det
  have hS_sub : S ⊆ detNonzeroSet := fun X hX =>
    isUnit_iff_ne_zero.mp (assumption1_holds (hS_rank X hX))
  have hS_comp : IsCompact S := gramFiber_isCompact M0
  have hX0_mem : Matrix.of.symm Φ0 ∈ S := rfl
  have hrad : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (2 * r) ⊆ detNonzeroSet := by
    intro x hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp detNonzeroSet_isOpen x (hS_sub hx)
    refine ⟨ρ / 3, by linarith, fun y hy => hball ?_⟩
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hy
    linarith
  choose rad hrad_pos hrad_sub using fun x (hx : x ∈ S) => hrad x hx
  have hcover : S ⊆ ⋃ x : S, Metric.ball x.1 (rad x.1 x.2) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad_pos x hx)⟩
  obtain ⟨t, ht_cov⟩ := hS_comp.elim_finite_subcover
    (fun x : S => Metric.ball x.1 (rad x.1 x.2))
    (fun _ => Metric.isOpen_ball) hcover
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := ht_cov hX0_mem
    simp [hemp] at h0
  let ε : ℝ := t.inf' ht_ne (fun x => rad x.1 x.2)
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff ht_ne).mpr fun x _ => hrad_pos x.1 x.2
  let K_nbhd : Set MatSpace := ⋃ x ∈ t, Metric.closedBall x.1 (2 * rad x.1 x.2)
  have hK_comp : IsCompact K_nbhd :=
    t.isCompact_biUnion fun x _ => isCompact_closedBall _ _
  have hK_sub : K_nbhd ⊆ detNonzeroSet := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨x, _, hball⟩
    exact hrad_sub x.1 x.2 hball
  have hball_sub_K : ∀ y ∈ S, Metric.closedBall y ε ⊆ K_nbhd := by
    intro y hy z hz
    rcases Set.mem_iUnion₂.mp (ht_cov hy) with ⟨x, hxt, hyx⟩
    refine Set.mem_iUnion₂.mpr ⟨x, hxt, ?_⟩
    rw [Metric.mem_closedBall] at hz ⊢
    rw [Metric.mem_ball] at hyx
    have hε_le : ε ≤ rad x.1 x.2 := Finset.inf'_le (fun a : S => rad a.1 a.2) hxt
    calc dist z x.1 ≤ dist z y + dist y x.1 := dist_triangle _ _ _
      _ ≤ ε + rad x.1 x.2 := add_le_add hz hyx.le
      _ ≤ 2 * rad x.1 x.2 := by linarith
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn
    (tdField_contDiffOn.continuousOn.mono hK_sub)
  let Lb : NNReal := ⟨max B 0, le_max_right _ _⟩
  have hLb_bound : ∀ z ∈ K_nbhd, ‖tdField z‖ ≤ Lb := fun z hz =>
    (hB z hz).trans (le_max_left _ _)
  obtain ⟨D, hD⟩ := hK_comp.exists_bound_of_continuousOn
    ((tdField_contDiffOn.continuousOn_fderiv_of_isOpen detNonzeroSet_isOpen le_rfl).mono hK_sub)
  let Kb : NNReal := ⟨max D 0, le_max_right _ _⟩
  have hKb_bound : ∀ z ∈ K_nbhd, ‖fderiv ℝ tdField z‖₊ ≤ Kb := by
    intro z hz
    exact_mod_cast (hD z hz).trans (le_max_left D 0)
  let h : ℝ := ε / ((Lb : ℝ) + 1)
  have hden : 0 < (Lb : ℝ) + 1 := add_pos_of_nonneg_of_pos Lb.coe_nonneg zero_lt_one
  have hh_pos : 0 < h := div_pos hε_pos hden
  have hlocal : ∀ y ∈ S, ∃ α : ℝ → MatSpace,
      α 0 = y ∧
      (∀ s ∈ Set.Ioo (-h) h, HasDerivAt α (tdField (α s)) s) ∧
      (∀ s ∈ Set.Icc (-(h / 2)) (h / 2), α s ∈ S) := by
    intro y hy
    let aNN : NNReal := ⟨ε, hε_pos.le⟩
    have hball_K : Metric.closedBall y (aNN : ℝ) ⊆ K_nbhd := hball_sub_K y hy
    have hball_U : Metric.closedBall y (aNN : ℝ) ⊆ detNonzeroSet := hball_K.trans hK_sub
    have hbdd : ∀ z ∈ Metric.closedBall y (aNN : ℝ), ‖tdField z‖ ≤ (Lb : ℝ) :=
      fun z hz => hLb_bound z (hball_K hz)
    have hdiff : ∀ z ∈ Metric.closedBall y (aNN : ℝ), DifferentiableAt ℝ tdField z := by
      intro z hz
      exact (tdField_contDiffOn z (hball_U hz)).contDiffAt
        (detNonzeroSet_isOpen.mem_nhds (hball_U hz)) |>.differentiableAt le_rfl
    have hlip : LipschitzOnWith Kb tdField (Metric.closedBall y (aNN : ℝ)) :=
      Convex.lipschitzOnWith_of_nnnorm_fderiv_le hdiff
        (fun z hz => hKb_bound z (hball_K hz)) (convex_closedBall y (aNN : ℝ))
    let t0 : Set.Icc (-h) h := ⟨0, ⟨by linarith, hh_pos.le⟩⟩
    have htime : (Lb : ℝ) * max (h - (t0 : ℝ)) ((t0 : ℝ) - (-h)) ≤ (aNN : ℝ) - (0 : NNReal) := by
      change (Lb : ℝ) * max (h - 0) (0 - -h) ≤ ε - 0
      have hmax : max (h - 0) (0 - -h) = h := by simp [h]
      rw [hmax, sub_zero]
      dsimp only [h]
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith [Lb.coe_nonneg, hε_pos]
    have hpl : IsPicardLindelof (fun _ => tdField) t0 y aNN 0 Lb Kb :=
      IsPicardLindelof.of_time_independent hbdd hlip htime
    obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (Metric.mem_closedBall_self le_rfl)
    let α : ℝ → MatSpace := β.compProj
    have hα0 : α 0 = y := by
      change β.compProj (t0 : ℝ) = y
      rw [ODE.FunSpace.compProj_val, ← hβ, ODE.FunSpace.next_apply₀]
    have hα_ball : ∀ s : ℝ, α s ∈ Metric.closedBall y (aNN : ℝ) :=
      fun _ => β.compProj_mem_closedBall hpl.mul_max_le
    have hα_deriv_Icc : ∀ s ∈ Set.Icc (-h) h, HasDerivWithinAt α (tdField (α s)) (Set.Icc (-h) h) s := by
      intro s hs
      apply (ODE.hasDerivWithinAt_picard_Icc t0.2 hpl.continuousOn_uncurry
        β.continuous_compProj.continuousOn (fun _ _ => hα_ball _) y hs).congr_of_mem _ hs
      intro s' hs'
      change β.compProj s' = ODE.picard (fun _ => tdField) t0 y β.compProj s'
      nth_rw 1 [← hβ]
      rw [ODE.FunSpace.compProj_of_mem hs', ODE.FunSpace.next_apply]
    have hα_deriv_Ioo : ∀ s ∈ Set.Ioo (-h) h, HasDerivAt α (tdField (α s)) s :=
      fun s hs => (hα_deriv_Icc s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hα_S : ∀ s ∈ Set.Icc (-(h / 2)) (h / 2), α s ∈ S := by
      intro s hs
      have hsub_Ioo : ∀ u ∈ Set.Icc (-(h / 2)) (h / 2), u ∈ Set.Ioo (-h) h := fun u hu =>
        ⟨by linarith [hu.1, hh_pos], by linarith [hu.2, hh_pos]⟩
      have hgram := gram_conserved_on_Icc (Φ := fun u => Matrix.of (α u))
        (a := -(h / 2)) (b := h / 2) (t0 := 0) (t := s)
        (fun u _ => isUnit_iff_ne_zero.mpr (hball_U (hα_ball u)))
        (fun u hu => hα_deriv_Ioo u (hsub_Ioo u hu))
        ⟨by linarith, by linarith⟩ hs
      dsimp only at hgram
      change (Matrix.of (α s))ᵀ * Matrix.of (α s) = M0
      rw [hgram, hα0]
      exact hy
    exact ⟨α, hα0, hα_deriv_Ioo, hα_S⟩
  obtain ⟨sol, hsol0, hsol⟩ := stitch_local_solutions hh_pos hlocal hX0_mem
  refine ⟨fun t => Matrix.of (sol t), ?_, fun t ht => ⟨hS_rank (sol t) (hsol t ht).1, (hsol t ht).2⟩⟩
  change Matrix.of (sol 0) = Φ0
  rw [hsol0]
  rfl

-- 6C. Positive invariance of badOpenSet, Gronwall decay, and non-convergence to Pi_U.

lemma positive_invariance_and_decay {Φ0 : Matrix (Fin 3) (Fin 2) ℝ} (hΦ0 : Φ0 ∈ badOpenSet)
    {Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ} (h0 : Φ 0 = Φ0)
    (hsol : ∀ t ≥ 0, FullColRank (Φ t) ∧ EntryDeriv Φ (tdRHS (Φ t)) t) :
    (∀ t ≥ 0, lyapV (Φ t) < rho_c ∧ 0 < unitNormal (Φ t) 2) ∧
    (∀ t ≥ 0, lyapV (Φ t) ≤ Real.exp (-t / 72) * lyapV Φ0) := by
  let v : ℝ → ℝ := fun t => lyapV (Φ t)
  let u3 : ℝ → ℝ := fun t => unitNormal (Φ t) 2
  have hgram : ∀ t ≥ 0, (Φ t)ᵀ * Φ t = Φ0ᵀ * Φ0 := by
    intro t ht
    rw [gram_conserved_Ici hsol ht, h0]
  have hfrob : ∀ t ≥ 0, frobNorm ((Φ t)ᵀ * Φ t - 1) ≤ delta_c := by
    intro t ht
    rw [hgram t ht]
    exact hΦ0.2.1.le
  have hcont_u3 : ∀ t ≥ 0, ContinuousAt u3 t := by
    intro t ht
    have hd := hasDerivAt_unitNormal_eq (hsol t ht).1 (hsol t ht).2
    exact ((hasDerivAt_pi.mp hd) 2).continuousAt
  have hcont_v : ∀ t ≥ 0, ContinuousAt v t := by
    intro t ht
    have hdet_pos : 0 < ((Φ t)ᵀ * Φ t).det := gram_det_pos_of_fullColRank (hsol t ht).1
    have hdet_cont : ContinuousAt (fun s => ((Φ s)ᵀ * Φ s).det) t :=
      (hasDerivAt_gram_det_zero (assumption1_holds (hsol t ht).1) (hsol t ht).2).continuousAt
    have hev_pos : ∀ᶠ s in nhds t, 0 < ((Φ s)ᵀ * Φ s).det :=
      hdet_cont.eventually (Ioi_mem_nhds hdet_pos)
    have hev_eq : v =ᶠ[nhds t] (fun s => dotProduct (xVec (Φ s)) (K_mat.mulVec (xVec (Φ s)))) := by
      filter_upwards [hev_pos] with s hs
      exact lyapV_eq_quad (fullColRank_of_gram_det_ne_zero (ne_of_gt hs))
    have hdu := hasDerivAt_unitNormal_eq (hsol t ht).1 (hsol t ht).2
    have hx0 : ContinuousAt (fun s => xVec (Φ s) 0) t := ((hasDerivAt_pi.mp hdu) 0).continuousAt
    have hx1 : ContinuousAt (fun s => xVec (Φ s) 1) t := ((hasDerivAt_pi.mp hdu) 1).continuousAt
    have hquad_cont : ContinuousAt (fun s => dotProduct (xVec (Φ s)) (K_mat.mulVec (xVec (Φ s)))) t := by
      have hfun : (fun s => dotProduct (xVec (Φ s)) (K_mat.mulVec (xVec (Φ s)))) =
          fun s => 6 * (xVec (Φ s) 0 * xVec (Φ s) 0) - 6 * (xVec (Φ s) 0 * xVec (Φ s) 1) +
            2 * (xVec (Φ s) 1 * xVec (Φ s) 1) := by
        ext s
        simp [K_mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
      rw [hfun]
      exact (((continuousAt_const.mul (hx0.mul hx0)).sub
        (continuousAt_const.mul (hx0.mul hx1))).add (continuousAt_const.mul (hx1.mul hx1)))
    exact hquad_cont.congr hev_eq.symm
  have hv0 : v 0 < rho_c := by
    change lyapV (Φ 0) < rho_c
    rw [h0]
    exact hΦ0.2.2
  have hu30 : 0 < u3 0 := by
    change 0 < unitNormal (Φ 0) 2
    rw [h0, u3_eq_topBlock_det_div]
    have hdet_pos : 0 < (Φ0ᵀ * Φ0).det := gram_det_pos_of_fullColRank (badOpenSet_subset_fullColRank hΦ0)
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdet_pos)) hΦ0.1
  have hv_nonneg : ∀ t ≥ 0, 0 ≤ v t := by
    intro t ht
    change 0 ≤ lyapV (Φ t)
    rw [lyapV_eq_quad (hsol t ht).1]
    have hlow := K_sos_lower (xVec (Φ t))
    nlinarith [sq_nonneg (xVec (Φ t) 0), sq_nonneg (xVec (Φ t) 1)]
  -- Step 1: First-exit-time contradiction proves positive invariance.
  have hinv : ∀ t ≥ 0, v t < rho_c ∧ 0 < u3 t := by
    by_contra hnot
    push_neg at hnot
    let S_bad : Set ℝ := {t : ℝ | 0 ≤ t ∧ (rho_c ≤ v t ∨ u3 t ≤ 0)}
    have hS_ne : S_bad.Nonempty := by
      obtain ⟨t, ht, hbad⟩ := hnot
      by_cases hlt : v t < rho_c
      · exact ⟨t, ht, Or.inr (hbad hlt)⟩
      · exact ⟨t, ht, Or.inl (not_lt.mp hlt)⟩
    have hS_bdd : BddBelow S_bad := ⟨0, fun _ h => h.1⟩
    set t_star : ℝ := sInf S_bad
    have ht_star_nn : 0 ≤ t_star := le_csInf hS_ne fun _ h => h.1
    have ht_star_mem : t_star ∈ S_bad := by
      by_contra hnot_mem
      have hstrict : v t_star < rho_c ∧ 0 < u3 t_star := by
        by_contra h1
        apply hnot_mem
        refine ⟨ht_star_nn, ?_⟩
        by_cases hv : v t_star < rho_c
        · exact Or.inr (not_lt.mp fun hu => h1 ⟨hv, hu⟩)
        · exact Or.inl (not_lt.mp hv)
      have hev_v : ∀ᶠ s in nhds t_star, v s < rho_c :=
        (hcont_v t_star ht_star_nn).eventually (Iio_mem_nhds hstrict.1)
      have hev_u : ∀ᶠ s in nhds t_star, 0 < u3 s :=
        (hcont_u3 t_star ht_star_nn).eventually (Ioi_mem_nhds hstrict.2)
      obtain ⟨η, hη_pos, hη_ball⟩ := Metric.eventually_nhds_iff.mp (hev_v.and hev_u)
      obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (show t_star < t_star + η by linarith)
      have hs_ge : t_star ≤ s := csInf_le hS_bdd hs_mem
      have hdist : dist s t_star < η := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith
      have hgood := hη_ball hdist
      rcases hs_mem.2 with hv_bad | hu_bad
      · linarith [hgood.1]
      · linarith [hgood.2]
    have ht_star_pos : 0 < t_star := by
      rcases eq_or_lt_of_le ht_star_nn with hzero | hpos
      · exfalso
        rw [← hzero] at ht_star_mem
        rcases ht_star_mem.2 with hv_bad | hu_bad
        · linarith
        · linarith
      · exact hpos
    have hbefore : ∀ t ∈ Set.Ico 0 t_star, v t < rho_c ∧ 0 < u3 t := by
      intro t ht
      have hnot_mem : t ∉ S_bad := fun hmem => (csInf_le hS_bdd hmem).not_gt ht.2
      by_contra h1
      apply hnot_mem
      refine ⟨ht.1, ?_⟩
      by_cases hv : v t < rho_c
      · exact Or.inr (not_lt.mp fun hu => h1 ⟨hv, hu⟩)
      · exact Or.inl (not_lt.mp hv)
    have hv_star_le : v t_star ≤ rho_c := by
      by_contra hgt
      push_neg at hgt
      obtain ⟨η, hη_pos, hη_ball⟩ := Metric.eventually_nhds_iff.mp
        ((hcont_v t_star ht_star_nn).eventually (Ioi_mem_nhds hgt))
      let s : ℝ := max 0 (t_star - η / 2)
      have hs_mem : s ∈ Set.Ico 0 t_star := ⟨le_max_left _ _, max_lt ht_star_pos (by linarith)⟩
      have hdist : dist s t_star < η := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hs_mem.2])]
        have : t_star - η / 2 ≤ s := le_max_right _ _
        linarith
      linarith [(hbefore s hs_mem).1, hη_ball hdist]
    have hu3_star_nn : 0 ≤ u3 t_star := by
      by_contra hlt
      push_neg at hlt
      obtain ⟨η, hη_pos, hη_ball⟩ := Metric.eventually_nhds_iff.mp
        ((hcont_u3 t_star ht_star_nn).eventually (Iio_mem_nhds hlt))
      let s : ℝ := max 0 (t_star - η / 2)
      have hs_mem : s ∈ Set.Ico 0 t_star := ⟨le_max_left _ _, max_lt ht_star_pos (by linarith)⟩
      have hdist : dist s t_star < η := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hs_mem.2])]
        have : t_star - η / 2 ≤ s := le_max_right _ _
        linarith
      linarith [(hbefore s hs_mem).2, hη_ball hdist]
    have hIcc_bounds : ∀ t ∈ Set.Icc 0 t_star, xNorm (Φ t) ≤ r_c ∧ 0 < u3 t := by
      intro t ht
      have hvt_le : v t ≤ rho_c := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hv_star_le
        · exact (hbefore t ⟨ht.1, hlt⟩).1.le
      have hu3_nn : 0 ≤ u3 t := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hu3_star_nn
        · exact (hbefore t ⟨ht.1, hlt⟩).2.le
      have hxsq_le : (xNorm (Φ t)) ^ 2 ≤ r_c ^ 2 := by
        have hlow := K_sos_lower (xVec (Φ t))
        rw [← lyapV_eq_quad (hsol t ht.1).1, ← vecNorm2_sq_coords, vecNorm2_xVec] at hlow
        change (1 / 3 : ℝ) * (xNorm (Φ t)) ^ 2 ≤ v t at hlow
        unfold rho_c at hvt_le
        linarith
      have hx_le : xNorm (Φ t) ≤ r_c := by
        have hr_nn : 0 ≤ r_c := by unfold r_c; norm_num
        nlinarith [Real.sqrt_nonneg (xNormSq (Φ t))]
      have hu3_pos : 0 < u3 t := by
        have h1 := unitNormal_dot_self (hsol t ht.1).1
        have hxsq_eq : (xNorm (Φ t)) ^ 2 = (unitNormal (Φ t) 0) ^ 2 + (unitNormal (Φ t) 1) ^ 2 := by
          rw [xNorm, Real.sq_sqrt (by unfold xNormSq; positivity)]
          rfl
        have hu3_sq : (u3 t) ^ 2 = 1 - (xNorm (Φ t)) ^ 2 := by
          change (unitNormal (Φ t) 2) ^ 2 = 1 - (xNorm (Φ t)) ^ 2
          simp only [dotProduct, Fin.sum_univ_three] at h1
          linarith
        have hu3_sq_pos : 0 < (u3 t) ^ 2 := by
          rw [hu3_sq]
          unfold r_c at hxsq_le
          linarith
        nlinarith
      exact ⟨hx_le, hu3_pos⟩
    have hv_star_eq : v t_star = rho_c := by
      have hu3_star_pos : 0 < u3 t_star := (hIcc_bounds t_star ⟨ht_star_nn, le_rfl⟩).2
      rcases ht_star_mem.2 with hv_ge | hu_le
      · linarith
      · linarith
    have hderiv_nonpos : ∀ t ∈ Set.Icc 0 t_star, ∃ d : ℝ, HasDerivAt v d t ∧ d ≤ 0 := by
      intro t ht
      obtain ⟨d, hd, _, hd_le⟩ := lyapV_deriv_le (hsol t ht.1).1 (hsol t ht.1).2 (hfrob t ht.1)
        (hIcc_bounds t ht).2 (hIcc_bounds t ht).1
      exact ⟨d, hd, hd_le.trans (by linarith [hv_nonneg t ht.1])⟩
    have hv_cont_Icc : ContinuousOn v (Set.Icc 0 t_star) :=
      fun t ht => (hcont_v t ht.1).continuousWithinAt
    have hv_diff_Ioo : ∀ t ∈ Set.Ioo 0 t_star, HasDerivAt v (deriv v t) t := by
      intro t ht
      obtain ⟨d, hd, _⟩ := hderiv_nonpos t ⟨ht.1.le, ht.2.le⟩
      rwa [hd.deriv]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope v (deriv v) ht_star_pos hv_cont_Icc hv_diff_Ioo
    obtain ⟨d, hd, hd_le⟩ := hderiv_nonpos c ⟨hc.1.le, hc.2.le⟩
    rw [hd.deriv] at hslope
    have hnum_le : v t_star - v 0 ≤ 0 := by
      have hdiv_le : (v t_star - v 0) / (t_star - 0) ≤ 0 := by linarith
      rw [sub_zero, div_nonpos_iff] at hdiv_le
      rcases hdiv_le with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact h1
    linarith
  -- Step 2: Exponential decay via Gronwall / integrating factor e^(t / 72) * v(t).
  have hdecay : ∀ t ≥ 0, v t ≤ Real.exp (-t / 72) * lyapV Φ0 := by
    intro t ht
    have hx_le : ∀ s ≥ 0, xNorm (Φ s) ≤ r_c := by
      intro s hs
      have hlow := K_sos_lower (xVec (Φ s))
      rw [← lyapV_eq_quad (hsol s hs).1, ← vecNorm2_sq_coords, vecNorm2_xVec] at hlow
      have hvs := (hinv s hs).1
      unfold rho_c at hvs
      have hr_nn : 0 ≤ r_c := by unfold r_c; norm_num
      nlinarith [Real.sqrt_nonneg (xNormSq (Φ s))]
    let w : ℝ → ℝ := fun s => Real.exp (s / 72) * v s
    have hw_deriv : ∀ s ≥ 0, ∃ dw : ℝ, HasDerivAt w dw s ∧ dw ≤ 0 := by
      intro s hs
      obtain ⟨d, hd, _, hd_le⟩ := lyapV_deriv_le (hsol s hs).1 (hsol s hs).2 (hfrob s hs)
        (hinv s hs).2 (hx_le s hs)
      have hexp_d : HasDerivAt (fun u => Real.exp (u / 72)) (Real.exp (s / 72) * (1 / 72)) s := by
        have hlin : HasDerivAt (fun u : ℝ => u / 72) (1 / 72) s := by
          simpa using (hasDerivAt_id s).div_const (72 : ℝ)
        simpa [mul_comm] using (Real.hasDerivAt_exp (s / 72)).comp s hlin
      refine ⟨Real.exp (s / 72) * (1 / 72) * v s + Real.exp (s / 72) * d, hexp_d.mul hd, ?_⟩
      have hexp_pos : 0 < Real.exp (s / 72) := Real.exp_pos _
      nlinarith
    have hw_le : w t ≤ w 0 := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact le_rfl
      · have hw_cont : ContinuousOn w (Set.Icc 0 t) := fun s hs => by
          obtain ⟨dw, hdw, _⟩ := hw_deriv s hs.1
          exact hdw.continuousAt.continuousWithinAt
        have hw_diff : ∀ s ∈ Set.Ioo 0 t, HasDerivAt w (deriv w s) s := fun s hs => by
          obtain ⟨dw, hdw, _⟩ := hw_deriv s hs.1.le
          rwa [hdw.deriv]
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope w (deriv w) ht_pos hw_cont hw_diff
        obtain ⟨dw, hdw, hdw_le⟩ := hw_deriv c hc.1.le
        rw [hdw.deriv] at hslope
        have hdiv_le : (w t - w 0) / (t - 0) ≤ 0 := by linarith
        rw [sub_zero, div_nonpos_iff] at hdiv_le
        rcases hdiv_le with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
    have hw0 : w 0 = lyapV Φ0 := by
      simp [w, v, h0]
    rw [hw0] at hw_le
    have hexp_pos : 0 < Real.exp (-t / 72) := Real.exp_pos _
    have hprod : Real.exp (-t / 72) * Real.exp (t / 72) = 1 := by
      rw [← Real.exp_add]
      have : -t / 72 + t / 72 = 0 := by ring
      rw [this, Real.exp_zero]
    calc v t = Real.exp (-t / 72) * w t := by
          dsimp only [w]
          rw [← mul_assoc, hprod, one_mul]
      _ ≤ Real.exp (-t / 72) * lyapV Φ0 := mul_le_mul_of_nonneg_left hw_le hexp_pos.le
  exact ⟨hinv, hdecay⟩

lemma tendsto_PiV_and_PiU {Φ0 : Matrix (Fin 3) (Fin 2) ℝ} (hΦ0 : Φ0 ∈ badOpenSet)
    {Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ} (h0 : Φ 0 = Φ0)
    (hsol : ∀ t ≥ 0, FullColRank (Φ t) ∧ EntryDeriv Φ (tdRHS (Φ t)) t) :
    Filter.Tendsto (fun t => ‖eucCLM (orthProj (Φ t) - Pi_V)‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => ‖eucCLM (orthProj (Φ t) - Pi_U)‖) Filter.atTop
      (nhds (Real.sqrt (761 / 762))) ∧
    ¬ Filter.Tendsto (fun t => ‖eucCLM (orthProj (Φ t) - Pi_U)‖) Filter.atTop (nhds 0) := by
  have hdecay := (positive_invariance_and_decay hΦ0 h0 hsol).2
  have htoV : Filter.Tendsto (fun t => ‖eucCLM (orthProj (Φ t) - Pi_V)‖) Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun t => Real.sqrt (3 * (Real.exp (-t / 72) * lyapV Φ0)))
        Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-t / 72)) Filter.atTop (nhds 0) := by
        have hlin : Filter.Tendsto (fun t : ℝ => -t / 72) Filter.atTop Filter.atBot := by
          rw [Filter.tendsto_atBot]
          intro b
          rw [Filter.eventually_atTop]
          exact ⟨-72 * b, fun t ht => by linarith⟩
        exact Real.tendsto_exp_atBot.comp hlin
      have hmul : Filter.Tendsto (fun t : ℝ => 3 * (Real.exp (-t / 72) * lyapV Φ0))
          Filter.atTop (nhds 0) := by
        simpa using (hexp.mul_const (lyapV Φ0)).const_mul (3 : ℝ)
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hmul
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
    · rw [Filter.eventually_atTop]
      refine ⟨0, fun t ht => ?_⟩
      rw [dist_orthProj_PiV (hsol t ht).1]
      have hlow := K_sos_lower (xVec (Φ t))
      rw [← lyapV_eq_quad (hsol t ht).1, ← vecNorm2_sq_coords, vecNorm2_xVec] at hlow
      have hle : (xNorm (Φ t)) ^ 2 ≤ 3 * (Real.exp (-t / 72) * lyapV Φ0) := by
        linarith [hdecay t ht]
      rw [← Real.sqrt_sq (show 0 ≤ xNorm (Φ t) from Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt hle
  have htoU : Filter.Tendsto (fun t => ‖eucCLM (orthProj (Φ t) - Pi_U)‖) Filter.atTop
      (nhds (Real.sqrt (761 / 762))) := by
    rw [← dist_PiV_PiU]
    rw [Metric.tendsto_atTop] at htoV ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htoV ε hε
    refine ⟨N, fun t ht => ?_⟩
    have hdiff : eucCLM (orthProj (Φ t) - Pi_U) - eucCLM (Pi_V - Pi_U) =
        eucCLM (orthProj (Φ t) - Pi_V) := by
      ext v i
      simp [eucCLM]
    have htri : |‖eucCLM (orthProj (Φ t) - Pi_U)‖ - ‖eucCLM (Pi_V - Pi_U)‖| ≤
        ‖eucCLM (orthProj (Φ t) - Pi_V)‖ := by
      rw [← hdiff]
      exact abs_norm_sub_norm_le _ _
    have hNt := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hNt
    rw [Real.dist_eq]
    exact lt_of_le_of_lt htri hNt
  have hnot0 : ¬ Filter.Tendsto (fun t => ‖eucCLM (orthProj (Φ t) - Pi_U)‖) Filter.atTop (nhds 0) := by
    intro hzero
    have heq := tendsto_nhds_unique htoU hzero
    exact (ne_of_gt sqrt_761_762_pos) heq
  exact ⟨htoV, htoU, hnot0⟩

end

end FrontierRL.BootstrappedTD454

-- Section 7: Certificate targets and verified terminal declarations.

namespace FrontierRL.BootstrappedTD454.Certificate

open scoped Matrix
open FrontierRL.BootstrappedTD454

def modelAdmissible : Prop :=
  (∀ i j, 0 ≤ P_mat i j) ∧
  (∀ i, ∑ j : Fin 3, P_mat i j = 1) ∧
  (0 < gamma ∧ gamma < 1) ∧
  (Xi_mat = (1 / 3 : ℝ) • 1 ∧ G_mat = 1 ∧ L_mat = 1 - gamma • P_mat) ∧
  (V_eig.det ≠ 0 ∧ P_mat * V_eig = V_eig * Matrix.diagonal eigVals ∧
    (1 : ℝ) > 19 / 20 ∧ (19 / 20 : ℝ) > 0) ∧
  (∀ z : Fin 3 → ℝ, z ≠ 0 → 0 < dotProduct z (L_mat.mulVec z)) ∧
  (∀ Φ : Matrix (Fin 3) (Fin 2) ℝ, FullColRank Φ → IsUnit (Φᵀ * Xi_mat * L_mat * Φ).det)

theorem checkedModel : modelAdmissible :=
  ⟨P_nonneg, P_row_sum, gamma_mem_Ioo, ⟨rfl, rfl, rfl⟩,
    ⟨V_eig_det_ne_zero, P_diag, spectral_gap.1, spectral_gap.2⟩,
    fun _ hz => L_quad_pos hz, fun _ hΦ => assumption1_holds hΦ⟩

def projectors : Prop :=
  (Pi_Uᵀ = Pi_U ∧ Pi_U * Pi_U = Pi_U ∧
    Pi_U.mulVec v1 = v1 ∧ Pi_U.mulVec v2 = v2 ∧ Pi_U.mulVec u_U = 0 ∧ u_U ≠ 0 ∧
    LinearMap.range Pi_U.mulVecLin = Submodule.span ℝ ({v1, v2} : Set (Fin 3 → ℝ))) ∧
  (Pi_Vᵀ = Pi_V ∧ Pi_V * Pi_V = Pi_V ∧
    Pi_V.mulVec e1 = e1 ∧ Pi_V.mulVec e2 = e2 ∧ Pi_V.mulVec e3 = 0 ∧ e3 ≠ 0 ∧
    LinearMap.range Pi_V.mulVecLin = Submodule.span ℝ ({e1, e2} : Set (Fin 3 → ℝ))) ∧
  (∀ Φ : Matrix (Fin 3) (Fin 2) ℝ, FullColRank Φ →
    (orthProj Φ)ᵀ = orthProj Φ ∧ orthProj Φ * orthProj Φ = orthProj Φ ∧
    orthProj Φ * Φ = Φ ∧
    orthProj Φ = 1 - Matrix.vecMulVec (unitNormal Φ) (unitNormal Φ) ∧
    ‖(Matrix.toEuclideanLin (orthProj Φ - Pi_V)).toContinuousLinearMap‖ = xNorm Φ) ∧
  (‖(Matrix.toEuclideanLin (Pi_V - Pi_U)).toContinuousLinearMap‖ = Real.sqrt (761 / 762) ∧
    0 < Real.sqrt (761 / 762))

theorem checkedProjectors : projectors :=
  ⟨⟨Pi_U_symm, Pi_U_idem, Pi_U_mulVec_v1, Pi_U_mulVec_v2, Pi_U_mulVec_u_U, u_U_ne_zero, Pi_U_range⟩,
   ⟨Pi_V_symm, Pi_V_idem, Pi_V_mulVec_e1, Pi_V_mulVec_e2, Pi_V_mulVec_e3, e3_ne_zero, Pi_V_range⟩,
   fun _ hΦ => ⟨orthProj_symm hΦ, orthProj_idem hΦ, orthProj_mul_self hΦ,
     orthProj_eq_one_sub_vecMulVec hΦ, dist_orthProj_PiV hΦ⟩,
   ⟨dist_PiV_PiU, sqrt_761_762_pos⟩⟩

def dynamics : Prop :=
  (∀ Φ : Matrix (Fin 3) (Fin 2) ℝ,
    tdRHS Φ = -(2 / 3 : ℝ) • ((L_mat * Φ * tdHead Φ - 1) * (tdHead Φ)ᵀ)) ∧
  (∀ Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ,
    (∀ t ≥ 0, FullColRank (Φ t) ∧
      HasDerivAt (fun s i j => Φ s i j) (fun i j => tdRHS (Φ t) i j) t) →
    (∀ t ≥ 0, (Φ t)ᵀ * Φ t = (Φ 0)ᵀ * Φ 0) ∧
    (∀ t ≥ 0, 0 < unitNormal (Φ t) 2 →
      IsUnit (topBlock (Φ t)).det ∧
      IsUnit (Ltilde (xVec (Φ t))).det ∧
      HasDerivAt (fun s => xVec (Φ s))
        ((2 / 3 : ℝ) •
          (E1Mat (Φ t) * (Ltilde (xVec (Φ t)))⁻¹ * E2Mat (xVec (Φ t)) *
            ((Ltilde (xVec (Φ t)))⁻¹)ᵀ).mulVec (fVec (xVec (Φ t)))) t))

theorem checkedDynamics : dynamics := by
  refine ⟨tdRHS_eq_neg_two_thirds, fun Φ hsol => ⟨fun t ht => gram_conserved_Ici hsol ht, ?_⟩⟩
  intro t ht hu3
  exact ⟨isUnit_iff_ne_zero.mpr (ne_of_gt (topBlock_det_pos_of_u3_pos (hsol t ht).1 hu3)),
    Ltilde_det_isUnit (hsol t ht).1 hu3,
    hasDerivAt_xVec_exact (hsol t ht).1 (hsol t ht).2 hu3⟩

def lyapunovContraction : Prop :=
  (∀ x : Fin 2 → ℝ,
    (1 / 3 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤ dotProduct x (K_mat.mulVec x) ∧
    dotProduct x (K_mat.mulVec x) ≤ 8 * (x 0 ^ 2 + x 1 ^ 2)) ∧
  (∀ Φ : Matrix (Fin 3) (Fin 2) ℝ, FullColRank Φ →
    lyapV Φ = dotProduct (xVec Φ) (K_mat.mulVec (xVec Φ))) ∧
  (∀ (Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ) (t : ℝ),
    FullColRank (Φ t) →
    HasDerivAt (fun s i j => Φ s i j) (fun i j => tdRHS (Φ t) i j) t →
    frobNorm ((Φ t)ᵀ * Φ t - 1) ≤ delta_c →
    0 < unitNormal (Φ t) 2 →
    xNorm (Φ t) ≤ r_c →
    ∃ d : ℝ, HasDerivAt (fun s => lyapV (Φ s)) d t ∧
      d ≤ -(1 / 9 : ℝ) * (xNorm (Φ t)) ^ 2 ∧
      d ≤ -(1 / 72 : ℝ) * lyapV (Φ t))

theorem checkedLyapunov : lyapunovContraction :=
  ⟨fun x => ⟨K_sos_lower x, K_sos_upper x⟩,
   fun _ hΦ => lyapV_eq_quad hΦ,
   fun _ _ hΦ hd hM hu3 hx => lyapV_deriv_le hΦ hd hM hu3 hx⟩

def frl454Disproof : Prop :=
  modelAdmissible ∧
  projectors ∧
  IsOpen badOpenSet ∧
  IsOpen (Matrix.of ⁻¹' badOpenSet : Set (Fin 3 → Fin 2 → ℝ)) ∧
  (Phi_star ∈ badOpenSet ∧ Phi_starᵀ * Phi_star = 1) ∧
  (0 < MeasureTheory.volume (Matrix.of ⁻¹' badOpenSet : Set (Fin 3 → Fin 2 → ℝ))) ∧
  (∀ Φ0 : Matrix (Fin 3) (Fin 2) ℝ, FullColRank Φ0 →
    ∃ Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ,
      Φ 0 = Φ0 ∧ ∀ t ≥ 0, FullColRank (Φ t) ∧
        HasDerivAt (fun s i j => Φ s i j) (fun i j => tdRHS (Φ t) i j) t) ∧
  (∀ Φ0 ∈ badOpenSet, FullColRank Φ0 ∧
    (∃ Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ,
      Φ 0 = Φ0 ∧ ∀ t ≥ 0, FullColRank (Φ t) ∧
        HasDerivAt (fun s i j => Φ s i j) (fun i j => tdRHS (Φ t) i j) t) ∧
    (∀ Φ : ℝ → Matrix (Fin 3) (Fin 2) ℝ,
      Φ 0 = Φ0 →
      (∀ t ≥ 0, FullColRank (Φ t) ∧
        HasDerivAt (fun s i j => Φ s i j) (fun i j => tdRHS (Φ t) i j) t) →
      (∀ t ≥ 0, lyapV (Φ t) ≤ Real.exp (-t / 72) * lyapV Φ0) ∧
      Filter.Tendsto
        (fun t => ‖(Matrix.toEuclideanLin (orthProj (Φ t) - Pi_V)).toContinuousLinearMap‖)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun t => ‖(Matrix.toEuclideanLin (orthProj (Φ t) - Pi_U)).toContinuousLinearMap‖)
        Filter.atTop (nhds (Real.sqrt (761 / 762))) ∧
      ¬ Filter.Tendsto
        (fun t => ‖(Matrix.toEuclideanLin (orthProj (Φ t) - Pi_U)).toContinuousLinearMap‖)
        Filter.atTop (nhds 0)))

theorem checkedDisproof : frl454Disproof := by
  refine ⟨checkedModel, checkedProjectors, badOpenSet_isOpen, badOpenSet_preimage_isOpen,
    ⟨Phi_star_mem_badOpenSet, Phi_star_gram⟩, badOpenSet_measure_pos, exists_global_solution, ?_⟩
  intro Φ0 hΦ0
  have hrank : FullColRank Φ0 := badOpenSet_subset_fullColRank hΦ0
  refine ⟨hrank, exists_global_solution Φ0 hrank, fun Φ h0 hsol => ?_⟩
  have hdec := (positive_invariance_and_decay hΦ0 h0 hsol).2
  obtain ⟨htoV, htoU, hnot0⟩ := tendsto_PiV_and_PiU hΦ0 h0 hsol
  exact ⟨hdec, htoV, htoU, hnot0⟩

end FrontierRL.BootstrappedTD454.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.BootstrappedTD454.Certificate.modelAdmissible := FrontierRL.BootstrappedTD454.Certificate.checkedModel
#print axioms FrontierRL.BootstrappedTD454.Certificate.checkedModel
example : FrontierRL.BootstrappedTD454.Certificate.projectors := FrontierRL.BootstrappedTD454.Certificate.checkedProjectors
#print axioms FrontierRL.BootstrappedTD454.Certificate.checkedProjectors
example : FrontierRL.BootstrappedTD454.Certificate.dynamics := FrontierRL.BootstrappedTD454.Certificate.checkedDynamics
#print axioms FrontierRL.BootstrappedTD454.Certificate.checkedDynamics
example : FrontierRL.BootstrappedTD454.Certificate.lyapunovContraction := FrontierRL.BootstrappedTD454.Certificate.checkedLyapunov
#print axioms FrontierRL.BootstrappedTD454.Certificate.checkedLyapunov
example : FrontierRL.BootstrappedTD454.Certificate.frl454Disproof := FrontierRL.BootstrappedTD454.Certificate.checkedDisproof
#print axioms FrontierRL.BootstrappedTD454.Certificate.checkedDisproof

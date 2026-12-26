import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # H20-08: Target Networks & The Deadly Triad (`2101.08862v10` & `2203.02628v2`) -/

open scoped BigOperators Matrix

namespace H20_08

noncomputable section

/-! ## Shared Definitions -/

/-- Symmetric truncation `⌈x⌉_r`. -/
def clip (r x : ℝ) : ℝ := min (max x (-r)) r

lemma clip_abs_le {r x : ℝ} (hr : 0 ≤ r) : |clip r x| ≤ r := by
  unfold clip
  rw [abs_le]
  constructor
  · exact le_min (le_max_right _ _) (by linarith)
  · exact min_le_right _ _

lemma clip_eq_self_of_abs_le {r x : ℝ} (h : |x| ≤ r) : clip r x = x := by
  rw [abs_le] at h
  unfold clip
  rw [max_eq_left h.1, min_eq_left h.2]

lemma clip_lipschitz {r x y : ℝ} (hr : 0 ≤ r) : |clip r x - clip r y| ≤ |x - y| := by
  have h1 : ∀ a b c : ℝ, |max a c - max b c| ≤ |a - b| := by
    intro a b c
    rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
    · rw [max_eq_right hac, max_eq_right hbc, sub_self, abs_zero]; exact abs_nonneg _
    · rw [max_eq_right hac, max_eq_left hcb, abs_le]
      have : b - c ≤ b - a := by linarith
      have : c - b ≤ |a - b| := by
        rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self (b - a))
      constructor
      · have hba : 0 ≤ b - a := by linarith
        rw [abs_sub_comm, abs_of_nonneg hba]; linarith
      · exact this
    · rw [max_eq_left hca, max_eq_right hbc, abs_le]
      have hab : 0 ≤ a - b := by linarith
      rw [abs_of_nonneg hab]; constructor <;> linarith
    · rw [max_eq_left hca, max_eq_left hcb]
  have h2 : ∀ a b c : ℝ, |min a c - min b c| ≤ |a - b| := by
    intro a b c
    have hm : ∀ u : ℝ, min u c = -max (-u) (-c) := by
      intro u; rcases le_total u c with huc | hcu
      · rw [min_eq_left huc, max_eq_left (neg_le_neg huc), neg_neg]
      · rw [min_eq_right hcu, max_eq_right (neg_le_neg hcu), neg_neg]
    rw [hm a, hm b]
    have heq : -max (-a) (-c) - -max (-b) (-c) = -(max (-a) (-c) - max (-b) (-c)) := by ring
    rw [heq, abs_neg]
    calc |max (-a) (-c) - max (-b) (-c)| ≤ |-a - -b| := h1 (-a) (-b) (-c)
      _ = |-(a - b)| := by ring_nf
      _ = |a - b| := abs_neg _
  have _ := hr
  calc |clip r x - clip r y|
      = |min (max x (-r)) r - min (max y (-r)) r| := rfl
    _ ≤ |max x (-r) - max y (-r)| := h2 _ _ _
    _ ≤ |x - y| := h1 _ _ _

lemma clip_mono {r x y : ℝ} (h : x ≤ y) : clip r x ≤ clip r y := by
  unfold clip
  exact min_le_min_right r (max_le_max_right (-r) h)

/-- Coordinatewise truncation `⌈Q⌉_r`. -/
def vecClip {ι : Type*} (r : ℝ) (Q : ι → ℝ) : ι → ℝ := fun i => clip r (Q i)

private abbrev uSup {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty f

/-- Bellman optimality operator `H(Q)`. -/
def bellmanH {S A : ℕ} [NeZero A]
    (P : (Fin S × Fin A) → Fin S → ℝ) (R : (Fin S × Fin A) → ℝ) (γ : ℝ)
    (Q : (Fin S × Fin A) → ℝ) : (Fin S × Fin A) → ℝ :=
  fun sa => R sa + γ * ∑ s' : Fin S, P sa s' * uSup (fun a' : Fin A => Q (s', a'))

/-- Policy transition operator `P_π Q`. -/
def policyP {S A : ℕ} (P : (Fin S × Fin A) → Fin S → ℝ) (π : Fin S → Fin A)
    (Q : (Fin S × Fin A) → ℝ) : (Fin S × Fin A) → ℝ :=
  fun sa => ∑ s' : Fin S, P sa s' * Q (s', π s')

/-- Weighted `ℓ_∞` norm `‖x‖_{v,∞}`. -/
def weightedInfNorm {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) (x : ι → ℝ) : ℝ :=
  uSup (fun i : ι => |x i| / v i)

/-- Unweighted `ℓ_∞` norm on `ι → ℝ`. -/
def infNorm {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) : ℝ :=
  uSup (fun i : ι => |x i|)

/-- Stationary `D`-norm `‖x‖_D = √(∑_i d_i x_i^2)`. -/
def dNorm {ι : Type*} [Fintype ι] (d : ι → ℝ) (x : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, d i * (x i) ^ 2)

/-! ## Section 1: Part I Structural Theorems -/

private lemma complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma complex_im_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

section PartIStructural

/-- Theorem 1(a)(3) & 1(b)(2): basis invariance and real-crossing identities. -/
def theorem1a_basis_invariance_and_real_crossing_stmt : Prop :=
  (∀ {K : ℕ} (C B M₀ G Ginv : Matrix (Fin K) (Fin K) ℝ),
      G * Ginv = 1 → Ginv * G = 1 → C * M₀ = B →
      (Gᵀ * C * G) * (Ginv * M₀ * G) = Gᵀ * B * G) ∧
  (∀ {N K : ℕ} (Φ : Matrix (Fin N) (Fin K) ℝ) (D P_π : Matrix (Fin N) (Fin N) ℝ)
      (Λ M₀ Cinv : Matrix (Fin K) (Fin K) ℝ) (γ : ℝ),
      P_π * Φ = Φ * Λ →
      Cinv * (Φᵀ * D * Φ) = 1 →
      (Φᵀ * D * Φ) * M₀ = γ • (Φᵀ * D * P_π * Φ) →
      M₀ = γ • Λ) ∧
  (∀ {K : ℕ} (C B : Matrix (Fin K) (Fin K) ℝ) (η : ℝ),
      let P_η := C + η • (1 : Matrix (Fin K) (Fin K) ℝ)
      let A_TD := C - B
      let M_η := P_η⁻¹ * B
      IsUnit P_η.det →
      (M_η - 1).det = (-1 : ℝ) ^ K * (P_η.det)⁻¹ * (A_TD + η • 1).det ∧
      ((M_η - 1).det = 0 ↔ (A_TD + η • 1).det = 0) ∧
      (M_η + 1).det = (P_η.det)⁻¹ * (C + B + η • 1).det ∧
      ((M_η + 1).det = 0 ↔ (C + B + η • 1).det = 0))

theorem theorem1a_basis_invariance_and_real_crossing :
    theorem1a_basis_invariance_and_real_crossing_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro K C B M₀ G Ginv hGGinv _hGinvG hCM
    calc (Gᵀ * C * G) * (Ginv * M₀ * G)
        = Gᵀ * C * (G * Ginv) * M₀ * G := by simp [Matrix.mul_assoc]
      _ = Gᵀ * C * 1 * M₀ * G := by rw [hGGinv]
      _ = Gᵀ * (C * M₀) * G := by simp [Matrix.mul_assoc]
      _ = Gᵀ * B * G := by rw [hCM]
  · intro N K Φ D P_π Λ M₀ Cinv γ hinv hCinv hCM
    have hRHS : γ • (Φᵀ * D * P_π * Φ) = (Φᵀ * D * Φ) * (γ • Λ) := by
      calc γ • (Φᵀ * D * P_π * Φ)
          = γ • (Φᵀ * D * (P_π * Φ)) := by simp [Matrix.mul_assoc]
        _ = γ • (Φᵀ * D * (Φ * Λ)) := by rw [hinv]
        _ = γ • ((Φᵀ * D * Φ) * Λ) := by simp [Matrix.mul_assoc]
        _ = (Φᵀ * D * Φ) * (γ • Λ) := by rw [Matrix.mul_smul]
    calc M₀ = 1 * M₀ := (Matrix.one_mul _).symm
      _ = (Cinv * (Φᵀ * D * Φ)) * M₀ := by rw [hCinv]
      _ = Cinv * ((Φᵀ * D * Φ) * M₀) := by rw [Matrix.mul_assoc]
      _ = Cinv * ((Φᵀ * D * Φ) * (γ • Λ)) := by rw [hCM, hRHS]
      _ = (Cinv * (Φᵀ * D * Φ)) * (γ • Λ) := by rw [← Matrix.mul_assoc]
      _ = 1 * (γ • Λ) := by rw [hCinv]
      _ = γ • Λ := Matrix.one_mul _
  · intro K C B η P_η A_TD M_η hunit
    have hPinv : P_η * P_η⁻¹ = 1 := Matrix.mul_nonsing_inv P_η hunit
    have hdet_ne : P_η.det ≠ 0 := hunit.ne_zero
    have hfact1 : P_η * (M_η - 1) = -(A_TD + η • (1 : Matrix (Fin K) (Fin K) ℝ)) := by
      calc P_η * (P_η⁻¹ * B - 1)
          = (P_η * P_η⁻¹) * B - P_η * 1 := by rw [Matrix.mul_sub, Matrix.mul_assoc]
        _ = 1 * B - P_η := by rw [hPinv, Matrix.mul_one]
        _ = B - (C + η • 1) := by rw [Matrix.one_mul]
        _ = -(C - B + η • 1) := by abel
    have hdet1 : (M_η - 1).det = (-1 : ℝ) ^ K * (P_η.det)⁻¹ * (A_TD + η • 1).det := by
      have hmul : P_η.det * (M_η - 1).det = (-1 : ℝ) ^ K * (A_TD + η • 1).det := by
        calc P_η.det * (M_η - 1).det
            = (P_η * (M_η - 1)).det := (Matrix.det_mul _ _).symm
          _ = (-(A_TD + η • (1 : Matrix (Fin K) (Fin K) ℝ))).det := by rw [hfact1]
          _ = (-1 : ℝ) ^ Fintype.card (Fin K) * (A_TD + η • 1).det := Matrix.det_neg _
          _ = (-1 : ℝ) ^ K * (A_TD + η • 1).det := by simp
      have : (P_η.det)⁻¹ * (P_η.det * (M_η - 1).det) =
          (P_η.det)⁻¹ * ((-1 : ℝ) ^ K * (A_TD + η • 1).det) := congrArg _ hmul
      rw [← mul_assoc, inv_mul_cancel₀ hdet_ne, one_mul] at this
      rw [this]; ring
    have hfact2 : P_η * (M_η + 1) = C + B + η • (1 : Matrix (Fin K) (Fin K) ℝ) := by
      calc P_η * (P_η⁻¹ * B + 1)
          = (P_η * P_η⁻¹) * B + P_η * 1 := by rw [Matrix.mul_add, Matrix.mul_assoc]
        _ = 1 * B + P_η := by rw [hPinv, Matrix.mul_one]
        _ = B + (C + η • 1) := by rw [Matrix.one_mul]
        _ = C + B + η • 1 := by abel
    have hdet2 : (M_η + 1).det = (P_η.det)⁻¹ * (C + B + η • 1).det := by
      have hmul : P_η.det * (M_η + 1).det = (C + B + η • 1).det := by
        calc P_η.det * (M_η + 1).det
            = (P_η * (M_η + 1)).det := (Matrix.det_mul _ _).symm
          _ = (C + B + η • 1).det := by rw [hfact2]
      have : (P_η.det)⁻¹ * (P_η.det * (M_η + 1).det) =
          (P_η.det)⁻¹ * (C + B + η • 1).det := congrArg _ hmul
      rw [← mul_assoc, inv_mul_cancel₀ hdet_ne, one_mul] at this
      exact this
    have hpow_ne : (-1 : ℝ) ^ K ≠ 0 := by positivity
    have hinv_ne : (P_η.det)⁻¹ ≠ 0 := inv_ne_zero hdet_ne
    refine ⟨hdet1, ?_, hdet2, ?_⟩
    · rw [hdet1]
      constructor
      · intro h
        have h1 : (-1 : ℝ) ^ K * (P_η.det)⁻¹ ≠ 0 := mul_ne_zero hpow_ne hinv_ne
        exact (mul_eq_zero.mp h).resolve_left h1
      · intro h; rw [h, mul_zero]
    · rw [hdet2]
      constructor
      · intro h; exact (mul_eq_zero.mp h).resolve_left hinv_ne
      · intro h; rw [h, mul_zero]

/-- Theorem 1(c): non-normal Lyapunov identity (1.11) and Hurwitz bound. -/
def theorem1c_nonnormal_lyapunov_identity_stmt : Prop :=
  ∀ {K : ℕ} (C B M_η : Matrix (Fin K) (Fin K) ℝ) (η : ℝ),
    let P_η : Matrix (Fin K) (Fin K) ℝ := C + η • 1
    let A_TD : Matrix (Fin K) (Fin K) ℝ := C - B
    let S_TD : Matrix (Fin K) (Fin K) ℝ := (1 / 2 : ℝ) • (A_TD + A_TDᵀ)
    Cᵀ = C →
    P_η * M_η = B →
    (P_η * (M_η - 1) + (M_η - 1)ᵀ * P_η = (-2 : ℝ) • (S_TD + η • 1)) ∧
    (∀ e : Fin K → ℝ,
      dotProduct e ((P_η * (M_η - 1)) *ᵥ e) = -dotProduct e ((S_TD + η • 1) *ᵥ e)) ∧
    ((∀ e : Fin K → ℝ, e ≠ 0 → 0 < dotProduct e (P_η *ᵥ e)) →
     (∀ e : Fin K → ℝ, e ≠ 0 → 0 < dotProduct e ((S_TD + η • 1) *ᵥ e)) →
     ∀ (lam : ℂ) (v : Fin K → ℂ), v ≠ 0 →
       (M_η.map (Complex.ofReal)) *ᵥ v = lam • v →
       lam.re < 1)

theorem theorem1c_nonnormal_lyapunov_identity :
    theorem1c_nonnormal_lyapunov_identity_stmt := by
  intro K C B M_η η P_η A_TD S_TD hCsym hPM
  have hPsym : P_ηᵀ = P_η := by
    change (C + η • (1 : Matrix (Fin K) (Fin K) ℝ))ᵀ = C + η • 1
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hCsym]
  have hLyap : P_η * (M_η - 1) + (M_η - 1)ᵀ * P_η = (-2 : ℝ) • (S_TD + η • 1) := by
    have h1 : P_η * (M_η - 1) = B - C - η • 1 := by
      calc P_η * (M_η - 1) = P_η * M_η - P_η * 1 := Matrix.mul_sub _ _ _
        _ = B - (C + η • 1) := by rw [hPM, Matrix.mul_one]
        _ = B - C - η • 1 := by abel
    have h2 : (M_η - 1)ᵀ * P_η = (P_η * (M_η - 1))ᵀ := by
      rw [Matrix.transpose_mul, hPsym]
    rw [h2, h1]
    ext i j
    simp only [S_TD, A_TD, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hCij : C j i = C i j := by
      have := congrFun (congrFun hCsym i) j
      simpa [Matrix.transpose_apply] using this
    by_cases hij : i = j
    · subst hij; simp; ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, hCij]; ring
  have hQuad : ∀ e : Fin K → ℝ,
      dotProduct e ((P_η * (M_η - 1)) *ᵥ e) = -dotProduct e ((S_TD + η • 1) *ᵥ e) := by
    intro e
    have hT : dotProduct e (((M_η - 1)ᵀ * P_η) *ᵥ e) =
        dotProduct e ((P_η * (M_η - 1)) *ᵥ e) := by
      have h2 : (M_η - 1)ᵀ * P_η = (P_η * (M_η - 1))ᵀ := by
        rw [Matrix.transpose_mul, hPsym]
      rw [h2]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1; ext i; congr 1; ext j; ring
    have hsum : dotProduct e ((P_η * (M_η - 1)) *ᵥ e) +
        dotProduct e (((M_η - 1)ᵀ * P_η) *ᵥ e) =
        (-2 : ℝ) * dotProduct e ((S_TD + η • 1) *ᵥ e) := by
      calc dotProduct e ((P_η * (M_η - 1)) *ᵥ e) +
            dotProduct e (((M_η - 1)ᵀ * P_η) *ᵥ e)
          = dotProduct e ((P_η * (M_η - 1) + (M_η - 1)ᵀ * P_η) *ᵥ e) := by
            rw [Matrix.add_mulVec, dotProduct_add]
        _ = dotProduct e (((-2 : ℝ) • (S_TD + η • 1)) *ᵥ e) := by rw [hLyap]
        _ = (-2 : ℝ) * dotProduct e ((S_TD + η • 1) *ᵥ e) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith
  refine ⟨hLyap, hQuad, ?_⟩
  intro hPpos hSpos lam v hv hEig
  let x : Fin K → ℝ := fun i => (v i).re
  let y : Fin K → ℝ := fun i => (v i).im
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push_neg at h
    apply hv
    ext i
    exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  have hReEq : (M_η - 1) *ᵥ x = (lam.re - 1) • x - lam.im • y := by
    ext i
    have hi := congrFun hEig i
    have hre := congrArg Complex.re hi
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hre
    rw [complex_re_sum] at hre
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, x, y]
    linarith
  have hImEq : (M_η - 1) *ᵥ y = lam.im • x + (lam.re - 1) • y := by
    ext i
    have hi := congrFun hEig i
    have him := congrArg Complex.im hi
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at him
    rw [complex_im_sum] at him
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, x, y]
    linarith
  have hCross : dotProduct x (P_η *ᵥ y) = dotProduct y (P_η *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j
    have hPij : P_η j i = P_η i j := by
      have := congrFun (congrFun hPsym i) j
      simpa [Matrix.transpose_apply] using this
    rw [hPij]; ring
  have hLHS : dotProduct x ((P_η * (M_η - 1)) *ᵥ x) + dotProduct y ((P_η * (M_η - 1)) *ᵥ y) =
      (lam.re - 1) * (dotProduct x (P_η *ᵥ x) + dotProduct y (P_η *ᵥ y)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hReEq, hImEq]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hCross]; ring
  have hQuadPos : ∀ (Q : Matrix (Fin K) (Fin K) ℝ),
      (∀ e : Fin K → ℝ, e ≠ 0 → 0 < dotProduct e (Q *ᵥ e)) →
      0 < dotProduct x (Q *ᵥ x) + dotProduct y (Q *ᵥ y) := by
    intro Q hQ
    have hnn : ∀ u : Fin K → ℝ, 0 ≤ dotProduct u (Q *ᵥ u) := fun u => by
      by_cases hu : u = 0
      · rw [hu]; simp
      · exact le_of_lt (hQ u hu)
    rcases hxy_ne with hx | hy
    · linarith [hQ x hx, hnn y]
    · linarith [hQ y hy, hnn x]
  have hPsum_pos := hQuadPos P_η hPpos
  have hSsum_pos := hQuadPos (S_TD + η • 1) hSpos
  have hNeg : (lam.re - 1) * (dotProduct x (P_η *ᵥ x) + dotProduct y (P_η *ᵥ y)) < 0 := by
    rw [← hLHS, hQuad x, hQuad y]; linarith
  have hReSub : lam.re - 1 < 0 := by
    by_contra hge
    push_neg at hge
    have : 0 ≤ (lam.re - 1) * (dotProduct x (P_η *ᵥ x) + dotProduct y (P_η *ᵥ y)) :=
      mul_nonneg hge (le_of_lt hPsum_pos)
    linarith
  linarith

/-! ### Lemma 2.1 & Theorem 1(d) -/

/-- Affine sign preservation: nonnegative at midpoint `(a + b) / 2` with no root in `(a, b)` implies nonnegative at `a, b`. -/
private lemma affine_nonneg_endpoints_of_no_root {a b u d : ℝ} (hab : a < b)
    (hmid : 0 ≤ u + ((a + b) / 2) * d)
    (hno : ∀ t : ℝ, a < t → t < b → u + t * d ≠ 0) :
    0 ≤ u + a * d ∧ 0 ≤ u + b * d := by
  have hmid_pos : 0 < u + ((a + b) / 2) * d := by
    have hne := hno ((a + b) / 2) (by linarith) (by linarith)
    exact lt_of_le_of_ne hmid hne.symm
  constructor
  · by_contra hlt
    push_neg at hlt
    have hd_pos : 0 < d := by nlinarith
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    let t0 : ℝ := -u / d
    have ht0_eq : u + t0 * d = 0 := by
      dsimp [t0]; field_simp [hd_ne]; ring
    have ht0_gt : a < t0 := by
      have : a * d < -u := by linarith
      dsimp [t0]; exact (lt_div_iff₀ hd_pos).mpr this
    have ht0_lt : t0 < b := by
      have : -u < ((a + b) / 2) * d := by linarith
      have : t0 < (a + b) / 2 := (div_lt_iff₀ hd_pos).mpr this
      linarith
    exact hno t0 ht0_gt ht0_lt ht0_eq
  · by_contra hlt
    push_neg at hlt
    have hd_neg : d < 0 := by nlinarith
    have hd_ne : d ≠ 0 := ne_of_lt hd_neg
    let t0 : ℝ := -u / d
    have ht0_eq : u + t0 * d = 0 := by
      dsimp [t0]; field_simp [hd_ne]; ring
    have ht0_gt : a < t0 := by
      have : -u < ((a + b) / 2) * d := by linarith
      have : (a + b) / 2 < t0 := by
        dsimp [t0]; rw [lt_div_iff_of_neg hd_neg]; linarith
      linarith
    have ht0_lt : t0 < b := by
      have : b * d < -u := by linarith
      dsimp [t0]; rw [div_lt_iff_of_neg hd_neg]; linarith
    exact hno t0 ht0_gt ht0_lt ht0_eq

/-- Lemma 2.1 segment identity (2.2) and Theorem 1(d) dissipativity (1.12)–(1.13). -/
def lemma2_1_segment_convex_combination_stmt : Prop :=
  (∀ {S A : ℕ} [NeZero A] (P : (Fin S × Fin A) → Fin S → ℝ)
      (R : (Fin S × Fin A) → ℝ) (γ : ℝ)
      (Q₁ Q₂ : (Fin S × Fin A) → ℝ),
      ∃ (m : ℕ) (_hm : 0 < m) (π : Fin m → Fin S → Fin A) (w : Fin m → ℝ),
        (∀ j, 0 < w j) ∧
        (∑ j : Fin m, w j = 1) ∧
        (∀ sa : Fin S × Fin A,
          bellmanH P R γ Q₁ sa - bellmanH P R γ Q₂ sa =
            ∑ j : Fin m, w j * (γ * policyP P (π j) (fun x => Q₁ x - Q₂ x) sa))) ∧
  (∀ {S A K : ℕ} [NeZero A]
      (P : (Fin S × Fin A) → Fin S → ℝ) (R : (Fin S × Fin A) → ℝ) (γ η κ : ℝ)
      (Φ : Matrix (Fin S × Fin A) (Fin K) ℝ) (d : (Fin S × Fin A) → ℝ)
      (w_star : (Fin K → ℝ) → (Fin K → ℝ)),
      let C : Matrix (Fin K) (Fin K) ℝ := Φᵀ * Matrix.diagonal d * Φ
      let P_η : Matrix (Fin K) (Fin K) ℝ := C + η • 1
      0 < κ →
      (∀ θ : Fin K → ℝ,
        P_η *ᵥ (w_star θ) = (Φᵀ * Matrix.diagonal d) *ᵥ bellmanH P R γ (Φ *ᵥ θ)) →
      (∀ (π : Fin S → Fin A) (e : Fin K → ℝ),
        κ * (∑ k : Fin K, (e k) ^ 2) ≤
          dotProduct e ((P_η *ᵥ e) - γ • ((Φᵀ * Matrix.diagonal d) *ᵥ policyP P π (Φ *ᵥ e)))) →
      (∀ θ₁ θ₂ : Fin K → ℝ,
        dotProduct (θ₁ - θ₂) (P_η *ᵥ ((w_star θ₁ - θ₁) - (w_star θ₂ - θ₂))) ≤
          -κ * (∑ k : Fin K, (θ₁ k - θ₂ k) ^ 2)) ∧
      (∀ θ₁ θ₂ : Fin K → ℝ, w_star θ₁ = θ₁ → w_star θ₂ = θ₂ → θ₁ = θ₂))

theorem lemma2_1_segment_convex_combination :
    lemma2_1_segment_convex_combination_stmt := by
  have hSeg : ∀ {S A : ℕ} [NeZero A] (P : (Fin S × Fin A) → Fin S → ℝ)
      (R : (Fin S × Fin A) → ℝ) (γ : ℝ)
      (Q₁ Q₂ : (Fin S × Fin A) → ℝ),
      ∃ (m : ℕ) (_hm : 0 < m) (π : Fin m → Fin S → Fin A) (w : Fin m → ℝ),
        (∀ j, 0 < w j) ∧
        (∑ j : Fin m, w j = 1) ∧
        (∀ sa : Fin S × Fin A,
          bellmanH P R γ Q₁ sa - bellmanH P R γ Q₂ sa =
            ∑ j : Fin m, w j * (γ * policyP P (π j) (fun x => Q₁ x - Q₂ x) sa)) := by
    intro S A _ P R γ Q₁ Q₂
    let Δ : (Fin S × Fin A) → ℝ := fun x => Q₁ x - Q₂ x
    let Qt : ℝ → (Fin S × Fin A) → ℝ := fun t x => Q₂ x + t * Δ x
    let rawRoots : Finset ℝ :=
      (Finset.univ : Finset (Fin S × Fin A × Fin A)).image (fun saa =>
        let s := saa.1; let a1 := saa.2.1; let a2 := saa.2.2
        (Q₂ (s, a2) - Q₂ (s, a1)) / (Δ (s, a1) - Δ (s, a2)))
    let pts : Finset ℝ := insert 0 (insert 1 (rawRoots.filter (fun t => 0 < t ∧ t < 1)))
    have h0_mem : (0 : ℝ) ∈ pts := Finset.mem_insert_self 0 _
    have h1_mem : (1 : ℝ) ∈ pts := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
    have hpts_bounds : ∀ t ∈ pts, (0 : ℝ) ≤ t ∧ t ≤ 1 := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht1
      · exact ⟨le_refl 0, zero_le_one⟩
      · rcases Finset.mem_insert.mp ht1 with rfl | ht2
        · exact ⟨zero_le_one, le_refl 1⟩
        · have hf := (Finset.mem_filter.mp ht2).2
          exact ⟨le_of_lt hf.1, le_of_lt hf.2⟩
    let L : List ℝ := pts.sort (· ≤ ·)
    have hL_nodup : L.Nodup := Finset.sort_nodup _ _
    have hL_sorted : L.Pairwise (· ≤ ·) := Finset.sort_sorted _ _
    have hL_strict : L.Pairwise (· < ·) :=
      List.pairwise_iff_getElem.mpr (fun i j hi hj hij => by
        have hle := (List.pairwise_iff_getElem.mp hL_sorted) i j hi hj hij
        have hne : L[i] ≠ L[j] := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hL_nodup).mp heq
          omega
        exact lt_of_le_of_ne hle hne)
    have hL_mem : ∀ x, x ∈ L ↔ x ∈ pts := fun x => Finset.mem_sort (· ≤ ·)
    have hL_len_ge2 : 2 ≤ L.length := by
      have h0L : (0 : ℝ) ∈ L := (hL_mem 0).mpr h0_mem
      have h1L : (1 : ℝ) ∈ L := (hL_mem 1).mpr h1_mem
      have hcard : 2 ≤ pts.card := by
        have hsub : ({0, 1} : Finset ℝ) ⊆ pts := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact h0_mem
          · rw [Finset.mem_singleton.mp hx1]; exact h1_mem
        have h2 : ({0, 1} : Finset ℝ).card = 2 := by
          rw [Finset.card_pair]; norm_num
        linarith [Finset.card_le_card hsub]
      rwa [Finset.length_sort]
    let m : ℕ := L.length - 1
    have hm_pos : 0 < m := by omega
    have hL_head : L[0]'(by omega) = 0 := by
      have hmem0 : L[0]'(by omega) ∈ pts := (hL_mem _).mp (List.getElem_mem _)
      have hge0 : (0 : ℝ) ≤ L[0]'(by omega) := (hpts_bounds _ hmem0).1
      have h0L : (0 : ℝ) ∈ L := (hL_mem 0).mpr h0_mem
      obtain ⟨k, hk, hk0⟩ := List.getElem_of_mem h0L
      by_cases hkzero : k = 0
      · subst hkzero; exact hk0
      · have hlt := (List.pairwise_iff_getElem.mp hL_strict) 0 k (by omega) hk (by omega)
        linarith
    have hL_last : L[m]'(by omega) = 1 := by
      have hmem1 : L[m]'(by omega) ∈ pts := (hL_mem _).mp (List.getElem_mem _)
      have hle1 : L[m]'(by omega) ≤ (1 : ℝ) := (hpts_bounds _ hmem1).2
      have h1L : (1 : ℝ) ∈ L := (hL_mem 1).mpr h1_mem
      obtain ⟨k, hk, hk1⟩ := List.getElem_of_mem h1L
      by_cases hkm : k = m
      · subst hkm; exact hk1
      · have hlt := (List.pairwise_iff_getElem.mp hL_strict) k m hk (by omega) (by omega)
        linarith
    let t : Fin (m + 1) → ℝ := fun i => L[i.1]'(by omega)
    have ht_strict : ∀ j : Fin m, t j.castSucc < t j.succ := by
      intro j
      exact (List.pairwise_iff_getElem.mp hL_strict) j.1 (j.1 + 1) (by omega) (by omega) (by omega)
    have ht_bounds : ∀ i : Fin (m + 1), 0 ≤ t i ∧ t i ≤ 1 := by
      intro i
      exact hpts_bounds _ ((hL_mem _).mp (List.getElem_mem _))
    have ht_no_pt : ∀ (j : Fin m) (x : ℝ), t j.castSucc < x → x < t j.succ → x ∉ pts := by
      intro j x hlo hhi hx
      have hxL : x ∈ L := (hL_mem x).mpr hx
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxL
      have htlo : L[j.1]'(by omega) < L[k]'hk := by rw [hkx]; exact hlo
      have hthi : L[k]'hk < L[j.1 + 1]'(by omega) := by rw [hkx]; exact hhi
      by_cases hkj : k ≤ j.1
      · rcases eq_or_lt_of_le hkj with rfl | hlt
        · linarith
        · have := (List.pairwise_iff_getElem.mp hL_strict) k j.1 hk (by omega) hlt
          linarith
      · have hge : j.1 + 1 ≤ k := by omega
        rcases eq_or_lt_of_le hge with rfl | hlt
        · linarith
        · have := (List.pairwise_iff_getElem.mp hL_strict) (j.1 + 1) k (by omega) hk hlt
          linarith
    let w : Fin m → ℝ := fun j => t j.succ - t j.castSucc
    have hw_pos : ∀ j, 0 < w j := fun j => sub_pos.mpr (ht_strict j)
    have htel' : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
        ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0 := by
      intro n
      induction n with
      | zero => intro f; simp
      | succ n ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        have hsub := ih (fun i => f i.castSucc)
        simp only [Fin.succ_castSucc] at hsub ⊢
        rw [hsub]
        have h0 : Fin.castSucc (0 : Fin (n + 1)) = (0 : Fin (n + 2)) := rfl
        have hsucc_last : (Fin.last n).succ = Fin.last (n + 1) := rfl
        rw [h0, hsucc_last]
        ring
    have hw_sum : ∑ j : Fin m, w j = 1 := by
      rw [show (∑ j : Fin m, w j) = ∑ j : Fin m, (t j.succ - t j.castSucc) from rfl, htel']
      have hlast_eq : t (Fin.last m) = 1 := hL_last
      have hzero_eq : t 0 = 0 := hL_head
      rw [hlast_eq, hzero_eq]; ring
    have hπ_exists : ∀ (j : Fin m) (s : Fin S),
        ∃ a : Fin A, ∀ a' : Fin A, Qt ((t j.castSucc + t j.succ) / 2) (s, a') ≤
          Qt ((t j.castSucc + t j.succ) / 2) (s, a) := by
      intro j s
      obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
        (fun a' : Fin A => Qt ((t j.castSucc + t j.succ) / 2) (s, a')) Finset.univ_nonempty
      exact ⟨a, fun a' => ha a' (Finset.mem_univ a')⟩
    let π : Fin m → Fin S → Fin A := fun j s => Classical.choose (hπ_exists j s)
    have hπ_max_mid : ∀ (j : Fin m) (s : Fin S) (a' : Fin A),
        Qt ((t j.castSucc + t j.succ) / 2) (s, a') ≤
          Qt ((t j.castSucc + t j.succ) / 2) (s, π j s) :=
      fun j s => Classical.choose_spec (hπ_exists j s)
    have hπ_endpoints : ∀ (j : Fin m) (s : Fin S),
        uSup (fun a' : Fin A => Qt (t j.castSucc) (s, a')) =
          Qt (t j.castSucc) (s, π j s) ∧
        uSup (fun a' : Fin A => Qt (t j.succ) (s, a')) =
          Qt (t j.succ) (s, π j s) := by
      intro j s
      have hall : ∀ a' : Fin A,
          Qt (t j.castSucc) (s, a') ≤ Qt (t j.castSucc) (s, π j s) ∧
          Qt (t j.succ) (s, a') ≤ Qt (t j.succ) (s, π j s) := by
        intro a'
        let u := Q₂ (s, π j s) - Q₂ (s, a')
        let d := Δ (s, π j s) - Δ (s, a')
        have hmid_ge : 0 ≤ u + ((t j.castSucc + t j.succ) / 2) * d := by
          have := hπ_max_mid j s a'
          dsimp [Qt, u, d] at this ⊢; linarith
        by_cases hd : d = 0
        · have hge : 0 ≤ u := by rw [hd, mul_zero, add_zero] at hmid_ge; exact hmid_ge
          constructor <;> (dsimp [Qt]; have : Δ (s, π j s) = Δ (s, a') := by dsimp [d] at hd; linarith
                           rw [this]; dsimp [u] at hge; linarith)
        · have hno : ∀ x : ℝ, t j.castSucc < x → x < t j.succ → u + x * d ≠ 0 := by
            intro x hlo hhi hzero
            have hx_eq : x = (Q₂ (s, a') - Q₂ (s, π j s)) / (Δ (s, π j s) - Δ (s, a')) := by
              have : x * d = -u := by linarith
              have : x = -u / d := by
                field_simp [hd]; linarith
              rw [this]; dsimp [u, d]; ring
            have hx_pos : 0 < x := lt_of_le_of_lt (ht_bounds j.castSucc).1 hlo
            have hx_lt1 : x < 1 := lt_of_lt_of_le hhi (ht_bounds j.succ).2
            have hx_raw : x ∈ rawRoots := by
              rw [hx_eq]
              exact Finset.mem_image.mpr ⟨(s, π j s, a'), Finset.mem_univ _, rfl⟩
            have hx_pts : x ∈ pts :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨hx_raw, hx_pos, hx_lt1⟩))
            exact ht_no_pt j x hlo hhi hx_pts
          have hend := affine_nonneg_endpoints_of_no_root (ht_strict j) hmid_ge hno
          constructor <;> (dsimp [Qt, u, d] at hend ⊢; linarith)
      constructor
      · apply le_antisymm
        · exact Finset.sup'_le _ _ (fun a' _ => (hall a').1)
        · exact Finset.le_sup' (fun a' : Fin A => Qt (t j.castSucc) (s, a')) (Finset.mem_univ _)
      · apply le_antisymm
        · exact Finset.sup'_le _ _ (fun a' _ => (hall a').2)
        · exact Finset.le_sup' (fun a' : Fin A => Qt (t j.succ) (s, a')) (Finset.mem_univ _)
    have hV_tel : ∀ s : Fin S,
        uSup (fun a' : Fin A => Q₁ (s, a')) -
        uSup (fun a' : Fin A => Q₂ (s, a')) =
          ∑ j : Fin m, w j * Δ (s, π j s) := by
      intro s
      let V : Fin (m + 1) → ℝ := fun i =>
        uSup (fun a' : Fin A => Qt (t i) (s, a'))
      have hV0 : V 0 = uSup (fun a' : Fin A => Q₂ (s, a')) := by
        dsimp [V, Qt]
        have h0 : t 0 = 0 := hL_head
        simp [h0]
      have hVm : V (Fin.last m) =
          uSup (fun a' : Fin A => Q₁ (s, a')) := by
        dsimp [V, Qt, Δ]
        have h1 : t (Fin.last m) = 1 := hL_last
        simp [h1]
      rw [← hVm, ← hV0, ← htel' m V]
      congr 1; ext j
      have hjp := hπ_endpoints j s
      dsimp [V]
      rw [hjp.1, hjp.2]
      dsimp [Qt, w]; ring
    refine ⟨m, hm_pos, π, w, hw_pos, hw_sum, ?_⟩
    intro sa
    unfold bellmanH policyP
    have hdiff :
        (R sa + γ * ∑ s' : Fin S, P sa s' *
          uSup (fun a' : Fin A => Q₁ (s', a'))) -
        (R sa + γ * ∑ s' : Fin S, P sa s' *
          uSup (fun a' : Fin A => Q₂ (s', a'))) =
        γ * ∑ s' : Fin S, P sa s' * (∑ j : Fin m, w j * Δ (s', π j s')) := by
      have hstep :
          (R sa + γ * ∑ s' : Fin S, P sa s' *
            uSup (fun a' : Fin A => Q₁ (s', a'))) -
          (R sa + γ * ∑ s' : Fin S, P sa s' *
            uSup (fun a' : Fin A => Q₂ (s', a'))) =
          γ * ((∑ s' : Fin S, P sa s' *
            uSup (fun a' : Fin A => Q₁ (s', a'))) -
            (∑ s' : Fin S, P sa s' *
            uSup (fun a' : Fin A => Q₂ (s', a')))) := by
        ring
      rw [hstep, ← Finset.sum_sub_distrib]
      congr 1; congr 1; ext s'
      rw [← mul_sub, hV_tel s']
    rw [hdiff]
    rw [Finset.mul_sum]
    have hswap :
        ∑ s' : Fin S, γ * (P sa s' * ∑ j : Fin m, w j * Δ (s', π j s')) =
        ∑ j : Fin m, w j * (γ * ∑ s' : Fin S, P sa s' * Δ (s', π j s')) := by
      calc ∑ s' : Fin S, γ * (P sa s' * ∑ j : Fin m, w j * Δ (s', π j s'))
          = ∑ s' : Fin S, ∑ j : Fin m, γ * (P sa s' * (w j * Δ (s', π j s'))) := by
            congr 1; ext s'; rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ j : Fin m, ∑ s' : Fin S, γ * (P sa s' * (w j * Δ (s', π j s'))) := Finset.sum_comm
        _ = ∑ j : Fin m, w j * (γ * ∑ s' : Fin S, P sa s' * Δ (s', π j s')) := by
            congr 1; ext j; rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext s'; ring
    exact hswap
  refine ⟨hSeg, ?_⟩
  intro S A K _ P R γ η κ Φ d w_star C P_η hκ hw_eq hA_pos
  have hDiss : ∀ θ₁ θ₂ : Fin K → ℝ,
      dotProduct (θ₁ - θ₂) (P_η *ᵥ ((w_star θ₁ - θ₁) - (w_star θ₂ - θ₂))) ≤
        -κ * (∑ k : Fin K, (θ₁ k - θ₂ k) ^ 2) := by
    intro θ₁ θ₂
    obtain ⟨m, _hm, π, w, hw_pos, hw_sum, hHdiff⟩ := hSeg P R γ (Φ *ᵥ θ₁) (Φ *ᵥ θ₂)
    let e : Fin K → ℝ := θ₁ - θ₂
    have hΦdiff : (fun x => (Φ *ᵥ θ₁) x - (Φ *ᵥ θ₂) x) = Φ *ᵥ e := by
      ext x; simp [e, Matrix.mulVec_sub]
    have hEq112 : P_η *ᵥ ((w_star θ₁ - θ₁) - (w_star θ₂ - θ₂)) =
        ∑ j : Fin m, (-(w j)) • ((P_η *ᵥ e) -
          γ • ((Φᵀ * Matrix.diagonal d) *ᵥ policyP P (π j) (Φ *ᵥ e))) := by
      have hWdiff : P_η *ᵥ (w_star θ₁ - w_star θ₂) =
          (Φᵀ * Matrix.diagonal d) *ᵥ (fun sa => bellmanH P R γ (Φ *ᵥ θ₁) sa -
            bellmanH P R γ (Φ *ᵥ θ₂) sa) := by
        rw [Matrix.mulVec_sub, hw_eq θ₁, hw_eq θ₂, ← Matrix.mulVec_sub]
        rfl
      have hLHS : P_η *ᵥ ((w_star θ₁ - θ₁) - (w_star θ₂ - θ₂)) =
          P_η *ᵥ (w_star θ₁ - w_star θ₂) - P_η *ᵥ e := by
        have : (w_star θ₁ - θ₁) - (w_star θ₂ - θ₂) = (w_star θ₁ - w_star θ₂) - e := by
          ext k; simp [e]; ring
        rw [this, Matrix.mulVec_sub]
      rw [hLHS, hWdiff]
      ext k
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct]
      have hstep : ∑ sa : Fin S × Fin A, (Φᵀ * Matrix.diagonal d) k sa *
            (bellmanH P R γ (Φ *ᵥ θ₁) sa - bellmanH P R γ (Φ *ᵥ θ₂) sa) =
          ∑ j : Fin m, w j * (γ * ∑ sa : Fin S × Fin A,
            (Φᵀ * Matrix.diagonal d) k sa * policyP P (π j) (Φ *ᵥ e) sa) := by
        calc ∑ sa : Fin S × Fin A, (Φᵀ * Matrix.diagonal d) k sa *
              (bellmanH P R γ (Φ *ᵥ θ₁) sa - bellmanH P R γ (Φ *ᵥ θ₂) sa)
            = ∑ sa : Fin S × Fin A, ∑ j : Fin m,
                (Φᵀ * Matrix.diagonal d) k sa * (w j * (γ * policyP P (π j) (Φ *ᵥ e) sa)) := by
              congr 1; ext sa; rw [hHdiff sa, hΦdiff, Finset.mul_sum]
          _ = ∑ j : Fin m, ∑ sa : Fin S × Fin A,
                (Φᵀ * Matrix.diagonal d) k sa * (w j * (γ * policyP P (π j) (Φ *ᵥ e) sa)) :=
              Finset.sum_comm
          _ = ∑ j : Fin m, w j * (γ * ∑ sa : Fin S × Fin A,
                (Φᵀ * Matrix.diagonal d) k sa * policyP P (π j) (Φ *ᵥ e) sa) := by
              congr 1; ext j; rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext sa; ring
      have hPe : ∑ x : Fin K, P_η k x * e x =
          ∑ j : Fin m, w j * (∑ x : Fin K, P_η k x * e x) := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
      calc (∑ sa : Fin S × Fin A, (Φᵀ * Matrix.diagonal d) k sa *
              (bellmanH P R γ (Φ *ᵥ θ₁) sa - bellmanH P R γ (Φ *ᵥ θ₂) sa)) -
            (∑ x : Fin K, P_η k x * e x)
          = (∑ j : Fin m, w j * (γ * ∑ sa : Fin S × Fin A,
              (Φᵀ * Matrix.diagonal d) k sa * policyP P (π j) (Φ *ᵥ e) sa)) -
            (∑ j : Fin m, w j * (∑ x : Fin K, P_η k x * e x)) := by rw [hstep]; conv_lhs => rw [hPe]
        _ = ∑ j : Fin m, (-w j * ((∑ x : Fin K, P_η k x * e x) -
              γ * ∑ sa : Fin S × Fin A,
                (Φᵀ * Matrix.diagonal d) k sa * policyP P (π j) (Φ *ᵥ e) sa)) := by
            rw [← Finset.sum_sub_distrib]; congr 1; ext j; ring
    rw [show θ₁ - θ₂ = e from rfl, hEq112]
    have hDotSum :
        dotProduct e (∑ j : Fin m, (-(w j)) •
          ((P_η *ᵥ e) - γ • ((Φᵀ * Matrix.diagonal d) *ᵥ policyP P (π j) (Φ *ᵥ e)))) =
        ∑ j : Fin m, -(w j) * dotProduct e
          ((P_η *ᵥ e) - γ • ((Φᵀ * Matrix.diagonal d) *ᵥ policyP P (π j) (Φ *ᵥ e))) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1; ext j; congr 1; ext k; ring
    rw [hDotSum]
    calc ∑ j : Fin m, -(w j) * dotProduct e
            ((P_η *ᵥ e) - γ • ((Φᵀ * Matrix.diagonal d) *ᵥ policyP P (π j) (Φ *ᵥ e)))
        ≤ ∑ j : Fin m, -(w j) * (κ * ∑ k : Fin K, (e k) ^ 2) := by
          apply Finset.sum_le_sum
          intro j _
          have hAj := hA_pos (π j) e
          have hwj := le_of_lt (hw_pos j)
          nlinarith
      _ = -(∑ j : Fin m, w j) * (κ * ∑ k : Fin K, (e k) ^ 2) := by
          rw [← Finset.sum_mul]; simp [Finset.sum_neg_distrib]
      _ = -κ * ∑ k : Fin K, (θ₁ k - θ₂ k) ^ 2 := by rw [hw_sum]; dsimp [e]; ring
  refine ⟨hDiss, ?_⟩
  intro θ₁ θ₂ h1 h2
  have hle := hDiss θ₁ θ₂
  rw [h1, h2, sub_self, sub_self, sub_self, Matrix.mulVec_zero, dotProduct_zero] at hle
  have hsum_le : ∑ k : Fin K, (θ₁ k - θ₂ k) ^ 2 ≤ 0 := by nlinarith
  have hsum_nn : 0 ≤ ∑ k : Fin K, (θ₁ k - θ₂ k) ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hsum_zero : ∑ k : Fin K, (θ₁ k - θ₂ k) ^ 2 = 0 := le_antisymm hsum_le hsum_nn
  ext k
  have hk0 : (θ₁ k - θ₂ k) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum_zero k (Finset.mem_univ k)
  linarith [sq_eq_zero_iff.mp hk0]

end PartIStructural

/-! ## Section 2: Part I Witnesses -/

section PartIWitnesses

/-- Witness 1A: 2-state MDP with `η_min = 1/5` plus Ex. 4.1 (`η_min = 1/32`). -/
def witness_1a_eta_zero_fails_stmt : Prop :=
  let P_b : Matrix (Fin 2) (Fin 2) ℝ := ![![1/2, 1/2], ![1/2, 1/2]]
  let d : Fin 2 → ℝ := ![1/2, 1/2]
  let P_π : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 1]]
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![2]]
  let γ : ℝ := 9 / 10
  let C : ℝ := (Φᵀ * Matrix.diagonal d * Φ) 0 0
  let B : ℝ := (γ • (Φᵀ * Matrix.diagonal d * P_π * Φ)) 0 0
  let Φ_q : Matrix (Fin 4) (Fin 1) ℝ := ![![1/4], ![1/2], ![1/2], ![1]]
  let d_q : Fin 4 → ℝ := ![1/4, 1/4, 1/4, 1/4]
  let P_q : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 0, 1]]
  let C_q : ℝ := (Φ_qᵀ * Matrix.diagonal d_q * Φ_q) 0 0
  let B_q : ℝ := (γ • (Φ_qᵀ * Matrix.diagonal d_q * P_q * Φ_q)) 0 0
  (P_bᵀ *ᵥ d = d ∧ ∑ i, d i = 1) ∧
  (C = 5 / 2 ∧ B = 27 / 10 ∧ C - B = -(1 / 5) ∧ B / C = 27 / 25) ∧
  (∀ η : ℝ, 0 ≤ η → (B / (C + η) < 1 ↔ 1 / 5 < η)) ∧
  (∀ η : ℝ, 0 ≤ η → (|B / (C + η)| < 1 ↔ 1 / 5 < η)) ∧
  (∀ ζ : ℝ, 0 < ζ → ∃ z : ℝ, 0 < z ∧ z ^ 2 + (C + ζ) * z + ζ * (C - B) = 0) ∧
  (C_q = 25 / 64 ∧ B_q = 27 / 64 ∧ B_q / C_q = 27 / 25 ∧ B_q - C_q = 1 / 32)

theorem witness_1a_eta_zero_fails : witness_1a_eta_zero_fails_stmt := by
  dsimp only [witness_1a_eta_zero_fails_stmt]
  let P_b : Matrix (Fin 2) (Fin 2) ℝ := ![![1/2, 1/2], ![1/2, 1/2]]
  let d : Fin 2 → ℝ := ![1/2, 1/2]
  let P_π : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 1]]
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![2]]
  let Φ_q : Matrix (Fin 4) (Fin 1) ℝ := ![![1/4], ![1/2], ![1/2], ![1]]
  let d_q : Fin 4 → ℝ := ![1/4, 1/4, 1/4, 1/4]
  let P_q : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 0, 1]]
  have hstat : P_bᵀ *ᵥ d = d := by
    ext i; fin_cases i <;> simp [P_b, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hsum : ∑ i : Fin 2, d i = 1 := by simp [d, Fin.sum_univ_two]; norm_num
  have hC : (Φᵀ * Matrix.diagonal d * Φ) 0 0 = 5 / 2 := by
    simp [Φ, d, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hB : ((9 / 10 : ℝ) • (Φᵀ * Matrix.diagonal d * P_π * Φ)) 0 0 = 27 / 10 := by
    simp [Φ, d, P_π, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hCq : (Φ_qᵀ * Matrix.diagonal d_q * Φ_q) 0 0 = 25 / 64 := by
    simp [Φ_q, d_q, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  have hBq : ((9 / 10 : ℝ) • (Φ_qᵀ * Matrix.diagonal d_q * P_q * Φ_q)) 0 0 = 27 / 64 := by
    simp [Φ_q, d_q, P_q, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  refine ⟨⟨hstat, hsum⟩, ⟨hC, hB, by rw [hC, hB]; norm_num, by rw [hC, hB]; norm_num⟩,
    ?_, ?_, ?_, ⟨hCq, hBq, by rw [hCq, hBq]; norm_num, by rw [hCq, hBq]; norm_num⟩⟩
  · intro η hη
    rw [hC, hB]
    have hden : (0 : ℝ) < 5 / 2 + η := by linarith
    rw [div_lt_one hden]; constructor <;> intro h <;> linarith
  · intro η hη
    rw [hC, hB]
    have hden : (0 : ℝ) < 5 / 2 + η := by linarith
    have hpos : (0 : ℝ) ≤ (27 / 10) / (5 / 2 + η) := div_nonneg (by norm_num) (le_of_lt hden)
    rw [abs_of_nonneg hpos, div_lt_one hden]; constructor <;> intro h <;> linarith
  · intro ζ hζ
    rw [hC, hB]
    let D_disc : ℝ := (5 / 2 + ζ) ^ 2 + (4 / 5) * ζ
    have hD_pos : 0 < D_disc := by dsimp [D_disc]; nlinarith
    let z : ℝ := (-(5 / 2 + ζ) + Real.sqrt D_disc) / 2
    refine ⟨z, ?_, ?_⟩
    · have hlt : 5 / 2 + ζ < Real.sqrt D_disc := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 5 / 2 + ζ)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [D_disc]; linarith)
      dsimp [z]; linarith
    · have hsq : Real.sqrt D_disc ^ 2 = D_disc := Real.sq_sqrt (le_of_lt hD_pos)
      dsimp [z]
      calc ((-(5 / 2 + ζ) + Real.sqrt D_disc) / 2) ^ 2 +
            (5 / 2 + ζ) * ((-(5 / 2 + ζ) + Real.sqrt D_disc) / 2) + ζ * (5 / 2 - 27 / 10)
          = (Real.sqrt D_disc ^ 2 - D_disc) / 4 := by dsimp [D_disc]; ring
        _ = 0 := by rw [hsq]; ring

/-- Witness 1B: strict separation `η_min^Polyak = 0 < η_min^Hard = 9/10`. -/
def witness_1b_polyak_vs_hard_separation_stmt : Prop :=
  let P_b : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1/9, 8/9]]
  let d : Fin 2 → ℝ := ![1/10, 9/10]
  let P_π : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := ![![3], ![-1]]
  let γ : ℝ := 9 / 10
  let C : ℝ := (Φᵀ * Matrix.diagonal d * Φ) 0 0
  let B : ℝ := (γ • (Φᵀ * Matrix.diagonal d * P_π * Φ)) 0 0
  (P_bᵀ *ᵥ d = d ∧ ∑ i, d i = 1) ∧
  (C = 9 / 5 ∧ B = -(27 / 10) ∧ C - B = 9 / 2 ∧ B / C = -(3 / 2)) ∧
  (∀ η : ℝ, 0 ≤ η → B / (C + η) < 1) ∧
  (∀ η : ℝ, 0 ≤ η → (|B / (C + η)| < 1 ↔ 9 / 10 < η))

theorem witness_1b_polyak_vs_hard_separation : witness_1b_polyak_vs_hard_separation_stmt := by
  dsimp only [witness_1b_polyak_vs_hard_separation_stmt]
  let P_b : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1/9, 8/9]]
  let d : Fin 2 → ℝ := ![1/10, 9/10]
  let P_π : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := ![![3], ![-1]]
  have hstat : P_bᵀ *ᵥ d = d := by
    ext i; fin_cases i <;> simp [P_b, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hsum : ∑ i : Fin 2, d i = 1 := by simp [d, Fin.sum_univ_two]; norm_num
  have hC : (Φᵀ * Matrix.diagonal d * Φ) 0 0 = 9 / 5 := by
    simp [Φ, d, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hB : ((9 / 10 : ℝ) • (Φᵀ * Matrix.diagonal d * P_π * Φ)) 0 0 = -(27 / 10) := by
    simp [Φ, d, P_π, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨⟨hstat, hsum⟩, ⟨hC, hB, by rw [hC, hB]; norm_num, by rw [hC, hB]; norm_num⟩, ?_, ?_⟩
  · intro η hη
    rw [hC, hB]
    have hden : (0 : ℝ) < 9 / 5 + η := by linarith
    rw [div_lt_one hden]; linarith
  · intro η hη
    rw [hC, hB]
    have hden : (0 : ℝ) < 9 / 5 + η := by linarith
    have hneg : (-(27 / 10) : ℝ) / (9 / 5 + η) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hden)
    rw [abs_of_nonpos hneg, neg_div, neg_neg, div_lt_one hden]
    constructor <;> intro h <;> linarith

/-! ### Witness 1C: `7 × 8` Baird Counterexample -/

/-- `7 × 8` Baird feature matrix. -/
def bairdX : Matrix (Fin 7) (Fin 8) ℝ := fun s k =>
  if s.1 < 6 then
    if k.1 = s.1 then 2 else if k.1 = 7 then 1 else 0
  else
    if k.1 = 6 then 1 else if k.1 = 7 then 2 else 0

/-- Baird stationary weight `d = 1/7`. -/
def bairdD : Fin 7 → ℝ := fun _ => 1 / 7

/-- Baird target transition `P_π = 1_7 e_7ᵀ`. -/
def bairdP : Matrix (Fin 7) (Fin 7) ℝ := fun _ s' => if s'.1 = 6 then 1 else 0

/-- Baird `8 × 8` Gram matrix `C = Xᵀ D X`. -/
def bairdC : Matrix (Fin 8) (Fin 8) ℝ := bairdXᵀ * Matrix.diagonal bairdD * bairdX

/-- Baird `8 × 8` discounted cross-transition matrix `B(γ) = γ Xᵀ D P_π X`. -/
def bairdB (γ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  γ • (bairdXᵀ * Matrix.diagonal bairdD * bairdP * bairdX)

/-- Closed-form Baird eigenvalue `λ_Baird(η, γ) = γ(119η + 26) / ((7η + 2)(7η + 13))`. -/
def lamBaird (η γ : ℝ) : ℝ := γ * (119 * η + 26) / ((7 * η + 2) * (7 * η + 13))

/-- The Baird cubic polynomial `p_Baird(z; ζ, γ)` in Eq. (1.15). -/
def bairdCubic (z ζ γ : ℂ) : ℂ :=
  49 * z ^ 3 + (49 * ζ + 105) * z ^ 2 + ((105 - 119 * γ) * ζ + 26) * z + 26 * (1 - γ) * ζ

/-- Routh–Hurwitz criterion for a real cubic with `c₃, c₂, c₀ > 0` and `c₂ c₁ - c₃ c₀ > 0`. -/
private lemma cubic_hurwitz_of_rh {c3 c2 c1 c0 : ℝ} (hc3 : 0 < c3) (hc2 : 0 < c2) (hc0 : 0 < c0)
    (hrh : 0 < c2 * c1 - c3 * c0) (z : ℂ)
    (hroot : (c3 : ℂ) * z ^ 3 + (c2 : ℂ) * z ^ 2 + (c1 : ℂ) * z + (c0 : ℂ) = 0) :
    z.re < 0 := by
  have hc1 : 0 < c1 := by nlinarith
  set x : ℝ := z.re
  set y : ℝ := z.im
  have hre : c3 * (x ^ 3 - 3 * x * y ^ 2) + c2 * (x ^ 2 - y ^ 2) + c1 * x + c0 = 0 := by
    have h := congrArg Complex.re hroot
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re, pow_succ, pow_zero, one_mul, Complex.mul_im] at h
    have : z.re = x := rfl
    have : z.im = y := rfl
    linarith
  have him : y * (c3 * (3 * x ^ 2 - y ^ 2) + 2 * c2 * x + c1) = 0 := by
    have h := congrArg Complex.im hroot
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im, pow_succ, pow_zero, one_mul, Complex.mul_re] at h
    have : z.re = x := rfl
    have : z.im = y := rfl
    linarith
  rcases mul_eq_zero.mp him with hy0 | hquad
  · -- Real root: `y = 0`, so `c3 x^3 + c2 x^2 + c1 x + c0 = 0`, impossible for `x ≥ 0`
    rw [hy0] at hre
    by_contra hx
    push_neg at hx
    have h1 : 0 ≤ c3 * x ^ 3 := by positivity
    have h2 : 0 ≤ c2 * x ^ 2 := by positivity
    have h3 : 0 ≤ c1 * x := by positivity
    nlinarith
  · -- Non-real conjugate root: eliminate `y^2 = (3 c3 x^2 + 2 c2 x + c1) / c3`
    have hy2 : c3 * y ^ 2 = 3 * c3 * x ^ 2 + 2 * c2 * x + c1 := by linarith
    have helim : 8 * c3 ^ 2 * x ^ 3 + 8 * c3 * c2 * x ^ 2 +
        2 * (c2 ^ 2 + c3 * c1) * x + (c2 * c1 - c3 * c0) = 0 := by
      have hsub : -c3 * (c3 * (x ^ 3 - 3 * x * y ^ 2) + c2 * (x ^ 2 - y ^ 2) + c1 * x + c0) = 0 := by
        rw [hre, mul_zero]
      have hid : -c3 * (c3 * (x ^ 3 - 3 * x * y ^ 2) + c2 * (x ^ 2 - y ^ 2) + c1 * x + c0) =
          (3 * c3 * x + c2) * (c3 * y ^ 2) - c3 ^ 2 * x ^ 3 - c3 * c2 * x ^ 2 - c3 * c1 * x - c3 * c0 := by
        ring
      rw [hid, hy2] at hsub
      linarith
    by_contra hx
    push_neg at hx
    have h1 : 0 ≤ 8 * c3 ^ 2 * x ^ 3 := by positivity
    have h2 : 0 ≤ 8 * c3 * c2 * x ^ 2 := by positivity
    have h3 : 0 ≤ 2 * (c2 ^ 2 + c3 * c1) * x := by positivity
    linarith

/-- Witness 1C: full `7 × 8` Baird audit. -/
def witness_1c_baird_audit_stmt : Prop :=
  let v_ker : Fin 8 → ℝ := ![1, 1, 1, 1, 1, 1, 4, -2]
  let η_minus : ℝ := (183 - Real.sqrt 23089) / 1400
  let η_plus : ℝ := (183 + Real.sqrt 23089) / 1400
  let ζ_crit : ℝ := (-399 + Real.sqrt 155587201) / 5978
  (v_ker ≠ 0 ∧ bairdX *ᵥ v_ker = 0 ∧ bairdC *ᵥ v_ker = 0 ∧ ∀ γ, bairdB γ *ᵥ v_ker = 0) ∧
  (∀ η γ : ℝ, 0 < η →
    ∃ v : Fin 8 → ℝ, v ≠ 0 ∧
      bairdB γ *ᵥ v = lamBaird η γ • ((bairdC + η • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *ᵥ v)) ∧
  (∀ η γ lam : ℝ, 0 < η → lam ≠ 0 →
    ∀ x : Fin 8 → ℝ, x ≠ 0 →
      bairdB γ *ᵥ x = lam • ((bairdC + η • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *ᵥ x) →
      lam = lamBaird η γ) ∧
  (lamBaird 0 (99 / 100) = 99 / 100 ∧
    0 < η_minus ∧ η_minus < 1 / 10 ∧ 1 / 10 < η_plus ∧ η_plus < 1 / 4 ∧
    lamBaird (1 / 10) (99 / 100) = 4169 / 4110 ∧
    lamBaird (1 / 4) (99 / 100) = 7359 / 7375 ∧
    ∀ η : ℝ, 0 ≤ η → (lamBaird η (99 / 100) < 1 ↔ (η < η_minus ∨ η_plus < η))) ∧
  (∀ (z : ℂ) (ζ γ : ℝ) (x : Fin 8 → ℂ), x ≠ 0 →
    ((z ^ 2 • (1 : Matrix (Fin 8) (Fin 8) ℂ) +
      z • (bairdC.map Complex.ofReal + (ζ : ℂ) • 1) +
      (ζ : ℂ) • (bairdC.map Complex.ofReal - (bairdB γ).map Complex.ofReal)) *ᵥ x = 0) →
    (z = 0 ∨ z = -(4 / 7 : ℂ) ∨ z = -(ζ : ℂ) ∨ bairdCubic z ζ γ = 0)) ∧
  (∀ ζ γ : ℝ,
    (49 * ζ + 105) * ((105 - 119 * γ) * ζ + 26) - 49 * (26 * (1 - γ) * ζ) =
      7 * ((735 - 833 * γ) * ζ ^ 2 + (1575 - 1603 * γ) * ζ + 390)) ∧
  (2 < ζ_crit ∧ ζ_crit < 21 / 10 ∧
    (∀ (ζ : ℝ), 0 < ζ → ζ < ζ_crit → ∀ (z : ℂ) (x : Fin 8 → ℂ),
      x ≠ 0 → z ≠ 0 →
      ((z ^ 2 • (1 : Matrix (Fin 8) (Fin 8) ℂ) +
        z • (bairdC.map Complex.ofReal + (ζ : ℂ) • 1) +
        (ζ : ℂ) • (bairdC.map Complex.ofReal - (bairdB (99 / 100)).map Complex.ofReal)) *ᵥ x = 0) →
      z.re < 0) ∧
    (∃ (ω : ℝ) (x : Fin 8 → ℂ), 0 < ω ∧ x ≠ 0 ∧
      (((Complex.I * ω) ^ 2 • (1 : Matrix (Fin 8) (Fin 8) ℂ) +
        (Complex.I * ω) • (bairdC.map Complex.ofReal + (ζ_crit : ℂ) • 1) +
        (ζ_crit : ℂ) • (bairdC.map Complex.ofReal - (bairdB (99 / 100)).map Complex.ofReal)) *ᵥ x = 0)))

private lemma bairdX_mulVec (x : Fin 8 → ℝ) :
    (bairdX *ᵥ x) 0 = 2 * x 0 + x 7 ∧ (bairdX *ᵥ x) 1 = 2 * x 1 + x 7 ∧
    (bairdX *ᵥ x) 2 = 2 * x 2 + x 7 ∧ (bairdX *ᵥ x) 3 = 2 * x 3 + x 7 ∧
    (bairdX *ᵥ x) 4 = 2 * x 4 + x 7 ∧ (bairdX *ᵥ x) 5 = 2 * x 5 + x 7 ∧
    (bairdX *ᵥ x) 6 = x 6 + 2 * x 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bairdX, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

private lemma bairdC_mulVec (x : Fin 8 → ℝ) :
    (∀ i : Fin 8, (bairdC *ᵥ x) i =
      if i.1 < 6 then (4 / 7) * x i + (2 / 7) * x 7
      else if i.1 = 6 then (1 / 7) * x 6 + (2 / 7) * x 7
      else (2 / 7) * (x 0 + x 1 + x 2 + x 3 + x 4 + x 5) + (2 / 7) * x 6 + (10 / 7) * x 7) := by
  set y : Fin 7 → ℝ := bairdX *ᵥ x with hy_def
  have hX : y 0 = 2 * x 0 + x 7 ∧ y 1 = 2 * x 1 + x 7 ∧ y 2 = 2 * x 2 + x 7 ∧
      y 3 = 2 * x 3 + x 7 ∧ y 4 = 2 * x 4 + x 7 ∧ y 5 = 2 * x 5 + x 7 ∧
      y 6 = x 6 + 2 * x 7 := bairdX_mulVec x
  have hDy : Matrix.diagonal bairdD *ᵥ y = fun s => (1 / 7 : ℝ) * y s := by
    ext s; simp [Matrix.mulVec_diagonal, bairdD]
  have hfact : bairdC *ᵥ x = bairdXᵀ *ᵥ (fun s => (1 / 7 : ℝ) * y s) := by
    unfold bairdC; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hy_def, hDy]
  intro i
  rw [hfact]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Matrix.transpose_apply]
  rw [hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2.1, hX.2.2.2.2.2.2]
  fin_cases i <;> (simp [bairdX]; ring)

private lemma bairdB_mulVec (γ : ℝ) (x : Fin 8 → ℝ) :
    (∀ i : Fin 8, (bairdB γ *ᵥ x) i =
      (γ / 7) * (x 6 + 2 * x 7) *
        (if i.1 < 6 then 2 else if i.1 = 6 then 1 else 8)) := by
  set y : Fin 7 → ℝ := bairdX *ᵥ x with hy_def
  have hX6 : y 6 = x 6 + 2 * x 7 := (bairdX_mulVec x).2.2.2.2.2.2
  have hP : ∀ s : Fin 7, (bairdP *ᵥ y) s = x 6 + 2 * x 7 := by
    intro s
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven]
    rw [hX6]
    simp [bairdP]
  have hDP : Matrix.diagonal bairdD *ᵥ (bairdP *ᵥ y) =
      fun _ => (1 / 7 : ℝ) * (x 6 + 2 * x 7) := by
    ext s; simp only [Matrix.mulVec_diagonal, bairdD, hP]
  have hfact : bairdB γ *ᵥ x =
      γ • (bairdXᵀ *ᵥ (fun _ => (1 / 7 : ℝ) * (x 6 + 2 * x 7))) := by
    unfold bairdB
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← hy_def, hDP]
  intro i
  rw [hfact]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
    Matrix.transpose_apply]
  fin_cases i <;> (simp [bairdX]; ring)

private lemma map_ofReal_mulVec_re_im {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℂ) (i : Fin n) :
    ((M.map Complex.ofReal *ᵥ x) i).re = (M *ᵥ (fun j => (x j).re)) i ∧
    ((M.map Complex.ofReal *ᵥ x) i).im = (M *ᵥ (fun j => (x j).im)) i := by
  constructor
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [complex_re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [complex_im_sum]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private lemma bairdC_map_mulVec (x : Fin 8 → ℂ) :
    (∀ i : Fin 8, ((bairdC.map Complex.ofReal) *ᵥ x) i =
      if i.1 < 6 then (4 / 7 : ℂ) * x i + (2 / 7 : ℂ) * x 7
      else if i.1 = 6 then (1 / 7 : ℂ) * x 6 + (2 / 7 : ℂ) * x 7
      else (2 / 7 : ℂ) * (x 0 + x 1 + x 2 + x 3 + x 4 + x 5) +
        (2 / 7 : ℂ) * x 6 + (10 / 7 : ℂ) * x 7) := by
  intro i
  have hre := (map_ofReal_mulVec_re_im bairdC x i).1
  have him := (map_ofReal_mulVec_re_im bairdC x i).2
  rw [bairdC_mulVec] at hre him
  apply Complex.ext
  · rw [hre]; split_ifs <;> simp
  · rw [him]; split_ifs <;> simp

private lemma bairdB_map_mulVec (γ : ℝ) (x : Fin 8 → ℂ) :
    (∀ i : Fin 8, (((bairdB γ).map Complex.ofReal) *ᵥ x) i =
      ((γ : ℂ) / 7) * (x 6 + 2 * x 7) *
        (if i.1 < 6 then 2 else if i.1 = 6 then 1 else 8)) := by
  intro i
  have hre := (map_ofReal_mulVec_re_im (bairdB γ) x i).1
  have him := (map_ofReal_mulVec_re_im (bairdB γ) x i).2
  rw [bairdB_mulVec] at hre him
  apply Complex.ext
  · rw [hre]; split_ifs <;> simp
  · rw [him]; split_ifs <;> simp

private lemma baird_det3_eq (z ζ γ : ℂ) :
    Matrix.det (![![7 * z ^ 2 + 7 * z * ζ + 4 * z + 4 * ζ, -2 * γ * ζ, -4 * γ * ζ + 2 * z + 2 * ζ],
       ![0, 7 * z ^ 2 + 7 * z * ζ + z + ζ - γ * ζ, 2 * z + 2 * ζ - 2 * γ * ζ],
       ![12 * z + 12 * ζ, 2 * z + 2 * ζ - 8 * γ * ζ,
         7 * z ^ 2 + 7 * z * ζ + 10 * z + 10 * ζ - 16 * γ * ζ]] : Matrix (Fin 3) (Fin 3) ℂ) =
      7 * z * (z + ζ) ^ 2 * bairdCubic z ζ γ := by
  rw [Matrix.det_fin_three]
  simp [bairdCubic]
  ring

private lemma baird_pencil_spec (z : ℂ) (ζ γ : ℝ) (x : Fin 8 → ℂ) (hx : x ≠ 0)
    (hQx : ((z ^ 2 • (1 : Matrix (Fin 8) (Fin 8) ℂ) +
      z • (bairdC.map Complex.ofReal + (ζ : ℂ) • 1) +
      (ζ : ℂ) • (bairdC.map Complex.ofReal - (bairdB γ).map Complex.ofReal)) *ᵥ x = 0)) :
    (z = 0 ∨ z = -(4 / 7 : ℂ) ∨ z = -(ζ : ℂ) ∨ bairdCubic z ζ γ = 0) := by
  have hrow : ∀ i : Fin 8,
      z ^ 2 * x i + z * ((bairdC.map Complex.ofReal *ᵥ x) i + ζ * x i) +
      ζ * ((bairdC.map Complex.ofReal *ᵥ x) i - ((bairdB γ).map Complex.ofReal *ᵥ x) i) = 0 := by
    intro i
    have hi := congrFun hQx i
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
    exact hi
  by_cases hsym : ∀ i : Fin 8, i.1 < 6 → x i = x 0
  · let a := x 0; let b := x 6; let c := x 7
    have habc_ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      by_contra h
      push_neg at h
      apply hx; ext i
      fin_cases i
      · exact h.1
      · change x 1 = 0; rw [hsym 1 (by decide)]; exact h.1
      · change x 2 = 0; rw [hsym 2 (by decide)]; exact h.1
      · change x 3 = 0; rw [hsym 3 (by decide)]; exact h.1
      · change x 4 = 0; rw [hsym 4 (by decide)]; exact h.1
      · change x 5 = 0; rw [hsym 5 (by decide)]; exact h.1
      · exact h.2.1
      · exact h.2.2
    have h0 := hrow 0; rw [bairdC_map_mulVec, bairdB_map_mulVec] at h0
    have h6 := hrow 6; rw [bairdC_map_mulVec, bairdB_map_mulVec] at h6
    have h7 := hrow 7; rw [bairdC_map_mulVec, bairdB_map_mulVec] at h7
    have hsum6 : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 6 * a := by
      rw [hsym 1 (by decide), hsym 2 (by decide), hsym 3 (by decide),
        hsym 4 (by decide), hsym 5 (by decide)]
      dsimp [a]; ring
    simp only [Fin.val_zero, Nat.reduceLT, ↓reduceIte] at h0
    simp only [show (6 : Fin 8).1 = 6 from rfl, show ¬ (6 < 6) by decide, ↓reduceIte] at h6
    simp only [show (7 : Fin 8).1 = 7 from rfl, show ¬ (7 < 6) by decide,
      show ¬ (7 = 6) by decide, ↓reduceIte] at h7
    rw [hsum6] at h7
    let M : Matrix (Fin 3) (Fin 3) ℂ :=
      ![![7 * z ^ 2 + 7 * z * ζ + 4 * z + 4 * ζ, -2 * γ * ζ, -4 * γ * ζ + 2 * z + 2 * ζ],
        ![0, 7 * z ^ 2 + 7 * z * ζ + z + ζ - γ * ζ, 2 * z + 2 * ζ - 2 * γ * ζ],
        ![12 * z + 12 * ζ, 2 * z + 2 * ζ - 8 * γ * ζ,
          7 * z ^ 2 + 7 * z * ζ + 10 * z + 10 * ζ - 16 * γ * ζ]]
    have hMvec : M *ᵥ ![a, b, c] = 0 := by
      ext i; fin_cases i
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        linear_combination (7 : ℂ) * h0
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        linear_combination (7 : ℂ) * h6
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        linear_combination (7 : ℂ) * h7
    have hdet0 : M.det = 0 := by
      by_contra hne
      have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hne
      have hzero : ![a, b, c] = 0 := by
        calc ![a, b, c] = (M⁻¹ * M) *ᵥ ![a, b, c] := by
              rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
          _ = M⁻¹ *ᵥ (M *ᵥ ![a, b, c]) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hMvec, Matrix.mulVec_zero]
      rcases habc_ne with ha | hb | hc
      · exact ha (congrFun hzero 0)
      · exact hb (congrFun hzero 1)
      · exact hc (congrFun hzero 2)
    rw [show M.det = 7 * z * (z + ζ) ^ 2 * bairdCubic z ζ γ from baird_det3_eq z ζ γ] at hdet0
    rcases mul_eq_zero.mp hdet0 with h1 | hcub
    · rcases mul_eq_zero.mp h1 with h2 | hzz
      · rcases mul_eq_zero.mp h2 with h7ne | hz0
        · norm_num at h7ne
        · left; exact hz0
      · right; right; left
        have : z + ζ = 0 := sq_eq_zero_iff.mp hzz
        linear_combination this
    · right; right; right; exact hcub
  · push_neg at hsym
    obtain ⟨i, hi6, hne⟩ := hsym
    have hi := hrow i; rw [bairdC_map_mulVec, bairdB_map_mulVec] at hi
    have h0 := hrow 0; rw [bairdC_map_mulVec, bairdB_map_mulVec] at h0
    simp only [hi6, ↓reduceIte] at hi
    simp only [Fin.val_zero, Nat.reduceLT, ↓reduceIte] at h0
    have hdiff : (z + (4 / 7 : ℂ)) * (z + ζ) * (x i - x 0) = 0 := by
      linear_combination hi - h0
    have hsub_ne : x i - x 0 ≠ 0 := sub_ne_zero.mpr hne
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsub_ne) with h47 | hzz
    · right; left; linear_combination h47
    · right; right; left; linear_combination hzz

private lemma baird_hopf_audit :
    let ζ_crit : ℝ := (-399 + Real.sqrt 155587201) / 5978
    2 < ζ_crit ∧ ζ_crit < 21 / 10 ∧
    (∀ (ζ : ℝ), 0 < ζ → ζ < ζ_crit → ∀ (z : ℂ) (x : Fin 8 → ℂ),
      x ≠ 0 → z ≠ 0 →
      ((z ^ 2 • (1 : Matrix (Fin 8) (Fin 8) ℂ) +
        z • (bairdC.map Complex.ofReal + (ζ : ℂ) • 1) +
        (ζ : ℂ) • (bairdC.map Complex.ofReal - (bairdB (99 / 100)).map Complex.ofReal)) *ᵥ x = 0) →
      z.re < 0) ∧
    (∃ (ω : ℝ) (x : Fin 8 → ℂ), 0 < ω ∧ x ≠ 0 ∧
      (((Complex.I * ω) ^ 2 • (1 : Matrix (Fin 8) (Fin 8) ℂ) +
        (Complex.I * ω) • (bairdC.map Complex.ofReal + (ζ_crit : ℂ) • 1) +
        (ζ_crit : ℂ) • (bairdC.map Complex.ofReal - (bairdB (99 / 100)).map Complex.ofReal)) *ᵥ x = 0)) := by
  have hRH_id : ∀ ζ γ : ℝ,
      (49 * ζ + 105) * ((105 - 119 * γ) * ζ + 26) - 49 * (26 * (1 - γ) * ζ) =
        7 * ((735 - 833 * γ) * ζ ^ 2 + (1575 - 1603 * γ) * ζ + 390) := by
    intro ζ γ; ring
  let ζ_crit : ℝ := (-399 + Real.sqrt 155587201) / 5978
  have hsqrtH : Real.sqrt 155587201 ^ 2 = 155587201 := Real.sq_sqrt (by norm_num)
  have hH_lo : (12473 : ℝ) < Real.sqrt 155587201 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12473)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hH_hi : Real.sqrt 155587201 < (12474 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12474)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hζ_gt2 : 2 < ζ_crit := by dsimp [ζ_crit]; linarith
  have hζ_lt : ζ_crit < 21 / 10 := by dsimp [ζ_crit]; linarith
  have hζ_quad : 2989 * ζ_crit ^ 2 + 399 * ζ_crit - 13000 = 0 := by
    dsimp [ζ_crit]
    calc 2989 * ((-399 + Real.sqrt 155587201) / 5978) ^ 2 +
          399 * ((-399 + Real.sqrt 155587201) / 5978) - 13000
        = (Real.sqrt 155587201 ^ 2 - 155587201) / 11956 := by ring
      _ = 0 := by rw [hsqrtH]; ring
  have hHurwitz : ∀ (ζ : ℝ), 0 < ζ → ζ < ζ_crit → ∀ (z : ℂ) (x : Fin 8 → ℂ),
      x ≠ 0 → z ≠ 0 →
      ((z ^ 2 • (1 : Matrix (Fin 8) (Fin 8) ℂ) +
        z • (bairdC.map Complex.ofReal + (ζ : ℂ) • 1) +
        (ζ : ℂ) • (bairdC.map Complex.ofReal - (bairdB (99 / 100)).map Complex.ofReal)) *ᵥ x = 0) →
      z.re < 0 := by
    intro ζ hζ0 hζlt z x hx hz0 hQx
    rcases baird_pencil_spec z ζ (99 / 100) x hx hQx with rfl | rfl | rfl | hcub
    · exact absurd rfl hz0
    · norm_num
    · simp; linarith
    · have hrh_pos : 0 < (49 * ζ + 105) * ((105 - 119 * (99 / 100)) * ζ + 26) -
          49 * (26 * (1 - 99 / 100) * ζ) := by
        rw [hRH_id]
        have hfac : (735 - 833 * (99 / 100 : ℝ)) * ζ ^ 2 +
            (1575 - 1603 * (99 / 100 : ℝ)) * ζ + 390 =
            -(3 / 100) * (2989 * ζ ^ 2 + 399 * ζ - 13000) := by ring
        rw [hfac]
        have hq_neg : 2989 * ζ ^ 2 + 399 * ζ - 13000 < 0 := by
          have : (2989 * ζ ^ 2 + 399 * ζ - 13000) -
              (2989 * ζ_crit ^ 2 + 399 * ζ_crit - 13000) =
              (ζ - ζ_crit) * (2989 * (ζ + ζ_crit) + 399) := by ring
          have hpos_f : 0 < 2989 * (ζ + ζ_crit) + 399 := by linarith
          nlinarith
        linarith
      have hroot : ((49 : ℝ) : ℂ) * z ^ 3 + ((49 * ζ + 105 : ℝ) : ℂ) * z ^ 2 +
          (((105 - 119 * (99 / 100 : ℝ)) * ζ + 26 : ℝ) : ℂ) * z +
          ((26 * (1 - 99 / 100 : ℝ) * ζ : ℝ) : ℂ) = 0 := by
        simpa [bairdCubic] using hcub
      exact cubic_hurwitz_of_rh (by norm_num) (by linarith) (by linarith) hrh_pos z hroot
  have hHopf : ∃ (ω : ℝ) (x : Fin 8 → ℂ), 0 < ω ∧ x ≠ 0 ∧
      (((Complex.I * ω) ^ 2 • (1 : Matrix (Fin 8) (Fin 8) ℂ) +
        (Complex.I * ω) • (bairdC.map Complex.ofReal + (ζ_crit : ℂ) • 1) +
        (ζ_crit : ℂ) • (bairdC.map Complex.ofReal - (bairdB (99 / 100)).map Complex.ofReal)) *ᵥ x = 0) := by
    let c2 : ℝ := 49 * ζ_crit + 105
    let c0 : ℝ := 26 * (1 - 99 / 100) * ζ_crit
    let c1 : ℝ := (105 - 119 * (99 / 100)) * ζ_crit + 26
    have hc2_pos : 0 < c2 := by dsimp [c2]; linarith
    have hc0_pos : 0 < c0 := by dsimp [c0]; linarith
    have hrh0 : c2 * c1 - 49 * c0 = 0 := by
      dsimp [c2, c1, c0]
      rw [hRH_id]
      have : 7 * ((735 - 833 * (99 / 100 : ℝ)) * ζ_crit ^ 2 +
          (1575 - 1603 * (99 / 100 : ℝ)) * ζ_crit + 390) =
          -(21 / 100) * (2989 * ζ_crit ^ 2 + 399 * ζ_crit - 13000) := by ring
      rw [this, hζ_quad]; ring
    let ω : ℝ := Real.sqrt (c0 / c2)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos hc0_pos hc2_pos)
    have hω_sq : ω ^ 2 = c0 / c2 := Real.sq_sqrt (le_of_lt (div_pos hc0_pos hc2_pos))
    let z : ℂ := Complex.I * (ω : ℂ)
    have hcub0 : bairdCubic z ζ_crit (99 / 100) = 0 := by
      unfold bairdCubic
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
        calc (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [hI2]; ring
      have hz2 : z ^ 2 = -((ω ^ 2 : ℝ) : ℂ) := by
        dsimp [z]; push_cast; rw [mul_pow, hI2]; ring
      have hz3 : z ^ 3 = -Complex.I * ((ω ^ 2 * ω : ℝ) : ℂ) := by
        dsimp [z]; push_cast; rw [mul_pow, hI3]; ring
      have hc2_ne : (c2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc2_pos)
      have h1 : (c0 : ℂ) - (c2 : ℂ) * ((ω ^ 2 : ℝ) : ℂ) = 0 := by
        rw [hω_sq]; push_cast; field_simp [hc2_ne]; ring
      have h2 : (c1 : ℂ) - 49 * ((ω ^ 2 : ℝ) : ℂ) = 0 := by
        rw [hω_sq]; push_cast; field_simp [hc2_ne]
        have : (c2 : ℂ) * (c1 : ℂ) - 49 * (c0 : ℂ) = 0 := by exact_mod_cast hrh0
        linear_combination this
      have heq : 49 * z ^ 3 + (49 * (ζ_crit : ℂ) + 105) * z ^ 2 +
          ((105 - 119 * (99 / 100 : ℂ)) * (ζ_crit : ℂ) + 26) * z +
          26 * (1 - (99 / 100 : ℂ)) * (ζ_crit : ℂ) =
          ((c0 : ℂ) - (c2 : ℂ) * ((ω ^ 2 : ℝ) : ℂ)) +
          Complex.I * (ω : ℂ) * ((c1 : ℂ) - 49 * ((ω ^ 2 : ℝ) : ℂ)) := by
        rw [hz2, hz3]; dsimp [z, c2, c1, c0]; push_cast; ring
      rw [heq, h1, h2]; ring
    let gC : ℂ := ((99 / 100 : ℝ) : ℂ)
    let ζC : ℂ := (ζ_crit : ℂ)
    let a : ℂ := -2 * (-14 * gC * z * ζC - gC * ζC + 7 * z ^ 2 + 7 * z * ζC + z + ζC)
    let b : ℂ := -2 * (7 * z + 4) * (-gC * ζC + z + ζC)
    let c : ℂ := (7 * z + 4) * (-gC * ζC + 7 * z ^ 2 + 7 * z * ζC + z + ζC)
    let x : Fin 8 → ℂ := fun i => if i.1 < 6 then a else if i.1 = 6 then b else c
    refine ⟨ω, x, hω_pos, ?_, ?_⟩
    · intro hx0
      have hb0 : b = 0 := by have := congrFun hx0 6; simpa [x] using this
      have h7z4 : 7 * z + 4 ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp [z] at this
      have hfac2 : -gC * ζC + z + ζC ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp [z, gC, ζC] at this; linarith
      exact mul_ne_zero (mul_ne_zero (by norm_num) h7z4) hfac2 hb0
    · have hrows : ∀ (z0 ζ0 g0 : ℂ),
          let a0 := -2 * (-14 * g0 * z0 * ζ0 - g0 * ζ0 + 7 * z0 ^ 2 + 7 * z0 * ζ0 + z0 + ζ0)
          let b0 := -2 * (7 * z0 + 4) * (-g0 * ζ0 + z0 + ζ0)
          let c0 := (7 * z0 + 4) * (-g0 * ζ0 + 7 * z0 ^ 2 + 7 * z0 * ζ0 + z0 + ζ0)
          (z0 ^ 2 * a0 + z0 * ((4 / 7 : ℂ) * a0 + (2 / 7 : ℂ) * c0 + ζ0 * a0) +
            ζ0 * ((4 / 7 : ℂ) * a0 + (2 / 7 : ℂ) * c0 - (g0 / 7) * (b0 + 2 * c0) * 2) = 0) ∧
          (z0 ^ 2 * b0 + z0 * ((1 / 7 : ℂ) * b0 + (2 / 7 : ℂ) * c0 + ζ0 * b0) +
            ζ0 * ((1 / 7 : ℂ) * b0 + (2 / 7 : ℂ) * c0 - (g0 / 7) * (b0 + 2 * c0) * 1) = 0) ∧
          (z0 ^ 2 * c0 + z0 * ((2 / 7 : ℂ) * (a0 + a0 + a0 + a0 + a0 + a0) +
              (2 / 7 : ℂ) * b0 + (10 / 7 : ℂ) * c0 + ζ0 * c0) +
            ζ0 * ((2 / 7 : ℂ) * (a0 + a0 + a0 + a0 + a0 + a0) +
              (2 / 7 : ℂ) * b0 + (10 / 7 : ℂ) * c0 - (g0 / 7) * (b0 + 2 * c0) * 8) =
            z0 * (z0 + ζ0) * bairdCubic z0 ζ0 g0) := by
        intro z0 ζ0 g0; refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [bairdCubic]; ring)
      ext i
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      rw [bairdC_map_mulVec, bairdB_map_mulVec]
      have hxk : ∀ k : Fin 8, k.1 < 6 → x k = a := fun k hk => by simp [x, hk]
      have hx6 : x 6 = b := by simp [x]
      have hx7 : x 7 = c := by simp [x]
      by_cases hi6 : i.1 < 6
      · simp only [hi6, ↓reduceIte, hxk i hi6, hx6, hx7]
        exact (hrows z ζC gC).1
      · by_cases hieq6 : i.1 = 6
        · have hxi : x i = b := by simp [x, hieq6]
          simp only [hieq6, ↓reduceIte, hxi, hx6, hx7]
          exact (hrows z ζC gC).2.1
        · have hxi : x i = c := by simp [x, hi6, hieq6]
          simp only [hi6, hieq6, ↓reduceIte, hxi, hxk 0 (by decide), hxk 1 (by decide),
            hxk 2 (by decide), hxk 3 (by decide), hxk 4 (by decide), hxk 5 (by decide), hx6, hx7]
          have hcub0' : bairdCubic z ζC gC = 0 := by simpa [gC, ζC] using hcub0
          have h7 := (hrows z ζC gC).2.2
          rw [hcub0', mul_zero] at h7; exact h7
  exact ⟨hζ_gt2, hζ_lt, hHurwitz, hHopf⟩

theorem witness_1c_baird_audit : witness_1c_baird_audit_stmt := by
  dsimp only [witness_1c_baird_audit_stmt]
  have hker :
      (![(1 : ℝ), 1, 1, 1, 1, 1, 4, -2] ≠ 0 ∧
       bairdX *ᵥ ![1, 1, 1, 1, 1, 1, 4, -2] = 0 ∧
       bairdC *ᵥ ![1, 1, 1, 1, 1, 1, 4, -2] = 0 ∧
       ∀ γ, bairdB γ *ᵥ ![1, 1, 1, 1, 1, 1, 4, -2] = 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := congrFun h 0; norm_num at this
    · let u : Fin 8 → ℝ := ![1, 1, 1, 1, 1, 1, 4, -2]
      have hX := bairdX_mulVec u
      have hu : ∀ i : Fin 8, u i = if i.1 < 6 then 1 else if i.1 = 6 then 4 else -2 := by
        intro i; fin_cases i <;> rfl
      ext s; fin_cases s
      · exact hX.1.trans (by rw [hu 0, hu 7]; norm_num)
      · exact hX.2.1.trans (by rw [hu 1, hu 7]; norm_num)
      · exact hX.2.2.1.trans (by rw [hu 2, hu 7]; norm_num)
      · exact hX.2.2.2.1.trans (by rw [hu 3, hu 7]; norm_num)
      · exact hX.2.2.2.2.1.trans (by rw [hu 4, hu 7]; norm_num)
      · exact hX.2.2.2.2.2.1.trans (by rw [hu 5, hu 7]; norm_num)
      · exact hX.2.2.2.2.2.2.trans (by rw [hu 6, hu 7]; norm_num)
    · ext i; rw [bairdC_mulVec]; fin_cases i <;> simp <;> norm_num
    · intro γ; ext i; rw [bairdB_mulVec]; fin_cases i <;> simp <;> norm_num
  have heig_ex : ∀ η γ : ℝ, 0 < η →
      ∃ v : Fin 8 → ℝ, v ≠ 0 ∧
        bairdB γ *ᵥ v = lamBaird η γ • ((bairdC + η • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *ᵥ v) := by
    intro η γ hη
    let v : Fin 8 → ℝ := fun i =>
      if i.1 < 6 then 98 * η + 42 else if i.1 = 6 then 49 * η - 14 else 392 * η + 98
    refine ⟨v, ?_, ?_⟩
    · intro hv0
      have h0 : v 0 = 0 := congrFun hv0 0
      dsimp [v] at h0; linarith
    · have hden : (7 * η + 2) * (7 * η + 13) ≠ 0 := by positivity
      ext i
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [bairdB_mulVec, bairdC_mulVec]
      unfold lamBaird
      fin_cases i <;> dsimp [v] <;> field_simp [hden] <;> ring
  have heig_uniq : ∀ η γ lam : ℝ, 0 < η → lam ≠ 0 →
      ∀ x : Fin 8 → ℝ, x ≠ 0 →
        bairdB γ *ᵥ x = lam • ((bairdC + η • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *ᵥ x) →
        lam = lamBaird η γ := by
    intro η γ lam hη hlam x hx hEq
    let vt : Fin 8 → ℝ := fun i =>
      if i.1 < 6 then -28 else if i.1 = 6 then 49 * η + 70 else 98 * η + 56
    have hwx_ne : x 6 + 2 * x 7 ≠ 0 := by
      intro hwx
      have hBx0 : bairdB γ *ᵥ x = 0 := by
        ext i; simp only [Pi.zero_apply]; rw [bairdB_mulVec, hwx]; ring
      rw [hBx0] at hEq
      have hCx0 : (bairdC + η • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *ᵥ x = 0 := by
        ext i
        have hi := congrFun hEq i
        simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
        exact (mul_eq_zero.mp hi.symm).resolve_left hlam
      have hdot0 : dotProduct x ((bairdC + η • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *ᵥ x) = 0 := by
        rw [hCx0, dotProduct_zero]
      have hC_nn : 0 ≤ dotProduct x (bairdC *ᵥ x) := by
        have hXeq : dotProduct x (bairdC *ᵥ x) =
            ∑ s : Fin 7, (1 / 7 : ℝ) * ((bairdX *ᵥ x) s) ^ 2 := by
          unfold bairdC
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
          simp only [dotProduct, Matrix.mulVec_diagonal, bairdD]
          congr 1; ext s; ring
        rw [hXeq]
        exact Finset.sum_nonneg (fun s _ => mul_nonneg (by norm_num) (sq_nonneg _))
      have hsum_eq : dotProduct x ((bairdC + η • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *ᵥ x) =
          dotProduct x (bairdC *ᵥ x) + η * ∑ i : Fin 8, (x i) ^ 2 := by
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul]
        congr 2
        simp [dotProduct, sq]
      rw [hsum_eq] at hdot0
      have hsq0 : ∑ i : Fin 8, (x i) ^ 2 = 0 := by
        have hnn : 0 ≤ ∑ i : Fin 8, (x i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
        nlinarith
      apply hx; ext i
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsq0 i
        (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi0
    have hdot := congrArg (dotProduct vt) hEq
    simp only [dotProduct_smul, smul_eq_mul] at hdot
    have hLHS : dotProduct vt (bairdB γ *ᵥ x) = γ * (119 * η + 26) * (x 6 + 2 * x 7) := by
      simp only [dotProduct, Fin.sum_univ_eight, bairdB_mulVec]
      dsimp [vt]; ring
    have hRHS : dotProduct vt ((bairdC + η • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *ᵥ x) =
        (7 * η + 2) * (7 * η + 13) * (x 6 + 2 * x 7) := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight, bairdC_mulVec]
      dsimp [vt]; ring
    rw [hLHS, hRHS] at hdot
    have hden : (7 * η + 2) * (7 * η + 13) ≠ 0 := by positivity
    unfold lamBaird
    have hcancel : lam * ((7 * η + 2) * (7 * η + 13)) = γ * (119 * η + 26) := by
      have : (lam * ((7 * η + 2) * (7 * η + 13)) - γ * (119 * η + 26)) * (x 6 + 2 * x 7) = 0 := by
        linarith
      linarith [(mul_eq_zero.mp this).resolve_right hwx_ne]
    field_simp [hden]; linarith
  have hsqrt23089 : Real.sqrt 23089 ^ 2 = 23089 := Real.sq_sqrt (by norm_num)
  have h23089_lo : (151 : ℝ) < Real.sqrt 23089 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 151)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h23089_hi : Real.sqrt 23089 < (152 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 152)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hreent :
      lamBaird 0 (99 / 100) = 99 / 100 ∧
      0 < (183 - Real.sqrt 23089) / 1400 ∧
      (183 - Real.sqrt 23089) / 1400 < 1 / 10 ∧
      1 / 10 < (183 + Real.sqrt 23089) / 1400 ∧
      (183 + Real.sqrt 23089) / 1400 < 1 / 4 ∧
      lamBaird (1 / 10) (99 / 100) = 4169 / 4110 ∧
      lamBaird (1 / 4) (99 / 100) = 7359 / 7375 ∧
      ∀ η : ℝ, 0 ≤ η →
        (lamBaird η (99 / 100) < 1 ↔
          (η < (183 - Real.sqrt 23089) / 1400 ∨ (183 + Real.sqrt 23089) / 1400 < η)) := by
    refine ⟨by unfold lamBaird; norm_num, by linarith, by linarith, by linarith, by linarith,
      by unfold lamBaird; norm_num, by unfold lamBaird; norm_num, ?_⟩
    intro η hη
    unfold lamBaird
    have hden : 0 < (7 * η + 2) * (7 * η + 13) := by positivity
    rw [div_lt_one hden]
    have hquad :
        (7 * η + 2) * (7 * η + 13) - (99 / 100) * (119 * η + 26) =
        49 * ((η - (183 - Real.sqrt 23089) / 1400) * (η - (183 + Real.sqrt 23089) / 1400)) := by
      have : ((183 - Real.sqrt 23089) / 1400) * ((183 + Real.sqrt 23089) / 1400) = 13 / 2450 := by
        calc ((183 - Real.sqrt 23089) / 1400) * ((183 + Real.sqrt 23089) / 1400)
            = (183 ^ 2 - Real.sqrt 23089 ^ 2) / 1960000 := by ring
          _ = (183 ^ 2 - 23089) / 1960000 := by rw [hsqrt23089]
          _ = 13 / 2450 := by norm_num
      ring_nf
      rw [hsqrt23089]; ring
    constructor
    · intro hlt
      have hpos : 0 < (η - (183 - Real.sqrt 23089) / 1400) *
          (η - (183 + Real.sqrt 23089) / 1400) := by linarith
      rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; linarith
      · left; linarith
    · intro hor
      have hpos : 0 < (η - (183 - Real.sqrt 23089) / 1400) *
          (η - (183 + Real.sqrt 23089) / 1400) := by
        rcases hor with hlt | hgt
        · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · exact mul_pos (by linarith) (by linarith)
      linarith
  have hRH_id : ∀ ζ γ : ℝ,
      (49 * ζ + 105) * ((105 - 119 * γ) * ζ + 26) - 49 * (26 * (1 - γ) * ζ) =
        7 * ((735 - 833 * γ) * ζ ^ 2 + (1575 - 1603 * γ) * ζ + 390) := by
    intro ζ γ; ring
  exact ⟨hker, heig_ex, heig_uniq, hreent, baird_pencil_spec, hRH_id, baird_hopf_audit⟩

/-- Witness 1D: full-column-rank (`det Φ = 1/2`, `C ≻ 0`) 2-state re-entrant ridge instability. -/
def witness_1d_full_rank_reentrant_stmt : Prop :=
  let P_b : Matrix (Fin 2) (Fin 2) ℝ := ![![9/10, 1/10], ![9/10, 1/10]]
  let d : Fin 2 → ℝ := ![9/10, 1/10]
  let P_π : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 1]]
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![2, 1/2]]
  let γ : ℝ := 9 / 10
  let C : Matrix (Fin 2) (Fin 2) ℝ := Φᵀ * Matrix.diagonal d * Φ
  let B : Matrix (Fin 2) (Fin 2) ℝ := γ • (Φᵀ * Matrix.diagonal d * P_π * Φ)
  let lam1D : ℝ → ℝ := fun η => 9 * (890 * η + 9) / (10 * (400 * η ^ 2 + 530 * η + 9))
  let η_m : ℝ := (271 - Real.sqrt 72001) / 800
  let η_p : ℝ := (271 + Real.sqrt 72001) / 800
  (P_bᵀ *ᵥ d = d ∧ ∑ i, d i = 1) ∧
  (Φ.det = 1 / 2 ∧ C = ![![13/10, 1/10], ![1/10, 1/40]] ∧ C.det = 9 / 400 ∧
    B = ![![99/50, 99/200], ![9/100, 9/400]] ∧ B.det = 0) ∧
  (∀ η : ℝ, 0 ≤ η →
    let M_η := (C + η • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * B
    M_η.trace = lam1D η ∧ M_η.det = 0) ∧
  (lam1D 0 = 9 / 10 ∧ lam1D (1 / 10) = 147 / 110 ∧ lam1D 1 = 8091 / 9390 ∧
    0 < η_m ∧ η_m < 1 / 10 ∧ 1 / 10 < η_p ∧ η_p < 1 ∧
    ∀ η : ℝ, 0 ≤ η → (lam1D η < 1 ↔ (η < η_m ∨ η_p < η)))

theorem witness_1d_full_rank_reentrant : witness_1d_full_rank_reentrant_stmt := by
  dsimp only [witness_1d_full_rank_reentrant_stmt]
  let P_b : Matrix (Fin 2) (Fin 2) ℝ := ![![9/10, 1/10], ![9/10, 1/10]]
  let d : Fin 2 → ℝ := ![9/10, 1/10]
  let P_π : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 1]]
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![2, 1/2]]
  let C_mat : Matrix (Fin 2) (Fin 2) ℝ := ![![13/10, 1/10], ![1/10, 1/40]]
  let B_mat : Matrix (Fin 2) (Fin 2) ℝ := ![![99/50, 99/200], ![9/100, 9/400]]
  have hstat : P_bᵀ *ᵥ d = d := by
    ext i; fin_cases i <;> simp [P_b, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hsum : ∑ i : Fin 2, d i = 1 := by simp [d, Fin.sum_univ_two]; norm_num
  have hΦdet : Φ.det = 1 / 2 := by
    simp [Φ, Matrix.det_fin_two]
  have hC : Φᵀ * Matrix.diagonal d * Φ = C_mat := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, d, C_mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hCdet : C_mat.det = 9 / 400 := by
    simp [C_mat, Matrix.det_fin_two]; norm_num
  have hB : ((9 / 10 : ℝ) • (Φᵀ * Matrix.diagonal d * P_π * Φ)) = B_mat := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, d, P_π, B_mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hBdet : B_mat.det = 0 := by
    simp [B_mat, Matrix.det_fin_two]; norm_num
  have hM : ∀ η : ℝ, 0 ≤ η →
      ((C_mat + η • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * B_mat).trace =
        9 * (890 * η + 9) / (10 * (400 * η ^ 2 + 530 * η + 9)) ∧
      ((C_mat + η • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * B_mat).det = 0 := by
    intro η hη
    let P_η : Matrix (Fin 2) (Fin 2) ℝ := C_mat + η • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hdetP : P_η.det = (400 * η ^ 2 + 530 * η + 9) / 400 := by
      simp [P_η, C_mat, Matrix.det_fin_two]; ring
    have hden_pos : 0 < 400 * η ^ 2 + 530 * η + 9 := by positivity
    have hPinv : P_η⁻¹ =
        ![![(1/40 + η) / P_η.det, -(1/10) / P_η.det],
          ![-(1/10) / P_η.det, (13/10 + η) / P_η.det]] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_two]; rw [hdetP];
         simp [P_η, C_mat]; field_simp [ne_of_gt hden_pos]; ring)
    constructor
    · change (P_η⁻¹ * B_mat).trace = _
      rw [hPinv]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hdetP]
      simp [B_mat]
      field_simp [ne_of_gt hden_pos]; ring
    · change (P_η⁻¹ * B_mat).det = 0
      rw [Matrix.det_mul, hBdet, mul_zero]
  have hsqrt72001 : Real.sqrt 72001 ^ 2 = 72001 := Real.sq_sqrt (by norm_num)
  have h72001_lo : (268 : ℝ) < Real.sqrt 72001 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 268)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h72001_hi : Real.sqrt 72001 < (269 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 269)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨⟨hstat, hsum⟩, ⟨hΦdet, hC, by rw [hC]; exact hCdet, hB, by rw [hB]; exact hBdet⟩, ?_, ?_⟩
  · intro η hη; rw [hC, hB]; exact hM η hη
  · refine ⟨by norm_num, by norm_num, by norm_num,
      by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro η hη
    have hden : 0 < 10 * (400 * η ^ 2 + 530 * η + 9) := by positivity
    rw [div_lt_one hden]
    have hquad :
        10 * (400 * η ^ 2 + 530 * η + 9) - 9 * (890 * η + 9) =
        4000 * ((η - (271 - Real.sqrt 72001) / 800) * (η - (271 + Real.sqrt 72001) / 800)) := by
      have hexp :
          4000 * ((η - (271 - Real.sqrt 72001) / 800) * (η - (271 + Real.sqrt 72001) / 800)) =
          4000 * η ^ 2 - 2710 * η + (271 ^ 2 - Real.sqrt 72001 ^ 2) / 160 := by ring
      rw [hexp, hsqrt72001]; ring
    constructor
    · intro hlt
      have hpos : 0 < (η - (271 - Real.sqrt 72001) / 800) *
          (η - (271 + Real.sqrt 72001) / 800) := by linarith
      rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; linarith
      · left; linarith
    · intro hor
      have hpos : 0 < (η - (271 - Real.sqrt 72001) / 800) *
          (η - (271 + Real.sqrt 72001) / 800) := by
        rcases hor with hlt | hgt
        · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · exact mul_pos (by linarith) (by linarith)
      linarith

end PartIWitnesses

/-! ## Section 3: Part II — Target-Network Q-Learning (`2203.02628v2` App. D.1 Eq. 17) -/

section PartIIWitnesses

/-- Witness 2A operator `T_r` on the 2-state, 2-action MDP (`Fin 4 ≃ (s1,a1), (s1,a2), (s2,a1), (s2,a2)`). -/
def witness2A_phi : Fin 4 → ℝ := ![1, 1/4, -1/4, -1/4]
def witness2A_d : Fin 4 → ℝ := ![1/24, 19/24, 1/12, 1/12]
def witness2A_R : Fin 4 → ℝ := ![1/100, 1/100, 1, 1]

def witness2A_H (Q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let m1 := max (Q 0) (Q 1)
  let m2 := max (Q 2) (Q 3)
  ![1/100 + (9/10) * ((9/10) * m1 + (1/10) * m2),
    1/100 + (9/10) * ((9/10) * m1 + (1/10) * m2),
    1 + (9/10) * ((1/2) * m1 + (1/2) * m2),
    1 + (9/10) * ((1/2) * m1 + (1/2) * m2)]

def witness2A_thetaNext (Q : Fin 4 → ℝ) : ℝ :=
  (∑ i : Fin 4, witness2A_d i * witness2A_phi i * witness2A_H Q i) /
    (∑ i : Fin 4, witness2A_d i * (witness2A_phi i) ^ 2)

def witness2A_Tr (Q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => clip 10 (witness2A_phi i * witness2A_thetaNext Q)

def witness2A_f (θ : ℝ) : ℝ :=
  witness2A_thetaNext (fun i => clip 10 (witness2A_phi i * θ))

/-- `2203.02628` Example 4.1 (`R ≡ 0`, normalized `Φ = (1/4, 1/2, 1/2, 1)ᵀ`, `D = (1/4)I_4`,
`γ = 9/10`, `r = 10`). -/
def ex41_phi : Fin 4 → ℝ := ![1/4, 1/2, 1/2, 1]
def ex41_d : Fin 4 → ℝ := ![1/4, 1/4, 1/4, 1/4]

def ex41_H0 (Q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let m1 := max (Q 0) (Q 1)
  let m2 := max (Q 2) (Q 3)
  ![(9/10) * m1, (9/10) * m2, (9/10) * m1, (9/10) * m2]

def ex41_thetaNext0 (Q : Fin 4 → ℝ) : ℝ :=
  (∑ i : Fin 4, ex41_d i * ex41_phi i * ex41_H0 Q i) /
    (∑ i : Fin 4, ex41_d i * (ex41_phi i) ^ 2)

def ex41_Tr0 (Q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => clip 10 (ex41_phi i * ex41_thetaNext0 Q)

def ex41_f0 (θ : ℝ) : ℝ :=
  ex41_thetaNext0 (fun i => clip 10 (ex41_phi i * θ))

/-- Theorem 2(a) & Witness 2A: 3 exact rational fixed points (`-377/561`, `1508/2805`, `65812/3927`) + Ex. 4.1 `540/49`. -/
def witness_2a_three_fixed_points_stmt : Prop :=
  let P_state : Matrix (Fin 2) (Fin 2) ℝ := ![![9/10, 1/10], ![1/2, 1/2]]
  let μ : Fin 2 → ℝ := ![5/6, 1/6]
  let θ₁ : ℝ := -(377 / 561)
  let θ₂ : ℝ := 1508 / 2805
  let θ₃ : ℝ := 65812 / 3927
  let Q₁ : Fin 4 → ℝ := fun i => clip 10 (witness2A_phi i * θ₁)
  let Q₂ : Fin 4 → ℝ := fun i => clip 10 (witness2A_phi i * θ₂)
  let Q₃ : Fin 4 → ℝ := fun i => clip 10 (witness2A_phi i * θ₃)
  let θ_plus : ℝ := 540 / 49
  let Q_plus : Fin 4 → ℝ := fun i => clip 10 (ex41_phi i * θ_plus)
  (P_stateᵀ *ᵥ μ = μ ∧ ∑ s, μ s = 1 ∧ ∑ i, witness2A_d i = 1 ∧
    (∀ i, 0 < witness2A_d i) ∧ (∀ i, |witness2A_phi i| ≤ 1) ∧
    (∀ i, 0 < witness2A_R i ∧ witness2A_R i ≤ 1) ∧
    (∑ i : Fin 4, witness2A_d i * (witness2A_phi i) ^ 2) = 13 / 128) ∧
  (witness2A_Tr Q₁ = Q₁ ∧ witness2A_Tr Q₂ = Q₂ ∧ witness2A_Tr Q₃ = Q₃ ∧
    Q₁ ≠ Q₂ ∧ Q₂ ≠ Q₃ ∧ Q₁ ≠ Q₃ ∧ Q₁ 0 < Q₁ 1 ∧ Q₃ 1 < Q₃ 0) ∧
  ((∀ θ, -10 ≤ θ → θ ≤ 0 → witness2A_f θ = (138 / 325) * θ - 29 / 75) ∧
   (∀ θ, 0 ≤ θ → θ ≤ 10 → witness2A_f θ = (447 / 260) * θ - 29 / 75) ∧
   (∀ θ, 10 ≤ θ → θ ≤ 40 → witness2A_f θ = 16453 / 975 - (9 / 1300) * θ)) ∧
  (ex41_Tr0 0 = 0 ∧ ex41_Tr0 Q_plus = Q_plus ∧ Q_plus ≠ 0 ∧ Q_plus 3 = 10 ∧
    ∀ θ, 10 ≤ θ → θ ≤ 20 → ex41_f0 θ = (27 / 125) * θ + 216 / 25)

theorem witness_2a_three_fixed_points : witness_2a_three_fixed_points_stmt := by
  dsimp only [witness_2a_three_fixed_points_stmt]
  have hstat : (![![(9/10 : ℝ), 1/10], ![1/2, 1/2]] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ ![5/6, 1/6] =
      ![5/6, 1/6] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hμsum : ∑ s : Fin 2, (![(5/6 : ℝ), 1/6] s) = 1 := by simp [Fin.sum_univ_two]; norm_num
  have hdsum : ∑ i : Fin 4, witness2A_d i = 1 := by
    simp [witness2A_d, Fin.sum_univ_four]; norm_num
  have hdpos : ∀ i : Fin 4, 0 < witness2A_d i := by
    intro i; fin_cases i <;> (dsimp [witness2A_d]; norm_num)
  have hφle : ∀ i : Fin 4, |witness2A_phi i| ≤ 1 := by
    intro i; fin_cases i <;> (dsimp [witness2A_phi]; norm_num)
  have hR : ∀ i : Fin 4, 0 < witness2A_R i ∧ witness2A_R i ≤ 1 := by
    intro i; fin_cases i <;> (dsimp [witness2A_R]; norm_num)
  have hc : (∑ i : Fin 4, witness2A_d i * (witness2A_phi i) ^ 2) = 13 / 128 := by
    simp [witness2A_d, witness2A_phi, Fin.sum_univ_four]; norm_num
  have hth2A : ∀ Q : Fin 4 → ℝ,
      witness2A_thetaNext Q =
        (561 / 325) * max (Q 0) (Q 1) + (9 / 325) * max (Q 2) (Q 3) - 29 / 75 := by
    intro Q; unfold witness2A_thetaNext witness2A_H; rw [hc]
    simp [Fin.sum_univ_four, witness2A_d, witness2A_phi]; ring
  have h2A_tail : ∀ θ, -40 ≤ θ → θ ≤ 40 →
      clip 10 (witness2A_phi 1 * θ) = (1 / 4) * θ ∧
      clip 10 (witness2A_phi 2 * θ) = -(1 / 4) * θ ∧
      clip 10 (witness2A_phi 3 * θ) = -(1 / 4) * θ := by
    intro θ hlo hhi
    have h1 : witness2A_phi 1 = 1 / 4 := by simp [witness2A_phi]
    have h2 : witness2A_phi 2 = -(1 / 4) := by simp [witness2A_phi]; ring
    have h3 : witness2A_phi 3 = -(1 / 4) := by simp [witness2A_phi]; ring
    rw [h1, h2, h3]
    exact ⟨clip_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩),
      clip_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩),
      clip_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
  have hf1 : ∀ θ, -10 ≤ θ → θ ≤ 0 → witness2A_f θ = (138 / 325) * θ - 29 / 75 := by
    intro θ hlo hhi; unfold witness2A_f; rw [hth2A]
    have ht := h2A_tail θ (by linarith) (by linarith)
    have hc0 : clip 10 (witness2A_phi 0 * θ) = θ := by
      rw [show witness2A_phi 0 = 1 by simp [witness2A_phi], one_mul]
      exact clip_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [hc0, ht.1, ht.2.1, ht.2.2, max_eq_right (by linarith : θ ≤ (1 / 4) * θ), max_self]; ring
  have hf2 : ∀ θ, 0 ≤ θ → θ ≤ 10 → witness2A_f θ = (447 / 260) * θ - 29 / 75 := by
    intro θ hlo hhi; unfold witness2A_f; rw [hth2A]
    have ht := h2A_tail θ (by linarith) (by linarith)
    have hc0 : clip 10 (witness2A_phi 0 * θ) = θ := by
      rw [show witness2A_phi 0 = 1 by simp [witness2A_phi], one_mul]
      exact clip_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [hc0, ht.1, ht.2.1, ht.2.2, max_eq_left (by linarith : (1 / 4) * θ ≤ θ), max_self]; ring
  have hf3 : ∀ θ, 10 ≤ θ → θ ≤ 40 → witness2A_f θ = 16453 / 975 - (9 / 1300) * θ := by
    intro θ hlo hhi; unfold witness2A_f; rw [hth2A]
    have ht := h2A_tail θ (by linarith) hhi
    have hc0 : clip 10 (witness2A_phi 0 * θ) = 10 := by
      rw [show witness2A_phi 0 = 1 by simp [witness2A_phi], one_mul]
      unfold clip; rw [max_eq_left (by linarith), min_eq_right hlo]
    rw [hc0, ht.1, ht.2.1, ht.2.2, max_eq_left (by linarith : (1 / 4) * θ ≤ 10), max_self]; ring
  have hfp1 : witness2A_f (-(377 / 561)) = -(377 / 561) := by
    rw [hf1 _ (by norm_num) (by norm_num)]; norm_num
  have hfp2 : witness2A_f (1508 / 2805) = 1508 / 2805 := by
    rw [hf2 _ (by norm_num) (by norm_num)]; norm_num
  have hfp3 : witness2A_f (65812 / 3927) = 65812 / 3927 := by
    rw [hf3 _ (by norm_num) (by norm_num)]; norm_num
  have hTr_of_fp : ∀ θ, witness2A_f θ = θ →
      witness2A_Tr (fun i => clip 10 (witness2A_phi i * θ)) =
      fun i => clip 10 (witness2A_phi i * θ) := by
    intro θ hfp; ext i; unfold witness2A_Tr
    change clip 10 (witness2A_phi i * witness2A_f θ) = _; rw [hfp]
  have hTr1 := hTr_of_fp _ hfp1
  have hTr2 := hTr_of_fp _ hfp2
  have hTr3 := hTr_of_fp _ hfp3
  have hQ1_0 : clip 10 (witness2A_phi 0 * -(377 / 561)) = -(377 / 561) := by
    simp [witness2A_phi, clip]; norm_num
  have hQ1_1 : clip 10 (witness2A_phi 1 * -(377 / 561)) = -(377 / 2244) := by
    simp [witness2A_phi, clip]; norm_num
  have hQ2_0 : clip 10 (witness2A_phi 0 * (1508 / 2805)) = 1508 / 2805 := by
    simp [witness2A_phi, clip]; norm_num
  have hQ3_0 : clip 10 (witness2A_phi 0 * (65812 / 3927)) = 10 := by
    simp [witness2A_phi, clip]; norm_num
  have hQ3_1 : clip 10 (witness2A_phi 1 * (65812 / 3927)) = 16453 / 3927 := by
    simp [witness2A_phi, clip]; norm_num
  have hc41 : (∑ i : Fin 4, ex41_d i * (ex41_phi i) ^ 2) = 25 / 64 := by
    simp [ex41_d, ex41_phi, Fin.sum_univ_four]; norm_num
  have hth41 : ∀ Q : Fin 4 → ℝ,
      ex41_thetaNext0 Q = (54 / 125) * max (Q 0) (Q 1) + (108 / 125) * max (Q 2) (Q 3) := by
    intro Q
    unfold ex41_thetaNext0 ex41_H0
    rw [hc41]
    simp [Fin.sum_univ_four, ex41_d, ex41_phi]
    ring
  have hf41 : ∀ θ, 10 ≤ θ → θ ≤ 20 → ex41_f0 θ = (27 / 125) * θ + 216 / 25 := by
    intro θ hlo hhi
    unfold ex41_f0
    rw [hth41]
    have h0 : clip 10 (ex41_phi 0 * θ) = (1 / 4) * θ := by
      rw [show ex41_phi 0 = 1 / 4 by simp [ex41_phi]]
      exact clip_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h1 : clip 10 (ex41_phi 1 * θ) = (1 / 2) * θ := by
      rw [show ex41_phi 1 = 1 / 2 by simp [ex41_phi]]
      exact clip_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h2 : clip 10 (ex41_phi 2 * θ) = (1 / 2) * θ := by
      rw [show ex41_phi 2 = 1 / 2 by simp [ex41_phi]]
      exact clip_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h3 : clip 10 (ex41_phi 3 * θ) = 10 := by
      rw [show ex41_phi 3 = 1 by simp [ex41_phi], one_mul]
      unfold clip; rw [max_eq_left (by linarith), min_eq_right hlo]
    rw [h0, h1, h2, h3, max_eq_right (by linarith : (1 / 4) * θ ≤ (1 / 2) * θ),
      max_eq_right (by linarith : (1 / 2) * θ ≤ 10)]
    ring
  have hTr41_0 : ex41_Tr0 0 = 0 := by
    ext i; unfold ex41_Tr0 ex41_thetaNext0 ex41_H0
    rw [hc41]
    simp [Fin.sum_univ_four, clip]
  have hfp41 : ex41_f0 (540 / 49) = 540 / 49 := by
    rw [hf41 _ (by norm_num) (by norm_num)]; norm_num
  have hTr41_p : ex41_Tr0 (fun i => clip 10 (ex41_phi i * (540 / 49))) =
      fun i => clip 10 (ex41_phi i * (540 / 49)) := by
    ext i; unfold ex41_Tr0; change clip 10 (ex41_phi i * ex41_f0 (540 / 49)) = _
    rw [hfp41]
  have hQp3 : clip 10 (ex41_phi 3 * (540 / 49)) = 10 := by
    simp [ex41_phi, clip]; norm_num
  refine ⟨⟨hstat, hμsum, hdsum, hdpos, hφle, hR, hc⟩,
    ⟨hTr1, hTr2, hTr3, ?_, ?_, ?_, by linarith, by linarith⟩,
    ⟨hf1, hf2, hf3⟩,
    ⟨hTr41_0, hTr41_p, ?_, hQp3, hf41⟩⟩
  · intro h; have := congrFun h 0; linarith
  · intro h; have := congrFun h 0; linarith
  · intro h; have := congrFun h 0; linarith
  · intro h; have := congrFun h 3; simp only [Pi.zero_apply] at this; linarith

/-! ### Theorem 2(b) & Witness 2B: Unique Fixed Point Yet Strictly Attracting Interior 2-Cycle -/

def witness2B_phi : Fin 2 → ℝ := ![1, -(1 / 5)]
def witness2B_d : Fin 2 → ℝ := ![1 / 25, 24 / 25]
def witness2B_R : Fin 2 → ℝ := ![1 / 2, 1 / 20]

def witness2B_H (Q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let m := max (Q 0) (Q 1)
  ![1 / 2 + (9 / 10) * m, 1 / 20 + (9 / 10) * m]

def witness2B_thetaNext (Q : Fin 2 → ℝ) : ℝ :=
  (∑ i : Fin 2, witness2B_d i * witness2B_phi i * witness2B_H Q i) /
    (∑ i : Fin 2, witness2B_d i * (witness2B_phi i) ^ 2)

def witness2B_Tr (Q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => clip 10 (witness2B_phi i * witness2B_thetaNext Q)

def witness2B_f (θ : ℝ) : ℝ :=
  witness2B_thetaNext (fun i => clip 10 (witness2B_phi i * θ))

/-- Theorem 2(b) & Witness 2B: unique FP `13/269`, attracting 2-cycle `-4745/77261 ↔ 8593/77261` (rate `29241/48020`), divergence from `Q_0 = 0`. -/
def witness_2b_unique_fp_attracting_2cycle_stmt : Prop :=
  let θ_bar : ℝ := 13 / 269
  let θ_A : ℝ := -(4745 / 77261)
  let θ_B : ℝ := 8593 / 77261
  let Q_bar : Fin 2 → ℝ := fun i => clip 10 (witness2B_phi i * θ_bar)
  let Q_A : Fin 2 → ℝ := fun i => clip 10 (witness2B_phi i * θ_A)
  let Q_B : Fin 2 → ℝ := fun i => clip 10 (witness2B_phi i * θ_B)
  (∑ i, witness2B_d i = 1 ∧ (∀ i, 0 < witness2B_d i) ∧ (∀ i, |witness2B_phi i| ≤ 1) ∧
    (∀ i, 0 < witness2B_R i ∧ witness2B_R i ≤ 1) ∧
    (∑ i : Fin 2, witness2B_d i * (witness2B_phi i) ^ 2) = 49 / 625) ∧
  (∀ θ : ℝ, witness2B_f θ = θ ↔ θ = θ_bar) ∧
  (∀ Q : Fin 2 → ℝ, witness2B_Tr Q = Q ↔ Q = Q_bar) ∧
  (witness2B_f θ_A = θ_B ∧ witness2B_f θ_B = θ_A ∧
    witness2B_Tr Q_A = Q_B ∧ witness2B_Tr Q_B = Q_A ∧ Q_A ≠ Q_B ∧
    (∀ i, |Q_A i| < 10) ∧ (∀ i, |Q_B i| < 10) ∧
    Q_A 0 < Q_A 1 ∧ Q_B 1 < Q_B 0) ∧
  (∀ θ, 13 / 171 ≤ θ → θ ≤ 13 / 98 →
    -(949 / 9604) ≤ witness2B_f θ ∧ witness2B_f θ ≤ 0 ∧
    witness2B_f (witness2B_f θ) - θ_B = -(29241 / 48020) * (θ - θ_B)) ∧
  (∀ θ, -(949 / 9604) ≤ θ → θ ≤ 0 →
    13 / 171 ≤ witness2B_f θ ∧ witness2B_f θ ≤ 13 / 98 ∧
    witness2B_f (witness2B_f θ) - θ_A = -(29241 / 48020) * (θ - θ_A)) ∧
  (∀ k : ℕ,
    infNorm (fun i => (witness2B_Tr^[2 * k + 1] 0) i - Q_B i) ≤
      (29241 / 48020 : ℝ) ^ k * |13 / 98 - θ_B| ∧
    infNorm (fun i => (witness2B_Tr^[2 * k + 2] 0) i - Q_A i) ≤
      (29241 / 48020 : ℝ) ^ k * |-(949 / 9604) - θ_A|) ∧
  (∀ t : ℕ, 1 ≤ t →
    (1274 / 45999 : ℝ) ≤ infNorm (fun i => (witness2B_Tr^[t] 0) i - Q_bar i))

theorem witness_2b_unique_fp_attracting_2cycle : witness_2b_unique_fp_attracting_2cycle_stmt := by
  dsimp only [witness_2b_unique_fp_attracting_2cycle_stmt]
  have hdsum : ∑ i : Fin 2, witness2B_d i = 1 := by simp [witness2B_d, Fin.sum_univ_two]; norm_num
  have hdpos : ∀ i : Fin 2, 0 < witness2B_d i := by
    intro i; fin_cases i <;> (dsimp [witness2B_d]; norm_num)
  have hφle : ∀ i : Fin 2, |witness2B_phi i| ≤ 1 := by
    intro i; fin_cases i <;> (dsimp [witness2B_phi]; norm_num)
  have hR : ∀ i : Fin 2, 0 < witness2B_R i ∧ witness2B_R i ≤ 1 := by
    intro i; fin_cases i <;> simp [witness2B_R] <;> norm_num
  have hc : (∑ i : Fin 2, witness2B_d i * (witness2B_phi i) ^ 2) = 49 / 625 := by
    simp [witness2B_d, witness2B_phi, Fin.sum_univ_two]; norm_num
  have hthNext : ∀ Q : Fin 2 → ℝ,
      witness2B_thetaNext Q = 13 / 98 - (171 / 98) * max (Q 0) (Q 1) := by
    intro Q
    unfold witness2B_thetaNext witness2B_H
    rw [hc]
    simp [Fin.sum_univ_two, witness2B_d, witness2B_phi]
    ring
  have hf_eq : ∀ θ : ℝ, witness2B_f θ =
      13 / 98 - (171 / 98) * max (clip 10 θ) (clip 10 (-(1 / 5) * θ)) := by
    intro θ
    unfold witness2B_f
    rw [hthNext]
    simp [witness2B_phi]
  have hf_neg_hi : ∀ θ, θ ≤ -50 → witness2B_f θ = -(1697 / 98) := by
    intro θ hθ
    rw [hf_eq]
    have h0 : clip 10 θ = -10 := by
      unfold clip; rw [max_eq_right (by linarith), min_eq_left (by norm_num)]
    have h1 : clip 10 (-(1 / 5) * θ) = 10 := by
      unfold clip; rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    rw [h0, h1, max_eq_right (by norm_num)]; norm_num
  have hf_neg : ∀ θ, -50 ≤ θ → θ ≤ 0 → witness2B_f θ = 13 / 98 + (171 / 490) * θ := by
    intro θ hlo hhi
    rw [hf_eq]
    have h0 : clip 10 θ ≤ 0 := by
      unfold clip; exact le_trans (min_le_left _ _) (max_le hhi (by norm_num))
    have h1 : clip 10 (-(1 / 5) * θ) = -(1 / 5) * θ :=
      clip_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [h1, max_eq_right (by linarith : clip 10 θ ≤ -(1 / 5) * θ)]
    ring
  have hf_pos : ∀ θ, 0 ≤ θ → θ ≤ 10 → witness2B_f θ = 13 / 98 - (171 / 98) * θ := by
    intro θ hlo hhi
    rw [hf_eq]
    have h0 : clip 10 θ = θ := clip_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, hhi⟩)
    have h1 : clip 10 (-(1 / 5) * θ) = -(1 / 5) * θ :=
      clip_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [h0, h1, max_eq_left (by linarith : -(1 / 5) * θ ≤ θ)]
  have hf_pos_hi : ∀ θ, 10 ≤ θ → witness2B_f θ = -(1697 / 98) := by
    intro θ hθ
    rw [hf_eq]
    have h0 : clip 10 θ = 10 := by
      unfold clip; rw [max_eq_left (by linarith), min_eq_right hθ]
    have h1 : clip 10 (-(1 / 5) * θ) ≤ 10 := by unfold clip; exact min_le_right _ _
    rw [h0, max_eq_left h1]; norm_num
  have huniq_f : ∀ θ : ℝ, witness2B_f θ = θ ↔ θ = 13 / 269 := by
    intro θ
    constructor
    · intro hfp
      rcases le_or_gt θ (-50) with h1 | h1
      · rw [hf_neg_hi θ h1] at hfp; linarith
      · rcases le_or_gt θ 0 with h2 | h2
        · rw [hf_neg θ (le_of_lt h1) h2] at hfp; linarith
        · rcases le_or_gt θ 10 with h3 | h3
          · rw [hf_pos θ (le_of_lt h2) h3] at hfp; linarith
          · rw [hf_pos_hi θ (le_of_lt h3)] at hfp; linarith
    · rintro rfl
      rw [hf_pos _ (by norm_num) (by norm_num)]; norm_num
  have huniq_Tr : ∀ Q : Fin 2 → ℝ,
      witness2B_Tr Q = Q ↔ Q = fun i => clip 10 (witness2B_phi i * (13 / 269)) := by
    intro Q
    constructor
    · intro hQ
      let θ := witness2B_thetaNext Q
      have hQ_eq : Q = fun i => clip 10 (witness2B_phi i * θ) := hQ.symm
      have hfθ : witness2B_f θ = θ := by
        unfold witness2B_f
        rw [← hQ_eq]
      have hθ : θ = 13 / 269 := (huniq_f θ).mp hfθ
      rw [hQ_eq, hθ]
    · rintro rfl
      ext i
      unfold witness2B_Tr
      change clip 10 (witness2B_phi i * witness2B_f (13 / 269)) = _
      rw [(huniq_f (13 / 269)).mpr rfl]
  have hAB : witness2B_f (-(4745 / 77261)) = 8593 / 77261 := by
    rw [hf_neg _ (by norm_num) (by norm_num)]; norm_num
  have hBA : witness2B_f (8593 / 77261) = -(4745 / 77261) := by
    rw [hf_pos _ (by norm_num) (by norm_num)]; norm_num
  have hTrAB : witness2B_Tr (fun i => clip 10 (witness2B_phi i * -(4745 / 77261))) =
      fun i => clip 10 (witness2B_phi i * (8593 / 77261)) := by
    ext i; unfold witness2B_Tr
    change clip 10 (witness2B_phi i * witness2B_f (-(4745 / 77261))) = _
    rw [hAB]
  have hTrBA : witness2B_Tr (fun i => clip 10 (witness2B_phi i * (8593 / 77261))) =
      fun i => clip 10 (witness2B_phi i * -(4745 / 77261)) := by
    ext i; unfold witness2B_Tr
    change clip 10 (witness2B_phi i * witness2B_f (8593 / 77261)) = _
    rw [hBA]
  have hQA_val : ∀ i, clip 10 (witness2B_phi i * -(4745 / 77261)) =
      witness2B_phi i * -(4745 / 77261) := by
    intro i; fin_cases i <;> (simp [witness2B_phi]; exact clip_eq_self_of_abs_le (by norm_num))
  have hQB_val : ∀ i, clip 10 (witness2B_phi i * (8593 / 77261)) =
      witness2B_phi i * (8593 / 77261) := by
    intro i; fin_cases i <;> (simp [witness2B_phi]; exact clip_eq_self_of_abs_le (by norm_num))
  have hK : ∀ θ, 13 / 171 ≤ θ → θ ≤ 13 / 98 →
      -(949 / 9604) ≤ witness2B_f θ ∧ witness2B_f θ ≤ 0 ∧
      witness2B_f (witness2B_f θ) - 8593 / 77261 = -(29241 / 48020) * (θ - 8593 / 77261) := by
    intro θ hlo hhi
    have h1 : witness2B_f θ = 13 / 98 - (171 / 98) * θ := hf_pos θ (by linarith) (by linarith)
    have h1_lo : -(949 / 9604) ≤ witness2B_f θ := by rw [h1]; linarith
    have h1_hi : witness2B_f θ ≤ 0 := by rw [h1]; linarith
    have h2 : witness2B_f (witness2B_f θ) = 13 / 98 + (171 / 490) * witness2B_f θ :=
      hf_neg _ (by linarith) h1_hi
    refine ⟨h1_lo, h1_hi, ?_⟩
    rw [h2, h1]; ring
  have hJ : ∀ θ, -(949 / 9604) ≤ θ → θ ≤ 0 →
      13 / 171 ≤ witness2B_f θ ∧ witness2B_f θ ≤ 13 / 98 ∧
      witness2B_f (witness2B_f θ) - -(4745 / 77261) = -(29241 / 48020) * (θ - -(4745 / 77261)) := by
    intro θ hlo hhi
    have h1 : witness2B_f θ = 13 / 98 + (171 / 490) * θ := hf_neg θ (by linarith) hhi
    have h1_lo : 13 / 171 ≤ witness2B_f θ := by rw [h1]; linarith
    have h1_hi : witness2B_f θ ≤ 13 / 98 := by rw [h1]; linarith
    have h2 : witness2B_f (witness2B_f θ) = 13 / 98 - (171 / 98) * witness2B_f θ :=
      hf_pos _ (by linarith) (by linarith)
    refine ⟨h1_lo, h1_hi, ?_⟩
    rw [h2, h1]; ring
  have hIter_eq : ∀ t : ℕ, witness2B_Tr^[t] 0 =
      fun i => clip 10 (witness2B_phi i * (witness2B_f^[t] 0)) := by
    intro t
    induction t with
    | zero =>
      ext i; simp [clip]
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      ext i; rfl
  have hOrbit : ∀ k : ℕ,
      (13 / 171 ≤ witness2B_f^[2 * k + 1] 0 ∧ witness2B_f^[2 * k + 1] 0 ≤ 13 / 98 ∧
        |witness2B_f^[2 * k + 1] 0 - 8593 / 77261| =
          (29241 / 48020 : ℝ) ^ k * |13 / 98 - 8593 / 77261|) ∧
      (-(949 / 9604) ≤ witness2B_f^[2 * k + 2] 0 ∧ witness2B_f^[2 * k + 2] 0 ≤ 0 ∧
        |witness2B_f^[2 * k + 2] 0 - -(4745 / 77261)| =
          (29241 / 48020 : ℝ) ^ k * |-(949 / 9604) - -(4745 / 77261)|) := by
    intro k
    induction k with
    | zero =>
      have hf0 : witness2B_f 0 = 13 / 98 := by rw [hf_pos 0 (by norm_num) (by norm_num)]; norm_num
      have hf00 : witness2B_f (witness2B_f 0) = -(949 / 9604) := by
        rw [hf0, hf_pos _ (by norm_num) (by norm_num)]; norm_num
      have h1 : witness2B_f^[2 * 0 + 1] 0 = 13 / 98 := by simpa using hf0
      have h2 : witness2B_f^[2 * 0 + 2] 0 = -(949 / 9604) := by
        simpa [Function.iterate_succ_apply'] using hf00
      rw [h1, h2]
      refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩
    | succ k ih =>
      have hodd_step : witness2B_f^[2 * (k + 1) + 1] 0 =
          witness2B_f (witness2B_f (witness2B_f^[2 * k + 1] 0)) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
      have heven_step : witness2B_f^[2 * (k + 1) + 2] 0 =
          witness2B_f (witness2B_f (witness2B_f^[2 * k + 2] 0)) := by
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hk1 := hK (witness2B_f^[2 * k + 1] 0) ih.1.1 ih.1.2.1
      have hk1_J := hJ (witness2B_f (witness2B_f^[2 * k + 1] 0)) hk1.1 hk1.2.1
      have hk2 := hJ (witness2B_f^[2 * k + 2] 0) ih.2.1 ih.2.2.1
      have hk2_K := hK (witness2B_f (witness2B_f^[2 * k + 2] 0)) hk2.1 hk2.2.1
      constructor
      · rw [hodd_step]
        refine ⟨hk1_J.1, hk1_J.2.1, ?_⟩
        rw [hk1.2.2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 29241 / 48020),
          ih.1.2.2, pow_succ']
        ring
      · rw [heven_step]
        refine ⟨hk2_K.1, hk2_K.2.1, ?_⟩
        rw [hk2.2.2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 29241 / 48020),
          ih.2.2.2, pow_succ']
        ring
  have hDiff_le : ∀ θ1 θ2 : ℝ,
      infNorm (fun i => clip 10 (witness2B_phi i * θ1) - clip 10 (witness2B_phi i * θ2)) ≤
        |θ1 - θ2| := by
    intro θ1 θ2
    unfold infNorm
    apply Finset.sup'_le
    intro i _
    calc |clip 10 (witness2B_phi i * θ1) - clip 10 (witness2B_phi i * θ2)|
        ≤ |witness2B_phi i * θ1 - witness2B_phi i * θ2| := clip_lipschitz (by norm_num)
      _ = |witness2B_phi i| * |θ1 - θ2| := by rw [← mul_sub, abs_mul]
      _ ≤ 1 * |θ1 - θ2| := mul_le_mul_of_nonneg_right (hφle i) (abs_nonneg _)
      _ = |θ1 - θ2| := one_mul _
  refine ⟨⟨hdsum, hdpos, hφle, hR, hc⟩, huniq_f, huniq_Tr,
    ⟨hAB, hBA, hTrAB, hTrBA, ?_, ?_, ?_, ?_, ?_⟩, hK, hJ, ?_, ?_⟩
  · intro h; have h0 := congrFun h 0; rw [hQA_val 0, hQB_val 0] at h0
    simp [witness2B_phi] at h0; norm_num at h0
  · intro i; rw [hQA_val i]; fin_cases i <;> simp [witness2B_phi] <;> norm_num
  · intro i; rw [hQB_val i]; fin_cases i <;> simp [witness2B_phi] <;> norm_num
  · rw [hQA_val 0, hQA_val 1]; simp [witness2B_phi]; norm_num
  · rw [hQB_val 0, hQB_val 1]; simp [witness2B_phi]; norm_num
  · intro k
    constructor
    · rw [hIter_eq (2 * k + 1)]
      exact le_trans (hDiff_le _ _) (le_of_eq (hOrbit k).1.2.2)
    · rw [hIter_eq (2 * k + 2)]
      exact le_trans (hDiff_le _ _) (le_of_eq (hOrbit k).2.2.2)
  · intro t ht
    rw [hIter_eq t]
    have hcoord0 :
        |clip 10 (witness2B_phi 0 * (witness2B_f^[t] 0)) -
          clip 10 (witness2B_phi 0 * (13 / 269))| ≤
        infNorm (fun i => clip 10 (witness2B_phi i * (witness2B_f^[t] 0)) -
          clip 10 (witness2B_phi i * (13 / 269))) :=
      Finset.le_sup' (fun i : Fin 2 =>
        |clip 10 (witness2B_phi i * (witness2B_f^[t] 0)) -
          clip 10 (witness2B_phi i * (13 / 269))|) (Finset.mem_univ (0 : Fin 2))
    refine le_trans ?_ hcoord0
    have hbar0 : clip 10 (witness2B_phi 0 * (13 / 269)) = 13 / 269 := by
      simp [witness2B_phi, clip]; norm_num
    rw [hbar0]
    rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      have ht_eq : t = 2 * m + 2 := by omega
      rw [ht_eq]
      have hJ_mem := (hOrbit m).2
      have hc0 : clip 10 (witness2B_phi 0 * (witness2B_f^[2 * m + 2] 0)) =
          witness2B_f^[2 * m + 2] 0 := by
        simp only [witness2B_phi, Matrix.cons_val_zero, one_mul]
        exact clip_eq_self_of_abs_le (abs_le.mpr ⟨by linarith [hJ_mem.1], by linarith [hJ_mem.2.1]⟩)
      rw [hc0, abs_of_nonpos (by linarith [hJ_mem.2.1])]
      linarith [hJ_mem.2.1]
    · have ht_eq : t = 2 * k + 1 := by omega
      rw [ht_eq]
      have hK_mem := (hOrbit k).1
      have hc0 : clip 10 (witness2B_phi 0 * (witness2B_f^[2 * k + 1] 0)) =
          witness2B_f^[2 * k + 1] 0 := by
        simp only [witness2B_phi, Matrix.cons_val_zero, one_mul]
        exact clip_eq_self_of_abs_le (abs_le.mpr ⟨by linarith [hK_mem.1], by linarith [hK_mem.2.1]⟩)
      rw [hc0, abs_of_nonneg (by linarith [hK_mem.1])]
      linarith [hK_mem.1]

end PartIIWitnesses

/-! ## Section 4: Part II Positive Theory (`Theorem 3(a, b, c)` & `Witness 2C`) -/

section PartIIPositive

/-- Auxiliary: weighted `ℓ_∞` norm triangle inequality and scalar homogeneity. -/
private lemma weightedInfNorm_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (x : ι → ℝ) : 0 ≤ weightedInfNorm v x := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  exact le_trans (div_nonneg (abs_nonneg _) (le_of_lt (hv i0)))
    (Finset.le_sup' (fun i => |x i| / v i) (Finset.mem_univ i0))

private lemma weightedInfNorm_add_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (x y : ι → ℝ) :
    weightedInfNorm v (fun i => x i + y i) ≤ weightedInfNorm v x + weightedInfNorm v y := by
  unfold weightedInfNorm
  apply Finset.sup'_le
  intro i _
  have h1 := Finset.le_sup' (fun j => |x j| / v j) (Finset.mem_univ i)
  have h2 := Finset.le_sup' (fun j => |y j| / v j) (Finset.mem_univ i)
  calc |x i + y i| / v i ≤ (|x i| + |y i|) / v i :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (le_of_lt (hv i))
    _ = |x i| / v i + |y i| / v i := add_div _ _ _
    _ ≤ _ := add_le_add h1 h2

private lemma weightedInfNorm_sum_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (s : Finset κ) (f : κ → ι → ℝ) :
    weightedInfNorm v (fun i => ∑ j ∈ s, f j i) ≤ ∑ j ∈ s, weightedInfNorm v (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold weightedInfNorm
    apply Finset.sup'_le
    intro i _
    simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact le_trans (weightedInfNorm_add_le hv (f a) (fun i => ∑ j ∈ s, f j i))
      (add_le_add_left ih _)

private lemma weightedInfNorm_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {c : ℝ} (hc : 0 ≤ c) (x : ι → ℝ) :
    weightedInfNorm v (fun i => c * x i) = c * weightedInfNorm v x := by
  apply le_antisymm
  · unfold weightedInfNorm
    apply Finset.sup'_le
    intro i _
    rw [abs_mul, abs_of_nonneg hc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j => |x j| / v j) (Finset.mem_univ i)) hc
  · by_cases hc0 : c = 0
    · subst hc0; simp [weightedInfNorm_nonneg hv]
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [← le_div_iff₀' hcpos]
      unfold weightedInfNorm
      apply Finset.sup'_le
      intro i _
      rw [le_div_iff₀' hcpos]
      have hi := Finset.le_sup' (fun j => |c * x j| / v j) (Finset.mem_univ i)
      rw [abs_mul, abs_of_nonneg hc, mul_div_assoc] at hi
      exact hi

private lemma weightedInfNorm_clip_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {r : ℝ} (hr : 0 ≤ r) (x y : ι → ℝ) :
    weightedInfNorm v (fun i => vecClip r x i - vecClip r y i) ≤
      weightedInfNorm v (fun i => x i - y i) := by
  unfold weightedInfNorm vecClip
  apply Finset.sup'_le
  intro i _
  calc |clip r (x i) - clip r (y i)| / v i
      ≤ |x i - y i| / v i := div_le_div_of_nonneg_right (clip_lipschitz hr) (le_of_lt (hv i))
    _ ≤ _ := Finset.le_sup' (fun j => |x j - y j| / v j) (Finset.mem_univ i)

/-- Auxiliary: `D`-norm Cauchy–Schwarz triangle inequality, scalar homogeneity, and clip non-expansiveness. -/
private lemma dNorm_nonneg {ι : Type*} [Fintype ι] (d : ι → ℝ) (x : ι → ℝ) : 0 ≤ dNorm d x :=
  Real.sqrt_nonneg _

private lemma dNorm_add_le {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (x y : ι → ℝ) :
    dNorm d (fun i => x i + y i) ≤ dNorm d x + dNorm d y := by
  unfold dNorm
  have hcs : (∑ i : ι, d i * x i * y i) ^ 2 ≤
      (∑ i : ι, d i * (x i) ^ 2) * (∑ i : ι, d i * (y i) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : ι => Real.sqrt (d i) * x i) (fun i : ι => Real.sqrt (d i) * y i)
    have hL : ∑ i : ι, (Real.sqrt (d i) * x i) * (Real.sqrt (d i) * y i) =
        ∑ i : ι, d i * x i * y i := by
      congr 1; ext i
      have : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt (hd i)
      calc (Real.sqrt (d i) * x i) * (Real.sqrt (d i) * y i)
          = (Real.sqrt (d i) * Real.sqrt (d i)) * x i * y i := by ring
        _ = d i * x i * y i := by rw [this]
    have hR1 : ∑ i : ι, (Real.sqrt (d i) * x i) ^ 2 = ∑ i : ι, d i * (x i) ^ 2 := by
      congr 1; ext i; rw [mul_pow, Real.sq_sqrt (hd i)]
    have hR2 : ∑ i : ι, (Real.sqrt (d i) * y i) ^ 2 = ∑ i : ι, d i * (y i) ^ 2 := by
      congr 1; ext i; rw [mul_pow, Real.sq_sqrt (hd i)]
    rw [hL, hR1, hR2] at h
    exact h
  have hx_nn : 0 ≤ ∑ i : ι, d i * (x i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hd i) (sq_nonneg _))
  have hy_nn : 0 ≤ ∑ i : ι, d i * (y i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hd i) (sq_nonneg _))
  have hcross : ∑ i : ι, d i * x i * y i ≤
      Real.sqrt (∑ i : ι, d i * (x i) ^ 2) * Real.sqrt (∑ i : ι, d i * (y i) ^ 2) := by
    rw [← Real.sqrt_mul hx_nn]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq : ∑ i : ι, d i * (x i + y i) ^ 2 ≤
      (Real.sqrt (∑ i : ι, d i * (x i) ^ 2) + Real.sqrt (∑ i : ι, d i * (y i) ^ 2)) ^ 2 := by
    calc ∑ i : ι, d i * (x i + y i) ^ 2
        = (∑ i : ι, d i * (x i) ^ 2) + 2 * (∑ i : ι, d i * x i * y i) +
            (∑ i : ι, d i * (y i) ^ 2) := by
          simp_rw [add_sq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; congr 1; congr 1; ext i; ring
      _ ≤ (∑ i : ι, d i * (x i) ^ 2) +
            2 * (Real.sqrt (∑ i : ι, d i * (x i) ^ 2) * Real.sqrt (∑ i : ι, d i * (y i) ^ 2)) +
            (∑ i : ι, d i * (y i) ^ 2) := by linarith
      _ = (Real.sqrt (∑ i : ι, d i * (x i) ^ 2) + Real.sqrt (∑ i : ι, d i * (y i) ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hx_nn, Real.sq_sqrt hy_nn]; ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma dNorm_sum_le {ι κ : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (s : Finset κ) (f : κ → ι → ℝ) :
    dNorm d (fun i => ∑ j ∈ s, f j i) ≤ ∑ j ∈ s, dNorm d (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dNorm]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact le_trans (dNorm_add_le hd (f a) (fun i => ∑ j ∈ s, f j i)) (add_le_add_left ih _)

private lemma dNorm_smul {ι : Type*} [Fintype ι] {d : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (x : ι → ℝ) :
    dNorm d (fun i => c * x i) = c * dNorm d x := by
  unfold dNorm
  have h1 : ∑ i : ι, d i * (c * x i) ^ 2 = c ^ 2 * ∑ i : ι, d i * (x i) ^ 2 := by
    rw [Finset.mul_sum]; congr 1; ext i; ring
  rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma dNorm_clip_le {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    {r : ℝ} (hr : 0 ≤ r) (x y : ι → ℝ) :
    dNorm d (fun i => vecClip r x i - vecClip r y i) ≤ dNorm d (fun i => x i - y i) := by
  unfold dNorm vecClip
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have hlip := clip_lipschitz (r := r) (x := x i) (y := y i) hr
  have hsq : (clip r (x i) - clip r (y i)) ^ 2 ≤ (x i - y i) ^ 2 := by
    rw [← sq_abs (clip r (x i) - clip r (y i)), ← sq_abs (x i - y i)]
    exact sq_le_sq' (by linarith [abs_nonneg (x i - y i), abs_nonneg (clip r (x i) - clip r (y i))]) hlip
  exact mul_le_mul_of_nonneg_left hsq (hd i)

/-- Theorem 3(a) & 3(c): weighted-`ℓ_∞` & `D`-norm contraction, bound (2.5), and universal bound (2.7). -/
def theorem3a_c_contraction_and_error_bounds_stmt : Prop :=
  (∀ {S A : ℕ} [NeZero S] [NeZero A]
      (P : (Fin S × Fin A) → Fin S → ℝ) (R : (Fin S × Fin A) → ℝ)
      (Proj : Matrix (Fin S × Fin A) (Fin S × Fin A) ℝ)
      (v : (Fin S × Fin A) → ℝ) (γ r κ : ℝ),
      let Tr : ((Fin S × Fin A) → ℝ) → ((Fin S × Fin A) → ℝ) :=
        fun Q => vecClip r (Proj *ᵥ bellmanH P R γ Q)
      (∀ i, 0 < v i) → 0 ≤ r → 0 ≤ κ → κ < 1 →
      (∀ (π : Fin S → Fin A) (x : (Fin S × Fin A) → ℝ),
        weightedInfNorm v (fun i => γ * (Proj *ᵥ policyP P π x) i) ≤ κ * weightedInfNorm v x) →
      (∀ Q₁ Q₂, weightedInfNorm v (fun i => Tr Q₁ i - Tr Q₂ i) ≤
        κ * weightedInfNorm v (fun i => Q₁ i - Q₂ i)) ∧
      (∃! Q_bar : (Fin S × Fin A) → ℝ, Tr Q_bar = Q_bar) ∧
      (∀ Q_bar Q₀, Tr Q_bar = Q_bar → ∀ t : ℕ,
        weightedInfNorm v (fun i => (Tr^[t] Q₀) i - Q_bar i) ≤
          κ ^ t * weightedInfNorm v (fun i => Q₀ i - Q_bar i)) ∧
      (∀ Q_bar Q_star, Tr Q_bar = Q_bar → bellmanH P R γ Q_star = Q_star →
        (∀ i, |Q_star i| ≤ r) →
        weightedInfNorm v (fun i => Q_bar i - Q_star i) ≤
          weightedInfNorm v (fun i => vecClip r (Proj *ᵥ Q_star) i - Q_star i) / (1 - κ) ∧
        weightedInfNorm v (fun i => vecClip r (Proj *ᵥ Q_star) i - Q_star i) / (1 - κ) ≤
          weightedInfNorm v (fun i => (Proj *ᵥ Q_star) i - Q_star i) / (1 - κ))) ∧
  (∀ {S A : ℕ} [NeZero A]
      (P : (Fin S × Fin A) → Fin S → ℝ) (R : (Fin S × Fin A) → ℝ)
      (Proj : Matrix (Fin S × Fin A) (Fin S × Fin A) ℝ)
      (d : (Fin S × Fin A) → ℝ) (γ r κ : ℝ),
      let Tr : ((Fin S × Fin A) → ℝ) → ((Fin S × Fin A) → ℝ) :=
        fun Q => vecClip r (Proj *ᵥ bellmanH P R γ Q)
      (∀ i, 0 < d i) → 0 ≤ r → 0 ≤ κ → κ < 1 →
      (∀ (π : Fin S → Fin A) (x : (Fin S × Fin A) → ℝ),
        dNorm d (fun i => γ * (Proj *ᵥ policyP P π x) i) ≤ κ * dNorm d x) →
      (∀ Q₁ Q₂, dNorm d (fun i => Tr Q₁ i - Tr Q₂ i) ≤
        κ * dNorm d (fun i => Q₁ i - Q₂ i)) ∧
      (∀ Q₁ Q₂, Tr Q₁ = Q₁ → Tr Q₂ = Q₂ → Q₁ = Q₂) ∧
      (∀ Q_bar Q₀, Tr Q_bar = Q_bar → ∀ t : ℕ,
        dNorm d (fun i => (Tr^[t] Q₀) i - Q_bar i) ≤
          κ ^ t * dNorm d (fun i => Q₀ i - Q_bar i)) ∧
      (∀ Q_bar Q_star, Tr Q_bar = Q_bar → bellmanH P R γ Q_star = Q_star →
        (∀ i, |Q_star i| ≤ r) →
        dNorm d (fun i => Q_bar i - Q_star i) ≤
          dNorm d (fun i => vecClip r (Proj *ᵥ Q_star) i - Q_star i) / (1 - κ) ∧
        dNorm d (fun i => vecClip r (Proj *ᵥ Q_star) i - Q_star i) / (1 - κ) ≤
          dNorm d (fun i => (Proj *ᵥ Q_star) i - Q_star i) / (1 - κ))) ∧
  (∀ {S A : ℕ} [NeZero S] [NeZero A]
      (P : (Fin S × Fin A) → Fin S → ℝ) (R : (Fin S × Fin A) → ℝ)
      (Proj : Matrix (Fin S × Fin A) (Fin S × Fin A) ℝ)
      (γ r : ℝ) (Q_bar Q_star : (Fin S × Fin A) → ℝ),
      0 ≤ γ → γ < 1 → 0 ≤ r →
      (∀ sa s', 0 ≤ P sa s') → (∀ sa, ∑ s' : Fin S, P sa s' = 1) →
      bellmanH P R γ Q_star = Q_star →
      vecClip r (Proj *ᵥ bellmanH P R γ Q_bar) = Q_bar →
      (∀ sa, |bellmanH P R γ Q_bar sa| ≤ r) →
      infNorm (fun i => Q_bar i - Q_star i) ≤
        infNorm (fun i => vecClip r (Proj *ᵥ bellmanH P R γ Q_bar) i - bellmanH P R γ Q_bar i) /
          (1 - γ) ∧
      infNorm (fun i => vecClip r (Proj *ᵥ bellmanH P R γ Q_bar) i - bellmanH P R γ Q_bar i) /
          (1 - γ) ≤
        infNorm (fun i => (Proj *ᵥ bellmanH P R γ Q_bar) i - bellmanH P R γ Q_bar i) / (1 - γ))

private lemma proj_bellman_diff {S A m : ℕ} [NeZero A]
    (P : (Fin S × Fin A) → Fin S → ℝ) (R : (Fin S × Fin A) → ℝ)
    (Proj : Matrix (Fin S × Fin A) (Fin S × Fin A) ℝ) (γ : ℝ)
    (Q₁ Q₂ : (Fin S × Fin A) → ℝ) (π : Fin m → Fin S → Fin A) (w : Fin m → ℝ)
    (hHdiff : ∀ sa, bellmanH P R γ Q₁ sa - bellmanH P R γ Q₂ sa =
      ∑ j : Fin m, w j * (γ * policyP P (π j) (fun x => Q₁ x - Q₂ x) sa)) :
    ∀ i, (Proj *ᵥ bellmanH P R γ Q₁) i - (Proj *ᵥ bellmanH P R γ Q₂) i =
      ∑ j : Fin m, w j * (γ * (Proj *ᵥ policyP P (π j) (fun x => Q₁ x - Q₂ x)) i) := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  calc (∑ x, Proj i x * bellmanH P R γ Q₁ x) - (∑ x, Proj i x * bellmanH P R γ Q₂ x)
      = ∑ x, Proj i x * (bellmanH P R γ Q₁ x - bellmanH P R γ Q₂ x) := by
        rw [← Finset.sum_sub_distrib]; congr 1; ext x; ring
    _ = ∑ x, ∑ j : Fin m,
          Proj i x * (w j * (γ * policyP P (π j) (fun y => Q₁ y - Q₂ y) x)) := by
        congr 1; ext x; rw [hHdiff x, Finset.mul_sum]
    _ = ∑ j : Fin m, ∑ x,
          Proj i x * (w j * (γ * policyP P (π j) (fun y => Q₁ y - Q₂ y) x)) := Finset.sum_comm
    _ = ∑ j : Fin m, w j * (γ * ∑ x, Proj i x * policyP P (π j) (fun y => Q₁ y - Q₂ y) x) := by
        congr 1; ext j; rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext x; ring

private lemma contraction_geom {α : Type*} (N : (α → ℝ) → ℝ) (Tr : (α → ℝ) → (α → ℝ))
    {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hContr : ∀ Q₁ Q₂, N (fun i => Tr Q₁ i - Tr Q₂ i) ≤ κ * N (fun i => Q₁ i - Q₂ i))
    (Q_bar Q₀ : α → ℝ) (hfp : Tr Q_bar = Q_bar) (t : ℕ) :
    N (fun i => (Tr^[t] Q₀) i - Q_bar i) ≤ κ ^ t * N (fun i => Q₀ i - Q_bar i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc N (fun i => Tr (Tr^[t] Q₀) i - Q_bar i)
        = N (fun i => Tr (Tr^[t] Q₀) i - Tr Q_bar i) := by rw [hfp]
      _ ≤ κ * N (fun i => (Tr^[t] Q₀) i - Q_bar i) := hContr _ _
      _ ≤ κ * (κ ^ t * N (fun i => Q₀ i - Q_bar i)) := mul_le_mul_of_nonneg_left ih hκ0
      _ = κ * κ ^ t * N (fun i => Q₀ i - Q_bar i) := by ring

private lemma contraction_err {S A : ℕ} [NeZero A]
    (N : ((Fin S × Fin A) → ℝ) → ℝ)
    (hAdd : ∀ x y, N (fun i => x i + y i) ≤ N x + N y)
    (hClip : ∀ r, 0 ≤ r → ∀ x y, N (fun i => vecClip r x i - vecClip r y i) ≤ N (fun i => x i - y i))
    (P : (Fin S × Fin A) → Fin S → ℝ) (R : (Fin S × Fin A) → ℝ)
    (Proj : Matrix (Fin S × Fin A) (Fin S × Fin A) ℝ) (γ r κ : ℝ)
    (hr : 0 ≤ r) (hκ1 : κ < 1)
    (hContr : ∀ Q₁ Q₂,
      N (fun i => vecClip r (Proj *ᵥ bellmanH P R γ Q₁) i -
        vecClip r (Proj *ᵥ bellmanH P R γ Q₂) i) ≤ κ * N (fun i => Q₁ i - Q₂ i))
    (Q_bar Q_star : (Fin S × Fin A) → ℝ)
    (hbar : vecClip r (Proj *ᵥ bellmanH P R γ Q_bar) = Q_bar)
    (hstar : bellmanH P R γ Q_star = Q_star)
    (hB : ∀ i, |Q_star i| ≤ r) :
    N (fun i => Q_bar i - Q_star i) ≤
      N (fun i => vecClip r (Proj *ᵥ Q_star) i - Q_star i) / (1 - κ) ∧
    N (fun i => vecClip r (Proj *ᵥ Q_star) i - Q_star i) / (1 - κ) ≤
      N (fun i => (Proj *ᵥ Q_star) i - Q_star i) / (1 - κ) := by
  let Tr := fun Q => vecClip r (Proj *ᵥ bellmanH P R γ Q)
  have h1k : 0 < 1 - κ := by linarith
  have htri : N (fun i => Q_bar i - Q_star i) ≤
      κ * N (fun i => Q_bar i - Q_star i) + N (fun i => vecClip r (Proj *ᵥ Q_star) i - Q_star i) := by
    calc N (fun i => Q_bar i - Q_star i)
        = N (fun i => (Tr Q_bar i - Tr Q_star i) + (Tr Q_star i - Q_star i)) := by
          congr 1; ext i; dsimp [Tr]; rw [hbar]; ring
      _ ≤ N (fun i => Tr Q_bar i - Tr Q_star i) + N (fun i => Tr Q_star i - Q_star i) := hAdd _ _
      _ ≤ κ * N (fun i => Q_bar i - Q_star i) +
            N (fun i => vecClip r (Proj *ᵥ Q_star) i - Q_star i) := by
          have hstep := add_le_add_right (hContr Q_bar Q_star) (N (fun i => Tr Q_star i - Q_star i))
          simpa only [Tr, hstar] using hstep
  constructor
  · rw [le_div_iff₀ h1k]; linarith
  · apply div_le_div_of_nonneg_right _ (le_of_lt h1k)
    have hclip_star : vecClip r Q_star = Q_star := by ext i; exact clip_eq_self_of_abs_le (hB i)
    calc N (fun i => vecClip r (Proj *ᵥ Q_star) i - Q_star i)
        = N (fun i => vecClip r (Proj *ᵥ Q_star) i - vecClip r Q_star i) := by rw [hclip_star]
      _ ≤ N (fun i => (Proj *ᵥ Q_star) i - Q_star i) := hClip r hr _ _

theorem theorem3a_c_contraction_and_error_bounds :
    theorem3a_c_contraction_and_error_bounds_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro S A _ _ P R Proj v γ r κ Tr hv hr hκ0 hκ1 hOp
    have hContr : ∀ Q₁ Q₂,
        weightedInfNorm v (fun i => Tr Q₁ i - Tr Q₂ i) ≤
          κ * weightedInfNorm v (fun i => Q₁ i - Q₂ i) := by
      intro Q₁ Q₂
      obtain ⟨m, _hm, π, w, hw_pos, hw_sum, hHdiff⟩ :=
        lemma2_1_segment_convex_combination.1 P R γ Q₁ Q₂
      have hProjDiff := proj_bellman_diff P R Proj γ Q₁ Q₂ π w hHdiff
      calc weightedInfNorm v (fun i => Tr Q₁ i - Tr Q₂ i)
          ≤ weightedInfNorm v (fun i => (Proj *ᵥ bellmanH P R γ Q₁) i -
              (Proj *ᵥ bellmanH P R γ Q₂) i) := weightedInfNorm_clip_le hv hr _ _
        _ = weightedInfNorm v (fun i => ∑ j : Fin m,
              w j * (γ * (Proj *ᵥ policyP P (π j) (fun x => Q₁ x - Q₂ x)) i)) := by
            congr 1; ext i; exact hProjDiff i
        _ ≤ ∑ j : Fin m, weightedInfNorm v (fun i =>
              w j * (γ * (Proj *ᵥ policyP P (π j) (fun x => Q₁ x - Q₂ x)) i)) :=
            weightedInfNorm_sum_le hv Finset.univ _
        _ = ∑ j : Fin m, w j * weightedInfNorm v (fun i =>
              γ * (Proj *ᵥ policyP P (π j) (fun x => Q₁ x - Q₂ x)) i) := by
            congr 1; ext j; exact weightedInfNorm_smul hv (le_of_lt (hw_pos j)) _
        _ ≤ ∑ j : Fin m, w j * (κ * weightedInfNorm v (fun x => Q₁ x - Q₂ x)) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hOp (π j) _) (le_of_lt (hw_pos j)))
        _ = (∑ j : Fin m, w j) * (κ * weightedInfNorm v (fun x => Q₁ x - Q₂ x)) := (Finset.sum_mul _ _ _).symm
        _ = κ * weightedInfNorm v (fun x => Q₁ x - Q₂ x) := by rw [hw_sum, one_mul]
    have hExUniq : ∃! Q_bar : (Fin S × Fin A) → ℝ, Tr Q_bar = Q_bar := by
      let toScaled : ((Fin S × Fin A) → ℝ) → ((Fin S × Fin A) → ℝ) := fun Q i => Q i / v i
      let ofScaled : ((Fin S × Fin A) → ℝ) → ((Fin S × Fin A) → ℝ) := fun y i => v i * y i
      let G : ((Fin S × Fin A) → ℝ) → ((Fin S × Fin A) → ℝ) := fun y => toScaled (Tr (ofScaled y))
      have hdist_eq : ∀ y₁ y₂ : (Fin S × Fin A) → ℝ,
          dist y₁ y₂ = weightedInfNorm v (fun i => ofScaled y₁ i - ofScaled y₂ i) := by
        intro y₁ y₂
        apply le_antisymm
        · rw [dist_pi_le_iff (weightedInfNorm_nonneg hv _)]
          intro i
          have h := Finset.le_sup' (fun j => |ofScaled y₁ j - ofScaled y₂ j| / v j) (Finset.mem_univ i)
          dsimp [ofScaled] at h
          rw [← mul_sub, abs_mul, abs_of_pos (hv i), mul_div_cancel_left₀ _ (ne_of_gt (hv i))] at h
          simpa [Real.dist_eq, weightedInfNorm] using h
        · unfold weightedInfNorm ofScaled
          apply Finset.sup'_le; intro i _
          dsimp only
          rw [← mul_sub, abs_mul, abs_of_pos (hv i), mul_div_cancel_left₀ _ (ne_of_gt (hv i)),
            ← Real.dist_eq]
          exact dist_le_pi_dist y₁ y₂ i
      have hG_contr : ContractingWith ⟨κ, hκ0⟩ G := by
        refine ⟨hκ1, lipschitzWith_iff_dist_le_mul.mpr (fun y₁ y₂ => ?_)⟩
        change dist (toScaled (Tr (ofScaled y₁))) (toScaled (Tr (ofScaled y₂))) ≤ κ * dist y₁ y₂
        have hLHS : dist (toScaled (Tr (ofScaled y₁))) (toScaled (Tr (ofScaled y₂))) =
            weightedInfNorm v (fun i => Tr (ofScaled y₁) i - Tr (ofScaled y₂) i) := by
          apply le_antisymm
          · rw [dist_pi_le_iff (weightedInfNorm_nonneg hv _)]
            intro i
            have h := Finset.le_sup'
              (fun j => |Tr (ofScaled y₁) j - Tr (ofScaled y₂) j| / v j) (Finset.mem_univ i)
            dsimp [toScaled]; rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hv i)]; exact h
          · unfold weightedInfNorm
            apply Finset.sup'_le; intro i _
            have h := dist_le_pi_dist (toScaled (Tr (ofScaled y₁))) (toScaled (Tr (ofScaled y₂))) i
            dsimp [toScaled] at h; rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hv i)] at h; exact h
        rw [hLHS, hdist_eq]; exact hContr (ofScaled y₁) (ofScaled y₂)
      let y_bar := hG_contr.fixedPoint G
      refine ⟨ofScaled y_bar, ?_, ?_⟩
      · ext i
        have hi := congrFun hG_contr.fixedPoint_isFixedPt i
        dsimp [G, toScaled, ofScaled, y_bar] at hi ⊢
        calc Tr (ofScaled (hG_contr.fixedPoint G)) i
            = v i * (Tr (ofScaled (hG_contr.fixedPoint G)) i / v i) := by field_simp [ne_of_gt (hv i)]
          _ = v i * hG_contr.fixedPoint G i := by rw [hi]
      · intro Q hQ
        have hQ_y : G (toScaled Q) = toScaled Q := by
          ext i
          have hof : ofScaled (toScaled Q) = Q := by
            ext j; dsimp [ofScaled, toScaled]; field_simp [ne_of_gt (hv j)]
          dsimp [G]; rw [hof, hQ]
        have hyeq := hG_contr.fixedPoint_unique hQ_y
        ext i; have hi := congrFun hyeq i; dsimp [toScaled, ofScaled, y_bar] at hi ⊢
        rw [← hi]; field_simp [ne_of_gt (hv i)]
    exact ⟨hContr, hExUniq,
      fun Q_bar Q₀ hfp t => contraction_geom (weightedInfNorm v) Tr hκ0 hContr Q_bar Q₀ hfp t,
      fun Q_bar Q_star hbar hstar hB =>
        contraction_err (weightedInfNorm v) (weightedInfNorm_add_le hv)
          (fun r hr => weightedInfNorm_clip_le hv hr) P R Proj γ r κ hr hκ1 hContr Q_bar Q_star hbar hstar hB⟩
  · intro S A _ P R Proj d γ r κ Tr hd hr hκ0 hκ1 hOp
    have hd_nn : ∀ i, 0 ≤ d i := fun i => le_of_lt (hd i)
    have hContr : ∀ Q₁ Q₂,
        dNorm d (fun i => Tr Q₁ i - Tr Q₂ i) ≤ κ * dNorm d (fun i => Q₁ i - Q₂ i) := by
      intro Q₁ Q₂
      obtain ⟨m, _hm, π, w, hw_pos, hw_sum, hHdiff⟩ :=
        lemma2_1_segment_convex_combination.1 P R γ Q₁ Q₂
      have hProjDiff := proj_bellman_diff P R Proj γ Q₁ Q₂ π w hHdiff
      calc dNorm d (fun i => Tr Q₁ i - Tr Q₂ i)
          ≤ dNorm d (fun i => (Proj *ᵥ bellmanH P R γ Q₁) i - (Proj *ᵥ bellmanH P R γ Q₂) i) :=
            dNorm_clip_le hd_nn hr _ _
        _ = dNorm d (fun i => ∑ j : Fin m,
              w j * (γ * (Proj *ᵥ policyP P (π j) (fun x => Q₁ x - Q₂ x)) i)) := by
            congr 1; ext i; exact hProjDiff i
        _ ≤ ∑ j : Fin m, dNorm d (fun i =>
              w j * (γ * (Proj *ᵥ policyP P (π j) (fun x => Q₁ x - Q₂ x)) i)) :=
            dNorm_sum_le hd_nn Finset.univ _
        _ = ∑ j : Fin m, w j * dNorm d (fun i =>
              γ * (Proj *ᵥ policyP P (π j) (fun x => Q₁ x - Q₂ x)) i) := by
            congr 1; ext j; exact dNorm_smul (le_of_lt (hw_pos j)) _
        _ ≤ ∑ j : Fin m, w j * (κ * dNorm d (fun x => Q₁ x - Q₂ x)) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hOp (π j) _) (le_of_lt (hw_pos j)))
        _ = (∑ j : Fin m, w j) * (κ * dNorm d (fun x => Q₁ x - Q₂ x)) := (Finset.sum_mul _ _ _).symm
        _ = κ * dNorm d (fun x => Q₁ x - Q₂ x) := by rw [hw_sum, one_mul]
    have hUniq : ∀ Q₁ Q₂, Tr Q₁ = Q₁ → Tr Q₂ = Q₂ → Q₁ = Q₂ := by
      intro Q₁ Q₂ h1 h2
      have hle := hContr Q₁ Q₂; rw [h1, h2] at hle
      have hzero : dNorm d (fun i => Q₁ i - Q₂ i) = 0 := by
        have := dNorm_nonneg d (fun i => Q₁ i - Q₂ i); nlinarith
      unfold dNorm at hzero
      have hsum_nn : 0 ≤ ∑ i, d i * (Q₁ i - Q₂ i) ^ 2 :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hd_nn i) (sq_nonneg _))
      have hsum0 : ∑ i, d i * (Q₁ i - Q₂ i) ^ 2 = 0 := (Real.sqrt_eq_zero hsum_nn).mp hzero
      ext i
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hd_nn j) (sq_nonneg _))).mp hsum0 i (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hi0).resolve_left (ne_of_gt (hd i)))]
    exact ⟨hContr, hUniq,
      fun Q_bar Q₀ hfp t => contraction_geom (dNorm d) Tr hκ0 hContr Q_bar Q₀ hfp t,
      fun Q_bar Q_star hbar hstar hB =>
        contraction_err (dNorm d) (dNorm_add_le hd_nn)
          (fun r hr => dNorm_clip_le hd_nn hr) P R Proj γ r κ hr hκ1 hContr Q_bar Q_star hbar hstar hB⟩
  · -- (3) Theorem 3(c): Universal Pointwise Error Bound (2.7)
    intro S A _ _ P R Proj γ r Q_bar Q_star hγ0 hγ1 hr hP_nn hP_row hstar hbar hHbar_B
    have h1g : 0 < 1 - γ := by linarith
    have hH_lip : infNorm (fun i => bellmanH P R γ Q_bar i - bellmanH P R γ Q_star i) ≤
        γ * infNorm (fun i => Q_bar i - Q_star i) := by
      unfold infNorm
      apply Finset.sup'_le
      intro sa _
      have hmax_lip : ∀ s' : Fin S,
          |uSup (fun a' : Fin A => Q_bar (s', a')) - uSup (fun a' : Fin A => Q_star (s', a'))| ≤
          uSup (fun i : Fin S × Fin A => |Q_bar i - Q_star i|) := by
        have h1way : ∀ (F G : Fin S × Fin A → ℝ) (s' : Fin S),
            uSup (fun a' : Fin A => F (s', a')) ≤
            uSup (fun a' : Fin A => G (s', a')) + uSup (fun i => |F i - G i|) := by
          intro F G s'
          apply Finset.sup'_le; intro a' _
          have h1 := Finset.le_sup' (fun a : Fin A => G (s', a)) (Finset.mem_univ a')
          have h2 := Finset.le_sup' (fun i : Fin S × Fin A => |F i - G i|) (Finset.mem_univ (s', a'))
          linarith [le_abs_self (F (s', a') - G (s', a'))]
        intro s'
        have hsym : uSup (fun i => |Q_star i - Q_bar i|) = uSup (fun i => |Q_bar i - Q_star i|) := by
          congr 1; ext i; exact abs_sub_comm _ _
        rw [abs_le]
        constructor
        · have := h1way Q_star Q_bar s'; rw [hsym] at this; linarith
        · linarith [h1way Q_bar Q_star s']
      unfold bellmanH; dsimp only
      let mB := fun s' : Fin S => uSup (fun a' : Fin A => Q_bar (s', a'))
      let mS := fun s' : Fin S => uSup (fun a' : Fin A => Q_star (s', a'))
      have hdiff :
          (R sa + γ * ∑ s' : Fin S, P sa s' * mB s') - (R sa + γ * ∑ s' : Fin S, P sa s' * mS s') =
          γ * ∑ s' : Fin S, P sa s' * (mB s' - mS s') := by
        rw [show (R sa + γ * ∑ s', P sa s' * mB s') - (R sa + γ * ∑ s', P sa s' * mS s') =
            γ * ((∑ s', P sa s' * mB s') - (∑ s', P sa s' * mS s')) by ring,
          ← Finset.sum_sub_distrib]
        congr 1; congr 1; ext s'; ring
      change |(R sa + γ * ∑ s' : Fin S, P sa s' * mB s') - (R sa + γ * ∑ s' : Fin S, P sa s' * mS s')| ≤ _
      rw [hdiff, abs_mul, abs_of_nonneg hγ0]
      apply mul_le_mul_of_nonneg_left _ hγ0
      calc |∑ s' : Fin S, P sa s' * (mB s' - mS s')|
          ≤ ∑ s' : Fin S, |P sa s' * (mB s' - mS s')| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s' : Fin S, P sa s' * |mB s' - mS s'| := by
            congr 1; ext s'; rw [abs_mul, abs_of_nonneg (hP_nn sa s')]
        _ ≤ ∑ s' : Fin S, P sa s' * uSup (fun i : Fin S × Fin A => |Q_bar i - Q_star i|) :=
            Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (hmax_lip s') (hP_nn sa s'))
        _ = (∑ s' : Fin S, P sa s') * uSup (fun i : Fin S × Fin A => |Q_bar i - Q_star i|) := by
            rw [← Finset.sum_mul]
        _ = uSup (fun i : Fin S × Fin A => |Q_bar i - Q_star i|) := by rw [hP_row sa, one_mul]
    have htri : infNorm (fun i => Q_bar i - Q_star i) ≤
        infNorm (fun i => vecClip r (Proj *ᵥ bellmanH P R γ Q_bar) i - bellmanH P R γ Q_bar i) +
        γ * infNorm (fun i => Q_bar i - Q_star i) := by
      have hadd : infNorm (fun i => Q_bar i - Q_star i) ≤
          infNorm (fun i => vecClip r (Proj *ᵥ bellmanH P R γ Q_bar) i - bellmanH P R γ Q_bar i) +
          infNorm (fun i => bellmanH P R γ Q_bar i - bellmanH P R γ Q_star i) := by
        unfold infNorm
        apply Finset.sup'_le
        intro i _
        have heq : Q_bar i - Q_star i =
            (vecClip r (Proj *ᵥ bellmanH P R γ Q_bar) i - bellmanH P R γ Q_bar i) +
            (bellmanH P R γ Q_bar i - bellmanH P R γ Q_star i) := by
          rw [hbar, hstar]; ring
        dsimp only
        rw [heq]
        exact le_trans (abs_add_le _ _)
          (add_le_add
            (Finset.le_sup' (fun j => |vecClip r (Proj *ᵥ bellmanH P R γ Q_bar) j -
              bellmanH P R γ Q_bar j|) (Finset.mem_univ i))
            (Finset.le_sup' (fun j => |bellmanH P R γ Q_bar j -
              bellmanH P R γ Q_star j|) (Finset.mem_univ i)))
      linarith
    constructor
    · rw [le_div_iff₀ h1g]; linarith
    · apply div_le_div_of_nonneg_right _ (le_of_lt h1g)
      unfold infNorm vecClip
      apply Finset.sup'_le
      intro i _
      have hclip : clip r (bellmanH P R γ Q_bar i) = bellmanH P R γ Q_bar i :=
        clip_eq_self_of_abs_le (hHbar_B i)
      calc |clip r ((Proj *ᵥ bellmanH P R γ Q_bar) i) - bellmanH P R γ Q_bar i|
          = |clip r ((Proj *ᵥ bellmanH P R γ Q_bar) i) - clip r (bellmanH P R γ Q_bar i)| := by
            rw [hclip]
        _ ≤ |(Proj *ᵥ bellmanH P R γ Q_bar) i - bellmanH P R γ Q_bar i| := clip_lipschitz hr
        _ ≤ _ := Finset.le_sup' (fun j => |(Proj *ᵥ bellmanH P R γ Q_bar) j -
            bellmanH P R γ Q_bar j|) (Finset.mem_univ i)

/-- Concavity of a real function `f` on `[0, ∞)`. -/
def ConcaveOnIci0 (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    a * f x + b * f y ≤ f (a * x + b * y)

/-- Theorem 3(b): 1D Krasnoselskii uniqueness under weak concavity + correction of `2203.02628` p. 19's `3/4` typo to `(3/5)γ`. -/
def theorem3b_krasnoselskii_1d_and_ex41_typo_stmt : Prop :=
  (∀ (f : ℝ → ℝ), ConcaveOnIci0 f → 0 < f 0 →
    (∀ θ₁ θ₂ : ℝ, 0 < θ₁ → θ₁ < θ₂ → f θ₂ / θ₂ < f θ₁ / θ₁) ∧
    (∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → f θ₁ = θ₁ → f θ₂ = θ₂ → θ₁ = θ₂) ∧
    (∀ M : ℝ, ContinuousOn f (Set.Ici 0) → (∀ θ, 0 ≤ θ → f θ ≤ M) →
      ∃! θ : ℝ, 0 ≤ θ ∧ f θ = θ) ∧
    (∀ M s_neg : ℝ, ContinuousOn f (Set.Ici 0) → (∀ θ, 0 ≤ θ → f θ ≤ M) →
      s_neg < 1 → (∀ θ, θ ≤ 0 → f 0 + s_neg * θ ≤ f θ) →
      ∃! θ : ℝ, f θ = θ)) ∧
  (∀ {S A : ℕ} [NeZero A]
      (P : (Fin S × Fin A) → Fin S → ℝ) (R d φ : (Fin S × Fin A) → ℝ) (γ r c : ℝ),
      (∀ sa s', 0 ≤ P sa s') → (∀ sa, 0 ≤ d sa) → (∀ sa, 0 ≤ φ sa) →
      0 ≤ γ → 0 ≤ r → 0 < c →
      ConcaveOnIci0 (fun θ =>
        (∑ sa : Fin S × Fin A, d sa * φ sa *
          bellmanH P R γ (fun x => clip r (φ x * θ)) sa) / c)) ∧
  (∀ γ : ℝ,
    let Φ_q : Matrix (Fin 4) (Fin 1) ℝ := ![![1/4], ![1/2], ![1/2], ![1]]
    let d_q : Fin 4 → ℝ := ![1/4, 1/4, 1/4, 1/4]
    let P_q_neg : Matrix (Fin 4) (Fin 4) ℝ :=
      ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]]
    let C_q : ℝ := (Φ_qᵀ * Matrix.diagonal d_q * Φ_q) 0 0
    let B_q_neg : ℝ := (γ • (Φ_qᵀ * Matrix.diagonal d_q * P_q_neg * Φ_q)) 0 0
    B_q_neg / C_q = (3 / 5) * γ ∧
    (0 < γ → γ < 1 → B_q_neg / C_q < 1 ∧ B_q_neg / C_q ≠ (3 / 4) * γ))

theorem theorem3b_krasnoselskii_1d_and_ex41_typo :
    theorem3b_krasnoselskii_1d_and_ex41_typo_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Krasnoselskii 1D Uniqueness
    intro f hconc hf0
    have hdec : ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → θ₁ < θ₂ → f θ₂ / θ₂ < f θ₁ / θ₁ := by
      intro θ₁ θ₂ h1 h12
      have h2 : 0 < θ₂ := lt_trans h1 h12
      let lam : ℝ := θ₁ / θ₂
      have hlam_pos : 0 < lam := div_pos h1 h2
      have hlam_lt1 : lam < 1 := (div_lt_one h2).mpr h12
      have h1mlam_pos : 0 < 1 - lam := by linarith
      have hcomb : (1 - lam) * 0 + lam * θ₂ = θ₁ := by
        dsimp [lam]; field_simp [ne_of_gt h2]; ring
      have hineq := hconc 0 (le_refl 0) θ₂ (le_of_lt h2) (1 - lam) lam
        (le_of_lt h1mlam_pos) (le_of_lt hlam_pos) (by ring)
      rw [hcomb] at hineq
      have hstrict : lam * f θ₂ < f θ₁ := by nlinarith
      rw [div_lt_div_iff₀ h2 h1]
      dsimp [lam] at hstrict
      have hmul := (mul_lt_mul_iff_left₀ h2).mpr hstrict
      have hsimp : θ₂ * (θ₁ / θ₂ * f θ₂) = θ₁ * f θ₂ := by field_simp [ne_of_gt h2]
      linarith
    have huniq_nn : ∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → f θ₁ = θ₁ → f θ₂ = θ₂ → θ₁ = θ₂ := by
      intro θ₁ θ₂ h1 h2 hfp1 hfp2
      have h1pos : 0 < θ₁ := lt_of_le_of_ne h1 (by rintro rfl; linarith)
      have h2pos : 0 < θ₂ := lt_of_le_of_ne h2 (by rintro rfl; linarith)
      rcases lt_trichotomy θ₁ θ₂ with hlt | heq | hgt
      · have h := hdec θ₁ θ₂ h1pos hlt
        rw [hfp1, hfp2, div_self (ne_of_gt h1pos), div_self (ne_of_gt h2pos)] at h
        linarith
      · exact heq
      · have h := hdec θ₂ θ₁ h2pos hgt
        rw [hfp1, hfp2, div_self (ne_of_gt h1pos), div_self (ne_of_gt h2pos)] at h
        linarith
    have hex_nn : ∀ M : ℝ, ContinuousOn f (Set.Ici 0) → (∀ θ, 0 ≤ θ → f θ ≤ M) →
        ∃! θ : ℝ, 0 ≤ θ ∧ f θ = θ := by
      intro M hcont hbdd
      let B : ℝ := max M 1
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      let g : ℝ → ℝ := fun θ => f θ - θ
      have hg_cont : ContinuousOn g (Set.Icc 0 B) :=
        (hcont.mono (fun x hx => hx.1)).sub continuousOn_id
      have hg0 : 0 ≤ g 0 := by dsimp [g]; linarith
      have hgB : g B ≤ 0 := by
        dsimp [g]
        have hfB : f B ≤ M := hbdd B (le_of_lt hB_pos)
        have hMB : M ≤ B := le_max_left M 1
        linarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g B) (g 0) := ⟨hgB, hg0⟩
      obtain ⟨θ, hθ_mem, hgθ⟩ :=
        intermediate_value_Icc' (le_of_lt hB_pos) hg_cont h0_mem
      refine ⟨θ, ⟨hθ_mem.1, by dsimp [g] at hgθ; linarith⟩, ?_⟩
      intro θ' ⟨hθ'0, hfp'⟩
      exact huniq_nn θ' θ hθ'0 hθ_mem.1 hfp' (by dsimp [g] at hgθ; linarith)
    refine ⟨hdec, huniq_nn, hex_nn, ?_⟩
    intro M s_neg hcont hbdd hs hneg
    obtain ⟨θ, ⟨hθ0, hfp⟩, huniq⟩ := hex_nn M hcont hbdd
    refine ⟨θ, hfp, ?_⟩
    intro θ' hfp'
    by_cases hnonneg : 0 ≤ θ'
    · exact huniq θ' ⟨hnonneg, hfp'⟩
    · push_neg at hnonneg
      have hge := hneg θ' (le_of_lt hnonneg)
      nlinarith
  · -- (2) Concavity of 1D Nonnegative-Feature Bellman Map on [0, ∞)
    intro S A _ P R d φ γ r c hP hd hφ hγ hr hc x hx y hy a b ha hb hab
    dsimp only
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hc)
    have hsum_eq :
        a * (∑ sa : Fin S × Fin A, d sa * φ sa * bellmanH P R γ (fun z => clip r (φ z * x)) sa) +
        b * (∑ sa : Fin S × Fin A, d sa * φ sa * bellmanH P R γ (fun z => clip r (φ z * y)) sa) =
        ∑ sa : Fin S × Fin A, d sa * φ sa *
          (a * bellmanH P R γ (fun z => clip r (φ z * x)) sa +
           b * bellmanH P R γ (fun z => clip r (φ z * y)) sa) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; ext sa; ring
    rw [hsum_eq]
    apply Finset.sum_le_sum
    intro sa _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hd sa) (hφ sa))
    unfold bellmanH
    have hR : a * R sa + b * R sa = R sa := by rw [← add_mul, hab, one_mul]
    have hstep :
        a * (R sa + γ * ∑ s' : Fin S, P sa s' *
          uSup (fun a' : Fin A => clip r (φ (s', a') * x))) +
        b * (R sa + γ * ∑ s' : Fin S, P sa s' *
          uSup (fun a' : Fin A => clip r (φ (s', a') * y))) =
        R sa + γ * ∑ s' : Fin S, P sa s' *
          (a * uSup (fun a' : Fin A => clip r (φ (s', a') * x)) +
           b * uSup (fun a' : Fin A => clip r (φ (s', a') * y))) := by
      have h1 :
          a * (γ * ∑ s' : Fin S, P sa s' * uSup (fun a' : Fin A => clip r (φ (s', a') * x))) +
          b * (γ * ∑ s' : Fin S, P sa s' * uSup (fun a' : Fin A => clip r (φ (s', a') * y))) =
          γ * ∑ s' : Fin S, P sa s' *
            (a * uSup (fun a' : Fin A => clip r (φ (s', a') * x)) +
             b * uSup (fun a' : Fin A => clip r (φ (s', a') * y))) := by
        calc a * (γ * ∑ s' : Fin S, P sa s' * uSup (fun a' : Fin A => clip r (φ (s', a') * x))) +
              b * (γ * ∑ s' : Fin S, P sa s' * uSup (fun a' : Fin A => clip r (φ (s', a') * y)))
            = (∑ s' : Fin S, a * (γ * (P sa s' * uSup (fun a' : Fin A => clip r (φ (s', a') * x))))) +
              (∑ s' : Fin S, b * (γ * (P sa s' * uSup (fun a' : Fin A => clip r (φ (s', a') * y))))) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          _ = ∑ s' : Fin S, (a * (γ * (P sa s' * uSup (fun a' : Fin A => clip r (φ (s', a') * x)))) +
                b * (γ * (P sa s' * uSup (fun a' : Fin A => clip r (φ (s', a') * y))))) :=
              (Finset.sum_add_distrib).symm
          _ = γ * ∑ s' : Fin S, P sa s' *
                (a * uSup (fun a' : Fin A => clip r (φ (s', a') * x)) +
                 b * uSup (fun a' : Fin A => clip r (φ (s', a') * y))) := by
              rw [Finset.mul_sum]; congr 1; ext s'; ring
      linarith
    rw [hstep]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ hγ
    apply Finset.sum_le_sum
    intro s' _
    apply mul_le_mul_of_nonneg_left _ (hP sa s')
    let Mφ : ℝ := uSup (fun a' : Fin A => φ (s', a'))
    have hsup_eq : ∀ θ : ℝ, 0 ≤ θ →
        uSup (fun a' : Fin A => clip r (φ (s', a') * θ)) =
          min (Mφ * θ) r := by
      intro θ hθ
      apply le_antisymm
      · apply Finset.sup'_le
        intro a' _
        have hle_M : φ (s', a') ≤ Mφ := Finset.le_sup' (fun a => φ (s', a)) (Finset.mem_univ a')
        have hnn : 0 ≤ φ (s', a') * θ := mul_nonneg (hφ (s', a')) hθ
        unfold clip
        rw [max_eq_left (by linarith)]
        exact min_le_min_right r (mul_le_mul_of_nonneg_right hle_M hθ)
      · obtain ⟨a0, _, ha0⟩ := Finset.exists_max_image Finset.univ
          (fun a' : Fin A => φ (s', a')) Finset.univ_nonempty
        have hM_eq : Mφ = φ (s', a0) := by
          apply le_antisymm
          · exact Finset.sup'_le _ _ (fun a' _ => ha0 a' (Finset.mem_univ a'))
          · exact Finset.le_sup' (fun a => φ (s', a)) (Finset.mem_univ a0)
        rw [hM_eq]
        have hnn : 0 ≤ φ (s', a0) * θ := mul_nonneg (hφ (s', a0)) hθ
        have hclip0 : min (φ (s', a0) * θ) r = clip r (φ (s', a0) * θ) := by
          unfold clip; rw [max_eq_left (by linarith)]
        rw [hclip0]
        exact Finset.le_sup' (fun a' : Fin A => clip r (φ (s', a') * θ)) (Finset.mem_univ a0)
    rw [hsup_eq x hx, hsup_eq y hy, hsup_eq (a * x + b * y) (by positivity)]
    apply le_min
    · have h1 : a * min (Mφ * x) r ≤ a * (Mφ * x) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ha
      have h2 : b * min (Mφ * y) r ≤ b * (Mφ * y) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hb
      linarith
    · have h1 : a * min (Mφ * x) r ≤ a * r := mul_le_mul_of_nonneg_left (min_le_right _ _) ha
      have h2 : b * min (Mφ * y) r ≤ b * r := mul_le_mul_of_nonneg_left (min_le_right _ _) hb
      calc a * min (Mφ * x) r + b * min (Mφ * y) r ≤ a * r + b * r := add_le_add h1 h2
        _ = (a + b) * r := (add_mul a b r).symm
        _ = r := by rw [hab, one_mul]
  · -- (3) Correction of 2203.02628 p. 19's 3/4 typo to exact (3/5)*γ
    intro γ
    let Φ_q : Matrix (Fin 4) (Fin 1) ℝ := ![![1/4], ![1/2], ![1/2], ![1]]
    let d_q : Fin 4 → ℝ := ![1/4, 1/4, 1/4, 1/4]
    let P_q_neg : Matrix (Fin 4) (Fin 4) ℝ :=
      ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]]
    have hCq : (Φ_qᵀ * Matrix.diagonal d_q * Φ_q) 0 0 = 25 / 64 := by
      simp [Φ_q, d_q, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
    have hBq : ((γ : ℝ) • (Φ_qᵀ * Matrix.diagonal d_q * P_q_neg * Φ_q)) 0 0 = (15 / 64) * γ := by
      simp [Φ_q, d_q, P_q_neg, Matrix.mul_apply, Fin.sum_univ_four]; ring
    dsimp only
    rw [hCq, hBq]
    refine ⟨by ring, ?_⟩
    intro hγ0 hγ1
    constructor <;> linarith

/-- Witness 2C (`0` vs `≥ 190/211`) and 3-state norm separation. -/
def witness_2c_error_and_norm_separation_stmt : Prop :=
  let P2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1/2, 1/2], ![1, 0]]
  let μ2 : Fin 2 → ℝ := ![2/3, 1/3]
  let R2 : Fin 2 → ℝ := ![1, 1/2]
  let Φ2 : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![7/9]]
  let Proj2 : Matrix (Fin 2) (Fin 2) ℝ :=
    Φ2 * (Φ2ᵀ * Matrix.diagonal μ2 * Φ2)⁻¹ * Φ2ᵀ * Matrix.diagonal μ2
  let Q_star : Fin 2 → ℝ := ![9/5, 7/5]
  let Q_neg : Fin 2 → ℝ := ![-2, -(14/9)]
  let H_neg : Fin 2 → ℝ := R2 + (1/2 : ℝ) • (P2 *ᵥ Q_neg)
  let P3 : Matrix (Fin 3) (Fin 3) ℝ := ![![1/3, 1/3, 1/3], ![1/3, 1/3, 1/3], ![1/3, 1/3, 1/3]]
  let d3 : Fin 3 → ℝ := ![1/3, 1/3, 1/3]
  let Φ3 : Matrix (Fin 3) (Fin 1) ℝ := ![![1/5], ![1/5], ![1]]
  let v3 : Fin 3 → ℝ := ![1/5, 1/5, 1]
  let Proj3 : Matrix (Fin 3) (Fin 3) ℝ :=
    Φ3 * (Φ3ᵀ * Matrix.diagonal d3 * Φ3)⁻¹ * Φ3ᵀ * Matrix.diagonal d3
  let M3 : Matrix (Fin 3) (Fin 3) ℝ := (9 / 10 : ℝ) • (Proj3 * P3)
  (P2ᵀ *ᵥ μ2 = μ2 ∧ ∑ i, μ2 i = 1 ∧
    R2 + (1 / 2 : ℝ) • (P2 *ᵥ Q_star) = Q_star ∧
    Proj2 = ![![162/211, 63/211], ![126/211, 49/211]] ∧
    Proj2 *ᵥ Q_star = Q_star ∧
    (∀ x : Fin 2 → ℝ, infNorm ((1 / 2 : ℝ) • (Proj2 * P2) *ᵥ x) ≤ (225 / 422) * infNorm x) ∧
    infNorm (fun i => vecClip 2 (Proj2 *ᵥ H_neg) i - H_neg i) / (1 - 1 / 2) = 190 / 211) ∧
  ((∑ j : Fin 3, |M3 2 j|) = 7 / 6 ∧
    (∀ x : Fin 3 → ℝ, dNorm d3 (M3 *ᵥ x) ≤ (7 / 10) * dNorm d3 x) ∧
    (∀ x : Fin 3 → ℝ, weightedInfNorm v3 (M3 *ᵥ x) ≤ (49 / 90) * weightedInfNorm v3 x) ∧
    weightedInfNorm v3 (M3 *ᵥ v3) = (49 / 90) * weightedInfNorm v3 v3)

private lemma witness_2c_M3_audit :
    let d3 : Fin 3 → ℝ := ![1/3, 1/3, 1/3]
    let v3 : Fin 3 → ℝ := ![1/5, 1/5, 1]
    let M3_val : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![7/90, 7/90, 7/90], ![7/90, 7/90, 7/90], ![7/18, 7/18, 7/18]]
    (∑ j : Fin 3, |M3_val 2 j|) = 7 / 6 ∧
    (∀ x : Fin 3 → ℝ, dNorm d3 (M3_val *ᵥ x) ≤ (7 / 10) * dNorm d3 x) ∧
    (∀ x : Fin 3 → ℝ, weightedInfNorm v3 (M3_val *ᵥ x) ≤ (49 / 90) * weightedInfNorm v3 x) ∧
    weightedInfNorm v3 (M3_val *ᵥ v3) = (49 / 90) * weightedInfNorm v3 v3 := by
  let d3 : Fin 3 → ℝ := ![1/3, 1/3, 1/3]
  let v3 : Fin 3 → ℝ := ![1/5, 1/5, 1]
  let M3_val : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![7/90, 7/90, 7/90], ![7/90, 7/90, 7/90], ![7/18, 7/18, 7/18]]
  have hInfFail : ∑ j : Fin 3, |M3_val 2 j| = 7 / 6 := by
    simp [M3_val, Fin.sum_univ_three]; norm_num
  have hDNorm : ∀ x : Fin 3 → ℝ,
      dNorm d3 (M3_val *ᵥ x) ≤ (7 / 10) * dNorm d3 x := by
    intro x
    unfold dNorm
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 10), ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    have hL : ∑ i : Fin 3, d3 i * ((M3_val *ᵥ x) i) ^ 2 =
        (1 / 3) * ((7 / 90) * x 0 + (7 / 90) * x 1 + (7 / 90) * x 2) ^ 2 +
        (1 / 3) * ((7 / 90) * x 0 + (7 / 90) * x 1 + (7 / 90) * x 2) ^ 2 +
        (1 / 3) * ((7 / 18) * x 0 + (7 / 18) * x 1 + (7 / 18) * x 2) ^ 2 := by
      simp [d3, M3_val, Fin.sum_univ_three, Matrix.mulVec, dotProduct]
    have hR : ∑ i : Fin 3, d3 i * (x i) ^ 2 =
        (1 / 3) * x 0 ^ 2 + (1 / 3) * x 1 ^ 2 + (1 / 3) * x 2 ^ 2 := by
      simp [d3, Fin.sum_univ_three]
    rw [hL, hR]
    have hdiff :
        (7 / 10 : ℝ) ^ 2 * ((1 / 3) * x 0 ^ 2 + (1 / 3) * x 1 ^ 2 + (1 / 3) * x 2 ^ 2) -
        ((1 / 3) * ((7 / 90) * x 0 + (7 / 90) * x 1 + (7 / 90) * x 2) ^ 2 +
         (1 / 3) * ((7 / 90) * x 0 + (7 / 90) * x 1 + (7 / 90) * x 2) ^ 2 +
         (1 / 3) * ((7 / 18) * x 0 + (7 / 18) * x 1 + (7 / 18) * x 2) ^ 2) =
        (49 / 900) * ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) := by
      ring
    have hnn : 0 ≤ (49 / 900 : ℝ) * ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) := by
      positivity
    linarith
  have hWInf : ∀ x : Fin 3 → ℝ, weightedInfNorm v3 (M3_val *ᵥ x) ≤ (49 / 90) * weightedInfNorm v3 x := by
    intro x; unfold weightedInfNorm; apply Finset.sup'_le; intro i _
    set M := uSup (fun j : Fin 3 => |x j| / v3 j)
    have h0 : |x 0| ≤ (1 / 5) * M := by
      have := Finset.le_sup' (fun j : Fin 3 => |x j| / v3 j) (Finset.mem_univ (0 : Fin 3))
      rw [show v3 0 = 1 / 5 by rfl] at this; linarith
    have h1 : |x 1| ≤ (1 / 5) * M := by
      have := Finset.le_sup' (fun j : Fin 3 => |x j| / v3 j) (Finset.mem_univ (1 : Fin 3))
      rw [show v3 1 = 1 / 5 by rfl] at this; linarith
    have h2 : |x 2| ≤ M := by
      have := Finset.le_sup' (fun j : Fin 3 => |x j| / v3 j) (Finset.mem_univ (2 : Fin 3))
      rw [show v3 2 = 1 by rfl, div_one] at this; exact this
    have hsum_abs : |x 0 + x 1 + x 2| ≤ (7 / 5) * M := by
      have htri : |x 0 + x 1 + x 2| ≤ |x 0| + |x 1| + |x 2| :=
        le_trans (abs_add_le (x 0 + x 1) (x 2)) (add_le_add_right (abs_add_le (x 0) (x 1)) |x 2|)
      linarith
    have hrow0 : (M3_val *ᵥ x) 0 = (7 / 90) * (x 0 + x 1 + x 2) := by
      simp [M3_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hrow1 : (M3_val *ᵥ x) 1 = (7 / 90) * (x 0 + x 1 + x 2) := by
      simp [M3_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hrow2 : (M3_val *ᵥ x) 2 = (7 / 18) * (x 0 + x 1 + x 2) := by
      simp [M3_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    fin_cases i
    · change |(M3_val *ᵥ x) 0| / v3 0 ≤ _
      rw [hrow0, show v3 0 = 1 / 5 by rfl, abs_mul, abs_of_pos (by norm_num)]; linarith
    · change |(M3_val *ᵥ x) 1| / v3 1 ≤ _
      rw [hrow1, show v3 1 = 1 / 5 by rfl, abs_mul, abs_of_pos (by norm_num)]; linarith
    · change |(M3_val *ᵥ x) 2| / v3 2 ≤ _
      rw [hrow2, show v3 2 = 1 by rfl, div_one, abs_mul, abs_of_pos (by norm_num)]; linarith
  have hWInf_tight : weightedInfNorm v3 (M3_val *ᵥ v3) = (49 / 90) * weightedInfNorm v3 v3 := by
    have hMv : M3_val *ᵥ v3 = ![49/450, 49/450, 49/90] := by
      ext i; fin_cases i <;> (simp [M3_val, v3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num)
    rw [hMv]
    have hL : weightedInfNorm v3 ![49/450, 49/450, 49/90] = 49 / 90 := by
      unfold weightedInfNorm; apply le_antisymm
      · apply Finset.sup'_le; intro i _; fin_cases i <;> (dsimp [v3]; norm_num)
      · have h := Finset.le_sup' (fun i : Fin 3 => |![(49/450 : ℝ), 49/450, 49/90] i| / v3 i) (Finset.mem_univ (2 : Fin 3))
        have h2 : |![(49/450 : ℝ), 49/450, 49/90] 2| / v3 2 = 49 / 90 := by dsimp [v3]; norm_num
        linarith
    have hR : weightedInfNorm v3 v3 = 1 := by
      unfold weightedInfNorm; apply le_antisymm
      · apply Finset.sup'_le; intro i _; fin_cases i <;> (dsimp [v3]; norm_num)
      · have h := Finset.le_sup' (fun i : Fin 3 => |v3 i| / v3 i) (Finset.mem_univ (2 : Fin 3))
        have h2 : |v3 2| / v3 2 = 1 := by dsimp [v3]; norm_num
        linarith
    rw [hL, hR, mul_one]
  exact ⟨hInfFail, hDNorm, hWInf, hWInf_tight⟩

theorem witness_2c_error_and_norm_separation : witness_2c_error_and_norm_separation_stmt := by
  dsimp only [witness_2c_error_and_norm_separation_stmt]
  let P2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1/2, 1/2], ![1, 0]]
  let μ2 : Fin 2 → ℝ := ![2/3, 1/3]
  let R2 : Fin 2 → ℝ := ![1, 1/2]
  let Φ2 : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![7/9]]
  let Proj2_val : Matrix (Fin 2) (Fin 2) ℝ := ![![162/211, 63/211], ![126/211, 49/211]]
  let P3 : Matrix (Fin 3) (Fin 3) ℝ := ![![1/3, 1/3, 1/3], ![1/3, 1/3, 1/3], ![1/3, 1/3, 1/3]]
  let d3 : Fin 3 → ℝ := ![1/3, 1/3, 1/3]
  let Φ3 : Matrix (Fin 3) (Fin 1) ℝ := ![![1/5], ![1/5], ![1]]
  let M3_val : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![7/90, 7/90, 7/90], ![7/90, 7/90, 7/90], ![7/18, 7/18, 7/18]]
  have hstat2 : P2ᵀ *ᵥ μ2 = μ2 := by
    ext i; fin_cases i <;> simp [P2, μ2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hsum2 : ∑ i : Fin 2, μ2 i = 1 := by simp [μ2, Fin.sum_univ_two]; norm_num
  have hQstar : R2 + (1/2 : ℝ) • (P2 *ᵥ ![9/5, 7/5]) = ![9/5, 7/5] := by
    ext i; fin_cases i <;> simp [R2, P2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  let A2_def : Matrix (Fin 1) (Fin 1) ℝ := ![![211/243]]
  let B2_def : Matrix (Fin 1) (Fin 1) ℝ := ![![243/211]]
  have hC2 : Φ2ᵀ * Matrix.diagonal μ2 * Φ2 = A2_def := by
    ext i j; fin_cases i; fin_cases j; simp [Φ2, μ2, A2_def, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hC2_inv : A2_def⁻¹ = B2_def := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [A2_def, B2_def, Matrix.mul_apply]
  have hProj2 : Φ2 * (Φ2ᵀ * Matrix.diagonal μ2 * Φ2)⁻¹ * Φ2ᵀ * Matrix.diagonal μ2 = Proj2_val := by
    rw [hC2, hC2_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ2, μ2, B2_def, Proj2_val, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hProj2_Q : Proj2_val *ᵥ ![9/5, 7/5] = ![9/5, 7/5] := by
    ext i; fin_cases i <;> simp [Proj2_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hContr2 : ∀ x : Fin 2 → ℝ,
      infNorm ((1 / 2 : ℝ) • ((Proj2_val * P2) *ᵥ x)) ≤ (225 / 422) * infNorm x := by
    intro x; rw [← Matrix.smul_mulVec]
    let M2 : Matrix (Fin 2) (Fin 2) ℝ := ![![72/211, 81/422], ![56/211, 63/422]]
    have hM2 : (1 / 2 : ℝ) • (Proj2_val * P2) = M2 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Proj2_val, P2, M2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hM2]; unfold infNorm; apply Finset.sup'_le; intro i _
    have h0 : |x 0| ≤ uSup (fun j : Fin 2 => |x j|) :=
      Finset.le_sup' (fun j : Fin 2 => |x j|) (Finset.mem_univ (0 : Fin 2))
    have h1 : |x 1| ≤ uSup (fun j : Fin 2 => |x j|) :=
      Finset.le_sup' (fun j : Fin 2 => |x j|) (Finset.mem_univ (1 : Fin 2))
    have hM0 : 0 ≤ uSup (fun j : Fin 2 => |x j|) := le_trans (abs_nonneg (x 0)) h0
    have htri2 : ∀ c0 c1 : ℝ, 0 ≤ c0 → 0 ≤ c1 → |c0 * x 0 + c1 * x 1| ≤ c0 * |x 0| + c1 * |x 1| := by
      intro c0 c1 hc0 hc1
      calc |c0 * x 0 + c1 * x 1| ≤ |c0 * x 0| + |c1 * x 1| := abs_add_le _ _
        _ = c0 * |x 0| + c1 * |x 1| := by rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hc1]
    fin_cases i
    · have hrow : (M2 *ᵥ x) 0 = (72 / 211) * x 0 + (81 / 422) * x 1 := by
        simp [M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change |(M2 *ᵥ x) 0| ≤ _; rw [hrow]; linarith [htri2 (72/211) (81/422) (by norm_num) (by norm_num)]
    · have hrow : (M2 *ᵥ x) 1 = (56 / 211) * x 0 + (63 / 422) * x 1 := by
        simp [M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change |(M2 *ᵥ x) 1| ≤ _; rw [hrow]; linarith [htri2 (56/211) (63/422) (by norm_num) (by norm_num), hM0]
  have hHneg : R2 + (1/2 : ℝ) • (P2 *ᵥ ![-2, -(14/9)]) = ![1/9, -(1/2)] := by
    ext i; fin_cases i <;> simp [R2, P2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hProj_Hneg : Proj2_val *ᵥ ![1/9, -(1/2)] = ![-(27/422), -(21/422)] := by
    ext i; fin_cases i <;> simp [Proj2_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hSep2C :
      infNorm (fun i => vecClip 2 (Proj2_val *ᵥ ![1/9, -(1/2)]) i - (![(1/9 : ℝ), -(1/2)] i)) /
        (1 - 1 / 2) = 190 / 211 := by
    rw [hProj_Hneg]; unfold infNorm vecClip
    let qN : Fin 2 → ℝ := ![-(27 / 422), -(21 / 422)]
    let hN : Fin 2 → ℝ := ![1 / 9, -(1 / 2)]
    have h0 : |clip 2 (qN 0) - hN 0| = 665 / 3798 := by simp [qN, hN, clip]; norm_num
    have h1 : |clip 2 (qN 1) - hN 1| = 95 / 211 := by simp [qN, hN, clip]; norm_num
    have hsup : uSup (fun i : Fin 2 => |clip 2 (qN i) - hN i|) = 95 / 211 := by
      apply le_antisymm
      · apply Finset.sup'_le; intro i _; fin_cases i
        · change |clip 2 (qN 0) - hN 0| ≤ _; rw [h0]; norm_num
        · change |clip 2 (qN 1) - hN 1| ≤ _; rw [h1]
      · have := Finset.le_sup' (fun i : Fin 2 => |clip 2 (qN i) - hN i|) (Finset.mem_univ (1 : Fin 2))
        rw [h1] at this; exact this
    change uSup (fun i : Fin 2 => |clip 2 (qN i) - hN i|) / (1 - 1 / 2) = 190 / 211
    rw [hsup]; norm_num
  let A3_def : Matrix (Fin 1) (Fin 1) ℝ := ![![9/25]]
  let B3_def : Matrix (Fin 1) (Fin 1) ℝ := ![![25/9]]
  have hC3 : Φ3ᵀ * Matrix.diagonal d3 * Φ3 = A3_def := by
    ext i j; fin_cases i; fin_cases j; simp [Φ3, d3, A3_def, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hC3_inv : A3_def⁻¹ = B3_def := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [A3_def, B3_def, Matrix.mul_apply]
  have hM3 :
      (9 / 10 : ℝ) • (Φ3 * (Φ3ᵀ * Matrix.diagonal d3 * Φ3)⁻¹ * Φ3ᵀ * Matrix.diagonal d3 * P3) =
      M3_val := by
    rw [hC3, hC3_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ3, d3, P3, B3_def, M3_val, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hM3_aud := witness_2c_M3_audit
  refine ⟨⟨hstat2, hsum2, hQstar, hProj2, by rw [hProj2]; exact hProj2_Q,
    by rw [hProj2]; exact hContr2, by rw [hProj2, hHneg]; exact hSep2C⟩,
    ⟨by rw [hM3]; exact hM3_aud.1, by rw [hM3]; exact hM3_aud.2.1,
      by rw [hM3]; exact hM3_aud.2.2.1, by rw [hM3]; exact hM3_aud.2.2.2⟩⟩

end PartIIPositive

end

end H20_08

-- Public target comparisons and axiom reports.
example : H20_08.theorem1a_basis_invariance_and_real_crossing_stmt := H20_08.theorem1a_basis_invariance_and_real_crossing
#print axioms H20_08.theorem1a_basis_invariance_and_real_crossing
example : H20_08.theorem1c_nonnormal_lyapunov_identity_stmt := H20_08.theorem1c_nonnormal_lyapunov_identity
#print axioms H20_08.theorem1c_nonnormal_lyapunov_identity
example : H20_08.lemma2_1_segment_convex_combination_stmt := H20_08.lemma2_1_segment_convex_combination
#print axioms H20_08.lemma2_1_segment_convex_combination
example : H20_08.witness_1a_eta_zero_fails_stmt := H20_08.witness_1a_eta_zero_fails
#print axioms H20_08.witness_1a_eta_zero_fails
example : H20_08.witness_1b_polyak_vs_hard_separation_stmt := H20_08.witness_1b_polyak_vs_hard_separation
#print axioms H20_08.witness_1b_polyak_vs_hard_separation
example : H20_08.witness_1c_baird_audit_stmt := H20_08.witness_1c_baird_audit
#print axioms H20_08.witness_1c_baird_audit
example : H20_08.witness_1d_full_rank_reentrant_stmt := H20_08.witness_1d_full_rank_reentrant
#print axioms H20_08.witness_1d_full_rank_reentrant
example : H20_08.witness_2a_three_fixed_points_stmt := H20_08.witness_2a_three_fixed_points
#print axioms H20_08.witness_2a_three_fixed_points
example : H20_08.witness_2b_unique_fp_attracting_2cycle_stmt := H20_08.witness_2b_unique_fp_attracting_2cycle
#print axioms H20_08.witness_2b_unique_fp_attracting_2cycle
example : H20_08.theorem3a_c_contraction_and_error_bounds_stmt := H20_08.theorem3a_c_contraction_and_error_bounds
#print axioms H20_08.theorem3a_c_contraction_and_error_bounds
example : H20_08.theorem3b_krasnoselskii_1d_and_ex41_typo_stmt := H20_08.theorem3b_krasnoselskii_1d_and_ex41_typo
#print axioms H20_08.theorem3b_krasnoselskii_1d_and_ex41_typo
example : H20_08.witness_2c_error_and_norm_separation_stmt := H20_08.witness_2c_error_and_norm_separation
#print axioms H20_08.witness_2c_error_and_norm_separation

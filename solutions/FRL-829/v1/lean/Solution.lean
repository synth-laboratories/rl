import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# H20-09: Formalization of Asadi, Sabach, Liu, Gottesman, & Fakoor (NeurIPS 2023),
Open Questions I & II

Standalone Lean 4.24.0 + Mathlib formalization covering:
1. First-principles Descent Lemma, Baillon–Haddad Theorem, and Nesterov Co-Coercivity
   in any real inner product space `E`.
2. Lemma 1 (Nonlinear Co-Coercivity Euclidean Gradient Contraction).
3. Theorem 1 (Open Question I):
   - (a) Algorithm 1 (`K = ∞`) unconditional monotonic Euclidean residual descent at rate `η`.
   - (b) Algorithm 2 (`K ≥ 1`) unconditional monotonic Euclidean residual descent at rate `τ_K(α) < 1`
         for all `α ∈ (0, 2 / (L + F_θ))`, plus exact squared gap `σ_K^2 - τ_K(1/L)^2` strictly
         tightening Asadi et al.'s Proposition 5.
   - (c) Parameter contraction `‖θ^{t+1} - θ*‖ ≤ τ_K(α) ‖θ^t - θ*‖`.
4. Proposition 1 (Exact Non-Normal Similarity Cancellation in Linear TD for all `K ≥ 1`).
5. Exact Rational Witnesses & Open Question II Results:
   - Theorem 2: Step-size blowup witness at `α = 3/2 ∈ (4/3, 2)` (`R_1 = -5/4`).
   - Theorem 3(b): On-policy `K = 2` (`50519781/50500000 > 1`) & `K = ∞` (`9×` Euclidean blowup
     vs. `9/10` MSPBE contraction) and `K = 1` MSPBE blowup (`161749/142500 > 1`).
   - Theorem 3(c): Off-policy convergent tabular TD witness where `ρ(M_w⁻¹ M_θ) = 4/5 < 1` and
     `ρ(R_1) = 44/45 < 1`, yet `‖g_1‖₂² / ‖g_0‖₂² = 3232/2025 > 1`.
   - Theorem 5(c): `2 × 2` rational `d = 1` numerical-radius vs. operator-norm separation witness
     (`w_ℝ = (1 + √5)/4 < 1 < √5/2 = ‖γ P‖_D`), plus the general `n`-state `γ²`-excessive
     emphatic polytope contraction theorem.
   - Theorem 5(d): Exact rational non-convexity of `D_spec(Φ)` via 3-state MRP and `2 × 2`
     Schur–Cohn eigenvalue certification.
-/

open scoped RealInnerProductSpace BigOperators Matrix

namespace H20_09

/-! ## Section 1: First-Principles Descent Lemma, Baillon–Haddad, and Nesterov Co-Coercivity -/

section HilbertCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-principles Descent Lemma in any real inner product space `E`:
if `f` has Fréchet gradient `g` everywhere and `g` is `L`-Lipschitz (`L ≥ 0`), then
`f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2`. -/
def descent_lemma_stmt : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (L : ℝ),
    (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) →
    (∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) →
    ∀ x y, f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2

theorem descent_lemma : descent_lemma_stmt := by
  intro E _ _ f g L hf hL x y
  let d : E := y - x
  let ψ : ℝ → ℝ := fun t => f (x + t • d) - f x - t * ⟪g x, d⟫ - (L / 2) * t ^ 2 * ‖d‖ ^ 2
  let ψ' : ℝ → ℝ := fun t => ⟪g (x + t • d) - g x, d⟫ - L * t * ‖d‖ ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have hpath : HasDerivAt (fun s : ℝ => x + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have hfcomp : HasDerivAt (fun s : ℝ => f (x + s • d)) (⟪g (x + t • d), d⟫) t := by
      simpa [innerSL_apply] using (hf (x + t • d)).comp_hasDerivAt t hpath
    have hlin : HasDerivAt (fun s : ℝ => s * ⟪g x, d⟫) (⟪g x, d⟫) t := by
      simpa using (hasDerivAt_id t).mul_const (⟪g x, d⟫)
    have hquad : HasDerivAt (fun s : ℝ => (L / 2) * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa [pow_one] using hasDerivAt_pow 2 t
      have h1 := (hsq.const_mul (L / 2)).mul_const (‖d‖ ^ 2)
      have heq : L / 2 * (2 * t) * ‖d‖ ^ 2 = L * t * ‖d‖ ^ 2 := by ring
      rwa [heq] at h1
    have hcomb := ((hfcomp.sub_const (f x)).sub hlin).sub hquad
    have hcomb_eq : ⟪g (x + t • d), d⟫ - ⟪g x, d⟫ - L * t * ‖d‖ ^ 2 = ψ' t := by
      simp only [ψ', inner_sub_left]
    rwa [hcomb_eq] at hcomb
  have hcont : ContinuousOn ψ (Set.Icc 0 1) :=
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
  have ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope ψ ψ' (by norm_num : (0 : ℝ) < 1) hcont (fun t _ => hderiv t)
  have hc_nonneg : 0 ≤ c := le_of_lt hc.1
  have hψ'_nonpos : ψ' c ≤ 0 := by
    have hcs : ⟪g (x + c • d) - g x, d⟫ ≤ ‖g (x + c • d) - g x‖ * ‖d‖ :=
      real_inner_le_norm _ _
    have hlip := hL (x + c • d) x
    have hdiff : x + c • d - x = c • d := by abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg] at hlip
    have hbound : ‖g (x + c • d) - g x‖ * ‖d‖ ≤ L * c * ‖d‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
      nlinarith [sq_nonneg ‖d‖]
    simp only [ψ']
    linarith
  have hψ0 : ψ 0 = 0 := by
    simp [ψ]
  have hψ1 : ψ 1 = f y - f x - ⟪g x, d⟫ - (L / 2) * ‖d‖ ^ 2 := by
    have hxy : x + d = y := by simp [d]
    simp [ψ, hxy]
  have h1le0 : ψ 1 ≤ 0 := by
    have hdiv : (ψ 1 - ψ 0) / (1 - 0) = ψ 1 := by rw [hψ0]; ring
    linarith [hslope, hdiv, hψ'_nonpos]
  linarith [h1le0, hψ1]

/-- First-principles Baillon–Haddad Theorem in any real inner product space `E`:
any convex function with `M`-quadratic upper bound (`M > 0`) satisfies
`(1 / M) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫`. -/
def baillon_haddad_stmt : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (M : ℝ),
    0 < M →
    (∀ x y, f x + ⟪g x, y - x⟫ ≤ f y) →
    (∀ x y, f y ≤ f x + ⟪g x, y - x⟫ + (M / 2) * ‖y - x‖ ^ 2) →
    ∀ x y, (1 / M) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫

theorem baillon_haddad : baillon_haddad_stmt := by
  intro E _ _ f g M hM hconv hdesc
  have hhalf : ∀ x y : E,
      (1 / (2 * M)) * ‖g y - g x‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫ := by
    intro x y
    let z : E := y - (1 / M) • (g y - g x)
    have h1 : f x + ⟪g x, z - x⟫ ≤ f z := hconv x z
    have h2 : f z ≤ f y + ⟪g y, z - y⟫ + (M / 2) * ‖z - y‖ ^ 2 := hdesc y z
    have hzy : z - y = -(1 / M) • (g y - g x) := by
      simp only [z, sub_sub_cancel_left, neg_smul]
    have hzx : z - x = (y - x) + (z - y) := by abel
    have hinner_diff : ⟪g y, z - y⟫ - ⟪g x, z - y⟫ = -(1 / M) * ‖g y - g x‖ ^ 2 := by
      rw [← inner_sub_left, hzy, inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm_zy : ‖z - y‖ ^ 2 = (1 / M ^ 2) * ‖g y - g x‖ ^ 2 := by
      rw [hzy, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hM)]
      ring
    have hcomb : f x + ⟪g x, y - x⟫ ≤ f y + (⟪g y, z - y⟫ - ⟪g x, z - y⟫) +
        (M / 2) * ‖z - y‖ ^ 2 := by
      have hgx : ⟪g x, z - x⟫ = ⟪g x, y - x⟫ + ⟪g x, z - y⟫ := by
        rw [hzx, inner_add_right]
      linarith
    rw [hinner_diff, hnorm_zy] at hcomb
    have hsimp : -(1 / M) * ‖g y - g x‖ ^ 2 + (M / 2) * ((1 / M ^ 2) * ‖g y - g x‖ ^ 2) =
        -(1 / (2 * M)) * ‖g y - g x‖ ^ 2 := by
      field_simp
      ring
    linarith [hcomb, hsimp]
  intro x y
  have hxy := hhalf x y
  have hyx := hhalf y x
  have hnorm_sym : ‖g y - g x‖ = ‖g x - g y‖ := norm_sub_rev (g y) (g x)
  rw [hnorm_sym] at hxy
  have hsub_inner : ⟪g x - g y, x - y⟫ = -⟪g x, y - x⟫ - ⟪g y, x - y⟫ := by
    have h1 : ⟪g x, x - y⟫ = -⟪g x, y - x⟫ := by
      rw [← inner_neg_right]
      congr 1
      abel
    rw [inner_sub_left, h1]
  have hsum : (1 / M) * ‖g x - g y‖ ^ 2 =
      (1 / (2 * M)) * ‖g x - g y‖ ^ 2 + (1 / (2 * M)) * ‖g x - g y‖ ^ 2 := by
    field_simp
    ring
  linarith [hxy, hyx, hsub_inner, hsum]

/-- Nesterov's Co-Coercivity Theorem (Theorem 2.1.12) proved from first principles in any
real inner product space `E`: for any `F_w`-strongly convex, `L`-smooth differentiable function
(`0 < F_w ≤ L`),
`(F_w * L / (F_w + L)) * ‖x - y‖ ^ 2 + (1 / (F_w + L)) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫`. -/
def nesterov_cocoercivity_stmt : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (F_w L : ℝ),
    0 < F_w → F_w ≤ L →
    (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) →
    (∀ x y, f x + ⟪g x, y - x⟫ + (F_w / 2) * ‖y - x‖ ^ 2 ≤ f y) →
    (∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) →
    ∀ x y,
      (F_w * L / (F_w + L)) * ‖x - y‖ ^ 2 + (1 / (F_w + L)) * ‖g x - g y‖ ^ 2 ≤
        ⟪g x - g y, x - y⟫

theorem nesterov_cocoercivity : nesterov_cocoercivity_stmt := by
  intro E _ _ f g F_w L hFw hFL hf hsc hL
  have hdesc := descent_lemma f g L hf hL
  have hsum_pos : 0 < F_w + L := by linarith
  rcases eq_or_lt_of_le hFL with rfl | hlt
  · intro x y
    have hgrad_eq : g y - g x = F_w • (y - x) := by
      have hzero : ∀ v : E, ⟪g y - g x - F_w • (y - x), v⟫ = 0 := by
        intro v
        let h : ℝ → ℝ := fun t =>
          f (y + t • v) - f x - ⟪g x, (y + t • v) - x⟫ - (F_w / 2) * ‖(y + t • v) - x‖ ^ 2
        have hconst : h = fun _ => 0 := by
          funext t
          have h1 := hsc x (y + t • v)
          have h2 := hdesc x (y + t • v)
          simp only [h]
          linarith
        have hderiv0 : HasDerivAt h 0 0 := by
          rw [hconst]
          exact hasDerivAt_const 0 0
        have hderiv1 : HasDerivAt h (⟪g y - g x - F_w • (y - x), v⟫) 0 := by
          have hpath : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
          have hfcomp : HasDerivAt (fun t : ℝ => f (y + t • v)) (⟪g y, v⟫) 0 := by
            have := (hf (y + (0 : ℝ) • v)).comp_hasDerivAt 0 hpath
            simpa [innerSL_apply] using this
          have hlin_eq : (fun t : ℝ => ⟪g x, (y + t • v) - x⟫) =
              fun t : ℝ => ⟪g x, y - x⟫ + t * ⟪g x, v⟫ := by
            funext t
            have : (y + t • v) - x = (y - x) + t • v := by abel
            rw [this, inner_add_right, inner_smul_right]
          have hlin : HasDerivAt (fun t : ℝ => ⟪g x, (y + t • v) - x⟫) (⟪g x, v⟫) 0 := by
            rw [hlin_eq]
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (⟪g x, v⟫)).const_add (⟪g x, y - x⟫)
          have hnorm_eq : (fun t : ℝ => (F_w / 2) * ‖(y + t • v) - x‖ ^ 2) =
              fun t : ℝ => (F_w / 2) * ‖y - x‖ ^ 2 + F_w * t * ⟪y - x, v⟫ +
                (F_w / 2) * t ^ 2 * ‖v‖ ^ 2 := by
            funext t
            have : (y + t • v) - x = (y - x) + t • v := by abel
            rw [this, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
              sq_abs]
            ring
          have hquad : HasDerivAt (fun t : ℝ => (F_w / 2) * ‖(y + t • v) - x‖ ^ 2)
              (F_w * ⟪y - x, v⟫) 0 := by
            rw [hnorm_eq]
            have h1 : HasDerivAt (fun t : ℝ => F_w * t * ⟪y - x, v⟫)
                (F_w * ⟪y - x, v⟫) 0 := by
              have := ((hasDerivAt_id (0 : ℝ)).const_mul F_w).mul_const (⟪y - x, v⟫)
              simpa using this
            have h2 : HasDerivAt (fun t : ℝ => (F_w / 2) * t ^ 2 * ‖v‖ ^ 2) 0 0 := by
              have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ)) 0 := by
                simpa [pow_one] using hasDerivAt_pow 2 (0 : ℝ)
              have := (hsq.const_mul (F_w / 2)).mul_const (‖v‖ ^ 2)
              simpa using this
            simpa using (h1.const_add ((F_w / 2) * ‖y - x‖ ^ 2)).add h2
          have hcomb := ((hfcomp.sub_const (f x)).sub hlin).sub hquad
          have hcomb_eq : ⟪g y, v⟫ - ⟪g x, v⟫ - F_w * ⟪y - x, v⟫ =
              ⟪g y - g x - F_w • (y - x), v⟫ := by
            simp only [inner_sub_left, inner_smul_left, conj_trivial]
          rwa [hcomb_eq] at hcomb
        exact hderiv1.unique hderiv0
      have hself := hzero (g y - g x - F_w • (y - x))
      rw [real_inner_self_eq_norm_sq] at hself
      have hnorm0 : ‖g y - g x - F_w • (y - x)‖ = 0 := by nlinarith [norm_nonneg (g y - g x - F_w • (y - x))]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hgrad_xy : g x - g y = F_w • (x - y) := by
      have : g x - g y = -(g y - g x) := by abel
      rw [this, hgrad_eq, ← smul_neg, neg_sub]
    rw [hgrad_xy, norm_smul, Real.norm_eq_abs, abs_of_pos hFw, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]
    have hident : (F_w * F_w / (F_w + F_w)) * ‖x - y‖ ^ 2 +
        (1 / (F_w + F_w)) * (F_w * ‖x - y‖) ^ 2 = F_w * ‖x - y‖ ^ 2 := by
      field_simp
    linarith
  · have hM : 0 < L - F_w := by linarith
    let φ : E → ℝ := fun z => f z - (F_w / 2) * ‖z‖ ^ 2
    let gφ : E → E := fun z => g z - F_w • z
    have hident : ∀ a b : E,
        φ b - φ a - ⟪gφ a, b - a⟫ = f b - f a - ⟪g a, b - a⟫ - (F_w / 2) * ‖b - a‖ ^ 2 := by
      intro a b
      simp only [φ, gφ, inner_sub_left, inner_smul_left, conj_trivial]
      have hnsq : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - 2 * ⟪a, b - a⟫ - ‖a‖ ^ 2 := by
        have h1 : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - 2 * ⟪b, a⟫ + ‖a‖ ^ 2 := norm_sub_sq_real b a
        have h2 : ⟪a, b - a⟫ = ⟪a, b⟫ - ‖a‖ ^ 2 := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq]
        have h3 : ⟪b, a⟫ = ⟪a, b⟫ := real_inner_comm a b
        linarith
      rw [hnsq]
      ring
    have hφ_conv : ∀ a b, φ a + ⟪gφ a, b - a⟫ ≤ φ b := by
      intro a b
      have := hsc a b
      linarith [hident a b]
    have hφ_desc : ∀ a b, φ b ≤ φ a + ⟪gφ a, b - a⟫ + ((L - F_w) / 2) * ‖b - a‖ ^ 2 := by
      intro a b
      have := hdesc a b
      linarith [hident a b]
    have hbh := baillon_haddad φ gφ (L - F_w) hM hφ_conv hφ_desc
    intro x y
    have hbh_xy := hbh x y
    have hgφ_diff : gφ x - gφ y = (g x - g y) - F_w • (x - y) := by
      simp only [gφ, smul_sub]
      abel
    rw [hgφ_diff] at hbh_xy
    have hnorm_exp : ‖(g x - g y) - F_w • (x - y)‖ ^ 2 =
        ‖g x - g y‖ ^ 2 - 2 * F_w * ⟪g x - g y, x - y⟫ + F_w ^ 2 * ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hFw]
      ring
    have hinner_exp : ⟪(g x - g y) - F_w • (x - y), x - y⟫ =
        ⟪g x - g y, x - y⟫ - F_w * ‖x - y‖ ^ 2 := by
      rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    rw [hnorm_exp, hinner_exp] at hbh_xy
    have hmul : ‖g x - g y‖ ^ 2 - 2 * F_w * ⟪g x - g y, x - y⟫ + F_w ^ 2 * ‖x - y‖ ^ 2 ≤
        (L - F_w) * (⟪g x - g y, x - y⟫ - F_w * ‖x - y‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hbh_xy (le_of_lt hM)
      have hcancel : (L - F_w) * ((1 / (L - F_w)) *
          (‖g x - g y‖ ^ 2 - 2 * F_w * ⟪g x - g y, x - y⟫ + F_w ^ 2 * ‖x - y‖ ^ 2)) =
          ‖g x - g y‖ ^ 2 - 2 * F_w * ⟪g x - g y, x - y⟫ + F_w ^ 2 * ‖x - y‖ ^ 2 := by
        field_simp
      linarith
    have hlinear : F_w * L * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 ≤ (F_w + L) * ⟪g x - g y, x - y⟫ := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hlinear (le_of_lt hsum_pos)
    have hrhs : (F_w + L) * ⟪g x - g y, x - y⟫ / (F_w + L) = ⟪g x - g y, x - y⟫ := by
      field_simp
    have hlhs : (F_w * L * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2) / (F_w + L) =
        (F_w * L / (F_w + L)) * ‖x - y‖ ^ 2 + (1 / (F_w + L)) * ‖g x - g y‖ ^ 2 := by
      field_simp
    linarith

/-! ## Section 2: Lemma 1 — Nonlinear Co-Coercivity Euclidean Gradient & Iterate Contraction -/

/-- The sharp single-step GD contraction factor `ρ(α) = max(|1 - α F_w|, |1 - α L|)`. -/
noncomputable def rho (F_w L α : ℝ) : ℝ :=
  max |1 - α * F_w| |1 - α * L|

lemma abs_add_nonneg_eq_max (u v : ℝ) (hv : 0 ≤ v) :
    |u| + v = max |u + v| |u - v| := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (by linarith)]
    exact (max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)).symm
  · rw [abs_of_neg hu, abs_of_neg (by linarith : u - v < 0)]
    have hle : |u + v| ≤ -(u - v) := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [max_eq_right hle]
    ring

/-- **Lemma 1 (Co-Coercivity Form):** Any operator `g` satisfying Nesterov's co-coercivity
inequality satisfies `‖g (x - α • g x)‖ ≤ max |1 - α F_w| |1 - α L| * ‖g x‖` for all `α > 0`. -/
def lemma1_grad_contraction_of_cocoercive_stmt : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (F_w L α : ℝ),
    0 < F_w → F_w ≤ L → 0 < α →
    (∀ x y, (F_w * L / (F_w + L)) * ‖x - y‖ ^ 2 + (1 / (F_w + L)) * ‖g x - g y‖ ^ 2 ≤
      ⟪g x - g y, x - y⟫) →
    ∀ x, ‖g (x - α • g x)‖ ≤ rho F_w L α * ‖g x‖

theorem lemma1_grad_contraction_of_cocoercive : lemma1_grad_contraction_of_cocoercive_stmt := by
  intro E _ _ g F_w L α hFw hFL hα hc x
  have hsum_pos : 0 < F_w + L := by linarith
  let y : E := x - α • g x
  let g0 : E := g x
  let g1 : E := g y
  have hxy : x - y = α • g0 := by simp [y, g0]
  have hco := hc x y
  have hmul : F_w * L * ‖x - y‖ ^ 2 + ‖g0 - g1‖ ^ 2 ≤ (F_w + L) * ⟪g0 - g1, x - y⟫ := by
    have := mul_le_mul_of_nonneg_left hco (le_of_lt hsum_pos)
    have hsimp : (F_w + L) * ((F_w * L / (F_w + L)) * ‖x - y‖ ^ 2 +
        (1 / (F_w + L)) * ‖g0 - g1‖ ^ 2) = F_w * L * ‖x - y‖ ^ 2 + ‖g0 - g1‖ ^ 2 := by
      field_simp
    linarith
  rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos hα, norm_sub_sq_real, inner_smul_right,
    inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm g0 g1] at hmul
  let c : ℝ := 1 - α * (L + F_w) / 2
  let r : ℝ := α * (L - F_w) / 2
  have hsq : ‖g1 - c • g0‖ ^ 2 ≤ (r * ‖g0‖) ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm g0 g1, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    simp only [c, r]
    nlinarith
  have hr_nonneg : 0 ≤ r * ‖g0‖ := by
    have hr0 : 0 ≤ r := by simp only [r]; nlinarith
    exact mul_nonneg hr0 (norm_nonneg g0)
  have hball : ‖g1 - c • g0‖ ≤ r * ‖g0‖ := by
    nlinarith [norm_nonneg (g1 - c • g0)]
  have htri : ‖g1‖ ≤ ‖g1 - c • g0‖ + ‖c • g0‖ := by
    calc ‖g1‖ = ‖(g1 - c • g0) + c • g0‖ := by congr 1; abel
      _ ≤ ‖g1 - c • g0‖ + ‖c • g0‖ := norm_add_le _ _
  rw [norm_smul, Real.norm_eq_abs] at htri
  have hfactor : |c| + r = rho F_w L α := by
    have hr0 : 0 ≤ r := by simp only [r]; nlinarith
    rw [abs_add_nonneg_eq_max c r hr0]
    have h1 : c + r = 1 - α * F_w := by simp only [c, r]; ring
    have h2 : c - r = 1 - α * L := by simp only [c, r]; ring
    rw [h1, h2]
    rfl
  calc ‖g1‖ ≤ r * ‖g0‖ + |c| * ‖g0‖ := by linarith
    _ = (|c| + r) * ‖g0‖ := by ring
    _ = rho F_w L α * ‖g0‖ := by rw [hfactor]

/-- **Lemma 1 (End-to-End Strongly Convex Smooth Form):**
For any `F_w`-strongly convex, `L`-smooth differentiable function `f : E → ℝ` (`0 < F_w ≤ L`)
with gradient `g`, `‖g (x - α • g x)‖ ≤ max |1 - α F_w| |1 - α L| * ‖g x‖` for all `α > 0`. -/
def lemma1_grad_contraction_stmt : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (F_w L α : ℝ),
    0 < F_w → F_w ≤ L → 0 < α →
    (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) →
    (∀ x y, f x + ⟪g x, y - x⟫ + (F_w / 2) * ‖y - x‖ ^ 2 ≤ f y) →
    (∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) →
    ∀ x, ‖g (x - α • g x)‖ ≤ rho F_w L α * ‖g x‖

theorem lemma1_grad_contraction : lemma1_grad_contraction_stmt := by
  intro E _ _ f g F_w L α hFw hFL hα hf hsc hL
  exact lemma1_grad_contraction_of_cocoercive g F_w L α hFw hFL hα
    (nesterov_cocoercivity f g F_w L hFw hFL hf hsc hL)

/-- Dual iterate contraction from co-coercivity (used for Theorem 1(c)):
`‖(x - α • g x) - (y - α • g y)‖ ≤ rho F_w L α * ‖x - y‖` for all `α > 0`. -/
lemma iterate_contraction_of_cocoercive
    (g : E → E) (F_w L α : ℝ) (hFw : 0 < F_w) (hFL : F_w ≤ L) (hα : 0 < α)
    (hc : ∀ x y, (F_w * L / (F_w + L)) * ‖x - y‖ ^ 2 + (1 / (F_w + L)) * ‖g x - g y‖ ^ 2 ≤
      ⟪g x - g y, x - y⟫)
    (x y : E) :
    ‖(x - α • g x) - (y - α • g y)‖ ≤ rho F_w L α * ‖x - y‖ := by
  have hsum_pos : 0 < F_w + L := by linarith
  let u : E := x - y
  let v : E := g x - g y
  have hco := hc x y
  have hmul : F_w * L * ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ (F_w + L) * ⟪v, u⟫ := by
    have := mul_le_mul_of_nonneg_left hco (le_of_lt hsum_pos)
    have hsimp : (F_w + L) * ((F_w * L / (F_w + L)) * ‖u‖ ^ 2 + (1 / (F_w + L)) * ‖v‖ ^ 2) =
        F_w * L * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      field_simp
    linarith
  -- From co-coercivity + Cauchy-Schwarz: F_w * ‖u‖ ≤ ‖v‖ ≤ L * ‖u‖.
  have hprod : 0 ≤ (L * ‖u‖ - ‖v‖) * (‖v‖ - F_w * ‖u‖) := by
    have hcs : ⟪v, u⟫ ≤ ‖v‖ * ‖u‖ := real_inner_le_norm v u
    nlinarith
  have hv_ge : F_w * ‖u‖ ≤ ‖v‖ := by
    by_contra hlt
    push_neg at hlt
    have h1 : ‖v‖ - F_w * ‖u‖ < 0 := by linarith
    have h2 : 0 < L * ‖u‖ - ‖v‖ := by nlinarith [norm_nonneg u]
    nlinarith
  have hv_le : ‖v‖ ≤ L * ‖u‖ := by
    by_contra hlt
    push_neg at hlt
    have h1 : L * ‖u‖ - ‖v‖ < 0 := by linarith
    have h2 : 0 < ‖v‖ - F_w * ‖u‖ := by nlinarith [norm_nonneg u]
    nlinarith
  have hdiff : (x - α • g x) - (y - α • g y) = u - α • v := by
    simp only [u, v, smul_sub]
    abel
  rw [hdiff]
  have hexp : ‖u - α • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * α * ⟪v, u⟫ + α ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm u v, norm_smul, Real.norm_eq_abs,
      abs_of_pos hα]
    ring
  have hrho_nonneg : 0 ≤ rho F_w L α := le_trans (abs_nonneg _) (le_max_left _ _)
  suffices hsq : ‖u - α • v‖ ^ 2 ≤ (rho F_w L α * ‖u‖) ^ 2 by
    nlinarith [norm_nonneg (u - α • v), mul_nonneg hrho_nonneg (norm_nonneg u)]
  rcases le_or_gt α (2 / (F_w + L)) with hle | hgt
  · have hbound : ‖u - α • v‖ ^ 2 ≤ (1 - α * F_w) ^ 2 * ‖u‖ ^ 2 := by
      have hα_le : α * (F_w + L) ≤ 2 := (le_div_iff₀ hsum_pos).mp hle
      have hsqv : F_w ^ 2 * ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        calc F_w ^ 2 * ‖u‖ ^ 2 = (F_w * ‖u‖) ^ 2 := by ring
          _ ≤ ‖v‖ ^ 2 := sq_le_sq' (by nlinarith [norm_nonneg u, norm_nonneg v]) hv_ge
      have ht1 : 0 ≤ 2 * α * ((F_w + L) * ⟪v, u⟫ - F_w * L * ‖u‖ ^ 2 - ‖v‖ ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      have ht2 : 0 ≤ α * (2 - α * (F_w + L)) * (‖v‖ ^ 2 - F_w ^ 2 * ‖u‖ ^ 2) :=
        mul_nonneg (mul_nonneg (le_of_lt hα) (by linarith)) (by linarith)
      have hid : (F_w + L) * ((1 - α * F_w) ^ 2 * ‖u‖ ^ 2 - ‖u - α • v‖ ^ 2) =
          2 * α * ((F_w + L) * ⟪v, u⟫ - F_w * L * ‖u‖ ^ 2 - ‖v‖ ^ 2) +
          α * (2 - α * (F_w + L)) * (‖v‖ ^ 2 - F_w ^ 2 * ‖u‖ ^ 2) := by
        rw [hexp]; ring
      nlinarith
    have hle_rho : |1 - α * F_w| ≤ rho F_w L α := le_max_left _ _
    have hsq_le : (1 - α * F_w) ^ 2 ≤ rho F_w L α ^ 2 := by
      rw [← sq_abs (1 - α * F_w)]
      exact sq_le_sq' (by linarith [abs_nonneg (1 - α * F_w)]) hle_rho
    exact le_trans hbound (by
      calc (1 - α * F_w) ^ 2 * ‖u‖ ^ 2 ≤ rho F_w L α ^ 2 * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
        _ = (rho F_w L α * ‖u‖) ^ 2 := by ring)
  · have hbound : ‖u - α • v‖ ^ 2 ≤ (α * L - 1) ^ 2 * ‖u‖ ^ 2 := by
      have hα_gt : 2 < α * (F_w + L) := (div_lt_iff₀ hsum_pos).mp hgt
      have hsqv : ‖v‖ ^ 2 ≤ L ^ 2 * ‖u‖ ^ 2 := by
        calc ‖v‖ ^ 2 ≤ (L * ‖u‖) ^ 2 := sq_le_sq' (by nlinarith [norm_nonneg u, norm_nonneg v]) hv_le
          _ = L ^ 2 * ‖u‖ ^ 2 := by ring
      have ht1 : 0 ≤ 2 * α * ((F_w + L) * ⟪v, u⟫ - F_w * L * ‖u‖ ^ 2 - ‖v‖ ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      have ht2 : 0 ≤ α * (α * (F_w + L) - 2) * (L ^ 2 * ‖u‖ ^ 2 - ‖v‖ ^ 2) :=
        mul_nonneg (mul_nonneg (le_of_lt hα) (by linarith)) (by linarith)
      have hid : (F_w + L) * ((α * L - 1) ^ 2 * ‖u‖ ^ 2 - ‖u - α • v‖ ^ 2) =
          2 * α * ((F_w + L) * ⟪v, u⟫ - F_w * L * ‖u‖ ^ 2 - ‖v‖ ^ 2) +
          α * (α * (F_w + L) - 2) * (L ^ 2 * ‖u‖ ^ 2 - ‖v‖ ^ 2) := by
        rw [hexp]; ring
      nlinarith
    have hle_rho : |1 - α * L| ≤ rho F_w L α := le_max_right _ _
    have hsq_le : (α * L - 1) ^ 2 ≤ rho F_w L α ^ 2 := by
      have : (α * L - 1) ^ 2 = |1 - α * L| ^ 2 := by rw [sq_abs]; ring
      rw [this]
      exact sq_le_sq' (by linarith [abs_nonneg (1 - α * L)]) hle_rho
    exact le_trans hbound (by
      calc (α * L - 1) ^ 2 * ‖u‖ ^ 2 ≤ rho F_w L α ^ 2 * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
        _ = (rho F_w L α * ‖u‖) ^ 2 := by ring)

end HilbertCalculus

/-! ## Section 3: Theorem 1 — Unconditional Monotonic Euclidean Residual Descent (Open Question I) -/

section Theorem1

/-- One inner gradient-descent step on `w ↦ H(θ, w)` with fixed target `θ`. -/
def gdStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradW : E → E → E) (α : ℝ) (θ w : E) : E :=
  w - α • gradW θ w

/-- `K` inner gradient-descent steps on `w ↦ H(θ, w)` starting from `w`. -/
def gdIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradW : E → E → E) (α : ℝ) (θ : E) (K : ℕ) (w : E) : E :=
  (gdStep gradW α θ)^[K] w

/-- Exact sharp contraction rate `τ_K(α)` of Theorem 1(b)–(c). -/
noncomputable def tau (K : ℕ) (F_w L F_θ α : ℝ) : ℝ :=
  if α ≤ 2 / (L + F_w) then
    (1 - α * F_w) ^ K + (F_θ / F_w) * (1 - (1 - α * F_w) ^ K)
  else
    (α * L - 1) ^ K + (α * F_θ / (2 - α * L)) * (1 - (α * L - 1) ^ K)

lemma rho_lt_one_and_tau_eq (K : ℕ) (hK : 1 ≤ K) (F_w L F_θ α : ℝ)
    (hFw : 0 < F_w) (hFL : F_w ≤ L) (hFθ : 0 ≤ F_θ) (hη : F_θ < F_w)
    (hα0 : 0 < α) (hα_hi : α < 2 / (L + F_θ)) :
    0 ≤ rho F_w L α ∧ rho F_w L α < 1 ∧
      rho F_w L α ^ K + α * F_θ * (∑ k ∈ Finset.range K, rho F_w L α ^ k) =
        tau K F_w L F_θ α ∧
      tau K F_w L F_θ α < 1 := by
  have hsum_pos : 0 < L + F_w := by linarith
  have hsumθ_pos : 0 < L + F_θ := by linarith
  have hα_mul_θ : α * (L + F_θ) < 2 := (lt_div_iff₀ hsumθ_pos).mp hα_hi
  rcases le_or_gt α (2 / (L + F_w)) with hle | hgt
  · have hα_mul_w : α * (L + F_w) ≤ 2 := (le_div_iff₀ hsum_pos).mp hle
    have h1 : 0 ≤ 1 - α * F_w := by nlinarith
    have hrho_eq : rho F_w L α = 1 - α * F_w := by
      unfold rho
      rw [abs_of_nonneg h1]
      exact max_eq_left (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    have hrho_lt : rho F_w L α < 1 := by rw [hrho_eq]; nlinarith
    have hrho_nonneg : 0 ≤ rho F_w L α := by rw [hrho_eq]; exact h1
    have hgeom : (1 - rho F_w L α) * (∑ k ∈ Finset.range K, rho F_w L α ^ k) =
        1 - rho F_w L α ^ K := by
      have := geom_sum_mul (rho F_w L α) K
      linarith
    have h1mr : 1 - rho F_w L α = α * F_w := by rw [hrho_eq]; ring
    have hsum_val : α * F_θ * (∑ k ∈ Finset.range K, rho F_w L α ^ k) =
        (F_θ / F_w) * (1 - (1 - α * F_w) ^ K) := by
      have hαFw_ne : α * F_w ≠ 0 := by positivity
      have hsum_eq : ∑ k ∈ Finset.range K, rho F_w L α ^ k =
          (1 - (1 - α * F_w) ^ K) / (α * F_w) := by
        rw [eq_div_iff hαFw_ne]
        rw [← hrho_eq, ← h1mr, mul_comm]
        exact hgeom
      rw [hsum_eq]
      field_simp
    have htau_eq : tau K F_w L F_θ α =
        (1 - α * F_w) ^ K + (F_θ / F_w) * (1 - (1 - α * F_w) ^ K) := by
      simp [tau, hle]
    have hpow_lt : (1 - α * F_w) ^ K < 1 := by
      have h1lt : 1 - α * F_w < 1 := by nlinarith
      exact pow_lt_one₀ h1 h1lt (by omega)
    have hη_lt : F_θ / F_w < 1 := (div_lt_one hFw).mpr hη
    have htau_lt : tau K F_w L F_θ α < 1 := by
      rw [htau_eq]
      nlinarith
    exact ⟨hrho_nonneg, hrho_lt, by rw [htau_eq, hrho_eq, ← hrho_eq, hsum_val, hrho_eq], htau_lt⟩
  · have hα_mul_w : 2 < α * (L + F_w) := (div_lt_iff₀ hsum_pos).mp hgt
    have h1 : 0 < α * L - 1 := by nlinarith
    have h2 : α * L < 2 := by nlinarith
    have hrho_eq : rho F_w L α = α * L - 1 := by
      unfold rho
      have habsL : |1 - α * L| = α * L - 1 := by
        rw [abs_of_neg (by linarith)]
        ring
      rw [habsL]
      exact max_eq_right (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    have hrho_lt : rho F_w L α < 1 := by rw [hrho_eq]; linarith
    have hrho_nonneg : 0 ≤ rho F_w L α := by rw [hrho_eq]; linarith
    have hgeom : (1 - rho F_w L α) * (∑ k ∈ Finset.range K, rho F_w L α ^ k) =
        1 - rho F_w L α ^ K := by
      have := geom_sum_mul (rho F_w L α) K
      linarith
    have h1mr : 1 - rho F_w L α = 2 - α * L := by rw [hrho_eq]; ring
    have h2m_pos : 0 < 2 - α * L := by linarith
    have hsum_val : α * F_θ * (∑ k ∈ Finset.range K, rho F_w L α ^ k) =
        (α * F_θ / (2 - α * L)) * (1 - (α * L - 1) ^ K) := by
      have hsum_eq : ∑ k ∈ Finset.range K, rho F_w L α ^ k =
          (1 - (α * L - 1) ^ K) / (2 - α * L) := by
        rw [eq_div_iff (ne_of_gt h2m_pos)]
        rw [← hrho_eq, ← h1mr, mul_comm]
        exact hgeom
      rw [hsum_eq]
      ring
    have htau_eq : tau K F_w L F_θ α =
        (α * L - 1) ^ K + (α * F_θ / (2 - α * L)) * (1 - (α * L - 1) ^ K) := by
      simp [tau, not_le.mpr hgt]
    have hpow_lt : (α * L - 1) ^ K < 1 :=
      pow_lt_one₀ (le_of_lt h1) (by linarith) (by omega)
    have hcoef_lt : α * F_θ / (2 - α * L) < 1 := by
      rw [div_lt_one h2m_pos]
      linarith
    have htau_lt : tau K F_w L F_θ α < 1 := by
      rw [htau_eq]
      nlinarith
    exact ⟨hrho_nonneg, hrho_lt, by rw [htau_eq, hrho_eq, ← hrho_eq, hsum_val, hrho_eq], htau_lt⟩

/-- **Theorem 1(a) (Algorithm 1, `K = ∞`):** Under Assumptions I–II with `η = F_θ / F_w < 1`
(no `L`-smoothness required), exact minimization `gradW θ_t θ_next = 0` gives unconditional
monotonic Euclidean residual contraction at rate `η = F_θ / F_w < 1`. -/
def theorem1a_alg1_residual_descent_stmt : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradW : E → E → E) (F_w F_θ : ℝ),
    0 < F_w → 0 ≤ F_θ → F_θ < F_w →
    (∀ θ₁ θ₂ w, ‖gradW θ₁ w - gradW θ₂ w‖ ≤ F_θ * ‖θ₁ - θ₂‖) →
    (∀ θ w₁ w₂, F_w * ‖w₁ - w₂‖ ^ 2 ≤ ⟪gradW θ w₁ - gradW θ w₂, w₁ - w₂⟫) →
    ∀ θ_t θ_next, gradW θ_t θ_next = 0 →
      ‖gradW θ_next θ_next‖ ≤ (F_θ / F_w) * ‖gradW θ_t θ_t‖ ∧
      ‖gradW θ_next θ_next‖ ≤ ‖gradW θ_t θ_t‖

theorem theorem1a_alg1_residual_descent : theorem1a_alg1_residual_descent_stmt := by
  intro E _ _ gradW F_w F_θ hFw hFθ hη hLip hSC θ_t θ_next hopt
  have h1 : ‖gradW θ_next θ_next‖ ≤ F_θ * ‖θ_next - θ_t‖ := by
    have h := hLip θ_next θ_t θ_next
    rwa [hopt, sub_zero] at h
  have h2 : F_w * ‖θ_next - θ_t‖ ≤ ‖gradW θ_t θ_t‖ := by
    have hsc := hSC θ_t θ_next θ_t
    rw [hopt, zero_sub, inner_neg_left] at hsc
    have hcs : -⟪gradW θ_t θ_t, θ_next - θ_t⟫ ≤ ‖gradW θ_t θ_t‖ * ‖θ_next - θ_t‖ := by
      have := real_inner_le_norm (-gradW θ_t θ_t) (θ_next - θ_t)
      rwa [inner_neg_left, norm_neg] at this
    have hsq : F_w * ‖θ_next - θ_t‖ ^ 2 ≤ ‖gradW θ_t θ_t‖ * ‖θ_next - θ_t‖ := le_trans hsc hcs
    by_cases h0 : ‖θ_next - θ_t‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖θ_next - θ_t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hstep : ‖θ_next - θ_t‖ ≤ ‖gradW θ_t θ_t‖ / F_w :=
    (le_div_iff₀ hFw).mpr (by linarith)
  have hrate : ‖gradW θ_next θ_next‖ ≤ (F_θ / F_w) * ‖gradW θ_t θ_t‖ := by
    calc ‖gradW θ_next θ_next‖ ≤ F_θ * ‖θ_next - θ_t‖ := h1
      _ ≤ F_θ * (‖gradW θ_t θ_t‖ / F_w) := mul_le_mul_of_nonneg_left hstep hFθ
      _ = (F_θ / F_w) * ‖gradW θ_t θ_t‖ := by ring
  have hη_lt : F_θ / F_w < 1 := (div_lt_one hFw).mpr hη
  have hmono : ‖gradW θ_next θ_next‖ ≤ ‖gradW θ_t θ_t‖ := by
    nlinarith [norm_nonneg (gradW θ_t θ_t)]
  exact ⟨hrate, hmono⟩

/-- **Theorem 1(b) (Algorithm 2, `K ≥ 1`):** Under Assumptions I–III with `η = F_θ / F_w < 1`,
for every `K ≥ 1` and every step size `α ∈ (0, 2 / (L + F_θ))`, `K`-step gradient TD satisfies
unconditional monotonic Euclidean residual contraction at sharp rate `τ_K(α) < 1`. -/
def theorem1b_alg2_residual_descent_stmt : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E → E → ℝ) (gradW : E → E → E) (F_w L F_θ α : ℝ) (K : ℕ),
    1 ≤ K → 0 < F_w → F_w ≤ L → 0 ≤ F_θ → F_θ < F_w →
    0 < α → α < 2 / (L + F_θ) →
    (∀ θ₁ θ₂ w, ‖gradW θ₁ w - gradW θ₂ w‖ ≤ F_θ * ‖θ₁ - θ₂‖) →
    (∀ θ z, HasFDerivAt (H θ) (innerSL ℝ (gradW θ z)) z) →
    (∀ θ w₁ w₂, H θ w₁ + ⟪gradW θ w₁, w₂ - w₁⟫ + (F_w / 2) * ‖w₂ - w₁‖ ^ 2 ≤ H θ w₂) →
    (∀ θ w₁ w₂, ‖gradW θ w₁ - gradW θ w₂‖ ≤ L * ‖w₁ - w₂‖) →
    ∀ θ,
      tau K F_w L F_θ α < 1 ∧
      ‖gradW (gdIter gradW α θ K θ) (gdIter gradW α θ K θ)‖ ≤
        tau K F_w L F_θ α * ‖gradW θ θ‖ ∧
      ‖gradW (gdIter gradW α θ K θ) (gdIter gradW α θ K θ)‖ ≤ ‖gradW θ θ‖

theorem theorem1b_alg2_residual_descent : theorem1b_alg2_residual_descent_stmt := by
  intro E _ _ H gradW F_w L F_θ α K hK hFw hFL hFθ hη hα0 hα_hi hLip hf hsc hL θ
  have ⟨hrho_nonneg, _, hsum_tau, htau_lt⟩ :=
    rho_lt_one_and_tau_eq K hK F_w L F_θ α hFw hFL hFθ hη hα0 hα_hi
  -- Inner gradient contraction along `k ↦ gdIter gradW α θ k θ`
  have hinner_grad : ∀ k : ℕ, ‖gradW θ (gdIter gradW α θ k θ)‖ ≤
      rho F_w L α ^ k * ‖gradW θ θ‖ := by
    intro k
    induction k with
    | zero => simp [gdIter]
    | succ k ih =>
      have hiter : gdIter gradW α θ (k + 1) θ =
          gdIter gradW α θ k θ - α • gradW θ (gdIter gradW α θ k θ) := by
        simp [gdIter, gdStep, Function.iterate_succ_apply']
      rw [hiter]
      have hstep := lemma1_grad_contraction (H θ) (gradW θ) F_w L α hFw hFL hα0
        (hf θ) (hsc θ) (hL θ) (gdIter gradW α θ k θ)
      calc ‖gradW θ (gdIter gradW α θ k θ - α • gradW θ (gdIter gradW α θ k θ))‖
          ≤ rho F_w L α * ‖gradW θ (gdIter gradW α θ k θ)‖ := hstep
        _ ≤ rho F_w L α * (rho F_w L α ^ k * ‖gradW θ θ‖) :=
            mul_le_mul_of_nonneg_left ih hrho_nonneg
        _ = rho F_w L α ^ (k + 1) * ‖gradW θ θ‖ := by rw [pow_succ']; ring
  -- Path length bound over `K` inner steps
  have hpath : ∀ k : ℕ, ‖gdIter gradW α θ k θ - θ‖ ≤
      α * (∑ j ∈ Finset.range k, rho F_w L α ^ j) * ‖gradW θ θ‖ := by
    intro k
    induction k with
    | zero => simp [gdIter]
    | succ k ih =>
      have hiter : gdIter gradW α θ (k + 1) θ - θ =
          (gdIter gradW α θ k θ - θ) - α • gradW θ (gdIter gradW α θ k θ) := by
        simp [gdIter, gdStep, Function.iterate_succ_apply']
        abel
      rw [hiter, Finset.sum_range_succ]
      have htri : ‖(gdIter gradW α θ k θ - θ) - α • gradW θ (gdIter gradW α θ k θ)‖ ≤
          ‖gdIter gradW α θ k θ - θ‖ + ‖α • gradW θ (gdIter gradW α θ k θ)‖ :=
        norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα0] at htri
      have hk := hinner_grad k
      calc ‖(gdIter gradW α θ k θ - θ) - α • gradW θ (gdIter gradW α θ k θ)‖
          ≤ α * (∑ j ∈ Finset.range k, rho F_w L α ^ j) * ‖gradW θ θ‖ +
            α * (rho F_w L α ^ k * ‖gradW θ θ‖) := by
              nlinarith [mul_le_mul_of_nonneg_left hk (le_of_lt hα0)]
        _ = α * ((∑ j ∈ Finset.range k, rho F_w L α ^ j) + rho F_w L α ^ k) * ‖gradW θ θ‖ := by
              ring
  let θ_next : E := gdIter gradW α θ K θ
  have hrate : ‖gradW θ_next θ_next‖ ≤ tau K F_w L F_θ α * ‖gradW θ θ‖ := by
    calc ‖gradW θ_next θ_next‖
        = ‖gradW θ θ_next + (gradW θ_next θ_next - gradW θ θ_next)‖ := by congr 1; abel
      _ ≤ ‖gradW θ θ_next‖ + ‖gradW θ_next θ_next - gradW θ θ_next‖ := norm_add_le _ _
      _ ≤ rho F_w L α ^ K * ‖gradW θ θ‖ + F_θ * ‖θ_next - θ‖ := by
            linarith [hinner_grad K, hLip θ_next θ θ_next]
      _ ≤ rho F_w L α ^ K * ‖gradW θ θ‖ +
          F_θ * (α * (∑ j ∈ Finset.range K, rho F_w L α ^ j) * ‖gradW θ θ‖) := by
            linarith [mul_le_mul_of_nonneg_left (hpath K) hFθ]
      _ = (rho F_w L α ^ K + α * F_θ * (∑ j ∈ Finset.range K, rho F_w L α ^ j)) *
          ‖gradW θ θ‖ := by ring
      _ = tau K F_w L F_θ α * ‖gradW θ θ‖ := by rw [hsum_tau]
  have hmono : ‖gradW θ_next θ_next‖ ≤ ‖gradW θ θ‖ := by
    nlinarith [norm_nonneg (gradW θ θ)]
  exact ⟨htau_lt, hrate, hmono⟩

/-- **Theorem 1(b) Strict Tightening over Asadi et al.'s Proposition 5:**
At `α = 1 / L`, `σ_K^2 - τ_K(1/L)^2 = (1 - κ)^K (1 - (1 - κ)^K) (1 - η)^2`,
and `τ_K(1/L) < σ_K < 1` strictly whenever `K ≥ 1` and `0 ≤ F_θ < F_w < L`. -/
def theorem1b_strict_tightening_prop5_stmt : Prop :=
  ∀ (K : ℕ) (F_w L F_θ : ℝ),
    1 ≤ K → 0 < F_w → F_w < L → 0 ≤ F_θ → F_θ < F_w →
    let κ : ℝ := F_w / L
    let η : ℝ := F_θ / F_w
    let σ_K : ℝ := Real.sqrt ((1 - κ) ^ K * (1 - η ^ 2) + η ^ 2)
    σ_K ^ 2 - (tau K F_w L F_θ (1 / L)) ^ 2 =
      (1 - κ) ^ K * (1 - (1 - κ) ^ K) * (1 - η) ^ 2 ∧
    tau K F_w L F_θ (1 / L) < σ_K ∧ σ_K < 1

theorem theorem1b_strict_tightening_prop5 : theorem1b_strict_tightening_prop5_stmt := by
  intro K F_w L F_θ hK hFw hFL hFθ hη
  dsimp only
  have hL : 0 < L := by linarith
  have hκ_pos : 0 < F_w / L := div_pos hFw hL
  have hκ_lt1 : F_w / L < 1 := (div_lt_one hL).mpr hFL
  have hη_nonneg : 0 ≤ F_θ / F_w := div_nonneg hFθ (le_of_lt hFw)
  have hη_lt1 : F_θ / F_w < 1 := (div_lt_one hFw).mpr hη
  have h1mκ_pos : 0 < 1 - F_w / L := by linarith
  have h1mκ_lt1 : 1 - F_w / L < 1 := by linarith
  have hs_pos : 0 < (1 - F_w / L) ^ K := pow_pos h1mκ_pos K
  have hs_lt1 : (1 - F_w / L) ^ K < 1 := pow_lt_one₀ (le_of_lt h1mκ_pos) h1mκ_lt1 (by omega)
  have hrad_nonneg : 0 ≤ (1 - F_w / L) ^ K * (1 - (F_θ / F_w) ^ 2) + (F_θ / F_w) ^ 2 := by
    have : 0 ≤ 1 - (F_θ / F_w) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (F_θ / F_w)]
  have hle_win : 1 / L ≤ 2 / (L + F_w) := by
    rw [div_le_div_iff₀ hL (by linarith)]
    linarith
  have htau_simp : tau K F_w L F_θ (1 / L) =
      (1 - F_w / L) ^ K + (F_θ / F_w) * (1 - (1 - F_w / L) ^ K) := by
    unfold tau
    rw [if_pos hle_win]
    ring
  have hsq : Real.sqrt ((1 - F_w / L) ^ K * (1 - (F_θ / F_w) ^ 2) + (F_θ / F_w) ^ 2) ^ 2 =
      (1 - F_w / L) ^ K * (1 - (F_θ / F_w) ^ 2) + (F_θ / F_w) ^ 2 :=
    Real.sq_sqrt hrad_nonneg
  have hgap : Real.sqrt ((1 - F_w / L) ^ K * (1 - (F_θ / F_w) ^ 2) + (F_θ / F_w) ^ 2) ^ 2 -
      (tau K F_w L F_θ (1 / L)) ^ 2 =
      (1 - F_w / L) ^ K * (1 - (1 - F_w / L) ^ K) * (1 - F_θ / F_w) ^ 2 := by
    rw [hsq, htau_simp]
    ring
  have hgap_pos : 0 < (1 - F_w / L) ^ K * (1 - (1 - F_w / L) ^ K) * (1 - F_θ / F_w) ^ 2 := by
    have h1 : 0 < 1 - (1 - F_w / L) ^ K := by linarith
    have h2 : 0 < (1 - F_θ / F_w) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  have htau_nonneg : 0 ≤ tau K F_w L F_θ (1 / L) := by
    rw [htau_simp]
    nlinarith
  have hσ_nonneg : 0 ≤ Real.sqrt ((1 - F_w / L) ^ K * (1 - (F_θ / F_w) ^ 2) + (F_θ / F_w) ^ 2) :=
    Real.sqrt_nonneg _
  have htau_lt_σ : tau K F_w L F_θ (1 / L) <
      Real.sqrt ((1 - F_w / L) ^ K * (1 - (F_θ / F_w) ^ 2) + (F_θ / F_w) ^ 2) := by
    nlinarith
  have hσ_lt1 : Real.sqrt ((1 - F_w / L) ^ K * (1 - (F_θ / F_w) ^ 2) + (F_θ / F_w) ^ 2) < 1 := by
    have hrad_lt1 : (1 - F_w / L) ^ K * (1 - (F_θ / F_w) ^ 2) + (F_θ / F_w) ^ 2 < 1 := by
      have : 0 < 1 - (F_θ / F_w) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  exact ⟨hgap, htau_lt_σ, hσ_lt1⟩

/-- **Theorem 1(c) (Sharpened Parameter Contraction):** Under Assumptions I–III with
`η = F_θ / F_w < 1`, for any TD fixed point `θ_star` (`gradW θ_star θ_star = 0`), any `K ≥ 1`,
and any `α ∈ (0, 2 / (L + F_θ))`, `‖θ^{t+1} - θ*‖ ≤ τ_K(α) ‖θ^t - θ*‖`. -/
def theorem1c_param_contraction_stmt : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E → E → ℝ) (gradW : E → E → E) (F_w L F_θ α : ℝ) (K : ℕ),
    1 ≤ K → 0 < F_w → F_w ≤ L → 0 ≤ F_θ → F_θ < F_w →
    0 < α → α < 2 / (L + F_θ) →
    (∀ θ₁ θ₂ w, ‖gradW θ₁ w - gradW θ₂ w‖ ≤ F_θ * ‖θ₁ - θ₂‖) →
    (∀ θ z, HasFDerivAt (H θ) (innerSL ℝ (gradW θ z)) z) →
    (∀ θ w₁ w₂, H θ w₁ + ⟪gradW θ w₁, w₂ - w₁⟫ + (F_w / 2) * ‖w₂ - w₁‖ ^ 2 ≤ H θ w₂) →
    (∀ θ w₁ w₂, ‖gradW θ w₁ - gradW θ w₂‖ ≤ L * ‖w₁ - w₂‖) →
    ∀ θ θ_star, gradW θ_star θ_star = 0 →
      ‖gdIter gradW α θ K θ - θ_star‖ ≤ tau K F_w L F_θ α * ‖θ - θ_star‖

theorem theorem1c_param_contraction : theorem1c_param_contraction_stmt := by
  intro E _ _ H gradW F_w L F_θ α K hK hFw hFL hFθ hη hα0 hα_hi hLip hf hsc hL θ θ_star hfix
  have ⟨hrho_nonneg, _, hsum_tau, _⟩ :=
    rho_lt_one_and_tau_eq K hK F_w L F_θ α hFw hFL hFθ hη hα0 hα_hi
  have hco_star := nesterov_cocoercivity (H θ_star) (gradW θ_star) F_w L hFw hFL
    (hf θ_star) (hsc θ_star) (hL θ_star)
  have hrec : ∀ k : ℕ, ‖gdIter gradW α θ k θ - θ_star‖ ≤
      (rho F_w L α ^ k + α * F_θ * (∑ j ∈ Finset.range k, rho F_w L α ^ j)) * ‖θ - θ_star‖ := by
    intro k
    induction k with
    | zero => simp [gdIter]
    | succ k ih =>
      let wk : E := gdIter gradW α θ k θ
      have hstep_eq : gdIter gradW α θ (k + 1) θ - θ_star =
          ((wk - α • gradW θ_star wk) - (θ_star - α • gradW θ_star θ_star)) -
          α • (gradW θ wk - gradW θ_star wk) := by
        simp only [wk, gdIter, gdStep, Function.iterate_succ_apply', hfix, smul_zero, sub_zero,
          smul_sub]
        abel
      have htri : ‖gdIter gradW α θ (k + 1) θ - θ_star‖ ≤
          ‖(wk - α • gradW θ_star wk) - (θ_star - α • gradW θ_star θ_star)‖ +
          ‖α • (gradW θ wk - gradW θ_star wk)‖ := by
        rw [hstep_eq]
        exact norm_sub_le _ _
      have h1 := iterate_contraction_of_cocoercive (gradW θ_star) F_w L α hFw hFL hα0
        hco_star wk θ_star
      have h2 : ‖α • (gradW θ wk - gradW θ_star wk)‖ ≤ α * F_θ * ‖θ - θ_star‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα0]
        calc α * ‖gradW θ wk - gradW θ_star wk‖
            ≤ α * (F_θ * ‖θ - θ_star‖) := mul_le_mul_of_nonneg_left (hLip θ θ_star wk) (le_of_lt hα0)
          _ = α * F_θ * ‖θ - θ_star‖ := by ring
      have hsum_shift :
          rho F_w L α * (∑ j ∈ Finset.range k, rho F_w L α ^ j) + 1 =
          ∑ j ∈ Finset.range (k + 1), rho F_w L α ^ j := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
      calc ‖gdIter gradW α θ (k + 1) θ - θ_star‖
          ≤ rho F_w L α * ‖wk - θ_star‖ + α * F_θ * ‖θ - θ_star‖ := by linarith
        _ ≤ rho F_w L α *
            ((rho F_w L α ^ k + α * F_θ * (∑ j ∈ Finset.range k, rho F_w L α ^ j)) *
              ‖θ - θ_star‖) + α * F_θ * ‖θ - θ_star‖ := by
            linarith [mul_le_mul_of_nonneg_left ih hrho_nonneg]
        _ = (rho F_w L α ^ (k + 1) +
            α * F_θ * (rho F_w L α * (∑ j ∈ Finset.range k, rho F_w L α ^ j) + 1)) *
            ‖θ - θ_star‖ := by rw [pow_succ']; ring
        _ = (rho F_w L α ^ (k + 1) +
            α * F_θ * (∑ j ∈ Finset.range (k + 1), rho F_w L α ^ j)) * ‖θ - θ_star‖ := by
            rw [hsum_shift]
  simpa [hsum_tau] using hrec K

end Theorem1

/-! ## Section 4: Proposition 1 — Exact Non-Normal Similarity Cancellation in Linear TD -/

section Proposition1

/-- **Proposition 1 (Exact Non-Normal Similarity Cancellation in Linear TD):**
For any invertible `A` and invertible `A - B` in `Matrix (Fin n) (Fin n) ℝ`, any `α : ℝ`,
and `P_α := 1 - α • A`:
1. `(A - B) * A⁻¹ * B * (A - B)⁻¹ = B * A⁻¹`, and
2. for all `K : ℕ`, with `M_K := P_α ^ K + (1 - P_α ^ K) * A⁻¹ * B`,
   `(A - B) * M_K * (A - B)⁻¹ = P_α ^ K + B * A⁻¹ * (1 - P_α ^ K)`. -/
def prop1_similarity_cancellation_stmt : Prop :=
  ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (α : ℝ),
    IsUnit A.det → IsUnit (A - B).det →
    let P_α : Matrix (Fin n) (Fin n) ℝ := 1 - α • A
    (A - B) * A⁻¹ * B * (A - B)⁻¹ = B * A⁻¹ ∧
    ∀ K : ℕ,
      let M_K : Matrix (Fin n) (Fin n) ℝ := P_α ^ K + (1 - P_α ^ K) * A⁻¹ * B
      (A - B) * M_K * (A - B)⁻¹ = P_α ^ K + B * A⁻¹ * (1 - P_α ^ K)

theorem prop1_similarity_cancellation : prop1_similarity_cancellation_stmt := by
  intro n A B α hA hAB
  dsimp only
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hAB_inv : (A - B) * (A - B)⁻¹ = 1 := Matrix.mul_nonsing_inv (A - B) hAB
  have hRinf : (A - B) * A⁻¹ * B * (A - B)⁻¹ = B * A⁻¹ := by
    have hkey : (A - B) * A⁻¹ * B = B * A⁻¹ * (A - B) := by
      calc (A - B) * A⁻¹ * B
          = (A * A⁻¹ - B * A⁻¹) * B := by rw [sub_mul]
        _ = (1 - B * A⁻¹) * B := by rw [hAAinv]
        _ = B - B * A⁻¹ * B := by rw [sub_mul, one_mul]
        _ = B * (A⁻¹ * A) - B * A⁻¹ * B := by rw [hAinvA, mul_one]
        _ = B * A⁻¹ * A - B * A⁻¹ * B := by simp only [Matrix.mul_assoc]
        _ = B * A⁻¹ * (A - B) := by rw [mul_sub]
    calc (A - B) * A⁻¹ * B * (A - B)⁻¹
        = B * A⁻¹ * (A - B) * (A - B)⁻¹ := by rw [hkey]
      _ = B * A⁻¹ * ((A - B) * (A - B)⁻¹) := by rw [Matrix.mul_assoc]
      _ = B * A⁻¹ := by rw [hAB_inv, mul_one]
  refine ⟨hRinf, fun K => ?_⟩
  let P_α : Matrix (Fin n) (Fin n) ℝ := 1 - α • A
  have hcommA : Commute A P_α := by
    show A * (1 - α • A) = (1 - α • A) * A
    rw [mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hcommPow : Commute A (P_α ^ K) := hcommA.pow_right K
  have hcommInv : P_α ^ K * A⁻¹ = A⁻¹ * P_α ^ K := by
    calc P_α ^ K * A⁻¹
        = (A⁻¹ * A) * (P_α ^ K * A⁻¹) := by rw [hAinvA, one_mul]
      _ = A⁻¹ * (A * P_α ^ K) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (P_α ^ K * A) * A⁻¹ := by rw [hcommPow.eq]
      _ = A⁻¹ * P_α ^ K * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * P_α ^ K := by rw [hAAinv, mul_one]
  have hMK : P_α ^ K + (1 - P_α ^ K) * A⁻¹ * B =
      A⁻¹ * B + P_α ^ K * A⁻¹ * (A - B) := by
    calc P_α ^ K + (1 - P_α ^ K) * A⁻¹ * B
        = P_α ^ K + (A⁻¹ - P_α ^ K * A⁻¹) * B := by rw [sub_mul, one_mul]
      _ = P_α ^ K + A⁻¹ * B - P_α ^ K * A⁻¹ * B := by rw [sub_mul]; abel
      _ = A⁻¹ * B + (P_α ^ K * (A⁻¹ * A) - P_α ^ K * A⁻¹ * B) := by
            rw [hAinvA, mul_one]; abel
      _ = A⁻¹ * B + (P_α ^ K * A⁻¹ * A - P_α ^ K * A⁻¹ * B) := by
            simp only [Matrix.mul_assoc]
      _ = A⁻¹ * B + P_α ^ K * A⁻¹ * (A - B) := by rw [mul_sub]
  calc (A - B) * (P_α ^ K + (1 - P_α ^ K) * A⁻¹ * B) * (A - B)⁻¹
      = (A - B) * (A⁻¹ * B + P_α ^ K * A⁻¹ * (A - B)) * (A - B)⁻¹ := by rw [hMK]
    _ = ((A - B) * (A⁻¹ * B) + (A - B) * (P_α ^ K * A⁻¹ * (A - B))) * (A - B)⁻¹ := by
          rw [mul_add]
    _ = (A - B) * A⁻¹ * B * (A - B)⁻¹ +
        (A - B) * P_α ^ K * A⁻¹ * ((A - B) * (A - B)⁻¹) := by
          rw [add_mul]; simp only [Matrix.mul_assoc]
    _ = B * A⁻¹ + (A - B) * P_α ^ K * A⁻¹ := by
          rw [hRinf, hAB_inv, mul_one]
    _ = B * A⁻¹ + (A * P_α ^ K * A⁻¹ - B * P_α ^ K * A⁻¹) := by
          rw [sub_mul, sub_mul]
    _ = B * A⁻¹ + (P_α ^ K * (A * A⁻¹) - B * (P_α ^ K * A⁻¹)) := by
          rw [hcommPow.eq]; simp only [Matrix.mul_assoc]
    _ = B * A⁻¹ + (P_α ^ K - B * A⁻¹ * P_α ^ K) := by
          rw [hAAinv, mul_one, hcommInv, Matrix.mul_assoc]
    _ = P_α ^ K + (B * A⁻¹ - B * A⁻¹ * P_α ^ K) := by abel
    _ = P_α ^ K + B * A⁻¹ * (1 - P_α ^ K) := by rw [mul_sub, mul_one]

end Proposition1

/-! ## Section 5: Exact Rational Witnesses (Theorems 2, 3(b), 3(c), 5(c), 5(d)) -/

section ExactWitnesses

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def sqEuclidNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

/-- **Theorem 2 Exact Rational Step-Size Blowup Witness:**
2-state symmetric on-policy MRP with `F_w = L = 1`, `F_θ = 1/2` (`η = 1/2 < 1`),
`2 / (L + F_θ) = 4/3 < 3/2 < 2 = 2 / L`:
at `α = 4/3`, `R_1 = -1` (non-strict monotonicity without convergence);
at `α = 3/2 ∈ (4/3, 2)`, `R_1 = -5/4`, giving geometric residual blowup `|g_1| = (5/4)|g_0|`. -/
def theorem2_stepsize_blowup_witness_stmt : Prop :=
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 2]
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
  let γ : ℝ := 1 / 2
  let M_w : Matrix (Fin 1) (Fin 1) ℝ := Φᵀ * D * Φ
  let M_θ : Matrix (Fin 1) (Fin 1) ℝ := γ • (Φᵀ * D * P * Φ)
  let R1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun α => 1 - α • (M_w - M_θ)
  M_w = !![1] ∧
  M_θ = !![-(1 / 2)] ∧
  (2 : ℝ) / (1 + 1 / 2) = 4 / 3 ∧
  (4 / 3 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 / 1 ∧
  R1 (4 / 3) = !![-1] ∧
  R1 (3 / 2) = !![-(5 / 4)] ∧
  ∀ g₀ : Fin 1 → ℝ, g₀ 0 ≠ 0 →
    |(R1 (3 / 2)).mulVec g₀ 0| = (5 / 4) * |g₀ 0| ∧ |g₀ 0| < |(R1 (3 / 2)).mulVec g₀ 0|

theorem theorem2_stepsize_blowup_witness : theorem2_stepsize_blowup_witness_stmt := by
  dsimp only [theorem2_stepsize_blowup_witness_stmt]
  have hMw : (!![(1 : ℝ); -1]ᵀ * !![(1 / 2 : ℝ), 0; 0, 1 / 2] * !![(1 : ℝ); -1] :
      Matrix (Fin 1) (Fin 1) ℝ) = !![1] := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hMθ : ((1 / 2 : ℝ) • (!![(1 : ℝ); -1]ᵀ * !![(1 / 2 : ℝ), 0; 0, 1 / 2] *
      !![(0 : ℝ), 1; 1, 0] * !![(1 : ℝ); -1]) : Matrix (Fin 1) (Fin 1) ℝ) = !![-(1 / 2)] := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hR_bdy : (1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (4 / 3 : ℝ) • (!![1] - !![-(1 / 2)]) = !![-1] := by
    ext i j; fin_cases i; fin_cases j
    simp; norm_num
  have hR_blow : (1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (3 / 2 : ℝ) • (!![1] - !![-(1 / 2)]) = !![-(5 / 4)] := by
    ext i j; fin_cases i; fin_cases j
    simp; norm_num
  refine ⟨hMw, hMθ, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hMw, hMθ]; exact hR_bdy
  · rw [hMw, hMθ]; exact hR_blow
  · intro g₀ hg₀
    rw [hMw, hMθ, hR_blow]
    have hmul : (!![-(5 / 4 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).mulVec g₀ 0 = -(5 / 4) * g₀ 0 := by
      simp [Matrix.mulVec, dotProduct]
    rw [hmul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    exact ⟨rfl, by linarith [abs_pos.mpr hg₀]⟩

/-- **Theorem 3(b) Exact Rational On-Policy Witnesses (Euclidean–MSPBE Norm Duality):**
1. 2-state reversible on-policy MRP (`γ = 9/10`, `Φ = diag(1, 10)`, `α = 1/50`):
   - `K = 2` fails Euclidean monotonicity (`‖R_2 g₀‖₂² / ‖g₀‖₂² = 50519781 / 50500000 > 1`),
   - `K = ∞` suffers a `9×` Euclidean blowup (`‖R_∞ g₀‖₂² / ‖g₀‖₂² = 81`), while
     contracting every residual in the MSPBE norm `‖·‖_{M_w⁻¹}` by exact factor `9/10`.
2. 3-state cyclic on-policy MRP (`γ = 9/10`, `α = 1/50`):
   - `K = 1` fails MSPBE monotonicity (`‖R_1 g₀‖_{M_w⁻¹}² / ‖g₀‖_{M_w⁻¹}² = 161749 / 142500 > 1`). -/
def theorem3b_onpolicy_k2_kinf_mspbe_witness_stmt : Prop :=
  -- Part 1: 2-state reversible on-policy MRP
  let P2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let D2 : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 2]
  let Φ2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 10]
  let Mw2 : Matrix (Fin 2) (Fin 2) ℝ := Φ2ᵀ * D2 * Φ2
  let Mθ2 : Matrix (Fin 2) (Fin 2) ℝ := (9 / 10 : ℝ) • (Φ2ᵀ * D2 * P2 * Φ2)
  let Mw2_inv : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1 / 50]
  let Pα2 : Matrix (Fin 2) (Fin 2) ℝ := 1 - (1 / 50 : ℝ) • Mw2
  let R2 : Matrix (Fin 2) (Fin 2) ℝ := Pα2 ^ 2 + Mθ2 * Mw2_inv * (1 - Pα2 ^ 2)
  let Rinf : Matrix (Fin 2) (Fin 2) ℝ := Mθ2 * Mw2_inv
  -- Part 2: 3-state cyclic on-policy MRP
  let P3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  let D3 : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 3, 0, 0; 0, 1 / 3, 0; 0, 0, 1 / 3]
  let Φ3 : Matrix (Fin 3) (Fin 2) ℝ := !![1, 5; -1, 5; 0, -10]
  let Mw3_gram : Matrix (Fin 2) (Fin 2) ℝ := Φ3ᵀ * D3 * Φ3
  let Mθ3 : Matrix (Fin 2) (Fin 2) ℝ := (9 / 10 : ℝ) • (Φ3ᵀ * D3 * P3 * Φ3)
  let Mw3_inv : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 2, 0; 0, 1 / 50]
  let R1_3 : Matrix (Fin 2) (Fin 2) ℝ := 1 - (1 / 50 : ℝ) • (Mw3_gram - Mθ3)
  -- Part 1 assertions
  Mw2 * Mw2_inv = 1 ∧
  R2 = !![9801 / 10000, 9 / 100; 1791 / 10000, 0] ∧
  sqEuclidNorm (R2.mulVec ![10, 1]) / sqEuclidNorm ![10, 1] = 50519781 / 50500000 ∧
  (1 : ℝ) < 50519781 / 50500000 ∧
  Rinf = !![0, 9 / 100; 9, 0] ∧
  sqEuclidNorm (Rinf.mulVec ![1, 0]) / sqEuclidNorm ![1, 0] = 81 ∧
  (∀ g : Fin 2 → ℝ,
    dotProduct (Rinf.mulVec g) (Mw2_inv.mulVec (Rinf.mulVec g)) =
      (9 / 10 : ℝ) ^ 2 * dotProduct g (Mw2_inv.mulVec g)) ∧
  -- Part 2 assertions
  Mw3_gram * Mw3_inv = 1 ∧
  dotProduct (R1_3.mulVec ![1, 1]) (Mw3_inv.mulVec (R1_3.mulVec ![1, 1])) /
    dotProduct ![1, 1] (Mw3_inv.mulVec ![1, 1]) = 161749 / 142500 ∧
  (1 : ℝ) < 161749 / 142500

theorem theorem3b_onpolicy_k2_kinf_mspbe_witness : theorem3b_onpolicy_k2_kinf_mspbe_witness_stmt := by
  dsimp only [theorem3b_onpolicy_k2_kinf_mspbe_witness_stmt]
  have hMw2 : (!![(1 : ℝ), 0; 0, 10]ᵀ * !![(1 / 2 : ℝ), 0; 0, 1 / 2] * !![1, 0; 0, 10] :
      Matrix (Fin 2) (Fin 2) ℝ) = !![1 / 2, 0; 0, 50] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hMθ2 : ((9 / 10 : ℝ) • (!![(1 : ℝ), 0; 0, 10]ᵀ * !![(1 / 2 : ℝ), 0; 0, 1 / 2] *
      !![(0 : ℝ), 1; 1, 0] * !![1, 0; 0, 10]) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, 9 / 2; 9 / 2, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMw2_inv : (!![(1 / 2 : ℝ), 0; 0, 50] * !![2, 0; 0, 1 / 50] :
      Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hPα2 : (1 - (1 / 50 : ℝ) • !![(1 / 2 : ℝ), 0; 0, 50] :
      Matrix (Fin 2) (Fin 2) ℝ) = !![99 / 100, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
    norm_num
  have hPα2_sq : (!![(99 / 100 : ℝ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 =
      !![9801 / 10000, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hPα2_sub : (1 - !![(9801 / 10000 : ℝ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![199 / 10000, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
    norm_num
  have hRinf : (!![(0 : ℝ), 9 / 2; 9 / 2, 0] * !![2, 0; 0, 1 / 50] :
      Matrix (Fin 2) (Fin 2) ℝ) = !![0, 9 / 100; 9, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hR2 : ((1 - (1 / 50 : ℝ) • !![(1 / 2 : ℝ), 0; 0, 50]) ^ 2 +
      !![(0 : ℝ), 9 / 2; 9 / 2, 0] * !![2, 0; 0, 1 / 50] *
        (1 - (1 - (1 / 50 : ℝ) • !![(1 / 2 : ℝ), 0; 0, 50]) ^ 2) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![9801 / 10000, 9 / 100; 1791 / 10000, 0] := by
    rw [hPα2, hPα2_sq, hPα2_sub, hRinf]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    norm_num
  have hMw3 : (!![(1 : ℝ), 5; -1, 5; 0, -10]ᵀ *
      !![(1 / 3 : ℝ), 0, 0; 0, 1 / 3, 0; 0, 0, 1 / 3] *
      !![(1 : ℝ), 5; -1, 5; 0, -10] : Matrix (Fin 2) (Fin 2) ℝ) = !![2 / 3, 0; 0, 50] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hMθ3 : ((9 / 10 : ℝ) • (!![(1 : ℝ), 5; -1, 5; 0, -10]ᵀ *
      !![(1 / 3 : ℝ), 0, 0; 0, 1 / 3, 0; 0, 0, 1 / 3] *
      !![(0 : ℝ), 1, 0; 0, 0, 1; 1, 0, 0] *
      !![(1 : ℝ), 5; -1, 5; 0, -10]) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-(3 / 10), 9 / 2; -(9 / 2), -(45 / 2)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hMw3_inv : (!![(2 / 3 : ℝ), 0; 0, 50] * !![3 / 2, 0; 0, 1 / 50] :
      Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hMw2, hMθ2, hMw3, hMθ3]
  refine ⟨hMw2_inv, hR2, ?_, by norm_num, hRinf, ?_, ?_, hMw3_inv, ?_, by norm_num⟩
  · rw [hR2]
    simp [sqEuclidNorm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · rw [hRinf]
    simp [sqEuclidNorm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · intro g
    rw [hRinf]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

/-- **Theorem 3(c) Exact Rational Off-Policy Convergent Tabular TD Witness:**
2-state absorbing tabular MRP (`P = !![0, 1; 0, 1]`, `γ = 4/5`, `Φ = I₂`,
`D = diag(9/10, 1/10)`, `α = 10/9 = 1/L`):
- `M_w⁻¹ M_θ = !![0, 4/5; 0, 4/5]` has exact powers `(M_w⁻¹ M_θ)^(k+1) = !![0, (4/5)^(k+1); 0, (4/5)^(k+1)]`
  and eigenvalues `{0, 4/5}` (`ρ = 4/5 < 1`),
- `R_1 = !![0, 4/5; 0, 44/45]` has exact powers converging geometrically at rate `44/45 < 1`,
- yet at `θ₀ = (40, 50)`, `g₀ = (M_w - M_θ) θ₀ = (0, 1)` and `g₁ = R_1 g₀ = (4/5, 44/45)` give
  `‖g₁‖₂² / ‖g₀‖₂² = 3232 / 2025 > 1`. -/
def theorem3c_offpolicy_tabular_witness_stmt : Prop :=
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![9 / 10, 0; 0, 1 / 10]
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let γ : ℝ := 4 / 5
  let M_w : Matrix (Fin 2) (Fin 2) ℝ := Φᵀ * D * Φ
  let M_θ : Matrix (Fin 2) (Fin 2) ℝ := γ • (Φᵀ * D * P * Φ)
  let α : ℝ := 10 / 9
  let R1 : Matrix (Fin 2) (Fin 2) ℝ := 1 - α • (M_w - M_θ)
  let θ₀ : Fin 2 → ℝ := ![40, 50]
  let g₀ : Fin 2 → ℝ := (M_w - M_θ).mulVec θ₀
  let g₁ : Fin 2 → ℝ := R1.mulVec g₀
  M_w = !![9 / 10, 0; 0, 1 / 10] ∧
  M_θ = !![0, 18 / 25; 0, 2 / 25] ∧
  M_w⁻¹ * M_θ = !![0, 4 / 5; 0, 4 / 5] ∧
  (∀ k : ℕ, (M_w⁻¹ * M_θ) ^ (k + 1) = !![0, (4 / 5 : ℝ) ^ (k + 1); 0, (4 / 5 : ℝ) ^ (k + 1)]) ∧
  R1 = !![0, 4 / 5; 0, 44 / 45] ∧
  (∀ k : ℕ, R1 ^ (k + 1) = !![0, (4 / 5 : ℝ) * (44 / 45 : ℝ) ^ k; 0, (44 / 45 : ℝ) ^ (k + 1)]) ∧
  g₀ = ![0, 1] ∧
  g₁ = ![4 / 5, 44 / 45] ∧
  sqEuclidNorm g₁ / sqEuclidNorm g₀ = 3232 / 2025 ∧
  (1 : ℝ) < 3232 / 2025

theorem theorem3c_offpolicy_tabular_witness : theorem3c_offpolicy_tabular_witness_stmt := by
  dsimp only [theorem3c_offpolicy_tabular_witness_stmt]
  have hMw : ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![9 / 10, 0; 0, 1 / 10] * 1 :
      Matrix (Fin 2) (Fin 2) ℝ) = !![9 / 10, 0; 0, 1 / 10] := by
    simp
  have hMθ : ((4 / 5 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![(9 / 10 : ℝ), 0; 0, 1 / 10] *
      !![(0 : ℝ), 1; 0, 1] * 1) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 18 / 25; 0, 2 / 25] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> norm_num
  have hMw_inv : (!![(9 / 10 : ℝ), 0; 0, 1 / 10])⁻¹ = !![10 / 9, 0; 0, 10] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hFVI : (!![(9 / 10 : ℝ), 0; 0, 1 / 10])⁻¹ * !![0, 18 / 25; 0, 2 / 25] =
      !![0, 4 / 5; 0, 4 / 5] := by
    rw [hMw_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> norm_num
  have hR1 : (1 - (10 / 9 : ℝ) • (!![(9 / 10 : ℝ), 0; 0, 1 / 10] -
      !![0, 18 / 25; 0, 2 / 25]) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 4 / 5; 0, 44 / 45] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> norm_num
  have hFVI_pow : ∀ k : ℕ, (!![(0 : ℝ), 4 / 5; 0, 4 / 5]) ^ (k + 1) =
      !![0, (4 / 5 : ℝ) ^ (k + 1); 0, (4 / 5 : ℝ) ^ (k + 1)] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  have hR1_pow : ∀ k : ℕ, (!![(0 : ℝ), 4 / 5; 0, 44 / 45]) ^ (k + 1) =
      !![0, (4 / 5 : ℝ) * (44 / 45 : ℝ) ^ k; 0, (44 / 45 : ℝ) ^ (k + 1)] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      ring
  have hg0 : (!![(9 / 10 : ℝ), 0; 0, 1 / 10] - !![0, 18 / 25; 0, 2 / 25]).mulVec ![40, 50] =
      ![0, 1] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hg1 : (!![(0 : ℝ), 4 / 5; 0, 44 / 45]).mulVec ![0, 1] = ![4 / 5, 44 / 45] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hMw, hMθ, hFVI, hR1, hg0, hg1]
  refine ⟨rfl, rfl, rfl, hFVI_pow, rfl, hR1_pow, rfl, rfl, ?_, by norm_num⟩
  simp [sqEuclidNorm, Fin.sum_univ_two]
  norm_num

/-- **Theorem 5(c) Exact `2 × 2` Numerical-Radius vs. Operator-Norm Separation Witness (`d = 1` vs `d ≥ 2`):**
For `P = !![0, 1; 0, 1]`, `γ = 1/2`, `d = (4/5, 1/5)`, `T = γ D^{1/2} P D^{-1/2} = !![0, 1; 0, 1/2]`:
1. Exact operator norm `‖γ P‖_D = ‖T‖₂ = √5 / 2 > 1` (upper bound on all `v`, attained at `(0, 1)`).
2. Exact real numerical radius `w_ℝ(T) = (1 + √5) / 4 < 1` (upper bound on all `u`, attained at `(1, (1 + √5)/2)`).
3. Direct `d = 1` vs `d = 2` separation: every 1D nonzero feature `φ` satisfies
   `|φᵀ D (γ P φ)| ≤ ((1 + √5) / 4) (φᵀ D φ) < φᵀ D φ`, whereas for `d = 2` (`Φ = I₂`)
   `‖γ P x‖_D² = (5/4) ‖x‖_D² > ‖x‖_D²` at `x = (0, 1)`. -/
def theorem5c_numerical_radius_vs_opnorm_witness_stmt : Prop :=
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]
  let γ : ℝ := 1 / 2
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, 0; 0, 1 / 5]
  let D_half : Matrix (Fin 2) (Fin 2) ℝ := !![2 / Real.sqrt 5, 0; 0, 1 / Real.sqrt 5]
  let D_mhalf : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt 5 / 2, 0; 0, Real.sqrt 5]
  let T : Matrix (Fin 2) (Fin 2) ℝ := γ • (D_half * P * D_mhalf)
  let w_R : ℝ := (1 + Real.sqrt 5) / 4
  let opnorm : ℝ := Real.sqrt 5 / 2
  D_half * D_half = D ∧
  D_half * D_mhalf = 1 ∧
  T = !![0, 1; 0, 1 / 2] ∧
  w_R < 1 ∧ 1 < opnorm ∧
  -- Operator norm exact characterization: ‖T‖₂ = √5 / 2
  (∀ v : Fin 2 → ℝ, sqEuclidNorm (T.mulVec v) ≤ opnorm ^ 2 * sqEuclidNorm v) ∧
  sqEuclidNorm (T.mulVec ![0, 1]) = opnorm ^ 2 * sqEuclidNorm ![0, 1] ∧
  -- Real numerical radius exact characterization: w_ℝ(T) = (1 + √5) / 4
  (∀ u : Fin 2 → ℝ, |dotProduct u (T.mulVec u)| ≤ w_R * sqEuclidNorm u) ∧
  (let u_star : Fin 2 → ℝ := ![1, (1 + Real.sqrt 5) / 2]
   0 < sqEuclidNorm u_star ∧
   |dotProduct u_star (T.mulVec u_star)| = w_R * sqEuclidNorm u_star) ∧
  -- Direct d = 1 contraction vs d = 2 expansion in D-norm
  (∀ φ : Fin 2 → ℝ, φ ≠ 0 →
    |dotProduct φ (D.mulVec ((γ • P).mulVec φ))| ≤ w_R * dotProduct φ (D.mulVec φ) ∧
    |dotProduct φ (D.mulVec ((γ • P).mulVec φ))| < dotProduct φ (D.mulVec φ)) ∧
  dotProduct ((γ • P).mulVec ![0, 1]) (D.mulVec ((γ • P).mulVec ![0, 1])) =
    (5 / 4) * dotProduct ![0, 1] (D.mulVec ![0, 1])

theorem theorem5c_numerical_radius_vs_opnorm_witness :
    theorem5c_numerical_radius_vs_opnorm_witness_stmt := by
  dsimp only [theorem5c_numerical_radius_vs_opnorm_witness_stmt]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt hsqrt5_pos
  have hDh2 : (!![2 / Real.sqrt 5, 0; 0, 1 / Real.sqrt 5] *
      !![2 / Real.sqrt 5, 0; 0, 1 / Real.sqrt 5] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![4 / 5, 0; 0, 1 / 5] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp; nlinarith
    · field_simp; nlinarith
  have hDh_inv : (!![2 / Real.sqrt 5, 0; 0, 1 / Real.sqrt 5] *
      !![Real.sqrt 5 / 2, 0; 0, Real.sqrt 5] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hT : ((1 / 2 : ℝ) • (!![2 / Real.sqrt 5, 0; 0, 1 / Real.sqrt 5] *
      !![(0 : ℝ), 1; 0, 1] * !![Real.sqrt 5 / 2, 0; 0, Real.sqrt 5]) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 0, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hw_lt1 : (1 + Real.sqrt 5) / 4 < 1 := by
    have hlt3 : Real.sqrt 5 < 3 := by nlinarith
    linarith
  have h1_lt_op : 1 < Real.sqrt 5 / 2 := by
    have hgt2 : 2 < Real.sqrt 5 := by nlinarith
    linarith
  have hw_pos : 0 < (1 + Real.sqrt 5) / 4 := by linarith
  have hw_bound : ∀ u : Fin 2 → ℝ,
      |dotProduct u ((!![(0 : ℝ), 1; 0, 1 / 2]).mulVec u)| ≤
        (1 + Real.sqrt 5) / 4 * sqEuclidNorm u := by
    intro u
    simp only [sqEuclidNorm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    set a := u 0
    set b := u 1
    set lam := (1 + Real.sqrt 5) / 4
    have hlam_pos : 0 < lam := hw_pos
    have hquad_lam : 4 * lam ^ 2 - 2 * lam - 1 = 0 := by
      simp only [lam]; nlinarith
    have h1 : 0 ≤ lam * (a ^ 2 + b ^ 2) - (a * (0 * a + 1 * b) + b * (0 * a + 1 / 2 * b)) := by
      have hid : 4 * lam * (lam * (a ^ 2 + b ^ 2) - (a * b + 1 / 2 * b ^ 2)) =
          (2 * lam * a - b) ^ 2 + (4 * lam ^ 2 - 2 * lam - 1) * b ^ 2 := by ring
      have hnonneg : 0 ≤ 4 * lam * (lam * (a ^ 2 + b ^ 2) - (a * b + 1 / 2 * b ^ 2)) := by
        rw [hid, hquad_lam]
        nlinarith [sq_nonneg (2 * lam * a - b)]
      nlinarith
    have h2 : 0 ≤ lam * (a ^ 2 + b ^ 2) + (a * (0 * a + 1 * b) + b * (0 * a + 1 / 2 * b)) := by
      have hid : 4 * lam * (lam * (a ^ 2 + b ^ 2) + (a * b + 1 / 2 * b ^ 2)) =
          (2 * lam * a + b) ^ 2 + (4 * lam ^ 2 - 2 * lam - 1) * b ^ 2 + 4 * lam * b ^ 2 := by ring
      have hnonneg : 0 ≤ 4 * lam * (lam * (a ^ 2 + b ^ 2) + (a * b + 1 / 2 * b ^ 2)) := by
        rw [hid, hquad_lam]
        nlinarith [sq_nonneg (2 * lam * a + b), sq_nonneg b]
      nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hT]
  refine ⟨hDh2, hDh_inv, rfl, hw_lt1, h1_lt_op, ?_, ?_, hw_bound, ?_, ?_, ?_⟩
  · intro v
    simp only [sqEuclidNorm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hop2 : (Real.sqrt 5 / 2) ^ 2 = 5 / 4 := by nlinarith
    rw [hop2]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · simp only [sqEuclidNorm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  · constructor
    · simp only [sqEuclidNorm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      positivity
    · simp only [sqEuclidNorm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpos_val : 0 ≤ 1 * (0 * 1 + 1 * ((1 + Real.sqrt 5) / 2)) +
          (1 + Real.sqrt 5) / 2 * (0 * 1 + 1 / 2 * ((1 + Real.sqrt 5) / 2)) := by positivity
      rw [abs_of_nonneg hpos_val]
      have hlhs : 1 * (0 * 1 + 1 * ((1 + Real.sqrt 5) / 2)) +
          (1 + Real.sqrt 5) / 2 * (0 * 1 + 1 / 2 * ((1 + Real.sqrt 5) / 2)) =
          (5 + 3 * Real.sqrt 5) / 4 := by
        calc 1 * (0 * 1 + 1 * ((1 + Real.sqrt 5) / 2)) +
              (1 + Real.sqrt 5) / 2 * (0 * 1 + 1 / 2 * ((1 + Real.sqrt 5) / 2))
            = (5 + 6 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 8 := by ring
          _ = (5 + 3 * Real.sqrt 5) / 4 := by rw [hsq5]; ring
      have hrhs : 1 ^ 2 + ((1 + Real.sqrt 5) / 2) ^ 2 = (5 + Real.sqrt 5) / 2 := by
        calc 1 ^ 2 + ((1 + Real.sqrt 5) / 2) ^ 2
            = (5 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 := by ring
          _ = (5 + Real.sqrt 5) / 2 := by rw [hsq5]; ring
      rw [hlhs, hrhs]
      calc (5 + 3 * Real.sqrt 5) / 4
          = (5 + 6 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 8 := by rw [hsq5]; ring
        _ = (1 + Real.sqrt 5) / 4 * ((5 + Real.sqrt 5) / 2) := by ring
  · intro φ hφ
    let u : Fin 2 → ℝ := ![2 / Real.sqrt 5 * φ 0, 1 / Real.sqrt 5 * φ 1]
    have hDnorm : dotProduct φ ((!![(4 / 5 : ℝ), 0; 0, 1 / 5]).mulVec φ) = sqEuclidNorm u := by
      simp only [u, sqEuclidNorm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (2 / Real.sqrt 5 * φ 0) ^ 2 = 4 / 5 * φ 0 ^ 2 := by
        field_simp; rw [hsq5]; ring
      have h2 : (1 / Real.sqrt 5 * φ 1) ^ 2 = 1 / 5 * φ 1 ^ 2 := by
        field_simp; rw [hsq5]; ring
      linarith
    have hDcross : dotProduct φ ((!![(4 / 5 : ℝ), 0; 0, 1 / 5]).mulVec
        (((1 / 2 : ℝ) • !![0, 1; 0, 1]).mulVec φ)) =
        dotProduct u ((!![(0 : ℝ), 1; 0, 1 / 2]).mulVec u) := by
      simp only [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.smul_apply, smul_eq_mul]
      field_simp
      rw [hsq5]
      ring
    have hDpos : 0 < dotProduct φ ((!![(4 / 5 : ℝ), 0; 0, 1 / 5]).mulVec φ) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hne : φ 0 ≠ 0 ∨ φ 1 ≠ 0 := by
        by_contra hboth
        push_neg at hboth
        apply hφ
        ext i; fin_cases i
        · exact hboth.1
        · exact hboth.2
      rcases hne with h0 | h1
      · have hsq0 : 0 < φ 0 ^ 2 := sq_pos_of_ne_zero h0
        have hsq1 : 0 ≤ φ 1 ^ 2 := sq_nonneg (φ 1)
        have : φ 0 * (4 / 5 * φ 0 + 0 * φ 1) + φ 1 * (0 * φ 0 + 1 / 5 * φ 1) =
            4 / 5 * φ 0 ^ 2 + 1 / 5 * φ 1 ^ 2 := by ring
        rw [this]; positivity
      · have hsq0 : 0 ≤ φ 0 ^ 2 := sq_nonneg (φ 0)
        have hsq1 : 0 < φ 1 ^ 2 := sq_pos_of_ne_zero h1
        have : φ 0 * (4 / 5 * φ 0 + 0 * φ 1) + φ 1 * (0 * φ 0 + 1 / 5 * φ 1) =
            4 / 5 * φ 0 ^ 2 + 1 / 5 * φ 1 ^ 2 := by ring
        rw [this]; positivity
    have hle := hw_bound u
    rw [← hDcross, ← hDnorm] at hle
    have hlt : (1 + Real.sqrt 5) / 4 * dotProduct φ ((!![(4 / 5 : ℝ), 0; 0, 1 / 5]).mulVec φ) <
        dotProduct φ ((!![(4 / 5 : ℝ), 0; 0, 1 / 5]).mulVec φ) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hw_lt1 hDpos
    exact ⟨hle, lt_of_le_of_lt hle hlt⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

/-- **Theorem 5(c)(3) General `n`-State `γ²`-Excessive Emphatic Polytope Contraction:**
For any row-stochastic transition matrix `P` on `Fin n`, `γ ≥ 0`, and positive distribution `d`
satisfying the `γ²`-excessive inequality `γ² (dᵀ P)(s') < d(s')` for all `s'`,
the Bellman operator `γ P` is a strict `D`-norm contraction:
`‖γ P v‖_D² < ‖v‖_D²` for every nonzero `v : Fin n → ℝ`. -/
def theorem5c_excessive_polytope_stmt : Prop :=
  ∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (d : Fin n → ℝ),
    0 ≤ γ →
    (∀ s s', 0 ≤ P s s') →
    (∀ s, ∑ s', P s s' = 1) →
    (∀ s, 0 < d s) →
    (∀ s', γ ^ 2 * ∑ s, d s * P s s' < d s') →
    ∀ v : Fin n → ℝ, v ≠ 0 →
      ∑ s, d s * (γ * P.mulVec v s) ^ 2 < ∑ s, d s * (v s) ^ 2

theorem theorem5c_excessive_polytope : theorem5c_excessive_polytope_stmt := by
  intro n P γ d _ hPnn hProw hdpos hexcess v hv
  have hjensen : ∀ s : Fin n, (P.mulVec v s) ^ 2 ≤ ∑ s', P s s' * (v s') ^ 2 := by
    intro s
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s' => Real.sqrt (P s s')) (fun s' => Real.sqrt (P s s') * v s')
    have hlhs : ∑ s' : Fin n, Real.sqrt (P s s') * (Real.sqrt (P s s') * v s') = P.mulVec v s := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hPnn s s')]
    have hrhs1 : ∑ s' : Fin n, Real.sqrt (P s s') ^ 2 = 1 := by
      calc ∑ s' : Fin n, Real.sqrt (P s s') ^ 2
          = ∑ s' : Fin n, P s s' :=
            Finset.sum_congr rfl fun s' _ => Real.sq_sqrt (hPnn s s')
        _ = 1 := hProw s
    have hrhs2 : ∑ s' : Fin n, (Real.sqrt (P s s') * v s') ^ 2 = ∑ s' : Fin n, P s s' * (v s') ^ 2 := by
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [mul_pow, Real.sq_sqrt (hPnn s s')]
    rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
    exact hcs
  have hstep1 : ∑ s, d s * (γ * P.mulVec v s) ^ 2 ≤
      ∑ s', (γ ^ 2 * ∑ s, d s * P s s') * (v s') ^ 2 := by
    calc ∑ s, d s * (γ * P.mulVec v s) ^ 2
        = ∑ s, (γ ^ 2 * d s) * (P.mulVec v s) ^ 2 := by
            refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ ∑ s, (γ ^ 2 * d s) * (∑ s', P s s' * (v s') ^ 2) := by
            refine Finset.sum_le_sum fun s _ => ?_
            have hds : 0 < d s := hdpos s
            exact mul_le_mul_of_nonneg_left (hjensen s) (by positivity)
      _ = ∑ s, ∑ s', γ ^ 2 * (d s * P s s') * (v s') ^ 2 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ => by ring
      _ = ∑ s', ∑ s, γ ^ 2 * (d s * P s s') * (v s') ^ 2 := Finset.sum_comm
      _ = ∑ s', (γ ^ 2 * ∑ s, d s * P s s') * (v s') ^ 2 := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
  have ⟨s0, hs0⟩ : ∃ s0 : Fin n, v s0 ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hv (funext hall)
  have hstep2 : ∑ s', (γ ^ 2 * ∑ s, d s * P s s') * (v s') ^ 2 <
      ∑ s', d s' * (v s') ^ 2 := by
    refine Finset.sum_lt_sum (fun s' _ => ?_) ⟨s0, Finset.mem_univ s0, ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_of_lt (hexcess s')) (sq_nonneg _)
    · exact mul_lt_mul_of_pos_right (hexcess s0) (sq_pos_of_ne_zero hs0)
  exact lt_of_le_of_lt hstep1 hstep2

/-- Exact `2 × 2` Schur–Cohn stability lemma: if `|det| < 1` and `|tr| < 1 + det`,
then every complex root `μ : ℂ` of `μ^2 - tr * μ + det = 0` satisfies `‖μ‖ < 1`. -/
lemma schur_cohn_2x2_roots_lt_one (tr det : ℝ) (hdet : |det| < 1) (htr : |tr| < 1 + det) :
    ∀ μ : ℂ, μ ^ 2 - (tr : ℂ) * μ + (det : ℂ) = 0 → ‖μ‖ < 1 := by
  intro μ hμ
  have hre : μ.re ^ 2 - μ.im ^ 2 - tr * μ.re + det = 0 := by
    have := congrArg Complex.re hμ
    simp [sq] at this
    linarith
  have him : μ.im * (2 * μ.re - tr) = 0 := by
    have := congrArg Complex.im hμ
    simp [sq] at this
    linarith
  have hnorm_sq : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rcases mul_eq_zero.mp him with him0 | hre_eq
  · -- Real root: μ.im = 0
    have hquad : μ.re ^ 2 - tr * μ.re + det = 0 := by rw [him0] at hre; linarith
    have habs_lt : |μ.re| < 1 := by
      by_contra hge
      push_neg at hge
      rcases le_abs.mp hge with h1 | h2
      · -- μ.re ≥ 1
        have htr_lt : tr < 1 + det := (abs_lt.mp htr).2
        have hdet_lt : det < 1 := (abs_lt.mp hdet).2
        have hpos : 0 < (μ.re - 1) * (μ.re + 1 - tr) + (1 - tr + det) := by nlinarith
        nlinarith
      · -- μ.re ≤ -1
        have htr_gt : -(1 + det) < tr := (abs_lt.mp htr).1
        have hdet_lt : det < 1 := (abs_lt.mp hdet).2
        have hpos : 0 < (-μ.re - 1) * (-μ.re + 1 + tr) + (1 + tr + det) := by nlinarith
        nlinarith
    have hsq_lt : ‖μ‖ ^ 2 < 1 := by
      rw [hnorm_sq, him0]
      nlinarith [sq_abs μ.re, abs_nonneg μ.re]
    nlinarith [norm_nonneg μ]
  · -- Non-real conjugate pair: 2 * μ.re = tr, so ‖μ‖² = det < 1
    have hdet_lt : det < 1 := (abs_lt.mp hdet).2
    have htr_eq : tr = 2 * μ.re := by linarith
    have hsq_eq : ‖μ‖ ^ 2 = det := by
      rw [htr_eq] at hre
      rw [hnorm_sq]
      linarith
    nlinarith [norm_nonneg μ]

/-- **Theorem 5(d) Exact Rational Non-Convexity of `D_spec(Φ)`:**
For the 3-state irreducible MRP `P`, `γ = 9/10`, `Φ`, and distributions `d₁ = (4/5, 1/10, 1/10)`,
`d₂ = (1/10, 4/5, 1/10)`, and midpoint `d_m = (d₁ + d₂)/2 = (9/20, 9/20, 1/10)`:
- Every complex eigenvalue of `M(d₁)` and `M(d₂)` has modulus `< 1` (both convergent),
- `M(d_m)` has a real eigenvalue `λ > 1` (midpoint divergent!). -/
def theorem5d_dspec_nonconvex_witness_stmt : Prop :=
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1 / 2, 1 / 2; 0, 0, 1; 1, 0, 0]
  let Φ : Matrix (Fin 3) (Fin 2) ℝ := !![-2, 1; 2, -2; 1, -2]
  let γ : ℝ := 9 / 10
  let M_of : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun d =>
    let D := Matrix.diagonal d
    (Φᵀ * D * Φ)⁻¹ * (γ • (Φᵀ * D * P * Φ))
  let d₁ : Fin 3 → ℝ := ![4 / 5, 1 / 10, 1 / 10]
  let d₂ : Fin 3 → ℝ := ![1 / 10, 4 / 5, 1 / 10]
  let d_m : Fin 3 → ℝ := fun i => (d₁ i + d₂ i) / 2
  -- Exact trace & det at d₁, d₂, d_m
  (M_of d₁).trace = 11 / 30 ∧ (M_of d₁).det = -(21 / 40) ∧
  (M_of d₂).trace = 837 / 730 ∧ (M_of d₂).det = 3969 / 14600 ∧
  (M_of d_m).trace = 333 / 310 ∧ (M_of d_m).det = -(1701 / 6200) ∧
  -- All eigenvalues of M(d₁) and M(d₂) lie strictly inside the unit disk
  (∀ μ : ℂ, μ ^ 2 - ((M_of d₁).trace : ℂ) * μ + ((M_of d₁).det : ℂ) = 0 → ‖μ‖ < 1) ∧
  (∀ μ : ℂ, μ ^ 2 - ((M_of d₂).trace : ℂ) * μ + ((M_of d₂).det : ℂ) = 0 → ‖μ‖ < 1) ∧
  -- M(d_m) has a real eigenvalue strictly greater than 1
  (∃ lam : ℝ, 1 < lam ∧ lam ^ 2 - (M_of d_m).trace * lam + (M_of d_m).det = 0)

theorem theorem5d_dspec_nonconvex_witness : theorem5d_dspec_nonconvex_witness_stmt := by
  dsimp only [theorem5d_dspec_nonconvex_witness_stmt]
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1 / 2, 1 / 2; 0, 0, 1; 1, 0, 0]
  let Φ : Matrix (Fin 3) (Fin 2) ℝ := !![-2, 1; 2, -2; 1, -2]
  let d₁ : Fin 3 → ℝ := ![4 / 5, 1 / 10, 1 / 10]
  let d₂ : Fin 3 → ℝ := ![1 / 10, 4 / 5, 1 / 10]
  let d_m : Fin 3 → ℝ := fun i => (d₁ i + d₂ i) / 2
  have hMw1 : Φᵀ * Matrix.diagonal d₁ * Φ = !![37 / 10, -(11 / 5); -(11 / 5), 8 / 5] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, d₁, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three] <;> norm_num
  have hMw1_inv : (!![(37 / 10 : ℝ), -(11 / 5); -(11 / 5), 8 / 5])⁻¹ =
      !![40 / 27, 55 / 27; 55 / 27, 185 / 54] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMθ1 : (9 / 10 : ℝ) • (Φᵀ * Matrix.diagonal d₁ * P * Φ) =
      !![-(54 / 25), 261 / 100; 63 / 50, -(63 / 50)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, P, d₁, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three] <;> norm_num
  have hM1_tr : ((Φᵀ * Matrix.diagonal d₁ * Φ)⁻¹ *
      ((9 / 10 : ℝ) • (Φᵀ * Matrix.diagonal d₁ * P * Φ))).trace = 11 / 30 := by
    rw [hMw1, hMw1_inv, hMθ1]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hM1_det : ((Φᵀ * Matrix.diagonal d₁ * Φ)⁻¹ *
      ((9 / 10 : ℝ) • (Φᵀ * Matrix.diagonal d₁ * P * Φ))).det = -(21 / 40) := by
    rw [hMw1, hMw1_inv, hMθ1]
    simp [Matrix.det_fin_two]
    norm_num
  have hMw2 : Φᵀ * Matrix.diagonal d₂ * Φ = !![37 / 10, -(18 / 5); -(18 / 5), 37 / 10] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, d₂, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three] <;> norm_num
  have hMw2_inv : (!![(37 / 10 : ℝ), -(18 / 5); -(18 / 5), 37 / 10])⁻¹ =
      !![370 / 73, 360 / 73; 360 / 73, 370 / 73] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMθ2 : (9 / 10 : ℝ) • (Φᵀ * Matrix.diagonal d₂ * P * Φ) =
      !![99 / 100, -(243 / 100); -(189 / 200), 63 / 25] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, P, d₂, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three] <;> norm_num
  have hM2_tr : ((Φᵀ * Matrix.diagonal d₂ * Φ)⁻¹ *
      ((9 / 10 : ℝ) • (Φᵀ * Matrix.diagonal d₂ * P * Φ))).trace = 837 / 730 := by
    rw [hMw2, hMw2_inv, hMθ2]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hM2_det : ((Φᵀ * Matrix.diagonal d₂ * Φ)⁻¹ *
      ((9 / 10 : ℝ) • (Φᵀ * Matrix.diagonal d₂ * P * Φ))).det = 3969 / 14600 := by
    rw [hMw2, hMw2_inv, hMθ2]
    simp [Matrix.det_fin_two]
    norm_num
  have hMwm : Φᵀ * Matrix.diagonal d_m * Φ = !![37 / 10, -(29 / 10); -(29 / 10), 53 / 20] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, d_m, d₁, d₂, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three] <;> norm_num
  have hMwm_inv : (!![(37 / 10 : ℝ), -(29 / 10); -(29 / 10), 53 / 20])⁻¹ =
      !![530 / 279, 580 / 279; 580 / 279, 740 / 279] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMθm : (9 / 10 : ℝ) • (Φᵀ * Matrix.diagonal d_m * P * Φ) =
      !![-(117 / 200), 9 / 100; 63 / 400, 63 / 100] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, P, d_m, d₁, d₂, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three] <;> norm_num
  have hMm_tr : ((Φᵀ * Matrix.diagonal d_m * Φ)⁻¹ *
      ((9 / 10 : ℝ) • (Φᵀ * Matrix.diagonal d_m * P * Φ))).trace = 333 / 310 := by
    rw [hMwm, hMwm_inv, hMθm]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hMm_det : ((Φᵀ * Matrix.diagonal d_m * Φ)⁻¹ *
      ((9 / 10 : ℝ) • (Φᵀ * Matrix.diagonal d_m * P * Φ))).det = -(1701 / 6200) := by
    rw [hMwm, hMwm_inv, hMθm]
    simp [Matrix.det_fin_two]
    norm_num
  refine ⟨hM1_tr, hM1_det, hM2_tr, hM2_det, hMm_tr, hMm_det, ?_, ?_, ?_⟩
  · rw [hM1_tr, hM1_det]
    exact schur_cohn_2x2_roots_lt_one (11 / 30) (-(21 / 40)) (by norm_num) (by norm_num)
  · rw [hM2_tr, hM2_det]
    exact schur_cohn_2x2_roots_lt_one (837 / 730) (3969 / 14600) (by norm_num) (by norm_num)
  · rw [hMm_tr, hMm_det]
    refine ⟨(333 / 310 + Real.sqrt (216351 / 96100)) / 2, ?_, ?_⟩
    · have hlt : (287 / 310 : ℝ) < Real.sqrt (216351 / 96100) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 287 / 310)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    · have hsq : Real.sqrt (216351 / 96100) ^ 2 = 216351 / 96100 := Real.sq_sqrt (by norm_num)
      calc ((333 / 310 + Real.sqrt (216351 / 96100)) / 2) ^ 2 -
            333 / 310 * ((333 / 310 + Real.sqrt (216351 / 96100)) / 2) + -(1701 / 6200)
          = (Real.sqrt (216351 / 96100) ^ 2 - 216351 / 96100) / 4 := by ring
        _ = 0 := by rw [hsq]; norm_num

end ExactWitnesses

end H20_09

-- Public target comparisons and axiom reports.
example : H20_09.descent_lemma_stmt := H20_09.descent_lemma
#print axioms H20_09.descent_lemma
example : H20_09.baillon_haddad_stmt := H20_09.baillon_haddad
#print axioms H20_09.baillon_haddad
example : H20_09.nesterov_cocoercivity_stmt := H20_09.nesterov_cocoercivity
#print axioms H20_09.nesterov_cocoercivity
example : H20_09.lemma1_grad_contraction_of_cocoercive_stmt := H20_09.lemma1_grad_contraction_of_cocoercive
#print axioms H20_09.lemma1_grad_contraction_of_cocoercive
example : H20_09.lemma1_grad_contraction_stmt := H20_09.lemma1_grad_contraction
#print axioms H20_09.lemma1_grad_contraction
example : H20_09.theorem1a_alg1_residual_descent_stmt := H20_09.theorem1a_alg1_residual_descent
#print axioms H20_09.theorem1a_alg1_residual_descent
example : H20_09.theorem1b_alg2_residual_descent_stmt := H20_09.theorem1b_alg2_residual_descent
#print axioms H20_09.theorem1b_alg2_residual_descent
example : H20_09.theorem1b_strict_tightening_prop5_stmt := H20_09.theorem1b_strict_tightening_prop5
#print axioms H20_09.theorem1b_strict_tightening_prop5
example : H20_09.theorem1c_param_contraction_stmt := H20_09.theorem1c_param_contraction
#print axioms H20_09.theorem1c_param_contraction
example : H20_09.prop1_similarity_cancellation_stmt := H20_09.prop1_similarity_cancellation
#print axioms H20_09.prop1_similarity_cancellation
example : H20_09.theorem2_stepsize_blowup_witness_stmt := H20_09.theorem2_stepsize_blowup_witness
#print axioms H20_09.theorem2_stepsize_blowup_witness
example : H20_09.theorem3b_onpolicy_k2_kinf_mspbe_witness_stmt := H20_09.theorem3b_onpolicy_k2_kinf_mspbe_witness
#print axioms H20_09.theorem3b_onpolicy_k2_kinf_mspbe_witness
example : H20_09.theorem3c_offpolicy_tabular_witness_stmt := H20_09.theorem3c_offpolicy_tabular_witness
#print axioms H20_09.theorem3c_offpolicy_tabular_witness
example : H20_09.theorem5c_numerical_radius_vs_opnorm_witness_stmt := H20_09.theorem5c_numerical_radius_vs_opnorm_witness
#print axioms H20_09.theorem5c_numerical_radius_vs_opnorm_witness
example : H20_09.theorem5c_excessive_polytope_stmt := H20_09.theorem5c_excessive_polytope
#print axioms H20_09.theorem5c_excessive_polytope
example : H20_09.theorem5d_dspec_nonconvex_witness_stmt := H20_09.theorem5d_dspec_nonconvex_witness
#print axioms H20_09.theorem5d_dspec_nonconvex_witness

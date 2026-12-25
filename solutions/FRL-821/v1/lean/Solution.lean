import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# H20-01 Part I: Complete Affirmative Resolution of Lin Xiao's Conjecture (JMLR 2022)

Formalization of Part I of `H20-01` in any real inner product space `E` (and `ℝ` for the
1D exactness witnesses and counterexamples):

1. Elementary variational lemmas (Lemmas 1.1–1.4): proximal subgradient inequality without
   subdifferential sum rules, interlacing bounds `‖G_β(x)‖² ≤ P_β(x) ≤ ‖s‖²`, two-sided
   smoothness descent bounds, step-size scaling of `P_β`, and the universal ceiling `μ_PL ≤ L`.
2. Theorem 1.1: Global equivalence of Proximal-PL and Strong Gradient-Mapping Dominance (SGMD)
   with exact, unimprovable constants `μ_GM ≥ μ_PL / 4` (and `F(T_L(x)) = F⋆` when `μ_PL = L`)
   and `μ_PL ≥ L μ_GM / (L + 3 μ_GM)` (and `L / 3` when `μ_GM = ∞`), together with explicit
   1D `C^{1,1}` exactness witnesses attaining every constant identically.
3. Theorem 1.2: Full 3-way equivalence with `KL_{1/2}`, arbitrary step sizes `β > 0`,
   optimized single-step `β⋆ = L √(1 + μ̃/L)` direct bound strictly improving the two-step
   composition, step-size invariance, and sharpened unconstrained (`Ψ ≡ 0`) bounds.
4. Theorem 1.3: General-exponent `θ ∈ (0, 1]` trichotomy: global forward implication for all
   `θ > 0`, explicit sublevel-set converse for `θ ∈ (1/2, 1]` including Weak GMD (`θ = 1`),
   and `F(x) = (L/2)x²` separating counterexamples showing global converse failure for
   `θ ∈ (1/2, 1]` and local converse failure in every neighborhood of `0` for `θ ∈ (0, 1/2)`.
-/

noncomputable section

open Set Metric
open scoped InnerProductSpace Classical

namespace H20_01

private lemma real_inner_mul (a b : ℝ) : ⟪a, b⟫_ℝ = b * a := rfl

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  have h : HasDerivAt (fun y : ℝ => y * y) (1 * x + x * 1) x :=
    (hasDerivAt_id x).mul (hasDerivAt_id x)
  simpa only [sq, two_mul, one_mul, mul_one] using h

/-! ## Section 1.0: Exact Problem Setup and Definitions -/

/-- A composite optimization problem `min_{x ∈ dom} (f x + ψ x)` on a real inner product space `E`
satisfying standing hypotheses (H1)–(H3):
- `dom` is a nonempty convex set and `ψ` is convex on `dom` (proper convex `Ψ` with `dom Ψ = dom`),
- `f` is Fréchet differentiable on `dom` with `L`-Lipschitz gradient `gradF` (`L > 0`),
- `Fstar = inf_{x ∈ dom} (f x + ψ x)`,
- the quadratic proximal model admits a minimizer in `dom` for every `β > 0` and `x ∈ dom`
  (guaranteed automatically for closed proper convex `Ψ` in a real Hilbert space). -/
structure CompositeProblem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  dom : Set E
  f : E → ℝ
  gradF : E → E
  ψ : E → ℝ
  L : ℝ
  hL : 0 < L
  hdom_nonempty : dom.Nonempty
  hdom_convex : Convex ℝ dom
  hψ_convex : ConvexOn ℝ dom ψ
  hf_deriv : ∀ x ∈ dom, HasFDerivAt f (innerSL ℝ (gradF x)) x
  hgrad_lip : ∀ x ∈ dom, ∀ y ∈ dom, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖
  Fstar : ℝ
  hFstar_glb : IsGLB ((fun x => f x + ψ x) '' dom) Fstar
  hprox : ∀ β : ℝ, 0 < β → ∀ x ∈ dom,
    ∃ xβ ∈ dom, ∀ y ∈ dom,
      ⟪gradF x, xβ - x⟫_ℝ + (β / 2) * ‖xβ - x‖ ^ 2 + ψ xβ - ψ x ≤
      ⟪gradF x, y - x⟫_ℝ + (β / 2) * ‖y - x‖ ^ 2 + ψ y - ψ x

namespace CompositeProblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Composite objective `F(x) = f(x) + ψ(x)`. -/
def obj (P : CompositeProblem E) (x : E) : ℝ := P.f x + P.ψ x

/-- Quadratic proximal model `q_{β,x}(y)` for `y ∈ dom`. -/
def quadModel (P : CompositeProblem E) (β : ℝ) (x y : E) : ℝ :=
  ⟪P.gradF x, y - x⟫_ℝ + (β / 2) * ‖y - x‖ ^ 2 + P.ψ y - P.ψ x

/-- Predicate that `xβ` minimizes `q_{β,x}` over `P.dom`. -/
def IsProxStep (P : CompositeProblem E) (β : ℝ) (x xβ : E) : Prop :=
  xβ ∈ P.dom ∧ ∀ y ∈ P.dom, P.quadModel β x xβ ≤ P.quadModel β x y

/-- Canonical proximal step `T_β(x) = argmin_{y ∈ dom} q_{β,x}(y)`. -/
def proxStep (P : CompositeProblem E) (β : ℝ) (x : E) : E :=
  if h : 0 < β ∧ x ∈ P.dom then
    Classical.choose (P.hprox β h.1 x h.2)
  else
    x

/-- Gradient mapping `G_β(x) = β (x - T_β(x))`. -/
def gradMap (P : CompositeProblem E) (β : ℝ) (x : E) : E :=
  β • (x - P.proxStep β x)

/-- Proximal-PL energy `P_β(x) = -2 β q_{β,x}(T_β(x))`. -/
def proxPL (P : CompositeProblem E) (β : ℝ) (x : E) : ℝ :=
  -2 * β * P.quadModel β x (P.proxStep β x)

/-- Convex subdifferential `g ∈ ∂Ψ(x)` for `x ∈ dom`. -/
def IsSubgradPsi (P : CompositeProblem E) (x g : E) : Prop :=
  ∀ y ∈ P.dom, P.ψ x + ⟪g, y - x⟫_ℝ ≤ P.ψ y

/-- Composite subdifferential `s ∈ ∂F(x) = ∇f(x) + ∂Ψ(x)`. -/
def IsSubgradF (P : CompositeProblem E) (x s : E) : Prop :=
  P.IsSubgradPsi x (s - P.gradF x)

/-- Strong Gradient-Mapping Domination `SGMD(β, μ_GM)`. -/
def SGMD (P : CompositeProblem E) (β μ_GM : ℝ) : Prop :=
  ∀ x ∈ P.dom, μ_GM * (P.obj (P.proxStep β x) - P.Fstar) ≤ (1 / 2) * ‖P.gradMap β x‖ ^ 2

/-- Proximal Polyak–Łojasiewicz `PPL(β, μ_PL)`. -/
def PPL (P : CompositeProblem E) (β μ_PL : ℝ) : Prop :=
  ∀ x ∈ P.dom, μ_PL * (P.obj x - P.Fstar) ≤ (1 / 2) * P.proxPL β x

/-- Global Kurdyka–Łojasiewicz with exponent `1/2`, `KL_{1/2}(μ̃)`. -/
def KLHalf (P : CompositeProblem E) (μ_tilde : ℝ) : Prop :=
  ∀ x ∈ P.dom, ∀ s : E, P.IsSubgradF x s →
    μ_tilde * (P.obj x - P.Fstar) ≤ (1 / 2) * ‖s‖ ^ 2

/-- Sublevel set `S_Δ = {x ∈ dom | F(x) - F⋆ ≤ Δ}`. -/
def sublevel (P : CompositeProblem E) (Δ : ℝ) : Set E :=
  {x ∈ P.dom | P.obj x - P.Fstar ≤ Δ}

/-- General-exponent `PPL_θ(c_PL)` on a set `S`. -/
def PPLThetaOn (P : CompositeProblem E) (S : Set E) (θ c_PL : ℝ) : Prop :=
  ∀ x ∈ S, c_PL * (P.obj x - P.Fstar) ^ (2 * θ) ≤ (1 / 2) * P.proxPL P.L x

/-- General-exponent `KL_θ(c_KL)` on a set `S`. -/
def KLThetaOn (P : CompositeProblem E) (S : Set E) (θ c_KL : ℝ) : Prop :=
  ∀ x ∈ S, ∀ s : E, P.IsSubgradF x s →
    c_KL * (P.obj x - P.Fstar) ^ (2 * θ) ≤ (1 / 2) * ‖s‖ ^ 2

/-- General-exponent `GMD_θ(c_GM)` on a set `S`. -/
def GMDThetaOn (P : CompositeProblem E) (S : Set E) (θ c_GM : ℝ) : Prop :=
  ∀ x ∈ S, c_GM * (P.obj (P.proxStep P.L x) - P.Fstar) ^ (2 * θ) ≤ (1 / 2) * ‖P.gradMap P.L x‖ ^ 2

/-! ### Basic Properties of `Fstar`, `proxStep`, and Uniqueness -/

lemma Fstar_le (P : CompositeProblem E) {x : E} (hx : x ∈ P.dom) : P.Fstar ≤ P.obj x :=
  P.hFstar_glb.1 ⟨x, hx, rfl⟩

lemma obj_sub_Fstar_nonneg (P : CompositeProblem E) {x : E} (hx : x ∈ P.dom) :
    0 ≤ P.obj x - P.Fstar :=
  sub_nonneg.mpr (P.Fstar_le hx)

lemma proxStep_isProxStep (P : CompositeProblem E) {β : ℝ} (hβ : 0 < β) {x : E} (hx : x ∈ P.dom) :
    P.IsProxStep β x (P.proxStep β x) := by
  have h : 0 < β ∧ x ∈ P.dom := ⟨hβ, hx⟩
  simpa only [proxStep, dif_pos h, IsProxStep, quadModel] using
    Classical.choose_spec (P.hprox β hβ x hx)

lemma proxStep_mem (P : CompositeProblem E) {β : ℝ} (hβ : 0 < β) {x : E} (hx : x ∈ P.dom) :
    P.proxStep β x ∈ P.dom :=
  (P.proxStep_isProxStep hβ hx).1

lemma quadModel_proxStep_le (P : CompositeProblem E) {β : ℝ} (hβ : 0 < β) {x y : E}
    (hx : x ∈ P.dom) (hy : y ∈ P.dom) :
    P.quadModel β x (P.proxStep β x) ≤ P.quadModel β x y :=
  (P.proxStep_isProxStep hβ hx).2 y hy

lemma quadModel_self (P : CompositeProblem E) (β : ℝ) (x : E) : P.quadModel β x x = 0 := by
  simp [quadModel]

lemma proxPL_nonneg (P : CompositeProblem E) {β : ℝ} (hβ : 0 < β) {x : E} (hx : x ∈ P.dom) :
    0 ≤ P.proxPL β x := by
  have hq : P.quadModel β x (P.proxStep β x) ≤ 0 := by
    simpa [P.quadModel_self β x] using P.quadModel_proxStep_le hβ hx hx
  unfold proxPL
  nlinarith

/-- Uniqueness of the proximal minimizer for `β > 0` by `β`-strong convexity of `q_{β,x}`. -/
lemma isProxStep_unique (P : CompositeProblem E) {β : ℝ} (hβ : 0 < β) {x x₁ x₂ : E}
    (h₁ : P.IsProxStep β x x₁) (h₂ : P.IsProxStep β x x₂) : x₁ = x₂ := by
  set m : E := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hm_dom : m ∈ P.dom := P.hdom_convex h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hψ_m : P.ψ m ≤ (1 / 2 : ℝ) * P.ψ x₁ + (1 / 2 : ℝ) * P.ψ x₂ := by
    simpa [m, smul_eq_mul] using P.hψ_convex.2 h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hm_sub : m - x = (1 / 2 : ℝ) • ((x₁ - x) + (x₂ - x)) := by
    simp only [m, smul_add, smul_sub]
    module
  have hpar : ‖m - x‖ ^ 2 = (1 / 2 : ℝ) * ‖x₁ - x‖ ^ 2 + (1 / 2 : ℝ) * ‖x₂ - x‖ ^ 2 -
      (1 / 4 : ℝ) * ‖x₁ - x₂‖ ^ 2 := by
    have h1 : ‖(x₁ - x) + (x₂ - x)‖ ^ 2 =
        ‖x₁ - x‖ ^ 2 + 2 * ⟪x₁ - x, x₂ - x⟫_ℝ + ‖x₂ - x‖ ^ 2 := norm_add_sq_real (x₁ - x) (x₂ - x)
    have h2 : ‖(x₁ - x) - (x₂ - x)‖ ^ 2 =
        ‖x₁ - x‖ ^ 2 - 2 * ⟪x₁ - x, x₂ - x⟫_ℝ + ‖x₂ - x‖ ^ 2 := norm_sub_sq_real (x₁ - x) (x₂ - x)
    have hdiff : (x₁ - x) - (x₂ - x) = x₁ - x₂ := by abel
    rw [hdiff] at h2
    rw [hm_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    linarith
  have hlin : ⟪P.gradF x, m - x⟫_ℝ =
      (1 / 2 : ℝ) * ⟪P.gradF x, x₁ - x⟫_ℝ + (1 / 2 : ℝ) * ⟪P.gradF x, x₂ - x⟫_ℝ := by
    rw [hm_sub, inner_smul_right, inner_add_right]
    ring
  have hqm : P.quadModel β x m ≤
      (1 / 2 : ℝ) * P.quadModel β x x₁ + (1 / 2 : ℝ) * P.quadModel β x x₂ -
        (β / 8) * ‖x₁ - x₂‖ ^ 2 := by
    unfold quadModel
    rw [hlin, hpar]
    nlinarith
  have h1m : P.quadModel β x x₁ ≤ P.quadModel β x m := h₁.2 m hm_dom
  have h2m : P.quadModel β x x₂ ≤ P.quadModel β x m := h₂.2 m hm_dom
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm : ‖x₁ - x₂‖ = 0 := by nlinarith [norm_nonneg (x₁ - x₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

lemma proxStep_eq_of_isProxStep (P : CompositeProblem E) {β : ℝ} (hβ : 0 < β) {x y : E}
    (hx : x ∈ P.dom) (hy : P.IsProxStep β x y) : P.proxStep β x = y :=
  P.isProxStep_unique hβ (P.proxStep_isProxStep hβ hx) hy

/-! ## Section 1.1: Elementary Variational Lemmas -/

/-- Helper: two-sided quadratic smoothness bound on `f` along segments in `dom`,
proved directly from `HasFDerivAt` and `L`-Lipschitz gradient via 1D fencing (`MeanValue`). -/
lemma smooth_quadratic_bounds (P : CompositeProblem E) {x y : E}
    (hx : x ∈ P.dom) (hy : y ∈ P.dom) :
    |P.f y - P.f x - ⟪P.gradF x, y - x⟫_ℝ| ≤ (P.L / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t => x + t • (y - x)
  let h : ℝ → ℝ := fun t => P.f (γ t) - P.f x - t * ⟪P.gradF x, y - x⟫_ℝ
  let h' : ℝ → ℝ := fun t => ⟪P.gradF (γ t) - P.gradF x, y - x⟫_ℝ
  let B : ℝ → ℝ := fun t => (P.L / 2) * t ^ 2 * ‖y - x‖ ^ 2
  let B' : ℝ → ℝ := fun t => P.L * t * ‖y - x‖ ^ 2
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ P.dom := by
    intro t ht
    have hcomb : (1 - t) • x + t • y = γ t := by
      simp only [γ, sub_smul, one_smul, smul_sub]
      abel
    rw [← hcomb]
    exact P.hdom_convex hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s • (y - x)) (y - x) t := by
      simpa only [one_smul] using (hasDerivAt_id t).smul_const (y - x)
    exact h1.const_add x
  have hh_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := by
    intro t ht
    have hf1 : HasDerivAt (fun s => P.f (γ s)) ⟪P.gradF (γ t), y - x⟫_ℝ t := by
      simpa [Function.comp_def] using (P.hf_deriv (γ t) (hγ_mem t ht)).comp_hasDerivAt t (hγ_deriv t)
    have hlin : HasDerivAt (fun s => s * ⟪P.gradF x, y - x⟫_ℝ) ⟪P.gradF x, y - x⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪P.gradF x, y - x⟫_ℝ
    have hsub := (hf1.sub_const (P.f x)).sub hlin
    convert hsub using 1
    simp [h', inner_sub_left]
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := hasDerivAt_sq t
    have h2 : HasDerivAt (fun s : ℝ => (P.L / 2) * s ^ 2 * ‖y - x‖ ^ 2)
        ((P.L / 2) * (2 * t) * ‖y - x‖ ^ 2) t :=
      (h1.const_mul (P.L / 2)).mul_const (‖y - x‖ ^ 2)
    convert h2 using 1
    ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, |h' t| ≤ B' t := by
    intro t ht
    have ht_mem : γ t ∈ P.dom := hγ_mem t ⟨ht.1, ht.2.le⟩
    have hcs : |h' t| ≤ ‖P.gradF (γ t) - P.gradF x‖ * ‖y - x‖ := by
      simpa [h'] using abs_real_inner_le_norm (P.gradF (γ t) - P.gradF x) (y - x)
    have hlip : ‖P.gradF (γ t) - P.gradF x‖ ≤ P.L * ‖γ t - x‖ := P.hgrad_lip (γ t) ht_mem x hx
    have hγx : ‖γ t - x‖ = t * ‖y - x‖ := by
      simp [γ, norm_smul, Real.norm_of_nonneg ht.1]
    calc |h' t|
        ≤ ‖P.gradF (γ t) - P.gradF x‖ * ‖y - x‖ := hcs
      _ ≤ (P.L * ‖γ t - x‖) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = P.L * t * ‖y - x‖ ^ 2 := by rw [hγx]; ring
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
  have hB_cont : ContinuousOn B (Icc 0 1) :=
    fun t _ => (hB_deriv t).continuousAt.continuousWithinAt
  have h_upper : h 1 ≤ B 1 :=
    image_le_of_deriv_right_le_deriv_boundary
      hh_cont
      (fun t ht => (hh_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      (by simp [h, γ, B])
      hB_cont
      (fun t _ => (hB_deriv t).hasDerivWithinAt)
      (fun t ht => (abs_le.mp (hbound t ht)).2)
      (by simp)
  have h_lower : -h 1 ≤ B 1 :=
    image_le_of_deriv_right_le_deriv_boundary
      hh_cont.neg
      (fun t ht => (hh_deriv t ⟨ht.1, ht.2.le⟩).neg.hasDerivWithinAt)
      (by simp [h, γ, B])
      hB_cont
      (fun t _ => (hB_deriv t).hasDerivWithinAt)
      (fun t ht => by linarith [(abs_le.mp (hbound t ht)).1])
      (by simp)
  have hh1 : h 1 = P.f y - P.f x - ⟪P.gradF x, y - x⟫_ℝ := by
    simp [h, γ]
  have hB1 : B 1 = (P.L / 2) * ‖y - x‖ ^ 2 := by
    simp [B]
  rw [← hh1, ← hB1]
  exact abs_le.mpr ⟨by linarith, h_upper⟩

/-- Algebraic limit helper: if `0 ≤ A + t * B` for all `t ∈ (0, 1]` with `0 ≤ B`, then `0 ≤ A`. -/
private lemma nonneg_of_forall_pos_le_one {A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ A + t * B) : 0 ≤ A := by
  by_contra hA
  push_neg at hA
  set t := min (1 : ℝ) (-A / (2 * (B + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_le : t ≤ -A / (2 * (B + 1)) := min_le_right _ _
  have hAt := h t ht_pos ht_le1
  have hmul : t * B ≤ (-A / (2 * (B + 1))) * B := mul_le_mul_of_nonneg_right ht_le hB
  have hfrac : (-A / (2 * (B + 1))) * B < -A / 2 := by
    have hdenom : 0 < 2 * (B + 1) := by linarith
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hdenom (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith

/-- **Lemma 1.1 (Proximal Subgradient Inequality — Direct Proof without Sum Rule).** -/
theorem lemma_1_1_prox_subgrad_aux (P : CompositeProblem E) {β : ℝ} (hβ : 0 < β) {x : E}
    (hx : x ∈ P.dom) :
    let xβ := P.proxStep β x
    let vβ := P.gradF xβ - P.gradF x + P.gradMap β x
    P.IsSubgradPsi xβ (P.gradMap β x - P.gradF x) ∧
    P.IsSubgradF xβ vβ ∧
    ‖vβ‖ ≤ (1 + P.L / β) * ‖P.gradMap β x‖ := by
  set xβ := P.proxStep β x
  have hxβ : xβ ∈ P.dom := P.proxStep_mem hβ hx
  have hsubψ : P.IsSubgradPsi xβ (P.gradMap β x - P.gradF x) := by
    intro y hy
    have hlim : ∀ t : ℝ, 0 < t → t ≤ 1 →
        0 ≤ (⟪P.gradF x + β • (xβ - x), y - xβ⟫_ℝ + (P.ψ y - P.ψ xβ)) +
            t * ((β / 2) * ‖y - xβ‖ ^ 2) := by
      intro t ht0 ht1
      set yt : E := (1 - t) • xβ + t • y
      have hyt_dom : yt ∈ P.dom := P.hdom_convex hxβ hy (by linarith) ht0.le (by ring)
      have hyt_sub : yt - x = (xβ - x) + t • (y - xβ) := by
        simp only [yt, sub_smul, one_smul, smul_sub]
        abel
      have hq_le : 0 ≤ P.quadModel β x yt - P.quadModel β x xβ :=
        sub_nonneg.mpr (P.quadModel_proxStep_le hβ hx hyt_dom)
      have hψ_conv : P.ψ yt - P.ψ xβ ≤ t * (P.ψ y - P.ψ xβ) := by
        have h1 := P.hψ_convex.2 hxβ hy (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
        simp only [smul_eq_mul] at h1
        linarith
      have hnorm_exp : ‖yt - x‖ ^ 2 - ‖xβ - x‖ ^ 2 =
          2 * t * ⟪xβ - x, y - xβ⟫_ℝ + t ^ 2 * ‖y - xβ‖ ^ 2 := by
        rw [hyt_sub, norm_add_sq_real, inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht0.le, mul_pow]
        ring
      have hlin_exp : ⟪P.gradF x, yt - x⟫_ℝ - ⟪P.gradF x, xβ - x⟫_ℝ =
          t * ⟪P.gradF x, y - xβ⟫_ℝ := by
        rw [hyt_sub, inner_add_right, inner_smul_right]
        ring
      have hq_diff : P.quadModel β x yt - P.quadModel β x xβ =
          t * ⟪P.gradF x, y - xβ⟫_ℝ +
          (β / 2) * (2 * t * ⟪xβ - x, y - xβ⟫_ℝ + t ^ 2 * ‖y - xβ‖ ^ 2) +
          (P.ψ yt - P.ψ xβ) := by
        unfold quadModel
        have hbn : (β / 2) * ‖yt - x‖ ^ 2 - (β / 2) * ‖xβ - x‖ ^ 2 =
            (β / 2) * (2 * t * ⟪xβ - x, y - xβ⟫_ℝ + t ^ 2 * ‖y - xβ‖ ^ 2) := by
          rw [← mul_sub, hnorm_exp]
        linarith [hbn, hlin_exp]
      have hcomb : 0 ≤ t * (⟪P.gradF x, y - xβ⟫_ℝ + β * ⟪xβ - x, y - xβ⟫_ℝ +
          (P.ψ y - P.ψ xβ) + t * ((β / 2) * ‖y - xβ‖ ^ 2)) := by
        nlinarith [hq_le, hq_diff, hψ_conv]
      have hdiv : 0 ≤ ⟪P.gradF x, y - xβ⟫_ℝ + β * ⟪xβ - x, y - xβ⟫_ℝ +
          (P.ψ y - P.ψ xβ) + t * ((β / 2) * ‖y - xβ‖ ^ 2) :=
        nonneg_of_mul_nonneg_right hcomb ht0
      have hinner : ⟪P.gradF x + β • (xβ - x), y - xβ⟫_ℝ =
          ⟪P.gradF x, y - xβ⟫_ℝ + β * ⟪xβ - x, y - xβ⟫_ℝ := by
        rw [inner_add_left, real_inner_smul_left]
      linarith
    have h0 := nonneg_of_forall_pos_le_one (by positivity) hlim
    have hneg : P.gradF x + β • (xβ - x) = -(P.gradMap β x - P.gradF x) := by
      simp only [gradMap, xβ, smul_sub]
      abel
    rw [hneg, inner_neg_left] at h0
    linarith
  have hsubF : P.IsSubgradF xβ (P.gradF xβ - P.gradF x + P.gradMap β x) := by
    unfold IsSubgradF
    have heq : P.gradF xβ - P.gradF x + P.gradMap β x - P.gradF xβ = P.gradMap β x - P.gradF x := by
      abel
    rw [heq]
    exact hsubψ
  have hnorm : ‖P.gradF xβ - P.gradF x + P.gradMap β x‖ ≤ (1 + P.L / β) * ‖P.gradMap β x‖ := by
    have htri := norm_add_le (P.gradF xβ - P.gradF x) (P.gradMap β x)
    have hlip := P.hgrad_lip xβ hxβ x hx
    have hgm : ‖P.gradMap β x‖ = β * ‖xβ - x‖ := by
      rw [gradMap, norm_smul, Real.norm_of_nonneg hβ.le, norm_sub_rev]
    have hstep : ‖xβ - x‖ = (1 / β) * ‖P.gradMap β x‖ := by
      rw [hgm]
      field_simp [hβ.ne']
    calc ‖P.gradF xβ - P.gradF x + P.gradMap β x‖
        ≤ ‖P.gradF xβ - P.gradF x‖ + ‖P.gradMap β x‖ := htri
      _ ≤ P.L * ‖xβ - x‖ + ‖P.gradMap β x‖ := by linarith
      _ = P.L * ((1 / β) * ‖P.gradMap β x‖) + ‖P.gradMap β x‖ := by rw [hstep]
      _ = (1 + P.L / β) * ‖P.gradMap β x‖ := by ring
  exact ⟨hsubψ, hsubF, hnorm⟩

/-- **Lemma 1.2 (Interlacing Bounds: `‖G_β(x)‖² ≤ P_β(x) ≤ ‖s‖²` and `P_β(x_β) ≤ (1+L/β)²‖G_β(x)‖²`).** -/
theorem lemma_1_2_interlacing_aux (P : CompositeProblem E) {β : ℝ} (hβ : 0 < β) {x : E}
    (hx : x ∈ P.dom) :
    ‖P.gradMap β x‖ ^ 2 ≤ P.proxPL β x ∧
    (∀ s : E, P.IsSubgradF x s → P.proxPL β x ≤ ‖s‖ ^ 2) ∧
    P.proxPL β (P.proxStep β x) ≤ (1 + P.L / β) ^ 2 * ‖P.gradMap β x‖ ^ 2 := by
  set xβ := P.proxStep β x
  have hxβ : xβ ∈ P.dom := P.proxStep_mem hβ hx
  have h11 := P.lemma_1_1_prox_subgrad_aux hβ hx
  have hleft : ‖P.gradMap β x‖ ^ 2 ≤ P.proxPL β x := by
    have hψ := h11.1 x hx
    have hinner : ⟪P.gradMap β x - P.gradF x, x - xβ⟫_ℝ =
        (1 / β) * ‖P.gradMap β x‖ ^ 2 - ⟪P.gradF x, x - xβ⟫_ℝ := by
      rw [inner_sub_left, gradMap, real_inner_smul_left]
      have hgm : ‖β • (x - xβ)‖ ^ 2 = β ^ 2 * ‖x - xβ‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hβ.le, mul_pow]
      have hsq : ⟪x - xβ, x - xβ⟫_ℝ = ‖x - xβ‖ ^ 2 := real_inner_self_eq_norm_sq (x - xβ)
      rw [hsq, hgm]
      field_simp [hβ.ne']
    have hq_bound : P.quadModel β x xβ ≤ -(1 / (2 * β)) * ‖P.gradMap β x‖ ^ 2 := by
      unfold quadModel
      have hneg : ⟪P.gradF x, xβ - x⟫_ℝ = -⟪P.gradF x, x - xβ⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      have hnorm_eq : ‖xβ - x‖ ^ 2 = (1 / β ^ 2) * ‖P.gradMap β x‖ ^ 2 := by
        rw [norm_sub_rev, gradMap, norm_smul, Real.norm_of_nonneg hβ.le, mul_pow]
        simp only [xβ]
        field_simp [hβ.ne']
      rw [hneg, hnorm_eq]
      have hψ' : P.ψ xβ - P.ψ x ≤ ⟪P.gradF x, x - xβ⟫_ℝ - (1 / β) * ‖P.gradMap β x‖ ^ 2 := by
        linarith [hψ, hinner]
      have hcoef : (β / 2) * ((1 / β ^ 2) * ‖P.gradMap β x‖ ^ 2) - (1 / β) * ‖P.gradMap β x‖ ^ 2 =
          -(1 / (2 * β)) * ‖P.gradMap β x‖ ^ 2 := by
        field_simp [hβ.ne']
        ring
      linarith
    unfold proxPL
    have hmul := mul_le_mul_of_nonpos_left hq_bound (by linarith : -2 * β ≤ 0)
    have hrhs : -2 * β * (-(1 / (2 * β)) * ‖P.gradMap β x‖ ^ 2) = ‖P.gradMap β x‖ ^ 2 := by
      field_simp [hβ.ne']
    linarith
  have hright : ∀ s : E, P.IsSubgradF x s → P.proxPL β x ≤ ‖s‖ ^ 2 := by
    intro s hs
    have hψ : P.ψ x + ⟪s - P.gradF x, xβ - x⟫_ℝ ≤ P.ψ xβ := hs xβ hxβ
    have hq_ge : ⟪s, xβ - x⟫_ℝ + (β / 2) * ‖xβ - x‖ ^ 2 ≤ P.quadModel β x xβ := by
      unfold quadModel
      have hsub : ⟪s - P.gradF x, xβ - x⟫_ℝ = ⟪s, xβ - x⟫_ℝ - ⟪P.gradF x, xβ - x⟫_ℝ :=
        inner_sub_left s (P.gradF x) (xβ - x)
      linarith
    have hsq_nonneg : 0 ≤ ‖s + β • (xβ - x)‖ ^ 2 := sq_nonneg _
    have hexp : ‖s + β • (xβ - x)‖ ^ 2 =
        ‖s‖ ^ 2 + 2 * β * (⟪s, xβ - x⟫_ℝ + (β / 2) * ‖xβ - x‖ ^ 2) := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hβ.le, mul_pow]
      ring
    unfold proxPL
    nlinarith
  have hstep : P.proxPL β xβ ≤ (1 + P.L / β) ^ 2 * ‖P.gradMap β x‖ ^ 2 := by
    set vβ := P.gradF xβ - P.gradF x + P.gradMap β x
    have hv1 : P.proxPL β xβ ≤ ‖vβ‖ ^ 2 := by
      -- Apply the right inequality at `xβ ∈ P.dom`
      set xβ2 := P.proxStep β xβ
      have hxβ2 : xβ2 ∈ P.dom := P.proxStep_mem hβ hxβ
      have hψ : P.ψ xβ + ⟪vβ - P.gradF xβ, xβ2 - xβ⟫_ℝ ≤ P.ψ xβ2 := h11.2.1 xβ2 hxβ2
      have hq_ge : ⟪vβ, xβ2 - xβ⟫_ℝ + (β / 2) * ‖xβ2 - xβ‖ ^ 2 ≤ P.quadModel β xβ xβ2 := by
        unfold quadModel
        have hsub : ⟪vβ - P.gradF xβ, xβ2 - xβ⟫_ℝ =
            ⟪vβ, xβ2 - xβ⟫_ℝ - ⟪P.gradF xβ, xβ2 - xβ⟫_ℝ :=
          inner_sub_left vβ (P.gradF xβ) (xβ2 - xβ)
        linarith
      have hsq_nonneg : 0 ≤ ‖vβ + β • (xβ2 - xβ)‖ ^ 2 := sq_nonneg _
      have hexp : ‖vβ + β • (xβ2 - xβ)‖ ^ 2 =
          ‖vβ‖ ^ 2 + 2 * β * (⟪vβ, xβ2 - xβ⟫_ℝ + (β / 2) * ‖xβ2 - xβ‖ ^ 2) := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hβ.le, mul_pow]
        ring
      unfold proxPL
      nlinarith
    have hv2 : ‖vβ‖ ^ 2 ≤ ((1 + P.L / β) * ‖P.gradMap β x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg vβ) h11.2.2 2
    calc P.proxPL β xβ
        ≤ ‖vβ‖ ^ 2 := hv1
      _ ≤ ((1 + P.L / β) * ‖P.gradMap β x‖) ^ 2 := hv2
      _ = (1 + P.L / β) ^ 2 * ‖P.gradMap β x‖ ^ 2 := by ring
  exact ⟨hleft, hright, hstep⟩

/-- **Lemma 1.3 (Two-Sided Smoothness Bounds on `F(x) - F(x_β)`).** -/
theorem lemma_1_3_smoothness_bounds_aux (P : CompositeProblem E) {β : ℝ} (hβ : 0 < β) {x : E}
    (hx : x ∈ P.dom) :
    P.proxPL β x / (2 * β) + (β - P.L) / (2 * β ^ 2) * ‖P.gradMap β x‖ ^ 2 ≤
      P.obj x - P.obj (P.proxStep β x) ∧
    P.obj x - P.obj (P.proxStep β x) ≤
      P.proxPL β x / (2 * β) + (β + P.L) / (2 * β ^ 2) * ‖P.gradMap β x‖ ^ 2 := by
  set xβ := P.proxStep β x
  have hxβ : xβ ∈ P.dom := P.proxStep_mem hβ hx
  have hsm := abs_le.mp (P.smooth_quadratic_bounds hx hxβ)
  have hnorm_eq : ‖xβ - x‖ ^ 2 = ‖P.gradMap β x‖ ^ 2 / β ^ 2 := by
    rw [norm_sub_rev, gradMap, norm_smul, Real.norm_of_nonneg hβ.le, mul_pow]
    simp only [xβ]
    field_simp [hβ.ne']
  have hq_id : -⟪P.gradF x, xβ - x⟫_ℝ + (P.ψ x - P.ψ xβ) =
      P.proxPL β x / (2 * β) + ‖P.gradMap β x‖ ^ 2 / (2 * β) := by
    unfold proxPL quadModel
    rw [hnorm_eq]
    field_simp [hβ.ne']
    ring
  have hobj_id : P.obj x - P.obj xβ =
      -(P.f xβ - P.f x - ⟪P.gradF x, xβ - x⟫_ℝ) + (-⟪P.gradF x, xβ - x⟫_ℝ + (P.ψ x - P.ψ xβ)) := by
    unfold obj
    ring
  have hL_term : (P.L / 2) * ‖xβ - x‖ ^ 2 = P.L / (2 * β ^ 2) * ‖P.gradMap β x‖ ^ 2 := by
    rw [hnorm_eq]
    ring
  constructor
  · have h1 : P.proxPL β x / (2 * β) + ‖P.gradMap β x‖ ^ 2 / (2 * β) -
        P.L / (2 * β ^ 2) * ‖P.gradMap β x‖ ^ 2 ≤ P.obj x - P.obj xβ := by
      linarith [hsm.2, hq_id, hobj_id, hL_term]
    have h2 : P.proxPL β x / (2 * β) + (β - P.L) / (2 * β ^ 2) * ‖P.gradMap β x‖ ^ 2 =
        P.proxPL β x / (2 * β) + ‖P.gradMap β x‖ ^ 2 / (2 * β) -
        P.L / (2 * β ^ 2) * ‖P.gradMap β x‖ ^ 2 := by
      field_simp [hβ.ne']
      ring
    linarith
  · have h1 : P.obj x - P.obj xβ ≤
        P.proxPL β x / (2 * β) + ‖P.gradMap β x‖ ^ 2 / (2 * β) +
        P.L / (2 * β ^ 2) * ‖P.gradMap β x‖ ^ 2 := by
      linarith [hsm.1, hq_id, hobj_id, hL_term]
    have h2 : P.proxPL β x / (2 * β) + (β + P.L) / (2 * β ^ 2) * ‖P.gradMap β x‖ ^ 2 =
        P.proxPL β x / (2 * β) + ‖P.gradMap β x‖ ^ 2 / (2 * β) +
        P.L / (2 * β ^ 2) * ‖P.gradMap β x‖ ^ 2 := by
      field_simp [hβ.ne']
      ring
    linarith

lemma smoothness_bounds_L (P : CompositeProblem E) {x : E} (hx : x ∈ P.dom) :
    P.proxPL P.L x / (2 * P.L) ≤ P.obj x - P.obj (P.proxStep P.L x) ∧
    P.obj x - P.obj (P.proxStep P.L x) ≤
      P.proxPL P.L x / (2 * P.L) + ‖P.gradMap P.L x‖ ^ 2 / P.L ∧
    P.obj x - P.obj (P.proxStep P.L x) ≤ 3 / (2 * P.L) * P.proxPL P.L x := by
  have h13 := P.lemma_1_3_smoothness_bounds_aux P.hL hx
  have h12 := (P.lemma_1_2_interlacing_aux P.hL hx).1
  have hL_ne : P.L ≠ 0 := P.hL.ne'
  have hlower : P.proxPL P.L x / (2 * P.L) ≤ P.obj x - P.obj (P.proxStep P.L x) := by
    have hzero : (P.L - P.L) / (2 * P.L ^ 2) * ‖P.gradMap P.L x‖ ^ 2 = 0 := by ring
    linarith [h13.1]
  have hmid : P.obj x - P.obj (P.proxStep P.L x) ≤
      P.proxPL P.L x / (2 * P.L) + ‖P.gradMap P.L x‖ ^ 2 / P.L := by
    have heq : (P.L + P.L) / (2 * P.L ^ 2) * ‖P.gradMap P.L x‖ ^ 2 =
        ‖P.gradMap P.L x‖ ^ 2 / P.L := by
      field_simp [hL_ne]
      ring
    linarith [h13.2]
  have hupper : P.obj x - P.obj (P.proxStep P.L x) ≤ 3 / (2 * P.L) * P.proxPL P.L x := by
    have hdiv : ‖P.gradMap P.L x‖ ^ 2 / P.L ≤ P.proxPL P.L x / P.L :=
      div_le_div_of_nonneg_right h12 P.hL.le
    have hsum : P.proxPL P.L x / (2 * P.L) + P.proxPL P.L x / P.L =
        3 / (2 * P.L) * P.proxPL P.L x := by
      field_simp [hL_ne]
      ring
    linarith
  exact ⟨hlower, hmid, hupper⟩

/-- **Lemma 1.4(1) (Step-Size Scaling of `P_β`).** -/
lemma proxPL_scaling (P : CompositeProblem E) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    {x : E} (hx : x ∈ P.dom) :
    P.proxPL β₁ x ≤ P.proxPL β₂ x ∧ P.proxPL β₂ x ≤ (β₂ / β₁) * P.proxPL β₁ x := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  have hright : P.proxPL β₂ x ≤ (β₂ / β₁) * P.proxPL β₁ x := by
    set x₂ := P.proxStep β₂ x
    have hx₂ : x₂ ∈ P.dom := P.proxStep_mem hβ₂ hx
    have hq1 : P.quadModel β₁ x (P.proxStep β₁ x) ≤ P.quadModel β₁ x x₂ :=
      P.quadModel_proxStep_le hβ₁ hx hx₂
    have hq12 : P.quadModel β₁ x x₂ ≤ P.quadModel β₂ x x₂ := by
      unfold quadModel
      nlinarith [sq_nonneg ‖x₂ - x‖]
    have hq : P.quadModel β₁ x (P.proxStep β₁ x) ≤ P.quadModel β₂ x x₂ := hq1.trans hq12
    unfold proxPL
    have hmul := mul_le_mul_of_nonpos_left hq (by linarith : -2 * β₂ ≤ 0)
    have hrhs : -2 * β₂ * P.quadModel β₁ x (P.proxStep β₁ x) =
        (β₂ / β₁) * (-2 * β₁ * P.quadModel β₁ x (P.proxStep β₁ x)) := by
      field_simp [hβ₁.ne']
    linarith
  have hleft : P.proxPL β₁ x ≤ P.proxPL β₂ x := by
    set t := β₁ / β₂
    have ht0 : 0 < t := div_pos hβ₁ hβ₂
    have ht1 : t ≤ 1 := (div_le_one hβ₂).mpr hβ
    set x₁ := P.proxStep β₁ x
    have hx₁ : x₁ ∈ P.dom := P.proxStep_mem hβ₁ hx
    set yt : E := (1 - t) • x + t • x₁
    have hyt_dom : yt ∈ P.dom := P.hdom_convex hx hx₁ (by linarith) ht0.le (by ring)
    have hyt_sub : yt - x = t • (x₁ - x) := by
      simp only [yt, sub_smul, one_smul, smul_sub]
      abel
    have hψ_t : P.ψ yt - P.ψ x ≤ t * (P.ψ x₁ - P.ψ x) := by
      have h1 := P.hψ_convex.2 hx hx₁ (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
      simp only [smul_eq_mul] at h1
      linarith
    have hq_yt : P.quadModel β₂ x yt ≤ t * P.quadModel β₁ x x₁ := by
      unfold quadModel
      rw [hyt_sub, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
      have hcoef : (β₂ / 2) * (t ^ 2 * ‖x₁ - x‖ ^ 2) = t * ((β₁ / 2) * ‖x₁ - x‖ ^ 2) := by
        simp only [t]
        field_simp [hβ₂.ne']
      linarith
    have hq2 : P.quadModel β₂ x (P.proxStep β₂ x) ≤ t * P.quadModel β₁ x x₁ :=
      (P.quadModel_proxStep_le hβ₂ hx hyt_dom).trans hq_yt
    unfold proxPL
    have hmul := mul_le_mul_of_nonpos_left hq2 (by linarith : -2 * β₂ ≤ 0)
    have hrhs : -2 * β₂ * (t * P.quadModel β₁ x x₁) = -2 * β₁ * P.quadModel β₁ x x₁ := by
      simp only [t]
      field_simp [hβ₂.ne']
    linarith
  exact ⟨hleft, hright⟩

/-- **Lemma 1.4(2) (Universal Ceiling `μ_PL ≤ L` for Non-Constant `F`).** -/
lemma ppl_le_L (P : CompositeProblem E) {μ_PL : ℝ}
    (hnc : ∃ x ∈ P.dom, P.Fstar < P.obj x) (hppl : P.PPL P.L μ_PL) : μ_PL ≤ P.L := by
  rcases hnc with ⟨x, hx, hgt⟩
  have h1 := hppl x hx
  have h2 := (P.smoothness_bounds_L hx).1
  have h3 := P.Fstar_le (P.proxStep_mem P.hL hx)
  have hgap : 0 < P.obj x - P.Fstar := sub_pos.mpr hgt
  have hle : (1 / 2) * P.proxPL P.L x ≤ P.L * (P.obj x - P.Fstar) := by
    have h4 : P.proxPL P.L x / (2 * P.L) ≤ P.obj x - P.Fstar := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 P.hL.le
    have h6 : P.L * (P.proxPL P.L x / (2 * P.L)) = (1 / 2) * P.proxPL P.L x := by
      field_simp [P.hL.ne']
    linarith
  nlinarith

end CompositeProblem

/-! ## Public Target Statements & Proofs for Lemmas 1.1–1.4 -/

def spec_lemma_1_1_prox_subgrad : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : CompositeProblem E) {β : ℝ}, 0 < β → ∀ {x : E}, x ∈ P.dom →
    let xβ := P.proxStep β x
    let vβ := P.gradF xβ - P.gradF x + P.gradMap β x
    P.IsSubgradPsi xβ (P.gradMap β x - P.gradF x) ∧
    P.IsSubgradF xβ vβ ∧
    ‖vβ‖ ≤ (1 + P.L / β) * ‖P.gradMap β x‖

theorem lemma_1_1_prox_subgrad : spec_lemma_1_1_prox_subgrad := by
  intro E _ _ P β hβ x hx
  exact P.lemma_1_1_prox_subgrad_aux hβ hx

def spec_lemma_1_2_interlacing : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : CompositeProblem E) {β : ℝ}, 0 < β → ∀ {x : E}, x ∈ P.dom →
    ‖P.gradMap β x‖ ^ 2 ≤ P.proxPL β x ∧
    (∀ s : E, P.IsSubgradF x s → P.proxPL β x ≤ ‖s‖ ^ 2) ∧
    P.proxPL β (P.proxStep β x) ≤ (1 + P.L / β) ^ 2 * ‖P.gradMap β x‖ ^ 2

theorem lemma_1_2_interlacing : spec_lemma_1_2_interlacing := by
  intro E _ _ P β hβ x hx
  exact P.lemma_1_2_interlacing_aux hβ hx

def spec_lemma_1_3_smoothness_bounds : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : CompositeProblem E) {β : ℝ}, 0 < β → ∀ {x : E}, x ∈ P.dom →
    (P.proxPL β x / (2 * β) + (β - P.L) / (2 * β ^ 2) * ‖P.gradMap β x‖ ^ 2 ≤
      P.obj x - P.obj (P.proxStep β x)) ∧
    (P.obj x - P.obj (P.proxStep β x) ≤
      P.proxPL β x / (2 * β) + (β + P.L) / (2 * β ^ 2) * ‖P.gradMap β x‖ ^ 2) ∧
    (P.proxPL P.L x / (2 * P.L) ≤ P.obj x - P.obj (P.proxStep P.L x)) ∧
    (P.obj x - P.obj (P.proxStep P.L x) ≤ 3 / (2 * P.L) * P.proxPL P.L x)

theorem lemma_1_3_smoothness_bounds : spec_lemma_1_3_smoothness_bounds := by
  intro E _ _ P β hβ x hx
  have h1 := P.lemma_1_3_smoothness_bounds_aux hβ hx
  have h2 := P.smoothness_bounds_L hx
  exact ⟨h1.1, h1.2, h2.1, h2.2.2⟩

def spec_lemma_1_4_step_scaling_and_ceiling : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : CompositeProblem E),
    (∀ {β₁ β₂ : ℝ}, 0 < β₁ → β₁ ≤ β₂ → ∀ {x : E}, x ∈ P.dom →
      P.proxPL β₁ x ≤ P.proxPL β₂ x ∧ P.proxPL β₂ x ≤ (β₂ / β₁) * P.proxPL β₁ x) ∧
    (∀ {μ_PL : ℝ}, (∃ x ∈ P.dom, P.Fstar < P.obj x) → P.PPL P.L μ_PL → μ_PL ≤ P.L)

theorem lemma_1_4_step_scaling_and_ceiling : spec_lemma_1_4_step_scaling_and_ceiling := by
  intro E _ _ P
  exact ⟨fun {_ _} hβ₁ hβ {_} hx => P.proxPL_scaling hβ₁ hβ hx,
    fun {_} hnc hppl => P.ppl_le_L hnc hppl⟩

/-! ## Section 1.2: Theorem 1.1 — Resolution of Lin Xiao's Conjecture and Exactness Witnesses -/

def spec_theorem_1_1a_ppl_implies_sgmd : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : CompositeProblem E),
    (∀ {μ_PL : ℝ}, 0 < μ_PL → P.PPL P.L μ_PL → P.SGMD P.L (μ_PL / 4)) ∧
    (P.PPL P.L P.L → ∀ x ∈ P.dom, P.obj (P.proxStep P.L x) = P.Fstar)

theorem theorem_1_1a_ppl_implies_sgmd : spec_theorem_1_1a_ppl_implies_sgmd := by
  intro E _ _ P
  constructor
  · intro μ_PL _ hppl x hx
    have hxplus : P.proxStep P.L x ∈ P.dom := P.proxStep_mem P.hL hx
    have h1 := hppl (P.proxStep P.L x) hxplus
    have h2 := (P.lemma_1_2_interlacing_aux P.hL hx).2.2
    have hcoef : (1 + P.L / P.L) ^ 2 = (4 : ℝ) := by
      rw [div_self P.hL.ne']
      norm_num
    rw [hcoef] at h2
    linarith
  · intro hppl x hx
    have hxplus : P.proxStep P.L x ∈ P.dom := P.proxStep_mem P.hL hx
    have h1 := hppl x hx
    have h2 := (P.smoothness_bounds_L hx).1
    have h3 := P.Fstar_le hxplus
    have h4 : P.obj x - P.Fstar ≤ P.proxPL P.L x / (2 * P.L) := by
      have hdiv := div_le_div_of_nonneg_right h1 P.hL.le
      have hlhs : P.L * (P.obj x - P.Fstar) / P.L = P.obj x - P.Fstar :=
        mul_div_cancel_left₀ _ P.hL.ne'
      have hrhs : (1 / 2) * P.proxPL P.L x / P.L = P.proxPL P.L x / (2 * P.L) := by ring
      linarith
    linarith

def spec_theorem_1_1b_sgmd_implies_ppl : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : CompositeProblem E),
    (∀ {μ_GM : ℝ}, 0 < μ_GM → P.SGMD P.L μ_GM →
      P.PPL P.L (P.L * μ_GM / (P.L + 3 * μ_GM))) ∧
    ((∀ x ∈ P.dom, P.obj (P.proxStep P.L x) = P.Fstar) → P.PPL P.L (P.L / 3))

theorem theorem_1_1b_sgmd_implies_ppl : spec_theorem_1_1b_sgmd_implies_ppl := by
  intro E _ _ P
  constructor
  · intro μ_GM hμ hsgmd x hx
    have h13 := (P.smoothness_bounds_L hx).2.2
    have h12 := (P.lemma_1_2_interlacing_aux P.hL hx).1
    have hgm := hsgmd x hx
    have hgap : P.obj (P.proxStep P.L x) - P.Fstar ≤ P.proxPL P.L x / (2 * μ_GM) := by
      have h1 : μ_GM * (P.obj (P.proxStep P.L x) - P.Fstar) ≤ (1 / 2) * P.proxPL P.L x := by
        linarith
      have h2 := div_le_div_of_nonneg_right h1 hμ.le
      have hlhs : μ_GM * (P.obj (P.proxStep P.L x) - P.Fstar) / μ_GM =
          P.obj (P.proxStep P.L x) - P.Fstar := mul_div_cancel_left₀ _ hμ.ne'
      have hrhs : (1 / 2) * P.proxPL P.L x / μ_GM = P.proxPL P.L x / (2 * μ_GM) := by ring
      linarith
    have hsum : P.obj x - P.Fstar ≤ (3 / (2 * P.L) + 1 / (2 * μ_GM)) * P.proxPL P.L x := by
      have hdist : (3 / (2 * P.L) + 1 / (2 * μ_GM)) * P.proxPL P.L x =
          3 / (2 * P.L) * P.proxPL P.L x + P.proxPL P.L x / (2 * μ_GM) := by ring
      linarith
    have hdenom : 0 < P.L + 3 * μ_GM := by linarith [P.hL]
    have hcomb : (3 / (2 * P.L) + 1 / (2 * μ_GM)) = (P.L + 3 * μ_GM) / (2 * P.L * μ_GM) := by
      field_simp [P.hL.ne', hμ.ne']
      ring
    rw [hcomb] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg (mul_nonneg P.hL.le hμ.le) hdenom.le)
    have hrhs : P.L * μ_GM / (P.L + 3 * μ_GM) * ((P.L + 3 * μ_GM) / (2 * P.L * μ_GM) *
        P.proxPL P.L x) = (1 / 2) * P.proxPL P.L x := by
      rw [← mul_assoc]
      congr 1
      have hLne := P.hL.ne'
      have hμne := hμ.ne'
      have hdne := hdenom.ne'
      calc P.L * μ_GM / (P.L + 3 * μ_GM) * ((P.L + 3 * μ_GM) / (2 * P.L * μ_GM))
          = (P.L * μ_GM * (P.L + 3 * μ_GM)) / ((P.L + 3 * μ_GM) * (2 * P.L * μ_GM)) := by
              rw [div_mul_div_comm]
        _ = ((P.L + 3 * μ_GM) * (P.L * μ_GM)) / ((P.L + 3 * μ_GM) * (2 * (P.L * μ_GM))) := by ring
        _ = (P.L * μ_GM) / (2 * (P.L * μ_GM)) := mul_div_mul_left _ _ hdne
        _ = 1 / 2 := by field_simp [hLne, hμne]
    linarith
  · intro hzero x hx
    have h13 := (P.smoothness_bounds_L hx).2.2
    have hz := hzero x hx
    have hsum : P.obj x - P.Fstar ≤ 3 / (2 * P.L) * P.proxPL P.L x := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg P.hL.le (by norm_num : (0 : ℝ) ≤ 3))
    have hrhs : P.L / 3 * (3 / (2 * P.L) * P.proxPL P.L x) = (1 / 2) * P.proxPL P.L x := by
      field_simp [P.hL.ne']
    linarith

/-! ### 1D Calculus Helper for `C^{1,1}` Witnesses -/

/-- Convert `HasDerivAt f d x` on `ℝ` into `HasFDerivAt f (innerSL ℝ d) x`. -/
private lemma hasFDerivAt_innerSL_of_hasDerivAt {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    HasFDerivAt f (innerSL ℝ d) x := by
  have h1 := h.hasFDerivAt
  have heq : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d = innerSL ℝ d := by
    ext
    simp
  rwa [heq] at h1

/-- Quadratic remainder criterion for `HasDerivAt` at a gluing point `x₀`. -/
private lemma hasDerivAt_of_abs_sub_le_C_sq {f : ℝ → ℝ} {x₀ d C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y : ℝ, |f y - f x₀ - d * (y - x₀)| ≤ C * (y - x₀) ^ 2) :
    HasDerivAt f d x₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / (C + 1), div_pos hc (by linarith), ?_⟩
  intro h hh
  rw [Real.dist_eq, sub_zero] at hh
  have hb := hbound (x₀ + h)
  have hsub : x₀ + h - x₀ = h := by ring
  rw [hsub] at hb
  have hsmul : h • d = d * h := by simp [mul_comm]
  rw [hsmul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |f (x₀ + h) - f x₀ - d * h|
      ≤ C * h ^ 2 := hb
    _ = C * |h| * |h| := by rw [← sq_abs, sq]; ring
    _ ≤ c * |h| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg h)
        have h1 : C * |h| ≤ (C + 1) * |h| := by nlinarith [abs_nonneg h]
        have h2 : (C + 1) * |h| < c := by
          have := mul_lt_mul_of_pos_left hh (by linarith : 0 < C + 1)
          have heq : (C + 1) * (c / (C + 1)) = c := mul_div_cancel₀ c (by linarith)
          linarith
        linarith

/-! ### Exactness Witness 1: Attaining `μ_PL = μ`, `μ_KL = μ`, and `μ_GM = μ / 4` -/

section Witness1

/-- Piecewise `C^{1,1}` smooth component for Witness 1. -/
private def w1f (L μ y : ℝ) : ℝ :=
  if y ≤ 1 then -(L / 2) * y ^ 2 else -(L / 2) - L * (y - 1) + (μ / 2) * (y - 1) ^ 2

private def w1f' (L μ y : ℝ) : ℝ :=
  if y ≤ 1 then -L * y else -L + μ * (y - 1)

private def w1M (L μ : ℝ) : ℝ := (3 * L + μ) / (L - μ)

private def w1ψ (L μ y : ℝ) : ℝ :=
  max (-L * w1M L μ * (y - 1)) (-L * (y - 1))

private lemma w1f_hasDerivAt {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 < μ) (hμL : μ < L) (x : ℝ) :
    HasDerivAt (w1f L μ) (w1f' L μ x) x := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hev : w1f L μ =ᶠ[nhds x] fun y => -(L / 2) * y ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      simp [w1f, le_of_lt (mem_Iio.mp hy)]
    have hd : HasDerivAt (fun y : ℝ => -(L / 2) * y ^ 2) (-L * x) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := hasDerivAt_sq x
      convert h1.const_mul (-(L / 2)) using 1
      ring
    simpa [w1f', le_of_lt hlt] using hd.congr_of_eventuallyEq hev
  · have hbound : ∀ y : ℝ, |w1f L μ y - w1f L μ 1 - (-L) * (y - 1)| ≤ (L / 2) * (y - 1) ^ 2 := by
      intro y
      by_cases hy : y ≤ 1
      · simp only [w1f, hy, ↓reduceIte, le_refl]
        have heq : -(L / 2) * y ^ 2 - -(L / 2) * 1 ^ 2 - -L * (y - 1) = -(L / 2) * (y - 1) ^ 2 := by
          ring
        rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < L / 2), abs_of_nonneg (sq_nonneg _)]
      · simp only [w1f, hy, ↓reduceIte, le_refl]
        have heq : -(L / 2) - L * (y - 1) + μ / 2 * (y - 1) ^ 2 - -(L / 2) * 1 ^ 2 - -L * (y - 1) =
            (μ / 2) * (y - 1) ^ 2 := by ring
        rw [heq, abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg (y - 1)]
    have h1 := hasDerivAt_of_abs_sub_le_C_sq (by positivity : 0 ≤ L / 2) hbound
    simpa [w1f'] using h1
  · have hev : w1f L μ =ᶠ[nhds x] fun y => -(L / 2) - L * (y - 1) + (μ / 2) * (y - 1) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      simp [w1f, not_le.mpr (mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y : ℝ => -(L / 2) - L * (y - 1) + (μ / 2) * (y - 1) ^ 2)
        (-L + μ * (x - 1)) x := by
      have hlin : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have hsq : HasDerivAt (fun y : ℝ => (y - 1) ^ 2) (2 * (x - 1)) x := by
        simpa [sq, two_mul] using hlin.mul hlin
      have h1 : HasDerivAt (fun y : ℝ => -(L / 2) - L * (y - 1)) (-L) x := by
        simpa using (hasDerivAt_const x (-(L / 2))).sub (hlin.const_mul L)
      convert h1.add (hsq.const_mul (μ / 2)) using 1
      ring
    simpa [w1f', not_le.mpr hgt] using hd.congr_of_eventuallyEq hev

private lemma w1f'_lip {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 < μ) (hμL : μ < L) (x y : ℝ) :
    ‖w1f' L μ x - w1f' L μ y‖ ≤ L * ‖x - y‖ := by
  simp only [Real.norm_eq_abs]
  by_cases hx : x ≤ 1 <;> by_cases hy : y ≤ 1
  · simp only [w1f', hx, hy, ↓reduceIte]
    have heq : -L * x - -L * y = -L * (x - y) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hL]
  · push_neg at hy
    simp only [w1f', hx, not_le.mpr hy, ↓reduceIte]
    rw [abs_le]
    have hxy : |x - y| = y - x := by rw [abs_of_neg (by linarith)]; ring
    rw [hxy]
    constructor <;> nlinarith
  · push_neg at hx
    simp only [w1f', not_le.mpr hx, hy, ↓reduceIte]
    rw [abs_le]
    have hxy : |x - y| = x - y := abs_of_pos (by linarith)
    rw [hxy]
    constructor <;> nlinarith
  · push_neg at hx hy
    simp only [w1f', not_le.mpr hx, not_le.mpr hy, ↓reduceIte]
    have heq : -L + μ * (x - 1) - (-L + μ * (y - 1)) = μ * (x - y) := by ring
    rw [heq, abs_mul, abs_of_pos hμ0]
    exact mul_le_mul_of_nonneg_right hμL.le (abs_nonneg _)

private lemma w1M_gt_three {L μ : ℝ} (hμ0 : 0 < μ) (hμL : μ < L) :
    3 < w1M L μ := by
  unfold w1M
  rw [lt_div_iff₀ (by linarith : 0 < L - μ)]
  linarith

private lemma w1ψ_le_one {L μ y : ℝ} (hL : 0 < L) (hμ0 : 0 < μ) (hμL : μ < L) (hy : y ≤ 1) :
    w1ψ L μ y = -L * w1M L μ * (y - 1) := by
  have hM := w1M_gt_three hμ0 hμL
  unfold w1ψ
  have hge : 0 ≤ L * (w1M L μ - 1) * (1 - y) :=
    mul_nonneg (mul_nonneg hL.le (by linarith)) (by linarith)
  exact max_eq_left (by linarith)

private lemma w1ψ_ge_one {L μ y : ℝ} (hL : 0 < L) (hμ0 : 0 < μ) (hμL : μ < L) (hy : 1 ≤ y) :
    w1ψ L μ y = -L * (y - 1) := by
  have hM := w1M_gt_three hμ0 hμL
  unfold w1ψ
  have hge : 0 ≤ L * (w1M L μ - 1) * (y - 1) :=
    mul_nonneg (mul_nonneg hL.le (by linarith)) (by linarith)
  exact max_eq_right (by linarith)

private lemma w1ψ_convex {L μ : ℝ} : ConvexOn ℝ (Set.Ici (0 : ℝ)) (w1ψ L μ) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x _ y _ a b ha hb hab
  unfold w1ψ
  simp only [smul_eq_mul, max_le_iff]
  constructor
  · have h1 : -L * w1M L μ * (a * x + b * y - 1) =
        a * (-L * w1M L μ * (x - 1)) + b * (-L * w1M L μ * (y - 1)) := by
      have hsub : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
        calc a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
          _ = a * (x - 1) + b * (y - 1) := by ring
      rw [hsub]; ring
    rw [h1]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · have h1 : -L * (a * x + b * y - 1) =
        a * (-L * (x - 1)) + b * (-L * (y - 1)) := by
      have hsub : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
        calc a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
          _ = a * (x - 1) + b * (y - 1) := by ring
      rw [hsub]; ring
    rw [h1]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

private def witness1Problem {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 < μ) (hμL : μ < L) :
    CompositeProblem ℝ where
  dom := Set.Ici (0 : ℝ)
  f := w1f L μ
  gradF := w1f' L μ
  ψ := w1ψ L μ
  L := L
  hL := hL
  hdom_nonempty := ⟨0, mem_Ici.mpr (le_refl 0)⟩
  hdom_convex := convex_Ici 0
  hψ_convex := w1ψ_convex
  hf_deriv := fun x _ => hasFDerivAt_innerSL_of_hasDerivAt (w1f_hasDerivAt hL hμ0 hμL x)
  hgrad_lip := fun x _ y _ => w1f'_lip hL hμ0 hμL x y
  Fstar := -(L / 2) - 2 * L ^ 2 / μ
  hFstar_glb := by
    have hM := w1M_gt_three hμ0 hμL
    constructor
    · rintro _ ⟨y, hy, rfl⟩
      dsimp only
      by_cases hy1 : y ≤ 1
      · rw [w1ψ_le_one hL hμ0 hμL hy1]
        simp only [w1f, hy1, ↓reduceIte]
        have hy0 : (0 : ℝ) ≤ y := mem_Ici.mp hy
        have h1 : 0 ≤ (L / 2) * (1 - y ^ 2) := mul_nonneg (by positivity) (by nlinarith)
        have h2 : 0 ≤ -L * w1M L μ * (y - 1) := by
          have : 0 ≤ L * w1M L μ * (1 - y) :=
            mul_nonneg (mul_nonneg hL.le (by linarith)) (by linarith)
          linarith
        have h3 : 0 ≤ 2 * L ^ 2 / μ := by positivity
        linarith
      · push_neg at hy1
        rw [w1ψ_ge_one hL hμ0 hμL hy1.le]
        simp only [w1f, not_le.mpr hy1, ↓reduceIte]
        have hsq : 0 ≤ (μ / 2) * ((y - 1) - 2 * L / μ) ^ 2 := by positivity
        have hexp : -(L / 2) - L * (y - 1) + μ / 2 * (y - 1) ^ 2 + -L * (y - 1) -
            (-(L / 2) - 2 * L ^ 2 / μ) = (μ / 2) * ((y - 1) - 2 * L / μ) ^ 2 := by
          field_simp [hμ0.ne']
          ring
        linarith
    · intro b hb
      set xstar := 1 + 2 * L / μ
      have hxs1 : 1 < xstar := by
        have : 0 < 2 * L / μ := by positivity
        linarith
      have hxs0 : xstar ∈ Set.Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
      have hval : w1f L μ xstar + w1ψ L μ xstar = -(L / 2) - 2 * L ^ 2 / μ := by
        rw [w1ψ_ge_one hL hμ0 hμL hxs1.le]
        simp only [w1f, not_le.mpr hxs1, ↓reduceIte, xstar]
        field_simp [hμ0.ne']
        ring
      exact hval ▸ hb ⟨xstar, hxs0, rfl⟩
  hprox := by
    intro β hβ x _
    have hM := w1M_gt_three hμ0 hμL
    set yL := x + (L * w1M L μ - w1f' L μ x) / β
    set yR := x + (L - w1f' L μ x) / β
    by_cases h1 : yL ≤ 1
    · refine ⟨max 0 yL, mem_Ici.mpr (le_max_left _ _), ?_⟩
      intro y hy
      have hz_le1 : max 0 yL ≤ 1 := max_le (by norm_num) h1
      rw [w1ψ_le_one hL hμ0 hμL hz_le1]
      have hψy_ge : -L * w1M L μ * (y - 1) ≤ w1ψ L μ y := le_max_left _ _
      simp only [real_inner_mul, Real.norm_eq_abs, sq_abs]
      have hgrad_id : w1f' L μ x - L * w1M L μ = -β * (yL - x) := by
        simp only [yL]; field_simp [hβ.ne']; ring
      have hquad : ∀ u : ℝ,
          (u - x) * w1f' L μ x + β / 2 * (u - x) ^ 2 + (-L * w1M L μ * (u - 1)) =
          (β / 2) * (u - yL) ^ 2 - (β / 2) * (yL - x) ^ 2 - L * w1M L μ * (x - 1) := by
        intro u
        calc (u - x) * w1f' L μ x + β / 2 * (u - x) ^ 2 + (-L * w1M L μ * (u - 1))
            = (u - x) * (w1f' L μ x - L * w1M L μ) + β / 2 * (u - x) ^ 2 - L * w1M L μ * (x - 1) := by ring
          _ = (u - x) * (-β * (yL - x)) + β / 2 * (u - x) ^ 2 - L * w1M L μ * (x - 1) := by rw [hgrad_id]
          _ = (β / 2) * (u - yL) ^ 2 - (β / 2) * (yL - x) ^ 2 - L * w1M L μ * (x - 1) := by ring
      have hcmp : (max 0 yL - yL) ^ 2 ≤ (y - yL) ^ 2 := by
        rcases le_or_gt yL 0 with hle0 | hgt0
        · rw [max_eq_left hle0]
          have hy0 : (0 : ℝ) ≤ y := mem_Ici.mp hy
          nlinarith
        · rw [max_eq_right hgt0.le]
          nlinarith [sq_nonneg (y - yL)]
      have hdiff := mul_le_mul_of_nonneg_left hcmp (by positivity : 0 ≤ β / 2)
      linarith [hquad (max 0 yL), hquad y, hψy_ge]
    · push_neg at h1
      by_cases h2 : 1 ≤ yR
      · refine ⟨yR, mem_Ici.mpr (by linarith), ?_⟩
        intro y _
        rw [w1ψ_ge_one hL hμ0 hμL h2]
        have hψy_ge : -L * (y - 1) ≤ w1ψ L μ y := le_max_right _ _
        simp only [real_inner_mul, Real.norm_eq_abs, sq_abs]
        have hgrad_id : w1f' L μ x - L = -β * (yR - x) := by
          simp only [yR]; field_simp [hβ.ne']; ring
        have hquad : ∀ u : ℝ,
            (u - x) * w1f' L μ x + β / 2 * (u - x) ^ 2 + (-L * (u - 1)) =
            (β / 2) * (u - yR) ^ 2 - (β / 2) * (yR - x) ^ 2 - L * (x - 1) := by
          intro u
          calc (u - x) * w1f' L μ x + β / 2 * (u - x) ^ 2 + (-L * (u - 1))
              = (u - x) * (w1f' L μ x - L) + β / 2 * (u - x) ^ 2 - L * (x - 1) := by ring
            _ = (u - x) * (-β * (yR - x)) + β / 2 * (u - x) ^ 2 - L * (x - 1) := by rw [hgrad_id]
            _ = (β / 2) * (u - yR) ^ 2 - (β / 2) * (yR - x) ^ 2 - L * (x - 1) := by ring
        have hsq : 0 ≤ (β / 2) * (y - yR) ^ 2 := by positivity
        linarith [hquad yR, hquad y, hψy_ge]
      · push_neg at h2
        refine ⟨1, mem_Ici.mpr (by norm_num), ?_⟩
        intro y _
        simp only [real_inner_mul, Real.norm_eq_abs, sq_abs]
        have hψ1 : w1ψ L μ 1 = 0 := by simp [w1ψ]
        rw [hψ1]
        by_cases hy1 : y ≤ 1
        · rw [w1ψ_le_one hL hμ0 hμL hy1]
          have hgrad_id : w1f' L μ x - L * w1M L μ = -β * (yL - x) := by
            simp only [yL]; field_simp [hβ.ne']; ring
          have hquad : ∀ u : ℝ,
              (u - x) * w1f' L μ x + β / 2 * (u - x) ^ 2 + (-L * w1M L μ * (u - 1)) =
              (β / 2) * (u - yL) ^ 2 - (β / 2) * (yL - x) ^ 2 - L * w1M L μ * (x - 1) := by
            intro u
            calc (u - x) * w1f' L μ x + β / 2 * (u - x) ^ 2 + (-L * w1M L μ * (u - 1))
                = (u - x) * (w1f' L μ x - L * w1M L μ) + β / 2 * (u - x) ^ 2 - L * w1M L μ * (x - 1) := by ring
              _ = (u - x) * (-β * (yL - x)) + β / 2 * (u - x) ^ 2 - L * w1M L μ * (x - 1) := by rw [hgrad_id]
              _ = (β / 2) * (u - yL) ^ 2 - (β / 2) * (yL - x) ^ 2 - L * w1M L μ * (x - 1) := by ring
          have h1z : (1 - x) * w1f' L μ x + β / 2 * (1 - x) ^ 2 + 0 =
              (β / 2) * (1 - yL) ^ 2 - (β / 2) * (yL - x) ^ 2 - L * w1M L μ * (x - 1) := by
            simpa using hquad 1
          have hcmp : (1 - yL) ^ 2 ≤ (y - yL) ^ 2 := by nlinarith
          have hdiff := mul_le_mul_of_nonneg_left hcmp (by positivity : 0 ≤ β / 2)
          linarith [h1z, hquad y]
        · push_neg at hy1
          rw [w1ψ_ge_one hL hμ0 hμL hy1.le]
          have hgrad_id : w1f' L μ x - L = -β * (yR - x) := by
            simp only [yR]; field_simp [hβ.ne']; ring
          have hquad : ∀ u : ℝ,
              (u - x) * w1f' L μ x + β / 2 * (u - x) ^ 2 + (-L * (u - 1)) =
              (β / 2) * (u - yR) ^ 2 - (β / 2) * (yR - x) ^ 2 - L * (x - 1) := by
            intro u
            calc (u - x) * w1f' L μ x + β / 2 * (u - x) ^ 2 + (-L * (u - 1))
                = (u - x) * (w1f' L μ x - L) + β / 2 * (u - x) ^ 2 - L * (x - 1) := by ring
              _ = (u - x) * (-β * (yR - x)) + β / 2 * (u - x) ^ 2 - L * (x - 1) := by rw [hgrad_id]
              _ = (β / 2) * (u - yR) ^ 2 - (β / 2) * (yR - x) ^ 2 - L * (x - 1) := by ring
          have h1z : (1 - x) * w1f' L μ x + β / 2 * (1 - x) ^ 2 + 0 =
              (β / 2) * (1 - yR) ^ 2 - (β / 2) * (yR - x) ^ 2 - L * (x - 1) := by
            simpa using hquad 1
          have hcmp : (1 - yR) ^ 2 ≤ (y - yR) ^ 2 := by nlinarith
          have hdiff := mul_le_mul_of_nonneg_left hcmp (by positivity : 0 ≤ β / 2)
          linarith [h1z, hquad y]

private lemma witness1_proxStep_ge_one {L μ x : ℝ} (hL : 0 < L) (hμ0 : 0 < μ) (hμL : μ < L)
    (hx : 1 ≤ x) :
    (witness1Problem hL hμ0 hμL).proxStep L x = 1 + (1 - μ / L) * (x - 1) + 2 := by
  let P := witness1Problem hL hμ0 hμL
  set ystar := 1 + (1 - μ / L) * (x - 1) + 2
  have hystar_ge1 : 1 ≤ ystar := by
    have h1 : 0 ≤ (1 - μ / L) * (x - 1) := by
      have : μ / L < 1 := (div_lt_one hL).mpr hμL
      nlinarith
    linarith
  have hx_dom : x ∈ P.dom := mem_Ici.mpr (by linarith)
  apply P.proxStep_eq_of_isProxStep hL hx_dom
  refine ⟨mem_Ici.mpr (by linarith), ?_⟩
  intro y _
  simp only [CompositeProblem.quadModel, P, witness1Problem, real_inner_mul,
    Real.norm_eq_abs, sq_abs]
  rw [w1ψ_ge_one hL hμ0 hμL hystar_ge1]
  have hψy : -L * (y - 1) ≤ w1ψ L μ y := le_max_right _ _
  have hf' : w1f' L μ x = -L + μ * (x - 1) := by
    by_cases hx1 : x = 1
    · subst hx1; simp [w1f']
    · have hgt : 1 < x := lt_of_le_of_ne hx (Ne.symm hx1)
      simp [w1f', not_le.mpr hgt]
  rw [hf']
  have hdiff : ((y - x) * (-L + μ * (x - 1)) + L / 2 * (y - x) ^ 2 + (-L * (y - 1))) -
      ((ystar - x) * (-L + μ * (x - 1)) + L / 2 * (ystar - x) ^ 2 + (-L * (ystar - 1))) =
      (L / 2) * (y - ystar) ^ 2 := by
    simp only [ystar]
    field_simp [hL.ne']
    ring
  have hsq : 0 ≤ (L / 2) * (y - ystar) ^ 2 := by positivity
  linarith

private lemma witness1_proxStep_lt_one {L μ x : ℝ} (hL : 0 < L) (hμ0 : 0 < μ) (hμL : μ < L)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (witness1Problem hL hμ0 hμL).proxStep L x = 1 + 2 * x := by
  let P := witness1Problem hL hμ0 hμL
  set ystar := 1 + 2 * x
  have hystar_ge1 : 1 ≤ ystar := by linarith
  have hx_dom : x ∈ P.dom := mem_Ici.mpr hx0
  apply P.proxStep_eq_of_isProxStep hL hx_dom
  refine ⟨mem_Ici.mpr (by linarith), ?_⟩
  intro y _
  simp only [CompositeProblem.quadModel, P, witness1Problem, real_inner_mul,
    Real.norm_eq_abs, sq_abs]
  rw [w1ψ_ge_one hL hμ0 hμL hystar_ge1]
  have hψy : -L * (y - 1) ≤ w1ψ L μ y := le_max_right _ _
  have hf' : w1f' L μ x = -L * x := by simp [w1f', hx1]
  rw [hf']
  have hdiff : ((y - x) * (-L * x) + L / 2 * (y - x) ^ 2 + (-L * (y - 1))) -
      ((ystar - x) * (-L * x) + L / 2 * (ystar - x) ^ 2 + (-L * (ystar - 1))) =
      (L / 2) * (y - ystar) ^ 2 := by
    simp only [ystar]
    ring
  have hsq : 0 ≤ (L / 2) * (y - ystar) ^ 2 := by positivity
  linarith

end Witness1

def spec_theorem_1_1a_witness_exact : Prop :=
  ∀ {L μ : ℝ}, 0 < L → 0 < μ → μ < L →
    ∃ P : CompositeProblem ℝ, P.L = L ∧
      (P.PPL L μ ∧ ∀ μ' : ℝ, μ < μ' → ¬ P.PPL L μ') ∧
      (P.SGMD L (μ / 4) ∧ ∀ μ' : ℝ, μ / 4 < μ' → ¬ P.SGMD L μ') ∧
      (P.KLHalf μ ∧ ∀ μ' : ℝ, μ < μ' → ¬ P.KLHalf μ')

theorem theorem_1_1a_witness_exact : spec_theorem_1_1a_witness_exact := by
  intro L μ hL hμ0 hμL
  let P := witness1Problem hL hμ0 hμL
  have hPPL : P.PPL L μ := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := mem_Ici.mp hx
    by_cases hx1 : x ≤ 1
    · have hT := witness1_proxStep_lt_one hL hμ0 hμL hx0 hx1
      have hq : P.quadModel L x (1 + 2 * x) =
          L * (1 - x ^ 2) / 2 - 2 * L * x - L * w1M L μ * (1 - x) := by
        simp only [CompositeProblem.quadModel, P, witness1Problem, real_inner_mul,
          Real.norm_eq_abs, sq_abs]
        rw [w1ψ_ge_one hL hμ0 hμL (by linarith), w1ψ_le_one hL hμ0 hμL hx1]
        simp only [w1f', hx1, ↓reduceIte]
        ring
      have hP_val : (1 / 2) * P.proxPL L x =
          L ^ 2 * (w1M L μ * (1 - x) + 2 * x + x ^ 2 / 2 - 1 / 2) := by
        unfold CompositeProblem.proxPL
        rw [hT, hq]
        ring
      have hgap : P.obj x - P.Fstar =
          L * w1M L μ * (1 - x) + (L / 2) * (1 - x ^ 2) + 2 * L ^ 2 / μ := by
        simp only [CompositeProblem.obj, P, witness1Problem, w1f, hx1, ↓reduceIte]
        rw [w1ψ_le_one hL hμ0 hμL hx1]
        ring
      have hdiff : (1 / 2) * P.proxPL L x - μ * (P.obj x - P.Fstar) =
          L * (1 - x) * ((L - μ) * w1M L μ - (L * (5 + x) + μ * (1 + x)) / 2) := by
        rw [hP_val, hgap]
        field_simp [hμ0.ne']
        ring
      have hM_eq : (L - μ) * w1M L μ = 3 * L + μ := by
        unfold w1M
        exact mul_div_cancel₀ _ (by linarith)
      rw [hM_eq] at hdiff
      have hbrack : 0 ≤ (3 * L + μ) - (L * (5 + x) + μ * (1 + x)) / 2 := by nlinarith
      have hprod : 0 ≤ L * (1 - x) * ((3 * L + μ) - (L * (5 + x) + μ * (1 + x)) / 2) :=
        mul_nonneg (mul_nonneg hL.le (by linarith)) hbrack
      linarith
    · push_neg at hx1
      have hT := witness1_proxStep_ge_one hL hμ0 hμL hx1.le
      have hP_val : (1 / 2) * P.proxPL L x = (1 / 2) * (μ * (x - 1) - 2 * L) ^ 2 := by
        unfold CompositeProblem.proxPL
        rw [hT]
        simp only [CompositeProblem.quadModel, P, witness1Problem, real_inner_mul,
          Real.norm_eq_abs, sq_abs]
        have hge : 1 ≤ 1 + (1 - μ / L) * (x - 1) + 2 := by
          have : μ / L < 1 := (div_lt_one hL).mpr hμL
          nlinarith
        rw [w1ψ_ge_one hL hμ0 hμL hge, w1ψ_ge_one hL hμ0 hμL hx1.le]
        simp only [w1f', not_le.mpr hx1, ↓reduceIte]
        field_simp [hL.ne']
        ring
      have hgap : P.obj x - P.Fstar = (1 / (2 * μ)) * (μ * (x - 1) - 2 * L) ^ 2 := by
        simp only [CompositeProblem.obj, P, witness1Problem, w1f, not_le.mpr hx1, ↓reduceIte]
        rw [w1ψ_ge_one hL hμ0 hμL hx1.le]
        field_simp [hμ0.ne']
        ring
      rw [hP_val, hgap]
      have heq : μ * (1 / (2 * μ) * (μ * (x - 1) - 2 * L) ^ 2) =
          (1 / 2) * (μ * (x - 1) - 2 * L) ^ 2 := by
        field_simp [hμ0.ne']
      linarith
  -- Compute exact values at x = 1 and x = 0 for tightness
  have hx1_dom : (1 : ℝ) ∈ P.dom := mem_Ici.mpr (by norm_num)
  have hx0_dom : (0 : ℝ) ∈ P.dom := mem_Ici.mpr (le_refl 0)
  have hgap1 : P.obj 1 - P.Fstar = 2 * L ^ 2 / μ := by
    simp only [CompositeProblem.obj, P, witness1Problem, w1f, le_refl, ↓reduceIte, w1ψ,
      sub_self, mul_zero, max_self]
    ring
  have hP1 : (1 / 2) * P.proxPL L 1 = 2 * L ^ 2 := by
    have hT1 := witness1_proxStep_lt_one hL hμ0 hμL (by norm_num) (le_refl 1)
    unfold CompositeProblem.proxPL
    rw [hT1]
    simp only [CompositeProblem.quadModel, P, witness1Problem, real_inner_mul,
      Real.norm_eq_abs, sq_abs]
    rw [w1ψ_ge_one hL hμ0 hμL (by norm_num)]
    simp [w1f', w1ψ]
    ring
  have hSGMD : P.SGMD L (μ / 4) := (theorem_1_1a_ppl_implies_sgmd P).1 hμ0 hPPL
  have hKL : P.KLHalf μ := fun x hx s hs => by
    have h1 := hPPL x hx
    have h2 := (P.lemma_1_2_interlacing_aux hL hx).2.1 s hs
    linarith
  refine ⟨P, rfl, ⟨hPPL, ?_⟩, ⟨hSGMD, ?_⟩, ⟨hKL, ?_⟩⟩
  · intro μ' hμ' hppl'
    have h1 := hppl' 1 hx1_dom
    rw [hgap1, hP1] at h1
    have h2 : μ * (2 * L ^ 2 / μ) = 2 * L ^ 2 := by field_simp [hμ0.ne']
    have hpos : 0 < 2 * L ^ 2 / μ := by positivity
    nlinarith
  · intro μ' hμ' hsgmd'
    have h1 := hsgmd' 0 hx0_dom
    have hT0 : P.proxStep L 0 = 1 := by
      simpa using witness1_proxStep_lt_one hL hμ0 hμL (le_refl 0) (by norm_num)
    have hG0 : ‖P.gradMap L 0‖ ^ 2 = L ^ 2 := by
      simp only [CompositeProblem.gradMap, hT0, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      ring
    rw [hT0, hgap1, hG0] at h1
    have h2 : (μ / 4) * (2 * L ^ 2 / μ) = (1 / 2) * L ^ 2 := by field_simp [hμ0.ne']; ring
    have hpos : 0 < 2 * L ^ 2 / μ := by positivity
    nlinarith
  · intro μ' hμ' hkl'
    have hsub : P.IsSubgradF 1 (-2 * L) := by
      intro y _
      simp only [P, witness1Problem, real_inner_mul, w1f', le_refl, ↓reduceIte]
      have hψ1 : w1ψ L μ 1 = 0 := by simp [w1ψ]
      rw [hψ1]
      have hge : -L * (y - 1) ≤ w1ψ L μ y := le_max_right _ _
      linarith
    have h1 := hkl' 1 hx1_dom (-2 * L) hsub
    rw [hgap1] at h1
    have hnorm : (1 / 2) * ‖(-2 * L : ℝ)‖ ^ 2 = 2 * L ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    rw [hnorm] at h1
    have h2 : μ * (2 * L ^ 2 / μ) = 2 * L ^ 2 := by field_simp [hμ0.ne']
    have hpos : 0 < 2 * L ^ 2 / μ := by positivity
    nlinarith

/-! ### Exactness Witness 2: Attaining `μ_GM` and `μ_PL = L μ_GM / (L + 3 μ_GM)` (and `μ_GM = ∞` → `L / 3`) -/

section Witness2

private def w2f (L y : ℝ) : ℝ :=
  if y ≤ 2 then -(L / 2) * y ^ 2 else -2 * L - 2 * L * (y - 2)

private def w2f' (L y : ℝ) : ℝ :=
  if y ≤ 2 then -L * y else -2 * L

private lemma w2f_hasDerivAt {L : ℝ} (hL : 0 < L) (x : ℝ) :
    HasDerivAt (w2f L) (w2f' L x) x := by
  rcases lt_trichotomy x 2 with hlt | rfl | hgt
  · have hev : w2f L =ᶠ[nhds x] fun y => -(L / 2) * y ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      simp [w2f, le_of_lt (mem_Iio.mp hy)]
    have hd : HasDerivAt (fun y : ℝ => -(L / 2) * y ^ 2) (-L * x) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := hasDerivAt_sq x
      convert h1.const_mul (-(L / 2)) using 1
      ring
    simpa [w2f', le_of_lt hlt] using hd.congr_of_eventuallyEq hev
  · have hbound : ∀ y : ℝ, |w2f L y - w2f L 2 - (-2 * L) * (y - 2)| ≤ (L / 2) * (y - 2) ^ 2 := by
      intro y
      by_cases hy : y ≤ 2
      · simp only [w2f, hy, ↓reduceIte, le_refl]
        have heq : -(L / 2) * y ^ 2 - -(L / 2) * 2 ^ 2 - -2 * L * (y - 2) = -(L / 2) * (y - 2) ^ 2 := by
          ring
        rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < L / 2), abs_of_nonneg (sq_nonneg _)]
      · simp only [w2f, hy, ↓reduceIte, le_refl]
        have heq : -2 * L - 2 * L * (y - 2) - -(L / 2) * 2 ^ 2 - -2 * L * (y - 2) = 0 := by ring
        rw [heq, abs_zero]
        positivity
    have h1 := hasDerivAt_of_abs_sub_le_C_sq (by positivity : 0 ≤ L / 2) hbound
    convert h1 using 1
    simp only [w2f', le_refl, ↓reduceIte]
    ring
  · have hev : w2f L =ᶠ[nhds x] fun y => -2 * L - 2 * L * (y - 2) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      simp [w2f, not_le.mpr (mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y : ℝ => -2 * L - 2 * L * (y - 2)) (-2 * L) x := by
      have hlin : HasDerivAt (fun y : ℝ => y - 2) 1 x := (hasDerivAt_id x).sub_const 2
      simpa using (hasDerivAt_const x (-2 * L)).sub (hlin.const_mul (2 * L))
    simpa [w2f', not_le.mpr hgt] using hd.congr_of_eventuallyEq hev

private lemma w2f'_lip {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    ‖w2f' L x - w2f' L y‖ ≤ L * ‖x - y‖ := by
  simp only [Real.norm_eq_abs]
  by_cases hx : x ≤ 2 <;> by_cases hy : y ≤ 2
  · simp only [w2f', hx, hy, ↓reduceIte]
    have heq : -L * x - -L * y = -L * (x - y) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hL]
  · push_neg at hy
    simp only [w2f', hx, not_le.mpr hy, ↓reduceIte]
    have hxy : |x - y| = y - x := by rw [abs_of_neg (by linarith)]; ring
    rw [hxy, abs_le]
    constructor <;> nlinarith
  · push_neg at hx
    simp only [w2f', not_le.mpr hx, hy, ↓reduceIte]
    have hxy : |x - y| = x - y := abs_of_pos (by linarith)
    rw [hxy, abs_le]
    constructor <;> nlinarith
  · push_neg at hx hy
    simp only [w2f', not_le.mpr hx, not_le.mpr hy, ↓reduceIte, sub_self, abs_zero]
    positivity

/-- Projected-quadratic minimizer on `[1, b]` with `1 ≤ b`. -/
private lemma interval_quad_min {b β x g : ℝ} (hb : 1 ≤ b) (hβ : 0 < β) :
    let u := x - g / β
    let z := max 1 (min b u)
    z ∈ Set.Icc (1 : ℝ) b ∧ ∀ y ∈ Set.Icc (1 : ℝ) b,
      (z - x) * g + (β / 2) * (z - x) ^ 2 ≤ (y - x) * g + (β / 2) * (y - x) ^ 2 := by
  set u := x - g / β
  set z := max 1 (min b u)
  have hz_mem : z ∈ Set.Icc (1 : ℝ) b := ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩
  refine ⟨hz_mem, ?_⟩
  intro y hy
  have hg : g = -β * (u - x) := by simp only [u]; field_simp [hβ.ne']; ring
  have hquad : ∀ v : ℝ,
      (v - x) * g + (β / 2) * (v - x) ^ 2 = (β / 2) * (v - u) ^ 2 - (β / 2) * (u - x) ^ 2 := by
    intro v
    rw [hg]
    ring
  rw [hquad z, hquad y]
  have hcmp : (z - u) ^ 2 ≤ (y - u) ^ 2 := by
    rcases le_or_gt u 1 with hu1 | hu1
    · have hz1 : z = 1 := by simp [z, min_eq_right (le_trans hu1 hb), max_eq_left hu1]
      rw [hz1]
      nlinarith [hy.1]
    · rcases le_or_gt b u with hbu | hub
      · have hzb : z = b := by simp [z, min_eq_left hbu, max_eq_right hb]
        rw [hzb]
        nlinarith [hy.2]
      · have hzu : z = u := by simp [z, min_eq_right hub.le, max_eq_right hu1.le]
        rw [hzu]
        nlinarith [sq_nonneg (y - u)]
  have hmul := mul_le_mul_of_nonneg_left hcmp (by positivity : 0 ≤ β / 2)
  linarith

private def witness2Problem {L b : ℝ} (hL : 0 < L) (hb : 2 ≤ b) : CompositeProblem ℝ where
  dom := Set.Icc (1 : ℝ) b
  f := w2f L
  gradF := w2f' L
  ψ := fun _ => 0
  L := L
  hL := hL
  hdom_nonempty := ⟨1, le_refl 1, by linarith⟩
  hdom_convex := convex_Icc 1 b
  hψ_convex := convexOn_const 0 (convex_Icc 1 b)
  hf_deriv := fun x _ => hasFDerivAt_innerSL_of_hasDerivAt (w2f_hasDerivAt hL x)
  hgrad_lip := fun x _ y _ => w2f'_lip hL x y
  Fstar := -2 * L - 2 * L * (b - 2)
  hFstar_glb := by
    constructor
    · rintro _ ⟨y, hy, rfl⟩
      simp only [add_zero]
      by_cases hy2 : y ≤ 2
      · simp only [w2f, hy2, ↓reduceIte]
        have h4 : 0 ≤ 4 - y ^ 2 := by nlinarith [hy.1, hy2]
        have h1 : 0 ≤ (L / 2) * (4 - y ^ 2) := mul_nonneg (by positivity) h4
        have h2 : 0 ≤ 2 * L * (b - 2) := mul_nonneg (by positivity) (by linarith)
        linarith
      · push_neg at hy2
        simp only [w2f, not_le.mpr hy2, ↓reduceIte]
        have h2 : 0 ≤ 2 * L * (b - y) := mul_nonneg (by positivity) (by linarith [hy.2])
        linarith
    · intro c hc
      have hb_mem : b ∈ Set.Icc (1 : ℝ) b := ⟨by linarith, le_refl b⟩
      have hval : w2f L b + 0 = -2 * L - 2 * L * (b - 2) := by
        by_cases hbeq : b = 2
        · subst hbeq; simp [w2f]; ring
        · have hgt : 2 < b := lt_of_le_of_ne hb (Ne.symm hbeq)
          simp [w2f, not_le.mpr hgt]
      exact hval ▸ hc ⟨b, hb_mem, rfl⟩
  hprox := by
    intro β hβ x _
    have hmin := interval_quad_min (by linarith : (1 : ℝ) ≤ b) hβ (x := x) (g := w2f' L x)
    refine ⟨_, hmin.1, ?_⟩
    intro y hy
    simpa [real_inner_mul, Real.norm_eq_abs, sq_abs] using hmin.2 y hy

private lemma witness2_proxStep {L b x : ℝ} (hL : 0 < L) (hb : 2 ≤ b)
    (hx : x ∈ Set.Icc (1 : ℝ) b) :
    (witness2Problem hL hb).proxStep L x = min b (x - w2f' L x / L) := by
  let P := witness2Problem hL hb
  have hu_ge1 : 1 ≤ x - w2f' L x / L := by
    by_cases hx2 : x ≤ 2
    · simp only [w2f', hx2, ↓reduceIte]
      have heq : x - -L * x / L = 2 * x := by field_simp [hL.ne']; ring
      linarith [hx.1]
    · push_neg at hx2
      simp only [w2f', not_le.mpr hx2, ↓reduceIte]
      have heq : x - -2 * L / L = x + 2 := by field_simp [hL.ne']; ring
      linarith [hx.1]
  have hmax : max 1 (min b (x - w2f' L x / L)) = min b (x - w2f' L x / L) :=
    max_eq_right (le_min (by linarith) hu_ge1)
  have hmin := interval_quad_min (by linarith : (1 : ℝ) ≤ b) hL (x := x) (g := w2f' L x)
  dsimp only at hmin
  rw [hmax] at hmin
  apply P.proxStep_eq_of_isProxStep hL hx
  refine ⟨hmin.1, ?_⟩
  intro y hy
  simpa [CompositeProblem.quadModel, P, witness2Problem, real_inner_mul,
    Real.norm_eq_abs, sq_abs] using hmin.2 y hy

end Witness2

def spec_theorem_1_1b_witness_exact : Prop :=
  ∀ {L μ_GM : ℝ}, 0 < L → 0 < μ_GM →
    ∃ P : CompositeProblem ℝ, P.L = L ∧
      (P.SGMD L μ_GM ∧ ∀ μ' : ℝ, μ_GM < μ' → ¬ P.SGMD L μ') ∧
      (P.PPL L (L * μ_GM / (L + 3 * μ_GM)) ∧
        ∀ μ' : ℝ, L * μ_GM / (L + 3 * μ_GM) < μ' → ¬ P.PPL L μ')

theorem theorem_1_1b_witness_exact : spec_theorem_1_1b_witness_exact := by
  intro L μ_GM hL hμ
  set b := 2 + L / (4 * μ_GM)
  have hb_gt2 : 2 < b := by
    have : 0 < L / (4 * μ_GM) := by positivity
    linarith
  let P := witness2Problem hL hb_gt2.le
  have hSGMD : P.SGMD L μ_GM := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := hx.1
    have hT := witness2_proxStep hL hb_gt2.le hx
    by_cases hx2 : x ≤ 2
    · have hu : x - w2f' L x / L = 2 * x := by
        simp only [w2f', hx2, ↓reduceIte]
        field_simp [hL.ne']
        ring
      rw [hu] at hT
      by_cases h2x : b ≤ 2 * x
      · have hTb : P.proxStep L x = b := by rw [hT, min_eq_left h2x]
        rw [hTb]
        have hobjb : P.obj b = P.Fstar := by
          simp only [CompositeProblem.obj, P, witness2Problem, w2f, not_le.mpr hb_gt2, ↓reduceIte,
            add_zero]
        rw [hobjb, sub_self, mul_zero]
        positivity
      · push_neg at h2x
        have hT2x : P.proxStep L x = 2 * x := by rw [hT, min_eq_right h2x.le]
        rw [hT2x]
        have h2x_ge2 : 2 ≤ 2 * x := by linarith
        have hobj : P.obj (2 * x) - P.Fstar = L ^ 2 / (2 * μ_GM) - 4 * L * (x - 1) := by
          simp only [CompositeProblem.obj, P, witness2Problem, add_zero]
          have hf2x : w2f L (2 * x) = -2 * L - 2 * L * (2 * x - 2) := by
            by_cases heq : 2 * x = 2
            · rw [heq]; simp [w2f]; ring
            · have hgt : 2 < 2 * x := lt_of_le_of_ne h2x_ge2 (Ne.symm heq)
              simp [w2f, not_le.mpr hgt]
          rw [hf2x]
          simp only [b]
          field_simp [hμ.ne']
          ring
        have hG : (1 / 2) * ‖P.gradMap L x‖ ^ 2 = (1 / 2) * L ^ 2 * x ^ 2 := by
          simp only [CompositeProblem.gradMap, hT2x, smul_eq_mul, Real.norm_eq_abs, sq_abs]
          ring
        rw [hobj, hG]
        have h1 : μ_GM * (L ^ 2 / (2 * μ_GM) - 4 * L * (x - 1)) =
            (1 / 2) * L ^ 2 - 4 * L * μ_GM * (x - 1) := by
          field_simp [hμ.ne']
        rw [h1]
        have hx2_ge1 : 1 ≤ x ^ 2 := by nlinarith
        have h2 : (1 / 2) * L ^ 2 ≤ (1 / 2) * L ^ 2 * x ^ 2 := by
          have : (1 / 2) * L ^ 2 * 1 ≤ (1 / 2) * L ^ 2 * x ^ 2 :=
            mul_le_mul_of_nonneg_left hx2_ge1 (by positivity)
          linarith
        have h3 : 0 ≤ 4 * L * μ_GM * (x - 1) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
    · push_neg at hx2
      have hu : x - w2f' L x / L = x + 2 := by
        simp only [w2f', not_le.mpr hx2, ↓reduceIte]
        field_simp [hL.ne']
        ring
      rw [hu] at hT
      by_cases hxp : b ≤ x + 2
      · have hTb : P.proxStep L x = b := by rw [hT, min_eq_left hxp]
        rw [hTb]
        have hobjb : P.obj b = P.Fstar := by
          simp only [CompositeProblem.obj, P, witness2Problem, w2f, not_le.mpr hb_gt2, ↓reduceIte,
            add_zero]
        rw [hobjb, sub_self, mul_zero]
        positivity
      · push_neg at hxp
        have hTxp : P.proxStep L x = x + 2 := by rw [hT, min_eq_right hxp.le]
        rw [hTxp]
        have hobj : P.obj (x + 2) - P.Fstar = 2 * L * (b - x - 2) := by
          simp only [CompositeProblem.obj, P, witness2Problem, add_zero, w2f,
            not_le.mpr (by linarith : 2 < x + 2), ↓reduceIte]
          ring
        have hG : (1 / 2) * ‖P.gradMap L x‖ ^ 2 = 2 * L ^ 2 := by
          simp only [CompositeProblem.gradMap, hTxp, smul_eq_mul, Real.norm_eq_abs, sq_abs]
          ring
        rw [hobj, hG]
        have h1 : μ_GM * (2 * L * (b - x - 2)) < μ_GM * (2 * L * (b - 4)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) (by positivity)) hμ
        have h2 : μ_GM * (2 * L * (b - 4)) = L ^ 2 / 2 - 4 * L * μ_GM := by
          simp only [b]
          field_simp [hμ.ne']
          ring
        have h3 : 0 < 4 * L * μ_GM := by positivity
        nlinarith
  have hPPL : P.PPL L (L * μ_GM / (L + 3 * μ_GM)) :=
    (theorem_1_1b_sgmd_implies_ppl P).1 hμ hSGMD
  -- Tightness at x = 1
  have hx1_dom : (1 : ℝ) ∈ P.dom := ⟨le_refl 1, by linarith⟩
  have hT1 : P.proxStep L 1 = 2 := by
    have h1 := witness2_proxStep hL hb_gt2.le hx1_dom
    have hu : (1 : ℝ) - w2f' L 1 / L = 2 := by
      simp only [w2f', show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte]
      field_simp [hL.ne']
      ring
    rw [hu, min_eq_right hb_gt2.le] at h1
    exact h1
  have hG1 : (1 / 2) * ‖P.gradMap L 1‖ ^ 2 = L ^ 2 / 2 := by
    simp only [CompositeProblem.gradMap, hT1, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    ring
  have hgap2 : P.obj 2 - P.Fstar = L ^ 2 / (2 * μ_GM) := by
    simp only [CompositeProblem.obj, P, witness2Problem, w2f, le_refl, ↓reduceIte, add_zero, b]
    field_simp [hμ.ne']
    ring
  have hP1 : (1 / 2) * P.proxPL L 1 = L ^ 2 / 2 := by
    unfold CompositeProblem.proxPL
    rw [hT1]
    simp only [CompositeProblem.quadModel, P, witness2Problem, real_inner_mul,
      Real.norm_eq_abs, sq_abs, w2f', show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte]
    ring
  have hgap1 : P.obj 1 - P.Fstar = L * (L + 3 * μ_GM) / (2 * μ_GM) := by
    simp only [CompositeProblem.obj, P, witness2Problem, w2f,
      show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte, add_zero, b]
    field_simp [hμ.ne']
    ring
  refine ⟨P, rfl, ⟨hSGMD, ?_⟩, ⟨hPPL, ?_⟩⟩
  · intro μ' hμ' hsgmd'
    have h1 := hsgmd' 1 hx1_dom
    rw [hT1, hgap2, hG1] at h1
    have h2 : μ_GM * (L ^ 2 / (2 * μ_GM)) = L ^ 2 / 2 := by field_simp [hμ.ne']
    have hpos : 0 < L ^ 2 / (2 * μ_GM) := by positivity
    nlinarith
  · intro μ' hμ' hppl'
    have h1 := hppl' 1 hx1_dom
    rw [hgap1, hP1] at h1
    have hdenom : 0 < L + 3 * μ_GM := by linarith
    have h2 : (L * μ_GM / (L + 3 * μ_GM)) * (L * (L + 3 * μ_GM) / (2 * μ_GM)) = L ^ 2 / 2 := by
      field_simp [hμ.ne', hdenom.ne']
    have hpos : 0 < L * (L + 3 * μ_GM) / (2 * μ_GM) := by positivity
    nlinarith

def spec_theorem_1_1b_witness_infty_exact : Prop :=
  ∀ {L : ℝ}, 0 < L →
    ∃ P : CompositeProblem ℝ, P.L = L ∧
      (∀ x ∈ P.dom, P.obj (P.proxStep L x) = P.Fstar) ∧
      (P.PPL L (L / 3) ∧ ∀ μ' : ℝ, L / 3 < μ' → ¬ P.PPL L μ')

theorem theorem_1_1b_witness_infty_exact : spec_theorem_1_1b_witness_infty_exact := by
  intro L hL
  let P := witness2Problem hL (le_refl (2 : ℝ))
  have hzero : ∀ x ∈ P.dom, P.obj (P.proxStep L x) = P.Fstar := by
    intro x hx
    have hT := witness2_proxStep hL (le_refl 2) hx
    have hu : x - w2f' L x / L = 2 * x := by
      simp only [w2f', hx.2, ↓reduceIte]
      field_simp [hL.ne']
      ring
    rw [hu, min_eq_left (by linarith [hx.1] : (2 : ℝ) ≤ 2 * x)] at hT
    rw [hT]
    simp only [CompositeProblem.obj, P, witness2Problem, w2f, le_refl, ↓reduceIte, add_zero]
    ring
  have hPPL : P.PPL L (L / 3) := (theorem_1_1b_sgmd_implies_ppl P).2 hzero
  refine ⟨P, rfl, hzero, hPPL, ?_⟩
  intro μ' hμ' hppl'
  have hx1_dom : (1 : ℝ) ∈ P.dom := ⟨le_refl 1, by norm_num⟩
  have hT1 : P.proxStep L 1 = 2 := by
    have h1 := witness2_proxStep hL (le_refl 2) hx1_dom
    have hu : (1 : ℝ) - w2f' L 1 / L = 2 := by
      simp only [w2f', show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte]
      field_simp [hL.ne']
      ring
    rw [hu, min_self] at h1
    exact h1
  have hP1 : (1 / 2) * P.proxPL L 1 = L ^ 2 / 2 := by
    unfold CompositeProblem.proxPL
    rw [hT1]
    simp only [CompositeProblem.quadModel, P, witness2Problem, real_inner_mul,
      Real.norm_eq_abs, sq_abs, w2f', show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte]
    ring
  have hgap1 : P.obj 1 - P.Fstar = 3 * L / 2 := by
    simp only [CompositeProblem.obj, P, witness2Problem, w2f,
      show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte, add_zero]
    ring
  have h1 := hppl' 1 hx1_dom
  rw [hgap1, hP1] at h1
  nlinarith

/-! ## Section 1.3: Theorem 1.2 — 3-Way Equivalence, Arbitrary `β > 0`, Optimized `β⋆`, Unconstrained Refinements -/

def spec_theorem_1_2_three_way_equivalence : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : CompositeProblem E),
    (∀ {β μ_PL : ℝ}, 0 < β → P.PPL β μ_PL → P.KLHalf μ_PL) ∧
    (∀ {β μ_tilde : ℝ}, 0 < β → P.KLHalf μ_tilde → P.SGMD β (μ_tilde / (1 + P.L / β) ^ 2)) ∧
    (∀ {β μ_GM : ℝ}, 0 < β → 0 < μ_GM → P.SGMD β μ_GM →
      P.PPL β (β ^ 2 * μ_GM / (β ^ 2 + (2 * β + P.L) * μ_GM))) ∧
    (∀ {μ_tilde : ℝ}, 0 < μ_tilde → P.KLHalf μ_tilde →
      P.PPL P.L (P.L * μ_tilde / (2 * (μ_tilde + P.L + Real.sqrt (P.L * (P.L + μ_tilde))))) ∧
      P.L * μ_tilde / (4 * P.L + 3 * μ_tilde) <
        P.L * μ_tilde / (2 * (μ_tilde + P.L + Real.sqrt (P.L * (P.L + μ_tilde))))) ∧
    (∀ {β₁ β₂ : ℝ}, 0 < β₁ → 0 < β₂ →
      ((∃ μ > 0, P.PPL β₁ μ) ↔ (∃ μ > 0, P.PPL β₂ μ)) ∧
      ((∃ μ > 0, P.SGMD β₁ μ) ↔ (∃ μ > 0, P.SGMD β₂ μ)))

theorem theorem_1_2_three_way_equivalence : spec_theorem_1_2_three_way_equivalence := by
  intro E _ _ P
  have hL := P.hL
  have h1 : ∀ {β μ_PL : ℝ}, 0 < β → P.PPL β μ_PL → P.KLHalf μ_PL := by
    intro β μ_PL hβ hppl x hx s hs
    have h12 := (P.lemma_1_2_interlacing_aux hβ hx).2.1 s hs
    linarith [hppl x hx]
  have h2 : ∀ {β μ_tilde : ℝ}, 0 < β → P.KLHalf μ_tilde → P.SGMD β (μ_tilde / (1 + P.L / β) ^ 2) := by
    intro β μ_tilde hβ hkl x hx
    have hxβ := P.proxStep_mem hβ hx
    have h11 := P.lemma_1_1_prox_subgrad_aux hβ hx
    have hkl_at := hkl (P.proxStep β x) hxβ _ h11.2.1
    have hsq : ‖P.gradF (P.proxStep β x) - P.gradF x + P.gradMap β x‖ ^ 2 ≤
        (1 + P.L / β) ^ 2 * ‖P.gradMap β x‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (norm_nonneg _) h11.2.2 2
      linarith [mul_pow (1 + P.L / β) ‖P.gradMap β x‖ 2]
    have hc_pos : 0 < (1 + P.L / β) ^ 2 := by positivity
    have hstep : μ_tilde * (P.obj (P.proxStep β x) - P.Fstar) ≤
        (1 / 2) * ((1 + P.L / β) ^ 2 * ‖P.gradMap β x‖ ^ 2) := by linarith
    have hdiv := div_le_div_of_nonneg_right hstep hc_pos.le
    have hlhs : μ_tilde * (P.obj (P.proxStep β x) - P.Fstar) / (1 + P.L / β) ^ 2 =
        μ_tilde / (1 + P.L / β) ^ 2 * (P.obj (P.proxStep β x) - P.Fstar) := by ring
    have hrhs : (1 / 2) * ((1 + P.L / β) ^ 2 * ‖P.gradMap β x‖ ^ 2) / (1 + P.L / β) ^ 2 =
        (1 / 2) * ‖P.gradMap β x‖ ^ 2 := by
      field_simp [hc_pos.ne']
    linarith
  have h3 : ∀ {β μ_GM : ℝ}, 0 < β → 0 < μ_GM → P.SGMD β μ_GM →
      P.PPL β (β ^ 2 * μ_GM / (β ^ 2 + (2 * β + P.L) * μ_GM)) := by
    intro β μ_GM hβ hμ hsgmd x hx
    have h13 := (P.lemma_1_3_smoothness_bounds_aux hβ hx).2
    have h12 := (P.lemma_1_2_interlacing_aux hβ hx).1
    have hgm := hsgmd x hx
    have hcoef_pos : 0 ≤ (β + P.L) / (2 * β ^ 2) := by positivity
    have hgap1 : P.obj x - P.obj (P.proxStep β x) ≤
        (2 * β + P.L) / (2 * β ^ 2) * P.proxPL β x := by
      have hm := mul_le_mul_of_nonneg_left h12 hcoef_pos
      have heq : P.proxPL β x / (2 * β) + (β + P.L) / (2 * β ^ 2) * P.proxPL β x =
          (2 * β + P.L) / (2 * β ^ 2) * P.proxPL β x := by
        field_simp [hβ.ne']
        ring
      linarith
    have hgap2 : P.obj (P.proxStep β x) - P.Fstar ≤ P.proxPL β x / (2 * μ_GM) := by
      have hle : μ_GM * (P.obj (P.proxStep β x) - P.Fstar) ≤ (1 / 2) * P.proxPL β x := by linarith
      have hdiv := div_le_div_of_nonneg_right hle hμ.le
      have hlhs : μ_GM * (P.obj (P.proxStep β x) - P.Fstar) / μ_GM =
          P.obj (P.proxStep β x) - P.Fstar := mul_div_cancel_left₀ _ hμ.ne'
      have hrhs : (1 / 2) * P.proxPL β x / μ_GM = P.proxPL β x / (2 * μ_GM) := by ring
      linarith
    have hsum : P.obj x - P.Fstar ≤
        ((2 * β + P.L) / (2 * β ^ 2) + 1 / (2 * μ_GM)) * P.proxPL β x := by
      have hdist : ((2 * β + P.L) / (2 * β ^ 2) + 1 / (2 * μ_GM)) * P.proxPL β x =
          (2 * β + P.L) / (2 * β ^ 2) * P.proxPL β x + P.proxPL β x / (2 * μ_GM) := by ring
      linarith
    have hdenom : 0 < β ^ 2 + (2 * β + P.L) * μ_GM := by positivity
    have hcomb : (2 * β + P.L) / (2 * β ^ 2) + 1 / (2 * μ_GM) =
        (β ^ 2 + (2 * β + P.L) * μ_GM) / (2 * β ^ 2 * μ_GM) := by
      field_simp [hβ.ne', hμ.ne']
      ring
    rw [hcomb] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum
      (div_nonneg (by positivity : 0 ≤ β ^ 2 * μ_GM) hdenom.le)
    have hrhs : β ^ 2 * μ_GM / (β ^ 2 + (2 * β + P.L) * μ_GM) *
        ((β ^ 2 + (2 * β + P.L) * μ_GM) / (2 * β ^ 2 * μ_GM) * P.proxPL β x) =
        (1 / 2) * P.proxPL β x := by
      rw [← mul_assoc]
      congr 1
      calc β ^ 2 * μ_GM / (β ^ 2 + (2 * β + P.L) * μ_GM) *
            ((β ^ 2 + (2 * β + P.L) * μ_GM) / (2 * β ^ 2 * μ_GM))
          = ((β ^ 2 + (2 * β + P.L) * μ_GM) * (β ^ 2 * μ_GM)) /
            ((β ^ 2 + (2 * β + P.L) * μ_GM) * (2 * (β ^ 2 * μ_GM))) := by
              rw [div_mul_div_comm]; ring
        _ = (β ^ 2 * μ_GM) / (2 * (β ^ 2 * μ_GM)) := mul_div_mul_left _ _ hdenom.ne'
        _ = 1 / 2 := by field_simp [hβ.ne', hμ.ne']
    linarith
  have h4 : ∀ {μ_tilde : ℝ}, 0 < μ_tilde → P.KLHalf μ_tilde →
      P.PPL P.L (P.L * μ_tilde / (2 * (μ_tilde + P.L + Real.sqrt (P.L * (P.L + μ_tilde))))) ∧
      P.L * μ_tilde / (4 * P.L + 3 * μ_tilde) <
        P.L * μ_tilde / (2 * (μ_tilde + P.L + Real.sqrt (P.L * (P.L + μ_tilde)))) := by
    intro μ_tilde hμ hkl
    set t := Real.sqrt (1 + μ_tilde / P.L)
    have ht_sq : t ^ 2 = 1 + μ_tilde / P.L := Real.sq_sqrt (by positivity)
    have ht_ge1 : 1 ≤ t := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [div_pos hμ P.hL])
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
    set β := t * P.L
    have hβ_pos : 0 < β := mul_pos ht_pos P.hL
    have hL_le_β : P.L ≤ β := by nlinarith [P.hL]
    have hsqrt_rel : Real.sqrt (P.L * (P.L + μ_tilde)) = P.L * t := by
      have h1 : P.L * (P.L + μ_tilde) = P.L ^ 2 * (1 + μ_tilde / P.L) := by
        field_simp [P.hL.ne']
      rw [h1, Real.sqrt_mul (sq_nonneg P.L), Real.sqrt_sq P.hL.le]
    constructor
    · intro x hx
      have h13 := (P.lemma_1_3_smoothness_bounds_aux hβ_pos hx).2
      have h12 := (P.lemma_1_2_interlacing_aux hβ_pos hx).1
      have hscale := (P.proxPL_scaling P.hL hL_le_β hx).2
      have hPβ_le : P.proxPL β x ≤ t * P.proxPL P.L x := by
        have hdiv : β / P.L = t := mul_div_cancel_right₀ t P.hL.ne'
        rwa [hdiv] at hscale
      have hsgmd_β := h2 hβ_pos hkl x hx
      have hgap1 : P.obj x - P.obj (P.proxStep β x) ≤
          (2 * t + 1) / (2 * t * P.L) * P.proxPL P.L x := by
        have hstep1 : P.obj x - P.obj (P.proxStep β x) ≤
            (2 * β + P.L) / (2 * β ^ 2) * P.proxPL β x := by
          have hc : 0 ≤ (β + P.L) / (2 * β ^ 2) := by positivity
          have hm := mul_le_mul_of_nonneg_left h12 hc
          have heq : P.proxPL β x / (2 * β) + (β + P.L) / (2 * β ^ 2) * P.proxPL β x =
              (2 * β + P.L) / (2 * β ^ 2) * P.proxPL β x := by
            field_simp [hβ_pos.ne']
            ring
          linarith
        have hstep2 := mul_le_mul_of_nonneg_left hPβ_le
          (by positivity : 0 ≤ (2 * β + P.L) / (2 * β ^ 2))
        have heq : (2 * β + P.L) / (2 * β ^ 2) * (t * P.proxPL P.L x) =
            (2 * t + 1) / (2 * t * P.L) * P.proxPL P.L x := by
          simp only [β]
          field_simp [P.hL.ne', ht_pos.ne']
        linarith
      have hgap2 : P.obj (P.proxStep β x) - P.Fstar ≤
          (t + 1) ^ 2 / (2 * t * μ_tilde) * P.proxPL P.L x := by
        have hLβ : 1 + P.L / β = (t + 1) / t := by
          simp only [β]
          field_simp [P.hL.ne', ht_pos.ne']
        rw [hLβ] at hsgmd_β
        have hc_pos : 0 < μ_tilde / ((t + 1) / t) ^ 2 := by positivity
        have hle1 : μ_tilde / ((t + 1) / t) ^ 2 * (P.obj (P.proxStep β x) - P.Fstar) ≤
            (1 / 2) * (t * P.proxPL P.L x) := by linarith
        have hdiv := div_le_div_of_nonneg_right hle1 hc_pos.le
        have hlhs : μ_tilde / ((t + 1) / t) ^ 2 * (P.obj (P.proxStep β x) - P.Fstar) /
            (μ_tilde / ((t + 1) / t) ^ 2) = P.obj (P.proxStep β x) - P.Fstar :=
          mul_div_cancel_left₀ _ hc_pos.ne'
        have hrhs : (1 / 2) * (t * P.proxPL P.L x) / (μ_tilde / ((t + 1) / t) ^ 2) =
            (t + 1) ^ 2 / (2 * t * μ_tilde) * P.proxPL P.L x := by
          field_simp [hμ.ne', ht_pos.ne']
        linarith
      have hsum : P.obj x - P.Fstar ≤
          ((2 * t + 1) / (2 * t * P.L) + (t + 1) ^ 2 / (2 * t * μ_tilde)) * P.proxPL P.L x := by
        have hdist : ((2 * t + 1) / (2 * t * P.L) + (t + 1) ^ 2 / (2 * t * μ_tilde)) * P.proxPL P.L x =
            (2 * t + 1) / (2 * t * P.L) * P.proxPL P.L x +
            (t + 1) ^ 2 / (2 * t * μ_tilde) * P.proxPL P.L x := by ring
        linarith
      have hC_eq : (2 * t + 1) / (2 * t * P.L) + (t + 1) ^ 2 / (2 * t * μ_tilde) =
          (μ_tilde + P.L + P.L * t) / (P.L * μ_tilde) := by
        field_simp [P.hL.ne', hμ.ne', ht_pos.ne']
        have htsq' : P.L * t ^ 2 = P.L + μ_tilde := by
          have := congrArg (fun z => P.L * z) ht_sq
          field_simp [P.hL.ne'] at this
          linarith
        nlinarith
      rw [hC_eq, ← hsqrt_rel] at hsum
      have hdenom : 0 < 2 * (μ_tilde + P.L + Real.sqrt (P.L * (P.L + μ_tilde))) := by
        positivity
      have hden_half : 0 < μ_tilde + P.L + Real.sqrt (P.L * (P.L + μ_tilde)) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left hsum
        (div_nonneg (mul_nonneg P.hL.le hμ.le) hdenom.le)
      have hrhs : P.L * μ_tilde / (2 * (μ_tilde + P.L + Real.sqrt (P.L * (P.L + μ_tilde)))) *
          ((μ_tilde + P.L + Real.sqrt (P.L * (P.L + μ_tilde))) / (P.L * μ_tilde) *
            P.proxPL P.L x) = (1 / 2) * P.proxPL P.L x := by
        rw [← mul_assoc]
        congr 1
        set S := μ_tilde + P.L + Real.sqrt (P.L * (P.L + μ_tilde))
        have hSne : S ≠ 0 := hden_half.ne'
        calc P.L * μ_tilde / (2 * S) * (S / (P.L * μ_tilde))
            = (S * (P.L * μ_tilde)) / (S * (2 * (P.L * μ_tilde))) := by
                rw [div_mul_div_comm]; ring
          _ = (P.L * μ_tilde) / (2 * (P.L * μ_tilde)) := mul_div_mul_left _ _ hSne
          _ = 1 / 2 := by field_simp [P.hL.ne', hμ.ne']
      linarith
    · have hnum : 0 < P.L * μ_tilde := mul_pos P.hL hμ
      have hd1 : 0 < 2 * (μ_tilde + P.L + Real.sqrt (P.L * (P.L + μ_tilde))) := by
        positivity
      have hd2 : 0 < 4 * P.L + 3 * μ_tilde := by linarith
      rw [div_lt_div_iff₀ hd2 hd1]
      have hsq_lt : Real.sqrt (P.L * (P.L + μ_tilde)) < P.L + μ_tilde / 2 := by
        rw [Real.sqrt_lt' (by linarith)]
        nlinarith
      nlinarith
  have h5 : ∀ {β₁ β₂ : ℝ}, 0 < β₁ → 0 < β₂ →
      ((∃ μ > 0, P.PPL β₁ μ) ↔ (∃ μ > 0, P.PPL β₂ μ)) ∧
      ((∃ μ > 0, P.SGMD β₁ μ) ↔ (∃ μ > 0, P.SGMD β₂ μ)) := by
    have hppl_dir : ∀ {α₁ α₂ : ℝ}, 0 < α₁ → 0 < α₂ →
        (∃ μ > 0, P.PPL α₁ μ) → (∃ μ > 0, P.PPL α₂ μ) := by
      intro α₁ α₂ hα₁ hα₂ ⟨μ, hμ, hppl⟩
      rcases le_or_gt α₁ α₂ with hle | hgt
      · refine ⟨μ, hμ, fun x hx => ?_⟩
        linarith [hppl x hx, (P.proxPL_scaling hα₁ hle hx).1]
      · refine ⟨(α₂ / α₁) * μ, by positivity, fun x hx => ?_⟩
        have hsc := (P.proxPL_scaling hα₂ hgt.le hx).2
        have h1 := hppl x hx
        have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hα₂.le hα₁.le)
        have h3 : (α₂ / α₁) * ((1 / 2) * P.proxPL α₁ x) ≤ (1 / 2) * P.proxPL α₂ x := by
          have h4 := mul_le_mul_of_nonneg_left hsc (div_nonneg hα₂.le hα₁.le)
          have heq : (α₂ / α₁) * ((α₁ / α₂) * P.proxPL α₂ x) = P.proxPL α₂ x := by
            field_simp [hα₁.ne', hα₂.ne']
          linarith
        linarith
    have hsgmd_dir : ∀ {α₁ α₂ : ℝ}, 0 < α₁ → 0 < α₂ →
        (∃ μ > 0, P.SGMD α₁ μ) → (∃ μ > 0, P.SGMD α₂ μ) := by
      intro α₁ α₂ hα₁ hα₂ ⟨μ, hμ, hsgmd⟩
      have hppl1 := h3 hα₁ hμ hsgmd
      have hμ1 : 0 < α₁ ^ 2 * μ / (α₁ ^ 2 + (2 * α₁ + P.L) * μ) := by positivity
      have hkl := h1 hα₁ hppl1
      exact ⟨_, by positivity, h2 hα₂ hkl⟩
    intro β₁ β₂ hβ₁ hβ₂
    exact ⟨⟨hppl_dir hβ₁ hβ₂, hppl_dir hβ₂ hβ₁⟩, ⟨hsgmd_dir hβ₁ hβ₂, hsgmd_dir hβ₂ hβ₁⟩⟩
  exact ⟨h1, h2, h3, h4, h5⟩

def spec_theorem_1_2_unconstrained_refinements : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : CompositeProblem E),
    P.dom = Set.univ → (∀ x : E, P.ψ x = 0) →
    (∀ {μ_PL : ℝ}, 0 < μ_PL → μ_PL < P.L → P.PPL P.L μ_PL →
      P.SGMD P.L (P.L * μ_PL / (P.L - μ_PL))) ∧
    (∀ {μ_GM : ℝ}, 0 < μ_GM → P.SGMD P.L μ_GM →
      P.PPL P.L ((1 / Real.sqrt P.L + 1 / Real.sqrt μ_GM)⁻¹ ^ 2))

theorem theorem_1_2_unconstrained_refinements : spec_theorem_1_2_unconstrained_refinements := by
  intro E _ _ P hdom hψ
  have hL := P.hL
  have hprox_uncon : ∀ x : E, P.proxStep P.L x = x - (1 / P.L) • P.gradF x := by
    intro x
    have hx : x ∈ P.dom := by rw [hdom]; trivial
    apply P.proxStep_eq_of_isProxStep P.hL hx
    refine ⟨by rw [hdom]; trivial, ?_⟩
    intro y _
    unfold CompositeProblem.quadModel
    simp only [hψ, add_zero, sub_zero]
    set g := P.gradF x
    have hsq : 0 ≤ ‖P.L • (y - x) + g‖ ^ 2 := sq_nonneg _
    have hexp : ‖P.L • (y - x) + g‖ ^ 2 =
        P.L ^ 2 * ‖y - x‖ ^ 2 + 2 * P.L * ⟪g, y - x⟫_ℝ + ‖g‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg P.hL.le, mul_pow,
        real_inner_smul_left, real_inner_comm]
      ring
    have hlhs : ⟪g, x - (1 / P.L) • g - x⟫_ℝ + P.L / 2 * ‖x - (1 / P.L) • g - x‖ ^ 2 =
        -(1 / (2 * P.L)) * ‖g‖ ^ 2 := by
      have hsub : x - (1 / P.L) • g - x = -(1 / P.L) • g := by
        rw [sub_sub_cancel_left, neg_smul]
      rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos one_pos P.hL), mul_pow]
      field_simp [P.hL.ne']
      ring
    have hrhs : -(1 / (2 * P.L)) * ‖g‖ ^ 2 ≤ ⟪g, y - x⟫_ℝ + P.L / 2 * ‖y - x‖ ^ 2 := by
      have h2L : 0 < 2 * P.L := by linarith [P.hL]
      have hmul : 0 ≤ 2 * P.L * (⟪g, y - x⟫_ℝ + P.L / 2 * ‖y - x‖ ^ 2) + ‖g‖ ^ 2 := by linarith
      have hdiv := div_le_div_of_nonneg_right (by linarith : -‖g‖ ^ 2 ≤
        2 * P.L * (⟪g, y - x⟫_ℝ + P.L / 2 * ‖y - x‖ ^ 2)) h2L.le
      have h1 : 2 * P.L * (⟪g, y - x⟫_ℝ + P.L / 2 * ‖y - x‖ ^ 2) / (2 * P.L) =
          ⟪g, y - x⟫_ℝ + P.L / 2 * ‖y - x‖ ^ 2 := mul_div_cancel_left₀ _ h2L.ne'
      have h2 : -‖g‖ ^ 2 / (2 * P.L) = -(1 / (2 * P.L)) * ‖g‖ ^ 2 := by ring
      linarith
    linarith
  have hG_eq : ∀ x : E, P.gradMap P.L x = P.gradF x := by
    intro x
    unfold CompositeProblem.gradMap
    rw [hprox_uncon x, sub_sub_cancel, smul_smul, mul_one_div_cancel P.hL.ne', one_smul]
  have hP_eq : ∀ x : E, P.proxPL P.L x = ‖P.gradF x‖ ^ 2 := by
    intro x
    have hx : x ∈ P.dom := by rw [hdom]; trivial
    have h1 := (P.lemma_1_2_interlacing_aux P.hL hx).1
    have hsub : P.IsSubgradF x (P.gradF x) := by
      intro y _
      rw [hψ, hψ, sub_self, inner_zero_left, add_zero]
    have h2 := (P.lemma_1_2_interlacing_aux P.hL hx).2.1 (P.gradF x) hsub
    rw [hG_eq x] at h1
    linarith
  constructor
  · intro μ_PL hμ0 hμL hppl x hx
    have h1 := hppl x hx
    rw [hP_eq x] at h1
    have hdesc := (P.smoothness_bounds_L hx).1
    rw [hP_eq x] at hdesc
    have hgap : P.obj x - P.Fstar ≤ ‖P.gradF x‖ ^ 2 / (2 * μ_PL) := by
      have hdiv := div_le_div_of_nonneg_right h1 hμ0.le
      have hlhs : μ_PL * (P.obj x - P.Fstar) / μ_PL = P.obj x - P.Fstar :=
        mul_div_cancel_left₀ _ hμ0.ne'
      have hrhs : (1 / 2) * ‖P.gradF x‖ ^ 2 / μ_PL = ‖P.gradF x‖ ^ 2 / (2 * μ_PL) := by ring
      linarith
    have hplus : P.obj (P.proxStep P.L x) - P.Fstar ≤
        (P.L - μ_PL) / (2 * P.L * μ_PL) * ‖P.gradF x‖ ^ 2 := by
      have heq : ‖P.gradF x‖ ^ 2 / (2 * μ_PL) - ‖P.gradF x‖ ^ 2 / (2 * P.L) =
          (P.L - μ_PL) / (2 * P.L * μ_PL) * ‖P.gradF x‖ ^ 2 := by
        field_simp [P.hL.ne', hμ0.ne']
      linarith
    have hdiff : 0 < P.L - μ_PL := sub_pos.mpr hμL
    have hmul := mul_le_mul_of_nonneg_left hplus (div_nonneg (mul_nonneg P.hL.le hμ0.le) hdiff.le)
    have hrhs : P.L * μ_PL / (P.L - μ_PL) * ((P.L - μ_PL) / (2 * P.L * μ_PL) * ‖P.gradF x‖ ^ 2) =
        (1 / 2) * ‖P.gradF x‖ ^ 2 := by
      rw [← mul_assoc]
      congr 1
      calc P.L * μ_PL / (P.L - μ_PL) * ((P.L - μ_PL) / (2 * P.L * μ_PL))
          = ((P.L - μ_PL) * (P.L * μ_PL)) / ((P.L - μ_PL) * (2 * (P.L * μ_PL))) := by
              rw [div_mul_div_comm]; ring
        _ = (P.L * μ_PL) / (2 * (P.L * μ_PL)) := mul_div_mul_left _ _ hdiff.ne'
        _ = 1 / 2 := by field_simp [P.hL.ne', hμ0.ne']
    rw [hG_eq x]
    linarith
  · intro μ_GM hμ hsgmd x hx
    set xplus := P.proxStep P.L x
    have hxplus : xplus ∈ P.dom := by rw [hdom]; trivial
    -- Step 1: unconstrained smoothness gives `‖∇f(x⁺)‖² ≤ 2L (F(x⁺) - F⋆)`
    have hgrad_plus_sq : ‖P.gradF xplus‖ ^ 2 ≤ 2 * P.L * (P.obj xplus - P.Fstar) := by
      have hdesc := (P.smoothness_bounds_L hxplus).1
      rw [hP_eq xplus] at hdesc
      have hle := P.Fstar_le (P.proxStep_mem P.hL hxplus)
      have h1 : ‖P.gradF xplus‖ ^ 2 / (2 * P.L) ≤ P.obj xplus - P.Fstar := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * P.L)
      have heq : 2 * P.L * (‖P.gradF xplus‖ ^ 2 / (2 * P.L)) = ‖P.gradF xplus‖ ^ 2 :=
        mul_div_cancel₀ _ (by positivity)
      linarith
    -- Step 2: SGMD gives `F(x⁺) - F⋆ ≤ ‖∇f(x)‖² / (2 μ_GM)`
    have hgm := hsgmd x hx
    rw [hG_eq x] at hgm
    have hgap_plus : P.obj xplus - P.Fstar ≤ ‖P.gradF x‖ ^ 2 / (2 * μ_GM) := by
      have hdiv := div_le_div_of_nonneg_right hgm hμ.le
      have hlhs : μ_GM * (P.obj xplus - P.Fstar) / μ_GM = P.obj xplus - P.Fstar :=
        mul_div_cancel_left₀ _ hμ.ne'
      have hrhs : (1 / 2) * ‖P.gradF x‖ ^ 2 / μ_GM = ‖P.gradF x‖ ^ 2 / (2 * μ_GM) := by ring
      linarith
    -- Hence `‖∇f(x⁺)‖ ≤ √(L / μ_GM) * ‖∇f(x)‖`
    have hgrad_plus : ‖P.gradF xplus‖ ≤ Real.sqrt (P.L / μ_GM) * ‖P.gradF x‖ := by
      have hsq : ‖P.gradF xplus‖ ^ 2 ≤ (Real.sqrt (P.L / μ_GM) * ‖P.gradF x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg P.hL.le hμ.le)]
        have h1 : 2 * P.L * (‖P.gradF x‖ ^ 2 / (2 * μ_GM)) = P.L / μ_GM * ‖P.gradF x‖ ^ 2 := by
          field_simp [hμ.ne']
        nlinarith [P.hL]
      nlinarith [norm_nonneg (P.gradF xplus),
        mul_nonneg (Real.sqrt_nonneg (P.L / μ_GM)) (norm_nonneg (P.gradF x))]
    -- Step 3: expand `f(x)` around `x⁺` by `L`-smoothness
    have hexp := (abs_le.mp (P.smooth_quadratic_bounds hxplus hx)).2
    have hcs := real_inner_le_norm (P.gradF xplus) (x - xplus)
    have hstep_norm : ‖x - xplus‖ = ‖P.gradF x‖ / P.L := by
      have hsub : x - xplus = (1 / P.L) • P.gradF x := by
        simp only [xplus, hprox_uncon x, sub_sub_cancel]
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one P.hL.le)]
      ring
    have hf_diff : P.obj x - P.obj xplus ≤
        (1 / Real.sqrt (P.L * μ_GM) + 1 / (2 * P.L)) * ‖P.gradF x‖ ^ 2 := by
      have hobj_eq : P.obj x - P.obj xplus = P.f x - P.f xplus := by
        simp [CompositeProblem.obj, hψ]
      rw [hobj_eq]
      have hterm1 : ‖P.gradF xplus‖ * ‖x - xplus‖ ≤
          (1 / Real.sqrt (P.L * μ_GM)) * ‖P.gradF x‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hgrad_plus (norm_nonneg (x - xplus))
        rw [hstep_norm] at hm ⊢
        have heq : Real.sqrt (P.L / μ_GM) * ‖P.gradF x‖ * (‖P.gradF x‖ / P.L) =
            (1 / Real.sqrt (P.L * μ_GM)) * ‖P.gradF x‖ ^ 2 := by
          rw [Real.sqrt_div P.hL.le, Real.sqrt_mul P.hL.le]
          have hsqL : Real.sqrt P.L * Real.sqrt P.L = P.L := Real.mul_self_sqrt P.hL.le
          have hsL : Real.sqrt P.L ≠ 0 := (Real.sqrt_pos.mpr P.hL).ne'
          have hsμ : Real.sqrt μ_GM ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
          field_simp [P.hL.ne', hsL, hsμ]
          nlinarith [hsqL]
        linarith
      have hterm2 : (P.L / 2) * ‖x - xplus‖ ^ 2 = (1 / (2 * P.L)) * ‖P.gradF x‖ ^ 2 := by
        rw [hstep_norm]
        field_simp [P.hL.ne']
      linarith
    -- Step 4: combine `F(x) - F⋆ = (F(x) - F(x⁺)) + (F(x⁺) - F⋆)`
    set A := 1 / Real.sqrt P.L + 1 / Real.sqrt μ_GM
    have hA_pos : 0 < A := by
      have hsL := Real.sqrt_pos.mpr P.hL
      have hsμ := Real.sqrt_pos.mpr hμ
      positivity
    have hA_sq : (1 / 2) * A ^ 2 =
        1 / (2 * P.L) + 1 / Real.sqrt (P.L * μ_GM) + 1 / (2 * μ_GM) := by
      calc (1 / 2) * A ^ 2
          = (1 / 2) * ((1 / Real.sqrt P.L) ^ 2 +
              2 * (1 / Real.sqrt P.L) * (1 / Real.sqrt μ_GM) +
              (1 / Real.sqrt μ_GM) ^ 2) := by simp only [A]; ring
        _ = 1 / (2 * Real.sqrt P.L ^ 2) + 1 / (Real.sqrt P.L * Real.sqrt μ_GM) +
              1 / (2 * Real.sqrt μ_GM ^ 2) := by ring
        _ = 1 / (2 * P.L) + 1 / Real.sqrt (P.L * μ_GM) + 1 / (2 * μ_GM) := by
              rw [Real.sq_sqrt P.hL.le, Real.sq_sqrt hμ.le, ← Real.sqrt_mul P.hL.le]
    have hsum : P.obj x - P.Fstar ≤ (1 / 2) * A ^ 2 * ‖P.gradF x‖ ^ 2 := by
      have heq : (1 / Real.sqrt (P.L * μ_GM) + 1 / (2 * P.L)) * ‖P.gradF x‖ ^ 2 +
          ‖P.gradF x‖ ^ 2 / (2 * μ_GM) = (1 / 2) * A ^ 2 * ‖P.gradF x‖ ^ 2 := by
        rw [hA_sq]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ A⁻¹ ^ 2)
    have hrhs : A⁻¹ ^ 2 * ((1 / 2) * A ^ 2 * ‖P.gradF x‖ ^ 2) = (1 / 2) * ‖P.gradF x‖ ^ 2 := by
      field_simp [hA_pos.ne']
    rw [hP_eq x]
    linarith

/-! ## Section 1.4: Theorem 1.3 — General-Exponent `θ ∈ (0, 1]` Trichotomy -/

def spec_theorem_1_3_forward_all_theta : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : CompositeProblem E)
    {θ c : ℝ},
    (P.PPLThetaOn P.dom θ c → P.KLThetaOn P.dom θ c) ∧
    (P.KLThetaOn P.dom θ c → P.GMDThetaOn P.dom θ (c / 4))

theorem theorem_1_3_forward_all_theta : spec_theorem_1_3_forward_all_theta := by
  intro E _ _ P θ c
  constructor
  · intro hppl x hx s hs
    have h1 := hppl x hx
    have h2 := (P.lemma_1_2_interlacing_aux P.hL hx).2.1 s hs
    linarith
  · intro hkl x hx
    have hxplus := P.proxStep_mem P.hL hx
    have h11 := P.lemma_1_1_prox_subgrad_aux P.hL hx
    have hkl_at := hkl (P.proxStep P.L x) hxplus _ h11.2.1
    have hnorm : ‖P.gradF (P.proxStep P.L x) - P.gradF x + P.gradMap P.L x‖ ≤
        2 * ‖P.gradMap P.L x‖ := by
      have hcoef : 1 + P.L / P.L = (2 : ℝ) := by rw [div_self P.hL.ne']; norm_num
      simpa [hcoef] using h11.2.2
    have hsq : ‖P.gradF (P.proxStep P.L x) - P.gradF x + P.gradMap P.L x‖ ^ 2 ≤
        4 * ‖P.gradMap P.L x‖ ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      linarith [mul_pow (2 : ℝ) ‖P.gradMap P.L x‖ 2]
    linarith

def spec_theorem_1_3_sublevel_converse : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : CompositeProblem E)
    {θ Δ c_GM : ℝ}, 1 / 2 < θ → θ ≤ 1 → 0 < Δ → 0 < c_GM →
    (P.GMDThetaOn (P.sublevel Δ) θ c_GM →
      P.PPLThetaOn (P.sublevel Δ) θ
        ((1 / 2) * ((3 / (2 * P.L)) * (2 * P.L * Δ) ^ (1 - 1 / (2 * θ)) +
          (2 * c_GM) ^ (-(1 / (2 * θ)))) ^ (-(2 * θ)))) ∧
    (P.GMDThetaOn (P.sublevel Δ) 1 c_GM →
      P.PPLThetaOn (P.sublevel Δ) 1
        (P.L * c_GM / (3 * Real.sqrt (c_GM * Δ) + Real.sqrt P.L) ^ 2))

theorem theorem_1_3_sublevel_converse : spec_theorem_1_3_sublevel_converse := by
  intro E _ _ P θ Δ c_GM hθ_gt hθ_le hΔ hc
  have hL := P.hL
  have hgen : ∀ {θ' : ℝ}, 1 / 2 < θ' → θ' ≤ 1 →
      P.GMDThetaOn (P.sublevel Δ) θ' c_GM →
      P.PPLThetaOn (P.sublevel Δ) θ'
        ((1 / 2) * ((3 / (2 * P.L)) * (2 * P.L * Δ) ^ (1 - 1 / (2 * θ')) +
          (2 * c_GM) ^ (-(1 / (2 * θ')))) ^ (-(2 * θ'))) := by
    intro θ' hθ1 _ hgmd x hx
    have hx_dom : x ∈ P.dom := hx.1
    have hx_Δ : P.obj x - P.Fstar ≤ Δ := hx.2
    have h2θ_pos : 0 < 2 * θ' := by linarith
    have hinv_pos : 0 < 1 / (2 * θ') := div_pos one_pos h2θ_pos
    have hexp_pos : 0 < 1 - 1 / (2 * θ') := by
      have : 1 / (2 * θ') < 1 := (div_lt_one h2θ_pos).mpr (by linarith)
      linarith
    set A := (3 / (2 * P.L)) * (2 * P.L * Δ) ^ (1 - 1 / (2 * θ')) +
        (2 * c_GM) ^ (-(1 / (2 * θ')))
    have hA_pos : 0 < A := by
      have h1 : 0 < (3 / (2 * P.L)) * (2 * P.L * Δ) ^ (1 - 1 / (2 * θ')) :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
      have h2 : 0 < (2 * c_GM) ^ (-(1 / (2 * θ'))) :=
        Real.rpow_pos_of_pos (by positivity) _
      linarith
    set Px := P.proxPL P.L x
    have hPx_nonneg : 0 ≤ Px := P.proxPL_nonneg P.hL hx_dom
    have h12 := (P.lemma_1_2_interlacing_aux P.hL hx_dom).1
    have h13 := P.smoothness_bounds_L hx_dom
    have hgm := hgmd x hx
    have hgap_nonneg : 0 ≤ P.obj x - P.Fstar := P.obj_sub_Fstar_nonneg hx_dom
    have hgap_plus_nonneg : 0 ≤ P.obj (P.proxStep P.L x) - P.Fstar :=
      P.obj_sub_Fstar_nonneg (P.proxStep_mem P.hL hx_dom)
    rcases eq_or_lt_of_le hPx_nonneg with hPx0 | hPx_pos
    · have hPx_eq : Px = 0 := hPx0.symm
      have hdesc0 : P.obj x - P.obj (P.proxStep P.L x) ≤ 0 := by
        have := h13.2.2; simp only [Px] at hPx_eq; rw [hPx_eq] at this; linarith
      have hpow0 : (P.obj (P.proxStep P.L x) - P.Fstar) ^ (2 * θ') ≤ 0 := by
        have hG0 : ‖P.gradMap P.L x‖ ^ 2 ≤ 0 := by
          simp only [Px] at hPx_eq; linarith
        nlinarith
      have hpow_ge : 0 ≤ (P.obj (P.proxStep P.L x) - P.Fstar) ^ (2 * θ') :=
        Real.rpow_nonneg hgap_plus_nonneg _
      have hpow_eq : (P.obj (P.proxStep P.L x) - P.Fstar) ^ (2 * θ') = 0 :=
        le_antisymm hpow0 hpow_ge
      have hplus0 : P.obj (P.proxStep P.L x) - P.Fstar = 0 := by
        by_contra hne
        have hpos : 0 < P.obj (P.proxStep P.L x) - P.Fstar :=
          lt_of_le_of_ne hgap_plus_nonneg (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos (2 * θ')).ne' hpow_eq
      have hgap0 : P.obj x - P.Fstar = 0 := by linarith
      rw [hgap0, Real.zero_rpow h2θ_pos.ne', mul_zero]
      linarith
    · -- `Px > 0`
      have hPx_le : Px ≤ 2 * P.L * Δ := by
        have h1 : Px / (2 * P.L) ≤ P.obj x - P.Fstar := by
          linarith [h13.1, P.Fstar_le (P.proxStep_mem P.hL hx_dom)]
        have h2 : Px / (2 * P.L) ≤ Δ := le_trans h1 hx_Δ
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * P.L)
        have heq : 2 * P.L * (Px / (2 * P.L)) = Px := mul_div_cancel₀ _ (by positivity)
        linarith
      -- Bound `Px ≤ (2 L Δ)^(1 - 1/(2θ')) * Px^(1/(2θ'))`
      have hPx_rpow : Px ≤ (2 * P.L * Δ) ^ (1 - 1 / (2 * θ')) * Px ^ (1 / (2 * θ')) := by
        have hsplit : Px = Px ^ (1 - 1 / (2 * θ')) * Px ^ (1 / (2 * θ')) := by
          rw [← Real.rpow_add hPx_pos]
          simp
        conv_lhs => rw [hsplit]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hPx_pos.le hPx_le hexp_pos.le)
          (Real.rpow_nonneg hPx_pos.le _)
      -- Bound `F(x⁺) - F⋆ ≤ (2 c_GM)^(-1/(2θ')) * Px^(1/(2θ'))`
      have hplus_rpow : P.obj (P.proxStep P.L x) - P.Fstar ≤
          (2 * c_GM) ^ (-(1 / (2 * θ'))) * Px ^ (1 / (2 * θ')) := by
        have h1 : (P.obj (P.proxStep P.L x) - P.Fstar) ^ (2 * θ') ≤ (2 * c_GM)⁻¹ * Px := by
          have hle : c_GM * (P.obj (P.proxStep P.L x) - P.Fstar) ^ (2 * θ') ≤ (1 / 2) * Px := by
            linarith
          have hdiv := div_le_div_of_nonneg_right hle hc.le
          have hlhs : c_GM * (P.obj (P.proxStep P.L x) - P.Fstar) ^ (2 * θ') / c_GM =
              (P.obj (P.proxStep P.L x) - P.Fstar) ^ (2 * θ') := mul_div_cancel_left₀ _ hc.ne'
          have hrhs : (1 / 2) * Px / c_GM = (2 * c_GM)⁻¹ * Px := by
            field_simp [hc.ne']
          linarith
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hgap_plus_nonneg _) h1 hinv_pos.le
        rw [← Real.rpow_mul hgap_plus_nonneg, mul_one_div_cancel h2θ_pos.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) hPx_pos.le,
          Real.inv_rpow (by positivity : (0 : ℝ) ≤ 2 * c_GM), ← Real.rpow_neg (by positivity)] at h2
        exact h2
      -- Combine to `F(x) - F⋆ ≤ A * Px^(1/(2θ'))`
      have hgap_le : P.obj x - P.Fstar ≤ A * Px ^ (1 / (2 * θ')) := by
        have h1 : P.obj x - P.obj (P.proxStep P.L x) ≤
            (3 / (2 * P.L)) * ((2 * P.L * Δ) ^ (1 - 1 / (2 * θ')) * Px ^ (1 / (2 * θ'))) :=
          le_trans h13.2.2 (mul_le_mul_of_nonneg_left hPx_rpow (by positivity))
        have h2 : P.obj x - P.Fstar ≤
            (3 / (2 * P.L)) * ((2 * P.L * Δ) ^ (1 - 1 / (2 * θ')) * Px ^ (1 / (2 * θ'))) +
            (2 * c_GM) ^ (-(1 / (2 * θ'))) * Px ^ (1 / (2 * θ')) := by linarith
        simpa only [A, add_mul, mul_assoc] using h2
      -- Raise to `2 θ'` power
      have hpow := Real.rpow_le_rpow hgap_nonneg hgap_le h2θ_pos.le
      rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hPx_pos.le _),
        ← Real.rpow_mul hPx_pos.le, one_div_mul_cancel h2θ_pos.ne', Real.rpow_one] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg hA_pos.le (-(2 * θ'))))
      have hrhs : (1 / 2) * A ^ (-(2 * θ')) * (A ^ (2 * θ') * Px) = (1 / 2) * Px := by
        have hcancel : A ^ (-(2 * θ')) * A ^ (2 * θ') = 1 := by
          rw [← Real.rpow_add hA_pos, neg_add_cancel, Real.rpow_zero]
        calc (1 / 2) * A ^ (-(2 * θ')) * (A ^ (2 * θ') * Px)
            = (1 / 2) * (A ^ (-(2 * θ')) * A ^ (2 * θ')) * Px := by ring
          _ = (1 / 2) * Px := by rw [hcancel, mul_one]
      linarith
  refine ⟨hgen hθ_gt hθ_le, ?_⟩
  intro hwgmd
  have h1 := hgen (by norm_num : (1 / 2 : ℝ) < 1) (le_refl 1) hwgmd
  -- Simplify constant at `θ = 1`
  have hconst : (1 / 2) * ((3 / (2 * P.L)) * (2 * P.L * Δ) ^ (1 - 1 / (2 * (1 : ℝ))) +
      (2 * c_GM) ^ (-(1 / (2 * (1 : ℝ))))) ^ (-(2 * (1 : ℝ))) =
      P.L * c_GM / (3 * Real.sqrt (c_GM * Δ) + Real.sqrt P.L) ^ 2 := by
    have hhalf : (1 - 1 / (2 * (1 : ℝ))) = (1 / 2 : ℝ) := by norm_num
    have hnhalf : (-(1 / (2 * (1 : ℝ)))) = (-(1 / 2) : ℝ) := by norm_num
    have hntwo : (-(2 * (1 : ℝ))) = ((-2 : ℤ) : ℝ) := by norm_num
    rw [hhalf, hnhalf, hntwo, Real.rpow_intCast, zpow_neg, zpow_two,
      ← Real.sqrt_eq_rpow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsL : Real.sqrt P.L ≠ 0 := (Real.sqrt_pos.mpr P.hL).ne'
    have hsc : Real.sqrt c_GM ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hA_eq : 3 / (2 * P.L) * Real.sqrt (2 * P.L * Δ) + (Real.sqrt (2 * c_GM))⁻¹ =
        (3 * Real.sqrt (c_GM * Δ) + Real.sqrt P.L) / Real.sqrt (2 * P.L * c_GM) := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * P.L), Real.sqrt_mul (by norm_num),
        Real.sqrt_mul (by norm_num), Real.sqrt_mul hc.le,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * P.L), Real.sqrt_mul (by norm_num)]
      have hsqL : Real.sqrt P.L * Real.sqrt P.L = P.L := Real.mul_self_sqrt P.hL.le
      field_simp [P.hL.ne', hs2, hsL, hsc]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      calc Real.sqrt P.L * (3 * 2 * Real.sqrt P.L * Real.sqrt Δ * Real.sqrt c_GM + 2 * P.L)
          = 6 * (Real.sqrt P.L * Real.sqrt P.L) * Real.sqrt Δ * Real.sqrt c_GM +
              2 * P.L * Real.sqrt P.L := by ring
        _ = 2 * P.L * (3 * Real.sqrt Δ * Real.sqrt c_GM + Real.sqrt P.L) := by rw [hsqL]; ring
    rw [hA_eq, ← sq]
    have hsq_all : Real.sqrt (2 * P.L * c_GM) ^ 2 = 2 * P.L * c_GM :=
      Real.sq_sqrt (by positivity)
    calc (1 / 2) * (((3 * Real.sqrt (c_GM * Δ) + Real.sqrt P.L) /
            Real.sqrt (2 * P.L * c_GM)) ^ 2)⁻¹
        = (1 / 2) * (Real.sqrt (2 * P.L * c_GM) ^ 2 /
            (3 * Real.sqrt (c_GM * Δ) + Real.sqrt P.L) ^ 2) := by
            rw [div_pow, inv_div]
      _ = P.L * c_GM / (3 * Real.sqrt (c_GM * Δ) + Real.sqrt P.L) ^ 2 := by
            rw [hsq_all]; ring
  rwa [hconst] at h1

/-! ### Separating Quadratic Counterexample `F(x) = (L/2) x²`, `Ψ ≡ 0` -/

section QuadCounterexample

private def quadProblem {L : ℝ} (hL : 0 < L) : CompositeProblem ℝ where
  dom := Set.univ
  f := fun y => (L / 2) * y ^ 2
  gradF := fun y => L * y
  ψ := fun _ => 0
  L := L
  hL := hL
  hdom_nonempty := ⟨0, trivial⟩
  hdom_convex := convex_univ
  hψ_convex := convexOn_const 0 convex_univ
  hf_deriv := fun x _ => by
    apply hasFDerivAt_innerSL_of_hasDerivAt
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := hasDerivAt_sq x
    convert h1.const_mul (L / 2) using 1
    ring
  hgrad_lip := fun x _ y _ => by
    simp only [Real.norm_eq_abs]
    have heq : L * x - L * y = L * (x - y) := by ring
    rw [heq, abs_mul, abs_of_pos hL]
  Fstar := 0
  hFstar_glb := by
    constructor
    · rintro _ ⟨y, _, rfl⟩
      simp only [add_zero]
      positivity
    · intro b hb
      have h0 : (L / 2) * (0 : ℝ) ^ 2 + 0 = 0 := by ring
      exact h0 ▸ hb ⟨0, trivial, rfl⟩
  hprox := by
    intro β hβ x _
    refine ⟨x - (L * x) / β, trivial, ?_⟩
    intro y _
    simp only [real_inner_mul, Real.norm_eq_abs, sq_abs, sub_zero, add_zero]
    have hdiff : ((y - x) * (L * x) + β / 2 * (y - x) ^ 2) -
        ((x - L * x / β - x) * (L * x) + β / 2 * (x - L * x / β - x) ^ 2) =
        (β / 2) * (y - (x - L * x / β)) ^ 2 := by
      field_simp [hβ.ne']
      ring
    have hsq : 0 ≤ (β / 2) * (y - (x - L * x / β)) ^ 2 := by positivity
    linarith

private lemma quad_proxStep {L : ℝ} (hL : 0 < L) (x : ℝ) :
    (quadProblem hL).proxStep L x = 0 := by
  let P := quadProblem hL
  apply P.proxStep_eq_of_isProxStep hL trivial
  refine ⟨trivial, ?_⟩
  intro y _
  simp only [CompositeProblem.quadModel, P, quadProblem, real_inner_mul,
    Real.norm_eq_abs, sq_abs, sub_zero, add_zero]
  have hdiff : ((y - x) * (L * x) + L / 2 * (y - x) ^ 2) -
      ((0 - x) * (L * x) + L / 2 * (0 - x) ^ 2) = (L / 2) * y ^ 2 := by ring
  have hsq : 0 ≤ (L / 2) * y ^ 2 := by positivity
  linarith

private lemma quad_proxPL {L : ℝ} (hL : 0 < L) (x : ℝ) :
    (quadProblem hL).proxPL L x = L ^ 2 * x ^ 2 := by
  unfold CompositeProblem.proxPL
  rw [quad_proxStep hL x]
  simp only [CompositeProblem.quadModel, quadProblem, real_inner_mul,
    Real.norm_eq_abs, sq_abs, sub_zero, add_zero]
  ring

private lemma quad_gmd_all {L : ℝ} (hL : 0 < L) {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    (quadProblem hL).GMDThetaOn (quadProblem hL).dom θ c := by
  intro x _
  have hL_eq : (quadProblem hL).L = L := rfl
  rw [hL_eq, quad_proxStep hL x]
  have hobj0 : (quadProblem hL).obj 0 - (quadProblem hL).Fstar = 0 := by
    simp [CompositeProblem.obj, quadProblem]
  rw [hobj0, Real.zero_rpow (by linarith : 2 * θ ≠ 0), mul_zero]
  positivity

end QuadCounterexample

def spec_theorem_1_3_counterexamples : Prop :=
  ∀ {L : ℝ}, 0 < L →
    (∀ {θ : ℝ}, 1 / 2 < θ →
      ∃ P : CompositeProblem ℝ, P.L = L ∧
        (∀ c_GM : ℝ, P.GMDThetaOn P.dom θ c_GM) ∧
        (∀ c_PL : ℝ, 0 < c_PL → ¬ P.PPLThetaOn P.dom θ c_PL) ∧
        (∀ c_KL : ℝ, 0 < c_KL → ¬ P.KLThetaOn P.dom θ c_KL)) ∧
    (∀ {θ : ℝ}, 0 < θ → θ < 1 / 2 →
      ∃ P : CompositeProblem ℝ, P.L = L ∧
        (∀ c_GM : ℝ, P.GMDThetaOn P.dom θ c_GM) ∧
        (∀ r : ℝ, 0 < r → ∀ c_PL : ℝ, 0 < c_PL → ¬ P.PPLThetaOn (Metric.ball 0 r) θ c_PL) ∧
        (∀ r : ℝ, 0 < r → ∀ c_KL : ℝ, 0 < c_KL → ¬ P.KLThetaOn (Metric.ball 0 r) θ c_KL))

theorem theorem_1_3_counterexamples : spec_theorem_1_3_counterexamples := by
  intro L hL
  let P := quadProblem hL
  have hsub_grad : ∀ x : ℝ, P.IsSubgradF x (L * x) := by
    intro x y _
    simp [P, quadProblem]
  have hfail_at : ∀ {θ c x : ℝ}, 0 < x → 0 < c →
      L < c * ((L / 2) * x ^ 2) ^ (2 * θ - 1) →
      ¬ (c * (P.obj x - P.Fstar) ^ (2 * θ) ≤ (1 / 2) * P.proxPL L x) := by
    intro θ c x hx hc hlt hle
    have hFx : P.obj x - P.Fstar = (L / 2) * x ^ 2 := by
      simp [CompositeProblem.obj, P, quadProblem]
    have hPx : (1 / 2) * P.proxPL L x = L * ((L / 2) * x ^ 2) := by
      rw [quad_proxPL hL x]; ring
    rw [hFx, hPx] at hle
    have hu_pos : 0 < (L / 2) * x ^ 2 := by positivity
    have hsplit : ((L / 2) * x ^ 2) ^ (2 * θ) =
        ((L / 2) * x ^ 2) ^ (2 * θ - 1) * ((L / 2) * x ^ 2) := by
      have h1 : ((L / 2) * x ^ 2) ^ (2 * θ - 1) * ((L / 2) * x ^ 2) ^ (1 : ℝ) =
          ((L / 2) * x ^ 2) ^ ((2 * θ - 1) + 1) := (Real.rpow_add hu_pos _ _).symm
      rw [Real.rpow_one] at h1
      rw [h1]
      ring_nf
    rw [hsplit] at hle
    nlinarith
  have hfail_kl_at : ∀ {θ c x : ℝ}, 0 < x → 0 < c →
      L < c * ((L / 2) * x ^ 2) ^ (2 * θ - 1) →
      ¬ (c * (P.obj x - P.Fstar) ^ (2 * θ) ≤ (1 / 2) * ‖(L * x : ℝ)‖ ^ 2) := by
    intro θ c x hx hc hlt hle
    have hnorm : (1 / 2) * ‖(L * x : ℝ)‖ ^ 2 = (1 / 2) * P.proxPL L x := by
      rw [quad_proxPL hL x, Real.norm_eq_abs, sq_abs]; ring
    rw [hnorm] at hle
    exact hfail_at hx hc hlt hle
  constructor
  · -- Super-critical `θ > 1/2`: global converse fails
    intro θ hθ
    have hθ_pos : 0 < θ := by linarith
    refine ⟨P, rfl, quad_gmd_all hL hθ_pos, ?_, ?_⟩
    · intro c hc hppl
      have hexp : 0 < 2 * θ - 1 := by linarith
      set u := (2 * L / c) ^ (1 / (2 * θ - 1))
      have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
      set x := Real.sqrt (2 * u / L)
      have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
      have hFx : (L / 2) * x ^ 2 = u := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * u / L)]
        field_simp [hL.ne']
      have hpow : u ^ (2 * θ - 1) = 2 * L / c := by
        simp only [u]
        rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * L / c), one_div_mul_cancel hexp.ne',
          Real.rpow_one]
      have hlt : L < c * ((L / 2) * x ^ 2) ^ (2 * θ - 1) := by
        rw [hFx, hpow]
        have heq : c * (2 * L / c) = 2 * L := mul_div_cancel₀ _ hc.ne'
        linarith
      exact hfail_at hx_pos hc hlt (hppl x trivial)
    · intro c hc hkl
      have hexp : 0 < 2 * θ - 1 := by linarith
      set u := (2 * L / c) ^ (1 / (2 * θ - 1))
      have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
      set x := Real.sqrt (2 * u / L)
      have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
      have hFx : (L / 2) * x ^ 2 = u := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * u / L)]
        field_simp [hL.ne']
      have hpow : u ^ (2 * θ - 1) = 2 * L / c := by
        simp only [u]
        rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * L / c), one_div_mul_cancel hexp.ne',
          Real.rpow_one]
      have hlt : L < c * ((L / 2) * x ^ 2) ^ (2 * θ - 1) := by
        rw [hFx, hpow]
        have heq : c * (2 * L / c) = 2 * L := mul_div_cancel₀ _ hc.ne'
        linarith
      exact hfail_kl_at hx_pos hc hlt (hkl x trivial (L * x) (hsub_grad x))
  · -- Sub-critical `0 < θ < 1/2`: local converse fails on every ball `Metric.ball 0 r`
    intro θ hθ0 hθ1
    have hexp : 0 < 1 - 2 * θ := by linarith
    have hexists_x : ∀ r > 0, ∀ c > 0,
        ∃ x : ℝ, 0 < x ∧ x ∈ Metric.ball (0 : ℝ) r ∧
          L < c * ((L / 2) * x ^ 2) ^ (2 * θ - 1) := by
      intro r hr c hc
      set u0 := (c / (2 * L)) ^ (1 / (1 - 2 * θ))
      have hu0_pos : 0 < u0 := Real.rpow_pos_of_pos (by positivity) _
      set u := min u0 ((L / 2) * (r / 2) ^ 2)
      have hu_pos : 0 < u := lt_min hu0_pos (by positivity)
      set x := Real.sqrt (2 * u / L)
      have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
      have hFx : (L / 2) * x ^ 2 = u := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * u / L)]
        field_simp [hL.ne']
      have hx_lt_r : x < r := by
        have hule : u ≤ (L / 2) * (r / 2) ^ 2 := min_le_right _ _
        have hsq : x ^ 2 ≤ (r / 2) ^ 2 := by
          rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * u / L)]
          have h1 : 2 * u / L ≤ (r / 2) ^ 2 := by
            rw [div_le_iff₀ hL]
            linarith
          exact h1
        have hle : x ≤ r / 2 := by nlinarith
        linarith
      have hx_ball : x ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
        exact hx_lt_r
      have hlt : L < c * ((L / 2) * x ^ 2) ^ (2 * θ - 1) := by
        rw [hFx]
        have hpow_le : u ^ (1 - 2 * θ) ≤ c / (2 * L) := by
          have h1 := Real.rpow_le_rpow hu_pos.le (min_le_left u0 _) hexp.le
          have h2 : u0 ^ (1 - 2 * θ) = c / (2 * L) := by
            simp only [u0]
            rw [← Real.rpow_mul (by positivity : 0 ≤ c / (2 * L)),
              one_div_mul_cancel hexp.ne', Real.rpow_one]
          linarith
        have hneg : u ^ (2 * θ - 1) = (u ^ (1 - 2 * θ))⁻¹ := by
          have heq : 2 * θ - 1 = -(1 - 2 * θ) := by ring
          rw [heq, Real.rpow_neg hu_pos.le]
        rw [hneg]
        have hu_pow_pos : 0 < u ^ (1 - 2 * θ) := Real.rpow_pos_of_pos hu_pos _
        have hinv : (c / (2 * L))⁻¹ ≤ (u ^ (1 - 2 * θ))⁻¹ :=
          inv_anti₀ hu_pow_pos hpow_le
        have hm := mul_le_mul_of_nonneg_left hinv hc.le
        have heq : c * (c / (2 * L))⁻¹ = 2 * L := by
          field_simp [hc.ne', hL.ne']
        linarith
      exact ⟨x, hx_pos, hx_ball, hlt⟩
    refine ⟨P, rfl, quad_gmd_all hL hθ0, ?_, ?_⟩
    · intro r hr c hc hppl
      rcases hexists_x r hr c hc with ⟨x, hx_pos, hx_ball, hlt⟩
      exact hfail_at hx_pos hc hlt (hppl x hx_ball)
    · intro r hr c hc hkl
      rcases hexists_x r hr c hc with ⟨x, hx_pos, hx_ball, hlt⟩
      exact hfail_kl_at hx_pos hc hlt (hkl x hx_ball (L * x) (hsub_grad x))

end H20_01

-- Public target comparisons and axiom reports.
example : H20_01.spec_lemma_1_1_prox_subgrad := H20_01.lemma_1_1_prox_subgrad
#print axioms H20_01.lemma_1_1_prox_subgrad
example : H20_01.spec_lemma_1_2_interlacing := H20_01.lemma_1_2_interlacing
#print axioms H20_01.lemma_1_2_interlacing
example : H20_01.spec_lemma_1_3_smoothness_bounds := H20_01.lemma_1_3_smoothness_bounds
#print axioms H20_01.lemma_1_3_smoothness_bounds
example : H20_01.spec_lemma_1_4_step_scaling_and_ceiling := H20_01.lemma_1_4_step_scaling_and_ceiling
#print axioms H20_01.lemma_1_4_step_scaling_and_ceiling
example : H20_01.spec_theorem_1_1a_ppl_implies_sgmd := H20_01.theorem_1_1a_ppl_implies_sgmd
#print axioms H20_01.theorem_1_1a_ppl_implies_sgmd
example : H20_01.spec_theorem_1_1a_witness_exact := H20_01.theorem_1_1a_witness_exact
#print axioms H20_01.theorem_1_1a_witness_exact
example : H20_01.spec_theorem_1_1b_sgmd_implies_ppl := H20_01.theorem_1_1b_sgmd_implies_ppl
#print axioms H20_01.theorem_1_1b_sgmd_implies_ppl
example : H20_01.spec_theorem_1_1b_witness_exact := H20_01.theorem_1_1b_witness_exact
#print axioms H20_01.theorem_1_1b_witness_exact
example : H20_01.spec_theorem_1_1b_witness_infty_exact := H20_01.theorem_1_1b_witness_infty_exact
#print axioms H20_01.theorem_1_1b_witness_infty_exact
example : H20_01.spec_theorem_1_2_three_way_equivalence := H20_01.theorem_1_2_three_way_equivalence
#print axioms H20_01.theorem_1_2_three_way_equivalence
example : H20_01.spec_theorem_1_2_unconstrained_refinements := H20_01.theorem_1_2_unconstrained_refinements
#print axioms H20_01.theorem_1_2_unconstrained_refinements
example : H20_01.spec_theorem_1_3_forward_all_theta := H20_01.theorem_1_3_forward_all_theta
#print axioms H20_01.theorem_1_3_forward_all_theta
example : H20_01.spec_theorem_1_3_sublevel_converse := H20_01.theorem_1_3_sublevel_converse
#print axioms H20_01.theorem_1_3_sublevel_converse
example : H20_01.spec_theorem_1_3_counterexamples := H20_01.theorem_1_3_counterexamples
#print axioms H20_01.theorem_1_3_counterexamples

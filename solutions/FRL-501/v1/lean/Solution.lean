import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

set_option autoImplicit false

namespace FrontierRL.CyclicForgetting501

noncomputable section

-- ============================================================================
-- Section 1: Problem setup, ordered projection composition, and telescoping
-- ============================================================================

-- Ordered composition P_{T-1} ∘ ... ∘ P_1 ∘ P_0 (applies P_0 first, P_{T-1} last).
def composeRange {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ∀ {T : ℕ} (_ : Fin T → E →L[𝕜] E), E →L[𝕜] E
  | 0, _ => ContinuousLinearMap.id 𝕜 E
  | _ + 1, P => (P (Fin.last _)).comp (composeRange (fun i => P i.castSucc))

private lemma foldl_comp_eq_comp_foldl {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : E →L[𝕜] E) (l : List (E →L[𝕜] E)) :
    l.foldl ContinuousLinearMap.comp A =
      A.comp (l.foldl ContinuousLinearMap.comp (ContinuousLinearMap.id 𝕜 E)) := by
  induction l generalizing A with
  | nil => simp
  | cons B t ih =>
    simp only [List.foldl_cons, ContinuousLinearMap.id_comp]
    rw [ih (A.comp B), ih B, ContinuousLinearMap.comp_assoc]

theorem composeRange_eq_list_foldl {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ∀ {T : ℕ} (P : Fin T → E →L[𝕜] E),
      composeRange P =
        (List.ofFn P).reverse.foldl ContinuousLinearMap.comp (ContinuousLinearMap.id 𝕜 E)
  | 0, _ => by simp [composeRange]
  | n + 1, P => by
    rw [composeRange, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.foldl_cons,
      ContinuousLinearMap.id_comp, foldl_comp_eq_comp_foldl, composeRange_eq_list_foldl]

-- Orthogonal projection onto ker(A) as an endomorphism of EuclideanSpace ℝ (Fin d).
def kernelProj {d r : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (LinearMap.ker A.toLinearMap).starProjection

-- Single complete cycle P_T ∘ ... ∘ P_1 in the fixed order 1, 2, ..., T.
def cyclicOperator {T d : ℕ} {rows : Fin T → ℕ}
    (X : (i : Fin T) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (rows i))) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  composeRange (fun i => kernelProj (X i))

-- Final iterate w_{mT} = (P_T ⋯ P_1)^m w_0 after m complete cycles.
def cyclicIterate {T d : ℕ} {rows : Fin T → ℕ}
    (X : (i : Fin T) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (rows i)))
    (m : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((cyclicOperator X) ^ m) w₀

-- Mean squared training residual (forgetting) over the T tasks.
def forgetting {T d : ℕ} {rows : Fin T → ℕ}
    (X : (i : Fin T) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (rows i)))
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (T : ℝ)) * ∑ i : Fin T, ‖X i w‖ ^ 2

-- Exact algebraic telescoping identity for any ring elements A, B and m ≥ 1.
theorem ring_telescoping {R : Type*} [Ring R] (A B : R) :
    ∀ m : ℕ, 1 ≤ m →
      A * B ^ m - (A * B) ^ m =
        ∑ k ∈ Finset.Ico 1 m, (A * B) ^ (m - 1 - k) * A * B * (1 - A) * B ^ k
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := ring_telescoping A B (m + 1) (by omega)
    have hstep :
        A * B ^ (m + 2) - (A * B) ^ (m + 2) =
          A * B * (1 - A) * B ^ (m + 1) + (A * B) * (A * B ^ (m + 1) - (A * B) ^ (m + 1)) := by
      have hB : B ^ (m + 2) = B * B ^ (m + 1) := pow_succ' B (m + 1)
      have hAB : (A * B) ^ (m + 2) = (A * B) * (A * B) ^ (m + 1) := pow_succ' (A * B) (m + 1)
      rw [hB, hAB, mul_sub, sub_mul, mul_one, mul_sub]
      simp only [mul_assoc]
      abel
    rw [hstep, ih, Finset.mul_sum]
    have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : m + 2 - 1 - (m + 1) = 0 := by omega
    rw [h0, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < m + 1 := (Finset.mem_Ico.mp hk).2
    have hexp : m + 2 - 1 - k = (m + 1 - 1 - k) + 1 := by omega
    rw [hexp, pow_succ']
    simp only [mul_assoc]

-- ============================================================================
-- Section 2: Elementary real and complex inequalities
-- ============================================================================

private lemma nonneg_of_deriv_nonneg_on_Ici {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) (h0 : 0 ≤ f 0) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hf y).deriv]
        exact hf' y (le_of_lt (by simpa [interior_Ici] using hy)))
  exact h0.trans (hmono (Set.left_mem_Ici) hx hx)

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t)
    (fun t => by
      have h1 := Real.hasDerivAt_cos t
      have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub
          (((hasDerivAt_pow 2 t).div_const 2)) using 1
        ring
      convert h1.sub h2 using 1
      ring)
    (fun t ht => sub_nonneg.mpr (Real.sin_le ht))
    (by norm_num) hx
  linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (fun t => by
      have h1 := Real.hasDerivAt_sin t
      have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        convert (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6) using 1
        ring
      exact h1.sub h2)
    (fun t ht => sub_nonneg.mpr (one_sub_sq_div_two_le_cos ht))
    (by norm_num) hx
  linarith

private lemma cos_le_deg4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24) using 1
        ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1
      ring)
    (fun t ht => sub_nonneg.mpr (sub_cube_div_six_le_sin ht))
    (by norm_num) hx
  linarith

private lemma sin_le_deg5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        convert ((hasDerivAt_id t).sub
          ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120) using 1
        ring
      exact h1.sub (Real.hasDerivAt_sin t))
    (fun t ht => sub_nonneg.mpr (cos_le_deg4 ht))
    (by norm_num) hx
  linarith

private lemma deg6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
          (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub
          ((hasDerivAt_pow 6 t).div_const 720) using 1
        ring
      convert (Real.hasDerivAt_cos t).sub h1 using 1
      ring)
    (fun t ht => sub_nonneg.mpr (sin_le_deg5 ht))
    (by norm_num) hx
  linarith

private lemma deg7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
        convert (((hasDerivAt_id t).sub
          ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub
          ((hasDerivAt_pow 7 t).div_const 5040) using 1
        ring
      exact (Real.hasDerivAt_sin t).sub h1)
    (fun t ht => sub_nonneg.mpr (deg6_le_cos ht))
    (by norm_num) hx
  linarith

private lemma cos_le_deg8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (fun t => by
      have h1 : HasDerivAt
          (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)
          (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040) t := by
        convert ((((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub
          ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320) using 1
        ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1
      ring)
    (fun t ht => sub_nonneg.mpr (deg7_le_sin ht))
    (by norm_num) hx
  linarith

theorem pi_lt_315 : Real.pi < 3.15 := by
  have hcos : Real.cos (1574 / 1000 : ℝ) < 0 := by
    have hle := cos_le_deg8 (x := (1574 / 1000 : ℝ)) (by norm_num)
    linarith [hle, show (1 - (1574 / 1000 : ℝ) ^ 2 / 2 + (1574 / 1000 : ℝ) ^ 4 / 24 -
      (1574 / 1000 : ℝ) ^ 6 / 720 + (1574 / 1000 : ℝ) ^ 8 / 40320) < 0 by norm_num]
  have hnot : ¬ ((1574 / 1000 : ℝ) < Real.pi / 2) := by
    intro hlt
    have hpos : 0 < Real.cos (1574 / 1000 : ℝ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    linarith
  linarith

theorem exp_one_lt_six : Real.exp 1 < 6 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hneg : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hneg] at h1
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  rw [hsq]
  nlinarith [Real.exp_pos (1 / 2)]

theorem one_lt_log_six : (1 : ℝ) < Real.log 6 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact exp_one_lt_six

-- Complex exponential chord identity: ‖exp (I * t) - 1‖ = 2 * |sin (t / 2)|.
theorem norm_cexp_I_mul_sub_one (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ = 2 * |Real.sin (t / 2)| := by
  have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.exp (Complex.I * (t : ℂ)) - 1).re = Real.cos t - 1 := by
      rw [Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp (Complex.I * (t : ℂ)) - 1).im = Real.sin t := by
      rw [Complex.sub_im, Complex.one_im, mul_comm, Complex.exp_ofReal_mul_I_im, sub_zero]
    rw [hre, him, mul_pow, sq_abs]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul (t / 2)
      have h2 : 2 * (t / 2) = t := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq t
    nlinarith
  have hL : 0 ≤ ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ := norm_nonneg _
  have hR : 0 ≤ 2 * |Real.sin (t / 2)| := by positivity
  nlinarith [sq_abs (‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ - 2 * |Real.sin (t / 2)|)]

theorem norm_cexp_neg_I_mul_sub_one (t : ℝ) :
    ‖Complex.exp (-(Complex.I * (t : ℂ))) - 1‖ = 2 * |Real.sin (t / 2)| := by
  have h : -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, norm_cexp_I_mul_sub_one, neg_div, Real.sin_neg, abs_neg]

theorem norm_cexp_I_mul_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  rw [norm_cexp_I_mul_sub_one]
  have h := Real.abs_sin_le_abs (x := t / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

-- Quadratic Taylor bound: ‖exp (I * t) - 1 - I * t‖ ≤ t^2 / 2 for all real t.
theorem norm_cexp_I_mul_sub_one_sub_I_mul_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ t ^ 2 / 2 := by
  have hpoly : ∀ u : ℝ, 0 ≤ u →
      0 ≤ u ^ 4 / 4 - u ^ 2 + 2 * u * Real.sin u + 2 * Real.cos u - 2 := by
    intro u hu
    refine nonneg_of_deriv_nonneg_on_Ici
      (f := fun s => s ^ 4 / 4 - s ^ 2 + 2 * s * Real.sin s + 2 * Real.cos s - 2)
      (f' := fun s => s * (s ^ 2 - 4 * Real.sin (s / 2) ^ 2))
      (fun s => by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 4 / 4 - x ^ 2) (s ^ 3 - 2 * s) s := by
          convert ((hasDerivAt_pow 4 s).div_const 4).sub (hasDerivAt_pow 2 s) using 1
          ring
        have h2 : HasDerivAt (fun x : ℝ => 2 * x * Real.sin x)
            (2 * Real.sin s + 2 * s * Real.cos s) s := by
          have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
            simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
          exact ha.mul (Real.hasDerivAt_sin s)
        have h3 : HasDerivAt (fun x : ℝ => 2 * Real.cos x) (-2 * Real.sin s) s := by
          convert (Real.hasDerivAt_cos s).const_mul (2 : ℝ) using 1
          ring
        have hcos : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
          have h := Real.cos_two_mul (s / 2)
          have h2' : 2 * (s / 2) = s := by ring
          rw [h2'] at h
          linarith [Real.sin_sq_add_cos_sq (s / 2)]
        convert ((h1.add h2).add h3).sub (hasDerivAt_const s (2 : ℝ)) using 1
        rw [hcos]; ring)
      (fun s hs => by
        have hsin : Real.sin (s / 2) ^ 2 ≤ (s / 2) ^ 2 := Real.sin_sq_le_sq
        have hfac : 0 ≤ s ^ 2 - 4 * Real.sin (s / 2) ^ 2 := by nlinarith
        exact mul_nonneg hs hfac)
      (by norm_num) hu
  have hmain : 0 ≤ t ^ 4 / 4 - t ^ 2 + 2 * t * Real.sin t + 2 * Real.cos t - 2 := by
    rcases le_total 0 t with ht | ht
    · exact hpoly t ht
    · have h := hpoly (-t) (neg_nonneg.mpr ht)
      rw [Real.sin_neg, Real.cos_neg] at h
      linarith [h]
  have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ^ 2 ≤ (t ^ 2 / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)).re = Real.cos t - 1 := by
      simp [mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)).im = Real.sin t - t := by
      simp [mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hsc := Real.sin_sq_add_cos_sq t
    nlinarith
  have hL : 0 ≤ ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ := norm_nonneg _
  have hR : 0 ≤ t ^ 2 / 2 := by positivity
  nlinarith

-- Concavity lower bound: sin (π p) ≥ 2 * min p (1 - p) on [0, 1].
theorem two_mul_min_le_sin_pi_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * min p (1 - p) ≤ Real.sin (Real.pi * p) := by
  rcases le_total p (1 / 2) with hhalf | hhalf
  · have hmin : min p (1 - p) = p := min_eq_left (by linarith)
    rw [hmin]
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hp0)
      (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * p) = 2 * p := by
      field_simp [Real.pi_pos.ne']
    linarith
  · have hmin : min p (1 - p) = 1 - p := min_eq_right (by linarith)
    rw [hmin]
    have hsym : Real.sin (Real.pi * p) = Real.sin (Real.pi * (1 - p)) := by
      have : Real.pi * p = Real.pi - Real.pi * (1 - p) := by ring
      rw [this, Real.sin_pi_sub]
    rw [hsym]
    have h := Real.mul_le_sin (x := Real.pi * (1 - p))
      (mul_nonneg Real.pi_pos.le (by linarith))
      (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * (1 - p)) = 2 * (1 - p) := by
      field_simp [Real.pi_pos.ne']
    linarith

-- Telescoping inverse-square tail bound: ∑_{h=a+1}^b 1/h^2 ≤ 1/a - 1/b for 1 ≤ a ≤ b.
theorem sum_inv_sq_Icc_le_sub (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ h ∈ Finset.Icc (a + 1) b, (1 / (h : ℝ) ^ 2) ≤ 1 / (a : ℝ) - 1 / (b : ℝ) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb1 : 1 ≤ b := le_trans ha hab'
      have hsplit : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hterm : (1 / ((b + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (b : ℝ) - 1 / ((b + 1 : ℕ) : ℝ) := by
        have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
        have hb1pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
        rw [div_sub_div _ _ hbpos.ne' hb1pos.ne']
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      linarith [ih hab']

theorem sum_inv_sq_Icc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ h ∈ Finset.Icc (a + 1) b, (1 / (h : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  rcases le_or_gt a b with hab | hba
  · have h := sum_inv_sq_Icc_le_sub a b ha hab
    have hpos : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · have hempty : Finset.Icc (a + 1) b = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    positivity

-- Lemma 3(1): Elementary finite H^{1/2} kernel bound.
theorem sin_sq_div_sq_sum_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : ℕ) :
    ∑ h ∈ Finset.Icc 1 H, Real.sin (Real.pi * p * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2 ≤
      24 * p * (1 - p) := by
  have hhalf : ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 2 →
      ∑ h ∈ Finset.Icc 1 H, Real.sin (Real.pi * q * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2 ≤
        24 * q * (1 - q) := by
    intro q hq0 hqhalf
    rcases eq_or_lt_of_le hq0 with rfl | hqpos
    · simp
    · let Np : ℕ := Nat.floor (1 / q)
      have hinv : (2 : ℝ) ≤ 1 / q := by
        rw [le_div_iff₀ hqpos]; linarith
      have hNp2 : 2 ≤ Np := Nat.le_floor hinv
      have hNp_le : (Np : ℝ) ≤ 1 / q := Nat.floor_le (by positivity)
      have hNp_gt : 1 / q < (Np : ℝ) + 1 := Nat.lt_floor_add_one (1 / q)
      have hsplit : Finset.Icc 1 H =
          Finset.Icc 1 (min H Np) ∪ Finset.Icc (Np + 1) H := by
        ext h
        simp only [Finset.mem_Icc, Finset.mem_union, le_min_iff]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (min H Np)) (Finset.Icc (Np + 1) H) := by
        rw [Finset.disjoint_left]
        intro h h1 h2
        simp only [Finset.mem_Icc, le_min_iff] at h1 h2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hpart1 :
          ∑ h ∈ Finset.Icc 1 (min H Np), Real.sin (Real.pi * q * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2 ≤
            Real.pi ^ 2 * q := by
        have hterm : ∀ h ∈ Finset.Icc 1 (min H Np),
            Real.sin (Real.pi * q * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2 ≤ Real.pi ^ 2 * q ^ 2 := by
          intro h hh
          have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by
            have := (Finset.mem_Icc.mp hh).1; omega)
          have hsin : Real.sin (Real.pi * q * (h : ℝ)) ^ 2 ≤ (Real.pi * q * (h : ℝ)) ^ 2 :=
            Real.sin_sq_le_sq
          rw [div_le_iff₀ (by positivity)]
          linarith [show (Real.pi * q * (h : ℝ)) ^ 2 = Real.pi ^ 2 * q ^ 2 * (h : ℝ) ^ 2 by ring]
        calc
          ∑ h ∈ Finset.Icc 1 (min H Np), Real.sin (Real.pi * q * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2
              ≤ ∑ _h ∈ Finset.Icc 1 (min H Np), (Real.pi ^ 2 * q ^ 2) := Finset.sum_le_sum hterm
          _ = ((Finset.Icc 1 (min H Np)).card : ℝ) * (Real.pi ^ 2 * q ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Np : ℝ) * (Real.pi ^ 2 * q ^ 2) := by
                gcongr
                have hcard : (Finset.Icc 1 (min H Np)).card ≤ Np := by
                  rw [Nat.card_Icc]; omega
                exact_mod_cast hcard
          _ ≤ (1 / q) * (Real.pi ^ 2 * q ^ 2) := by gcongr
          _ = Real.pi ^ 2 * q := by field_simp [hqpos.ne']
      have hpart2 :
          ∑ h ∈ Finset.Icc (Np + 1) H, Real.sin (Real.pi * q * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2 ≤
            (3 / 2 : ℝ) * q := by
        have h1 :
            ∑ h ∈ Finset.Icc (Np + 1) H, Real.sin (Real.pi * q * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2 ≤
              ∑ h ∈ Finset.Icc (Np + 1) H, (1 / (h : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun h _ => ?_
          gcongr
          exact Real.sin_sq_le_one _
        have h2 : ∑ h ∈ Finset.Icc (Np + 1) H, (1 / (h : ℝ) ^ 2) ≤ 1 / (Np : ℝ) :=
          sum_inv_sq_Icc_le Np H (by omega)
        have h3 : 1 / (Np : ℝ) ≤ (3 / 2 : ℝ) * q := by
          have hNppos : (0 : ℝ) < (Np : ℝ) := Nat.cast_pos.mpr (by omega)
          have h23 : 2 * ((Np : ℝ) + 1) ≤ 3 * (Np : ℝ) := by
            have : (2 : ℝ) ≤ (Np : ℝ) := by exact_mod_cast hNp2
            linarith
          have hqNp : 1 < q * ((Np : ℝ) + 1) := by
            have := mul_lt_mul_of_pos_left hNp_gt hqpos
            rwa [mul_one_div_cancel hqpos.ne'] at this
          rw [div_le_iff₀ hNppos]
          nlinarith
        linarith
      have hpi : Real.pi ^ 2 < 10 := by
        nlinarith [pi_lt_315, Real.pi_pos]
      nlinarith
  rcases le_total p (1 / 2) with hp | hp
  · exact hhalf p hp0 hp
  · have hsym :
        ∑ h ∈ Finset.Icc 1 H, Real.sin (Real.pi * p * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2 =
          ∑ h ∈ Finset.Icc 1 H, Real.sin (Real.pi * (1 - p) * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun h _ => ?_
      congr 1
      have heq : Real.pi * (1 - p) * (h : ℝ) = (h : ℝ) * Real.pi - Real.pi * p * (h : ℝ) := by ring
      have hcos_sq : Real.cos ((h : ℝ) * Real.pi) ^ 2 = 1 := by
        have hsc := Real.sin_sq_add_cos_sq ((h : ℝ) * Real.pi)
        rw [Real.sin_nat_mul_pi] at hsc
        linarith
      rw [heq, Real.sin_sub, Real.sin_nat_mul_pi]
      nlinarith
    rw [hsym]
    have hq := hhalf (1 - p) (by linarith) (by linarith)
    linarith

-- Harmonic sum lower bound: log (L + 1) ≤ ∑_{h=1}^L 1/h.
theorem log_add_one_le_harmonic (L : ℕ) :
    Real.log ((L : ℝ) + 1) ≤ ∑ h ∈ Finset.Icc 1 L, (1 / (h : ℝ)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsplit : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hL2 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) + 1 := by positivity
    have hstep : Real.log (((L + 1 : ℕ) : ℝ) + 1) - Real.log ((L : ℝ) + 1) ≤
        1 / ((L + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hL2.ne' hL1.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hL2 hL1)
      have hdiv : (((L + 1 : ℕ) : ℝ) + 1) / ((L : ℝ) + 1) - 1 = 1 / ((L + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [hL1.ne']
        ring
      linarith
    linarith

-- Harmonic sum upper bound: ∑_{d=1}^{m-1} 1/d ≤ 1 + log m for m ≥ 1.
theorem harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ Finset.Icc 1 (m - 1), (1 / (d : ℝ)) ≤ 1 + Real.log (m : ℝ) := by
  have haux : ∀ n : ℕ, 1 ≤ n →
      ∑ d ∈ Finset.Icc 1 n, (1 / (d : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hn) with h0 | hpos
      · have : n = 0 := by omega
        subst this
        simp
      · have hn1 : 1 ≤ n := by omega
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 / ((n + 1 : ℕ) : ℝ)) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
          have hlog := Real.log_le_sub_one_of_pos (div_pos hnpos hn1pos)
          rw [Real.log_div hnpos.ne' hn1pos.ne'] at hlog
          have hdiv : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
            push_cast
            field_simp [hn1pos.ne']
            ring
          linarith
        linarith [ih hn1]
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp
  · have h := haux (m - 1) (by omega)
    have hlog : Real.log ((m - 1 : ℕ) : ℝ) ≤ Real.log (m : ℝ) := by
      apply Real.log_le_log (Nat.cast_pos.mpr (by omega))
      exact_mod_cast (show m - 1 ≤ m by omega)
    linarith

-- ============================================================================
-- Section 3: Complex-to-Real realization (Lemma 1)
-- ============================================================================

-- Real-linear isometric equivalence ℂ^D ≃ₗᵢ[ℝ] ℝ^(2D) splitting real and imaginary parts.
def realifyFun (D : ℕ) (z : EuclideanSpace ℂ (Fin D)) : EuclideanSpace ℝ (Fin (2 * D)) :=
  WithLp.toLp 2 fun i : Fin (2 * D) =>
    if h : i.val < D then (z ⟨i.val, h⟩).re else (z ⟨i.val - D, by omega⟩).im

def realifyInvFun (D : ℕ) (x : EuclideanSpace ℝ (Fin (2 * D))) : EuclideanSpace ℂ (Fin D) :=
  WithLp.toLp 2 fun j : Fin D =>
    ⟨x ⟨j.val, by omega⟩, x ⟨j.val + D, by omega⟩⟩

private lemma fin_add_sub_cancel {D : ℕ} (j : Fin D) (h : j.val + D - D < D) :
    (⟨j.val + D - D, h⟩ : Fin D) = j :=
  Fin.ext (Nat.add_sub_cancel j.val D)

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (D : ℕ) (f : Fin (2 * D) → α) :
    ∑ i : Fin (2 * D), f i =
      (∑ j : Fin D, f ⟨j.val, by omega⟩) + (∑ j : Fin D, f ⟨j.val + D, by omega⟩) := by
  let e : Fin (D + D) ≃ Fin (2 * D) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact Fin.ext (by simp [e, Nat.add_comm])

def realify (D : ℕ) : EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * D)) where
  toFun := realifyFun D
  invFun := realifyInvFun D
  map_add' u v := by
    ext i
    simp only [realifyFun, PiLp.toLp_apply, PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c u := by
    ext i
    simp only [realifyFun, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Complex.real_smul]
    split_ifs <;> simp
  left_inv z := by
    ext j
    simp only [realifyInvFun, realifyFun, PiLp.toLp_apply]
    have h1 : j.val < D := j.isLt
    have h2 : ¬ (j.val + D < D) := by omega
    apply Complex.ext
    · simp [h1]
    · simp only [h2, ↓reduceDIte]
      rw [fin_add_sub_cancel]
  right_inv x := by
    ext i
    simp only [realifyFun, realifyInvFun, PiLp.toLp_apply]
    split_ifs with h
    · rfl
    · congr 1
      ext
      dsimp
      omega
  norm_map' z := by
    change ‖realifyFun D z‖ = ‖z‖
    have hsq : ‖realifyFun D z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [sum_fin_two_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [realifyFun, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
      have h1 : j.val < D := j.isLt
      have h2 : ¬ (j.val + D < D) := by omega
      simp only [h1, h2, ↓reduceDIte]
      rw [fin_add_sub_cancel]
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hL : 0 ≤ ‖realifyFun D z‖ := norm_nonneg _
    have hR : 0 ≤ ‖z‖ := norm_nonneg _
    nlinarith

theorem realify_inner (D : ℕ) (u v : EuclideanSpace ℂ (Fin D)) :
    inner ℝ (realify D u) (realify D v) = (inner ℂ u v).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Complex.re_sum]
  rw [sum_fin_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : j.val < D := j.isLt
  have h2 : ¬ (j.val + D < D) := by omega
  change (realifyFun D v ⟨j.val, by omega⟩) * (realifyFun D u ⟨j.val, by omega⟩) +
      (realifyFun D v ⟨j.val + D, by omega⟩) * (realifyFun D u ⟨j.val + D, by omega⟩) =
      (v j * (starRingEnd ℂ) (u j)).re
  simp only [realifyFun, PiLp.toLp_apply, h1, h2, ↓reduceDIte,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [fin_add_sub_cancel]
  ring

-- Realification of a complex continuous linear operator on ℂ^D.
def realifyOp (D : ℕ)
    (A : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D)) :
    EuclideanSpace ℝ (Fin (2 * D)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * D)) :=
  (realify D).toContinuousLinearMap.comp
    ((A.restrictScalars ℝ).comp (realify D).symm.toContinuousLinearMap)

@[simp]
theorem realifyOp_apply (D : ℕ)
    (A : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D))
    (z : EuclideanSpace ℂ (Fin D)) :
    realifyOp D A (realify D z) = realify D (A z) := by
  simp [realifyOp]

theorem realifyOp_comp (D : ℕ)
    (A B : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D)) :
    realifyOp D (A.comp B) = (realifyOp D A).comp (realifyOp D B) := by
  ext x
  obtain ⟨z, rfl⟩ := (realify D).surjective x
  simp [realifyOp]

theorem realifyOp_one (D : ℕ) :
    realifyOp D (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin D))) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * D))) := by
  ext x
  obtain ⟨z, rfl⟩ := (realify D).surjective x
  simp [realifyOp]

theorem realifyOp_composeRange (D : ℕ) :
    ∀ {T : ℕ} (P : Fin T → EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D)),
      realifyOp D (composeRange P) = composeRange (fun i => realifyOp D (P i))
  | 0, _ => realifyOp_one D
  | _ + 1, P => by
    simp only [composeRange]
    rw [realifyOp_comp, realifyOp_composeRange]

theorem realifyOp_pow (D : ℕ)
    (A : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D)) (m : ℕ) :
    realifyOp D (A ^ m) = (realifyOp D A) ^ m := by
  induction m with
  | zero => exact realifyOp_one D
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (realifyOp_comp D (A ^ m) A).trans (by rw [ih]; rfl)

-- Lemma 1: Realification of a complex Hermitian orthogonal projection yields an
-- admissible real task matrix X_R = I - P_R with ‖X_R‖ ≤ 1 and ker(X_R) projection = P_R.
theorem realProj_of_complexProj {D : ℕ}
    (P_C : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D))
    (hidem : P_C.comp P_C = P_C)
    (hsym : ∀ u v, inner ℂ (P_C u) v = inner ℂ u (P_C v)) :
    let P_R := realifyOp D P_C
    let X_R := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * D))) - P_R
    ‖X_R‖ ≤ 1 ∧ P_R = kernelProj X_R ∧
      (∀ z : EuclideanSpace ℂ (Fin D), ‖X_R (realify D z)‖ = ‖z - P_C z‖) := by
  intro P_R X_R
  have hPR_idem : P_R.comp P_R = P_R := by
    rw [← realifyOp_comp, hidem]
  have hPR_sym : ∀ x y, inner ℝ (P_R x) y = inner ℝ x (P_R y) := by
    intro x y
    obtain ⟨u, rfl⟩ := (realify D).surjective x
    obtain ⟨v, rfl⟩ := (realify D).surjective y
    simp only [P_R, realifyOp_apply, realify_inner, hsym]
  have hXR_norm : ‖X_R‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound X_R zero_le_one fun x => ?_
    rw [one_mul]
    have horth : inner ℝ (X_R x) (P_R x) = 0 := by
      change inner ℝ (x - P_R x) (P_R x) = 0
      rw [inner_sub_left, hPR_sym x (P_R x)]
      have hpp : P_R (P_R x) = P_R x := by
        simpa [ContinuousLinearMap.comp_apply] using congrFun (congrArg DFunLike.coe hPR_idem) x
      rw [hpp, sub_self]
    have hpyth : ‖x‖ ^ 2 = ‖X_R x‖ ^ 2 + ‖P_R x‖ ^ 2 := by
      have hdecomp : x = X_R x + P_R x := by
        change x = (x - P_R x) + P_R x
        abel
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, horth]
      ring
    have hle : ‖X_R x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖P_R x‖]
    have hL : 0 ≤ ‖X_R x‖ := norm_nonneg _
    have hR : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith
  have hker : P_R = kernelProj X_R := by
    refine ContinuousLinearMap.ext fun x => ?_
    unfold kernelProj
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (K := LinearMap.ker X_R.toLinearMap) ?_ ?_
    · change X_R (P_R x) = 0
      change P_R x - P_R (P_R x) = 0
      have hpp : P_R (P_R x) = P_R x := by
        simpa [ContinuousLinearMap.comp_apply] using congrFun (congrArg DFunLike.coe hPR_idem) x
      rw [hpp, sub_self]
    · intro y hy
      have hyP : P_R y = y := by
        have h0 : X_R y = 0 := hy
        have hsub : y - P_R y = 0 := h0
        exact (sub_eq_zero.mp hsub).symm
      rw [inner_sub_left, hPR_sym, hyP, sub_self]
  have hnorm_eq : ∀ z : EuclideanSpace ℂ (Fin D), ‖X_R (realify D z)‖ = ‖z - P_C z‖ := by
    intro z
    change ‖realify D z - P_R (realify D z)‖ = ‖z - P_C z‖
    rw [realifyOp_apply, ← map_sub, (realify D).norm_map]
  exact ⟨hXR_norm, hker, hnorm_eq⟩

-- ============================================================================
-- Section 4: Unitary DFT, Bloch-sphere projections, and H^{1/2} identity
-- ============================================================================

def freq (M : ℕ) (q : Fin M) : ℝ := (q.val : ℝ) / (M : ℝ)

lemma freq_nonneg (M : ℕ) (q : Fin M) : 0 ≤ freq M q := by
  unfold freq; positivity

lemma freq_lt_one {M : ℕ} [NeZero M] (q : Fin M) : freq M q < 1 := by
  unfold freq
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [div_lt_one hM]
  exact_mod_cast q.isLt

lemma freq_le_one {M : ℕ} [NeZero M] (q : Fin M) : freq M q ≤ 1 :=
  (freq_lt_one q).le

private lemma cexp_I_two_pi_int (n : ℤ) :
    Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (n : ℂ))) = 1 := by
  have h : Complex.I * (2 * (Real.pi : ℂ) * (n : ℂ)) = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma cexp_I_two_pi_div_eq_of_modEq {M : ℕ} (hM : 0 < M) {a b : ℤ}
    (h : a ≡ b [ZMOD (M : ℤ)]) :
    Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (a : ℂ) / (M : ℂ))) =
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (b : ℂ) / (M : ℂ))) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  have hba : (a : ℂ) = (b : ℂ) + (M : ℂ) * (k : ℂ) := by
    have : a = b + (M : ℤ) * k := by omega
    exact_mod_cast this
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hsplit : Complex.I * (2 * (Real.pi : ℂ) * (a : ℂ) / (M : ℂ)) =
      Complex.I * (2 * (Real.pi : ℂ) * (b : ℂ) / (M : ℂ)) +
      Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ)) := by
    rw [hba]
    field_simp [hMc]
  rw [hsplit, Complex.exp_add, cexp_I_two_pi_int k, mul_one]

private lemma sum_cexp_roots_unity (M : ℕ) (hM : 0 < M) (a b : Fin M) :
    ∑ q : Fin M,
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) *
          (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) / (M : ℂ))) =
      if a = b then (M : ℂ) else 0 := by
  let d : ℤ := (a.val : ℤ) - (b.val : ℤ)
  let ζ : ℂ := Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (d : ℂ) / (M : ℂ)))
  have hterm : ∀ q : Fin M,
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (d : ℂ) / (M : ℂ))) =
        ζ ^ q.val := by
    intro q
    simp only [ζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  change ∑ q : Fin M,
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (d : ℂ) / (M : ℂ))) = _
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun q => ζ ^ q)]
  split_ifs with hab
  · subst hab
    have hζ : ζ = 1 := by
      change Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (((a.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) / (M : ℂ))) = 1
      rw [sub_self]
      simp
    simp [hζ]
  · have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    have hpow : ζ ^ M = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (Complex.I * (2 * (Real.pi : ℂ) * (d : ℂ) / (M : ℂ))) =
          Complex.I * (2 * (Real.pi : ℂ) * (d : ℂ)) := by
        field_simp [hMc]
      rw [harg, cexp_I_two_pi_int d]
    have hne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hrearr : ((d : ℂ) / (M : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        linear_combination hk
      have hdiv : (d : ℂ) / (M : ℂ) = (k : ℂ) := mul_right_cancel₀ h2piI hrearr
      have hmul : (d : ℂ) = (k : ℂ) * (M : ℂ) := by
        rwa [div_eq_iff hMc] at hdiv
      have hint : d = k * (M : ℤ) := by
        have hre := congrArg Complex.re hmul
        simp only [Complex.intCast_re, Complex.mul_re, Complex.natCast_re,
          Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] at hre
        exact_mod_cast hre
      have ha : (a.val : ℤ) < (M : ℤ) := by exact_mod_cast a.isLt
      have hb : (b.val : ℤ) < (M : ℤ) := by exact_mod_cast b.isLt
      have hdne : d ≠ 0 := by
        intro h0
        apply hab
        apply Fin.ext
        omega
      have hk0 : k = 0 := by
        by_contra hk'
        rcases lt_or_gt_of_ne hk' with hlt | hgt
        · have : k ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ k := by omega
          nlinarith
      rw [hk0, zero_mul] at hint
      exact hdne hint
    have hmul := geom_sum_mul ζ M
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

theorem sum_cos_roots_unity (K : ℕ) (hK : 2 ≤ K) :
    ∑ j : Fin K, Real.cos (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (K : ℝ)) = 0 := by
  have hsum := sum_cexp_roots_unity K (by omega) ⟨1, by omega⟩ ⟨0, by omega⟩
  have hne : (⟨1, by omega⟩ : Fin K) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [if_neg hne] at hsum
  let ω : ℂ := Complex.exp (Complex.I * (2 * (Real.pi : ℂ) / (K : ℂ)))
  have hmul : ∑ j : Fin K,
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * ((j.val + 1 : ℕ) : ℂ) / (K : ℂ))) = 0 := by
    have heq : ∀ j : Fin K,
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * ((j.val + 1 : ℕ) : ℂ) / (K : ℂ))) =
          ω * Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (j.val : ℂ) *
            (((1 : ℤ) - (0 : ℤ) : ℤ) : ℂ) / (K : ℂ))) := by
      intro j
      simp only [ω, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [heq]
    rw [← Finset.mul_sum]
    have hsum' : ∑ j : Fin K, Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (j.val : ℂ) *
        (((1 : ℤ) - (0 : ℤ) : ℤ) : ℂ) / (K : ℂ))) = 0 := hsum
    rw [hsum', mul_zero]
  have hre := congrArg Complex.re hmul
  rw [Complex.re_sum, Complex.zero_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ => ?_
  have harg : Complex.I * (2 * (Real.pi : ℂ) * ((j.val + 1 : ℕ) : ℂ) / (K : ℂ)) =
      (((2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

-- Unitary Discrete Fourier Transform on EuclideanSpace ℂ (Fin M).
def dftFun (M : ℕ) (v : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun q : Fin M =>
    ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
      ∑ x : Fin M, v x *
        Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ))))

def idftFun (M : ℕ) (w : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun x : Fin M =>
    ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
      ∑ q : Fin M, w q *
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ)))

private lemma inv_sqrt_mul_inv_sqrt (M : ℕ) [NeZero M] :
    ((Real.sqrt M : ℝ) : ℂ)⁻¹ * ((Real.sqrt M : ℝ) : ℂ)⁻¹ = ((M : ℂ))⁻¹ := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hM.le, Complex.ofReal_natCast]

private lemma idftFun_dftFun (M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) :
    idftFun M (dftFun M v) = v := by
  ext x
  simp only [idftFun, dftFun, PiLp.toLp_apply]
  have hMpos : 0 < M := NeZero.pos M
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMpos)
  calc
    ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
        ∑ q : Fin M,
          (((Real.sqrt M : ℝ) : ℂ)⁻¹ *
            ∑ y : Fin M, v y *
              Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (y.val : ℂ) / (M : ℂ))))) *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ)))
      = (((Real.sqrt M : ℝ) : ℂ)⁻¹ * ((Real.sqrt M : ℝ) : ℂ)⁻¹) *
          ∑ q : Fin M, ∑ y : Fin M,
            v y * Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) *
              (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℂ) / (M : ℂ))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [mul_assoc (((Real.sqrt M : ℝ) : ℂ)⁻¹), mul_assoc (((Real.sqrt M : ℝ) : ℂ)⁻¹)]
        congr 1
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_assoc (v y), ← Complex.exp_add]
        congr 2
        push_cast
        ring
    _ = ((M : ℂ))⁻¹ * ∑ y : Fin M, v y *
          ∑ q : Fin M, Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) *
            (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℂ) / (M : ℂ))) := by
        rw [inv_sqrt_mul_inv_sqrt, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ = ((M : ℂ))⁻¹ * ∑ y : Fin M, v y * (if x = y then (M : ℂ) else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [sum_cexp_roots_unity M hMpos x y]
    _ = v x := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        field_simp [hMc]

private lemma dftFun_idftFun (M : ℕ) [NeZero M] (w : EuclideanSpace ℂ (Fin M)) :
    dftFun M (idftFun M w) = w := by
  ext q
  simp only [dftFun, idftFun, PiLp.toLp_apply]
  have hMpos : 0 < M := NeZero.pos M
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMpos)
  calc
    ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
        ∑ x : Fin M,
          (((Real.sqrt M : ℝ) : ℂ)⁻¹ *
            ∑ r : Fin M, w r *
              Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (r.val : ℂ) * (x.val : ℂ) / (M : ℂ)))) *
          Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ))))
      = (((Real.sqrt M : ℝ) : ℂ)⁻¹ * ((Real.sqrt M : ℝ) : ℂ)⁻¹) *
          ∑ x : Fin M, ∑ r : Fin M,
            w r * Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (x.val : ℂ) *
              (((r.val : ℤ) - (q.val : ℤ) : ℤ) : ℂ) / (M : ℂ))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_assoc (((Real.sqrt M : ℝ) : ℂ)⁻¹), mul_assoc (((Real.sqrt M : ℝ) : ℂ)⁻¹)]
        congr 1
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_assoc (w r), ← Complex.exp_add]
        congr 2
        push_cast
        ring
    _ = ((M : ℂ))⁻¹ * ∑ r : Fin M, w r *
          ∑ x : Fin M, Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (x.val : ℂ) *
            (((r.val : ℤ) - (q.val : ℤ) : ℤ) : ℂ) / (M : ℂ))) := by
        rw [inv_sqrt_mul_inv_sqrt, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
    _ = ((M : ℂ))⁻¹ * ∑ r : Fin M, w r * (if r = q then (M : ℂ) else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sum_cexp_roots_unity M hMpos r q]
    _ = w q := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        field_simp [hMc]

private lemma dftFun_norm (M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) :
    ‖dftFun M v‖ = ‖v‖ := by
  have hMpos : 0 < M := NeZero.pos M
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMpos)
  have hsq : ((‖dftFun M v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    have hnormC : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * (starRingEnd ℂ) z := by
      intro z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    push_cast
    simp_rw [hnormC]
    simp only [dftFun, PiLp.toLp_apply, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
    have hconj_exp : ∀ (q x : Fin M),
        (starRingEnd ℂ)
            (Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ))))) =
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ))) := by
      intro q x
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_neg, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
        map_natCast]
      ring
    simp_rw [hconj_exp]
    calc
      ∑ q : Fin M,
          (((Real.sqrt M : ℝ) : ℂ)⁻¹ *
            ∑ x : Fin M, v x *
              Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ))))) *
          (((Real.sqrt M : ℝ) : ℂ)⁻¹ *
            ∑ y : Fin M, (starRingEnd ℂ) (v y) *
              Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (y.val : ℂ) / (M : ℂ))))
        = (((Real.sqrt M : ℝ) : ℂ)⁻¹ * ((Real.sqrt M : ℝ) : ℂ)⁻¹) *
            ∑ q : Fin M, ∑ x : Fin M, ∑ y : Fin M,
              (v x * (starRingEnd ℂ) (v y)) *
                Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) *
                  (((y.val : ℤ) - (x.val : ℤ) : ℤ) : ℂ) / (M : ℂ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hpull : ∀ a b c d : ℂ, (a * b) * (c * d) = (a * c) * (b * d) := by intros; ring
          rw [hpull, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hr : (v x * Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ))))) *
              ((starRingEnd ℂ) (v y) * Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (y.val : ℂ) / (M : ℂ)))) =
              (v x * (starRingEnd ℂ) (v y)) *
                (Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ)))) *
                  Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (y.val : ℂ) / (M : ℂ)))) := by ring
          rw [hr, ← Complex.exp_add]
          congr 2
          push_cast
          ring
      _ = ((M : ℂ))⁻¹ * ∑ x : Fin M, ∑ y : Fin M,
            (v x * (starRingEnd ℂ) (v y)) *
              ∑ q : Fin M, Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) *
                (((y.val : ℤ) - (x.val : ℤ) : ℤ) : ℂ) / (M : ℂ))) := by
          rw [inv_sqrt_mul_inv_sqrt, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
      _ = ((M : ℂ))⁻¹ * ∑ x : Fin M, ∑ y : Fin M,
            (v x * (starRingEnd ℂ) (v y)) * (if y = x then (M : ℂ) else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [sum_cexp_roots_unity M hMpos y x]
      _ = ∑ x : Fin M, v x * (starRingEnd ℂ) (v x) := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          field_simp [hMc]
  have hsqR : ‖dftFun M v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast hsq
  have hL : 0 ≤ ‖dftFun M v‖ := norm_nonneg _
  have hR : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

def dft (M : ℕ) [NeZero M] : EuclideanSpace ℂ (Fin M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M) where
  toFun := dftFun M
  invFun := idftFun M
  map_add' u v := by
    ext q
    simp only [dftFun, PiLp.toLp_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c u := by
    ext q
    simp only [dftFun, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, ← Finset.mul_sum, mul_left_comm]
  left_inv := idftFun_dftFun M
  right_inv := dftFun_idftFun M
  norm_map' := dftFun_norm M

theorem dft_apply (M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) (q : Fin M) :
    dft M v q = ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
      ∑ x : Fin M, v x *
        Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ)))) :=
  rfl

theorem dft_symm_apply (M : ℕ) [NeZero M] (w : EuclideanSpace ℂ (Fin M)) (x : Fin M) :
    (dft M).symm w x = ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
      ∑ q : Fin M, w q *
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ))) :=
  rfl

theorem dft_inv_apply (M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) (x : Fin M) :
    v x = ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
      ∑ q : Fin M, dft M v q *
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ))) := by
  have h : (dft M).symm (dft M v) x = v x :=
    congrArg (fun f : EuclideanSpace ℂ (Fin M) => f x) ((dft M).symm_apply_apply v)
  rw [← h]
  rfl

theorem norm_coord_le_sum_dft (M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) (x : Fin M) :
    ‖v x‖ ≤ (1 / Real.sqrt M) * ∑ q : Fin M, ‖dft M v q‖ := by
  rw [dft_inv_apply M v x, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    one_div]
  gcongr
  calc
    ‖∑ q : Fin M, dft M v q *
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ)))‖
      ≤ ∑ q : Fin M, ‖dft M v q *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ)))‖ :=
        norm_sum_le _ _
    _ = ∑ q : Fin M, ‖dft M v q‖ := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [norm_mul]
        have harg : Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ)) =
            (((2 * Real.pi * (q.val : ℝ) * (x.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]

-- Fourier multiplier operator with symbol m : Fin M → ℂ.
def diagMul (M : ℕ) (m : Fin M → ℂ) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 fun q => m q * w q
      map_add' := fun u v => by ext q; simp [mul_add]
      map_smul' := fun c u => by ext q; simp [mul_left_comm] }

def multOp (M : ℕ) [NeZero M] (m : Fin M → ℂ) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  (dft M).symm.toContinuousLinearMap.comp
    ((diagMul M m).comp (dft M).toContinuousLinearMap)

@[simp]
theorem dft_multOp (M : ℕ) [NeZero M] (m : Fin M → ℂ)
    (v : EuclideanSpace ℂ (Fin M)) (q : Fin M) :
    dft M (multOp M m v) q = m q * dft M v q := by
  simp [multOp, diagMul]

theorem multOp_comp (M : ℕ) [NeZero M] (m₁ m₂ : Fin M → ℂ) :
    (multOp M m₁).comp (multOp M m₂) = multOp M (fun q => m₁ q * m₂ q) := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply (dft M).injective
  ext q
  simp [mul_assoc]

theorem multOp_sub (M : ℕ) [NeZero M] (m₁ m₂ : Fin M → ℂ) :
    multOp M m₁ - multOp M m₂ = multOp M (fun q => m₁ q - m₂ q) := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply (dft M).injective
  ext q
  simp [sub_mul]

theorem multOp_pow (M : ℕ) [NeZero M] (m : Fin M → ℂ) (k : ℕ) :
    (multOp M m) ^ k = multOp M (fun q => (m q) ^ k) := by
  induction k with
  | zero =>
    refine ContinuousLinearMap.ext fun v => ?_
    apply (dft M).injective
    ext q
    simp
  | succ k ih =>
    rw [pow_succ, ih]
    change (multOp M (fun q => m q ^ k)).comp (multOp M m) = _
    rw [multOp_comp]
    congr 1

theorem opNorm_multOp_le (M : ℕ) [NeZero M] (m : Fin M → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ q : Fin M, ‖m q‖ ≤ C) :
    ‖multOp M m‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  have hsq : ‖multOp M m v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [← (dft M).norm_map (multOp M m v), ← (dft M).norm_map v, mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [dft_multOp, norm_mul, mul_pow]
    gcongr
    exact hm q
  have hL : 0 ≤ ‖multOp M m v‖ := norm_nonneg _
  have hR : 0 ≤ C * ‖v‖ := mul_nonneg hC (norm_nonneg _)
  nlinarith

-- Cyclic left shift by s : (shiftLeftOp M s v) x = v ((x + s) mod M).
private def finAddEquiv (M : ℕ) [NeZero M] (s : ℕ) : Fin M ≃ Fin M where
  toFun x := ⟨(x.val + s) % M, Nat.mod_lt _ (NeZero.pos M)⟩
  invFun y := ⟨(y.val + (M - s % M)) % M, Nat.mod_lt _ (NeZero.pos M)⟩
  left_inv x := by
    ext
    dsimp
    have hM := NeZero.pos M
    have hmod : (x.val + s) % M + (M - s % M) ≡ x.val + s + (M - s % M) [MOD M] :=
      (Nat.mod_modEq _ _).add_right _
    have hs : s % M ≤ M := le_of_lt (Nat.mod_lt s hM)
    have h1 : (x.val + s + (M - s % M)) % M = x.val := by
      have hdiv : s = M * (s / M) + s % M := (Nat.div_add_mod s M).symm
      have hsum : x.val + s + (M - s % M) = x.val + M * (s / M + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
    have h2 : ((x.val + s) % M + (M - s % M)) % M = (x.val + s + (M - s % M)) % M := hmod
    rw [h2, h1]
  right_inv y := by
    ext
    dsimp
    have hM := NeZero.pos M
    have hmod : (y.val + (M - s % M)) % M + s ≡ y.val + (M - s % M) + s [MOD M] :=
      (Nat.mod_modEq _ _).add_right _
    have hs : s % M ≤ M := le_of_lt (Nat.mod_lt s hM)
    have h1 : (y.val + (M - s % M) + s) % M = y.val := by
      have hdiv : s = M * (s / M) + s % M := (Nat.div_add_mod s M).symm
      have hsum : y.val + (M - s % M) + s = y.val + M * (s / M + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]
    have h2 : ((y.val + (M - s % M)) % M + s) % M = (y.val + (M - s % M) + s) % M := hmod
    rw [h2, h1]

def shiftLeftOp (M : ℕ) [NeZero M] (s : ℕ) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun x : Fin M => v (finAddEquiv M s x)
      map_add' := fun u v => by ext x; simp
      map_smul' := fun c u => by ext x; simp }

@[simp]
theorem shiftLeftOp_apply (M : ℕ) [NeZero M] (s : ℕ)
    (v : EuclideanSpace ℂ (Fin M)) (x : Fin M) :
    shiftLeftOp M s v x = v ⟨(x.val + s) % M, Nat.mod_lt _ (NeZero.pos M)⟩ :=
  rfl

theorem norm_shiftLeftOp (M : ℕ) [NeZero M] (s : ℕ) (v : EuclideanSpace ℂ (Fin M)) :
    ‖shiftLeftOp M s v‖ = ‖v‖ := by
  have hsq : ‖shiftLeftOp M s v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (finAddEquiv M s) (fun y => ‖v y‖ ^ 2)
  have hL : 0 ≤ ‖shiftLeftOp M s v‖ := norm_nonneg _
  have hR : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

theorem dft_shiftLeftOp (M : ℕ) [NeZero M] (s : ℕ)
    (v : EuclideanSpace ℂ (Fin M)) (q : Fin M) :
    dft M (shiftLeftOp M s v) q =
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (s : ℂ) / (M : ℂ))) *
        dft M v q := by
  rw [dft_apply, dft_apply, mul_left_comm _ (((Real.sqrt M : ℝ) : ℂ)⁻¹)]
  congr 1
  rw [Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (finAddEquiv M s)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [shiftLeftOp_apply, finAddEquiv, Equiv.coe_fn_mk]
  have hM := NeZero.pos M
  have hmod : (-(q.val : ℤ) * (x.val : ℤ)) ≡
      (q.val : ℤ) * (s : ℤ) - (q.val : ℤ) * (((x.val + s) % M : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
    have h1 : (((x.val + s) % M : ℕ) : ℤ) ≡ (x.val : ℤ) + (s : ℤ) [ZMOD (M : ℤ)] := by
      exact_mod_cast Nat.mod_modEq (x.val + s) M
    have h2 : (q.val : ℤ) * (((x.val + s) % M : ℕ) : ℤ) ≡
        (q.val : ℤ) * ((x.val : ℤ) + (s : ℤ)) [ZMOD (M : ℤ)] := h1.mul_left _
    have h3 : (q.val : ℤ) * (s : ℤ) - (q.val : ℤ) * (((x.val + s) % M : ℕ) : ℤ) ≡
        (q.val : ℤ) * (s : ℤ) - (q.val : ℤ) * ((x.val : ℤ) + (s : ℤ)) [ZMOD (M : ℤ)] :=
      Int.ModEq.sub rfl h2
    convert h3.symm using 1
    ring
  have hexp := cexp_I_two_pi_div_eq_of_modEq hM hmod
  have hL : Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x.val : ℂ) / (M : ℂ)))) =
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * ((-(q.val : ℤ) * (x.val : ℤ) : ℤ) : ℂ) / (M : ℂ))) := by
    congr 1; simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]; ring
  have hR : Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (s : ℂ) / (M : ℂ))) *
      Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (((x.val + s) % M : ℕ) : ℂ) / (M : ℂ)))) =
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) *
        (((q.val : ℤ) * (s : ℤ) - (q.val : ℤ) * (((x.val + s) % M : ℕ) : ℤ) : ℤ) : ℂ) / (M : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1; simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]; ring
  rw [hL, hexp, ← hR]
  ring

-- Cyclic right shift by 1: (S0_op M v) x = v ((x + M - 1) mod M).
def S0_op (M : ℕ) [NeZero M] :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  shiftLeftOp M (M - 1)

theorem S0_op_eq_multOp (M : ℕ) [NeZero M] :
    S0_op M = multOp M (fun q => Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (freq M q : ℂ))))) := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply (dft M).injective
  ext q
  rw [S0_op, dft_shiftLeftOp, dft_multOp]
  congr 1
  have hM := NeZero.pos M
  have hmod : (q.val : ℤ) * ((M - 1 : ℕ) : ℤ) ≡ -(q.val : ℤ) [ZMOD (M : ℤ)] := by
    have hM1 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
    rw [hM1]
    have hdiff : (q.val : ℤ) * ((M : ℤ) - 1) - (-(q.val : ℤ)) = (M : ℤ) * (q.val : ℤ) := by ring
    exact Int.modEq_iff_dvd.mpr ⟨-(q.val : ℤ), by linarith⟩
  have hexp := cexp_I_two_pi_div_eq_of_modEq hM hmod
  convert hexp using 2
  · push_cast; ring
  · simp only [freq, Complex.ofReal_div, Complex.ofReal_natCast, Int.cast_neg, Int.cast_natCast]
    ring

theorem S0_op_apply_zero (M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) :
    S0_op M v ⟨0, NeZero.pos M⟩ = v ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ := by
  simp only [S0_op, shiftLeftOp_apply]
  congr 1
  ext
  dsimp
  have hM := NeZero.pos M
  rw [zero_add, Nat.mod_eq_of_lt (by omega)]

theorem S0_op_apply_pos (M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M))
    (x : Fin M) (hx : 1 ≤ x.val) :
    S0_op M v x = v ⟨x.val - 1, by omega⟩ := by
  simp only [S0_op, shiftLeftOp_apply]
  congr 1
  ext
  dsimp
  have hM := NeZero.pos M
  have hsum : x.val + (M - 1) = (x.val - 1) + M := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem S0_op_pow_apply_of_le (M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) :
    ∀ (k : ℕ) (x : Fin M), k ≤ x.val → ((S0_op M) ^ k) v x = v ⟨x.val - k, by omega⟩
  | 0, x, _ => by simp
  | k + 1, x, hkx => by
    rw [pow_succ']
    change S0_op M (((S0_op M) ^ k) v) x = _
    rw [S0_op_apply_pos M _ x (by omega),
      S0_op_pow_apply_of_le M v k ⟨x.val - 1, by omega⟩ (by dsimp; omega)]
    congr 1
    ext
    dsimp
    omega

-- Frequency first difference and spatial phase difference (Parseval first-difference identity).
def freqDiffOp (M : ℕ) [NeZero M] (w : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun q : Fin M => w (finAddEquiv M 1 q) - w q

def phaseDiffOp (M : ℕ) [NeZero M] (f : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun y : Fin M =>
    (Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (y.val : ℂ) / (M : ℂ)))) - 1) * f y

theorem dft_phaseDiffOp (M : ℕ) [NeZero M] (f : EuclideanSpace ℂ (Fin M)) :
    dft M (phaseDiffOp M f) = freqDiffOp M (dft M f) := by
  ext q
  simp only [dft_apply, phaseDiffOp, freqDiffOp, PiLp.toLp_apply, finAddEquiv, Equiv.coe_fn_mk]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  have hM := NeZero.pos M
  have hmod : (-(((q.val + 1) % M : ℕ) : ℤ) * (y.val : ℤ)) ≡
      -((q.val : ℤ) + 1) * (y.val : ℤ) [ZMOD (M : ℤ)] := by
    have h1 : (((q.val + 1) % M : ℕ) : ℤ) ≡ (q.val : ℤ) + 1 [ZMOD (M : ℤ)] := by
      exact_mod_cast Nat.mod_modEq (q.val + 1) M
    exact (h1.neg).mul_right _
  have hexp := cexp_I_two_pi_div_eq_of_modEq hM hmod
  have hwrap : Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (((q.val + 1) % M : ℕ) : ℂ) * (y.val : ℂ) / (M : ℂ)))) =
      Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (y.val : ℂ) / (M : ℂ)))) *
        Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (y.val : ℂ) / (M : ℂ)))) := by
    rw [← Complex.exp_add]
    convert hexp using 2
    · simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]; ring
    · simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]; ring
  rw [hwrap]
  ring

theorem norm_phaseDiffOp_eq (M : ℕ) [NeZero M] (f : EuclideanSpace ℂ (Fin M)) :
    ‖phaseDiffOp M f‖ = ‖freqDiffOp M (dft M f)‖ := by
  rw [← (dft M).norm_map (phaseDiffOp M f), dft_phaseDiffOp]

-- ============================================================================
-- Bloch-sphere projections on EuclideanSpace ℂ (Fin (2 * M))
-- ============================================================================

def blochCoeff (K M : ℕ) (r : ℕ) (z : EuclideanSpace ℂ (Fin (2 * M))) (q : Fin M) : ℂ :=
  ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) * z ⟨q.val, by omega⟩ +
    ((Real.sqrt (freq M q) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ)))) *
      z ⟨q.val + M, by omega⟩

def blochStepProj (K M : ℕ) (r : ℕ) :
    EuclideanSpace ℂ (Fin (2 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (2 * M)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun i : Fin (2 * M) =>
        if h : i.val < M then
          blochCoeff K M r z ⟨i.val, h⟩ * ((Real.sqrt (1 - freq M ⟨i.val, h⟩) : ℝ) : ℂ)
        else
          let q : Fin M := ⟨i.val - M, by omega⟩
          blochCoeff K M r z q *
            (((Real.sqrt (freq M q) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ))))
      map_add' := fun u v => by
        ext i
        simp only [PiLp.toLp_apply, PiLp.add_apply]
        split_ifs <;> simp [blochCoeff] <;> ring
      map_smul' := fun c u => by
        ext i
        simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp [blochCoeff] <;> ring }

def P_bloch (K M : ℕ) (j : Fin K) :
    EuclideanSpace ℂ (Fin (2 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (2 * M)) :=
  blochStepProj K M (j.val + 1)

private lemma blochCoeff_blochStepProj (K M : ℕ) [NeZero M] (r : ℕ)
    (z : EuclideanSpace ℂ (Fin (2 * M))) (q : Fin M) :
    blochCoeff K M r (blochStepProj K M r z) q = blochCoeff K M r z q := by
  have h1 : q.val < M := q.isLt
  have h2 : ¬ (q.val + M < M) := by omega
  have hp0 : 0 ≤ freq M q := freq_nonneg M q
  have hp1 : freq M q ≤ 1 := freq_le_one q
  unfold blochCoeff
  change ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) *
      (blochStepProj K M r z ⟨q.val, by omega⟩) +
      ((Real.sqrt (freq M q) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ)))) *
        (blochStepProj K M r z ⟨q.val + M, by omega⟩) = _
  simp only [blochStepProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.toLp_apply, h1, h2, ↓reduceDIte]
  rw [fin_add_sub_cancel]
  have hsq1 : ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) * ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) =
      ((1 - freq M q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hsq2 : ((Real.sqrt (freq M q) : ℝ) : ℂ) * ((Real.sqrt (freq M q) : ℝ) : ℂ) =
      ((freq M q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have hexp : Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ)))) *
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ))) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc
    ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) *
        (blochCoeff K M r z q * ((Real.sqrt (1 - freq M q) : ℝ) : ℂ)) +
      ((Real.sqrt (freq M q) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ)))) *
        (blochCoeff K M r z q * (((Real.sqrt (freq M q) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ)))))
      = blochCoeff K M r z q *
          (((Real.sqrt (1 - freq M q) : ℝ) : ℂ) * ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) +
            (((Real.sqrt (freq M q) : ℝ) : ℂ) * ((Real.sqrt (freq M q) : ℝ) : ℂ)) *
              (Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ)))) *
                Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ))))) := by ring
    _ = blochCoeff K M r z q * (((1 - freq M q : ℝ) : ℂ) + ((freq M q : ℝ) : ℂ) * 1) := by
        rw [hsq1, hsq2, hexp]
    _ = blochCoeff K M r z q := by push_cast; ring

theorem blochStepProj_idem (K M : ℕ) [NeZero M] (r : ℕ) :
    (blochStepProj K M r).comp (blochStepProj K M r) = blochStepProj K M r := by
  refine ContinuousLinearMap.ext fun z => ?_
  ext i
  let y := blochStepProj K M r z
  change (blochStepProj K M r y) i = y i
  have hcoeff : ∀ q : Fin M, blochCoeff K M r y q = blochCoeff K M r z q :=
    fun q => blochCoeff_blochStepProj K M r z q
  change (if h : i.val < M then
      blochCoeff K M r y ⟨i.val, h⟩ * ((Real.sqrt (1 - freq M ⟨i.val, h⟩) : ℝ) : ℂ)
    else
      let q : Fin M := ⟨i.val - M, by omega⟩
      blochCoeff K M r y q *
        (((Real.sqrt (freq M q) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ))))) =
    (if h : i.val < M then
      blochCoeff K M r z ⟨i.val, h⟩ * ((Real.sqrt (1 - freq M ⟨i.val, h⟩) : ℝ) : ℂ)
    else
      let q : Fin M := ⟨i.val - M, by omega⟩
      blochCoeff K M r z q *
        (((Real.sqrt (freq M q) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ)))))
  split_ifs with h
  · rw [hcoeff]
  · dsimp only; rw [hcoeff]

theorem blochStepProj_sym (K M : ℕ) (r : ℕ)
    (u v : EuclideanSpace ℂ (Fin (2 * M))) :
    inner ℂ (blochStepProj K M r u) v = inner ℂ u (blochStepProj K M r v) := by
  have hinner : ∀ x y : EuclideanSpace ℂ (Fin (2 * M)),
      inner ℂ (blochStepProj K M r x) y =
        ∑ q : Fin M, blochCoeff K M r y q * (starRingEnd ℂ) (blochCoeff K M r x q) := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct]
    rw [sum_fin_two_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h1 : q.val < M := q.isLt
    have h2 : ¬ (q.val + M < M) := by omega
    have hx1 : WithLp.ofLp (blochStepProj K M r x) ⟨q.val, by omega⟩ =
        blochCoeff K M r x q * ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) := by
      simp only [blochStepProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, h1, ↓reduceDIte]
    have hx2 : WithLp.ofLp (blochStepProj K M r x) ⟨q.val + M, by omega⟩ =
        blochCoeff K M r x q *
          (((Real.sqrt (freq M q) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ)))) := by
      simp only [blochStepProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, h2, ↓reduceDIte]
      rw [fin_add_sub_cancel]
    rw [Pi.star_apply, Pi.star_apply, hx1, hx2]
    have hconj : (starRingEnd ℂ)
        (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ)))) =
        Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ)))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_natCast]
      ring
    simp only [RCLike.star_def, map_mul, Complex.conj_ofReal, hconj, blochCoeff]
    change y ⟨q.val, by omega⟩ * _ + y ⟨q.val + M, by omega⟩ * _ = _
    ring
  rw [hinner u v, ← inner_conj_symm, hinner v u, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [mul_comm]

theorem P_bloch_idem (K M : ℕ) [NeZero M] (j : Fin K) :
    (P_bloch K M j).comp (P_bloch K M j) = P_bloch K M j :=
  blochStepProj_idem K M (j.val + 1)

theorem P_bloch_sym (K M : ℕ) (j : Fin K)
    (u v : EuclideanSpace ℂ (Fin (2 * M))) :
    inner ℂ (P_bloch K M j u) v = inner ℂ u (P_bloch K M j v) :=
  blochStepProj_sym K M (j.val + 1) u v

-- Isometric embedding F_embed : ℂ^M →ₗᵢ[ℂ] ℂ^(2M) placing û[q] * v_K(p_q) in block q.
def F_embedFun (M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin (2 * M)) :=
  WithLp.toLp 2 fun i : Fin (2 * M) =>
    if h : i.val < M then
      dft M v ⟨i.val, h⟩ * ((Real.sqrt (1 - freq M ⟨i.val, h⟩) : ℝ) : ℂ)
    else
      let q : Fin M := ⟨i.val - M, by omega⟩
      dft M v q * ((Real.sqrt (freq M q) : ℝ) : ℂ)

def F_embed (M : ℕ) [NeZero M] :
    EuclideanSpace ℂ (Fin M) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 * M)) where
  toFun := F_embedFun M
  map_add' u v := by
    ext i
    simp only [F_embedFun, PiLp.toLp_apply, PiLp.add_apply, map_add]
    split_ifs <;> ring
  map_smul' c u := by
    ext i
    simp only [F_embedFun, PiLp.toLp_apply, PiLp.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  norm_map' v := by
    change ‖F_embedFun M v‖ = ‖v‖
    have hsq : ‖F_embedFun M v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← (dft M).norm_map v, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [sum_fin_two_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h1 : q.val < M := q.isLt
      have h2 : ¬ (q.val + M < M) := by omega
      have hp0 : 0 ≤ freq M q := freq_nonneg M q
      have hp1 : freq M q ≤ 1 := freq_le_one q
      simp only [F_embedFun, PiLp.toLp_apply, h1, h2, ↓reduceDIte]
      rw [fin_add_sub_cancel]
      rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith), Real.sq_sqrt hp0]
      ring
    have hL : 0 ≤ ‖F_embedFun M v‖ := norm_nonneg _
    have hR : 0 ≤ ‖v‖ := norm_nonneg _
    nlinarith

-- Spatial truncation Π_{[0, N)} and cutoff projection P_T^ℂ on ℂ^(2M).
def truncOp (M N : ℕ) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun x : Fin M => if x.val < N then v x else 0
      map_add' := fun u v => by ext x; simp only [PiLp.toLp_apply, PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c u => by
        ext x; simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

@[simp]
theorem truncOp_apply (M N : ℕ) (v : EuclideanSpace ℂ (Fin M)) (x : Fin M) :
    truncOp M N v x = if x.val < N then v x else 0 :=
  rfl

def truncSubmodule (M N : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin M)) where
  carrier := {v | ∀ x : Fin M, N ≤ x.val → v x = 0}
  add_mem' hu hv x hx := by simp [hu x hx, hv x hx]
  zero_mem' x _ := by simp
  smul_mem' c v hv x hx := by simp [hv x hx]

theorem truncSubmodule_starProjection (M N : ℕ) :
    (truncSubmodule M N).starProjection = truncOp M N := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := truncSubmodule M N) ?_ ?_
  · intro x hx
    simp only [truncOp_apply, show ¬ (x.val < N) by omega, ↓reduceIte]
  · intro w hw
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x.val < N
    · simp [truncOp_apply, hx]
    · simp [hw x (by omega)]

theorem truncOp_norm_le (M N : ℕ) : ‖truncOp M N‖ ≤ 1 := by
  rw [← truncSubmodule_starProjection]
  exact (truncSubmodule M N).starProjection_norm_le

def P_cutoff (M N : ℕ) [NeZero M] :
    EuclideanSpace ℂ (Fin (2 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (2 * M)) :=
  ((truncSubmodule M N).map (F_embed M).toLinearMap).starProjection

theorem P_cutoff_idem (M N : ℕ) [NeZero M] :
    (P_cutoff M N).comp (P_cutoff M N) = P_cutoff M N :=
  ((truncSubmodule M N).map (F_embed M).toLinearMap).isIdempotentElem_starProjection

theorem P_cutoff_sym (M N : ℕ) [NeZero M]
    (u v : EuclideanSpace ℂ (Fin (2 * M))) :
    inner ℂ (P_cutoff M N u) v = inner ℂ u (P_cutoff M N v) :=
  ((truncSubmodule M N).map (F_embed M).toLinearMap).starProjection_isSymmetric u v

theorem P_cutoff_F_embed (M N : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) :
    P_cutoff M N (F_embed M v) = F_embed M (truncOp M N v) := by
  unfold P_cutoff
  rw [← (F_embed M).map_starProjection (truncSubmodule M N) v, truncSubmodule_starProjection]

-- Complete family of T = K + 1 complex projections: P_1^ℂ, ..., P_K^ℂ, P_T^ℂ.
def blochTaskProj (K M N : ℕ) [NeZero M] :
    Fin (K + 1) → EuclideanSpace ℂ (Fin (2 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (2 * M)) :=
  Fin.lastCases (P_cutoff M N) (P_bloch K M)

theorem blochTaskProj_idem (K M N : ℕ) [NeZero M] (i : Fin (K + 1)) :
    (blochTaskProj K M N i).comp (blochTaskProj K M N i) = blochTaskProj K M N i := by
  refine Fin.lastCases ?_ ?_ i
  · simp [blochTaskProj, P_cutoff_idem]
  · intro j; simp [blochTaskProj, P_bloch_idem]

theorem blochTaskProj_sym (K M N : ℕ) [NeZero M] (i : Fin (K + 1))
    (u v : EuclideanSpace ℂ (Fin (2 * M))) :
    inner ℂ (blochTaskProj K M N i u) v = inner ℂ u (blochTaskProj K M N i v) := by
  refine Fin.lastCases ?_ ?_ i
  · simp [blochTaskProj, P_cutoff_sym]
  · intro j; simp [blochTaskProj, P_bloch_sym]

-- Bloch multiplier symbol λ(p) = (1 - p + p e^{-i 2π / K})^K and operator S.
def stepLam (K : ℕ) (p : ℝ) : ℂ :=
  ((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) / (K : ℂ))))

def lam (K : ℕ) (p : ℝ) : ℂ := (stepLam K p) ^ K

def S_op (K M : ℕ) [NeZero M] :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  multOp M (fun q => lam K (freq M q))

-- Helper vector at intermediate Bloch step r: block q has w[q] * v_r(p_q).
private def blochState (K M : ℕ) (r : ℕ) (w : Fin M → ℂ) : EuclideanSpace ℂ (Fin (2 * M)) :=
  WithLp.toLp 2 fun i : Fin (2 * M) =>
    if h : i.val < M then
      w ⟨i.val, h⟩ * ((Real.sqrt (1 - freq M ⟨i.val, h⟩) : ℝ) : ℂ)
    else
      let q : Fin M := ⟨i.val - M, by omega⟩
      w q * (((Real.sqrt (freq M q) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ))))

private lemma blochStepProj_blochState (K M : ℕ) [NeZero M] (r : ℕ) (w : Fin M → ℂ) :
    blochStepProj K M (r + 1) (blochState K M r w) =
      blochState K M (r + 1) (fun q => stepLam K (freq M q) * w q) := by
  have hcoeff : ∀ q : Fin M,
      blochCoeff K M (r + 1) (blochState K M r w) q = stepLam K (freq M q) * w q := by
    intro q
    have h1 : q.val < M := q.isLt
    have h2 : ¬ (q.val + M < M) := by omega
    have hp0 : 0 ≤ freq M q := freq_nonneg M q
    have hp1 : freq M q ≤ 1 := freq_le_one q
    unfold blochCoeff blochState
    simp only [PiLp.toLp_apply, h1, h2, ↓reduceDIte]
    rw [fin_add_sub_cancel]
    have hsq1 : ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) * ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) =
        ((1 - freq M q : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    have hsq2 : ((Real.sqrt (freq M q) : ℝ) : ℂ) * ((Real.sqrt (freq M q) : ℝ) : ℂ) =
        ((freq M q : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
    have hexp : Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * ((r + 1 : ℕ) : ℂ) / (K : ℂ)))) *
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ))) =
        Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) / (K : ℂ)))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    unfold stepLam
    calc
      ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) * (w q * ((Real.sqrt (1 - freq M q) : ℝ) : ℂ)) +
        ((Real.sqrt (freq M q) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * ((r + 1 : ℕ) : ℂ) / (K : ℂ)))) *
          (w q * (((Real.sqrt (freq M q) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ)))))
        = (((Real.sqrt (1 - freq M q) : ℝ) : ℂ) * ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) +
            (((Real.sqrt (freq M q) : ℝ) : ℂ) * ((Real.sqrt (freq M q) : ℝ) : ℂ)) *
              (Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * ((r + 1 : ℕ) : ℂ) / (K : ℂ)))) *
                Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (r : ℂ) / (K : ℂ))))) * w q := by ring
      _ = (((1 - freq M q : ℝ) : ℂ) +
            (freq M q : ℂ) * Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) / (K : ℂ))))) * w q := by
          rw [hsq1, hsq2, hexp]
  ext i
  let y := blochState K M r w
  have hcoeff' : ∀ q : Fin M, blochCoeff K M (r + 1) y q = stepLam K (freq M q) * w q := hcoeff
  change (if h : i.val < M then
      blochCoeff K M (r + 1) y ⟨i.val, h⟩ * ((Real.sqrt (1 - freq M ⟨i.val, h⟩) : ℝ) : ℂ)
    else
      let q : Fin M := ⟨i.val - M, by omega⟩
      blochCoeff K M (r + 1) y q *
        (((Real.sqrt (freq M q) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * ((r + 1 : ℕ) : ℂ) / (K : ℂ))))) =
    (if h : i.val < M then
      (stepLam K (freq M ⟨i.val, h⟩) * w ⟨i.val, h⟩) * ((Real.sqrt (1 - freq M ⟨i.val, h⟩) : ℝ) : ℂ)
    else
      let q : Fin M := ⟨i.val - M, by omega⟩
      (stepLam K (freq M q) * w q) *
        (((Real.sqrt (freq M q) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * ((r + 1 : ℕ) : ℂ) / (K : ℂ)))))
  split_ifs with h
  · rw [hcoeff']
  · dsimp only; rw [hcoeff']

private lemma composeRange_blochStepProj (K M : ℕ) [NeZero M] (w : Fin M → ℂ) :
    ∀ n : ℕ,
      composeRange (fun j : Fin n => blochStepProj K M (j.val + 1)) (blochState K M 0 w) =
        blochState K M n (fun q => (stepLam K (freq M q)) ^ n * w q)
  | 0 => by
    simp [composeRange]
  | n + 1 => by
    rw [composeRange, ContinuousLinearMap.comp_apply]
    have ih := composeRange_blochStepProj K M w n
    have hcast : (fun i : Fin n => blochStepProj K M ((i.castSucc : Fin (n + 1)).val + 1)) =
        (fun i : Fin n => blochStepProj K M (i.val + 1)) := rfl
    rw [hcast, ih]
    simp only [Fin.val_last]
    rw [blochStepProj_blochState]
    congr 1
    funext q
    rw [pow_succ', mul_assoc]

-- Lemma 2(1): Exact cycle product and m-cycle iteration identity.
theorem bloch_cycle_action (K M : ℕ) [NeZero M] (hK : 1 ≤ K) (v : EuclideanSpace ℂ (Fin M)) :
    composeRange (P_bloch K M) (F_embed M v) = F_embed M (S_op K M v) := by
  have h0 : F_embed M v = blochState K M 0 (fun q => dft M v q) := by
    ext i
    simp only [F_embed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, F_embedFun,
      blochState, PiLp.toLp_apply]
    split_ifs <;> simp
  rw [h0]
  have hcomp := composeRange_blochStepProj K M (fun q => dft M v q) K
  change composeRange (fun j : Fin K => blochStepProj K M (j.val + 1))
      (blochState K M 0 (fun q => dft M v q)) = _
  rw [hcomp]
  ext i
  simp only [F_embed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, F_embedFun,
    blochState, PiLp.toLp_apply, S_op, dft_multOp, lam]
  have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexpK : Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (K : ℂ) / (K : ℂ))) = 1 := by
    have harg : Complex.I * (2 * (Real.pi : ℂ) * (K : ℂ) / (K : ℂ)) =
        Complex.I * (2 * (Real.pi : ℂ) * ((1 : ℤ) : ℂ)) := by
      field_simp [hKc]; ring
    rw [harg, cexp_I_two_pi_int 1]
  split_ifs with h
  · rfl
  · rw [hexpK, mul_one]

theorem bloch_full_cycle_action (K M N : ℕ) [NeZero M] (hK : 1 ≤ K)
    (v : EuclideanSpace ℂ (Fin M)) :
    composeRange (blochTaskProj K M N) (F_embed M v) =
      F_embed M ((truncOp M N * S_op K M) v) := by
  rw [composeRange, ContinuousLinearMap.comp_apply]
  have hlast : blochTaskProj K M N (Fin.last K) = P_cutoff M N := by
    simp [blochTaskProj]
  have hcast : (fun i : Fin K => blochTaskProj K M N i.castSucc) = P_bloch K M := by
    funext i; simp [blochTaskProj]
  rw [hlast, hcast, bloch_cycle_action K M hK v, P_cutoff_F_embed]
  rfl

theorem bloch_iterate_action (K M N : ℕ) [NeZero M] (hK : 1 ≤ K)
    (m : ℕ) (v₀ : EuclideanSpace ℂ (Fin M)) :
    ((composeRange (blochTaskProj K M N)) ^ m) (F_embed M v₀) =
      F_embed M (((truncOp M N * S_op K M) ^ m) v₀) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ']
    change composeRange (blochTaskProj K M N) (((composeRange (blochTaskProj K M N)) ^ m) (F_embed M v₀)) =
      F_embed M ((truncOp M N * S_op K M) (((truncOp M N * S_op K M) ^ m) v₀))
    rw [ih, bloch_full_cycle_action K M N hK]

-- Exact complex forgetting and discrete H^{1/2} quadratic form.
def complexForgetting (K M N : ℕ) [NeZero M] (z : EuclideanSpace ℂ (Fin (2 * M))) : ℝ :=
  (1 / ((K + 1 : ℕ) : ℝ)) * ∑ i : Fin (K + 1), ‖z - blochTaskProj K M N i z‖ ^ 2

def h12Forgetting (K M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) : ℝ :=
  (2 * (K : ℝ) / ((K + 1 : ℕ) : ℝ)) *
    ∑ q : Fin M, freq M q * (1 - freq M q) * ‖dft M v q‖ ^ 2

-- Lemma 2(2): Exact H^{1/2} forgetting formula on im(Π_{[0, N)}).
theorem complexForgetting_eq_h12 (K M N : ℕ) [NeZero M] (hK : 2 ≤ K)
    (v : EuclideanSpace ℂ (Fin M)) (hv : truncOp M N v = v) :
    complexForgetting K M N (F_embed M v) = h12Forgetting K M v := by
  unfold complexForgetting h12Forgetting
  rw [Fin.sum_univ_castSucc]
  have hlast : F_embed M v - blochTaskProj K M N (Fin.last K) (F_embed M v) = 0 := by
    simp only [blochTaskProj, Fin.lastCases_last, P_cutoff_F_embed, hv, sub_self]
  rw [hlast, norm_zero, sq, mul_zero, add_zero]
  have hterm : ∀ j : Fin K,
      ‖F_embed M v - blochTaskProj K M N j.castSucc (F_embed M v)‖ ^ 2 =
        ∑ q : Fin M, 2 * freq M q * (1 - freq M q) *
          (1 - Real.cos (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (K : ℝ))) * ‖dft M v q‖ ^ 2 := by
    intro j
    simp only [blochTaskProj, Fin.lastCases_castSucc]
    let z := F_embed M v
    have horth : inner ℂ (z - P_bloch K M j z) (P_bloch K M j z) = 0 := by
      rw [inner_sub_left, P_bloch_sym K M j z (P_bloch K M j z)]
      have hpp : P_bloch K M j (P_bloch K M j z) = P_bloch K M j z := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrFun (congrArg DFunLike.coe (P_bloch_idem K M j)) z
      rw [hpp, sub_self]
    have hpyth : ‖z‖ ^ 2 = ‖z - P_bloch K M j z‖ ^ 2 + ‖P_bloch K M j z‖ ^ 2 := by
      have hdecomp : z = (z - P_bloch K M j z) + P_bloch K M j z := by abel
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq (𝕜 := ℂ), horth, map_zero]
      ring
    have hz_norm : ‖z‖ ^ 2 = ∑ q : Fin M, ‖dft M v q‖ ^ 2 := by
      rw [show ‖z‖ = ‖v‖ from (F_embed M).norm_map v, ← (dft M).norm_map v, EuclideanSpace.norm_sq_eq]
    have hcoeff : ∀ q : Fin M,
        blochCoeff K M (j.val + 1) z q =
          (((1 - freq M q : ℝ) : ℂ) + (freq M q : ℂ) *
            Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * ((j.val + 1 : ℕ) : ℂ) / (K : ℂ))))) *
          dft M v q := by
      intro q
      have h1 : q.val < M := q.isLt
      have h2 : ¬ (q.val + M < M) := by omega
      have hp0 : 0 ≤ freq M q := freq_nonneg M q
      have hp1 : freq M q ≤ 1 := freq_le_one q
      unfold blochCoeff
      change ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) * (F_embedFun M v ⟨q.val, by omega⟩) +
        ((Real.sqrt (freq M q) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * ((j.val + 1 : ℕ) : ℂ) / (K : ℂ)))) *
          (F_embedFun M v ⟨q.val + M, by omega⟩) = _
      simp only [F_embedFun, PiLp.toLp_apply, h1, h2, ↓reduceDIte]
      rw [fin_add_sub_cancel]
      have hsq1 : ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) * ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) =
          ((1 - freq M q : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
      have hsq2 : ((Real.sqrt (freq M q) : ℝ) : ℂ) * ((Real.sqrt (freq M q) : ℝ) : ℂ) =
          ((freq M q : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
      calc
        ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) * (dft M v q * ((Real.sqrt (1 - freq M q) : ℝ) : ℂ)) +
          ((Real.sqrt (freq M q) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * ((j.val + 1 : ℕ) : ℂ) / (K : ℂ)))) *
            (dft M v q * ((Real.sqrt (freq M q) : ℝ) : ℂ))
          = (((Real.sqrt (1 - freq M q) : ℝ) : ℂ) * ((Real.sqrt (1 - freq M q) : ℝ) : ℂ) +
              (((Real.sqrt (freq M q) : ℝ) : ℂ) * ((Real.sqrt (freq M q) : ℝ) : ℂ)) *
                Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * ((j.val + 1 : ℕ) : ℂ) / (K : ℂ))))) *
            dft M v q := by ring
        _ = _ := by rw [hsq1, hsq2]
    have hPz_norm : ‖P_bloch K M j z‖ ^ 2 = ∑ q : Fin M, ‖blochCoeff K M (j.val + 1) z q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, sum_fin_two_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h1 : q.val < M := q.isLt
      have h2 : ¬ (q.val + M < M) := by omega
      have hp0 : 0 ≤ freq M q := freq_nonneg M q
      have hp1 : freq M q ≤ 1 := freq_le_one q
      simp only [P_bloch, blochStepProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, h1, h2, ↓reduceDIte]
      rw [fin_add_sub_cancel]
      have harg : Complex.I * (2 * (Real.pi : ℂ) * ((j.val + 1 : ℕ) : ℂ) / (K : ℂ)) =
          (((2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [norm_mul, norm_mul, norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hp0]
      ring
    have hsub : ‖z - P_bloch K M j z‖ ^ 2 =
        ∑ q : Fin M, (‖dft M v q‖ ^ 2 - ‖blochCoeff K M (j.val + 1) z q‖ ^ 2) := by
      rw [Finset.sum_sub_distrib, ← hz_norm, ← hPz_norm]
      linarith
    rw [hsub]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hcoeff q, norm_mul, mul_pow]
    set θ : ℝ := 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (K : ℝ)
    set p : ℝ := freq M q
    have harg : -(Complex.I * (2 * (Real.pi : ℂ) * ((j.val + 1 : ℕ) : ℂ) / (K : ℂ))) =
        (((-θ : ℝ) : ℂ) * Complex.I) := by
      simp only [θ]; push_cast; ring
    have hmod : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        1 - 2 * p * (1 - p) * (1 - Real.cos θ) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).re =
          (1 - p) + p * Real.cos θ := by
        rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        ring
      have him : (((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).im =
          -(p * Real.sin θ) := by
        rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]
        ring
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg p]
    rw [harg, hmod]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hsum_j : ∀ q : Fin M,
      ∑ j : Fin K, 2 * freq M q * (1 - freq M q) *
        (1 - Real.cos (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (K : ℝ))) * ‖dft M v q‖ ^ 2 =
        2 * (K : ℝ) * (freq M q * (1 - freq M q) * ‖dft M v q‖ ^ 2) := by
    intro q
    have hfactor : ∀ j : Fin K,
        2 * freq M q * (1 - freq M q) *
          (1 - Real.cos (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (K : ℝ))) * ‖dft M v q‖ ^ 2 =
        (2 * freq M q * (1 - freq M q) * ‖dft M v q‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (K : ℝ))) := fun j => by ring
    simp_rw [hfactor, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sum_cos_roots_unity K hK, sub_zero]
    ring
  simp_rw [hsum_j, ← Finset.mul_sum]
  ring

-- Weighted ℓ^2 representation of √F(v) (Lemma 2(3): seminorm + boundedness).
def h12Vec (K M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun q : Fin M =>
    ((Real.sqrt ((2 * (K : ℝ) / ((K + 1 : ℕ) : ℝ)) * freq M q * (1 - freq M q)) : ℝ) : ℂ) *
      dft M v q

theorem h12Vec_sub (K M : ℕ) [NeZero M] (u v : EuclideanSpace ℂ (Fin M)) :
    h12Vec K M (u - v) = h12Vec K M u - h12Vec K M v := by
  ext q
  simp only [h12Vec, PiLp.toLp_apply, PiLp.sub_apply, map_sub, mul_sub]

theorem h12Vec_norm_sq (K M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) :
    ‖h12Vec K M v‖ ^ 2 = h12Forgetting K M v := by
  rw [EuclideanSpace.norm_sq_eq, h12Forgetting, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hp0 : 0 ≤ freq M q := freq_nonneg M q
  have hp1 : freq M q ≤ 1 := freq_le_one q
  have hwt : 0 ≤ (2 * (K : ℝ) / ((K + 1 : ℕ) : ℝ)) * freq M q * (1 - freq M q) := by
    have h1 : 0 ≤ 1 - freq M q := by linarith
    positivity
  simp only [h12Vec, PiLp.toLp_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hwt]
  ring

theorem sqrt_h12Forgetting_eq_norm (K M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) :
    Real.sqrt (h12Forgetting K M v) = ‖h12Vec K M v‖ := by
  rw [← h12Vec_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem h12Forgetting_nonneg (K M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) :
    0 ≤ h12Forgetting K M v := by
  rw [← h12Vec_norm_sq]
  exact sq_nonneg _

theorem sqrt_h12Forgetting_le_norm (K M : ℕ) [NeZero M] (v : EuclideanSpace ℂ (Fin M)) :
    Real.sqrt (h12Forgetting K M v) ≤ ‖v‖ := by
  rw [sqrt_h12Forgetting_eq_norm]
  have hsq : ‖h12Vec K M v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h12Vec_norm_sq, ← (dft M).norm_map v, EuclideanSpace.norm_sq_eq, h12Forgetting,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have hp0 : 0 ≤ freq M q := freq_nonneg M q
    have hp1 : freq M q ≤ 1 := freq_le_one q
    have hpq : freq M q * (1 - freq M q) ≤ 1 / 4 := by nlinarith [sq_nonneg (freq M q - 1 / 2)]
    have hKT : (K : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast; linarith
    have hcoeff : (2 * (K : ℝ) / ((K + 1 : ℕ) : ℝ)) * (freq M q * (1 - freq M q)) ≤ 1 := by
      have : (2 * (K : ℝ) / ((K + 1 : ℕ) : ℝ)) = 2 * ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) := by ring
      rw [this]
      nlinarith [mul_nonneg hp0 (show 0 ≤ 1 - freq M q by linarith)]
    calc
      (2 * (K : ℝ) / ((K + 1 : ℕ) : ℝ)) * (freq M q * (1 - freq M q) * ‖dft M v q‖ ^ 2)
        = ((2 * (K : ℝ) / ((K + 1 : ℕ) : ℝ)) * (freq M q * (1 - freq M q))) * ‖dft M v q‖ ^ 2 := by ring
      _ ≤ 1 * ‖dft M v q‖ ^ 2 := by gcongr
      _ = ‖dft M v q‖ ^ 2 := one_mul _
  have hL : 0 ≤ ‖h12Vec K M v‖ := norm_nonneg _
  have hR : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

theorem sqrt_h12Forgetting_reverse_triangle (K M : ℕ) [NeZero M]
    (u v : EuclideanSpace ℂ (Fin M)) :
    Real.sqrt (h12Forgetting K M u) - Real.sqrt (h12Forgetting K M (u - v)) ≤
      Real.sqrt (h12Forgetting K M v) := by
  rw [sqrt_h12Forgetting_eq_norm, sqrt_h12Forgetting_eq_norm, sqrt_h12Forgetting_eq_norm,
    h12Vec_sub]
  have h := norm_sub_norm_le (h12Vec K M u) (h12Vec K M v)
  linarith

-- Lemma 3(2): Discrete H^{1/2} Parseval lower bound near the cutoff N.
theorem h12Forgetting_lower_trunc (K M N H : ℕ) [NeZero M] (hK : 1 ≤ K)
    (hHN : H ≤ N) (hNHM : N + H ≤ M)
    (u : EuclideanSpace ℂ (Fin M)) (hu : truncOp M N u = u) :
    ((K : ℝ) / (48 * ((K + 1 : ℕ) : ℝ))) *
        ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ) ^ 2) *
          ∑ x ∈ Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N), ‖u x‖ ^ 2 ≤
      h12Forgetting K M u := by
  have hparseval : ∀ h : ℕ,
      ∑ x : Fin M, ‖shiftLeftOp M h u x - u x‖ ^ 2 =
        4 * ∑ q : Fin M, Real.sin (Real.pi * freq M q * (h : ℝ)) ^ 2 * ‖dft M u q‖ ^ 2 := by
    intro h
    have hnorm : ‖shiftLeftOp M h u - u‖ ^ 2 =
        4 * ∑ q : Fin M, Real.sin (Real.pi * freq M q * (h : ℝ)) ^ 2 * ‖dft M u q‖ ^ 2 := by
      rw [← (dft M).norm_map (shiftLeftOp M h u - u), EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_sub, PiLp.sub_apply, dft_shiftLeftOp]
      have hfactor :
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (h : ℂ) / (M : ℂ))) * dft M u q -
            dft M u q =
          (Complex.exp (Complex.I * ((2 * Real.pi * freq M q * (h : ℝ) : ℝ) : ℂ)) - 1) * dft M u q := by
        have harg : Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (h : ℂ) / (M : ℂ)) =
            Complex.I * ((2 * Real.pi * freq M q * (h : ℝ) : ℝ) : ℂ) := by
          simp only [freq, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
            Complex.ofReal_natCast]
          ring
        rw [harg]
        ring
      rw [hfactor, norm_mul, mul_pow, norm_cexp_I_mul_sub_one, mul_pow, sq_abs]
      have hdiv : 2 * Real.pi * freq M q * (h : ℝ) / 2 = Real.pi * freq M q * (h : ℝ) := by ring
      rw [hdiv]
      ring
    rw [← hnorm, EuclideanSpace.norm_sq_eq]
    rfl
  have hupper :
      ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ) ^ 2) * ∑ x : Fin M, ‖shiftLeftOp M h u x - u x‖ ^ 2 ≤
        48 * (((K + 1 : ℕ) : ℝ) / (K : ℝ)) * h12Forgetting K M u := by
    simp_rw [hparseval]
    have hrearr :
        ∑ h ∈ Finset.Icc 1 H,
            (1 / (h : ℝ) ^ 2) *
              (4 * ∑ q : Fin M, Real.sin (Real.pi * freq M q * (h : ℝ)) ^ 2 * ‖dft M u q‖ ^ 2) =
          4 * ∑ q : Fin M,
            (∑ h ∈ Finset.Icc 1 H, Real.sin (Real.pi * freq M q * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2) *
              ‖dft M u q‖ ^ 2 := by
      calc
        ∑ h ∈ Finset.Icc 1 H,
            (1 / (h : ℝ) ^ 2) *
              (4 * ∑ q : Fin M, Real.sin (Real.pi * freq M q * (h : ℝ)) ^ 2 * ‖dft M u q‖ ^ 2)
          = 4 * ∑ h ∈ Finset.Icc 1 H, ∑ q : Fin M,
              (Real.sin (Real.pi * freq M q * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2) * ‖dft M u q‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [← mul_assoc, mul_comm (1 / (h : ℝ) ^ 2) 4, mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
        _ = 4 * ∑ q : Fin M,
              (∑ h ∈ Finset.Icc 1 H, Real.sin (Real.pi * freq M q * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2) *
                ‖dft M u q‖ ^ 2 := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_mul]
    rw [hrearr]
    have hle :
        4 * ∑ q : Fin M,
            (∑ h ∈ Finset.Icc 1 H, Real.sin (Real.pi * freq M q * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2) *
              ‖dft M u q‖ ^ 2 ≤
          4 * ∑ q : Fin M, (24 * freq M q * (1 - freq M q)) * ‖dft M u q‖ ^ 2 := by
      gcongr with q
      exact sin_sq_div_sq_sum_le (freq M q) (freq_nonneg M q) (freq_le_one q) H
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have heq : 4 * ∑ q : Fin M, (24 * freq M q * (1 - freq M q)) * ‖dft M u q‖ ^ 2 =
        48 * (((K + 1 : ℕ) : ℝ) / (K : ℝ)) * h12Forgetting K M u := by
      unfold h12Forgetting
      have hfactor : ∀ q : Fin M,
          (24 * freq M q * (1 - freq M q)) * ‖dft M u q‖ ^ 2 =
            24 * (freq M q * (1 - freq M q) * ‖dft M u q‖ ^ 2) := fun q => by ring
      simp_rw [hfactor, ← Finset.mul_sum]
      field_simp [hKpos.ne', hK1pos.ne']
      ring
    linarith
  have hlower :
      ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ) ^ 2) *
          ∑ x ∈ Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N), ‖u x‖ ^ 2 ≤
        ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ) ^ 2) *
          ∑ x : Fin M, ‖shiftLeftOp M h u x - u x‖ ^ 2 := by
    refine Finset.sum_le_sum fun h hh => ?_
    gcongr
    have hhle : h ≤ H := (Finset.mem_Icc.mp hh).2
    have hsub :
        ∑ x ∈ Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N), ‖u x‖ ^ 2 =
          ∑ x ∈ Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N),
            ‖shiftLeftOp M h u x - u x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hltM : x.val + h < M := by omega
      have hzero : shiftLeftOp M h u x = 0 := by
        rw [shiftLeftOp_apply]
        have hmod : (x.val + h) % M = x.val + h := Nat.mod_eq_of_lt hltM
        have hu' : truncOp M N u ⟨(x.val + h) % M, Nat.mod_lt _ (NeZero.pos M)⟩ =
            u ⟨(x.val + h) % M, Nat.mod_lt _ (NeZero.pos M)⟩ :=
          congrArg (fun f : EuclideanSpace ℂ (Fin M) => f ⟨(x.val + h) % M, Nat.mod_lt _ (NeZero.pos M)⟩) hu
        rw [← hu', truncOp_apply]
        simp [hmod, show ¬ (x.val + h < N) by omega]
      rw [hzero, zero_sub, norm_neg]
    rw [hsub]
    exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hcomb :
      ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ) ^ 2) *
          ∑ x ∈ Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N), ‖u x‖ ^ 2 ≤
        48 * (((K + 1 : ℕ) : ℝ) / (K : ℝ)) * h12Forgetting K M u :=
    hlower.trans hupper
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ (K : ℝ) / (48 * ((K + 1 : ℕ) : ℝ)) by positivity)
  have hcancel : ((K : ℝ) / (48 * ((K + 1 : ℕ) : ℝ))) *
      (48 * (((K + 1 : ℕ) : ℝ) / (K : ℝ)) * h12Forgetting K M u) = h12Forgetting K M u := by
    field_simp [hKpos.ne', hK1pos.ne']
  linarith

-- ============================================================================
-- Section 5: Bloch multiplier perturbation and Lipschitz bounds (Lemma 4)
-- ============================================================================

def mu (K : ℕ) (p : ℝ) : ℂ :=
  ((1 - p : ℝ) : ℂ) * Complex.exp (Complex.I * ((p * (2 * Real.pi / (K : ℝ)) : ℝ) : ℂ)) +
    (p : ℂ) * Complex.exp (-(Complex.I * (((1 - p) * (2 * Real.pi / (K : ℝ)) : ℝ) : ℂ)))

theorem mu_eq_mul_stepLam (K : ℕ) (p : ℝ) :
    mu K p = Complex.exp (Complex.I * ((p * (2 * Real.pi / (K : ℝ)) : ℝ) : ℂ)) * stepLam K p := by
  unfold mu stepLam
  rw [mul_add, mul_comm (Complex.exp _) ((1 - p : ℝ) : ℂ),
    mul_left_comm (Complex.exp _) (p : ℂ), ← Complex.exp_add]
  congr 3
  push_cast
  ring

theorem lam_eq_cexp_mul_mu_pow (K : ℕ) (hK : 1 ≤ K) (p : ℝ) :
    lam K p = Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (p : ℂ)))) * (mu K p) ^ K := by
  rw [mu_eq_mul_stepLam, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
  have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzero : -(Complex.I * (2 * (Real.pi : ℂ) * (p : ℂ))) +
      (K : ℂ) * (Complex.I * ((p * (2 * Real.pi / (K : ℝ)) : ℝ) : ℂ)) = 0 := by
    push_cast
    field_simp [hKc]
    ring
  rw [hzero, Complex.exp_zero, one_mul, lam]

-- Lemma 4(1): Boundary values and contractivity of μ.
theorem mu_zero (K : ℕ) : mu K 0 = 1 := by
  simp [mu]

theorem mu_one (K : ℕ) : mu K 1 = 1 := by
  simp [mu]

theorem norm_mu_le_one (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖mu K p‖ ≤ 1 := by
  unfold mu
  calc
    ‖((1 - p : ℝ) : ℂ) * Complex.exp (Complex.I * ((p * (2 * Real.pi / (K : ℝ)) : ℝ) : ℂ)) +
        (p : ℂ) * Complex.exp (-(Complex.I * (((1 - p) * (2 * Real.pi / (K : ℝ)) : ℝ) : ℂ)))‖
      ≤ ‖((1 - p : ℝ) : ℂ) * Complex.exp (Complex.I * ((p * (2 * Real.pi / (K : ℝ)) : ℝ) : ℂ))‖ +
        ‖(p : ℂ) * Complex.exp (-(Complex.I * (((1 - p) * (2 * Real.pi / (K : ℝ)) : ℝ) : ℂ)))‖ :=
        norm_add_le _ _
    _ = (1 - p) + p := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hp0,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hneg : -(Complex.I * (((1 - p) * (2 * Real.pi / (K : ℝ)) : ℝ) : ℂ)) =
            ((-((1 - p) * (2 * Real.pi / (K : ℝ))) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hneg, Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := by ring

-- Lemma 4(2): |1 - μ(p)| ≤ (2 π^2 / K^2) * p (1 - p).
theorem norm_one_sub_mu_le (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖1 - mu K p‖ ≤ (2 * Real.pi ^ 2 / (K : ℝ) ^ 2) * (p * (1 - p)) := by
  set φ : ℝ := 2 * Real.pi / (K : ℝ)
  have hdecomp : 1 - mu K p =
      -((1 - p : ℝ) : ℂ) * (Complex.exp (Complex.I * ((p * φ : ℝ) : ℂ)) - 1 - Complex.I * ((p * φ : ℝ) : ℂ)) +
      (-(p : ℂ)) * (Complex.exp (Complex.I * ((-(1 - p) * φ : ℝ) : ℂ)) - 1 - Complex.I * ((-(1 - p) * φ : ℝ) : ℂ)) := by
    unfold mu
    have hneg : -(Complex.I * (((1 - p) * φ : ℝ) : ℂ)) = Complex.I * ((-(1 - p) * φ : ℝ) : ℂ) := by
      push_cast; ring
    rw [show (2 * Real.pi / (K : ℝ)) = φ from rfl, hneg]
    push_cast
    ring
  rw [hdecomp]
  have h1 := norm_cexp_I_mul_sub_one_sub_I_mul_le (p * φ)
  have h2 := norm_cexp_I_mul_sub_one_sub_I_mul_le (-(1 - p) * φ)
  calc
    ‖-((1 - p : ℝ) : ℂ) * (Complex.exp (Complex.I * ((p * φ : ℝ) : ℂ)) - 1 - Complex.I * ((p * φ : ℝ) : ℂ)) +
        (-(p : ℂ)) * (Complex.exp (Complex.I * ((-(1 - p) * φ : ℝ) : ℂ)) - 1 - Complex.I * ((-(1 - p) * φ : ℝ) : ℂ))‖
      ≤ ‖-((1 - p : ℝ) : ℂ) * (Complex.exp (Complex.I * ((p * φ : ℝ) : ℂ)) - 1 - Complex.I * ((p * φ : ℝ) : ℂ))‖ +
        ‖(-(p : ℂ)) * (Complex.exp (Complex.I * ((-(1 - p) * φ : ℝ) : ℂ)) - 1 - Complex.I * ((-(1 - p) * φ : ℝ) : ℂ))‖ :=
        norm_add_le _ _
    _ = (1 - p) * ‖Complex.exp (Complex.I * ((p * φ : ℝ) : ℂ)) - 1 - Complex.I * ((p * φ : ℝ) : ℂ)‖ +
        p * ‖Complex.exp (Complex.I * ((-(1 - p) * φ : ℝ) : ℂ)) - 1 - Complex.I * ((-(1 - p) * φ : ℝ) : ℂ)‖ := by
        rw [norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hp0]
    _ ≤ (1 - p) * ((p * φ) ^ 2 / 2) + p * ((-(1 - p) * φ) ^ 2 / 2) := by
        have h1p : 0 ≤ 1 - p := by linarith
        gcongr
    _ = (2 * Real.pi ^ 2 / (K : ℝ) ^ 2) * (p * (1 - p)) := by
        simp only [φ]
        ring

-- Lemma 4(3): Power perturbation and operator norm bound ‖S - S_0‖ ≤ 5 / K.
theorem norm_one_sub_mu_pow_le (K n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖1 - (mu K p) ^ n‖ ≤ (2 * Real.pi ^ 2 * (n : ℝ) / (K : ℝ) ^ 2) * (p * (1 - p)) := by
  have hfac : 1 - (mu K p) ^ n = (1 - mu K p) * ∑ r ∈ Finset.range n, (mu K p) ^ r := by
    have h := geom_sum_mul (mu K p) n
    linear_combination h
  rw [hfac, norm_mul]
  have hsum : ‖∑ r ∈ Finset.range n, (mu K p) ^ r‖ ≤ (n : ℝ) := by
    calc
      ‖∑ r ∈ Finset.range n, (mu K p) ^ r‖
        ≤ ∑ r ∈ Finset.range n, ‖(mu K p) ^ r‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (norm_mu_le_one K hp0 hp1)
      _ = (n : ℝ) := by simp
  have h1p : 0 ≤ 1 - p := by linarith
  calc
    ‖1 - mu K p‖ * ‖∑ r ∈ Finset.range n, (mu K p) ^ r‖
      ≤ ((2 * Real.pi ^ 2 / (K : ℝ) ^ 2) * (p * (1 - p))) * (n : ℝ) :=
        mul_le_mul (norm_one_sub_mu_le K hp0 hp1) hsum (norm_nonneg _) (by positivity)
    _ = (2 * Real.pi ^ 2 * (n : ℝ) / (K : ℝ) ^ 2) * (p * (1 - p)) := by ring

theorem norm_lam_pow_sub_cexp_le (K m : ℕ) (hK : 1 ≤ K) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖(lam K p) ^ m - Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) * (p : ℂ))))‖ ≤
      (2 * Real.pi ^ 2 * ((m : ℝ) / (K : ℝ))) * (p * (1 - p)) := by
  rw [lam_eq_cexp_mul_mu_pow K hK p, mul_pow, ← pow_mul, ← Complex.exp_nat_mul]
  have hphase : (m : ℂ) * (-(Complex.I * (2 * (Real.pi : ℂ) * (p : ℂ)))) =
      -(Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) * (p : ℂ))) := by ring
  rw [hphase]
  have hfac : Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) * (p : ℂ)))) * (mu K p) ^ (K * m) -
      Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) * (p : ℂ)))) =
      -(Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) * (p : ℂ)))) *
        (1 - (mu K p) ^ (K * m))) := by ring
  rw [hfac, norm_neg, norm_mul]
  have hunit : ‖Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) * (p : ℂ))))‖ = 1 := by
    have harg : -(Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) * (p : ℂ))) =
        ((-(2 * Real.pi * (m : ℝ) * p) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul]
  have h := norm_one_sub_mu_pow_le K (K * m) hp0 hp1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq : (2 * Real.pi ^ 2 * ((K * m : ℕ) : ℝ) / (K : ℝ) ^ 2) * (p * (1 - p)) =
      (2 * Real.pi ^ 2 * ((m : ℝ) / (K : ℝ))) * (p * (1 - p)) := by
    push_cast
    field_simp [hKpos.ne']
  linarith

theorem opNorm_S_op_le_one (K M : ℕ) [NeZero M] (hK : 1 ≤ K) :
    ‖S_op K M‖ ≤ 1 := by
  refine opNorm_multOp_le M _ zero_le_one fun q => ?_
  rw [lam_eq_cexp_mul_mu_pow K hK (freq M q), norm_mul, norm_pow]
  have hunit : ‖Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (freq M q : ℂ))))‖ = 1 := by
    have harg : -(Complex.I * (2 * (Real.pi : ℂ) * (freq M q : ℂ))) =
        ((-(2 * Real.pi * freq M q) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul]
  exact pow_le_one₀ (norm_nonneg _) (norm_mu_le_one K (freq_nonneg M q) (freq_le_one q))

theorem opNorm_S_sub_S0_le (K M : ℕ) [NeZero M] (hK : 1 ≤ K) :
    ‖S_op K M - S0_op M‖ ≤ 5 / (K : ℝ) := by
  rw [S_op, S0_op_eq_multOp, multOp_sub]
  refine opNorm_multOp_le M _ (by positivity) fun q => ?_
  have h1 := norm_lam_pow_sub_cexp_le K 1 hK (freq_nonneg M q) (freq_le_one q)
  simp only [pow_one, Nat.cast_one, mul_one] at h1
  have hpq : freq M q * (1 - freq M q) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (freq M q - 1 / 2)]
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [pi_lt_315, Real.pi_pos]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : 2 * Real.pi ^ 2 * (1 / (K : ℝ)) * (freq M q * (1 - freq M q)) ≤ 5 / (K : ℝ) := by
    have h1' : 2 * Real.pi ^ 2 * (1 / (K : ℝ)) * (freq M q * (1 - freq M q)) ≤
        2 * Real.pi ^ 2 * (1 / (K : ℝ)) * (1 / 4) := by gcongr
    have h2' : 2 * Real.pi ^ 2 * (1 / (K : ℝ)) * (1 / 4) ≤ 5 / (K : ℝ) := by
      rw [show 2 * Real.pi ^ 2 * (1 / (K : ℝ)) * (1 / 4) = (Real.pi ^ 2 / 2) / (K : ℝ) by ring]
      gcongr
      linarith
    exact h1'.trans h2'
  linarith

-- Lemma 4(4): Lipschitz bound for p ↦ μ(p)^(kK) on [0, 1].
theorem norm_mu_pow_sub_le (K k m : ℕ) (hK : 1 ≤ K) (hkm : k ≤ m)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    ‖(mu K p₂) ^ (k * K) - (mu K p₁) ^ (k * K)‖ ≤
      (6 * Real.pi ^ 2 * ((m : ℝ) / (K : ℝ))) * |p₂ - p₁| := by
  set φ : ℝ := 2 * Real.pi / (K : ℝ)
  set c : ℂ := Complex.exp (-(Complex.I * (φ : ℂ))) - 1
  have hmu_eq : ∀ p : ℝ, mu K p =
      Complex.exp (Complex.I * (φ : ℂ) * (p : ℂ)) * (1 + (p : ℂ) * c) := by
    intro p
    rw [mu_eq_mul_stepLam]
    unfold stepLam
    simp only [φ, c]
    congr 1
    · congr 1; push_cast; ring
    · push_cast; ring
  let mu' : ℝ → ℂ := fun p =>
    Complex.exp (Complex.I * (φ : ℂ) * (p : ℂ)) *
      ((c + Complex.I * (φ : ℂ)) + Complex.I * (φ : ℂ) * (p : ℂ) * c)
  have hderiv_mu : ∀ p : ℝ, HasDerivAt (mu K) (mu' p) p := by
    intro p
    have hfun : mu K = fun t : ℝ =>
        Complex.exp (Complex.I * (φ : ℂ) * (t : ℂ)) * (1 + (t : ℂ) * c) :=
      funext hmu_eq
    rw [hfun]
    have hofReal : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) p := Complex.ofRealCLM.hasDerivAt
    have harg : HasDerivAt (fun t : ℝ => Complex.I * (φ : ℂ) * (t : ℂ)) (Complex.I * (φ : ℂ)) p := by
      simpa using hofReal.const_mul (Complex.I * (φ : ℂ))
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (φ : ℂ) * (t : ℂ)))
        (Complex.exp (Complex.I * (φ : ℂ) * (p : ℂ)) * (Complex.I * (φ : ℂ))) p :=
      harg.cexp
    have hlin : HasDerivAt (fun t : ℝ => 1 + (t : ℂ) * c) c p := by
      convert (hasDerivAt_const p (1 : ℂ)).add (hofReal.mul_const c) using 1
      ring
    convert hexp.mul hlin using 1
    simp only [mu']
    ring
  have hderiv_pow : ∀ p : ℝ,
      HasDerivAt (fun t : ℝ => (mu K t) ^ (k * K))
        (((k * K : ℕ) : ℂ) * (mu K p) ^ (k * K - 1) * mu' p) p := by
    intro p
    have h := (hderiv_mu p).pow (k * K)
    simpa [mul_assoc] using h
  have hbound : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      ‖(((k * K : ℕ) : ℂ) * (mu K p) ^ (k * K - 1) * mu' p)‖ ≤
        6 * Real.pi ^ 2 * ((m : ℝ) / (K : ℝ)) := by
    intro p hp
    have hφ0 : 0 ≤ φ := by positivity
    have hmu'_le : ‖mu' p‖ ≤ (3 / 2 : ℝ) * φ ^ 2 := by
      simp only [mu', norm_mul]
      have hunit : ‖Complex.exp (Complex.I * (φ : ℂ) * (p : ℂ))‖ = 1 := by
        have harg : Complex.I * (φ : ℂ) * (p : ℂ) = ((φ * p : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hunit, one_mul]
      have hterm1 : ‖c + Complex.I * (φ : ℂ)‖ ≤ φ ^ 2 / 2 := by
        have hexp_arg : -(Complex.I * (φ : ℂ)) = Complex.I * ((-φ : ℝ) : ℂ) := by
          push_cast; ring
        have harg : c + Complex.I * (φ : ℂ) =
            Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) - 1 - Complex.I * ((-φ : ℝ) : ℂ) := by
          simp only [c, hexp_arg]
          push_cast
          ring
        rw [harg]
        simpa [neg_sq] using norm_cexp_I_mul_sub_one_sub_I_mul_le (-φ)
      have hterm2 : ‖Complex.I * (φ : ℂ) * (p : ℂ) * c‖ ≤ φ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hφ0, Real.norm_of_nonneg hp.1]
        have hc_le : ‖c‖ ≤ φ := by
          have hexp_arg : -(Complex.I * (φ : ℂ)) = Complex.I * ((-φ : ℝ) : ℂ) := by
            push_cast; ring
          have harg : c = Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) - 1 := by
            simp only [c, hexp_arg]
          rw [harg]
          have h := norm_cexp_I_mul_sub_one_le (-φ)
          rwa [abs_neg, abs_of_nonneg hφ0] at h
        calc
          φ * p * ‖c‖ ≤ φ * 1 * φ := by gcongr; exact hp.2
          _ = φ ^ 2 := by ring
      calc
        ‖(c + Complex.I * (φ : ℂ)) + Complex.I * (φ : ℂ) * (p : ℂ) * c‖
          ≤ ‖c + Complex.I * (φ : ℂ)‖ + ‖Complex.I * (φ : ℂ) * (p : ℂ) * c‖ := norm_add_le _ _
        _ ≤ φ ^ 2 / 2 + φ ^ 2 := add_le_add hterm1 hterm2
        _ = (3 / 2 : ℝ) * φ ^ 2 := by ring
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have hmu1 : ‖mu K p‖ ^ (k * K - 1) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (norm_mu_le_one K hp.1 hp.2)
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    calc
      ((k * K : ℕ) : ℝ) * ‖mu K p‖ ^ (k * K - 1) * ‖mu' p‖
        ≤ ((k * K : ℕ) : ℝ) * 1 * ((3 / 2 : ℝ) * φ ^ 2) := by gcongr
      _ = 6 * Real.pi ^ 2 * ((k : ℝ) / (K : ℝ)) := by
          simp only [φ]
          push_cast
          field_simp [hKpos.ne']
          ring
      _ ≤ 6 * Real.pi ^ 2 * ((m : ℝ) / (K : ℝ)) := by gcongr
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => (mu K t) ^ (k * K))
    (f' := fun t : ℝ => ((k * K : ℕ) : ℂ) * (mu K t) ^ (k * K - 1) * mu' t)
    (fun t _ => (hderiv_pow t).hasDerivWithinAt)
    hbound (convex_Icc 0 1) hp₁ hp₂
  simpa [Real.norm_eq_abs] using hmvt

-- ============================================================================
-- Section 6: 3-fold box convolution wave packet and proxy lower bound (Lemma 5)
-- ============================================================================

def box3 (L₀ x : ℕ) : ℕ :=
  ((Finset.range L₀ ×ˢ Finset.range L₀ ×ˢ Finset.range L₀).filter
    fun t => t.1 + t.2.1 + t.2.2 = x).card

theorem box3_eq_zero_of_ge (L₀ : ℕ) (hL : 1 ≤ L₀) (x : ℕ) (hx : 3 * L₀ - 2 ≤ x) :
    box3 L₀ x = 0 := by
  unfold box3
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht
  simp only [Finset.mem_product, Finset.mem_range] at ht
  omega

theorem box3_le_sq (L₀ x : ℕ) : box3 L₀ x ≤ L₀ ^ 2 := by
  unfold box3
  have hcard : (Finset.range L₀ ×ˢ Finset.range L₀).card = L₀ ^ 2 := by
    rw [Finset.card_product, Finset.card_range, sq]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
    exact ⟨ht.1.1, ht.1.2.1⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have h3 : t₁.2.2 = t₂.2.2 := by omega
    exact Prod.ext h1 (Prod.ext h2 h3)

theorem sum_box3_range (L₀ M : ℕ) (hM : 3 * L₀ ≤ M) :
    ∑ x ∈ Finset.range M, box3 L₀ x = L₀ ^ 3 := by
  have hmaps : ∀ t ∈ Finset.range L₀ ×ˢ Finset.range L₀ ×ˢ Finset.range L₀,
      t.1 + t.2.1 + t.2.2 ∈ Finset.range M := by
    intro t ht
    simp only [Finset.mem_product, Finset.mem_range] at ht ⊢
    omega
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hcard : (Finset.range L₀ ×ˢ Finset.range L₀ ×ˢ Finset.range L₀).card = L₀ ^ 3 := by
    simp only [Finset.card_product, Finset.card_range]
    ring
  rw [hcard] at hfib
  exact hfib.symm

-- Middle-third lower bound: 2 * a[L₀ - 1 + t] ≥ L₀^2 for 0 ≤ t < L₀.
theorem box3_middle_lower (L₀ : ℕ) (hL : 2 ≤ L₀) (t : ℕ) (ht : t < L₀) :
    L₀ ^ 2 ≤ 2 * box3 L₀ (L₀ - 1 + t) := by
  have hpair : box3 L₀ (L₀ - 1 + t) =
      ((Finset.range L₀ ×ˢ Finset.range L₀).filter
        fun p => t ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ L₀ - 1 + t).card := by
    unfold box3
    refine Finset.card_bij (fun u _ => (u.1, u.2.1)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hu ⊢
      exact ⟨⟨hu.1.1, hu.1.2.1⟩, by omega, by omega⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      simp only [Finset.mem_filter] at hu₁ hu₂
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      have h3 : u₁.2.2 = u₂.2.2 := by omega
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨(p.1, p.2, L₀ - 1 + t - (p.1 + p.2)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hp.1.1, hp.1.2, by omega⟩, by omega⟩
  let rowCard : ℕ → ℕ := fun x₁ =>
    ((Finset.range L₀).filter fun x₂ => t ≤ x₁ + x₂ ∧ x₁ + x₂ ≤ L₀ - 1 + t).card
  have hsum_rows : box3 L₀ (L₀ - 1 + t) = ∑ x₁ ∈ Finset.range L₀, rowCard x₁ := by
    rw [hpair, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    dsimp only [rowCard]
    rw [Finset.card_filter]
  have hrow_lt : ∀ x₁ : ℕ, x₁ < t → rowCard x₁ = L₀ - t + x₁ := by
    intro x₁ hx₁
    have hset : ((Finset.range L₀).filter fun x₂ => t ≤ x₁ + x₂ ∧ x₁ + x₂ ≤ L₀ - 1 + t) =
        Finset.Ico (t - x₁) L₀ := by
      ext x₂
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    simp only [rowCard, hset, Nat.card_Ico]
    omega
  have hrow_ge : ∀ x₁ : ℕ, t ≤ x₁ → x₁ < L₀ → rowCard x₁ = L₀ + t - x₁ := by
    intro x₁ hx₁ hx₁L
    have hset : ((Finset.range L₀).filter fun x₂ => t ≤ x₁ + x₂ ∧ x₁ + x₂ ≤ L₀ - 1 + t) =
        Finset.range (L₀ + t - x₁) := by
      ext x₂
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp only [rowCard, hset, Finset.card_range]
  have hsplit : Finset.range L₀ = Finset.range t ∪ Finset.Ico t L₀ := by
    ext x₁; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range t) (Finset.Ico t L₀) := by
    rw [Finset.disjoint_left]
    intro x₁ h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hsum_rows
  have hpart1 : ((∑ x₁ ∈ Finset.range t, rowCard x₁ : ℕ) : ℤ) =
      (t : ℤ) * ((L₀ : ℤ) - (t : ℤ)) + ∑ x₁ ∈ Finset.range t, (x₁ : ℤ) := by
    have h1 : ∑ x₁ ∈ Finset.range t, rowCard x₁ = ∑ x₁ ∈ Finset.range t, (L₀ - t + x₁) :=
      Finset.sum_congr rfl fun x₁ hx₁ => hrow_lt x₁ (Finset.mem_range.mp hx₁)
    rw [h1, Nat.cast_sum]
    have hcast : ∀ x₁ ∈ Finset.range t, ((L₀ - t + x₁ : ℕ) : ℤ) = ((L₀ : ℤ) - (t : ℤ)) + (x₁ : ℤ) := by
      intro x₁ _
      omega
    rw [Finset.sum_congr rfl hcast, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have hpart2 : ((∑ x₁ ∈ Finset.Ico t L₀, rowCard x₁ : ℕ) : ℤ) =
      ((L₀ - t : ℕ) : ℤ) * (L₀ : ℤ) - ∑ u ∈ Finset.range (L₀ - t), (u : ℤ) := by
    have h1 : ∑ x₁ ∈ Finset.Ico t L₀, rowCard x₁ = ∑ x₁ ∈ Finset.Ico t L₀, (L₀ + t - x₁) :=
      Finset.sum_congr rfl fun x₁ hx₁ =>
        hrow_ge x₁ (Finset.mem_Ico.mp hx₁).1 (Finset.mem_Ico.mp hx₁).2
    have hbij : ∑ x₁ ∈ Finset.Ico t L₀, (L₀ + t - x₁) =
        ∑ u ∈ Finset.range (L₀ - t), (L₀ - u) := by
      refine Finset.sum_bij (fun x₁ _ => x₁ - t) ?_ ?_ ?_ ?_
      · intro x₁ hx₁; simp only [Finset.mem_Ico] at hx₁; simp only [Finset.mem_range]; omega
      · intro x₁ hx₁ x₂ hx₂ heq; dsimp only at heq; simp only [Finset.mem_Ico] at hx₁ hx₂; omega
      · intro u hu; simp only [Finset.mem_range] at hu
        exact ⟨u + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
      · intro x₁ hx₁; dsimp only; simp only [Finset.mem_Ico] at hx₁; omega
    rw [h1, hbij, Nat.cast_sum]
    have hcast : ∀ u ∈ Finset.range (L₀ - t), ((L₀ - u : ℕ) : ℤ) = (L₀ : ℤ) - (u : ℤ) := by
      intro u hu; simp only [Finset.mem_range] at hu; omega
    rw [Finset.sum_congr rfl hcast, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have hid1 : 2 * ∑ x₁ ∈ Finset.range t, (x₁ : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
    have h := Finset.sum_range_id_mul_two t
    have hz : ((∑ i ∈ Finset.range t, i) * 2 : ℤ) = ((t * (t - 1) : ℕ) : ℤ) := by exact_mod_cast h
    rw [Nat.cast_sum] at hz
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      push_cast at hz
      rw [ht1] at hz
      linarith
  have hid2 : 2 * ∑ u ∈ Finset.range (L₀ - t), (u : ℤ) =
      ((L₀ : ℤ) - (t : ℤ)) * ((L₀ : ℤ) - (t : ℤ) - 1) := by
    have h := Finset.sum_range_id_mul_two (L₀ - t)
    have hz : ((∑ i ∈ Finset.range (L₀ - t), i) * 2 : ℤ) =
        (((L₀ - t) * (L₀ - t - 1) : ℕ) : ℤ) := by exact_mod_cast h
    rw [Nat.cast_sum] at hz
    have hpos : 1 ≤ L₀ - t := by omega
    have hc1 : ((L₀ - t : ℕ) : ℤ) = (L₀ : ℤ) - (t : ℤ) := by omega
    have hc2 : ((L₀ - t - 1 : ℕ) : ℤ) = (L₀ : ℤ) - (t : ℤ) - 1 := by omega
    push_cast at hz
    rw [hc1, hc2] at hz
    linarith
  have hZ : ((L₀ ^ 2 : ℕ) : ℤ) ≤ ((2 * box3 L₀ (L₀ - 1 + t) : ℕ) : ℤ) := by
    have hboxZ : (box3 L₀ (L₀ - 1 + t) : ℤ) =
        ((t : ℤ) * ((L₀ : ℤ) - (t : ℤ)) + ∑ x₁ ∈ Finset.range t, (x₁ : ℤ)) +
        (((L₀ - t : ℕ) : ℤ) * (L₀ : ℤ) - ∑ u ∈ Finset.range (L₀ - t), (u : ℤ)) := by
      have hcast := congrArg (Nat.cast (R := ℤ)) hsum_rows
      rw [Nat.cast_add] at hcast
      rw [hcast, hpart1, hpart2]
    have hc1 : ((L₀ - t : ℕ) : ℤ) = (L₀ : ℤ) - (t : ℤ) := by omega
    have htZ : (0 : ℤ) ≤ (t : ℤ) := by positivity
    have hLtZ : (0 : ℤ) ≤ (L₀ : ℤ) - 1 - (t : ℤ) := by omega
    have hLZ : (2 : ℤ) ≤ (L₀ : ℤ) := by exact_mod_cast hL
    push_cast
    rw [hboxZ, hc1]
    nlinarith [hid1, hid2, mul_nonneg htZ hLtZ]
  exact_mod_cast hZ

-- Unnormalized 3-fold box vector in ℂ^M and its norm bounds.
def box3Vec (M L₀ : ℕ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun x : Fin M => (box3 L₀ x.val : ℂ)

theorem box3Vec_norm_sq_le (M L₀ : ℕ) (hM : 3 * L₀ ≤ M) :
    ‖box3Vec M L₀‖ ^ 2 ≤ (L₀ : ℝ) ^ 5 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ x : Fin M, ‖box3Vec M L₀ x‖ ^ 2 ≤ (L₀ : ℝ) ^ 2 * (box3 L₀ x.val : ℝ) := by
    intro x
    simp only [box3Vec, PiLp.toLp_apply, Complex.norm_natCast]
    have hle : (box3 L₀ x.val : ℝ) ≤ (L₀ : ℝ) ^ 2 := by exact_mod_cast box3_le_sq L₀ x.val
    nlinarith [show (0 : ℝ) ≤ (box3 L₀ x.val : ℝ) by positivity]
  calc
    ∑ x : Fin M, ‖box3Vec M L₀ x‖ ^ 2
      ≤ ∑ x : Fin M, (L₀ : ℝ) ^ 2 * (box3 L₀ x.val : ℝ) := Finset.sum_le_sum fun x _ => hterm x
    _ = (L₀ : ℝ) ^ 2 * ∑ x : Fin M, (box3 L₀ x.val : ℝ) := by rw [Finset.mul_sum]
    _ = (L₀ : ℝ) ^ 2 * ∑ x ∈ Finset.range M, (box3 L₀ x : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range (fun x => (box3 L₀ x : ℝ))]
    _ = (L₀ : ℝ) ^ 2 * (L₀ : ℝ) ^ 3 := by
        congr 1
        exact_mod_cast sum_box3_range L₀ M hM
    _ = (L₀ : ℝ) ^ 5 := by ring

theorem box3Vec_norm_sq_ge (M L₀ : ℕ) (hL : 2 ≤ L₀) (hM : 3 * L₀ ≤ M) :
    (1 / 4 : ℝ) * (L₀ : ℝ) ^ 5 ≤ ‖box3Vec M L₀‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  let S : Finset (Fin M) := Finset.univ.filter fun x : Fin M => L₀ - 1 ≤ x.val ∧ x.val < 2 * L₀ - 1
  have hcard : S.card = L₀ := by
    have hbij : S.card = (Finset.range L₀).card := by
      refine Finset.card_bij (fun x _ => x.val - (L₀ - 1)) ?_ ?_ ?_
      · intro x hx; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_range]; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp only at heq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact Fin.ext (by omega)
      · intro t ht; simp only [Finset.mem_range] at ht
        refine ⟨⟨L₀ - 1 + t, by omega⟩, ?_, by dsimp; omega⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    rw [hbij, Finset.card_range]
  have hlower : ∑ x ∈ S, ‖box3Vec M L₀ x‖ ^ 2 ≤ ∑ x : Fin M, ‖box3Vec M L₀ x‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have hterm : ∀ x ∈ S, (1 / 4 : ℝ) * (L₀ : ℝ) ^ 4 ≤ ‖box3Vec M L₀ x‖ ^ 2 := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [box3Vec, PiLp.toLp_apply, Complex.norm_natCast]
    have hlow := box3_middle_lower L₀ hL (x.val - (L₀ - 1)) (by omega)
    rw [show L₀ - 1 + (x.val - (L₀ - 1)) = x.val by omega] at hlow
    have hR : (L₀ : ℝ) ^ 2 ≤ 2 * (box3 L₀ x.val : ℝ) := by exact_mod_cast hlow
    nlinarith [show (0 : ℝ) ≤ (box3 L₀ x.val : ℝ) by positivity]
  calc
    (1 / 4 : ℝ) * (L₀ : ℝ) ^ 5 = (S.card : ℝ) * ((1 / 4 : ℝ) * (L₀ : ℝ) ^ 4) := by
      rw [hcard]; ring
    _ = ∑ _x ∈ S, ((1 / 4 : ℝ) * (L₀ : ℝ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, ‖box3Vec M L₀ x‖ ^ 2 := Finset.sum_le_sum hterm
    _ ≤ ∑ x : Fin M, ‖box3Vec M L₀ x‖ ^ 2 := hlower

theorem box3Vec_norm_bounds (M L₀ : ℕ) (hL : 2 ≤ L₀) (hM : 3 * L₀ ≤ M) :
    (1 / 2 : ℝ) * (L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) ≤ ‖box3Vec M L₀‖ ∧
      ‖box3Vec M L₀‖ ≤ (L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) := by
  have hL0 : (0 : ℝ) ≤ (L₀ : ℝ) := by positivity
  have hge := box3Vec_norm_sq_ge M L₀ hL hM
  have hle := box3Vec_norm_sq_le M L₀ hM
  have hsq1 : ((1 / 2 : ℝ) * (L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ)) ^ 2 = (1 / 4 : ℝ) * (L₀ : ℝ) ^ 5 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hL0]; ring
  have hsq2 : ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ)) ^ 2 = (L₀ : ℝ) ^ 5 := by
    rw [mul_pow, Real.sq_sqrt hL0]; ring
  have hpos1 : 0 ≤ (1 / 2 : ℝ) * (L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) := by positivity
  have hpos2 : 0 ≤ (L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) := by positivity
  constructor
  · nlinarith [norm_nonneg (box3Vec M L₀), hpos1, hsq1, hge]
  · nlinarith [norm_nonneg (box3Vec M L₀), hpos2, hsq2, hle]

theorem box3Vec_norm_pos (M L₀ : ℕ) (hL : 2 ≤ L₀) (hM : 3 * L₀ ≤ M) :
    0 < ‖box3Vec M L₀‖ := by
  have h := (box3Vec_norm_bounds M L₀ hL hM).1
  have hLpos : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < (1 / 2 : ℝ) * (L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) := by positivity
  linarith

-- DFT of box3Vec equals (1/√M) * (∑_{x < L₀} exp(-2πi q x / M))^3.
theorem dft_box3Vec (M L₀ : ℕ) [NeZero M] (hM : 3 * L₀ ≤ M) (q : Fin M) :
    dft M (box3Vec M L₀) q =
      ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
        (∑ x ∈ Finset.range L₀,
          Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x : ℂ) / (M : ℂ))))) ^ 3 := by
  rw [dft_apply]
  congr 1
  let e : ℕ → ℂ := fun x =>
    Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x : ℂ) / (M : ℂ))))
  have he_add : ∀ a b : ℕ, e a * e b = e (a + b) := by
    intro a b
    simp only [e, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hpow3 :
      (∑ x ∈ Finset.range L₀, e x) ^ 3 =
        ∑ t ∈ Finset.range L₀ ×ˢ Finset.range L₀ ×ˢ Finset.range L₀,
          e (t.1 + t.2.1 + t.2.2) := by
    rw [pow_succ, pow_succ, pow_one]
    conv_rhs => rw [Finset.sum_product]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    conv_rhs => rw [Finset.sum_product]
    rw [Finset.mul_sum (a := e x₁), Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [he_add, he_add]
  have hmaps : ∀ t ∈ Finset.range L₀ ×ˢ Finset.range L₀ ×ˢ Finset.range L₀,
      t.1 + t.2.1 + t.2.2 ∈ Finset.range M := by
    intro t ht
    simp only [Finset.mem_product, Finset.mem_range] at ht ⊢
    omega
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.range L₀ ×ˢ Finset.range L₀ ×ˢ Finset.range L₀)
    (t := Finset.range M) (g := fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2)
    hmaps (fun t => e (t.1 + t.2.1 + t.2.2))
  have hsum_eq :
      ∑ x ∈ Finset.range M,
          ∑ t ∈ (Finset.range L₀ ×ˢ Finset.range L₀ ×ˢ Finset.range L₀).filter
            (fun t => t.1 + t.2.1 + t.2.2 = x), e (t.1 + t.2.1 + t.2.2) =
        ∑ x ∈ Finset.range M, (box3 L₀ x : ℂ) * e x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcon :
        ∑ t ∈ (Finset.range L₀ ×ˢ Finset.range L₀ ×ˢ Finset.range L₀).filter
          (fun t => t.1 + t.2.1 + t.2.2 = x), e (t.1 + t.2.1 + t.2.2) =
        ∑ _t ∈ (Finset.range L₀ ×ˢ Finset.range L₀ ×ˢ Finset.range L₀).filter
          (fun t => t.1 + t.2.1 + t.2.2 = x), e x :=
      Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    rw [hcon, Finset.sum_const, nsmul_eq_mul, box3]
  change ∑ x : Fin M, (box3 L₀ x.val : ℂ) * e x.val = (∑ x ∈ Finset.range L₀, e x) ^ 3
  rw [hpow3, ← hfib, hsum_eq, Fin.sum_univ_eq_sum_range (fun x => (box3 L₀ x : ℂ) * e x)]

-- S0_op ^ k = shiftLeftOp M (M - k) for k ≤ M.
theorem S0_op_pow_eq_shiftLeftOp (M : ℕ) [NeZero M] (k : ℕ) (hk : k ≤ M) :
    (S0_op M) ^ k = shiftLeftOp M (M - k) := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply (dft M).injective
  ext q
  rw [S0_op_eq_multOp, multOp_pow, dft_multOp, dft_shiftLeftOp]
  congr 1
  rw [← Complex.exp_nat_mul]
  have hM := NeZero.pos M
  have hmod : (-(q.val : ℤ) * (k : ℤ)) ≡ (q.val : ℤ) * ((M - k : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
    have hMk : ((M - k : ℕ) : ℤ) = (M : ℤ) - (k : ℤ) := by omega
    rw [hMk]
    exact Int.modEq_iff_dvd.mpr ⟨(q.val : ℤ), by ring⟩
  have hexp := cexp_I_two_pi_div_eq_of_modEq hM hmod
  convert hexp using 2
  · simp only [freq, Complex.ofReal_div, Complex.ofReal_natCast, Int.cast_mul, Int.cast_neg,
      Int.cast_natCast]
    ring
  · simp only [Int.cast_mul, Int.cast_natCast]
    ring

-- Normalized shifted 3-fold box wave packet v₀ ∈ ℂ^M.
def wavePacket (M L₀ x₀ : ℕ) [NeZero M] : EuclideanSpace ℂ (Fin M) :=
  ((‖box3Vec M L₀‖⁻¹ : ℝ) : ℂ) • ((S0_op M) ^ x₀) (box3Vec M L₀)

theorem norm_S0_op_pow (M : ℕ) [NeZero M] (k : ℕ) (v : EuclideanSpace ℂ (Fin M)) :
    ‖((S0_op M) ^ k) v‖ = ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change ‖shiftLeftOp M (M - 1) (((S0_op M) ^ k) v)‖ = ‖v‖
    rw [norm_shiftLeftOp, ih]

-- Lemma 5(1): Unit norm and support of v₀.
theorem wavePacket_norm (M L₀ x₀ : ℕ) [NeZero M] (hL : 2 ≤ L₀) (hM : 3 * L₀ ≤ M) :
    ‖wavePacket M L₀ x₀‖ = 1 := by
  unfold wavePacket
  rw [norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    norm_S0_op_pow, inv_mul_cancel₀ (box3Vec_norm_pos M L₀ hL hM).ne']

theorem wavePacket_apply_of_le (M L₀ x₀ : ℕ) [NeZero M] (x : Fin M) (hx : x₀ ≤ x.val) :
    wavePacket M L₀ x₀ x = ((‖box3Vec M L₀‖⁻¹ : ℝ) : ℂ) * (box3 L₀ (x.val - x₀) : ℂ) := by
  unfold wavePacket
  rw [PiLp.smul_apply, smul_eq_mul, S0_op_pow_apply_of_le M (box3Vec M L₀) x₀ x hx]
  rfl

theorem wavePacket_eq_zero_of_outside (M L₀ x₀ : ℕ) [NeZero M] (hL : 1 ≤ L₀)
    (hx0 : x₀ + 3 * L₀ ≤ M) (x : Fin M)
    (hout : x.val < x₀ ∨ x₀ + 3 * L₀ - 2 ≤ x.val) :
    wavePacket M L₀ x₀ x = 0 := by
  unfold wavePacket
  rw [PiLp.smul_apply, smul_eq_mul, S0_op_pow_eq_shiftLeftOp M x₀ (by omega), shiftLeftOp_apply]
  change ((‖box3Vec M L₀‖⁻¹ : ℝ) : ℂ) * (box3 L₀ ((x.val + (M - x₀)) % M) : ℂ) = 0
  have hzero : box3 L₀ ((x.val + (M - x₀)) % M) = 0 := by
    apply box3_eq_zero_of_ge L₀ hL
    rcases hout with hlt | hge
    · have hmod : (x.val + (M - x₀)) % M = x.val + (M - x₀) := Nat.mod_eq_of_lt (by omega)
      omega
    · have hsum : x.val + (M - x₀) = (x.val - x₀) + M := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hzero, Nat.cast_zero, mul_zero]

-- Lemma 5(2): Flat middle-third lower bound on v₀.
theorem wavePacket_middle_lower (M L₀ x₀ : ℕ) [NeZero M] (hL : 2 ≤ L₀)
    (hx0 : x₀ + 3 * L₀ ≤ M) (x : Fin M)
    (hx1 : x₀ + L₀ - 1 ≤ x.val) (hx2 : x.val ≤ x₀ + 2 * L₀ - 2) :
    1 / (2 * Real.sqrt (L₀ : ℝ)) ≤ (wavePacket M L₀ x₀ x).re ∧
      (wavePacket M L₀ x₀ x).im = 0 ∧
      1 / (2 * Real.sqrt (L₀ : ℝ)) ≤ ‖wavePacket M L₀ x₀ x‖ := by
  rw [wavePacket_apply_of_le M L₀ x₀ x (by omega)]
  have hre : (((‖box3Vec M L₀‖⁻¹ : ℝ) : ℂ) * (box3 L₀ (x.val - x₀) : ℂ)).re =
      ‖box3Vec M L₀‖⁻¹ * (box3 L₀ (x.val - x₀) : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have him : (((‖box3Vec M L₀‖⁻¹ : ℝ) : ℂ) * (box3 L₀ (x.val - x₀) : ℂ)).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hnorm_pos := box3Vec_norm_pos M L₀ hL (by omega)
  have hnorm_le := (box3Vec_norm_bounds M L₀ hL (by omega)).2
  have hlow := box3_middle_lower L₀ hL (x.val - x₀ - (L₀ - 1)) (by omega)
  rw [show L₀ - 1 + (x.val - x₀ - (L₀ - 1)) = x.val - x₀ by omega] at hlow
  have hlowR : (L₀ : ℝ) ^ 2 / 2 ≤ (box3 L₀ (x.val - x₀) : ℝ) := by
    have : (L₀ : ℝ) ^ 2 ≤ 2 * (box3 L₀ (x.val - x₀) : ℝ) := by exact_mod_cast hlow
    linarith
  have hLpos : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hge : 1 / (2 * Real.sqrt (L₀ : ℝ)) ≤ ‖box3Vec M L₀‖⁻¹ * (box3 L₀ (x.val - x₀) : ℝ) := by
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) hnorm_pos]
    have h1 : (L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) ≤ 2 * Real.sqrt (L₀ : ℝ) * ((L₀ : ℝ) ^ 2 / 2) := by
      ring_nf; rfl
    have h2 : 2 * Real.sqrt (L₀ : ℝ) * ((L₀ : ℝ) ^ 2 / 2) ≤
        2 * Real.sqrt (L₀ : ℝ) * (box3 L₀ (x.val - x₀) : ℝ) := by gcongr
    linarith
  refine ⟨by rw [hre]; exact hge, him, ?_⟩
  calc
    1 / (2 * Real.sqrt (L₀ : ℝ)) ≤ (((‖box3Vec M L₀‖⁻¹ : ℝ) : ℂ) * (box3 L₀ (x.val - x₀) : ℂ)).re := by
      rw [hre]; exact hge
    _ ≤ ‖((‖box3Vec M L₀‖⁻¹ : ℝ) : ℂ) * (box3 L₀ (x.val - x₀) : ℂ)‖ := Complex.re_le_norm _

-- Lemma 5(3): Frequency decay of v₀.
theorem wavePacket_dft_bound (M L₀ x₀ : ℕ) [NeZero M] (hL : 2 ≤ L₀) (hM : 3 * L₀ ≤ M)
    (q : Fin M) (hq : 1 ≤ q.val) :
    ‖dft M (wavePacket M L₀ x₀) q‖ ≤
      (2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) *
        min ((L₀ : ℝ) ^ 3) (1 / (8 * (min (freq M q) (1 - freq M q)) ^ 3)) := by
  have hnorm_dft : ‖dft M (wavePacket M L₀ x₀) q‖ =
      ‖box3Vec M L₀‖⁻¹ * ‖dft M (box3Vec M L₀) q‖ := by
    unfold wavePacket
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, S0_op_eq_multOp, multOp_pow, dft_multOp,
      norm_mul, norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      norm_pow]
    have hunit : ‖Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (freq M q : ℂ))))‖ = 1 := by
      have harg : -(Complex.I * (2 * (Real.pi : ℂ) * (freq M q : ℂ))) =
          ((-(2 * Real.pi * freq M q) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_pow, one_mul]
  rw [hnorm_dft, dft_box3Vec M L₀ hM q, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow]
  set w : ℂ := Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (freq M q : ℂ))))
  have hsum_w :
      ∑ x ∈ Finset.range L₀,
          Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x : ℂ) / (M : ℂ)))) =
        ∑ x ∈ Finset.range L₀, w ^ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [w, freq, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hsum_w]
  have hbound1 : ‖∑ x ∈ Finset.range L₀, w ^ x‖ ≤ (L₀ : ℝ) := by
    calc
      ‖∑ x ∈ Finset.range L₀, w ^ x‖
        ≤ ∑ x ∈ Finset.range L₀, ‖w ^ x‖ := norm_sum_le _ _
      _ = ∑ _x ∈ Finset.range L₀, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [norm_pow]
          have hunit : ‖w‖ = 1 := by
            have harg : -(Complex.I * (2 * (Real.pi : ℂ) * (freq M q : ℂ))) =
                ((-(2 * Real.pi * freq M q) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            simp only [w, harg, Complex.norm_exp_ofReal_mul_I]
          rw [hunit, one_pow]
      _ = (L₀ : ℝ) := by simp
  have hp0 : 0 < freq M q := by
    unfold freq
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have hqpos : (0 : ℝ) < (q.val : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hp1 : freq M q < 1 := freq_lt_one q
  have hptilde_pos : 0 < min (freq M q) (1 - freq M q) := lt_min hp0 (by linarith)
  have hsin_lower : 2 * min (freq M q) (1 - freq M q) ≤ Real.sin (Real.pi * freq M q) :=
    two_mul_min_le_sin_pi_mul hp0.le hp1.le
  have hsin_pos : 0 < Real.sin (Real.pi * freq M q) := by linarith
  have hw_sub : ‖w - 1‖ = 2 * Real.sin (Real.pi * freq M q) := by
    have harg : -(Complex.I * (2 * (Real.pi : ℂ) * (freq M q : ℂ))) =
        -(Complex.I * ((2 * Real.pi * freq M q : ℝ) : ℂ)) := by push_cast; ring
    simp only [w, harg, norm_cexp_neg_I_mul_sub_one]
    have hdiv : 2 * Real.pi * freq M q / 2 = Real.pi * freq M q := by ring
    rw [hdiv, abs_of_pos hsin_pos]
  have hw_ne : w ≠ 1 := by
    intro h1
    rw [h1, sub_self, norm_zero] at hw_sub
    linarith
  have hbound2 : ‖∑ x ∈ Finset.range L₀, w ^ x‖ ≤ 1 / (2 * min (freq M q) (1 - freq M q)) := by
    have hgeom := geom_sum_mul w L₀
    have hmul : ‖∑ x ∈ Finset.range L₀, w ^ x‖ * ‖w - 1‖ = ‖w ^ L₀ - 1‖ := by
      rw [← norm_mul, hgeom]
    have hnum : ‖w ^ L₀ - 1‖ ≤ 2 := by
      have hunit : ‖w‖ = 1 := by
        have harg : -(Complex.I * (2 * (Real.pi : ℂ) * (freq M q : ℂ))) =
            ((-(2 * Real.pi * freq M q) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        simp only [w, harg, Complex.norm_exp_ofReal_mul_I]
      calc
        ‖w ^ L₀ - 1‖ ≤ ‖w ^ L₀‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, hunit, one_pow, norm_one]
        _ = 2 := by norm_num
    rw [hw_sub] at hmul
    rw [le_div_iff₀ (by positivity)]
    have h4 : 4 * min (freq M q) (1 - freq M q) ≤ 2 * Real.sin (Real.pi * freq M q) := by linarith
    have hmul2 : ‖∑ x ∈ Finset.range L₀, w ^ x‖ * (4 * min (freq M q) (1 - freq M q)) ≤ 2 := by
      calc
        ‖∑ x ∈ Finset.range L₀, w ^ x‖ * (4 * min (freq M q) (1 - freq M q))
          ≤ ‖∑ x ∈ Finset.range L₀, w ^ x‖ * (2 * Real.sin (Real.pi * freq M q)) := by gcongr
        _ = ‖w ^ L₀ - 1‖ := hmul
        _ ≤ 2 := hnum
    linarith
  have hcube : ‖∑ x ∈ Finset.range L₀, w ^ x‖ ^ 3 ≤
      min ((L₀ : ℝ) ^ 3) (1 / (8 * (min (freq M q) (1 - freq M q)) ^ 3)) := by
    refine le_min ?_ ?_
    · exact pow_le_pow_left₀ (norm_nonneg _) hbound1 3
    · have h := pow_le_pow_left₀ (norm_nonneg _) hbound2 3
      have hr : (1 / (2 * min (freq M q) (1 - freq M q))) ^ 3 =
          1 / (8 * (min (freq M q) (1 - freq M q)) ^ 3) := by ring
      linarith
  have hnorm_ge := (box3Vec_norm_bounds M L₀ hL hM).1
  have hnorm_pos := box3Vec_norm_pos M L₀ hL hM
  have hLpos : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hinv_le : ‖box3Vec M L₀‖⁻¹ ≤ 2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ)) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hnorm_pos (by positivity)]
    linarith
  have hpref : ‖box3Vec M L₀‖⁻¹ * (Real.sqrt (M : ℝ))⁻¹ ≤
      2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ)) := by
    calc
      ‖box3Vec M L₀‖⁻¹ * (Real.sqrt (M : ℝ))⁻¹
        ≤ (2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ))) * (Real.sqrt (M : ℝ))⁻¹ := by gcongr
      _ = 2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ)) := by
          field_simp [hLpos.ne', hMpos.ne']
  calc
    ‖box3Vec M L₀‖⁻¹ * ((Real.sqrt (M : ℝ))⁻¹ * ‖∑ x ∈ Finset.range L₀, w ^ x‖ ^ 3)
      = (‖box3Vec M L₀‖⁻¹ * (Real.sqrt (M : ℝ))⁻¹) * ‖∑ x ∈ Finset.range L₀, w ^ x‖ ^ 3 := by ring
    _ ≤ (2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) *
        min ((L₀ : ℝ) ^ 3) (1 / (8 * (min (freq M q) (1 - freq M q)) ^ 3)) :=
        mul_le_mul hpref hcube (pow_nonneg (norm_nonneg _) 3) (by positivity)

-- Lemma 5(4): L^∞ shift approximation ‖S^m v₀ - S₀^m v₀‖_∞ < 1 / (4 √L₀).
private lemma proxy_linf_low_sum (R L₀ M Q : ℕ) (hL : 1 ≤ L₀) (hM : 1 ≤ M)
    (hQ4 : 4 ≤ Q) (hQle_nat : Q * (2 * L₀) ≤ M) :
    (1 / Real.sqrt (M : ℝ)) *
      (2 * ∑ q ∈ Finset.Icc 1 Q,
        (2 * Real.pi ^ 2 * (R : ℝ) * ((q : ℝ) / (M : ℝ))) *
          ((2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) *
            min ((L₀ : ℝ) ^ 3) (1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3)))) ≤
      (5 * Real.pi ^ 2 / 4) * ((R : ℝ) / ((L₀ : ℝ) * Real.sqrt (L₀ : ℝ))) := by
  have hLpos : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqL : Real.sqrt (L₀ : ℝ) ^ 2 = (L₀ : ℝ) := Real.sq_sqrt hLpos.le
  have hsqM : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
  have hterm : ∀ q ∈ Finset.Icc 1 Q,
      (1 / Real.sqrt (M : ℝ)) * (2 * ((2 * Real.pi ^ 2 * (R : ℝ) * ((q : ℝ) / (M : ℝ))) *
          ((2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) *
            min ((L₀ : ℝ) ^ 3) (1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3))))) ≤
        (8 * Real.pi ^ 2 * (R : ℝ) * Real.sqrt (L₀ : ℝ) / (M : ℝ) ^ 2) * (q : ℝ) := by
    intro q _
    have hmin : min ((L₀ : ℝ) ^ 3) (1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3)) ≤ (L₀ : ℝ) ^ 3 :=
      min_le_left _ _
    have h1 : (1 / Real.sqrt (M : ℝ)) * (2 * ((2 * Real.pi ^ 2 * (R : ℝ) * ((q : ℝ) / (M : ℝ))) *
          ((2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) *
            min ((L₀ : ℝ) ^ 3) (1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3))))) ≤
        (1 / Real.sqrt (M : ℝ)) * (2 * ((2 * Real.pi ^ 2 * (R : ℝ) * ((q : ℝ) / (M : ℝ))) *
          ((2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) * (L₀ : ℝ) ^ 3))) := by
      gcongr
    have h2 : (1 / Real.sqrt (M : ℝ)) * (2 * ((2 * Real.pi ^ 2 * (R : ℝ) * ((q : ℝ) / (M : ℝ))) *
          ((2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) * (L₀ : ℝ) ^ 3))) =
        (8 * Real.pi ^ 2 * (R : ℝ) * Real.sqrt (L₀ : ℝ) / (M : ℝ) ^ 2) * (q : ℝ) := by
      field_simp [hLpos.ne', hMpos.ne', (Real.sqrt_pos.mpr hLpos).ne',
        (Real.sqrt_pos.mpr hMpos).ne']
      rw [hsqL, hsqM]
      ring
    linarith
  have hsumQ : ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) = (Q : ℝ) * ((Q : ℝ) + 1) / 2 := by
    have hIcc : Finset.Icc 1 Q = (Finset.range (Q + 1)).erase 0 := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
    rw [hIcc, Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega)), Nat.cast_zero, sub_zero]
    have h2 := Finset.sum_range_id_mul_two (Q + 1)
    have hR2 : (∑ i ∈ Finset.range (Q + 1), (i : ℝ)) * 2 = ((Q + 1 : ℕ) : ℝ) * (Q : ℝ) := by
      have h' : ((∑ i ∈ Finset.range (Q + 1), i) * 2 : ℝ) = (((Q + 1) * Q : ℕ) : ℝ) := by
        exact_mod_cast h2
      simpa [Nat.cast_sum] using h'
    push_cast at hR2
    linarith
  have hQ54 : (Q : ℝ) + 1 ≤ (5 / 4 : ℝ) * (Q : ℝ) := by
    have : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ4
    linarith
  have hQle : (Q : ℝ) ≤ (M : ℝ) / (2 * (L₀ : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hQle_nat
  have hsum_le :
      (1 / Real.sqrt (M : ℝ)) *
        (2 * ∑ q ∈ Finset.Icc 1 Q,
          (2 * Real.pi ^ 2 * (R : ℝ) * ((q : ℝ) / (M : ℝ))) *
            ((2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) *
              min ((L₀ : ℝ) ^ 3) (1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3)))) ≤
        (8 * Real.pi ^ 2 * (R : ℝ) * Real.sqrt (L₀ : ℝ) / (M : ℝ) ^ 2) *
          ((Q : ℝ) * ((Q : ℝ) + 1) / 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← hsumQ, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hstep1 :
      (8 * Real.pi ^ 2 * (R : ℝ) * Real.sqrt (L₀ : ℝ) / (M : ℝ) ^ 2) *
          ((Q : ℝ) * ((Q : ℝ) + 1) / 2) ≤
        (5 * Real.pi ^ 2 * (R : ℝ) * Real.sqrt (L₀ : ℝ) / (M : ℝ) ^ 2) * (Q : ℝ) ^ 2 := by
    have hcoeff : 0 ≤ 8 * Real.pi ^ 2 * (R : ℝ) * Real.sqrt (L₀ : ℝ) / (M : ℝ) ^ 2 := by positivity
    have hq : (Q : ℝ) * ((Q : ℝ) + 1) / 2 ≤ (Q : ℝ) * ((5 / 4 : ℝ) * (Q : ℝ)) / 2 := by gcongr
    have hm := mul_le_mul_of_nonneg_left hq hcoeff
    have heq : (8 * Real.pi ^ 2 * (R : ℝ) * Real.sqrt (L₀ : ℝ) / (M : ℝ) ^ 2) *
          ((Q : ℝ) * ((5 / 4 : ℝ) * (Q : ℝ)) / 2) =
        (5 * Real.pi ^ 2 * (R : ℝ) * Real.sqrt (L₀ : ℝ) / (M : ℝ) ^ 2) * (Q : ℝ) ^ 2 := by ring
    linarith
  have hstep2 :
      (5 * Real.pi ^ 2 * (R : ℝ) * Real.sqrt (L₀ : ℝ) / (M : ℝ) ^ 2) * (Q : ℝ) ^ 2 ≤
        (5 * Real.pi ^ 2 / 4) * ((R : ℝ) / ((L₀ : ℝ) * Real.sqrt (L₀ : ℝ))) := by
    have hq2 : (Q : ℝ) ^ 2 ≤ ((M : ℝ) / (2 * (L₀ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hQle 2
    have hcoeff : 0 ≤ 5 * Real.pi ^ 2 * (R : ℝ) * Real.sqrt (L₀ : ℝ) / (M : ℝ) ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hq2 hcoeff
    have heq : (5 * Real.pi ^ 2 * (R : ℝ) * Real.sqrt (L₀ : ℝ) / (M : ℝ) ^ 2) *
          ((M : ℝ) / (2 * (L₀ : ℝ))) ^ 2 =
        (5 * Real.pi ^ 2 / 4) * ((R : ℝ) / ((L₀ : ℝ) * Real.sqrt (L₀ : ℝ))) := by
      field_simp [hLpos.ne', hMpos.ne', (Real.sqrt_pos.mpr hLpos).ne']
      rw [hsqL]
      ring
    linarith
  linarith

private lemma proxy_linf_high_sum (R L₀ M Q : ℕ) (hL : 1 ≤ L₀) (hM : 1 ≤ M)
    (hQ4 : 4 ≤ Q) (hMlt : M < (Q + 1) * (2 * L₀)) :
    (1 / Real.sqrt (M : ℝ)) *
      (2 * ∑ q ∈ Finset.Icc (Q + 1) (M / 2),
        (2 * Real.pi ^ 2 * (R : ℝ) * ((q : ℝ) / (M : ℝ))) *
          ((2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) *
            min ((L₀ : ℝ) ^ 3) (1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3)))) ≤
      (5 * Real.pi ^ 2 / 2) * ((R : ℝ) / ((L₀ : ℝ) * Real.sqrt (L₀ : ℝ))) := by
  have hLpos : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqM : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
  have hterm : ∀ q ∈ Finset.Icc (Q + 1) (M / 2),
      (1 / Real.sqrt (M : ℝ)) * (2 * ((2 * Real.pi ^ 2 * (R : ℝ) * ((q : ℝ) / (M : ℝ))) *
          ((2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) *
            min ((L₀ : ℝ) ^ 3) (1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3))))) ≤
        (Real.pi ^ 2 * (R : ℝ) * (M : ℝ) / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ))) * (1 / (q : ℝ) ^ 2) := by
    intro q hq
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by
      have := (Finset.mem_Icc.mp hq).1; omega)
    have hmin : min ((L₀ : ℝ) ^ 3) (1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3)) ≤
        1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3) := min_le_right _ _
    have h1 : (1 / Real.sqrt (M : ℝ)) * (2 * ((2 * Real.pi ^ 2 * (R : ℝ) * ((q : ℝ) / (M : ℝ))) *
          ((2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) *
            min ((L₀ : ℝ) ^ 3) (1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3))))) ≤
        (1 / Real.sqrt (M : ℝ)) * (2 * ((2 * Real.pi ^ 2 * (R : ℝ) * ((q : ℝ) / (M : ℝ))) *
          ((2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) *
            (1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3))))) := by gcongr
    have h2 : (1 / Real.sqrt (M : ℝ)) * (2 * ((2 * Real.pi ^ 2 * (R : ℝ) * ((q : ℝ) / (M : ℝ))) *
          ((2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) *
            (1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3))))) =
        (Real.pi ^ 2 * (R : ℝ) * (M : ℝ) / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ))) * (1 / (q : ℝ) ^ 2) := by
      field_simp [hLpos.ne', hMpos.ne', hqpos.ne', (Real.sqrt_pos.mpr hLpos).ne',
        (Real.sqrt_pos.mpr hMpos).ne']
      rw [hsqM]
      ring
    linarith
  have hinvQ : 1 / (Q : ℝ) ≤ 5 * (L₀ : ℝ) / (2 * (M : ℝ)) := by
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgtR : (M : ℝ) < ((Q : ℝ) + 1) * (2 * (L₀ : ℝ)) := by exact_mod_cast hMlt
    have hQ54 : (Q : ℝ) + 1 ≤ (5 / 4 : ℝ) * (Q : ℝ) := by
      have : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ4
      linarith
    rw [div_le_div_iff₀ hQpos (by positivity)]
    nlinarith
  have hsum_le :
      (1 / Real.sqrt (M : ℝ)) *
        (2 * ∑ q ∈ Finset.Icc (Q + 1) (M / 2),
          (2 * Real.pi ^ 2 * (R : ℝ) * ((q : ℝ) / (M : ℝ))) *
            ((2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) *
              min ((L₀ : ℝ) ^ 3) (1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3)))) ≤
        (Real.pi ^ 2 * (R : ℝ) * (M : ℝ) / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ))) *
          ∑ q ∈ Finset.Icc (Q + 1) (M / 2), (1 / (q : ℝ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hcoeff : 0 ≤ Real.pi ^ 2 * (R : ℝ) * (M : ℝ) / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ)) := by
    positivity
  have htail : ∑ q ∈ Finset.Icc (Q + 1) (M / 2), (1 / (q : ℝ) ^ 2) ≤ 5 * (L₀ : ℝ) / (2 * (M : ℝ)) :=
    (sum_inv_sq_Icc_le Q (M / 2) (by omega)).trans hinvQ
  have hm := mul_le_mul_of_nonneg_left htail hcoeff
  have heq : (Real.pi ^ 2 * (R : ℝ) * (M : ℝ) / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ))) *
        (5 * (L₀ : ℝ) / (2 * (M : ℝ))) =
      (5 * Real.pi ^ 2 / 2) * ((R : ℝ) / ((L₀ : ℝ) * Real.sqrt (L₀ : ℝ))) := by
    field_simp [hLpos.ne', hMpos.ne', (Real.sqrt_pos.mpr hLpos).ne']
  linarith

theorem proxy_linf_error (R K m L₀ M x₀ : ℕ) [NeZero M]
    (hR : 1 ≤ R) (hK : 1 ≤ K) (hm : m = R * K) (hL0 : L₀ = 152 * R)
    (hM : 8 * L₀ ≤ M) (x : Fin M) :
    ‖(((S_op K M) ^ m) (wavePacket M L₀ x₀) - ((S0_op M) ^ m) (wavePacket M L₀ x₀)) x‖ <
      1 / (4 * Real.sqrt (L₀ : ℝ)) := by
  have hL2 : 2 ≤ L₀ := by omega
  have hM3 : 3 * L₀ ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hLpos : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep1 := norm_coord_le_sum_dft M
    (((S_op K M) ^ m) (wavePacket M L₀ x₀) - ((S0_op M) ^ m) (wavePacket M L₀ x₀)) x
  let g : ℕ → ℝ := fun q =>
    (2 * Real.pi ^ 2 * (R : ℝ) * ((q : ℝ) / (M : ℝ))) *
      ((2 / ((L₀ : ℝ) ^ 2 * Real.sqrt (L₀ : ℝ) * Real.sqrt (M : ℝ))) *
        min ((L₀ : ℝ) ^ 3) (1 / (8 * ((q : ℝ) / (M : ℝ)) ^ 3)))
  have hterm_zero :
      ‖dft M (((S_op K M) ^ m) (wavePacket M L₀ x₀) -
          ((S0_op M) ^ m) (wavePacket M L₀ x₀)) 0‖ = 0 := by
    rw [map_sub, PiLp.sub_apply, S_op, S0_op_eq_multOp, multOp_pow, multOp_pow,
      dft_multOp, dft_multOp]
    have hfreq0 : freq M 0 = 0 := by simp [freq]
    simp [hfreq0, lam, stepLam]
  have hterm_pos : ∀ q : Fin M, 1 ≤ q.val →
      ‖dft M (((S_op K M) ^ m) (wavePacket M L₀ x₀) -
          ((S0_op M) ^ m) (wavePacket M L₀ x₀)) q‖ ≤ g (min q.val (M - q.val)) := by
    intro q hq
    rw [map_sub, PiLp.sub_apply, S_op, S0_op_eq_multOp, multOp_pow, multOp_pow,
      dft_multOp, dft_multOp, ← sub_mul, norm_mul]
    have hphase : (Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (freq M q : ℂ))))) ^ m =
        Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) * (freq M q : ℂ)))) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hphase]
    have hmul1 := norm_lam_pow_sub_cexp_le K m hK (freq_nonneg M q) (freq_le_one q)
    have hRrat : (m : ℝ) / (K : ℝ) = (R : ℝ) := by
      rw [hm]; push_cast; field_simp [hKpos.ne']
    rw [hRrat] at hmul1
    have hptilde : min (freq M q) (1 - freq M q) = ((min q.val (M - q.val) : ℕ) : ℝ) / (M : ℝ) := by
      unfold freq
      have h1 : 1 - (q.val : ℝ) / (M : ℝ) = ((M - q.val : ℕ) : ℝ) / (M : ℝ) := by
        have hqlt : q.val ≤ M := le_of_lt q.isLt
        rw [Nat.cast_sub hqlt, sub_div, div_self hMpos.ne']
      rw [h1, Nat.cast_min, min_div_div_right hMpos.le]
    have hpq_le : freq M q * (1 - freq M q) ≤ ((min q.val (M - q.val) : ℕ) : ℝ) / (M : ℝ) := by
      rw [← hptilde]
      have hp0 := freq_nonneg M q
      have hp1 := freq_le_one q
      rcases le_total (freq M q) (1 - freq M q) with hle | hle
      · rw [min_eq_left hle]; nlinarith
      · rw [min_eq_right hle]; nlinarith
    have hmul1' : ‖lam K (freq M q) ^ m -
        Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) * (freq M q : ℂ))))‖ ≤
        2 * Real.pi ^ 2 * (R : ℝ) * (((min q.val (M - q.val) : ℕ) : ℝ) / (M : ℝ)) := by
      have : 2 * Real.pi ^ 2 * (R : ℝ) * (freq M q * (1 - freq M q)) ≤
          2 * Real.pi ^ 2 * (R : ℝ) * (((min q.val (M - q.val) : ℕ) : ℝ) / (M : ℝ)) := by gcongr
      linarith
    have hmul2 := wavePacket_dft_bound M L₀ x₀ hL2 hM3 q hq
    rw [hptilde] at hmul2
    exact mul_le_mul hmul1' hmul2 (norm_nonneg _) (by positivity)
  have hsym_sum :
      ∑ q : Fin M,
          ‖dft M (((S_op K M) ^ m) (wavePacket M L₀ x₀) -
              ((S0_op M) ^ m) (wavePacket M L₀ x₀)) q‖ ≤
        2 * ∑ q ∈ Finset.Icc 1 (M / 2), g q := by
    have h1 : ∑ q : Fin M,
        ‖dft M (((S_op K M) ^ m) (wavePacket M L₀ x₀) -
            ((S0_op M) ^ m) (wavePacket M L₀ x₀)) q‖ ≤
        ∑ q ∈ Finset.Icc 1 (M - 1), g (min q (M - q)) := by
      have hsplit : ∑ q : Fin M,
          ‖dft M (((S_op K M) ^ m) (wavePacket M L₀ x₀) -
              ((S0_op M) ^ m) (wavePacket M L₀ x₀)) q‖ =
          ∑ q ∈ Finset.univ.filter (fun q : Fin M => 1 ≤ q.val),
            ‖dft M (((S_op K M) ^ m) (wavePacket M L₀ x₀) -
                ((S0_op M) ^ m) (wavePacket M L₀ x₀)) q‖ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin M => 1 ≤ q.val)]
        have hzero_sum : ∑ q ∈ Finset.univ.filter (fun q : Fin M => ¬ 1 ≤ q.val),
            ‖dft M (((S_op K M) ^ m) (wavePacket M L₀ x₀) -
                ((S0_op M) ^ m) (wavePacket M L₀ x₀)) q‖ = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          have hq0 : q = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          rw [hq0, hterm_zero]
        rw [hzero_sum, add_zero]
      rw [hsplit]
      have hbij : ∑ q ∈ Finset.Icc 1 (M - 1), g (min q (M - q)) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin M => 1 ≤ q.val), g (min q.val (M - q.val)) := by
        refine Finset.sum_bij (fun q hq => ⟨q, by
          have := (Finset.mem_Icc.mp hq).2; omega⟩) ?_ ?_ ?_ ?_
        · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (Finset.mem_Icc.mp hq).1
        · intro q₁ _ q₂ _ heq; exact congrArg Fin.val heq
        · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨q.val, Finset.mem_Icc.mpr ⟨hq, by omega⟩, rfl⟩
        · intro q _; rfl
      rw [hbij]
      refine Finset.sum_le_sum fun q hq => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact hterm_pos q hq
    have h2 : ∑ q ∈ Finset.Icc 1 (M - 1), g (min q (M - q)) ≤
        2 * ∑ q ∈ Finset.Icc 1 (M / 2), g q := by
      have hunion : Finset.Icc 1 (M - 1) =
          Finset.Icc 1 (M / 2) ∪ Finset.Icc (M / 2 + 1) (M - 1) := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (M / 2)) (Finset.Icc (M / 2 + 1) (M - 1)) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj, two_mul]
      have hleft : ∑ q ∈ Finset.Icc 1 (M / 2), g (min q (M - q)) =
          ∑ q ∈ Finset.Icc 1 (M / 2), g q := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqle := (Finset.mem_Icc.mp hq).2
        rw [min_eq_left (by omega)]
      have hright : ∑ q ∈ Finset.Icc (M / 2 + 1) (M - 1), g (min q (M - q)) ≤
          ∑ q ∈ Finset.Icc 1 (M / 2), g q := by
        have hmaps : ∀ q ∈ Finset.Icc (M / 2 + 1) (M - 1), M - q ∈ Finset.Icc 1 (M / 2) := by
          intro q hq; simp only [Finset.mem_Icc] at hq ⊢; omega
        have hrew : ∑ q ∈ Finset.Icc (M / 2 + 1) (M - 1), g (min q (M - q)) =
            ∑ q ∈ Finset.Icc (M / 2 + 1) (M - 1), g (M - q) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqgt := (Finset.mem_Icc.mp hq).1
          rw [min_eq_right (by omega)]
        rw [hrew]
        have hinj : Set.InjOn (fun q => M - q) (Finset.Icc (M / 2 + 1) (M - 1)) := by
          intro q₁ hq₁ q₂ hq₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hq₁ hq₂
          omega
        have himg := Finset.sum_image (f := g) (s := Finset.Icc (M / 2 + 1) (M - 1))
          (g := fun q => M - q) (fun x hx y hy h => hinj hx hy h)
        rw [← himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => ?_)
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
          exact hmaps q hq
        · simp only [g]
          positivity
      linarith
    exact h1.trans h2
  let Q : ℕ := M / (2 * L₀)
  have hQ4 : 4 ≤ Q := by
    have : 4 * (2 * L₀) ≤ M := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hQle_nat : Q * (2 * L₀) ≤ M := Nat.div_mul_le_self M (2 * L₀)
  have hMlt : M < (Q + 1) * (2 * L₀) := by
    have := Nat.lt_div_mul_add (a := M) (b := 2 * L₀) (by omega)
    have hmul : (Q + 1) * (2 * L₀) = M / (2 * L₀) * (2 * L₀) + 2 * L₀ := by ring
    omega
  have hQ_le_half : Q ≤ M / 2 := by
    have h2 : Q * 2 ≤ M := le_trans (by nlinarith) hQle_nat
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h2
  have hsplitQ : Finset.Icc 1 (M / 2) =
      Finset.Icc 1 Q ∪ Finset.Icc (Q + 1) (M / 2) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisjQ : Disjoint (Finset.Icc 1 Q) (Finset.Icc (Q + 1) (M / 2)) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hlow_sum := proxy_linf_low_sum R L₀ M Q (by omega) (NeZero.pos M) hQ4 hQle_nat
  have hhigh_sum := proxy_linf_high_sum R L₀ M Q (by omega) (NeZero.pos M) hQ4 hMlt
  have hpi : 15 * Real.pi ^ 2 / 4 < 38 := by
    nlinarith [pi_lt_315, Real.pi_pos]
  have hL0R : (L₀ : ℝ) = 152 * (R : ℝ) := by exact_mod_cast hL0
  have hfinal_eq : 38 * ((R : ℝ) / ((L₀ : ℝ) * Real.sqrt (L₀ : ℝ))) = 1 / (4 * Real.sqrt (L₀ : ℝ)) := by
    rw [hL0R]
    field_simp [hRpos.ne', (Real.sqrt_pos.mpr hLpos).ne']
    ring
  have hstrict : (15 * Real.pi ^ 2 / 4) * ((R : ℝ) / ((L₀ : ℝ) * Real.sqrt (L₀ : ℝ))) <
      38 * ((R : ℝ) / ((L₀ : ℝ) * Real.sqrt (L₀ : ℝ))) :=
    mul_lt_mul_of_pos_right hpi (by positivity)
  calc
    ‖(((S_op K M) ^ m) (wavePacket M L₀ x₀) - ((S0_op M) ^ m) (wavePacket M L₀ x₀)) x‖
      ≤ (1 / Real.sqrt (M : ℝ)) * ∑ q : Fin M,
          ‖dft M (((S_op K M) ^ m) (wavePacket M L₀ x₀) -
              ((S0_op M) ^ m) (wavePacket M L₀ x₀)) q‖ := hstep1
    _ ≤ (1 / Real.sqrt (M : ℝ)) * (2 * ∑ q ∈ Finset.Icc 1 (M / 2), g q) := by gcongr
    _ = (1 / Real.sqrt (M : ℝ)) * (2 * ∑ q ∈ Finset.Icc 1 Q, g q) +
        (1 / Real.sqrt (M : ℝ)) * (2 * ∑ q ∈ Finset.Icc (Q + 1) (M / 2), g q) := by
        rw [hsplitQ, Finset.sum_union hdisjQ]; ring
    _ ≤ (5 * Real.pi ^ 2 / 4) * ((R : ℝ) / ((L₀ : ℝ) * Real.sqrt (L₀ : ℝ))) +
        (5 * Real.pi ^ 2 / 2) * ((R : ℝ) / ((L₀ : ℝ) * Real.sqrt (L₀ : ℝ))) :=
        add_le_add hlow_sum hhigh_sum
    _ = (15 * Real.pi ^ 2 / 4) * ((R : ℝ) / ((L₀ : ℝ) * Real.sqrt (L₀ : ℝ))) := by ring
    _ < 38 * ((R : ℝ) / ((L₀ : ℝ) * Real.sqrt (L₀ : ℝ))) := hstrict
    _ = 1 / (4 * Real.sqrt (L₀ : ℝ)) := hfinal_eq

-- Lemma 5(5): Cliff blowup lower bound on the proxy iterate.
theorem proxy_forgetting_lower (R K m L₀ M x₀ : ℕ) [NeZero M]
    (hR : 1 ≤ R) (hK : 1 ≤ K) (hm : m = R * K) (hL0 : L₀ = 152 * R)
    (hM : 8 * L₀ ≤ M) (hx0 : x₀ + m + 3 * L₀ ≤ M) :
    let N := x₀ + m + 2 * L₀ - 1
    let v_proxy := truncOp M N (((S_op K M) ^ m) (wavePacket M L₀ x₀))
    Real.log (R : ℝ) / (234000 * (R : ℝ)) ≤ h12Forgetting K M v_proxy ∧
      (1 / 484 : ℝ) * Real.sqrt (Real.log (R : ℝ) / (R : ℝ)) ≤
        Real.sqrt (h12Forgetting K M v_proxy) := by
  intro N v_proxy
  have hL2 : 2 ≤ L₀ := by omega
  have htrunc : truncOp M N v_proxy = v_proxy := by
    ext x
    simp only [v_proxy, truncOp_apply]
    split_ifs <;> rfl
  have hlow_parseval := h12Forgetting_lower_trunc K M N L₀ hK (by omega) (by omega) v_proxy htrunc
  have hpt : ∀ x : Fin M, N - L₀ ≤ x.val → x.val < N →
      1 / (16 * (L₀ : ℝ)) ≤ ‖v_proxy x‖ ^ 2 := by
    intro x hx1 hx2
    have hmid := wavePacket_middle_lower M L₀ x₀ hL2 (by omega) ⟨x.val - m, by omega⟩
      (by dsimp; omega) (by dsimp; omega)
    have hshift : ((S0_op M) ^ m) (wavePacket M L₀ x₀) x = wavePacket M L₀ x₀ ⟨x.val - m, by omega⟩ :=
      S0_op_pow_apply_of_le M (wavePacket M L₀ x₀) m x (by omega)
    have herr := proxy_linf_error R K m L₀ M x₀ hR hK hm hL0 hM x
    have hvx : v_proxy x = ((S_op K M) ^ m) (wavePacket M L₀ x₀) x := by
      simp only [v_proxy, truncOp_apply, hx2, ↓reduceIte]
    have hdiff : ‖((S0_op M) ^ m) (wavePacket M L₀ x₀) x‖ -
        ‖(((S_op K M) ^ m) (wavePacket M L₀ x₀) - ((S0_op M) ^ m) (wavePacket M L₀ x₀)) x‖ ≤
        ‖v_proxy x‖ := by
      rw [hvx]
      have h := norm_sub_norm_le (((S0_op M) ^ m) (wavePacket M L₀ x₀) x)
        (((S_op K M) ^ m) (wavePacket M L₀ x₀) x)
      rw [norm_sub_rev, ← PiLp.sub_apply] at h
      linarith
    have hge_norm : 1 / (4 * Real.sqrt (L₀ : ℝ)) ≤ ‖v_proxy x‖ := by
      rw [hshift] at hdiff
      have h1 := hmid.2.2
      have hhalf : 1 / (2 * Real.sqrt (L₀ : ℝ)) - 1 / (4 * Real.sqrt (L₀ : ℝ)) =
          1 / (4 * Real.sqrt (L₀ : ℝ)) := by ring
      linarith
    have hLpos : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : (1 / (4 * Real.sqrt (L₀ : ℝ))) ^ 2 = 1 / (16 * (L₀ : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hLpos.le]; ring
    nlinarith [norm_nonneg (v_proxy x), show (0 : ℝ) ≤ 1 / (4 * Real.sqrt (L₀ : ℝ)) by positivity, hsq]
  have hinner_sum : ∀ h ∈ Finset.Icc 1 L₀,
      (h : ℝ) * (1 / (16 * (L₀ : ℝ))) ≤
        ∑ x ∈ Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N), ‖v_proxy x‖ ^ 2 := by
    intro h hh
    have hhle := (Finset.mem_Icc.mp hh).2
    have hcard : (Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N)).card = h := by
      have hbij : (Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N)).card =
          (Finset.range h).card := by
        refine Finset.card_bij (fun x _ => x.val - (N - h)) ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [Finset.mem_range]; omega
        · intro x₁ hx₁ x₂ hx₂ heq
          dsimp only at heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          exact Fin.ext (by omega)
        · intro t ht; simp only [Finset.mem_range] at ht
          refine ⟨⟨N - h + t, by omega⟩, ?_, by dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hbij, Finset.card_range]
    calc
      (h : ℝ) * (1 / (16 * (L₀ : ℝ)))
        = ((Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N)).card : ℝ) *
            (1 / (16 * (L₀ : ℝ))) := by rw [hcard]
      _ = ∑ _x ∈ Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N),
            (1 / (16 * (L₀ : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N), ‖v_proxy x‖ ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact hpt x (by omega) hx.2
  have hsum_h :
      (1 / (16 * (L₀ : ℝ))) * ∑ h ∈ Finset.Icc 1 L₀, (1 / (h : ℝ)) ≤
        ∑ h ∈ Finset.Icc 1 L₀, (1 / (h : ℝ) ^ 2) *
          ∑ x ∈ Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N), ‖v_proxy x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by
      have := (Finset.mem_Icc.mp hh).1; omega)
    calc
      (1 / (16 * (L₀ : ℝ))) * (1 / (h : ℝ))
        = (1 / (h : ℝ) ^ 2) * ((h : ℝ) * (1 / (16 * (L₀ : ℝ)))) := by
          field_simp [hhpos.ne']
      _ ≤ (1 / (h : ℝ) ^ 2) *
          ∑ x ∈ Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N), ‖v_proxy x‖ ^ 2 := by
          gcongr
          exact hinner_sum h hh
  have hharm : Real.log (R : ℝ) ≤ ∑ h ∈ Finset.Icc 1 L₀, (1 / (h : ℝ)) := by
    have hlogR : Real.log (R : ℝ) ≤ Real.log ((L₀ : ℝ) + 1) := by
      apply Real.log_le_log (Nat.cast_pos.mpr (by omega))
      have : (R : ℝ) ≤ (L₀ : ℝ) + 1 := by
        have : R ≤ L₀ + 1 := by omega
        exact_mod_cast this
      exact this
    exact hlogR.trans (log_add_one_le_harmonic L₀)
  have hKT : (1 / 2 : ℝ) ≤ (K : ℝ) / ((K + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    push_cast
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hlog_nonneg : 0 ≤ Real.log (R : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hR)
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL0R : (L₀ : ℝ) = 152 * (R : ℝ) := by exact_mod_cast hL0
  have hF_lower : Real.log (R : ℝ) / (234000 * (R : ℝ)) ≤ h12Forgetting K M v_proxy := by
    have h1 : ((K : ℝ) / (48 * ((K + 1 : ℕ) : ℝ))) *
        ((1 / (16 * (L₀ : ℝ))) * Real.log (R : ℝ)) ≤ h12Forgetting K M v_proxy := by
      calc
        ((K : ℝ) / (48 * ((K + 1 : ℕ) : ℝ))) * ((1 / (16 * (L₀ : ℝ))) * Real.log (R : ℝ))
          ≤ ((K : ℝ) / (48 * ((K + 1 : ℕ) : ℝ))) *
              ((1 / (16 * (L₀ : ℝ))) * ∑ h ∈ Finset.Icc 1 L₀, (1 / (h : ℝ))) := by gcongr
        _ ≤ ((K : ℝ) / (48 * ((K + 1 : ℕ) : ℝ))) *
              ∑ h ∈ Finset.Icc 1 L₀, (1 / (h : ℝ) ^ 2) *
                ∑ x ∈ Finset.univ.filter (fun x : Fin M => N - h ≤ x.val ∧ x.val < N), ‖v_proxy x‖ ^ 2 := by
              gcongr
        _ ≤ h12Forgetting K M v_proxy := hlow_parseval
    have h2 : Real.log (R : ℝ) / (233472 * (R : ℝ)) ≤
        ((K : ℝ) / (48 * ((K + 1 : ℕ) : ℝ))) * ((1 / (16 * (L₀ : ℝ))) * Real.log (R : ℝ)) := by
      have hfactor : ((K : ℝ) / (48 * ((K + 1 : ℕ) : ℝ))) * ((1 / (16 * (L₀ : ℝ))) * Real.log (R : ℝ)) =
          ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) * (Real.log (R : ℝ) / (116736 * (R : ℝ))) := by
        rw [hL0R]; ring
      rw [hfactor]
      have hhalf : (1 / 2 : ℝ) * (Real.log (R : ℝ) / (116736 * (R : ℝ))) =
          Real.log (R : ℝ) / (233472 * (R : ℝ)) := by ring
      rw [← hhalf]
      gcongr
    have h3 : Real.log (R : ℝ) / (234000 * (R : ℝ)) ≤ Real.log (R : ℝ) / (233472 * (R : ℝ)) := by
      gcongr
      norm_num
    linarith
  refine ⟨hF_lower, ?_⟩
  have hsq_le : ((1 / 484 : ℝ) * Real.sqrt (Real.log (R : ℝ) / (R : ℝ))) ^ 2 ≤
      h12Forgetting K M v_proxy := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h484 : (1 / 484 : ℝ) ^ 2 * (Real.log (R : ℝ) / (R : ℝ)) ≤
        Real.log (R : ℝ) / (234000 * (R : ℝ)) := by
      rw [show (1 / 484 : ℝ) ^ 2 * (Real.log (R : ℝ) / (R : ℝ)) =
          Real.log (R : ℝ) / (234256 * (R : ℝ)) by ring]
      gcongr
      norm_num
    linarith
  have h1 := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (by positivity)] at h1

-- ============================================================================
-- Section 7: Parseval tail bound (Lemma 6) and terminal disproof (Step 7)
-- ============================================================================

def instK (R : ℕ) : ℕ := R ^ 3
def instT (R : ℕ) : ℕ := R ^ 3 + 1
def instM_cycles (R : ℕ) : ℕ := R ^ 4
def instL0 (R : ℕ) : ℕ := 152 * R
def instM (R : ℕ) : ℕ := 8 * R ^ 7
def instD (R : ℕ) : ℕ := 2 * (2 * instM R)
def instX0 (R : ℕ) : ℕ := 2 * R ^ 7
def instXc (R : ℕ) : ℕ := 2 * R ^ 7 + 304 * R - 1
def instN (R : ℕ) : ℕ := 2 * R ^ 7 + R ^ 4 + 304 * R - 1

theorem instD_eq (R : ℕ) : instD R = 32 * R ^ 7 := by
  unfold instD instM; ring

def instM_neZero {R : ℕ} (hR : 1 ≤ R) : NeZero (instM R) :=
  ⟨by unfold instM; positivity⟩

private lemma inst_geom_R6 {R : ℕ} (hR : 6 ≤ R) :
    2 ≤ instK R ∧
    instM_cycles R = R * instK R ∧
    8 * instL0 R ≤ instM R ∧
    instX0 R + instM_cycles R + 3 * instL0 R ≤ instM R ∧
    1 ≤ instN R ∧
    instN R < instM R ∧
    instN R = instX0 R + instM_cycles R + 2 * instL0 R - 1 ∧
    instXc R = instX0 R + 2 * instL0 R - 1 ∧
    304 * R + instM_cycles R < R ^ 7 := by
  have hR2 : 36 ≤ R ^ 2 := by nlinarith
  have hR3 : 216 ≤ R ^ 3 := by nlinarith
  have hR4 : 6 * R ^ 3 ≤ R ^ 4 := by nlinarith
  have hR6 : 216 * 216 ≤ R ^ 6 := by
    have : R ^ 6 = R ^ 3 * R ^ 3 := by ring
    rw [this]; nlinarith
  have hR7 : R ^ 6 * 6 ≤ R ^ 7 := by nlinarith
  have h304_R4 : 304 * R + R ^ 4 < R ^ 7 := by
    have h1 : 2 * (304 * R) < R ^ 7 := by
      have : R ^ 7 = R * R ^ 6 := by ring
      rw [this]; nlinarith
    have h2 : 2 * R ^ 4 < R ^ 7 := by
      have : R ^ 7 = R ^ 4 * R ^ 3 := by ring
      rw [this]; nlinarith
    omega
  have h152 : 8 * (152 * R) ≤ 8 * R ^ 7 := by
    have : 152 * R ≤ R ^ 7 := by omega
    omega
  unfold instK instM_cycles instL0 instM instX0 instXc instN
  refine ⟨by omega, by ring, h152, ?_, ?_, ?_, by omega, by omega, h304_R4⟩
  · have : 456 * R ≤ 2 * (304 * R) := by omega
    omega
  · omega
  · omega

-- Splitting S = S₀ + (S - S₀) on backward leakage across N.
private lemma trunc_S_leakage_le (K M N : ℕ) [NeZero M] (hK : 1 ≤ K)
    (hN1 : 1 ≤ N) (hNM : N < M) (z : EuclideanSpace ℂ (Fin M)) :
    ‖truncOp M N (S_op K M ((1 - truncOp M N) z))‖ ≤
      (5 / (K : ℝ)) * ‖(1 - truncOp M N) z‖ +
        ‖z ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩‖ := by
  have hdecomp : truncOp M N (S_op K M ((1 - truncOp M N) z)) =
      truncOp M N ((S_op K M - S0_op M) ((1 - truncOp M N) z)) +
      truncOp M N (S0_op M ((1 - truncOp M N) z)) := by
    rw [← map_add]
    congr 1
    simp [ContinuousLinearMap.sub_apply]
  rw [hdecomp]
  have hpart1 : ‖truncOp M N ((S_op K M - S0_op M) ((1 - truncOp M N) z))‖ ≤
      (5 / (K : ℝ)) * ‖(1 - truncOp M N) z‖ := by
    calc
      ‖truncOp M N ((S_op K M - S0_op M) ((1 - truncOp M N) z))‖
        ≤ ‖truncOp M N‖ * ‖(S_op K M - S0_op M) ((1 - truncOp M N) z)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖(S_op K M - S0_op M) ((1 - truncOp M N) z)‖ := by
          gcongr; exact truncOp_norm_le M N
      _ = ‖(S_op K M - S0_op M) ((1 - truncOp M N) z)‖ := one_mul _
      _ ≤ ‖S_op K M - S0_op M‖ * ‖(1 - truncOp M N) z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (5 / (K : ℝ)) * ‖(1 - truncOp M N) z‖ := by
          gcongr; exact opNorm_S_sub_S0_le K M hK
  have hpart2 : ‖truncOp M N (S0_op M ((1 - truncOp M N) z))‖ =
      ‖z ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩‖ := by
    have hsq : ‖truncOp M N (S0_op M ((1 - truncOp M N) z))‖ ^ 2 =
        ‖z ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single (⟨0, NeZero.pos M⟩ : Fin M)]
      · rw [truncOp_apply, if_pos (by dsimp; omega), S0_op_apply_zero]
        change ‖(z - truncOp M N z) ⟨M - 1, _⟩‖ ^ 2 = _
        rw [PiLp.sub_apply, truncOp_apply, if_neg (by dsimp; omega), sub_zero]
      · intro x _ hx0
        have hxpos : 1 ≤ x.val := by
          by_contra h
          apply hx0
          exact Fin.ext (by dsimp; omega)
        rw [truncOp_apply]
        split_ifs with hxN
        · rw [S0_op_apply_pos M _ x hxpos]
          change ‖(z - truncOp M N z) ⟨x.val - 1, _⟩‖ ^ 2 = 0
          rw [PiLp.sub_apply, truncOp_apply, if_pos (by dsimp; omega), sub_self, norm_zero, sq, mul_zero]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    have hL : 0 ≤ ‖truncOp M N (S0_op M ((1 - truncOp M N) z))‖ := norm_nonneg _
    have hR : 0 ≤ ‖z ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩‖ := norm_nonneg _
    nlinarith
  exact (norm_add_le _ _).trans (by linarith)

-- Discrete product rule + Minkowski bound for frequency first differences.
private lemma norm_freqDiffOp_mul_le (M : ℕ) [NeZero M]
    (a : Fin M → ℂ) (b : EuclideanSpace ℂ (Fin M)) {C : ℝ} (hC : 0 ≤ C)
    (ha1 : ∀ q : Fin M, ‖a q‖ ≤ 1)
    (haLip : ∀ q : Fin M, ‖a (finAddEquiv M 1 q) - a q‖ ≤ C) :
    ‖freqDiffOp M (WithLp.toLp 2 fun q : Fin M => a q * b q)‖ ≤
      C * ‖b‖ + ‖freqDiffOp M b‖ := by
  let u₁ : EuclideanSpace ℂ (Fin M) :=
    WithLp.toLp 2 fun q : Fin M => (a (finAddEquiv M 1 q) - a q) * b (finAddEquiv M 1 q)
  let u₂ : EuclideanSpace ℂ (Fin M) :=
    WithLp.toLp 2 fun q : Fin M => a q * (b (finAddEquiv M 1 q) - b q)
  have hsplit : freqDiffOp M (WithLp.toLp 2 fun q : Fin M => a q * b q) = u₁ + u₂ := by
    ext q
    simp only [freqDiffOp, u₁, u₂, PiLp.toLp_apply, PiLp.add_apply]
    ring
  have hu₁ : ‖u₁‖ ≤ C * ‖b‖ := by
    have hsq : ‖u₁‖ ^ 2 ≤ (C * ‖b‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      conv_rhs => rw [← Equiv.sum_comp (finAddEquiv M 1)]
      refine Finset.sum_le_sum fun q _ => ?_
      simp only [u₁, PiLp.toLp_apply, norm_mul, mul_pow]
      gcongr
      exact haLip q
    have hL : 0 ≤ ‖u₁‖ := norm_nonneg _
    have hR : 0 ≤ C * ‖b‖ := mul_nonneg hC (norm_nonneg _)
    nlinarith
  have hu₂ : ‖u₂‖ ≤ ‖freqDiffOp M b‖ := by
    have hsq : ‖u₂‖ ^ 2 ≤ ‖freqDiffOp M b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun q _ => ?_
      simp only [u₂, freqDiffOp, PiLp.toLp_apply, norm_mul, mul_pow]
      have h1 : ‖a q‖ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (ha1 q) 2
        simpa using this
      nlinarith [sq_nonneg ‖b (finAddEquiv M 1 q) - b q‖]
    have hL : 0 ≤ ‖u₂‖ := norm_nonneg _
    have hR : 0 ≤ ‖freqDiffOp M b‖ := norm_nonneg _
    nlinarith
  rw [hsplit]
  exact (norm_add_le u₁ u₂).trans (add_le_add hu₁ hu₂)

-- Support bound for the shifted wave packet ṽ₀ = shiftLeftOp M x_c v₀.
private lemma norm_phaseDiffOp_shifted_v0_le (M L₀ x₀ : ℕ) [NeZero M]
    (hL : 2 ≤ L₀) (hx0 : x₀ + 3 * L₀ ≤ M) :
    let x_c := x₀ + 2 * L₀ - 1
    ‖phaseDiffOp M (shiftLeftOp M x_c (wavePacket M L₀ x₀))‖ ≤
      4 * Real.pi * (L₀ : ℝ) / (M : ℝ) := by
  intro x_c
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hC0 : 0 ≤ 4 * Real.pi * (L₀ : ℝ) / (M : ℝ) := by positivity
  have hnorm_v0 : ‖shiftLeftOp M x_c (wavePacket M L₀ x₀)‖ = 1 := by
    rw [norm_shiftLeftOp, wavePacket_norm M L₀ x₀ hL (by omega)]
  have hsq : ‖phaseDiffOp M (shiftLeftOp M x_c (wavePacket M L₀ x₀))‖ ^ 2 ≤
      (4 * Real.pi * (L₀ : ℝ) / (M : ℝ)) ^ 2 := by
    have h1 : (4 * Real.pi * (L₀ : ℝ) / (M : ℝ)) ^ 2 =
        (4 * Real.pi * (L₀ : ℝ) / (M : ℝ)) ^ 2 * ‖shiftLeftOp M x_c (wavePacket M L₀ x₀)‖ ^ 2 := by
      rw [hnorm_v0, one_pow, mul_one]
    rw [h1, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    simp only [phaseDiffOp, PiLp.toLp_apply, norm_mul, mul_pow]
    by_cases hv : shiftLeftOp M x_c (wavePacket M L₀ x₀) y = 0
    · rw [hv, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · gcongr
      have hinside : ¬ ((y.val + x_c) % M < x₀ ∨ x₀ + 3 * L₀ - 2 ≤ (y.val + x_c) % M) := by
        intro hout
        apply hv
        rw [shiftLeftOp_apply]
        exact wavePacket_eq_zero_of_outside M L₀ x₀ (by omega) hx0
          ⟨(y.val + x_c) % M, Nat.mod_lt _ (NeZero.pos M)⟩ hout
      have harg : -(Complex.I * (2 * (Real.pi : ℂ) * (y.val : ℂ) / (M : ℂ))) =
          -(Complex.I * ((2 * Real.pi * (y.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [harg, norm_cexp_neg_I_mul_sub_one]
      have hdiv : 2 * Real.pi * (y.val : ℝ) / (M : ℝ) / 2 = Real.pi * (y.val : ℝ) / (M : ℝ) := by ring
      rw [hdiv]
      by_cases hlt : y.val + x_c < M
      · have hmod : (y.val + x_c) % M = y.val + x_c := Nat.mod_eq_of_lt hlt
        have hy_le : y.val ≤ 2 * L₀ := by omega
        have hsin : |Real.sin (Real.pi * (y.val : ℝ) / (M : ℝ))| ≤ Real.pi * (y.val : ℝ) / (M : ℝ) :=
          (Real.abs_sin_le_abs (x := Real.pi * (y.val : ℝ) / (M : ℝ))).trans
            (le_of_eq (abs_of_nonneg (by positivity)))
        have hyR : (y.val : ℝ) ≤ 2 * (L₀ : ℝ) := by exact_mod_cast hy_le
        have h2 : 2 * (Real.pi * (y.val : ℝ) / (M : ℝ)) ≤ 4 * Real.pi * (L₀ : ℝ) / (M : ℝ) := by
          have : 2 * Real.pi * (y.val : ℝ) ≤ 4 * Real.pi * (L₀ : ℝ) := by nlinarith [Real.pi_pos]
          rw [show 2 * (Real.pi * (y.val : ℝ) / (M : ℝ)) = 2 * Real.pi * (y.val : ℝ) / (M : ℝ) by ring]
          gcongr
        linarith
      · have hmod : (y.val + x_c) % M = y.val + x_c - M := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hMy_le : M - y.val ≤ 2 * L₀ := by omega
        have hsym : Real.sin (Real.pi * (y.val : ℝ) / (M : ℝ)) =
            Real.sin (Real.pi * ((M - y.val : ℕ) : ℝ) / (M : ℝ)) := by
          have hsub : Real.pi * (y.val : ℝ) / (M : ℝ) =
              Real.pi - Real.pi * ((M - y.val : ℕ) : ℝ) / (M : ℝ) := by
            rw [Nat.cast_sub (le_of_lt y.isLt)]
            field_simp [hMpos.ne']
            ring
          rw [hsub, Real.sin_pi_sub]
        rw [hsym]
        have hsin : |Real.sin (Real.pi * ((M - y.val : ℕ) : ℝ) / (M : ℝ))| ≤
            Real.pi * ((M - y.val : ℕ) : ℝ) / (M : ℝ) :=
          (Real.abs_sin_le_abs (x := Real.pi * ((M - y.val : ℕ) : ℝ) / (M : ℝ))).trans
            (le_of_eq (abs_of_nonneg (by positivity)))
        have hMyR : ((M - y.val : ℕ) : ℝ) ≤ 2 * (L₀ : ℝ) := by exact_mod_cast hMy_le
        have h2 : 2 * (Real.pi * ((M - y.val : ℕ) : ℝ) / (M : ℝ)) ≤
            4 * Real.pi * (L₀ : ℝ) / (M : ℝ) := by
          have : 2 * Real.pi * ((M - y.val : ℕ) : ℝ) ≤ 4 * Real.pi * (L₀ : ℝ) := by
            nlinarith [Real.pi_pos]
          rw [show 2 * (Real.pi * ((M - y.val : ℕ) : ℝ) / (M : ℝ)) =
              2 * Real.pi * ((M - y.val : ℕ) : ℝ) / (M : ℝ) by ring]
          gcongr
        linarith
  have hL' : 0 ≤ ‖phaseDiffOp M (shiftLeftOp M x_c (wavePacket M L₀ x₀))‖ := norm_nonneg _
  nlinarith

-- Parseval first-difference bound on ũ_k: ‖phaseDiffOp M ũ_k‖ ≤ 2000 R / M.
private lemma norm_phaseDiffOp_uk_le (R K m L₀ M x₀ k : ℕ) [NeZero M]
    (hR : 1 ≤ R) (hK : 1 ≤ K) (hm : m = R * K) (hL0 : L₀ = 152 * R)
    (hx0 : x₀ + 3 * L₀ ≤ M) (hk : k ≤ m) :
    let x_c := x₀ + 2 * L₀ - 1
    let u_k := shiftLeftOp M (x_c + k) (((S_op K M) ^ k) (wavePacket M L₀ x₀))
    ‖phaseDiffOp M u_k‖ ≤ 2000 * (R : ℝ) / (M : ℝ) := by
  intro x_c u_k
  have hL2 : 2 ≤ L₀ := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let v0_tilde := shiftLeftOp M x_c (wavePacket M L₀ x₀)
  let a : Fin M → ℂ := fun q => (mu K (freq M q)) ^ (k * K)
  have hdft_uk : dft M u_k = WithLp.toLp 2 fun q : Fin M => a q * dft M v0_tilde q := by
    ext q
    simp only [u_k, v0_tilde, a, PiLp.toLp_apply, dft_shiftLeftOp, S_op, multOp_pow, dft_multOp]
    rw [lam_eq_cexp_mul_mu_pow K hK (freq M q), mul_pow, ← pow_mul, ← Complex.exp_nat_mul]
    have hexp_cancel :
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * ((x_c + k : ℕ) : ℂ) / (M : ℂ))) *
          Complex.exp ((k : ℂ) * -(Complex.I * (2 * (Real.pi : ℂ) * (freq M q : ℂ)))) =
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x_c : ℂ) / (M : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [freq, Complex.ofReal_div, Complex.ofReal_natCast, Nat.cast_add]
      ring
    calc
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * ((x_c + k : ℕ) : ℂ) / (M : ℂ))) *
          (Complex.exp ((k : ℂ) * -(Complex.I * (2 * (Real.pi : ℂ) * (freq M q : ℂ)))) *
            mu K (freq M q) ^ (K * k) * dft M (wavePacket M L₀ x₀) q)
        = (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * ((x_c + k : ℕ) : ℂ) / (M : ℂ))) *
            Complex.exp ((k : ℂ) * -(Complex.I * (2 * (Real.pi : ℂ) * (freq M q : ℂ))))) *
          (mu K (freq M q) ^ (k * K) * dft M (wavePacket M L₀ x₀) q) := by
          rw [mul_comm K k]; ring
      _ = Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x_c : ℂ) / (M : ℂ))) *
          (mu K (freq M q) ^ (k * K) * dft M (wavePacket M L₀ x₀) q) := by rw [hexp_cancel]
      _ = mu K (freq M q) ^ (k * K) *
          (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q.val : ℂ) * (x_c : ℂ) / (M : ℂ))) *
            dft M (wavePacket M L₀ x₀) q) := by ring
  have ha1 : ∀ q : Fin M, ‖a q‖ ≤ 1 := by
    intro q
    simp only [a, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_mu_le_one K (freq_nonneg M q) (freq_le_one q))
  have haLip : ∀ q : Fin M,
      ‖a (finAddEquiv M 1 q) - a q‖ ≤ 6 * Real.pi ^ 2 * (R : ℝ) / (M : ℝ) := by
    intro q
    have hRrat : (m : ℝ) / (K : ℝ) = (R : ℝ) := by
      rw [hm]; push_cast; field_simp [hKpos.ne']
    by_cases hlt : q.val + 1 < M
    · have hmod : (q.val + 1) % M = q.val + 1 := Nat.mod_eq_of_lt hlt
      have hlip := norm_mu_pow_sub_le K k m hK hk
        ⟨freq_nonneg M q, freq_le_one q⟩
        ⟨freq_nonneg M (finAddEquiv M 1 q), freq_le_one (finAddEquiv M 1 q)⟩
      rw [hRrat] at hlip
      have hdiff : |freq M (finAddEquiv M 1 q) - freq M q| = 1 / (M : ℝ) := by
        simp only [freq, finAddEquiv, Equiv.coe_fn_mk, hmod]
        rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left, abs_of_pos (by positivity)]
      rw [hdiff] at hlip
      have heq : 6 * Real.pi ^ 2 * (R : ℝ) * (1 / (M : ℝ)) = 6 * Real.pi ^ 2 * (R : ℝ) / (M : ℝ) := by ring
      simpa [a, heq] using hlip
    · have hEqM : q.val + 1 = M := by omega
      have hmod : (q.val + 1) % M = 0 := by rw [hEqM, Nat.mod_self]
      have ha_next : a (finAddEquiv M 1 q) = (mu K 1) ^ (k * K) := by
        simp only [a, freq, finAddEquiv, Equiv.coe_fn_mk, hmod, Nat.cast_zero, zero_div,
          mu_zero, mu_one]
      rw [ha_next]
      have hlip := norm_mu_pow_sub_le K k m hK hk
        ⟨freq_nonneg M q, freq_le_one q⟩ ⟨by norm_num, le_rfl⟩
      rw [hRrat] at hlip
      have hdiff : |1 - freq M q| = 1 / (M : ℝ) := by
        unfold freq
        have hqM : (q.val : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hEqM
        have h1 : 1 - (q.val : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
          field_simp [hMpos.ne']; linarith
        rw [h1, abs_of_pos (by positivity)]
      rw [hdiff] at hlip
      have heq : 6 * Real.pi ^ 2 * (R : ℝ) * (1 / (M : ℝ)) = 6 * Real.pi ^ 2 * (R : ℝ) / (M : ℝ) := by ring
      simpa [a, heq] using hlip
  have hparseval : ‖phaseDiffOp M u_k‖ ≤
      6 * Real.pi ^ 2 * (R : ℝ) / (M : ℝ) + 4 * Real.pi * (L₀ : ℝ) / (M : ℝ) := by
    rw [norm_phaseDiffOp_eq, hdft_uk]
    have h1 := norm_freqDiffOp_mul_le M a (dft M v0_tilde) (by positivity) ha1 haLip
    have hnorm_b : ‖dft M v0_tilde‖ = 1 := by
      rw [(dft M).norm_map, norm_shiftLeftOp, wavePacket_norm M L₀ x₀ hL2 (by omega)]
    have h2 : ‖freqDiffOp M (dft M v0_tilde)‖ ≤ 4 * Real.pi * (L₀ : ℝ) / (M : ℝ) := by
      rw [← norm_phaseDiffOp_eq]
      exact norm_phaseDiffOp_shifted_v0_le M L₀ x₀ hL2 hx0
    rw [hnorm_b, mul_one] at h1
    linarith
  have hpi : 6 * Real.pi ^ 2 + 608 * Real.pi < 2000 := by
    nlinarith [pi_lt_315, Real.pi_pos]
  have hL0R : (L₀ : ℝ) = 152 * (R : ℝ) := by exact_mod_cast hL0
  have hconst : 6 * Real.pi ^ 2 * (R : ℝ) / (M : ℝ) + 4 * Real.pi * (L₀ : ℝ) / (M : ℝ) ≤
      2000 * (R : ℝ) / (M : ℝ) := by
    rw [hL0R, ← add_div]
    gcongr
    have : 6 * Real.pi ^ 2 * (R : ℝ) + 4 * Real.pi * (152 * (R : ℝ)) =
        (6 * Real.pi ^ 2 + 608 * Real.pi) * (R : ℝ) := by ring
    rw [this]
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := by positivity
    nlinarith
  linarith

-- Tail bound for each step k ∈ {1, ..., m - 1} when R ≥ 6.
private lemma tail_norm_le (R k : ℕ) (hR : 6 ≤ R) (hk1 : 1 ≤ k)
    (hkm : k < instM_cycles R) :
    letI := instM_neZero (show 1 ≤ R by omega)
    let K := instK R
    let m := instM_cycles R
    let L₀ := instL0 R
    let M := instM R
    let x₀ := instX0 R
    let N := instN R
    let z := ((S_op K M) ^ k) (wavePacket M L₀ x₀)
    ‖(1 - truncOp M N) z‖ ≤ 500 * (R : ℝ) / ((m - k : ℕ) : ℝ) := by
  letI := instM_neZero (show 1 ≤ R by omega)
  intro K m L₀ M x₀ N z
  have hg := inst_geom_R6 hR
  set x_c := instXc R
  let u_k := shiftLeftOp M (x_c + k) z
  have hphase_le : ‖phaseDiffOp M u_k‖ ≤ 2000 * (R : ℝ) / (M : ℝ) := by
    have h := norm_phaseDiffOp_uk_le R K m L₀ M x₀ k (by omega) (by omega)
      hg.2.1 rfl (by omega) (by omega)
    simpa [u_k, z, x_c, hg.2.2.2.2.2.2.2.1] using h
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hDpos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_eq : N = x_c + m := by
    dsimp only [N, x_c, m]; unfold instN instXc instM_cycles; omega
  have hcoeff : 0 < 4 * ((m - k : ℕ) : ℝ) / (M : ℝ) := by positivity
  have hsq : ((4 * ((m - k : ℕ) : ℝ) / (M : ℝ)) * ‖(1 - truncOp M N) z‖) ^ 2 ≤
      ‖phaseDiffOp M u_k‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    have hfilt :
        ∑ x : Fin M, (4 * ((m - k : ℕ) : ℝ) / (M : ℝ)) ^ 2 * ‖(1 - truncOp M N) z x‖ ^ 2 =
          ∑ x ∈ Finset.univ.filter (fun x : Fin M => N ≤ x.val),
            (4 * ((m - k : ℕ) : ℝ) / (M : ℝ)) ^ 2 * ‖z x‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin M => N ≤ x.val)]
      have hlt_zero : ∑ x ∈ Finset.univ.filter (fun x : Fin M => ¬ N ≤ x.val),
          (4 * ((m - k : ℕ) : ℝ) / (M : ℝ)) ^ 2 * ‖(1 - truncOp M N) z x‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        change (4 * ((m - k : ℕ) : ℝ) / (M : ℝ)) ^ 2 * ‖(z - truncOp M N z) x‖ ^ 2 = 0
        rw [PiLp.sub_apply, truncOp_apply, if_pos (by omega), sub_self, norm_zero,
          zero_pow two_ne_zero, mul_zero]
      rw [hlt_zero, add_zero]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change (4 * ((m - k : ℕ) : ℝ) / (M : ℝ)) ^ 2 * ‖(z - truncOp M N z) x‖ ^ 2 = _
      rw [PiLp.sub_apply, truncOp_apply, if_neg (by omega), sub_zero]
    rw [hfilt]
    let S : Finset (Fin M) := (Finset.univ.filter (fun x : Fin M => N ≤ x.val)).image
      (fun x => ⟨x.val - x_c - k, by omega⟩)
    have hinj : Set.InjOn (fun x : Fin M => (⟨x.val - x_c - k, by omega⟩ : Fin M))
        (Finset.univ.filter (fun x : Fin M => N ≤ x.val)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hval : x₁.val - x_c - k = x₂.val - x_c - k := congrArg Fin.val heq
      exact Fin.ext (by omega)
    have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin M => N ≤ x.val),
        (4 * ((m - k : ℕ) : ℝ) / (M : ℝ)) ^ 2 * ‖z x‖ ^ 2 ≤
          ‖phaseDiffOp M u_k ⟨x.val - x_c - k, by omega⟩‖ ^ 2 := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      let y : Fin M := ⟨x.val - x_c - k, by omega⟩
      have hy_ge : m - k ≤ y.val := by
        change m - k ≤ x.val - x_c - k; omega
      have hMy_ge : m - k ≤ M - y.val := by
        change m - k ≤ M - (x.val - x_c - k)
        have hx0_gt : m < x₀ := by
          have := hg.2.2.2.2.2.2.2.2
          dsimp only [m, x₀]; unfold instM_cycles instX0 at *; omega
        have hxc_ge : x₀ ≤ x_c := by
          dsimp only [x₀, x_c]; unfold instX0 instXc; omega
        have hxM : x.val < M := x.isLt
        omega
      have hu_eq : u_k y = z x := by
        simp only [u_k, shiftLeftOp_apply, y]
        congr 1
        ext
        dsimp
        have hsum : x.val - x_c - k + (x_c + k) = x.val := by omega
        rw [hsum, Nat.mod_eq_of_lt x.isLt]
      simp only [phaseDiffOp, PiLp.toLp_apply, norm_mul, mul_pow]
      rw [show (⟨x.val - x_c - k, by omega⟩ : Fin M) = y from rfl, hu_eq]
      gcongr
      have harg : -(Complex.I * (2 * (Real.pi : ℂ) * (y.val : ℂ) / (M : ℂ))) =
          -(Complex.I * ((2 * Real.pi * (y.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [harg, norm_cexp_neg_I_mul_sub_one]
      have hdiv : 2 * Real.pi * (y.val : ℝ) / (M : ℝ) / 2 = Real.pi * ((y.val : ℝ) / (M : ℝ)) := by ring
      rw [hdiv]
      have hy0 : 0 ≤ (y.val : ℝ) / (M : ℝ) := by positivity
      have hy1 : (y.val : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hMpos]; exact_mod_cast le_of_lt y.isLt
      have hsin := two_mul_min_le_sin_pi_mul hy0 hy1
      have hmin_ge : ((m - k : ℕ) : ℝ) / (M : ℝ) ≤ min ((y.val : ℝ) / (M : ℝ)) (1 - (y.val : ℝ) / (M : ℝ)) := by
        refine le_min ?_ ?_
        · gcongr
        · have h1 : 1 - (y.val : ℝ) / (M : ℝ) = ((M - y.val : ℕ) : ℝ) / (M : ℝ) := by
            rw [Nat.cast_sub (le_of_lt y.isLt), sub_div, div_self hMpos.ne']
          rw [h1]
          gcongr
      have hsin_nonneg : 0 ≤ Real.sin (Real.pi * ((y.val : ℝ) / (M : ℝ))) := by
        have : 0 ≤ min ((y.val : ℝ) / (M : ℝ)) (1 - (y.val : ℝ) / (M : ℝ)) := le_min hy0 (by linarith)
        linarith
      rw [abs_of_nonneg hsin_nonneg]
      have h4eq : 2 * (2 * (((m - k : ℕ) : ℝ) / (M : ℝ))) = 4 * ((m - k : ℕ) : ℝ) / (M : ℝ) := by ring
      linarith
    calc
      ∑ x ∈ Finset.univ.filter (fun x : Fin M => N ≤ x.val),
          (4 * ((m - k : ℕ) : ℝ) / (M : ℝ)) ^ 2 * ‖z x‖ ^ 2
        ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin M => N ≤ x.val),
            ‖phaseDiffOp M u_k ⟨x.val - x_c - k, by omega⟩‖ ^ 2 := Finset.sum_le_sum hterm
      _ = ∑ y ∈ S, ‖phaseDiffOp M u_k y‖ ^ 2 := by
          symm
          exact Finset.sum_image (f := fun y : Fin M => ‖phaseDiffOp M u_k y‖ ^ 2)
            (s := Finset.univ.filter (fun x : Fin M => N ≤ x.val))
            (g := fun x : Fin M => (⟨x.val - x_c - k, by omega⟩ : Fin M))
            (fun a ha b hb h => hinj ha hb h)
      _ ≤ ∑ y : Fin M, ‖phaseDiffOp M u_k y‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun y => sq_nonneg _
  have hmul_le : (4 * ((m - k : ℕ) : ℝ) / (M : ℝ)) * ‖(1 - truncOp M N) z‖ ≤
      2000 * (R : ℝ) / (M : ℝ) := by
    have h1 : (4 * ((m - k : ℕ) : ℝ) / (M : ℝ)) * ‖(1 - truncOp M N) z‖ ≤ ‖phaseDiffOp M u_k‖ := by
      nlinarith [norm_nonneg ((1 - truncOp M N) z), norm_nonneg (phaseDiffOp M u_k),
        mul_nonneg hcoeff.le (norm_nonneg ((1 - truncOp M N) z))]
    linarith
  rw [le_div_iff₀ hDpos]
  have hMmul := mul_le_mul_of_nonneg_right hmul_le hMpos.le
  have hL : (4 * ((m - k : ℕ) : ℝ) / (M : ℝ)) * ‖(1 - truncOp M N) z‖ * (M : ℝ) =
      4 * (‖(1 - truncOp M N) z‖ * ((m - k : ℕ) : ℝ)) := by
    field_simp [hMpos.ne']
  have hR' : (2000 * (R : ℝ) / (M : ℝ)) * (M : ℝ) = 2000 * (R : ℝ) := by
    field_simp [hMpos.ne']
  linarith

-- Wraparound coordinate bound at x = M - 1 for each step k ∈ {1, ..., m - 1}.
private lemma wraparound_norm_le (R k : ℕ) (hR : 6 ≤ R) (hk1 : 1 ≤ k)
    (hkm : k < instM_cycles R) :
    letI := instM_neZero (show 1 ≤ R by omega)
    let K := instK R
    let L₀ := instL0 R
    let M := instM R
    let x₀ := instX0 R
    let z := ((S_op K M) ^ k) (wavePacket M L₀ x₀)
    ‖z ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩‖ ≤ 2000 * (R : ℝ) / (M : ℝ) := by
  letI := instM_neZero (show 1 ≤ R by omega)
  intro K L₀ M x₀ z
  have hg := inst_geom_R6 hR
  set m := instM_cycles R
  set x_c := instXc R
  let u_k := shiftLeftOp M (x_c + k) z
  have hphase_le : ‖phaseDiffOp M u_k‖ ≤ 2000 * (R : ℝ) / (M : ℝ) := by
    have h := norm_phaseDiffOp_uk_le R K m L₀ M x₀ k (by omega) (by omega)
      hg.2.1 rfl (by omega) (by omega)
    simpa [u_k, z, x_c, hg.2.2.2.2.2.2.2.1] using h
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have h304 := hg.2.2.2.2.2.2.2.2
  have hM_def : M = 8 * R ^ 7 := rfl
  have hxc_def : x_c = 2 * R ^ 7 + 304 * R - 1 := rfl
  have hm_def : m = R ^ 4 := rfl
  have h304' : 304 * R + m < R ^ 7 := h304
  let y : Fin M := ⟨M - 1 - x_c - k, by omega⟩
  have hy_ge : 2 * R ^ 7 ≤ y.val := by
    change 2 * R ^ 7 ≤ M - 1 - x_c - k; omega
  have hMy_ge : 2 * R ^ 7 ≤ M - y.val := by
    change 2 * R ^ 7 ≤ M - (M - 1 - x_c - k); omega
  have hu_eq : u_k y = z ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ := by
    simp only [u_k, shiftLeftOp_apply, y]
    congr 1
    ext
    dsimp
    have hsum : M - 1 - x_c - k + (x_c + k) = M - 1 := by omega
    rw [hsum, Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos M) zero_lt_one)]
  have hphase_ge : 1 ≤ ‖Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (y.val : ℂ) / (M : ℂ)))) - 1‖ := by
    have harg : -(Complex.I * (2 * (Real.pi : ℂ) * (y.val : ℂ) / (M : ℂ))) =
        -(Complex.I * ((2 * Real.pi * (y.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [harg, norm_cexp_neg_I_mul_sub_one]
    have hdiv : 2 * Real.pi * (y.val : ℝ) / (M : ℝ) / 2 = Real.pi * ((y.val : ℝ) / (M : ℝ)) := by ring
    rw [hdiv]
    have hy0 : 0 ≤ (y.val : ℝ) / (M : ℝ) := by positivity
    have hy1 : (y.val : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMpos]; exact_mod_cast le_of_lt y.isLt
    have hsin := two_mul_min_le_sin_pi_mul hy0 hy1
    have hmin_ge : (1 / 4 : ℝ) ≤ min ((y.val : ℝ) / (M : ℝ)) (1 - (y.val : ℝ) / (M : ℝ)) := by
      have hM_eq : (M : ℝ) = 8 * (R : ℝ) ^ 7 := by rw [hM_def]; push_cast; ring
      refine le_min ?_ ?_
      · rw [le_div_iff₀ hMpos, hM_eq]
        have : 2 * (R : ℝ) ^ 7 ≤ (y.val : ℝ) := by exact_mod_cast hy_ge
        linarith
      · have h1 : 1 - (y.val : ℝ) / (M : ℝ) = ((M - y.val : ℕ) : ℝ) / (M : ℝ) := by
          rw [Nat.cast_sub (le_of_lt y.isLt), sub_div, div_self hMpos.ne']
        rw [h1, le_div_iff₀ hMpos, hM_eq]
        have : 2 * (R : ℝ) ^ 7 ≤ ((M - y.val : ℕ) : ℝ) := by exact_mod_cast hMy_ge
        linarith
    have hsin_pos : 0 ≤ Real.sin (Real.pi * ((y.val : ℝ) / (M : ℝ))) := by linarith
    rw [abs_of_nonneg hsin_pos]
    linarith
  have hcoord_le : ‖phaseDiffOp M u_k y‖ ≤ ‖phaseDiffOp M u_k‖ := by
    have hsq : ‖phaseDiffOp M u_k y‖ ^ 2 ≤ ‖phaseDiffOp M u_k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun i : Fin M => ‖phaseDiffOp M u_k i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ y)
    nlinarith [norm_nonneg (phaseDiffOp M u_k y), norm_nonneg (phaseDiffOp M u_k)]
  have hle1 : ‖z ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩‖ ≤ ‖phaseDiffOp M u_k y‖ := by
    simp only [phaseDiffOp, PiLp.toLp_apply, norm_mul, hu_eq]
    nlinarith [norm_nonneg (z ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩)]
  linarith

private lemma norm_pow_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) :
    ∀ (n : ℕ) (v : E), ‖(A ^ n) v‖ ≤ ‖v‖
  | 0, v => by simp
  | n + 1, v => by
    rw [pow_succ']
    change ‖A ((A ^ n) v)‖ ≤ ‖v‖
    calc
      ‖A ((A ^ n) v)‖ ≤ ‖A‖ * ‖(A ^ n) v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖v‖ := mul_le_mul hA (norm_pow_apply_le A hA n v) (norm_nonneg _) zero_le_one
      _ = ‖v‖ := one_mul _

-- Lemma 6: Truncation perturbation bound ‖v_proxy - v_true‖ ≤ 13000 log R / R^2 for R ≥ 6.
theorem truncation_error_bound (R : ℕ) (hR : 6 ≤ R) :
    letI := instM_neZero (show 1 ≤ R by omega)
    let K := instK R
    let m := instM_cycles R
    let L₀ := instL0 R
    let M := instM R
    let x₀ := instX0 R
    let N := instN R
    let v₀ := wavePacket M L₀ x₀
    ‖truncOp M N (((S_op K M) ^ m) v₀) - ((truncOp M N * S_op K M) ^ m) v₀‖ ≤
      13000 * Real.log (R : ℝ) / (R : ℝ) ^ 2 := by
  letI := instM_neZero (show 1 ≤ R by omega)
  intro K m L₀ M x₀ N v₀
  have hg := inst_geom_R6 hR
  have hm1 : 1 ≤ m := by
    have : 0 < m := by unfold m instM_cycles; positivity
    omega
  have htele := ring_telescoping (truncOp M N) (S_op K M) m hm1
  have hdiff_eq : truncOp M N (((S_op K M) ^ m) v₀) - ((truncOp M N * S_op K M) ^ m) v₀ =
      ∑ k ∈ Finset.Ico 1 m,
        ((truncOp M N * S_op K M) ^ (m - 1 - k))
          (truncOp M N (S_op K M ((1 - truncOp M N) (((S_op K M) ^ k) v₀)))) := by
    have h1 := congrArg (fun op : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) => op v₀) htele
    simpa [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.sum_apply, mul_assoc] using h1
  have hcontr : ‖truncOp M N * S_op K M‖ ≤ 1 := by
    calc
      ‖truncOp M N * S_op K M‖ ≤ ‖truncOp M N‖ * ‖S_op K M‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (truncOp_norm_le M N) (opNorm_S_op_le_one K M (by omega))
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hterm_le : ∀ k ∈ Finset.Ico 1 m,
      ‖((truncOp M N * S_op K M) ^ (m - 1 - k))
          (truncOp M N (S_op K M ((1 - truncOp M N) (((S_op K M) ^ k) v₀))))‖ ≤
        (5 / (K : ℝ)) * (500 * (R : ℝ) / ((m - k : ℕ) : ℝ)) + 2000 * (R : ℝ) / (M : ℝ) := by
    intro k hk
    have hk1 := (Finset.mem_Ico.mp hk).1
    have hkm := (Finset.mem_Ico.mp hk).2
    have ht := tail_norm_le R k hR hk1 hkm
    have hw := wraparound_norm_le R k hR hk1 hkm
    have hleak := trunc_S_leakage_le K M N (by omega) hg.2.2.2.2.1 hg.2.2.2.2.2.1 (((S_op K M) ^ k) v₀)
    have h1 : ‖((truncOp M N * S_op K M) ^ (m - 1 - k))
          (truncOp M N (S_op K M ((1 - truncOp M N) (((S_op K M) ^ k) v₀))))‖ ≤
        ‖truncOp M N (S_op K M ((1 - truncOp M N) (((S_op K M) ^ k) v₀)))‖ :=
      norm_pow_apply_le (truncOp M N * S_op K M) hcontr (m - 1 - k) _
    have h2 : (5 / (K : ℝ)) * ‖(1 - truncOp M N) (((S_op K M) ^ k) v₀)‖ ≤
        (5 / (K : ℝ)) * (500 * (R : ℝ) / ((m - k : ℕ) : ℝ)) := by
      gcongr
    linarith [hw]
  have hsum_le :
      ‖truncOp M N (((S_op K M) ^ m) v₀) - ((truncOp M N * S_op K M) ^ m) v₀‖ ≤
        (2500 * (R : ℝ) / (K : ℝ)) * (∑ d ∈ Finset.Icc 1 (m - 1), (1 / (d : ℝ))) +
          ((m - 1 : ℕ) : ℝ) * (2000 * (R : ℝ) / (M : ℝ)) := by
    rw [hdiff_eq]
    have htri := norm_sum_le (Finset.Ico 1 m)
      (fun k => ((truncOp M N * S_op K M) ^ (m - 1 - k))
        (truncOp M N (S_op K M ((1 - truncOp M N) (((S_op K M) ^ k) v₀)))))
    have hle := Finset.sum_le_sum hterm_le
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hle
    have hrew : ∑ k ∈ Finset.Ico 1 m, (5 / (K : ℝ)) * (500 * (R : ℝ) / ((m - k : ℕ) : ℝ)) =
        (2500 * (R : ℝ) / (K : ℝ)) * ∑ d ∈ Finset.Icc 1 (m - 1), (1 / (d : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_Icc]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; dsimp only at heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro d hd; simp only [Finset.mem_Icc] at hd
        exact ⟨m - d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
      · intro k _; dsimp only; ring
    linarith
  have hharm := harmonic_le_one_add_log m hm1
  have hlogm : Real.log (m : ℝ) = 4 * Real.log (R : ℝ) := by
    have hmR : (m : ℝ) = (R : ℝ) ^ 4 := by unfold m instM_cycles; push_cast; ring
    rw [hmR, Real.log_pow]
    norm_num
  have hlog6 : (1 : ℝ) < Real.log (R : ℝ) := by
    have h6R : (6 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    exact one_lt_log_six.trans_le (Real.log_le_log (by norm_num) h6R)
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKeq : (K : ℝ) = (R : ℝ) ^ 3 := by unfold K instK; push_cast; ring
  have hMeq : (M : ℝ) = 8 * (R : ℝ) ^ 7 := by unfold M instM; push_cast; ring
  have hm_le : ((m - 1 : ℕ) : ℝ) ≤ (R : ℝ) ^ 4 := by
    have : m - 1 ≤ R ^ 4 := by unfold m instM_cycles; omega
    exact_mod_cast this
  have hterm1 : (2500 * (R : ℝ) / (K : ℝ)) * (∑ d ∈ Finset.Icc 1 (m - 1), (1 / (d : ℝ))) ≤
      (2500 + 10000 * Real.log (R : ℝ)) / (R : ℝ) ^ 2 := by
    have h1 : (2500 * (R : ℝ) / (K : ℝ)) * (∑ d ∈ Finset.Icc 1 (m - 1), (1 / (d : ℝ))) ≤
        (2500 * (R : ℝ) / (K : ℝ)) * (1 + 4 * Real.log (R : ℝ)) := by
      rw [← hlogm]
      gcongr
    have h2 : (2500 * (R : ℝ) / (K : ℝ)) * (1 + 4 * Real.log (R : ℝ)) =
        (2500 + 10000 * Real.log (R : ℝ)) / (R : ℝ) ^ 2 := by
      rw [hKeq]; field_simp [hRpos.ne']; ring
    linarith
  have hterm2 : ((m - 1 : ℕ) : ℝ) * (2000 * (R : ℝ) / (M : ℝ)) ≤ 250 / (R : ℝ) ^ 2 := by
    have h1 : ((m - 1 : ℕ) : ℝ) * (2000 * (R : ℝ) / (M : ℝ)) ≤
        (R : ℝ) ^ 4 * (2000 * (R : ℝ) / (M : ℝ)) := by gcongr
    have h2 : (R : ℝ) ^ 4 * (2000 * (R : ℝ) / (M : ℝ)) = 250 / (R : ℝ) ^ 2 := by
      rw [hMeq]; field_simp [hRpos.ne']; ring
    linarith
  have hcomb : (2500 + 10000 * Real.log (R : ℝ)) / (R : ℝ) ^ 2 + 250 / (R : ℝ) ^ 2 ≤
      13000 * Real.log (R : ℝ) / (R : ℝ) ^ 2 := by
    rw [← add_div]
    gcongr
    linarith
  linarith

-- Explicit real counterexample family indexed by R ≥ 1.
def instP_C (R : ℕ) (hR : 1 ≤ R) :
    Fin (instT R) →
      EuclideanSpace ℂ (Fin (2 * instM R)) →L[ℂ] EuclideanSpace ℂ (Fin (2 * instM R)) :=
  letI := instM_neZero hR
  blochTaskProj (instK R) (instM R) (instN R)

def instP (R : ℕ) (hR : 1 ≤ R) :
    Fin (instT R) →
      EuclideanSpace ℝ (Fin (instD R)) →L[ℝ] EuclideanSpace ℝ (Fin (instD R)) :=
  fun i => realifyOp (2 * instM R) (instP_C R hR i)

def instX (R : ℕ) (hR : 1 ≤ R) :
    Fin (instT R) →
      EuclideanSpace ℝ (Fin (instD R)) →L[ℝ] EuclideanSpace ℝ (Fin (instD R)) :=
  fun i => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (instD R))) - instP R hR i

def instW0 (R : ℕ) (hR : 1 ≤ R) : EuclideanSpace ℝ (Fin (instD R)) :=
  letI := instM_neZero hR
  realify (2 * instM R) (F_embed (instM R) (wavePacket (instM R) (instL0 R) (instX0 R)))

theorem inst_admissible (R : ℕ) (hR : 6 ≤ R) :
    2 ≤ instT R ∧ 1 ≤ instM_cycles R ∧ 1 ≤ instD R ∧
    (∀ i : Fin (instT R), ‖instX R (by omega) i‖ ≤ 1) ∧
    (∀ i : Fin (instT R), instP R (by omega) i = kernelProj (instX R (by omega) i)) ∧
    ‖instW0 R (by omega)‖ = 1 := by
  letI := instM_neZero (show 1 ≤ R by omega)
  have hg := inst_geom_R6 hR
  have hX : ∀ i : Fin (instT R),
      ‖instX R (by omega) i‖ ≤ 1 ∧ instP R (by omega) i = kernelProj (instX R (by omega) i) := by
    intro i
    have hproj := realProj_of_complexProj (instP_C R (by omega) i)
      (blochTaskProj_idem (instK R) (instM R) (instN R) i)
      (blochTaskProj_sym (instK R) (instM R) (instN R) i)
    exact ⟨hproj.1, hproj.2.1⟩
  have hw0 : ‖instW0 R (by omega)‖ = 1 := by
    unfold instW0
    rw [(realify (2 * instM R)).norm_map, (F_embed (instM R)).norm_map]
    exact wavePacket_norm (instM R) (instL0 R) (instX0 R) (by unfold instL0; omega) (by omega)
  have hm_pos : 0 < instM_cycles R := by unfold instM_cycles; positivity
  have hd_pos : 0 < instD R := by unfold instD instM; positivity
  refine ⟨by unfold instT instK at *; omega, by omega, by omega,
    fun i => (hX i).1, fun i => (hX i).2, hw0⟩

theorem inst_forgetting_eq_h12 (R : ℕ) (hR : 6 ≤ R) :
    letI := instM_neZero (show 1 ≤ R by omega)
    forgetting (instX R (by omega))
        (cyclicIterate (instX R (by omega)) (instM_cycles R) (instW0 R (by omega))) =
      h12Forgetting (instK R) (instM R)
        (((truncOp (instM R) (instN R) * S_op (instK R) (instM R)) ^ (instM_cycles R))
          (wavePacket (instM R) (instL0 R) (instX0 R))) := by
  letI := instM_neZero (show 1 ≤ R by omega)
  have hg := inst_geom_R6 hR
  have hker : (fun i : Fin (instT R) => kernelProj (instX R (by omega) i)) =
      instP R (by omega) := by
    funext i
    exact ((inst_admissible R hR).2.2.2.2.1 i).symm
  have hiter : cyclicIterate (instX R (by omega)) (instM_cycles R) (instW0 R (by omega)) =
      realify (2 * instM R)
        (F_embed (instM R)
          (((truncOp (instM R) (instN R) * S_op (instK R) (instM R)) ^ (instM_cycles R))
            (wavePacket (instM R) (instL0 R) (instX0 R)))) := by
    unfold cyclicIterate cyclicOperator
    rw [hker]
    change ((composeRange (fun i => realifyOp (2 * instM R) (instP_C R (by omega) i))) ^ (instM_cycles R))
        (realify (2 * instM R) (F_embed (instM R) (wavePacket (instM R) (instL0 R) (instX0 R)))) = _
    rw [← realifyOp_composeRange, ← realifyOp_pow, realifyOp_apply]
    congr 1
    exact bloch_iterate_action (instK R) (instM R) (instN R) (by omega) (instM_cycles R) _
  rw [hiter]
  have hF_eq :
      forgetting (instX R (by omega))
        (realify (2 * instM R)
          (F_embed (instM R)
            (((truncOp (instM R) (instN R) * S_op (instK R) (instM R)) ^ (instM_cycles R))
              (wavePacket (instM R) (instL0 R) (instX0 R))))) =
      complexForgetting (instK R) (instM R) (instN R)
        (F_embed (instM R)
          (((truncOp (instM R) (instN R) * S_op (instK R) (instM R)) ^ (instM_cycles R))
            (wavePacket (instM R) (instL0 R) (instX0 R)))) := by
    unfold forgetting complexForgetting
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hproj := realProj_of_complexProj (instP_C R (by omega) i)
      (blochTaskProj_idem (instK R) (instM R) (instN R) i)
      (blochTaskProj_sym (instK R) (instM R) (instN R) i)
    unfold instX instP instD
    rw [hproj.2.2]
    rfl
  rw [hF_eq]
  apply complexForgetting_eq_h12 (instK R) (instM R) (instN R) hg.1
  have hm_pos : 0 < instM_cycles R := by unfold instM_cycles; positivity
  obtain ⟨m', hm'⟩ : ∃ m', instM_cycles R = m' + 1 := ⟨instM_cycles R - 1, by omega⟩
  rw [hm', pow_succ']
  ext x
  change truncOp (instM R) (instN R)
      (truncOp (instM R) (instN R)
        (S_op (instK R) (instM R)
          (((truncOp (instM R) (instN R) * S_op (instK R) (instM R)) ^ m')
            (wavePacket (instM R) (instL0 R) (instX0 R))))) x =
      truncOp (instM R) (instN R)
        (S_op (instK R) (instM R)
          (((truncOp (instM R) (instN R) * S_op (instK R) (instM R)) ^ m')
            (wavePacket (instM R) (instL0 R) (instX0 R)))) x
  simp only [truncOp_apply]
  split_ifs <;> rfl

-- Step 7: Quantitative lower bound for all R ≥ 13_000_000.
theorem instance_forgetting_lower (R : ℕ) (hR : 13000000 ≤ R) :
    (1 / 1874048 : ℝ) * (((instT R : ℝ) / (instM_cycles R : ℝ)) * Real.log (R : ℝ)) ≤
      forgetting (instX R (by omega))
        (cyclicIterate (instX R (by omega)) (instM_cycles R) (instW0 R (by omega))) := by
  letI := instM_neZero (show 1 ≤ R by omega)
  have hR6 : 6 ≤ R := by omega
  have hg := inst_geom_R6 hR6
  rw [inst_forgetting_eq_h12 R hR6]
  let K := instK R
  let m := instM_cycles R
  let L₀ := instL0 R
  let M := instM R
  let x₀ := instX0 R
  let N := instN R
  let v₀ := wavePacket M L₀ x₀
  let v_proxy := truncOp M N (((S_op K M) ^ m) v₀)
  let v_true := ((truncOp M N * S_op K M) ^ m) v₀
  have hproxy := (proxy_forgetting_lower R K m L₀ M x₀ (by omega) (by omega) hg.2.1 rfl
    hg.2.2.1 hg.2.2.2.1).2
  have hN_eq : x₀ + m + 2 * L₀ - 1 = N := hg.2.2.2.2.2.2.1.symm
  rw [hN_eq] at hproxy
  have htail : ‖v_proxy - v_true‖ ≤ 13000 * Real.log (R : ℝ) / (R : ℝ) ^ 2 :=
    truncation_error_bound R hR6
  have hrev := sqrt_h12Forgetting_reverse_triangle K M v_proxy v_true
  have hdelta_le := sqrt_h12Forgetting_le_norm K M (v_proxy - v_true)
  have hsqrt_ge : (1 / 484 : ℝ) * Real.sqrt (Real.log (R : ℝ) / (R : ℝ)) -
      13000 * Real.log (R : ℝ) / (R : ℝ) ^ 2 ≤ Real.sqrt (h12Forgetting K M v_true) := by
    linarith
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nonneg : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  have hlog_le_R : Real.log (R : ℝ) ≤ (R : ℝ) :=
    (Real.log_le_sub_one_of_pos hRpos).trans (by linarith)
  have herr_small : 13000 * Real.log (R : ℝ) / (R : ℝ) ^ 2 ≤
      (1 / 968 : ℝ) * Real.sqrt (Real.log (R : ℝ) / (R : ℝ)) := by
    have h1 : Real.sqrt (Real.log (R : ℝ)) ≤ Real.sqrt (R : ℝ) := Real.sqrt_le_sqrt hlog_le_R
    have hRbig : (13000 * 968 : ℝ) ≤ (R : ℝ) := by
      have : (13000000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      linarith
    have h2 : (13000 * 968 : ℝ) * Real.sqrt (Real.log (R : ℝ)) ≤ (R : ℝ) * Real.sqrt (R : ℝ) :=
      mul_le_mul hRbig h1 (Real.sqrt_nonneg _) hRpos.le
    have h3 : (13000 * 968 : ℝ) * Real.log (R : ℝ) ≤
        (R : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (Real.log (R : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (Real.log (R : ℝ)))
      have hsq : Real.sqrt (Real.log (R : ℝ)) * Real.sqrt (Real.log (R : ℝ)) = Real.log (R : ℝ) :=
        Real.mul_self_sqrt hlog_nonneg
      nlinarith [hm, hsq]
    rw [Real.sqrt_div hlog_nonneg]
    have hdiv : (13000 * Real.log (R : ℝ) / (R : ℝ) ^ 2) * (968 * (R : ℝ) ^ 2) ≤
        ((1 / 968 : ℝ) * (Real.sqrt (Real.log (R : ℝ)) / Real.sqrt (R : ℝ))) * (968 * (R : ℝ) ^ 2) := by
      have hL : (13000 * Real.log (R : ℝ) / (R : ℝ) ^ 2) * (968 * (R : ℝ) ^ 2) =
          (13000 * 968 : ℝ) * Real.log (R : ℝ) := by field_simp [hRpos.ne']
      have hR' : ((1 / 968 : ℝ) * (Real.sqrt (Real.log (R : ℝ)) / Real.sqrt (R : ℝ))) * (968 * (R : ℝ) ^ 2) =
          (R : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (Real.log (R : ℝ)) := by
        have hsqR : Real.sqrt (R : ℝ) ^ 2 = (R : ℝ) := Real.sq_sqrt hRpos.le
        field_simp [hRpos.ne', (Real.sqrt_pos.mpr hRpos).ne']
        rw [hsqR]
      linarith
    exact le_of_mul_le_mul_right hdiv (by positivity)
  have hsqrt_half : (1 / 968 : ℝ) * Real.sqrt (Real.log (R : ℝ) / (R : ℝ)) ≤
      Real.sqrt (h12Forgetting K M v_true) := by
    linarith
  have hF_ge : (1 / 937024 : ℝ) * (Real.log (R : ℝ) / (R : ℝ)) ≤ h12Forgetting K M v_true := by
    have hsq := pow_le_pow_left₀ (by positivity) hsqrt_half 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (h12Forgetting_nonneg K M v_true)] at hsq
    have h968 : (1 / 968 : ℝ) ^ 2 = 1 / 937024 := by norm_num
    linarith
  have hTm : (instT R : ℝ) / (instM_cycles R : ℝ) ≤ 2 / (R : ℝ) := by
    have hTeq : (instT R : ℝ) = (R : ℝ) ^ 3 + 1 := by unfold instT; push_cast; ring
    have hmeq : (instM_cycles R : ℝ) = (R : ℝ) ^ 4 := by unfold instM_cycles; push_cast; ring
    rw [hTeq, hmeq, div_le_div_iff₀ (by positivity) hRpos]
    have h1 : (1 : ℝ) ≤ (R : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
      nlinarith
    nlinarith
  have hfinal : (1 / 1874048 : ℝ) * (((instT R : ℝ) / (instM_cycles R : ℝ)) * Real.log (R : ℝ)) ≤
      (1 / 937024 : ℝ) * (Real.log (R : ℝ) / (R : ℝ)) := by
    have h1 : ((instT R : ℝ) / (instM_cycles R : ℝ)) * Real.log (R : ℝ) ≤
        (2 / (R : ℝ)) * Real.log (R : ℝ) := mul_le_mul_of_nonneg_right hTm hlog_nonneg
    have h2 : (1 / 1874048 : ℝ) * ((2 / (R : ℝ)) * Real.log (R : ℝ)) =
        (1 / 937024 : ℝ) * (Real.log (R : ℝ) / (R : ℝ)) := by ring
    linarith
  exact hfinal.trans hF_ge

-- Full negation of the frozen FRL-501 v1 universal CT/m conjecture.
theorem disproof_square :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (T m d : ℕ), 2 ≤ T → 1 ≤ m → 1 ≤ d →
      ∀ (X : Fin T → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖X i‖ ≤ 1) →
      ∀ (w₀ : EuclideanSpace ℝ (Fin d)), ‖w₀‖ = 1 →
        forgetting X (cyclicIterate X m w₀) ≤ C * ((T : ℝ) / (m : ℝ)) := by
  rintro ⟨C, hC, hbound⟩
  let R : ℕ := max 13000000 (Nat.ceil (Real.exp (1874048 * C)) + 1)
  have hR13 : 13000000 ≤ R := le_max_left _ _
  have hR6 : 6 ≤ R := by omega
  have hR_exp : Real.exp (1874048 * C) < (R : ℝ) := by
    have h1 : Real.exp (1874048 * C) ≤ (Nat.ceil (Real.exp (1874048 * C)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (Real.exp (1874048 * C)) + 1 ≤ R := le_max_right _ _
    have h3 : ((Nat.ceil (Real.exp (1874048 * C)) : ℝ) + 1) ≤ (R : ℝ) := by exact_mod_cast h2
    linarith
  have hlog_gt : 1874048 * C < Real.log (R : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr (by omega))]
    exact hR_exp
  have hadm := inst_admissible R hR6
  have hup := hbound (instT R) (instM_cycles R) (instD R)
    hadm.1 hadm.2.1 hadm.2.2.1 (instX R (by omega)) hadm.2.2.2.1
    (instW0 R (by omega)) hadm.2.2.2.2.2
  have hlow := instance_forgetting_lower R hR13
  have hTm_pos : (0 : ℝ) < (instT R : ℝ) / (instM_cycles R : ℝ) := by
    have hTpos : (0 : ℝ) < (instT R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmpos : (0 : ℝ) < (instM_cycles R : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hstrict : C * ((instT R : ℝ) / (instM_cycles R : ℝ)) <
      (1 / 1874048 : ℝ) * (((instT R : ℝ) / (instM_cycles R : ℝ)) * Real.log (R : ℝ)) := by
    have h1 : (1 / 1874048 : ℝ) * (1874048 * C) < (1 / 1874048 : ℝ) * Real.log (R : ℝ) := by
      gcongr
    have h2 : (1 / 1874048 : ℝ) * (1874048 * C) = C := by ring
    have h3 : C * ((instT R : ℝ) / (instM_cycles R : ℝ)) <
        ((1 / 1874048 : ℝ) * Real.log (R : ℝ)) * ((instT R : ℝ) / (instM_cycles R : ℝ)) :=
      mul_lt_mul_of_pos_right (by linarith) hTm_pos
    linarith
  linarith

theorem disproof_universal :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (T m d : ℕ), 2 ≤ T → 1 ≤ m → 1 ≤ d →
      ∀ (rows : Fin T → ℕ), (∀ i, 1 ≤ rows i) →
      ∀ (X : (i : Fin T) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (rows i))),
        (∀ i, ‖X i‖ ≤ 1) →
      ∀ (w₀ : EuclideanSpace ℝ (Fin d)), ‖w₀‖ = 1 →
        forgetting X (cyclicIterate X m w₀) ≤ C * ((T : ℝ) / (m : ℝ)) := by
  rintro ⟨C, hC, hbound⟩
  apply disproof_square
  refine ⟨C, hC, fun T m d hT hm hd X hX w₀ hw₀ => ?_⟩
  exact hbound T m d hT hm hd (fun _ => d) (fun _ => hd) X hX w₀ hw₀

end

end FrontierRL.CyclicForgetting501

namespace FrontierRL.CyclicForgetting501.Certificate

noncomputable section

def projections : Prop :=
  (∀ (D : ℕ) (z : EuclideanSpace ℂ (Fin D)), ‖realify D z‖ = ‖z‖) ∧
  (∀ (D : ℕ) (u v : EuclideanSpace ℂ (Fin D)),
    inner ℝ (realify D u) (realify D v) = (inner ℂ u v).re) ∧
  (∀ (R : ℕ) (hR : 6 ≤ R),
    instD R = 32 * R ^ 7 ∧
    2 ≤ instT R ∧ 1 ≤ instM_cycles R ∧ 1 ≤ instD R ∧
    (∀ i : Fin (instT R), ‖instX R (by omega) i‖ ≤ 1) ∧
    (∀ i : Fin (instT R),
      instP R (by omega) i = (LinearMap.ker (instX R (by omega) i).toLinearMap).starProjection) ∧
    ‖instW0 R (by omega)‖ = 1 ∧
    cyclicOperator (instX R (by omega)) =
      (List.ofFn (fun i => kernelProj (instX R (by omega) i))).reverse.foldl
        ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (instD R)))))

theorem checkedProjections : projections := by
  refine ⟨fun D z => (realify D).norm_map z, realify_inner, fun R hR => ?_⟩
  have hadm := inst_admissible R hR
  refine ⟨instD_eq R, hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1, hadm.2.2.2.2.1,
    hadm.2.2.2.2.2, composeRange_eq_list_foldl _⟩

def blochForgetting : Prop :=
  ∀ (K M N : ℕ) [NeZero M], 2 ≤ K →
    (∀ v : EuclideanSpace ℂ (Fin M), ‖dft M v‖ = ‖v‖) ∧
    (∀ v : EuclideanSpace ℂ (Fin M), (dft M).symm (dft M v) = v) ∧
    (∀ v : EuclideanSpace ℂ (Fin M),
      composeRange (P_bloch K M) (F_embed M v) = F_embed M (S_op K M v)) ∧
    (∀ v : EuclideanSpace ℂ (Fin M),
      P_cutoff M N (F_embed M v) = F_embed M (truncOp M N v)) ∧
    (∀ (m : ℕ) (v₀ : EuclideanSpace ℂ (Fin M)),
      ((composeRange (blochTaskProj K M N)) ^ m) (F_embed M v₀) =
        F_embed M (((truncOp M N * S_op K M) ^ m) v₀)) ∧
    (∀ v : EuclideanSpace ℂ (Fin M), truncOp M N v = v →
      complexForgetting K M N (F_embed M v) =
        (2 * (K : ℝ) / ((K + 1 : ℕ) : ℝ)) *
          ∑ q : Fin M, freq M q * (1 - freq M q) * ‖dft M v q‖ ^ 2)

theorem checkedBlochForgetting : blochForgetting := by
  intro K M N _ hK
  refine ⟨fun v => (dft M).norm_map v, fun v => (dft M).symm_apply_apply v,
    fun v => bloch_cycle_action K M (by omega) v, P_cutoff_F_embed M N,
    fun m v₀ => bloch_iterate_action K M N (by omega) m v₀,
    fun v hv => complexForgetting_eq_h12 K M N hK v hv⟩

def shiftApprox : Prop :=
  ∀ (R K m L₀ M x₀ : ℕ) [NeZero M],
    1 ≤ R → 1 ≤ K → m = R * K → L₀ = 152 * R → 8 * L₀ ≤ M → x₀ + m + 3 * L₀ ≤ M →
    ‖wavePacket M L₀ x₀‖ = 1 ∧
    (∀ x : Fin M, x₀ + L₀ - 1 ≤ x.val → x.val ≤ x₀ + 2 * L₀ - 2 →
      1 / (2 * Real.sqrt (L₀ : ℝ)) ≤ (wavePacket M L₀ x₀ x).re ∧
      (wavePacket M L₀ x₀ x).im = 0) ∧
    (∀ x : Fin M,
      ‖(((S_op K M) ^ m) (wavePacket M L₀ x₀) - ((S0_op M) ^ m) (wavePacket M L₀ x₀)) x‖ <
        1 / (4 * Real.sqrt (L₀ : ℝ)))

theorem checkedShiftApprox : shiftApprox := by
  intro R K m L₀ M x₀ _ hR hK hm hL0 hM hx0
  have hL2 : 2 ≤ L₀ := by omega
  refine ⟨wavePacket_norm M L₀ x₀ hL2 (by omega), ?_, ?_⟩
  · intro x hx1 hx2
    have h := wavePacket_middle_lower M L₀ x₀ hL2 (by omega) x hx1 hx2
    exact ⟨h.1, h.2.1⟩
  · intro x
    exact proxy_linf_error R K m L₀ M x₀ hR hK hm hL0 hM x

def cliffBlowup : Prop :=
  (∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ (H : ℕ), 1 ≤ H →
    ∑ h ∈ Finset.Icc 1 H, Real.sin (Real.pi * p * (h : ℝ)) ^ 2 / (h : ℝ) ^ 2 ≤
      24 * p * (1 - p)) ∧
  (∀ (R K m L₀ M x₀ : ℕ) [NeZero M],
    1 ≤ R → 1 ≤ K → m = R * K → L₀ = 152 * R → 8 * L₀ ≤ M → x₀ + m + 3 * L₀ ≤ M →
    Real.log (R : ℝ) / (234000 * (R : ℝ)) ≤
      h12Forgetting K M (truncOp M (x₀ + m + 2 * L₀ - 1) (((S_op K M) ^ m) (wavePacket M L₀ x₀))))

theorem checkedCliffBlowup : cliffBlowup := by
  refine ⟨fun p hp0 hp1 H _ => sin_sq_div_sq_sum_le p hp0 hp1 H, ?_⟩
  intro R K m L₀ M x₀ _ hR hK hm hL0 hM hx0
  exact (proxy_forgetting_lower R K m L₀ M x₀ hR hK hm hL0 hM hx0).1

def tailError : Prop :=
  (∀ (M : ℕ) (A B : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) (m : ℕ), 1 ≤ m →
    A * B ^ m - (A * B) ^ m =
      ∑ k ∈ Finset.Ico 1 m, (A * B) ^ (m - 1 - k) * A * B * (1 - A) * B ^ k) ∧
  (∀ (R : ℕ) (hR : 6 ≤ R),
    letI := instM_neZero (show 1 ≤ R by omega)
    ‖truncOp (instM R) (instN R)
        (((S_op (instK R) (instM R)) ^ (instM_cycles R))
          (wavePacket (instM R) (instL0 R) (instX0 R))) -
      ((truncOp (instM R) (instN R) * S_op (instK R) (instM R)) ^ (instM_cycles R))
        (wavePacket (instM R) (instL0 R) (instX0 R))‖ ≤
      13000 * Real.log (R : ℝ) / (R : ℝ) ^ 2)

theorem checkedTailError : tailError :=
  ⟨fun _ A B m hm => ring_telescoping A B m hm, truncation_error_bound⟩

def disproof : Prop :=
  (∀ (R : ℕ) (hR : 13000000 ≤ R),
    (1 / 1874048 : ℝ) * (((instT R : ℝ) / (instM_cycles R : ℝ)) * Real.log (R : ℝ)) ≤
      forgetting (instX R (by omega))
        (cyclicIterate (instX R (by omega)) (instM_cycles R) (instW0 R (by omega)))) ∧
  (¬ ∃ C : ℝ, 0 < C ∧
    ∀ (T m d : ℕ), 2 ≤ T → 1 ≤ m → 1 ≤ d →
    ∀ (rows : Fin T → ℕ), (∀ i, 1 ≤ rows i) →
    ∀ (X : (i : Fin T) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (rows i))),
      (∀ i, ‖X i‖ ≤ 1) →
    ∀ (w₀ : EuclideanSpace ℝ (Fin d)), ‖w₀‖ = 1 →
      forgetting X (cyclicIterate X m w₀) ≤ C * ((T : ℝ) / (m : ℝ))) ∧
  (¬ ∃ C : ℝ, 0 < C ∧
    ∀ (T m d : ℕ), 2 ≤ T → 1 ≤ m → 1 ≤ d →
    ∀ (X : Fin T → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖X i‖ ≤ 1) →
    ∀ (w₀ : EuclideanSpace ℝ (Fin d)), ‖w₀‖ = 1 →
      forgetting X (cyclicIterate X m w₀) ≤ C * ((T : ℝ) / (m : ℝ)))

theorem checkedDisproof : disproof :=
  ⟨instance_forgetting_lower, disproof_universal, disproof_square⟩

end

end FrontierRL.CyclicForgetting501.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.CyclicForgetting501.Certificate.projections := FrontierRL.CyclicForgetting501.Certificate.checkedProjections
#print axioms FrontierRL.CyclicForgetting501.Certificate.checkedProjections
example : FrontierRL.CyclicForgetting501.Certificate.blochForgetting := FrontierRL.CyclicForgetting501.Certificate.checkedBlochForgetting
#print axioms FrontierRL.CyclicForgetting501.Certificate.checkedBlochForgetting
example : FrontierRL.CyclicForgetting501.Certificate.shiftApprox := FrontierRL.CyclicForgetting501.Certificate.checkedShiftApprox
#print axioms FrontierRL.CyclicForgetting501.Certificate.checkedShiftApprox
example : FrontierRL.CyclicForgetting501.Certificate.cliffBlowup := FrontierRL.CyclicForgetting501.Certificate.checkedCliffBlowup
#print axioms FrontierRL.CyclicForgetting501.Certificate.checkedCliffBlowup
example : FrontierRL.CyclicForgetting501.Certificate.tailError := FrontierRL.CyclicForgetting501.Certificate.checkedTailError
#print axioms FrontierRL.CyclicForgetting501.Certificate.checkedTailError
example : FrontierRL.CyclicForgetting501.Certificate.disproof := FrontierRL.CyclicForgetting501.Certificate.checkedDisproof
#print axioms FrontierRL.CyclicForgetting501.Certificate.checkedDisproof


-- Formal proof of exact asymptotic optimality of the finite-horizon Gittins
-- index strategy for unit-variance Gaussian multi-armed bandits with arbitrary
-- fixed proper independent Gaussian priors (FRL-335).

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace FrontierRL.Gittins335


-- ============================================================================
-- Section 1.1: Standard Normal Density and Upper Tail
-- ============================================================================

noncomputable def stdNormalPDF (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

noncomputable def stdNormalTail (u : ℝ) : ℝ :=
  ∫ x in Set.Ioi u, stdNormalPDF x

lemma stdNormalPDF_eq (x : ℝ) :
    stdNormalPDF x = (√(2 * π))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [stdNormalPDF, gaussianPDFReal]

lemma stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

lemma stdNormalPDF_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x :=
  (stdNormalPDF_pos x).le

@[fun_prop]
lemma continuous_stdNormalPDF : Continuous stdNormalPDF := by
  have h : stdNormalPDF = fun x => (√(2 * π))⁻¹ * Real.exp (-(x ^ 2) / 2) :=
    funext stdNormalPDF_eq
  rw [h]
  fun_prop

@[fun_prop]
lemma measurable_stdNormalPDF : Measurable stdNormalPDF :=
  continuous_stdNormalPDF.measurable

@[fun_prop]
lemma integrable_stdNormalPDF : Integrable stdNormalPDF :=
  integrable_gaussianPDFReal 0 1

lemma hasDerivAt_stdNormalPDF (x : ℝ) :
    HasDerivAt stdNormalPDF (-x * stdNormalPDF x) x := by
  have hfun : stdNormalPDF = fun t => (√(2 * π))⁻¹ * Real.exp (-(t ^ 2) / 2) :=
    funext stdNormalPDF_eq
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert (hsq.neg.div_const 2) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2) * (-x)) x := h1.exp
  convert h2.const_mul (√(2 * π))⁻¹ using 1
  ring

lemma tendsto_stdNormalPDF_atTop :
    Tendsto stdNormalPDF atTop (𝓝 0) := by
  have hfun : stdNormalPDF = fun x => (√(2 * π))⁻¹ * Real.exp (-(x ^ 2) / 2) :=
    funext stdNormalPDF_eq
  rw [hfun]
  have h1 : Tendsto (fun x : ℝ => -(x ^ 2) / 2) atTop atBot := by
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hdiv : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      hsq.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have hneg : Tendsto (fun x : ℝ => -(x ^ 2 / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hdiv
    refine hneg.congr (fun x => ?_)
    ring
  have h2 : Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  simpa using h2.const_mul (√(2 * π))⁻¹

lemma stdNormalTail_nonneg (u : ℝ) : 0 ≤ stdNormalTail u :=
  setIntegral_nonneg measurableSet_Ioi (fun x _ => stdNormalPDF_nonneg x)

lemma stdNormalTail_eq_gaussianReal_Ioi (u : ℝ) :
    stdNormalTail u = (gaussianReal 0 1).real (Set.Ioi u) := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioi u)]
  change stdNormalTail u = (ENNReal.ofReal (stdNormalTail u)).toReal
  rw [ENNReal.toReal_ofReal (stdNormalTail_nonneg u)]

lemma stdNormalTail_eq_gaussianReal_Ici (u : ℝ) :
    stdNormalTail u = (gaussianReal 0 1).real (Set.Ici u) := by
  rw [stdNormalTail_eq_gaussianReal_Ioi, Measure.real, Measure.real]
  congr 1
  have hno : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal one_ne_zero
  have hset : Set.Ici u = Set.Ioi u ∪ {u} := by
    ext x
    simp [le_iff_lt_or_eq, or_comm]
  have h1 : (gaussianReal 0 1) (Set.Ioi u) ≤ (gaussianReal 0 1) (Set.Ici u) :=
    measure_mono Set.Ioi_subset_Ici_self
  have h2 : (gaussianReal 0 1) (Set.Ici u) ≤ (gaussianReal 0 1) (Set.Ioi u) := by
    calc (gaussianReal 0 1) (Set.Ici u)
        = (gaussianReal 0 1) (Set.Ioi u ∪ {u}) := by rw [hset]
      _ ≤ (gaussianReal 0 1) (Set.Ioi u) + (gaussianReal 0 1) {u} := measure_union_le _ _
      _ = (gaussianReal 0 1) (Set.Ioi u) := by rw [measure_singleton, add_zero]
  exact le_antisymm h1 h2

lemma hasDerivAt_stdNormalTail (u : ℝ) :
    HasDerivAt stdNormalTail (-stdNormalPDF u) u := by
  have h0 : ∀ x : ℝ, stdNormalTail x = stdNormalTail 0 - ∫ t in (0 : ℝ)..x, stdNormalPDF t := by
    intro x
    have hsub : (∫ t in Set.Ioi (0 : ℝ), stdNormalPDF t) -
        (∫ t in Set.Ioi x, stdNormalPDF t) = ∫ t in (0 : ℝ)..x, stdNormalPDF t := by
      rcases le_total 0 x with hx | hx
      · rw [intervalIntegral.integral_of_le hx]
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) := Set.Ioc_disjoint_Ioi le_rfl
        have hunion : Set.Ioc (0 : ℝ) x ∪ Set.Ioi x = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hx
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioi
          integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn]
        ring
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
        have hdisj : Disjoint (Set.Ioc x 0) (Set.Ioi (0 : ℝ)) := Set.Ioc_disjoint_Ioi le_rfl
        have hunion : Set.Ioc x 0 ∪ Set.Ioi (0 : ℝ) = Set.Ioi x := Set.Ioc_union_Ioi_eq_Ioi hx
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioi
          integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn]
        ring
    change (∫ t in Set.Ioi x, stdNormalPDF t) =
      (∫ t in Set.Ioi (0 : ℝ), stdNormalPDF t) - ∫ t in (0 : ℝ)..x, stdNormalPDF t
    linarith [hsub]
  have hfun : stdNormalTail = fun x => stdNormalTail 0 - ∫ t in (0 : ℝ)..x, stdNormalPDF t :=
    funext h0
  rw [hfun]
  have hd : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, stdNormalPDF t) (stdNormalPDF u) u :=
    intervalIntegral.integral_hasDerivAt_right
      (integrable_stdNormalPDF.intervalIntegrable)
      (continuous_stdNormalPDF.stronglyMeasurableAtFilter volume (𝓝 u))
      continuous_stdNormalPDF.continuousAt
  simpa using (hasDerivAt_const u (stdNormalTail 0)).sub hd

lemma tendsto_stdNormalTail_atTop :
    Tendsto stdNormalTail atTop (𝓝 0) := by
  have h_all : Tendsto (fun x : ℝ => ∫ t in Set.Iic x, stdNormalPDF t) atTop
      (𝓝 (∫ t : ℝ, stdNormalPDF t)) := by
    have h_ind : ∀ x : ℝ, ∫ t in Set.Iic x, stdNormalPDF t =
        ∫ t, (Set.Iic x).indicator stdNormalPDF t := fun x =>
      (integral_indicator measurableSet_Iic).symm
    simp_rw [h_ind]
    refine tendsto_integral_filter_of_dominated_convergence stdNormalPDF
      (Eventually.of_forall (fun x =>
        (measurable_stdNormalPDF.indicator measurableSet_Iic).aestronglyMeasurable))
      (Eventually.of_forall (fun x => ae_of_all _ (fun t => by
        rw [Real.norm_eq_abs]
        by_cases ht : t ∈ Set.Iic x
        · simp [Set.indicator_of_mem ht, abs_of_nonneg (stdNormalPDF_nonneg t)]
        · simp [Set.indicator_of_notMem ht, stdNormalPDF_nonneg t])))
      integrable_stdNormalPDF
      (ae_of_all _ (fun t => tendsto_const_nhds.congr' (by
        filter_upwards [Ici_mem_atTop t] with x hx
        exact (Set.indicator_of_mem (Set.mem_Iic.2 (Set.mem_Ici.1 hx)) stdNormalPDF).symm)))
  have h_one : ∫ t : ℝ, stdNormalPDF t = 1 :=
    integral_gaussianPDFReal_eq_one 0 one_ne_zero
  rw [h_one] at h_all
  have h_sub : ∀ x : ℝ, stdNormalTail x = 1 - ∫ t in Set.Iic x, stdNormalPDF t := by
    intro x
    have hcompl : (Set.Iic x)ᶜ = Set.Ioi x := Set.compl_Iic
    have hsum := MeasureTheory.integral_add_compl (measurableSet_Iic (a := x)) integrable_stdNormalPDF
    rw [hcompl, h_one] at hsum
    change ∫ t in Set.Ioi x, stdNormalPDF t = 1 - ∫ t in Set.Iic x, stdNormalPDF t
    linarith [hsum]
  have hfun : stdNormalTail = fun x => 1 - ∫ t in Set.Iic x, stdNormalPDF t := funext h_sub
  rw [hfun]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_all

-- ============================================================================
-- Section 1.2: Lemma 2 — Gaussian Chernoff & Truncated Expectation Bounds
-- ============================================================================

-- Lemma 2(1): Chernoff tail bound (using <= at u = 0 per referee note 1).
lemma gaussian_chernoff_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : P.map W = gaussianReal 0 1) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ W ω} ≤ Real.exp (-(u ^ 2) / 2) := by
  have hWm : AEMeasurable W P :=
    aemeasurable_of_map_neZero (by rw [hW]; infer_instance)
  have hsub : {ω | u ≤ W ω} ⊆ {ω | Real.exp (u ^ 2) ≤ Real.exp (u * W ω)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    apply Real.exp_le_exp.2
    nlinarith
  have hint_exp : Integrable (fun ω => Real.exp (u * W ω)) P := by
    have h1 : Integrable (fun x : ℝ => Real.exp (u * x)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal u
    rw [← hW] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable hWm).1 h1
  have hmgf : ∫ ω, Real.exp (u * W ω) ∂P = Real.exp (u ^ 2 / 2) := by
    have hm := mgf_gaussianReal hW u
    simpa [mgf] using hm
  have hmarkov : Real.exp (u ^ 2) * P.real {ω | Real.exp (u ^ 2) ≤ Real.exp (u * W ω)} ≤
      ∫ ω, Real.exp (u * W ω) ∂P := by
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all P (fun ω => (Real.exp_pos _).le))
      hint_exp (Real.exp (u ^ 2))
  have hmono : P.real {ω | u ≤ W ω} ≤ P.real {ω | Real.exp (u ^ 2) ≤ Real.exp (u * W ω)} :=
    measureReal_mono hsub
  have hmul : Real.exp (u ^ 2) * P.real {ω | u ≤ W ω} ≤ Real.exp (u ^ 2 / 2) := by
    calc Real.exp (u ^ 2) * P.real {ω | u ≤ W ω}
        ≤ Real.exp (u ^ 2) * P.real {ω | Real.exp (u ^ 2) ≤ Real.exp (u * W ω)} :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ ≤ ∫ ω, Real.exp (u * W ω) ∂P := hmarkov
      _ = Real.exp (u ^ 2 / 2) := hmgf
  have hexp_pos : 0 < Real.exp (u ^ 2) := Real.exp_pos _
  rw [← le_div_iff₀' hexp_pos] at hmul
  calc P.real {ω | u ≤ W ω}
      ≤ Real.exp (u ^ 2 / 2) / Real.exp (u ^ 2) := hmul
    _ = Real.exp (u ^ 2 / 2 - u ^ 2) := (Real.exp_sub _ _).symm
    _ = Real.exp (-(u ^ 2) / 2) := by congr 1; ring

lemma gaussian_chernoff_gt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : P.map W = gaussianReal 0 1) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u < W ω} ≤ Real.exp (-(u ^ 2) / 2) := by
  have hsub : {ω | u < W ω} ⊆ {ω | u ≤ W ω} := fun _ (h : u < W _) => le_of_lt h
  exact (measureReal_mono hsub).trans (gaussian_chernoff_ge hW hu)

lemma integrable_mul_stdNormalPDF_of_integrable {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x : ℝ => stdNormalPDF x * f x) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hf
  have hpdf : gaussianPDF 0 1 = fun x => (((stdNormalPDF x).toNNReal : ℝ≥0) : ℝ≥0∞) := by
    ext x
    simp [gaussianPDF, stdNormalPDF, ENNReal.ofReal]
  rw [hpdf] at hf
  have hmeas : AEMeasurable (fun x : ℝ => (stdNormalPDF x).toNNReal) volume :=
    (measurable_stdNormalPDF.real_toNNReal).aemeasurable
  have h2 := (integrable_withDensity_iff_integrable_smul₀ hmeas).1 hf
  refine h2.congr (ae_of_all _ (fun x => ?_))
  simp [NNReal.smul_def, Real.coe_toNNReal _ (stdNormalPDF_nonneg x), smul_eq_mul]

lemma integrable_id_mul_stdNormalPDF :
    Integrable (fun x : ℝ => x * stdNormalPDF x) := by
  have hmem : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by
    rw [← memLp_one_iff_integrable]
    exact memLp_id_gaussianReal 1
  refine (integrable_mul_stdNormalPDF_of_integrable hmem).congr (ae_of_all _ (fun x => mul_comm _ _))

lemma integrable_max_sub_gaussianReal (r : ℝ) :
    Integrable (fun x : ℝ => max (x - r) 0) (gaussianReal 0 1) := by
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by
    rw [← memLp_one_iff_integrable]
    exact memLp_id_gaussianReal 1
  have hsub : Integrable (fun x : ℝ => x - r) (gaussianReal 0 1) :=
    hid.sub (integrable_const r)
  exact hsub.sup (integrable_const 0)

lemma integral_Ioi_mul_stdNormalPDF (r : ℝ) :
    ∫ x in Set.Ioi r, x * stdNormalPDF x = stdNormalPDF r := by
  have hd : ∀ x ∈ Set.Ici r, HasDerivAt (fun t => -stdNormalPDF t) (x * stdNormalPDF x) x := by
    intro x _
    convert (hasDerivAt_stdNormalPDF x).neg using 1
    ring
  have ht : Tendsto (fun t => -stdNormalPDF t) atTop (𝓝 0) := by
    simpa using tendsto_stdNormalPDF_atTop.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd integrable_id_mul_stdNormalPDF.integrableOn ht
  linarith

-- Lemma 2(2a): E[(W - r)_+] = phi(r) - r * PhiBar(r).
lemma gaussian_trunc_exp_eq_pdf_sub (r : ℝ) :
    ∫ x, max (x - r) 0 ∂gaussianReal 0 1 = stdNormalPDF r - r * stdNormalTail r := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hsplit : (∫ x, stdNormalPDF x • max (x - r) 0) =
      (∫ x in Set.Ioi r, stdNormalPDF x * (x - r)) +
      (∫ x in (Set.Ioi r)ᶜ, stdNormalPDF x * max (x - r) 0) := by
    have hint : Integrable (fun x => stdNormalPDF x * max (x - r) 0) :=
      integrable_mul_stdNormalPDF_of_integrable (integrable_max_sub_gaussianReal r)
    simp_rw [smul_eq_mul]
    rw [← MeasureTheory.integral_add_compl measurableSet_Ioi hint]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    rw [max_eq_left (sub_nonneg.2 (le_of_lt hx))]
  have hzero : ∫ x in (Set.Ioi r)ᶜ, stdNormalPDF x * max (x - r) 0 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero (fun x hx => ?_)
    have hle : x ≤ r := not_lt.1 hx
    rw [max_eq_right (sub_nonpos.2 hle), mul_zero]
  have heq : (∫ x, gaussianPDFReal 0 1 x • max (x - r) 0) =
      ∫ x in Set.Ioi r, (x * stdNormalPDF x - r * stdNormalPDF x) := by
    change (∫ x, stdNormalPDF x • max (x - r) 0) = _
    rw [hsplit, hzero, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    ring
  rw [heq, integral_sub integrable_id_mul_stdNormalPDF.integrableOn
    (integrable_stdNormalPDF.const_mul r).integrableOn,
    integral_Ioi_mul_stdNormalPDF, integral_const_mul]
  rfl

-- Lemma 2(2b): E[(W - r)_+] = int_r^infty PhiBar(t) dt (Tonelli).
lemma gaussian_trunc_exp_eq_integral_tail (r : ℝ) :
    ∫ x, max (x - r) 0 ∂gaussianReal 0 1 = ∫ t in Set.Ioi r, stdNormalTail t := by
  have h_lint : ∫⁻ t in Set.Ioi r, ENNReal.ofReal (stdNormalTail t) =
      ENNReal.ofReal (∫ x, max (x - r) 0 ∂gaussianReal 0 1) := by
    have hstep1 : ∀ t : ℝ, ENNReal.ofReal (stdNormalTail t) =
        ∫⁻ x in Set.Ioi t, ENNReal.ofReal (stdNormalPDF x) := by
      intro t
      exact ofReal_integral_eq_lintegral_ofReal integrable_stdNormalPDF.integrableOn
        (ae_of_all _ (fun x => stdNormalPDF_nonneg x))
    simp_rw [hstep1]
    have hstep2 : ∀ t ∈ Set.Ioi r, (∫⁻ x in Set.Ioi t, ENNReal.ofReal (stdNormalPDF x)) =
        ∫⁻ x in Set.Ioi r, Set.indicator (Set.Ioi t)
          (fun x => ENNReal.ofReal (stdNormalPDF x)) x := by
      intro t ht
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.2 (Set.Ioi_subset_Ioi (le_of_lt ht))]
    have h_ind : ∫⁻ t in Set.Ioi r, (∫⁻ x in Set.Ioi t, ENNReal.ofReal (stdNormalPDF x)) =
        ∫⁻ t in Set.Ioi r, ∫⁻ x in Set.Ioi r,
          (if t < x then ENNReal.ofReal (stdNormalPDF x) else 0) := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      rw [hstep2 t ht]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      by_cases htx : t < x
      · simp [Set.indicator, htx]
      · simp [Set.indicator, htx]
    rw [h_ind]
    have hm_pair : Measurable (fun p : ℝ × ℝ =>
        if p.1 < p.2 then ENNReal.ofReal (stdNormalPDF p.2) else 0) := by
      have hlt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
      exact Measurable.ite hlt ((measurable_stdNormalPDF.comp measurable_snd).ennreal_ofReal)
        measurable_const
    rw [lintegral_lintegral_swap hm_pair.aemeasurable]
    have h_inner : ∀ x ∈ Set.Ioi r,
        (∫⁻ t in Set.Ioi r, if t < x then ENNReal.ofReal (stdNormalPDF x) else 0) =
        ENNReal.ofReal ((x - r) * stdNormalPDF x) := by
      intro x hx
      have hset : (fun t => if t < x then ENNReal.ofReal (stdNormalPDF x) else 0) =
          Set.indicator (Set.Iio x) (fun _ => ENNReal.ofReal (stdNormalPDF x)) := by
        ext t
        by_cases htx : t < x <;> simp [Set.indicator, htx]
      rw [hset, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, lintegral_const]
      have hinter : Set.Iio x ∩ Set.Ioi r = Set.Ioo r x := by
        ext t; simp [Set.mem_Ioo, and_comm]
      rw [hinter, Measure.restrict_apply_univ, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (stdNormalPDF_nonneg x), mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi h_inner]
    have hnonneg : ∀ x ∈ Set.Ioi r, 0 ≤ (x - r) * stdNormalPDF x := fun x hx =>
      mul_nonneg (sub_nonneg.2 (le_of_lt hx)) (stdNormalPDF_nonneg x)
    have hint_sub : IntegrableOn (fun x => (x - r) * stdNormalPDF x) (Set.Ioi r) := by
      have h1 : (fun x => (x - r) * stdNormalPDF x) =
          fun x => x * stdNormalPDF x - r * stdNormalPDF x := by ext x; ring
      rw [h1]
      exact integrable_id_mul_stdNormalPDF.integrableOn.sub
        (integrable_stdNormalPDF.const_mul r).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hnonneg))]
    congr 1
    rw [gaussian_trunc_exp_eq_pdf_sub]
    have h1 : (fun x => (x - r) * stdNormalPDF x) =
        fun x => x * stdNormalPDF x - r * stdNormalPDF x := by ext x; ring
    rw [h1, integral_sub integrable_id_mul_stdNormalPDF.integrableOn
      (integrable_stdNormalPDF.const_mul r).integrableOn,
      integral_Ioi_mul_stdNormalPDF, integral_const_mul]
    rfl
  have hmeas : AEStronglyMeasurable stdNormalTail (volume.restrict (Set.Ioi r)) :=
    (continuous_iff_continuousAt.2 (fun x => (hasDerivAt_stdNormalTail x).continuousAt)).aestronglyMeasurable
  have hnonneg_tail : 0 ≤ᵐ[volume.restrict (Set.Ioi r)] stdNormalTail :=
    ae_of_all _ stdNormalTail_nonneg
  have hint_nonneg : 0 ≤ ∫ x, max (x - r) 0 ∂gaussianReal 0 1 :=
    integral_nonneg (fun x => le_max_right (x - r) 0)
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg_tail hmeas, h_lint,
    ENNReal.toReal_ofReal hint_nonneg]

-- Helper: positive-derivative / negative-derivative vanishing-at-infinity sign lemma.
lemma pos_of_hasDerivAt_neg_of_tendsto_zero {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x ∈ Set.Ioi a, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Set.Ioi a, f' x < 0)
    (ht : Tendsto f atTop (𝓝 0)) {r : ℝ} (hr : a < r) :
    0 < f r := by
  have hanti : StrictAntiOn f (Set.Ioi a) :=
    strictAntiOn_of_deriv_neg (convex_Ioi a)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ioi] at hx
        rw [(hd x hx).deriv]
        exact hneg x hx)
  by_contra hle
  push_neg at hle
  have hlt : f (r + 1) < f r := hanti hr (Set.mem_Ioi.2 (by linarith)) (by linarith)
  have hlt0 : f (r + 1) < 0 := lt_of_lt_of_le hlt hle
  have hev : ∀ᶠ x in atTop, f x ≤ f (r + 1) := by
    filter_upwards [Ici_mem_atTop (r + 1)] with x hx
    rcases eq_or_lt_of_le (Set.mem_Ici.1 hx) with rfl | hgt
    · exact le_rfl
    · exact (hanti (Set.mem_Ioi.2 (by linarith : a < r + 1))
        (Set.mem_Ioi.2 (by linarith : a < x)) hgt).le
  have h0le : (0 : ℝ) ≤ f (r + 1) := le_of_tendsto ht hev
  linarith

-- Lemma 2(3): E[(W - r)_+] <= phi(r) / r^2 for r > 0.
lemma stdNormalTail_le_pdf_div {t : ℝ} (ht : 0 < t) :
    stdNormalTail t ≤ stdNormalPDF t / t := by
  have hle : ∀ x ∈ Set.Ioi t, stdNormalPDF x ≤ (t⁻¹) * (x * stdNormalPDF x) := by
    intro x hx
    have htx : t ≤ x := le_of_lt hx
    have h1 : 1 ≤ t⁻¹ * x := by
      rw [← div_eq_inv_mul, one_le_div ht]
      exact htx
    nlinarith [stdNormalPDF_nonneg x]
  calc stdNormalTail t
      = ∫ x in Set.Ioi t, stdNormalPDF x := rfl
    _ ≤ ∫ x in Set.Ioi t, t⁻¹ * (x * stdNormalPDF x) :=
        setIntegral_mono_on integrable_stdNormalPDF.integrableOn
          (integrable_id_mul_stdNormalPDF.const_mul t⁻¹).integrableOn measurableSet_Ioi hle
    _ = t⁻¹ * ∫ x in Set.Ioi t, x * stdNormalPDF x := integral_const_mul _ _
    _ = stdNormalPDF t / t := by rw [integral_Ioi_mul_stdNormalPDF, div_eq_inv_mul]

lemma gaussian_trunc_exp_le {r : ℝ} (hr : 0 < r) :
    ∫ x, max (x - r) 0 ∂gaussianReal 0 1 ≤ stdNormalPDF r / r ^ 2 := by
  let h : ℝ → ℝ := fun x => stdNormalTail x - stdNormalPDF x * (1 / x - 1 / x ^ 3)
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt h (-3 / x ^ 4 * stdNormalPDF x) x := by
    intro x hx
    have hxpos : 0 < x := hx
    have hx0 : x ≠ 0 := ne_of_gt hxpos
    have hd1 : HasDerivAt (fun t => 1 / t) (-1 / x ^ 2) x := by
      convert hasDerivAt_inv hx0 using 1
      · ext t; simp [one_div]
      · ring
    have hd3 : HasDerivAt (fun t => 1 / t ^ 3) (-3 / x ^ 4) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      convert hp.inv (pow_ne_zero 3 hx0) using 1
      · ext t; simp [one_div]
      · field_simp [hx0]
    have hprod := (hasDerivAt_stdNormalPDF x).mul (hd1.sub hd3)
    have hsub := (hasDerivAt_stdNormalTail x).sub hprod
    convert hsub using 1
    simp only [Pi.sub_apply]
    field_simp [hx0]
    ring
  have hneg : ∀ x ∈ Set.Ioi (0 : ℝ), -3 / x ^ 4 * stdNormalPDF x < 0 := by
    intro x hx
    have hxpos : 0 < x := hx
    have hpos : 0 < 3 / x ^ 4 * stdNormalPDF x := by
      have := stdNormalPDF_pos x
      positivity
    have heq : -3 / x ^ 4 * stdNormalPDF x = -(3 / x ^ 4 * stdNormalPDF x) := by ring
    linarith
  have ht : Tendsto h atTop (𝓝 0) := by
    have hinv1 : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    have hinv3 : Tendsto (fun x : ℝ => 1 / x ^ 3) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
    have hprod : Tendsto (fun x => stdNormalPDF x * (1 / x - 1 / x ^ 3)) atTop (𝓝 0) := by
      simpa using tendsto_stdNormalPDF_atTop.mul (hinv1.sub hinv3)
    simpa [h] using tendsto_stdNormalTail_atTop.sub hprod
  have hpos : 0 < h r := pos_of_hasDerivAt_neg_of_tendsto_zero hd hneg ht hr
  rw [gaussian_trunc_exp_eq_pdf_sub]
  dsimp [h] at hpos
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hmul : r * (stdNormalPDF r * (1 / r - 1 / r ^ 3)) < r * stdNormalTail r :=
    mul_lt_mul_of_pos_left (sub_pos.1 hpos) hr
  have halg : r * (stdNormalPDF r * (1 / r - 1 / r ^ 3)) = stdNormalPDF r - stdNormalPDF r / r ^ 2 := by
    field_simp [hr0]
  linarith

-- Lemma 2(4): E[(W - r)_+] >= phi(r) * (1/r^2 - 3/r^4) and >= phi(r)/(2 r^2) for r >= sqrt 6.
lemma stdNormalTail_lt_mills {r : ℝ} (hr : 0 < r) :
    stdNormalTail r < stdNormalPDF r * (1 / r - 1 / r ^ 3 + 3 / r ^ 5) := by
  let g : ℝ → ℝ := fun x => stdNormalPDF x * (1 / x - 1 / x ^ 3 + 3 / x ^ 5) - stdNormalTail x
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (-15 / x ^ 6 * stdNormalPDF x) x := by
    intro x hx
    have hxpos : 0 < x := hx
    have hx0 : x ≠ 0 := ne_of_gt hxpos
    have hd1 : HasDerivAt (fun t => 1 / t) (-1 / x ^ 2) x := by
      convert hasDerivAt_inv hx0 using 1
      · ext t; simp [one_div]
      · ring
    have hd3 : HasDerivAt (fun t => 1 / t ^ 3) (-3 / x ^ 4) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      convert hp.inv (pow_ne_zero 3 hx0) using 1
      · ext t; simp [one_div]
      · field_simp [hx0]
    have hd5 : HasDerivAt (fun t => 3 / t ^ 5) (-15 / x ^ 6) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 5) (5 * x ^ 4) x := by
        simpa using hasDerivAt_pow 5 x
      have hi := (hp.inv (pow_ne_zero 5 hx0)).const_mul 3
      convert hi using 1
      field_simp [hx0]
      ring
    have hprod := (hasDerivAt_stdNormalPDF x).mul ((hd1.sub hd3).add hd5)
    have hsub := hprod.sub (hasDerivAt_stdNormalTail x)
    convert hsub using 1
    simp only [Pi.add_apply, Pi.sub_apply]
    field_simp [hx0]
    ring
  have hneg : ∀ x ∈ Set.Ioi (0 : ℝ), -15 / x ^ 6 * stdNormalPDF x < 0 := by
    intro x hx
    have hxpos : 0 < x := hx
    have hpos : 0 < 15 / x ^ 6 * stdNormalPDF x := by
      have := stdNormalPDF_pos x
      positivity
    have heq : -15 / x ^ 6 * stdNormalPDF x = -(15 / x ^ 6 * stdNormalPDF x) := by ring
    linarith
  have ht : Tendsto g atTop (𝓝 0) := by
    have hinv1 : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    have hinv3 : Tendsto (fun x : ℝ => 1 / x ^ 3) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
    have hinv5 : Tendsto (fun x : ℝ => 3 / x ^ 5) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => (x ^ 5)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 5 ≠ 0))
      simpa [div_eq_mul_inv] using h0.const_mul 3
    have hprod : Tendsto (fun x => stdNormalPDF x * (1 / x - 1 / x ^ 3 + 3 / x ^ 5))
        atTop (𝓝 0) := by
      simpa using tendsto_stdNormalPDF_atTop.mul ((hinv1.sub hinv3).add hinv5)
    simpa [g] using hprod.sub tendsto_stdNormalTail_atTop
  have hpos : 0 < g r := pos_of_hasDerivAt_neg_of_tendsto_zero hd hneg ht hr
  exact sub_pos.1 hpos

lemma gaussian_trunc_exp_ge {r : ℝ} (hr : 0 < r) :
    stdNormalPDF r * (1 / r ^ 2 - 3 / r ^ 4) ≤ ∫ x, max (x - r) 0 ∂gaussianReal 0 1 := by
  rw [gaussian_trunc_exp_eq_pdf_sub]
  have hlt := stdNormalTail_lt_mills hr
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hmul : r * stdNormalTail r < r * (stdNormalPDF r * (1 / r - 1 / r ^ 3 + 3 / r ^ 5)) :=
    mul_lt_mul_of_pos_left hlt hr
  have halg : r * (stdNormalPDF r * (1 / r - 1 / r ^ 3 + 3 / r ^ 5)) =
      stdNormalPDF r - stdNormalPDF r * (1 / r ^ 2 - 3 / r ^ 4) := by
    field_simp [hr0]
    ring
  linarith

lemma gaussian_trunc_exp_ge_half {r : ℝ} (hr : √6 ≤ r) :
    stdNormalPDF r / (2 * r ^ 2) ≤ ∫ x, max (x - r) 0 ∂gaussianReal 0 1 := by
  have hrpos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hr
  have hsq : 6 ≤ r ^ 2 := by
    have h1 : (√6) ^ 2 ≤ r ^ 2 := by nlinarith [Real.sqrt_nonneg 6]
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at h1
  have hlb := gaussian_trunc_exp_ge hrpos
  have hcoeff : 1 / (2 * r ^ 2) ≤ 1 / r ^ 2 - 3 / r ^ 4 := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hrpos
    have hr4 : 0 < r ^ 4 := pow_pos hrpos 4
    rw [le_sub_iff_add_le]
    have : 1 / (2 * r ^ 2) + 3 / r ^ 4 = (r ^ 2 + 6) / (2 * r ^ 4) := by
      field_simp [ne_of_gt hrpos]
      ring
    rw [this, div_le_div_iff₀ (by positivity) hr2]
    nlinarith
  have hmul : stdNormalPDF r * (1 / (2 * r ^ 2)) ≤ stdNormalPDF r * (1 / r ^ 2 - 3 / r ^ 4) :=
    mul_le_mul_of_nonneg_left hcoeff (stdNormalPDF_nonneg r)
  have heq : stdNormalPDF r * (1 / (2 * r ^ 2)) = stdNormalPDF r / (2 * r ^ 2) := by ring
  linarith

lemma gaussian_scaled_trunc_exp_eq {σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    ∫ x, max (x - z) 0 ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ =
      σ * ∫ w, max (w - z / σ) 0 ∂gaussianReal 0 1 := by
  have hmap : gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ = (gaussianReal 0 1).map (σ * ·) := by
    rw [gaussianReal_map_const_mul]
    simp
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  rw [← integral_const_mul]
  congr 1
  ext w
  rw [mul_max_of_nonneg _ _ hσ.le, mul_zero, mul_sub, mul_div_cancel₀ _ (ne_of_gt hσ)]

lemma gaussian_scaled_trunc_exp_ge_half {σ z : ℝ} (hσ : 0 < σ) (hz : 0 < z) (hr : √6 ≤ z / σ) :
    σ ^ 3 / (2 * √(2 * π) * z ^ 2) * Real.exp (-(z ^ 2) / (2 * σ ^ 2)) ≤
      ∫ x, max (x - z) 0 ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rw [gaussian_scaled_trunc_exp_eq hσ z]
  have h1 := gaussian_trunc_exp_ge_half hr
  have h2 := mul_le_mul_of_nonneg_left h1 hσ.le
  refine le_trans ?_ h2
  rw [stdNormalPDF_eq]
  have hσ0 : σ ≠ 0 := ne_of_gt hσ
  have hz0 : z ≠ 0 := ne_of_gt hz
  have hpi : √(2 * π) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hexp : -((z / σ) ^ 2) / 2 = -(z ^ 2) / (2 * σ ^ 2) := by
    field_simp [hσ0]
  rw [hexp]
  apply le_of_eq
  field_simp [hσ0, hz0, hpi]

-- ============================================================================
-- Section 1.3: Elementary Numerical Bounds and Analysis Helpers
-- ============================================================================

lemma exp_one_gt_271 : (2.71 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (3 : ℝ) / 4 < Real.exp (-(1 / 4 : ℝ)) := by
    have := Real.add_one_lt_exp (by norm_num : -(1 / 4 : ℝ) ≠ 0)
    linarith
  have h2 : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
    rw [lt_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  have hsq : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hsq]
  nlinarith [Real.exp_pos (1 / 4 : ℝ)]

lemma inv_sqrt_two_pi_lt_one : (√(2 * π))⁻¹ < 1 := by
  have h1 : (1 : ℝ) < √(2 * π) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.two_le_pi]
  exact inv_lt_one_of_one_lt₀ h1

lemma log_18_lt_three : Real.log 18 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [exp_one_gt_271]
  have h3 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
  have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  linarith [show (18 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]

lemma log_le_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ √u := by
  have h1 : Real.log (√u / 2) ≤ √u / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (√u / 2) = Real.log (√u) - Real.log 2 :=
    Real.log_div (ne_of_gt (Real.sqrt_pos.2 hu)) (by norm_num)
  have h3 : Real.log (√u) = Real.log u / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hu]
    ring
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [exp_one_gt_271]
  linarith

lemma lemma4_const_gt_one :
    1 < 9 * √3 * Real.exp (9 / 2) / (512 * √π) := by
  have hsqrt3 : (1.73 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrtpi : √π ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_le_four]
  have he1 : (2.71 : ℝ) < Real.exp 1 := exp_one_gt_271
  have hsqrte : (1.64 : ℝ) < Real.exp (1 / 2) := by
    have hsq : (1.64 : ℝ) ^ 2 < Real.exp 1 := by linarith
    have hexp : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have he4 : (2.71 : ℝ) ^ 4 < Real.exp 4 := by
    have hpow : (2.71 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by gcongr
    have hexp4 : Real.exp 1 ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have he92 : (88.4 : ℝ) < Real.exp (9 / 2) := by
    have hsplit : Real.exp (9 / 2) = Real.exp 4 * Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      norm_num
    rw [hsplit]
    have hmul : (2.71 : ℝ) ^ 4 * 1.64 < Real.exp 4 * Real.exp (1 / 2) := by
      nlinarith [Real.exp_pos 4, Real.exp_pos (1 / 2)]
    linarith [show (88.4 : ℝ) < (2.71 : ℝ) ^ 4 * 1.64 by norm_num]
  rw [one_lt_div (by positivity)]
  nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num),
    Real.exp_pos (9 / 2), Real.sqrt_pos.2 Real.pi_pos]

-- Finite geometric and arithmetico-geometric sum bounds (zero tsum boilerplate).
lemma sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ s ∈ Finset.range N, r ^ s ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  rw [le_div_iff₀ h1r]
  have hmul : (∑ s ∈ Finset.range N, r ^ s) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  rw [hmul]
  linarith [pow_nonneg hr0 N]

lemma sum_geom_Ico_one_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ s ∈ Finset.Ico 1 N, r ^ s ≤ r / (1 - r) := by
  cases N with
  | zero =>
    simp only [Finset.Ico_eq_empty (by norm_num : ¬ (1 : ℕ) < 0), Finset.sum_empty]
    exact div_nonneg hr0 (sub_nonneg.2 hr1.le)
  | succ k =>
    have hshift : ∑ s ∈ Finset.Ico 1 (k + 1), r ^ s = r * ∑ s ∈ Finset.range k, r ^ s := by
      rw [Finset.mul_sum]
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_range_succ, ih]
        ring
    rw [hshift]
    calc r * ∑ s ∈ Finset.range k, r ^ s
        ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (sum_geom_le hr0 hr1 k) hr0
      _ = r / (1 - r) := by ring

lemma sum_arith_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ s ∈ Finset.range N, (s : ℝ) * r ^ s ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg hr0 (sq_nonneg _)
  | succ k =>
    have hmul : (∑ s ∈ Finset.range (k + 1), (s : ℝ) * r ^ s) * (1 - r) =
        (∑ s ∈ Finset.Ico 1 (k + 1), r ^ s) - (k : ℝ) * r ^ (k + 1) := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih,
          Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
        push_cast
        ring
    have hle1 : (∑ s ∈ Finset.range (k + 1), (s : ℝ) * r ^ s) * (1 - r) ≤ r / (1 - r) := by
      rw [hmul]
      have hnonneg : 0 ≤ (k : ℝ) * r ^ (k + 1) :=
        mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hr0 (k + 1))
      linarith [sum_geom_Ico_one_le hr0 hr1 (k + 1)]
    rw [le_div_iff₀ (sq_pos_of_pos h1r)]
    have h2 := mul_le_mul_of_nonneg_right hle1 h1r.le
    rw [div_mul_cancel₀ _ (ne_of_gt h1r)] at h2
    linarith [show (∑ s ∈ Finset.range (k + 1), (s : ℝ) * r ^ s) * (1 - r) ^ 2 =
      (∑ s ∈ Finset.range (k + 1), (s : ℝ) * r ^ s) * (1 - r) * (1 - r) by ring]

-- Regime 2 improper integral: int_{e^{18}}^infty (log x)^(5/2) / x * exp(-a * sqrt(log x)) dx <= 1440 / a^7.
noncomputable def regime2Integrand (a : ℝ) (x : ℝ) : ℝ :=
  (Real.log x) ^ ((5 : ℝ) / 2) / x * Real.exp (-a * √(Real.log x))

noncomputable def regime2Poly (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 7, t ^ k / (Nat.factorial k : ℝ)

lemma hasDerivAt_regime2Poly (t : ℝ) :
    HasDerivAt regime2Poly (regime2Poly t - t ^ 6 / 720) t := by
  have hexpand : regime2Poly = fun u =>
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 := by
    ext u
    simp [regime2Poly, Finset.sum_range_succ, Nat.factorial]
  rw [hexpand]
  have hd := ((((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
    ((hasDerivAt_pow 2 t).div_const 2)).add
    ((hasDerivAt_pow 3 t).div_const 6)).add
    ((hasDerivAt_pow 4 t).div_const 24)).add
    ((hasDerivAt_pow 5 t).div_const 120)).add
    ((hasDerivAt_pow 6 t).div_const 720)
  convert hd using 1
  norm_num
  ring

lemma regime2Poly_le_exp {t : ℝ} (ht : 0 ≤ t) :
    regime2Poly t ≤ Real.exp t :=
  Real.sum_le_exp_of_nonneg ht 7

lemma tendsto_regime2Antideriv_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => -(1440 / a ^ 7) * Real.exp (-a * √(Real.log x)) *
      regime2Poly (a * √(Real.log x))) atTop (𝓝 0) := by
  have hw : Tendsto (fun x : ℝ => a * √(Real.log x)) atTop atTop :=
    (tendsto_atTop_atTop.2 (fun b => ⟨Real.exp (max b 0 ^ 2), fun x hx => by
      have hlog : max b 0 ^ 2 ≤ Real.log x := by
        rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hx)]
        exact hx
      have hsq : max b 0 ≤ √(Real.log x) := by
        rw [← Real.sqrt_sq (le_max_right b 0)]
        exact Real.sqrt_le_sqrt hlog
      exact le_trans (le_max_left b 0) hsq⟩)).const_mul_atTop ha
  have hterm : ∀ k : ℕ, Tendsto (fun t : ℝ => t ^ k * Real.exp (-t)) atTop (𝓝 0) := by
    intro k
    have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    exact h
  have hsum : Tendsto (fun t : ℝ => Real.exp (-t) * regime2Poly t) atTop (𝓝 0) := by
    have heq : (fun t : ℝ => Real.exp (-t) * regime2Poly t) =
        fun t => ∑ k ∈ Finset.range 7, (t ^ k * Real.exp (-t)) / (Nat.factorial k : ℝ) := by
      ext t
      simp [regime2Poly, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [heq]
    have h0 : (0 : ℝ) = ∑ _k ∈ Finset.range 7, (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finset_sum _ (fun k _ => by simpa using (hterm k).div_const (Nat.factorial k : ℝ))
  have hcomp : Tendsto (fun x : ℝ =>
      Real.exp (-(a * √(Real.log x))) * regime2Poly (a * √(Real.log x))) atTop (𝓝 0) :=
    hsum.comp hw
  have hmul := hcomp.const_mul (-(1440 / a ^ 7))
  simp only [mul_zero] at hmul
  refine hmul.congr (fun x => ?_)
  rw [← neg_mul, mul_assoc]

lemma hasDerivAt_regime2Antideriv {a x : ℝ} (ha : 0 < a) (hx : Real.exp 18 ≤ x) :
    HasDerivAt (fun y : ℝ => -(1440 / a ^ 7) * Real.exp (-a * √(Real.log y)) *
      regime2Poly (a * √(Real.log y))) (regime2Integrand a x) x := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 18) hx
  have hlog : 18 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hsqrt_pos : 0 < √(Real.log x) := Real.sqrt_pos.2 hlog_pos
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hdw : HasDerivAt (fun y : ℝ => √(Real.log y)) (1 / (2 * √(Real.log x) * x)) x := by
    have h1 := Real.hasDerivAt_log (ne_of_gt hxpos)
    have h2 := h1.sqrt (ne_of_gt hlog_pos)
    convert h2 using 1
    field_simp [ne_of_gt hxpos, ne_of_gt hsqrt_pos]
  have hdt : HasDerivAt (fun y : ℝ => a * √(Real.log y)) (a / (2 * √(Real.log x) * x)) x := by
    convert hdw.const_mul a using 1
    ring
  have hd_inner : HasDerivAt (fun t : ℝ => Real.exp (-t) * regime2Poly t)
      (-((a * √(Real.log x)) ^ 6 / 720) * Real.exp (-(a * √(Real.log x))))
      (a * √(Real.log x)) := by
    have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-(a * √(Real.log x))))
        (a * √(Real.log x)) := by
      simpa using (hasDerivAt_neg (a * √(Real.log x))).exp
    have hp := hasDerivAt_regime2Poly (a * √(Real.log x))
    convert he.mul hp using 1
    ring
  have hd_comp := hd_inner.comp x hdt
  have hd_final := hd_comp.const_mul (-(1440 / a ^ 7))
  have hrpow : (Real.log x) ^ ((5 : ℝ) / 2) = (√(Real.log x)) ^ 5 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]
    norm_num
  convert hd_final using 1
  · ext y; simp only [Function.comp_apply, neg_mul]; ring
  · simp only [regime2Integrand, hrpow, neg_mul]
    field_simp [ha0, ne_of_gt hxpos, ne_of_gt hsqrt_pos]
    ring

lemma integrableOn_regime2Integrand {a : ℝ} (ha : 0 < a) :
    IntegrableOn (regime2Integrand a) (Set.Ioi (Real.exp 18)) := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun x hx => hasDerivAt_regime2Antideriv ha hx)
    (fun x hx => ?_)
    (tendsto_regime2Antideriv_atTop ha)
  have hxpos : 0 < x := lt_trans (Real.exp_pos 18) hx
  have hlog : 0 < Real.log x := by
    have : 18 < Real.log x := (Real.lt_log_iff_exp_lt hxpos).2 hx
    linarith
  simp only [regime2Integrand]
  positivity

lemma integral_regime2Integrand_le {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (Real.exp 18), regime2Integrand a x ≤ 1440 / a ^ 7 := by
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x hx => hasDerivAt_regime2Antideriv ha hx)
    (fun x hx => by
      have hxpos : 0 < x := lt_trans (Real.exp_pos 18) hx
      have hlog : 0 < Real.log x := by
        have : 18 < Real.log x := (Real.lt_log_iff_exp_lt hxpos).2 hx
        linarith
      simp only [regime2Integrand]
      positivity)
    (tendsto_regime2Antideriv_atTop ha)
  rw [heq, Real.log_exp]
  have ht : 0 ≤ a * √18 := by positivity
  have hpoly := regime2Poly_le_exp ht
  have hexp_cancel : Real.exp (-a * √18) * Real.exp (a * √18) = 1 := by
    rw [← Real.exp_add]
    simp
  have hprod : Real.exp (-a * √18) * regime2Poly (a * √18) ≤ 1 := by
    calc Real.exp (-a * √18) * regime2Poly (a * √18)
        ≤ Real.exp (-a * √18) * Real.exp (a * √18) :=
          mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
      _ = 1 := hexp_cancel
  have hconst : 0 ≤ 1440 / a ^ 7 := by positivity
  have hfinal : 0 - -(1440 / a ^ 7) * Real.exp (-a * √18) * regime2Poly (a * √18) =
      (1440 / a ^ 7) * (Real.exp (-a * √18) * regime2Poly (a * √18)) := by ring
  rw [hfinal]
  calc (1440 / a ^ 7) * (Real.exp (-a * √18) * regime2Poly (a * √18))
      ≤ (1440 / a ^ 7) * 1 := mul_le_mul_of_nonneg_left hprod hconst
    _ = 1440 / a ^ 7 := mul_one _

-- General antitone step-sum vs improper integral bound (used in Lemma 6 Regimes 1 and 2).
lemma antitone_step_sum_le_integral {f : ℝ → ℝ} {X δ : ℝ} {h0 M : ℕ}
    (hδ : 0 < δ) (hX : X ≤ (h0 : ℝ) * δ)
    (hf_nonneg : ∀ x ∈ Set.Ici X, 0 ≤ f x)
    (hf_anti : AntitoneOn f (Set.Ici X))
    (hf_int : IntegrableOn f (Set.Ioi X)) :
    ∑ h ∈ Finset.Ico h0 M, f ((h : ℝ) * δ) ≤ f X + δ⁻¹ * ∫ x in Set.Ioi X, f x := by
  have hint_nonneg : 0 ≤ ∫ x in Set.Ioi X, f x :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hf_nonneg x (Set.mem_Ici.2 (le_of_lt hx)))
  have hfX_nonneg : 0 ≤ f X := hf_nonneg X left_mem_Ici
  by_cases hM : M ≤ h0
  · rw [Finset.Ico_eq_empty (not_lt.2 hM), Finset.sum_empty]
    positivity
  · push_neg at hM
    have hsplit : ∑ h ∈ Finset.Ico h0 M, f ((h : ℝ) * δ) =
        f ((h0 : ℝ) * δ) + ∑ h ∈ Finset.Ico (h0 + 1) M, f ((h : ℝ) * δ) :=
      Finset.sum_eq_sum_Ico_succ_bot hM _
    rw [hsplit]
    have hfirst : f ((h0 : ℝ) * δ) ≤ f X :=
      hf_anti left_mem_Ici hX hX
    have htail : δ * ∑ h ∈ Finset.Ico (h0 + 1) M, f ((h : ℝ) * δ) ≤
        ∫ x in Set.Ioc ((h0 : ℝ) * δ) (((M - 1 : ℕ) : ℝ) * δ), f x := by
      have hgen : ∀ k : ℕ, h0 + 1 ≤ k →
          δ * ∑ h ∈ Finset.Ico (h0 + 1) k, f ((h : ℝ) * δ) ≤
          ∫ x in Set.Ioc ((h0 : ℝ) * δ) (((k - 1 : ℕ) : ℝ) * δ), f x := by
        intro k hk
        induction k with
        | zero => omega
        | succ m ih =>
          rcases eq_or_lt_of_le hk with heq | hlt
          · have hm : m = h0 := by omega
            subst hm
            simp
          · have hm_ge : h0 + 1 ≤ m := by omega
            have hstep : δ * f ((m : ℝ) * δ) ≤
                ∫ x in Set.Ioc (((m - 1 : ℕ) : ℝ) * δ) ((m : ℝ) * δ), f x := by
              have hle_end : (((m - 1 : ℕ) : ℝ) * δ) ≤ (m : ℝ) * δ := by
                have : (m - 1 : ℕ) ≤ m := Nat.sub_le m 1
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) hδ.le
              have hsub_Ioi : Set.Ioc (((m - 1 : ℕ) : ℝ) * δ) ((m : ℝ) * δ) ⊆ Set.Ioi X := by
                intro x hx
                have hm1 : (h0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
                have hX_le : X ≤ ((m - 1 : ℕ) : ℝ) * δ :=
                  le_trans hX (mul_le_mul_of_nonneg_right hm1 hδ.le)
                exact lt_of_le_of_lt hX_le hx.1
              have hint_sub : IntegrableOn f (Set.Ioc (((m - 1 : ℕ) : ℝ) * δ) ((m : ℝ) * δ)) :=
                hf_int.mono_set hsub_Ioi
              have hdiff : (m : ℝ) * δ - ((m - 1 : ℕ) : ℝ) * δ = δ := by
                have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
                  exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
                rw [← hm1]
                ring
              have hconst : ∫ _x in Set.Ioc (((m - 1 : ℕ) : ℝ) * δ) ((m : ℝ) * δ),
                  f ((m : ℝ) * δ) = δ * f ((m : ℝ) * δ) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                  ENNReal.toReal_ofReal (sub_nonneg.2 hle_end), hdiff]
              rw [← hconst]
              refine setIntegral_mono_on (integrableOn_const (by
                rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
                hint_sub measurableSet_Ioc (fun x hx => ?_)
              have hx_mem : x ∈ Set.Ici X := Set.mem_Ici.2 (le_of_lt (hsub_Ioi hx))
              have hm_mem : (m : ℝ) * δ ∈ Set.Ici X :=
                Set.mem_Ici.2 (le_trans hX (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hδ.le))
              exact hf_anti hx_mem hm_mem hx.2
            rw [Finset.sum_Ico_succ_top hm_ge, mul_add]
            have hunion : Set.Ioc ((h0 : ℝ) * δ) (((m - 1 : ℕ) : ℝ) * δ) ∪
                Set.Ioc (((m - 1 : ℕ) : ℝ) * δ) ((m : ℝ) * δ) =
                Set.Ioc ((h0 : ℝ) * δ) ((m : ℝ) * δ) := by
              refine Set.Ioc_union_Ioc_eq_Ioc ?_ ?_
              · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hδ.le
              · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le m 1)) hδ.le
            have hdisj : Disjoint (Set.Ioc ((h0 : ℝ) * δ) (((m - 1 : ℕ) : ℝ) * δ))
                (Set.Ioc (((m - 1 : ℕ) : ℝ) * δ) ((m : ℝ) * δ)) :=
              Set.Ioc_disjoint_Ioc_of_le le_rfl
            have hsub1 : Set.Ioc ((h0 : ℝ) * δ) (((m - 1 : ℕ) : ℝ) * δ) ⊆ Set.Ioi X :=
              fun x hx => lt_of_le_of_lt hX hx.1
            have hsub2 : Set.Ioc (((m - 1 : ℕ) : ℝ) * δ) ((m : ℝ) * δ) ⊆ Set.Ioi X := by
              intro x hx
              have hX_le : X ≤ ((m - 1 : ℕ) : ℝ) * δ :=
                le_trans hX (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hδ.le)
              exact lt_of_le_of_lt hX_le hx.1
            have hadd : ∫ x in Set.Ioc ((h0 : ℝ) * δ) ((m : ℝ) * δ), f x =
                (∫ x in Set.Ioc ((h0 : ℝ) * δ) (((m - 1 : ℕ) : ℝ) * δ), f x) +
                (∫ x in Set.Ioc (((m - 1 : ℕ) : ℝ) * δ) ((m : ℝ) * δ), f x) := by
              rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
                (hf_int.mono_set hsub1) (hf_int.mono_set hsub2)]
            simp only [Nat.add_sub_cancel]
            linarith [ih hm_ge, hstep, hadd]
      exact hgen M hM
    have hsub_all : Set.Ioc ((h0 : ℝ) * δ) (((M - 1 : ℕ) : ℝ) * δ) ⊆ Set.Ioi X :=
      fun x hx => lt_of_le_of_lt hX hx.1
    have hle_all : ∫ x in Set.Ioc ((h0 : ℝ) * δ) (((M - 1 : ℕ) : ℝ) * δ), f x ≤
        ∫ x in Set.Ioi X, f x :=
      setIntegral_mono_set hf_int
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (fun x hx =>
          hf_nonneg x (Set.mem_Ici.2 (le_of_lt hx)))))
        (Eventually.of_forall hsub_all)
    have htail' : ∑ h ∈ Finset.Ico (h0 + 1) M, f ((h : ℝ) * δ) ≤
        δ⁻¹ * ∫ x in Set.Ioi X, f x := by
      have h1 : δ * ∑ h ∈ Finset.Ico (h0 + 1) M, f ((h : ℝ) * δ) ≤ ∫ x in Set.Ioi X, f x :=
        le_trans htail hle_all
      calc ∑ h ∈ Finset.Ico (h0 + 1) M, f ((h : ℝ) * δ)
          = δ⁻¹ * (δ * ∑ h ∈ Finset.Ico (h0 + 1) M, f ((h : ℝ) * δ)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hδ), one_mul]
        _ ≤ δ⁻¹ * ∫ x in Set.Ioi X, f x :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hδ.le)
    linarith

section
open scoped Pointwise

-- ============================================================================
-- Section 2.1: Canonical Gittins Stopping-Time Space and Index Definition
-- ============================================================================

abbrev GittinsSpace (h : ℕ) := ℝ × (Fin h → ℝ)

noncomputable def gittinsMeasure (m v : ℝ) (h : ℕ) : Measure (GittinsSpace h) :=
  (gaussianReal m (Real.toNNReal v)).prod (Measure.pi fun _ : Fin h => gaussianReal 0 1)

instance instIsProbabilityMeasure_gittinsMeasure (m v : ℝ) (h : ℕ) :
    IsProbabilityMeasure (gittinsMeasure m v h) := by
  unfold gittinsMeasure
  infer_instance

def hypObs (h : ℕ) (ω : GittinsSpace h) (j : Fin h) : ℝ :=
  ω.1 + ω.2 j

def obsFiltration (h k : ℕ) : MeasurableSpace (GittinsSpace h) :=
  MeasurableSpace.comap (fun ω (j : {i : Fin h // i.val < k}) => hypObs h ω j.1) inferInstance

def IsStoppingTime (h : ℕ) (τ : GittinsSpace h → ℕ) : Prop :=
  (∀ ω, 1 ≤ τ ω ∧ τ ω ≤ h) ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ h → MeasurableSet[obsFiltration h k] {ω | τ ω = k})

noncomputable def gittinsPayoff (m v : ℝ) (h : ℕ) (τ : GittinsSpace h → ℕ) : ℝ :=
  (∫ ω, ω.1 * (τ ω : ℝ) ∂gittinsMeasure m v h) /
  (∫ ω, (τ ω : ℝ) ∂gittinsMeasure m v h)

noncomputable def gittinsIndex (m v : ℝ) (h : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ τ : GittinsSpace h → ℕ, IsStoppingTime h τ ∧ r = gittinsPayoff m v h τ}

noncomputable def gittinsAlpha (v : ℝ) (h : ℕ) : ℝ :=
  gittinsIndex 0 v h

lemma obsFiltration_le (h k : ℕ) :
    obsFiltration h k ≤ (inferInstance : MeasurableSpace (GittinsSpace h)) := by
  unfold obsFiltration
  have hm : Measurable (fun ω : GittinsSpace h =>
      fun j : {i : Fin h // i.val < k} => hypObs h ω j.1) :=
    measurable_pi_lambda _ (fun j =>
      measurable_fst.add ((measurable_pi_apply j.1).comp measurable_snd))
  exact hm.comap_le

lemma obsFiltration_mono {h k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    obsFiltration h k₁ ≤ obsFiltration h k₂ := by
  unfold obsFiltration
  have hcomp : (fun ω (j : {i : Fin h // i.val < k₁}) => hypObs h ω j.1) =
      (fun (y : {i : Fin h // i.val < k₂} → ℝ) (j : {i : Fin h // i.val < k₁}) =>
        y ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∘
      (fun ω (j : {i : Fin h // i.val < k₂}) => hypObs h ω j.1) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  have hm : Measurable (fun (y : {i : Fin h // i.val < k₂} → ℝ)
      (j : {i : Fin h // i.val < k₁}) => y ⟨j.1, lt_of_lt_of_le j.2 hk⟩) :=
    measurable_pi_lambda _ (fun j =>
      measurable_pi_apply (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : {i : Fin h // i.val < k₂}))
  exact MeasurableSpace.comap_mono hm.comap_le

lemma IsStoppingTime.measurable {h : ℕ} {τ : GittinsSpace h → ℕ}
    (hτ : IsStoppingTime h τ) : Measurable τ := by
  refine measurable_to_countable' (fun k => ?_)
  change MeasurableSet {ω | τ ω = k}
  by_cases hk : 1 ≤ k ∧ k ≤ h
  · exact obsFiltration_le h k _ (hτ.2 k hk.1 hk.2)
  · have hempty : {ω | τ ω = k} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro heq
      have hbounds := hτ.1 ω
      rw [heq] at hbounds
      exact hk hbounds
    rw [hempty]
    exact MeasurableSet.empty

lemma isStoppingTime_const_one {h : ℕ} (hh : 1 ≤ h) :
    IsStoppingTime h (fun _ => 1) := by
  refine ⟨fun _ => ⟨le_rfl, hh⟩, fun k _ _ => ?_⟩
  by_cases hk : k = 1
  · subst hk
    simp only [Set.setOf_true]
    exact @MeasurableSet.univ _ (obsFiltration h 1)
  · have hempty : {ω : GittinsSpace h | (1 : ℕ) = k} = ∅ := by
      ext ω
      simp [Ne.symm hk]
    rw [hempty]
    exact @MeasurableSet.empty _ (obsFiltration h k)

lemma gittinsMeasure_map_fst (m v : ℝ) (h : ℕ) :
    (gittinsMeasure m v h).map Prod.fst = gaussianReal m (Real.toNNReal v) := by
  simp [gittinsMeasure, Measure.map_fst_prod]

lemma gittinsMeasure_map_snd (m v : ℝ) (h : ℕ) :
    (gittinsMeasure m v h).map Prod.snd = Measure.pi (fun _ : Fin h => gaussianReal 0 1) := by
  simp [gittinsMeasure, Measure.map_snd_prod]

lemma integrable_fst_gittinsMeasure (m v : ℝ) (h : ℕ) :
    Integrable (fun ω : GittinsSpace h => ω.1) (gittinsMeasure m v h) := by
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal m (Real.toNNReal v)) := by
    rw [← memLp_one_iff_integrable]
    exact memLp_id_gaussianReal 1
  rw [← gittinsMeasure_map_fst m v h] at h1
  exact (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).1 h1

lemma integral_fst_gittinsMeasure (m v : ℝ) (h : ℕ) :
    ∫ ω, ω.1 ∂gittinsMeasure m v h = m := by
  have h1 : ∫ x : ℝ, x ∂(gittinsMeasure m v h).map Prod.fst =
      ∫ ω, ω.1 ∂gittinsMeasure m v h :=
    integral_map measurable_fst.aemeasurable aestronglyMeasurable_id
  rw [← h1, gittinsMeasure_map_fst, integral_id_gaussianReal]

lemma integrable_stoppingTime_cast {h : ℕ} {τ : GittinsSpace h → ℕ}
    (hτ : IsStoppingTime h τ) (m v : ℝ) :
    Integrable (fun ω => (τ ω : ℝ)) (gittinsMeasure m v h) := by
  refine Integrable.of_bound (measurable_from_top.comp hτ.measurable).aestronglyMeasurable (h : ℝ) ?_
  refine ae_of_all _ (fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.2 (hτ.1 ω).2

lemma integrable_fst_mul_stoppingTime {h : ℕ} {τ : GittinsSpace h → ℕ}
    (hτ : IsStoppingTime h τ) (m v : ℝ) :
    Integrable (fun ω => ω.1 * (τ ω : ℝ)) (gittinsMeasure m v h) := by
  have hm : AEStronglyMeasurable (fun ω => ω.1 * (τ ω : ℝ)) (gittinsMeasure m v h) :=
    (measurable_fst.mul (measurable_from_top.comp hτ.measurable)).aestronglyMeasurable
  refine ((integrable_fst_gittinsMeasure m v h).norm.const_mul (h : ℝ)).mono' hm ?_
  refine ae_of_all _ (fun ω => ?_)
  rw [norm_mul, Real.norm_eq_abs (τ ω : ℝ), abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hτ.1 ω).2) (norm_nonneg _)

lemma integral_stoppingTime_ge_one {h : ℕ} {τ : GittinsSpace h → ℕ}
    (hτ : IsStoppingTime h τ) (m v : ℝ) :
    1 ≤ ∫ ω, (τ ω : ℝ) ∂gittinsMeasure m v h := by
  calc (1 : ℝ)
      = ∫ _ω, (1 : ℝ) ∂gittinsMeasure m v h := by simp
    _ ≤ ∫ ω, (τ ω : ℝ) ∂gittinsMeasure m v h :=
        integral_mono (integrable_const 1) (integrable_stoppingTime_cast hτ m v)
          (fun ω => Nat.one_le_cast.2 (hτ.1 ω).1)

lemma integral_stoppingTime_pos {h : ℕ} {τ : GittinsSpace h → ℕ}
    (hτ : IsStoppingTime h τ) (m v : ℝ) :
    0 < ∫ ω, (τ ω : ℝ) ∂gittinsMeasure m v h :=
  lt_of_lt_of_le zero_lt_one (integral_stoppingTime_ge_one hτ m v)

lemma gittinsPayoff_bddAbove (m v : ℝ) (h : ℕ) :
    BddAbove {r : ℝ | ∃ τ : GittinsSpace h → ℕ, IsStoppingTime h τ ∧ r = gittinsPayoff m v h τ} := by
  refine ⟨(h : ℝ) * ∫ ω, |ω.1| ∂gittinsMeasure m v h, ?_⟩
  rintro r ⟨τ, hτ, rfl⟩
  unfold gittinsPayoff
  have hden : 1 ≤ ∫ ω, (τ ω : ℝ) ∂gittinsMeasure m v h := integral_stoppingTime_ge_one hτ m v
  have hden_pos : 0 < ∫ ω, (τ ω : ℝ) ∂gittinsMeasure m v h := lt_of_lt_of_le zero_lt_one hden
  have hnum_le : ∫ ω, ω.1 * (τ ω : ℝ) ∂gittinsMeasure m v h ≤
      (h : ℝ) * ∫ ω, |ω.1| ∂gittinsMeasure m v h := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_fst_mul_stoppingTime hτ m v)
      ((integrable_fst_gittinsMeasure m v h).abs.const_mul (h : ℝ)) (fun ω => ?_)
    have h1 : ω.1 * (τ ω : ℝ) ≤ |ω.1| * (τ ω : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self ω.1) (Nat.cast_nonneg _)
    have h2 : |ω.1| * (τ ω : ℝ) ≤ |ω.1| * (h : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hτ.1 ω).2) (abs_nonneg _)
    linarith
  have hnonneg : 0 ≤ (h : ℝ) * ∫ ω, |ω.1| ∂gittinsMeasure m v h :=
    mul_nonneg (Nat.cast_nonneg h) (integral_nonneg (fun ω => abs_nonneg ω.1))
  rw [div_le_iff₀ hden_pos]
  calc ∫ ω, ω.1 * (τ ω : ℝ) ∂gittinsMeasure m v h
      ≤ (h : ℝ) * ∫ ω, |ω.1| ∂gittinsMeasure m v h := hnum_le
    _ = ((h : ℝ) * ∫ ω, |ω.1| ∂gittinsMeasure m v h) * 1 := (mul_one _).symm
    _ ≤ ((h : ℝ) * ∫ ω, |ω.1| ∂gittinsMeasure m v h) *
        ∫ ω, (τ ω : ℝ) ∂gittinsMeasure m v h := mul_le_mul_of_nonneg_left hden hnonneg

lemma gittinsPayoff_nonempty (m v : ℝ) {h : ℕ} (hh : 1 ≤ h) :
    {r : ℝ | ∃ τ : GittinsSpace h → ℕ, IsStoppingTime h τ ∧ r = gittinsPayoff m v h τ}.Nonempty :=
  ⟨gittinsPayoff m v h (fun _ => 1), fun _ => 1, isStoppingTime_const_one hh, rfl⟩

-- ============================================================================
-- Section 2.2: Lemma 1 — Shift Invariance, Nonnegativity, and Base Case
-- ============================================================================

def shiftMap (m : ℝ) (h : ℕ) : GittinsSpace h → GittinsSpace h :=
  fun ω => (ω.1 + m, ω.2)

lemma measurable_shiftMap (m : ℝ) (h : ℕ) : Measurable (shiftMap m h) :=
  (measurable_fst.add measurable_const).prodMk measurable_snd

lemma measurePreserving_shiftMap (m v : ℝ) (h : ℕ) :
    MeasurePreserving (shiftMap m h) (gittinsMeasure 0 v h) (gittinsMeasure m v h) := by
  have h1 : MeasurePreserving (fun x : ℝ => x + m)
      (gaussianReal 0 (Real.toNNReal v)) (gaussianReal m (Real.toNNReal v)) := by
    refine ⟨measurable_id.add measurable_const, ?_⟩
    rw [gaussianReal_map_add_const]
    simp
  have h2 : MeasurePreserving (id : (Fin h → ℝ) → (Fin h → ℝ))
      (Measure.pi fun _ : Fin h => gaussianReal 0 1)
      (Measure.pi fun _ : Fin h => gaussianReal 0 1) := MeasurePreserving.id _
  exact h1.prod h2

lemma isStoppingTime_comp_shiftMap (m : ℝ) {h : ℕ} {τ : GittinsSpace h → ℕ}
    (hτ : IsStoppingTime h τ) : IsStoppingTime h (τ ∘ shiftMap m h) := by
  refine ⟨fun ω => hτ.1 (shiftMap m h ω), fun k hk1 hkh => ?_⟩
  rcases hτ.2 k hk1 hkh with ⟨t, ht, hpre⟩
  refine ⟨(fun (y : {i : Fin h // i.val < k} → ℝ) j => y j + m) ⁻¹' t, ?_, ?_⟩
  · exact (measurable_pi_lambda _ (fun j => (measurable_pi_apply j).add measurable_const)) ht
  · ext ω
    have hmem : shiftMap m h ω ∈ {ω' | τ ω' = k} ↔
        (fun j : {i : Fin h // i.val < k} => hypObs h (shiftMap m h ω) j.1) ∈ t := by
      rw [← hpre]
      rfl
    simpa [Set.mem_preimage, shiftMap, hypObs, add_assoc, add_comm, add_left_comm] using hmem.symm

lemma gittinsPayoff_shift (m v : ℝ) {h : ℕ} {τ : GittinsSpace h → ℕ}
    (hτ : IsStoppingTime h τ) :
    gittinsPayoff m v h τ = m + gittinsPayoff 0 v h (τ ∘ shiftMap m h) := by
  have hτ' : IsStoppingTime h (τ ∘ shiftMap m h) := isStoppingTime_comp_shiftMap m hτ
  have hmp := measurePreserving_shiftMap m v h
  have hτ_cast_m : Measurable (fun ω : GittinsSpace h => (τ ω : ℝ)) :=
    measurable_from_top.comp hτ.measurable
  have hden : ∫ ω, (τ ω : ℝ) ∂gittinsMeasure m v h =
      ∫ ω, ((τ ∘ shiftMap m h) ω : ℝ) ∂gittinsMeasure 0 v h := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hτ_cast_m.aestronglyMeasurable]
    rfl
  have hnum : ∫ ω, ω.1 * (τ ω : ℝ) ∂gittinsMeasure m v h =
      m * (∫ ω, ((τ ∘ shiftMap m h) ω : ℝ) ∂gittinsMeasure 0 v h) +
      ∫ ω, ω.1 * ((τ ∘ shiftMap m h) ω : ℝ) ∂gittinsMeasure 0 v h := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (measurable_fst.mul hτ_cast_m).aestronglyMeasurable]
    have hexpand : (fun ω => (shiftMap m h ω).1 * (τ (shiftMap m h ω) : ℝ)) =
        fun ω => m * ((τ ∘ shiftMap m h) ω : ℝ) + ω.1 * ((τ ∘ shiftMap m h) ω : ℝ) := by
      ext ω
      simp [shiftMap]
      ring
    rw [hexpand, integral_add ((integrable_stoppingTime_cast hτ' 0 v).const_mul m)
      (integrable_fst_mul_stoppingTime hτ' 0 v), integral_const_mul]
  have hden_pos : 0 < ∫ ω, ((τ ∘ shiftMap m h) ω : ℝ) ∂gittinsMeasure 0 v h :=
    integral_stoppingTime_pos hτ' 0 v
  unfold gittinsPayoff
  rw [hden, hnum, add_div, mul_div_cancel_right₀ _ (ne_of_gt hden_pos)]

-- Lemma 1(a): Shift invariance gamma(m, v, h) = m + alpha(v, h).
lemma gittinsIndex_shift (m v : ℝ) {h : ℕ} (hh : 1 ≤ h) :
    gittinsIndex m v h = m + gittinsAlpha v h := by
  have hle1 : gittinsIndex m v h ≤ m + gittinsAlpha v h := by
    rw [gittinsIndex]
    refine csSup_le (gittinsPayoff_nonempty m v hh) ?_
    rintro r ⟨τ, hτ, rfl⟩
    rw [gittinsPayoff_shift m v hτ, gittinsAlpha, gittinsIndex]
    refine add_le_add_left ?_ m
    exact le_csSup (gittinsPayoff_bddAbove 0 v h)
      ⟨τ ∘ shiftMap m h, isStoppingTime_comp_shiftMap m hτ, rfl⟩
  have hle2 : gittinsAlpha v h ≤ gittinsIndex m v h - m := by
    rw [gittinsAlpha, gittinsIndex]
    refine csSup_le (gittinsPayoff_nonempty 0 v hh) ?_
    rintro r ⟨τ0, hτ0, rfl⟩
    let τ : GittinsSpace h → ℕ := τ0 ∘ shiftMap (-m) h
    have hτ : IsStoppingTime h τ := isStoppingTime_comp_shiftMap (-m) hτ0
    have hcomp : τ ∘ shiftMap m h = τ0 := by
      ext ω
      simp [τ, shiftMap]
    have hpay : gittinsPayoff m v h τ = m + gittinsPayoff 0 v h τ0 := by
      rw [gittinsPayoff_shift m v hτ, hcomp]
    have hmem : gittinsPayoff m v h τ ≤ gittinsIndex m v h := by
      rw [gittinsIndex]
      exact le_csSup (gittinsPayoff_bddAbove m v h) ⟨τ, hτ, rfl⟩
    linarith
  linarith

-- Lemma 1(b): alpha(v, h) >= 0.
lemma gittinsAlpha_nonneg (v : ℝ) {h : ℕ} (hh : 1 ≤ h) :
    0 ≤ gittinsAlpha v h := by
  have h0 : gittinsPayoff 0 v h (fun _ => 1) = 0 := by
    unfold gittinsPayoff
    simp [integral_fst_gittinsMeasure]
  calc (0 : ℝ)
      = gittinsPayoff 0 v h (fun _ => 1) := h0.symm
    _ ≤ gittinsAlpha v h := by
        rw [gittinsAlpha, gittinsIndex]
        exact le_csSup (gittinsPayoff_bddAbove 0 v h) ⟨fun _ => 1, isStoppingTime_const_one hh, rfl⟩

-- Lemma 1(c): alpha(v, 1) = 0.
lemma gittinsAlpha_one (v : ℝ) : gittinsAlpha v 1 = 0 := by
  apply le_antisymm
  · unfold gittinsAlpha gittinsIndex
    refine csSup_le (gittinsPayoff_nonempty 0 v le_rfl) ?_
    rintro r ⟨τ, hτ, rfl⟩
    have hτ1 : τ = fun _ => 1 := by
      ext ω
      have hb := hτ.1 ω
      omega
    rw [hτ1]
    unfold gittinsPayoff
    simp [integral_fst_gittinsMeasure]
  · exact gittinsAlpha_nonneg v le_rfl

-- ============================================================================
-- Section 2.3: Lemma 3 — Prophet Upper Bound alpha(v, h) <= sqrt(2 v log h)
-- ============================================================================

lemma gittinsMeasure_map_stdZ {v : ℝ} (hv : 0 < v) (h : ℕ) :
    (gittinsMeasure 0 v h).map (fun ω => ω.1 / √v) = gaussianReal 0 1 := by
  have hcomp : (fun ω : GittinsSpace h => ω.1 / √v) =
      (fun x : ℝ => (√v)⁻¹ * x) ∘ Prod.fst := by
    ext ω
    simp [div_eq_inv_mul]
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst, gittinsMeasure_map_fst,
    gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal v hv.le, NNReal.coe_one]
    have hsq : (√v) ^ 2 = v := Real.sq_sqrt hv.le
    field_simp [ne_of_gt (Real.sqrt_pos.2 hv)]
    linarith [hsq]

-- Lemma 3: For every v > 0 and h >= 1, alpha(v, h) <= sqrt(2 v log h).
lemma gittinsAlpha_le_sqrt_two_mul_log {v : ℝ} (hv : 0 < v) {h : ℕ} (hh : 1 ≤ h) :
    gittinsAlpha v h ≤ √(2 * v * Real.log (h : ℝ)) := by
  rcases eq_or_lt_of_le hh with rfl | hh2
  · simp [gittinsAlpha_one]
  · have hge2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
    have hpos : (0 : ℝ) < (h : ℝ) := by linarith
    have hlog_gt : (1 : ℝ) / 2 < Real.log (h : ℝ) :=
      lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) hge2)
    set z : ℝ := √(2 * Real.log (h : ℝ)) with hz_def
    have hz_sq : z ^ 2 = 2 * Real.log (h : ℝ) := Real.sq_sqrt (by linarith)
    have hz_gt1 : 1 < z := by
      rw [hz_def, Real.lt_sqrt (by norm_num)]
      linarith
    have hz_pos : 0 < z := lt_trans zero_lt_one hz_gt1
    have hsqrt_v_pos : 0 < √v := Real.sqrt_pos.2 hv
    have hz_mul : z * √v = √(2 * v * Real.log (h : ℝ)) := by
      rw [hz_def, ← Real.sqrt_mul (by linarith)]
      congr 1
      ring
    rw [← hz_mul]
    unfold gittinsAlpha gittinsIndex
    refine csSup_le (gittinsPayoff_nonempty 0 v hh) ?_
    rintro r ⟨τ, hτ, rfl⟩
    unfold gittinsPayoff
    have hden_pos : 0 < ∫ ω, (τ ω : ℝ) ∂gittinsMeasure 0 v h :=
      integral_stoppingTime_pos hτ 0 v
    rw [div_le_iff₀ hden_pos]
    have hstd := gittinsMeasure_map_stdZ hv h
    have hstd_meas : Measurable (fun ω : GittinsSpace h => ω.1 / √v) :=
      measurable_fst.div_const (√v)
    have hint_std : Integrable (fun ω : GittinsSpace h => ω.1 / √v) (gittinsMeasure 0 v h) :=
      (integrable_fst_gittinsMeasure 0 v h).div_const (√v)
    have hint_max : Integrable (fun ω : GittinsSpace h => max (ω.1 / √v - z) 0)
        (gittinsMeasure 0 v h) :=
      (hint_std.sub (integrable_const z)).sup (integrable_const 0)
    have hint_lhs : Integrable (fun ω : GittinsSpace h => (ω.1 / √v - z) * (τ ω : ℝ))
        (gittinsMeasure 0 v h) := by
      have heq : (fun ω : GittinsSpace h => (ω.1 / √v - z) * (τ ω : ℝ)) =
          fun ω => (√v)⁻¹ * (ω.1 * (τ ω : ℝ)) - z * (τ ω : ℝ) := by
        ext ω
        field_simp [ne_of_gt hsqrt_v_pos]
      rw [heq]
      exact ((integrable_fst_mul_stoppingTime hτ 0 v).const_mul _).sub
        ((integrable_stoppingTime_cast hτ 0 v).const_mul z)
    have hpw : ∀ ω : GittinsSpace h,
        (ω.1 / √v - z) * (τ ω : ℝ) ≤
          (ω.1 / √v - z) + ((h : ℝ) - 1) * max (ω.1 / √v - z) 0 := by
      intro ω
      have h1 : (1 : ℝ) ≤ (τ ω : ℝ) := Nat.one_le_cast.2 (hτ.1 ω).1
      have h2 : (τ ω : ℝ) ≤ (h : ℝ) := Nat.cast_le.2 (hτ.1 ω).2
      by_cases hsign : ω.1 / √v - z ≤ 0
      · rw [max_eq_right hsign, mul_zero, add_zero]
        nlinarith
      · push_neg at hsign
        rw [max_eq_left hsign.le]
        nlinarith
    have hint_le := integral_mono hint_lhs
      ((hint_std.sub (integrable_const z)).add (hint_max.const_mul ((h : ℝ) - 1))) hpw
    have hint_rhs1 : ∫ ω, (ω.1 / √v - z) ∂gittinsMeasure 0 v h = -z := by
      rw [integral_sub hint_std (integrable_const z), integral_div, integral_fst_gittinsMeasure]
      simp
    have hint_rhs2 : ∫ ω, max (ω.1 / √v - z) 0 ∂gittinsMeasure 0 v h =
        ∫ x, max (x - z) 0 ∂gaussianReal 0 1 := by
      rw [← hstd, integral_map hstd_meas.aemeasurable (by fun_prop)]
    have htrunc : ∫ x, max (x - z) 0 ∂gaussianReal 0 1 ≤ stdNormalPDF z / z ^ 2 :=
      gaussian_trunc_exp_le hz_pos
    have hexp_z : Real.exp (-(z ^ 2) / 2) = (h : ℝ)⁻¹ := by
      rw [hz_sq]
      have : -(2 * Real.log (h : ℝ)) / 2 = -Real.log (h : ℝ) := by ring
      rw [this, Real.exp_neg, Real.exp_log hpos]
    have hpdf_z : stdNormalPDF z = (√(2 * π))⁻¹ * (h : ℝ)⁻¹ := by
      rw [stdNormalPDF_eq, hexp_z]
    have hneg_rhs : -z + ((h : ℝ) - 1) * (stdNormalPDF z / z ^ 2) ≤ 0 := by
      rw [hpdf_z]
      have hprod : ((h : ℝ) - 1) * ((√(2 * π))⁻¹ * (h : ℝ)⁻¹ / z ^ 2) ≤
          (√(2 * π))⁻¹ / z ^ 2 := by
        have h1 : ((h : ℝ) - 1) * (h : ℝ)⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ hpos]
          linarith
        have hnonneg : 0 ≤ (√(2 * π))⁻¹ / z ^ 2 := by positivity
        calc ((h : ℝ) - 1) * ((√(2 * π))⁻¹ * (h : ℝ)⁻¹ / z ^ 2)
            = (((h : ℝ) - 1) * (h : ℝ)⁻¹) * ((√(2 * π))⁻¹ / z ^ 2) := by ring
          _ ≤ 1 * ((√(2 * π))⁻¹ / z ^ 2) := mul_le_mul_of_nonneg_right h1 hnonneg
          _ = (√(2 * π))⁻¹ / z ^ 2 := one_mul _
      have hlt : (√(2 * π))⁻¹ / z ^ 2 < z := by
        rw [div_lt_iff₀ (sq_pos_of_pos hz_pos)]
        have hz3 : 1 < z * z ^ 2 := by nlinarith
        linarith [inv_sqrt_two_pi_lt_one]
      linarith
    have hint_le0 : ∫ ω, (ω.1 / √v - z) * (τ ω : ℝ) ∂gittinsMeasure 0 v h ≤ 0 := by
      dsimp only [Pi.add_apply, Pi.sub_apply] at hint_le
      have hsub_int : Integrable (fun ω : GittinsSpace h => ω.1 / √v - z) (gittinsMeasure 0 v h) :=
        hint_std.sub (integrable_const z)
      have hmul_int : Integrable (fun ω : GittinsSpace h => ((h : ℝ) - 1) * max (ω.1 / √v - z) 0)
          (gittinsMeasure 0 v h) := hint_max.const_mul ((h : ℝ) - 1)
      rw [integral_add hsub_int hmul_int, integral_const_mul, hint_rhs1, hint_rhs2] at hint_le
      have hhm1 : 0 ≤ (h : ℝ) - 1 := by linarith
      calc ∫ ω, (ω.1 / √v - z) * (τ ω : ℝ) ∂gittinsMeasure 0 v h
          ≤ -z + ((h : ℝ) - 1) * ∫ x, max (x - z) 0 ∂gaussianReal 0 1 := hint_le
        _ ≤ -z + ((h : ℝ) - 1) * (stdNormalPDF z / z ^ 2) := by
            gcongr
        _ ≤ 0 := hneg_rhs
    have hexpand_lhs : ∫ ω, (ω.1 / √v - z) * (τ ω : ℝ) ∂gittinsMeasure 0 v h =
        (√v)⁻¹ * (∫ ω, ω.1 * (τ ω : ℝ) ∂gittinsMeasure 0 v h) -
        z * (∫ ω, (τ ω : ℝ) ∂gittinsMeasure 0 v h) := by
      have heq : (fun ω : GittinsSpace h => (ω.1 / √v - z) * (τ ω : ℝ)) =
          fun ω => (√v)⁻¹ * (ω.1 * (τ ω : ℝ)) - z * (τ ω : ℝ) := by
        ext ω
        field_simp [ne_of_gt hsqrt_v_pos]
      rw [heq, integral_sub ((integrable_fst_mul_stoppingTime hτ 0 v).const_mul _)
        ((integrable_stoppingTime_cast hτ 0 v).const_mul z),
        integral_const_mul, integral_const_mul]
    rw [hexpand_lhs] at hint_le0
    have hmul := mul_le_mul_of_nonneg_left hint_le0 hsqrt_v_pos.le
    rw [mul_zero, mul_sub, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hsqrt_v_pos), one_mul] at hmul
    linarith

-- ============================================================================
-- Section 2.4: Joint Gaussian Factorization for Two-Stage Stopping Time
-- ============================================================================

def sumNoise (h k : ℕ) (η : Fin h → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin h => j.val < k), η j

lemma measurable_sumNoise (h k : ℕ) : Measurable (sumNoise h k) := by
  unfold sumNoise
  exact Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)

lemma map_sumNoise_pi {h k : ℕ} (hk : k ≤ h) :
    (Measure.pi fun _ : Fin h => gaussianReal 0 1).map (sumNoise h k) =
      gaussianReal 0 (k : ℝ≥0) := by
  induction k with
  | zero =>
    have h0 : sumNoise h 0 = fun _ => (0 : ℝ) := by
      ext η
      simp [sumNoise]
    rw [h0, Measure.map_const]
    simp [gaussianReal_zero_var]
  | succ m ih =>
    have hm : m < h := hk
    let j0 : Fin h := ⟨m, hm⟩
    let s : Finset (Fin h) := Finset.univ.filter (fun j : Fin h => j.val < m)
    have hj0_notMem : j0 ∉ s := by simp [s, j0]
    have hfilter : Finset.univ.filter (fun j : Fin h => j.val < m + 1) = insert j0 s := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s, j0, Fin.ext_iff]
      omega
    have hsum_eq : sumNoise h (m + 1) = fun η => sumNoise h m η + η j0 := by
      ext η
      unfold sumNoise
      rw [hfilter, Finset.sum_insert hj0_notMem, add_comm]
    rw [hsum_eq]
    have hi : iIndepFun (fun (j : Fin h) (η : Fin h → ℝ) => η j)
        (Measure.pi fun _ : Fin h => gaussianReal 0 1) :=
      iIndepFun_pi (fun _ => aemeasurable_id)
    have hsum_fn : sumNoise h m = ∑ j ∈ s, fun η : Fin h → ℝ => η j := by
      ext η; simp [sumNoise, s]
    have hind : IndepFun (sumNoise h m) (fun η => η j0)
        (Measure.pi fun _ : Fin h => gaussianReal 0 1) := by
      rw [hsum_fn]
      exact hi.indepFun_finset_sum_of_notMem (fun _ => measurable_pi_apply _) hj0_notMem
    have hmap1 := ih (Nat.le_of_succ_le hk)
    have hmap2 : (Measure.pi fun _ : Fin h => gaussianReal 0 1).map (fun η => η j0) =
        gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin h => gaussianReal 0 1) j0).map_eq
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind hmap1 hmap2
    simpa [Nat.cast_succ] using hadd

lemma gaussian_two_stage_pdf_factor {v : ℝ} (hv : 0 < v) {k : ℕ} (hk : 1 ≤ k) (r m : ℝ) :
    gaussianPDFReal 0 (Real.toNNReal v) (r + m) *
      gaussianPDFReal 0 (k : ℝ≥0) (m / v - (k : ℝ) * r) * ((1 + (k : ℝ) * v) / v) =
    gaussianPDFReal 0 (Real.toNNReal (v / (1 + (k : ℝ) * v))) r *
      gaussianPDFReal 0 (Real.toNNReal ((k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v))) m := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have h1kv_pos : 0 < 1 + (k : ℝ) * v := by positivity
  have hvR_pos : 0 < v / (1 + (k : ℝ) * v) := by positivity
  have hvM_pos : 0 < (k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v) := by positivity
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_natCast,
    Real.coe_toNNReal _ hv.le, Real.coe_toNNReal _ hvR_pos.le, Real.coe_toNNReal _ hvM_pos.le]
  have hexp_eq :
      -((r + m) ^ 2) / (2 * v) + -((m / v - (k : ℝ) * r) ^ 2) / (2 * (k : ℝ)) =
      -(r ^ 2) / (2 * (v / (1 + (k : ℝ) * v))) +
      -(m ^ 2) / (2 * ((k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v))) := by
    field_simp [ne_of_gt hv, ne_of_gt hk_pos, ne_of_gt h1kv_pos]
    ring
  have hconst_eq :
      (√(2 * π * v))⁻¹ * (√(2 * π * (k : ℝ)))⁻¹ * ((1 + (k : ℝ) * v) / v) =
      (√(2 * π * (v / (1 + (k : ℝ) * v))))⁻¹ *
      (√(2 * π * ((k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v))))⁻¹ := by
    have hsqrt_l : √(2 * π * v) * √(2 * π * (k : ℝ)) = 2 * π * √(v * (k : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have : 2 * π * v * (2 * π * (k : ℝ)) = (2 * π) ^ 2 * (v * (k : ℝ)) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsqrt_r :
        √(2 * π * (v / (1 + (k : ℝ) * v))) *
          √(2 * π * ((k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v))) =
        2 * π * v * √(v * (k : ℝ)) / (1 + (k : ℝ) * v) := by
      rw [← Real.sqrt_mul (by positivity)]
      have : 2 * π * (v / (1 + (k : ℝ) * v)) *
          (2 * π * ((k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v))) =
          (2 * π * v / (1 + (k : ℝ) * v)) ^ 2 * (v * (k : ℝ)) := by
        field_simp [ne_of_gt h1kv_pos]
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    rw [← mul_inv, ← mul_inv, hsqrt_l, hsqrt_r]
    have hpi : (2 : ℝ) * π ≠ 0 := by positivity
    have hsqvk : √(v * (k : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    field_simp [hpi, hsqvk, ne_of_gt hv, ne_of_gt h1kv_pos]
  calc (√(2 * π * v))⁻¹ * Real.exp (-((r + m) ^ 2) / (2 * v)) *
        ((√(2 * π * (k : ℝ)))⁻¹ * Real.exp (-((m / v - (k : ℝ) * r) ^ 2) / (2 * (k : ℝ)))) *
        ((1 + (k : ℝ) * v) / v)
      = ((√(2 * π * v))⁻¹ * (√(2 * π * (k : ℝ)))⁻¹ * ((1 + (k : ℝ) * v) / v)) *
        Real.exp (-((r + m) ^ 2) / (2 * v) + -((m / v - (k : ℝ) * r) ^ 2) / (2 * (k : ℝ))) := by
        rw [Real.exp_add]; ring
    _ = ((√(2 * π * (v / (1 + (k : ℝ) * v))))⁻¹ *
          (√(2 * π * ((k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v))))⁻¹) *
        Real.exp (-(r ^ 2) / (2 * (v / (1 + (k : ℝ) * v))) +
          -(m ^ 2) / (2 * ((k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v)))) := by
        rw [hconst_eq, hexp_eq]
    _ = (√(2 * π * (v / (1 + (k : ℝ) * v))))⁻¹ *
          Real.exp (-(r ^ 2) / (2 * (v / (1 + (k : ℝ) * v)))) *
        ((√(2 * π * ((k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v))))⁻¹ *
          Real.exp (-(m ^ 2) / (2 * ((k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v))))) := by
        rw [Real.exp_add]; ring

lemma lintegral_comp_mul_left_pos {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ m : ℝ, g (c * m) = ENNReal.ofReal c⁻¹ * ∫⁻ u : ℝ, g u := by
  have hmap : (volume : Measure ℝ).map (c * ·) = ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
    refine Measure.ext (fun s hs => ?_)
    rw [Measure.map_apply (measurable_const_mul c) hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (c * ·) ⁻¹' s = c⁻¹ • s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
      constructor
      · intro hx; exact ⟨c * x, hx, by field_simp [ne_of_gt hc]⟩
      · rintro ⟨y, hy, rfl⟩
        have : c * (c⁻¹ * y) = y := by field_simp [ne_of_gt hc]
        rwa [this]
    rw [hpre, Measure.addHaar_smul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.2 hc)]
  rw [← lintegral_map hg (measurable_const_mul c), hmap, lintegral_smul_measure, smul_eq_mul]

-- Exact pushforward law of (R_k, M_k) from (Z_0, U_k) via Tonelli + 1D Lebesgue substitutions.
lemma map_two_stage_eq {v : ℝ} (hv : 0 < v) {k : ℕ} (hk : 1 ≤ k) :
    ((gaussianReal 0 (Real.toNNReal v)).prod (gaussianReal 0 (k : ℝ≥0))).map
      (fun p : ℝ × ℝ =>
        let a := v / (1 + (k : ℝ) * v)
        (p.1 - a * ((k : ℝ) * p.1 + p.2), a * ((k : ℝ) * p.1 + p.2))) =
    (gaussianReal 0 (Real.toNNReal (v / (1 + (k : ℝ) * v)))).prod
      (gaussianReal 0 (Real.toNNReal ((k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v)))) := by
  set a : ℝ := v / (1 + (k : ℝ) * v)
  set c : ℝ := (1 + (k : ℝ) * v) / v
  set vR : ℝ≥0 := Real.toNNReal (v / (1 + (k : ℝ) * v))
  set vM : ℝ≥0 := Real.toNNReal ((k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v))
  let S : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - a * ((k : ℝ) * p.1 + p.2), a * ((k : ℝ) * p.1 + p.2))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have h1kv_pos : 0 < 1 + (k : ℝ) * v := by positivity
  have hc_pos : 0 < c := by positivity
  have hv_ne : Real.toNNReal v ≠ 0 := by
    intro h0; exact (ne_of_gt hv) (by simpa [Real.coe_toNNReal _ hv.le] using congrArg NNReal.toReal h0)
  have hk_ne : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hk)
  have hvR_pos : 0 < v / (1 + (k : ℝ) * v) := by positivity
  have hvM_pos : 0 < (k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v) := by positivity
  have hvR_ne : vR ≠ 0 := by
    intro h0; exact (ne_of_gt hvR_pos) (by simpa [vR, Real.coe_toNNReal _ hvR_pos.le] using congrArg NNReal.toReal h0)
  have hvM_ne : vM ≠ 0 := by
    intro h0; exact (ne_of_gt hvM_pos) (by simpa [vM, Real.coe_toNNReal _ hvM_pos.le] using congrArg NNReal.toReal h0)
  have hS_meas : Measurable S :=
    (measurable_fst.sub (measurable_const.mul ((measurable_const.mul measurable_fst).add measurable_snd))).prodMk
      (measurable_const.mul ((measurable_const.mul measurable_fst).add measurable_snd))
  refine Measure.ext (fun s hs => ?_)
  rw [Measure.map_apply hS_meas hs]
  -- Rewrite LHS as iterated lintegral over volume.
  have hLHS : ((gaussianReal 0 (Real.toNNReal v)).prod (gaussianReal 0 (k : ℝ≥0))) (S ⁻¹' s) =
      ∫⁻ z : ℝ, ∫⁻ u : ℝ,
        ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal v) z * gaussianPDFReal 0 (k : ℝ≥0) u) *
        s.indicator 1 (S (z, u)) := by
    rw [← lintegral_indicator_one (hS_meas hs),
      lintegral_prod _ (measurable_one.indicator (hS_meas hs)).aemeasurable]
    rw [gaussianReal_of_var_ne_zero 0 hv_ne,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 _)]
    · congr 1; ext z
      simp only [Pi.mul_apply]
      rw [gaussianReal_of_var_ne_zero 0 hk_ne,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 _)]
      · rw [← lintegral_const_mul _]
        · congr 1; ext u
          simp only [Pi.mul_apply, gaussianPDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
          have hind : (S ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (z, u) = s.indicator 1 (S (z, u)) := by
            by_cases hmem : S (z, u) ∈ s <;> simp [Set.indicator, hmem]
          rw [hind, mul_assoc]
        · exact (measurable_gaussianPDF 0 _).mul
            ((measurable_one.indicator (hS_meas hs)).comp (measurable_const.prodMk measurable_id))
      · exact (measurable_one.indicator (hS_meas hs)).comp (measurable_const.prodMk measurable_id)
    · exact Measurable.lintegral_prod_right' (measurable_one.indicator (hS_meas hs))
  -- Rewrite RHS as iterated lintegral over volume.
  have hRHS : ((gaussianReal 0 vR).prod (gaussianReal 0 vM)) s =
      ∫⁻ r : ℝ, ∫⁻ m : ℝ,
        ENNReal.ofReal (gaussianPDFReal 0 vR r * gaussianPDFReal 0 vM m) *
        s.indicator 1 (r, m) := by
    rw [← lintegral_indicator_one hs,
      lintegral_prod _ (measurable_one.indicator hs).aemeasurable]
    rw [gaussianReal_of_var_ne_zero 0 hvR_ne,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 _)]
    · congr 1; ext r
      simp only [Pi.mul_apply]
      rw [gaussianReal_of_var_ne_zero 0 hvM_ne,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 _)]
      · rw [← lintegral_const_mul _]
        · congr 1; ext m
          simp only [Pi.mul_apply, gaussianPDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mul_assoc]
        · exact (measurable_gaussianPDF 0 _).mul
            ((measurable_one.indicator hs).comp (measurable_const.prodMk measurable_id))
      · exact (measurable_one.indicator hs).comp (measurable_const.prodMk measurable_id)
    · exact Measurable.lintegral_prod_right' (measurable_one.indicator hs)
  rw [hLHS, hRHS]
  -- Step 1: In the inner u-integral, substitute u = c * m - k * z (so m = a * (k * z + u)).
  have hstep1 : ∀ z : ℝ,
      (∫⁻ u : ℝ, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal v) z *
          gaussianPDFReal 0 (k : ℝ≥0) u) * s.indicator 1 (S (z, u))) =
      ∫⁻ m : ℝ, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal v) z *
          gaussianPDFReal 0 (k : ℝ≥0) (c * m - (k : ℝ) * z) * c) *
        s.indicator 1 (z - m, m) := by
    intro z
    have hshift : ∀ f : ℝ → ℝ≥0∞, ∫⁻ u : ℝ, f u = ∫⁻ u : ℝ, f (u - (k : ℝ) * z) :=
      fun f => (lintegral_sub_right_eq_self f ((k : ℝ) * z)).symm
    rw [hshift]
    have hg_meas : Measurable (fun u : ℝ =>
        ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal v) z *
          gaussianPDFReal 0 (k : ℝ≥0) (u - (k : ℝ) * z)) *
        s.indicator 1 (S (z, u - (k : ℝ) * z))) := by
      have hc2 : Continuous (gaussianPDFReal 0 (k : ℝ≥0)) := by unfold gaussianPDFReal; fun_prop
      have hm1 : Measurable (fun u : ℝ =>
          gaussianPDFReal 0 (Real.toNNReal v) z *
          gaussianPDFReal 0 (k : ℝ≥0) (u - (k : ℝ) * z)) :=
        measurable_const.mul (hc2.measurable.comp (measurable_id.sub measurable_const))
      have hm2 : Measurable (fun u : ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (S (z, u - (k : ℝ) * z))) :=
        (measurable_one.indicator hs).comp
          (hS_meas.comp (measurable_const.prodMk (measurable_id.sub measurable_const)))
      exact hm1.ennreal_ofReal.mul hm2
    have hscale := lintegral_comp_mul_left_pos hc_pos hg_meas
    have hc_mul : ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ *
        ∫⁻ u : ℝ, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal v) z *
          gaussianPDFReal 0 (k : ℝ≥0) (u - (k : ℝ) * z)) *
          s.indicator 1 (S (z, u - (k : ℝ) * z))) =
        ∫⁻ u : ℝ, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal v) z *
          gaussianPDFReal 0 (k : ℝ≥0) (u - (k : ℝ) * z)) *
          s.indicator 1 (S (z, u - (k : ℝ) * z)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le,
        mul_inv_cancel₀ (ne_of_gt hc_pos), ENNReal.ofReal_one, one_mul]
    rw [← hc_mul, ← hscale, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; ext m
    have hS_eval : S (z, c * m - (k : ℝ) * z) = (z - m, m) := by
      ext
      · simp only [S, a, c]
        field_simp [ne_of_gt hv, ne_of_gt h1kv_pos]; ring
      · simp only [S, a, c]
        field_simp [ne_of_gt hv, ne_of_gt h1kv_pos]; ring
    rw [hS_eval, ← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le]
    congr 2
    ring
  simp_rw [hstep1]
  -- Step 2: Swap z and m by Tonelli.
  have hmeas_zm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal v) p.1 *
        gaussianPDFReal 0 (k : ℝ≥0) (c * p.2 - (k : ℝ) * p.1) * c) *
      s.indicator 1 (p.1 - p.2, p.2)) := by
    have hm1 : Measurable (fun p : ℝ × ℝ =>
        gaussianPDFReal 0 (Real.toNNReal v) p.1 *
        gaussianPDFReal 0 (k : ℝ≥0) (c * p.2 - (k : ℝ) * p.1) * c) := by
      have hc1 : Continuous (gaussianPDFReal 0 (Real.toNNReal v)) := by
        unfold gaussianPDFReal; fun_prop
      have hc2 : Continuous (gaussianPDFReal 0 (k : ℝ≥0)) := by
        unfold gaussianPDFReal; fun_prop
      exact ((hc1.measurable.comp measurable_fst).mul
        (hc2.measurable.comp ((measurable_const.mul measurable_snd).sub
          (measurable_const.mul measurable_fst)))).mul measurable_const
    have hm2 : Measurable (fun p : ℝ × ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1 - p.2, p.2)) :=
      (measurable_one.indicator hs).comp ((measurable_fst.sub measurable_snd).prodMk measurable_snd)
    exact hm1.ennreal_ofReal.mul hm2
  rw [lintegral_lintegral_swap hmeas_zm.aemeasurable]
  -- Step 3: In the inner z-integral, substitute z = r + m.
  have hstep3 : ∀ m : ℝ,
      (∫⁻ z : ℝ, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal v) z *
          gaussianPDFReal 0 (k : ℝ≥0) (c * m - (k : ℝ) * z) * c) *
        s.indicator 1 (z - m, m)) =
      ∫⁻ r : ℝ, ENNReal.ofReal (gaussianPDFReal 0 vR r * gaussianPDFReal 0 vM m) *
        s.indicator 1 (r, m) := by
    intro m
    rw [← lintegral_add_right_eq_self _ m]
    congr 1; ext r
    have hsub : r + m - m = r := add_sub_cancel_right r m
    have harg : c * m - (k : ℝ) * (r + m) = m / v - (k : ℝ) * r := by
      simp only [c]; field_simp [ne_of_gt hv]; ring
    rw [hsub, harg, gaussian_two_stage_pdf_factor hv hk r m]
  simp_rw [hstep3]
  -- Step 4: Swap m and r back by Tonelli.
  have hmeas_mr : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (gaussianPDFReal 0 vR p.2 * gaussianPDFReal 0 vM p.1) *
      s.indicator 1 (p.2, p.1)) := by
    have hm1 : Measurable (fun p : ℝ × ℝ =>
        gaussianPDFReal 0 vR p.2 * gaussianPDFReal 0 vM p.1) := by
      have hc1 : Continuous (gaussianPDFReal 0 vR) := by unfold gaussianPDFReal; fun_prop
      have hc2 : Continuous (gaussianPDFReal 0 vM) := by unfold gaussianPDFReal; fun_prop
      exact (hc1.measurable.comp measurable_snd).mul (hc2.measurable.comp measurable_fst)
    have hm2 : Measurable (fun p : ℝ × ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.2, p.1)) :=
      (measurable_one.indicator hs).comp (measurable_snd.prodMk measurable_fst)
    exact hm1.ennreal_ofReal.mul hm2
  rw [lintegral_lintegral_swap hmeas_mr.aemeasurable]

-- ============================================================================
-- Section 2.5: Lemma 4 — Two-Stage Stopping-Time Lower Bounds on alpha(v, h)
-- ============================================================================

-- Lemma 4(1): Two-stage payoff criterion.
lemma gittinsAlpha_ge_two_stage {v : ℝ} (hv : 0 < v) {h k : ℕ} (hk1 : 1 ≤ k) (hkh : k < h)
    {z : ℝ} (_hz : 0 < z)
    (hcond : 0 ≤ -(k : ℝ) * z + ((h - k : ℕ) : ℝ) *
      ∫ x, max (x - z) 0 ∂gaussianReal 0 (Real.toNNReal ((k : ℝ) / (v⁻¹ + (k : ℝ))))) :
    z * √v ≤ gittinsAlpha v h := by
  have hh1 : 1 ≤ h := by omega
  have hkh_le : k ≤ h := le_of_lt hkh
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
  have h1kv_pos : 0 < 1 + (k : ℝ) * v := by positivity
  have hsqrt_v_pos : 0 < √v := Real.sqrt_pos.2 hv
  set a : ℝ := v / (1 + (k : ℝ) * v)
  set lam : ℝ := z * √v
  let Sk : GittinsSpace h → ℝ := fun ω =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin h => j.val < k), hypObs h ω j
  let Mk : GittinsSpace h → ℝ := fun ω => a * Sk ω
  let Rk : GittinsSpace h → ℝ := fun ω => ω.1 - Mk ω
  let τ : GittinsSpace h → ℕ := fun ω => if lam < Mk ω then h else k
  -- Prove τ is a valid stopping time in obsFiltration h.
  have hSk_meas_Fk : Measurable[obsFiltration h k] Sk := by
    have hcomp : Sk = (fun (y : {i : Fin h // i.val < k} → ℝ) => ∑ j : {i : Fin h // i.val < k}, y j) ∘
        (fun ω (j : {i : Fin h // i.val < k}) => hypObs h ω j.1) := by
      ext ω
      simp only [Function.comp_apply, Sk]
      rw [← Finset.sum_subtype (Finset.univ.filter (fun j : Fin h => j.val < k))
        (by intro x; simp)]
    rw [hcomp]
    refine Measurable.comp ?_ (Measurable.of_comap_le le_rfl)
    exact Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)
  have hMk_meas_Fk : Measurable[obsFiltration h k] Mk :=
    measurable_const.mul hSk_meas_Fk
  have hτ : IsStoppingTime h τ := by
    refine ⟨fun ω => by dsimp [τ]; split_ifs <;> omega, fun j hj1 hjh => ?_⟩
    by_cases hjk : j = k
    · subst hjk
      have heq : {ω | τ ω = j} = {ω | Mk ω ≤ lam} := by
        ext ω; simp only [Set.mem_setOf_eq, τ]; split_ifs with hlt
        · exact ⟨fun h => absurd h (ne_of_gt hkh), fun h => absurd hlt (not_lt.2 h)⟩
        · exact ⟨fun _ => not_lt.1 hlt, fun _ => rfl⟩
      rw [heq]
      exact hMk_meas_Fk measurableSet_Iic
    · by_cases hjh' : j = h
      · subst hjh'
        have heq : {ω | τ ω = j} = {ω | lam < Mk ω} := by
          ext ω; simp only [Set.mem_setOf_eq, τ]; split_ifs with hlt
          · exact ⟨fun _ => hlt, fun _ => rfl⟩
          · exact ⟨fun h => absurd h (ne_of_lt hkh), fun h => absurd h hlt⟩
        rw [heq]
        exact obsFiltration_mono hkh_le _ (hMk_meas_Fk measurableSet_Ioi)
      · have hempty : {ω | τ ω = j} = ∅ := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, τ]
          split_ifs <;> omega
        rw [hempty]
        exact @MeasurableSet.empty _ (obsFiltration h j)
  -- Joint pushforward of (R_k, M_k) under gittinsMeasure 0 v h.
  let vR : ℝ≥0 := Real.toNNReal (v / (1 + (k : ℝ) * v))
  let vM : ℝ≥0 := Real.toNNReal ((k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v))
  have hSk_split : ∀ ω : GittinsSpace h, Sk ω = (k : ℝ) * ω.1 + sumNoise h k ω.2 := by
    intro ω
    unfold Sk sumNoise hypObs
    rw [Finset.sum_add_distrib, Finset.sum_const]
    have hcard : (Finset.univ.filter (fun j : Fin h => j.val < k)).card = k := by
      have hbij : (Finset.univ.filter (fun j : Fin h => j.val < k)).card = (Finset.range k).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.2 hj
        · intro j₁ _ j₂ _ heq; exact Fin.ext heq
        · intro n hn
          rw [Finset.mem_range] at hn
          exact ⟨⟨n, lt_of_lt_of_le hn hkh_le⟩, by simp [hn], rfl⟩
      rw [hbij, Finset.card_range]
    rw [hcard, nsmul_eq_mul]
  have hZU_meas : Measurable (fun ω : GittinsSpace h => (ω.1, sumNoise h k ω.2)) :=
    measurable_fst.prodMk ((measurable_sumNoise h k).comp measurable_snd)
  have hmap_ZU : (gittinsMeasure 0 v h).map (fun ω => (ω.1, sumNoise h k ω.2)) =
      (gaussianReal 0 (Real.toNNReal v)).prod (gaussianReal 0 (k : ℝ≥0)) := by
    unfold gittinsMeasure
    change ((gaussianReal 0 (Real.toNNReal v)).prod (Measure.pi fun _ : Fin h => gaussianReal 0 1)).map
      (Prod.map id (sumNoise h k)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_sumNoise h k),
      Measure.map_id, map_sumNoise_pi hkh_le]
  have hmap_RM : (gittinsMeasure 0 v h).map (fun ω => (Rk ω, Mk ω)) =
      (gaussianReal 0 vR).prod (gaussianReal 0 vM) := by
    let S : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - a * ((k : ℝ) * p.1 + p.2), a * ((k : ℝ) * p.1 + p.2))
    have hS_meas : Measurable S :=
      (measurable_fst.sub (measurable_const.mul ((measurable_const.mul measurable_fst).add measurable_snd))).prodMk
        (measurable_const.mul ((measurable_const.mul measurable_fst).add measurable_snd))
    have hcomp : (fun ω : GittinsSpace h => (Rk ω, Mk ω)) =
        S ∘ (fun ω => (ω.1, sumNoise h k ω.2)) := by
      ext ω <;> simp [S, Rk, Mk, hSk_split ω]
    rw [hcomp, ← Measure.map_map hS_meas hZU_meas, hmap_ZU]
    exact map_two_stage_eq hv hk1
  have hRM_meas : Measurable (fun ω : GittinsSpace h => (Rk ω, Mk ω)) := by
    have hMk_m : Measurable Mk := hMk_meas_Fk.mono (obsFiltration_le h k) le_rfl
    exact (measurable_fst.sub hMk_m).prodMk hMk_m
  -- Compute E[R_k * 1_{M_k > lam}] = 0.
  have hR_ind_zero : ∫ ω, (if lam < Mk ω then Rk ω else 0) ∂gittinsMeasure 0 v h = 0 := by
    let fR : ℝ × ℝ → ℝ := fun q => if lam < q.2 then q.1 else 0
    have hfR_meas : Measurable fR :=
      Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_fst measurable_const
    have h1 : ∫ ω, fR (Rk ω, Mk ω) ∂gittinsMeasure 0 v h =
        ∫ q, fR q ∂((gaussianReal 0 vR).prod (gaussianReal 0 vM)) := by
      rw [← hmap_RM, integral_map hRM_meas.aemeasurable hfR_meas.aestronglyMeasurable]
    change ∫ ω, fR (Rk ω, Mk ω) ∂gittinsMeasure 0 v h = 0
    rw [h1]
    have hint_fR : Integrable fR ((gaussianReal 0 vR).prod (gaussianReal 0 vM)) := by
      have hid : Integrable (fun q : ℝ × ℝ => q.1) ((gaussianReal 0 vR).prod (gaussianReal 0 vM)) := by
        have h0 : Integrable (fun x : ℝ => x) (gaussianReal 0 vR) := by
          rw [← memLp_one_iff_integrable]; exact memLp_id_gaussianReal 1
        have hmfst : ((gaussianReal 0 vR).prod (gaussianReal 0 vM)).map Prod.fst = gaussianReal 0 vR := by
          simp [Measure.map_fst_prod]
        rw [← hmfst] at h0
        exact (integrable_map_measure h0.aestronglyMeasurable measurable_fst.aemeasurable).1 h0
      refine hid.norm.mono' hfR_meas.aestronglyMeasurable (ae_of_all _ (fun q => ?_))
      dsimp [fR]; split_ifs
      · exact le_rfl
      · simp
    rw [integral_prod_symm _ hint_fR]
    have hinner : ∀ m : ℝ, ∫ r : ℝ, fR (r, m) ∂gaussianReal 0 vR = 0 := by
      intro m
      dsimp [fR]
      split_ifs
      · exact integral_id_gaussianReal
      · simp
    simp_rw [hinner]
    simp
  -- Compute E[max (M_k - lam) 0] = sqrt(v) * E[max (Mtilde_k - z) 0].
  have hM_trunc : ∫ ω, max (Mk ω - lam) 0 ∂gittinsMeasure 0 v h =
      √v * ∫ x, max (x - z) 0 ∂gaussianReal 0 (Real.toNNReal ((k : ℝ) / (v⁻¹ + (k : ℝ)))) := by
    have hmap_M : (gittinsMeasure 0 v h).map Mk = gaussianReal 0 vM := by
      have hcomp : Mk = Prod.snd ∘ (fun ω => (Rk ω, Mk ω)) := rfl
      rw [hcomp, ← Measure.map_map measurable_snd hRM_meas, hmap_RM]
      simp [Measure.map_snd_prod]
    have hMk_m : Measurable Mk := hMk_meas_Fk.mono (obsFiltration_le h k) le_rfl
    have h1 : ∫ ω, max (Mk ω - lam) 0 ∂gittinsMeasure 0 v h =
        ∫ x, max (x - lam) 0 ∂gaussianReal 0 vM := by
      rw [← hmap_M, integral_map hMk_m.aemeasurable (by fun_prop)]
    rw [h1]
    set vT : ℝ≥0 := Real.toNNReal ((k : ℝ) / (v⁻¹ + (k : ℝ)))
    have hvT_pos : 0 < (k : ℝ) / (v⁻¹ + (k : ℝ)) := by positivity
    have hscale_meas : gaussianReal 0 vM = (gaussianReal 0 vT).map (√v * ·) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext
        simp only [vM, vT, NNReal.coe_mul, NNReal.coe_mk,
          Real.coe_toNNReal _ (by positivity : 0 ≤ (k : ℝ) * v ^ 2 / (1 + (k : ℝ) * v)),
          Real.coe_toNNReal _ hvT_pos.le]
        rw [Real.sq_sqrt hv.le]
        have hvinv : v⁻¹ + (k : ℝ) = (1 + (k : ℝ) * v) / v := by field_simp [ne_of_gt hv]
        rw [hvinv]
        field_simp [ne_of_gt hv, ne_of_gt h1kv_pos]
    rw [hscale_meas, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
    congr 1; ext x
    rw [mul_max_of_nonneg _ _ hsqrt_v_pos.le, mul_zero, mul_sub]
    simp only [lam, mul_comm]
  -- Evaluate E[(Z_0 - lam) * τ].
  have hMk_m : Measurable Mk := hMk_meas_Fk.mono (obsFiltration_le h k) le_rfl
  have hint_Z : Integrable (fun ω : GittinsSpace h => ω.1) (gittinsMeasure 0 v h) :=
    integrable_fst_gittinsMeasure 0 v h
  have hint_M : Integrable Mk (gittinsMeasure 0 v h) := by
    have hmap_M : (gittinsMeasure 0 v h).map Mk = gaussianReal 0 vM := by
      have hcomp : Mk = Prod.snd ∘ (fun ω => (Rk ω, Mk ω)) := rfl
      rw [hcomp, ← Measure.map_map measurable_snd hRM_meas, hmap_RM]
      simp [Measure.map_snd_prod]
    have h0 : Integrable (fun x : ℝ => x) (gaussianReal 0 vM) := by
      rw [← memLp_one_iff_integrable]; exact memLp_id_gaussianReal 1
    rw [← hmap_M] at h0
    exact (integrable_map_measure h0.aestronglyMeasurable hMk_m.aemeasurable).1 h0
  have hint_R_ind : Integrable (fun ω => if lam < Mk ω then Rk ω else 0) (gittinsMeasure 0 v h) := by
    have hm : AEStronglyMeasurable (fun ω => if lam < Mk ω then Rk ω else 0) (gittinsMeasure 0 v h) :=
      (Measurable.ite (measurableSet_lt measurable_const hMk_m)
        (measurable_fst.sub hMk_m) measurable_const).aestronglyMeasurable
    refine (hint_Z.sub hint_M).norm.mono' hm (ae_of_all _ (fun ω => ?_))
    split_ifs
    · exact le_rfl
    · simp
  have hint_M_trunc : Integrable (fun ω => max (Mk ω - lam) 0) (gittinsMeasure 0 v h) :=
    (hint_M.sub (integrable_const lam)).sup (integrable_const 0)
  have hdecomp : (fun ω : GittinsSpace h => (ω.1 - lam) * (τ ω : ℝ)) =
      fun ω => (k : ℝ) * (ω.1 - lam) +
        ((h - k : ℕ) : ℝ) * (max (Mk ω - lam) 0 + (if lam < Mk ω then Rk ω else 0)) := by
    ext ω
    have hhk : ((h - k : ℕ) : ℝ) = (h : ℝ) - (k : ℝ) := Nat.cast_sub hkh_le
    rw [hhk]
    dsimp only [τ, Rk]
    split_ifs with hlt
    · rw [max_eq_left (sub_nonneg.2 hlt.le)]
      ring
    · rw [max_eq_right (sub_nonpos.2 (not_lt.1 hlt))]
      ring
  have hint_eval : ∫ ω, (ω.1 - lam) * (τ ω : ℝ) ∂gittinsMeasure 0 v h =
      √v * (-(k : ℝ) * z + ((h - k : ℕ) : ℝ) *
        ∫ x, max (x - z) 0 ∂gaussianReal 0 (Real.toNNReal ((k : ℝ) / (v⁻¹ + (k : ℝ))))) := by
    have h1 : Integrable (fun ω : GittinsSpace h => (k : ℝ) * (ω.1 - lam)) (gittinsMeasure 0 v h) :=
      (hint_Z.sub (integrable_const lam)).const_mul (k : ℝ)
    have h2 : Integrable (fun ω : GittinsSpace h =>
        ((h - k : ℕ) : ℝ) * (max (Mk ω - lam) 0 + if lam < Mk ω then Rk ω else 0))
        (gittinsMeasure 0 v h) :=
      (hint_M_trunc.add hint_R_ind).const_mul ((h - k : ℕ) : ℝ)
    rw [hdecomp, integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_sub hint_Z (integrable_const lam), integral_fst_gittinsMeasure,
      integral_const, smul_eq_mul,
      integral_add hint_M_trunc hint_R_ind, hR_ind_zero, add_zero, hM_trunc]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul, zero_sub, lam]
    ring
  have hpay_nonneg : 0 ≤ ∫ ω, (ω.1 - lam) * (τ ω : ℝ) ∂gittinsMeasure 0 v h := by
    rw [hint_eval]
    exact mul_nonneg hsqrt_v_pos.le hcond
  have hsplit_pay : ∫ ω, (ω.1 - lam) * (τ ω : ℝ) ∂gittinsMeasure 0 v h =
      (∫ ω, ω.1 * (τ ω : ℝ) ∂gittinsMeasure 0 v h) -
      lam * (∫ ω, (τ ω : ℝ) ∂gittinsMeasure 0 v h) := by
    have heq : (fun ω : GittinsSpace h => (ω.1 - lam) * (τ ω : ℝ)) =
        fun ω => ω.1 * (τ ω : ℝ) - lam * (τ ω : ℝ) := by ext ω; ring
    rw [heq, integral_sub (integrable_fst_mul_stoppingTime hτ 0 v)
      ((integrable_stoppingTime_cast hτ 0 v).const_mul lam), integral_const_mul]
  rw [hsplit_pay] at hpay_nonneg
  have hden_pos : 0 < ∫ ω, (τ ω : ℝ) ∂gittinsMeasure 0 v h :=
    integral_stoppingTime_pos hτ 0 v
  have hge : lam ≤ gittinsPayoff 0 v h τ := by
    unfold gittinsPayoff
    rw [le_div_iff₀ hden_pos]
    linarith
  exact le_trans hge (le_csSup (gittinsPayoff_bddAbove 0 v h) ⟨τ, hτ, rfl⟩)

-- Lemma 4(2): For any fixed v > 0 and z0 >= sqrt 6, alpha(v, h) >= z0 * sqrt(v) for large h.
lemma gittinsAlpha_ge_of_large_h {v z0 : ℝ} (hv : 0 < v) (hz0 : √6 ≤ z0) {h : ℕ}
    (hh : 1 + 2 * √(2 * π) * z0 ^ 3 / ((√(v⁻¹ + 1))⁻¹) ^ 3 *
      Real.exp (z0 ^ 2 / (2 * ((√(v⁻¹ + 1))⁻¹) ^ 2)) ≤ (h : ℝ)) :
    z0 * √v ≤ gittinsAlpha v h := by
  set σ1 : ℝ := (√(v⁻¹ + 1))⁻¹
  have hσ1_pos : 0 < σ1 := by positivity
  have hσ1_sq : σ1 ^ 2 = (1 : ℝ) / (v⁻¹ + 1) := by
    simp only [σ1, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ v⁻¹ + 1), one_div]
  have hσ1_lt1 : σ1 < 1 := by
    have hgt1 : 1 < √(v⁻¹ + 1) := by
      rw [Real.lt_sqrt (by norm_num)]
      have : 0 < v⁻¹ := inv_pos.2 hv
      linarith
    exact inv_lt_one_of_one_lt₀ hgt1
  have hz0_pos : 0 < z0 := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hz0
  have hr0 : √6 ≤ z0 / σ1 := by
    have hlt : z0 < z0 / σ1 := by
      rw [lt_div_iff₀ hσ1_pos]
      nlinarith
    exact le_trans hz0 hlt.le
  have hh_gt1 : 1 < h := by
    have hterm_pos : 0 < 2 * √(2 * π) * z0 ^ 3 / σ1 ^ 3 * Real.exp (z0 ^ 2 / (2 * σ1 ^ 2)) := by
      positivity
    have : (1 : ℝ) < (h : ℝ) := by linarith
    exact_mod_cast this
  refine gittinsAlpha_ge_two_stage hv le_rfl hh_gt1 hz0_pos ?_
  have hvar_eq : Real.toNNReal (((1 : ℕ) : ℝ) / (v⁻¹ + ((1 : ℕ) : ℝ))) = ⟨σ1 ^ 2, sq_nonneg σ1⟩ := by
    ext
    simp only [Nat.cast_one, NNReal.coe_mk, hσ1_sq, Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / (v⁻¹ + 1))]
  rw [hvar_eq]
  have htrunc := gaussian_scaled_trunc_exp_ge_half hσ1_pos hz0_pos hr0
  have hhm1 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by simpa using Nat.cast_sub (le_of_lt hh_gt1)
  rw [hhm1]
  have hhm1_ge : 2 * √(2 * π) * z0 ^ 3 / σ1 ^ 3 * Real.exp (z0 ^ 2 / (2 * σ1 ^ 2)) ≤ (h : ℝ) - 1 := by
    linarith
  have hprod : z0 ≤ ((h : ℝ) - 1) * (σ1 ^ 3 / (2 * √(2 * π) * z0 ^ 2) *
      Real.exp (-(z0 ^ 2) / (2 * σ1 ^ 2))) := by
    have hpos_fac : 0 ≤ σ1 ^ 3 / (2 * √(2 * π) * z0 ^ 2) * Real.exp (-(z0 ^ 2) / (2 * σ1 ^ 2)) := by
      positivity
    have hstep := mul_le_mul_of_nonneg_right hhm1_ge hpos_fac
    refine le_trans ?_ hstep
    have hexp_cancel : Real.exp (z0 ^ 2 / (2 * σ1 ^ 2)) * Real.exp (-(z0 ^ 2) / (2 * σ1 ^ 2)) = 1 := by
      rw [← Real.exp_add]
      have : z0 ^ 2 / (2 * σ1 ^ 2) + -(z0 ^ 2) / (2 * σ1 ^ 2) = 0 := by ring
      rw [this, Real.exp_zero]
    have hpi : √(2 * π) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    apply le_of_eq
    calc z0 = z0 * 1 := (mul_one z0).symm
      _ = z0 * (Real.exp (z0 ^ 2 / (2 * σ1 ^ 2)) * Real.exp (-(z0 ^ 2) / (2 * σ1 ^ 2))) := by
          rw [hexp_cancel]
      _ = 2 * √(2 * π) * z0 ^ 3 / σ1 ^ 3 * Real.exp (z0 ^ 2 / (2 * σ1 ^ 2)) *
          (σ1 ^ 3 / (2 * √(2 * π) * z0 ^ 2) * Real.exp (-(z0 ^ 2) / (2 * σ1 ^ 2))) := by
          field_simp [ne_of_gt hσ1_pos, ne_of_gt hz0_pos, hpi]
  have hhm1_nn : 0 ≤ (h : ℝ) - 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_left htrunc hhm1_nn
  simp only [Nat.cast_one]
  linarith

-- Lemma 4(3): Uniform logarithmic lower bound for v in (0, 1] and v * h >= exp(18).
lemma gittinsAlpha_uniform_lb {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) {h : ℕ} (hh1 : 1 ≤ h)
    (hvh : Real.exp 18 ≤ v * (h : ℝ)) :
    √(Real.log (v * (h : ℝ)) / 2) ≤
      √(2 * Real.log (v * (h : ℝ)) - 5 * Real.log (Real.log (v * (h : ℝ))) - 11) ∧
    √(2 * Real.log (v * (h : ℝ)) - 5 * Real.log (Real.log (v * (h : ℝ))) - 11) ≤
      gittinsAlpha v h / √v := by
  set x : ℝ := v * (h : ℝ)
  set t0 : ℝ := v⁻¹
  set u : ℝ := Real.log x
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 18) hvh
  have ht0_ge1 : 1 ≤ t0 := one_le_inv₀ hv0 |>.2 hv1
  have ht0_pos : 0 < t0 := lt_of_lt_of_le zero_lt_one ht0_ge1
  have hu_ge18 : 18 ≤ u := (Real.le_log_iff_exp_le hx_pos).2 hvh
  have hu_pos : 0 < u := by linarith
  -- Step 1: psi(u) = (3/2)*u - 5*log u - 11 > 0 for all u >= 18.
  have hpsi_pos : 0 < (3 / 2 : ℝ) * u - 5 * Real.log u - 11 := by
    have hlog_u : Real.log u ≤ Real.log 18 + (u - 18) / 18 := by
      have h1 : Real.log (u / 18) ≤ u / 18 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (ne_of_gt hu_pos) (by norm_num)] at h1
      linarith
    linarith [log_18_lt_three]
  set zsq : ℝ := 2 * u - 5 * Real.log u - 11
  have hzsq_gt_half : u / 2 < zsq := by linarith
  have hzsq_ge9 : 9 < zsq := by linarith
  have hzsq_gt6 : 6 < zsq := by linarith
  have hzsq_lt_2u : zsq < 2 * u := by
    have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith)
    linarith
  set z : ℝ := √zsq
  have hz_sq : z ^ 2 = zsq := Real.sq_sqrt (by linarith)
  have hz_gt_sqrt6 : √6 < z := Real.sqrt_lt_sqrt (by norm_num) hzsq_gt6
  have hz_pos : 0 < z := lt_trans (Real.sqrt_pos.2 (by norm_num)) hz_gt_sqrt6
  refine ⟨Real.sqrt_le_sqrt hzsq_gt_half.le, ?_⟩
  rw [le_div_iff₀ (Real.sqrt_pos.2 hv0)]
  -- Step 2: Choose k = ceil(z^2 * t0 / 2).
  set k : ℕ := ⌈z ^ 2 * t0 / 2⌉₊
  have hzt_ge3 : 3 ≤ z ^ 2 * t0 / 2 := by
    have : 6 ≤ z ^ 2 * t0 := by nlinarith only [hz_sq, hzsq_gt6, ht0_ge1]
    linarith only [this]
  have hk_ge_zt : z ^ 2 * t0 / 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt_add1 : (k : ℝ) < z ^ 2 * t0 / 2 + 1 := Nat.ceil_lt_add_one (by linarith only [hzt_ge3])
  have hk_ge3 : 3 ≤ k := by
    have : (3 : ℝ) ≤ (k : ℝ) := le_trans hzt_ge3 hk_ge_zt
    exact_mod_cast this
  have hk1 : 1 ≤ k := by omega
  have hk_lt_two_thirds : (k : ℝ) < 2 / 3 * z ^ 2 * t0 := by linarith only [hk_lt_add1, hzt_ge3]
  -- Show k < h / 2, hence k < h and h - k > h / 2.
  have hexp_u_gt : 8 / 3 * u < Real.exp u := by
    have h4 := Real.sum_le_exp_of_nonneg hu_pos.le 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h4
    norm_num at h4
    have hu_sq : 324 ≤ u ^ 2 := by nlinarith only [hu_ge18]
    have hu2 : 324 * u ≤ u ^ 3 := by nlinarith only [hu_sq, hu_pos]
    have hsq_nn : 0 ≤ u ^ 2 := sq_nonneg u
    linarith only [h4, hu2, hu_ge18, hsq_nn]
  have hx_eq_exp : x = Real.exp u := (Real.exp_log hx_pos).symm
  have hh_eq : (h : ℝ) = x * t0 := by
    simp only [x, t0]; field_simp [ne_of_gt hv0]
  have hk_lt_half_h : (k : ℝ) < (h : ℝ) / 2 := by
    have h1 : 2 / 3 * z ^ 2 * t0 < 4 / 3 * u * t0 := by nlinarith only [hz_sq, hzsq_lt_2u, ht0_pos]
    have h2 : 4 / 3 * u * t0 < x * t0 / 2 := by nlinarith only [hx_eq_exp, hexp_u_gt, ht0_pos]
    linarith only [hk_lt_two_thirds, h1, h2, hh_eq]
  have hkh : k < h := by
    have : (k : ℝ) < (h : ℝ) := by linarith [show (0 : ℝ) < (h : ℝ) by exact_mod_cast hh1]
    exact_mod_cast this
  have hhk_gt_half : (h : ℝ) / 2 < ((h - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hkh)]
    linarith
  -- Step 3: Apply Lemma 4(1) with this k and z.
  refine gittinsAlpha_ge_two_stage hv0 hk1 hkh hz_pos ?_
  set σk : ℝ := √((k : ℝ) / (t0 + (k : ℝ)))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
  have hσk_pos : 0 < σk := Real.sqrt_pos.2 (by positivity)
  have hσk_sq : σk ^ 2 = (k : ℝ) / (t0 + (k : ℝ)) := Real.sq_sqrt (by positivity)
  have hσk_lt1 : σk < 1 := by
    rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one (by positivity)]
    linarith
  have hr_gt : √6 ≤ z / σk := by
    have : z < z / σk := by rw [lt_div_iff₀ hσk_pos]; nlinarith only [hz_pos, hσk_lt1]
    exact le_trans hz_gt_sqrt6.le this.le
  have hvar_eq : Real.toNNReal ((k : ℝ) / (v⁻¹ + (k : ℝ))) = ⟨σk ^ 2, sq_nonneg σk⟩ := by
    ext
    simp only [t0, NNReal.coe_mk, hσk_sq, Real.coe_toNNReal _ (by positivity : 0 ≤ (k : ℝ) / (v⁻¹ + (k : ℝ)))]
  rw [hvar_eq]
  have htrunc := gaussian_scaled_trunc_exp_ge_half hσk_pos hz_pos hr_gt
  -- Lower bound σk^2 >= 3/4, σk^3 >= 3*sqrt(3)/8, and exp(-z^2 / (2 σk^2)) >= exp(-1) * exp(-z^2/2).
  have hk_ge_3t0 : 3 * t0 ≤ (k : ℝ) := by nlinarith only [hk_ge_zt, hz_sq, hzsq_gt6, ht0_pos]
  have hσk_sq_ge : (3 : ℝ) / 4 ≤ σk ^ 2 := by
    rw [hσk_sq, le_div_iff₀ (by positivity)]
    linarith
  have hσk_ge : √3 / 2 ≤ σk := by
    have h1 : √(3 / 4 : ℝ) ≤ σk := by
      rw [← Real.sqrt_sq hσk_pos.le]
      exact Real.sqrt_le_sqrt hσk_sq_ge
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h34 : √(3 / 4 : ℝ) = √3 / 2 := by
      rw [Real.sqrt_div (by norm_num), h4]
    linarith
  have hσk_cube : 3 * √3 / 8 ≤ σk ^ 3 := by
    have h1 : (√3 / 2) ^ 3 ≤ σk ^ 3 := pow_le_pow_left₀ (by positivity) hσk_ge 3
    have h2 : (√3 / 2) ^ 3 = 3 * √3 / 8 := by
      have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc (√3 / 2) ^ 3 = √3 ^ 2 * √3 / 8 := by ring
        _ = 3 * √3 / 8 := by rw [hsq3]
    linarith
  have hexp_r : Real.exp (-1) * Real.exp (-(z ^ 2) / 2) ≤ Real.exp (-(z ^ 2) / (2 * σk ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have ht0_k : t0 / (k : ℝ) ≤ 2 / z ^ 2 := by
      rw [div_le_div_iff₀ hk_pos (sq_pos_of_pos hz_pos)]
      linarith
    have hinv_σ : (σk ^ 2)⁻¹ = 1 + t0 / (k : ℝ) := by
      rw [hσk_sq, inv_div]
      field_simp [ne_of_gt hk_pos]
      ring
    have hr_bound : z ^ 2 / (2 * σk ^ 2) ≤ z ^ 2 / 2 + 1 := by
      have heq : z ^ 2 / (2 * σk ^ 2) = z ^ 2 / 2 * (σk ^ 2)⁻¹ := by ring
      rw [heq, hinv_σ, mul_add, mul_one]
      have hmul : z ^ 2 / 2 * (t0 / (k : ℝ)) ≤ z ^ 2 / 2 * (2 / z ^ 2) :=
        mul_le_mul_of_nonneg_left ht0_k (by positivity)
      have h1 : z ^ 2 / 2 * (2 / z ^ 2) = 1 := by field_simp [ne_of_gt hz_pos]
      linarith
    have : -(z ^ 2) / (2 * σk ^ 2) = -(z ^ 2 / (2 * σk ^ 2)) := by ring
    have : -(z ^ 2) / 2 = -(z ^ 2 / 2) := by ring
    linarith
  -- Bound z^5 < 4 * sqrt 2 * u^(5/2).
  have hz5_lt : z ^ 5 < 4 * √2 * u ^ ((5 : ℝ) / 2) := by
    have hz_lt : z < √(2 * u) := Real.sqrt_lt_sqrt (by linarith) hzsq_lt_2u
    have hpow : z ^ 5 < (√(2 * u)) ^ 5 := pow_lt_pow_left₀ hz_lt hz_pos.le (by norm_num)
    have h5eq : (√(2 * u)) ^ 5 = 4 * √2 * u ^ ((5 : ℝ) / 2) := by
      have hu5 : (√u) ^ 5 = u ^ ((5 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
        norm_num
      have h2pow : (√2) ^ 5 = 4 * √2 := by
        have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc (√2) ^ 5 = (√2 ^ 2) ^ 2 * √2 := by ring
          _ = 4 * √2 := by rw [hsq2]; ring
      rw [Real.sqrt_mul (by norm_num), mul_pow, h2pow, hu5]
    linarith
  -- Evaluate exp(-z^2 / 2) = u^(5/2) * exp(11/2) / x.
  have hexp_z2 : Real.exp (-(z ^ 2) / 2) = u ^ ((5 : ℝ) / 2) * Real.exp (11 / 2) / x := by
    rw [hz_sq]
    have harg : -(zsq) / 2 = -u + ((5 : ℝ) / 2) * Real.log u + 11 / 2 := by
      simp only [zsq]; ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hx_pos]
    have hrpow : Real.exp (((5 : ℝ) / 2) * Real.log u) = u ^ ((5 : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos hu_pos, mul_comm]
    rw [hrpow]
    ring
  -- Assemble the strict lower bound (h - k) * E[(Mtilde - z)_+] > k * z.
  have hterm_ge : (k : ℝ) * z ≤ ((h - k : ℕ) : ℝ) *
      (σk ^ 3 / (2 * √(2 * π) * z ^ 2) * Real.exp (-(z ^ 2) / (2 * σk ^ 2))) := by
    have hstep1 : ((h : ℝ) / 2) * (3 * √3 / 8 / (2 * √(2 * π) * z ^ 2) *
        (Real.exp (-1) * Real.exp (-(z ^ 2) / 2))) ≤
        ((h - k : ℕ) : ℝ) * (σk ^ 3 / (2 * √(2 * π) * z ^ 2) *
          Real.exp (-(z ^ 2) / (2 * σk ^ 2))) := by
      have ha1 : 0 ≤ (h : ℝ) / 2 := by positivity
      have ha2 : 0 ≤ 3 * √3 / 8 / (2 * √(2 * π) * z ^ 2) := by positivity
      have ha3 : 0 ≤ Real.exp (-1) * Real.exp (-(z ^ 2) / 2) := by positivity
      have hb1 : 3 * √3 / 8 / (2 * √(2 * π) * z ^ 2) ≤ σk ^ 3 / (2 * √(2 * π) * z ^ 2) :=
        div_le_div_of_nonneg_right hσk_cube (by positivity)
      have hb2 : 3 * √3 / 8 / (2 * √(2 * π) * z ^ 2) * (Real.exp (-1) * Real.exp (-(z ^ 2) / 2)) ≤
          σk ^ 3 / (2 * √(2 * π) * z ^ 2) * Real.exp (-(z ^ 2) / (2 * σk ^ 2)) :=
        mul_le_mul hb1 hexp_r ha3 (by positivity)
      exact mul_le_mul hhk_gt_half.le hb2 (mul_nonneg ha2 ha3) (by positivity)
    refine le_trans ?_ hstep1
    have hkz_le : (k : ℝ) * z ≤ 2 / 3 * z ^ 3 * t0 := by
      have := mul_le_mul_of_nonneg_right hk_lt_two_thirds.le hz_pos.le
      linarith [show 2 / 3 * z ^ 2 * t0 * z = 2 / 3 * z ^ 3 * t0 by ring]
    refine le_trans hkz_le ?_
    rw [hh_eq, hexp_z2]
    have hpi : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) π
    rw [hpi]
    have hexp_92 : Real.exp (-1) * Real.exp (11 / 2) = Real.exp (9 / 2) := by
      rw [← Real.exp_add]; norm_num
    have hconst := lemma4_const_gt_one
    have hdiv_pos : 0 < 2 / 3 * z ^ 3 * t0 := by positivity
    -- Show 1 < RHS / (2/3 * z^3 * t0) by substituting z^5 < 4 * sqrt 2 * u^(5/2).
    have hRHS_eq : x * t0 / 2 * (3 * √3 / 8 / (2 * (√2 * √π) * z ^ 2) *
        (Real.exp (-1) * (u ^ ((5 : ℝ) / 2) * Real.exp (11 / 2) / x))) =
        (2 / 3 * z ^ 3 * t0) * ((9 * √3 * Real.exp (9 / 2) / (512 * √π)) *
          (4 * √2 * u ^ ((5 : ℝ) / 2) / z ^ 5)) := by
      have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqrtpi_ne : √π ≠ 0 := ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
      have hsqrt2_ne : √2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
      rw [← hexp_92]
      field_simp [ne_of_gt hx_pos, ne_of_gt hz_pos, hsqrtpi_ne, hsqrt2_ne]
      ring_nf
      rw [hsq2]
      ring
    rw [hRHS_eq]
    have hrat_gt1 : 1 < 4 * √2 * u ^ ((5 : ℝ) / 2) / z ^ 5 :=
      (one_lt_div (pow_pos hz_pos 5)).2 hz5_lt
    have hprod_gt1 : 1 < (9 * √3 * Real.exp (9 / 2) / (512 * √π)) *
        (4 * √2 * u ^ ((5 : ℝ) / 2) / z ^ 5) :=
      one_lt_mul_of_lt_of_le hconst hrat_gt1.le
    exact le_of_lt (lt_mul_of_one_lt_right hdiv_pos hprod_gt1)
  have h2 := mul_le_mul_of_nonneg_left htrunc (Nat.cast_nonneg (h - k))
  linarith

end

-- ============================================================================
-- Section 3.1: Smallest-Label Argmax on Fin d
-- ============================================================================

noncomputable def argmaxFin {d : ℕ} (hd : 0 < d) (f : Fin d → ℝ) : Fin d :=
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let M : ℝ := (Finset.univ.image f).max' (hne.image f)
  let hS : (Finset.univ.filter (fun i : Fin d => f i = M)).Nonempty := by
    rcases Finset.mem_image.1 (Finset.max'_mem (Finset.univ.image f) (hne.image f)) with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  (Finset.univ.filter (fun i : Fin d => f i = M)).min' hS

lemma argmaxFin_ge {d : ℕ} (hd : 0 < d) (f : Fin d → ℝ) (j : Fin d) :
    f j ≤ f (argmaxFin hd f) := by
  unfold argmaxFin
  set hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set M : ℝ := (Finset.univ.image f).max' (hne.image f)
  set hS : (Finset.univ.filter (fun i : Fin d => f i = M)).Nonempty := by
    rcases Finset.mem_image.1 (Finset.max'_mem (Finset.univ.image f) (hne.image f)) with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  have hmem := Finset.min'_mem (Finset.univ.filter (fun i : Fin d => f i = M)) hS
  rw [Finset.mem_filter] at hmem
  rw [hmem.2]
  exact Finset.le_max' (Finset.univ.image f) (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j))

lemma argmaxFin_le_of_isMax {d : ℕ} (hd : 0 < d) (f : Fin d → ℝ) {j : Fin d}
    (hj : ∀ k : Fin d, f k ≤ f j) :
    argmaxFin hd f ≤ j := by
  unfold argmaxFin
  set hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set M : ℝ := (Finset.univ.image f).max' (hne.image f)
  set hS : (Finset.univ.filter (fun i : Fin d => f i = M)).Nonempty := by
    rcases Finset.mem_image.1 (Finset.max'_mem (Finset.univ.image f) (hne.image f)) with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  have hjM : f j = M := by
    apply le_antisymm
    · exact Finset.le_max' (Finset.univ.image f) (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j))
    · refine Finset.max'_le _ _ _ ?_
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨k, _, rfl⟩
      exact hj k
  exact Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjM⟩)

lemma argmaxFin_eq_iff {d : ℕ} (hd : 0 < d) (f : Fin d → ℝ) (i : Fin d) :
    argmaxFin hd f = i ↔
      (∀ j : Fin d, f j ≤ f i) ∧ (∀ j : Fin d, j < i → f j < f i) := by
  constructor
  · rintro rfl
    refine ⟨fun j => argmaxFin_ge hd f j, fun j hj => ?_⟩
    by_contra hle
    push_neg at hle
    have hmax : ∀ k : Fin d, f k ≤ f j := fun k => le_trans (argmaxFin_ge hd f k) hle
    have := argmaxFin_le_of_isMax hd f hmax
    exact absurd (lt_of_le_of_lt this hj) (lt_irrefl _)
  · rintro ⟨hmax, hstrict⟩
    apply le_antisymm
    · exact argmaxFin_le_of_isMax hd f hmax
    · by_contra hlt
      push_neg at hlt
      have h1 := hstrict (argmaxFin hd f) hlt
      have h2 := argmaxFin_ge hd f i
      linarith

lemma measurable_argmaxFin {α : Type*} [MeasurableSpace α] {d : ℕ} (hd : 0 < d)
    {f : α → Fin d → ℝ} (hf : ∀ i : Fin d, Measurable (fun x => f x i)) :
    Measurable (fun x => argmaxFin hd (f x)) := by
  refine measurable_to_countable' (fun i => ?_)
  have hset : (fun x => argmaxFin hd (f x)) ⁻¹' {i} =
      (⋂ j : Fin d, {x | f x j ≤ f x i}) ∩
      (⋂ j : Fin d, if j < i then {x | f x j < f x i} else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, argmaxFin_eq_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j => ?_⟩
      split_ifs with hj
      · exact h2 j hj
      · trivial
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => ?_⟩
      have := h2 j
      simp [hj] at this
      exact this
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter (fun j => measurableSet_le (hf j) (hf i))
  · refine MeasurableSet.iInter (fun j => ?_)
    split_ifs
    · exact measurableSet_lt (hf j) (hf i)
    · exact MeasurableSet.univ

-- ============================================================================
-- Section 3.2: Reward-Tape Space and Gaussian Partial Sums
-- ============================================================================

abbrev TapeSpace (d n : ℕ) := (Fin d × Fin n) → ℝ

noncomputable def tapeMeasure (d n : ℕ) (μ : Fin d → ℝ) : Measure (TapeSpace d n) :=
  Measure.pi (fun p : Fin d × Fin n => gaussianReal (μ p.1) 1)

instance instIsProbabilityMeasure_tapeMeasure (d n : ℕ) (μ : Fin d → ℝ) :
    IsProbabilityMeasure (tapeMeasure d n μ) := by
  unfold tapeMeasure
  infer_instance

def armTapeSum (d n : ℕ) (ω : TapeSpace d n) (i : Fin d) (s : ℕ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < s), ω (i, r)

lemma measurable_armTapeSum (d n : ℕ) (i : Fin d) (s : ℕ) :
    Measurable (fun ω : TapeSpace d n => armTapeSum d n ω i s) := by
  unfold armTapeSum
  exact Finset.measurable_sum _ (fun r _ => measurable_pi_apply (i, r))

lemma map_armTapeSum {d n : ℕ} (μ : Fin d → ℝ) (i : Fin d) {s : ℕ} (hs : s ≤ n) :
    (tapeMeasure d n μ).map (fun ω => armTapeSum d n ω i s) =
      gaussianReal ((s : ℝ) * μ i) (s : ℝ≥0) := by
  induction s with
  | zero =>
    have h0 : (fun ω : TapeSpace d n => armTapeSum d n ω i 0) = fun _ => (0 : ℝ) := by
      ext ω; simp [armTapeSum]
    rw [h0, Measure.map_const]
    simp [gaussianReal_zero_var]
  | succ m ih =>
    have hm : m < n := hs
    let r0 : Fin n := ⟨m, hm⟩
    let S : Finset (Fin d × Fin n) :=
      (Finset.univ.filter (fun r : Fin n => r.val < m)).map
        ⟨fun r => (i, r), fun _ _ h => (Prod.mk.inj h).2⟩
    have hp0_notMem : (i, r0) ∉ S := by
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Prod.mk.injEq, true_and, r0]
      rintro ⟨r, hr, hreq⟩
      have : r.val = m := congrArg Fin.val hreq
      omega
    have hfilter : Finset.univ.filter (fun r : Fin n => r.val < m + 1) =
        insert r0 (Finset.univ.filter (fun r : Fin n => r.val < m)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, r0, Fin.ext_iff]
      omega
    have hr0_notMem : r0 ∉ Finset.univ.filter (fun r : Fin n => r.val < m) := by simp [r0]
    have hsum_eq : (fun ω : TapeSpace d n => armTapeSum d n ω i (m + 1)) =
        fun ω => (∑ p ∈ S, ω p) + ω (i, r0) := by
      ext ω
      unfold armTapeSum
      rw [hfilter, Finset.sum_insert hr0_notMem, add_comm]
      congr 1
      simp [S]
    have hsum_S : (fun ω : TapeSpace d n => ∑ p ∈ S, ω p) =
        fun ω => armTapeSum d n ω i m := by
      ext ω; simp [S, armTapeSum]
    rw [hsum_eq]
    have hi : iIndepFun (fun (p : Fin d × Fin n) (ω : TapeSpace d n) => ω p) (tapeMeasure d n μ) :=
      iIndepFun_pi (fun _ => aemeasurable_id)
    have hsum_fn : (fun ω : TapeSpace d n => ∑ p ∈ S, ω p) = ∑ p ∈ S, fun ω : TapeSpace d n => ω p := by
      ext ω; simp
    have hind : IndepFun (fun ω => ∑ p ∈ S, ω p) (fun ω => ω (i, r0)) (tapeMeasure d n μ) := by
      rw [hsum_fn]
      exact hi.indepFun_finset_sum_of_notMem (fun _ => measurable_pi_apply _) hp0_notMem
    have hmap1 : (tapeMeasure d n μ).map (fun ω => ∑ p ∈ S, ω p) =
        gaussianReal ((m : ℝ) * μ i) (m : ℝ≥0) := by
      rw [hsum_S]
      exact ih (Nat.le_of_succ_le hs)
    have hmap2 : (tapeMeasure d n μ).map (fun ω => ω (i, r0)) = gaussianReal (μ i) 1 :=
      (measurePreserving_eval (fun p : Fin d × Fin n => gaussianReal (μ p.1) 1) (i, r0)).map_eq
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind hmap1 hmap2
    change (tapeMeasure d n μ).map
      ((fun ω : TapeSpace d n => ∑ p ∈ S, ω p) + fun ω : TapeSpace d n => ω (i, r0)) = _
    rw [hadd]
    congr 1
    · push_cast; ring
    · push_cast; rfl

lemma map_stdArmSum_pos {d n : ℕ} (μ : Fin d → ℝ) (i : Fin d) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    (tapeMeasure d n μ).map (fun ω => (armTapeSum d n ω i s - (s : ℝ) * μ i) / √(s : ℝ)) =
      gaussianReal 0 1 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs1
  have hcomp : (fun ω : TapeSpace d n => (armTapeSum d n ω i s - (s : ℝ) * μ i) / √(s : ℝ)) =
      ((fun x : ℝ => (√(s : ℝ))⁻¹ * x) ∘ (fun x : ℝ => x + (-((s : ℝ) * μ i)))) ∘
        (fun ω => armTapeSum d n ω i s) := by
    ext ω
    simp [Function.comp_apply, div_eq_inv_mul, sub_eq_add_neg]
  rw [hcomp,
    ← Measure.map_map (by fun_prop) (measurable_armTapeSum d n i s),
    map_armTapeSum μ i hsn,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_add_const, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one]
    rw [inv_pow, Real.sq_sqrt hs_pos.le, inv_mul_cancel₀ (ne_of_gt hs_pos)]

lemma map_stdArmSum_neg {d n : ℕ} (μ : Fin d → ℝ) (i : Fin d) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    (tapeMeasure d n μ).map (fun ω => -((armTapeSum d n ω i s - (s : ℝ) * μ i) / √(s : ℝ))) =
      gaussianReal 0 1 := by
  have hcomp : (fun ω : TapeSpace d n => -((armTapeSum d n ω i s - (s : ℝ) * μ i) / √(s : ℝ))) =
      (fun x : ℝ => (-1 : ℝ) * x) ∘
        (fun ω => (armTapeSum d n ω i s - (s : ℝ) * μ i) / √(s : ℝ)) := by
    ext ω; simp
  rw [hcomp,
    ← Measure.map_map (by fun_prop) (((measurable_armTapeSum d n i s).sub measurable_const).div_const _),
    map_stdArmSum_pos μ i hs1 hsn, gaussianReal_map_const_mul]
  simp

-- ============================================================================
-- Section 3.3: Conjugate Posterior Parameters and Finite-Horizon Gittins Policy
-- ============================================================================

noncomputable def priorPrec {d : ℕ} (priorVar : Fin d → ℝ) (i : Fin d) : ℝ :=
  (priorVar i)⁻¹

noncomputable def postVar {d : ℕ} (priorVar : Fin d → ℝ) (i : Fin d) (s : ℕ) : ℝ :=
  (priorPrec priorVar i + (s : ℝ))⁻¹

noncomputable def postMeanFromSum {d : ℕ} (priorMean priorVar : Fin d → ℝ)
    (i : Fin d) (s : ℕ) (sumR : ℝ) : ℝ :=
  (priorPrec priorVar i * priorMean i + sumR) / (priorPrec priorVar i + (s : ℝ))

noncomputable def postMean {d n : ℕ} (priorMean priorVar : Fin d → ℝ)
    (ω : TapeSpace d n) (i : Fin d) (s : ℕ) : ℝ :=
  postMeanFromSum priorMean priorVar i s (armTapeSum d n ω i s)

lemma priorPrec_pos {d : ℕ} {priorVar : Fin d → ℝ} (hv : ∀ i, 0 < priorVar i) (i : Fin d) :
    0 < priorPrec priorVar i :=
  inv_pos.2 (hv i)

lemma postVar_pos {d : ℕ} {priorVar : Fin d → ℝ} (hv : ∀ i, 0 < priorVar i) (i : Fin d) (s : ℕ) :
    0 < postVar priorVar i s := by
  unfold postVar
  have := priorPrec_pos hv i
  positivity

lemma postVar_le_one_of_pos {d : ℕ} {priorVar : Fin d → ℝ} (hv : ∀ i, 0 < priorVar i)
    (i : Fin d) {s : ℕ} (hs : 1 ≤ s) :
    postVar priorVar i s ≤ 1 := by
  unfold postVar
  have h1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.2 hs
  have h2 : (1 : ℝ) ≤ priorPrec priorVar i + (s : ℝ) := by linarith [priorPrec_pos hv i]
  exact inv_le_one_of_one_le₀ h2

structure BanditState (d : ℕ) where
  counts : Fin d → ℕ
  sums : Fin d → ℝ

noncomputable def chooseArm {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (h : ℕ) (st : BanditState d) : Fin d :=
  argmaxFin hd (fun i =>
    gittinsIndex (postMeanFromSum priorMean priorVar i (st.counts i) (st.sums i))
      (postVar priorVar i (st.counts i)) h)

def updateState {d : ℕ} (st : BanditState d) (a : Fin d) (rew : ℝ) : BanditState d :=
  ⟨Function.update st.counts a (st.counts a + 1),
   Function.update st.sums a (st.sums a + rew)⟩

noncomputable def tapeState {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n) : ℕ → BanditState d
  | 0 => ⟨fun _ => 0, fun _ => 0⟩
  | t + 1 =>
      let st := tapeState hd priorMean priorVar n ω t
      let a := chooseArm hd priorMean priorVar (n - t) st
      let rew := if hlt : st.counts a < n then ω (a, ⟨st.counts a, hlt⟩) else 0
      updateState st a rew

noncomputable def gittinsAction {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n) (t : Fin n) : Fin d :=
  chooseArm hd priorMean priorVar (n - t.val) (tapeState hd priorMean priorVar n ω t.val)

noncomputable def gittinsReward {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n) (t : Fin n) : ℝ :=
  let st := tapeState hd priorMean priorVar n ω t.val
  let a := chooseArm hd priorMean priorVar (n - t.val) st
  if hlt : st.counts a < n then ω (a, ⟨st.counts a, hlt⟩) else 0

noncomputable def gittinsPullCount {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n) (i : Fin d) : ℕ :=
  (tapeState hd priorMean priorVar n ω n).counts i

noncomputable def maxMean {d : ℕ} (hd : 0 < d) (μ : Fin d → ℝ) : ℝ :=
  (Finset.univ.image μ).max' ⟨μ ⟨0, hd⟩, Finset.mem_image_of_mem μ (Finset.mem_univ _)⟩

noncomputable def armGap {d : ℕ} (hd : 0 < d) (μ : Fin d → ℝ) (i : Fin d) : ℝ :=
  maxMean hd μ - μ i

lemma armGap_nonneg {d : ℕ} (hd : 0 < d) (μ : Fin d → ℝ) (i : Fin d) :
    0 ≤ armGap hd μ i := by
  unfold armGap maxMean
  have hle : μ i ≤ (Finset.univ.image μ).max' _ :=
    Finset.le_max' _ (μ i) (Finset.mem_image_of_mem μ (Finset.mem_univ i))
  linarith

lemma exists_optimal_arm {d : ℕ} (hd : 0 < d) (μ : Fin d → ℝ) :
    ∃ iStar : Fin d, μ iStar = maxMean hd μ := by
  have hmem := Finset.max'_mem (Finset.univ.image μ)
    ⟨μ ⟨0, hd⟩, Finset.mem_image_of_mem μ (Finset.mem_univ _)⟩
  rcases Finset.mem_image.1 hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

noncomputable def expectedRegret {d : ℕ} (hd : 0 < d)
    (priorMean priorVar μ : Fin d → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, (∑ t : Fin n, armGap hd μ (gittinsAction hd priorMean priorVar n ω t)) ∂tapeMeasure d n μ

-- ============================================================================
-- Section 3.4: Deterministic Invariants of tapeState
-- ============================================================================

lemma tapeState_sum_counts {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n) (t : ℕ) :
    ∑ i : Fin d, (tapeState hd priorMean priorVar n ω t).counts i = t := by
  induction t with
  | zero => simp [tapeState]
  | succ m ih =>
    simp only [tapeState, updateState]
    set st := tapeState hd priorMean priorVar n ω m
    set a := chooseArm hd priorMean priorVar (n - m) st
    have hsplit : ∑ i : Fin d, Function.update st.counts a (st.counts a + 1) i =
        (∑ i : Fin d, st.counts i) + 1 := by
      have h1 := Finset.sum_update_of_mem (Finset.mem_univ a) st.counts (st.counts a + 1)
      rw [Finset.sdiff_singleton_eq_erase] at h1
      have h2 := Finset.add_sum_erase Finset.univ st.counts (Finset.mem_univ a)
      omega
    omega

lemma tapeState_counts_le {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n) (t : ℕ) (i : Fin d) :
    (tapeState hd priorMean priorVar n ω t).counts i ≤ t := by
  calc (tapeState hd priorMean priorVar n ω t).counts i
      ≤ ∑ j : Fin d, (tapeState hd priorMean priorVar n ω t).counts j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = t := tapeState_sum_counts hd priorMean priorVar n ω t

lemma tapeState_counts_lt_of_lt {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n) {t : ℕ} (ht : t < n) (i : Fin d) :
    (tapeState hd priorMean priorVar n ω t).counts i < n :=
  lt_of_le_of_lt (tapeState_counts_le hd priorMean priorVar n ω t i) ht

lemma tapeState_counts_mono {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n) (i : Fin d) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) :
    (tapeState hd priorMean priorVar n ω t₁).counts i ≤
      (tapeState hd priorMean priorVar n ω t₂).counts i := by
  induction ht with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ih ?_
    simp only [tapeState, updateState]
    by_cases hia : i = chooseArm hd priorMean priorVar (n - m) (tapeState hd priorMean priorVar n ω m)
    · rw [hia, Function.update_self]; omega
    · rw [Function.update_of_ne hia]

lemma tapeState_counts_succ_eq {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n) (t : Fin n) (i : Fin d) :
    (tapeState hd priorMean priorVar n ω (t.val + 1)).counts i =
      (tapeState hd priorMean priorVar n ω t.val).counts i +
        if gittinsAction hd priorMean priorVar n ω t = i then 1 else 0 := by
  simp only [tapeState, updateState, gittinsAction]
  by_cases hia : i = chooseArm hd priorMean priorVar (n - t.val) (tapeState hd priorMean priorVar n ω t.val)
  · rw [hia, Function.update_self, if_pos rfl]
  · rw [Function.update_of_ne hia, if_neg (Ne.symm hia), add_zero]

lemma gittinsAction_counts_strictMono {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n) (i : Fin d)
    {t₁ t₂ : Fin n} (hlt : t₁ < t₂)
    (h1 : gittinsAction hd priorMean priorVar n ω t₁ = i) :
    (tapeState hd priorMean priorVar n ω t₁.val).counts i <
      (tapeState hd priorMean priorVar n ω t₂.val).counts i := by
  have hstep : (tapeState hd priorMean priorVar n ω (t₁.val + 1)).counts i =
      (tapeState hd priorMean priorVar n ω t₁.val).counts i + 1 := by
    rw [tapeState_counts_succ_eq, if_pos h1]
  have hle := tapeState_counts_mono hd priorMean priorVar n ω i (by omega : t₁.val + 1 ≤ t₂.val)
  omega

lemma tapeState_sums_eq {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n) {t : ℕ} (ht : t ≤ n) (i : Fin d) :
    (tapeState hd priorMean priorVar n ω t).sums i =
      armTapeSum d n ω i ((tapeState hd priorMean priorVar n ω t).counts i) := by
  induction t with
  | zero => simp [tapeState, armTapeSum]
  | succ m ih =>
    have hm_lt : m < n := ht
    have ihm := ih (Nat.le_of_succ_le ht)
    simp only [tapeState, updateState]
    set st := tapeState hd priorMean priorVar n ω m
    set a := chooseArm hd priorMean priorVar (n - m) st
    have hlt_a : st.counts a < n := tapeState_counts_lt_of_lt hd priorMean priorVar n ω hm_lt a
    by_cases hia : i = a
    · rw [hia] at ihm
      rw [hia, Function.update_self, Function.update_self, dif_pos hlt_a, ihm]
      unfold armTapeSum
      let r0 : Fin n := ⟨st.counts a, hlt_a⟩
      have hfilter : Finset.univ.filter (fun r : Fin n => r.val < st.counts a + 1) =
          insert r0 (Finset.univ.filter (fun r : Fin n => r.val < st.counts a)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, r0, Fin.ext_iff]
        omega
      have hr0_notMem : r0 ∉ Finset.univ.filter (fun r : Fin n => r.val < st.counts a) := by
        simp [r0]
      rw [hfilter, Finset.sum_insert hr0_notMem, add_comm]
    · rw [Function.update_of_ne hia, Function.update_of_ne hia, ihm]

lemma gittinsPullCount_eq_sum_ind {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n) (i : Fin d) :
    (gittinsPullCount hd priorMean priorVar n ω i : ℝ) =
      ∑ t : Fin n, if gittinsAction hd priorMean priorVar n ω t = i then (1 : ℝ) else 0 := by
  have hnat : ∀ k : ℕ, (hk : k ≤ n) →
      (tapeState hd priorMean priorVar n ω k).counts i =
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < k),
          if gittinsAction hd priorMean priorVar n ω t = i then 1 else 0 := by
    intro k hk
    induction k with
    | zero => simp [tapeState]
    | succ m ih =>
      have hm : m < n := hk
      let t0 : Fin n := ⟨m, hm⟩
      have hfilter : Finset.univ.filter (fun t : Fin n => t.val < m + 1) =
          insert t0 (Finset.univ.filter (fun t : Fin n => t.val < m)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, t0, Fin.ext_iff]
        omega
      have ht0_notMem : t0 ∉ Finset.univ.filter (fun t : Fin n => t.val < m) := by simp [t0]
      rw [hfilter, Finset.sum_insert ht0_notMem, add_comm, ← ih (Nat.le_of_succ_le hk)]
      simpa [t0, add_comm] using tapeState_counts_succ_eq hd priorMean priorVar n ω t0 i
  have hn := hnat n le_rfl
  have huniv : Finset.univ.filter (fun t : Fin n => t.val < n) = Finset.univ := by
    ext t; simp
  rw [huniv] at hn
  unfold gittinsPullCount
  rw [hn]
  push_cast
  refine Finset.sum_congr rfl (fun t _ => ?_)
  split_ifs <;> simp

-- ============================================================================
-- Section 3.5: History-Driven Policy Representation and Measurability
-- ============================================================================

noncomputable def histState {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) : {t : ℕ} → (Fin t → ℝ) → BanditState d
  | 0, _ => ⟨fun _ => 0, fun _ => 0⟩
  | t + 1, hist =>
      let st := histState hd priorMean priorVar n (Fin.init hist)
      let a := chooseArm hd priorMean priorVar (n - t) st
      updateState st a (hist (Fin.last t))

noncomputable def histAction {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (t : ℕ) (hist : Fin t → ℝ) : Fin d :=
  chooseArm hd priorMean priorVar (n - t) (histState hd priorMean priorVar n hist)

noncomputable def rewardPrefix {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n)
    {t : ℕ} (ht : t ≤ n) : Fin t → ℝ :=
  fun u => gittinsReward hd priorMean priorVar n ω ⟨u.val, lt_of_lt_of_le u.isLt ht⟩

lemma histState_rewardPrefix {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n)
    {t : ℕ} (ht : t ≤ n) :
    histState hd priorMean priorVar n (rewardPrefix hd priorMean priorVar n ω ht) =
      tapeState hd priorMean priorVar n ω t := by
  induction t with
  | zero => rfl
  | succ m ih =>
    have hinit : Fin.init (rewardPrefix hd priorMean priorVar n ω ht) =
        rewardPrefix hd priorMean priorVar n ω (Nat.le_of_succ_le ht) := by
      ext u; rfl
    simp only [histState, hinit, ih (Nat.le_of_succ_le ht), tapeState]
    rfl

lemma gittinsAction_eq_histAction {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (ω : TapeSpace d n) (t : Fin n) :
    gittinsAction hd priorMean priorVar n ω t =
      histAction hd priorMean priorVar n t.val
        (rewardPrefix hd priorMean priorVar n ω (le_of_lt t.isLt)) := by
  unfold gittinsAction histAction
  rw [histState_rewardPrefix hd priorMean priorVar n ω (le_of_lt t.isLt)]

-- Measurability of chooseArm given measurable counts and sums (uses Lemma 1 shift invariance).
lemma measurable_chooseArm {α : Type*} [MeasurableSpace α] {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) {h : ℕ} (hh : 1 ≤ h)
    {cnt : α → Fin d → ℕ} {sm : α → Fin d → ℝ}
    (hcnt : ∀ i : Fin d, Measurable (fun x => cnt x i))
    (hsm : ∀ i : Fin d, Measurable (fun x => sm x i)) :
    Measurable (fun x => chooseArm hd priorMean priorVar h ⟨cnt x, sm x⟩) := by
  unfold chooseArm
  refine measurable_argmaxFin hd (fun i => ?_)
  have hshift : (fun x => gittinsIndex
      (postMeanFromSum priorMean priorVar i (cnt x i) (sm x i))
      (postVar priorVar i (cnt x i)) h) =
      fun x => postMeanFromSum priorMean priorVar i (cnt x i) (sm x i) +
        gittinsAlpha (postVar priorVar i (cnt x i)) h := by
    ext x
    exact gittinsIndex_shift _ _ hh
  rw [hshift]
  have hm1 : Measurable (fun x => postMeanFromSum priorMean priorVar i (cnt x i) (sm x i)) := by
    unfold postMeanFromSum
    exact (measurable_const.add (hsm i)).div
      (measurable_const.add (measurable_from_top.comp (hcnt i)))
  have hm2 : Measurable (fun x => gittinsAlpha (postVar priorVar i (cnt x i)) h) :=
    (measurable_of_countable (fun s : ℕ => gittinsAlpha (postVar priorVar i s) h)).comp (hcnt i)
  exact hm1.add hm2

lemma measurable_histState {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) {t : ℕ} (ht : t ≤ n) :
    (∀ i : Fin d, Measurable (fun hist : Fin t → ℝ => (histState hd priorMean priorVar n hist).counts i)) ∧
    (∀ i : Fin d, Measurable (fun hist : Fin t → ℝ => (histState hd priorMean priorVar n hist).sums i)) := by
  induction t with
  | zero =>
    exact ⟨fun _ => measurable_const, fun _ => measurable_const⟩
  | succ m ih =>
    have hm : m < n := ht
    have ⟨ihc, ihs⟩ := ih (Nat.le_of_succ_le ht)
    have hinit_meas : Measurable (Fin.init : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) :=
      measurable_pi_lambda _ (fun u => measurable_pi_apply u.castSucc)
    have hc_init : ∀ i : Fin d, Measurable (fun hist : Fin (m + 1) → ℝ =>
        (histState hd priorMean priorVar n (Fin.init hist)).counts i) :=
      fun i => (ihc i).comp hinit_meas
    have hs_init : ∀ i : Fin d, Measurable (fun hist : Fin (m + 1) → ℝ =>
        (histState hd priorMean priorVar n (Fin.init hist)).sums i) :=
      fun i => (ihs i).comp hinit_meas
    have ha_meas : Measurable (fun hist : Fin (m + 1) → ℝ =>
        chooseArm hd priorMean priorVar (n - m) (histState hd priorMean priorVar n (Fin.init hist))) :=
      measurable_chooseArm hd priorMean priorVar (by omega : 1 ≤ n - m) hc_init hs_init
    constructor
    · intro i
      have heq : (fun hist : Fin (m + 1) → ℝ =>
          (histState hd priorMean priorVar n hist).counts i) =
          fun hist =>
            if chooseArm hd priorMean priorVar (n - m)
                (histState hd priorMean priorVar n (Fin.init hist)) = i
            then (histState hd priorMean priorVar n (Fin.init hist)).counts i + 1
            else (histState hd priorMean priorVar n (Fin.init hist)).counts i := by
        ext hist
        simp only [histState, updateState]
        by_cases hia : chooseArm hd priorMean priorVar (n - m)
            (histState hd priorMean priorVar n (Fin.init hist)) = i
        · rw [hia, Function.update_self, if_pos rfl]
        · rw [Function.update_of_ne (Ne.symm hia), if_neg hia]
      rw [heq]
      exact Measurable.ite (ha_meas (measurableSet_singleton i))
        ((hc_init i).add measurable_const) (hc_init i)
    · intro i
      have heq : (fun hist : Fin (m + 1) → ℝ =>
          (histState hd priorMean priorVar n hist).sums i) =
          fun hist =>
            if chooseArm hd priorMean priorVar (n - m)
                (histState hd priorMean priorVar n (Fin.init hist)) = i
            then (histState hd priorMean priorVar n (Fin.init hist)).sums i + hist (Fin.last m)
            else (histState hd priorMean priorVar n (Fin.init hist)).sums i := by
        ext hist
        simp only [histState, updateState]
        by_cases hia : chooseArm hd priorMean priorVar (n - m)
            (histState hd priorMean priorVar n (Fin.init hist)) = i
        · rw [hia, Function.update_self, if_pos rfl]
        · rw [Function.update_of_ne (Ne.symm hia), if_neg hia]
      rw [heq]
      exact Measurable.ite (ha_meas (measurableSet_singleton i))
        ((hs_init i).add (measurable_pi_apply (Fin.last m))) (hs_init i)

lemma measurable_histAction {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) {t : ℕ} (ht : t < n) :
    Measurable (histAction hd priorMean priorVar n t) := by
  have ⟨hc, hs⟩ := measurable_histState hd priorMean priorVar n (le_of_lt ht)
  exact measurable_chooseArm hd priorMean priorVar (by omega : 1 ≤ n - t) hc hs

lemma measurable_tapeState {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) {t : ℕ} (ht : t ≤ n) :
    (∀ i : Fin d, Measurable (fun ω : TapeSpace d n => (tapeState hd priorMean priorVar n ω t).counts i)) ∧
    (∀ i : Fin d, Measurable (fun ω : TapeSpace d n => (tapeState hd priorMean priorVar n ω t).sums i)) := by
  induction t with
  | zero =>
    exact ⟨fun _ => measurable_const, fun _ => measurable_const⟩
  | succ m ih =>
    have hm : m < n := ht
    have ⟨ihc, ihs⟩ := ih (Nat.le_of_succ_le ht)
    have ha_meas : Measurable (fun ω : TapeSpace d n =>
        chooseArm hd priorMean priorVar (n - m) (tapeState hd priorMean priorVar n ω m)) :=
      measurable_chooseArm hd priorMean priorVar (by omega : 1 ≤ n - m) ihc ihs
    have hrew_meas : Measurable (fun ω : TapeSpace d n =>
        let st := tapeState hd priorMean priorVar n ω m
        let a := chooseArm hd priorMean priorVar (n - m) st
        if hlt : st.counts a < n then ω (a, ⟨st.counts a, hlt⟩) else 0) := by
      have heq : (fun ω : TapeSpace d n =>
          let st := tapeState hd priorMean priorVar n ω m
          let a := chooseArm hd priorMean priorVar (n - m) st
          if hlt : st.counts a < n then ω (a, ⟨st.counts a, hlt⟩) else 0) =
          fun ω => ∑ p : Fin d × Fin n,
            if chooseArm hd priorMean priorVar (n - m) (tapeState hd priorMean priorVar n ω m) = p.1 ∧
               (tapeState hd priorMean priorVar n ω m).counts p.1 = p.2.val
            then ω p else 0 := by
        ext ω
        set st := tapeState hd priorMean priorVar n ω m
        set a := chooseArm hd priorMean priorVar (n - m) st
        have hlt_a : st.counts a < n := tapeState_counts_lt_of_lt hd priorMean priorVar n ω hm a
        rw [dif_pos hlt_a]
        symm
        rw [Finset.sum_eq_single (a, (⟨st.counts a, hlt_a⟩ : Fin n))]
        · exact if_pos ⟨rfl, rfl⟩
        · intro p _ hp
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact hp (Prod.ext h1.symm (Fin.ext (by rw [← h1] at h2; exact h2.symm)))
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [heq]
      refine Finset.measurable_sum _ (fun p _ => ?_)
      refine Measurable.ite ?_ (measurable_pi_apply p) measurable_const
      exact (ha_meas (measurableSet_singleton p.1)).inter ((ihc p.1) (measurableSet_singleton p.2.val))
    constructor
    · intro i
      have heq : (fun ω : TapeSpace d n => (tapeState hd priorMean priorVar n ω (m + 1)).counts i) =
          fun ω =>
            if chooseArm hd priorMean priorVar (n - m) (tapeState hd priorMean priorVar n ω m) = i
            then (tapeState hd priorMean priorVar n ω m).counts i + 1
            else (tapeState hd priorMean priorVar n ω m).counts i := by
        ext ω; simp only [tapeState, updateState]
        by_cases hia : chooseArm hd priorMean priorVar (n - m) (tapeState hd priorMean priorVar n ω m) = i
        · rw [hia, Function.update_self, if_pos rfl]
        · rw [Function.update_of_ne (Ne.symm hia), if_neg hia]
      rw [heq]
      exact Measurable.ite (ha_meas (measurableSet_singleton i))
        ((ihc i).add measurable_const) (ihc i)
    · intro i
      have heq : (fun ω : TapeSpace d n => (tapeState hd priorMean priorVar n ω (m + 1)).sums i) =
          fun ω =>
            if chooseArm hd priorMean priorVar (n - m) (tapeState hd priorMean priorVar n ω m) = i
            then (tapeState hd priorMean priorVar n ω m).sums i +
              (let st := tapeState hd priorMean priorVar n ω m
               let a := chooseArm hd priorMean priorVar (n - m) st
               if hlt : st.counts a < n then ω (a, ⟨st.counts a, hlt⟩) else 0)
            else (tapeState hd priorMean priorVar n ω m).sums i := by
        ext ω; simp only [tapeState, updateState]
        by_cases hia : chooseArm hd priorMean priorVar (n - m) (tapeState hd priorMean priorVar n ω m) = i
        · rw [hia, Function.update_self, if_pos rfl]
        · rw [Function.update_of_ne (Ne.symm hia), if_neg hia]
      rw [heq]
      exact Measurable.ite (ha_meas (measurableSet_singleton i))
        ((ihs i).add hrew_meas) (ihs i)

lemma measurable_gittinsAction {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (t : Fin n) :
    Measurable (fun ω : TapeSpace d n => gittinsAction hd priorMean priorVar n ω t) := by
  have ⟨hc, hs⟩ := measurable_tapeState hd priorMean priorVar n (le_of_lt t.isLt)
  exact measurable_chooseArm hd priorMean priorVar (by omega : 1 ≤ n - t.val) hc hs

lemma measurable_gittinsPullCount {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (i : Fin d) :
    Measurable (fun ω : TapeSpace d n => gittinsPullCount hd priorMean priorVar n ω i) :=
  (measurable_tapeState hd priorMean priorVar n le_rfl).1 i

lemma measurable_gittinsReward {d : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (n : ℕ) (t : Fin n) :
    Measurable (fun ω : TapeSpace d n => gittinsReward hd priorMean priorVar n ω t) := by
  have ⟨hc, _⟩ := measurable_tapeState hd priorMean priorVar n (le_of_lt t.isLt)
  have ha := measurable_gittinsAction hd priorMean priorVar n t
  have heq : (fun ω : TapeSpace d n => gittinsReward hd priorMean priorVar n ω t) =
      fun ω => ∑ p : Fin d × Fin n,
        if gittinsAction hd priorMean priorVar n ω t = p.1 ∧
           (tapeState hd priorMean priorVar n ω t.val).counts p.1 = p.2.val
        then ω p else 0 := by
    ext ω
    unfold gittinsReward gittinsAction
    set st := tapeState hd priorMean priorVar n ω t.val
    set a := chooseArm hd priorMean priorVar (n - t.val) st
    have hlt_a : st.counts a < n := tapeState_counts_lt_of_lt hd priorMean priorVar n ω t.isLt a
    rw [dif_pos hlt_a]
    symm
    rw [Finset.sum_eq_single (a, (⟨st.counts a, hlt_a⟩ : Fin n))]
    · exact if_pos ⟨rfl, rfl⟩
    · intro p _ hp
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hp (Prod.ext h1.symm (Fin.ext (by rw [← h1] at h2; exact h2.symm)))
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heq]
  refine Finset.measurable_sum _ (fun p _ => ?_)
  refine Measurable.ite ?_ (measurable_pi_apply p) measurable_const
  exact (ha (measurableSet_singleton p.1)).inter ((hc p.1) (measurableSet_singleton p.2.val))

lemma integrable_gittinsPullCount {d : ℕ} (hd : 0 < d)
    (priorMean priorVar μ : Fin d → ℝ) (n : ℕ) (i : Fin d) :
    Integrable (fun ω => (gittinsPullCount hd priorMean priorVar n ω i : ℝ)) (tapeMeasure d n μ) := by
  refine Integrable.of_bound
    (measurable_from_top.comp (measurable_gittinsPullCount hd priorMean priorVar n i)).aestronglyMeasurable
    (n : ℝ) (ae_of_all _ (fun ω => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.2 (tapeState_counts_le hd priorMean priorVar n ω n i)

-- Regret decomposition R_μ(n) = ∑_i Δ_i * E_μ[N_i(n)].
lemma expectedRegret_eq_sum_pulls {d : ℕ} (hd : 0 < d)
    (priorMean priorVar μ : Fin d → ℝ) (n : ℕ) :
    expectedRegret hd priorMean priorVar μ n =
      ∑ i : Fin d, armGap hd μ i *
        ∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ := by
  unfold expectedRegret
  have hpw : (fun ω : TapeSpace d n =>
      ∑ t : Fin n, armGap hd μ (gittinsAction hd priorMean priorVar n ω t)) =
      fun ω => ∑ i : Fin d, armGap hd μ i * (gittinsPullCount hd priorMean priorVar n ω i : ℝ) := by
    ext ω
    simp_rw [gittinsPullCount_eq_sum_ind, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_eq_single (gittinsAction hd priorMean priorVar n ω t)]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hpw, integral_finset_sum _ (fun i _ =>
    (integrable_gittinsPullCount hd priorMean priorVar μ n i).const_mul _)]
  refine Finset.sum_congr rfl (fun i _ => integral_const_mul _ _)

lemma expectedRegret_eq_sum_suboptimal {d : ℕ} (hd : 0 < d)
    (priorMean priorVar μ : Fin d → ℝ) (n : ℕ) :
    expectedRegret hd priorMean priorVar μ n =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => 0 < armGap hd μ i),
        armGap hd μ i *
          ∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ := by
  rw [expectedRegret_eq_sum_pulls]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  have h0 : armGap hd μ i = 0 := le_antisymm hi (armGap_nonneg hd μ i)
  simp [h0]

lemma expectedRegret_nonneg {d : ℕ} (hd : 0 < d)
    (priorMean priorVar μ : Fin d → ℝ) (n : ℕ) :
    0 ≤ expectedRegret hd priorMean priorVar μ n := by
  rw [expectedRegret_eq_sum_pulls]
  refine Finset.sum_nonneg (fun i _ => mul_nonneg (armGap_nonneg hd μ i) ?_)
  exact integral_nonneg (fun ω => Nat.cast_nonneg _)

-- ============================================================================
-- Section 4.1: Helper Integrals for Regimes 1 and 2
-- ============================================================================

lemma measureReal_le_one {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] (s : Set α) : P.real s ≤ 1 := by
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using measure_mono (μ := P) (Set.subset_univ s))

lemma hasDerivAt_neg_rpow_div {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => -(y ^ (-α) / α)) (x ^ (-(1 + α))) x := by
  have hd : HasDerivAt (fun y : ℝ => y ^ (-α)) ((-α) * x ^ (-α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have hd2 := (hd.div_const α).neg
  convert hd2 using 1
  have hexp : -(1 + α) = -α - 1 := by ring
  rw [hexp]
  field_simp [ne_of_gt hα]

lemma tendsto_neg_rpow_div_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun y : ℝ => -(y ^ (-α) / α)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => y ^ (-α)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hα
  simpa using (h1.div_const α).neg

lemma integrableOn_Ioi_rpow_neg_one_add {α X : ℝ} (hα : 0 < α) (hX : 0 < X) :
    IntegrableOn (fun x : ℝ => x ^ (-(1 + α))) (Set.Ioi X) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _x hx => hasDerivAt_neg_rpow_div hα (lt_of_lt_of_le hX hx))
    (fun _x hx => Real.rpow_nonneg (lt_trans hX hx).le _)
    (tendsto_neg_rpow_div_atTop hα)

lemma integral_Ioi_rpow_neg_one_add {α X : ℝ} (hα : 0 < α) (hX : 0 < X) :
    ∫ x in Set.Ioi X, x ^ (-(1 + α)) = X ^ (-α) / α := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _x hx => hasDerivAt_neg_rpow_div hα (lt_of_lt_of_le hX hx))
    (fun _x hx => Real.rpow_nonneg (lt_trans hX hx).le _)
    (tendsto_neg_rpow_div_atTop hα)
  linarith

lemma antitoneOn_regime2Integrand {a : ℝ} (ha : 0 < a) :
    AntitoneOn (regime2Integrand a) (Set.Ici (Real.exp 18)) := by
  have hg_anti : AntitoneOn (fun x : ℝ => (Real.log x) ^ ((5 : ℝ) / 2) / x) (Set.Ici (Real.exp 18)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 18)) ?_ ?_ ?_
    · intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 18) hx
      have hlog : 0 < Real.log x := by
        have := (Real.le_log_iff_exp_le hxpos).2 hx
        linarith
      exact (((Real.continuousAt_log (ne_of_gt hxpos)).rpow continuousAt_const
        (Or.inl (ne_of_gt hlog))).div continuousAt_id (ne_of_gt hxpos)).continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : 0 < x := lt_trans (Real.exp_pos 18) hx
      have hlog : 0 < Real.log x := by
        have := (Real.lt_log_iff_exp_lt hxpos).2 hx
        linarith
      have hd1 : HasDerivAt (fun y : ℝ => (Real.log y) ^ ((5 : ℝ) / 2))
          (((5 : ℝ) / 2) * (Real.log x) ^ ((3 : ℝ) / 2) * x⁻¹) x := by
        have h := (Real.hasDerivAt_rpow_const (p := (5 : ℝ) / 2) (Or.inl (ne_of_gt hlog))).comp x
          (Real.hasDerivAt_log (ne_of_gt hxpos))
        convert h using 1
        norm_num
      exact (hd1.div (hasDerivAt_id x) (ne_of_gt hxpos)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : 0 < x := lt_trans (Real.exp_pos 18) hx
      have hlog_gt : 18 < Real.log x := (Real.lt_log_iff_exp_lt hxpos).2 hx
      have hlog_pos : 0 < Real.log x := by linarith
      have hd1 : HasDerivAt (fun y : ℝ => (Real.log y) ^ ((5 : ℝ) / 2))
          (((5 : ℝ) / 2) * (Real.log x) ^ ((3 : ℝ) / 2) * x⁻¹) x := by
        have h := (Real.hasDerivAt_rpow_const (p := (5 : ℝ) / 2) (Or.inl (ne_of_gt hlog_pos))).comp x
          (Real.hasDerivAt_log (ne_of_gt hxpos))
        convert h using 1
        norm_num
      have hd : HasDerivAt (fun y : ℝ => (Real.log y) ^ ((5 : ℝ) / 2) / y)
          ((((5 : ℝ) / 2) * (Real.log x) ^ ((3 : ℝ) / 2) * x⁻¹ * x -
            (Real.log x) ^ ((5 : ℝ) / 2) * 1) / x ^ 2) x :=
        hd1.div (hasDerivAt_id x) (ne_of_gt hxpos)
      rw [hd.deriv]
      have hrpow_split : (Real.log x) ^ ((5 : ℝ) / 2) = (Real.log x) ^ ((3 : ℝ) / 2) * Real.log x := by
        rw [← Real.rpow_add_one (ne_of_gt hlog_pos)]
        norm_num
      have hnum : ((5 : ℝ) / 2) * (Real.log x) ^ ((3 : ℝ) / 2) * x⁻¹ * x -
          (Real.log x) ^ ((5 : ℝ) / 2) * 1 =
          (Real.log x) ^ ((3 : ℝ) / 2) * (5 / 2 - Real.log x) := by
        rw [hrpow_split, mul_assoc, inv_mul_cancel₀ (ne_of_gt hxpos), mul_one]
        ring
      rw [hnum]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hlog_pos.le _) (by linarith))
        (sq_nonneg x)
  intro x hx y hy hxy
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 18) hx
  have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos 18) hy
  have hlogx : 0 < Real.log x := by linarith [(Real.le_log_iff_exp_le hxpos).2 hx]
  have hlogy : 0 < Real.log y := by linarith [(Real.le_log_iff_exp_le hypos).2 hy]
  have h1 : (Real.log y) ^ ((5 : ℝ) / 2) / y ≤ (Real.log x) ^ ((5 : ℝ) / 2) / x :=
    hg_anti hx hy hxy
  have h2 : Real.exp (-a * √(Real.log y)) ≤ Real.exp (-a * √(Real.log x)) := by
    apply Real.exp_le_exp.2
    have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hxpos hxy
    have hsq_le : √(Real.log x) ≤ √(Real.log y) := Real.sqrt_le_sqrt hlog_le
    nlinarith only [ha, hsq_le]
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

lemma regime2Integrand_exp18_le_one {a : ℝ} (ha : 0 < a) :
    regime2Integrand a (Real.exp 18) ≤ 1 := by
  unfold regime2Integrand
  rw [Real.log_exp]
  have hexp_le1 : Real.exp (-a * √18) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ √18 := Real.sqrt_nonneg 18
    nlinarith only [ha, this]
  have h18 : (18 : ℝ) ^ ((5 : ℝ) / 2) / Real.exp 18 ≤ 1 := by
    rw [div_le_one (Real.exp_pos 18)]
    have h18_lt : (18 : ℝ) < Real.exp 3 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [exp_one_gt_271]
      have h3 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
      have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [show (18 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
    have hpow : (18 : ℝ) ^ ((5 : ℝ) / 2) ≤ (18 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hcube : (18 : ℝ) ^ (3 : ℝ) ≤ Real.exp 18 := by
      have h1 : (18 : ℝ) ^ (3 : ℝ) = (18 : ℝ) ^ (3 : ℕ) := by norm_cast
      rw [h1]
      have h2 : (18 : ℝ) ^ (3 : ℕ) < (Real.exp 3) ^ (3 : ℕ) := by gcongr
      have h3 : (Real.exp 3) ^ (3 : ℕ) = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : Real.exp 9 ≤ Real.exp 18 := Real.exp_le_exp.2 (by norm_num)
      linarith
    linarith
  have hnn : 0 ≤ (18 : ℝ) ^ ((5 : ℝ) / 2) / Real.exp 18 := by positivity
  calc (18 : ℝ) ^ ((5 : ℝ) / 2) / Real.exp 18 * Real.exp (-a * √18)
      ≤ 1 * 1 := mul_le_mul h18 hexp_le1 (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

-- ============================================================================
-- Section 4.2: Event Decomposition and Lemma 5 (Event B Bound)
-- ============================================================================

noncomputable def eventB {d : ℕ} (hd : 0 < d) (priorMean priorVar μ : Fin d → ℝ)
    (n : ℕ) (i : Fin d) (ε : ℝ) : ℝ :=
  ∫ ω, (∑ t : Fin n,
    if gittinsAction hd priorMean priorVar n ω t = i ∧
       maxMean hd μ - ε ≤
         gittinsIndex
           (postMean priorMean priorVar ω i ((tapeState hd priorMean priorVar n ω t.val).counts i))
           (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i))
           (n - t.val)
    then (1 : ℝ) else 0) ∂tapeMeasure d n μ

noncomputable def eventA {d : ℕ} (hd : 0 < d) (priorMean priorVar μ : Fin d → ℝ)
    (n : ℕ) (iStar : Fin d) (ε : ℝ) : ℝ :=
  ∫ ω, (∑ t : Fin n,
    if gittinsIndex
         (postMean priorMean priorVar ω iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
         (postVar priorVar iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
         (n - t.val) < maxMean hd μ - ε
    then (1 : ℝ) else 0) ∂tapeMeasure d n μ

lemma measurable_armIndexAt {d : ℕ} (hd : 0 < d) (priorMean priorVar : Fin d → ℝ)
    (n : ℕ) (i : Fin d) (t : Fin n) :
    Measurable (fun ω : TapeSpace d n =>
      gittinsIndex
        (postMean priorMean priorVar ω i ((tapeState hd priorMean priorVar n ω t.val).counts i))
        (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i))
        (n - t.val)) := by
  have ⟨hc, hs⟩ := measurable_tapeState hd priorMean priorVar n (le_of_lt t.isLt)
  have heq : (fun ω : TapeSpace d n =>
      gittinsIndex
        (postMean priorMean priorVar ω i ((tapeState hd priorMean priorVar n ω t.val).counts i))
        (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i))
        (n - t.val)) =
      fun ω =>
        postMeanFromSum priorMean priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i)
          ((tapeState hd priorMean priorVar n ω t.val).sums i) +
        gittinsAlpha (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i))
          (n - t.val) := by
    ext ω
    rw [gittinsIndex_shift _ _ (by omega : 1 ≤ n - t.val)]
    unfold postMean
    rw [tapeState_sums_eq hd priorMean priorVar n ω (le_of_lt t.isLt) i]
  rw [heq]
  have hm1 : Measurable (fun ω : TapeSpace d n =>
      postMeanFromSum priorMean priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i)
        ((tapeState hd priorMean priorVar n ω t.val).sums i)) := by
    unfold postMeanFromSum
    exact (measurable_const.add (hs i)).div
      (measurable_const.add (measurable_from_top.comp (hc i)))
  have hm2 : Measurable (fun ω : TapeSpace d n =>
      gittinsAlpha (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i))
        (n - t.val)) :=
    (measurable_of_countable (fun s : ℕ => gittinsAlpha (postVar priorVar i s) (n - t.val))).comp (hc i)
  exact hm1.add hm2

lemma pullCount_le_eventB_add_eventA {d : ℕ} (hd : 0 < d) (priorMean priorVar μ : Fin d → ℝ)
    (n : ℕ) (i iStar : Fin d) (ε : ℝ) :
    ∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ ≤
      eventB hd priorMean priorVar μ n i ε + eventA hd priorMean priorVar μ n iStar ε := by
  have hintB : Integrable (fun ω : TapeSpace d n =>
      ∑ t : Fin n,
        if gittinsAction hd priorMean priorVar n ω t = i ∧
           maxMean hd μ - ε ≤
             gittinsIndex
               (postMean priorMean priorVar ω i ((tapeState hd priorMean priorVar n ω t.val).counts i))
               (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i))
               (n - t.val)
        then (1 : ℝ) else 0) (tapeMeasure d n μ) := by
    refine integrable_finset_sum _ (fun t _ => ?_)
    have hm : Measurable (fun ω : TapeSpace d n =>
        if gittinsAction hd priorMean priorVar n ω t = i ∧
           maxMean hd μ - ε ≤
             gittinsIndex
               (postMean priorMean priorVar ω i ((tapeState hd priorMean priorVar n ω t.val).counts i))
               (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i))
               (n - t.val)
        then (1 : ℝ) else 0) :=
      Measurable.ite
        (((measurable_gittinsAction hd priorMean priorVar n t) (measurableSet_singleton i)).inter
          (measurableSet_le measurable_const (measurable_armIndexAt hd priorMean priorVar n i t)))
        measurable_const measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun ω => ?_))
    split_ifs <;> norm_num
  have hintA : Integrable (fun ω : TapeSpace d n =>
      ∑ t : Fin n,
        if gittinsIndex
             (postMean priorMean priorVar ω iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
             (postVar priorVar iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
             (n - t.val) < maxMean hd μ - ε
        then (1 : ℝ) else 0) (tapeMeasure d n μ) := by
    refine integrable_finset_sum _ (fun t _ => ?_)
    have hm : Measurable (fun ω : TapeSpace d n =>
        if gittinsIndex
             (postMean priorMean priorVar ω iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
             (postVar priorVar iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
             (n - t.val) < maxMean hd μ - ε
        then (1 : ℝ) else 0) :=
      Measurable.ite
        (measurableSet_lt (measurable_armIndexAt hd priorMean priorVar n iStar t) measurable_const)
        measurable_const measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun ω => ?_))
    split_ifs <;> norm_num
  unfold eventB eventA
  rw [← integral_add hintB hintA]
  refine integral_mono (integrable_gittinsPullCount hd priorMean priorVar μ n i)
    (hintB.add hintA) (fun ω => ?_)
  rw [gittinsPullCount_eq_sum_ind, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun t _ => ?_)
  by_cases hact : gittinsAction hd priorMean priorVar n ω t = i
  · rw [if_pos hact]
    have hge : gittinsIndex
        (postMean priorMean priorVar ω iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
        (postVar priorVar iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar)) (n - t.val) ≤
      gittinsIndex
        (postMean priorMean priorVar ω i ((tapeState hd priorMean priorVar n ω t.val).counts i))
        (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i)) (n - t.val) := by
      have hmax := argmaxFin_ge hd (fun j =>
        gittinsIndex
          (postMeanFromSum priorMean priorVar j
            ((tapeState hd priorMean priorVar n ω t.val).counts j)
            ((tapeState hd priorMean priorVar n ω t.val).sums j))
          (postVar priorVar j ((tapeState hd priorMean priorVar n ω t.val).counts j))
          (n - t.val)) iStar
      have hact' : argmaxFin hd (fun j =>
        gittinsIndex
          (postMeanFromSum priorMean priorVar j
            ((tapeState hd priorMean priorVar n ω t.val).counts j)
            ((tapeState hd priorMean priorVar n ω t.val).sums j))
          (postVar priorVar j ((tapeState hd priorMean priorVar n ω t.val).counts j))
          (n - t.val)) = i := hact
      rw [hact'] at hmax
      unfold postMean
      rwa [← tapeState_sums_eq hd priorMean priorVar n ω (le_of_lt t.isLt) iStar,
        ← tapeState_sums_eq hd priorMean priorVar n ω (le_of_lt t.isLt) i]
    by_cases hB : maxMean hd μ - ε ≤
        gittinsIndex
          (postMean priorMean priorVar ω i ((tapeState hd priorMean priorVar n ω t.val).counts i))
          (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i)) (n - t.val)
    · rw [if_pos ⟨hact, hB⟩]
      split_ifs <;> linarith
    · push_neg at hB
      have hA : gittinsIndex
          (postMean priorMean priorVar ω iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
          (postVar priorVar iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar)) (n - t.val) <
          maxMean hd μ - ε := lt_of_le_of_lt hge hB
      rw [if_neg (fun h => not_lt.2 h.2 hB), if_pos hA]
      linarith
  · rw [if_neg hact]
    split_ifs <;> linarith

-- Lemma 5: Suboptimal-arm index exceedance bound (Event B).
lemma event_B_bound {d : ℕ} (hd : 0 < d) {priorMean priorVar μ : Fin d → ℝ}
    (hv : ∀ j, 0 < priorVar j) (i : Fin d) {ε : ℝ}
    (hε0 : 0 < ε) (hε : 2 * ε < armGap hd μ i) {n : ℕ} (hn : 2 ≤ n) :
    eventB hd priorMean priorVar μ n i ε ≤
      2 * Real.log (n : ℝ) / (armGap hd μ i - 2 * ε) ^ 2 +
        (⌈2 * priorPrec priorVar i * |priorMean i - μ i| / ε⌉₊ : ℝ) + 2 +
        Real.exp (-(ε ^ 2 / 8)) / (1 - Real.exp (-(ε ^ 2 / 8))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hgap_sub : 0 < armGap hd μ i - 2 * ε := by linarith
  set lam0 : ℝ := priorPrec priorVar i
  have hlam0_pos : 0 < lam0 := priorPrec_pos hv i
  -- Step 1: Pointwise bound by sum over pull counts s in range n.
  let P : TapeSpace d n → ℕ → Prop := fun ω s =>
    maxMean hd μ - ε ≤ postMean priorMean priorVar ω i s +
      √(2 * postVar priorVar i s * Real.log (n : ℝ))
  have hP_meas : ∀ s : ℕ, MeasurableSet {ω : TapeSpace d n | P ω s} := fun s => by
    refine measurableSet_le measurable_const ?_
    unfold postMean postMeanFromSum
    exact ((measurable_const.add (measurable_armTapeSum d n i s)).div_const _).add measurable_const
  have hstep1 : eventB hd priorMean priorVar μ n i ε ≤
      ∑ s ∈ Finset.range n, (tapeMeasure d n μ).real {ω | P ω s} := by
    have hsum_int : ∀ s : ℕ,
        ∫ ω, (if P ω s then (1 : ℝ) else 0) ∂tapeMeasure d n μ =
          (tapeMeasure d n μ).real {ω | P ω s} := by
      intro s
      have heq : (fun ω : TapeSpace d n => if P ω s then (1 : ℝ) else 0) =
          ({ω | P ω s}).indicator 1 := by
        ext ω; by_cases h : P ω s <;> simp [Set.indicator, h]
      rw [heq, integral_indicator_one (hP_meas s)]
    have hint_rhs : Integrable (fun ω : TapeSpace d n =>
        ∑ s ∈ Finset.range n, if P ω s then (1 : ℝ) else 0) (tapeMeasure d n μ) := by
      refine integrable_finset_sum _ (fun s _ => ?_)
      have hm : Measurable (fun ω : TapeSpace d n => if P ω s then (1 : ℝ) else 0) :=
        Measurable.ite (hP_meas s) measurable_const measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun ω => ?_))
      split_ifs <;> norm_num
    have hint_lhs : Integrable (fun ω : TapeSpace d n =>
        ∑ t : Fin n,
          if gittinsAction hd priorMean priorVar n ω t = i ∧
             maxMean hd μ - ε ≤
               gittinsIndex
                 (postMean priorMean priorVar ω i ((tapeState hd priorMean priorVar n ω t.val).counts i))
                 (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i))
                 (n - t.val)
          then (1 : ℝ) else 0) (tapeMeasure d n μ) := by
      refine integrable_finset_sum _ (fun t _ => ?_)
      have hm : Measurable (fun ω : TapeSpace d n =>
          if gittinsAction hd priorMean priorVar n ω t = i ∧
             maxMean hd μ - ε ≤
               gittinsIndex
                 (postMean priorMean priorVar ω i ((tapeState hd priorMean priorVar n ω t.val).counts i))
                 (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i))
                 (n - t.val)
          then (1 : ℝ) else 0) :=
        Measurable.ite
          (((measurable_gittinsAction hd priorMean priorVar n t) (measurableSet_singleton i)).inter
            (measurableSet_le measurable_const (measurable_armIndexAt hd priorMean priorVar n i t)))
          measurable_const measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun ω => ?_))
      split_ifs <;> norm_num
    calc eventB hd priorMean priorVar μ n i ε
        ≤ ∫ ω, (∑ s ∈ Finset.range n, if P ω s then (1 : ℝ) else 0) ∂tapeMeasure d n μ := by
          refine integral_mono hint_lhs hint_rhs (fun ω => ?_)
          let T := Finset.univ.filter (fun t : Fin n =>
            gittinsAction hd priorMean priorVar n ω t = i ∧
            maxMean hd μ - ε ≤
              gittinsIndex
                (postMean priorMean priorVar ω i ((tapeState hd priorMean priorVar n ω t.val).counts i))
                (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i))
                (n - t.val))
          let S := (Finset.range n).filter (fun s => P ω s)
          have hcard : T.card ≤ S.card := by
            refine Finset.card_le_card_of_injOn
              (fun t : Fin n => (tapeState hd priorMean priorVar n ω t.val).counts i) ?_ ?_
            · intro t ht
              simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
              refine ⟨tapeState_counts_lt_of_lt hd priorMean priorVar n ω t.isLt i, ?_⟩
              have hshift := gittinsIndex_shift
                (postMean priorMean priorVar ω i ((tapeState hd priorMean priorVar n ω t.val).counts i))
                (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i))
                (by omega : 1 ≤ n - t.val)
              have hub := gittinsAlpha_le_sqrt_two_mul_log
                (postVar_pos hv i ((tapeState hd priorMean priorVar n ω t.val).counts i))
                (by omega : 1 ≤ n - t.val)
              have hlog_le : Real.log ((n - t.val : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
                Real.log_le_log (by exact_mod_cast (by omega : 0 < n - t.val))
                  (by exact_mod_cast Nat.sub_le n t.val)
              have hsqrt_le : √(2 * postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i) *
                  Real.log ((n - t.val : ℕ) : ℝ)) ≤
                  √(2 * postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i) *
                    Real.log (n : ℝ)) := by
                apply Real.sqrt_le_sqrt
                exact mul_le_mul_of_nonneg_left hlog_le
                  (mul_nonneg (by norm_num) (postVar_pos hv i _).le)
              dsimp [P]
              linarith [ht.2, hshift, hub, hsqrt_le]
            · intro t₁ ht₁ t₂ ht₂ heq
              dsimp only at heq
              simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := gittinsAction_counts_strictMono hd priorMean priorVar n ω i hlt ht₁.1
                omega
              · have := gittinsAction_counts_strictMono hd priorMean priorVar n ω i hgt ht₂.1
                omega
          have hL : (∑ t : Fin n,
              if gittinsAction hd priorMean priorVar n ω t = i ∧
                 maxMean hd μ - ε ≤
                   gittinsIndex
                     (postMean priorMean priorVar ω i ((tapeState hd priorMean priorVar n ω t.val).counts i))
                     (postVar priorVar i ((tapeState hd priorMean priorVar n ω t.val).counts i))
                     (n - t.val)
              then (1 : ℝ) else 0) = (T.card : ℝ) := by
            simp [T, Finset.sum_boole]
          have hR : (∑ s ∈ Finset.range n, if P ω s then (1 : ℝ) else 0) = (S.card : ℝ) := by
            simp [S, Finset.sum_boole]
          rw [hL, hR]
          exact Nat.cast_le.2 hcard
      _ = ∑ s ∈ Finset.range n, (tapeMeasure d n μ).real {ω | P ω s} := by
          rw [integral_finset_sum _ (fun s _ => by
            have hm : Measurable (fun ω : TapeSpace d n => if P ω s then (1 : ℝ) else 0) :=
              Measurable.ite (hP_meas s) measurable_const measurable_const
            exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun ω => by split_ifs <;> norm_num)))]
          exact Finset.sum_congr rfl (fun s _ => hsum_int s)
  -- Step 2: Split s < L and L <= s < n.
  set L1 : ℕ := ⌈2 * Real.log (n : ℝ) / (armGap hd μ i - 2 * ε) ^ 2⌉₊
  set L2 : ℕ := ⌈2 * lam0 * |priorMean i - μ i| / ε⌉₊ + 1
  set L : ℕ := max L1 L2
  have hL_ge1 : 1 ≤ L := le_trans (by omega : 1 ≤ L2) (le_max_right L1 L2)
  have hL_le : (L : ℝ) ≤ 2 * Real.log (n : ℝ) / (armGap hd μ i - 2 * ε) ^ 2 +
      (⌈2 * lam0 * |priorMean i - μ i| / ε⌉₊ : ℝ) + 2 := by
    have h1 : (L1 : ℝ) ≤ 2 * Real.log (n : ℝ) / (armGap hd μ i - 2 * ε) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (L2 : ℝ) = (⌈2 * lam0 * |priorMean i - μ i| / ε⌉₊ : ℝ) + 1 := by
      simp [L2]
    have hmax : (L : ℝ) = max (L1 : ℝ) (L2 : ℝ) := by simp [L]
    rw [hmax]
    refine max_le ?_ ?_
    · linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * lam0 * |priorMean i - μ i| / ε⌉₊]
    · have : 0 ≤ 2 * Real.log (n : ℝ) / (armGap hd μ i - 2 * ε) ^ 2 := by positivity
      linarith
  -- Tail probability bound for L <= s < n.
  have htail : ∀ s : ℕ, L ≤ s → s < n →
      (tapeMeasure d n μ).real {ω | P ω s} ≤ (Real.exp (-(ε ^ 2 / 8))) ^ s := by
    intro s hsL hsn
    have hs1 : 1 ≤ s := le_trans hL_ge1 hsL
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs1
    have hs_ge_L1 : 2 * Real.log (n : ℝ) / (armGap hd μ i - 2 * ε) ^ 2 ≤ (s : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.2 (le_trans (le_max_left L1 L2) hsL))
    have hs_ge_L2 : 2 * lam0 * |priorMean i - μ i| / ε ≤ (s : ℝ) := by
      have h1 : 2 * lam0 * |priorMean i - μ i| / ε ≤ (⌈2 * lam0 * |priorMean i - μ i| / ε⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈2 * lam0 * |priorMean i - μ i| / ε⌉₊ : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast (by omega : ⌈2 * lam0 * |priorMean i - μ i| / ε⌉₊ ≤ s)
      linarith
    have hsqrt_ub : √(2 * postVar priorVar i s * Real.log (n : ℝ)) ≤ armGap hd μ i - 2 * ε := by
      rw [Real.sqrt_le_left hgap_sub.le]
      have hv_lt : postVar priorVar i s ≤ (s : ℝ)⁻¹ := by
        unfold postVar
        exact inv_anti₀ hs_pos (by linarith)
      have h1 : 2 * postVar priorVar i s * Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) / (s : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv_lt (by norm_num : (0 : ℝ) ≤ 2)) hlog_pos.le
        linarith [show 2 * (s : ℝ)⁻¹ * Real.log (n : ℝ) = 2 * Real.log (n : ℝ) / (s : ℝ) by ring]
      have h2 : 2 * Real.log (n : ℝ) / (s : ℝ) ≤ (armGap hd μ i - 2 * ε) ^ 2 := by
        rw [div_le_iff₀ hs_pos]
        have h3 := (div_le_iff₀ (sq_pos_of_pos hgap_sub)).1 hs_ge_L1
        linarith
      linarith
    have hbias : lam0 * (priorMean i - μ i) / (lam0 + (s : ℝ)) ≤ ε / 2 := by
      have h1 : lam0 * (priorMean i - μ i) ≤ lam0 * |priorMean i - μ i| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hlam0_pos.le
      have h2 : lam0 * |priorMean i - μ i| / (lam0 + (s : ℝ)) ≤ lam0 * |priorMean i - μ i| / (s : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hs_pos (by linarith)
      have h3 : lam0 * |priorMean i - μ i| / (s : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ hs_pos]
        have := (div_le_iff₀ hε0).1 hs_ge_L2
        linarith
      have h4 : lam0 * (priorMean i - μ i) / (lam0 + (s : ℝ)) ≤ lam0 * |priorMean i - μ i| / (lam0 + (s : ℝ)) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      linarith
    have hsub_ev : {ω : TapeSpace d n | P ω s} ⊆
        {ω : TapeSpace d n | ε / 2 * √(s : ℝ) ≤ (armTapeSum d n ω i s - (s : ℝ) * μ i) / √(s : ℝ)} := by
      intro ω hω
      dsimp only [Set.mem_setOf_eq, P] at hω ⊢
      have hgap_eq : maxMean hd μ = μ i + armGap hd μ i := by unfold armGap; ring
      have hm_ge : ε ≤ postMean priorMean priorVar ω i s - μ i := by linarith [hω, hsqrt_ub, hgap_eq]
      have hm_decomp : postMean priorMean priorVar ω i s - μ i =
          lam0 * (priorMean i - μ i) / (lam0 + (s : ℝ)) +
          (armTapeSum d n ω i s - (s : ℝ) * μ i) / (lam0 + (s : ℝ)) := by
        unfold postMean postMeanFromSum
        change (lam0 * priorMean i + armTapeSum d n ω i s) / (lam0 + (s : ℝ)) - μ i = _
        field_simp [show lam0 + (s : ℝ) ≠ 0 by positivity]
        ring
      have hsum_ge : ε / 2 ≤ (armTapeSum d n ω i s - (s : ℝ) * μ i) / (lam0 + (s : ℝ)) := by
        linarith [hm_ge, hm_decomp, hbias]
      have hnum_ge : ε / 2 * (lam0 + (s : ℝ)) ≤ armTapeSum d n ω i s - (s : ℝ) * μ i :=
        (le_div_iff₀ (by positivity)).1 hsum_ge
      have hnum_ge2 : ε / 2 * (s : ℝ) ≤ armTapeSum d n ω i s - (s : ℝ) * μ i := by
        have : 0 ≤ ε / 2 * lam0 := by positivity
        linarith
      rw [le_div_iff₀ (Real.sqrt_pos.2 hs_pos), mul_assoc, Real.mul_self_sqrt hs_pos.le]
      exact hnum_ge2
    have hch := gaussian_chernoff_ge (map_stdArmSum_pos μ i hs1 (le_of_lt hsn))
      (by positivity : 0 ≤ ε / 2 * √(s : ℝ))
    have hexp_eq : -((ε / 2 * √(s : ℝ)) ^ 2) / 2 = (s : ℝ) * -(ε ^ 2 / 8) := by
      rw [mul_pow, Real.sq_sqrt hs_pos.le]
      ring
    rw [hexp_eq, Real.exp_nat_mul] at hch
    exact (measureReal_mono hsub_ev).trans hch
  -- Step 3: Sum the two pieces.
  have hsplit_sum : ∑ s ∈ Finset.range n, (tapeMeasure d n μ).real {ω | P ω s} =
      (∑ s ∈ (Finset.range n).filter (fun s => s < L), (tapeMeasure d n μ).real {ω | P ω s}) +
      (∑ s ∈ (Finset.range n).filter (fun s => ¬ s < L), (tapeMeasure d n μ).real {ω | P ω s}) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun s => s < L) _).symm
  have hpart1 : ∑ s ∈ (Finset.range n).filter (fun s => s < L), (tapeMeasure d n μ).real {ω | P ω s} ≤
      (L : ℝ) := by
    calc ∑ s ∈ (Finset.range n).filter (fun s => s < L), (tapeMeasure d n μ).real {ω | P ω s}
        ≤ ∑ _s ∈ (Finset.range n).filter (fun s => s < L), (1 : ℝ) := by
          refine Finset.sum_le_sum (fun s _ => ?_)
          exact measureReal_le_one _
      _ = (((Finset.range n).filter (fun s => s < L)).card : ℝ) := by simp
      _ ≤ ((Finset.range L).card : ℝ) := by
          refine Nat.cast_le.2 (Finset.card_le_card (fun s hs => ?_))
          simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
          exact hs.2
      _ = (L : ℝ) := by simp
  have hpart2 : ∑ s ∈ (Finset.range n).filter (fun s => ¬ s < L), (tapeMeasure d n μ).real {ω | P ω s} ≤
      Real.exp (-(ε ^ 2 / 8)) / (1 - Real.exp (-(ε ^ 2 / 8))) := by
    have hsub_ico : (Finset.range n).filter (fun s => ¬ s < L) ⊆ Finset.Ico 1 n := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_range, not_lt, Finset.mem_Ico] at hs ⊢
      exact ⟨le_trans hL_ge1 hs.2, hs.1⟩
    calc ∑ s ∈ (Finset.range n).filter (fun s => ¬ s < L), (tapeMeasure d n μ).real {ω | P ω s}
        ≤ ∑ s ∈ (Finset.range n).filter (fun s => ¬ s < L), (Real.exp (-(ε ^ 2 / 8))) ^ s := by
          refine Finset.sum_le_sum (fun s hs => ?_)
          simp only [Finset.mem_filter, Finset.mem_range, not_lt] at hs
          exact htail s hs.2 hs.1
      _ ≤ ∑ s ∈ Finset.Ico 1 n, (Real.exp (-(ε ^ 2 / 8))) ^ s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_ico (fun _ _ _ => pow_nonneg (Real.exp_pos _).le _)
      _ ≤ Real.exp (-(ε ^ 2 / 8)) / (1 - Real.exp (-(ε ^ 2 / 8))) :=
          sum_geom_Ico_one_le (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))) n
  linarith [hstep1, hsplit_sum, hpart1, hpart2, hL_le]

-- ============================================================================
-- Section 4.3: Lemma 6 (Event A = O(1) Optimal-Arm Under-Estimation Bound)
-- ============================================================================

lemma eventA_le_double_sum {d : ℕ} (hd : 0 < d) (priorMean priorVar μ : Fin d → ℝ)
    (n : ℕ) (iStar : Fin d) (ε : ℝ) :
    eventA hd priorMean priorVar μ n iStar ε ≤
      ∑ s ∈ Finset.range n, ∑ h ∈ Finset.Icc 1 (n - s),
        (tapeMeasure d n μ).real
          {ω | postMean priorMean priorVar ω iStar s + gittinsAlpha (postVar priorVar iStar s) h <
            maxMean hd μ - ε} := by
  let Q : TapeSpace d n → ℕ → ℕ → Prop := fun ω s h =>
    postMean priorMean priorVar ω iStar s + gittinsAlpha (postVar priorVar iStar s) h <
      maxMean hd μ - ε
  have hQ_meas : ∀ s h : ℕ, MeasurableSet {ω : TapeSpace d n | Q ω s h} := fun s h => by
    refine measurableSet_lt ?_ measurable_const
    unfold postMean postMeanFromSum
    exact ((measurable_const.add (measurable_armTapeSum d n iStar s)).div_const _).add measurable_const
  have hQ_int : ∀ s h : ℕ,
      ∫ ω, (if Q ω s h then (1 : ℝ) else 0) ∂tapeMeasure d n μ =
        (tapeMeasure d n μ).real {ω | Q ω s h} := by
    intro s h
    have heq : (fun ω : TapeSpace d n => if Q ω s h then (1 : ℝ) else 0) =
        ({ω | Q ω s h}).indicator 1 := by
      ext ω; by_cases hq : Q ω s h <;> simp [Set.indicator, hq]
    rw [heq, integral_indicator_one (hQ_meas s h)]
  have hint_lhs : Integrable (fun ω : TapeSpace d n =>
      ∑ t : Fin n,
        if gittinsIndex
             (postMean priorMean priorVar ω iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
             (postVar priorVar iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
             (n - t.val) < maxMean hd μ - ε
        then (1 : ℝ) else 0) (tapeMeasure d n μ) := by
    refine integrable_finset_sum _ (fun t _ => ?_)
    have hm : Measurable (fun ω : TapeSpace d n =>
        if gittinsIndex
             (postMean priorMean priorVar ω iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
             (postVar priorVar iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
             (n - t.val) < maxMean hd μ - ε
        then (1 : ℝ) else 0) :=
      Measurable.ite
        (measurableSet_lt (measurable_armIndexAt hd priorMean priorVar n iStar t) measurable_const)
        measurable_const measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun ω => ?_))
    split_ifs <;> norm_num
  have hint_rhs : Integrable (fun ω : TapeSpace d n =>
      ∑ s ∈ Finset.range n, ∑ h ∈ Finset.Icc 1 (n - s),
        if Q ω s h then (1 : ℝ) else 0) (tapeMeasure d n μ) := by
    refine integrable_finset_sum _ (fun s _ => integrable_finset_sum _ (fun h _ => ?_))
    have hm : Measurable (fun ω : TapeSpace d n => if Q ω s h then (1 : ℝ) else 0) :=
      Measurable.ite (hQ_meas s h) measurable_const measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun ω => ?_))
    split_ifs <;> norm_num
  calc eventA hd priorMean priorVar μ n iStar ε
      ≤ ∫ ω, (∑ s ∈ Finset.range n, ∑ h ∈ Finset.Icc 1 (n - s),
          if Q ω s h then (1 : ℝ) else 0) ∂tapeMeasure d n μ := by
        refine integral_mono hint_lhs hint_rhs (fun ω => ?_)
        have hstep1 : (∑ t : Fin n,
            if gittinsIndex
                 (postMean priorMean priorVar ω iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
                 (postVar priorVar iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
                 (n - t.val) < maxMean hd μ - ε
            then (1 : ℝ) else 0) ≤
            ∑ t : Fin n, ∑ s ∈ Finset.range n,
              if s ≤ t.val then (if Q ω s (n - t.val) then (1 : ℝ) else 0) else 0 := by
          refine Finset.sum_le_sum (fun t _ => ?_)
          have hshift := gittinsIndex_shift
            (postMean priorMean priorVar ω iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
            (postVar priorVar iStar ((tapeState hd priorMean priorVar n ω t.val).counts iStar))
            (by omega : 1 ≤ n - t.val)
          rw [hshift]
          set s0 := (tapeState hd priorMean priorVar n ω t.val).counts iStar
          have hs0_le : s0 ≤ t.val := tapeState_counts_le hd priorMean priorVar n ω t.val iStar
          have hs0_mem : s0 ∈ Finset.range n := Finset.mem_range.2 (lt_of_le_of_lt hs0_le t.isLt)
          have hsingle := Finset.single_le_sum (f := fun s =>
            if s ≤ t.val then (if Q ω s (n - t.val) then (1 : ℝ) else 0) else 0)
            (fun s _ => by dsimp only; split_ifs <;> norm_num) hs0_mem
          dsimp only at hsingle
          rw [if_pos hs0_le] at hsingle
          exact hsingle
        refine le_trans hstep1 ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum (fun s hs => ?_)
        rw [Finset.mem_range] at hs
        have hbij : ∑ t : Fin n, (if s ≤ t.val then (if Q ω s (n - t.val) then (1 : ℝ) else 0) else 0) =
            ∑ h ∈ Finset.Icc 1 (n - s), if Q ω s h then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun (t : Fin n) _ => n - t.val) ?_ ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact Finset.mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩
          · intro t₁ ht₁ t₂ ht₂ heq
            dsimp only at heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
            exact Fin.ext (by omega)
          · intro h hh
            rw [Finset.mem_Icc] at hh
            refine ⟨⟨n - h, by omega⟩, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · intro t _
            rfl
        exact le_of_eq hbij
    _ = ∑ s ∈ Finset.range n, ∑ h ∈ Finset.Icc 1 (n - s), (tapeMeasure d n μ).real {ω | Q ω s h} := by
        rw [integral_finset_sum _ (fun s _ => integrable_finset_sum _ (fun h _ => by
          have hm : Measurable (fun ω : TapeSpace d n => if Q ω s h then (1 : ℝ) else 0) :=
            Measurable.ite (hQ_meas s h) measurable_const measurable_const
          exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun ω => by split_ifs <;> norm_num))))]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [integral_finset_sum _ (fun h _ => by
          have hm : Measurable (fun ω : TapeSpace d n => if Q ω s h then (1 : ℝ) else 0) :=
            Measurable.ite (hQ_meas s h) measurable_const measurable_const
          exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun ω => by split_ifs <;> norm_num)))]
        exact Finset.sum_congr rfl (fun h _ => hQ_int s h)

-- Helper: Rewrite (*) for s >= 1 in Event A.
lemma eventA_rewrite_subset {d n : ℕ} (priorMean priorVar μ : Fin d → ℝ)
    (hv : ∀ j, 0 < priorVar j) (iStar : Fin d) (ε : ℝ) {s h : ℕ} (hs1 : 1 ≤ s) :
    let lam0 := priorPrec priorVar iStar
    let μ1 := μ iStar
    let μ0 := priorMean iStar
    {ω : TapeSpace d n |
      postMean priorMean priorVar ω iStar s + gittinsAlpha (postVar priorVar iStar s) h < μ1 - ε} ⊆
    {ω : TapeSpace d n |
      √(1 + lam0 / (s : ℝ)) * (gittinsAlpha (postVar priorVar iStar s) h / √(postVar priorVar iStar s)) +
      (lam0 + (s : ℝ)) / √(s : ℝ) * ε + lam0 * (μ0 - μ1) / √(s : ℝ) <
      -((armTapeSum d n ω iStar s - (s : ℝ) * μ1) / √(s : ℝ))} := by
  intro lam0 μ1 μ0 ω hω
  dsimp only [Set.mem_setOf_eq] at hω ⊢
  have hlam0_pos : 0 < lam0 := priorPrec_pos hv iStar
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs1
  have hsq_s : 0 < √(s : ℝ) := Real.sqrt_pos.2 hs_pos
  have hden_pos : 0 < lam0 + (s : ℝ) := by positivity
  have hcoef : √(1 + lam0 / (s : ℝ)) / √(postVar priorVar iStar s) = (lam0 + (s : ℝ)) / √(s : ℝ) := by
    unfold postVar
    rw [Real.sqrt_inv, div_inv_eq_mul, ← Real.sqrt_mul (by positivity)]
    have h1 : (1 + lam0 / (s : ℝ)) * (lam0 + (s : ℝ)) = (lam0 + (s : ℝ)) ^ 2 / (s : ℝ) := by
      field_simp [ne_of_gt hs_pos]; ring
    rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hden_pos.le]
  have hterm1 : √(1 + lam0 / (s : ℝ)) * (gittinsAlpha (postVar priorVar iStar s) h / √(postVar priorVar iStar s)) =
      (lam0 + (s : ℝ)) / √(s : ℝ) * gittinsAlpha (postVar priorVar iStar s) h := by
    rw [← hcoef]; ring
  rw [hterm1]
  have hm_decomp : postMean priorMean priorVar ω iStar s - μ1 =
      (lam0 * (μ0 - μ1) + (armTapeSum d n ω iStar s - (s : ℝ) * μ1)) / (lam0 + (s : ℝ)) := by
    unfold postMean postMeanFromSum
    change (lam0 * μ0 + armTapeSum d n ω iStar s) / (lam0 + (s : ℝ)) - μ1 = _
    field_simp [ne_of_gt hden_pos]
    ring
  have hlt1 : (lam0 * (μ0 - μ1) + (armTapeSum d n ω iStar s - (s : ℝ) * μ1)) / (lam0 + (s : ℝ)) +
      gittinsAlpha (postVar priorVar iStar s) h < -ε := by
    linarith [hω, hm_decomp]
  have hmul := mul_lt_mul_of_pos_left hlt1 (show 0 < (lam0 + (s : ℝ)) / √(s : ℝ) by positivity)
  have hcancel : (lam0 + (s : ℝ)) / √(s : ℝ) *
      ((lam0 * (μ0 - μ1) + (armTapeSum d n ω iStar s - (s : ℝ) * μ1)) / (lam0 + (s : ℝ))) =
      lam0 * (μ0 - μ1) / √(s : ℝ) + (armTapeSum d n ω iStar s - (s : ℝ) * μ1) / √(s : ℝ) := by
    field_simp [ne_of_gt hden_pos, ne_of_gt hsq_s]
  rw [mul_add, hcancel] at hmul
  linarith

-- Regime 0 (s = 0) bound for Event A.
lemma eventA_regime0_bound {d n : ℕ} (priorMean priorVar μ : Fin d → ℝ)
    (hv : ∀ j, 0 < priorVar j) (iStar : Fin d) {ε : ℝ} (hε : 0 < ε) :
    let v0 := priorVar iStar
    let z0 := max (√6) (max 0 (μ iStar - priorMean iStar) / √v0)
    let σ1 := (√(v0⁻¹ + 1))⁻¹
    let H0 := ⌈1 + 2 * √(2 * π) * z0 ^ 3 / σ1 ^ 3 * Real.exp (z0 ^ 2 / (2 * σ1 ^ 2))⌉₊
    ∑ h ∈ Finset.Icc 1 n, (tapeMeasure d n μ).real
      {ω | postMean priorMean priorVar ω iStar 0 + gittinsAlpha (postVar priorVar iStar 0) h <
        μ iStar - ε} ≤ (H0 : ℝ) := by
  intro v0 z0 σ1 H0
  have hv0_pos : 0 < v0 := hv iStar
  have hlam0_pos : 0 < priorPrec priorVar iStar := priorPrec_pos hv iStar
  have hz0_ge : √6 ≤ z0 := le_max_left _ _
  let P0 : ℕ → ℝ := fun h => (tapeMeasure d n μ).real
    {ω | postMean priorMean priorVar ω iStar 0 + gittinsAlpha (postVar priorVar iStar 0) h <
      μ iStar - ε}
  change ∑ h ∈ Finset.Icc 1 n, P0 h ≤ (H0 : ℝ)
  have hzero : ∀ h ∈ Finset.Icc 1 n, H0 ≤ h → P0 h = 0 := by
    intro h _ hh
    have hh_ge : 1 + 2 * √(2 * π) * z0 ^ 3 / σ1 ^ 3 * Real.exp (z0 ^ 2 / (2 * σ1 ^ 2)) ≤ (h : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.2 hh)
    have hα := gittinsAlpha_ge_of_large_h hv0_pos hz0_ge hh_ge
    have hpost0 : postVar priorVar iStar 0 = v0 := by
      unfold postVar priorPrec
      simp [v0]
    have hα_ge : μ iStar - priorMean iStar ≤ gittinsAlpha (postVar priorVar iStar 0) h := by
      rw [hpost0]
      have h1 : max 0 (μ iStar - priorMean iStar) / √v0 ≤ z0 := le_max_right _ _
      have h2 : max 0 (μ iStar - priorMean iStar) ≤ z0 * √v0 :=
        (div_le_iff₀ (Real.sqrt_pos.2 hv0_pos)).1 h1
      exact le_trans (le_max_right 0 (μ iStar - priorMean iStar)) (le_trans h2 hα)
    have hempty : {ω : TapeSpace d n |
        postMean priorMean priorVar ω iStar 0 + gittinsAlpha (postVar priorVar iStar 0) h <
          μ iStar - ε} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hm0 : postMean priorMean priorVar ω iStar 0 = priorMean iStar := by
        unfold postMean postMeanFromSum armTapeSum
        simp only [Nat.cast_zero, add_zero, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
        field_simp [ne_of_gt hlam0_pos]
      rw [hm0]
      linarith
    simp [P0, hempty]
  have hsplit : ∑ h ∈ Finset.Icc 1 n, P0 h =
      (∑ h ∈ (Finset.Icc 1 n).filter (fun h => h < H0), P0 h) +
      (∑ h ∈ (Finset.Icc 1 n).filter (fun h => ¬ h < H0), P0 h) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have h2 : ∑ h ∈ (Finset.Icc 1 n).filter (fun h => ¬ h < H0), P0 h = 0 := by
    refine Finset.sum_eq_zero (fun h hh => ?_)
    rw [Finset.mem_filter] at hh
    exact hzero h hh.1 (not_lt.1 hh.2)
  rw [h2, add_zero]
  calc ∑ h ∈ (Finset.Icc 1 n).filter (fun h => h < H0), P0 h
      ≤ ∑ _h ∈ (Finset.Icc 1 n).filter (fun h => h < H0), (1 : ℝ) :=
        Finset.sum_le_sum (fun _ _ => measureReal_le_one _)
    _ = (((Finset.Icc 1 n).filter (fun h => h < H0)).card : ℝ) := by simp
    _ ≤ ((Finset.range H0).card : ℝ) := by
        refine Nat.cast_le.2 (Finset.card_le_card (fun h hh => ?_))
        simp only [Finset.mem_filter, Finset.mem_range] at hh ⊢
        exact hh.2
    _ = (H0 : ℝ) := by simp

noncomputable def regime1PerArmBound {d : ℕ} (priorMean priorVar μ : Fin d → ℝ)
    (iStar : Fin d) (s : ℕ) : ℝ :=
  let lam0 := priorPrec priorVar iStar
  let δs := lam0 / (s : ℝ)
  let Bs := lam0 * |priorMean iStar - μ iStar| / √(s : ℝ)
  let Us := max 18 (max ((32 * (1 + δs) / δs) ^ 2) (32 * Bs ^ 2 * (1 + δs) / δs ^ 2))
  let Xs := Real.exp Us
  Xs * (lam0 + (s : ℝ)) + 1 + 2 * (lam0 + (s : ℝ)) / δs * Xs ^ (-(δs / 2))

-- Regime 1 single-s bound for 1 <= s < n.
lemma eventA_regime1_single_bound {d n : ℕ} (priorMean priorVar μ : Fin d → ℝ)
    (hv : ∀ j, 0 < priorVar j) (iStar : Fin d) {ε : ℝ} (hε : 0 < ε)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n) :
    ∑ h ∈ Finset.Icc 1 (n - s), (tapeMeasure d n μ).real
      {ω | postMean priorMean priorVar ω iStar s + gittinsAlpha (postVar priorVar iStar s) h <
        μ iStar - ε} ≤ regime1PerArmBound priorMean priorVar μ iStar s := by
  set lam0 : ℝ := priorPrec priorVar iStar
  set μ1 : ℝ := μ iStar
  set μ0 : ℝ := priorMean iStar
  have hlam0_pos : 0 < lam0 := priorPrec_pos hv iStar
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs1
  have hden_pos : 0 < lam0 + (s : ℝ) := by positivity
  set δs : ℝ := lam0 / (s : ℝ)
  set Bs : ℝ := lam0 * |μ0 - μ1| / √(s : ℝ)
  set Us : ℝ := max 18 (max ((32 * (1 + δs) / δs) ^ 2) (32 * Bs ^ 2 * (1 + δs) / δs ^ 2))
  set Xs : ℝ := Real.exp Us
  set hs : ℕ := ⌈Xs * (lam0 + (s : ℝ))⌉₊
  have hδs_pos : 0 < δs := by positivity
  have hUs_ge18 : 18 ≤ Us := le_max_left _ _
  have hXs_ge : Real.exp 18 ≤ Xs := Real.exp_le_exp.2 hUs_ge18
  have hXs_ge1 : 1 ≤ Xs := le_trans (Real.one_le_exp (by norm_num)) hXs_ge
  have hXs_pos : 0 < Xs := lt_of_lt_of_le zero_lt_one hXs_ge1
  have hhs_ge1 : 1 ≤ hs := Nat.ceil_pos.2 (by positivity)
  let Ps : ℕ → ℝ := fun h => (tapeMeasure d n μ).real
    {ω | postMean priorMean priorVar ω iStar s + gittinsAlpha (postVar priorVar iStar s) h < μ1 - ε}
  change ∑ h ∈ Finset.Icc 1 (n - s), Ps h ≤ regime1PerArmBound priorMean priorVar μ iStar s
  have htail1 : ∀ h : ℕ, hs ≤ h → h ≤ n - s →
      Ps h ≤ ((h : ℝ) * (lam0 + (s : ℝ))⁻¹) ^ (-(1 + δs / 2)) := by
    intro h hhs _
    have hh1 : 1 ≤ h := le_trans hhs_ge1 hhs
    set xh : ℝ := (h : ℝ) * (lam0 + (s : ℝ))⁻¹
    have hxh_ge_Xs : Xs ≤ xh := by
      have h1 : Xs * (lam0 + (s : ℝ)) ≤ (h : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.2 hhs)
      calc Xs = Xs * (lam0 + (s : ℝ)) * (lam0 + (s : ℝ))⁻¹ := by field_simp [ne_of_gt hden_pos]
        _ ≤ (h : ℝ) * (lam0 + (s : ℝ))⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hxh_ge_exp18 : Real.exp 18 ≤ xh := le_trans hXs_ge hxh_ge_Xs
    have hxh_pos : 0 < xh := lt_of_lt_of_le hXs_pos hxh_ge_Xs
    set u : ℝ := Real.log xh
    have hu_ge_Us : Us ≤ u := (Real.le_log_iff_exp_le hxh_pos).2 hxh_ge_Xs
    have hu_ge18 : 18 ≤ u := le_trans hUs_ge18 hu_ge_Us
    have hu_pos : 0 < u := by linarith
    have hv_pos : 0 < postVar priorVar iStar s := postVar_pos hv iStar s
    have hv_le1 : postVar priorVar iStar s ≤ 1 := postVar_le_one_of_pos hv iStar hs1
    have hvh_eq : postVar priorVar iStar s * (h : ℝ) = xh := by unfold postVar; ring
    have hlb := (gittinsAlpha_uniform_lb hv_pos hv_le1 hh1 (by rwa [hvh_eq])).2
    rw [hvh_eq] at hlb
    have hsqrt_u_ge : 32 * (1 + δs) / δs ≤ √u := by
      have h1 : (32 * (1 + δs) / δs) ^ 2 ≤ Us := le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 : (32 * (1 + δs) / δs) ^ 2 ≤ u := le_trans h1 hu_ge_Us
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * (1 + δs) / δs)]
      exact Real.sqrt_le_sqrt h2
    have h511 : 5 * Real.log u + 11 ≤ δs / (2 * (1 + δs)) * u := by
      have hlog_sq : Real.log u ≤ √u := log_le_sqrt hu_pos
      have h1_le_sq : 1 ≤ √u := by rw [Real.le_sqrt zero_le_one hu_pos.le]; linarith
      have h16 : 5 * Real.log u + 11 ≤ 16 * √u := by linarith
      have hsq_mul : 16 * √u ≤ δs / (2 * (1 + δs)) * u := by
        have h1 : 16 ≤ δs / (2 * (1 + δs)) * √u := by
          have := mul_le_mul_of_nonneg_left hsqrt_u_ge (show 0 ≤ δs / (2 * (1 + δs)) by positivity)
          have hcancel : δs / (2 * (1 + δs)) * (32 * (1 + δs) / δs) = 16 := by
            field_simp [ne_of_gt hδs_pos, show 1 + δs ≠ 0 by positivity]; ring
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg u)
        rwa [mul_assoc, Real.mul_self_sqrt hu_pos.le] at h2
      linarith
    have hbeta_lb : √(2 * (1 + 3 * δs / 4) * u) ≤
        √(1 + δs) * (gittinsAlpha (postVar priorVar iStar s) h / √(postVar priorVar iStar s)) := by
      have hinner : 2 * (1 - δs / (4 * (1 + δs))) * u ≤ 2 * u - 5 * Real.log u - 11 := by
        have heq : 2 * (1 - δs / (4 * (1 + δs))) * u = 2 * u - δs / (2 * (1 + δs)) * u := by
          field_simp [show 1 + δs ≠ 0 by positivity]; ring
        linarith
      have hprod_eq : (1 + δs) * (2 * (1 - δs / (4 * (1 + δs))) * u) = 2 * (1 + 3 * δs / 4) * u := by
        field_simp [show 1 + δs ≠ 0 by positivity]; ring
      calc √(2 * (1 + 3 * δs / 4) * u)
          = √((1 + δs) * (2 * (1 - δs / (4 * (1 + δs))) * u)) := by rw [hprod_eq]
        _ = √(1 + δs) * √(2 * (1 - δs / (4 * (1 + δs))) * u) := Real.sqrt_mul (by positivity) _
        _ ≤ √(1 + δs) * √(2 * u - 5 * Real.log u - 11) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner) (Real.sqrt_nonneg _)
        _ ≤ √(1 + δs) * (gittinsAlpha (postVar priorVar iStar s) h / √(postVar priorVar iStar s)) :=
            mul_le_mul_of_nonneg_left hlb (Real.sqrt_nonneg _)
    have hdiff_ge_Bs : Bs ≤ √(2 * (1 + 3 * δs / 4) * u) - √(2 * (1 + δs / 2) * u) := by
      set A : ℝ := 2 * (1 + 3 * δs / 4) * u
      set B : ℝ := 2 * (1 + δs / 2) * u
      have hA_pos : 0 < A := by positivity
      have hB_pos : 0 < B := by positivity
      have hBA : B ≤ A := by simp only [A, B]; nlinarith only [hδs_pos, hu_pos]
      have hsqB_le : √B ≤ √A := Real.sqrt_le_sqrt hBA
      have hdiff_id : (√A - √B) * (√A + √B) = A - B := by
        nlinarith only [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_pos.le]
      have hA_le_2 : A ≤ 2 * (1 + δs) * u := by simp only [A]; nlinarith only [hδs_pos, hu_pos]
      have hsqA_le : √A ≤ √(2 * (1 + δs) * u) := Real.sqrt_le_sqrt hA_le_2
      have hBs_le : Bs ≤ δs * √u / (4 * √(2 * (1 + δs))) := by
        have h1 : 32 * Bs ^ 2 * (1 + δs) / δs ^ 2 ≤ Us :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have h2 : 32 * Bs ^ 2 * (1 + δs) / δs ^ 2 ≤ u := le_trans h1 hu_ge_Us
        have h3 : 32 * Bs ^ 2 * (1 + δs) ≤ δs ^ 2 * u := by
          linarith [(div_le_iff₀ (sq_pos_of_pos hδs_pos)).1 h2]
        have h4 : Bs ^ 2 ≤ (δs * √u / (4 * √(2 * (1 + δs)))) ^ 2 := by
          have hrhs_sq : (δs * √u / (4 * √(2 * (1 + δs)))) ^ 2 = δs ^ 2 * u / (32 * (1 + δs)) := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hu_pos.le, Real.sq_sqrt (by positivity)]
            ring
          rw [hrhs_sq, le_div_iff₀ (by positivity)]
          linarith
        have h5 : √(Bs ^ 2) ≤ √((δs * √u / (4 * √(2 * (1 + δs)))) ^ 2) := Real.sqrt_le_sqrt h4
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h5
      have hden_le : √A + √B ≤ 2 * √(2 * (1 + δs) * u) := by linarith
      have hAB_eq : A - B = δs / 2 * u := by simp only [A, B]; ring
      have hfrac : δs * √u / (4 * √(2 * (1 + δs))) ≤ (A - B) / (2 * √(2 * (1 + δs) * u)) := by
        rw [hAB_eq, Real.sqrt_mul (by positivity : 0 ≤ 2 * (1 + δs))]
        have hsq_u : √u * √u = u := Real.mul_self_sqrt hu_pos.le
        have hsq1 : √(2 * (1 + δs)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
        have hsqu : √u ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hu_pos)
        apply le_of_eq
        field_simp [hsq1, hsqu]
        nlinarith only [hsq_u]
      have hstep : (A - B) / (2 * √(2 * (1 + δs) * u)) ≤ √A - √B := by
        rw [div_le_iff₀ (by positivity)]
        have hnn : 0 ≤ √A - √B := sub_nonneg.2 hsqB_le
        have h1 : (√A - √B) * (√A + √B) ≤ (√A - √B) * (2 * √(2 * (1 + δs) * u)) :=
          mul_le_mul_of_nonneg_left hden_le hnn
        linarith [hdiff_id]
      linarith
    have hthresh : √(2 * (1 + δs / 2) * u) ≤
        √(1 + δs) * (gittinsAlpha (postVar priorVar iStar s) h / √(postVar priorVar iStar s)) +
        (lam0 + (s : ℝ)) / √(s : ℝ) * ε + lam0 * (μ0 - μ1) / √(s : ℝ) := by
      have hbias_ge : -Bs ≤ lam0 * (μ0 - μ1) / √(s : ℝ) := by
        have h1 : -|μ0 - μ1| ≤ μ0 - μ1 := neg_abs_le _
        have h2 : -(lam0 * |μ0 - μ1|) ≤ lam0 * (μ0 - μ1) := by nlinarith only [hlam0_pos, h1]
        have h3 := div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg (s : ℝ))
        have heq : -(lam0 * |μ0 - μ1|) / √(s : ℝ) = -Bs := by simp only [Bs]; ring
        linarith
      have hε_nn : 0 ≤ (lam0 + (s : ℝ)) / √(s : ℝ) * ε := by positivity
      linarith [hbeta_lb, hdiff_ge_Bs, hbias_ge, hε_nn]
    have hsub_ev : {ω : TapeSpace d n |
        postMean priorMean priorVar ω iStar s + gittinsAlpha (postVar priorVar iStar s) h < μ1 - ε} ⊆
        {ω : TapeSpace d n |
          √(2 * (1 + δs / 2) * u) < -((armTapeSum d n ω iStar s - (s : ℝ) * μ1) / √(s : ℝ))} := by
      intro ω hω
      have h1 := eventA_rewrite_subset (n := n) priorMean priorVar μ hv iStar ε hs1 hω
      dsimp only [Set.mem_setOf_eq] at h1 ⊢
      linarith
    have hch := gaussian_chernoff_gt (map_stdArmSum_neg μ iStar hs1 (le_of_lt hsn))
      (Real.sqrt_nonneg (2 * (1 + δs / 2) * u))
    have hexp_eq : Real.exp (-(√(2 * (1 + δs / 2) * u) ^ 2) / 2) = xh ^ (-(1 + δs / 2)) := by
      rw [Real.sq_sqrt (by positivity), Real.rpow_def_of_pos hxh_pos]
      congr 1; ring
    rw [hexp_eq] at hch
    exact (measureReal_mono hsub_ev).trans hch
  have hsplit : ∑ h ∈ Finset.Icc 1 (n - s), Ps h =
      (∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => h < hs), Ps h) +
      (∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => ¬ h < hs), Ps h) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hpart1 : ∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => h < hs), Ps h ≤
      Xs * (lam0 + (s : ℝ)) := by
    have hhs_sub1 : ((hs - 1 : ℕ) : ℝ) ≤ Xs * (lam0 + (s : ℝ)) := by
      have h1 : (hs : ℝ) < Xs * (lam0 + (s : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : ((hs - 1 : ℕ) : ℝ) = (hs : ℝ) - 1 := by simpa using Nat.cast_sub hhs_ge1
      linarith
    calc ∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => h < hs), Ps h
        ≤ ∑ _h ∈ (Finset.Icc 1 (n - s)).filter (fun h => h < hs), (1 : ℝ) :=
          Finset.sum_le_sum (fun _ _ => measureReal_le_one _)
      _ = (((Finset.Icc 1 (n - s)).filter (fun h => h < hs)).card : ℝ) := by simp
      _ ≤ ((Finset.Ico 1 hs).card : ℝ) := by
          refine Nat.cast_le.2 (Finset.card_le_card (fun h hh => ?_))
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hh ⊢
          exact ⟨hh.1.1, hh.2⟩
      _ = ((hs - 1 : ℕ) : ℝ) := by rw [Nat.card_Ico]
      _ ≤ Xs * (lam0 + (s : ℝ)) := hhs_sub1
  have hpart2 : ∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => ¬ h < hs), Ps h ≤
      1 + 2 * (lam0 + (s : ℝ)) / δs * Xs ^ (-(δs / 2)) := by
    have hsub_ico : (Finset.Icc 1 (n - s)).filter (fun h => ¬ h < hs) ⊆
        Finset.Ico hs (n - s + 1) := by
      intro h hh
      simp only [Finset.mem_filter, Finset.mem_Icc, not_lt, Finset.mem_Ico] at hh ⊢
      exact ⟨hh.2, by omega⟩
    have hsum_le : ∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => ¬ h < hs), Ps h ≤
        ∑ h ∈ Finset.Ico hs (n - s + 1), ((h : ℝ) * (lam0 + (s : ℝ))⁻¹) ^ (-(1 + δs / 2)) := by
      calc ∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => ¬ h < hs), Ps h
          ≤ ∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => ¬ h < hs),
              ((h : ℝ) * (lam0 + (s : ℝ))⁻¹) ^ (-(1 + δs / 2)) := by
            refine Finset.sum_le_sum (fun h hh => ?_)
            simp only [Finset.mem_filter, Finset.mem_Icc, not_lt] at hh
            exact htail1 h hh.2 hh.1.2
        _ ≤ ∑ h ∈ Finset.Ico hs (n - s + 1), ((h : ℝ) * (lam0 + (s : ℝ))⁻¹) ^ (-(1 + δs / 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_ico
              (fun _ _ _ => Real.rpow_nonneg (by positivity) _)
    have hX_le : Xs ≤ (hs : ℝ) * (lam0 + (s : ℝ))⁻¹ := by
      have h1 : Xs * (lam0 + (s : ℝ)) ≤ (hs : ℝ) := Nat.le_ceil _
      calc Xs = Xs * (lam0 + (s : ℝ)) * (lam0 + (s : ℝ))⁻¹ := by field_simp [ne_of_gt hden_pos]
        _ ≤ (hs : ℝ) * (lam0 + (s : ℝ))⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-(1 + δs / 2))) (Set.Ici Xs) := fun x hx y _ hxy =>
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hXs_pos hx) hxy (by linarith)
    have hint_step := antitone_step_sum_le_integral (inv_pos.2 hden_pos) hX_le
      (fun x hx => Real.rpow_nonneg (lt_of_lt_of_le hXs_pos hx).le _) hanti
      (integrableOn_Ioi_rpow_neg_one_add (by positivity : 0 < δs / 2) hXs_pos)
      (M := n - s + 1)
    rw [inv_inv, integral_Ioi_rpow_neg_one_add (by positivity : 0 < δs / 2) hXs_pos] at hint_step
    have hXs_rpow_le1 : Xs ^ (-(1 + δs / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hXs_ge1 (by linarith)
    have hcoeff_eq : (lam0 + (s : ℝ)) * (Xs ^ (-(δs / 2)) / (δs / 2)) =
        2 * (lam0 + (s : ℝ)) / δs * Xs ^ (-(δs / 2)) := by ring
    linarith
  unfold regime1PerArmBound
  linarith

-- Regime 2 single-s bound for S0 <= s < n.
lemma eventA_regime2_single_bound {d n : ℕ} (priorMean priorVar μ : Fin d → ℝ)
    (hv : ∀ j, 0 < priorVar j) (iStar : Fin d) {ε : ℝ} (hε : 0 < ε)
    {s : ℕ} (hsS0 : ⌈2 * priorPrec priorVar iStar * |priorMean iStar - μ iStar| / ε⌉₊ + 1 ≤ s)
    (hsn : s < n) :
    let lam0 := priorPrec priorVar iStar
    let r := Real.exp (-(ε ^ 2 / 8))
    let a := ε / (2 * √2)
    ∑ h ∈ Finset.Icc 1 (n - s), (tapeMeasure d n μ).real
      {ω | postMean priorMean priorVar ω iStar s + gittinsAlpha (postVar priorVar iStar s) h <
        μ iStar - ε} ≤
      (Real.exp 18 * (lam0 + (s : ℝ)) +
        Real.exp (11 / 2) * (1 + (lam0 + (s : ℝ)) * (1440 / a ^ 7))) * r ^ s := by
  intro lam0 r a
  set μ1 : ℝ := μ iStar
  set μ0 : ℝ := priorMean iStar
  have hlam0_pos : 0 < lam0 := priorPrec_pos hv iStar
  have hs1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs1
  have hden_pos : 0 < lam0 + (s : ℝ) := by positivity
  have hr_pos : 0 < r := Real.exp_pos _
  have ha_pos : 0 < a := by positivity
  have hs_ge : 2 * lam0 * |μ0 - μ1| / ε ≤ (s : ℝ) := by
    have h1 : 2 * lam0 * |μ0 - μ1| / ε ≤ (⌈2 * lam0 * |μ0 - μ1| / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * lam0 * |μ0 - μ1| / ε⌉₊ : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast (by dsimp only [lam0, μ0, μ1] at *; omega : ⌈2 * lam0 * |μ0 - μ1| / ε⌉₊ ≤ s)
    linarith
  have hmargin : ε / 2 * √(s : ℝ) ≤ (lam0 + (s : ℝ)) / √(s : ℝ) * ε + lam0 * (μ0 - μ1) / √(s : ℝ) := by
    have hbias : lam0 * |μ0 - μ1| / √(s : ℝ) ≤ ε / 2 * √(s : ℝ) := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hs_pos), mul_assoc, Real.mul_self_sqrt hs_pos.le]
      have h1 := (div_le_iff₀ hε).1 hs_ge
      linarith
    have hneg_abs : -|μ0 - μ1| ≤ μ0 - μ1 := neg_abs_le _
    have h1 : -(lam0 * |μ0 - μ1| / √(s : ℝ)) ≤ lam0 * (μ0 - μ1) / √(s : ℝ) := by
      have hmul : -(lam0 * |μ0 - μ1|) ≤ lam0 * (μ0 - μ1) := by nlinarith only [hlam0_pos, hneg_abs]
      have hdiv := div_le_div_of_nonneg_right hmul (Real.sqrt_nonneg (s : ℝ))
      linarith [show -(lam0 * |μ0 - μ1|) / √(s : ℝ) = -(lam0 * |μ0 - μ1| / √(s : ℝ)) by ring]
    have h2 : ε * √(s : ℝ) ≤ (lam0 + (s : ℝ)) / √(s : ℝ) * ε := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hs_pos), mul_assoc, Real.mul_self_sqrt hs_pos.le]
      have : 0 ≤ lam0 * ε := by positivity
      linarith
    linarith
  have hbeta_ge1 : 1 ≤ √(1 + lam0 / (s : ℝ)) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    have : 0 ≤ lam0 / (s : ℝ) := by positivity
    linarith
  set h0s : ℕ := ⌈Real.exp 18 * (lam0 + (s : ℝ))⌉₊
  have hh0s_ge1 : 1 ≤ h0s := Nat.ceil_pos.2 (by positivity)
  let Ps : ℕ → ℝ := fun h => (tapeMeasure d n μ).real
    {ω | postMean priorMean priorVar ω iStar s + gittinsAlpha (postVar priorVar iStar s) h < μ1 - ε}
  change ∑ h ∈ Finset.Icc 1 (n - s), Ps h ≤ _
  have hRange1 : ∀ h : ℕ, 1 ≤ h → Ps h ≤ r ^ s := by
    intro h hh1
    have hsub_ev : {ω : TapeSpace d n |
        postMean priorMean priorVar ω iStar s + gittinsAlpha (postVar priorVar iStar s) h < μ1 - ε} ⊆
        {ω : TapeSpace d n |
          ε / 2 * √(s : ℝ) < -((armTapeSum d n ω iStar s - (s : ℝ) * μ1) / √(s : ℝ))} := by
      intro ω hω
      have h1 := eventA_rewrite_subset (n := n) priorMean priorVar μ hv iStar ε hs1 hω
      dsimp only [Set.mem_setOf_eq] at h1 ⊢
      have hα_nn : 0 ≤ gittinsAlpha (postVar priorVar iStar s) h := gittinsAlpha_nonneg _ hh1
      have hterm_nn : 0 ≤ √(1 + lam0 / (s : ℝ)) *
          (gittinsAlpha (postVar priorVar iStar s) h / √(postVar priorVar iStar s)) :=
        mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hα_nn (Real.sqrt_nonneg _))
      linarith
    have hch := gaussian_chernoff_gt (map_stdArmSum_neg μ iStar hs1 (le_of_lt hsn))
      (by positivity : 0 ≤ ε / 2 * √(s : ℝ))
    have hexp_eq : -((ε / 2 * √(s : ℝ)) ^ 2) / 2 = (s : ℝ) * -(ε ^ 2 / 8) := by
      rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring
    rw [hexp_eq, Real.exp_nat_mul] at hch
    exact (measureReal_mono hsub_ev).trans hch
  have hRange2 : ∀ h : ℕ, h0s ≤ h → h ≤ n - s →
      Ps h ≤ Real.exp (11 / 2) * r ^ s * regime2Integrand a ((h : ℝ) * (lam0 + (s : ℝ))⁻¹) := by
    intro h hh0 _
    have hh1 : 1 ≤ h := le_trans hh0s_ge1 hh0
    set xh : ℝ := (h : ℝ) * (lam0 + (s : ℝ))⁻¹
    have hxh_ge : Real.exp 18 ≤ xh := by
      have h1 : Real.exp 18 * (lam0 + (s : ℝ)) ≤ (h : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.2 hh0)
      calc Real.exp 18 = Real.exp 18 * (lam0 + (s : ℝ)) * (lam0 + (s : ℝ))⁻¹ := by
            field_simp [ne_of_gt hden_pos]
        _ ≤ (h : ℝ) * (lam0 + (s : ℝ))⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hxh_pos : 0 < xh := lt_of_lt_of_le (Real.exp_pos 18) hxh_ge
    have hlog_ge18 : 18 ≤ Real.log xh := (Real.le_log_iff_exp_le hxh_pos).2 hxh_ge
    have hlog_pos : 0 < Real.log xh := by linarith
    have hv_pos : 0 < postVar priorVar iStar s := postVar_pos hv iStar s
    have hv_le1 : postVar priorVar iStar s ≤ 1 := postVar_le_one_of_pos hv iStar hs1
    have hvh_eq : postVar priorVar iStar s * (h : ℝ) = xh := by unfold postVar; ring
    have ⟨hlb1, hlb2⟩ := gittinsAlpha_uniform_lb hv_pos hv_le1 hh1 (by rwa [hvh_eq])
    rw [hvh_eq] at hlb1 hlb2
    set w : ℝ := √(2 * Real.log xh - 5 * Real.log (Real.log xh) - 11)
    set y : ℝ := w + ε / 2 * √(s : ℝ)
    have hw_ge : √(Real.log xh / 2) ≤ w := hlb1
    have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
    have hy_nn : 0 ≤ y := by positivity
    have hw_sq : w ^ 2 = 2 * Real.log xh - 5 * Real.log (Real.log xh) - 11 := by
      have hpos_in : 0 ≤ 2 * Real.log xh - 5 * Real.log (Real.log xh) - 11 := by
        have h1 : √(Real.log xh / 2) ^ 2 ≤ w ^ 2 := by nlinarith only [hw_ge, Real.sqrt_nonneg (Real.log xh / 2)]
        by_contra hneg
        push_neg at hneg
        have hw0 : w = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
        rw [hw0, Real.sq_sqrt (by positivity)] at h1
        linarith
      exact Real.sq_sqrt hpos_in
    have hsub_ev : {ω : TapeSpace d n |
        postMean priorMean priorVar ω iStar s + gittinsAlpha (postVar priorVar iStar s) h < μ1 - ε} ⊆
        {ω : TapeSpace d n | y < -((armTapeSum d n ω iStar s - (s : ℝ) * μ1) / √(s : ℝ))} := by
      intro ω hω
      have h1 := eventA_rewrite_subset (n := n) priorMean priorVar μ hv iStar ε hs1 hω
      dsimp only [Set.mem_setOf_eq] at h1 ⊢
      have hα_ge_w : w ≤ √(1 + lam0 / (s : ℝ)) *
          (gittinsAlpha (postVar priorVar iStar s) h / √(postVar priorVar iStar s)) := by
        have hnn : 0 ≤ gittinsAlpha (postVar priorVar iStar s) h / √(postVar priorVar iStar s) :=
          div_nonneg (gittinsAlpha_nonneg _ hh1) (Real.sqrt_nonneg _)
        calc w ≤ gittinsAlpha (postVar priorVar iStar s) h / √(postVar priorVar iStar s) := hlb2
          _ = 1 * (gittinsAlpha (postVar priorVar iStar s) h / √(postVar priorVar iStar s)) := (one_mul _).symm
          _ ≤ √(1 + lam0 / (s : ℝ)) *
              (gittinsAlpha (postVar priorVar iStar s) h / √(postVar priorVar iStar s)) :=
            mul_le_mul_of_nonneg_right hbeta_ge1 hnn
      dsimp only [y]
      linarith
    have hch := gaussian_chernoff_gt (map_stdArmSum_neg μ iStar hs1 (le_of_lt hsn)) hy_nn
    have hy_sq_lb : Real.log xh - ((5 : ℝ) / 2) * Real.log (Real.log xh) - 11 / 2 +
        a * √(Real.log xh) + (s : ℝ) * (ε ^ 2 / 8) ≤ y ^ 2 / 2 := by
      have hcross : a * √(Real.log xh) ≤ ε / 2 * √(s : ℝ) * w := by
        have h1_le_s : 1 ≤ √(s : ℝ) := by
          rw [Real.le_sqrt zero_le_one hs_pos.le]; exact_mod_cast hs1
        have ha_eq : a * √(Real.log xh) = ε / 2 * √(Real.log xh / 2) := by
          rw [Real.sqrt_div hlog_pos.le]; simp only [a]; ring
        rw [ha_eq]
        have hmul1 : √(Real.log xh / 2) ≤ √(s : ℝ) * w := by
          calc √(Real.log xh / 2) = 1 * √(Real.log xh / 2) := (one_mul _).symm
            _ ≤ √(s : ℝ) * w := mul_le_mul h1_le_s hw_ge (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have := mul_le_mul_of_nonneg_left hmul1 (show 0 ≤ ε / 2 by positivity)
        linarith [show ε / 2 * (√(s : ℝ) * w) = ε / 2 * √(s : ℝ) * w by ring]
      have hsq_s : (ε / 2 * √(s : ℝ)) ^ 2 / 2 = (s : ℝ) * (ε ^ 2 / 8) := by
        rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring
      have hexpand : y ^ 2 / 2 = w ^ 2 / 2 + ε / 2 * √(s : ℝ) * w + (ε / 2 * √(s : ℝ)) ^ 2 / 2 := by
        simp only [y]; ring
      linarith [hexpand, hw_sq, hcross, hsq_s]
    have hexp_le : Real.exp (-(y ^ 2) / 2) ≤
        Real.exp (11 / 2) * r ^ s * regime2Integrand a xh := by
      have h1 : -(y ^ 2) / 2 ≤
          -(Real.log xh - ((5 : ℝ) / 2) * Real.log (Real.log xh) - 11 / 2 +
            a * √(Real.log xh) + (s : ℝ) * (ε ^ 2 / 8)) := by linarith
      refine le_trans (Real.exp_le_exp.2 h1) ?_
      have hrhs_arg : -(Real.log xh - ((5 : ℝ) / 2) * Real.log (Real.log xh) - 11 / 2 +
          a * √(Real.log xh) + (s : ℝ) * (ε ^ 2 / 8)) =
          11 / 2 + (s : ℝ) * -(ε ^ 2 / 8) +
          (((5 : ℝ) / 2) * Real.log (Real.log xh) + (-Real.log xh) + (-a * √(Real.log xh))) := by
        ring
      rw [hrhs_arg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
        Real.exp_nat_mul]
      have hlog_inv : Real.exp (-Real.log xh) = xh⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hxh_pos]
      have hrpow : Real.exp (((5 : ℝ) / 2) * Real.log (Real.log xh)) =
          (Real.log xh) ^ ((5 : ℝ) / 2) := by
        rw [Real.rpow_def_of_pos hlog_pos, mul_comm]
      rw [hlog_inv, hrpow]
      apply le_of_eq
      simp only [regime2Integrand, r]
      ring
    exact le_trans ((measureReal_mono hsub_ev).trans hch) hexp_le
  have hsplit : ∑ h ∈ Finset.Icc 1 (n - s), Ps h =
      (∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => h < h0s), Ps h) +
      (∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => ¬ h < h0s), Ps h) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hp1 : ∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => h < h0s), Ps h ≤
      Real.exp 18 * (lam0 + (s : ℝ)) * r ^ s := by
    have hh0_sub1 : ((h0s - 1 : ℕ) : ℝ) ≤ Real.exp 18 * (lam0 + (s : ℝ)) := by
      have h1 : (h0s : ℝ) < Real.exp 18 * (lam0 + (s : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : ((h0s - 1 : ℕ) : ℝ) = (h0s : ℝ) - 1 := by simpa using Nat.cast_sub hh0s_ge1
      linarith
    calc ∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => h < h0s), Ps h
        ≤ ∑ _h ∈ (Finset.Icc 1 (n - s)).filter (fun h => h < h0s), r ^ s := by
          refine Finset.sum_le_sum (fun h hh => ?_)
          simp only [Finset.mem_filter, Finset.mem_Icc] at hh
          exact hRange1 h hh.1.1
      _ = (((Finset.Icc 1 (n - s)).filter (fun h => h < h0s)).card : ℝ) * r ^ s := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.Ico 1 h0s).card : ℝ) * r ^ s := by
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card (fun h hh => ?_)))
            (pow_nonneg hr_pos.le s)
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hh ⊢
          exact ⟨hh.1.1, hh.2⟩
      _ = ((h0s - 1 : ℕ) : ℝ) * r ^ s := by rw [Nat.card_Ico]
      _ ≤ Real.exp 18 * (lam0 + (s : ℝ)) * r ^ s :=
          mul_le_mul_of_nonneg_right hh0_sub1 (pow_nonneg hr_pos.le s)
  have hp2 : ∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => ¬ h < h0s), Ps h ≤
      Real.exp (11 / 2) * (1 + (lam0 + (s : ℝ)) * (1440 / a ^ 7)) * r ^ s := by
    have hsub_ico : (Finset.Icc 1 (n - s)).filter (fun h => ¬ h < h0s) ⊆
        Finset.Ico h0s (n - s + 1) := by
      intro h hh
      simp only [Finset.mem_filter, Finset.mem_Icc, not_lt, Finset.mem_Ico] at hh ⊢
      exact ⟨hh.2, by omega⟩
    have hX_le : Real.exp 18 ≤ (h0s : ℝ) * (lam0 + (s : ℝ))⁻¹ := by
      have h1 : Real.exp 18 * (lam0 + (s : ℝ)) ≤ (h0s : ℝ) := Nat.le_ceil _
      calc Real.exp 18 = Real.exp 18 * (lam0 + (s : ℝ)) * (lam0 + (s : ℝ))⁻¹ := by
            field_simp [ne_of_gt hden_pos]
        _ ≤ (h0s : ℝ) * (lam0 + (s : ℝ))⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hint_step := antitone_step_sum_le_integral (inv_pos.2 hden_pos) hX_le
      (fun x hx => by
        have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 18) hx
        have hlog : 0 < Real.log x := by linarith [(Real.le_log_iff_exp_le hxpos).2 hx]
        unfold regime2Integrand; positivity)
      (antitoneOn_regime2Integrand ha_pos)
      (integrableOn_regime2Integrand ha_pos) (M := n - s + 1)
    rw [inv_inv] at hint_step
    have hsum_f : ∑ h ∈ Finset.Ico h0s (n - s + 1), regime2Integrand a ((h : ℝ) * (lam0 + (s : ℝ))⁻¹) ≤
        1 + (lam0 + (s : ℝ)) * (1440 / a ^ 7) := by
      have h1 := regime2Integrand_exp18_le_one ha_pos
      have h2 := integral_regime2Integrand_le ha_pos
      have h3 := mul_le_mul_of_nonneg_left h2 hden_pos.le
      linarith
    calc ∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => ¬ h < h0s), Ps h
        ≤ ∑ h ∈ (Finset.Icc 1 (n - s)).filter (fun h => ¬ h < h0s),
            Real.exp (11 / 2) * r ^ s * regime2Integrand a ((h : ℝ) * (lam0 + (s : ℝ))⁻¹) := by
          refine Finset.sum_le_sum (fun h hh => ?_)
          simp only [Finset.mem_filter, Finset.mem_Icc, not_lt] at hh
          exact hRange2 h hh.2 hh.1.2
      _ ≤ ∑ h ∈ Finset.Ico h0s (n - s + 1),
            Real.exp (11 / 2) * r ^ s * regime2Integrand a ((h : ℝ) * (lam0 + (s : ℝ))⁻¹) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub_ico (fun h hh _ => ?_)
          have hxh_ge : Real.exp 18 ≤ (h : ℝ) * (lam0 + (s : ℝ))⁻¹ :=
            le_trans hX_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_Ico.1 hh).1) (by positivity))
          have hxh_pos : 0 < (h : ℝ) * (lam0 + (s : ℝ))⁻¹ := lt_of_lt_of_le (Real.exp_pos 18) hxh_ge
          have hlog : 0 < Real.log ((h : ℝ) * (lam0 + (s : ℝ))⁻¹) := by
            linarith [(Real.le_log_iff_exp_le hxh_pos).2 hxh_ge]
          unfold regime2Integrand; positivity
      _ = Real.exp (11 / 2) * r ^ s *
            ∑ h ∈ Finset.Ico h0s (n - s + 1), regime2Integrand a ((h : ℝ) * (lam0 + (s : ℝ))⁻¹) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (11 / 2) * r ^ s * (1 + (lam0 + (s : ℝ)) * (1440 / a ^ 7)) :=
          mul_le_mul_of_nonneg_left hsum_f (by positivity)
      _ = Real.exp (11 / 2) * (1 + (lam0 + (s : ℝ)) * (1440 / a ^ 7)) * r ^ s := by ring
  linarith

-- Lemma 6: Event A is bounded by a constant K independent of n.
lemma event_A_bound {d : ℕ} (hd : 0 < d) (priorMean priorVar μ : Fin d → ℝ)
    (hv : ∀ j, 0 < priorVar j) {iStar : Fin d} (hiStar : μ iStar = maxMean hd μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, eventA hd priorMean priorVar μ n iStar ε ≤ K := by
  set μ1 : ℝ := μ iStar
  set μ0 : ℝ := priorMean iStar
  set v0 : ℝ := priorVar iStar
  set lam0 : ℝ := priorPrec priorVar iStar
  have hv0_pos : 0 < v0 := hv iStar
  have hlam0_pos : 0 < lam0 := priorPrec_pos hv iStar
  have hμ1_eq : maxMean hd μ = μ1 := hiStar.symm
  set S0 : ℕ := ⌈2 * lam0 * |μ0 - μ1| / ε⌉₊ + 1
  set z0 : ℝ := max (√6) (max 0 (μ1 - μ0) / √v0)
  set σ1 : ℝ := (√(v0⁻¹ + 1))⁻¹
  set H0 : ℕ := ⌈1 + 2 * √(2 * π) * z0 ^ 3 / σ1 ^ 3 * Real.exp (z0 ^ 2 / (2 * σ1 ^ 2))⌉₊
  set K1 : ℝ := ∑ s ∈ Finset.Ico 1 S0, regime1PerArmBound priorMean priorVar μ iStar s
  set r : ℝ := Real.exp (-(ε ^ 2 / 8))
  set a : ℝ := ε / (2 * √2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
  have ha_pos : 0 < a := by positivity
  set K2 : ℝ := Real.exp (11 / 2) * (r / (1 - r)) +
    (Real.exp 18 + Real.exp (11 / 2) * (1440 / a ^ 7)) *
      (lam0 * (r / (1 - r)) + r / (1 - r) ^ 2)
  have hK1_nn : 0 ≤ K1 := by
    refine Finset.sum_nonneg (fun s hs => ?_)
    have hs1 : 1 ≤ s := (Finset.mem_Ico.1 hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs1
    unfold regime1PerArmBound
    positivity
  have hK2_nn : 0 ≤ K2 := by
    have h1r : 0 < 1 - r := sub_pos.2 hr_lt1
    positivity
  refine ⟨(H0 : ℝ) + K1 + K2, by positivity, fun n => ?_⟩
  refine le_trans (eventA_le_double_sum hd priorMean priorVar μ n iStar ε) ?_
  let P : ℕ → ℕ → ℝ := fun s h =>
    (tapeMeasure d n μ).real
      {ω | postMean priorMean priorVar ω iStar s + gittinsAlpha (postVar priorVar iStar s) h <
        μ1 - ε}
  rw [hμ1_eq]
  change ∑ s ∈ Finset.range n, ∑ h ∈ Finset.Icc 1 (n - s), P s h ≤ (H0 : ℝ) + K1 + K2
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ m =>
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]
    have h0_part : ∑ h ∈ Finset.Icc 1 (m + 1 - 0), P 0 h ≤ (H0 : ℝ) := by
      rw [Nat.sub_zero]
      exact eventA_regime0_bound (n := m + 1) priorMean priorVar μ hv iStar hε
    have hsplit_s : ∑ s ∈ Finset.Ico 1 (m + 1), ∑ h ∈ Finset.Icc 1 (m + 1 - s), P s h =
        (∑ s ∈ (Finset.Ico 1 (m + 1)).filter (fun s => s < S0),
          ∑ h ∈ Finset.Icc 1 (m + 1 - s), P s h) +
        (∑ s ∈ (Finset.Ico 1 (m + 1)).filter (fun s => ¬ s < S0),
          ∑ h ∈ Finset.Icc 1 (m + 1 - s), P s h) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h1_part : ∑ s ∈ (Finset.Ico 1 (m + 1)).filter (fun s => s < S0),
        ∑ h ∈ Finset.Icc 1 (m + 1 - s), P s h ≤ K1 := by
      have hsub : (Finset.Ico 1 (m + 1)).filter (fun s => s < S0) ⊆ Finset.Ico 1 S0 := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
        exact ⟨hs.1.1, hs.2⟩
      calc ∑ s ∈ (Finset.Ico 1 (m + 1)).filter (fun s => s < S0),
            ∑ h ∈ Finset.Icc 1 (m + 1 - s), P s h
          ≤ ∑ s ∈ (Finset.Ico 1 (m + 1)).filter (fun s => s < S0),
              regime1PerArmBound priorMean priorVar μ iStar s := by
            refine Finset.sum_le_sum (fun s hs => ?_)
            simp only [Finset.mem_filter, Finset.mem_Ico] at hs
            exact eventA_regime1_single_bound priorMean priorVar μ hv iStar hε hs.1.1 hs.1.2
        _ ≤ ∑ s ∈ Finset.Ico 1 S0, regime1PerArmBound priorMean priorVar μ iStar s := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s hs _ => ?_)
            have hs1 : 1 ≤ s := (Finset.mem_Ico.1 hs).1
            have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs1
            unfold regime1PerArmBound; positivity
    have h2_part : ∑ s ∈ (Finset.Ico 1 (m + 1)).filter (fun s => ¬ s < S0),
        ∑ h ∈ Finset.Icc 1 (m + 1 - s), P s h ≤ K2 := by
      have hsub : (Finset.Ico 1 (m + 1)).filter (fun s => ¬ s < S0) ⊆ Finset.Ico 1 (m + 1) :=
        Finset.filter_subset _ _
      set C0 : ℝ := Real.exp 18 + Real.exp (11 / 2) * (1440 / a ^ 7)
      have hC0_nn : 0 ≤ C0 := by positivity
      calc ∑ s ∈ (Finset.Ico 1 (m + 1)).filter (fun s => ¬ s < S0),
            ∑ h ∈ Finset.Icc 1 (m + 1 - s), P s h
          ≤ ∑ s ∈ (Finset.Ico 1 (m + 1)).filter (fun s => ¬ s < S0),
              (Real.exp (11 / 2) * r ^ s + C0 * lam0 * r ^ s + C0 * ((s : ℝ) * r ^ s)) := by
            refine Finset.sum_le_sum (fun s hs => ?_)
            simp only [Finset.mem_filter, Finset.mem_Ico, not_lt] at hs
            have hle := eventA_regime2_single_bound priorMean priorVar μ hv iStar hε hs.2 hs.1.2
            have heq : (Real.exp 18 * (lam0 + (s : ℝ)) +
                Real.exp (11 / 2) * (1 + (lam0 + (s : ℝ)) * (1440 / a ^ 7))) * r ^ s =
                Real.exp (11 / 2) * r ^ s + C0 * lam0 * r ^ s + C0 * ((s : ℝ) * r ^ s) := by
              simp only [C0]; ring
            linarith
        _ ≤ ∑ s ∈ Finset.Ico 1 (m + 1),
              (Real.exp (11 / 2) * r ^ s + C0 * lam0 * r ^ s + C0 * ((s : ℝ) * r ^ s)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => by positivity)
        _ = Real.exp (11 / 2) * (∑ s ∈ Finset.Ico 1 (m + 1), r ^ s) +
            C0 * lam0 * (∑ s ∈ Finset.Ico 1 (m + 1), r ^ s) +
            C0 * (∑ s ∈ Finset.Ico 1 (m + 1), (s : ℝ) * r ^ s) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ Real.exp (11 / 2) * (r / (1 - r)) + C0 * lam0 * (r / (1 - r)) +
            C0 * (r / (1 - r) ^ 2) := by
            have hg := sum_geom_Ico_one_le hr_pos.le hr_lt1 (m + 1)
            have hag : ∑ s ∈ Finset.Ico 1 (m + 1), (s : ℝ) * r ^ s ≤ r / (1 - r) ^ 2 := by
              have hsub_r : Finset.Ico 1 (m + 1) ⊆ Finset.range (m + 1) := fun s hs =>
                Finset.mem_range.2 (Finset.mem_Ico.1 hs).2
              exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_r (fun _ _ _ => by positivity))
                (sum_arith_geom_le hr_pos.le hr_lt1 (m + 1))
            have h1 := mul_le_mul_of_nonneg_left hg (Real.exp_pos (11 / 2)).le
            have h2 := mul_le_mul_of_nonneg_left hg (mul_nonneg hC0_nn hlam0_pos.le)
            have h3 := mul_le_mul_of_nonneg_left hag hC0_nn
            linarith
        _ = K2 := by simp only [K2, C0]; ring
    linarith [h0_part, hsplit_s, h1_part, h2_part]

-- ============================================================================
-- Section 4.4: Theorem 1 — Sharp Asymptotic Regret Upper Bound
-- ============================================================================

noncomputable def optimalRegretCoeff {d : ℕ} (hd : 0 < d) (μ : Fin d → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d => 0 < armGap hd μ i), 2 / armGap hd μ i

-- Theorem 1 (epsilon-form): For every eta > 0, eventually R_μ(n) / log n <= coeff + eta.
lemma regret_div_log_eventually_le {d : ℕ} (hd : 0 < d) {priorMean priorVar μ : Fin d → ℝ}
    (hv : ∀ j, 0 < priorVar j) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      expectedRegret hd priorMean priorVar μ n / Real.log (n : ℝ) ≤
        optimalRegretCoeff hd μ + η := by
  set S := Finset.univ.filter (fun i : Fin d => 0 < armGap hd μ i)
  by_cases hS : S = ∅
  · filter_upwards [Ici_mem_atTop 2] with n _hn
    have hR0 : expectedRegret hd priorMean priorVar μ n = 0 := by
      rw [expectedRegret_eq_sum_suboptimal]
      change ∑ i ∈ S, _ = 0
      rw [hS, Finset.sum_empty]
    have hC0 : optimalRegretCoeff hd μ = 0 := by
      unfold optimalRegretCoeff
      change ∑ i ∈ S, _ = 0
      rw [hS, Finset.sum_empty]
    rw [hR0, hC0, zero_div]
    linarith
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
    obtain ⟨iStar, hiStar⟩ := exists_optimal_arm hd μ
    -- Choose ε > 0 small enough that 2*ε < Δ_i for all i ∈ S and
    -- ∑_{i ∈ S} (2*Δ_i/(Δ_i - 2*ε)^2 - 2/Δ_i) <= η / 2.
    set Δmin : ℝ := (S.image (armGap hd μ)).min' (hSne.image _)
    have hΔmin_pos : 0 < Δmin := by
      rcases Finset.mem_image.1 (Finset.min'_mem (S.image (armGap hd μ)) (hSne.image _)) with ⟨i, hi, heq⟩
      dsimp only [Δmin]
      rw [← heq]
      exact (Finset.mem_filter.1 hi).2
    have hΔ_ge : ∀ i ∈ S, Δmin ≤ armGap hd μ i := fun i hi =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
    -- Choose ε = min (Δmin / 4) (η * Δmin^2 / (64 * d)).
    set ε : ℝ := min (Δmin / 4) (η * Δmin ^ 2 / (64 * (d : ℝ)))
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_le_quarter : ε ≤ Δmin / 4 := min_le_left _ _
    have hε_le_eta : ε ≤ η * Δmin ^ 2 / (64 * (d : ℝ)) := min_le_right _ _
    have h2ε_lt : ∀ i ∈ S, 2 * ε < armGap hd μ i := fun i hi => by
      have := hΔ_ge i hi; linarith
    -- Show ∑_{i ∈ S} 2 * Δ_i / (Δ_i - 2*ε)^2 <= optimalRegretCoeff + η / 2.
    have hcoeff_le : ∑ i ∈ S, 2 * armGap hd μ i / (armGap hd μ i - 2 * ε) ^ 2 ≤
        optimalRegretCoeff hd μ + η / 2 := by
      have hterm : ∀ i ∈ S,
          2 * armGap hd μ i / (armGap hd μ i - 2 * ε) ^ 2 - 2 / armGap hd μ i ≤
          η / (2 * (d : ℝ)) := by
        intro i hi
        have hΔ : Δmin ≤ armGap hd μ i := hΔ_ge i hi
        have hΔ_pos : 0 < armGap hd μ i := lt_of_lt_of_le hΔmin_pos hΔ
        have hsub_ge : armGap hd μ i / 2 ≤ armGap hd μ i - 2 * ε := by linarith
        have hsub_pos : 0 < armGap hd μ i - 2 * ε := by linarith
        have hdiff : 2 * armGap hd μ i / (armGap hd μ i - 2 * ε) ^ 2 - 2 / armGap hd μ i =
            8 * ε * (armGap hd μ i - ε) / (armGap hd μ i * (armGap hd μ i - 2 * ε) ^ 2) := by
          field_simp [ne_of_gt hΔ_pos, ne_of_gt hsub_pos]
          ring
        rw [hdiff]
        have hnum_le : 8 * ε * (armGap hd μ i - ε) ≤ 8 * ε * armGap hd μ i := by nlinarith only [hε_pos]
        have hden_ge : armGap hd μ i * (armGap hd μ i / 2) ^ 2 ≤
            armGap hd μ i * (armGap hd μ i - 2 * ε) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hΔ_pos.le
          nlinarith only [hsub_ge, hΔ_pos]
        have hstep1 : 8 * ε * (armGap hd μ i - ε) / (armGap hd μ i * (armGap hd μ i - 2 * ε) ^ 2) ≤
            8 * ε * armGap hd μ i / (armGap hd μ i * (armGap hd μ i / 2) ^ 2) := by
          exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        have hsimp : 8 * ε * armGap hd μ i / (armGap hd μ i * (armGap hd μ i / 2) ^ 2) =
            32 * ε / armGap hd μ i ^ 2 := by
          field_simp [ne_of_gt hΔ_pos]; ring
        have hstep2 : 32 * ε / armGap hd μ i ^ 2 ≤ 32 * ε / Δmin ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hΔmin_pos) (by nlinarith only [hΔ, hΔmin_pos])
        have hstep3 : 32 * ε / Δmin ^ 2 ≤ η / (2 * (d : ℝ)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hΔmin_pos) (by positivity)]
          have h1 := (le_div_iff₀ (show 0 < 64 * (d : ℝ) by positivity)).1 hε_le_eta
          nlinarith only [h1, hη, hΔmin_pos, hd_pos]
        linarith [hstep1, hsimp, hstep2, hstep3]
      have hsum_diff := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_diff
      have hcard_le : (S.card : ℝ) ≤ (d : ℝ) := by
        have h1 : S.card ≤ Fintype.card (Fin d) := Finset.card_le_univ S
        rw [Fintype.card_fin] at h1
        exact Nat.cast_le.2 h1
      have hprod : (S.card : ℝ) * (η / (2 * (d : ℝ))) ≤ η / 2 := by
        calc (S.card : ℝ) * (η / (2 * (d : ℝ)))
            ≤ (d : ℝ) * (η / (2 * (d : ℝ))) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = η / 2 := by field_simp [ne_of_gt hd_pos]
      unfold optimalRegretCoeff
      linarith
    -- Get constant K from Lemma 6 and assemble constant C independent of n.
    obtain ⟨K, hK_nn, hK⟩ := event_A_bound hd priorMean priorVar μ hv hiStar hε_pos
    let C_i : Fin d → ℝ := fun i =>
      (⌈2 * priorPrec priorVar i * |priorMean i - μ i| / ε⌉₊ : ℝ) + 2 +
      Real.exp (-(ε ^ 2 / 8)) / (1 - Real.exp (-(ε ^ 2 / 8))) + K
    set Ctot : ℝ := ∑ i ∈ S, armGap hd μ i * C_i i
    have hCtot_nn : 0 ≤ Ctot := by
      refine Finset.sum_nonneg (fun i hi => mul_nonneg (Finset.mem_filter.1 hi).2.le ?_)
      have hr : Real.exp (-(ε ^ 2 / 8)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
      have h1r : 0 < 1 - Real.exp (-(ε ^ 2 / 8)) := sub_pos.2 hr
      have hfrac : 0 ≤ Real.exp (-(ε ^ 2 / 8)) / (1 - Real.exp (-(ε ^ 2 / 8))) := by positivity
      dsimp only [C_i]
      linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * priorPrec priorVar i * |priorMean i - μ i| / ε⌉₊]
    set N0 : ℕ := max 2 (⌈Real.exp (2 * Ctot / η)⌉₊ + 1)
    filter_upwards [Ici_mem_atTop N0] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hreg_ub : expectedRegret hd priorMean priorVar μ n ≤
        (∑ i ∈ S, 2 * armGap hd μ i / (armGap hd μ i - 2 * ε) ^ 2) * Real.log (n : ℝ) + Ctot := by
      rw [expectedRegret_eq_sum_suboptimal, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hΔ_pos : 0 < armGap hd μ i := (Finset.mem_filter.1 hi).2
      have hpull := pullCount_le_eventB_add_eventA hd priorMean priorVar μ n i iStar ε
      have hB := event_B_bound hd (priorMean := priorMean) hv i hε_pos (h2ε_lt i hi) hn2
      have hA := hK n
      have hmul := mul_le_mul_of_nonneg_left (le_trans hpull (add_le_add hB hA)) hΔ_pos.le
      have heq : armGap hd μ i * (2 * Real.log (n : ℝ) / (armGap hd μ i - 2 * ε) ^ 2 +
          (⌈2 * priorPrec priorVar i * |priorMean i - μ i| / ε⌉₊ : ℝ) + 2 +
          Real.exp (-(ε ^ 2 / 8)) / (1 - Real.exp (-(ε ^ 2 / 8))) + K) =
          2 * armGap hd μ i / (armGap hd μ i - 2 * ε) ^ 2 * Real.log (n : ℝ) +
          armGap hd μ i * C_i i := by
        dsimp [C_i]; ring
      linarith
    have hCtot_div : Ctot / Real.log (n : ℝ) ≤ η / 2 := by
      have hn_gt : Real.exp (2 * Ctot / η) < (n : ℝ) := by
        have h1 : ⌈Real.exp (2 * Ctot / η)⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
        have h2 : Real.exp (2 * Ctot / η) ≤ (⌈Real.exp (2 * Ctot / η)⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : (⌈Real.exp (2 * Ctot / η)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      have hlog_ge : 2 * Ctot / η ≤ Real.log (n : ℝ) :=
        (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < n))).2 hn_gt.le
      rw [div_le_iff₀ hlog_pos]
      have h1 := (div_le_iff₀ hη).1 hlog_ge
      linarith
    have hdiv := div_le_div_of_nonneg_right hreg_ub hlog_pos.le
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hlog_pos)] at hdiv
    linarith

-- Corollary: O(log n) upper bound for any fixed μ (used in Theorem 2).
lemma regret_eventually_le_const_mul_log {d : ℕ} (hd : 0 < d) {priorMean priorVar μ : Fin d → ℝ}
    (hv : ∀ j, 0 < priorVar j) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      expectedRegret hd priorMean priorVar μ n ≤ M * Real.log (n : ℝ) := by
  have hcoeff_nn : 0 ≤ optimalRegretCoeff hd μ := by
    refine Finset.sum_nonneg (fun i hi => by have := (Finset.mem_filter.1 hi).2; positivity)
  refine ⟨optimalRegretCoeff hd μ + 1, by linarith, ?_⟩
  filter_upwards [regret_div_log_eventually_le hd hv zero_lt_one, Ici_mem_atTop 2] with n hn hn2
  have hn2' : 2 ≤ n := hn2
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact (div_le_iff₀ hlog_pos).1 hn

-- ============================================================================
-- Section 5.1: Product Measure Coordinate-Update Invariance and Snoc Fubini
-- ============================================================================

lemma lintegral_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μs : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μs i)] (p : ι)
    {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂Measure.pi μs =
      ∫⁻ ω, (∫⁻ y, F (Function.update ω p y) ∂μs p) ∂Measure.pi μs := by
  -- Split Measure.pi μs into p and {q // q ≠ p}.
  let e : (ι → ℝ) ≃ᵐ ℝ × ({q : ι // q ≠ p} → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun q => q = p)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.piUnique (fun _ : {q : ι // q = p} => ℝ))
        (MeasurableEquiv.refl _))
  have hmp : MeasurePreserving e (Measure.pi μs)
      ((μs p).prod (Measure.pi fun q : {q : ι // q ≠ p} => μs q.1)) := by
    have h1 := measurePreserving_piEquivPiSubtypeProd μs (fun q => q = p)
    have hft : (Subtype.fintype (fun q : ι => q = p)) = Fintype.subtypeEq p :=
      Subsingleton.elim _ _
    have h1' : MeasurePreserving
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun q => q = p))
        (Measure.pi μs)
        ((@Measure.pi {q : ι // q = p} (fun _ => ℝ) (Fintype.subtypeEq p) _
          (fun q => μs q.1)).prod (Measure.pi fun q : {q : ι // q ≠ p} => μs q.1)) := by
      rw [← hft]; exact h1
    have h2 : MeasurePreserving
        (MeasurableEquiv.piUnique (fun _ : {q : ι // q = p} => ℝ))
        (@Measure.pi {q : ι // q = p} (fun _ => ℝ) (Fintype.subtypeEq p) _
          (fun q => μs q.1)) (μs p) := by
      have huniq := measurePreserving_piUnique (fun q : {q : ι // q = p} => μs q.1)
      have hdef : (default : {q : ι // q = p}) = ⟨p, rfl⟩ := Subsingleton.elim _ _
      simpa [hdef] using huniq
    exact (h2.prod (MeasurePreserving.id _)).comp h1'
  have hmp_symm := hmp.symm e
  -- Express Function.update ω p y via e.symm (y, (e ω).2).
  have hupd_eq : ∀ (ω : ι → ℝ) (y : ℝ),
      Function.update ω p y = e.symm (y, (e ω).2) := by
    intro ω y
    apply e.injective
    rw [e.apply_symm_apply]
    ext
    · change Function.update ω p y p = y
      simp
    · rename_i q
      change Function.update ω p y q.1 = ω q.1
      exact Function.update_of_ne q.2 y ω
  -- Rewrite LHS via hmp_symm.
  rw [← hmp_symm.lintegral_comp hF]
  rw [lintegral_prod_symm (fun a => F (e.symm a)) (hF.comp e.symm.measurable).aemeasurable]
  -- Rewrite RHS via hmp_symm as well.
  have hinner_meas : Measurable (fun ω : ι → ℝ => ∫⁻ y, F (Function.update ω p y) ∂μs p) := by
    have hcomp : (fun ω : ι → ℝ => ∫⁻ y, F (Function.update ω p y) ∂μs p) =
        (fun rest : {q : ι // q ≠ p} → ℝ => ∫⁻ y, F (e.symm (y, rest)) ∂μs p) ∘
        (fun ω => (e ω).2) := by
      ext ω; simp [hupd_eq]
    rw [hcomp]
    refine Measurable.comp ?_ (measurable_snd.comp e.measurable)
    exact Measurable.lintegral_prod_left' (hF.comp e.symm.measurable)
  rw [← hmp_symm.lintegral_comp hinner_meas]
  rw [lintegral_prod_symm (fun a => ∫⁻ y, F (Function.update (e.symm a) p y) ∂μs p)
    (hinner_meas.comp e.symm.measurable).aemeasurable]
  congr 1; ext rest
  have hconst : ∀ y0 : ℝ,
      (∫⁻ y, F (Function.update (e.symm (y0, rest)) p y) ∂μs p) =
      ∫⁻ y, F (e.symm (y, rest)) ∂μs p := by
    intro y0
    congr 1; ext y
    rw [hupd_eq, e.apply_symm_apply]
  simp_rw [hconst]
  rw [lintegral_const, measure_univ, mul_one]

lemma lintegral_pi_snoc (t : ℕ) {F : (Fin (t + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r : Fin (t + 1) → ℝ, F r ∂(Measure.pi fun _ : Fin (t + 1) => (volume : Measure ℝ)) =
      ∫⁻ r0 : Fin t → ℝ, ∫⁻ y : ℝ, F (Fin.snoc (α := fun _ => ℝ) r0 y)
        ∂(volume : Measure ℝ) ∂(Measure.pi fun _ : Fin t => (volume : Measure ℝ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => ℝ) (Fin.last t)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) => (volume : Measure ℝ)) (Fin.last t)
  have hmp_symm := hmp.symm e
  rw [← hmp_symm.lintegral_comp hF]
  rw [lintegral_prod_symm (fun a => F (e.symm a)) (hF.comp e.symm.measurable).aemeasurable]
  congr 1; ext r0
  congr 1; ext y
  have heq : e.symm (y, r0) = Fin.snoc (α := fun _ => ℝ) r0 y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc_last]
    · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc_castSucc]
  rw [heq]

-- ============================================================================
-- Section 5.2: Lemma 7(1) — Trajectory Density on Fin t -> ℝ
-- ============================================================================

noncomputable def trajPDF {d : ℕ} (hd : 0 < d) (priorMean priorVar μ : Fin d → ℝ) (n : ℕ)
    (t : ℕ) (r : Fin t → ℝ) : ℝ≥0∞ :=
  ∏ u : Fin t, gaussianPDF
    (μ (histAction hd priorMean priorVar n u.val
      (fun v : Fin u.val => r ⟨v.val, lt_trans v.isLt u.isLt⟩)))
    1 (r u)

lemma measurable_trajPDF {d : ℕ} (hd : 0 < d) (priorMean priorVar μ : Fin d → ℝ) (n : ℕ)
    {t : ℕ} (ht : t ≤ n) :
    Measurable (trajPDF hd priorMean priorVar μ n t) := by
  unfold trajPDF
  refine Finset.measurable_prod _ (fun u _ => ?_)
  have hu : u.val < n := lt_of_lt_of_le u.isLt ht
  have hpre_meas : Measurable (fun r : Fin t → ℝ =>
      fun v : Fin u.val => r ⟨v.val, lt_trans v.isLt u.isLt⟩) :=
    measurable_pi_lambda _ (fun v => measurable_pi_apply (⟨v.val, lt_trans v.isLt u.isLt⟩ : Fin t))
  have hact_meas : Measurable (fun r : Fin t → ℝ =>
      histAction hd priorMean priorVar n u.val
        (fun v : Fin u.val => r ⟨v.val, lt_trans v.isLt u.isLt⟩)) :=
    (measurable_histAction hd priorMean priorVar n hu).comp hpre_meas
  have hmean_meas : Measurable (fun r : Fin t → ℝ =>
      μ (histAction hd priorMean priorVar n u.val
        (fun v : Fin u.val => r ⟨v.val, lt_trans v.isLt u.isLt⟩))) :=
    measurable_from_top.comp hact_meas
  have hpdf_eq : (fun r : Fin t → ℝ =>
      gaussianPDF (μ (histAction hd priorMean priorVar n u.val
        (fun v : Fin u.val => r ⟨v.val, lt_trans v.isLt u.isLt⟩))) 1 (r u)) =
      fun r => ENNReal.ofReal ((√(2 * π))⁻¹ * Real.exp (-((r u -
        μ (histAction hd priorMean priorVar n u.val
          (fun v : Fin u.val => r ⟨v.val, lt_trans v.isLt u.isLt⟩))) ^ 2) / 2)) := by
    ext r
    simp [gaussianPDF, gaussianPDFReal]
  rw [hpdf_eq]
  have hsub := (measurable_pi_apply u).sub hmean_meas
  exact (measurable_const.mul ((((hsub.pow_const 2).neg).div_const 2).exp)).ennreal_ofReal

lemma trajPDF_snoc {d : ℕ} (hd : 0 < d) (priorMean priorVar μ : Fin d → ℝ) (n : ℕ)
    (t : ℕ) (r0 : Fin t → ℝ) (y : ℝ) :
    trajPDF hd priorMean priorVar μ n (t + 1) (Fin.snoc (α := fun _ => ℝ) r0 y) =
      trajPDF hd priorMean priorVar μ n t r0 *
        gaussianPDF (μ (histAction hd priorMean priorVar n t r0)) 1 y := by
  unfold trajPDF
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl (fun u _ => ?_)
    have hpre : (fun v : Fin u.val =>
          Fin.snoc (α := fun _ => ℝ) r0 y ⟨v.val, lt_trans v.isLt u.castSucc.isLt⟩) =
        fun v : Fin u.val => r0 ⟨v.val, lt_trans v.isLt u.isLt⟩ := by
      ext v
      have : (⟨v.val, lt_trans v.isLt u.castSucc.isLt⟩ : Fin (t + 1)) =
          (⟨v.val, lt_trans v.isLt u.isLt⟩ : Fin t).castSucc := rfl
      rw [this, Fin.snoc_castSucc]
    change gaussianPDF
        (μ (histAction hd priorMean priorVar n u.val
          (fun v : Fin u.val =>
            Fin.snoc (α := fun _ => ℝ) r0 y ⟨v.val, lt_trans v.isLt u.castSucc.isLt⟩)))
        1 (Fin.snoc (α := fun _ => ℝ) r0 y u.castSucc) = _
    rw [hpre, Fin.snoc_castSucc]
  · have hpre : (fun v : Fin t =>
          Fin.snoc (α := fun _ => ℝ) r0 y ⟨v.val, lt_trans v.isLt (Fin.last t).isLt⟩) = r0 := by
      ext v
      have : (⟨v.val, lt_trans v.isLt (Fin.last t).isLt⟩ : Fin (t + 1)) = v.castSucc := rfl
      rw [this, Fin.snoc_castSucc]
    simp only [Fin.val_last, Fin.snoc_last, hpre]

-- Helper: Deterministic path-count invariants for coordinate-update independence.
def pathCount {d t : ℕ} (path : Fin t → Fin d) (k : ℕ) (l : Fin d) : ℕ :=
  (Finset.univ.filter (fun u : Fin t => u.val < k ∧ path u = l)).card

lemma pathCount_le {d t : ℕ} (path : Fin t → Fin d) (k : ℕ) (l : Fin d) :
    pathCount path k l ≤ k := by
  unfold pathCount
  calc (Finset.univ.filter (fun u : Fin t => u.val < k ∧ path u = l)).card
      ≤ (Finset.range k).card := by
        refine Finset.card_le_card_of_injOn (fun u : Fin t => u.val) ?_ ?_
        · intro u hu
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hu ⊢
          exact hu.1
        · intro u₁ _ u₂ _ h; exact Fin.ext h
    _ = k := Finset.card_range k

lemma pathCount_lt_of_eq {d t : ℕ} (path : Fin t → Fin d) {u : Fin t} {j : Fin d}
    (hu : path u = j) :
    pathCount path u.val j < pathCount path t j := by
  unfold pathCount
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨lt_trans hv.1 u.isLt, hv.2⟩
  · intro heq
    have hmem : u ∈ Finset.univ.filter (fun v : Fin t => v.val < t ∧ path v = j) := by
      simp [hu]
    rw [← heq] at hmem
    simp at hmem

lemma tapeState_eq_of_update_fresh {d n t : ℕ} (hd : 0 < d)
    (priorMean priorVar : Fin d → ℝ) (ht : t < n)
    (path : Fin t → Fin d) (j : Fin d) (ω : TapeSpace d n) (y : ℝ)
    (hpath : ∀ u : Fin t, gittinsAction hd priorMean priorVar n ω ⟨u.val, lt_trans u.isLt ht⟩ = path u) :
    let pt : Fin d × Fin n := (j, ⟨pathCount path t j, lt_of_le_of_lt (pathCount_le path t j) ht⟩)
    (∀ k : ℕ, k ≤ t →
      tapeState hd priorMean priorVar n (Function.update ω pt y) k =
        tapeState hd priorMean priorVar n ω k) ∧
    (∀ k : ℕ, k ≤ t → ∀ l : Fin d,
      (tapeState hd priorMean priorVar n ω k).counts l = pathCount path k l) := by
  intro pt
  have hcnt : ∀ k : ℕ, k ≤ t → ∀ l : Fin d,
      (tapeState hd priorMean priorVar n ω k).counts l = pathCount path k l := by
    intro k hk
    induction k with
    | zero =>
      intro l; simp [tapeState, pathCount]
    | succ m ih =>
      intro l
      have hm_lt_t : m < t := hk
      have hm_lt_n : m < n := lt_trans hm_lt_t ht
      let u0 : Fin t := ⟨m, hm_lt_t⟩
      have hact_m : gittinsAction hd priorMean priorVar n ω ⟨m, hm_lt_n⟩ = path u0 := hpath u0
      rw [tapeState_counts_succ_eq hd priorMean priorVar n ω ⟨m, hm_lt_n⟩ l, hact_m,
        ih (Nat.le_of_succ_le hk) l]
      unfold pathCount
      have hfilter : Finset.univ.filter (fun u : Fin t => u.val < m + 1 ∧ path u = l) =
          if path u0 = l then insert u0 (Finset.univ.filter (fun u : Fin t => u.val < m ∧ path u = l))
          else Finset.univ.filter (fun u : Fin t => u.val < m ∧ path u = l) := by
        split_ifs with heq
        · ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, u0]
          constructor
          · rintro ⟨hlt, hp⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h1 | h2
            · exact Or.inr ⟨h1, hp⟩
            · exact Or.inl (Fin.ext h2)
          · rintro (rfl | ⟨h1, hp⟩)
            · exact ⟨Nat.lt_succ_self _, heq⟩
            · exact ⟨Nat.lt_succ_of_lt h1, hp⟩
        · ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hp⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h1 | h2
            · exact ⟨h1, hp⟩
            · have : u = u0 := Fin.ext h2
              subst this; exact absurd hp heq
          · rintro ⟨h1, hp⟩
            exact ⟨Nat.lt_succ_of_lt h1, hp⟩
      rw [hfilter]
      split_ifs with heq
      · have hnot : u0 ∉ Finset.univ.filter (fun u : Fin t => u.val < m ∧ path u = l) := by
          simp [u0]
        rw [Finset.card_insert_of_notMem hnot]
      · omega
  refine ⟨?_, hcnt⟩
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm_lt_t : m < t := hk
    have hm_lt_n : m < n := lt_trans hm_lt_t ht
    have hst_eq := ih (Nat.le_of_succ_le hk)
    set st := tapeState hd priorMean priorVar n ω m
    set a := chooseArm hd priorMean priorVar (n - m) st
    have ha_eq : a = path ⟨m, hm_lt_t⟩ := hpath ⟨m, hm_lt_t⟩
    have hlt_a : st.counts a < n := tapeState_counts_lt_of_lt hd priorMean priorVar n ω hm_lt_n a
    have hne : (a, (⟨st.counts a, hlt_a⟩ : Fin n)) ≠ pt := by
      intro heq
      have h1 : a = j := congrArg Prod.fst heq
      have h2 : st.counts a = pathCount path t j := congrArg (fun p => p.2.val) heq
      have h3 : st.counts a = pathCount path m a := hcnt m (Nat.le_of_succ_le hk) a
      have hlt_cnt : pathCount path m j < pathCount path t j :=
        pathCount_lt_of_eq path (u := ⟨m, hm_lt_t⟩) (by rwa [← ha_eq])
      rw [h1] at h2 h3
      omega
    have hstep_upd : tapeState hd priorMean priorVar n (Function.update ω pt y) (m + 1) =
        updateState st a (if hlt : st.counts a < n then Function.update ω pt y (a, ⟨st.counts a, hlt⟩) else 0) := by
      unfold tapeState
      dsimp only
      rw [hst_eq]
    have hstep_orig : tapeState hd priorMean priorVar n ω (m + 1) =
        updateState st a (if hlt : st.counts a < n then ω (a, ⟨st.counts a, hlt⟩) else 0) := rfl
    rw [hstep_upd, hstep_orig, dif_pos hlt_a, dif_pos hlt_a, Function.update_of_ne hne]

-- Lemma 7(1): Exact trajectory density formula by lintegral induction on t <= n.
lemma lintegral_rewardPrefix_eq {d n : ℕ} (hd : 0 < d)
    (priorMean priorVar μ : Fin d → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ n) (g : (Fin t → ℝ) → ℝ≥0∞), Measurable g →
      ∫⁻ ω, g (rewardPrefix hd priorMean priorVar n ω ht) ∂tapeMeasure d n μ =
        ∫⁻ r : Fin t → ℝ, g r * trajPDF hd priorMean priorVar μ n t r
          ∂(Measure.pi fun _ : Fin t => (volume : Measure ℝ)) := by
  intro t
  induction t with
  | zero =>
    intro ht g _
    have hsub : ∀ r : Fin 0 → ℝ, r = Fin.elim0 := fun r => funext (fun i => Fin.elim0 i)
    have h1 : ∀ ω : TapeSpace d n, g (rewardPrefix hd priorMean priorVar n ω ht) = g Fin.elim0 :=
      fun ω => congrArg g (hsub _)
    have h2 : ∀ r : Fin 0 → ℝ, g r * trajPDF hd priorMean priorVar μ n 0 r = g Fin.elim0 := by
      intro r
      rw [hsub r]
      simp [trajPDF]
    simp_rw [h1, h2, lintegral_const]
    have hvol : (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1 := by
      simp
    rw [measure_univ, hvol]
  | succ m ih =>
    intro ht g hg
    have hm_lt : m < n := ht
    have hm_le : m ≤ n := le_of_lt hm_lt
    -- Partition TapeSpace d n by (path : Fin m -> Fin d, j : Fin d).
    let E : (Fin m → Fin d) × Fin d → Set (TapeSpace d n) := fun pj =>
      {ω | (∀ u : Fin m, gittinsAction hd priorMean priorVar n ω ⟨u.val, lt_trans u.isLt hm_lt⟩ = pj.1 u) ∧
           gittinsAction hd priorMean priorVar n ω ⟨m, hm_lt⟩ = pj.2}
    have hE_meas : ∀ pj, MeasurableSet (E pj) := fun pj => by
      have h1 : MeasurableSet {ω : TapeSpace d n |
          ∀ u : Fin m, gittinsAction hd priorMean priorVar n ω ⟨u.val, lt_trans u.isLt hm_lt⟩ = pj.1 u} := by
        have : {ω : TapeSpace d n |
            ∀ u : Fin m, gittinsAction hd priorMean priorVar n ω ⟨u.val, lt_trans u.isLt hm_lt⟩ = pj.1 u} =
            ⋂ u : Fin m, {ω | gittinsAction hd priorMean priorVar n ω ⟨u.val, lt_trans u.isLt hm_lt⟩ = pj.1 u} := by
          ext ω; simp
        rw [this]
        exact MeasurableSet.iInter (fun u =>
          (measurable_gittinsAction hd priorMean priorVar n ⟨u.val, lt_trans u.isLt hm_lt⟩)
            (measurableSet_singleton _))
      have h2 : MeasurableSet {ω : TapeSpace d n |
          gittinsAction hd priorMean priorVar n ω ⟨m, hm_lt⟩ = pj.2} :=
        (measurable_gittinsAction hd priorMean priorVar n ⟨m, hm_lt⟩) (measurableSet_singleton _)
      exact h1.inter h2
    have hrew_meas : Measurable (fun ω : TapeSpace d n => rewardPrefix hd priorMean priorVar n ω ht) :=
      measurable_pi_lambda _ (fun u =>
        measurable_gittinsReward hd priorMean priorVar n ⟨u.val, lt_of_lt_of_le u.isLt ht⟩)
    have hrew_prev_meas : Measurable (fun ω : TapeSpace d n => rewardPrefix hd priorMean priorVar n ω hm_le) :=
      measurable_pi_lambda _ (fun u =>
        measurable_gittinsReward hd priorMean priorVar n ⟨u.val, lt_of_lt_of_le u.isLt hm_le⟩)
    -- Step A: Decompose integral over finite partition (path, j).
    have hpart_pw : ∀ ω : TapeSpace d n,
        g (rewardPrefix hd priorMean priorVar n ω ht) =
        ∑ pj : (Fin m → Fin d) × Fin d,
          (E pj).indicator (fun ω' => g (rewardPrefix hd priorMean priorVar n ω' ht)) ω := by
      intro ω
      let pj0 : (Fin m → Fin d) × Fin d :=
        (fun u : Fin m => gittinsAction hd priorMean priorVar n ω ⟨u.val, lt_trans u.isLt hm_lt⟩,
         gittinsAction hd priorMean priorVar n ω ⟨m, hm_lt⟩)
      symm
      rw [Finset.sum_eq_single pj0]
      · have hmem0 : ω ∈ E pj0 := ⟨fun _ => rfl, rfl⟩
        exact Set.indicator_of_mem hmem0 _
      · intro pj _ hne
        rw [Set.indicator_of_notMem]
        intro hmem
        exact hne (Prod.ext (funext fun u => (hmem.1 u).symm) hmem.2.symm)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hg_rew_meas : Measurable (fun ω' : TapeSpace d n => g (rewardPrefix hd priorMean priorVar n ω' ht)) :=
      hg.comp hrew_meas
    have hpart_int : ∫⁻ ω, g (rewardPrefix hd priorMean priorVar n ω ht) ∂tapeMeasure d n μ =
        ∑ pj : (Fin m → Fin d) × Fin d,
          ∫⁻ ω, (E pj).indicator (fun ω' => g (rewardPrefix hd priorMean priorVar n ω' ht)) ω
            ∂tapeMeasure d n μ := by
      rw [lintegral_congr hpart_pw]
      exact lintegral_finset_sum _ (fun pj _ => hg_rew_meas.indicator (hE_meas pj))
    -- Step B: For each pj = (path, j), apply lintegral_pi_update at fresh coordinate pt.
    have hpiece : ∀ pj : (Fin m → Fin d) × Fin d,
        ∫⁻ ω, (E pj).indicator (fun ω' => g (rewardPrefix hd priorMean priorVar n ω' ht)) ω
          ∂tapeMeasure d n μ =
        ∫⁻ ω, (E pj).indicator (fun ω' =>
          ∫⁻ y : ℝ, g (Fin.snoc (α := fun _ => ℝ) (rewardPrefix hd priorMean priorVar n ω' hm_le) y) *
            gaussianPDF (μ (histAction hd priorMean priorVar n m
              (rewardPrefix hd priorMean priorVar n ω' hm_le))) 1 y) ω
          ∂tapeMeasure d n μ := by
      intro pj
      let pt : Fin d × Fin n :=
        (pj.2, ⟨pathCount pj.1 m pj.2, lt_of_le_of_lt (pathCount_le pj.1 m pj.2) hm_lt⟩)
      unfold tapeMeasure
      rw [lintegral_pi_update (fun p : Fin d × Fin n => gaussianReal (μ p.1) 1) pt
        (hg_rew_meas.indicator (hE_meas pj))]
      congr 1; ext ω
      -- Show Function.update ω pt y ∈ E pj ↔ ω ∈ E pj.
      have hmem_iff : ∀ y : ℝ, Function.update ω pt y ∈ E pj ↔ ω ∈ E pj := by
        intro y
        constructor
        · intro hupd
          have h1 := (tapeState_eq_of_update_fresh hd priorMean priorVar hm_lt pj.1 pj.2
            (Function.update ω pt y) (ω pt) hupd.1).1
          have hback : Function.update (Function.update ω pt y) pt (ω pt) = ω := by
            ext q; by_cases hq : q = pt <;> simp [hq]
          rw [hback] at h1
          refine ⟨fun u => ?_, ?_⟩
          · unfold gittinsAction
            dsimp only
            rw [h1 u.val (le_of_lt u.isLt)]
            exact hupd.1 u
          · unfold gittinsAction
            dsimp only
            rw [h1 m le_rfl]
            exact hupd.2
        · intro hω
          have h1 := (tapeState_eq_of_update_fresh hd priorMean priorVar hm_lt pj.1 pj.2 ω y hω.1).1
          refine ⟨fun u => ?_, ?_⟩
          · unfold gittinsAction
            dsimp only
            rw [h1 u.val (le_of_lt u.isLt)]
            exact hω.1 u
          · unfold gittinsAction
            dsimp only
            rw [h1 m le_rfl]
            exact hω.2
      by_cases hω : ω ∈ E pj
      · rw [Set.indicator_of_mem hω]
        have hact_eq : histAction hd priorMean priorVar n m
            (rewardPrefix hd priorMean priorVar n ω hm_le) = pj.2 := by
          rw [← gittinsAction_eq_histAction hd priorMean priorVar n ω ⟨m, hm_lt⟩]
          exact hω.2
        rw [hact_eq]
        have hinner_eq : ∀ y : ℝ,
            (E pj).indicator (fun ω' => g (rewardPrefix hd priorMean priorVar n ω' ht))
              (Function.update ω pt y) =
            g (Fin.snoc (α := fun _ => ℝ) (rewardPrefix hd priorMean priorVar n ω hm_le) y) := by
          intro y
          rw [Set.indicator_of_mem ((hmem_iff y).2 hω)]
          congr 1
          have ⟨hst_eq, hcnt_eq⟩ := tapeState_eq_of_update_fresh hd priorMean priorVar hm_lt pj.1 pj.2 ω y hω.1
          ext u
          refine Fin.lastCases ?_ (fun v => ?_) u
          · rw [Fin.snoc_last]
            unfold rewardPrefix gittinsReward
            change (if h : (tapeState hd priorMean priorVar n (Function.update ω pt y) m).counts
                (chooseArm hd priorMean priorVar (n - m)
                  (tapeState hd priorMean priorVar n (Function.update ω pt y) m)) < n
                then Function.update ω pt y
                  (chooseArm hd priorMean priorVar (n - m)
                    (tapeState hd priorMean priorVar n (Function.update ω pt y) m),
                    ⟨(tapeState hd priorMean priorVar n (Function.update ω pt y) m).counts
                      (chooseArm hd priorMean priorVar (n - m)
                        (tapeState hd priorMean priorVar n (Function.update ω pt y) m)), h⟩)
                else 0) = y
            have hst_m : tapeState hd priorMean priorVar n (Function.update ω pt y) m =
                tapeState hd priorMean priorVar n ω m := hst_eq m le_rfl
            rw [hst_m]
            have ha_m : chooseArm hd priorMean priorVar (n - m)
                (tapeState hd priorMean priorVar n ω m) = pj.2 := hω.2
            have hcnt_m : (tapeState hd priorMean priorVar n ω m).counts pj.2 = pathCount pj.1 m pj.2 :=
              hcnt_eq m le_rfl pj.2
            have hlt_m : (tapeState hd priorMean priorVar n ω m).counts
                (chooseArm hd priorMean priorVar (n - m) (tapeState hd priorMean priorVar n ω m)) < n :=
              tapeState_counts_lt_of_lt hd priorMean priorVar n ω hm_lt _
            rw [dif_pos hlt_m]
            have hp_eq : (chooseArm hd priorMean priorVar (n - m) (tapeState hd priorMean priorVar n ω m),
                (⟨(tapeState hd priorMean priorVar n ω m).counts
                  (chooseArm hd priorMean priorVar (n - m) (tapeState hd priorMean priorVar n ω m)), hlt_m⟩ : Fin n)) =
                pt :=
              Prod.ext ha_m (Fin.ext (by simp [pt, ha_m, hcnt_m]))
            rw [hp_eq, Function.update_self]
          · rw [Fin.snoc_castSucc]
            unfold rewardPrefix gittinsReward
            change (if h : (tapeState hd priorMean priorVar n (Function.update ω pt y) v.val).counts
                (chooseArm hd priorMean priorVar (n - v.val)
                  (tapeState hd priorMean priorVar n (Function.update ω pt y) v.val)) < n
                then Function.update ω pt y
                  (chooseArm hd priorMean priorVar (n - v.val)
                    (tapeState hd priorMean priorVar n (Function.update ω pt y) v.val),
                    ⟨(tapeState hd priorMean priorVar n (Function.update ω pt y) v.val).counts
                      (chooseArm hd priorMean priorVar (n - v.val)
                        (tapeState hd priorMean priorVar n (Function.update ω pt y) v.val)), h⟩)
                else 0) =
              (if h : (tapeState hd priorMean priorVar n ω v.val).counts
                (chooseArm hd priorMean priorVar (n - v.val)
                  (tapeState hd priorMean priorVar n ω v.val)) < n
                then ω (chooseArm hd priorMean priorVar (n - v.val)
                    (tapeState hd priorMean priorVar n ω v.val),
                    ⟨(tapeState hd priorMean priorVar n ω v.val).counts
                      (chooseArm hd priorMean priorVar (n - v.val)
                        (tapeState hd priorMean priorVar n ω v.val)), h⟩)
                else 0)
            have hst_v : tapeState hd priorMean priorVar n (Function.update ω pt y) v.val =
                tapeState hd priorMean priorVar n ω v.val := hst_eq v.val (le_of_lt v.isLt)
            rw [hst_v]
            set a_v := chooseArm hd priorMean priorVar (n - v.val) (tapeState hd priorMean priorVar n ω v.val)
            have hlt_v : (tapeState hd priorMean priorVar n ω v.val).counts a_v < n :=
              tapeState_counts_lt_of_lt hd priorMean priorVar n ω (lt_trans v.isLt hm_lt) a_v
            rw [dif_pos hlt_v, dif_pos hlt_v]
            have hne : (a_v, (⟨(tapeState hd priorMean priorVar n ω v.val).counts a_v, hlt_v⟩ : Fin n)) ≠ pt := by
              intro heq
              have h1 : a_v = pj.2 := congrArg Prod.fst heq
              have h2 : (tapeState hd priorMean priorVar n ω v.val).counts a_v = pathCount pj.1 m pj.2 :=
                congrArg (fun p => p.2.val) heq
              have h3 : (tapeState hd priorMean priorVar n ω v.val).counts a_v = pathCount pj.1 v.val a_v :=
                hcnt_eq v.val (le_of_lt v.isLt) a_v
              have ha_v : a_v = pj.1 v := hω.1 v
              have hlt_c : pathCount pj.1 v.val pj.2 < pathCount pj.1 m pj.2 :=
                pathCount_lt_of_eq pj.1 (by rwa [← ha_v])
              rw [h1] at h2 h3
              omega
            rw [Function.update_of_ne hne]
        simp_rw [hinner_eq]
        rw [gaussianReal_of_var_ne_zero (μ pj.2) one_ne_zero,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)]
        · congr 1; ext y; simp only [Pi.mul_apply, mul_comm]
        · exact hg.comp (measurable_pi_lambda _ (fun u =>
            Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_id)
              (fun _ => by simp only [Fin.snoc_castSucc]; exact measurable_const) u))
      · rw [Set.indicator_of_notMem hω]
        have hzero : ∀ y : ℝ,
            (E pj).indicator (fun ω' => g (rewardPrefix hd priorMean priorVar n ω' ht))
              (Function.update ω pt y) = 0 := fun y =>
          Set.indicator_of_notMem (mt (hmem_iff y).1 hω) _
        simp_rw [hzero]
        simp
    -- Step C: Recombine partition sum and apply induction hypothesis.
    let G : (Fin m → ℝ) → ℝ≥0∞ := fun r0 =>
      ∫⁻ y : ℝ, g (Fin.snoc (α := fun _ => ℝ) r0 y) *
        gaussianPDF (μ (histAction hd priorMean priorVar n m r0)) 1 y
    have hG_meas : Measurable G := by
      have hsnoc_meas : Measurable (fun p : (Fin m → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2) := by
        refine measurable_pi_lambda _ (fun u => ?_)
        refine Fin.lastCases ?_ (fun v => ?_) u
        · simpa [Fin.snoc_last] using measurable_snd
        · simpa [Fin.snoc_castSucc] using (measurable_pi_apply v).comp measurable_fst
      have hmean_m : Measurable (fun p : (Fin m → ℝ) × ℝ =>
          μ (histAction hd priorMean priorVar n m p.1)) :=
        (measurable_from_top.comp (measurable_histAction hd priorMean priorVar n hm_lt)).comp measurable_fst
      have hpdf_m : Measurable (fun p : (Fin m → ℝ) × ℝ =>
          gaussianPDF (μ (histAction hd priorMean priorVar n m p.1)) 1 p.2) := by
        have heq : (fun p : (Fin m → ℝ) × ℝ =>
            gaussianPDF (μ (histAction hd priorMean priorVar n m p.1)) 1 p.2) =
            fun p => ENNReal.ofReal ((√(2 * π))⁻¹ * Real.exp (-((p.2 -
              μ (histAction hd priorMean priorVar n m p.1)) ^ 2) / 2)) := by
          ext p; simp [gaussianPDF, gaussianPDFReal]
        rw [heq]
        exact (measurable_const.mul (((((measurable_snd.sub hmean_m).pow_const 2).neg).div_const 2).exp)).ennreal_ofReal
      exact Measurable.lintegral_prod_right' ((hg.comp hsnoc_meas).mul hpdf_m)
    have hG_rew_meas : Measurable (fun ω' : TapeSpace d n => G (rewardPrefix hd priorMean priorVar n ω' hm_le)) :=
      hG_meas.comp hrew_prev_meas
    have hrecomb : ∑ pj : (Fin m → Fin d) × Fin d,
        ∫⁻ ω, (E pj).indicator (fun ω' => G (rewardPrefix hd priorMean priorVar n ω' hm_le)) ω
          ∂tapeMeasure d n μ =
        ∫⁻ ω, G (rewardPrefix hd priorMean priorVar n ω hm_le) ∂tapeMeasure d n μ := by
      rw [← lintegral_finset_sum _ (fun pj _ => hG_rew_meas.indicator (hE_meas pj))]
      congr 1; ext ω
      let pj0 : (Fin m → Fin d) × Fin d :=
        (fun u : Fin m => gittinsAction hd priorMean priorVar n ω ⟨u.val, lt_trans u.isLt hm_lt⟩,
         gittinsAction hd priorMean priorVar n ω ⟨m, hm_lt⟩)
      rw [Finset.sum_eq_single pj0]
      · have hmem0 : ω ∈ E pj0 := ⟨fun _ => rfl, rfl⟩
        exact Set.indicator_of_mem hmem0 _
      · intro pj _ hne
        rw [Set.indicator_of_notMem]
        intro hmem
        exact hne (Prod.ext (funext fun u => (hmem.1 u).symm) hmem.2.symm)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hpart_int, Finset.sum_congr rfl (fun pj _ => hpiece pj), hrecomb, ih hm_le G hG_meas]
    rw [lintegral_pi_snoc m (hg.mul (measurable_trajPDF hd priorMean priorVar μ n ht))]
    congr 1; ext r0
    simp_rw [trajPDF_snoc]
    dsimp only [G]
    rw [← lintegral_mul_const _]
    · congr 1; ext y; ring
    · have hsnoc_r0 : Measurable (fun y : ℝ => Fin.snoc (α := fun _ => ℝ) r0 y) := by
        refine measurable_pi_lambda _ (fun u => ?_)
        refine Fin.lastCases ?_ (fun v => ?_) u
        · simp only [Fin.snoc_last]; exact measurable_id
        · simp only [Fin.snoc_castSucc]; exact measurable_const
      exact (hg.comp hsnoc_r0).mul (measurable_gaussianPDF _ _)

lemma map_rewardPrefix_eq {d n : ℕ} (hd : 0 < d)
    (priorMean priorVar μ : Fin d → ℝ) {t : ℕ} (ht : t ≤ n) :
    (tapeMeasure d n μ).map (fun ω => rewardPrefix hd priorMean priorVar n ω ht) =
      (Measure.pi fun _ : Fin t => (volume : Measure ℝ)).withDensity
        (trajPDF hd priorMean priorVar μ n t) := by
  have hrew_meas : Measurable (fun ω : TapeSpace d n => rewardPrefix hd priorMean priorVar n ω ht) :=
    measurable_pi_lambda _ (fun u =>
      measurable_gittinsReward hd priorMean priorVar n ⟨u.val, lt_of_lt_of_le u.isLt ht⟩)
  refine Measure.ext (fun s hs => ?_)
  rw [Measure.map_apply hrew_meas hs, withDensity_apply _ hs, ← lintegral_indicator_one (hrew_meas hs)]
  have hind : (fun ω : TapeSpace d n =>
      ((fun ω' => rewardPrefix hd priorMean priorVar n ω' ht) ⁻¹' s).indicator (1 : TapeSpace d n → ℝ≥0∞) ω) =
      fun ω => s.indicator 1 (rewardPrefix hd priorMean priorVar n ω ht) := by
    ext ω; by_cases h : rewardPrefix hd priorMean priorVar n ω ht ∈ s <;> simp [Set.indicator, h]
  rw [hind, lintegral_rewardPrefix_eq hd priorMean priorVar μ t ht _ (measurable_one.indicator hs),
    ← lintegral_indicator hs]
  congr 1; ext r
  by_cases hr : r ∈ s <;> simp [Set.indicator, hr]

-- ============================================================================
-- Section 5.3: Lemma 7(2) — Change-of-Measure Inequality via Jensen for exp
-- ============================================================================

noncomputable def logLikRatio {d : ℕ} (hd : 0 < d) (priorMean priorVar μ μ' : Fin d → ℝ)
    (n : ℕ) (i : Fin d) (r : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n,
    if histAction hd priorMean priorVar n u.val
         (fun v : Fin u.val => r ⟨v.val, lt_trans v.isLt u.isLt⟩) = i
    then (μ i - μ' i) * (r u - μ i) + (μ i - μ' i) ^ 2 / 2
    else 0

lemma measurable_logLikRatio {d : ℕ} (hd : 0 < d) (priorMean priorVar μ μ' : Fin d → ℝ)
    (n : ℕ) (i : Fin d) :
    Measurable (logLikRatio hd priorMean priorVar μ μ' n i) := by
  unfold logLikRatio
  refine Finset.measurable_sum _ (fun u _ => ?_)
  have hpre : Measurable (fun r : Fin n → ℝ =>
      fun v : Fin u.val => r ⟨v.val, lt_trans v.isLt u.isLt⟩) :=
    measurable_pi_lambda _ (fun v => measurable_pi_apply (⟨v.val, lt_trans v.isLt u.isLt⟩ : Fin n))
  have hact := (measurable_histAction hd priorMean priorVar n u.isLt).comp hpre
  exact Measurable.ite (hact (measurableSet_singleton i))
    ((measurable_const.mul ((measurable_pi_apply u).sub measurable_const)).add measurable_const)
    measurable_const

lemma trajPDF_ratio_eq {d : ℕ} (hd : 0 < d) (priorMean priorVar μ μ' : Fin d → ℝ)
    (n : ℕ) {i : Fin d} (hagree : ∀ j : Fin d, j ≠ i → μ' j = μ j) (r : Fin n → ℝ) :
    trajPDF hd priorMean priorVar μ' n n r =
      ENNReal.ofReal (Real.exp (-logLikRatio hd priorMean priorVar μ μ' n i r)) *
        trajPDF hd priorMean priorVar μ n n r := by
  unfold trajPDF logLikRatio
  rw [← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun u _ => ?_)
  set a := histAction hd priorMean priorVar n u.val
    (fun v : Fin u.val => r ⟨v.val, lt_trans v.isLt u.isLt⟩)
  by_cases hai : a = i
  · rw [if_pos hai, hai]
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hexp : -((μ i - μ' i) * (r u - μ i) + (μ i - μ' i) ^ 2 / 2) + -((r u - μ i) ^ 2) / 2 =
        -((r u - μ' i) ^ 2) / 2 := by ring
    calc (√(2 * π))⁻¹ * Real.exp (-((r u - μ' i) ^ 2) / 2)
        = (√(2 * π))⁻¹ * (Real.exp (-((μ i - μ' i) * (r u - μ i) + (μ i - μ' i) ^ 2 / 2)) *
            Real.exp (-((r u - μ i) ^ 2) / 2)) := by rw [← Real.exp_add, hexp]
      _ = Real.exp (-((μ i - μ' i) * (r u - μ i) + (μ i - μ' i) ^ 2 / 2)) *
            ((√(2 * π))⁻¹ * Real.exp (-((r u - μ i) ^ 2) / 2)) := by ring
  · rw [if_neg hai, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, hagree a hai]

lemma integrable_and_zero_mean_reward_diff {d n : ℕ} (hd : 0 < d)
    (priorMean priorVar μ : Fin d → ℝ) (i : Fin d) (u : Fin n) :
    Integrable (fun ω : TapeSpace d n =>
      if gittinsAction hd priorMean priorVar n ω u = i
      then gittinsReward hd priorMean priorVar n ω u - μ i else 0) (tapeMeasure d n μ) ∧
    ∫ ω, (if gittinsAction hd priorMean priorVar n ω u = i
      then gittinsReward hd priorMean priorVar n ω u - μ i else 0) ∂tapeMeasure d n μ = 0 := by
  have hu_le : u.val + 1 ≤ n := u.isLt
  have hmap := map_rewardPrefix_eq hd priorMean priorVar μ hu_le
  have hrew_meas : Measurable (fun ω : TapeSpace d n => rewardPrefix hd priorMean priorVar n ω hu_le) :=
    measurable_pi_lambda _ (fun v =>
      measurable_gittinsReward hd priorMean priorVar n ⟨v.val, lt_of_lt_of_le v.isLt hu_le⟩)
  let h : (Fin (u.val + 1) → ℝ) → ℝ := fun r =>
    if histAction hd priorMean priorVar n u.val (Fin.init r) = i then r (Fin.last u.val) - μ i else 0
  have hh_meas : Measurable h := by
    have hinit : Measurable (Fin.init : (Fin (u.val + 1) → ℝ) → (Fin u.val → ℝ)) :=
      measurable_pi_lambda _ (fun v => measurable_pi_apply v.castSucc)
    exact Measurable.ite (((measurable_histAction hd priorMean priorVar n u.isLt).comp hinit)
      (measurableSet_singleton i))
      ((measurable_pi_apply (Fin.last u.val)).sub measurable_const) measurable_const
  have hcomp : (fun ω : TapeSpace d n =>
      if gittinsAction hd priorMean priorVar n ω u = i
      then gittinsReward hd priorMean priorVar n ω u - μ i else 0) =
      h ∘ (fun ω => rewardPrefix hd priorMean priorVar n ω hu_le) := by
    ext ω
    simp only [Function.comp_apply, h]
    have hinit : Fin.init (rewardPrefix hd priorMean priorVar n ω hu_le) =
        rewardPrefix hd priorMean priorVar n ω (le_of_lt u.isLt) := by
      ext v; rfl
    rw [hinit, ← gittinsAction_eq_histAction hd priorMean priorVar n ω u]
    rfl
  rw [hcomp]
  -- Prove Integrable h under the pushforward measure.
  set ν := (Measure.pi fun _ : Fin (u.val + 1) => (volume : Measure ℝ)).withDensity
    (trajPDF hd priorMean priorVar μ n (u.val + 1))
  have hint_h : Integrable h ν := by
    refine ⟨hh_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_trajPDF hd priorMean priorVar μ n hu_le)
      hh_meas.enorm]
    simp_rw [Pi.mul_apply]
    rw [lintegral_pi_snoc u.val ((measurable_trajPDF hd priorMean priorVar μ n hu_le).mul hh_meas.enorm)]
    have hinner : ∀ r0 : Fin u.val → ℝ,
        (∫⁻ y : ℝ, trajPDF hd priorMean priorVar μ n (u.val + 1) (Fin.snoc r0 y) *
          ‖h (Fin.snoc r0 y)‖ₑ) ≤
        trajPDF hd priorMean priorVar μ n u.val r0 * ∫⁻ y : ℝ, ‖y - μ i‖ₑ ∂gaussianReal (μ i) 1 := by
      intro r0
      simp_rw [trajPDF_snoc]
      by_cases ha : histAction hd priorMean priorVar n u.val r0 = i
      · have heval : ∀ y : ℝ, h (Fin.snoc (α := fun _ => ℝ) r0 y) = y - μ i := fun y => by
          simp [h, Fin.init_snoc, Fin.snoc_last, ha]
        simp_rw [heval, ha]
        have hm_sub : Measurable (fun y : ℝ => ‖y - μ i‖ₑ) :=
          (measurable_id.sub measurable_const).enorm
        rw [gaussianReal_of_var_ne_zero (μ i) one_ne_zero,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm_sub]
        simp_rw [Pi.mul_apply]
        rw [← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hm_sub)]
        refine le_of_eq (lintegral_congr (fun y => ?_))
        simp only [mul_assoc]
      · have heval : ∀ y : ℝ, h (Fin.snoc (α := fun _ => ℝ) r0 y) = 0 := fun y => by
          simp [h, Fin.init_snoc, ha]
        simp_rw [heval, enorm_zero, mul_zero, lintegral_zero]
        exact zero_le _
    have hfin_gauss : ∫⁻ y : ℝ, ‖y - μ i‖ₑ ∂gaussianReal (μ i) 1 < ⊤ := by
      have hint_g : Integrable (fun y : ℝ => y - μ i) (gaussianReal (μ i) 1) := by
        have hid : Integrable (fun y : ℝ => y) (gaussianReal (μ i) 1) := by
          rw [← memLp_one_iff_integrable]; exact memLp_id_gaussianReal 1
        exact hid.sub (integrable_const (μ i))
      exact hint_g.2
    have htot1 : ∫⁻ r0 : Fin u.val → ℝ, trajPDF hd priorMean priorVar μ n u.val r0
        ∂(Measure.pi fun _ : Fin u.val => (volume : Measure ℝ)) = 1 := by
      have h1 := lintegral_rewardPrefix_eq hd priorMean priorVar μ u.val (le_of_lt u.isLt)
        (fun _ => 1) measurable_const
      simpa using h1.symm
    calc ∫⁻ r0 : Fin u.val → ℝ, ∫⁻ y : ℝ,
            trajPDF hd priorMean priorVar μ n (u.val + 1) (Fin.snoc r0 y) * ‖h (Fin.snoc r0 y)‖ₑ
          ∂(volume : Measure ℝ) ∂(Measure.pi fun _ : Fin u.val => (volume : Measure ℝ))
        ≤ ∫⁻ r0 : Fin u.val → ℝ,
            trajPDF hd priorMean priorVar μ n u.val r0 * ∫⁻ y : ℝ, ‖y - μ i‖ₑ ∂gaussianReal (μ i) 1
          ∂(Measure.pi fun _ : Fin u.val => (volume : Measure ℝ)) :=
          lintegral_mono hinner
      _ = (∫⁻ r0 : Fin u.val → ℝ, trajPDF hd priorMean priorVar μ n u.val r0
            ∂(Measure.pi fun _ : Fin u.val => (volume : Measure ℝ))) *
          (∫⁻ y : ℝ, ‖y - μ i‖ₑ ∂gaussianReal (μ i) 1) :=
          lintegral_mul_const _ (measurable_trajPDF hd priorMean priorVar μ n (le_of_lt u.isLt))
      _ = ∫⁻ y : ℝ, ‖y - μ i‖ₑ ∂gaussianReal (μ i) 1 := by rw [htot1, one_mul]
      _ < ⊤ := hfin_gauss
  have hint_comp : Integrable (h ∘ fun ω => rewardPrefix hd priorMean priorVar n ω hu_le)
      (tapeMeasure d n μ) := by
    rw [← hmap] at hint_h
    exact (integrable_map_measure hint_h.aestronglyMeasurable hrew_meas.aemeasurable).1 hint_h
  refine ⟨hint_comp, ?_⟩
  change ∫ ω, h (rewardPrefix hd priorMean priorVar n ω hu_le) ∂tapeMeasure d n μ = 0
  rw [← integral_map hrew_meas.aemeasurable hh_meas.aestronglyMeasurable, hmap]
  -- Evaluate ∫ h dν = 0 by splitting into positive and negative parts via lintegral_pi_snoc.
  have hpos_int : ∫⁻ r, ENNReal.ofReal (h r) ∂ν = ∫⁻ r, ENNReal.ofReal (-h r) ∂ν := by
    have hrewrite : ∀ f : (Fin (u.val + 1) → ℝ) → ℝ, Measurable f →
        ∫⁻ r, ENNReal.ofReal (f r) ∂ν =
        ∫⁻ r0 : Fin u.val → ℝ, ∫⁻ y : ℝ,
          trajPDF hd priorMean priorVar μ n (u.val + 1) (Fin.snoc r0 y) *
          ENNReal.ofReal (f (Fin.snoc r0 y))
          ∂(volume : Measure ℝ) ∂(Measure.pi fun _ : Fin u.val => (volume : Measure ℝ)) := by
      intro f hf
      rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_trajPDF hd priorMean priorVar μ n hu_le)
        hf.ennreal_ofReal]
      simp_rw [Pi.mul_apply]
      exact lintegral_pi_snoc u.val
        ((measurable_trajPDF hd priorMean priorVar μ n hu_le).mul hf.ennreal_ofReal)
    rw [hrewrite h hh_meas, hrewrite (fun r => -h r) hh_meas.neg]
    congr 1; ext r0
    simp_rw [trajPDF_snoc]
    by_cases ha : histAction hd priorMean priorVar n u.val r0 = i
    · have hp : ∀ y : ℝ, h (Fin.snoc r0 y) = y - μ i := fun y => by simp [h, Fin.init_snoc, Fin.snoc_last, ha]
      simp_rw [hp, ha]
      -- ∫⁻ y, pdf(μ_i, 1, y) * ofReal(y - μ_i) = ∫⁻ y, pdf(μ_i, 1, y) * ofReal(-(y - μ_i))
      -- by symmetry y ↦ 2 * μ i - y (which preserves Lebesgue measure and gaussianPDF (μ i) 1).
      have hsymm : ∀ y : ℝ, gaussianPDF (μ i) 1 (2 * μ i - y) = gaussianPDF (μ i) 1 y := fun y => by
        simp only [gaussianPDF, gaussianPDFReal]
        congr 3
        ring
      have hchg : (∫⁻ y : ℝ, trajPDF hd priorMean priorVar μ n u.val r0 * gaussianPDF (μ i) 1 y *
          ENNReal.ofReal (y - μ i)) =
          ∫⁻ y : ℝ, trajPDF hd priorMean priorVar μ n u.val r0 * gaussianPDF (μ i) 1 (2 * μ i - y) *
            ENNReal.ofReal ((2 * μ i - y) - μ i) := by
        rw [← lintegral_sub_left_eq_self _ (2 * μ i)]
      rw [hchg]
      congr 1; ext y
      rw [hsymm y]
      have : 2 * μ i - y - μ i = -(y - μ i) := by ring
      rw [this]
    · have hp : ∀ y : ℝ, h (Fin.snoc r0 y) = 0 := fun y => by simp [h, Fin.init_snoc, ha]
      simp_rw [hp, neg_zero]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint_h]
  rw [hpos_int, sub_self]

-- Lemma 7(2): Change-of-measure inequality.
lemma change_of_measure_ineq {d n : ℕ} (hd : 0 < d)
    (priorMean priorVar μ μ' : Fin d → ℝ) {i : Fin d}
    (hagree : ∀ j : Fin d, j ≠ i → μ' j = μ j)
    {f : (Fin n → ℝ) → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ r, |f r| ≤ B) :
    (∫ ω, f (rewardPrefix hd priorMean priorVar n ω le_rfl) ∂tapeMeasure d n μ) -
      Real.log (∫ ω, Real.exp (f (rewardPrefix hd priorMean priorVar n ω le_rfl)) ∂tapeMeasure d n μ') ≤
      (∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) *
        ((μ i - μ' i) ^ 2 / 2) := by
  let R : TapeSpace d n → (Fin n → ℝ) := fun ω => rewardPrefix hd priorMean priorVar n ω le_rfl
  have hR_meas : Measurable R :=
    measurable_pi_lambda _ (fun u => measurable_gittinsReward hd priorMean priorVar n u)
  let L : (Fin n → ℝ) → ℝ := logLikRatio hd priorMean priorVar μ μ' n i
  have hL_meas : Measurable L := measurable_logLikRatio hd priorMean priorVar μ μ' n i
  -- Step 1: Compute E_μ[L(R)] = E_μ[N_i(n)] * (μ_i - μ'_i)^2 / 2 and show L ∘ R is integrable.
  have hLR_eq : (fun ω : TapeSpace d n => L (R ω)) =
      fun ω => ∑ u : Fin n,
        ((μ i - μ' i) * (if gittinsAction hd priorMean priorVar n ω u = i
            then gittinsReward hd priorMean priorVar n ω u - μ i else 0) +
         (if gittinsAction hd priorMean priorVar n ω u = i then (1 : ℝ) else 0) *
            ((μ i - μ' i) ^ 2 / 2)) := by
    ext ω
    unfold L logLikRatio
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hpre : (fun v : Fin u.val => R ω ⟨v.val, lt_trans v.isLt u.isLt⟩) =
        rewardPrefix hd priorMean priorVar n ω (le_of_lt u.isLt) := by ext v; rfl
    rw [hpre, ← gittinsAction_eq_histAction hd priorMean priorVar n ω u]
    change (if gittinsAction hd priorMean priorVar n ω u = i
      then (μ i - μ' i) * (gittinsReward hd priorMean priorVar n ω u - μ i) + (μ i - μ' i) ^ 2 / 2
      else 0) = _
    split_ifs <;> ring
  have hint_ind : ∀ u : Fin n, Integrable (fun ω : TapeSpace d n =>
      (if gittinsAction hd priorMean priorVar n ω u = i then (1 : ℝ) else 0) *
        ((μ i - μ' i) ^ 2 / 2)) (tapeMeasure d n μ) := by
    intro u
    have hm : Measurable (fun ω : TapeSpace d n =>
        if gittinsAction hd priorMean priorVar n ω u = i then (1 : ℝ) else 0) :=
      Measurable.ite ((measurable_gittinsAction hd priorMean priorVar n u) (measurableSet_singleton i))
        measurable_const measurable_const
    exact (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun ω => by split_ifs <;> norm_num))).mul_const _
  have hint_term : ∀ u : Fin n, Integrable (fun ω : TapeSpace d n =>
      (μ i - μ' i) * (if gittinsAction hd priorMean priorVar n ω u = i
          then gittinsReward hd priorMean priorVar n ω u - μ i else 0) +
       (if gittinsAction hd priorMean priorVar n ω u = i then (1 : ℝ) else 0) *
          ((μ i - μ' i) ^ 2 / 2)) (tapeMeasure d n μ) := fun u =>
    ((integrable_and_zero_mean_reward_diff hd priorMean priorVar μ i u).1.const_mul _).add
      (hint_ind u)
  have hint_LR : Integrable (fun ω => L (R ω)) (tapeMeasure d n μ) := by
    rw [hLR_eq]
    exact integrable_finset_sum _ (fun u _ => hint_term u)
  have hELR : ∫ ω, L (R ω) ∂tapeMeasure d n μ =
      (∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) *
        ((μ i - μ' i) ^ 2 / 2) := by
    rw [hLR_eq, integral_finset_sum _ (fun u _ => hint_term u)]
    have hterm : ∀ u : Fin n,
        ∫ ω, ((μ i - μ' i) * (if gittinsAction hd priorMean priorVar n ω u = i
              then gittinsReward hd priorMean priorVar n ω u - μ i else 0) +
           (if gittinsAction hd priorMean priorVar n ω u = i then (1 : ℝ) else 0) *
              ((μ i - μ' i) ^ 2 / 2)) ∂tapeMeasure d n μ =
        (∫ ω, (if gittinsAction hd priorMean priorVar n ω u = i then (1 : ℝ) else 0)
          ∂tapeMeasure d n μ) * ((μ i - μ' i) ^ 2 / 2) := by
      intro u
      rw [integral_add ((integrable_and_zero_mean_reward_diff hd priorMean priorVar μ i u).1.const_mul _)
        (hint_ind u), integral_const_mul, (integrable_and_zero_mean_reward_diff hd priorMean priorVar μ i u).2,
        mul_zero, zero_add, integral_mul_const]
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    rw [← integral_finset_sum _ (fun u _ => by
      have hm : Measurable (fun ω : TapeSpace d n =>
          if gittinsAction hd priorMean priorVar n ω u = i then (1 : ℝ) else 0) :=
        Measurable.ite ((measurable_gittinsAction hd priorMean priorVar n u) (measurableSet_singleton i))
          measurable_const measurable_const
      exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun ω => by split_ifs <;> norm_num)))]
    congr 1; ext ω
    exact (gittinsPullCount_eq_sum_ind hd priorMean priorVar n ω i).symm
  -- Step 2: Integrability of f ∘ R, exp(f ∘ R), and exp(f ∘ R - L ∘ R), plus change-of-measure identity.
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (f (fun _ => 0))) (hf_bdd (fun _ => 0))
  have hint_fR : Integrable (fun ω => f (R ω)) (tapeMeasure d n μ) :=
    Integrable.of_bound (hf_meas.comp hR_meas).aestronglyMeasurable B
      (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hf_bdd (R ω)))
  have hint_expfR' : Integrable (fun ω => Real.exp (f (R ω))) (tapeMeasure d n μ') :=
    Integrable.of_bound ((Real.continuous_exp.measurable.comp hf_meas).comp hR_meas).aestronglyMeasurable
      (Real.exp B) (ae_of_all _ (fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (le_trans (le_abs_self _) (hf_bdd (R ω)))))
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (f (R ω) - L (R ω))) ∂tapeMeasure d n μ =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (f (R ω))) ∂tapeMeasure d n μ' := by
    have h1 := lintegral_rewardPrefix_eq hd priorMean priorVar μ n le_rfl
      (fun r => ENNReal.ofReal (Real.exp (f r - L r)))
      ((Real.continuous_exp.measurable.comp (hf_meas.sub hL_meas)).ennreal_ofReal)
    have h2 := lintegral_rewardPrefix_eq hd priorMean priorVar μ' n le_rfl
      (fun r => ENNReal.ofReal (Real.exp (f r)))
      ((Real.continuous_exp.measurable.comp hf_meas).ennreal_ofReal)
    change ∫⁻ ω, ENNReal.ofReal (Real.exp (f (rewardPrefix hd priorMean priorVar n ω le_rfl) -
      L (rewardPrefix hd priorMean priorVar n ω le_rfl))) ∂tapeMeasure d n μ = _
    rw [h1, h2]
    congr 1; ext r
    rw [trajPDF_ratio_eq hd priorMean priorVar μ μ' n hagree r, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
  have hint_exp_g : Integrable (fun ω => Real.exp (f (R ω) - L (R ω))) (tapeMeasure d n μ) := by
    refine ⟨(Real.continuous_exp.measurable.comp ((hf_meas.sub hL_meas).comp hR_meas)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (fun ω : TapeSpace d n => ‖Real.exp (f (R ω) - L (R ω))‖ₑ) =
        fun ω => ENNReal.ofReal (Real.exp (f (R ω) - L (R ω))) := by
      ext ω; rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
    rw [heq, hlint_eq]
    have heq2 : (fun ω : TapeSpace d n => ENNReal.ofReal (Real.exp (f (R ω)))) =
        fun ω => ‖Real.exp (f (R ω))‖ₑ := by
      ext ω; rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
    rw [heq2]
    exact hint_expfR'.2
  have hint_eq : ∫ ω, Real.exp (f (R ω) - L (R ω)) ∂tapeMeasure d n μ =
      ∫ ω, Real.exp (f (R ω)) ∂tapeMeasure d n μ' := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => (Real.exp_pos _).le))
        hint_exp_g.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => (Real.exp_pos _).le))
        hint_expfR'.aestronglyMeasurable, hlint_eq]
  -- Step 3: Jensen's inequality for Real.exp.
  have hjensen : Real.exp (∫ ω, (f (R ω) - L (R ω)) ∂tapeMeasure d n μ) ≤
      ∫ ω, Real.exp (f (R ω) - L (R ω)) ∂tapeMeasure d n μ :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ (fun _ => Set.mem_univ _)) (hint_fR.sub hint_LR) hint_exp_g
  rw [integral_sub hint_fR hint_LR, hELR, hint_eq] at hjensen
  have hpos_rhs : 0 < ∫ ω, Real.exp (f (R ω)) ∂tapeMeasure d n μ' := by
    have hlow : Real.exp (-B) ≤ ∫ ω, Real.exp (f (R ω)) ∂tapeMeasure d n μ' := by
      calc Real.exp (-B) = ∫ _ω, Real.exp (-B) ∂tapeMeasure d n μ' := by simp
        _ ≤ ∫ ω, Real.exp (f (R ω)) ∂tapeMeasure d n μ' :=
            integral_mono (integrable_const _) hint_expfR' (fun ω =>
              Real.exp_le_exp.2 (by linarith [neg_abs_le (f (R ω)), hf_bdd (R ω)]))
    exact lt_of_lt_of_le (Real.exp_pos (-B)) hlow
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp] at hlog
  linarith

-- ============================================================================
-- Section 5.4: Theorem 2 (Matching Lower Bound) and Theorem 3 (Main Result)
-- ============================================================================

lemma pullCount_div_log_eventually_ge {d : ℕ} (hd : 0 < d) {priorMean priorVar μ : Fin d → ℝ}
    (hv : ∀ j, 0 < priorVar j) {i : Fin d} (hgap : 0 < armGap hd μ i)
    {δ : ℝ} (hδ : 0 < δ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop,
      2 / (armGap hd μ i + δ) ^ 2 - κ ≤
        (∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) /
          Real.log (n : ℝ) := by
  let μ' : Fin d → ℝ := Function.update μ i (maxMean hd μ + δ)
  have hagree : ∀ j : Fin d, j ≠ i → μ' j = μ j := fun j hj => Function.update_of_ne hj _ μ
  have hμ'_i : μ' i = maxMean hd μ + δ := Function.update_self i _ μ
  have hmax_μ' : maxMean hd μ' = maxMean hd μ + δ := by
    apply le_antisymm
    · change (Finset.univ.image μ').max' _ ≤ maxMean hd μ + δ
      refine Finset.max'_le _ _ _ (fun y hy => ?_)
      rcases Finset.mem_image.1 hy with ⟨j, _, rfl⟩
      by_cases hji : j = i
      · subst hji; rw [hμ'_i]
      · rw [hagree j hji]
        have hle : μ j ≤ maxMean hd μ :=
          Finset.le_max' _ (μ j) (Finset.mem_image_of_mem μ (Finset.mem_univ j))
        linarith
    · rw [← hμ'_i]
      exact Finset.le_max' _ (μ' i) (Finset.mem_image_of_mem μ' (Finset.mem_univ i))
  have hgap'_ge : ∀ j : Fin d, j ≠ i → δ ≤ armGap hd μ' j := by
    intro j hj
    unfold armGap
    rw [hmax_μ', hagree j hj]
    have hle : μ j ≤ maxMean hd μ :=
      Finset.le_max' _ (μ j) (Finset.mem_image_of_mem μ (Finset.mem_univ j))
    linarith
  -- Apply Theorem 1 to both μ and μ'.
  obtain ⟨M, hM_pos, hM_ev⟩ := regret_eventually_le_const_mul_log hd (priorMean := priorMean) (μ := μ) hv
  obtain ⟨M', hM'_pos, hM'_ev⟩ := regret_eventually_le_const_mul_log hd (priorMean := priorMean) (μ := μ') hv
  -- Helper: (log n) / n -> 0 and log(M' * log n + 1) / log n -> 0.
  have hlog_div_id : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop (a := 1) (b := 0) (n := 1) one_ne_zero
    have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      refine h1.congr (fun x => ?_); simp
    exact h2.comp tendsto_natCast_atTop_atTop
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Choose ε_tail small enough so that 1 - ε_tail - ε_tail >= 1 - κ * (Δ_i + δ)^2 / 2.
  set γ : ℝ := min (1 / 4) (κ * (armGap hd μ i + δ) ^ 2 / 6)
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_le : 3 * γ ≤ κ * (armGap hd μ i + δ) ^ 2 / 2 := by
    have : γ ≤ κ * (armGap hd μ i + δ) ^ 2 / 6 := min_le_right _ _
    linarith
  -- Eventually: M * log n / (Δ_i * n) <= γ.
  have hev1 : ∀ᶠ n : ℕ in atTop, M * Real.log (n : ℝ) / (armGap hd μ i * (n : ℝ)) ≤ γ := by
    have hlim : Tendsto (fun n : ℕ => (M / armGap hd μ i) * (Real.log (n : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using hlog_div_id.const_mul (M / armGap hd μ i)
    filter_upwards [hlim.eventually (Iic_mem_nhds hγ_pos)] with n hn
    have heq : M * Real.log (n : ℝ) / (armGap hd μ i * (n : ℝ)) =
        (M / armGap hd μ i) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    rw [heq]; exact hn
  -- Eventually: log 2 / log n <= γ.
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.log 2 / Real.log (n : ℝ) ≤ γ := by
    have hlim : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    exact hlim.eventually (Iic_mem_nhds hγ_pos)
  -- Eventually: log((M' * log n + 1) / δ) / log n <= γ and (M' * log n + 1) / δ < n.
  have hev3 : ∀ᶠ n : ℕ in atTop,
      Real.log ((M' * Real.log (n : ℝ) + 1) / δ) / Real.log (n : ℝ) ≤ γ ∧
      (M' * Real.log (n : ℝ) + 1) / δ < (n : ℝ) := by
    have hlim_ratio : Tendsto (fun n : ℕ => (M' * Real.log (n : ℝ) + 1) / (δ * (n : ℝ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (M' / δ) * (Real.log (n : ℝ) / (n : ℝ)) +
          (1 / δ) * (1 / (n : ℝ))) atTop (𝓝 0) := by
        have ha := hlog_div_id.const_mul (M' / δ)
        have hb := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0)).const_mul (1 / δ)
        simpa using ha.add hb
      refine h1.congr (fun n => ?_)
      field_simp [ne_of_gt hδ]
    have hlim_log : Tendsto (fun n : ℕ =>
        Real.log ((M' * Real.log (n : ℝ) + 1) / δ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
      -- Bound log((M'*u + 1)/δ) / u <= (log((M' + 1)/δ) + log u) / u -> 0 for u = log n >= 1.
      have hu_lim : Tendsto (fun u : ℝ => (Real.log ((M' + 1) / δ) + Real.log u) / u) atTop (𝓝 0) := by
        have h1 : Tendsto (fun u : ℝ => Real.log ((M' + 1) / δ) / u) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h2 : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
          have := Real.tendsto_pow_log_div_mul_add_atTop (a := 1) (b := 0) (n := 1) one_ne_zero
          refine this.congr (fun x => ?_); simp
        have h3 := h1.add h2
        simp only [add_zero] at h3
        refine h3.congr (fun u => ?_); ring
      have hcomp := hu_lim.comp hlog_atTop
      have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      refine squeeze_zero' ?_ ?_ hcomp
      · filter_upwards [hlog_atTop.eventually (Ici_mem_atTop (max 1 (δ / M')))] with n hn
        have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hn
        have hlog_ge_d : δ / M' ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hn
        have hge1 : 1 ≤ (M' * Real.log (n : ℝ) + 1) / δ := by
          rw [one_le_div hδ]
          have := (div_le_iff₀ hM'_pos).1 hlog_ge_d
          linarith
        exact div_nonneg (Real.log_nonneg hge1) (by linarith)
      · filter_upwards [hlog_atTop.eventually (Ici_mem_atTop 1)] with n hn
        have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
        have hle : (M' * Real.log (n : ℝ) + 1) / δ ≤ ((M' + 1) / δ) * Real.log (n : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
          nlinarith only [hn]
        have hlog_le := Real.log_le_log (by positivity) hle
        rw [Real.log_mul (by positivity) (ne_of_gt hlog_pos)] at hlog_le
        exact div_le_div_of_nonneg_right hlog_le hlog_pos.le
    filter_upwards [hlim_log.eventually (Iic_mem_nhds hγ_pos),
      hlim_ratio.eventually (Iio_mem_nhds zero_lt_one), Ici_mem_atTop 1] with n h1 h2 hn1
    refine ⟨h1, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
    have hlt := (div_lt_one (mul_pos hδ hn_pos)).1 h2
    exact (div_lt_iff₀ hδ).2 (by linarith)
  -- Combine all eventually conditions and apply Lemma 7(2).
  filter_upwards [Ici_mem_atTop 2, hM_ev, hM'_ev, hev1, hev2, hev3] with n hn2 hRn hRn' h1 h2 ⟨h3a, h3b⟩
  have hn2' : 2 ≤ n := hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hR'_nn : 0 ≤ expectedRegret hd priorMean priorVar μ' n :=
    expectedRegret_nonneg hd priorMean priorVar μ' n
  set R'_val : ℝ := expectedRegret hd priorMean priorVar μ' n
  have hratio_gt1 : 1 < δ * (n : ℝ) / (R'_val + 1) := by
    rw [one_lt_div (by linarith)]
    have hlt : R'_val + 1 ≤ M' * Real.log (n : ℝ) + 1 := by linarith
    have hlt2 : M' * Real.log (n : ℝ) + 1 < δ * (n : ℝ) := by linarith [(div_lt_iff₀ hδ).1 h3b]
    linarith
  set θ : ℝ := Real.log (δ * (n : ℝ) / (R'_val + 1))
  have hθ_pos : 0 < θ := Real.log_pos hratio_gt1
  -- Define bounded measurable test function f(r) = θ * (1 - count_i(r) / n).
  let W : (Fin n → ℝ) → ℝ := fun r =>
    1 - ((histState hd priorMean priorVar n r).counts i : ℝ) / (n : ℝ)
  let f : (Fin n → ℝ) → ℝ := fun r => θ * W r
  have hW_meas : Measurable W := by
    have hc := (measurable_histState hd priorMean priorVar n le_rfl).1 i
    exact measurable_const.sub ((measurable_from_top.comp hc).div_const (n : ℝ))
  have hf_meas : Measurable f := measurable_const.mul hW_meas
  have hhist_le : ∀ r : Fin n → ℝ, (histState hd priorMean priorVar n r).counts i ≤ n := by
    intro r
    have hsum : ∀ (k : ℕ) (rr : Fin k → ℝ),
        ∑ j : Fin d, (histState hd priorMean priorVar n rr).counts j = k := by
      intro k
      induction k with
      | zero => intro _; simp [histState]
      | succ m ihm =>
        intro rr
        simp only [histState, updateState]
        set st := histState hd priorMean priorVar n (Fin.init rr)
        set a := chooseArm hd priorMean priorVar (n - m) st
        have h1 := Finset.sum_update_of_mem (Finset.mem_univ a) st.counts (st.counts a + 1)
        rw [Finset.sdiff_singleton_eq_erase] at h1
        have h2 := Finset.add_sum_erase Finset.univ st.counts (Finset.mem_univ a)
        have h3 : ∑ j : Fin d, st.counts j = m := ihm (Fin.init rr)
        omega
    calc (histState hd priorMean priorVar n r).counts i
        ≤ ∑ j : Fin d, (histState hd priorMean priorVar n r).counts j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = n := hsum n r
  have hW_bounds : ∀ r : Fin n → ℝ, 0 ≤ W r ∧ W r ≤ 1 := by
    intro r
    have h1 : ((histState hd priorMean priorVar n r).counts i : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).2 (Nat.cast_le.2 (hhist_le r))
    have h2 : 0 ≤ ((histState hd priorMean priorVar n r).counts i : ℝ) / (n : ℝ) := by positivity
    exact ⟨by dsimp [W]; linarith, by dsimp [W]; linarith⟩
  have hf_bdd : ∀ r : Fin n → ℝ, |f r| ≤ θ := fun r => by
    have ⟨h0, h1⟩ := hW_bounds r
    dsimp [f]
    rw [abs_of_nonneg (mul_nonneg hθ_pos.le h0)]
    nlinarith only [hθ_pos, h1]
  -- Apply Lemma 7(2).
  have hcom := change_of_measure_ineq hd priorMean priorVar μ μ' hagree hf_meas hf_bdd
  -- Identify W(R(ω)) = 1 - N_i(n)(ω) / n.
  have hW_R : ∀ ω : TapeSpace d n,
      W (rewardPrefix hd priorMean priorVar n ω le_rfl) =
        1 - (gittinsPullCount hd priorMean priorVar n ω i : ℝ) / (n : ℝ) := fun ω => by
    dsimp [W]
    rw [histState_rewardPrefix hd priorMean priorVar n ω le_rfl]
    rfl
  -- Bound E_{μ'}[W(R)] <= R'_val / (δ * n).
  have hEW'_le : ∫ ω, W (rewardPrefix hd priorMean priorVar n ω le_rfl) ∂tapeMeasure d n μ' ≤
      R'_val / (δ * (n : ℝ)) := by
    have hsum_all : ∀ ω : TapeSpace d n,
        1 - (gittinsPullCount hd priorMean priorVar n ω i : ℝ) / (n : ℝ) =
        (∑ j ∈ Finset.univ.erase i, (gittinsPullCount hd priorMean priorVar n ω j : ℝ)) / (n : ℝ) := by
      intro ω
      have htot : ∑ j : Fin d, (gittinsPullCount hd priorMean priorVar n ω j : ℝ) = (n : ℝ) := by
        exact_mod_cast tapeState_sum_counts hd priorMean priorVar n ω n
      have herase := Finset.add_sum_erase Finset.univ
        (fun j => (gittinsPullCount hd priorMean priorVar n ω j : ℝ)) (Finset.mem_univ i)
      field_simp [ne_of_gt hn_pos]
      linarith
    have hsum_R' : δ * ∑ j ∈ Finset.univ.erase i,
        ∫ ω, (gittinsPullCount hd priorMean priorVar n ω j : ℝ) ∂tapeMeasure d n μ' ≤ R'_val := by
      rw [Finset.mul_sum]
      change _ ≤ expectedRegret hd priorMean priorVar μ' n
      rw [expectedRegret_eq_sum_pulls]
      have hsub : Finset.univ.erase i ⊆ Finset.univ := Finset.erase_subset i Finset.univ
      refine le_trans (Finset.sum_le_sum (fun j hj => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ =>
          mul_nonneg (armGap_nonneg hd μ' j) (integral_nonneg (fun _ => Nat.cast_nonneg _))))
      have hne : j ≠ i := (Finset.mem_erase.1 hj).1
      exact mul_le_mul_of_nonneg_right (hgap'_ge j hne) (integral_nonneg (fun _ => Nat.cast_nonneg _))
    have hW_int : ∫ ω, W (rewardPrefix hd priorMean priorVar n ω le_rfl) ∂tapeMeasure d n μ' =
        (∑ j ∈ Finset.univ.erase i,
          ∫ ω, (gittinsPullCount hd priorMean priorVar n ω j : ℝ) ∂tapeMeasure d n μ') / (n : ℝ) := by
      simp_rw [hW_R, hsum_all]
      rw [integral_div, integral_finset_sum _ (fun j _ =>
        integrable_gittinsPullCount hd priorMean priorVar μ' n j)]
    rw [hW_int, div_le_div_iff₀ hn_pos (mul_pos hδ hn_pos)]
    nlinarith only [hsum_R', hn_pos]
  -- Bound E_{μ'}[exp(θ * W(R))] <= 2 by convexity of exp on [0, 1].
  have hEexp_le2 : ∫ ω, Real.exp (f (rewardPrefix hd priorMean priorVar n ω le_rfl))
      ∂tapeMeasure d n μ' ≤ 2 := by
    have hconv_pt : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        Real.exp (θ * u) ≤ 1 + (Real.exp θ - 1) * u := by
      intro u hu0 hu1
      have h1 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ) (sub_nonneg.2 hu1) hu0
        (by ring : (1 - u) + u = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h1
      rw [mul_comm θ u]
      linarith
    have hint_W' : Integrable (fun ω => W (rewardPrefix hd priorMean priorVar n ω le_rfl))
        (tapeMeasure d n μ') := by
      simp_rw [hW_R]
      exact (integrable_const 1).sub
        ((integrable_gittinsPullCount hd priorMean priorVar μ' n i).div_const (n : ℝ))
    have hint_exp' : Integrable (fun ω => Real.exp (f (rewardPrefix hd priorMean priorVar n ω le_rfl)))
        (tapeMeasure d n μ') :=
      Integrable.of_bound
        ((Real.continuous_exp.measurable.comp hf_meas).comp
          (measurable_pi_lambda _ (fun u => measurable_gittinsReward hd priorMean priorVar n u))).aestronglyMeasurable
        (Real.exp θ) (ae_of_all _ (fun ω => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.2 (le_trans (le_abs_self _) (hf_bdd _))))
    have hle1 : ∫ ω, Real.exp (f (rewardPrefix hd priorMean priorVar n ω le_rfl)) ∂tapeMeasure d n μ' ≤
        1 + (Real.exp θ - 1) * ∫ ω, W (rewardPrefix hd priorMean priorVar n ω le_rfl) ∂tapeMeasure d n μ' := by
      have hmono := integral_mono hint_exp'
        ((integrable_const 1).add (hint_W'.const_mul (Real.exp θ - 1)))
        (fun ω => hconv_pt _ (hW_bounds _).1 (hW_bounds _).2)
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add (integrable_const 1) (hint_W'.const_mul _), integral_const_mul] at hmono
      simpa using hmono
    have hexp_θ : Real.exp θ = δ * (n : ℝ) / (R'_val + 1) :=
      Real.exp_log (lt_trans zero_lt_one hratio_gt1)
    have hterm_le1 : (Real.exp θ - 1) *
        ∫ ω, W (rewardPrefix hd priorMean priorVar n ω le_rfl) ∂tapeMeasure d n μ' ≤ 1 := by
      have h1 : Real.exp θ - 1 ≤ Real.exp θ := by linarith
      have h2 : 0 ≤ Real.exp θ - 1 := by linarith [Real.one_le_exp hθ_pos.le]
      have h3 : 0 ≤ ∫ ω, W (rewardPrefix hd priorMean priorVar n ω le_rfl) ∂tapeMeasure d n μ' :=
        integral_nonneg (fun ω => (hW_bounds _).1)
      calc (Real.exp θ - 1) * ∫ ω, W (rewardPrefix hd priorMean priorVar n ω le_rfl) ∂tapeMeasure d n μ'
          ≤ Real.exp θ * (R'_val / (δ * (n : ℝ))) := mul_le_mul h1 hEW'_le h3 (Real.exp_pos _).le
        _ = (δ * (n : ℝ) / (R'_val + 1)) * (R'_val / (δ * (n : ℝ))) := by rw [hexp_θ]
        _ = R'_val / (R'_val + 1) := by field_simp [ne_of_gt hδ, ne_of_gt hn_pos]
        _ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith
  have hlog_le : Real.log (∫ ω, Real.exp (f (rewardPrefix hd priorMean priorVar n ω le_rfl))
      ∂tapeMeasure d n μ') ≤ Real.log 2 := by
    have hpos : 0 < ∫ ω, Real.exp (f (rewardPrefix hd priorMean priorVar n ω le_rfl)) ∂tapeMeasure d n μ' := by
      have : Real.exp 0 ≤ ∫ ω, Real.exp (f (rewardPrefix hd priorMean priorVar n ω le_rfl)) ∂tapeMeasure d n μ' := by
        calc Real.exp 0 = ∫ _ω, Real.exp 0 ∂tapeMeasure d n μ' := by simp
          _ ≤ ∫ ω, Real.exp (f (rewardPrefix hd priorMean priorVar n ω le_rfl)) ∂tapeMeasure d n μ' := by
              refine integral_mono (integrable_const _)
                (Integrable.of_bound
                  ((Real.continuous_exp.measurable.comp hf_meas).comp
                    (measurable_pi_lambda _ (fun u => measurable_gittinsReward hd priorMean priorVar n u))).aestronglyMeasurable
                  (Real.exp θ) (ae_of_all _ (fun ω => by
                    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                    exact Real.exp_le_exp.2 (le_trans (le_abs_self _) (hf_bdd _)))))
                (fun ω => Real.exp_le_exp.2 (mul_nonneg hθ_pos.le (hW_bounds _).1))
      linarith [Real.exp_zero]
    exact Real.log_le_log hpos hEexp_le2
  -- Evaluate E_μ[f(R)] = θ * (1 - E_μ[N_i(n)] / n).
  have hEf : ∫ ω, f (rewardPrefix hd priorMean priorVar n ω le_rfl) ∂tapeMeasure d n μ =
      θ * (1 - (∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) / (n : ℝ)) := by
    dsimp [f]
    simp_rw [hW_R]
    rw [integral_const_mul, integral_sub (integrable_const 1)
      ((integrable_gittinsPullCount hd priorMean priorVar μ n i).div_const (n : ℝ)),
      integral_div]
    simp
  -- Bound E_μ[N_i(n)] / n <= γ.
  have hEN_div_n : (∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) / (n : ℝ) ≤ γ := by
    have hpull_le_R : armGap hd μ i *
        ∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ ≤
        expectedRegret hd priorMean priorVar μ n := by
      rw [expectedRegret_eq_sum_pulls]
      exact Finset.single_le_sum
        (f := fun j => armGap hd μ j * ∫ ω, (gittinsPullCount hd priorMean priorVar n ω j : ℝ) ∂tapeMeasure d n μ)
        (fun j _ => mul_nonneg (armGap_nonneg hd μ j) (integral_nonneg (fun _ => Nat.cast_nonneg _)))
        (Finset.mem_univ i)
    have hpull_le_M : ∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ ≤
        M * Real.log (n : ℝ) / armGap hd μ i :=
      (le_div_iff₀' hgap).2 (le_trans hpull_le_R hRn)
    calc (∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) / (n : ℝ)
        ≤ (M * Real.log (n : ℝ) / armGap hd μ i) / (n : ℝ) :=
          div_le_div_of_nonneg_right hpull_le_M hn_pos.le
      _ = M * Real.log (n : ℝ) / (armGap hd μ i * (n : ℝ)) := by ring
      _ ≤ γ := h1
  -- Lower bound θ / log n >= 1 - γ.
  have hθ_div_log : 1 - γ ≤ θ / Real.log (n : ℝ) := by
    have hθ_ge : Real.log (n : ℝ) - Real.log ((M' * Real.log (n : ℝ) + 1) / δ) ≤ θ := by
      have h1' : δ * (n : ℝ) / (M' * Real.log (n : ℝ) + 1) ≤ δ * (n : ℝ) / (R'_val + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      have h2' := Real.log_le_log (by positivity) h1'
      have hdiv_eq : δ * (n : ℝ) / (M' * Real.log (n : ℝ) + 1) =
          (n : ℝ) / ((M' * Real.log (n : ℝ) + 1) / δ) := by field_simp [ne_of_gt hδ]
      rw [hdiv_eq, Real.log_div (ne_of_gt hn_pos) (by positivity)] at h2'
      exact h2'
    have hdiv := div_le_div_of_nonneg_right hθ_ge hlog_pos.le
    rw [sub_div, div_self (ne_of_gt hlog_pos)] at hdiv
    linarith
  -- Assemble the lower bound on E_μ[N_i(n)] / log n.
  have hdiff_sq : (μ i - μ' i) ^ 2 = (armGap hd μ i + δ) ^ 2 := by
    rw [hμ'_i]; unfold armGap; ring
  rw [hEf, hdiff_sq] at hcom
  have hdiv_com := div_le_div_of_nonneg_right hcom hlog_pos.le
  have hstep_lhs : (1 - γ) * (1 - γ) - γ ≤
      (θ * (1 - (∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) / (n : ℝ)) -
        Real.log (∫ ω, Real.exp (f (rewardPrefix hd priorMean priorVar n ω le_rfl)) ∂tapeMeasure d n μ')) /
        Real.log (n : ℝ) := by
    have h1' : (1 - γ) * (1 - γ) ≤
        (θ / Real.log (n : ℝ)) *
          (1 - (∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) / (n : ℝ)) := by
      have h1g_nn : 0 ≤ 1 - γ := by have : γ ≤ 1 / 4 := min_le_left _ _; linarith
      exact mul_le_mul hθ_div_log (by linarith) h1g_nn (div_nonneg hθ_pos.le hlog_pos.le)
    have h2' : Real.log (∫ ω, Real.exp (f (rewardPrefix hd priorMean priorVar n ω le_rfl))
        ∂tapeMeasure d n μ') / Real.log (n : ℝ) ≤ γ :=
      le_trans (div_le_div_of_nonneg_right hlog_le hlog_pos.le) h2
    rw [sub_div, mul_div_right_comm]
    linarith
  have hquad : 1 - 3 * γ ≤ (1 - γ) * (1 - γ) - γ := by nlinarith only [sq_nonneg γ]
  have hmain : 1 - 3 * γ ≤
      ((∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) /
        Real.log (n : ℝ)) * ((armGap hd μ i + δ) ^ 2 / 2) := by
    have hrhs_eq : (∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) *
        ((armGap hd μ i + δ) ^ 2 / 2) / Real.log (n : ℝ) =
        ((∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) /
          Real.log (n : ℝ)) * ((armGap hd μ i + δ) ^ 2 / 2) := by ring
    linarith [hdiv_com, hstep_lhs, hquad, hrhs_eq]
  have hpos_coeff : 0 < (armGap hd μ i + δ) ^ 2 / 2 := by positivity
  have hdiv2 := (div_le_iff₀ hpos_coeff).2 hmain
  have hleft_eq : (1 - 3 * γ) / ((armGap hd μ i + δ) ^ 2 / 2) =
      2 / (armGap hd μ i + δ) ^ 2 - 3 * γ / ((armGap hd μ i + δ) ^ 2 / 2) := by
    field_simp [ne_of_gt hpos_coeff]
  have hsub_le : 3 * γ / ((armGap hd μ i + δ) ^ 2 / 2) ≤ κ :=
    (div_le_iff₀ hpos_coeff).2 (by linarith [hγ_le])
  linarith

-- Theorem 2 (epsilon-form): For every η > 0, eventually R_μ(n) / log n >= coeff - η.
lemma regret_div_log_eventually_ge {d : ℕ} (hd : 0 < d) {priorMean priorVar μ : Fin d → ℝ}
    (hv : ∀ j, 0 < priorVar j) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      optimalRegretCoeff hd μ - η ≤
        expectedRegret hd priorMean priorVar μ n / Real.log (n : ℝ) := by
  set S := Finset.univ.filter (fun i : Fin d => 0 < armGap hd μ i)
  by_cases hS : S = ∅
  · filter_upwards [Ici_mem_atTop 2] with n _hn
    have hR0 : expectedRegret hd priorMean priorVar μ n = 0 := by
      rw [expectedRegret_eq_sum_suboptimal]
      change ∑ i ∈ S, _ = 0
      rw [hS, Finset.sum_empty]
    have hC0 : optimalRegretCoeff hd μ = 0 := by
      unfold optimalRegretCoeff
      change ∑ i ∈ S, _ = 0
      rw [hS, Finset.sum_empty]
    rw [hR0, hC0, zero_div]
    linarith
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
    -- For each i ∈ S, pick δ_i > 0 and κ_i > 0 such that
    -- Δ_i * (2 / (Δ_i + δ_i)^2 - κ_i) >= 2 / Δ_i - η / d.
    have heach : ∀ i ∈ S, ∀ᶠ n : ℕ in atTop,
        2 / armGap hd μ i - η / (d : ℝ) ≤
          armGap hd μ i *
            ((∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) /
              Real.log (n : ℝ)) := by
      intro i hi
      have hΔ : 0 < armGap hd μ i := (Finset.mem_filter.1 hi).2
      set δ : ℝ := min (armGap hd μ i) (η * armGap hd μ i ^ 2 / (12 * (d : ℝ)))
      have hδ_pos : 0 < δ := lt_min hΔ (by positivity)
      have hδ_le_Δ : δ ≤ armGap hd μ i := min_le_left _ _
      have hδ_le_η : δ ≤ η * armGap hd μ i ^ 2 / (12 * (d : ℝ)) := min_le_right _ _
      set κ : ℝ := η / (2 * (d : ℝ) * armGap hd μ i)
      have hκ_pos : 0 < κ := by positivity
      filter_upwards [pullCount_div_log_eventually_ge hd (priorMean := priorMean) hv hΔ hδ_pos hκ_pos] with n hn
      have hmul := mul_le_mul_of_nonneg_left hn hΔ.le
      have hdiff : 2 / armGap hd μ i - armGap hd μ i * (2 / (armGap hd μ i + δ) ^ 2) ≤
          η / (2 * (d : ℝ)) := by
        have h1 : 2 / armGap hd μ i - armGap hd μ i * (2 / (armGap hd μ i + δ) ^ 2) =
            2 * δ * (2 * armGap hd μ i + δ) / (armGap hd μ i * (armGap hd μ i + δ) ^ 2) := by
          field_simp [ne_of_gt hΔ, show armGap hd μ i + δ ≠ 0 by positivity]
          ring
        rw [h1]
        have hnum : 2 * δ * (2 * armGap hd μ i + δ) ≤ 6 * δ * armGap hd μ i := by
          nlinarith only [hδ_pos, hδ_le_Δ]
        have hden : armGap hd μ i ^ 3 ≤ armGap hd μ i * (armGap hd μ i + δ) ^ 2 := by
          have : armGap hd μ i ^ 2 ≤ (armGap hd μ i + δ) ^ 2 := by nlinarith only [hΔ, hδ_pos]
          nlinarith only [hΔ, this]
        have hstep1 : 2 * δ * (2 * armGap hd μ i + δ) / (armGap hd μ i * (armGap hd μ i + δ) ^ 2) ≤
            6 * δ * armGap hd μ i / armGap hd μ i ^ 3 :=
          div_le_div₀ (by positivity) hnum (pow_pos hΔ 3) hden
        have hsimp : 6 * δ * armGap hd μ i / armGap hd μ i ^ 3 = 6 * δ / armGap hd μ i ^ 2 := by
          field_simp [ne_of_gt hΔ]
        have hstep2 : 6 * δ / armGap hd μ i ^ 2 ≤ η / (2 * (d : ℝ)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hΔ) (by positivity)]
          have h2 := (le_div_iff₀ (show 0 < 12 * (d : ℝ) by positivity)).1 hδ_le_η
          nlinarith only [h2, hη, hΔ, hd_pos]
        linarith [hstep1, hsimp, hstep2]
      have hκ_mul : armGap hd μ i * κ = η / (2 * (d : ℝ)) := by
        simp only [κ]; field_simp [ne_of_gt hΔ, ne_of_gt hd_pos]
      have hhalf : η / (2 * (d : ℝ)) + η / (2 * (d : ℝ)) = η / (d : ℝ) := by ring
      rw [mul_sub] at hmul
      linarith [hmul, hdiff, hκ_mul, hhalf]
    have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S,
        2 / armGap hd μ i - η / (d : ℝ) ≤
          armGap hd μ i *
            ((∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) /
              Real.log (n : ℝ)) :=
      (Finset.eventually_all S).2 heach
    filter_upwards [hall] with n hn
    have hsum := Finset.sum_le_sum hn
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hR_eq : expectedRegret hd priorMean priorVar μ n / Real.log (n : ℝ) =
        ∑ i ∈ S, armGap hd μ i *
          ((∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) /
            Real.log (n : ℝ)) := by
      rw [expectedRegret_eq_sum_suboptimal, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hcard_le : (S.card : ℝ) ≤ (d : ℝ) := by
      have h1 : S.card ≤ Fintype.card (Fin d) := Finset.card_le_univ S
      rw [Fintype.card_fin] at h1
      exact Nat.cast_le.2 h1
    have hprod : (S.card : ℝ) * (η / (d : ℝ)) ≤ η := by
      calc (S.card : ℝ) * (η / (d : ℝ))
          ≤ (d : ℝ) * (η / (d : ℝ)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = η := by field_simp [ne_of_gt hd_pos]
    rw [hR_eq]
    unfold optimalRegretCoeff
    linarith

-- ============================================================================
-- Section 5.5: Theorem 3 — Exact Asymptotic Optimality of Finite-Horizon Gittins
-- ============================================================================

theorem gittins_exact_asymptotic_optimality
    {d : ℕ} (hd : 2 ≤ d) (priorMean priorVar μ : Fin d → ℝ)
    (hv : ∀ i : Fin d, 0 < priorVar i) :
    Tendsto
      (fun n : ℕ =>
        expectedRegret (by omega : 0 < d) priorMean priorVar μ n / Real.log (n : ℝ))
      atTop
      (𝓝 (optimalRegretCoeff (by omega : 0 < d) μ)) := by
  have hd0 : 0 < d := by omega
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hcomb : ∀ᶠ n : ℕ in atTop,
      expectedRegret hd0 priorMean priorVar μ n / Real.log (n : ℝ) ≤
        optimalRegretCoeff hd0 μ + ε / 2 ∧
      optimalRegretCoeff hd0 μ - ε / 2 ≤
        expectedRegret hd0 priorMean priorVar μ n / Real.log (n : ℝ) :=
    (regret_div_log_eventually_le hd0 hv hε2).and
      (regret_div_log_eventually_ge hd0 hv hε2)
  rw [Filter.eventually_atTop] at hcomb
  rcases hcomb with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have ⟨hub, hlb⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

-- ============================================================================
-- Section 6: Public Specification Statements
-- ============================================================================

def GaussianTruncExpLeSpec : Prop :=
  ∀ {r : ℝ}, 0 < r →
    ∫ x, max (x - r) 0 ∂gaussianReal 0 1 ≤ stdNormalPDF r / r ^ 2

def GaussianTruncExpGeHalfSpec : Prop :=
  ∀ {r : ℝ}, √6 ≤ r →
    stdNormalPDF r / (2 * r ^ 2) ≤ ∫ x, max (x - r) 0 ∂gaussianReal 0 1

def GittinsIndexShiftSpec : Prop :=
  ∀ (m v : ℝ) {h : ℕ}, 1 ≤ h →
    gittinsIndex m v h = m + gittinsAlpha v h

def GittinsAlphaNonnegSpec : Prop :=
  ∀ (v : ℝ) {h : ℕ}, 1 ≤ h →
    0 ≤ gittinsAlpha v h

def GittinsAlphaOneSpec : Prop :=
  ∀ (v : ℝ), gittinsAlpha v 1 = 0

def GittinsAlphaUpperBoundSpec : Prop :=
  ∀ {v : ℝ}, 0 < v → ∀ {h : ℕ}, 1 ≤ h →
    gittinsAlpha v h ≤ √(2 * v * Real.log (h : ℝ))

def GittinsAlphaTwoStageLowerBoundSpec : Prop :=
  ∀ {v : ℝ}, 0 < v → ∀ {h k : ℕ}, 1 ≤ k → k < h →
    ∀ {z : ℝ}, 0 < z →
      0 ≤ -(k : ℝ) * z + ((h - k : ℕ) : ℝ) *
        ∫ x, max (x - z) 0 ∂gaussianReal 0 (Real.toNNReal ((k : ℝ) / (v⁻¹ + (k : ℝ)))) →
      z * √v ≤ gittinsAlpha v h

def GittinsAlphaLargeHLowerBoundSpec : Prop :=
  ∀ {v z0 : ℝ}, 0 < v → √6 ≤ z0 → ∀ {h : ℕ},
    1 + 2 * √(2 * π) * z0 ^ 3 / ((√(v⁻¹ + 1))⁻¹) ^ 3 *
      Real.exp (z0 ^ 2 / (2 * ((√(v⁻¹ + 1))⁻¹) ^ 2)) ≤ (h : ℝ) →
    z0 * √v ≤ gittinsAlpha v h

def GittinsAlphaUniformLowerBoundSpec : Prop :=
  ∀ {v : ℝ}, 0 < v → v ≤ 1 → ∀ {h : ℕ}, 1 ≤ h →
    Real.exp 18 ≤ v * (h : ℝ) →
    √(Real.log (v * (h : ℝ)) / 2) ≤
      √(2 * Real.log (v * (h : ℝ)) - 5 * Real.log (Real.log (v * (h : ℝ))) - 11) ∧
    √(2 * Real.log (v * (h : ℝ)) - 5 * Real.log (Real.log (v * (h : ℝ))) - 11) ≤
      gittinsAlpha v h / √v

def EventBBoundSpec : Prop :=
  ∀ {d : ℕ} (hd : 0 < d) {priorMean priorVar μ : Fin d → ℝ},
    (∀ j, 0 < priorVar j) → ∀ (i : Fin d) {ε : ℝ},
    0 < ε → 2 * ε < armGap hd μ i → ∀ {n : ℕ}, 2 ≤ n →
    eventB hd priorMean priorVar μ n i ε ≤
      2 * Real.log (n : ℝ) / (armGap hd μ i - 2 * ε) ^ 2 +
        (⌈2 * priorPrec priorVar i * |priorMean i - μ i| / ε⌉₊ : ℝ) + 2 +
        Real.exp (-(ε ^ 2 / 8)) / (1 - Real.exp (-(ε ^ 2 / 8)))

def EventABoundSpec : Prop :=
  ∀ {d : ℕ} (hd : 0 < d) (priorMean priorVar μ : Fin d → ℝ),
    (∀ j, 0 < priorVar j) → ∀ {iStar : Fin d}, μ iStar = maxMean hd μ →
    ∀ {ε : ℝ}, 0 < ε →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, eventA hd priorMean priorVar μ n iStar ε ≤ K

def RegretUpperBoundSpec : Prop :=
  ∀ {d : ℕ} (hd : 0 < d) {priorMean priorVar μ : Fin d → ℝ},
    (∀ j, 0 < priorVar j) → ∀ {η : ℝ}, 0 < η →
    ∀ᶠ n : ℕ in atTop,
      expectedRegret hd priorMean priorVar μ n / Real.log (n : ℝ) ≤
        optimalRegretCoeff hd μ + η

def TrajectoryDensitySpec : Prop :=
  ∀ {d n : ℕ} (hd : 0 < d) (priorMean priorVar μ : Fin d → ℝ) {t : ℕ} (ht : t ≤ n),
    (tapeMeasure d n μ).map (fun ω => rewardPrefix hd priorMean priorVar n ω ht) =
      (Measure.pi fun _ : Fin t => (volume : Measure ℝ)).withDensity
        (trajPDF hd priorMean priorVar μ n t)

def ChangeOfMeasureSpec : Prop :=
  ∀ {d n : ℕ} (hd : 0 < d) (priorMean priorVar μ μ' : Fin d → ℝ) {i : Fin d},
    (∀ j : Fin d, j ≠ i → μ' j = μ j) →
    ∀ {f : (Fin n → ℝ) → ℝ}, Measurable f → ∀ {B : ℝ}, (∀ r, |f r| ≤ B) →
    (∫ ω, f (rewardPrefix hd priorMean priorVar n ω le_rfl) ∂tapeMeasure d n μ) -
      Real.log (∫ ω, Real.exp (f (rewardPrefix hd priorMean priorVar n ω le_rfl)) ∂tapeMeasure d n μ') ≤
      (∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) *
        ((μ i - μ' i) ^ 2 / 2)

def PullCountLowerBoundSpec : Prop :=
  ∀ {d : ℕ} (hd : 0 < d) {priorMean priorVar μ : Fin d → ℝ},
    (∀ j, 0 < priorVar j) → ∀ {i : Fin d}, 0 < armGap hd μ i →
    ∀ {δ : ℝ}, 0 < δ → ∀ {κ : ℝ}, 0 < κ →
    ∀ᶠ n : ℕ in atTop,
      2 / (armGap hd μ i + δ) ^ 2 - κ ≤
        (∫ ω, (gittinsPullCount hd priorMean priorVar n ω i : ℝ) ∂tapeMeasure d n μ) /
          Real.log (n : ℝ)

def RegretLowerBoundSpec : Prop :=
  ∀ {d : ℕ} (hd : 0 < d) {priorMean priorVar μ : Fin d → ℝ},
    (∀ j, 0 < priorVar j) → ∀ {η : ℝ}, 0 < η →
    ∀ᶠ n : ℕ in atTop,
      optimalRegretCoeff hd μ - η ≤
        expectedRegret hd priorMean priorVar μ n / Real.log (n : ℝ)

def GittinsExactAsymptoticOptimalitySpec : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (priorMean priorVar μ : Fin d → ℝ),
    (∀ i : Fin d, 0 < priorVar i) →
    Tendsto
      (fun n : ℕ =>
        expectedRegret (by omega : 0 < d) priorMean priorVar μ n / Real.log (n : ℝ))
      atTop
      (𝓝 (optimalRegretCoeff (by omega : 0 < d) μ))

end FrontierRL.Gittins335


-- Public target comparisons and dependency reports.
example : FrontierRL.Gittins335.GaussianTruncExpLeSpec := FrontierRL.Gittins335.gaussian_trunc_exp_le
#print axioms FrontierRL.Gittins335.gaussian_trunc_exp_le
example : FrontierRL.Gittins335.GaussianTruncExpGeHalfSpec := FrontierRL.Gittins335.gaussian_trunc_exp_ge_half
#print axioms FrontierRL.Gittins335.gaussian_trunc_exp_ge_half
example : FrontierRL.Gittins335.GittinsIndexShiftSpec := FrontierRL.Gittins335.gittinsIndex_shift
#print axioms FrontierRL.Gittins335.gittinsIndex_shift
example : FrontierRL.Gittins335.GittinsAlphaNonnegSpec := FrontierRL.Gittins335.gittinsAlpha_nonneg
#print axioms FrontierRL.Gittins335.gittinsAlpha_nonneg
example : FrontierRL.Gittins335.GittinsAlphaOneSpec := FrontierRL.Gittins335.gittinsAlpha_one
#print axioms FrontierRL.Gittins335.gittinsAlpha_one
example : FrontierRL.Gittins335.GittinsAlphaUpperBoundSpec := FrontierRL.Gittins335.gittinsAlpha_le_sqrt_two_mul_log
#print axioms FrontierRL.Gittins335.gittinsAlpha_le_sqrt_two_mul_log
example : FrontierRL.Gittins335.GittinsAlphaTwoStageLowerBoundSpec := FrontierRL.Gittins335.gittinsAlpha_ge_two_stage
#print axioms FrontierRL.Gittins335.gittinsAlpha_ge_two_stage
example : FrontierRL.Gittins335.GittinsAlphaLargeHLowerBoundSpec := FrontierRL.Gittins335.gittinsAlpha_ge_of_large_h
#print axioms FrontierRL.Gittins335.gittinsAlpha_ge_of_large_h
example : FrontierRL.Gittins335.GittinsAlphaUniformLowerBoundSpec := FrontierRL.Gittins335.gittinsAlpha_uniform_lb
#print axioms FrontierRL.Gittins335.gittinsAlpha_uniform_lb
example : FrontierRL.Gittins335.EventBBoundSpec := FrontierRL.Gittins335.event_B_bound
#print axioms FrontierRL.Gittins335.event_B_bound
example : FrontierRL.Gittins335.EventABoundSpec := FrontierRL.Gittins335.event_A_bound
#print axioms FrontierRL.Gittins335.event_A_bound
example : FrontierRL.Gittins335.RegretUpperBoundSpec := FrontierRL.Gittins335.regret_div_log_eventually_le
#print axioms FrontierRL.Gittins335.regret_div_log_eventually_le
example : FrontierRL.Gittins335.TrajectoryDensitySpec := FrontierRL.Gittins335.map_rewardPrefix_eq
#print axioms FrontierRL.Gittins335.map_rewardPrefix_eq
example : FrontierRL.Gittins335.ChangeOfMeasureSpec := FrontierRL.Gittins335.change_of_measure_ineq
#print axioms FrontierRL.Gittins335.change_of_measure_ineq
example : FrontierRL.Gittins335.PullCountLowerBoundSpec := FrontierRL.Gittins335.pullCount_div_log_eventually_ge
#print axioms FrontierRL.Gittins335.pullCount_div_log_eventually_ge
example : FrontierRL.Gittins335.RegretLowerBoundSpec := FrontierRL.Gittins335.regret_div_log_eventually_ge
#print axioms FrontierRL.Gittins335.regret_div_log_eventually_ge
example : FrontierRL.Gittins335.GittinsExactAsymptoticOptimalitySpec := FrontierRL.Gittins335.gittins_exact_asymptotic_optimality
#print axioms FrontierRL.Gittins335.gittins_exact_asymptotic_optimality

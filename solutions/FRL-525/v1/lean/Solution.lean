import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Archimedean
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

-- ============================================================================
-- Stage1_Defs
-- ============================================================================

section Stage1_Defs

namespace FrontierRL.StrategicBandits525

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real Topology BigOperators Classical

noncomputable section

-- Section 1: Admissible context pairs and open non-tie regions.

def AdmissiblePair (Δ x y : ℝ) : Prop :=
  x ∈ Set.Icc (-1 : ℝ) 1 ∧ y ∈ Set.Icc (-1 : ℝ) 1 ∧ |x - y| ≤ 1 ∧ (x = y ∨ Δ ≤ |x - y|)

def RPlus (Δ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (-1 : ℝ) 1 ∧ Δ < p.1 - p.2 ∧ p.1 - p.2 < 1}

def RMinus (Δ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (-1 : ℝ) 1 ∧ Δ < p.2 - p.1 ∧ p.2 - p.1 < 1}

def RSet (Δ : ℝ) : Set (ℝ × ℝ) := RPlus Δ ∪ RMinus Δ

lemma isOpen_RPlus (Δ : ℝ) : IsOpen (RPlus Δ) := by
  have h1 : IsOpen {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-1 : ℝ) 1} := isOpen_Ioo.preimage continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-1 : ℝ) 1} := isOpen_Ioo.preimage continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | Δ < p.1 - p.2} :=
    isOpen_lt continuous_const (continuous_fst.sub continuous_snd)
  have h4 : IsOpen {p : ℝ × ℝ | p.1 - p.2 < 1} :=
    isOpen_lt (continuous_fst.sub continuous_snd) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma isOpen_RMinus (Δ : ℝ) : IsOpen (RMinus Δ) := by
  have h1 : IsOpen {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-1 : ℝ) 1} := isOpen_Ioo.preimage continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-1 : ℝ) 1} := isOpen_Ioo.preimage continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | Δ < p.2 - p.1} :=
    isOpen_lt continuous_const (continuous_snd.sub continuous_fst)
  have h4 : IsOpen {p : ℝ × ℝ | p.2 - p.1 < 1} :=
    isOpen_lt (continuous_snd.sub continuous_fst) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma isOpen_RSet (Δ : ℝ) : IsOpen (RSet Δ) :=
  (isOpen_RPlus Δ).union (isOpen_RMinus Δ)

lemma measurableSet_RPlus (Δ : ℝ) : MeasurableSet (RPlus Δ) := (isOpen_RPlus Δ).measurableSet
lemma measurableSet_RMinus (Δ : ℝ) : MeasurableSet (RMinus Δ) := (isOpen_RMinus Δ).measurableSet
lemma measurableSet_RSet (Δ : ℝ) : MeasurableSet (RSet Δ) := (isOpen_RSet Δ).measurableSet

lemma convex_RPlus (Δ : ℝ) : Convex ℝ (RPlus Δ) := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩, hpgl, hpgu⟩
  rcases hq with ⟨⟨hq1l, hq1u⟩, ⟨hq2l, hq2u⟩, hqgl, hqgu⟩
  have hgt : ∀ {u v c : ℝ}, c < u → c < v → c < a * u + b * v := by
    intro u v c hu hv
    have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simp [ha0, hb1, hv]
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h2 : a * c < a * u := mul_lt_mul_of_pos_left hu ha'
      have h3 : b * c ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
      linarith
  have hlt : ∀ {u v c : ℝ}, u < c → v < c → a * u + b * v < c := by
    intro u v c hu hv
    have := hgt (u := -u) (v := -v) (c := -c) (by linarith) (by linarith)
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact hgt hp1l hq1l
  · exact hlt hp1u hq1u
  · exact hgt hp2l hq2l
  · exact hlt hp2u hq2u
  · have hd : (a • p + b • q).1 - (a • p + b • q).2 = a * (p.1 - p.2) + b * (q.1 - q.2) := by
      simp; ring
    rw [hd]; exact hgt hpgl hqgl
  · have hd : (a • p + b • q).1 - (a • p + b • q).2 = a * (p.1 - p.2) + b * (q.1 - q.2) := by
      simp; ring
    rw [hd]; exact hlt hpgu hqgu

lemma convex_RMinus (Δ : ℝ) : Convex ℝ (RMinus Δ) := by
  have heq : RMinus Δ = Prod.swap ⁻¹' RPlus Δ := by
    ext ⟨x, y⟩; simp only [RMinus, RPlus, mem_preimage, mem_setOf_eq, Prod.swap_prod_mk]; tauto
  rw [heq]
  exact (convex_RPlus Δ).linear_preimage
    (LinearMap.prod (LinearMap.snd ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ))

lemma RPlus_nonempty {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) : (RPlus Δ).Nonempty :=
  ⟨((Δ + 1) / 4, -((Δ + 1) / 4)),
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩

lemma RMinus_nonempty {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) : (RMinus Δ).Nonempty :=
  ⟨(-((Δ + 1) / 4), (Δ + 1) / 4),
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩

lemma RSet_nonempty {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) : (RSet Δ).Nonempty :=
  (RPlus_nonempty hΔ0 hΔ1).mono Set.subset_union_left

lemma RPlus_subset_admissible {Δ : ℝ} (hΔ0 : 0 < Δ) {p : ℝ × ℝ} (hp : p ∈ RPlus Δ) :
    AdmissiblePair Δ p.1 p.2 := by
  rcases hp with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩, hgl, hgu⟩
  have habs : |p.1 - p.2| = p.1 - p.2 := abs_of_pos (lt_trans hΔ0 hgl)
  exact ⟨⟨h1l.le, h1u.le⟩, ⟨h2l.le, h2u.le⟩, by rw [habs]; exact hgu.le, Or.inr (by rw [habs]; exact hgl.le)⟩

lemma RMinus_subset_admissible {Δ : ℝ} (hΔ0 : 0 < Δ) {p : ℝ × ℝ} (hp : p ∈ RMinus Δ) :
    AdmissiblePair Δ p.1 p.2 := by
  rcases hp with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩, hgl, hgu⟩
  have habs : |p.1 - p.2| = p.2 - p.1 := by rw [abs_sub_comm]; exact abs_of_pos (lt_trans hΔ0 hgl)
  exact ⟨⟨h1l.le, h1u.le⟩, ⟨h2l.le, h2u.le⟩, by rw [habs]; exact hgu.le, Or.inr (by rw [habs]; exact hgl.le)⟩

lemma RSet_subset_admissible {Δ : ℝ} (hΔ0 : 0 < Δ) {p : ℝ × ℝ} (hp : p ∈ RSet Δ) :
    AdmissiblePair Δ p.1 p.2 :=
  hp.elim (RPlus_subset_admissible hΔ0) (RMinus_subset_admissible hΔ0)

lemma tie_admissible {Δ μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) : AdmissiblePair Δ μ μ :=
  ⟨hμ, hμ, by simp, Or.inl rfl⟩

lemma volume_RSet_pos {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) : 0 < volume (RSet Δ) :=
  (isOpen_RSet Δ).measure_pos volume (RSet_nonempty hΔ0 hΔ1)

lemma volume_RSet_lt_top (Δ : ℝ) : volume (RSet Δ) < ∞ := by
  have hsub : RSet Δ ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    rintro ⟨x, y⟩ (⟨hx, hy, _, _⟩ | ⟨hx, hy, _, _⟩) <;> exact ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩
  calc
    volume (RSet Δ) ≤ volume (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := measure_mono hsub
    _ = volume (Set.Icc (-1 : ℝ) 1) * volume (Set.Icc (-1 : ℝ) 1) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ < ∞ := ENNReal.mul_lt_top (by simp) (by simp)

def unifRSet (Δ : ℝ) : Measure (ℝ × ℝ) :=
  (volume (RSet Δ))⁻¹ • volume.restrict (RSet Δ)

lemma isProbabilityMeasure_unifRSet {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    IsProbabilityMeasure (unifRSet Δ) :=
  ⟨by
    simp only [unifRSet, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (volume_RSet_pos hΔ0 hΔ1).ne' (volume_RSet_lt_top Δ).ne⟩

lemma unifRSet_apply_eq_zero_iff (Δ : ℝ) (s : Set (ℝ × ℝ)) :
    unifRSet Δ s = 0 ↔ volume.restrict (RSet Δ) s = 0 := by
  simp only [unifRSet, Measure.smul_apply, smul_eq_mul, mul_eq_zero]
  have hinv : (volume (RSet Δ))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (volume_RSet_lt_top Δ).ne
  simp [hinv]

lemma ae_unifRSet_iff (Δ : ℝ) {p : ℝ × ℝ → Prop} :
    (∀ᵐ x ∂(unifRSet Δ), p x) ↔ ∀ᵐ x ∂(volume.restrict (RSet Δ)), p x := by
  simp only [ae_iff, unifRSet_apply_eq_zero_iff]

-- Section 2: Sub-Gaussian noise laws and Gaussian density helpers.

def IsSubGaussian (ν : ℝ) (P : Measure ℝ) : Prop :=
  IsProbabilityMeasure P ∧
  Integrable (fun x : ℝ => x) P ∧
  Integrable (fun x : ℝ => x ^ 2) P ∧
  (∀ lam : ℝ, Integrable (fun x : ℝ => Real.exp (lam * x)) P) ∧
  (∫ x, x ∂P = 0) ∧
  (0 < ∫ x, x ^ 2 ∂P) ∧
  (∀ lam : ℝ, ∫ x, Real.exp (lam * x) ∂P ≤ Real.exp (lam ^ 2 * ν ^ 2 / 2))

def gaussVar (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
def gaussPDF (σ x : ℝ) : ℝ := gaussianPDFReal 0 (gaussVar σ) x
def gaussMeasure (σ : ℝ) : Measure ℝ := gaussianReal 0 (gaussVar σ)

lemma gaussVar_ne_zero {σ : ℝ} (hσ : 0 < σ) : gaussVar σ ≠ 0 := by
  intro h
  exact (sq_pos_of_pos hσ).ne' (congr_arg Subtype.val h)

lemma gaussPDF_eq (σ x : ℝ) :
    gaussPDF σ x = (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) := by
  simp [gaussPDF, gaussianPDFReal, gaussVar]

lemma gaussPDF_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < gaussPDF σ x :=
  gaussianPDFReal_pos 0 (gaussVar σ) x (gaussVar_ne_zero hσ)

lemma gaussPDF_nonneg (σ x : ℝ) : 0 ≤ gaussPDF σ x :=
  gaussianPDFReal_nonneg 0 (gaussVar σ) x

lemma gaussPDF_even (σ x : ℝ) : gaussPDF σ (-x) = gaussPDF σ x := by
  simp [gaussPDF, gaussianPDFReal]

@[fun_prop]
lemma measurable_gaussPDF (σ : ℝ) : Measurable (gaussPDF σ) :=
  measurable_gaussianPDFReal 0 (gaussVar σ)

@[fun_prop]
lemma continuous_gaussPDF (σ : ℝ) : Continuous (gaussPDF σ) := by
  unfold gaussPDF gaussianPDFReal; fun_prop

lemma integrable_gaussPDF (σ : ℝ) : Integrable (gaussPDF σ) :=
  integrable_gaussianPDFReal 0 (gaussVar σ)

lemma integral_gaussPDF {σ : ℝ} (hσ : 0 < σ) : ∫ x, gaussPDF σ x = 1 :=
  integral_gaussianPDFReal_eq_one 0 (gaussVar_ne_zero hσ)

instance instIsProbabilityMeasureGaussMeasure (σ : ℝ) : IsProbabilityMeasure (gaussMeasure σ) :=
  instIsProbabilityMeasureGaussianReal 0 (gaussVar σ)

lemma integral_gaussMeasure {σ : ℝ} (hσ : 0 < σ) (f : ℝ → ℝ) :
    ∫ ξ, f ξ ∂(gaussMeasure σ) = ∫ ξ, gaussPDF σ ξ * f ξ := by
  simpa [gaussMeasure, gaussPDF, smul_eq_mul] using
    (integral_gaussianReal_eq_integral_smul (μ := 0) (v := gaussVar σ) (f := f) (gaussVar_ne_zero hσ))

lemma integral_gaussMeasure_shift {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (f : ℝ → ℝ) :
    ∫ ξ, f (μ + ξ) ∂(gaussMeasure σ) = ∫ r, gaussPDF σ (r - μ) * f r := by
  rw [integral_gaussMeasure hσ]
  have h := integral_sub_right_eq_self (μ := volume) (fun r => gaussPDF σ r * f (μ + r)) μ
  simpa [add_sub_cancel] using h.symm

lemma hasDerivAt_gaussPDF {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (gaussPDF σ) (-(x / σ ^ 2) * gaussPDF σ x) x := by
  have hfun : gaussPDF σ = fun u => (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
      Real.exp (-(u ^ 2) / (2 * σ ^ 2)) := funext (gaussPDF_eq σ)
  rw [hfun]
  have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2) / (2 * σ ^ 2)) (-(x / σ ^ 2)) x := by
    have hq := ((by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x).neg).div_const (2 * σ ^ 2)
    convert hq using 1
    have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
    field_simp
  convert (h1.exp).const_mul (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ using 1
  ring

lemma gaussPDF_le_zero {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : gaussPDF σ x ≤ gaussPDF σ 0 := by
  rw [gaussPDF_eq σ x, gaussPDF_eq σ 0]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : 0 ≤ x ^ 2 / (2 * σ ^ 2) := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div]
  rw [neg_div]; linarith

lemma gaussPDF_zero_eq {σ : ℝ} (hσ : 0 < σ) :
    gaussPDF σ 0 = (σ * Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussPDF_eq σ 0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  congr 1
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]

lemma integrable_exp_linear_sub_sq {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * x - x ^ 2 / (2 * σ ^ 2))) := by
  have heq : (fun x : ℝ => Real.exp (c * x - x ^ 2 / (2 * σ ^ 2))) =
      fun x => Real.exp (c ^ 2 * σ ^ 2 / 2) *
        Real.exp (-(2 * σ ^ 2)⁻¹ * (x - c * σ ^ 2) ^ 2) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
    field_simp; ring
  rw [heq]
  exact ((integrable_exp_neg_mul_sq (by positivity)).comp_sub_right (c * σ ^ 2)).const_mul _

lemma integrable_abs_deriv_gaussPDF {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : ℝ => |-(x / σ ^ 2) * gaussPDF σ x|) := by
  have hdom : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (1 / σ ^ 2) *
      (Real.exp (x - x ^ 2 / (2 * σ ^ 2)) + Real.exp (-x - x ^ 2 / (2 * σ ^ 2)))) := by
    have h1 := integrable_exp_linear_sub_sq hσ 1
    have h2 := integrable_exp_linear_sub_sq hσ (-1)
    simp only [one_mul, neg_one_mul] at h1 h2
    exact (h1.add h2).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_neg, abs_of_pos (gaussPDF_pos hσ x), abs_div,
    abs_of_pos (sq_pos_of_pos hσ), gaussPDF_eq σ x]
  have hax : |x| ≤ Real.exp x + Real.exp (-x) := by
    have h1 := Real.add_one_le_exp x
    have h2 := Real.add_one_le_exp (-x)
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_neg hx]; linarith [Real.exp_pos x]
  have hmul : |x| * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) ≤
      Real.exp (x - x ^ 2 / (2 * σ ^ 2)) + Real.exp (-x - x ^ 2 / (2 * σ ^ 2)) := by
    calc
      |x| * Real.exp (-(x ^ 2) / (2 * σ ^ 2))
          ≤ (Real.exp x + Real.exp (-x)) * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) :=
        mul_le_mul_of_nonneg_right hax (Real.exp_pos _).le
      _ = Real.exp (x - x ^ 2 / (2 * σ ^ 2)) + Real.exp (-x - x ^ 2 / (2 * σ ^ 2)) := by
        rw [add_mul, ← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring
  calc
    |x| / σ ^ 2 * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x ^ 2) / (2 * σ ^ 2)))
        = (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (1 / σ ^ 2) *
          (|x| * Real.exp (-(x ^ 2) / (2 * σ ^ 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)

lemma integral_abs_deriv_gaussPDF {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, |-(x / σ ^ 2) * gaussPDF σ x| = 2 / (σ * Real.sqrt (2 * Real.pi)) := by
  have hint := integrable_abs_deriv_gaussPDF hσ
  have hsplit : ∫ x, |-(x / σ ^ 2) * gaussPDF σ x| =
      (∫ x in Iic (0 : ℝ), |-(x / σ ^ 2) * gaussPDF σ x|) +
      (∫ x in Ioi (0 : ℝ), |-(x / σ ^ 2) * gaussPDF σ x|) := by
    have h := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint
    rw [compl_Iic] at h
    exact h.symm
  have hright : ∫ x in Ioi (0 : ℝ), |-(x / σ ^ 2) * gaussPDF σ x| = gaussPDF σ 0 := by
    have hneg_on : ∀ x ∈ Ioi (0 : ℝ), |-(x / σ ^ 2) * gaussPDF σ x| = -(-(x / σ ^ 2) * gaussPDF σ x) := by
      intro x hx
      have h1 : 0 < x / σ ^ 2 := div_pos hx (sq_pos_of_pos hσ)
      have h2 := gaussPDF_pos hσ x
      exact abs_of_nonpos (by nlinarith)
    rw [setIntegral_congr_fun measurableSet_Ioi hneg_on]
    have hftc : Tendsto (fun x => -gaussPDF σ x) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun x : ℝ => x ^ 2 / (2 * σ ^ 2)) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
      have hneg : Tendsto (fun x : ℝ => -(x ^ 2) / (2 * σ ^ 2)) atTop atBot := by
        have := tendsto_neg_atTop_atBot.comp hdiv
        refine this.congr fun x => ?_
        simp [neg_div]
      have h0 : Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * σ ^ 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hneg
      have h1 : Tendsto (fun x : ℝ => -(Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp (-(x ^ 2) / (2 * σ ^ 2))) atTop (𝓝 0) := by
        simpa using h0.const_mul (-(Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹)
      refine h1.congr fun x => ?_
      rw [gaussPDF_eq σ x]; ring
    have hint_r : IntegrableOn (fun x => -(-(x / σ ^ 2) * gaussPDF σ x)) (Ioi 0) :=
      hint.integrableOn.congr_fun (fun x hx => hneg_on x hx) measurableSet_Ioi
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ => (hasDerivAt_gaussPDF hσ x).neg) hint_r hftc
  have hleft : ∫ x in Iic (0 : ℝ), |-(x / σ ^ 2) * gaussPDF σ x| =
      ∫ x in Ioi (0 : ℝ), |-(x / σ ^ 2) * gaussPDF σ x| := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self, ← integral_indicator measurableSet_Ioi]
    congr 1; ext x
    by_cases hx : 0 < x
    · have hx' : -x ∈ Iio (0 : ℝ) := by simp [hx]
      have hx_mem : x ∈ Ioi (0 : ℝ) := hx
      simp only [Set.indicator_of_mem hx', Set.indicator_of_mem hx_mem, gaussPDF_even]
      have : -(-x / σ ^ 2) * gaussPDF σ x = -(-(x / σ ^ 2) * gaussPDF σ x) := by ring
      rw [this, abs_neg]
    · have hx' : -x ∉ Iio (0 : ℝ) := by simp [hx]
      have hx_nmem : x ∉ Ioi (0 : ℝ) := hx
      simp [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx_nmem]
  rw [hsplit, hleft, hright, gaussPDF_zero_eq hσ]; ring

lemma gaussPDF_shift_tv_bound {σ : ℝ} (hσ : 0 < σ) (μ μ' : ℝ) :
    ∫ r, |gaussPDF σ (r - μ) - gaussPDF σ (r - μ')| ≤
      2 / (σ * Real.sqrt (2 * Real.pi)) * |μ - μ'| := by
  wlog hle : μ' ≤ μ generalizing μ μ'
  · simpa [abs_sub_comm] using this μ' μ (le_of_not_ge hle)
  have hdiff : ∀ r : ℝ, |gaussPDF σ (r - μ) - gaussPDF σ (r - μ')| ≤
      ∫ s in Icc μ' μ, |-((r - s) / σ ^ 2) * gaussPDF σ (r - s)| := by
    intro r
    have hftc : gaussPDF σ (r - μ) - gaussPDF σ (r - μ') =
        ∫ s in μ'..μ, -(-((r - s) / σ ^ 2) * gaussPDF σ (r - s)) := by
      have hd : ∀ s ∈ uIcc μ' μ, HasDerivAt (fun u => gaussPDF σ (r - u))
          (-(-((r - s) / σ ^ 2) * gaussPDF σ (r - s))) s := by
        intro s _
        convert (hasDerivAt_gaussPDF hσ (r - s)).comp s
          (by simpa using (hasDerivAt_id s).const_sub r) using 1; ring
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
    rw [hftc, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    have hnorm := norm_integral_le_integral_norm (μ := volume.restrict (Icc μ' μ))
      (fun s => -(-((r - s) / σ ^ 2) * gaussPDF σ (r - s)))
    simpa only [Real.norm_eq_abs, abs_neg] using hnorm
  have hint_prod : Integrable (fun p : ℝ × ℝ => |-((p.1 - p.2) / σ ^ 2) * gaussPDF σ (p.1 - p.2)|)
      (volume.prod (volume.restrict (Icc μ' μ))) := by
    rw [integrable_prod_iff' (by fun_prop)]
    refine ⟨ae_of_all _ fun s => (integrable_abs_deriv_gaussPDF hσ).comp_sub_right s, ?_⟩
    have hconst : (fun s : ℝ => ∫ r, ‖|-((r - s) / σ ^ 2) * gaussPDF σ (r - s)|‖) =
        fun _ => 2 / (σ * Real.sqrt (2 * Real.pi)) := by
      ext s
      simp only [Real.norm_eq_abs, abs_abs]
      rw [integral_sub_right_eq_self (fun u => |-(u / σ ^ 2) * gaussPDF σ u|) s,
        integral_abs_deriv_gaussPDF hσ]
    rw [hconst]
    exact integrableOn_const (by simp)
  have hint_lhs : Integrable (fun r : ℝ => |gaussPDF σ (r - μ) - gaussPDF σ (r - μ')|) :=
    (((integrable_gaussPDF σ).comp_sub_right μ).sub ((integrable_gaussPDF σ).comp_sub_right μ')).abs
  calc
    ∫ r, |gaussPDF σ (r - μ) - gaussPDF σ (r - μ')|
        ≤ ∫ r, ∫ s in Icc μ' μ, |-((r - s) / σ ^ 2) * gaussPDF σ (r - s)| :=
      integral_mono hint_lhs hint_prod.integral_prod_left hdiff
    _ = ∫ s in Icc μ' μ, ∫ r, |-((r - s) / σ ^ 2) * gaussPDF σ (r - s)| :=
      integral_integral_swap hint_prod
    _ = ∫ _s in Icc μ' μ, (2 / (σ * Real.sqrt (2 * Real.pi))) := by
      congr 1; ext s
      rw [integral_sub_right_eq_self (fun u => |-(u / σ ^ 2) * gaussPDF σ u|) s,
        integral_abs_deriv_gaussPDF hσ]
    _ = (2 / (σ * Real.sqrt (2 * Real.pi))) * |μ - μ'| := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hle), mul_comm]

lemma gaussMeasure_shift_lip {σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf0 : ∀ r, 0 ≤ f r) (hfB : ∀ r, f r ≤ B)
    (μ μ' : ℝ) :
    |∫ ξ, f (μ + ξ) ∂(gaussMeasure σ) - ∫ ξ, f (μ' + ξ) ∂(gaussMeasure σ)| ≤
      B / (σ * Real.sqrt (2 * Real.pi)) * |μ - μ'| := by
  rw [integral_gaussMeasure_shift hσ μ, integral_gaussMeasure_shift hσ μ']
  have hint1 : Integrable (fun r => gaussPDF σ (r - μ) * f r) :=
    (((integrable_gaussPDF σ).comp_sub_right μ).mul_const B).mono' (by fun_prop) (ae_of_all _ fun r => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussPDF_nonneg σ _), abs_of_nonneg (hf0 r)]
      exact mul_le_mul_of_nonneg_left (hfB r) (gaussPDF_nonneg σ _))
  have hint2 : Integrable (fun r => gaussPDF σ (r - μ') * f r) :=
    (((integrable_gaussPDF σ).comp_sub_right μ').mul_const B).mono' (by fun_prop) (ae_of_all _ fun r => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussPDF_nonneg σ _), abs_of_nonneg (hf0 r)]
      exact mul_le_mul_of_nonneg_left (hfB r) (gaussPDF_nonneg σ _))
  have h1 : Integrable (fun r => (gaussPDF σ (r - μ) - gaussPDF σ (r - μ')) * (B / 2)) :=
    (((integrable_gaussPDF σ).comp_sub_right μ).sub ((integrable_gaussPDF σ).comp_sub_right μ')).mul_const (B / 2)
  have hshift_zero : ∫ r, (gaussPDF σ (r - μ) - gaussPDF σ (r - μ')) * (B / 2) = 0 := by
    rw [integral_mul_const, integral_sub ((integrable_gaussPDF σ).comp_sub_right μ)
      ((integrable_gaussPDF σ).comp_sub_right μ'),
      integral_sub_right_eq_self (gaussPDF σ) μ, integral_sub_right_eq_self (gaussPDF σ) μ',
      sub_self, zero_mul]
  have hsub : (∫ r, gaussPDF σ (r - μ) * f r) - (∫ r, gaussPDF σ (r - μ') * f r) =
      ∫ r, (gaussPDF σ (r - μ) - gaussPDF σ (r - μ')) * (f r - B / 2) := by
    have hdiff_int : Integrable (fun r => gaussPDF σ (r - μ) * f r - gaussPDF σ (r - μ') * f r) :=
      hint1.sub hint2
    have h2 : (∫ r, (gaussPDF σ (r - μ) * f r - gaussPDF σ (r - μ') * f r)) -
        (∫ r, (gaussPDF σ (r - μ) - gaussPDF σ (r - μ')) * (B / 2)) =
        ∫ r, (gaussPDF σ (r - μ) - gaussPDF σ (r - μ')) * (f r - B / 2) := by
      rw [← integral_sub hdiff_int h1]
      congr 1; ext r; ring
    rw [integral_sub hint1 hint2] at h2
    linarith [hshift_zero, h2]
  rw [hsub]
  have hint_abs : Integrable (fun r => |gaussPDF σ (r - μ) - gaussPDF σ (r - μ')| * (B / 2)) :=
    ((((integrable_gaussPDF σ).comp_sub_right μ).sub
      ((integrable_gaussPDF σ).comp_sub_right μ')).abs).mul_const (B / 2)
  have hint_in : Integrable (fun r => (gaussPDF σ (r - μ) - gaussPDF σ (r - μ')) * (f r - B / 2)) :=
    hint_abs.mono' (by fun_prop) (ae_of_all _ fun r => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hf0 r], by linarith [hfB r]⟩) (abs_nonneg _))
  calc
    |∫ r, (gaussPDF σ (r - μ) - gaussPDF σ (r - μ')) * (f r - B / 2)|
        ≤ ∫ r, |(gaussPDF σ (r - μ) - gaussPDF σ (r - μ')) * (f r - B / 2)| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume)
          (fun r => (gaussPDF σ (r - μ) - gaussPDF σ (r - μ')) * (f r - B / 2))
    _ ≤ ∫ r, |gaussPDF σ (r - μ) - gaussPDF σ (r - μ')| * (B / 2) :=
      integral_mono hint_in.abs hint_abs fun r => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hf0 r], by linarith [hfB r]⟩) (abs_nonneg _)
    _ = (∫ r, |gaussPDF σ (r - μ) - gaussPDF σ (r - μ')|) * (B / 2) := integral_mul_const _ _
    _ ≤ (2 / (σ * Real.sqrt (2 * Real.pi)) * |μ - μ'|) * (B / 2) :=
      mul_le_mul_of_nonneg_right (gaussPDF_shift_tv_bound hσ μ μ') (by positivity)
    _ = B / (σ * Real.sqrt (2 * Real.pi)) * |μ - μ'| := by ring

-- Section 3: Histories, behavioral mechanisms, continuation utilities, and Nash equilibrium.

abbrev PubHist (t : ℕ) := (Fin t → Bool) × (Fin t → ℝ)
abbrev History (t : ℕ) := (Fin t → ℝ × ℝ) × PubHist t

def emptyPubHist : PubHist 0 := (Fin.elim0, Fin.elim0)
def emptyHist : History 0 := (Fin.elim0, emptyPubHist)

def extPubHist {t : ℕ} (ph : PubHist t) (i : Bool) (r : ℝ) : PubHist (t + 1) :=
  (Fin.snoc ph.1 i, Fin.snoc ph.2 r)

def extHist {t : ℕ} (h : History t) (xy : ℝ × ℝ) (i : Bool) (r : ℝ) : History (t + 1) :=
  (Fin.snoc h.1 xy, extPubHist h.2 i r)

def pubMeasure (t : ℕ) : Measure (PubHist t) :=
  (Measure.pi fun _ : Fin t => (Measure.count : Measure Bool)).prod
    (Measure.pi fun _ : Fin t => (volume : Measure ℝ))

def histMeasure (Δ : ℝ) (t : ℕ) : Measure (History t) :=
  (Measure.pi fun _ : Fin t => volume.restrict (RSet Δ)).prod (pubMeasure t)

instance instIsFiniteMeasureCountBool : IsFiniteMeasure (Measure.count : Measure Bool) :=
  ⟨by simp⟩

instance instSigmaFinitePubMeasure (t : ℕ) : SigmaFinite (pubMeasure t) := by
  unfold pubMeasure; infer_instance

instance instIsFiniteMeasureRestrictRSet (Δ : ℝ) :
    IsFiniteMeasure (volume.restrict (RSet Δ)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_RSet_lt_top Δ⟩

instance instSigmaFiniteHistMeasure (Δ : ℝ) (t : ℕ) : SigmaFinite (histMeasure Δ t) := by
  unfold histMeasure; infer_instance

@[fun_prop]
lemma measurable_finSnoc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {t : ℕ}
    {f : β → Fin t → α} {a : β → α} (hf : Measurable f) (ha : Measurable a) :
    Measurable (fun b => (Fin.snoc (f b) (a b) : Fin (t + 1) → α)) := by
  refine measurable_pi_lambda (fun b => (Fin.snoc (f b) (a b) : Fin (t + 1) → α)) fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [Fin.snoc_last] using ha
  · simpa [Fin.snoc_castSucc] using (measurable_pi_apply j).comp hf

@[fun_prop]
lemma measurable_finInit {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {t : ℕ}
    {f : β → Fin (t + 1) → α} (hf : Measurable f) :
    Measurable (fun b => Fin.init (f b)) :=
  measurable_pi_lambda _ fun i => by simpa [Fin.init] using (measurable_pi_apply i.castSucc).comp hf

@[fun_prop]
lemma measurable_extPubHist_comp {β : Type*} [MeasurableSpace β] {t : ℕ}
    {ph : β → PubHist t} {i : β → Bool} {r : β → ℝ}
    (hph : Measurable ph) (hi : Measurable i) (hr : Measurable r) :
    Measurable (fun b => extPubHist (ph b) (i b) (r b)) :=
  (measurable_finSnoc (measurable_fst.comp hph) hi).prodMk
    (measurable_finSnoc (measurable_snd.comp hph) hr)

@[fun_prop]
lemma measurable_extPubHist {t : ℕ} :
    Measurable (fun p : PubHist t × Bool × ℝ => extPubHist p.1 p.2.1 p.2.2) :=
  measurable_extPubHist_comp measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)

@[fun_prop]
lemma measurable_extHist_comp {β : Type*} [MeasurableSpace β] {t : ℕ}
    {h : β → History t} {xy : β → ℝ × ℝ} {i : β → Bool} {r : β → ℝ}
    (hh : Measurable h) (hxy : Measurable xy) (hi : Measurable i) (hr : Measurable r) :
    Measurable (fun b => extHist (h b) (xy b) (i b) (r b)) :=
  (measurable_finSnoc (measurable_fst.comp hh) hxy).prodMk
    (measurable_extPubHist_comp (measurable_snd.comp hh) hi hr)

@[fun_prop]
lemma measurable_extHist {t : ℕ} :
    Measurable (fun p : History t × (ℝ × ℝ) × Bool × ℝ => extHist p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  fun_prop

lemma measurePreserving_snoc {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (t : ℕ) :
    MeasurePreserving (fun p : (Fin t → α) × α => Fin.snoc p.1 p.2)
      ((Measure.pi fun _ : Fin t => μ).prod μ)
      (Measure.pi fun _ : Fin (t + 1) => μ) := by
  have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) => μ) (Fin.last t)).symm
  have h2 := Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin t => μ) (ν := μ)
  convert h1.comp h2 using 1
  ext ⟨f, a⟩ i
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

lemma measurePreserving_prod_interchange {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν₁] [SigmaFinite ν₂] :
    MeasurePreserving (fun p : (α₁ × α₂) × (β₁ × β₂) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) := by
  let f : (α₁ × α₂) × (β₁ × β₂) → (α₁ × β₁) × (α₂ × β₂) := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨hf, ?_⟩
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  rw [Measure.map_apply hf (hA.prod hB), Measure.prod_apply (hf (hA.prod hB))]
  have hlhs : ∀ p : α₁ × α₂,
      (ν₁.prod ν₂) (Prod.mk p ⁻¹' (f ⁻¹' (A ×ˢ B))) =
      ν₁ (Prod.mk p.1 ⁻¹' A) * ν₂ (Prod.mk p.2 ⁻¹' B) := by
    rintro ⟨x, y⟩
    have hset : Prod.mk (x, y) ⁻¹' (f ⁻¹' (A ×ˢ B)) = (Prod.mk x ⁻¹' A) ×ˢ (Prod.mk y ⁻¹' B) := by
      ext ⟨b₁, b₂⟩; simp [f]
    rw [hset, Measure.prod_prod]
  simp_rw [hlhs]
  rw [lintegral_prod_mul
    (measurable_measure_prodMk_left hA).aemeasurable
    (measurable_measure_prodMk_left hB).aemeasurable,
    ← Measure.prod_apply hA, ← Measure.prod_apply hB]

lemma measurePreserving_extPubHist (t : ℕ) :
    MeasurePreserving (fun p : PubHist t × Bool × ℝ => extPubHist p.1 p.2.1 p.2.2)
      ((pubMeasure t).prod ((Measure.count : Measure Bool).prod volume))
      (pubMeasure (t + 1)) :=
  ((measurePreserving_snoc (Measure.count : Measure Bool) t).prod
    (measurePreserving_snoc (volume : Measure ℝ) t)).comp
    (measurePreserving_prod_interchange
      (Measure.pi fun _ : Fin t => (Measure.count : Measure Bool))
      (Measure.pi fun _ : Fin t => (volume : Measure ℝ))
      (Measure.count : Measure Bool)
      (volume : Measure ℝ))

lemma measurePreserving_extHist (Δ : ℝ) (t : ℕ) :
    MeasurePreserving
      (fun p : History t × (ℝ × ℝ) × Bool × ℝ => extHist p.1 p.2.1 p.2.2.1 p.2.2.2)
      ((histMeasure Δ t).prod ((volume.restrict (RSet Δ)).prod ((Measure.count : Measure Bool).prod volume)))
      (histMeasure Δ (t + 1)) :=
  ((measurePreserving_snoc (volume.restrict (RSet Δ)) t).prod
    (measurePreserving_extPubHist t)).comp
    (measurePreserving_prod_interchange
      (Measure.pi fun _ : Fin t => volume.restrict (RSet Δ))
      (pubMeasure t)
      (volume.restrict (RSet Δ))
      ((Measure.count : Measure Bool).prod volume))

structure Mechanism where
  p : (t : ℕ) → History t → ℝ → ℝ → ℝ
  p_meas : ∀ t, Measurable (fun z : History t × ℝ × ℝ => p t z.1 z.2.1 z.2.2)
  p_nonneg : ∀ t h x y, 0 ≤ p t h x y
  p_le_one : ∀ t h x y, p t h x y ≤ 1

lemma Mechanism.p_meas_comp (M : Mechanism) (t : ℕ) {α : Type*} [MeasurableSpace α]
    {h : α → History t} {x y : α → ℝ} (hh : Measurable h) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a => M.p t (h a) (x a) (y a)) :=
  (M.p_meas t).comp (hh.prodMk (hx.prodMk hy))

def piWeight (M : Mechanism) : (t : ℕ) → History t → ℝ
  | 0, _ => 1
  | t + 1, (reps, arms, rews) =>
    let h_prev : History t := (Fin.init reps, Fin.init arms, Fin.init rews)
    let q := M.p t h_prev (reps (Fin.last t)).1 (reps (Fin.last t)).2
    piWeight M t h_prev * (if arms (Fin.last t) then q else 1 - q)

lemma piWeight_extHist (M : Mechanism) {t : ℕ} (h : History t) (xy : ℝ × ℝ) (i : Bool) (r : ℝ) :
    piWeight M (t + 1) (extHist h xy i r) =
      piWeight M t h * (if i then M.p t h xy.1 xy.2 else 1 - M.p t h xy.1 xy.2) := by
  rcases h with ⟨reps, arms, rews⟩
  simp [piWeight, extHist, extPubHist, Fin.init_snoc, Fin.snoc_last]

lemma piWeight_nonneg (M : Mechanism) : ∀ t (h : History t), 0 ≤ piWeight M t h
  | 0, _ => zero_le_one
  | t + 1, (reps, arms, rews) => by
    simp only [piWeight]
    refine mul_nonneg (piWeight_nonneg M t _) ?_
    split_ifs
    · exact M.p_nonneg _ _ _ _
    · linarith [M.p_le_one t (Fin.init reps, Fin.init arms, Fin.init rews)
        (reps (Fin.last t)).1 (reps (Fin.last t)).2]

lemma piWeight_le_one (M : Mechanism) : ∀ t (h : History t), piWeight M t h ≤ 1
  | 0, _ => le_rfl
  | t + 1, (reps, arms, rews) => by
    simp only [piWeight]
    have h1 := piWeight_nonneg M t (Fin.init reps, Fin.init arms, Fin.init rews)
    have h2 := piWeight_le_one M t (Fin.init reps, Fin.init arms, Fin.init rews)
    have h3 : (if arms (Fin.last t) then
        M.p t (Fin.init reps, Fin.init arms, Fin.init rews) (reps (Fin.last t)).1 (reps (Fin.last t)).2
      else
        1 - M.p t (Fin.init reps, Fin.init arms, Fin.init rews) (reps (Fin.last t)).1 (reps (Fin.last t)).2) ≤ 1 := by
      split_ifs
      · exact M.p_le_one _ _ _ _
      · linarith [M.p_nonneg t (Fin.init reps, Fin.init arms, Fin.init rews)
          (reps (Fin.last t)).1 (reps (Fin.last t)).2]
    nlinarith

@[fun_prop]
lemma measurable_piWeight (M : Mechanism) : ∀ t, Measurable (piWeight M t)
  | 0 => measurable_const
  | t + 1 => by
    have hih := measurable_piWeight M t
    have hq : Measurable (fun h : History (t + 1) =>
        M.p t (Fin.init h.1, Fin.init h.2.1, Fin.init h.2.2)
          (h.1 (Fin.last t)).1 (h.1 (Fin.last t)).2) :=
      M.p_meas_comp t (by fun_prop) (by fun_prop) (by fun_prop)
    have hset : MeasurableSet {h : History (t + 1) | h.2.1 (Fin.last t) = true} :=
      (measurableSet_singleton true).preimage (by fun_prop)
    have hbranch : Measurable (fun h : History (t + 1) =>
        if h.2.1 (Fin.last t) then
          M.p t (Fin.init h.1, Fin.init h.2.1, Fin.init h.2.2) (h.1 (Fin.last t)).1 (h.1 (Fin.last t)).2
        else
          1 - M.p t (Fin.init h.1, Fin.init h.2.1, Fin.init h.2.2) (h.1 (Fin.last t)).1 (h.1 (Fin.last t)).2) :=
      Measurable.ite hset hq (measurable_const.sub hq)
    have hprev : Measurable (fun h : History (t + 1) =>
        piWeight M t (Fin.init h.1, Fin.init h.2.1, Fin.init h.2.2)) :=
      hih.comp (by fun_prop)
    exact hprev.mul hbranch

def condUtil (M : Mechanism) (P : Measure ℝ) :
    (t m : ℕ) → History t → (Fin m → ℝ × ℝ) → (Fin m → ℝ × ℝ) → ℝ
  | _, 0, _, _, _ => 0
  | t, m + 1, h, rep, ctx =>
    let x := (rep 0).1
    let y := (rep 0).2
    let μ := (ctx 0).1
    let ν := (ctx 0).2
    let rep' : Fin m → ℝ × ℝ := fun k => rep k.succ
    let ctx' : Fin m → ℝ × ℝ := fun k => ctx k.succ
    let q := M.p t h x y
    q * (1 + ∫ ξ, condUtil M P (t + 1) m (extHist h (x, y) true (μ + ξ)) rep' ctx' ∂P) +
    (1 - q) * ∫ ξ, condUtil M P (t + 1) m (extHist h (x, y) false (ν + ξ)) rep' ctx' ∂P

lemma condUtil_one (M : Mechanism) (P : Measure ℝ) (t : ℕ) (h : History t)
    (rep ctx : Fin 1 → ℝ × ℝ) :
    condUtil M P t 1 h rep ctx = M.p t h (rep 0).1 (rep 0).2 := by
  simp [condUtil]

lemma condUtil_nonneg (M : Mechanism) (P : Measure ℝ) :
    ∀ m t (h : History t) (rep ctx : Fin m → ℝ × ℝ), 0 ≤ condUtil M P t m h rep ctx
  | 0, _, _, _, _ => le_rfl
  | m + 1, t, h, rep, ctx => by
    simp only [condUtil]
    have hq0 := M.p_nonneg t h (rep 0).1 (rep 0).2
    have hq1 := M.p_le_one t h (rep 0).1 (rep 0).2
    have hi1 : 0 ≤ ∫ ξ, condUtil M P (t + 1) m
        (extHist h (rep 0) true ((ctx 0).1 + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P :=
      integral_nonneg fun ξ => condUtil_nonneg M P m (t + 1) _ _ _
    have hi2 : 0 ≤ ∫ ξ, condUtil M P (t + 1) m
        (extHist h (rep 0) false ((ctx 0).2 + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P :=
      integral_nonneg fun ξ => condUtil_nonneg M P m (t + 1) _ _ _
    nlinarith

lemma integrable_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {B : ℝ} (hf : Measurable f) (hbd : ∀ a, |f a| ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ fun a => by
    rw [Real.norm_eq_abs]; exact hbd a)

lemma integral_le_of_le_const {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ a, f a ≤ B) : ∫ a, f a ∂μ ≤ B := by
  by_cases hint : Integrable f μ
  · calc ∫ a, f a ∂μ ≤ ∫ _a, B ∂μ := integral_mono hint (integrable_const B) hbd
      _ = B := by simp
  · rw [integral_undef hint]; exact hB

lemma abs_integral_le_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ a, |f a| ≤ B) : |∫ a, f a ∂μ| ≤ B := by
  calc
    |∫ a, f a ∂μ| ≤ ∫ a, |f a| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f
    _ ≤ B := integral_le_of_le_const hB hbd

lemma condUtil_le (M : Mechanism) (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∀ m t (h : History t) (rep ctx : Fin m → ℝ × ℝ), condUtil M P t m h rep ctx ≤ (m : ℝ)
  | 0, _, _, _, _ => by simp [condUtil]
  | m + 1, t, h, rep, ctx => by
    simp only [condUtil, Nat.cast_add, Nat.cast_one]
    have hq0 := M.p_nonneg t h (rep 0).1 (rep 0).2
    have hq1 := M.p_le_one t h (rep 0).1 (rep 0).2
    have hi1 := integral_le_of_le_const (μ := P) (B := (m : ℝ)) (by positivity)
      fun ξ => condUtil_le M P m (t + 1) (extHist h (rep 0) true ((ctx 0).1 + ξ))
        (fun k => rep k.succ) (fun k => ctx k.succ)
    have hi2 := integral_le_of_le_const (μ := P) (B := (m : ℝ)) (by positivity)
      fun ξ => condUtil_le M P m (t + 1) (extHist h (rep 0) false ((ctx 0).2 + ξ))
        (fun k => rep k.succ) (fun k => ctx k.succ)
    nlinarith

lemma measurable_condUtil (M : Mechanism) (P : Measure ℝ) [SFinite P] :
    ∀ m t, Measurable (fun z : History t × (Fin m → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
      condUtil M P t m z.1 z.2.1 z.2.2)
  | 0, _ => measurable_const
  | m + 1, t => by
    have hih := measurable_condUtil M P m (t + 1)
    have hq : Measurable (fun z : History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) =>
        M.p t z.1 (z.2.1 0).1 (z.2.1 0).2) :=
      M.p_meas_comp t measurable_fst (by fun_prop) (by fun_prop)
    have hf1 : Measurable (fun p : (History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        condUtil M P (t + 1) m
          (extHist p.1.1 (p.1.2.1 0) true ((p.1.2.2 0).1 + p.2))
          (fun k => p.1.2.1 k.succ) (fun k => p.1.2.2 k.succ)) :=
      hih.comp (show Measurable (fun p : (History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
          (extHist p.1.1 (p.1.2.1 0) true ((p.1.2.2 0).1 + p.2),
            ((fun k : Fin m => p.1.2.1 k.succ), (fun k : Fin m => p.1.2.2 k.succ)))) by fun_prop)
    have hf2 : Measurable (fun p : (History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        condUtil M P (t + 1) m
          (extHist p.1.1 (p.1.2.1 0) false ((p.1.2.2 0).2 + p.2))
          (fun k => p.1.2.1 k.succ) (fun k => p.1.2.2 k.succ)) :=
      hih.comp (show Measurable (fun p : (History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
          (extHist p.1.1 (p.1.2.1 0) false ((p.1.2.2 0).2 + p.2),
            ((fun k : Fin m => p.1.2.1 k.succ), (fun k : Fin m => p.1.2.2 k.succ)))) by fun_prop)
    have hi1 := (hf1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    have hi2 := (hf2.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    change Measurable (fun z : History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) =>
      M.p t z.1 (z.2.1 0).1 (z.2.1 0).2 *
        (1 + ∫ ξ, condUtil M P (t + 1) m (extHist z.1 (z.2.1 0) true ((z.2.2 0).1 + ξ))
          (fun k => z.2.1 k.succ) (fun k => z.2.2 k.succ) ∂P) +
      (1 - M.p t z.1 (z.2.1 0).1 (z.2.1 0).2) *
        ∫ ξ, condUtil M P (t + 1) m (extHist z.1 (z.2.1 0) false ((z.2.2 0).2 + ξ))
          (fun k => z.2.1 k.succ) (fun k => z.2.2 k.succ) ∂P)
    exact (hq.mul (measurable_const.add hi1)).add ((measurable_const.sub hq).mul hi2)

def barU1 (M : Mechanism) (Δ : ℝ) (P : Measure ℝ) (t m : ℕ) (h : History t)
    (ctx : Fin m → ℝ × ℝ) : ℝ :=
  ∫ rep, condUtil M P t m h rep ctx ∂(Measure.pi fun _ : Fin m => unifRSet Δ)

lemma barU1_nonneg (M : Mechanism) (Δ : ℝ) (P : Measure ℝ) (t m : ℕ) (h : History t)
    (ctx : Fin m → ℝ × ℝ) : 0 ≤ barU1 M Δ P t m h ctx :=
  integral_nonneg fun rep => condUtil_nonneg M P m t h rep ctx

lemma barU1_le (M : Mechanism) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (P : Measure ℝ) [IsProbabilityMeasure P] (t m : ℕ) (h : History t)
    (ctx : Fin m → ℝ × ℝ) : barU1 M Δ P t m h ctx ≤ (m : ℝ) := by
  haveI := isProbabilityMeasure_unifRSet hΔ0 hΔ1
  exact integral_le_of_le_const (by positivity) fun rep => condUtil_le M P m t h rep ctx

lemma measurable_barU1 (M : Mechanism) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (P : Measure ℝ) [SFinite P] (t m : ℕ) :
    Measurable (fun z : History t × (Fin m → ℝ × ℝ) => barU1 M Δ P t m z.1 z.2) := by
  haveI := isProbabilityMeasure_unifRSet hΔ0 hΔ1
  have hm : Measurable (fun p : (History t × (Fin m → ℝ × ℝ)) × (Fin m → ℝ × ℝ) =>
      condUtil M P t m p.1.1 p.2 p.1.2) :=
    (measurable_condUtil M P m t).comp
      (show Measurable (fun p : (History t × (Fin m → ℝ × ℝ)) × (Fin m → ℝ × ℝ) =>
        (p.1.1, (p.2, p.1.2))) by fun_prop)
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : Fin m => unifRSet Δ)).measurable

def condRegret (M : Mechanism) (P : Measure ℝ) :
    (t m : ℕ) → History t → (Fin m → ℝ × ℝ) → (Fin m → ℝ × ℝ) → ℝ
  | _, 0, _, _, _ => 0
  | t, m + 1, h, rep, ctx =>
    let x := (rep 0).1
    let y := (rep 0).2
    let μ := (ctx 0).1
    let ν := (ctx 0).2
    let rep' : Fin m → ℝ × ℝ := fun k => rep k.succ
    let ctx' : Fin m → ℝ × ℝ := fun k => ctx k.succ
    let q := M.p t h x y
    q * ((max μ ν - μ) + ∫ ξ, condRegret M P (t + 1) m (extHist h (x, y) true (μ + ξ)) rep' ctx' ∂P) +
    (1 - q) * ((max μ ν - ν) + ∫ ξ, condRegret M P (t + 1) m (extHist h (x, y) false (ν + ξ)) rep' ctx' ∂P)

def regretTruthful (M : Mechanism) (T : ℕ) (ctx : Fin T → ℝ × ℝ) (P : Measure ℝ) : ℝ :=
  condRegret M P 0 T emptyHist ctx ctx

lemma condRegret_nonneg (M : Mechanism) (P : Measure ℝ) :
    ∀ m t (h : History t) (rep ctx : Fin m → ℝ × ℝ), 0 ≤ condRegret M P t m h rep ctx
  | 0, _, _, _, _ => le_rfl
  | m + 1, t, h, rep, ctx => by
    simp only [condRegret]
    have hq0 := M.p_nonneg t h (rep 0).1 (rep 0).2
    have hq1 := M.p_le_one t h (rep 0).1 (rep 0).2
    have h1 : 0 ≤ max (ctx 0).1 (ctx 0).2 - (ctx 0).1 := sub_nonneg.mpr (le_max_left _ _)
    have h2 : 0 ≤ max (ctx 0).1 (ctx 0).2 - (ctx 0).2 := sub_nonneg.mpr (le_max_right _ _)
    have hi1 : 0 ≤ ∫ ξ, condRegret M P (t + 1) m
        (extHist h (rep 0) true ((ctx 0).1 + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P :=
      integral_nonneg fun ξ => condRegret_nonneg M P m (t + 1) _ _ _
    have hi2 : 0 ≤ ∫ ξ, condRegret M P (t + 1) m
        (extHist h (rep 0) false ((ctx 0).2 + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P :=
      integral_nonneg fun ξ => condRegret_nonneg M P m (t + 1) _ _ _
    nlinarith

lemma condRegret_le (M : Mechanism) (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∀ m t (h : History t) (rep ctx : Fin m → ℝ × ℝ),
      (∀ k, |(ctx k).1 - (ctx k).2| ≤ 1) → condRegret M P t m h rep ctx ≤ (m : ℝ)
  | 0, _, _, _, _, _ => by simp [condRegret]
  | m + 1, t, h, rep, ctx, hgap => by
    simp only [condRegret, Nat.cast_add, Nat.cast_one]
    have hq0 := M.p_nonneg t h (rep 0).1 (rep 0).2
    have hq1 := M.p_le_one t h (rep 0).1 (rep 0).2
    have hg0 := abs_le.mp (hgap 0)
    have h1 : max (ctx 0).1 (ctx 0).2 - (ctx 0).1 ≤ 1 := by
      rcases le_total (ctx 0).1 (ctx 0).2 with hle | hle
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hle]; linarith
    have h2 : max (ctx 0).1 (ctx 0).2 - (ctx 0).2 ≤ 1 := by
      rcases le_total (ctx 0).1 (ctx 0).2 with hle | hle
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hle]; linarith
    have hi1 := integral_le_of_le_const (μ := P) (B := (m : ℝ)) (by positivity)
      fun ξ => condRegret_le M P m (t + 1) (extHist h (rep 0) true ((ctx 0).1 + ξ))
        (fun k => rep k.succ) (fun k => ctx k.succ) (fun k => hgap k.succ)
    have hi2 := integral_le_of_le_const (μ := P) (B := (m : ℝ)) (by positivity)
      fun ξ => condRegret_le M P m (t + 1) (extHist h (rep 0) false ((ctx 0).2 + ξ))
        (fun k => rep k.succ) (fun k => ctx k.succ) (fun k => hgap k.succ)
    nlinarith

lemma measurable_condRegret (M : Mechanism) (P : Measure ℝ) [SFinite P] :
    ∀ m t, Measurable (fun z : History t × (Fin m → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
      condRegret M P t m z.1 z.2.1 z.2.2)
  | 0, _ => measurable_const
  | m + 1, t => by
    have hih := measurable_condRegret M P m (t + 1)
    have hq : Measurable (fun z : History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) =>
        M.p t z.1 (z.2.1 0).1 (z.2.1 0).2) :=
      M.p_meas_comp t measurable_fst (by fun_prop) (by fun_prop)
    have hμ : Measurable (fun z : History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) => (z.2.2 0).1) := by fun_prop
    have hν : Measurable (fun z : History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) => (z.2.2 0).2) := by fun_prop
    have hf1 : Measurable (fun p : (History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        condRegret M P (t + 1) m
          (extHist p.1.1 (p.1.2.1 0) true ((p.1.2.2 0).1 + p.2))
          (fun k => p.1.2.1 k.succ) (fun k => p.1.2.2 k.succ)) :=
      hih.comp (show Measurable (fun p : (History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
          (extHist p.1.1 (p.1.2.1 0) true ((p.1.2.2 0).1 + p.2),
            ((fun k : Fin m => p.1.2.1 k.succ), (fun k : Fin m => p.1.2.2 k.succ)))) by fun_prop)
    have hf2 : Measurable (fun p : (History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        condRegret M P (t + 1) m
          (extHist p.1.1 (p.1.2.1 0) false ((p.1.2.2 0).2 + p.2))
          (fun k => p.1.2.1 k.succ) (fun k => p.1.2.2 k.succ)) :=
      hih.comp (show Measurable (fun p : (History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
          (extHist p.1.1 (p.1.2.1 0) false ((p.1.2.2 0).2 + p.2),
            ((fun k : Fin m => p.1.2.1 k.succ), (fun k : Fin m => p.1.2.2 k.succ)))) by fun_prop)
    have hi1 := (hf1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    have hi2 := (hf2.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    change Measurable (fun z : History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) =>
      M.p t z.1 (z.2.1 0).1 (z.2.1 0).2 * (((max (z.2.2 0).1 (z.2.2 0).2) - (z.2.2 0).1) +
        ∫ ξ, condRegret M P (t + 1) m (extHist z.1 (z.2.1 0) true ((z.2.2 0).1 + ξ))
          (fun k => z.2.1 k.succ) (fun k => z.2.2 k.succ) ∂P) +
      (1 - M.p t z.1 (z.2.1 0).1 (z.2.1 0).2) * (((max (z.2.2 0).1 (z.2.2 0).2) - (z.2.2 0).2) +
        ∫ ξ, condRegret M P (t + 1) m (extHist z.1 (z.2.1 0) false ((z.2.2 0).2 + ξ))
          (fun k => z.2.1 k.succ) (fun k => z.2.2 k.succ) ∂P))
    exact (hq.mul (((hμ.max hν).sub hμ).add hi1)).add
      ((measurable_const.sub hq).mul (((hμ.max hν).sub hν).add hi2))

lemma condUtil_ge_sub_regret (M : Mechanism) (P : Measure ℝ) [IsProbabilityMeasure P]
    {Δ : ℝ} (hΔ0 : 0 < Δ) :
    ∀ m t (h : History t) (rep ctx : Fin m → ℝ × ℝ),
      (∀ k, AdmissiblePair Δ (ctx k).1 (ctx k).2) →
      (∑ k : Fin m, if (ctx k).2 < (ctx k).1 then (1 : ℝ) else 0) -
        condRegret M P t m h rep ctx / Δ ≤ condUtil M P t m h rep ctx
  | 0, _, _, _, _, _ => by simp [condUtil, condRegret]
  | m + 1, t, h, rep, ctx, hadm => by
    simp only [condUtil, condRegret, Fin.sum_univ_succ]
    set q := M.p t h (rep 0).1 (rep 0).2
    have hq0 : 0 ≤ q := M.p_nonneg t h (rep 0).1 (rep 0).2
    have hq1 : q ≤ 1 := M.p_le_one t h (rep 0).1 (rep 0).2
    have h1q : 0 ≤ 1 - q := by linarith
    have hadm' : ∀ k : Fin m, AdmissiblePair Δ (ctx k.succ).1 (ctx k.succ).2 := fun k => hadm k.succ
    set S' : ℝ := ∑ k : Fin m, if (ctx k.succ).2 < (ctx k.succ).1 then (1 : ℝ) else 0
    have hint_u : ∀ (b : Bool) (c : ℝ), Integrable (fun ξ => condUtil M P (t + 1) m
        (extHist h (rep 0) b (c + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ)) P := fun b c =>
      integrable_of_bounded (B := (m : ℝ))
        ((measurable_condUtil M P m (t + 1)).comp (show Measurable (fun ξ : ℝ =>
          (extHist h (rep 0) b (c + ξ), ((fun k : Fin m => rep k.succ), (fun k : Fin m => ctx k.succ)))) by fun_prop))
        (fun ξ => by rw [abs_of_nonneg (condUtil_nonneg M P m (t + 1) _ _ _)]; exact condUtil_le M P m (t + 1) _ _ _)
    have hint_r : ∀ (b : Bool) (c : ℝ), Integrable (fun ξ => condRegret M P (t + 1) m
        (extHist h (rep 0) b (c + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ)) P := fun b c =>
      integrable_of_bounded (B := (m : ℝ))
        ((measurable_condRegret M P m (t + 1)).comp (show Measurable (fun ξ : ℝ =>
          (extHist h (rep 0) b (c + ξ), ((fun k : Fin m => rep k.succ), (fun k : Fin m => ctx k.succ)))) by fun_prop))
        (fun ξ => by
          rw [abs_of_nonneg (condRegret_nonneg M P m (t + 1) _ _ _)]
          exact condRegret_le M P m (t + 1) _ _ _ (fun k => (hadm' k).2.2.1))
    have hih : ∀ (b : Bool) (c : ℝ),
        S' - (∫ ξ, condRegret M P (t + 1) m (extHist h (rep 0) b (c + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P) / Δ ≤
        ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (c + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P := by
      intro b c
      have := integral_mono ((integrable_const S').sub ((hint_r b c).div_const Δ)) (hint_u b c)
        (fun ξ => condUtil_ge_sub_regret M P hΔ0 m (t + 1) _ _ _ hadm')
      simpa [integral_sub (integrable_const S') ((hint_r b c).div_const Δ), integral_div] using this
    have hround0 : (if (ctx 0).2 < (ctx 0).1 then (1 : ℝ) else 0) -
        (q * (max (ctx 0).1 (ctx 0).2 - (ctx 0).1) + (1 - q) * (max (ctx 0).1 (ctx 0).2 - (ctx 0).2)) / Δ ≤ q := by
      split_ifs with hlt
      · have hmax : max (ctx 0).1 (ctx 0).2 = (ctx 0).1 := max_eq_left hlt.le
        have hgap0 : Δ ≤ (ctx 0).1 - (ctx 0).2 := by
          rcases (hadm 0).2.2.2 with heq | hg
          · linarith
          · rwa [abs_of_pos (sub_pos.mpr hlt)] at hg
        rw [hmax, sub_self, mul_zero, zero_add]
        have : 1 - q ≤ (1 - q) * ((ctx 0).1 - (ctx 0).2) / Δ := by
          rw [le_div_iff₀ hΔ0]
          nlinarith [mul_le_mul_of_nonneg_left hgap0 h1q]
        linarith
      · have h1 : 0 ≤ max (ctx 0).1 (ctx 0).2 - (ctx 0).1 := sub_nonneg.mpr (le_max_left _ _)
        have h2 : 0 ≤ max (ctx 0).1 (ctx 0).2 - (ctx 0).2 := sub_nonneg.mpr (le_max_right _ _)
        have hnn : 0 ≤ (q * (max (ctx 0).1 (ctx 0).2 - (ctx 0).1) +
            (1 - q) * (max (ctx 0).1 (ctx 0).2 - (ctx 0).2)) / Δ := div_nonneg (by nlinarith) hΔ0.le
        linarith
    have hcomb1 := mul_le_mul_of_nonneg_left (hih true (ctx 0).1) hq0
    have hcomb2 := mul_le_mul_of_nonneg_left (hih false (ctx 0).2) h1q
    have halg : (q * (max (ctx 0).1 (ctx 0).2 - (ctx 0).1 + ∫ ξ, condRegret M P (t + 1) m
          (extHist h (rep 0) true ((ctx 0).1 + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P) +
        (1 - q) * (max (ctx 0).1 (ctx 0).2 - (ctx 0).2 + ∫ ξ, condRegret M P (t + 1) m
          (extHist h (rep 0) false ((ctx 0).2 + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P)) / Δ =
        (q * (max (ctx 0).1 (ctx 0).2 - (ctx 0).1) + (1 - q) * (max (ctx 0).1 (ctx 0).2 - (ctx 0).2)) / Δ +
        q * ((∫ ξ, condRegret M P (t + 1) m
          (extHist h (rep 0) true ((ctx 0).1 + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P) / Δ) +
        (1 - q) * ((∫ ξ, condRegret M P (t + 1) m
          (extHist h (rep 0) false ((ctx 0).2 + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P) / Δ) := by ring
    linarith

lemma condUtil_le_add_regret (M : Mechanism) (P : Measure ℝ) [IsProbabilityMeasure P]
    {Δ : ℝ} (hΔ0 : 0 < Δ) :
    ∀ m t (h : History t) (rep ctx : Fin m → ℝ × ℝ),
      (∀ k, AdmissiblePair Δ (ctx k).1 (ctx k).2) →
      (∀ k, (ctx k).1 ≠ (ctx k).2) →
      condUtil M P t m h rep ctx ≤
        (∑ k : Fin m, if (ctx k).2 < (ctx k).1 then (1 : ℝ) else 0) +
        condRegret M P t m h rep ctx / Δ
  | 0, _, _, _, _, _, _ => by simp [condUtil, condRegret]
  | m + 1, t, h, rep, ctx, hadm, hne => by
    simp only [condUtil, condRegret, Fin.sum_univ_succ]
    set q := M.p t h (rep 0).1 (rep 0).2
    have hq0 : 0 ≤ q := M.p_nonneg t h (rep 0).1 (rep 0).2
    have hq1 : q ≤ 1 := M.p_le_one t h (rep 0).1 (rep 0).2
    have h1q : 0 ≤ 1 - q := by linarith
    have hadm' : ∀ k : Fin m, AdmissiblePair Δ (ctx k.succ).1 (ctx k.succ).2 := fun k => hadm k.succ
    have hne' : ∀ k : Fin m, (ctx k.succ).1 ≠ (ctx k.succ).2 := fun k => hne k.succ
    set S' : ℝ := ∑ k : Fin m, if (ctx k.succ).2 < (ctx k.succ).1 then (1 : ℝ) else 0
    have hint_u : ∀ (b : Bool) (c : ℝ), Integrable (fun ξ => condUtil M P (t + 1) m
        (extHist h (rep 0) b (c + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ)) P := fun b c =>
      integrable_of_bounded (B := (m : ℝ))
        ((measurable_condUtil M P m (t + 1)).comp (show Measurable (fun ξ : ℝ =>
          (extHist h (rep 0) b (c + ξ), ((fun k : Fin m => rep k.succ), (fun k : Fin m => ctx k.succ)))) by fun_prop))
        (fun ξ => by rw [abs_of_nonneg (condUtil_nonneg M P m (t + 1) _ _ _)]; exact condUtil_le M P m (t + 1) _ _ _)
    have hint_r : ∀ (b : Bool) (c : ℝ), Integrable (fun ξ => condRegret M P (t + 1) m
        (extHist h (rep 0) b (c + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ)) P := fun b c =>
      integrable_of_bounded (B := (m : ℝ))
        ((measurable_condRegret M P m (t + 1)).comp (show Measurable (fun ξ : ℝ =>
          (extHist h (rep 0) b (c + ξ), ((fun k : Fin m => rep k.succ), (fun k : Fin m => ctx k.succ)))) by fun_prop))
        (fun ξ => by
          rw [abs_of_nonneg (condRegret_nonneg M P m (t + 1) _ _ _)]
          exact condRegret_le M P m (t + 1) _ _ _ (fun k => (hadm' k).2.2.1))
    have hih : ∀ (b : Bool) (c : ℝ),
        ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (c + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P ≤
        S' + (∫ ξ, condRegret M P (t + 1) m (extHist h (rep 0) b (c + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P) / Δ := by
      intro b c
      have := integral_mono (hint_u b c) ((integrable_const S').add ((hint_r b c).div_const Δ))
        (fun ξ => condUtil_le_add_regret M P hΔ0 m (t + 1) _ _ _ hadm' hne')
      simpa [integral_add (integrable_const S') ((hint_r b c).div_const Δ), integral_div] using this
    have hround0 : q ≤ (if (ctx 0).2 < (ctx 0).1 then (1 : ℝ) else 0) +
        (q * (max (ctx 0).1 (ctx 0).2 - (ctx 0).1) + (1 - q) * (max (ctx 0).1 (ctx 0).2 - (ctx 0).2)) / Δ := by
      split_ifs with hlt
      · have h1 : 0 ≤ max (ctx 0).1 (ctx 0).2 - (ctx 0).1 := sub_nonneg.mpr (le_max_left _ _)
        have h2 : 0 ≤ max (ctx 0).1 (ctx 0).2 - (ctx 0).2 := sub_nonneg.mpr (le_max_right _ _)
        have hnn : 0 ≤ (q * (max (ctx 0).1 (ctx 0).2 - (ctx 0).1) +
            (1 - q) * (max (ctx 0).1 (ctx 0).2 - (ctx 0).2)) / Δ := div_nonneg (by nlinarith) hΔ0.le
        linarith
      · have hlt' : (ctx 0).1 < (ctx 0).2 := lt_of_le_of_ne (le_of_not_gt hlt) (hne 0)
        have hmax : max (ctx 0).1 (ctx 0).2 = (ctx 0).2 := max_eq_right hlt'.le
        have hgap0 : Δ ≤ (ctx 0).2 - (ctx 0).1 := by
          rcases (hadm 0).2.2.2 with heq | hg
          · exact absurd heq (hne 0)
          · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt')] at hg; exact hg
        rw [hmax, sub_self, mul_zero, add_zero, zero_add, le_div_iff₀ hΔ0]
        nlinarith [mul_le_mul_of_nonneg_left hgap0 hq0]
    have hcomb1 := mul_le_mul_of_nonneg_left (hih true (ctx 0).1) hq0
    have hcomb2 := mul_le_mul_of_nonneg_left (hih false (ctx 0).2) h1q
    have halg : (q * (max (ctx 0).1 (ctx 0).2 - (ctx 0).1 + ∫ ξ, condRegret M P (t + 1) m
          (extHist h (rep 0) true ((ctx 0).1 + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P) +
        (1 - q) * (max (ctx 0).1 (ctx 0).2 - (ctx 0).2 + ∫ ξ, condRegret M P (t + 1) m
          (extHist h (rep 0) false ((ctx 0).2 + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P)) / Δ =
        (q * (max (ctx 0).1 (ctx 0).2 - (ctx 0).1) + (1 - q) * (max (ctx 0).1 (ctx 0).2 - (ctx 0).2)) / Δ +
        q * ((∫ ξ, condRegret M P (t + 1) m
          (extHist h (rep 0) true ((ctx 0).1 + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P) / Δ) +
        (1 - q) * ((∫ ξ, condRegret M P (t + 1) m
          (extHist h (rep 0) false ((ctx 0).2 + ξ)) (fun k => rep k.succ) (fun k => ctx k.succ) ∂P) / Δ) := by ring
    linarith

-- Section 4: History-dependent strategies, exact truthful NE, and conditional IC extraction.

structure Strategy where
  act : (t : ℕ) → PubHist t → ℝ
  act_meas : ∀ t, Measurable (act t)
  act_mem : ∀ t ph, act t ph ∈ Set.Icc (-1 : ℝ) 1

def strategyUtil (M : Mechanism) (P : Measure ℝ) (σ₁ σ₂ : Strategy) :
    (t m : ℕ) → History t → (Fin m → ℝ × ℝ) → ℝ
  | _, 0, _, _ => 0
  | t, m + 1, h, ctx =>
    let x := σ₁.act t h.2
    let y := σ₂.act t h.2
    let μ := (ctx 0).1
    let ν := (ctx 0).2
    let ctx' : Fin m → ℝ × ℝ := fun k => ctx k.succ
    let q := M.p t h x y
    q * (1 + ∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m (extHist h (x, y) true (μ + ξ)) ctx' ∂P) +
    (1 - q) * ∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m (extHist h (x, y) false (ν + ξ)) ctx' ∂P

lemma strategyUtil_nonneg (M : Mechanism) (P : Measure ℝ) (σ₁ σ₂ : Strategy) :
    ∀ m t (h : History t) (ctx : Fin m → ℝ × ℝ), 0 ≤ strategyUtil M P σ₁ σ₂ t m h ctx
  | 0, _, _, _ => le_rfl
  | m + 1, t, h, ctx => by
    simp only [strategyUtil]
    have hq0 := M.p_nonneg t h (σ₁.act t h.2) (σ₂.act t h.2)
    have hq1 := M.p_le_one t h (σ₁.act t h.2) (σ₂.act t h.2)
    have hi1 : 0 ≤ ∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m
        (extHist h (σ₁.act t h.2, σ₂.act t h.2) true ((ctx 0).1 + ξ)) (fun k => ctx k.succ) ∂P :=
      integral_nonneg fun ξ => strategyUtil_nonneg M P σ₁ σ₂ m (t + 1) _ _
    have hi2 : 0 ≤ ∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m
        (extHist h (σ₁.act t h.2, σ₂.act t h.2) false ((ctx 0).2 + ξ)) (fun k => ctx k.succ) ∂P :=
      integral_nonneg fun ξ => strategyUtil_nonneg M P σ₁ σ₂ m (t + 1) _ _
    nlinarith

lemma strategyUtil_le (M : Mechanism) (P : Measure ℝ) [IsProbabilityMeasure P] (σ₁ σ₂ : Strategy) :
    ∀ m t (h : History t) (ctx : Fin m → ℝ × ℝ), strategyUtil M P σ₁ σ₂ t m h ctx ≤ (m : ℝ)
  | 0, _, _, _ => by simp [strategyUtil]
  | m + 1, t, h, ctx => by
    simp only [strategyUtil, Nat.cast_add, Nat.cast_one]
    have hq0 := M.p_nonneg t h (σ₁.act t h.2) (σ₂.act t h.2)
    have hq1 := M.p_le_one t h (σ₁.act t h.2) (σ₂.act t h.2)
    have hi1 := integral_le_of_le_const (μ := P) (B := (m : ℝ)) (by positivity)
      fun ξ => strategyUtil_le M P σ₁ σ₂ m (t + 1)
        (extHist h (σ₁.act t h.2, σ₂.act t h.2) true ((ctx 0).1 + ξ)) (fun k => ctx k.succ)
    have hi2 := integral_le_of_le_const (μ := P) (B := (m : ℝ)) (by positivity)
      fun ξ => strategyUtil_le M P σ₁ σ₂ m (t + 1)
        (extHist h (σ₁.act t h.2, σ₂.act t h.2) false ((ctx 0).2 + ξ)) (fun k => ctx k.succ)
    nlinarith

lemma measurable_strategyUtil (M : Mechanism) (P : Measure ℝ) [SFinite P] (σ₁ σ₂ : Strategy) :
    ∀ m t, Measurable (fun z : History t × (Fin m → ℝ × ℝ) => strategyUtil M P σ₁ σ₂ t m z.1 z.2)
  | 0, _ => measurable_const
  | m + 1, t => by
    have hih := measurable_strategyUtil M P σ₁ σ₂ m (t + 1)
    have hx : Measurable (fun z : History t × (Fin (m + 1) → ℝ × ℝ) => σ₁.act t z.1.2) :=
      (σ₁.act_meas t).comp (by fun_prop)
    have hy : Measurable (fun z : History t × (Fin (m + 1) → ℝ × ℝ) => σ₂.act t z.1.2) :=
      (σ₂.act_meas t).comp (by fun_prop)
    have hq : Measurable (fun z : History t × (Fin (m + 1) → ℝ × ℝ) =>
        M.p t z.1 (σ₁.act t z.1.2) (σ₂.act t z.1.2)) :=
      M.p_meas_comp t measurable_fst hx hy
    have hf1 : Measurable (fun p : (History t × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        strategyUtil M P σ₁ σ₂ (t + 1) m
          (extHist p.1.1 (σ₁.act t p.1.1.2, σ₂.act t p.1.1.2) true ((p.1.2 0).1 + p.2))
          (fun k => p.1.2 k.succ)) :=
      hih.comp ((measurable_extHist.comp ((measurable_fst.comp measurable_fst).prodMk
        (((hx.comp measurable_fst).prodMk (hy.comp measurable_fst)).prodMk
          (measurable_const.prodMk (by fun_prop))))).prodMk (by fun_prop))
    have hf2 : Measurable (fun p : (History t × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        strategyUtil M P σ₁ σ₂ (t + 1) m
          (extHist p.1.1 (σ₁.act t p.1.1.2, σ₂.act t p.1.1.2) false ((p.1.2 0).2 + p.2))
          (fun k => p.1.2 k.succ)) :=
      hih.comp ((measurable_extHist.comp ((measurable_fst.comp measurable_fst).prodMk
        (((hx.comp measurable_fst).prodMk (hy.comp measurable_fst)).prodMk
          (measurable_const.prodMk (by fun_prop))))).prodMk (by fun_prop))
    have hi1 := (hf1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    have hi2 := (hf2.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    change Measurable (fun z : History t × (Fin (m + 1) → ℝ × ℝ) =>
      M.p t z.1 (σ₁.act t z.1.2) (σ₂.act t z.1.2) *
        (1 + ∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m
          (extHist z.1 (σ₁.act t z.1.2, σ₂.act t z.1.2) true ((z.2 0).1 + ξ)) (fun k => z.2 k.succ) ∂P) +
      (1 - M.p t z.1 (σ₁.act t z.1.2) (σ₂.act t z.1.2)) *
        ∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m
          (extHist z.1 (σ₁.act t z.1.2, σ₂.act t z.1.2) false ((z.2 0).2 + ξ)) (fun k => z.2 k.succ) ∂P)
    exact (hq.mul (measurable_const.add hi1)).add ((measurable_const.sub hq).mul hi2)

def truthful1 {T : ℕ} (ctx : Fin T → ℝ × ℝ) (hctx : ∀ s, (ctx s).1 ∈ Set.Icc (-1 : ℝ) 1) :
    Strategy where
  act s _ := if h : s < T then (ctx ⟨s, h⟩).1 else 0
  act_meas _ := measurable_const
  act_mem s _ := by split_ifs with h; exact hctx ⟨s, h⟩; constructor <;> norm_num

def truthful2 {T : ℕ} (ctx : Fin T → ℝ × ℝ) (hctx : ∀ s, (ctx s).2 ∈ Set.Icc (-1 : ℝ) 1) :
    Strategy where
  act s _ := if h : s < T then (ctx ⟨s, h⟩).2 else 0
  act_meas _ := measurable_const
  act_mem s _ := by split_ifs with h; exact hctx ⟨s, h⟩; constructor <;> norm_num

lemma strategyUtil_truthful_aux (M : Mechanism) (P : Measure ℝ) {T : ℕ}
    (ctx : Fin T → ℝ × ℝ) (h1 : ∀ s, (ctx s).1 ∈ Set.Icc (-1 : ℝ) 1)
    (h2 : ∀ s, (ctx s).2 ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ m t (ht : t + m = T) (h : History t),
      strategyUtil M P (truthful1 ctx h1) (truthful2 ctx h2) t m h
        (fun k => ctx ⟨t + k.1, by omega⟩) =
      condUtil M P t m h (fun k => ctx ⟨t + k.1, by omega⟩) (fun k => ctx ⟨t + k.1, by omega⟩)
  | 0, _, _, _ => rfl
  | m + 1, t, ht, h => by
    simp only [strategyUtil, condUtil]
    have ht0 : t < T := by omega
    have hx : (truthful1 ctx h1).act t h.2 = (ctx ⟨t, ht0⟩).1 := by simp [truthful1, ht0]
    have hy : (truthful2 ctx h2).act t h.2 = (ctx ⟨t, ht0⟩).2 := by simp [truthful2, ht0]
    simp only [hx, hy, Fin.val_zero, add_zero]
    have htail_eq : (fun k : Fin m => ctx ⟨t + k.succ.1, by omega⟩) =
        (fun k : Fin m => ctx ⟨(t + 1) + k.1, by omega⟩) := by
      funext k; congr 1; ext; simp only [Fin.val_succ]; omega
    congr 1
    · congr 1; congr 1; congr 1; ext ξ
      rw [htail_eq]; exact strategyUtil_truthful_aux M P ctx h1 h2 m (t + 1) (by omega) _
    · congr 1; congr 1; ext ξ
      rw [htail_eq]; exact strategyUtil_truthful_aux M P ctx h1 h2 m (t + 1) (by omega) _

lemma strategyUtil_truthful (M : Mechanism) (P : Measure ℝ) {T : ℕ}
    (ctx : Fin T → ℝ × ℝ) (h1 : ∀ s, (ctx s).1 ∈ Set.Icc (-1 : ℝ) 1)
    (h2 : ∀ s, (ctx s).2 ∈ Set.Icc (-1 : ℝ) 1) :
    strategyUtil M P (truthful1 ctx h1) (truthful2 ctx h2) 0 T emptyHist ctx =
      condUtil M P 0 T emptyHist ctx ctx := by
  have h := strategyUtil_truthful_aux M P ctx h1 h2 T 0 (by omega) emptyHist
  have heq : (fun k : Fin T => ctx ⟨0 + k.1, by omega⟩) = ctx := by ext k <;> simp
  rwa [heq] at h

def IsTruthfulNE (M : Mechanism) (Δ ν : ℝ) (T : ℕ) : Prop :=
  ∀ (ctx : Fin T → ℝ × ℝ) (hadm : ∀ s, AdmissiblePair Δ (ctx s).1 (ctx s).2)
    (P : Measure ℝ), IsSubGaussian ν P →
    (∀ σ₁ : Strategy,
      strategyUtil M P σ₁ (truthful2 ctx fun s => (hadm s).2.1) 0 T emptyHist ctx ≤
      condUtil M P 0 T emptyHist ctx ctx) ∧
    (∀ σ₂ : Strategy,
      condUtil M P 0 T emptyHist ctx ctx ≤
      strategyUtil M P (truthful1 ctx fun s => (hadm s).1) σ₂ 0 T emptyHist ctx)

-- Prefix unrolling for single-round deviations when P has strictly positive Lebesgue density fP.

def prodDensity (fP : ℝ → ℝ) : (t : ℕ) → (Fin t → ℝ × ℝ) → PubHist t → ℝ
  | 0, _, _ => 1
  | t + 1, pref, (arms, rews) =>
    prodDensity fP t (Fin.init pref) (Fin.init arms, Fin.init rews) *
      fP (rews (Fin.last t) - if arms (Fin.last t) then (pref (Fin.last t)).1 else (pref (Fin.last t)).2)

lemma prodDensity_ext {fP : ℝ → ℝ} {t : ℕ} (pref : Fin t → ℝ × ℝ) (xy : ℝ × ℝ)
    (ph : PubHist t) (i : Bool) (r : ℝ) :
    prodDensity fP (t + 1) (Fin.snoc pref xy) (extPubHist ph i r) =
      prodDensity fP t pref ph * fP (r - if i then xy.1 else xy.2) := by
  rcases ph with ⟨arms, rews⟩
  simp [prodDensity, extPubHist, Fin.init_snoc, Fin.snoc_last]

lemma prodDensity_pos {fP : ℝ → ℝ} (hfP : ∀ r, 0 < fP r) :
    ∀ t (pref : Fin t → ℝ × ℝ) (ph : PubHist t), 0 < prodDensity fP t pref ph
  | 0, _, _ => zero_lt_one
  | t + 1, _, (_, _) => mul_pos (prodDensity_pos hfP t _ _) (hfP _)

lemma measurable_prodDensity {fP : ℝ → ℝ} (hfP : Measurable fP) :
    ∀ t (pref : Fin t → ℝ × ℝ), Measurable (prodDensity fP t pref)
  | 0, _ => measurable_const
  | t + 1, pref => by
    have hih := measurable_prodDensity hfP t (Fin.init pref)
    have hset : MeasurableSet {ph : PubHist (t + 1) | ph.1 (Fin.last t) = true} :=
      (measurableSet_singleton true).preimage (by fun_prop)
    have hmu : Measurable (fun ph : PubHist (t + 1) =>
        if ph.1 (Fin.last t) then (pref (Fin.last t)).1 else (pref (Fin.last t)).2) :=
      Measurable.ite hset measurable_const measurable_const
    exact (hih.comp (by fun_prop)).mul (hfP.comp ((by fun_prop : Measurable fun ph : PubHist (t + 1) => ph.2 (Fin.last t)).sub hmu))

def prefixExp (M : Mechanism) (P : Measure ℝ) :
    (t : ℕ) → (Fin t → ℝ × ℝ) → (PubHist t → ℝ) → ℝ
  | 0, _, G => G emptyPubHist
  | t + 1, pref, G =>
    prefixExp M P t (Fin.init pref) fun ph =>
      let h : History t := (Fin.init pref, ph)
      let xy := pref (Fin.last t)
      let q := M.p t h xy.1 xy.2
      q * (∫ ξ, G (extPubHist ph true (xy.1 + ξ)) ∂P) +
      (1 - q) * (∫ ξ, G (extPubHist ph false (xy.2 + ξ)) ∂P)

lemma prefixExp_add (M : Mechanism) (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∀ (t : ℕ) (pref : Fin t → ℝ × ℝ) (G₁ G₂ : PubHist t → ℝ) (B : ℝ),
      0 ≤ B → Measurable G₁ → Measurable G₂ → (∀ ph, |G₁ ph| ≤ B) → (∀ ph, |G₂ ph| ≤ B) →
      prefixExp M P t pref (fun ph => G₁ ph + G₂ ph) =
        prefixExp M P t pref G₁ + prefixExp M P t pref G₂
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | t + 1, pref, G₁, G₂, B, hB, hM1, hM2, hB1, hB2 => by
    simp only [prefixExp]
    let xy := pref (Fin.last t)
    let pref0 := Fin.init pref
    let F : (PubHist (t + 1) → ℝ) → PubHist t → ℝ := fun G ph =>
      M.p t (pref0, ph) xy.1 xy.2 * (∫ ξ, G (extPubHist ph true (xy.1 + ξ)) ∂P) +
      (1 - M.p t (pref0, ph) xy.1 xy.2) * (∫ ξ, G (extPubHist ph false (xy.2 + ξ)) ∂P)
    have hstep : (fun ph =>
        M.p t (pref0, ph) xy.1 xy.2 * (∫ ξ, (G₁ (extPubHist ph true (xy.1 + ξ)) + G₂ (extPubHist ph true (xy.1 + ξ))) ∂P) +
        (1 - M.p t (pref0, ph) xy.1 xy.2) * (∫ ξ, (G₁ (extPubHist ph false (xy.2 + ξ)) + G₂ (extPubHist ph false (xy.2 + ξ))) ∂P)) =
        fun ph => F G₁ ph + F G₂ ph := by
      ext ph
      have hi : ∀ (G : PubHist (t + 1) → ℝ), Measurable G → (∀ x, |G x| ≤ B) →
          ∀ (b : Bool) (c : ℝ), Integrable (fun ξ => G (extPubHist ph b (c + ξ))) P :=
        fun G hG hGB b c => integrable_of_bounded (B := B) (hG.comp (by fun_prop)) (fun _ => hGB _)
      rw [integral_add (hi G₁ hM1 hB1 true xy.1) (hi G₂ hM2 hB2 true xy.1),
        integral_add (hi G₁ hM1 hB1 false xy.2) (hi G₂ hM2 hB2 false xy.2)]
      simp only [F]; ring
    have hF_meas : ∀ (G : PubHist (t + 1) → ℝ), Measurable G → Measurable (F G) := by
      intro G hG
      have hq : Measurable (fun ph : PubHist t => M.p t (pref0, ph) xy.1 xy.2) :=
        M.p_meas_comp t (measurable_const.prodMk measurable_id) measurable_const measurable_const
      have ha : Measurable (fun ph : PubHist t => ∫ ξ, G (extPubHist ph true (xy.1 + ξ)) ∂P) :=
        (hG.comp (show Measurable (fun p : PubHist t × ℝ => extPubHist p.1 true (xy.1 + p.2)) by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable
      have hb : Measurable (fun ph : PubHist t => ∫ ξ, G (extPubHist ph false (xy.2 + ξ)) ∂P) :=
        (hG.comp (show Measurable (fun p : PubHist t × ℝ => extPubHist p.1 false (xy.2 + p.2)) by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable
      exact (hq.mul ha).add ((measurable_const.sub hq).mul hb)
    have hF_bd : ∀ (G : PubHist (t + 1) → ℝ), (∀ x, |G x| ≤ B) → ∀ ph, |F G ph| ≤ B := by
      intro G hGB ph
      have hq0 := M.p_nonneg t (pref0, ph) xy.1 xy.2
      have hq1 := M.p_le_one t (pref0, ph) xy.1 xy.2
      have ha := abs_integral_le_of_bounded (μ := P) hB (fun ξ => hGB (extPubHist ph true (xy.1 + ξ)))
      have hb := abs_integral_le_of_bounded (μ := P) hB (fun ξ => hGB (extPubHist ph false (xy.2 + ξ)))
      calc
        |F G ph| ≤ |M.p t (pref0, ph) xy.1 xy.2 * ∫ ξ, G (extPubHist ph true (xy.1 + ξ)) ∂P| +
            |(1 - M.p t (pref0, ph) xy.1 xy.2) * ∫ ξ, G (extPubHist ph false (xy.2 + ξ)) ∂P| :=
          abs_add_le _ _
        _ = M.p t (pref0, ph) xy.1 xy.2 * |∫ ξ, G (extPubHist ph true (xy.1 + ξ)) ∂P| +
            (1 - M.p t (pref0, ph) xy.1 xy.2) * |∫ ξ, G (extPubHist ph false (xy.2 + ξ)) ∂P| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (show 0 ≤ 1 - M.p t (pref0, ph) xy.1 xy.2 by linarith)]
        _ ≤ M.p t (pref0, ph) xy.1 xy.2 * B + (1 - M.p t (pref0, ph) xy.1 xy.2) * B := by nlinarith
        _ = B := by ring
    rw [hstep]
    exact prefixExp_add M P t pref0 (F G₁) (F G₂) B hB (hF_meas G₁ hM1) (hF_meas G₂ hM2)
      (hF_bd G₁ hB1) (hF_bd G₂ hB2)

lemma integral_count_bool (g : Bool → ℝ) : ∫ i : Bool, g i ∂Measure.count = g true + g false := by
  rw [integral_fintype _ (Integrable.of_finite)]
  simp

lemma prefixExp_eq_integral (M : Mechanism) {P : Measure ℝ} {fP : ℝ → ℝ}
    (hfP_meas : Measurable fP) (hfP_pos : ∀ r, 0 < fP r)
    (hfP_int : Integrable fP volume) (hfP_one : ∫ r, fP r = 1)
    (hP : P = volume.withDensity (fun r => ENNReal.ofReal (fP r))) :
    ∀ (t : ℕ) (pref : Fin t → ℝ × ℝ) (G : PubHist t → ℝ) (B : ℝ),
      0 ≤ B → Measurable G → (∀ ph, |G ph| ≤ B) →
      Integrable (fun ph => piWeight M t (pref, ph) * prodDensity fP t pref ph * G ph) (pubMeasure t) ∧
      prefixExp M P t pref G =
        ∫ ph, piWeight M t (pref, ph) * prodDensity fP t pref ph * G ph ∂(pubMeasure t)
  | 0, pref, G, _, _, _, _ => by
    have hpub0 : pubMeasure 0 = Measure.dirac emptyPubHist := by
      unfold pubMeasure
      have hdir : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α),
          (Measure.pi fun _ : Fin 0 => μ) = Measure.dirac (Fin.elim0 : Fin 0 → α) := by
        intro α _ μ
        ext s hs
        rw [Measure.dirac_apply' _ hs]
        by_cases hmem : Fin.elim0 ∈ s
        · have hs_eq : s = Set.univ := by ext x; simp [Subsingleton.elim x Fin.elim0, hmem]
          simp [hs_eq]
        · have hs_eq : s = ∅ := by ext x; simp [Subsingleton.elim x Fin.elim0, hmem]
          simp [hs_eq]
      rw [hdir (Measure.count : Measure Bool), hdir (volume : Measure ℝ), Measure.dirac_prod_dirac]; rfl
    rw [hpub0]
    refine ⟨integrable_dirac enorm_lt_top, ?_⟩
    simp [prefixExp, piWeight, prodDensity, emptyPubHist]
  | t + 1, pref, G, B, hB, hG_meas, hG_bd => by
    have hP_int : ∀ (μ : ℝ) (f : ℝ → ℝ), ∫ ξ, f (μ + ξ) ∂P = ∫ r, fP (r - μ) * f r := by
      intro μ f
      rw [hP, integral_withDensity_eq_integral_toReal_smul (hfP_meas.ennreal_ofReal)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have h1 : (fun ξ => (ENNReal.ofReal (fP ξ)).toReal • f (μ + ξ)) = fun ξ => fP ξ * f (μ + ξ) := by
        ext ξ; rw [smul_eq_mul, ENNReal.toReal_ofReal (hfP_pos ξ).le]
      rw [h1]
      have h2 := integral_sub_right_eq_self (μ := volume) (fun r => fP r * f (μ + r)) μ
      simpa [add_sub_cancel] using h2.symm
    haveI : IsProbabilityMeasure P := ⟨by
      rw [hP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hfP_int (ae_of_all _ fun r => (hfP_pos r).le),
        hfP_one, ENNReal.ofReal_one]⟩
    let xy := pref (Fin.last t)
    let pref0 := Fin.init pref
    let G0 : PubHist t → ℝ := fun ph =>
      M.p t (pref0, ph) xy.1 xy.2 * (∫ ξ, G (extPubHist ph true (xy.1 + ξ)) ∂P) +
      (1 - M.p t (pref0, ph) xy.1 xy.2) * (∫ ξ, G (extPubHist ph false (xy.2 + ξ)) ∂P)
    have hG0_meas : Measurable G0 := by
      have hq : Measurable (fun ph : PubHist t => M.p t (pref0, ph) xy.1 xy.2) :=
        M.p_meas_comp t (measurable_const.prodMk measurable_id) measurable_const measurable_const
      have ha : Measurable (fun ph : PubHist t => ∫ ξ, G (extPubHist ph true (xy.1 + ξ)) ∂P) :=
        (hG_meas.comp (show Measurable (fun p : PubHist t × ℝ => extPubHist p.1 true (xy.1 + p.2)) by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable
      have hb : Measurable (fun ph : PubHist t => ∫ ξ, G (extPubHist ph false (xy.2 + ξ)) ∂P) :=
        (hG_meas.comp (show Measurable (fun p : PubHist t × ℝ => extPubHist p.1 false (xy.2 + p.2)) by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable
      exact (hq.mul ha).add ((measurable_const.sub hq).mul hb)
    have hG0_bd : ∀ ph, |G0 ph| ≤ B := by
      intro ph
      have hq0 := M.p_nonneg t (pref0, ph) xy.1 xy.2
      have hq1 := M.p_le_one t (pref0, ph) xy.1 xy.2
      have hb1 := abs_integral_le_of_bounded (μ := P) hB (fun ξ => hG_bd (extPubHist ph true (xy.1 + ξ)))
      have hb2 := abs_integral_le_of_bounded (μ := P) hB (fun ξ => hG_bd (extPubHist ph false (xy.2 + ξ)))
      calc
        |G0 ph| ≤ |M.p t (pref0, ph) xy.1 xy.2 * ∫ ξ, G (extPubHist ph true (xy.1 + ξ)) ∂P| +
            |(1 - M.p t (pref0, ph) xy.1 xy.2) * ∫ ξ, G (extPubHist ph false (xy.2 + ξ)) ∂P| :=
          abs_add_le _ _
        _ = M.p t (pref0, ph) xy.1 xy.2 * |∫ ξ, G (extPubHist ph true (xy.1 + ξ)) ∂P| +
            (1 - M.p t (pref0, ph) xy.1 xy.2) * |∫ ξ, G (extPubHist ph false (xy.2 + ξ)) ∂P| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (show 0 ≤ 1 - M.p t (pref0, ph) xy.1 xy.2 by linarith)]
        _ ≤ M.p t (pref0, ph) xy.1 xy.2 * B + (1 - M.p t (pref0, ph) xy.1 xy.2) * B := by nlinarith
        _ = B := by ring
    have hih := prefixExp_eq_integral M hfP_meas hfP_pos hfP_int hfP_one hP t pref0 G0 B hB hG0_meas hG0_bd
    have hih_const := prefixExp_eq_integral M hfP_meas hfP_pos hfP_int hfP_one hP t pref0 (fun _ => B) B hB
      measurable_const (fun _ => by rw [abs_of_nonneg hB])
    have hpref_snoc : Fin.snoc pref0 xy = pref := Fin.snoc_init_self pref
    let F : PubHist t × (Bool × ℝ) → ℝ := fun p =>
      piWeight M (t + 1) (pref, extPubHist p.1 p.2.1 p.2.2) *
      prodDensity fP (t + 1) pref (extPubHist p.1 p.2.1 p.2.2) *
      G (extPubHist p.1 p.2.1 p.2.2)
    have hF_eq : ∀ ph i r, F (ph, (i, r)) =
        piWeight M t (pref0, ph) * prodDensity fP t pref0 ph *
        (if i then M.p t (pref0, ph) xy.1 xy.2 else 1 - M.p t (pref0, ph) xy.1 xy.2) *
        fP (r - if i then xy.1 else xy.2) * G (extPubHist ph i r) := by
      intro ph i r
      simp only [F]
      conv_lhs => rw [← hpref_snoc]
      rw [show (Fin.snoc pref0 xy, extPubHist ph i r) = extHist (pref0, ph) xy i r from rfl,
        piWeight_extHist, prodDensity_ext]; ring
    have hF_meas : Measurable F :=
      (((measurable_piWeight M (t + 1)).comp (measurable_const.prodMk measurable_extPubHist)).mul
        ((measurable_prodDensity hfP_meas (t + 1) pref).comp measurable_extPubHist)).mul
        (hG_meas.comp measurable_extPubHist)
    have hF_norm_le : ∀ ph i r, ‖F (ph, (i, r))‖ ≤
        (piWeight M t (pref0, ph) * prodDensity fP t pref0 ph *
          (if i then M.p t (pref0, ph) xy.1 xy.2 else 1 - M.p t (pref0, ph) xy.1 xy.2) * B) *
        fP (r - if i then xy.1 else xy.2) := by
      intro ph i r
      have hq0 := M.p_nonneg t (pref0, ph) xy.1 xy.2
      have hq1 := M.p_le_one t (pref0, ph) xy.1 xy.2
      rw [hF_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (piWeight_nonneg M t _), abs_of_pos (prodDensity_pos hfP_pos t pref0 ph),
        abs_of_nonneg (by split_ifs <;> linarith), abs_of_pos (hfP_pos _)]
      have hc : 0 ≤ piWeight M t (pref0, ph) * prodDensity fP t pref0 ph *
          (if i then M.p t (pref0, ph) xy.1 xy.2 else 1 - M.p t (pref0, ph) xy.1 xy.2) *
          fP (r - if i then xy.1 else xy.2) := by
        have h1 := piWeight_nonneg M t (pref0, ph)
        have h2 := (prodDensity_pos hfP_pos t pref0 ph).le
        have h3 : 0 ≤ (if i then M.p t (pref0, ph) xy.1 xy.2 else 1 - M.p t (pref0, ph) xy.1 xy.2) := by
          split_ifs <;> linarith
        have h4 := (hfP_pos (r - if i then xy.1 else xy.2)).le
        positivity
      calc
        _ ≤ piWeight M t (pref0, ph) * prodDensity fP t pref0 ph *
            (if i then M.p t (pref0, ph) xy.1 xy.2 else 1 - M.p t (pref0, ph) xy.1 xy.2) *
            fP (r - if i then xy.1 else xy.2) * B := mul_le_mul_of_nonneg_left (hG_bd _) hc
        _ = _ := by ring
    have hslice : ∀ ph : PubHist t,
        Integrable (fun br : Bool × ℝ => F (ph, br)) ((Measure.count : Measure Bool).prod volume) ∧
        ∫ br : Bool × ℝ, ‖F (ph, br)‖ ∂((Measure.count : Measure Bool).prod volume) ≤
          piWeight M t (pref0, ph) * prodDensity fP t pref0 ph * B := by
      intro ph
      have hbr_meas : Measurable (fun br : Bool × ℝ => F (ph, br)) :=
        hF_meas.comp (measurable_const.prodMk measurable_id)
      have hbr_int_r : ∀ i : Bool, Integrable (fun r : ℝ => F (ph, (i, r))) volume := fun i =>
        ((hfP_int.comp_sub_right (if i then xy.1 else xy.2)).const_mul _).mono'
          (hbr_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (ae_of_all _ fun r => hF_norm_le ph i r)
      have hbr_int : Integrable (fun br : Bool × ℝ => F (ph, br)) ((Measure.count : Measure Bool).prod volume) :=
        (integrable_prod_iff hbr_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ hbr_int_r, Integrable.of_finite⟩
      refine ⟨hbr_int, ?_⟩
      rw [integral_prod _ hbr_int.norm, integral_count_bool]
      have hterm : ∀ i : Bool, ∫ r : ℝ, ‖F (ph, (i, r))‖ ≤
          piWeight M t (pref0, ph) * prodDensity fP t pref0 ph *
          (if i then M.p t (pref0, ph) xy.1 xy.2 else 1 - M.p t (pref0, ph) xy.1 xy.2) * B := fun i =>
        calc
          ∫ r, ‖F (ph, (i, r))‖ ≤ ∫ r, (piWeight M t (pref0, ph) * prodDensity fP t pref0 ph *
              (if i then M.p t (pref0, ph) xy.1 xy.2 else 1 - M.p t (pref0, ph) xy.1 xy.2) * B) *
              fP (r - if i then xy.1 else xy.2) :=
            integral_mono (hbr_int_r i).norm ((hfP_int.comp_sub_right _).const_mul _) (hF_norm_le ph i)
          _ = (piWeight M t (pref0, ph) * prodDensity fP t pref0 ph *
              (if i then M.p t (pref0, ph) xy.1 xy.2 else 1 - M.p t (pref0, ph) xy.1 xy.2) * B) *
              ∫ r, fP (r - if i then xy.1 else xy.2) := integral_const_mul _ _
          _ = _ := by rw [integral_sub_right_eq_self fP _, hfP_one, mul_one]
      have h1 := hterm true; have h2 := hterm false
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
      linarith
    have hF_int : Integrable F ((pubMeasure t).prod ((Measure.count : Measure Bool).prod volume)) :=
      (integrable_prod_iff hF_meas.aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun ph => (hslice ph).1,
          hih_const.1.mono' (hF_meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
            (ae_of_all _ fun ph => by
              rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
              exact (hslice ph).2)⟩
    have hmp := measurePreserving_extPubHist t
    have hemb : MeasurableEmbedding (fun p : PubHist t × Bool × ℝ => extPubHist p.1 p.2.1 p.2.2) :=
      (MeasurableEquiv.mk
        ⟨fun p : PubHist t × Bool × ℝ => extPubHist p.1 p.2.1 p.2.2,
         fun ph => ((Fin.init ph.1, Fin.init ph.2), (ph.1 (Fin.last t), ph.2 (Fin.last t))),
         fun ⟨⟨a, r⟩, ⟨i, x⟩⟩ => by simp [extPubHist, Fin.init_snoc, Fin.snoc_last],
         fun ⟨a, r⟩ => by simp [extPubHist, Fin.snoc_init_self]⟩
        measurable_extPubHist
        (show Measurable (fun ph : PubHist (t + 1) =>
          ((Fin.init ph.1, Fin.init ph.2), (ph.1 (Fin.last t), ph.2 (Fin.last t)))) by fun_prop)).measurableEmbedding
    have hint_target : Integrable (fun ph => piWeight M (t + 1) (pref, ph) *
        prodDensity fP (t + 1) pref ph * G ph) (pubMeasure (t + 1)) :=
      (hmp.integrable_comp_emb hemb).mp hF_int
    refine ⟨hint_target, ?_⟩
    have heq_mp : ∫ ph, piWeight M (t + 1) (pref, ph) * prodDensity fP (t + 1) pref ph * G ph ∂(pubMeasure (t + 1)) =
        ∫ p, F p ∂((pubMeasure t).prod ((Measure.count : Measure Bool).prod volume)) := by
      have haesm : AEStronglyMeasurable
          (fun ph => piWeight M (t + 1) (pref, ph) * prodDensity fP (t + 1) pref ph * G ph)
          (Measure.map (fun p : PubHist t × Bool × ℝ => extPubHist p.1 p.2.1 p.2.2)
            ((pubMeasure t).prod ((Measure.count : Measure Bool).prod volume))) := by
        rw [hmp.map_eq]; exact hint_target.aestronglyMeasurable
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable haesm]
    rw [heq_mp, integral_prod _ hF_int]
    change prefixExp M P t pref0 G0 = _
    rw [hih.2]
    congr 1; ext ph
    rw [integral_prod _ (hslice ph).1, integral_count_bool]
    simp_rw [hF_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_assoc, integral_const_mul]
    rw [← hP_int xy.1 (fun r => G (extPubHist ph true r)),
      ← hP_int xy.2 (fun r => G (extPubHist ph false r))]
    simp only [G0]; ring

def joinCtx {t k : ℕ} (pref : Fin t → ℝ × ℝ) (suf : Fin k → ℝ × ℝ) : Fin (t + k) → ℝ × ℝ :=
  Fin.append pref suf

lemma joinCtx_addNat {t k : ℕ} (pref : Fin t → ℝ × ℝ) (suf : Fin k → ℝ × ℝ) (j : Fin t) :
    joinCtx pref suf (Fin.castAdd k j) = pref j := Fin.append_left pref suf j

lemma joinCtx_natAdd {t k : ℕ} (pref : Fin t → ℝ × ℝ) (suf : Fin k → ℝ × ℝ) (j : Fin k) :
    joinCtx pref suf (Fin.natAdd t j) = suf j := Fin.append_right pref suf j

def singleRoundDev1 {t k : ℕ} (pref : Fin t → ℝ × ℝ) (suf : Fin (k + 1) → ℝ × ℝ)
    (hpref : ∀ s, (pref s).1 ∈ Set.Icc (-1 : ℝ) 1)
    (hsuf : ∀ s, (suf s).1 ∈ Set.Icc (-1 : ℝ) 1)
    (A : Set (PubHist t)) (hA : MeasurableSet A)
    (x' : ℝ) (hx' : x' ∈ Set.Icc (-1 : ℝ) 1) : Strategy where
  act s ph :=
    if hst : s = t then
      if cast (congrArg PubHist hst) ph ∈ A then x' else (suf 0).1
    else if hlt : s < t + (k + 1) then
      (joinCtx pref suf ⟨s, hlt⟩).1
    else 0
  act_meas s := by
    by_cases hst : s = t
    · subst hst; simpa using Measurable.ite hA measurable_const measurable_const
    · simp only [hst, ↓reduceDIte]; exact measurable_const
  act_mem s ph := by
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceDIte, cast_eq]
      split_ifs
      · exact hx'
      · exact hsuf 0
    · simp only [hst, ↓reduceDIte]
      split_ifs with hlt
      · by_cases hs : s < t
        · have heq : (⟨s, hlt⟩ : Fin (t + (k + 1))) = Fin.castAdd (k + 1) ⟨s, hs⟩ := rfl
          rw [heq, joinCtx_addNat]; exact hpref ⟨s, hs⟩
        · have heq : (⟨s, hlt⟩ : Fin (t + (k + 1))) = Fin.natAdd t ⟨s - t, by omega⟩ := by ext; simp; omega
          rw [heq, joinCtx_natAdd]; exact hsuf ⟨s - t, by omega⟩
      · constructor <;> norm_num

def singleRoundDev2 {t k : ℕ} (pref : Fin t → ℝ × ℝ) (suf : Fin (k + 1) → ℝ × ℝ)
    (hpref : ∀ s, (pref s).2 ∈ Set.Icc (-1 : ℝ) 1)
    (hsuf : ∀ s, (suf s).2 ∈ Set.Icc (-1 : ℝ) 1)
    (A : Set (PubHist t)) (hA : MeasurableSet A)
    (y' : ℝ) (hy' : y' ∈ Set.Icc (-1 : ℝ) 1) : Strategy where
  act s ph :=
    if hst : s = t then
      if cast (congrArg PubHist hst) ph ∈ A then y' else (suf 0).2
    else if hlt : s < t + (k + 1) then
      (joinCtx pref suf ⟨s, hlt⟩).2
    else 0
  act_meas s := by
    by_cases hst : s = t
    · subst hst; simpa using Measurable.ite hA measurable_const measurable_const
    · simp only [hst, ↓reduceDIte]; exact measurable_const
  act_mem s ph := by
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceDIte, cast_eq]
      split_ifs
      · exact hy'
      · exact hsuf 0
    · simp only [hst, ↓reduceDIte]
      split_ifs with hlt
      · by_cases hs : s < t
        · have heq : (⟨s, hlt⟩ : Fin (t + (k + 1))) = Fin.castAdd (k + 1) ⟨s, hs⟩ := rfl
          rw [heq, joinCtx_addNat]; exact hpref ⟨s, hs⟩
        · have heq : (⟨s, hlt⟩ : Fin (t + (k + 1))) = Fin.natAdd t ⟨s - t, by omega⟩ := by ext; simp; omega
          rw [heq, joinCtx_natAdd]; exact hsuf ⟨s - t, by omega⟩
      · constructor <;> norm_num

lemma strategyUtil_split_prefix (M : Mechanism) (P : Measure ℝ) [IsProbabilityMeasure P]
    (σ₁ σ₂ : Strategy) :
    ∀ (t m : ℕ) (pref : Fin t → ℝ × ℝ) (suf : Fin m → ℝ × ℝ),
      (∀ (s : ℕ) (hs : s < t) (ph : PubHist s),
        σ₁.act s ph = (pref ⟨s, hs⟩).1 ∧ σ₂.act s ph = (pref ⟨s, hs⟩).2) →
      strategyUtil M P σ₁ σ₂ 0 (t + m) emptyHist (joinCtx pref suf) =
        prefixExp M P t pref (fun ph => strategyUtil M P σ₁ σ₂ t m (pref, ph) suf) +
        prefixExp M P t pref (fun ph => ∑ j : Fin t, if ph.1 j then (1 : ℝ) else 0) := by
  intro t
  induction t with
  | zero =>
    intro m pref suf _
    have h2 : (pref, emptyPubHist) = emptyHist := by
      ext i
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · exact Fin.elim0 i
    simp only [prefixExp, Finset.univ_eq_empty, Finset.sum_empty, add_zero, h2]
    have hcast : ∀ (n₁ n₂ : ℕ) (he : n₁ = n₂) (f : Fin n₁ → ℝ × ℝ),
        strategyUtil M P σ₁ σ₂ 0 n₁ emptyHist f =
        strategyUtil M P σ₁ σ₂ 0 n₂ emptyHist (fun j => f (Fin.cast he.symm j)) := by
      intro n₁ n₂ he f; subst he; rfl
    rw [hcast (0 + m) m (zero_add m) (joinCtx pref suf)]
    congr 1; funext j
    have hj : Fin.cast (zero_add m).symm j = Fin.natAdd 0 j := by ext; simp
    rw [hj, joinCtx_natAdd]
  | succ t ih =>
    intro m pref suf hagree
    let pref0 : Fin t → ℝ × ℝ := Fin.init pref
    let xy := pref (Fin.last t)
    let suf' : Fin (m + 1) → ℝ × ℝ := Fin.cons xy suf
    have hagree0 : ∀ (s : ℕ) (hs : s < t) (ph : PubHist s),
        σ₁.act s ph = (pref0 ⟨s, hs⟩).1 ∧ σ₂.act s ph = (pref0 ⟨s, hs⟩).2 :=
      fun s hs ph => hagree s (Nat.lt_succ_of_lt hs) ph
    have hcast_ctx : strategyUtil M P σ₁ σ₂ 0 ((t + 1) + m) emptyHist (joinCtx pref suf) =
        strategyUtil M P σ₁ σ₂ 0 (t + (m + 1)) emptyHist (joinCtx pref0 suf') := by
      have he : (t + 1) + m = t + (m + 1) := by omega
      have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (f : Fin n₁ → ℝ × ℝ),
          strategyUtil M P σ₁ σ₂ 0 n₁ emptyHist f =
          strategyUtil M P σ₁ σ₂ 0 n₂ emptyHist (fun j => f (Fin.cast h.symm j)) := by
        intro n₁ n₂ h f; subst h; rfl
      rw [hcast _ _ he]
      congr 1; funext j
      by_cases hj : j.1 < t
      · have hL : Fin.cast he.symm j = Fin.castAdd m ⟨j.1, Nat.lt_succ_of_lt hj⟩ := by ext; simp
        have hR : j = Fin.castAdd (m + 1) ⟨j.1, hj⟩ := by ext; simp
        rw [hL, joinCtx_addNat]
        conv_rhs => rw [hR, joinCtx_addNat]
        rfl
      · by_cases hjeq : j.1 = t
        · have hL : Fin.cast he.symm j = Fin.castAdd m (Fin.last t) := by ext; simp [hjeq]
          have hR : j = Fin.natAdd t 0 := by ext; simp [hjeq]
          rw [hL, joinCtx_addNat]
          conv_rhs => rw [hR, joinCtx_natAdd]
          rfl
        · have hL : Fin.cast he.symm j = Fin.natAdd (t + 1) ⟨j.1 - t - 1, by omega⟩ := by ext; simp; omega
          have hR : j = Fin.natAdd t (Fin.succ ⟨j.1 - t - 1, by omega⟩) := by ext; simp; omega
          rw [hL, joinCtx_natAdd]
          conv_rhs => rw [hR, joinCtx_natAdd]
          rfl
    rw [hcast_ctx, ih (m + 1) pref0 suf' hagree0]
    have hsum_step : ∀ ph : PubHist t,
        strategyUtil M P σ₁ σ₂ t (m + 1) (pref0, ph) suf' +
          (∑ j : Fin t, if ph.1 j then (1 : ℝ) else 0) =
        (let q := M.p t (pref0, ph) xy.1 xy.2
         q * (∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m (pref, extPubHist ph true (xy.1 + ξ)) suf ∂P) +
         (1 - q) * (∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m (pref, extPubHist ph false (xy.2 + ξ)) suf ∂P)) +
        (let q := M.p t (pref0, ph) xy.1 xy.2
         q * (∫ ξ, (∑ j : Fin (t + 1), if (extPubHist ph true (xy.1 + ξ)).1 j then (1 : ℝ) else 0) ∂P) +
         (1 - q) * (∫ ξ, (∑ j : Fin (t + 1), if (extPubHist ph false (xy.2 + ξ)).1 j then (1 : ℝ) else 0) ∂P)) := by
      intro ph
      have hact := hagree t (Nat.lt_succ_self t) ph
      have hxy : pref ⟨t, Nat.lt_succ_self t⟩ = xy := rfl
      rw [hxy] at hact
      simp only [strategyUtil, hact.1, hact.2, suf', Fin.cons_zero, Fin.cons_succ]
      have hpref_eq : Fin.snoc pref0 xy = pref := Fin.snoc_init_self pref
      have hext : ∀ b r, extHist (pref0, ph) xy b r = (pref, extPubHist ph b r) := fun b r => by
        simp [extHist, hpref_eq]
      simp_rw [hext]
      have hsum_true : ∀ ξ, ∑ j : Fin (t + 1),
          (if (extPubHist ph true (xy.1 + ξ)).1 j then (1 : ℝ) else 0) =
          (∑ j : Fin t, if ph.1 j then (1 : ℝ) else 0) + 1 := fun ξ => by
        rw [Fin.sum_univ_castSucc]; simp [extPubHist, Fin.snoc_castSucc, Fin.snoc_last]
      have hsum_false : ∀ ξ, ∑ j : Fin (t + 1),
          (if (extPubHist ph false (xy.2 + ξ)).1 j then (1 : ℝ) else 0) =
          (∑ j : Fin t, if ph.1 j then (1 : ℝ) else 0) := fun ξ => by
        rw [Fin.sum_univ_castSucc]; simp [extPubHist, Fin.snoc_castSucc, Fin.snoc_last]
      simp_rw [hsum_true, hsum_false, integral_const, measureReal_univ_eq_one, one_smul]
      ring
    let B : ℝ := (m + 1 + t : ℝ)
    have hB : 0 ≤ B := by positivity
    have hM_u : Measurable (fun ph : PubHist t => strategyUtil M P σ₁ σ₂ t (m + 1) (pref0, ph) suf') :=
      (measurable_strategyUtil M P σ₁ σ₂ (m + 1) t).comp
        (show Measurable (fun ph : PubHist t => ((pref0, ph), suf')) by fun_prop)
    have hM_s : ∀ k, Measurable (fun ph : PubHist k => ∑ j : Fin k, if ph.1 j then (1 : ℝ) else 0) := fun k =>
      Finset.measurable_sum _ fun j _ =>
        Measurable.ite ((measurableSet_singleton true).preimage (by fun_prop)) measurable_const measurable_const
    have hB_u : ∀ ph, |strategyUtil M P σ₁ σ₂ t (m + 1) (pref0, ph) suf'| ≤ B := fun ph => by
      rw [abs_of_nonneg (strategyUtil_nonneg M P σ₁ σ₂ (m + 1) t _ _)]
      have := strategyUtil_le M P σ₁ σ₂ (m + 1) t (pref0, ph) suf'
      push_cast at this; dsimp only [B]; linarith
    have hB_s : ∀ k (ph : PubHist k), |∑ j : Fin k, if ph.1 j then (1 : ℝ) else 0| ≤ (k : ℝ) := fun k ph => by
      have hnn : 0 ≤ ∑ j : Fin k, if ph.1 j then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      rw [abs_of_nonneg hnn]
      calc _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = k := by simp
    rw [← prefixExp_add M P t pref0 _ _ B hB hM_u (hM_s t) hB_u
      (fun ph => le_trans (hB_s t ph) (by dsimp only [B]; linarith))]
    simp_rw [hsum_step]
    have hq_meas : Measurable (fun ph : PubHist t => M.p t (pref0, ph) xy.1 xy.2) :=
      M.p_meas_comp t (measurable_const.prodMk measurable_id) measurable_const measurable_const
    have hM_rhs1 : Measurable (fun ph : PubHist t =>
        M.p t (pref0, ph) xy.1 xy.2 * (∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m (pref, extPubHist ph true (xy.1 + ξ)) suf ∂P) +
        (1 - M.p t (pref0, ph) xy.1 xy.2) * (∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m (pref, extPubHist ph false (xy.2 + ξ)) suf ∂P)) := by
      have h1 : Measurable (fun p : PubHist t × ℝ =>
          strategyUtil M P σ₁ σ₂ (t + 1) m (pref, extPubHist p.1 true (xy.1 + p.2)) suf) :=
        (measurable_strategyUtil M P σ₁ σ₂ m (t + 1)).comp
          (show Measurable (fun p : PubHist t × ℝ => ((pref, extPubHist p.1 true (xy.1 + p.2)), suf)) by fun_prop)
      have h2 : Measurable (fun p : PubHist t × ℝ =>
          strategyUtil M P σ₁ σ₂ (t + 1) m (pref, extPubHist p.1 false (xy.2 + p.2)) suf) :=
        (measurable_strategyUtil M P σ₁ σ₂ m (t + 1)).comp
          (show Measurable (fun p : PubHist t × ℝ => ((pref, extPubHist p.1 false (xy.2 + p.2)), suf)) by fun_prop)
      exact (hq_meas.mul (h1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable).add
        ((measurable_const.sub hq_meas).mul (h2.stronglyMeasurable.integral_prod_right' (ν := P)).measurable)
    have hM_rhs2 : Measurable (fun ph : PubHist t =>
        M.p t (pref0, ph) xy.1 xy.2 * (∫ ξ, (∑ j : Fin (t + 1), if (extPubHist ph true (xy.1 + ξ)).1 j then (1 : ℝ) else 0) ∂P) +
        (1 - M.p t (pref0, ph) xy.1 xy.2) * (∫ ξ, (∑ j : Fin (t + 1), if (extPubHist ph false (xy.2 + ξ)).1 j then (1 : ℝ) else 0) ∂P)) := by
      have h1 : Measurable (fun p : PubHist t × ℝ =>
          ∑ j : Fin (t + 1), if (extPubHist p.1 true (xy.1 + p.2)).1 j then (1 : ℝ) else 0) :=
        (hM_s (t + 1)).comp (show Measurable (fun p : PubHist t × ℝ => extPubHist p.1 true (xy.1 + p.2)) by fun_prop)
      have h2 : Measurable (fun p : PubHist t × ℝ =>
          ∑ j : Fin (t + 1), if (extPubHist p.1 false (xy.2 + p.2)).1 j then (1 : ℝ) else 0) :=
        (hM_s (t + 1)).comp (show Measurable (fun p : PubHist t × ℝ => extPubHist p.1 false (xy.2 + p.2)) by fun_prop)
      exact (hq_meas.mul (h1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable).add
        ((measurable_const.sub hq_meas).mul (h2.stronglyMeasurable.integral_prod_right' (ν := P)).measurable)
    have hB_rhs1 : ∀ ph, |M.p t (pref0, ph) xy.1 xy.2 * (∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m (pref, extPubHist ph true (xy.1 + ξ)) suf ∂P) +
        (1 - M.p t (pref0, ph) xy.1 xy.2) * (∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m (pref, extPubHist ph false (xy.2 + ξ)) suf ∂P)| ≤ B := by
      intro ph
      have hq0 := M.p_nonneg t (pref0, ph) xy.1 xy.2
      have hq1 := M.p_le_one t (pref0, ph) xy.1 xy.2
      have ha : 0 ≤ ∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m (pref, extPubHist ph true (xy.1 + ξ)) suf ∂P :=
        integral_nonneg fun _ => strategyUtil_nonneg M P σ₁ σ₂ m (t + 1) _ _
      have hb : 0 ≤ ∫ ξ, strategyUtil M P σ₁ σ₂ (t + 1) m (pref, extPubHist ph false (xy.2 + ξ)) suf ∂P :=
        integral_nonneg fun _ => strategyUtil_nonneg M P σ₁ σ₂ m (t + 1) _ _
      have ha' := integral_le_of_le_const (μ := P) (B := (m : ℝ)) (by positivity) fun ξ =>
        strategyUtil_le M P σ₁ σ₂ m (t + 1) (pref, extPubHist ph true (xy.1 + ξ)) suf
      have hb' := integral_le_of_le_const (μ := P) (B := (m : ℝ)) (by positivity) fun ξ =>
        strategyUtil_le M P σ₁ σ₂ m (t + 1) (pref, extPubHist ph false (xy.2 + ξ)) suf
      rw [abs_of_nonneg (by nlinarith)]; dsimp only [B]; nlinarith
    have hB_rhs2 : ∀ ph, |M.p t (pref0, ph) xy.1 xy.2 * (∫ ξ, (∑ j : Fin (t + 1), if (extPubHist ph true (xy.1 + ξ)).1 j then (1 : ℝ) else 0) ∂P) +
        (1 - M.p t (pref0, ph) xy.1 xy.2) * (∫ ξ, (∑ j : Fin (t + 1), if (extPubHist ph false (xy.2 + ξ)).1 j then (1 : ℝ) else 0) ∂P)| ≤ B := by
      intro ph
      have hq0 := M.p_nonneg t (pref0, ph) xy.1 xy.2
      have hq1 := M.p_le_one t (pref0, ph) xy.1 xy.2
      have ha : 0 ≤ ∫ ξ, (∑ j : Fin (t + 1), if (extPubHist ph true (xy.1 + ξ)).1 j then (1 : ℝ) else 0) ∂P :=
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hb : 0 ≤ ∫ ξ, (∑ j : Fin (t + 1), if (extPubHist ph false (xy.2 + ξ)).1 j then (1 : ℝ) else 0) ∂P :=
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have ha' := integral_le_of_le_const (μ := P) (B := ((t + 1 : ℕ) : ℝ)) (by positivity) fun ξ =>
        (abs_le.mp (hB_s (t + 1) (extPubHist ph true (xy.1 + ξ)))).2
      have hb' := integral_le_of_le_const (μ := P) (B := ((t + 1 : ℕ) : ℝ)) (by positivity) fun ξ =>
        (abs_le.mp (hB_s (t + 1) (extPubHist ph false (xy.2 + ξ)))).2
      push_cast at ha' hb'
      rw [abs_of_nonneg (by nlinarith)]; dsimp only [B]; nlinarith
    rw [prefixExp_add M P t pref0 _ _ B hB hM_rhs1 hM_rhs2 hB_rhs1 hB_rhs2]
    rfl

lemma cond_IC_ae_helper (M : Mechanism) {t k : ℕ}
    {P : Measure ℝ} [IsProbabilityMeasure P]
    {fP : ℝ → ℝ} (hfP_meas : Measurable fP) (hfP_pos : ∀ r, 0 < fP r)
    (hfP_int : Integrable fP volume) (hfP_one : ∫ r, fP r = 1)
    (hP_eq : P = volume.withDensity (fun r => ENNReal.ofReal (fP r)))
    (pref : Fin t → ℝ × ℝ) (D : PubHist t → ℝ)
    (hD_meas : Measurable D) (hD_bd : ∀ ph, |D ph| ≤ ((k + 1 : ℕ) : ℝ))
    (hset : ∀ A : Set (PubHist t), MeasurableSet A →
      0 ≤ ∫ ph in A, piWeight M t (pref, ph) * prodDensity fP t pref ph * D ph ∂(pubMeasure t)) :
    ∀ᵐ ph ∂(pubMeasure t), 0 < piWeight M t (pref, ph) → 0 ≤ D ph := by
  have hD_int := (prefixExp_eq_integral M hfP_meas hfP_pos hfP_int hfP_one hP_eq t pref D
    ((k + 1 : ℕ) : ℝ) (by positivity) hD_meas hD_bd).1
  have hae := ae_nonneg_of_forall_setIntegral_nonneg hD_int (fun A hA _ => hset A hA)
  filter_upwards [hae] with ph hph hpi
  exact nonneg_of_mul_nonneg_right hph (mul_pos hpi (prodDensity_pos hfP_pos t pref ph))

lemma cond_IC1_ae (M : Mechanism) {Δ ν : ℝ} {t k : ℕ}
    (hNE : IsTruthfulNE M Δ ν (t + (k + 1)))
    {P : Measure ℝ} (hP_sg : IsSubGaussian ν P)
    {fP : ℝ → ℝ} (hfP_meas : Measurable fP) (hfP_pos : ∀ r, 0 < fP r)
    (hfP_int : Integrable fP volume) (hfP_one : ∫ r, fP r = 1)
    (hP_eq : P = volume.withDensity (fun r => ENNReal.ofReal (fP r)))
    (pref : Fin t → ℝ × ℝ) (hpref : ∀ s, AdmissiblePair Δ (pref s).1 (pref s).2)
    (suf : Fin (k + 1) → ℝ × ℝ) (hsuf : ∀ s, AdmissiblePair Δ (suf s).1 (suf s).2)
    (x' : ℝ) (hx' : x' ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ ph ∂(pubMeasure t), 0 < piWeight M t (pref, ph) →
      condUtil M P t (k + 1) (pref, ph) (Fin.cons (x', (suf 0).2) (fun j => suf j.succ)) suf ≤
      condUtil M P t (k + 1) (pref, ph) suf suf := by
  haveI : IsProbabilityMeasure P := hP_sg.1
  let ctx := joinCtx pref suf
  have hadm : ∀ s : Fin (t + (k + 1)), AdmissiblePair Δ (ctx s).1 (ctx s).2 := fun s => by
    by_cases hs : s.1 < t
    · exact (congrArg (fun p => AdmissiblePair Δ p.1 p.2) (joinCtx_addNat pref suf ⟨s.1, hs⟩)).mpr (hpref _)
    · have heq : s = Fin.natAdd t ⟨s.1 - t, by omega⟩ := by ext; simp; omega
      rw [heq]; exact (congrArg (fun p => AdmissiblePair Δ p.1 p.2) (joinCtx_natAdd pref suf _)).mpr (hsuf _)
  let D : PubHist t → ℝ := fun ph =>
    condUtil M P t (k + 1) (pref, ph) suf suf -
    condUtil M P t (k + 1) (pref, ph) (Fin.cons (x', (suf 0).2) (fun j => suf j.succ)) suf
  have hD_meas : Measurable D :=
    ((measurable_condUtil M P (k + 1) t).comp
      (show Measurable (fun ph : PubHist t => ((pref, ph), (suf, suf))) by fun_prop)).sub
    ((measurable_condUtil M P (k + 1) t).comp
      (show Measurable (fun ph : PubHist t => ((pref, ph), (Fin.cons (x', (suf 0).2) (fun j => suf j.succ), suf))) by fun_prop))
  have hD_bd : ∀ ph, |D ph| ≤ ((k + 1 : ℕ) : ℝ) := fun ph =>
    abs_le.mpr ⟨by linarith [condUtil_nonneg M P (k + 1) t (pref, ph) suf suf,
        condUtil_le M P (k + 1) t (pref, ph) (Fin.cons (x', (suf 0).2) (fun j => suf j.succ)) suf],
      by linarith [condUtil_le M P (k + 1) t (pref, ph) suf suf,
        condUtil_nonneg M P (k + 1) t (pref, ph) (Fin.cons (x', (suf 0).2) (fun j => suf j.succ)) suf]⟩
  suffices h : ∀ᵐ ph ∂(pubMeasure t), 0 < piWeight M t (pref, ph) → 0 ≤ D ph by
    filter_upwards [h] with ph hph hpi; linarith [hph hpi]
  refine cond_IC_ae_helper M hfP_meas hfP_pos hfP_int hfP_one hP_eq pref D hD_meas hD_bd fun A hA => ?_
  let σ₁ := singleRoundDev1 pref suf (fun s => (hpref s).1) (fun s => (hsuf s).1) A hA x' hx'
  let σ₂ := truthful2 ctx (fun s => (hadm s).2.1)
  let σ₁_tr := truthful1 ctx (fun s => (hadm s).1)
  have hne := (hNE ctx hadm P hP_sg).1 σ₁
  rw [← strategyUtil_truthful M P ctx (fun s => (hadm s).1) (fun s => (hadm s).2.1)] at hne
  have hagree_dev : ∀ (s : ℕ) (hs : s < t) (ph : PubHist s),
      σ₁.act s ph = (pref ⟨s, hs⟩).1 ∧ σ₂.act s ph = (pref ⟨s, hs⟩).2 := fun s hs ph => by
    have hlt : s < t + (k + 1) := by omega
    have hne_st : s ≠ t := Nat.ne_of_lt hs
    have heq : (⟨s, hlt⟩ : Fin (t + (k + 1))) = Fin.castAdd (k + 1) ⟨s, hs⟩ := rfl
    refine ⟨?_, ?_⟩
    · simp only [σ₁, singleRoundDev1, hne_st, ↓reduceDIte, hlt]; rw [heq, joinCtx_addNat]
    · simp only [σ₂, truthful2, hlt, ↓reduceDIte, ctx]; rw [heq, joinCtx_addNat]
  have hagree_tr : ∀ (s : ℕ) (hs : s < t) (ph : PubHist s),
      σ₁_tr.act s ph = (pref ⟨s, hs⟩).1 ∧ σ₂.act s ph = (pref ⟨s, hs⟩).2 := fun s hs ph => by
    have hlt : s < t + (k + 1) := by omega
    have heq : (⟨s, hlt⟩ : Fin (t + (k + 1))) = Fin.castAdd (k + 1) ⟨s, hs⟩ := rfl
    refine ⟨?_, ?_⟩
    · simp only [σ₁_tr, truthful1, hlt, ↓reduceDIte, ctx]; rw [heq, joinCtx_addNat]
    · simp only [σ₂, truthful2, hlt, ↓reduceDIte, ctx]; rw [heq, joinCtx_addNat]
  rw [strategyUtil_split_prefix M P σ₁ σ₂ t (k + 1) pref suf hagree_dev,
    strategyUtil_split_prefix M P σ₁_tr σ₂ t (k + 1) pref suf hagree_tr] at hne
  have hle_exp : prefixExp M P t pref (fun ph => strategyUtil M P σ₁ σ₂ t (k + 1) (pref, ph) suf) ≤
      prefixExp M P t pref (fun ph => strategyUtil M P σ₁_tr σ₂ t (k + 1) (pref, ph) suf) := by linarith
  have hG_dev : ∀ ph : PubHist t, strategyUtil M P σ₁ σ₂ t (k + 1) (pref, ph) suf =
      if ph ∈ A then condUtil M P t (k + 1) (pref, ph) (Fin.cons (x', (suf 0).2) (fun j => suf j.succ)) suf
      else condUtil M P t (k + 1) (pref, ph) suf suf := by
    intro ph
    have htail_eq : ∀ (h' : History (t + 1)),
        strategyUtil M P σ₁ σ₂ (t + 1) k h' (fun j => suf j.succ) =
        condUtil M P (t + 1) k h' (fun j => suf j.succ) (fun j => suf j.succ) := by
      intro h'
      have haux : ∀ (m s : ℕ) (hsm : s + m = t + (k + 1)) (hst : t < s) (h'' : History s),
          strategyUtil M P σ₁ σ₂ s m h'' (fun j => ctx ⟨s + j.1, by omega⟩) =
          condUtil M P s m h'' (fun j => ctx ⟨s + j.1, by omega⟩) (fun j => ctx ⟨s + j.1, by omega⟩) := by
        intro m
        induction m with
        | zero => intros; rfl
        | succ m ihm =>
          intro s hsm hst h''
          simp only [strategyUtil, condUtil]
          have hs_lt : s < t + (k + 1) := by omega
          have hx_eq : σ₁.act s h''.2 = (ctx ⟨s, hs_lt⟩).1 := by
            simp [σ₁, singleRoundDev1, Nat.ne_of_gt hst, hs_lt, ctx]
          have hy_eq : σ₂.act s h''.2 = (ctx ⟨s, hs_lt⟩).2 := by simp [σ₂, truthful2, hs_lt, ctx]
          simp only [hx_eq, hy_eq, Fin.val_zero, add_zero]
          have hfun_eq : (fun j : Fin m => ctx ⟨s + j.succ.1, by omega⟩) =
              (fun j : Fin m => ctx ⟨(s + 1) + j.1, by omega⟩) := by
            funext j; congr 1; ext; simp only [Fin.val_succ]; omega
          congr 1
          · congr 1; congr 1; congr 1; ext ξ; rw [hfun_eq]; exact ihm (s + 1) (by omega) (by omega) _
          · congr 1; congr 1; ext ξ; rw [hfun_eq]; exact ihm (s + 1) (by omega) (by omega) _
      have hstep := haux k (t + 1) (by omega) (Nat.lt_succ_self t) h'
      have hf : (fun j : Fin k => ctx ⟨(t + 1) + j.1, by omega⟩) = fun j => suf j.succ := by
        funext j
        have he : (⟨(t + 1) + j.1, by omega⟩ : Fin (t + (k + 1))) = Fin.natAdd t j.succ := by
          ext; simp [Fin.val_succ]; omega
        rw [he]; exact joinCtx_natAdd pref suf j.succ
      rwa [hf] at hstep
    have hx0 : σ₁.act t ph = if ph ∈ A then x' else (suf 0).1 := by simp [σ₁, singleRoundDev1]
    have hy0 : σ₂.act t ph = (suf 0).2 := by
      have hlt : t < t + (k + 1) := by omega
      have heq : (⟨t, hlt⟩ : Fin (t + (k + 1))) = Fin.natAdd t 0 := by ext; simp
      simp [σ₂, truthful2, hlt, ctx, heq, joinCtx_natAdd]
    split_ifs with hph
    · simp only [strategyUtil, condUtil, hx0, hy0, hph, ↓reduceIte, Fin.cons_zero, Fin.cons_succ]
      simp_rw [htail_eq]
    · simp only [strategyUtil, condUtil, hx0, hy0, hph, ↓reduceIte]
      simp_rw [htail_eq]
  have hG_tr : ∀ ph : PubHist t, strategyUtil M P σ₁_tr σ₂ t (k + 1) (pref, ph) suf =
      condUtil M P t (k + 1) (pref, ph) suf suf := fun ph => by
    have hstep := strategyUtil_truthful_aux M P ctx (fun s => (hadm s).1) (fun s => (hadm s).2.1)
      (k + 1) t (by omega) (pref, ph)
    have hf : (fun j : Fin (k + 1) => ctx ⟨t + j.1, by omega⟩) = suf := by
      funext j; exact joinCtx_natAdd pref suf j
    rwa [hf] at hstep
  have hexp_dev := prefixExp_eq_integral M hfP_meas hfP_pos hfP_int hfP_one hP_eq t pref
    (fun ph => strategyUtil M P σ₁ σ₂ t (k + 1) (pref, ph) suf) ((k + 1 : ℕ) : ℝ) (by positivity)
    ((measurable_strategyUtil M P σ₁ σ₂ (k + 1) t).comp
      (show Measurable (fun ph : PubHist t => ((pref, ph), suf)) by fun_prop))
    (fun ph => by rw [abs_of_nonneg (strategyUtil_nonneg M P σ₁ σ₂ (k + 1) t _ _)]; exact strategyUtil_le M P σ₁ σ₂ (k + 1) t _ _)
  have hexp_tr := prefixExp_eq_integral M hfP_meas hfP_pos hfP_int hfP_one hP_eq t pref
    (fun ph => strategyUtil M P σ₁_tr σ₂ t (k + 1) (pref, ph) suf) ((k + 1 : ℕ) : ℝ) (by positivity)
    ((measurable_strategyUtil M P σ₁_tr σ₂ (k + 1) t).comp
      (show Measurable (fun ph : PubHist t => ((pref, ph), suf)) by fun_prop))
    (fun ph => by rw [abs_of_nonneg (strategyUtil_nonneg M P σ₁_tr σ₂ (k + 1) t _ _)]; exact strategyUtil_le M P σ₁_tr σ₂ (k + 1) t _ _)
  rw [hexp_dev.2, hexp_tr.2] at hle_exp
  have hdiff : 0 ≤ ∫ ph, (piWeight M t (pref, ph) * prodDensity fP t pref ph *
      strategyUtil M P σ₁_tr σ₂ t (k + 1) (pref, ph) suf -
      piWeight M t (pref, ph) * prodDensity fP t pref ph *
      strategyUtil M P σ₁ σ₂ t (k + 1) (pref, ph) suf) ∂(pubMeasure t) := by
    rw [integral_sub hexp_tr.1 hexp_dev.1]; linarith
  have hind_eq : (fun ph => piWeight M t (pref, ph) * prodDensity fP t pref ph *
      strategyUtil M P σ₁_tr σ₂ t (k + 1) (pref, ph) suf -
      piWeight M t (pref, ph) * prodDensity fP t pref ph *
      strategyUtil M P σ₁ σ₂ t (k + 1) (pref, ph) suf) =
      A.indicator (fun ph => piWeight M t (pref, ph) * prodDensity fP t pref ph * D ph) := by
    ext ph
    rw [hG_dev ph, hG_tr ph]
    by_cases hph : ph ∈ A
    · simp [Set.indicator, hph, D]; ring
    · simp [Set.indicator, hph]
  rw [hind_eq, integral_indicator hA] at hdiff
  exact hdiff

lemma cond_IC2_ae (M : Mechanism) {Δ ν : ℝ} {t k : ℕ}
    (hNE : IsTruthfulNE M Δ ν (t + (k + 1)))
    {P : Measure ℝ} (hP_sg : IsSubGaussian ν P)
    {fP : ℝ → ℝ} (hfP_meas : Measurable fP) (hfP_pos : ∀ r, 0 < fP r)
    (hfP_int : Integrable fP volume) (hfP_one : ∫ r, fP r = 1)
    (hP_eq : P = volume.withDensity (fun r => ENNReal.ofReal (fP r)))
    (pref : Fin t → ℝ × ℝ) (hpref : ∀ s, AdmissiblePair Δ (pref s).1 (pref s).2)
    (suf : Fin (k + 1) → ℝ × ℝ) (hsuf : ∀ s, AdmissiblePair Δ (suf s).1 (suf s).2)
    (y' : ℝ) (hy' : y' ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ ph ∂(pubMeasure t), 0 < piWeight M t (pref, ph) →
      condUtil M P t (k + 1) (pref, ph) suf suf ≤
      condUtil M P t (k + 1) (pref, ph) (Fin.cons ((suf 0).1, y') (fun j => suf j.succ)) suf := by
  haveI : IsProbabilityMeasure P := hP_sg.1
  let ctx := joinCtx pref suf
  have hadm : ∀ s : Fin (t + (k + 1)), AdmissiblePair Δ (ctx s).1 (ctx s).2 := fun s => by
    by_cases hs : s.1 < t
    · exact (congrArg (fun p => AdmissiblePair Δ p.1 p.2) (joinCtx_addNat pref suf ⟨s.1, hs⟩)).mpr (hpref _)
    · have heq : s = Fin.natAdd t ⟨s.1 - t, by omega⟩ := by ext; simp; omega
      rw [heq]; exact (congrArg (fun p => AdmissiblePair Δ p.1 p.2) (joinCtx_natAdd pref suf _)).mpr (hsuf _)
  let D : PubHist t → ℝ := fun ph =>
    condUtil M P t (k + 1) (pref, ph) (Fin.cons ((suf 0).1, y') (fun j => suf j.succ)) suf -
    condUtil M P t (k + 1) (pref, ph) suf suf
  have hD_meas : Measurable D :=
    ((measurable_condUtil M P (k + 1) t).comp
      (show Measurable (fun ph : PubHist t => ((pref, ph), (Fin.cons ((suf 0).1, y') (fun j => suf j.succ), suf))) by fun_prop)).sub
    ((measurable_condUtil M P (k + 1) t).comp
      (show Measurable (fun ph : PubHist t => ((pref, ph), (suf, suf))) by fun_prop))
  have hD_bd : ∀ ph, |D ph| ≤ ((k + 1 : ℕ) : ℝ) := fun ph =>
    abs_le.mpr ⟨by linarith [condUtil_nonneg M P (k + 1) t (pref, ph) (Fin.cons ((suf 0).1, y') (fun j => suf j.succ)) suf,
        condUtil_le M P (k + 1) t (pref, ph) suf suf],
      by linarith [condUtil_le M P (k + 1) t (pref, ph) (Fin.cons ((suf 0).1, y') (fun j => suf j.succ)) suf,
        condUtil_nonneg M P (k + 1) t (pref, ph) suf suf]⟩
  suffices h : ∀ᵐ ph ∂(pubMeasure t), 0 < piWeight M t (pref, ph) → 0 ≤ D ph by
    filter_upwards [h] with ph hph hpi; linarith [hph hpi]
  refine cond_IC_ae_helper M hfP_meas hfP_pos hfP_int hfP_one hP_eq pref D hD_meas hD_bd fun A hA => ?_
  let σ₂ := singleRoundDev2 pref suf (fun s => (hpref s).2.1) (fun s => (hsuf s).2.1) A hA y' hy'
  let σ₁ := truthful1 ctx (fun s => (hadm s).1)
  let σ₂_tr := truthful2 ctx (fun s => (hadm s).2.1)
  have hne := (hNE ctx hadm P hP_sg).2 σ₂
  rw [← strategyUtil_truthful M P ctx (fun s => (hadm s).1) (fun s => (hadm s).2.1)] at hne
  have hagree_dev : ∀ (s : ℕ) (hs : s < t) (ph : PubHist s),
      σ₁.act s ph = (pref ⟨s, hs⟩).1 ∧ σ₂.act s ph = (pref ⟨s, hs⟩).2 := fun s hs ph => by
    have hlt : s < t + (k + 1) := by omega
    have hne_st : s ≠ t := Nat.ne_of_lt hs
    have heq : (⟨s, hlt⟩ : Fin (t + (k + 1))) = Fin.castAdd (k + 1) ⟨s, hs⟩ := rfl
    refine ⟨?_, ?_⟩
    · simp only [σ₁, truthful1, hlt, ↓reduceDIte, ctx]; rw [heq, joinCtx_addNat]
    · simp only [σ₂, singleRoundDev2, hne_st, ↓reduceDIte, hlt]; rw [heq, joinCtx_addNat]
  have hagree_tr : ∀ (s : ℕ) (hs : s < t) (ph : PubHist s),
      σ₁.act s ph = (pref ⟨s, hs⟩).1 ∧ σ₂_tr.act s ph = (pref ⟨s, hs⟩).2 := fun s hs ph => by
    have hlt : s < t + (k + 1) := by omega
    have heq : (⟨s, hlt⟩ : Fin (t + (k + 1))) = Fin.castAdd (k + 1) ⟨s, hs⟩ := rfl
    refine ⟨?_, ?_⟩
    · simp only [σ₁, truthful1, hlt, ↓reduceDIte, ctx]; rw [heq, joinCtx_addNat]
    · simp only [σ₂_tr, truthful2, hlt, ↓reduceDIte, ctx]; rw [heq, joinCtx_addNat]
  rw [strategyUtil_split_prefix M P σ₁ σ₂ t (k + 1) pref suf hagree_dev,
    strategyUtil_split_prefix M P σ₁ σ₂_tr t (k + 1) pref suf hagree_tr] at hne
  have hle_exp : prefixExp M P t pref (fun ph => strategyUtil M P σ₁ σ₂_tr t (k + 1) (pref, ph) suf) ≤
      prefixExp M P t pref (fun ph => strategyUtil M P σ₁ σ₂ t (k + 1) (pref, ph) suf) := by linarith
  have hG_dev : ∀ ph : PubHist t, strategyUtil M P σ₁ σ₂ t (k + 1) (pref, ph) suf =
      if ph ∈ A then condUtil M P t (k + 1) (pref, ph) (Fin.cons ((suf 0).1, y') (fun j => suf j.succ)) suf
      else condUtil M P t (k + 1) (pref, ph) suf suf := by
    intro ph
    have htail_eq : ∀ (h' : History (t + 1)),
        strategyUtil M P σ₁ σ₂ (t + 1) k h' (fun j => suf j.succ) =
        condUtil M P (t + 1) k h' (fun j => suf j.succ) (fun j => suf j.succ) := by
      intro h'
      have haux : ∀ (m s : ℕ) (hsm : s + m = t + (k + 1)) (hst : t < s) (h'' : History s),
          strategyUtil M P σ₁ σ₂ s m h'' (fun j => ctx ⟨s + j.1, by omega⟩) =
          condUtil M P s m h'' (fun j => ctx ⟨s + j.1, by omega⟩) (fun j => ctx ⟨s + j.1, by omega⟩) := by
        intro m
        induction m with
        | zero => intros; rfl
        | succ m ihm =>
          intro s hsm hst h''
          simp only [strategyUtil, condUtil]
          have hs_lt : s < t + (k + 1) := by omega
          have hx_eq : σ₁.act s h''.2 = (ctx ⟨s, hs_lt⟩).1 := by simp [σ₁, truthful1, hs_lt, ctx]
          have hy_eq : σ₂.act s h''.2 = (ctx ⟨s, hs_lt⟩).2 := by
            simp [σ₂, singleRoundDev2, Nat.ne_of_gt hst, hs_lt, ctx]
          simp only [hx_eq, hy_eq, Fin.val_zero, add_zero]
          have hfun_eq : (fun j : Fin m => ctx ⟨s + j.succ.1, by omega⟩) =
              (fun j : Fin m => ctx ⟨(s + 1) + j.1, by omega⟩) := by
            funext j; congr 1; ext; simp only [Fin.val_succ]; omega
          congr 1
          · congr 1; congr 1; congr 1; ext ξ; rw [hfun_eq]; exact ihm (s + 1) (by omega) (by omega) _
          · congr 1; congr 1; ext ξ; rw [hfun_eq]; exact ihm (s + 1) (by omega) (by omega) _
      have hstep := haux k (t + 1) (by omega) (Nat.lt_succ_self t) h'
      have hf : (fun j : Fin k => ctx ⟨(t + 1) + j.1, by omega⟩) = fun j => suf j.succ := by
        funext j
        have he : (⟨(t + 1) + j.1, by omega⟩ : Fin (t + (k + 1))) = Fin.natAdd t j.succ := by
          ext; simp [Fin.val_succ]; omega
        rw [he]; exact joinCtx_natAdd pref suf j.succ
      rwa [hf] at hstep
    have hx0 : σ₁.act t ph = (suf 0).1 := by
      have hlt : t < t + (k + 1) := by omega
      have heq : (⟨t, hlt⟩ : Fin (t + (k + 1))) = Fin.natAdd t 0 := by ext; simp
      simp [σ₁, truthful1, hlt, ctx, heq, joinCtx_natAdd]
    have hy0 : σ₂.act t ph = if ph ∈ A then y' else (suf 0).2 := by simp [σ₂, singleRoundDev2]
    split_ifs with hph
    · simp only [strategyUtil, condUtil, hx0, hy0, hph, ↓reduceIte, Fin.cons_zero, Fin.cons_succ]
      simp_rw [htail_eq]
    · simp only [strategyUtil, condUtil, hx0, hy0, hph, ↓reduceIte]
      simp_rw [htail_eq]
  have hG_tr : ∀ ph : PubHist t, strategyUtil M P σ₁ σ₂_tr t (k + 1) (pref, ph) suf =
      condUtil M P t (k + 1) (pref, ph) suf suf := fun ph => by
    have hstep := strategyUtil_truthful_aux M P ctx (fun s => (hadm s).1) (fun s => (hadm s).2.1)
      (k + 1) t (by omega) (pref, ph)
    have hf : (fun j : Fin (k + 1) => ctx ⟨t + j.1, by omega⟩) = suf := by
      funext j; exact joinCtx_natAdd pref suf j
    rwa [hf] at hstep
  have hexp_dev := prefixExp_eq_integral M hfP_meas hfP_pos hfP_int hfP_one hP_eq t pref
    (fun ph => strategyUtil M P σ₁ σ₂ t (k + 1) (pref, ph) suf) ((k + 1 : ℕ) : ℝ) (by positivity)
    ((measurable_strategyUtil M P σ₁ σ₂ (k + 1) t).comp
      (show Measurable (fun ph : PubHist t => ((pref, ph), suf)) by fun_prop))
    (fun ph => by rw [abs_of_nonneg (strategyUtil_nonneg M P σ₁ σ₂ (k + 1) t _ _)]; exact strategyUtil_le M P σ₁ σ₂ (k + 1) t _ _)
  have hexp_tr := prefixExp_eq_integral M hfP_meas hfP_pos hfP_int hfP_one hP_eq t pref
    (fun ph => strategyUtil M P σ₁ σ₂_tr t (k + 1) (pref, ph) suf) ((k + 1 : ℕ) : ℝ) (by positivity)
    ((measurable_strategyUtil M P σ₁ σ₂_tr (k + 1) t).comp
      (show Measurable (fun ph : PubHist t => ((pref, ph), suf)) by fun_prop))
    (fun ph => by rw [abs_of_nonneg (strategyUtil_nonneg M P σ₁ σ₂_tr (k + 1) t _ _)]; exact strategyUtil_le M P σ₁ σ₂_tr (k + 1) t _ _)
  rw [hexp_dev.2, hexp_tr.2] at hle_exp
  have hdiff : 0 ≤ ∫ ph, (piWeight M t (pref, ph) * prodDensity fP t pref ph *
      strategyUtil M P σ₁ σ₂ t (k + 1) (pref, ph) suf -
      piWeight M t (pref, ph) * prodDensity fP t pref ph *
      strategyUtil M P σ₁ σ₂_tr t (k + 1) (pref, ph) suf) ∂(pubMeasure t) := by
    rw [integral_sub hexp_dev.1 hexp_tr.1]; linarith
  have hind_eq : (fun ph => piWeight M t (pref, ph) * prodDensity fP t pref ph *
      strategyUtil M P σ₁ σ₂ t (k + 1) (pref, ph) suf -
      piWeight M t (pref, ph) * prodDensity fP t pref ph *
      strategyUtil M P σ₁ σ₂_tr t (k + 1) (pref, ph) suf) =
      A.indicator (fun ph => piWeight M t (pref, ph) * prodDensity fP t pref ph * D ph) := by
    ext ph
    rw [hG_dev ph, hG_tr ph]
    by_cases hph : ph ∈ A
    · simp [Set.indicator, hph, D]; ring
    · simp [Set.indicator, hph]
  rw [hind_eq, integral_indicator hA] at hdiff
  exact hdiff

end

end FrontierRL.StrategicBandits525

end Stage1_Defs

-- ============================================================================
-- Stage2_SubGaussian
-- ============================================================================

section Stage2_SubGaussian

namespace FrontierRL.StrategicBandits525

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real Topology BigOperators Classical

noncomputable section

-- Section 5: 3-point centered sub-Gaussian family (Lemma 1) and QParam convolutions.

def q0_threePt (u v ν : ℝ) : ℝ :=
  let M0 := max (max u v) 1
  let R0 := 1 + u / v
  min (1 / (2 * R0))
    (min (ν ^ 2 / (2 * R0 * M0 ^ 2 * Real.exp M0))
      ((1 - Real.exp (-(ν ^ 2) / 4)) / (R0 * Real.exp (M0 ^ 2 / ν ^ 2))))

lemma q0_threePt_pos {u v ν : ℝ} (hu : 0 < u) (hv : 0 < v) (hν : 0 < ν) :
    0 < q0_threePt u v ν := by
  unfold q0_threePt
  have hM0 : 0 < max (max u v) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR0 : 0 < 1 + u / v := by positivity
  have hexp_lt : Real.exp (-(ν ^ 2) / 4) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < ν ^ 2 / 4 := by positivity
    rw [neg_div]; linarith
  have h1 : 0 < 1 / (2 * (1 + u / v)) := by positivity
  have h2 : 0 < ν ^ 2 / (2 * (1 + u / v) * (max (max u v) 1) ^ 2 * Real.exp (max (max u v) 1)) := by
    positivity
  have h3 : 0 < (1 - Real.exp (-(ν ^ 2) / 4)) /
      ((1 + u / v) * Real.exp ((max (max u v) 1) ^ 2 / ν ^ 2)) :=
    div_pos (sub_pos.mpr hexp_lt) (by positivity)
  exact lt_min h1 (lt_min h2 h3)

lemma exp_sub_one_sub_le_sq_exp_abs (x : ℝ) :
    Real.exp x - 1 - x ≤ x ^ 2 / 2 * Real.exp |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    let h : ℝ → ℝ := fun t => t ^ 2 / 2 * Real.exp t - (Real.exp t - 1 - t)
    let h' : ℝ → ℝ := fun t => (t ^ 2 / 2 + t - 1) * Real.exp t + 1
    have hderiv1 : ∀ t : ℝ, HasDerivAt h (h' t) t := by
      intro t
      have ha : HasDerivAt (fun u : ℝ => u ^ 2 / 2 * Real.exp u)
          (t * Real.exp t + t ^ 2 / 2 * Real.exp t) t := by
        have hp : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        exact hp.mul (Real.hasDerivAt_exp t)
      have hb : HasDerivAt (fun u : ℝ => Real.exp u - 1 - u) (Real.exp t - 1) t := by
        have := ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
        simpa using this
      convert ha.sub hb using 1
      dsimp only [h']; ring
    have hderiv2 : ∀ t : ℝ, HasDerivAt h' ((t ^ 2 / 2 + 2 * t) * Real.exp t) t := by
      intro t
      have hp : HasDerivAt (fun u : ℝ => u ^ 2 / 2 + u - 1) (t + 1) t := by
        have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        have h2 := (h1.add (hasDerivAt_id t)).sub_const 1
        convert h2 using 1
      have hm := (hp.mul (Real.hasDerivAt_exp t)).add_const 1
      convert hm using 1; ring
    have hmono' : MonotoneOn h' (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hderiv2 t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv2 t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv2 t).deriv]
          have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
          positivity)
    have hmono : MonotoneOn h (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hderiv1 t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv1 t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv1 t).deriv]
          have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
          have h0 : h' 0 ≤ h' t := hmono' (Set.left_mem_Ici) ht0 ht0
          simpa [h'] using h0)
    have hge : h 0 ≤ h x := hmono Set.left_mem_Ici hx hx
    simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.exp_zero, zero_mul, sub_self] at hge
    linarith
  · have ht : 0 ≤ -x := by linarith
    rw [abs_of_neg hx]
    let g : ℝ → ℝ := fun t => t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
    have hgderiv : ∀ t : ℝ, HasDerivAt g (t + Real.exp (-t) - 1) t := by
      intro t
      have ha : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
        have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        convert this using 1; ring
      have hb := (he.sub_const 1).add (hasDerivAt_id t)
      convert ha.sub hb using 1; ring
    have hgmono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hgderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hgderiv t).differentiableAt.differentiableWithinAt)
        (fun t _ => by
          rw [(hgderiv t).deriv]
          linarith [Real.add_one_le_exp (-t)])
    have hg0 : g 0 ≤ g (-x) := hgmono Set.left_mem_Ici ht ht
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      neg_zero, Real.exp_zero, sub_self, add_zero, neg_neg] at hg0
    have hexp1 : 1 ≤ Real.exp (-x) := Real.one_le_exp ht
    have hsq : (-x) ^ 2 / 2 = x ^ 2 / 2 := by ring
    have hmul : x ^ 2 / 2 ≤ x ^ 2 / 2 * Real.exp (-x) := by
      have : 0 ≤ x ^ 2 / 2 := by positivity
      nlinarith
    linarith

lemma exp_sub_one_sub_le_exp_abs (x : ℝ) :
    Real.exp x - 1 - x ≤ Real.exp |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith
  · rw [abs_of_neg hx]
    have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx.le
    have h2 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    linarith

lemma threePt_mgf_bound_aux {u v ν q M0 R0 lam : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hν : 0 < ν) (hq0 : 0 < q)
    (hM0_pos : 0 < M0) (hu_le : u ≤ M0) (hv_le : v ≤ M0) (hR0_eq : R0 = 1 + u / v)
    (hq_le2 : q ≤ ν ^ 2 / (2 * R0 * M0 ^ 2 * Real.exp M0))
    (hq_le3 : q ≤ (1 - Real.exp (-(ν ^ 2) / 4)) / (R0 * Real.exp (M0 ^ 2 / ν ^ 2))) :
    1 + q * ((Real.exp (-(lam * u)) - 1 - (-(lam * u))) +
      (u / v) * (Real.exp (lam * v) - 1 - lam * v)) ≤
      Real.exp (lam ^ 2 * ν ^ 2 / 4) := by
  have hR0_pos : 0 < R0 := by rw [hR0_eq]; positivity
  have huv : 0 ≤ u / v := by positivity
  by_cases hlam : |lam| ≤ 1
  · have hlu : |-(lam * u)| ≤ M0 := by rw [abs_neg, abs_mul, abs_of_pos hu]; nlinarith only [hlam, hu, hu_le, abs_nonneg lam]
    have hlv : |lam * v| ≤ M0 := by rw [abs_mul, abs_of_pos hv]; nlinarith only [hlam, hv, hv_le, abs_nonneg lam]
    have hsq_u : (-(lam * u)) ^ 2 / 2 ≤ lam ^ 2 * M0 ^ 2 / 2 := by
      have : u ^ 2 ≤ M0 ^ 2 := by nlinarith only [hu, hu_le]
      nlinarith only [this, sq_nonneg lam]
    have hsq_v : (lam * v) ^ 2 / 2 ≤ lam ^ 2 * M0 ^ 2 / 2 := by
      have : v ^ 2 ≤ M0 ^ 2 := by nlinarith only [hv, hv_le]
      nlinarith only [this, sq_nonneg lam]
    have hb1 : Real.exp (-(lam * u)) - 1 - (-(lam * u)) ≤ (lam ^ 2 * M0 ^ 2 / 2) * Real.exp M0 :=
      le_trans (exp_sub_one_sub_le_sq_exp_abs _)
        (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlu) (by positivity))
          (mul_le_mul_of_nonneg_right hsq_u (Real.exp_pos _).le))
    have hb2 : Real.exp (lam * v) - 1 - lam * v ≤ (lam ^ 2 * M0 ^ 2 / 2) * Real.exp M0 :=
      le_trans (exp_sub_one_sub_le_sq_exp_abs _)
        (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlv) (by positivity))
          (mul_le_mul_of_nonneg_right hsq_v (Real.exp_pos _).le))
    have hbr : (Real.exp (-(lam * u)) - 1 - (-(lam * u))) +
        (u / v) * (Real.exp (lam * v) - 1 - lam * v) ≤
        R0 * ((lam ^ 2 * M0 ^ 2 / 2) * Real.exp M0) := by
      have hmul := mul_le_mul_of_nonneg_left hb2 huv
      rw [hR0_eq]; linarith only [hb1, hmul]
    have hq_mul : q * (R0 * ((lam ^ 2 * M0 ^ 2 / 2) * Real.exp M0)) ≤ lam ^ 2 * ν ^ 2 / 4 := by
      have hden : 0 < 2 * R0 * M0 ^ 2 * Real.exp M0 := by positivity
      have hq' := (le_div_iff₀ hden).mp hq_le2
      have h1 := mul_le_mul_of_nonneg_right hq' (sq_nonneg lam)
      linarith only [h1]
    have h1 : 1 + q * ((Real.exp (-(lam * u)) - 1 - (-(lam * u))) +
        (u / v) * (Real.exp (lam * v) - 1 - lam * v)) ≤ 1 + lam ^ 2 * ν ^ 2 / 4 := by
      linarith only [mul_le_mul_of_nonneg_left hbr hq0.le, hq_mul]
    exact le_trans h1 (by linarith only [Real.add_one_le_exp (lam ^ 2 * ν ^ 2 / 4)])
  · have hlam_gt : 1 < |lam| := lt_of_not_ge hlam
    have hlu : |-(lam * u)| ≤ M0 * |lam| := by
      rw [abs_neg, abs_mul, abs_of_pos hu]; nlinarith only [hu_le, abs_nonneg lam]
    have hlv : |lam * v| ≤ M0 * |lam| := by
      rw [abs_mul, abs_of_pos hv]; nlinarith only [hv_le, abs_nonneg lam]
    have hb1 : Real.exp (-(lam * u)) - 1 - (-(lam * u)) ≤ Real.exp (M0 * |lam|) :=
      le_trans (exp_sub_one_sub_le_exp_abs _) (Real.exp_le_exp.mpr hlu)
    have hb2 : Real.exp (lam * v) - 1 - lam * v ≤ Real.exp (M0 * |lam|) :=
      le_trans (exp_sub_one_sub_le_exp_abs _) (Real.exp_le_exp.mpr hlv)
    have hbr : (Real.exp (-(lam * u)) - 1 - (-(lam * u))) +
        (u / v) * (Real.exp (lam * v) - 1 - lam * v) ≤ R0 * Real.exp (M0 * |lam|) := by
      have hmul := mul_le_mul_of_nonneg_left hb2 huv
      rw [hR0_eq]; linarith only [hb1, hmul]
    have hcsq : M0 * |lam| ≤ M0 ^ 2 / ν ^ 2 + lam ^ 2 * ν ^ 2 / 4 := by
      have hνne : ν ≠ 0 := hν.ne'
      have h1 : (ν * |lam| / 2 - M0 / ν) ^ 2 = |lam| ^ 2 * ν ^ 2 / 4 - M0 * |lam| + M0 ^ 2 / ν ^ 2 := by
        field_simp; ring
      rw [sq_abs] at h1
      linarith only [h1, sq_nonneg (ν * |lam| / 2 - M0 / ν)]
    have hexp_csq : Real.exp (M0 * |lam|) ≤ Real.exp (M0 ^ 2 / ν ^ 2) * Real.exp (lam ^ 2 * ν ^ 2 / 4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hcsq
    have hq_mul : q * (R0 * Real.exp (M0 ^ 2 / ν ^ 2)) ≤ 1 - Real.exp (-(ν ^ 2) / 4) :=
      (le_div_iff₀ (mul_pos hR0_pos (Real.exp_pos _))).mp hq_le3
    have hlam_sq : 1 ≤ lam ^ 2 := by
      have : 1 < |lam| ^ 2 := by nlinarith only [hlam_gt]
      rw [sq_abs] at this; exact this.le
    have htail : Real.exp (-(lam ^ 2 * ν ^ 2 / 4)) ≤ Real.exp (-(ν ^ 2) / 4) := by
      apply Real.exp_le_exp.mpr
      have hν2 : 0 ≤ ν ^ 2 := sq_nonneg ν
      nlinarith only [hlam_sq, hν2]
    have hprod_one : Real.exp (lam ^ 2 * ν ^ 2 / 4) * Real.exp (-(lam ^ 2 * ν ^ 2 / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : 1 + q * ((Real.exp (-(lam * u)) - 1 - (-(lam * u))) +
        (u / v) * (Real.exp (lam * v) - 1 - lam * v)) ≤
        1 + (1 - Real.exp (-(ν ^ 2) / 4)) * Real.exp (lam ^ 2 * ν ^ 2 / 4) := by
      calc
        _ ≤ 1 + q * (R0 * Real.exp (M0 * |lam|)) := by
          linarith only [mul_le_mul_of_nonneg_left hbr hq0.le]
        _ ≤ 1 + q * (R0 * (Real.exp (M0 ^ 2 / ν ^ 2) * Real.exp (lam ^ 2 * ν ^ 2 / 4))) := by
          have := mul_le_mul_of_nonneg_left hexp_csq hR0_pos.le
          linarith only [mul_le_mul_of_nonneg_left this hq0.le]
        _ = 1 + (q * (R0 * Real.exp (M0 ^ 2 / ν ^ 2))) * Real.exp (lam ^ 2 * ν ^ 2 / 4) := by ring
        _ ≤ 1 + (1 - Real.exp (-(ν ^ 2) / 4)) * Real.exp (lam ^ 2 * ν ^ 2 / 4) := by
          linarith only [mul_le_mul_of_nonneg_right hq_mul (Real.exp_pos (lam ^ 2 * ν ^ 2 / 4)).le]
    have h2 : 1 + (1 - Real.exp (-(ν ^ 2) / 4)) * Real.exp (lam ^ 2 * ν ^ 2 / 4) ≤
        Real.exp (lam ^ 2 * ν ^ 2 / 4) := by
      have hm := mul_le_mul_of_nonneg_left htail (Real.exp_pos (lam ^ 2 * ν ^ 2 / 4)).le
      have hcomm : Real.exp (lam ^ 2 * ν ^ 2 / 4) * Real.exp (-(ν ^ 2) / 4) =
          Real.exp (-(ν ^ 2) / 4) * Real.exp (lam ^ 2 * ν ^ 2 / 4) := mul_comm _ _
      linarith only [hm, hprod_one, hcomm]
    exact le_trans h1 h2

lemma threePt_mgf_bound {u v ν q : ℝ} (hu : 0 < u) (hv : 0 < v) (hν : 0 < ν)
    (hq0 : 0 < q) (hq : q ≤ q0_threePt u v ν) (lam : ℝ) :
    (1 - q * (1 + u / v)) * Real.exp (lam * 0) +
      q * Real.exp (lam * (-u)) + (q * (u / v)) * Real.exp (lam * v) ≤
      Real.exp (lam ^ 2 * ν ^ 2 / 4) := by
  have hrew : (1 - q * (1 + u / v)) * Real.exp (lam * 0) +
      q * Real.exp (lam * (-u)) + (q * (u / v)) * Real.exp (lam * v) =
      1 + q * ((Real.exp (-(lam * u)) - 1 - (-(lam * u))) +
        (u / v) * (Real.exp (lam * v) - 1 - lam * v)) := by
    simp only [mul_zero, Real.exp_zero, mul_one, mul_neg]
    have hvne : v ≠ 0 := hv.ne'
    field_simp; ring
  rw [hrew]
  exact threePt_mgf_bound_aux hu hv hν hq0
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (le_trans (le_max_left u v) (le_max_left _ 1))
    (le_trans (le_max_right u v) (le_max_left _ 1)) rfl
    (le_trans hq (le_trans (min_le_right _ _) (min_le_left _ _)))
    (le_trans hq (le_trans (min_le_right _ _) (min_le_right _ _)))

-- Countable rational family QParam ν.

inductive QParam (ν : ℝ) : Type
  | dirac0 : QParam ν
  | threePt (u v q : ℚ) (hu : 0 < u) (hv : 0 < v) (hq : 0 < q)
      (hq0 : (q : ℝ) ≤ q0_threePt (u : ℝ) (v : ℝ) ν) : QParam ν

instance instCountableQParam (ν : ℝ) : Countable (QParam ν) := by
  let f : QParam ν → Option (ℚ × ℚ × ℚ)
    | .dirac0 => none
    | .threePt u v q _ _ _ _ => some (u, v, q)
  have hf : Function.Injective f := by
    rintro (_ | ⟨u₁, v₁, q₁, _, _, _, _⟩) (_ | ⟨u₂, v₂, q₂, _, _, _, _⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
  exact hf.countable

def qpExp1 {ν : ℝ} : QParam ν → (ℝ → ℝ) → ℝ
  | .dirac0, f => f 0
  | .threePt u v q _ _ _ _, f =>
    let ur : ℝ := (u : ℝ)
    let vr : ℝ := (v : ℝ)
    let qr : ℝ := (q : ℝ)
    (1 - qr * (1 + ur / vr)) * f 0 + qr * f (-ur) + (qr * (ur / vr)) * f vr

def qpExp {ν : ℝ} (qp : QParam ν) : (m : ℕ) → ((Fin m → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | m + 1, f => qpExp1 qp fun z0 => qpExp qp m fun z' => f (Fin.cons z0 z')

def qpDensity {ν : ℝ} : QParam ν → ℝ → ℝ → ℝ
  | .dirac0, σ, r => gaussPDF σ r
  | .threePt u v q _ _ _ _, σ, r =>
    let ur : ℝ := (u : ℝ)
    let vr : ℝ := (v : ℝ)
    let qr : ℝ := (q : ℝ)
    (1 - qr * (1 + ur / vr)) * gaussPDF σ r +
      qr * gaussPDF σ (r + ur) + (qr * (ur / vr)) * gaussPDF σ (r - vr)

def qpConvGauss {ν : ℝ} (qp : QParam ν) (σ : ℝ) : Measure ℝ :=
  volume.withDensity (fun r => ENNReal.ofReal (qpDensity qp σ r))

lemma qpWeights_pos {ν : ℝ} {u v q : ℚ} (hu : 0 < u) (hv : 0 < v) (hq : 0 < q)
    (hq0 : (q : ℝ) ≤ q0_threePt (u : ℝ) (v : ℝ) ν) :
    0 < 1 - (q : ℝ) * (1 + (u : ℝ) / (v : ℝ)) ∧ 0 < (q : ℝ) ∧ 0 < (q : ℝ) * ((u : ℝ) / (v : ℝ)) := by
  have hu' : (0 : ℝ) < (u : ℝ) := Rat.cast_pos.mpr hu
  have hv' : (0 : ℝ) < (v : ℝ) := Rat.cast_pos.mpr hv
  have hq' : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  have hR0 : 0 < 1 + (u : ℝ) / (v : ℝ) := by positivity
  have hle : (q : ℝ) ≤ 1 / (2 * (1 + (u : ℝ) / (v : ℝ))) := le_trans hq0 (min_le_left _ _)
  have hmul : (q : ℝ) * (1 + (u : ℝ) / (v : ℝ)) ≤ 1 / 2 := by
    have := (le_div_iff₀ (show 0 < 2 * (1 + (u : ℝ) / (v : ℝ)) by positivity)).mp hle
    linarith
  exact ⟨by linarith, hq', by positivity⟩

lemma qpExp1_const {ν : ℝ} (qp : QParam ν) (c : ℝ) : qpExp1 qp (fun _ => c) = c := by
  cases qp with
  | dirac0 => rfl
  | threePt u v q _ _ _ _ => simp only [qpExp1]; ring

lemma qpExp1_add {ν : ℝ} (qp : QParam ν) (f g : ℝ → ℝ) :
    qpExp1 qp (fun z => f z + g z) = qpExp1 qp f + qpExp1 qp g := by
  cases qp with
  | dirac0 => rfl
  | threePt u v q _ _ _ _ => simp only [qpExp1]; ring

lemma qpExp1_sub {ν : ℝ} (qp : QParam ν) (f g : ℝ → ℝ) :
    qpExp1 qp (fun z => f z - g z) = qpExp1 qp f - qpExp1 qp g := by
  cases qp with
  | dirac0 => rfl
  | threePt u v q _ _ _ _ => simp only [qpExp1]; ring

lemma qpExp1_const_mul {ν : ℝ} (qp : QParam ν) (c : ℝ) (f : ℝ → ℝ) :
    qpExp1 qp (fun z => c * f z) = c * qpExp1 qp f := by
  cases qp with
  | dirac0 => rfl
  | threePt u v q _ _ _ _ => simp only [qpExp1]; ring

lemma qpExp1_mono {ν : ℝ} (qp : QParam ν) {f g : ℝ → ℝ} (h : ∀ z, f z ≤ g z) :
    qpExp1 qp f ≤ qpExp1 qp g := by
  cases qp with
  | dirac0 => exact h 0
  | threePt u v q hu hv hq hq0 =>
    rcases qpWeights_pos hu hv hq hq0 with ⟨hw0, hw1, hw2⟩
    simp only [qpExp1]
    have h1 := mul_le_mul_of_nonneg_left (h 0) hw0.le
    have h2 := mul_le_mul_of_nonneg_left (h (-(u : ℝ))) hw1.le
    have h3 := mul_le_mul_of_nonneg_left (h (v : ℝ)) hw2.le
    linarith

lemma qpExp1_nonneg {ν : ℝ} (qp : QParam ν) {f : ℝ → ℝ} (h : ∀ z, 0 ≤ f z) :
    0 ≤ qpExp1 qp f := by
  simpa [qpExp1_const] using qpExp1_mono qp h

lemma abs_qpExp1_le {ν : ℝ} (qp : QParam ν) (f : ℝ → ℝ) :
    |qpExp1 qp f| ≤ qpExp1 qp (fun z => |f z|) := by
  rw [abs_le]
  refine ⟨?_, qpExp1_mono qp fun z => le_abs_self (f z)⟩
  have h := qpExp1_mono qp (f := fun z => -|f z|) (g := f) fun z => neg_abs_le (f z)
  have hneg : qpExp1 qp (fun z => -|f z|) = -qpExp1 qp (fun z => |f z|) := by
    simpa [neg_one_mul] using qpExp1_const_mul qp (-1) (fun z => |f z|)
  linarith

lemma qpExp_const {ν : ℝ} (qp : QParam ν) : ∀ (m : ℕ) (c : ℝ), qpExp qp m (fun _ => c) = c
  | 0, _ => rfl
  | m + 1, c => by simp only [qpExp, qpExp_const qp m c, qpExp1_const]

lemma qpExp_add {ν : ℝ} (qp : QParam ν) : ∀ (m : ℕ) (f g : (Fin m → ℝ) → ℝ),
    qpExp qp m (fun z => f z + g z) = qpExp qp m f + qpExp qp m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [qpExp]
    simp_rw [qpExp_add qp m]
    exact qpExp1_add qp _ _

lemma qpExp_sub {ν : ℝ} (qp : QParam ν) : ∀ (m : ℕ) (f g : (Fin m → ℝ) → ℝ),
    qpExp qp m (fun z => f z - g z) = qpExp qp m f - qpExp qp m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [qpExp]
    simp_rw [qpExp_sub qp m]
    exact qpExp1_sub qp _ _

lemma qpExp_const_mul {ν : ℝ} (qp : QParam ν) : ∀ (m : ℕ) (c : ℝ) (f : (Fin m → ℝ) → ℝ),
    qpExp qp m (fun z => c * f z) = c * qpExp qp m f
  | 0, _, _ => rfl
  | m + 1, c, f => by
    simp only [qpExp]
    simp_rw [qpExp_const_mul qp m c]
    exact qpExp1_const_mul qp c _

lemma qpExp_mono {ν : ℝ} (qp : QParam ν) : ∀ (m : ℕ) {f g : (Fin m → ℝ) → ℝ},
    (∀ z, f z ≤ g z) → qpExp qp m f ≤ qpExp qp m g
  | 0, _, _, h => h Fin.elim0
  | m + 1, _, _, h => qpExp1_mono qp fun z0 => qpExp_mono qp m fun z' => h (Fin.cons z0 z')

lemma qpExp_nonneg {ν : ℝ} (qp : QParam ν) (m : ℕ) {f : (Fin m → ℝ) → ℝ} (h : ∀ z, 0 ≤ f z) :
    0 ≤ qpExp qp m f := by
  simpa [qpExp_const] using qpExp_mono qp m h

lemma qpExp_dirac0_gen {ν : ℝ} : ∀ (m : ℕ) (f : (Fin m → ℝ) → ℝ),
    qpExp (QParam.dirac0 : QParam ν) m f = f 0
  | 0, f => by simp only [qpExp]; congr 1; funext i; exact Fin.elim0 i
  | m + 1, f => by
    simp only [qpExp, qpExp1, qpExp_dirac0_gen m]
    congr 1; funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma qpDensity_pos {ν σ : ℝ} (hσ : 0 < σ) (qp : QParam ν) (r : ℝ) : 0 < qpDensity qp σ r := by
  cases qp with
  | dirac0 => exact gaussPDF_pos hσ r
  | threePt u v q hu hv hq hq0 =>
    rcases qpWeights_pos hu hv hq hq0 with ⟨hw0, hw1, hw2⟩
    simp only [qpDensity]
    have h1 := mul_pos hw0 (gaussPDF_pos hσ r)
    have h2 := mul_pos hw1 (gaussPDF_pos hσ (r + u))
    have h3 := mul_pos hw2 (gaussPDF_pos hσ (r - v))
    linarith

@[fun_prop]
lemma measurable_qpDensity {ν : ℝ} (qp : QParam ν) (σ : ℝ) : Measurable (qpDensity qp σ) := by
  cases qp with
  | dirac0 => exact measurable_gaussPDF σ
  | threePt u v q _ _ _ _ => unfold qpDensity; fun_prop

lemma integrable_qpDensity {ν : ℝ} (qp : QParam ν) (σ : ℝ) : Integrable (qpDensity qp σ) := by
  cases qp with
  | dirac0 => exact integrable_gaussPDF σ
  | threePt u v q _ _ _ _ =>
    unfold qpDensity
    refine (((integrable_gaussPDF σ).const_mul _).add
      (((integrable_gaussPDF σ).comp_add_right _).const_mul _)).add
      (((integrable_gaussPDF σ).comp_sub_right _).const_mul _)

lemma integral_qpDensity {ν σ : ℝ} (hσ : 0 < σ) (qp : QParam ν) :
    ∫ r, qpDensity qp σ r = 1 := by
  cases qp with
  | dirac0 => exact integral_gaussPDF hσ
  | threePt u v q _ _ _ _ =>
    simp only [qpDensity]
    have h1 : Integrable (fun r => (1 - (q : ℝ) * (1 + (u : ℝ) / (v : ℝ))) * gaussPDF σ r) :=
      (integrable_gaussPDF σ).const_mul _
    have h2 : Integrable (fun r => (q : ℝ) * gaussPDF σ (r + (u : ℝ))) :=
      ((integrable_gaussPDF σ).comp_add_right _).const_mul _
    have h3 : Integrable (fun r => ((q : ℝ) * ((u : ℝ) / (v : ℝ))) * gaussPDF σ (r - (v : ℝ))) :=
      ((integrable_gaussPDF σ).comp_sub_right _).const_mul _
    have hsum12 := integral_add h1 h2
    have hsum123 := integral_add (h1.add h2) h3
    simp only [Pi.add_apply] at hsum12 hsum123
    rw [hsum123, hsum12,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add_right_eq_self (gaussPDF σ), integral_sub_right_eq_self (gaussPDF σ),
      integral_gaussPDF hσ]
    ring

lemma integrable_withDensity_ofReal_iff {g f : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ r, 0 ≤ g r) :
    Integrable f (volume.withDensity (fun r => ENNReal.ofReal (g r))) ↔
      Integrable (fun r => g r * f r) volume := by
  have hrew : (fun r => ENNReal.ofReal (g r)) = fun r => ((Real.toNNReal (g r) : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hrew, integrable_withDensity_iff_integrable_smul₀ (hg_meas.real_toNNReal.aemeasurable)]
  have hfun : (fun r => Real.toNNReal (g r) • f r) = fun r => g r * f r := by
    ext r; simp [NNReal.smul_def, Real.coe_toNNReal _ (hg_nn r)]
  rw [hfun]

lemma integrable_gaussMeasure_iff {σ : ℝ} (hσ : 0 < σ) (f : ℝ → ℝ) :
    Integrable f (gaussMeasure σ) ↔ Integrable (fun r => gaussPDF σ r * f r) volume := by
  rw [gaussMeasure, gaussianReal_of_var_ne_zero _ (gaussVar_ne_zero hσ)]
  exact integrable_withDensity_ofReal_iff (measurable_gaussPDF σ) (gaussPDF_nonneg σ)

lemma isProbabilityMeasure_qpConvGauss {ν σ : ℝ} (hσ : 0 < σ) (qp : QParam ν) :
    IsProbabilityMeasure (qpConvGauss qp σ) :=
  ⟨by
    rw [qpConvGauss, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_qpDensity qp σ)
        (ae_of_all _ fun r => (qpDensity_pos hσ qp r).le),
      integral_qpDensity hσ qp, ENNReal.ofReal_one]⟩

lemma qpConvGauss_dirac0 {ν σ : ℝ} (hσ : 0 < σ) :
    qpConvGauss (QParam.dirac0 : QParam ν) σ = gaussMeasure σ := by
  simp only [qpConvGauss, qpDensity, gaussMeasure, gaussianReal, gaussVar_ne_zero hσ, ↓reduceIte]
  rfl

lemma integral_qpConvGauss {ν σ : ℝ} (hσ : 0 < σ) (qp : QParam ν) (f : ℝ → ℝ)
    (hf : ∀ a : ℝ, Integrable (fun Z => f (a + Z)) (gaussMeasure σ)) :
    ∫ ξ, f ξ ∂(qpConvGauss qp σ) = qpExp1 qp (fun z => ∫ Z, f (z + Z) ∂(gaussMeasure σ)) := by
  rw [qpConvGauss, integral_withDensity_eq_integral_toReal_smul
    ((measurable_qpDensity qp σ).ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hclean : (fun r => (ENNReal.ofReal (qpDensity qp σ r)).toReal • f r) =
      fun r => qpDensity qp σ r * f r := by
    ext r; rw [smul_eq_mul, ENNReal.toReal_ofReal (qpDensity_pos hσ qp r).le]
  rw [hclean]
  have hshift_int : ∀ a : ℝ, Integrable (fun r => gaussPDF σ (r - a) * f r) volume ∧
      ∫ r, gaussPDF σ (r - a) * f r = ∫ Z, f (a + Z) ∂(gaussMeasure σ) := by
    intro a
    have hfa' : Integrable (fun Z => gaussPDF σ Z * f (a + Z)) volume :=
      (integrable_gaussMeasure_iff hσ (fun Z => f (a + Z))).mp (hf a)
    have hsub := hfa'.comp_sub_right a
    have heq_f : (fun r => gaussPDF σ (r - a) * f (a + (r - a))) = fun r => gaussPDF σ (r - a) * f r := by
      ext r; rw [add_sub_cancel]
    rw [heq_f] at hsub
    exact ⟨hsub, (integral_gaussMeasure_shift hσ a f).symm⟩
  cases qp with
  | dirac0 =>
    simp only [qpDensity, qpExp1]
    simpa [sub_zero] using (hshift_int 0).2
  | threePt u v q _ _ _ _ =>
    simp only [qpDensity, qpExp1]
    have h1 := ((hshift_int 0).1.const_mul (1 - (q : ℝ) * (1 + (u : ℝ) / (v : ℝ))))
    simp only [sub_zero] at h1
    have h2 := ((hshift_int (-(u : ℝ))).1.const_mul (q : ℝ))
    simp only [sub_neg_eq_add] at h2
    have h3 := ((hshift_int (v : ℝ)).1.const_mul ((q : ℝ) * ((u : ℝ) / (v : ℝ))))
    have heq_fun : (fun r => ((1 - (q : ℝ) * (1 + (u : ℝ) / (v : ℝ))) * gaussPDF σ r +
        (q : ℝ) * gaussPDF σ (r + (u : ℝ)) + (q : ℝ) * ((u : ℝ) / (v : ℝ)) * gaussPDF σ (r - (v : ℝ))) * f r) =
        fun r => (1 - (q : ℝ) * (1 + (u : ℝ) / (v : ℝ))) * (gaussPDF σ r * f r) +
          (q : ℝ) * (gaussPDF σ (r + (u : ℝ)) * f r) +
          ((q : ℝ) * ((u : ℝ) / (v : ℝ))) * (gaussPDF σ (r - (v : ℝ)) * f r) := by
      ext r; ring
    have hs12 := integral_add h1 h2
    have hs123 := integral_add (h1.add h2) h3
    simp only [Pi.add_apply] at hs12 hs123
    rw [heq_fun, hs123, hs12, integral_const_mul, integral_const_mul, integral_const_mul]
    have e1 := (hshift_int 0).2; simp only [sub_zero] at e1
    have e2 := (hshift_int (-(u : ℝ))).2; simp only [sub_neg_eq_add] at e2
    have e3 := (hshift_int (v : ℝ)).2
    rw [e1, e2, e3]

lemma integrable_qpConvGauss_of_shifts {ν σ : ℝ} (hσ : 0 < σ) (qp : QParam ν) {f : ℝ → ℝ}
    (hf : ∀ a : ℝ, Integrable (fun Z => f (a + Z)) (gaussMeasure σ)) :
    Integrable f (qpConvGauss qp σ) := by
  rw [qpConvGauss, integrable_withDensity_ofReal_iff (measurable_qpDensity qp σ)
    (fun r => (qpDensity_pos hσ qp r).le)]
  have hshift_int : ∀ a : ℝ, Integrable (fun r => gaussPDF σ (r - a) * f r) volume := by
    intro a
    have hfa' : Integrable (fun Z => gaussPDF σ Z * f (a + Z)) volume :=
      (integrable_gaussMeasure_iff hσ (fun Z => f (a + Z))).mp (hf a)
    have hsub := hfa'.comp_sub_right a
    have heq_f : (fun r => gaussPDF σ (r - a) * f (a + (r - a))) = fun r => gaussPDF σ (r - a) * f r := by
      ext r; rw [add_sub_cancel]
    rwa [heq_f] at hsub
  cases qp with
  | dirac0 => simpa [qpDensity, sub_zero] using hshift_int 0
  | threePt u v q _ _ _ _ =>
    have h1 := hshift_int 0; simp only [sub_zero] at h1
    have h2 := hshift_int (-(u : ℝ)); simp only [sub_neg_eq_add] at h2
    have h3 := hshift_int (v : ℝ)
    have heq_fun : (fun r => qpDensity (QParam.threePt u v q ‹_› ‹_› ‹_› ‹_›) σ r * f r) =
        fun r => (1 - (q : ℝ) * (1 + (u : ℝ) / (v : ℝ))) * (gaussPDF σ r * f r) +
          (q : ℝ) * (gaussPDF σ (r + (u : ℝ)) * f r) +
          ((q : ℝ) * ((u : ℝ) / (v : ℝ))) * (gaussPDF σ (r - (v : ℝ)) * f r) := by
      ext r; simp only [qpDensity]; ring
    rw [heq_fun]
    exact ((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)

-- Moments and MGF of gaussMeasure σ.

lemma integrable_pow_gaussMeasure {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussMeasure σ) := by
  rw [integrable_gaussMeasure_iff hσ]
  have hdom : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (Nat.factorial n : ℝ) *
      (Real.exp (x - x ^ 2 / (2 * σ ^ 2)) + Real.exp (-x - x ^ 2 / (2 * σ ^ 2)))) := by
    have h1 := integrable_exp_linear_sub_sq hσ 1
    have h2 := integrable_exp_linear_sub_sq hσ (-1)
    simp only [one_mul, neg_one_mul] at h1 h2
    exact (h1.add h2).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPDF_pos hσ x), abs_pow, gaussPDF_eq σ x]
  have hpow : |x| ^ n ≤ (Nat.factorial n : ℝ) * (Real.exp x + Real.exp (-x)) := by
    have h1 : |x| ^ n / (Nat.factorial n : ℝ) ≤ Real.exp |x| :=
      Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
    have h2 : |x| ^ n ≤ (Nat.factorial n : ℝ) * Real.exp |x| := by
      have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
      rwa [div_le_iff₀ hf, mul_comm] at h1
    have h3 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
      · rw [abs_of_neg hx]; linarith [Real.exp_pos x]
    have hf0 : (0 : ℝ) ≤ (Nat.factorial n : ℝ) := by positivity
    exact le_trans h2 (mul_le_mul_of_nonneg_left h3 hf0)
  have hmul : |x| ^ n * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) ≤
      (Nat.factorial n : ℝ) * (Real.exp (x - x ^ 2 / (2 * σ ^ 2)) + Real.exp (-x - x ^ 2 / (2 * σ ^ 2))) := by
    calc
      _ ≤ ((Nat.factorial n : ℝ) * (Real.exp x + Real.exp (-x))) * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = (Nat.factorial n : ℝ) * (Real.exp (x - x ^ 2 / (2 * σ ^ 2)) + Real.exp (-x - x ^ 2 / (2 * σ ^ 2))) := by
        rw [mul_assoc, add_mul, ← Real.exp_add, ← Real.exp_add]
        congr 2 <;> congr 1 <;> ring
  calc
    (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) * |x| ^ n
        = (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (|x| ^ n * Real.exp (-(x ^ 2) / (2 * σ ^ 2))) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * ((Nat.factorial n : ℝ) *
        (Real.exp (x - x ^ 2 / (2 * σ ^ 2)) + Real.exp (-x - x ^ 2 / (2 * σ ^ 2)))) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = _ := by ring

lemma integrable_exp_mul_gaussMeasure {σ : ℝ} (hσ : 0 < σ) (lam : ℝ) :
    Integrable (fun x : ℝ => Real.exp (lam * x)) (gaussMeasure σ) := by
  rw [integrable_gaussMeasure_iff hσ]
  have hclean : (fun x : ℝ => gaussPDF σ x * Real.exp (lam * x)) =
      fun x => (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (lam * x - x ^ 2 / (2 * σ ^ 2)) := by
    ext x
    rw [gaussPDF_eq σ x, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hclean]
  exact (integrable_exp_linear_sub_sq hσ lam).const_mul _

lemma integral_id_gaussMeasure {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ∂(gaussMeasure σ) = 0 := by
  rw [integral_gaussMeasure hσ]
  have hodd : ∫ x, gaussPDF σ x * x = ∫ x, gaussPDF σ (-x) * (-x) :=
    (integral_neg_eq_self (μ := volume) (fun x => gaussPDF σ x * x)).symm
  have hneg : ∫ x, gaussPDF σ (-x) * (-x) = -(∫ x, gaussPDF σ x * x) := by
    simp_rw [gaussPDF_even, mul_neg]
    exact integral_neg _
  linarith

lemma integral_sq_gaussMeasure_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < ∫ x, x ^ 2 ∂(gaussMeasure σ) := by
  rw [integral_gaussMeasure hσ]
  have hint : Integrable (fun x => gaussPDF σ x * x ^ 2) volume :=
    (integrable_gaussMeasure_iff hσ _).mp (integrable_pow_gaussMeasure hσ 2)
  have hset : ∫ x in Icc (1 : ℝ) 2, gaussPDF σ x * x ^ 2 ≤ ∫ x, gaussPDF σ x * x ^ 2 :=
    setIntegral_le_integral hint (ae_of_all _ fun x => mul_nonneg (gaussPDF_nonneg σ x) (sq_nonneg x))
  have hmin : 0 < gaussPDF σ 2 := gaussPDF_pos hσ 2
  have hlow : gaussPDF σ 2 ≤ ∫ x in Icc (1 : ℝ) 2, gaussPDF σ x * x ^ 2 := by
    calc
      gaussPDF σ 2 = ∫ _x in Icc (1 : ℝ) 2, gaussPDF σ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
        norm_num
      _ ≤ ∫ x in Icc (1 : ℝ) 2, gaussPDF σ x * x ^ 2 := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc ?_
        intro x hx
        have hx1 : 1 ≤ x := hx.1
        have hx2 : x ≤ 2 := hx.2
        have hpdf : gaussPDF σ 2 ≤ gaussPDF σ x := by
          rw [gaussPDF_eq σ 2, gaussPDF_eq σ x]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have : x ^ 2 ≤ 2 ^ 2 := by nlinarith
          have hden : 0 < 2 * σ ^ 2 := by positivity
          exact div_le_div_of_nonneg_right (by linarith) hden.le
        have hxsq : 1 ≤ x ^ 2 := by nlinarith
        nlinarith [gaussPDF_nonneg σ x]
  linarith

lemma integral_exp_gaussMeasure {σ : ℝ} (hσ : 0 < σ) (lam : ℝ) :
    ∫ x, Real.exp (lam * x) ∂(gaussMeasure σ) = Real.exp (lam ^ 2 * σ ^ 2 / 2) := by
  rw [integral_gaussMeasure hσ]
  have heq : (fun x => gaussPDF σ x * Real.exp (lam * x)) =
      fun x => Real.exp (lam ^ 2 * σ ^ 2 / 2) * gaussPDF σ (x - lam * σ ^ 2) := by
    ext x
    rw [gaussPDF_eq σ x, gaussPDF_eq σ (x - lam * σ ^ 2)]
    have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
    have hsum : -(x ^ 2) / (2 * σ ^ 2) + lam * x =
        lam ^ 2 * σ ^ 2 / 2 + -((x - lam * σ ^ 2) ^ 2) / (2 * σ ^ 2) := by
      field_simp; ring
    calc
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) * Real.exp (lam * x)
          = (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x ^ 2) / (2 * σ ^ 2) + lam * x) := by
        rw [mul_assoc, ← Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp (lam ^ 2 * σ ^ 2 / 2 + -((x - lam * σ ^ 2) ^ 2) / (2 * σ ^ 2)) := by rw [hsum]
      _ = Real.exp (lam ^ 2 * σ ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-((x - lam * σ ^ 2) ^ 2) / (2 * σ ^ 2))) := by
        rw [Real.exp_add]; ring
  rw [heq, integral_const_mul, integral_sub_right_eq_self (gaussPDF σ), integral_gaussPDF hσ, mul_one]

lemma qpConvGauss_isSubGaussian {ν : ℝ} (hν : 0 < ν) (qp : QParam ν) :
    IsSubGaussian ν (qpConvGauss qp (ν / 2)) := by
  have hσ : 0 < ν / 2 := by positivity
  haveI := isProbabilityMeasure_qpConvGauss hσ qp
  have hint_id1 : Integrable (fun Z : ℝ => Z) (gaussMeasure (ν / 2)) := by
    simpa [pow_one] using integrable_pow_gaussMeasure hσ 1
  have hint_id : ∀ a : ℝ, Integrable (fun Z : ℝ => a + Z) (gaussMeasure (ν / 2)) := fun a =>
    (integrable_const a).add hint_id1
  have hint_sq : ∀ a : ℝ, Integrable (fun Z : ℝ => (a + Z) ^ 2) (gaussMeasure (ν / 2)) := fun a => by
    have heq : (fun Z : ℝ => (a + Z) ^ 2) = fun Z => a ^ 2 + (2 * a) * Z + Z ^ 2 := by ext Z; ring
    rw [heq]
    exact ((integrable_const _).add (hint_id1.const_mul _)).add (integrable_pow_gaussMeasure hσ 2)
  have hint_exp : ∀ (lam a : ℝ), Integrable (fun Z : ℝ => Real.exp (lam * (a + Z))) (gaussMeasure (ν / 2)) := by
    intro lam a
    have heq : (fun Z : ℝ => Real.exp (lam * (a + Z))) =
        fun Z => Real.exp (lam * a) * Real.exp (lam * Z) := by
      ext Z; rw [mul_add, Real.exp_add]
    rw [heq]
    exact (integrable_exp_mul_gaussMeasure hσ lam).const_mul _
  refine ⟨inferInstance,
    integrable_qpConvGauss_of_shifts hσ qp hint_id,
    integrable_qpConvGauss_of_shifts hσ qp hint_sq,
    fun lam => integrable_qpConvGauss_of_shifts hσ qp (hint_exp lam),
    ?_, ?_, ?_⟩
  · -- Mean is 0.
    rw [integral_qpConvGauss hσ qp _ hint_id]
    have hshift : ∀ z : ℝ, ∫ Z, (z + Z) ∂(gaussMeasure (ν / 2)) = z := fun z => by
      rw [integral_add (integrable_const z) hint_id1,
        integral_const, measureReal_univ_eq_one, one_smul, integral_id_gaussMeasure hσ, add_zero]
    simp_rw [hshift]
    cases qp with
    | dirac0 => simp [qpExp1]
    | threePt u v q _ hv _ _ =>
      simp only [qpExp1]
      have hv' : (v : ℝ) ≠ 0 := (Rat.cast_pos.mpr hv).ne'
      field_simp; ring
  · -- Variance is strictly positive.
    rw [integral_qpConvGauss hσ qp _ hint_sq]
    have hshift : ∀ z : ℝ, ∫ Z, (z + Z) ^ 2 ∂(gaussMeasure (ν / 2)) =
        z ^ 2 + ∫ Z, Z ^ 2 ∂(gaussMeasure (ν / 2)) := fun z => by
      have h1 : Integrable (fun _Z : ℝ => z ^ 2) (gaussMeasure (ν / 2)) := integrable_const _
      have h2 : Integrable (fun Z : ℝ => (2 * z) * Z) (gaussMeasure (ν / 2)) := hint_id1.const_mul _
      have h3 : Integrable (fun Z : ℝ => Z ^ 2) (gaussMeasure (ν / 2)) := integrable_pow_gaussMeasure hσ 2
      have heq : (fun Z : ℝ => (z + Z) ^ 2) = fun Z => (z ^ 2 + (2 * z) * Z) + Z ^ 2 := by ext Z; ring
      have hs12 := integral_add h1 h2
      have hs123 := integral_add (h1.add h2) h3
      simp only [Pi.add_apply] at hs12 hs123
      rw [heq, hs123, hs12, integral_const, measureReal_univ_eq_one, one_smul,
        integral_const_mul, integral_id_gaussMeasure hσ, mul_zero, add_zero]
    simp_rw [hshift]
    have hge : ∀ z : ℝ, ∫ Z, Z ^ 2 ∂(gaussMeasure (ν / 2)) ≤ z ^ 2 + ∫ Z, Z ^ 2 ∂(gaussMeasure (ν / 2)) :=
      fun z => by linarith [sq_nonneg z]
    calc
      0 < ∫ Z, Z ^ 2 ∂(gaussMeasure (ν / 2)) := integral_sq_gaussMeasure_pos hσ
      _ = qpExp1 qp (fun _ => ∫ Z, Z ^ 2 ∂(gaussMeasure (ν / 2))) := (qpExp1_const qp _).symm
      _ ≤ qpExp1 qp (fun z => z ^ 2 + ∫ Z, Z ^ 2 ∂(gaussMeasure (ν / 2))) := qpExp1_mono qp hge
  · -- MGF ≤ exp (lam^2 * ν^2 / 2).
    intro lam
    rw [integral_qpConvGauss hσ qp _ (hint_exp lam)]
    have hshift : ∀ z : ℝ, ∫ Z, Real.exp (lam * (z + Z)) ∂(gaussMeasure (ν / 2)) =
        Real.exp (lam ^ 2 * (ν / 2) ^ 2 / 2) * Real.exp (lam * z) := fun z => by
      have heq : (fun Z : ℝ => Real.exp (lam * (z + Z))) =
          fun Z => Real.exp (lam * z) * Real.exp (lam * Z) := by ext Z; rw [mul_add, Real.exp_add]
      rw [heq, integral_const_mul, integral_exp_gaussMeasure hσ lam]; ring
    simp_rw [hshift]
    rw [qpExp1_const_mul]
    have hQ : qpExp1 qp (fun z => Real.exp (lam * z)) ≤ Real.exp (lam ^ 2 * ν ^ 2 / 4) := by
      cases qp with
      | dirac0 =>
        simp only [qpExp1, mul_zero, Real.exp_zero]
        exact Real.one_le_exp (by positivity)
      | threePt u v q hu hv hq hq0 =>
        exact threePt_mgf_bound (Rat.cast_pos.mpr hu) (Rat.cast_pos.mpr hv) hν
          (Rat.cast_pos.mpr hq) hq0 lam
    calc
      Real.exp (lam ^ 2 * (ν / 2) ^ 2 / 2) * qpExp1 qp (fun z => Real.exp (lam * z))
          ≤ Real.exp (lam ^ 2 * (ν / 2) ^ 2 / 2) * Real.exp (lam ^ 2 * ν ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hQ (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * (ν / 2) ^ 2 / 2 + lam ^ 2 * ν ^ 2 / 4) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (lam ^ 2 * ν ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        have : 0 ≤ lam ^ 2 * ν ^ 2 := by positivity
        linarith

-- Global l1-Lipschitz bound (Lip) for condUtil and barU1 under qpConvGauss qp σ.

lemma qpConvGauss_shift_lip {ν σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) (qp : QParam ν)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf0 : ∀ r, 0 ≤ f r) (hfB : ∀ r, f r ≤ B)
    (μ μ' : ℝ) :
    |∫ ξ, f (μ + ξ) ∂(qpConvGauss qp σ) - ∫ ξ, f (μ' + ξ) ∂(qpConvGauss qp σ)| ≤
      B / (σ * Real.sqrt (2 * Real.pi)) * |μ - μ'| := by
  have hint_f : ∀ c a : ℝ, Integrable (fun Z => f (c + (a + Z))) (gaussMeasure σ) := fun c a =>
    integrable_of_bounded (B := B) (hf_meas.comp (by fun_prop))
      (fun Z => by rw [abs_of_nonneg (hf0 _)]; exact hfB _)
  rw [integral_qpConvGauss hσ qp (fun ξ => f (μ + ξ)) (hint_f μ),
    integral_qpConvGauss hσ qp (fun ξ => f (μ' + ξ)) (hint_f μ'),
    ← qpExp1_sub]
  calc
    |qpExp1 qp (fun z => (∫ Z, f (μ + (z + Z)) ∂(gaussMeasure σ)) -
        (∫ Z, f (μ' + (z + Z)) ∂(gaussMeasure σ)))|
        ≤ qpExp1 qp (fun z => |(∫ Z, f (μ + (z + Z)) ∂(gaussMeasure σ)) -
            (∫ Z, f (μ' + (z + Z)) ∂(gaussMeasure σ))|) := abs_qpExp1_le qp _
    _ ≤ qpExp1 qp (fun _ => B / (σ * Real.sqrt (2 * Real.pi)) * |μ - μ'|) := by
      refine qpExp1_mono qp fun z => ?_
      have heq1 : (fun Z => f (μ + (z + Z))) = fun Z => f ((μ + z) + Z) := by ext Z; ring_nf
      have heq2 : (fun Z => f (μ' + (z + Z))) = fun Z => f ((μ' + z) + Z) := by ext Z; ring_nf
      rw [heq1, heq2]
      simpa [add_sub_add_right_eq_sub] using gaussMeasure_shift_lip hσ hB hf_meas hf0 hfB (μ + z) (μ' + z)
    _ = B / (σ * Real.sqrt (2 * Real.pi)) * |μ - μ'| := qpExp1_const qp _

lemma condUtil_lip {ν σ : ℝ} (hσ : 0 < σ) (qp : QParam ν) (M : Mechanism) :
    ∀ m t (h : History t) (rep ctx ctx' : Fin m → ℝ × ℝ),
      |condUtil M (qpConvGauss qp σ) t m h rep ctx -
        condUtil M (qpConvGauss qp σ) t m h rep ctx'| ≤
      (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) *
        ∑ k : Fin m, (|(ctx k).1 - (ctx' k).1| + |(ctx k).2 - (ctx' k).2|)
  | 0, _, _, _, _, _ => by simp [condUtil]
  | m + 1, t, h, rep, ctx, ctx' => by
    haveI := isProbabilityMeasure_qpConvGauss hσ qp
    simp only [condUtil, Fin.sum_univ_succ]
    set P := qpConvGauss qp σ
    set q := M.p t h (rep 0).1 (rep 0).2
    have hq0 : 0 ≤ q := M.p_nonneg t h (rep 0).1 (rep 0).2
    have hq1 : q ≤ 1 := M.p_le_one t h (rep 0).1 (rep 0).2
    have h1q : 0 ≤ 1 - q := by linarith
    set rep' : Fin m → ℝ × ℝ := fun k => rep k.succ
    set c1 : Fin m → ℝ × ℝ := fun k => ctx k.succ
    set c2 : Fin m → ℝ × ℝ := fun k => ctx' k.succ
    set L : ℝ := ∑ k : Fin m, (|(c1 k).1 - (c2 k).1| + |(c1 k).2 - (c2 k).2|)
    have hL_nn : 0 ≤ L := Finset.sum_nonneg fun k _ => by positivity
    have hbranch : ∀ (b : Bool) (μ μ' : ℝ),
        |∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (μ + ξ)) rep' c1 ∂P -
          ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (μ' + ξ)) rep' c2 ∂P| ≤
        (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) * (|μ - μ'| + L) := by
      intro b μ μ'
      have htri : |∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (μ + ξ)) rep' c1 ∂P -
            ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (μ' + ξ)) rep' c2 ∂P| ≤
          |∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (μ + ξ)) rep' c1 ∂P -
            ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (μ' + ξ)) rep' c1 ∂P| +
          |∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (μ' + ξ)) rep' c1 ∂P -
            ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (μ' + ξ)) rep' c2 ∂P| :=
        abs_sub_le _ _ _
      have hpart1 : |∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (μ + ξ)) rep' c1 ∂P -
            ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (μ' + ξ)) rep' c1 ∂P| ≤
          (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) * |μ - μ'| :=
        qpConvGauss_shift_lip hσ (by positivity) qp
          (f := fun r => condUtil M P (t + 1) m (extHist h (rep 0) b r) rep' c1)
          ((measurable_condUtil M P m (t + 1)).comp
            (show Measurable (fun r : ℝ => (extHist h (rep 0) b r, (rep', c1))) by fun_prop))
          (fun r => condUtil_nonneg M P m (t + 1) _ _ _)
          (fun r => condUtil_le M P m (t + 1) _ _ _) μ μ'
      have hpart2 : |∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (μ' + ξ)) rep' c1 ∂P -
            ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) b (μ' + ξ)) rep' c2 ∂P| ≤
          (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) * L := by
        have hint1 : Integrable (fun ξ => condUtil M P (t + 1) m (extHist h (rep 0) b (μ' + ξ)) rep' c1) P :=
          integrable_of_bounded (B := (m : ℝ))
            ((measurable_condUtil M P m (t + 1)).comp
              (show Measurable (fun ξ : ℝ => (extHist h (rep 0) b (μ' + ξ), (rep', c1))) by fun_prop))
            (fun ξ => by rw [abs_of_nonneg (condUtil_nonneg M P m (t + 1) _ _ _)]; exact condUtil_le M P m (t + 1) _ _ _)
        have hint2 : Integrable (fun ξ => condUtil M P (t + 1) m (extHist h (rep 0) b (μ' + ξ)) rep' c2) P :=
          integrable_of_bounded (B := (m : ℝ))
            ((measurable_condUtil M P m (t + 1)).comp
              (show Measurable (fun ξ : ℝ => (extHist h (rep 0) b (μ' + ξ), (rep', c2))) by fun_prop))
            (fun ξ => by rw [abs_of_nonneg (condUtil_nonneg M P m (t + 1) _ _ _)]; exact condUtil_le M P m (t + 1) _ _ _)
        rw [← integral_sub hint1 hint2]
        exact abs_integral_le_of_bounded (by positivity) fun ξ =>
          condUtil_lip hσ qp M m (t + 1) (extHist h (rep 0) b (μ' + ξ)) rep' c1 c2
      linarith
    set d1 := ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) true ((ctx 0).1 + ξ)) rep' c1 ∂P -
      ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) true ((ctx' 0).1 + ξ)) rep' c2 ∂P
    set d2 := ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) false ((ctx 0).2 + ξ)) rep' c1 ∂P -
      ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) false ((ctx' 0).2 + ξ)) rep' c2 ∂P
    have hsub_eq : (q * (1 + ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) true ((ctx 0).1 + ξ)) rep' c1 ∂P) +
          (1 - q) * ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) false ((ctx 0).2 + ξ)) rep' c1 ∂P) -
        (q * (1 + ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) true ((ctx' 0).1 + ξ)) rep' c2 ∂P) +
          (1 - q) * ∫ ξ, condUtil M P (t + 1) m (extHist h (rep 0) false ((ctx' 0).2 + ξ)) rep' c2 ∂P) =
        q * d1 + (1 - q) * d2 := by dsimp only [d1, d2]; ring
    rw [hsub_eq]
    have hb1 : |d1| ≤ (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) * (|(ctx 0).1 - (ctx' 0).1| + L) :=
      hbranch true (ctx 0).1 (ctx' 0).1
    have hb2 : |d2| ≤ (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) * (|(ctx 0).2 - (ctx' 0).2| + L) :=
      hbranch false (ctx 0).2 (ctx' 0).2
    have htri : |q * d1 + (1 - q) * d2| ≤
        q * ((m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) * (|(ctx 0).1 - (ctx' 0).1| + L)) +
        (1 - q) * ((m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) * (|(ctx 0).2 - (ctx' 0).2| + L)) := by
      calc
        |q * d1 + (1 - q) * d2| ≤ |q * d1| + |(1 - q) * d2| := abs_add_le _ _
        _ = q * |d1| + (1 - q) * |d2| := by rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg h1q]
        _ ≤ _ := by nlinarith
    have hc_pos : 0 ≤ (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) := by positivity
    have hstep1 : q * ((m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) * (|(ctx 0).1 - (ctx' 0).1| + L)) +
        (1 - q) * ((m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) * (|(ctx 0).2 - (ctx' 0).2| + L)) ≤
        (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) * (|(ctx 0).1 - (ctx' 0).1| + |(ctx 0).2 - (ctx' 0).2| + L) := by
      have ha : 0 ≤ |(ctx 0).1 - (ctx' 0).1| := abs_nonneg _
      have hb : 0 ≤ |(ctx 0).2 - (ctx' 0).2| := abs_nonneg _
      have hlin : q * (|(ctx 0).1 - (ctx' 0).1| + L) + (1 - q) * (|(ctx 0).2 - (ctx' 0).2| + L) ≤
          |(ctx 0).1 - (ctx' 0).1| + |(ctx 0).2 - (ctx' 0).2| + L := by nlinarith
      calc
        _ = (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) *
            (q * (|(ctx 0).1 - (ctx' 0).1| + L) + (1 - q) * (|(ctx 0).2 - (ctx' 0).2| + L)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlin hc_pos
    have hstep2 : (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) * (|(ctx 0).1 - (ctx' 0).1| + |(ctx 0).2 - (ctx' 0).2| + L) ≤
        ((m + 1 : ℕ) : ℝ) / (σ * Real.sqrt (2 * Real.pi)) * (|(ctx 0).1 - (ctx' 0).1| + |(ctx 0).2 - (ctx' 0).2| + L) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
    linarith

lemma barU1_lip {Δ ν σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ) (qp : QParam ν)
    (M : Mechanism) (t m : ℕ) (h : History t) (ctx ctx' : Fin m → ℝ × ℝ) :
    |barU1 M Δ (qpConvGauss qp σ) t m h ctx - barU1 M Δ (qpConvGauss qp σ) t m h ctx'| ≤
      (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) *
        ∑ k : Fin m, (|(ctx k).1 - (ctx' k).1| + |(ctx k).2 - (ctx' k).2|) := by
  haveI := isProbabilityMeasure_unifRSet hΔ0 hΔ1
  haveI := isProbabilityMeasure_qpConvGauss hσ qp
  unfold barU1
  have hint1 : Integrable (fun rep => condUtil M (qpConvGauss qp σ) t m h rep ctx)
      (Measure.pi fun _ : Fin m => unifRSet Δ) :=
    integrable_of_bounded (B := (m : ℝ))
      ((measurable_condUtil M (qpConvGauss qp σ) m t).comp
        (show Measurable (fun rep : Fin m → ℝ × ℝ => (h, (rep, ctx))) by fun_prop))
      (fun rep => by rw [abs_of_nonneg (condUtil_nonneg M _ m t _ _ _)]; exact condUtil_le M _ m t _ _ _)
  have hint2 : Integrable (fun rep => condUtil M (qpConvGauss qp σ) t m h rep ctx')
      (Measure.pi fun _ : Fin m => unifRSet Δ) :=
    integrable_of_bounded (B := (m : ℝ))
      ((measurable_condUtil M (qpConvGauss qp σ) m t).comp
        (show Measurable (fun rep : Fin m → ℝ × ℝ => (h, (rep, ctx'))) by fun_prop))
      (fun rep => by rw [abs_of_nonneg (condUtil_nonneg M _ m t _ _ _)]; exact condUtil_le M _ m t _ _ _)
  rw [← integral_sub hint1 hint2]
  exact abs_integral_le_of_bounded (by positivity) fun rep => condUtil_lip hσ qp M m t h rep ctx ctx'

lemma continuous_condUtil_ctx {ν σ : ℝ} (hσ : 0 < σ) (qp : QParam ν) (M : Mechanism)
    (t m : ℕ) (h : History t) (rep : Fin m → ℝ × ℝ) :
    Continuous (fun ctx : Fin m → ℝ × ℝ => condUtil M (qpConvGauss qp σ) t m h rep ctx) := by
  rw [Metric.continuous_iff]
  intro ctx ε hε
  let C : ℝ := (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / (2 * (m + 1 : ℝ) * C), by positivity, fun ctx' hdist => ?_⟩
  rw [Real.dist_eq]
  have hlip := condUtil_lip hσ qp M m t h rep ctx' ctx
  have hcoord : ∀ k : Fin m, |(ctx' k).1 - (ctx k).1| + |(ctx' k).2 - (ctx k).2| ≤
      2 * dist ctx' ctx := by
    intro k
    have hk : dist (ctx' k) (ctx k) ≤ dist ctx' ctx := dist_le_pi_dist ctx' ctx k
    have h1 : |(ctx' k).1 - (ctx k).1| ≤ dist (ctx' k) (ctx k) := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have h2 : |(ctx' k).2 - (ctx k).2| ≤ dist (ctx' k) (ctx k) := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    linarith
  have hsum : ∑ k : Fin m, (|(ctx' k).1 - (ctx k).1| + |(ctx' k).2 - (ctx k).2|) ≤
      (m : ℝ) * (2 * dist ctx' ctx) := by
    calc _ ≤ ∑ _k : Fin m, (2 * dist ctx' ctx) := Finset.sum_le_sum fun k _ => hcoord k
      _ = (m : ℝ) * (2 * dist ctx' ctx) := by simp
  have hmul : (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) *
      ∑ k : Fin m, (|(ctx' k).1 - (ctx k).1| + |(ctx' k).2 - (ctx k).2|) ≤
      C * ((m + 1 : ℝ) * (2 * dist ctx' ctx)) := by
    have h1 : (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) ≤ C := by dsimp only [C]; linarith
    have h2 : (m : ℝ) * (2 * dist ctx' ctx) ≤ (m + 1 : ℝ) * (2 * dist ctx' ctx) := by
      have : 0 ≤ 2 * dist ctx' ctx := by positivity
      nlinarith
    have h3 : 0 ≤ ∑ k : Fin m, (|(ctx' k).1 - (ctx k).1| + |(ctx' k).2 - (ctx k).2|) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc
      _ ≤ C * ∑ k : Fin m, (|(ctx' k).1 - (ctx k).1| + |(ctx' k).2 - (ctx k).2|) :=
        mul_le_mul_of_nonneg_right h1 h3
      _ ≤ C * ((m : ℝ) * (2 * dist ctx' ctx)) := mul_le_mul_of_nonneg_left hsum hC.le
      _ ≤ C * ((m + 1 : ℝ) * (2 * dist ctx' ctx)) := mul_le_mul_of_nonneg_left h2 hC.le
  have hlt : C * ((m + 1 : ℝ) * (2 * dist ctx' ctx)) < ε := by
    have hpos : 0 < 2 * (m + 1 : ℝ) * C := by positivity
    have := (lt_div_iff₀ hpos).mp hdist
    linarith
  linarith

lemma continuous_barU1_ctx {Δ ν σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ) (qp : QParam ν)
    (M : Mechanism) (t m : ℕ) (h : History t) :
    Continuous (fun ctx : Fin m → ℝ × ℝ => barU1 M Δ (qpConvGauss qp σ) t m h ctx) := by
  rw [Metric.continuous_iff]
  intro ctx ε hε
  let C : ℝ := (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / (2 * (m + 1 : ℝ) * C), by positivity, fun ctx' hdist => ?_⟩
  rw [Real.dist_eq]
  have hlip := barU1_lip hΔ0 hΔ1 hσ qp M t m h ctx' ctx
  have hcoord : ∀ k : Fin m, |(ctx' k).1 - (ctx k).1| + |(ctx' k).2 - (ctx k).2| ≤
      2 * dist ctx' ctx := by
    intro k
    have hk : dist (ctx' k) (ctx k) ≤ dist ctx' ctx := dist_le_pi_dist ctx' ctx k
    have h1 : |(ctx' k).1 - (ctx k).1| ≤ dist (ctx' k) (ctx k) := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have h2 : |(ctx' k).2 - (ctx k).2| ≤ dist (ctx' k) (ctx k) := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    linarith
  have hsum : ∑ k : Fin m, (|(ctx' k).1 - (ctx k).1| + |(ctx' k).2 - (ctx k).2|) ≤
      (m : ℝ) * (2 * dist ctx' ctx) := by
    calc _ ≤ ∑ _k : Fin m, (2 * dist ctx' ctx) := Finset.sum_le_sum fun k _ => hcoord k
      _ = (m : ℝ) * (2 * dist ctx' ctx) := by simp
  have hmul : (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) *
      ∑ k : Fin m, (|(ctx' k).1 - (ctx k).1| + |(ctx' k).2 - (ctx k).2|) ≤
      C * ((m + 1 : ℝ) * (2 * dist ctx' ctx)) := by
    have h1 : (m : ℝ) / (σ * Real.sqrt (2 * Real.pi)) ≤ C := by dsimp only [C]; linarith
    have h2 : (m : ℝ) * (2 * dist ctx' ctx) ≤ (m + 1 : ℝ) * (2 * dist ctx' ctx) := by
      have : 0 ≤ 2 * dist ctx' ctx := by positivity
      nlinarith
    have h3 : 0 ≤ ∑ k : Fin m, (|(ctx' k).1 - (ctx k).1| + |(ctx' k).2 - (ctx k).2|) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc
      _ ≤ C * ∑ k : Fin m, (|(ctx' k).1 - (ctx k).1| + |(ctx' k).2 - (ctx k).2|) :=
        mul_le_mul_of_nonneg_right h1 h3
      _ ≤ C * ((m : ℝ) * (2 * dist ctx' ctx)) := mul_le_mul_of_nonneg_left hsum hC.le
      _ ≤ C * ((m + 1 : ℝ) * (2 * dist ctx' ctx)) := mul_le_mul_of_nonneg_left h2 hC.le
  have hlt : C * ((m + 1 : ℝ) * (2 * dist ctx' ctx)) < ε := by
    have hpos : 0 < 2 * (m + 1 : ℝ) * C := by positivity
    have := (lt_div_iff₀ hpos).mp hdist
    linarith
  linarith

end

end FrontierRL.StrategicBandits525

end Stage2_SubGaussian

-- ============================================================================
-- Stage3_Analyticity
-- ============================================================================

section Stage3_Analyticity

namespace FrontierRL.StrategicBandits525

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real Topology BigOperators Classical

noncomputable section

-- Section 6: 1D real power series uniqueness and Gaussian-convolved line analyticity (Lemma 2(1)).

lemma real_power_series_eq_zero_of_eventually_zero {c : ℕ → ℝ} {γ : ℝ → ℝ}
    (hsum : ∀ t : ℝ, HasSum (fun n => c n * t ^ n) (γ t))
    (habs : ∀ t : ℝ, Summable (fun n => |c n| * |t| ^ n))
    (hzero : ∃ δ > 0, ∀ t, |t| < δ → γ t = 0) :
    ∀ t : ℝ, γ t = 0 := by
  rcases hzero with ⟨δ, hδ, hγ0⟩
  have hcoeff : ∀ n : ℕ, c n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let r : ℝ := δ / 2
      have hr : 0 < r := by positivity
      have hshift_abs : Summable (fun j : ℕ => |c (j + (n + 1))| * r ^ j) := by
        have h1 : Summable (fun j : ℕ => |c (j + (n + 1))| * |r| ^ (j + (n + 1))) :=
          (summable_nat_add_iff (f := fun k => |c k| * |r| ^ k) (n + 1)).mpr (habs r)
        have hrew : (fun j : ℕ => |c (j + (n + 1))| * r ^ j) =
            fun j => (|c (j + (n + 1))| * |r| ^ (j + (n + 1))) * (r ^ (n + 1))⁻¹ := by
          ext j
          have hrn : r ^ (n + 1) ≠ 0 := (pow_pos hr _).ne'
          rw [abs_of_pos hr, pow_add]
          field_simp
        rw [hrew]
        exact h1.mul_right _
      let M : ℝ := ∑' j : ℕ, |c (j + (n + 1))| * r ^ j
      have hM_nn : 0 ≤ M := tsum_nonneg fun j => by positivity
      have hbound : ∀ t : ℝ, 0 < t → t ≤ r → |c n| ≤ t * M := by
        intro t ht0 htr
        have hγt : γ t = 0 := hγ0 t (by rw [abs_of_pos ht0]; dsimp only [r] at htr; linarith)
        have hsum_t : HasSum (fun k => c k * t ^ k) 0 := hγt ▸ hsum t
        have hpre0 : ∑ k ∈ Finset.range n, c k * t ^ k = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [ih k (Finset.mem_range.mp hk), zero_mul]
        have htail_n : HasSum (fun j => c (j + n) * t ^ (j + n)) 0 := by
          have := (hasSum_nat_add_iff' (f := fun k => c k * t ^ k) n).mpr hsum_t
          simpa [hpre0] using this
        have htail_n1 : HasSum (fun j => c (j + (n + 1)) * t ^ (j + (n + 1))) (-(c n * t ^ n)) := by
          have h1 := (hasSum_nat_add_iff' (f := fun j => c (j + n) * t ^ (j + n)) 1).mpr htail_n
          simp only [Finset.range_one, Finset.sum_singleton, zero_add, zero_sub] at h1
          refine h1.congr_fun fun j => ?_
          have hj : j + 1 + n = j + (n + 1) := by omega
          rw [hj]
        have hdiv : HasSum (fun j => c (j + (n + 1)) * t ^ (j + 1)) (-c n) := by
          have h1 := htail_n1.mul_right ((t ^ n)⁻¹)
          have htn : t ^ n ≠ 0 := (pow_pos ht0 n).ne'
          have hrhs : -(c n * t ^ n) * (t ^ n)⁻¹ = -c n := by
            rw [neg_mul, mul_assoc, mul_inv_cancel₀ htn, mul_one]
          rw [hrhs] at h1
          refine h1.congr_fun fun j => ?_
          have hpow : t ^ (j + (n + 1)) = t ^ (j + 1) * t ^ n := by rw [← pow_add]; congr 1; omega
          rw [hpow, ← mul_assoc, mul_assoc (c (j + (n + 1)) * t ^ (j + 1)),
            mul_inv_cancel₀ htn, mul_one]
        have hle_j : ∀ j : ℕ, |c (j + (n + 1)) * t ^ (j + 1)| ≤ t * (|c (j + (n + 1))| * r ^ j) := by
          intro j
          rw [abs_mul, abs_pow, abs_of_pos ht0, pow_succ]
          have hle : t ^ j ≤ r ^ j := pow_le_pow_left₀ ht0.le htr j
          have hc0 : 0 ≤ |c (j + (n + 1))| := abs_nonneg _
          calc
            |c (j + (n + 1))| * (t ^ j * t) = t * (|c (j + (n + 1))| * t ^ j) := by ring
            _ ≤ t * (|c (j + (n + 1))| * r ^ j) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hc0) ht0.le
        have hsum_abs_t : Summable (fun j : ℕ => |c (j + (n + 1)) * t ^ (j + 1)|) :=
          Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle_j (hshift_abs.mul_left t)
        have hcn : |c n| = |∑' j, c (j + (n + 1)) * t ^ (j + 1)| := by
          rw [hdiv.tsum_eq, abs_neg]
        rw [hcn]
        calc
          |∑' j, c (j + (n + 1)) * t ^ (j + 1)|
              ≤ ∑' j, |c (j + (n + 1)) * t ^ (j + 1)| := by
            have hnorm_sum : Summable (fun j : ℕ => ‖c (j + (n + 1)) * t ^ (j + 1)‖) := by
              simpa only [Real.norm_eq_abs] using hsum_abs_t
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
          _ ≤ ∑' j, t * (|c (j + (n + 1))| * r ^ j) :=
            hsum_abs_t.tsum_le_tsum hle_j (hshift_abs.mul_left t)
          _ = t * M := tsum_mul_left
      by_contra hne
      have hpos : 0 < |c n| := abs_pos.mpr hne
      let t0 : ℝ := min r (|c n| / (2 * (M + 1)))
      have ht0_pos : 0 < t0 := lt_min hr (by positivity)
      have ht0_le : t0 ≤ r := min_le_left _ _
      have h1 := hbound t0 ht0_pos ht0_le
      have h2 : t0 * M ≤ |c n| / (2 * (M + 1)) * M :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hM_nn
      have h3 : |c n| / (2 * (M + 1)) * M < |c n| := by
        have hM1 : 0 < 2 * (M + 1) := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hM1]
        nlinarith
      linarith
  intro t
  have hz : HasSum (fun n : ℕ => c n * t ^ n) 0 := by
    convert hasSum_zero using 1
    ext n; simp [hcoeff n]
  exact (hsum t).unique hz

-- Multivariate Gaussian kernel and weighted convolution.

def gaussKernelProd {m : ℕ} (σ : ℝ) (z y : Fin m → ℝ) : ℝ :=
  ∏ k : Fin m, gaussPDF σ (z k - y k)

def gaussWeightedConv {m : ℕ} (σ : ℝ) (F₀ F₁ : (Fin m → ℝ) → ℝ) (z : Fin m → ℝ) : ℝ :=
  ∫ y, (F₀ y + (if h : 0 < m then -((z ⟨0, h⟩ - y ⟨0, h⟩) / σ ^ 2) * F₁ y else 0)) *
    gaussKernelProd σ z y

lemma gaussKernelProd_nonneg {m : ℕ} (σ : ℝ) (z y : Fin m → ℝ) :
    0 ≤ gaussKernelProd σ z y :=
  Finset.prod_nonneg fun _ _ => gaussPDF_nonneg σ _

lemma gaussKernelProd_pos {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (z y : Fin m → ℝ) :
    0 < gaussKernelProd σ z y :=
  Finset.prod_pos fun _ _ => gaussPDF_pos hσ _

lemma integrable_fintype_prod_volume : ∀ (m : ℕ) (f : Fin m → ℝ → ℝ),
    (∀ k, Integrable (f k) volume) → Integrable (fun y : Fin m → ℝ => ∏ k : Fin m, f k (y k)) volume
  | 0, _, _ => by
    have hvol0 : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac Fin.elim0 := by
      have : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := rfl
      rw [this]
      ext s hs
      rw [Measure.dirac_apply' _ hs]
      by_cases hmem : Fin.elim0 ∈ s
      · have hs_eq : s = Set.univ := by ext x; simp [Subsingleton.elim x Fin.elim0, hmem]
        simp [hs_eq]
      · have hs_eq : s = ∅ := by ext x; simp [Subsingleton.elim x Fin.elim0, hmem]
        simp [hs_eq]
    rw [hvol0]
    exact integrable_dirac enorm_lt_top
  | m + 1, f, hf => by
    have hih := integrable_fintype_prod_volume m (fun k => f k.succ) (fun k => hf k.succ)
    have hprod : Integrable (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ k : Fin m, f k.succ (p.2 k))
        (volume.prod volume) := (hf 0).mul_prod hih
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have heq : (fun y : Fin (m + 1) → ℝ => ∏ k : Fin (m + 1), f k (y k)) =
        (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ k : Fin m, f k.succ (p.2 k)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0) := by
      ext y
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
      rfl
    rw [heq]
    exact (hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding).mpr hprod

lemma integrable_exp_abs_sub_sq {σ : ℝ} (hσ : 0 < σ) (a c : ℝ) :
    Integrable (fun u : ℝ => Real.exp (c * |a - u| - (a - u) ^ 2 / (2 * σ ^ 2))) volume := by
  have hdom : Integrable (fun u : ℝ =>
      Real.exp (c * (a - u) - (a - u) ^ 2 / (2 * σ ^ 2)) +
      Real.exp (-c * (a - u) - (a - u) ^ 2 / (2 * σ ^ 2))) volume := by
    have h1 := (integrable_exp_linear_sub_sq hσ c).comp_sub_left a
    have h2 := (integrable_exp_linear_sub_sq hσ (-c)).comp_sub_left a
    exact h1.add h2
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt 0 (a - u) with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-c * (a - u) - (a - u) ^ 2 / (2 * σ ^ 2))]
  · rw [abs_of_neg h]
    have : c * -(a - u) - (a - u) ^ 2 / (2 * σ ^ 2) = -c * (a - u) - (a - u) ^ 2 / (2 * σ ^ 2) := by ring
    rw [this]
    linarith [Real.exp_pos (c * (a - u) - (a - u) ^ 2 / (2 * σ ^ 2))]

lemma integrable_prod_exp_abs_sub_sq {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (a c : Fin m → ℝ) :
    Integrable (fun y : Fin m → ℝ =>
      ∏ k : Fin m, Real.exp (c k * |a k - y k| - (a k - y k) ^ 2 / (2 * σ ^ 2))) volume :=
  integrable_fintype_prod_volume m _ fun k => integrable_exp_abs_sub_sq hσ (a k) (c k)

lemma gaussKernelProd_shift_factor {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (a v y : Fin m → ℝ) (t : ℝ) :
    gaussKernelProd σ (fun k => a k + t * v k) y =
      Real.exp (-(t ^ 2) * (∑ k : Fin m, (v k) ^ 2) / (2 * σ ^ 2)) *
      (gaussKernelProd σ a y *
        Real.exp (t * (-(∑ k : Fin m, (a k - y k) * v k) / σ ^ 2))) := by
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  simp only [gaussKernelProd, gaussPDF_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum]
  have hconst : (∏ _k : Fin m, (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) *
      Real.exp (∑ k : Fin m, -((a k + t * v k - y k) ^ 2) / (2 * σ ^ 2)) =
      Real.exp (-(t ^ 2) * (∑ k : Fin m, (v k) ^ 2) / (2 * σ ^ 2)) *
      ((∏ _k : Fin m, (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) *
        Real.exp (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2)) *
        Real.exp (t * (-(∑ k : Fin m, (a k - y k) * v k) / σ ^ 2))) := by
    have hexp_eq :
        ∑ k : Fin m, -((a k + t * v k - y k) ^ 2) / (2 * σ ^ 2) =
        -(t ^ 2) * (∑ k : Fin m, (v k) ^ 2) / (2 * σ ^ 2) +
        (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2)) +
        t * (-(∑ k : Fin m, (a k - y k) * v k) / σ ^ 2) := by
      have h1 : -(t ^ 2) * (∑ k : Fin m, (v k) ^ 2) / (2 * σ ^ 2) =
          ∑ k : Fin m, -(t ^ 2) * (v k) ^ 2 / (2 * σ ^ 2) := by
        rw [Finset.mul_sum, Finset.sum_div]
      have h2 : t * (-(∑ k : Fin m, (a k - y k) * v k) / σ ^ 2) =
          ∑ k : Fin m, t * (-((a k - y k) * v k) / σ ^ 2) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_div, Finset.mul_sum]
      rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp; ring
    rw [hexp_eq, Real.exp_add, Real.exp_add]
    ring
  exact hconst

lemma hasSum_integral_exp_gauss {m : ℕ} {σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B)
    (a v : Fin m → ℝ) (K : (Fin m → ℝ) → ℝ) (hK_meas : Measurable K)
    (hK_bd : ∀ y, |K y| ≤ B * (if h : 0 < m then 1 + |a ⟨0, h⟩ - y ⟨0, h⟩| else 1)) :
    let L : (Fin m → ℝ) → ℝ := fun y => -(∑ k : Fin m, (a k - y k) * v k) / σ ^ 2
    let c : ℕ → ℝ := fun n =>
      ((Nat.factorial n : ℝ)⁻¹) * ∫ y, K y * gaussKernelProd σ a y * (L y) ^ n
    (∀ t : ℝ, HasSum (fun n => c n * t ^ n)
      (∫ y, K y * gaussKernelProd σ a y * Real.exp (t * L y))) ∧
    (∀ t : ℝ, Summable (fun n => |c n| * |t| ^ n)) := by
  intro L c
  have hdom_int : ∀ t : ℝ, Integrable (fun y : Fin m → ℝ =>
      |K y| * gaussKernelProd σ a y * Real.exp (|t| * |L y|)) volume := by
    intro t
    let C : Fin m → ℝ := fun k => |t| * |v k| / σ ^ 2 + 1
    let C₀ : ℝ := B * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m
    have hint_prod := (integrable_prod_exp_abs_sub_sq hσ a C).const_mul C₀
    refine hint_prod.mono' (by
      have hmL : Measurable L := by
        unfold L
        refine (Finset.measurable_sum _ fun k _ => ?_).neg.div_const _
        exact (measurable_const.sub (measurable_pi_apply k)).mul measurable_const
      have hmg : Measurable (gaussKernelProd σ a) :=
        Finset.measurable_prod _ fun k _ =>
          (measurable_gaussPDF σ).comp (measurable_const.sub (measurable_pi_apply k))
      exact ((hK_meas.abs.mul hmg).mul (hmL.abs.const_mul _).exp).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (gaussKernelProd_nonneg σ a y)) (Real.exp_pos _).le)]
    have hL_le : |t| * |L y| ≤ ∑ k : Fin m, (|t| * |v k| / σ ^ 2) * |a k - y k| := by
      have h1 : |L y| ≤ (∑ k : Fin m, |a k - y k| * |v k|) / σ ^ 2 := by
        dsimp only [L]
        rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hσ)]
        exact div_le_div_of_nonneg_right
          (le_trans (Finset.abs_sum_le_sum_abs _ _) (by simp_rw [abs_mul]; exact le_rfl))
          (sq_nonneg σ)
      calc
        |t| * |L y| ≤ |t| * ((∑ k : Fin m, |a k - y k| * |v k|) / σ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
        _ = ∑ k : Fin m, (|t| * |v k| / σ ^ 2) * |a k - y k| := by
          rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
          congr 1; ext k; ring
    have hK_le : |K y| ≤ B * Real.exp (∑ k : Fin m, |a k - y k|) := by
      have h1 := hK_bd y
      split_ifs at h1 with hm
      · have h2 : 1 + |a ⟨0, hm⟩ - y ⟨0, hm⟩| ≤ Real.exp |a ⟨0, hm⟩ - y ⟨0, hm⟩| := by
          linarith [Real.add_one_le_exp |a ⟨0, hm⟩ - y ⟨0, hm⟩|]
        have h3 : |a ⟨0, hm⟩ - y ⟨0, hm⟩| ≤ ∑ k : Fin m, |a k - y k| :=
          Finset.single_le_sum (f := fun k : Fin m => |a k - y k|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ (⟨0, hm⟩ : Fin m))
        exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 (Real.exp_le_exp.mpr h3)) hB)
      · exact le_trans h1 (by
          rw [mul_one]
          exact le_mul_of_one_le_right hB (Real.one_le_exp (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
    have hg_eq : gaussKernelProd σ a y =
        ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
        Real.exp (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2)) := by
      simp only [gaussKernelProd, gaussPDF_eq, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin, ← Real.exp_sum]
    have hprod_eq : C₀ * ∏ k : Fin m, Real.exp (C k * |a k - y k| - (a k - y k) ^ 2 / (2 * σ ^ 2)) =
        B * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
        Real.exp (∑ k : Fin m, ((|t| * |v k| / σ ^ 2) * |a k - y k| + |a k - y k| +
          -((a k - y k) ^ 2) / (2 * σ ^ 2))) := by
      rw [← Real.exp_sum]
      refine congr_arg (fun x => C₀ * Real.exp x) (Finset.sum_congr rfl fun k _ => ?_)
      dsimp only [C]; ring
    rw [hprod_eq, hg_eq]
    have hcomb : |K y| * (((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
        Real.exp (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2))) * Real.exp (|t| * |L y|) ≤
        B * Real.exp (∑ k : Fin m, |a k - y k|) * (((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
        Real.exp (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2))) *
        Real.exp (∑ k : Fin m, (|t| * |v k| / σ ^ 2) * |a k - y k|) := by
      have hc1 : 0 ≤ ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
          Real.exp (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2)) := by positivity
      have hstep1 := mul_le_mul_of_nonneg_right hK_le hc1
      have hstep2 := mul_le_mul hstep1 (Real.exp_le_exp.mpr hL_le) (Real.exp_pos _).le (by positivity)
      exact hstep2
    refine le_trans hcomb (le_of_eq ?_)
    have hexp_all :
        Real.exp (∑ k : Fin m, |a k - y k|) *
        Real.exp (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2)) *
        Real.exp (∑ k : Fin m, (|t| * |v k| / σ ^ 2) * |a k - y k|) =
        Real.exp (∑ k : Fin m, ((|t| * |v k| / σ ^ 2) * |a k - y k| + |a k - y k| +
          -((a k - y k) ^ 2) / (2 * σ ^ 2))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1; congr 1; ext k; ring
    calc
      B * Real.exp (∑ k : Fin m, |a k - y k|) * (((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
          Real.exp (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2))) *
          Real.exp (∑ k : Fin m, (|t| * |v k| / σ ^ 2) * |a k - y k|)
          = B * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
            (Real.exp (∑ k : Fin m, |a k - y k|) *
             Real.exp (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2)) *
             Real.exp (∑ k : Fin m, (|t| * |v k| / σ ^ 2) * |a k - y k|)) := by ring
      _ = _ := by rw [hexp_all]
  have hmL : Measurable L := by
    unfold L
    exact (Finset.measurable_sum _ fun k _ =>
      (measurable_const.sub (measurable_pi_apply k)).mul measurable_const).neg.div_const _
  have hmg : Measurable (gaussKernelProd σ a) :=
    Finset.measurable_prod _ fun k _ =>
      (measurable_gaussPDF σ).comp (measurable_const.sub (measurable_pi_apply k))
  have hexp_hasSum : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
    intro x
    have h := NormedSpace.expSeries_div_hasSum_exp ℝ x
    simpa [Real.exp_eq_exp_ℝ, div_eq_mul_inv, mul_comm] using h
  have hterm_meas : ∀ (t : ℝ) (n : ℕ),
      Measurable (fun y : Fin m → ℝ => K y * gaussKernelProd σ a y * ((t * L y) ^ n / (Nat.factorial n : ℝ))) :=
    fun t n => (hK_meas.mul hmg).mul (((hmL.const_mul t).pow_const n).div_const _)
  have hbound_hasSum : ∀ (t : ℝ) (y : Fin m → ℝ),
      HasSum (fun n : ℕ => |K y| * gaussKernelProd σ a y * ((|t| * |L y|) ^ n / (Nat.factorial n : ℝ)))
        (|K y| * gaussKernelProd σ a y * Real.exp (|t| * |L y|)) :=
    fun t y => (hexp_hasSum (|t| * |L y|)).mul_left (|K y| * gaussKernelProd σ a y)
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have hsum_int := MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := volume)
      (F := fun n y => K y * gaussKernelProd σ a y * ((t * L y) ^ n / (Nat.factorial n : ℝ)))
      (f := fun y => K y * gaussKernelProd σ a y * Real.exp (t * L y))
      (bound := fun n y => |K y| * gaussKernelProd σ a y * ((|t| * |L y|) ^ n / (Nat.factorial n : ℝ)))
      (fun n => (hterm_meas t n).aestronglyMeasurable)
      (fun n => ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussKernelProd_nonneg σ a y),
          abs_div, abs_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial n : ℝ))])
      (ae_of_all _ fun y => (hbound_hasSum t y).summable)
      (by
        have heq : (fun y => ∑' n, |K y| * gaussKernelProd σ a y * ((|t| * |L y|) ^ n / (Nat.factorial n : ℝ))) =
            fun y => |K y| * gaussKernelProd σ a y * Real.exp (|t| * |L y|) := by
          ext y; exact (hbound_hasSum t y).tsum_eq
        rw [heq]; exact hdom_int t)
      (ae_of_all _ fun y => (hexp_hasSum (t * L y)).mul_left (K y * gaussKernelProd σ a y))
    refine hsum_int.congr_fun fun n => ?_
    have heq : (fun y => K y * gaussKernelProd σ a y * ((t * L y) ^ n / (Nat.factorial n : ℝ))) =
        fun y => ((Nat.factorial n : ℝ)⁻¹ * t ^ n) * (K y * gaussKernelProd σ a y * (L y) ^ n) := by
      ext y; rw [mul_pow]; ring
    rw [heq, integral_const_mul]
    dsimp only [c]; ring
  · have hsum_abs := MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := volume)
      (F := fun n y => |K y| * gaussKernelProd σ a y * ((|t| * |L y|) ^ n / (Nat.factorial n : ℝ)))
      (f := fun y => |K y| * gaussKernelProd σ a y * Real.exp (|t| * |L y|))
      (bound := fun n y => |K y| * gaussKernelProd σ a y * ((|t| * |L y|) ^ n / (Nat.factorial n : ℝ)))
      (fun n => ((hK_meas.abs.mul hmg).mul (((hmL.abs.const_mul |t|).pow_const n).div_const _)).aestronglyMeasurable)
      (fun n => ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          exact mul_nonneg (mul_nonneg (abs_nonneg _) (gaussKernelProd_nonneg σ a y)) (by positivity))])
      (ae_of_all _ fun y => (hbound_hasSum t y).summable)
      (by
        have heq : (fun y => ∑' n, |K y| * gaussKernelProd σ a y * ((|t| * |L y|) ^ n / (Nat.factorial n : ℝ))) =
            fun y => |K y| * gaussKernelProd σ a y * Real.exp (|t| * |L y|) := by
          ext y; exact (hbound_hasSum t y).tsum_eq
        rw [heq]; exact hdom_int t)
      (ae_of_all _ fun y => hbound_hasSum t y)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hsum_abs.summable
    dsimp only [c]
    have h1 : |((Nat.factorial n : ℝ)⁻¹) * ∫ y, K y * gaussKernelProd σ a y * (L y) ^ n| * |t| ^ n ≤
        ((Nat.factorial n : ℝ)⁻¹ * |t| ^ n) * ∫ y, |K y * gaussKernelProd σ a y * (L y) ^ n| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial n : ℝ)⁻¹)]
      have hni : |∫ y, K y * gaussKernelProd σ a y * (L y) ^ n| ≤
          ∫ y, |K y * gaussKernelProd σ a y * (L y) ^ n| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := volume) (fun y => K y * gaussKernelProd σ a y * (L y) ^ n)
      calc
        _ = ((Nat.factorial n : ℝ)⁻¹ * |t| ^ n) * |∫ y, K y * gaussKernelProd σ a y * (L y) ^ n| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hni (by positivity)
    refine le_trans h1 (le_of_eq ?_)
    rw [← integral_const_mul]
    congr 1; ext y
    rw [abs_mul, abs_mul, abs_of_nonneg (gaussKernelProd_nonneg σ a y), abs_pow, mul_pow]
    ring

lemma gaussWeightedConv_eq_zero_of_open {m : ℕ} {σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B)
    {F₀ F₁ : (Fin m → ℝ) → ℝ} (hF₀_meas : Measurable F₀) (hF₁_meas : Measurable F₁)
    (hF₀_bd : ∀ y, |F₀ y| ≤ B) (hF₁_bd : ∀ y, |F₁ y| ≤ B)
    {U : Set (Fin m → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hzero : ∀ z ∈ U, gaussWeightedConv σ F₀ F₁ z = 0) :
    ∀ z : Fin m → ℝ, gaussWeightedConv σ F₀ F₁ z = 0 := by
  rcases hU_ne with ⟨a, ha⟩
  intro w
  let v : Fin m → ℝ := fun k => w k - a k
  let K_A : (Fin m → ℝ) → ℝ := fun y =>
    F₀ y + (if h : 0 < m then -((a ⟨0, h⟩ - y ⟨0, h⟩) / σ ^ 2) * F₁ y else 0)
  let K_B : (Fin m → ℝ) → ℝ := fun y =>
    if h : 0 < m then -(v ⟨0, h⟩ / σ ^ 2) * F₁ y else 0
  have hKA_meas : Measurable K_A := by
    unfold K_A
    split_ifs with hm
    · exact hF₀_meas.add (((measurable_const.sub (measurable_pi_apply _)).div_const _).neg.mul hF₁_meas)
    · exact hF₀_meas.add measurable_const
  have hKB_meas : Measurable K_B := by
    unfold K_B
    split_ifs with hm
    · exact hF₁_meas.const_mul _
    · exact measurable_const
  let B_A : ℝ := B * (1 + 1 / σ ^ 2)
  have hBA_nn : 0 ≤ B_A := by positivity
  have hKA_bd : ∀ y, |K_A y| ≤ B_A * (if h : 0 < m then 1 + |a ⟨0, h⟩ - y ⟨0, h⟩| else 1) := by
    intro y
    dsimp only [K_A, B_A]
    split_ifs with hm
    · have h1 := hF₀_bd y
      have h2 := hF₁_bd y
      have htri : |F₀ y + -((a ⟨0, hm⟩ - y ⟨0, hm⟩) / σ ^ 2) * F₁ y| ≤
          B + (|a ⟨0, hm⟩ - y ⟨0, hm⟩| / σ ^ 2) * B := by
        calc
          _ ≤ |F₀ y| + |-((a ⟨0, hm⟩ - y ⟨0, hm⟩) / σ ^ 2) * F₁ y| := abs_add_le _ _
          _ = |F₀ y| + (|a ⟨0, hm⟩ - y ⟨0, hm⟩| / σ ^ 2) * |F₁ y| := by
            rw [abs_mul, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hσ)]
          _ ≤ B + (|a ⟨0, hm⟩ - y ⟨0, hm⟩| / σ ^ 2) * B :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hle : B + (|a ⟨0, hm⟩ - y ⟨0, hm⟩| / σ ^ 2) * B ≤
          B * (1 + 1 / σ ^ 2) * (1 + |a ⟨0, hm⟩ - y ⟨0, hm⟩|) := by
        have hpos1 : 0 ≤ B / σ ^ 2 := by positivity
        have hpos2 : 0 ≤ B * |a ⟨0, hm⟩ - y ⟨0, hm⟩| := by positivity
        nlinarith [show B * (1 + 1 / σ ^ 2) * (1 + |a ⟨0, hm⟩ - y ⟨0, hm⟩|) =
          B + (|a ⟨0, hm⟩ - y ⟨0, hm⟩| / σ ^ 2) * B + B / σ ^ 2 + B * |a ⟨0, hm⟩ - y ⟨0, hm⟩| by ring]
      exact le_trans htri hle
    · rw [add_zero, mul_one]
      have : 0 ≤ B / σ ^ 2 := by positivity
      linarith [hF₀_bd y, show B * (1 + 1 / σ ^ 2) = B + B / σ ^ 2 by ring]
  let B_B : ℝ := if h : 0 < m then (|v ⟨0, h⟩| / σ ^ 2) * B else 0
  have hBB_nn : 0 ≤ B_B := by dsimp only [B_B]; split_ifs <;> positivity
  have hKB_bd : ∀ y, |K_B y| ≤ B_B * (if h : 0 < m then 1 + |a ⟨0, h⟩ - y ⟨0, h⟩| else 1) := by
    intro y
    dsimp only [K_B, B_B]
    split_ifs with hm
    · rw [abs_mul, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hσ)]
      have h1 : |v ⟨0, hm⟩| / σ ^ 2 * |F₁ y| ≤ |v ⟨0, hm⟩| / σ ^ 2 * B :=
        mul_le_mul_of_nonneg_left (hF₁_bd y) (by positivity)
      exact le_trans h1 (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (a ⟨0, hm⟩ - y ⟨0, hm⟩)]))
    · simp
  have hA := hasSum_integral_exp_gauss hσ hBA_nn a v K_A hKA_meas hKA_bd
  have hB' := hasSum_integral_exp_gauss hσ hBB_nn a v K_B hKB_meas hKB_bd
  let L : (Fin m → ℝ) → ℝ := fun y => -(∑ k : Fin m, (a k - y k) * v k) / σ ^ 2
  let cA : ℕ → ℝ := fun n => ((Nat.factorial n : ℝ)⁻¹) * ∫ y, K_A y * gaussKernelProd σ a y * (L y) ^ n
  let cB : ℕ → ℝ := fun n => ((Nat.factorial n : ℝ)⁻¹) * ∫ y, K_B y * gaussKernelProd σ a y * (L y) ^ n
  let c : ℕ → ℝ := fun n => match n with | 0 => cA 0 | n + 1 => cA (n + 1) + cB n
  let HA : ℝ → ℝ := fun t => ∫ y, K_A y * gaussKernelProd σ a y * Real.exp (t * L y)
  let HB : ℝ → ℝ := fun t => ∫ y, K_B y * gaussKernelProd σ a y * Real.exp (t * L y)
  let H : ℝ → ℝ := fun t => HA t + t * HB t
  have hsum_H : ∀ t : ℝ, HasSum (fun n => c n * t ^ n) (H t) := by
    intro t
    have h1 : HasSum (fun n => cA n * t ^ n) (HA t) := hA.1 t
    have h2 : HasSum (fun n => cB n * t ^ n) (HB t) := hB'.1 t
    have h2_shift : HasSum (fun n => (match n with | 0 => (0 : ℝ) | k + 1 => cB k) * t ^ n) (t * HB t) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, sub_zero]
      have := h2.mul_left t
      refine this.congr_fun fun k => ?_
      rw [pow_succ]; ring
    have hadd := h1.add h2_shift
    refine hadd.congr_fun fun n => ?_
    cases n with
    | zero => simp [c]
    | succ k => simp only [c]; ring
  have habs_H : ∀ t : ℝ, Summable (fun n => |c n| * |t| ^ n) := by
    intro t
    have h1 : Summable (fun n => |cA n| * |t| ^ n) := hA.2 t
    have h2 : Summable (fun n => (match n with | 0 => (0 : ℝ) | k + 1 => |cB k|) * |t| ^ n) := by
      rw [← summable_nat_add_iff 1]
      have hB2 : Summable (fun k => |cB k| * |t| ^ k) := hB'.2 t
      refine (hB2.mul_left |t|).congr fun k => ?_
      rw [pow_succ]; ring
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h1.add h2)
    cases n with
    | zero => simp [c]
    | succ k =>
      simp only [c]
      have htri : |cA (k + 1) + cB k| ≤ |cA (k + 1)| + |cB k| := abs_add_le _ _
      calc
        |cA (k + 1) + cB k| * |t| ^ (k + 1) ≤ (|cA (k + 1)| + |cB k|) * |t| ^ (k + 1) :=
          mul_le_mul_of_nonneg_right htri (by positivity)
        _ = |cA (k + 1)| * |t| ^ (k + 1) + |cB k| * |t| ^ (k + 1) := by ring
  have hrel : ∀ t : ℝ, gaussWeightedConv σ F₀ F₁ (fun k => a k + t * v k) =
      Real.exp (-(t ^ 2) * (∑ k : Fin m, (v k) ^ 2) / (2 * σ ^ 2)) * H t := by
    intro t
    unfold gaussWeightedConv
    have hintegrand : ∀ y : Fin m → ℝ,
        (F₀ y + (if h : 0 < m then -(((a ⟨0, h⟩ + t * v ⟨0, h⟩) - y ⟨0, h⟩) / σ ^ 2) * F₁ y else 0)) *
          gaussKernelProd σ (fun k => a k + t * v k) y =
        Real.exp (-(t ^ 2) * (∑ k : Fin m, (v k) ^ 2) / (2 * σ ^ 2)) *
        (K_A y * gaussKernelProd σ a y * Real.exp (t * L y) +
          t * (K_B y * gaussKernelProd σ a y * Real.exp (t * L y))) := by
      intro y
      rw [gaussKernelProd_shift_factor hσ a v y t]
      have hlin : (F₀ y + (if h : 0 < m then -(((a ⟨0, h⟩ + t * v ⟨0, h⟩) - y ⟨0, h⟩) / σ ^ 2) * F₁ y else 0)) =
          K_A y + t * K_B y := by
        dsimp only [K_A, K_B]
        split_ifs with hm
        · ring
        · ring
      rw [hlin]
      dsimp only [L]; ring
    simp_rw [hintegrand, integral_const_mul]
    congr 1
    have hint_gen : ∀ (K : (Fin m → ℝ) → ℝ) (BK : ℝ), 0 ≤ BK → Measurable K →
        (∀ y, |K y| ≤ BK * (if h : 0 < m then 1 + |a ⟨0, h⟩ - y ⟨0, h⟩| else 1)) →
        Integrable (fun y => K y * gaussKernelProd σ a y * Real.exp (t * L y)) volume := by
      intro K BK hBK hK_m hK_b
      let C : Fin m → ℝ := fun k => |t| * |v k| / σ ^ 2 + 1
      let C₀ : ℝ := BK * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m
      refine ((integrable_prod_exp_abs_sub_sq hσ a C).const_mul C₀).mono' ?_ (ae_of_all _ fun y => ?_)
      · have hmL : Measurable L := by
          unfold L
          exact (Finset.measurable_sum _ fun k _ =>
            (measurable_const.sub (measurable_pi_apply k)).mul measurable_const).neg.div_const _
        have hmg : Measurable (gaussKernelProd σ a) :=
          Finset.measurable_prod _ fun k _ =>
            (measurable_gaussPDF σ).comp (measurable_const.sub (measurable_pi_apply k))
        exact ((hK_m.mul hmg).mul (hmL.const_mul t).exp).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussKernelProd_nonneg σ a y),
          abs_of_pos (Real.exp_pos _)]
        have hL_le : t * L y ≤ ∑ k : Fin m, (|t| * |v k| / σ ^ 2) * |a k - y k| := by
          have h0 : t * L y ≤ |t| * |L y| := by rw [← abs_mul]; exact le_abs_self _
          have h1 : |L y| ≤ (∑ k : Fin m, |a k - y k| * |v k|) / σ ^ 2 := by
            dsimp only [L]
            rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hσ)]
            exact div_le_div_of_nonneg_right
              (le_trans (Finset.abs_sum_le_sum_abs _ _) (by simp_rw [abs_mul]; exact le_rfl))
              (sq_nonneg σ)
          calc t * L y ≤ |t| * ((∑ k : Fin m, |a k - y k| * |v k|) / σ ^ 2) :=
                le_trans h0 (mul_le_mul_of_nonneg_left h1 (abs_nonneg t))
            _ = _ := by rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_; ring
        have hK_le : |K y| ≤ BK * Real.exp (∑ k : Fin m, |a k - y k|) := by
          have h1 := hK_b y
          split_ifs at h1 with hm
          · have h2 : 1 + |a ⟨0, hm⟩ - y ⟨0, hm⟩| ≤ Real.exp |a ⟨0, hm⟩ - y ⟨0, hm⟩| := by
              linarith [Real.add_one_le_exp |a ⟨0, hm⟩ - y ⟨0, hm⟩|]
            have h3 : |a ⟨0, hm⟩ - y ⟨0, hm⟩| ≤ ∑ k : Fin m, |a k - y k| :=
              Finset.single_le_sum (f := fun k : Fin m => |a k - y k|) (fun _ _ => abs_nonneg _)
                (Finset.mem_univ (⟨0, hm⟩ : Fin m))
            exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 (Real.exp_le_exp.mpr h3)) hBK)
          · rw [mul_one] at h1
            exact le_trans h1 (le_mul_of_one_le_right hBK (Real.one_le_exp (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
        have hg_eq : gaussKernelProd σ a y = ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
            Real.exp (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2)) := by
          simp only [gaussKernelProd, gaussPDF_eq, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_fin, ← Real.exp_sum]
        rw [hg_eq]
        have hcomb := mul_le_mul (mul_le_mul_of_nonneg_right hK_le (by positivity :
            0 ≤ ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
              Real.exp (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2))))
          (Real.exp_le_exp.mpr hL_le) (Real.exp_pos _).le (by positivity)
        refine le_trans hcomb (le_of_eq ?_)
        rw [← Real.exp_sum]
        have hexp_all :
            Real.exp (∑ k : Fin m, |a k - y k|) *
            Real.exp (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2)) *
            Real.exp (∑ k : Fin m, (|t| * |v k| / σ ^ 2) * |a k - y k|) =
            Real.exp (∑ k : Fin m, (C k * |a k - y k| - (a k - y k) ^ 2 / (2 * σ ^ 2))) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine congr_arg Real.exp (Finset.sum_congr rfl fun k _ => ?_)
          dsimp only [C]; ring
        dsimp only [C₀]
        calc
          BK * Real.exp (∑ k : Fin m, |a k - y k|) *
              (((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
                Real.exp (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2))) *
              Real.exp (∑ k : Fin m, (|t| * |v k| / σ ^ 2) * |a k - y k|)
              = BK * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
                (Real.exp (∑ k : Fin m, |a k - y k|) *
                 Real.exp (∑ k : Fin m, -((a k - y k) ^ 2) / (2 * σ ^ 2)) *
                 Real.exp (∑ k : Fin m, (|t| * |v k| / σ ^ 2) * |a k - y k|)) := by ring
          _ = _ := by rw [hexp_all]
    have hintA := hint_gen K_A B_A hBA_nn hKA_meas hKA_bd
    have hintB := hint_gen K_B B_B hBB_nn hKB_meas hKB_bd
    rw [integral_add hintA (hintB.const_mul t), integral_const_mul]
  have hH_zero_near : ∃ δ > 0, ∀ t : ℝ, |t| < δ → H t = 0 := by
    have hcont : Continuous (fun t : ℝ => fun k : Fin m => a k + t * v k) :=
      continuous_pi fun k => continuous_const.add (continuous_id.mul continuous_const)
    have hmem : (0 : ℝ) ∈ (fun t : ℝ => fun k : Fin m => a k + t * v k) ⁻¹' U := by
      simpa using ha
    rcases Metric.isOpen_iff.mp (hU_open.preimage hcont) 0 hmem with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have hzt : (fun k : Fin m => a k + t * v k) ∈ U := hball (by simpa [Real.dist_eq] using ht)
    have h0 := hzero _ hzt
    rw [hrel t] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
  have hH1 : H 1 = 0 := real_power_series_eq_zero_of_eventually_zero hsum_H habs_H hH_zero_near 1
  have hw : (fun k : Fin m => a k + 1 * v k) = w := by ext k; dsimp only [v]; ring
  rw [← hw, hrel 1, hH1, mul_zero]

lemma continuous_gaussWeightedConv {m : ℕ} {σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B)
    {F₀ F₁ : (Fin m → ℝ) → ℝ} (hF₀_meas : Measurable F₀) (hF₁_meas : Measurable F₁)
    (hF₀_bd : ∀ y, |F₀ y| ≤ B) (hF₁_bd : ∀ y, |F₁ y| ≤ B) :
    Continuous (gaussWeightedConv σ F₀ F₁) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let C : Fin m → ℝ := fun _ => 1 / σ ^ 2 + 1
  let B' : ℝ := B * (1 + 2 / σ ^ 2) * Real.exp ((m : ℝ) / (2 * σ ^ 2)) *
    ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m
  have hB'_nn : 0 ≤ B' := by positivity
  let bound : (Fin m → ℝ) → ℝ := fun y =>
    B' * ∏ k : Fin m, Real.exp (C k * |z₀ k - y k| - (z₀ k - y k) ^ 2 / (2 * σ ^ 2))
  refine continuousAt_of_dominated
    (F := fun z y => (F₀ y + (if h : 0 < m then -((z ⟨0, h⟩ - y ⟨0, h⟩) / σ ^ 2) * F₁ y else 0)) *
      gaussKernelProd σ z y)
    (bound := bound) ?_ ?_ ((integrable_prod_exp_abs_sub_sq hσ z₀ C).const_mul B') ?_
  · refine Eventually.of_forall fun z => ?_
    have hmg : Measurable (gaussKernelProd σ z) :=
      Finset.measurable_prod _ fun k _ =>
        (measurable_gaussPDF σ).comp (measurable_const.sub (measurable_pi_apply k))
    have hm1 : Measurable (fun y : Fin m → ℝ =>
        F₀ y + (if h : 0 < m then -((z ⟨0, h⟩ - y ⟨0, h⟩) / σ ^ 2) * F₁ y else 0)) := by
      split_ifs with hm
      · exact hF₀_meas.add (((measurable_const.sub (measurable_pi_apply _)).div_const _).neg.mul hF₁_meas)
      · exact hF₀_meas.add measurable_const
    exact (hm1.mul hmg).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
    refine ae_of_all _ fun y => ?_
    have hdist : ∀ k : Fin m, |z k - z₀ k| ≤ 1 := fun k => by
      have := le_of_lt (lt_of_le_of_lt (dist_le_pi_dist z z₀ k) (Metric.mem_ball.mp hz))
      rwa [Real.dist_eq] at this
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernelProd_nonneg σ z y)]
    have hpref : |F₀ y + (if h : 0 < m then -((z ⟨0, h⟩ - y ⟨0, h⟩) / σ ^ 2) * F₁ y else 0)| ≤
        B * (1 + 2 / σ ^ 2) * Real.exp (∑ k : Fin m, |z₀ k - y k|) := by
      split_ifs with hm
      · have hd0 : |z ⟨0, hm⟩ - y ⟨0, hm⟩| ≤ 1 + |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩| := by
          have : z ⟨0, hm⟩ - y ⟨0, hm⟩ = (z ⟨0, hm⟩ - z₀ ⟨0, hm⟩) + (z₀ ⟨0, hm⟩ - y ⟨0, hm⟩) := by ring
          rw [this]; linarith [abs_add_le (z ⟨0, hm⟩ - z₀ ⟨0, hm⟩) (z₀ ⟨0, hm⟩ - y ⟨0, hm⟩), hdist ⟨0, hm⟩]
        have htri : |F₀ y + -((z ⟨0, hm⟩ - y ⟨0, hm⟩) / σ ^ 2) * F₁ y| ≤
            B * (1 + 2 / σ ^ 2) * (1 + |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩|) := by
          have h1 : |F₀ y + -((z ⟨0, hm⟩ - y ⟨0, hm⟩) / σ ^ 2) * F₁ y| ≤
              B + ((1 + |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩|) / σ ^ 2) * B := by
            calc
              _ ≤ |F₀ y| + |-((z ⟨0, hm⟩ - y ⟨0, hm⟩) / σ ^ 2) * F₁ y| := abs_add_le _ _
              _ = |F₀ y| + (|z ⟨0, hm⟩ - y ⟨0, hm⟩| / σ ^ 2) * |F₁ y| := by
                rw [abs_mul, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hσ)]
              _ ≤ B + ((1 + |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩|) / σ ^ 2) * B :=
                add_le_add (hF₀_bd y) (mul_le_mul (div_le_div_of_nonneg_right hd0 (sq_nonneg σ))
                  (hF₁_bd y) (abs_nonneg _) (by positivity))
          have hnn1 : 0 ≤ B * |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩| := by positivity
          have hnn2 : 0 ≤ B / σ ^ 2 := by positivity
          have hnn3 : 0 ≤ B * |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩| / σ ^ 2 := by positivity
          nlinarith [show B * (1 + 2 / σ ^ 2) * (1 + |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩|) =
            B + ((1 + |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩|) / σ ^ 2) * B + B / σ ^ 2 +
            B * |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩| + B * |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩| / σ ^ 2 by ring]
        have h2 : 1 + |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩| ≤ Real.exp |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩| := by
          linarith [Real.add_one_le_exp |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩|]
        have h3 : |z₀ ⟨0, hm⟩ - y ⟨0, hm⟩| ≤ ∑ k : Fin m, |z₀ k - y k| :=
          Finset.single_le_sum (f := fun k : Fin m => |z₀ k - y k|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ (⟨0, hm⟩ : Fin m))
        exact le_trans htri (mul_le_mul_of_nonneg_left (le_trans h2 (Real.exp_le_exp.mpr h3)) (by positivity))
      · rw [add_zero]
        have h1 : B ≤ B * (1 + 2 / σ ^ 2) := by
          have : 0 ≤ B * (2 / σ ^ 2) := by positivity
          linarith
        exact le_trans (hF₀_bd y) (le_trans h1 (le_mul_of_one_le_right (by positivity)
          (Real.one_le_exp (Finset.sum_nonneg fun _ _ => abs_nonneg _))))
    have hkern : gaussKernelProd σ z y ≤
        Real.exp ((m : ℝ) / (2 * σ ^ 2)) * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
        Real.exp (∑ k : Fin m, ((1 / σ ^ 2) * |z₀ k - y k| - (z₀ k - y k) ^ 2 / (2 * σ ^ 2))) := by
      simp only [gaussKernelProd, gaussPDF_eq, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin, ← Real.exp_sum]
      have hexp_le : ∑ k : Fin m, -((z k - y k) ^ 2) / (2 * σ ^ 2) ≤
          (m : ℝ) / (2 * σ ^ 2) +
          ∑ k : Fin m, ((1 / σ ^ 2) * |z₀ k - y k| - (z₀ k - y k) ^ 2 / (2 * σ ^ 2)) := by
        have hm_sum : (m : ℝ) / (2 * σ ^ 2) = ∑ _k : Fin m, (1 / (2 * σ ^ 2)) := by
          simp [div_eq_mul_inv]
        rw [hm_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have hdk := hdist k
        have hsq : (z₀ k - y k) ^ 2 - 2 * |z₀ k - y k| ≤ (z k - y k) ^ 2 + 1 := by
          have h1 : |z₀ k - y k| ≤ |z k - y k| + 1 := by
            have : z₀ k - y k = (z k - y k) - (z k - z₀ k) := by ring
            rw [this]; linarith [abs_sub (z k - y k) (z k - z₀ k)]
          rcases le_or_gt 0 (|z₀ k - y k| - 1) with hp | hp
          · have h2 : (|z₀ k - y k| - 1) ^ 2 ≤ |z k - y k| ^ 2 := by nlinarith
            rw [sq_abs] at h2
            have h3 : (|z₀ k - y k| - 1) ^ 2 = (z₀ k - y k) ^ 2 - 2 * |z₀ k - y k| + 1 := by
              have := sq_abs (z₀ k - y k); nlinarith
            linarith
          · have h3 : (z₀ k - y k) ^ 2 - 2 * |z₀ k - y k| ≤ 0 := by
              have := sq_abs (z₀ k - y k)
              have := abs_nonneg (z₀ k - y k)
              nlinarith
            linarith [sq_nonneg (z k - y k)]
        have hden : 0 < 2 * σ ^ 2 := by positivity
        have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
        have hrw : 1 / (2 * σ ^ 2) + (1 / σ ^ 2 * |z₀ k - y k| - (z₀ k - y k) ^ 2 / (2 * σ ^ 2)) =
            (1 + 2 * |z₀ k - y k| - (z₀ k - y k) ^ 2) / (2 * σ ^ 2) := by field_simp; ring
        rw [hrw]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
      calc
        ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
            Real.exp (∑ k : Fin m, -((z k - y k) ^ 2) / (2 * σ ^ 2))
            ≤ ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
              Real.exp ((m : ℝ) / (2 * σ ^ 2) +
                ∑ k : Fin m, ((1 / σ ^ 2) * |z₀ k - y k| - (z₀ k - y k) ^ 2 / (2 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
        _ = _ := by rw [Real.exp_add]; ring
    have hmul := mul_le_mul hpref hkern (gaussKernelProd_nonneg σ z y) (by positivity)
    refine le_trans hmul (le_of_eq ?_)
    dsimp only [bound, B', C]
    rw [← Real.exp_sum]
    have hexp :
        Real.exp (∑ k : Fin m, |z₀ k - y k|) *
        Real.exp (∑ k : Fin m, ((1 / σ ^ 2) * |z₀ k - y k| - (z₀ k - y k) ^ 2 / (2 * σ ^ 2))) =
        Real.exp (∑ k : Fin m, ((1 / σ ^ 2 + 1) * |z₀ k - y k| - (z₀ k - y k) ^ 2 / (2 * σ ^ 2))) := by
      rw [← Real.exp_add, ← Finset.sum_add_distrib]
      congr 1; congr 1; ext k; ring
    calc
      B * (1 + 2 / σ ^ 2) * Real.exp (∑ k : Fin m, |z₀ k - y k|) *
          (Real.exp ((m : ℝ) / (2 * σ ^ 2)) * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
            Real.exp (∑ k : Fin m, ((1 / σ ^ 2) * |z₀ k - y k| - (z₀ k - y k) ^ 2 / (2 * σ ^ 2))))
          = B * (1 + 2 / σ ^ 2) * Real.exp ((m : ℝ) / (2 * σ ^ 2)) *
            ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ m *
            (Real.exp (∑ k : Fin m, |z₀ k - y k|) *
              Real.exp (∑ k : Fin m, ((1 / σ ^ 2) * |z₀ k - y k| - (z₀ k - y k) ^ 2 / (2 * σ ^ 2)))) := by ring
      _ = _ := by rw [hexp]
  · refine ae_of_all _ fun y => Continuous.continuousAt ?_
    have hc_g : Continuous (fun z : Fin m → ℝ => gaussKernelProd σ z y) :=
      continuous_finset_prod _ fun k _ => (continuous_gaussPDF σ).comp ((continuous_apply k).sub continuous_const)
    have hc_f : Continuous (fun z : Fin m → ℝ =>
        F₀ y + (if h : 0 < m then -((z ⟨0, h⟩ - y ⟨0, h⟩) / σ ^ 2) * F₁ y else 0)) := by
      split_ifs with hm
      · exact continuous_const.add ((((continuous_apply _).sub continuous_const).div_const _).neg.mul continuous_const)
      · exact continuous_const
    exact hc_f.mul hc_g

-- Section 7: 3-point binomial vanishing via finite Finset.sum over (Fin m → Fin 3) (Lemma 2(2)).

def threePtAtom (u v : ℝ) : Fin 3 → ℝ
  | 0 => 0
  | 1 => -u
  | 2 => v

def threePtWeight (u v q : ℝ) : Fin 3 → ℝ
  | 0 => 1 - q * (1 + u / v)
  | 1 => q
  | 2 => q * (u / v)

def δ0Weight : Fin 3 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0

def δvWeight : Fin 3 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1

def μWeight (u v : ℝ) : Fin 3 → ℝ
  | 0 => -(1 + u / v)
  | 1 => 1
  | 2 => u / v

def ρWeight (v : ℝ) : Fin 3 → ℝ
  | 0 => -(1 / v)
  | 1 => 0
  | 2 => 1 / v

def εWeight (u : ℝ) : Fin 3 → ℝ
  | 0 => -(1 / u)
  | 1 => 1 / u
  | 2 => 0

def threePtExp (m : ℕ) (u v q : ℝ) (h : (Fin m → ℝ) → ℝ) : ℝ :=
  ∑ α : Fin m → Fin 3, (∏ k : Fin m, threePtWeight u v q (α k)) * h (fun k => threePtAtom u v (α k))

lemma qpExp_threePt_eq_threePtExp {ν : ℝ} {u v q : ℚ} (hu : 0 < u) (hv : 0 < v) (hq : 0 < q)
    (hq0 : (q : ℝ) ≤ q0_threePt (u : ℝ) (v : ℝ) ν) :
    ∀ (m : ℕ) (h : (Fin m → ℝ) → ℝ),
      qpExp (QParam.threePt u v q hu hv hq hq0) m h = threePtExp m (u : ℝ) (v : ℝ) (q : ℝ) h
  | 0, h => by
    simp only [qpExp, threePtExp]
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    congr 1; funext i; exact Fin.elim0 i
  | m + 1, h => by
    simp only [qpExp, qpExp_threePt_eq_threePtExp hu hv hq hq0 m, threePtExp]
    let e : (Fin (m + 1) → Fin 3) ≃ Fin 3 × (Fin m → Fin 3) :=
      { toFun := fun α => (α 0, fun k => α k.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun α => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := fun ⟨a, f⟩ => by simp }
    have hsum_eq : ∑ α : Fin (m + 1) → Fin 3,
          (∏ k : Fin (m + 1), threePtWeight (u : ℝ) (v : ℝ) (q : ℝ) (α k)) *
            h (fun k => threePtAtom (u : ℝ) (v : ℝ) (α k)) =
        ∑ p : Fin 3 × (Fin m → Fin 3),
          (threePtWeight (u : ℝ) (v : ℝ) (q : ℝ) p.1 * ∏ k : Fin m, threePtWeight (u : ℝ) (v : ℝ) (q : ℝ) (p.2 k)) *
            h (Fin.cons (threePtAtom (u : ℝ) (v : ℝ) p.1) (fun k => threePtAtom (u : ℝ) (v : ℝ) (p.2 k))) := by
      refine Fintype.sum_equiv e _ _ fun α => ?_
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ]
      congr 2; funext i
      refine Fin.cases ?_ (fun k => ?_) i <;> simp
    rw [hsum_eq, Fintype.sum_prod_type]
    have hfactor : ∀ j : Fin 3,
        ∑ α : Fin m → Fin 3, (threePtWeight (u : ℝ) (v : ℝ) (q : ℝ) j *
          ∏ k : Fin m, threePtWeight (u : ℝ) (v : ℝ) (q : ℝ) (α k)) *
          h (Fin.cons (threePtAtom (u : ℝ) (v : ℝ) j) (fun k => threePtAtom (u : ℝ) (v : ℝ) (α k))) =
        threePtWeight (u : ℝ) (v : ℝ) (q : ℝ) j *
          ∑ α : Fin m → Fin 3, (∏ k : Fin m, threePtWeight (u : ℝ) (v : ℝ) (q : ℝ) (α k)) *
          h (Fin.cons (threePtAtom (u : ℝ) (v : ℝ) j) (fun k => threePtAtom (u : ℝ) (v : ℝ) (α k))) := by
      intro j
      rw [Finset.mul_sum]
      congr 1; ext α; ring
    simp_rw [hfactor, Fin.sum_univ_three]
    simp [qpExp1, threePtWeight, threePtAtom]

def threePtCoeff (m : ℕ) (u v : ℝ) (h : (Fin m → ℝ) → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k),
    ∑ α : Fin m → Fin 3,
      (∏ i ∈ S, μWeight u v (α i)) * (∏ i ∈ Sᶜ, δ0Weight (α i)) *
      h (fun i => threePtAtom u v (α i))

def diffCoeff (m : ℕ) (v : ℝ) (h : (Fin m → ℝ) → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k),
    ∑ α : Fin m → Fin 3,
      (∏ i ∈ S, (δvWeight (α i) - δ0Weight (α i))) * (∏ i ∈ Sᶜ, δ0Weight (α i)) *
      h (fun i => threePtAtom 1 v (α i))

lemma threePtExp_eq_sum_coeff (m : ℕ) (u v q : ℝ) (h : (Fin m → ℝ) → ℝ) :
    threePtExp m u v q h = ∑ k ∈ Finset.range (m + 1), threePtCoeff m u v h k * q ^ k := by
  unfold threePtExp threePtCoeff
  have hw : ∀ j : Fin 3, threePtWeight u v q j = q * μWeight u v j + δ0Weight j := by
    intro j
    match j with
    | 0 => simp only [threePtWeight, μWeight, δ0Weight]; ring
    | 1 => simp only [threePtWeight, μWeight, δ0Weight]; ring
    | 2 => simp only [threePtWeight, μWeight, δ0Weight]; ring
  have hexp : ∀ α : Fin m → Fin 3,
      ∏ k : Fin m, threePtWeight u v q (α k) =
      ∑ S : Finset (Fin m), q ^ S.card * ((∏ i ∈ S, μWeight u v (α i)) * (∏ i ∈ Sᶜ, δ0Weight (α i))) := by
    intro α
    simp_rw [hw]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hcomp : Finset.univ \ S = Sᶜ := by ext x; simp
    rw [hcomp, Finset.prod_mul_distrib, Finset.prod_const]
    ring
  simp_rw [hexp, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hgroup : ∀ f : Finset (Fin m) → ℝ,
      ∑ S : Finset (Fin m), f S =
      ∑ k ∈ Finset.range (m + 1), ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k), f S := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))]
    intro S _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.card_le_univ S) |> fun h => by simpa using h
  rw [hgroup]
  refine Finset.sum_congr rfl fun k _ => ?_
  symm
  refine Finset.sum_congr rfl fun S hS => ?_
  have hcard : S.card = k := (Finset.mem_filter.mp hS).2
  rw [hcard]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

lemma threePtCoeff_eq_zero_of_vanishing {ν : ℝ} (hν : 0 < ν) (m : ℕ)
    {u v : ℚ} (hu : 0 < u) (hv : 0 < v) {h : (Fin m → ℝ) → ℝ}
    (hvan : ∀ (q : ℚ), 0 < q → (q : ℝ) ≤ q0_threePt (u : ℝ) (v : ℝ) ν →
      threePtExp m (u : ℝ) (v : ℝ) (q : ℝ) h = 0) :
    ∀ k ∈ Finset.range (m + 1), threePtCoeff m (u : ℝ) (v : ℝ) h k = 0 := by
  let P : Polynomial ℝ := ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (threePtCoeff m (u : ℝ) (v : ℝ) h k) * Polynomial.X ^ k
  have hP_eval : ∀ q : ℝ, P.eval q = threePtExp m (u : ℝ) (v : ℝ) q h := by
    intro q
    rw [threePtExp_eq_sum_coeff]
    simp [P, Polynomial.eval_finset_sum]
  have hq0_pos : 0 < q0_threePt (u : ℝ) (v : ℝ) ν :=
    q0_threePt_pos (Rat.cast_pos.mpr hu) (Rat.cast_pos.mpr hv) hν
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / q0_threePt (u : ℝ) (v : ℝ) ν)
  have hinf : Set.Infinite {x : ℝ | Polynomial.IsRoot P x} := by
    let f : ℕ → ℝ := fun n => (1 : ℝ) / ((N + 1 + n : ℕ) : ℝ)
    have hf_inj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      have ha : (0 : ℝ) < ((N + 1 + a : ℕ) : ℝ) := by positivity
      have hb : (0 : ℝ) < ((N + 1 + b : ℕ) : ℝ) := by positivity
      have heq : ((N + 1 + a : ℕ) : ℝ) = ((N + 1 + b : ℕ) : ℝ) := by
        have := congr_arg Inv.inv hab
        simpa [one_div] using this
      exact Nat.add_left_cancel (Nat.cast_injective heq)
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro x ⟨n, rfl⟩
    show P.eval (f n) = 0
    let qn : ℚ := (1 : ℚ) / ((N + 1 + n : ℕ) : ℚ)
    have hqn_pos : (0 : ℚ) < qn := by positivity
    have hqn_cast : (qn : ℝ) = f n := by simp [qn, f]
    have hqn_le : (qn : ℝ) ≤ q0_threePt (u : ℝ) (v : ℝ) ν := by
      rw [hqn_cast]
      dsimp only [f]
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < q0_threePt (u : ℝ) (v : ℝ) ν * (N : ℝ) := by
        have := (div_lt_iff₀ hq0_pos).mp hN
        linarith
      have h2 : (N : ℝ) ≤ ((N + 1 + n : ℕ) : ℝ) := by exact_mod_cast (show N ≤ N + 1 + n by omega)
      nlinarith
    rw [← hqn_cast, hP_eval]
    exact hvan qn hqn_pos hqn_le
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
  intro k hk
  have hc : P.coeff k = 0 := by rw [hP0, Polynomial.coeff_zero]
  have hPk : P.coeff k = threePtCoeff m (u : ℝ) (v : ℝ) h k := by
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk.symm]
    · intro hnk; exact absurd hk hnk
  linarith

lemma sum_abs_ρWeight {v : ℝ} (hv : 0 < v) : ∑ j : Fin 3, |ρWeight v j| = 2 / v := by
  rw [Fin.sum_univ_three]
  simp only [ρWeight, abs_neg, abs_zero, abs_of_pos (div_pos zero_lt_one hv)]
  ring

lemma sum_abs_εWeight {u : ℝ} (hu : 0 < u) : ∑ j : Fin 3, |εWeight u j| = 2 / u := by
  rw [Fin.sum_univ_three]
  simp only [εWeight, abs_neg, abs_zero, abs_of_pos (div_pos zero_lt_one hu)]
  ring

lemma sum_abs_δ0Weight : ∑ j : Fin 3, |δ0Weight j| = 1 := by
  rw [Fin.sum_univ_three]; simp [δ0Weight]

lemma threePt_tv_remainder_bound (m : ℕ) {u v B : ℝ} (hu : 0 < u) (hv : 0 < v)
    {h : (Fin m → ℝ) → ℝ} (hbd : ∀ z, |h z| ≤ B) (k : ℕ) :
    |threePtCoeff m u v h k / u ^ k - diffCoeff m v h k / v ^ k| ≤
      (Nat.choose m k : ℝ) * B * ((2 / v + 2 / u) ^ k - (2 / v) ^ k) := by
  have hu_ne : u ≠ 0 := hu.ne'
  have hv_ne : v ≠ 0 := hv.ne'
  have hμ_split : ∀ j : Fin 3, μWeight u v j / u = ρWeight v j + εWeight u j := by
    intro j
    match j with
    | 0 => simp only [μWeight, ρWeight, εWeight]; field_simp; ring
    | 1 => simp only [μWeight, ρWeight, εWeight]; field_simp; ring
    | 2 => simp only [μWeight, ρWeight, εWeight]; field_simp; ring
  have hρ_eq : ∀ j : Fin 3, (δvWeight j - δ0Weight j) / v = ρWeight v j := by
    intro j
    match j with
    | 0 => simp only [δvWeight, δ0Weight, ρWeight]; ring
    | 1 => simp only [δvWeight, δ0Weight, ρWeight]; ring
    | 2 => simp only [δvWeight, δ0Weight, ρWeight]; ring
  have hterm_eq : ∀ S : Finset (Fin m), S.card = k →
      (∑ α : Fin m → Fin 3, (∏ i ∈ S, μWeight u v (α i)) * (∏ i ∈ Sᶜ, δ0Weight (α i)) *
        h (fun i => threePtAtom u v (α i))) / u ^ k -
      (∑ α : Fin m → Fin 3, (∏ i ∈ S, (δvWeight (α i) - δ0Weight (α i))) * (∏ i ∈ Sᶜ, δ0Weight (α i)) *
        h (fun i => threePtAtom 1 v (α i))) / v ^ k =
      ∑ α : Fin m → Fin 3,
        ((∏ i ∈ S, (ρWeight v (α i) + εWeight u (α i))) - ∏ i ∈ S, ρWeight v (α i)) *
        (∏ i ∈ Sᶜ, δ0Weight (α i)) * h (fun i => threePtAtom u v (α i)) := by
    intro S hS
    have h1 : (∑ α : Fin m → Fin 3, (∏ i ∈ S, μWeight u v (α i)) * (∏ i ∈ Sᶜ, δ0Weight (α i)) *
          h (fun i => threePtAtom u v (α i))) / u ^ k =
        ∑ α : Fin m → Fin 3, (∏ i ∈ S, (ρWeight v (α i) + εWeight u (α i))) *
          (∏ i ∈ Sᶜ, δ0Weight (α i)) * h (fun i => threePtAtom u v (α i)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hprod : (∏ i ∈ S, μWeight u v (α i)) / u ^ k = ∏ i ∈ S, (ρWeight v (α i) + εWeight u (α i)) := by
        rw [← hS, ← Finset.prod_const, ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun i _ => hμ_split (α i)
      rw [← hprod]; ring
    have h2 : (∑ α : Fin m → Fin 3, (∏ i ∈ S, (δvWeight (α i) - δ0Weight (α i))) * (∏ i ∈ Sᶜ, δ0Weight (α i)) *
          h (fun i => threePtAtom 1 v (α i))) / v ^ k =
        ∑ α : Fin m → Fin 3, (∏ i ∈ S, ρWeight v (α i)) *
          (∏ i ∈ Sᶜ, δ0Weight (α i)) * h (fun i => threePtAtom u v (α i)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hprod : (∏ i ∈ S, (δvWeight (α i) - δ0Weight (α i))) / v ^ k = ∏ i ∈ S, ρWeight v (α i) := by
        rw [← hS, ← Finset.prod_const, ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun i _ => hρ_eq (α i)
      by_cases h1in : ∃ i : Fin m, α i = 1
      · rcases h1in with ⟨i₀, hi₀⟩
        have hzero : (∏ i ∈ S, (δvWeight (α i) - δ0Weight (α i))) * (∏ i ∈ Sᶜ, δ0Weight (α i)) = 0 := by
          by_cases hiS : i₀ ∈ S
          · have : ∏ i ∈ S, (δvWeight (α i) - δ0Weight (α i)) = 0 :=
              Finset.prod_eq_zero hiS (by simp [hi₀, δvWeight, δ0Weight])
            simp [this]
          · have : ∏ i ∈ Sᶜ, δ0Weight (α i) = 0 :=
              Finset.prod_eq_zero (Finset.mem_compl.mpr hiS) (by simp [hi₀, δ0Weight])
            simp [this]
        have hzero' : (∏ i ∈ S, ρWeight v (α i)) * (∏ i ∈ Sᶜ, δ0Weight (α i)) = 0 := by
          rw [← hprod, div_mul_eq_mul_div, hzero, zero_div]
        rw [hzero, zero_mul, zero_div, hzero', zero_mul]
      · push_neg at h1in
        have hatom : (fun i => threePtAtom 1 v (α i)) = fun i => threePtAtom u v (α i) := by
          ext i
          have hne := h1in i
          match h : α i with
          | 0 => simp [threePtAtom]
          | 1 => exact absurd h hne
          | 2 => simp [threePtAtom]
        rw [hatom, ← hprod]; ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_; ring
  have hsingle : ∀ S : Finset (Fin m), S.card = k →
      |∑ α : Fin m → Fin 3,
        ((∏ i ∈ S, (ρWeight v (α i) + εWeight u (α i))) - ∏ i ∈ S, ρWeight v (α i)) *
        (∏ i ∈ Sᶜ, δ0Weight (α i)) * h (fun i => threePtAtom u v (α i))| ≤
      B * ((2 / v + 2 / u) ^ k - (2 / v) ^ k) := by
    intro S hS
    have hexpand : ∀ α : Fin m → Fin 3,
        (∏ i ∈ S, (ρWeight v (α i) + εWeight u (α i))) - ∏ i ∈ S, ρWeight v (α i) =
        ∑ T ∈ S.powerset.erase ∅, (∏ i ∈ T, εWeight u (α i)) * (∏ i ∈ S \ T, ρWeight v (α i)) := by
      intro α
      have hadd := Finset.prod_add (fun i => εWeight u (α i)) (fun i => ρWeight v (α i)) S
      have hcomm : ∏ i ∈ S, (ρWeight v (α i) + εWeight u (α i)) =
          ∑ T ∈ S.powerset, (∏ i ∈ T, εWeight u (α i)) * (∏ i ∈ S \ T, ρWeight v (α i)) := by
        simpa only [add_comm] using hadd
      rw [hcomm, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S)]
      simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, add_sub_cancel_left]
    have hprod_sum : ∀ T ∈ S.powerset,
        ∑ α : Fin m → Fin 3, |(∏ i ∈ T, εWeight u (α i)) * (∏ i ∈ S \ T, ρWeight v (α i)) *
          (∏ i ∈ Sᶜ, δ0Weight (α i))| =
        (2 / u) ^ T.card * (2 / v) ^ (S \ T).card := by
      intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      let w : Fin m → Fin 3 → ℝ := fun i j =>
        if i ∈ T then |εWeight u j| else if i ∈ S then |ρWeight v j| else |δ0Weight j|
      have hrew : ∀ α : Fin m → Fin 3,
          |(∏ i ∈ T, εWeight u (α i)) * (∏ i ∈ S \ T, ρWeight v (α i)) * (∏ i ∈ Sᶜ, δ0Weight (α i))| =
          ∏ i : Fin m, w i (α i) := by
        intro α
        rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
        have hpart1 : ∏ i : Fin m, w i (α i) =
            (∏ i ∈ S, w i (α i)) * (∏ i ∈ Sᶜ, w i (α i)) :=
          (Finset.prod_mul_prod_compl S (fun i => w i (α i))).symm
        have hpart2 : ∏ i ∈ S, w i (α i) =
            (∏ i ∈ T, w i (α i)) * (∏ i ∈ S \ T, w i (α i)) := by
          rw [mul_comm, Finset.prod_sdiff hTS]
        rw [hpart1, hpart2]
        congr 1
        · congr 1
          · exact Finset.prod_congr rfl fun i hi => by simp [w, hi]
          · exact Finset.prod_congr rfl fun i hi => by
              rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiT⟩
              simp [w, hiS, hiT]
        · exact Finset.prod_congr rfl fun i hi => by
            have hiS : i ∉ S := Finset.mem_compl.mp hi
            have hiT : i ∉ T := fun h => hiS (hTS h)
            simp [w, hiS, hiT]
      simp_rw [hrew]
      rw [← Fintype.prod_sum]
      have hpart1 : ∏ i : Fin m, ∑ j : Fin 3, w i j =
          (∏ i ∈ S, ∑ j : Fin 3, w i j) * (∏ i ∈ Sᶜ, ∑ j : Fin 3, w i j) :=
        (Finset.prod_mul_prod_compl S _).symm
      have hpart2 : ∏ i ∈ S, ∑ j : Fin 3, w i j =
          (∏ i ∈ T, ∑ j : Fin 3, w i j) * (∏ i ∈ S \ T, ∑ j : Fin 3, w i j) := by
        rw [mul_comm, Finset.prod_sdiff hTS]
      rw [hpart1, hpart2]
      have h1 : ∏ i ∈ T, ∑ j : Fin 3, w i j = (2 / u) ^ T.card := by
        calc _ = ∏ _i ∈ T, (2 / u) := Finset.prod_congr rfl fun i hi => by
                simp only [w, hi, ↓reduceIte]; exact sum_abs_εWeight hu
          _ = (2 / u) ^ T.card := Finset.prod_const _
      have h2 : ∏ i ∈ S \ T, ∑ j : Fin 3, w i j = (2 / v) ^ (S \ T).card := by
        calc _ = ∏ _i ∈ S \ T, (2 / v) := Finset.prod_congr rfl fun i hi => by
                rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiT⟩
                simp only [w, hiS, hiT, ↓reduceIte]; exact sum_abs_ρWeight hv
          _ = (2 / v) ^ (S \ T).card := Finset.prod_const _
      have h3 : ∏ i ∈ Sᶜ, ∑ j : Fin 3, w i j = 1 := by
        calc _ = ∏ _i ∈ Sᶜ, (1 : ℝ) := Finset.prod_congr rfl fun i hi => by
                have hiS : i ∉ S := Finset.mem_compl.mp hi
                have hiT : i ∉ T := fun h => hiS (hTS h)
                simp only [w, hiS, hiT, ↓reduceIte]; exact sum_abs_δ0Weight
          _ = 1 := Finset.prod_const_one
      rw [h1, h2, h3, mul_one]
    calc
      |∑ α : Fin m → Fin 3,
          ((∏ i ∈ S, (ρWeight v (α i) + εWeight u (α i))) - ∏ i ∈ S, ρWeight v (α i)) *
          (∏ i ∈ Sᶜ, δ0Weight (α i)) * h (fun i => threePtAtom u v (α i))|
          ≤ ∑ α : Fin m → Fin 3,
            |((∏ i ∈ S, (ρWeight v (α i) + εWeight u (α i))) - ∏ i ∈ S, ρWeight v (α i)) *
              (∏ i ∈ Sᶜ, δ0Weight (α i)) * h (fun i => threePtAtom u v (α i))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α : Fin m → Fin 3,
            B * ∑ T ∈ S.powerset.erase ∅,
              |(∏ i ∈ T, εWeight u (α i)) * (∏ i ∈ S \ T, ρWeight v (α i)) * (∏ i ∈ Sᶜ, δ0Weight (α i))| := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [hexpand α, abs_mul, Finset.sum_mul]
        have htri : |∑ T ∈ S.powerset.erase ∅,
              (∏ i ∈ T, εWeight u (α i)) * (∏ i ∈ S \ T, ρWeight v (α i)) * (∏ i ∈ Sᶜ, δ0Weight (α i))| ≤
            ∑ T ∈ S.powerset.erase ∅,
              |(∏ i ∈ T, εWeight u (α i)) * (∏ i ∈ S \ T, ρWeight v (α i)) * (∏ i ∈ Sᶜ, δ0Weight (α i))| :=
          Finset.abs_sum_le_sum_abs _ _
        calc
          _ ≤ (∑ T ∈ S.powerset.erase ∅,
                |(∏ i ∈ T, εWeight u (α i)) * (∏ i ∈ S \ T, ρWeight v (α i)) * (∏ i ∈ Sᶜ, δ0Weight (α i))|) * B :=
            mul_le_mul htri (hbd _) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ = _ := mul_comm _ _
      _ = B * ∑ T ∈ S.powerset.erase ∅,
            ∑ α : Fin m → Fin 3,
              |(∏ i ∈ T, εWeight u (α i)) * (∏ i ∈ S \ T, ρWeight v (α i)) * (∏ i ∈ Sᶜ, δ0Weight (α i))| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ = B * ∑ T ∈ S.powerset.erase ∅, (2 / u) ^ T.card * (2 / v) ^ (S \ T).card := by
        congr 1
        exact Finset.sum_congr rfl fun T hT => hprod_sum T (Finset.mem_of_mem_erase hT)
      _ = B * ((2 / v + 2 / u) ^ k - (2 / v) ^ k) := by
        congr 1
        have hbin : (2 / v + 2 / u) ^ k =
            ∑ T ∈ S.powerset, (2 / u) ^ T.card * (2 / v) ^ (S \ T).card := by
          have h1 : (2 / u + 2 / v) ^ S.card = ∏ _i ∈ S, (2 / u + 2 / v) := (Finset.prod_const _).symm
          rw [add_comm (2 / v) (2 / u), ← hS, h1, Finset.prod_add]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.prod_const, Finset.prod_const]
        rw [hbin, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S)]
        simp [hS]
  unfold threePtCoeff diffCoeff
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    |∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k),
        ((∑ α : Fin m → Fin 3, (∏ i ∈ S, μWeight u v (α i)) * (∏ i ∈ Sᶜ, δ0Weight (α i)) *
          h (fun i => threePtAtom u v (α i))) / u ^ k -
        (∑ α : Fin m → Fin 3, (∏ i ∈ S, (δvWeight (α i) - δ0Weight (α i))) * (∏ i ∈ Sᶜ, δ0Weight (α i)) *
          h (fun i => threePtAtom 1 v (α i))) / v ^ k)|
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k),
          |((∑ α : Fin m → Fin 3, (∏ i ∈ S, μWeight u v (α i)) * (∏ i ∈ Sᶜ, δ0Weight (α i)) *
            h (fun i => threePtAtom u v (α i))) / u ^ k -
          (∑ α : Fin m → Fin 3, (∏ i ∈ S, (δvWeight (α i) - δ0Weight (α i))) * (∏ i ∈ Sᶜ, δ0Weight (α i)) *
            h (fun i => threePtAtom 1 v (α i))) / v ^ k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k),
          B * ((2 / v + 2 / u) ^ k - (2 / v) ^ k) := by
      refine Finset.sum_le_sum fun S hS => ?_
      have hcard := (Finset.mem_filter.mp hS).2
      rw [hterm_eq S hcard]
      exact hsingle S hcard
    _ = (Nat.choose m k : ℝ) * B * ((2 / v + 2 / u) ^ k - (2 / v) ^ k) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k)).card =
          Nat.choose m k := by
        have : (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k) =
            Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
          ext S; simp [Finset.mem_powersetCard]
        rw [this, Finset.card_powersetCard, Finset.card_fin]
      rw [hcard]; ring

lemma sum_diffCoeff_eq_eval (m : ℕ) (v : ℝ) (h : (Fin m → ℝ) → ℝ) :
    ∑ k ∈ Finset.range (m + 1), diffCoeff m v h k = h (fun _ => v) := by
  unfold diffCoeff
  have hgroup : ∀ f : Finset (Fin m) → ℝ,
      ∑ k ∈ Finset.range (m + 1), ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k), f S =
      ∑ S : Finset (Fin m), f S := by
    intro f
    rw [Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))]
    intro S _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)
  rw [hgroup, Finset.sum_comm]
  have hterm : ∀ α : Fin m → Fin 3,
      ∑ S : Finset (Fin m),
        (∏ i ∈ S, (δvWeight (α i) - δ0Weight (α i))) * (∏ i ∈ Sᶜ, δ0Weight (α i)) *
        h (fun i => threePtAtom 1 v (α i)) =
      (∏ i : Fin m, δvWeight (α i)) * h (fun i => threePtAtom 1 v (α i)) := by
    intro α
    rw [← Finset.sum_mul]
    congr 1
    have hadd := Finset.prod_add (fun i => δvWeight (α i) - δ0Weight (α i)) (fun i => δ0Weight (α i))
      (Finset.univ : Finset (Fin m))
    have hcomp : ∀ S : Finset (Fin m), Finset.univ \ S = Sᶜ := fun S => by ext x; simp
    simp only [sub_add_cancel, Finset.powerset_univ, hcomp] at hadd
    exact hadd.symm
  simp_rw [hterm]
  rw [Finset.sum_eq_single (fun _ : Fin m => (2 : Fin 3))]
  · simp [δvWeight, threePtAtom]
  · intro α _ hne
    have hex : ∃ i : Fin m, α i ≠ 2 := by
      by_contra hall; push_neg at hall; exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    have h0 : δvWeight (α i) = 0 := by
      match hα : α i with
      | 0 => simp [δvWeight]
      | 1 => simp [δvWeight]
      | 2 => exact absurd hα hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma threePt_binomial_vanishing_implies_zero {k : ℕ} {ν σ B : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hB : 0 ≤ B)
    {F₀ F₁ : (Fin (k + 1) → ℝ) → ℝ} (hF₀_meas : Measurable F₀) (hF₁_meas : Measurable F₁)
    (hF₀_bd : ∀ y, |F₀ y| ≤ B) (hF₁_bd : ∀ y, |F₁ y| ≤ B)
    {B_g : ℝ}
    (hg_bd : ∀ z, |gaussWeightedConv σ F₀ F₁ z| ≤ B_g)
    {Ωc : Set (Fin k → ℝ)} (hΩ_open : IsOpen Ωc) (hΩ_ne : Ωc.Nonempty)
    (hvan : ∀ (qp : QParam ν), ∀ᵐ c ∂(volume.restrict Ωc),
      qpExp qp (k + 1) (fun z => gaussWeightedConv σ F₀ F₁
        (Fin.cons (z 0) (fun i => z i.succ + c i))) = 0) :
    ∀ z : Fin (k + 1) → ℝ, gaussWeightedConv σ F₀ F₁ z = 0 := by
  let g := gaussWeightedConv σ F₀ F₁
  have hg_cont : Continuous g := continuous_gaussWeightedConv hσ hB hF₀_meas hF₁_meas hF₀_bd hF₁_bd
  -- Upgrade a.e. vanishing on open Ωc to pointwise vanishing on Ωc by continuity.
  have hvan_all : ∀ (qp : QParam ν) (c : Fin k → ℝ), c ∈ Ωc →
      qpExp qp (k + 1) (fun z => g (Fin.cons (z 0) (fun i => z i.succ + c i))) = 0 := by
    intro qp c hc
    have hcont_qp : Continuous (fun c' : Fin k → ℝ =>
        qpExp qp (k + 1) (fun z => g (Fin.cons (z 0) (fun i => z i.succ + c' i)))) := by
      have hgen : ∀ (m : ℕ) (φ : (Fin k → ℝ) → (Fin m → ℝ) → ℝ),
          (∀ z, Continuous (fun c' => φ c' z)) → Continuous (fun c' => qpExp qp m (φ c')) := by
        intro m
        induction m with
        | zero => intro φ hφ; exact hφ Fin.elim0
        | succ m ihm =>
          intro φ hφ
          simp only [qpExp]
          have h1 : ∀ z0 : ℝ, Continuous (fun c' => qpExp qp m (fun z' => φ c' (Fin.cons z0 z'))) :=
            fun z0 => ihm (fun c' z' => φ c' (Fin.cons z0 z')) (fun z' => hφ (Fin.cons z0 z'))
          cases qp with
          | dirac0 => exact h1 0
          | threePt u v q _ _ _ _ =>
            simp only [qpExp1]
            exact ((continuous_const.mul (h1 0)).add (continuous_const.mul (h1 _))).add
              (continuous_const.mul (h1 _))
      refine hgen (k + 1) (fun c' z => g (Fin.cons (z 0) (fun i => z i.succ + c' i))) fun z => ?_
      refine hg_cont.comp (continuous_pi fun j => ?_)
      refine Fin.cases continuous_const (fun i => continuous_const.add (continuous_apply i)) j
    -- If nonzero at c ∈ Ωc, nonzero on a nonempty open subset of Ωc, contradicting a.e. = 0!
    by_contra hne
    let V : Set (Fin k → ℝ) := Ωc ∩ {c' | qpExp qp (k + 1) (fun z => g (Fin.cons (z 0) (fun i => z i.succ + c' i))) ≠ 0}
    have hV_open : IsOpen V := hΩ_open.inter (isOpen_ne.preimage hcont_qp)
    have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨c, hc, hne⟩
    have hV_sub : V ⊆ Ωc ∩ {c' | ¬ (qpExp qp (k + 1) (fun z => g (Fin.cons (z 0) (fun i => z i.succ + c' i))) = 0)} :=
      Set.Subset.rfl
    have hzero_vol : volume (Ωc ∩ {c' | qpExp qp (k + 1) (fun z => g (Fin.cons (z 0) (fun i => z i.succ + c' i))) ≠ 0}) = 0 := by
      have hae := hvan qp
      rw [ae_iff, Measure.restrict_apply'] at hae
      · simpa [Set.inter_comm] using hae
      · exact hΩ_open.measurableSet
    exact hV_pos.ne' hzero_vol
  -- For every c ∈ Ωc and every v > 0, g (v, v + c_1, ..., v + c_k) = 0.
  have hdiag : ∀ c ∈ Ωc, ∀ v : ℝ, 0 < v →
      g (Fin.cons v (fun i => v + c i)) = 0 := by
    intro c hc
    let hc_fun : (Fin (k + 1) → ℝ) → ℝ := fun z => g (Fin.cons (z 0) (fun i => z i.succ + c i))
    have hhc_bd : ∀ z, |hc_fun z| ≤ B_g := fun z => hg_bd _
    have hrat : ∀ v : ℚ, 0 < v → hc_fun (fun _ => (v : ℝ)) = 0 := by
      intro v hv
      have hv_pos : (0 : ℝ) < (v : ℝ) := Rat.cast_pos.mpr hv
      have hbk : ∀ j ∈ Finset.range (k + 1 + 1), diffCoeff (k + 1) (v : ℝ) hc_fun j = 0 := by
        intro j hj
        have hlim : Tendsto (fun n : ℕ =>
            (Nat.choose (k + 1) j : ℝ) * B_g *
              ((2 / (v : ℝ) + 2 / ((n + 1 : ℕ) : ℝ)) ^ j - (2 / (v : ℝ)) ^ j))
            atTop (𝓝 0) := by
          have hinv : Tendsto (fun n : ℕ => 2 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
              tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
            simpa using tendsto_const_nhds.div_atTop h1
          have hadd : Tendsto (fun n : ℕ => (2 / (v : ℝ) + 2 / ((n + 1 : ℕ) : ℝ)) ^ j - (2 / (v : ℝ)) ^ j)
              atTop (𝓝 ((2 / (v : ℝ) + 0) ^ j - (2 / (v : ℝ)) ^ j)) :=
            ((tendsto_const_nhds.add hinv).pow j).sub tendsto_const_nhds
          simp only [add_zero, sub_self] at hadd
          simpa using hadd.const_mul ((Nat.choose (k + 1) j : ℝ) * B_g)
        have hle : ∀ n : ℕ, |diffCoeff (k + 1) (v : ℝ) hc_fun j / (v : ℝ) ^ j| ≤
            (Nat.choose (k + 1) j : ℝ) * B_g *
              ((2 / (v : ℝ) + 2 / ((n + 1 : ℕ) : ℝ)) ^ j - (2 / (v : ℝ)) ^ j) := by
          intro n
          let un : ℚ := (n + 1 : ℕ)
          have hun : (0 : ℚ) < un := by positivity
          have ha0 : threePtCoeff (k + 1) (un : ℝ) (v : ℝ) hc_fun j = 0 := by
            refine threePtCoeff_eq_zero_of_vanishing hν (k + 1) hun hv (fun q hq hq0 => ?_) j hj
            rw [← qpExp_threePt_eq_threePtExp hun hv hq hq0 (k + 1) hc_fun]
            exact hvan_all (QParam.threePt un v q hun hv hq hq0) c hc
          have htv := threePt_tv_remainder_bound (k + 1) (Rat.cast_pos.mpr hun) hv_pos hhc_bd j
          rw [ha0, zero_div, zero_sub, abs_neg] at htv
          simpa [un] using htv
        have habs0 : |diffCoeff (k + 1) (v : ℝ) hc_fun j / (v : ℝ) ^ j| ≤ 0 :=
          ge_of_tendsto' hlim hle
        have hdiv0 : diffCoeff (k + 1) (v : ℝ) hc_fun j / (v : ℝ) ^ j = 0 :=
          abs_nonpos_iff.mp habs0
        exact (div_eq_zero_iff.mp hdiv0).resolve_right (pow_pos hv_pos j).ne'
      rw [← sum_diffCoeff_eq_eval (k + 1) (v : ℝ) hc_fun]
      exact Finset.sum_eq_zero hbk
    intro v hv
    have hcont_v : Continuous (fun w : ℝ => g (Fin.cons w (fun i => w + c i))) := by
      refine hg_cont.comp (continuous_pi fun j => ?_)
      refine Fin.cases continuous_id (fun i => continuous_id.add continuous_const) j
    by_contra hne
    have hopen : IsOpen {w : ℝ | 0 < w ∧ g (Fin.cons w (fun i => w + c i)) ≠ 0} :=
      (isOpen_lt continuous_const continuous_id).inter (isOpen_ne.preimage hcont_v)
    rcases Metric.isOpen_iff.mp hopen v ⟨hv, hne⟩ with ⟨δ, hδ, hball⟩
    obtain ⟨q, hql, hqu⟩ := exists_rat_btwn (show v < v + δ by linarith)
    have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp (lt_trans hv hql)
    have hq_mem : (q : ℝ) ∈ Metric.ball v δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hql)]; linarith
    have hq_ne := (hball hq_mem).2
    have hq_eq : hc_fun (fun _ => (q : ℝ)) = g (Fin.cons (q : ℝ) (fun i => (q : ℝ) + c i)) := rfl
    exact hq_ne (hq_eq ▸ hrat q hq_pos)
  -- Image of (0, ∞) × Ωc under (v, c) ↦ (v, v + c) is a nonempty open set on which g = 0!
  let U : Set (Fin (k + 1) → ℝ) := {z | 0 < z 0 ∧ (fun i : Fin k => z i.succ - z 0) ∈ Ωc}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (hΩ_open.preimage (continuous_pi fun i => (continuous_apply i.succ).sub (continuous_apply 0)))
  rcases hΩ_ne with ⟨c₀, hc₀⟩
  have hU_ne : U.Nonempty := by
    refine ⟨Fin.cons 1 (fun i => 1 + c₀ i), ?_, ?_⟩
    · simp
    · simpa using hc₀
  have hU_zero : ∀ z ∈ U, g z = 0 := by
    intro z hz
    have h := hdiag (fun i => z i.succ - z 0) hz.2 (z 0) hz.1
    have hz_eq : Fin.cons (z 0) (fun i : Fin k => z 0 + (z i.succ - z 0)) = z := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · simp
    rwa [hz_eq] at h
  exact gaussWeightedConv_eq_zero_of_open hσ hB hF₀_meas hF₁_meas hF₀_bd hF₁_bd hU_open hU_ne hU_zero

end

end FrontierRL.StrategicBandits525

end Stage3_Analyticity

-- ============================================================================
-- Stage4_EnvelopeBox
-- ============================================================================

section Stage4_EnvelopeBox

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Filter Set Metric

namespace FrontierRL.StrategicBandits525

-- ============================================================================
-- Section 4A: 1D Gaussian Kernel Derivatives (Orders 0, 1, 2, 3) and Bounds
-- ============================================================================

noncomputable def gaussPDF1 (σ u : ℝ) : ℝ :=
  -(u / σ ^ 2) * gaussPDF σ u

noncomputable def gaussPDF2 (σ u : ℝ) : ℝ :=
  (u ^ 2 / σ ^ 4 - 1 / σ ^ 2) * gaussPDF σ u

noncomputable def gaussPDF3 (σ u : ℝ) : ℝ :=
  (3 * u / σ ^ 4 - u ^ 3 / σ ^ 6) * gaussPDF σ u

lemma hasDerivAt_gaussPDF1 {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    HasDerivAt (gaussPDF σ) (gaussPDF1 σ u) u := by
  simpa only [gaussPDF1] using hasDerivAt_gaussPDF hσ u

lemma hasDerivAt_gaussPDF2 {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    HasDerivAt (gaussPDF1 σ) (gaussPDF2 σ u) u := by
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have h1 : HasDerivAt (fun x : ℝ => -(x / σ ^ 2)) (-(1 / σ ^ 2)) u := by
    simpa using ((hasDerivAt_id u).div_const (σ ^ 2)).neg
  convert h1.mul (hasDerivAt_gaussPDF hσ u) using 1
  simp only [gaussPDF2]; field_simp; ring

lemma hasDerivAt_gaussPDF3 {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    HasDerivAt (gaussPDF2 σ) (gaussPDF3 σ u) u := by
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / σ ^ 4 - 1 / σ ^ 2) (2 * u / σ ^ 4) u := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    simpa using (hsq.div_const (σ ^ 4)).sub_const (1 / σ ^ 2)
  convert h1.mul (hasDerivAt_gaussPDF hσ u) using 1
  simp only [gaussPDF3]; field_simp; ring

@[fun_prop] lemma continuous_gaussPDF1 (σ : ℝ) : Continuous (gaussPDF1 σ) := by
  unfold gaussPDF1; fun_prop

@[fun_prop] lemma continuous_gaussPDF2 (σ : ℝ) : Continuous (gaussPDF2 σ) := by
  unfold gaussPDF2; fun_prop

@[fun_prop] lemma continuous_gaussPDF3 (σ : ℝ) : Continuous (gaussPDF3 σ) := by
  unfold gaussPDF3; fun_prop

lemma pow_le_one_add_pow_four (u : ℝ) :
    |u| ≤ 1 + u ^ 4 ∧ u ^ 2 ≤ 1 + u ^ 4 ∧ |u| ^ 3 ≤ 1 + u ^ 4 := by
  have h0 : 0 ≤ |u| := abs_nonneg u
  have h4 : u ^ 4 = |u| ^ 4 := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (|u| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |u| ^ 4 := by ring
  by_cases h : |u| ≤ 1
  · have h2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith
    have h3 : |u| ^ 3 ≤ 1 := by
      have : |u| ^ 2 ≤ 1 := by nlinarith
      nlinarith
    refine ⟨by linarith [pow_nonneg (sq_nonneg u) 2], by linarith [pow_nonneg (sq_nonneg u) 2],
      by linarith [pow_nonneg (sq_nonneg u) 2]⟩
  · push_neg at h
    have hsq : 1 ≤ |u| ^ 2 := by nlinarith
    have h2 : |u| ^ 2 ≤ |u| ^ 4 := by nlinarith
    have h3 : |u| ^ 3 ≤ |u| ^ 4 := by
      have : 0 ≤ |u| ^ 3 := by positivity
      nlinarith
    have h1 : |u| ≤ |u| ^ 4 := by nlinarith
    rw [h4]
    exact ⟨by linarith, by rw [← sq_abs]; linarith, by linarith⟩

lemma one_add_pow_four_mul_gaussPDF_le {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    (1 + u ^ 4) * gaussPDF σ u ≤
      (1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(u ^ 2) / (4 * σ ^ 2)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have ht : 0 ≤ u ^ 2 / (4 * σ ^ 2) := by positivity
  have hexp_ge : (u ^ 2 / (4 * σ ^ 2)) ^ 2 / 2 ≤ Real.exp (u ^ 2 / (4 * σ ^ 2)) := by
    have hsum := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at hsum
    have hcast : ((2 * 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast] at hsum
    linarith
  have hpoly : 1 + u ^ 4 ≤ (1 + 32 * σ ^ 4) * Real.exp (u ^ 2 / (4 * σ ^ 2)) := by
    have h1 : u ^ 4 = 32 * σ ^ 4 * ((u ^ 2 / (4 * σ ^ 2)) ^ 2 / 2) := by field_simp; ring
    have h2 : 1 ≤ Real.exp (u ^ 2 / (4 * σ ^ 2)) := Real.one_le_exp ht
    nlinarith [pow_pos hσ 4]
  rw [gaussPDF_eq]
  have hsplit : Real.exp (-(u ^ 2) / (2 * σ ^ 2)) =
      Real.exp (-(u ^ 2 / (4 * σ ^ 2))) * Real.exp (-(u ^ 2) / (4 * σ ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hmul := mul_le_mul_of_nonneg_right hpoly
    (show 0 ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
      (Real.exp (-(u ^ 2 / (4 * σ ^ 2))) * Real.exp (-(u ^ 2) / (4 * σ ^ 2))) by positivity)
  calc (1 + u ^ 4) * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        (Real.exp (-(u ^ 2 / (4 * σ ^ 2))) * Real.exp (-(u ^ 2) / (4 * σ ^ 2))))
      ≤ (1 + 32 * σ ^ 4) * Real.exp (u ^ 2 / (4 * σ ^ 2)) *
        ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        (Real.exp (-(u ^ 2 / (4 * σ ^ 2))) * Real.exp (-(u ^ 2) / (4 * σ ^ 2)))) := hmul
    _ = (1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        ((Real.exp (u ^ 2 / (4 * σ ^ 2)) * Real.exp (-(u ^ 2 / (4 * σ ^ 2)))) *
          Real.exp (-(u ^ 2) / (4 * σ ^ 2))) := by ring
    _ = (1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(u ^ 2) / (4 * σ ^ 2)) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

lemma abs_gaussPDF1_le {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    |gaussPDF1 σ u| ≤
      (1 / σ ^ 2) * (1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(u ^ 2) / (4 * σ ^ 2)) := by
  have hg := gaussPDF_nonneg σ u
  rw [gaussPDF1, abs_mul, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hσ), abs_of_nonneg hg]
  calc |u| / σ ^ 2 * gaussPDF σ u = (1 / σ ^ 2) * (|u| * gaussPDF σ u) := by ring
    _ ≤ (1 / σ ^ 2) * ((1 + u ^ 4) * gaussPDF σ u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_one_add_pow_four u).1 hg)
        (by positivity)
    _ ≤ (1 / σ ^ 2) * ((1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(u ^ 2) / (4 * σ ^ 2))) :=
      mul_le_mul_of_nonneg_left (one_add_pow_four_mul_gaussPDF_le hσ u) (by positivity)
    _ = _ := by ring

lemma abs_gaussPDF2_le {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    |gaussPDF2 σ u| ≤
      (1 / σ ^ 4 + 1 / σ ^ 2) * (1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(u ^ 2) / (4 * σ ^ 2)) := by
  have hg := gaussPDF_nonneg σ u
  rw [gaussPDF2, abs_mul, abs_of_nonneg hg]
  have htri : |u ^ 2 / σ ^ 4 - 1 / σ ^ 2| ≤ (1 / σ ^ 4 + 1 / σ ^ 2) * (1 + u ^ 4) := by
    have h1 : |u ^ 2 / σ ^ 4 - 1 / σ ^ 2| ≤ u ^ 2 / σ ^ 4 + 1 / σ ^ 2 := by
      calc |u ^ 2 / σ ^ 4 - 1 / σ ^ 2| ≤ |u ^ 2 / σ ^ 4| + |1 / σ ^ 2| := abs_sub _ _
        _ = u ^ 2 / σ ^ 4 + 1 / σ ^ 2 := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have h2 : u ^ 2 / σ ^ 4 ≤ (1 / σ ^ 4) * (1 + u ^ 4) := by
      calc u ^ 2 / σ ^ 4 = (1 / σ ^ 4) * u ^ 2 := by ring
        _ ≤ (1 / σ ^ 4) * (1 + u ^ 4) :=
          mul_le_mul_of_nonneg_left (pow_le_one_add_pow_four u).2.1 (by positivity)
    have h3 : 1 / σ ^ 2 ≤ (1 / σ ^ 2) * (1 + u ^ 4) :=
      le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (sq_nonneg u) 2])
    linarith
  calc |u ^ 2 / σ ^ 4 - 1 / σ ^ 2| * gaussPDF σ u
      ≤ (1 / σ ^ 4 + 1 / σ ^ 2) * ((1 + u ^ 4) * gaussPDF σ u) := by
        have := mul_le_mul_of_nonneg_right htri hg; linarith
    _ ≤ (1 / σ ^ 4 + 1 / σ ^ 2) * ((1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(u ^ 2) / (4 * σ ^ 2))) :=
      mul_le_mul_of_nonneg_left (one_add_pow_four_mul_gaussPDF_le hσ u) (by positivity)
    _ = _ := by ring

lemma abs_gaussPDF3_le {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    |gaussPDF3 σ u| ≤
      (3 / σ ^ 4 + 1 / σ ^ 6) * (1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(u ^ 2) / (4 * σ ^ 2)) := by
  have hg := gaussPDF_nonneg σ u
  rw [gaussPDF3, abs_mul, abs_of_nonneg hg]
  have htri : |3 * u / σ ^ 4 - u ^ 3 / σ ^ 6| ≤ (3 / σ ^ 4 + 1 / σ ^ 6) * (1 + u ^ 4) := by
    have h1 : |3 * u / σ ^ 4 - u ^ 3 / σ ^ 6| ≤ 3 * |u| / σ ^ 4 + |u| ^ 3 / σ ^ 6 := by
      calc |3 * u / σ ^ 4 - u ^ 3 / σ ^ 6| ≤ |3 * u / σ ^ 4| + |u ^ 3 / σ ^ 6| := abs_sub _ _
        _ = 3 * |u| / σ ^ 4 + |u| ^ 3 / σ ^ 6 := by
          rw [abs_div, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3),
            abs_of_pos (pow_pos hσ 4), abs_of_pos (pow_pos hσ 6), abs_pow]
    have h2 : 3 * |u| / σ ^ 4 ≤ (3 / σ ^ 4) * (1 + u ^ 4) := by
      calc 3 * |u| / σ ^ 4 = (3 / σ ^ 4) * |u| := by ring
        _ ≤ (3 / σ ^ 4) * (1 + u ^ 4) :=
          mul_le_mul_of_nonneg_left (pow_le_one_add_pow_four u).1 (by positivity)
    have h3 : |u| ^ 3 / σ ^ 6 ≤ (1 / σ ^ 6) * (1 + u ^ 4) := by
      calc |u| ^ 3 / σ ^ 6 = (1 / σ ^ 6) * |u| ^ 3 := by ring
        _ ≤ (1 / σ ^ 6) * (1 + u ^ 4) :=
          mul_le_mul_of_nonneg_left (pow_le_one_add_pow_four u).2.2 (by positivity)
    linarith
  calc |3 * u / σ ^ 4 - u ^ 3 / σ ^ 6| * gaussPDF σ u
      ≤ (3 / σ ^ 4 + 1 / σ ^ 6) * ((1 + u ^ 4) * gaussPDF σ u) := by
        have := mul_le_mul_of_nonneg_right htri hg; linarith
    _ ≤ (3 / σ ^ 4 + 1 / σ ^ 6) * ((1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(u ^ 2) / (4 * σ ^ 2))) :=
      mul_le_mul_of_nonneg_left (one_add_pow_four_mul_gaussPDF_le hσ u) (by positivity)
    _ = _ := by ring

lemma exp_neg_sq_div_four_ball_le {σ r₀ r y : ℝ} (hσ : 0 < σ) (hr : r ∈ ball r₀ 1) :
    Real.exp (-((r - y) ^ 2) / (4 * σ ^ 2)) ≤
      Real.exp (1 / (4 * σ ^ 2)) * Real.exp (-((r₀ - y) ^ 2) / (8 * σ ^ 2)) := by
  rw [Metric.mem_ball, Real.dist_eq] at hr
  have hsq : (r₀ - y) ^ 2 ≤ 2 * (r - y) ^ 2 + 2 := by
    have h1 : (r - r₀) ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hr]
    nlinarith [sq_nonneg ((r - y) - (r₀ - r))]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have : -((r - y) ^ 2) / (4 * σ ^ 2) ≤ (2 - (r₀ - y) ^ 2) / (8 * σ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith [show (2 - (r₀ - y) ^ 2) / (8 * σ ^ 2) =
    1 / (4 * σ ^ 2) + -((r₀ - y) ^ 2) / (8 * σ ^ 2) by ring]

lemma integrable_exp_neg_sub_sq_div_eight {σ r₀ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℝ => Real.exp (-((r₀ - y) ^ 2) / (8 * σ ^ 2))) volume := by
  have h := integrable_exp_linear_sub_sq (σ := 2 * σ) (by positivity) 0
  refine (h.comp_sub_left r₀).congr (Eventually.of_forall fun y => ?_)
  simp only [zero_mul, zero_sub]
  congr 1; ring

lemma integrable_gaussPDF_derivs {σ : ℝ} (hσ : 0 < σ) :
    Integrable (gaussPDF σ) volume ∧
    Integrable (gaussPDF1 σ) volume ∧
    Integrable (gaussPDF2 σ) volume ∧
    Integrable (gaussPDF3 σ) volume := by
  have hexp : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / (4 * σ ^ 2))) volume := by
    have h := integrable_exp_linear_sub_sq (σ := Real.sqrt 2 * σ) (by positivity) 0
    refine h.congr (Eventually.of_forall fun u => ?_)
    simp only [zero_mul, zero_sub]
    have hsq : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsq]; congr 1; ring
  refine ⟨integrable_gaussPDF σ, ?_, ?_, ?_⟩
  · refine (hexp.const_mul
        ((1 / σ ^ 2) * (1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹)).mono'
      (continuous_gaussPDF1 σ).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    simpa [Real.norm_eq_abs] using abs_gaussPDF1_le hσ u
  · refine (hexp.const_mul
        ((1 / σ ^ 4 + 1 / σ ^ 2) * (1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹)).mono'
      (continuous_gaussPDF2 σ).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    simpa [Real.norm_eq_abs] using abs_gaussPDF2_le hσ u
  · refine (hexp.const_mul
        ((3 / σ ^ 4 + 1 / σ ^ 6) * (1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹)).mono'
      (continuous_gaussPDF3 σ).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    simpa [Real.norm_eq_abs] using abs_gaussPDF3_le hσ u

noncomputable def gaussConv0 (σ : ℝ) (K : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ y, K y * gaussPDF σ (r - y)

noncomputable def gaussConv1 (σ : ℝ) (K : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ y, K y * gaussPDF1 σ (r - y)

noncomputable def gaussConv2 (σ : ℝ) (K : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ y, K y * gaussPDF2 σ (r - y)

noncomputable def gaussConv3 (σ : ℝ) (K : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ y, K y * gaussPDF3 σ (r - y)

noncomputable def gaussNorm1 (σ : ℝ) : ℝ := ∫ u, |gaussPDF1 σ u|
noncomputable def gaussNorm2 (σ : ℝ) : ℝ := ∫ u, |gaussPDF2 σ u|
noncomputable def gaussNorm3 (σ : ℝ) : ℝ := ∫ u, |gaussPDF3 σ u|

lemma gaussNorm_nonneg (σ : ℝ) :
    0 ≤ gaussNorm1 σ ∧ 0 ≤ gaussNorm2 σ ∧ 0 ≤ gaussNorm3 σ :=
  ⟨integral_nonneg fun _ => abs_nonneg _,
   integral_nonneg fun _ => abs_nonneg _,
   integral_nonneg fun _ => abs_nonneg _⟩

lemma integrable_mul_gaussPDF_shift {σ C : ℝ} (hσ : 0 < σ) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_bd : ∀ y, |K y| ≤ C) (r : ℝ) :
    Integrable (fun y => K y * gaussPDF σ (r - y)) volume ∧
    Integrable (fun y => K y * gaussPDF1 σ (r - y)) volume ∧
    Integrable (fun y => K y * gaussPDF2 σ (r - y)) volume ∧
    Integrable (fun y => K y * gaussPDF3 σ (r - y)) volume := by
  have ⟨i0, i1, i2, i3⟩ := integrable_gaussPDF_derivs hσ
  have mk : ∀ {g : ℝ → ℝ}, Continuous g → Integrable g volume →
      Integrable (fun y => K y * g (r - y)) volume := fun {g} hg hi => by
    refine ((hi.norm.comp_sub_left r).const_mul C).mono'
      (hK_meas.mul (hg.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hK_bd y) (abs_nonneg _)
  exact ⟨mk (continuous_gaussPDF σ) i0, mk (continuous_gaussPDF1 σ) i1,
         mk (continuous_gaussPDF2 σ) i2, mk (continuous_gaussPDF3 σ) i3⟩

lemma abs_gaussConv_le {σ C : ℝ} (hσ : 0 < σ) {K : ℝ → ℝ}
    (hK_bd : ∀ y, |K y| ≤ C) (r : ℝ) :
    |gaussConv0 σ K r| ≤ C ∧
    |gaussConv1 σ K r| ≤ C * gaussNorm1 σ ∧
    |gaussConv2 σ K r| ≤ C * gaussNorm2 σ ∧
    |gaussConv3 σ K r| ≤ C * gaussNorm3 σ := by
  have ⟨i0, i1, i2, i3⟩ := integrable_gaussPDF_derivs hσ
  have bd : ∀ {g : ℝ → ℝ}, Integrable g volume →
      |∫ y, K y * g (r - y)| ≤ C * ∫ u, |g u| := fun {g} hi => by
    calc |∫ y, K y * g (r - y)|
        ≤ ∫ y, |K y * g (r - y)| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y => K y * g (r - y))
      _ ≤ ∫ y, C * |g (r - y)| := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            ((hi.norm.comp_sub_left r).const_mul C) (Eventually.of_forall fun y => ?_)
          dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hK_bd y) (abs_nonneg _)
      _ = C * ∫ y, |g (r - y)| := integral_const_mul _ _
      _ = C * ∫ u, |g u| := by rw [integral_sub_left_eq_self (fun u => |g u|) volume r]
  refine ⟨?_, bd i1, bd i2, bd i3⟩
  have h0 := bd i0
  have hnorm0 : ∫ u, |gaussPDF σ u| = 1 := by
    simp_rw [abs_of_nonneg (gaussPDF_nonneg σ _)]
    exact integral_gaussPDF hσ
  simpa [gaussConv0, hnorm0] using h0

lemma hasDerivAt_gaussConv_aux {σ C A : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A)
    {g g' K : ℝ → ℝ} (hK_bd : ∀ y, |K y| ≤ C)
    (hg_int : ∀ r, Integrable (fun y => K y * g (r - y)) volume)
    (hg'_int : ∀ r, Integrable (fun y => K y * g' (r - y)) volume)
    (hg_der : ∀ u, HasDerivAt g (g' u) u)
    (hg'_bd : ∀ u, |g' u| ≤ A * Real.exp (-(u ^ 2) / (4 * σ ^ 2)))
    (r₀ : ℝ) :
    HasDerivAt (fun r => ∫ y, K y * g (r - y)) (∫ y, K y * g' (r₀ - y)) r₀ := by
  have hC : 0 ≤ C := le_trans (abs_nonneg (K 0)) (hK_bd 0)
  set c := C * (A * Real.exp (1 / (4 * σ ^ 2)))
  have hbd_int : Integrable (fun y => c * Real.exp (-((r₀ - y) ^ 2) / (8 * σ ^ 2))) volume :=
    (integrable_exp_neg_sub_sq_div_eight hσ).const_mul c
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := 1) zero_lt_one
    (F := fun r y => K y * g (r - y)) (F' := fun r y => K y * g' (r - y))
    (Eventually.of_forall fun r => (hg_int r).aestronglyMeasurable)
    (hg_int r₀) (hg'_int r₀).aestronglyMeasurable ?_ hbd_int ?_).2
  · refine Eventually.of_forall fun y r hr => ?_
    simp only [Real.norm_eq_abs, abs_mul]
    have h1 := hg'_bd (r - y)
    have h2 := exp_neg_sq_div_four_ball_le hσ (y := y) hr
    have h3 : |g' (r - y)| ≤ (A * Real.exp (1 / (4 * σ ^ 2))) *
        Real.exp (-((r₀ - y) ^ 2) / (8 * σ ^ 2)) := by
      calc |g' (r - y)| ≤ A * Real.exp (-((r - y) ^ 2) / (4 * σ ^ 2)) := h1
        _ ≤ A * (Real.exp (1 / (4 * σ ^ 2)) * Real.exp (-((r₀ - y) ^ 2) / (8 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left h2 hA
        _ = _ := by ring
    calc |K y| * |g' (r - y)|
        ≤ C * |g' (r - y)| := mul_le_mul_of_nonneg_right (hK_bd y) (abs_nonneg _)
      _ ≤ C * ((A * Real.exp (1 / (4 * σ ^ 2))) * Real.exp (-((r₀ - y) ^ 2) / (8 * σ ^ 2))) :=
        mul_le_mul_of_nonneg_left h3 hC
      _ = c * Real.exp (-((r₀ - y) ^ 2) / (8 * σ ^ 2)) := by ring
  · refine Eventually.of_forall fun y r _ => ?_
    have hsub : HasDerivAt (fun x : ℝ => x - y) 1 r := (hasDerivAt_id r).sub_const y
    simpa [mul_one] using ((hg_der (r - y)).comp r hsub).const_mul (K y)

lemma hasDerivAt_gaussConv0 {σ C : ℝ} (hσ : 0 < σ) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_bd : ∀ y, |K y| ≤ C) (r₀ : ℝ) :
    HasDerivAt (gaussConv0 σ K) (gaussConv1 σ K r₀) r₀ :=
  hasDerivAt_gaussConv_aux hσ (by positivity) hK_bd
    (fun r => (integrable_mul_gaussPDF_shift hσ hK_meas hK_bd r).1)
    (fun r => (integrable_mul_gaussPDF_shift hσ hK_meas hK_bd r).2.1)
    (hasDerivAt_gaussPDF1 hσ) (abs_gaussPDF1_le hσ) r₀

lemma hasDerivAt_gaussConv1 {σ C : ℝ} (hσ : 0 < σ) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_bd : ∀ y, |K y| ≤ C) (r₀ : ℝ) :
    HasDerivAt (gaussConv1 σ K) (gaussConv2 σ K r₀) r₀ :=
  hasDerivAt_gaussConv_aux hσ (by positivity) hK_bd
    (fun r => (integrable_mul_gaussPDF_shift hσ hK_meas hK_bd r).2.1)
    (fun r => (integrable_mul_gaussPDF_shift hσ hK_meas hK_bd r).2.2.1)
    (hasDerivAt_gaussPDF2 hσ) (abs_gaussPDF2_le hσ) r₀

lemma hasDerivAt_gaussConv2 {σ C : ℝ} (hσ : 0 < σ) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_bd : ∀ y, |K y| ≤ C) (r₀ : ℝ) :
    HasDerivAt (gaussConv2 σ K) (gaussConv3 σ K r₀) r₀ :=
  hasDerivAt_gaussConv_aux hσ (by positivity) hK_bd
    (fun r => (integrable_mul_gaussPDF_shift hσ hK_meas hK_bd r).2.2.1)
    (fun r => (integrable_mul_gaussPDF_shift hσ hK_meas hK_bd r).2.2.2)
    (hasDerivAt_gaussPDF3 hσ) (abs_gaussPDF3_le hσ) r₀

lemma continuous_gaussConv3 {σ C : ℝ} (hσ : 0 < σ) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_bd : ∀ y, |K y| ≤ C) :
    Continuous (gaussConv3 σ K) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg (K 0)) (hK_bd 0)
  rw [continuous_iff_continuousAt]
  intro r₀
  set c := C * ((3 / σ ^ 4 + 1 / σ ^ 6) * (1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
    Real.exp (1 / (4 * σ ^ 2)))
  have hbd_int : Integrable (fun y => c * Real.exp (-((r₀ - y) ^ 2) / (8 * σ ^ 2))) volume :=
    (integrable_exp_neg_sub_sq_div_eight hσ).const_mul c
  refine continuousAt_of_dominated (bound := fun y => c * Real.exp (-((r₀ - y) ^ 2) / (8 * σ ^ 2)))
    (Eventually.of_forall fun r =>
      (integrable_mul_gaussPDF_shift hσ hK_meas hK_bd r).2.2.2.aestronglyMeasurable)
    ?_ hbd_int ?_
  · filter_upwards [ball_mem_nhds r₀ zero_lt_one] with r hr
    refine Eventually.of_forall fun y => ?_
    simp only [Real.norm_eq_abs, abs_mul]
    have h1 := abs_gaussPDF3_le hσ (r - y)
    have h2 := exp_neg_sq_div_four_ball_le hσ (y := y) hr
    have hc0 : 0 ≤ (3 / σ ^ 4 + 1 / σ ^ 6) * (1 + 32 * σ ^ 4) *
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by positivity
    calc |K y| * |gaussPDF3 σ (r - y)|
        ≤ C * ((3 / σ ^ 4 + 1 / σ ^ 6) * (1 + 32 * σ ^ 4) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
            (Real.exp (1 / (4 * σ ^ 2)) * Real.exp (-((r₀ - y) ^ 2) / (8 * σ ^ 2)))) :=
          mul_le_mul (hK_bd y) (h1.trans (mul_le_mul_of_nonneg_left h2 hc0)) (abs_nonneg _) hC
      _ = c * Real.exp (-((r₀ - y) ^ 2) / (8 * σ ^ 2)) := by ring
  · refine Eventually.of_forall fun y => ?_
    exact (continuous_const.mul
      ((continuous_gaussPDF3 σ).comp (continuous_id.sub continuous_const))).continuousAt

-- ============================================================================
-- Section 4B: 1D Taylor Bounds (Orders 1 and 2, Right and Left)
-- ============================================================================

lemma intervalIntegrable_comp_neg {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => f (-x)) volume (-b) (-a) := by
  simpa [neg_one_mul, div_neg, div_one] using (hf.comp_mul_left (c := (-1 : ℝ))).symm

lemma taylor1_bound_right {f f' f'' : ℝ → ℝ} {a b M2 : ℝ} (hab : a ≤ b)
    (hf1 : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf2 : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf''_int : IntervalIntegrable f'' volume a b)
    (hf''_bd : ∀ x ∈ Icc a b, |f'' x| ≤ M2) :
    |f b - f a - (b - a) * f' a| ≤ (M2 / 2) * (b - a) ^ 2 := by
  have hf'_cont : ContinuousOn f' (Icc a b) := fun x hx =>
    (hf2 x hx).continuousAt.continuousWithinAt
  have hf'_int : IntervalIntegrable f' volume a b :=
    hf'_cont.intervalIntegrable_of_Icc hab
  have hftc1 : ∫ t in a..b, f' t = f b - f a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hf'_int
    intro x hx; rw [uIcc_of_le hab] at hx; exact hf1 x hx
  have hdiff : f b - f a - (b - a) * f' a = ∫ t in a..b, (f' t - f' a) := by
    rw [intervalIntegral.integral_sub hf'_int intervalIntegrable_const, hftc1,
      intervalIntegral.integral_const, smul_eq_mul]
  have hinner : ∀ t ∈ Icc a b, |f' t - f' a| ≤ M2 * (t - a) := by
    intro t ht
    have hsub_int : IntervalIntegrable f'' volume a t :=
      hf''_int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
    have hftc2 : ∫ s in a..t, f'' s = f' t - f' a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hsub_int
      intro s hs; rw [uIcc_of_le ht.1] at hs
      exact hf2 s ⟨hs.1, hs.2.trans ht.2⟩
    rw [← hftc2]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t) (C := M2)
      (f := f'') fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        simpa [Real.norm_eq_abs] using hf''_bd s ⟨hs.1.le, hs.2.trans ht.2⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] using hle
  rw [hdiff]
  have hle_int : |∫ t in a..b, (f' t - f' a)| ≤ ∫ t in a..b, M2 * (t - a) := by
    calc |∫ t in a..b, (f' t - f' a)|
        ≤ ∫ t in a..b, |f' t - f' a| := by
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := fun t => f' t - f' a) hab
      _ ≤ ∫ t in a..b, M2 * (t - a) := by
          refine intervalIntegral.integral_mono_on hab
            (hf'_int.sub intervalIntegrable_const).norm
            ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
            fun t ht => hinner t ht
  have heval : ∫ t in a..b, M2 * (t - a) = (M2 / 2) * (b - a) ^ 2 := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun x : ℝ => (M2 / 2) * (x - a) ^ 2) (M2 * (t - a)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (x - a) ^ 2) (2 * (t - a)) t := by
        simpa using ((hasDerivAt_id t).sub_const a).pow 2
      convert h1.const_mul (M2 / 2) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
    ring
  linarith

lemma taylor1_bound_left {f f' f'' : ℝ → ℝ} {a b M2 : ℝ} (hab : a ≤ b)
    (hf1 : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf2 : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf''_int : IntervalIntegrable f'' volume a b)
    (hf''_bd : ∀ x ∈ Icc a b, |f'' x| ≤ M2) :
    |f a - f b - (a - b) * f' b| ≤ (M2 / 2) * (b - a) ^ 2 := by
  have h := taylor1_bound_right (f := fun t => f (-t)) (f' := fun t => -f' (-t))
    (f'' := fun t => f'' (-t)) (a := -b) (b := -a) (M2 := M2) (by linarith)
    (fun x hx => by
      have hx' : -x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simpa using (hf1 (-x) hx').comp x (hasDerivAt_neg x))
    (fun x hx => by
      have hx' : -x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simpa using ((hf2 (-x) hx').comp x (hasDerivAt_neg x)).neg)
    (intervalIntegrable_comp_neg hf''_int)
    (fun x hx => hf''_bd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  simp only [neg_neg] at h
  convert h using 1
  · congr 1; ring
  · ring

lemma taylor2_bound_right {f f' f'' f''' : ℝ → ℝ} {a b M3 : ℝ} (hab : a ≤ b)
    (hf1 : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf2 : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf3 : ∀ x ∈ Icc a b, HasDerivAt f'' (f''' x) x)
    (hf'''_int : IntervalIntegrable f''' volume a b)
    (hf'''_bd : ∀ x ∈ Icc a b, |f''' x| ≤ M3) :
    |f b - f a - (b - a) * f' a - ((b - a) ^ 2 / 2) * f'' a| ≤ (M3 / 6) * (b - a) ^ 3 := by
  have hf'_cont : ContinuousOn f' (Icc a b) := fun x hx =>
    (hf2 x hx).continuousAt.continuousWithinAt
  have hf'_int : IntervalIntegrable f' volume a b :=
    hf'_cont.intervalIntegrable_of_Icc hab
  have hlin_int : IntervalIntegrable (fun t : ℝ => f' a + (t - a) * f'' a) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hftc1 : ∫ t in a..b, f' t = f b - f a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hf'_int
    intro x hx; rw [uIcc_of_le hab] at hx; exact hf1 x hx
  have hlin : ∫ t in a..b, (f' a + (t - a) * f'' a) =
      (b - a) * f' a + ((b - a) ^ 2 / 2) * f'' a := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun x : ℝ => (x - a) * f' a + ((x - a) ^ 2 / 2) * f'' a)
          (f' a + (t - a) * f'' a) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (x - a) * f' a) (f' a) t := by
        simpa using ((hasDerivAt_id t).sub_const a).mul_const (f' a)
      have h2 : HasDerivAt (fun x : ℝ => ((x - a) ^ 2 / 2) * f'' a) ((t - a) * f'' a) t := by
        have hsq : HasDerivAt (fun x : ℝ => (x - a) ^ 2) (2 * (t - a)) t := by
          simpa using ((hasDerivAt_id t).sub_const a).pow 2
        convert (hsq.div_const 2).mul_const (f'' a) using 1; ring
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlin_int]
    ring
  have hdiff : f b - f a - (b - a) * f' a - ((b - a) ^ 2 / 2) * f'' a =
      ∫ t in a..b, (f' t - (f' a + (t - a) * f'' a)) := by
    rw [intervalIntegral.integral_sub hf'_int hlin_int, hftc1, hlin]; ring
  have hinner : ∀ t ∈ Icc a b, |f' t - (f' a + (t - a) * f'' a)| ≤ (M3 / 2) * (t - a) ^ 2 := by
    intro t ht
    have hsub : IntervalIntegrable f''' volume a t :=
      hf'''_int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
    have h := taylor1_bound_right (f := f') (f' := f'') (f'' := f''') ht.1
      (fun s hs => hf2 s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hf3 s ⟨hs.1, hs.2.trans ht.2⟩)
      hsub (fun s hs => hf'''_bd s ⟨hs.1, hs.2.trans ht.2⟩)
    simpa [sub_sub] using h
  rw [hdiff]
  have hle_int : |∫ t in a..b, (f' t - (f' a + (t - a) * f'' a))| ≤
      ∫ t in a..b, (M3 / 2) * (t - a) ^ 2 := by
    calc |∫ t in a..b, (f' t - (f' a + (t - a) * f'' a))|
        ≤ ∫ t in a..b, |f' t - (f' a + (t - a) * f'' a)| := by
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun t => f' t - (f' a + (t - a) * f'' a)) hab
      _ ≤ ∫ t in a..b, (M3 / 2) * (t - a) ^ 2 := by
          refine intervalIntegral.integral_mono_on hab (hf'_int.sub hlin_int).norm
            (Continuous.intervalIntegrable (by fun_prop) a b) fun t ht => hinner t ht
  have heval : ∫ t in a..b, (M3 / 2) * (t - a) ^ 2 = (M3 / 6) * (b - a) ^ 3 := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun x : ℝ => (M3 / 6) * (x - a) ^ 3) ((M3 / 2) * (t - a) ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (x - a) ^ 3) (3 * (t - a) ^ 2) t := by
        simpa using ((hasDerivAt_id t).sub_const a).pow 3
      convert h1.const_mul (M3 / 6) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) a b)]
    ring
  linarith

lemma taylor2_bound_left {f f' f'' f''' : ℝ → ℝ} {a b M3 : ℝ} (hab : a ≤ b)
    (hf1 : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf2 : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf3 : ∀ x ∈ Icc a b, HasDerivAt f'' (f''' x) x)
    (hf'''_int : IntervalIntegrable f''' volume a b)
    (hf'''_bd : ∀ x ∈ Icc a b, |f''' x| ≤ M3) :
    |f a - f b - (a - b) * f' b - ((b - a) ^ 2 / 2) * f'' b| ≤ (M3 / 6) * (b - a) ^ 3 := by
  have h := taylor2_bound_right (f := fun t => f (-t)) (f' := fun t => -f' (-t))
    (f'' := fun t => f'' (-t)) (f''' := fun t => -f''' (-t))
    (a := -b) (b := -a) (M3 := M3) (by linarith)
    (fun x hx => by
      have hx' : -x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simpa using (hf1 (-x) hx').comp x (hasDerivAt_neg x))
    (fun x hx => by
      have hx' : -x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simpa using ((hf2 (-x) hx').comp x (hasDerivAt_neg x)).neg)
    (fun x hx => by
      have hx' : -x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simpa using (hf3 (-x) hx').comp x (hasDerivAt_neg x))
    (intervalIntegrable_comp_neg hf'''_int).neg
    (fun x hx => by
      rw [abs_neg]; exact hf'''_bd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  simp only [neg_neg] at h
  convert h using 1
  · congr 1; ring
  · ring

-- ============================================================================
-- Section 4C: Right-Lebesgue Point Helper, Step B Envelope, Step C Monotonicity
-- ============================================================================

lemma locallyIntegrable_of_bounded {f : ℝ → ℝ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bd : ∀ x, |f x| ≤ M) :
    LocallyIntegrable f volume := by
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  have hfin : volume (ball x 1) < ∞ := measure_ball_lt_top
  refine (integrableOn_const hfin.ne (C := M)).mono' hf_meas.restrict
    (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hf_bd y)

lemma intervalIntegrable_of_bounded {f : ℝ → ℝ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bd : ∀ x, |f x| ≤ M) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  constructor
  · exact (integrableOn_const (by simp : volume (Ioc a b) ≠ ∞) (C := M)).mono'
      hf_meas.restrict (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hf_bd y)
  · exact (integrableOn_const (by simp : volume (Ioc b a) ≠ ∞) (C := M)).mono'
      hf_meas.restrict (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hf_bd y)

lemma ae_right_lebesgue_point {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun h : ℝ => h⁻¹ * ∫ u in x..(x + h), f u) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average_norm_sub hf]
    with x hx
  have h0 : Tendsto (fun h : ℝ => 2 * ⨍ u in closedBall x h, ‖f u - f x‖ ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
    have := (hx.comp (Besicovitch.tendsto_filterAt (volume : Measure ℝ) x)).const_mul 2
    simpa [mul_zero] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hint_ball : IntegrableOn (fun u => |f u - f x|) (closedBall x h) volume := by
    have h1 := (hf.integrableOn_isCompact (isCompact_closedBall x h)).sub
      (integrableOn_const (measure_closedBall_lt_top.ne) (C := f x))
    exact h1.norm
  have hsub : Ioc x (x + h) ⊆ closedBall x h := by
    rw [Real.closedBall_eq_Icc]
    exact fun u hu => ⟨by linarith [hu.1], hu.2⟩
  have hfi : IntervalIntegrable f volume x (x + h) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (hf.integrableOn_isCompact (isCompact_closedBall x h)).mono_set hsub
  have hle1 : ‖h⁻¹ * (∫ u in x..(x + h), f u) - f x‖ ≤
      h⁻¹ * ∫ u in Ioc x (x + h), |f u - f x| := by
    have hconst : f x = h⁻¹ * ∫ _u in x..(x + h), f x := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
      field_simp [hh.ne']
    have hdiff : h⁻¹ * (∫ u in x..(x + h), f u) - f x =
        h⁻¹ * ∫ u in x..(x + h), (f u - f x) := by
      rw [intervalIntegral.integral_sub hfi intervalIntegrable_const, mul_sub, ← hconst]
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hh),
      intervalIntegral.integral_of_le (by linarith : x ≤ x + h)]
    gcongr
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict (Ioc x (x + h))) (fun u => f u - f x)
  have hle2 : ∫ u in Ioc x (x + h), |f u - f x| ≤ ∫ u in closedBall x h, |f u - f x| :=
    setIntegral_mono_set hint_ball (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hsub)
  have havg : 2 * ⨍ u in closedBall x h, ‖f u - f x‖ ∂volume =
      h⁻¹ * ∫ u in closedBall x h, |f u - f x| := by
    simp only [setAverage_eq, smul_eq_mul, Real.volume_closedBall, measureReal_def,
      Real.norm_eq_abs]
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * h)]
    field_simp [hh.ne']
  rw [havg]
  exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (inv_pos.mpr hh).le)

lemma integral_shift_diff_eq {f : ℝ → ℝ} {α β h : ℝ}
    (hf_int : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ x in α..β, (f (x + h) - f x)) =
      (∫ u in β..(β + h), f u) - (∫ u in α..(α + h), f u) := by
  have h1 : IntervalIntegrable (fun x => f (x + h)) volume α β := by
    simpa [add_sub_cancel_right] using (hf_int (α + h) (β + h)).comp_add_right h
  rw [intervalIntegral.integral_sub h1 (hf_int α β)]
  have hshift : ∫ x in α..β, f (x + h) = ∫ u in (α + h)..(β + h), f u := by
    simp [intervalIntegral.integral_comp_add_right]
  rw [hshift]
  have ha1 := intervalIntegral.integral_add_adjacent_intervals (hf_int α (α + h))
    (hf_int (α + h) (β + h))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals (hf_int α β)
    (hf_int β (β + h))
  linarith

lemma integral_shift_sub_le {f : ℝ → ℝ} {α β h M : ℝ} (hh : 0 ≤ h)
    (hf_int : ∀ a b, IntervalIntegrable f volume a b) (hf_bd : ∀ x, |f x| ≤ M) :
    |(∫ x in α..β, f (x + h)) - (∫ x in α..β, f x)| ≤ 2 * M * h := by
  have h1 : IntervalIntegrable (fun x => f (x + h)) volume α β := by
    simpa [add_sub_cancel_right] using (hf_int (α + h) (β + h)).comp_add_right h
  rw [← intervalIntegral.integral_sub h1 (hf_int α β), integral_shift_diff_eq hf_int]
  have b1 : |∫ u in β..(β + h), f u| ≤ M * h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := β) (b := β + h) (C := M)
      (f := f) fun u _ => by simpa [Real.norm_eq_abs] using hf_bd u
    simpa [Real.norm_eq_abs, abs_of_nonneg hh] using this
  have b2 : |∫ u in α..(α + h), f u| ≤ M * h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := α + h) (C := M)
      (f := f) fun u _ => by simpa [Real.norm_eq_abs] using hf_bd u
    simpa [Real.norm_eq_abs, abs_of_nonneg hh] using this
  linarith [abs_sub (∫ u in β..(β + h), f u) (∫ u in α..(α + h), f u)]

lemma tendsto_integral_shift {f : ℝ → ℝ} {α β M : ℝ} (hM : 0 ≤ M)
    (hf_int : ∀ a b, IntervalIntegrable f volume a b) (hf_bd : ∀ x, |f x| ≤ M) :
    Tendsto (fun h : ℝ => ∫ x in α..β, f (x + h)) (𝓝[>] 0) (𝓝 (∫ x in α..β, f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < ε / (2 * M + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with h ⟨hh0, hhe⟩
  rw [Real.dist_eq]
  have hle := integral_shift_sub_le (α := α) (β := β) hh0.le hf_int hf_bd
  have h1 : 2 * M * h < ε := by
    have h2 : (2 * M + 1) * h < ε := by
      have := mul_lt_mul_of_pos_left hhe (show 0 < 2 * M + 1 by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    nlinarith
  linarith

lemma ae_both_mem_of_full_measure {a b α β h : ℝ} {A : Set ℝ}
    (haα : a < α) (hβh : β + h < b) (hh : 0 < h)
    (hA : volume (Ioo a b \ A) = 0) :
    ∀ᵐ x ∂volume, x ∈ Ioc α β → x ∈ A ∧ x + h ∈ A := by
  have h1 : volume (Ioc α β \ A) = 0 :=
    measure_mono_null (by
      rintro x ⟨⟨hx1, hx2⟩, hxn⟩
      exact ⟨⟨lt_trans haα hx1, lt_trans (lt_of_le_of_lt hx2 (by linarith)) hβh⟩, hxn⟩) hA
  have h2 : volume (Ioc α β \ (fun x => x + h) ⁻¹' A) = 0 := by
    have hsub : Ioc α β \ (fun x => x + h) ⁻¹' A ⊆ (fun x => x + h) ⁻¹' (Ioo a b \ A) := by
      rintro x ⟨⟨hx1, hx2⟩, hxn⟩
      exact ⟨⟨by linarith, by linarith⟩, hxn⟩
    have hmp : volume ((fun x => x + h) ⁻¹' (Ioo a b \ A)) = volume (Ioo a b \ A) :=
      (measurePreserving_add_right (volume : Measure ℝ) h).measure_preimage_emb
        (measurableEmbedding_addRight h) _
    exact measure_mono_null hsub (by rwa [hmp])
  have h3 : volume ((Ioc α β \ A) ∪ (Ioc α β \ (fun x => x + h) ⁻¹' A)) = 0 :=
    measure_union_null h1 h2
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h3
  simp only [mem_setOf_eq, Classical.not_imp] at hx
  rcases hx with ⟨hxI, hnot⟩
  by_cases hxa : x ∈ A
  · exact Or.inr ⟨hxI, fun hxh => hnot ⟨hxa, hxh⟩⟩
  · exact Or.inl ⟨hxI, hxa⟩

-- Step B: Envelope theorem from IC (`F x_report x_true ≤ F x_true x_true`), no Rademacher!
lemma envelope_of_sandwich {a b M0 M1 M2 : ℝ} (hM1 : 0 ≤ M1)
    {F F1 F2 : ℝ → ℝ → ℝ} {A : Set ℝ}
    (hA : volume (Ioo a b \ A) = 0)
    (hV_meas : AEStronglyMeasurable (fun x => F x x) volume)
    (hg_meas : AEStronglyMeasurable (fun x => F1 x x) volume)
    (hV_bd : ∀ x, |F x x| ≤ M0)
    (hg_bd : ∀ x, |F1 x x| ≤ M1)
    (hF1 : ∀ x ∈ Ioo a b, ∀ r, HasDerivAt (F x) (F1 x r) r)
    (hF2 : ∀ x ∈ Ioo a b, ∀ r, HasDerivAt (F1 x) (F2 x r) r)
    (hF2_cont : ∀ x ∈ Ioo a b, Continuous (F2 x))
    (hF2_bd : ∀ x ∈ Ioo a b, ∀ r, |F2 x r| ≤ M2)
    (hIC : ∀ x' ∈ A, ∀ x ∈ A, F x' x ≤ F x x) :
    ∃ L ⊆ Ioo a b, volume (Ioo a b \ L) = 0 ∧
      ∀ α ∈ L, ∀ β ∈ L, α < β → F β β - F α α = ∫ x in α..β, F1 x x := by
  have hV_loc := locallyIntegrable_of_bounded hV_meas hV_bd
  let L := {x ∈ Ioo a b |
    Tendsto (fun h : ℝ => h⁻¹ * ∫ u in x..(x + h), F u u) (𝓝[>] 0) (𝓝 (F x x))}
  refine ⟨L, fun _ hx => hx.1, ?_, ?_⟩
  · have hleb := ae_right_lebesgue_point hV_loc
    rw [ae_iff] at hleb
    exact measure_mono_null (fun x hx => by
      simp only [L, mem_diff, mem_setOf_eq] at hx
      exact fun h => hx.2 ⟨hx.1, h⟩) hleb
  · intro α hα β hβ hαβ
    have hV_int : ∀ c d, IntervalIntegrable (fun x => F x x) volume c d :=
      intervalIntegrable_of_bounded hV_meas hV_bd
    have hg_int : ∀ c d, IntervalIntegrable (fun x => F1 x x) volume c d :=
      intervalIntegrable_of_bounded hg_meas hg_bd
    have h_ineq : ∀ h : ℝ, 0 < h → β + h < b →
        (∫ x in α..β, F1 x x) - (M2 / 2) * (β - α) * h ≤
          h⁻¹ * (∫ u in β..(β + h), F u u) - h⁻¹ * (∫ u in α..(α + h), F u u) ∧
        h⁻¹ * (∫ u in β..(β + h), F u u) - h⁻¹ * (∫ u in α..(α + h), F u u) ≤
          (∫ x in α..β, F1 (x + h) (x + h)) + (M2 / 2) * (β - α) * h := by
      intro h hh hβh
      have hae := ae_both_mem_of_full_measure hα.1.1 hβh hh hA
      have hpwise : ∀ᵐ x ∂volume, x ∈ Ioc α β →
          h * F1 x x - (M2 / 2) * h ^ 2 ≤ F (x + h) (x + h) - F x x ∧
          F (x + h) (x + h) - F x x ≤ h * F1 (x + h) (x + h) + (M2 / 2) * h ^ 2 := by
        filter_upwards [hae] with x hx hxI
        rcases hx hxI with ⟨hxA, hxhA⟩
        have hxIoo : x ∈ Ioo a b :=
          ⟨lt_trans hα.1.1 hxI.1, lt_trans (lt_of_le_of_lt hxI.2 (by linarith)) hβh⟩
        have hxhIoo : x + h ∈ Ioo a b := ⟨by linarith [hxIoo.1], by linarith [hxI.2]⟩
        have ht1 := taylor1_bound_right (a := x) (b := x + h) (by linarith)
          (fun r _ => hF1 x hxIoo r) (fun r _ => hF2 x hxIoo r)
          ((hF2_cont x hxIoo).intervalIntegrable _ _) (fun r _ => hF2_bd x hxIoo r)
        have ht2 := taylor1_bound_left (a := x) (b := x + h) (by linarith)
          (fun r _ => hF1 (x + h) hxhIoo r) (fun r _ => hF2 (x + h) hxhIoo r)
          ((hF2_cont (x + h) hxhIoo).intervalIntegrable _ _) (fun r _ => hF2_bd (x + h) hxhIoo r)
        have hs1 : F x (x + h) ≤ F (x + h) (x + h) := hIC x hxA (x + h) hxhA
        have hs2 : F (x + h) x ≤ F x x := hIC (x + h) hxhA x hxA
        simp only [add_sub_cancel_left] at ht1
        have ht2' : |F (x + h) x - F (x + h) (x + h) + h * F1 (x + h) (x + h)| ≤
            (M2 / 2) * h ^ 2 := by
          convert ht2 using 1
          · congr 1; ring
          · ring
        have habs1 := abs_le.mp ht1
        have habs2 := abs_le.mp ht2'
        constructor <;> linarith
      have hVh : IntervalIntegrable (fun x => F (x + h) (x + h)) volume α β := by
        simpa [add_sub_cancel_right] using (hV_int (α + h) (β + h)).comp_add_right h
      have hgh : IntervalIntegrable (fun x => F1 (x + h) (x + h)) volume α β := by
        simpa [add_sub_cancel_right] using (hg_int (α + h) (β + h)).comp_add_right h
      have hi_l : IntervalIntegrable (fun x => h * F1 x x - (M2 / 2) * h ^ 2) volume α β :=
        ((hg_int α β).const_mul h).sub intervalIntegrable_const
      have hi_m : IntervalIntegrable (fun x => F (x + h) (x + h) - F x x) volume α β :=
        hVh.sub (hV_int α β)
      have hi_r : IntervalIntegrable (fun x => h * F1 (x + h) (x + h) + (M2 / 2) * h ^ 2)
          volume α β :=
        (hgh.const_mul h).add intervalIntegrable_const
      have hint_l : ∫ x in α..β, (h * F1 x x - (M2 / 2) * h ^ 2) ≤
          ∫ x in α..β, (F (x + h) (x + h) - F x x) := by
        rw [intervalIntegral.integral_of_le hαβ.le, intervalIntegral.integral_of_le hαβ.le]
        exact integral_mono_ae hi_l.1 hi_m.1
          ((ae_restrict_iff' measurableSet_Ioc).mpr (hpwise.mono fun x hx hxI => (hx hxI).1))
      have hint_r : ∫ x in α..β, (F (x + h) (x + h) - F x x) ≤
          ∫ x in α..β, (h * F1 (x + h) (x + h) + (M2 / 2) * h ^ 2) := by
        rw [intervalIntegral.integral_of_le hαβ.le, intervalIntegral.integral_of_le hαβ.le]
        exact integral_mono_ae hi_m.1 hi_r.1
          ((ae_restrict_iff' measurableSet_Ioc).mpr (hpwise.mono fun x hx hxI => (hx hxI).2))
      have heval_l : ∫ x in α..β, (h * F1 x x - (M2 / 2) * h ^ 2) =
          h * (∫ x in α..β, F1 x x) - (β - α) * ((M2 / 2) * h ^ 2) := by
        rw [intervalIntegral.integral_sub ((hg_int α β).const_mul h) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      have heval_r : ∫ x in α..β, (h * F1 (x + h) (x + h) + (M2 / 2) * h ^ 2) =
          h * (∫ x in α..β, F1 (x + h) (x + h)) + (β - α) * ((M2 / 2) * h ^ 2) := by
        rw [intervalIntegral.integral_add (hgh.const_mul h) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      have heval_m : ∫ x in α..β, (F (x + h) (x + h) - F x x) =
          (∫ u in β..(β + h), F u u) - (∫ u in α..(α + h), F u u) :=
        integral_shift_diff_eq hV_int
      rw [heval_l, heval_m] at hint_l
      rw [heval_m, heval_r] at hint_r
      have hinv : 0 < h⁻¹ := inv_pos.mpr hh
      have hne : h ≠ 0 := hh.ne'
      have hl' := mul_le_mul_of_nonneg_left hint_l hinv.le
      have hr' := mul_le_mul_of_nonneg_left hint_r hinv.le
      constructor
      · calc (∫ x in α..β, F1 x x) - (M2 / 2) * (β - α) * h
            = h⁻¹ * (h * (∫ x in α..β, F1 x x) - (β - α) * ((M2 / 2) * h ^ 2)) := by
              field_simp
          _ ≤ h⁻¹ * ((∫ u in β..(β + h), F u u) - (∫ u in α..(α + h), F u u)) := hl'
          _ = h⁻¹ * (∫ u in β..(β + h), F u u) - h⁻¹ * (∫ u in α..(α + h), F u u) := by ring
      · calc h⁻¹ * (∫ u in β..(β + h), F u u) - h⁻¹ * (∫ u in α..(α + h), F u u)
            = h⁻¹ * ((∫ u in β..(β + h), F u u) - (∫ u in α..(α + h), F u u)) := by ring
          _ ≤ h⁻¹ * (h * (∫ x in α..β, F1 (x + h) (x + h)) + (β - α) * ((M2 / 2) * h ^ 2)) := hr'
          _ = (∫ x in α..β, F1 (x + h) (x + h)) + (M2 / 2) * (β - α) * h := by
              field_simp
    have hmid : Tendsto
        (fun h : ℝ => h⁻¹ * (∫ u in β..(β + h), F u u) - h⁻¹ * (∫ u in α..(α + h), F u u))
        (𝓝[>] 0) (𝓝 (F β β - F α α)) := hβ.2.sub hα.2
    have hlin0 : Tendsto (fun h : ℝ => (M2 / 2) * (β - α) * h) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : ℝ => (M2 / 2) * (β - α) * h) (𝓝 0) (𝓝 ((M2 / 2) * (β - α) * 0)) :=
        (continuous_const.mul continuous_id).tendsto (0 : ℝ)
      simpa using h1.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hlhs : Tendsto (fun h : ℝ => (∫ x in α..β, F1 x x) - (M2 / 2) * (β - α) * h)
        (𝓝[>] 0) (𝓝 (∫ x in α..β, F1 x x)) := by
      simpa using tendsto_const_nhds.sub hlin0
    have hrhs : Tendsto (fun h : ℝ => (∫ x in α..β, F1 (x + h) (x + h)) + (M2 / 2) * (β - α) * h)
        (𝓝[>] 0) (𝓝 (∫ x in α..β, F1 x x)) := by
      simpa using (tendsto_integral_shift (α := α) (β := β) hM1 hg_int hg_bd).add hlin0
    have hge : ∫ x in α..β, F1 x x ≤ F β β - F α α := by
      refine le_of_tendsto_of_tendsto hlhs hmid ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hβ.1.2)] with h ⟨hh0, hhb⟩
      exact (h_ineq h hh0 (by linarith)).1
    have hle : F β β - F α α ≤ ∫ x in α..β, F1 x x := by
      refine le_of_tendsto_of_tendsto hmid hrhs ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hβ.1.2)] with h ⟨hh0, hhb⟩
      exact (h_ineq h hh0 (by linarith)).2
    linarith

-- Step C: Monotonicity limit from IC (`F x_report x_true ≤ F x_true x_true`)
lemma monotonicity_limit {a b M1 M2 M3 : ℝ} (hM2 : 0 ≤ M2)
    {F F1 F2 F3 : ℝ → ℝ → ℝ} {A : Set ℝ}
    (hA : volume (Ioo a b \ A) = 0)
    (hg_meas : AEStronglyMeasurable (fun x => F1 x x) volume)
    (hq_meas : AEStronglyMeasurable (fun x => F2 x x) volume)
    (hg_bd : ∀ x, |F1 x x| ≤ M1)
    (hq_bd : ∀ x, |F2 x x| ≤ M2)
    (hF1 : ∀ x ∈ Ioo a b, ∀ r, HasDerivAt (F x) (F1 x r) r)
    (hF2 : ∀ x ∈ Ioo a b, ∀ r, HasDerivAt (F1 x) (F2 x r) r)
    (hF3 : ∀ x ∈ Ioo a b, ∀ r, HasDerivAt (F2 x) (F3 x r) r)
    (hF3_cont : ∀ x ∈ Ioo a b, Continuous (F3 x))
    (hF3_bd : ∀ x ∈ Ioo a b, ∀ r, |F3 x r| ≤ M3)
    (hIC : ∀ x' ∈ A, ∀ x ∈ A, F x' x ≤ F x x) :
    ∃ L ⊆ Ioo a b, volume (Ioo a b \ L) = 0 ∧
      ∀ α ∈ L, ∀ β ∈ L, α < β → 0 ≤ F1 β β - F1 α α - ∫ x in α..β, F2 x x := by
  have hg_loc := locallyIntegrable_of_bounded hg_meas hg_bd
  let L := {x ∈ Ioo a b |
    Tendsto (fun h : ℝ => h⁻¹ * ∫ u in x..(x + h), F1 u u) (𝓝[>] 0) (𝓝 (F1 x x))}
  refine ⟨L, fun _ hx => hx.1, ?_, ?_⟩
  · have hleb := ae_right_lebesgue_point hg_loc
    rw [ae_iff] at hleb
    exact measure_mono_null (fun x hx => by
      simp only [L, mem_diff, mem_setOf_eq] at hx
      exact fun h => hx.2 ⟨hx.1, h⟩) hleb
  · intro α hα β hβ hαβ
    have hg_int : ∀ c d, IntervalIntegrable (fun x => F1 x x) volume c d :=
      intervalIntegrable_of_bounded hg_meas hg_bd
    have hq_int : ∀ c d, IntervalIntegrable (fun x => F2 x x) volume c d :=
      intervalIntegrable_of_bounded hq_meas hq_bd
    have h_ineq : ∀ h : ℝ, 0 < h → β + h < b →
        0 ≤ (h⁻¹ * ∫ u in β..(β + h), F1 u u) - (h⁻¹ * ∫ u in α..(α + h), F1 u u) -
          (1 / 2) * ((∫ x in α..β, F2 (x + h) (x + h)) + (∫ x in α..β, F2 x x)) +
          (M3 / 3) * (β - α) * h := by
      intro h hh hβh
      have hae := ae_both_mem_of_full_measure hα.1.1 hβh hh hA
      have hpwise : ∀ᵐ x ∂volume, x ∈ Ioc α β →
          0 ≤ h * (F1 (x + h) (x + h) - F1 x x) -
            (h ^ 2 / 2) * (F2 (x + h) (x + h) + F2 x x) + (M3 / 3) * h ^ 3 := by
        filter_upwards [hae] with x hx hxI
        rcases hx hxI with ⟨hxA, hxhA⟩
        have hxIoo : x ∈ Ioo a b :=
          ⟨lt_trans hα.1.1 hxI.1, lt_trans (lt_of_le_of_lt hxI.2 (by linarith)) hβh⟩
        have hxhIoo : x + h ∈ Ioo a b := ⟨by linarith [hxIoo.1], by linarith [hxI.2]⟩
        have ht1 := taylor2_bound_right (a := x) (b := x + h) (by linarith)
          (fun r _ => hF1 x hxIoo r) (fun r _ => hF2 x hxIoo r) (fun r _ => hF3 x hxIoo r)
          ((hF3_cont x hxIoo).intervalIntegrable _ _) (fun r _ => hF3_bd x hxIoo r)
        have ht2 := taylor2_bound_left (a := x) (b := x + h) (by linarith)
          (fun r _ => hF1 (x + h) hxhIoo r) (fun r _ => hF2 (x + h) hxhIoo r)
          (fun r _ => hF3 (x + h) hxhIoo r)
          ((hF3_cont (x + h) hxhIoo).intervalIntegrable _ _) (fun r _ => hF3_bd (x + h) hxhIoo r)
        have hs1 : F x (x + h) ≤ F (x + h) (x + h) := hIC x hxA (x + h) hxhA
        have hs2 : F (x + h) x ≤ F x x := hIC (x + h) hxhA x hxA
        simp only [add_sub_cancel_left] at ht1
        have ht2' : |F (x + h) x - F (x + h) (x + h) + h * F1 (x + h) (x + h) -
            (h ^ 2 / 2) * F2 (x + h) (x + h)| ≤ (M3 / 6) * h ^ 3 := by
          convert ht2 using 1
          · congr 1; ring
          · ring
        have habs1 := abs_le.mp ht1
        have habs2 := abs_le.mp ht2'
        linarith
      have hgh : IntervalIntegrable (fun x => F1 (x + h) (x + h)) volume α β := by
        simpa [add_sub_cancel_right] using (hg_int (α + h) (β + h)).comp_add_right h
      have hqh : IntervalIntegrable (fun x => F2 (x + h) (x + h)) volume α β := by
        simpa [add_sub_cancel_right] using (hq_int (α + h) (β + h)).comp_add_right h
      have hi1 : IntervalIntegrable (fun x => h * (F1 (x + h) (x + h) - F1 x x)) volume α β :=
        (hgh.sub (hg_int α β)).const_mul h
      have hi2 : IntervalIntegrable
          (fun x => (h ^ 2 / 2) * (F2 (x + h) (x + h) + F2 x x)) volume α β :=
        (hqh.add (hq_int α β)).const_mul (h ^ 2 / 2)
      have hi_all : IntervalIntegrable (fun x => h * (F1 (x + h) (x + h) - F1 x x) -
          (h ^ 2 / 2) * (F2 (x + h) (x + h) + F2 x x) + (M3 / 3) * h ^ 3) volume α β :=
        (hi1.sub hi2).add intervalIntegrable_const
      have hint : (0 : ℝ) ≤ ∫ x in α..β, (h * (F1 (x + h) (x + h) - F1 x x) -
          (h ^ 2 / 2) * (F2 (x + h) (x + h) + F2 x x) + (M3 / 3) * h ^ 3) := by
        rw [intervalIntegral.integral_of_le hαβ.le]
        exact integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr hpwise)
      have heval : ∫ x in α..β, (h * (F1 (x + h) (x + h) - F1 x x) -
          (h ^ 2 / 2) * (F2 (x + h) (x + h) + F2 x x) + (M3 / 3) * h ^ 3) =
          h * ((∫ u in β..(β + h), F1 u u) - (∫ u in α..(α + h), F1 u u)) -
          (h ^ 2 / 2) * ((∫ x in α..β, F2 (x + h) (x + h)) + (∫ x in α..β, F2 x x)) +
          (β - α) * ((M3 / 3) * h ^ 3) := by
        rw [intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
          intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_shift_diff_eq hg_int,
          intervalIntegral.integral_add hqh (hq_int α β),
          intervalIntegral.integral_const, smul_eq_mul]
      rw [heval] at hint
      have hpos2 : 0 < (h ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hh)
      have hne : h ≠ 0 := hh.ne'
      have hmul := mul_nonneg hpos2.le hint
      have heq : (h ^ 2)⁻¹ * (h * ((∫ u in β..(β + h), F1 u u) - (∫ u in α..(α + h), F1 u u)) -
          (h ^ 2 / 2) * ((∫ x in α..β, F2 (x + h) (x + h)) + (∫ x in α..β, F2 x x)) +
          (β - α) * ((M3 / 3) * h ^ 3)) =
          (h⁻¹ * ∫ u in β..(β + h), F1 u u) - (h⁻¹ * ∫ u in α..(α + h), F1 u u) -
          (1 / 2) * ((∫ x in α..β, F2 (x + h) (x + h)) + (∫ x in α..β, F2 x x)) +
          (M3 / 3) * (β - α) * h := by
        field_simp
      linarith
    have ht1 : Tendsto (fun h : ℝ =>
        (h⁻¹ * ∫ u in β..(β + h), F1 u u) - (h⁻¹ * ∫ u in α..(α + h), F1 u u))
        (𝓝[>] 0) (𝓝 (F1 β β - F1 α α)) := hβ.2.sub hα.2
    have ht2 : Tendsto (fun h : ℝ =>
        (1 / 2) * ((∫ x in α..β, F2 (x + h) (x + h)) + (∫ x in α..β, F2 x x)))
        (𝓝[>] 0) (𝓝 (∫ x in α..β, F2 x x)) := by
      have hq : Tendsto (fun h : ℝ => (∫ x in α..β, F2 (x + h) (x + h)) + (∫ x in α..β, F2 x x))
          (𝓝[>] 0) (𝓝 ((∫ x in α..β, F2 x x) + (∫ x in α..β, F2 x x))) :=
        (tendsto_integral_shift (α := α) (β := β) hM2 hq_int hq_bd).add tendsto_const_nhds
      have := hq.const_mul (1 / 2 : ℝ)
      convert this using 2; ring
    have ht3 : Tendsto (fun h : ℝ => (M3 / 3) * (β - α) * h) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : ℝ => (M3 / 3) * (β - α) * h) (𝓝 0) (𝓝 ((M3 / 3) * (β - α) * 0)) :=
        (continuous_const.mul continuous_id).tendsto (0 : ℝ)
      simpa using h1.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have ht_all : Tendsto (fun h : ℝ =>
        (h⁻¹ * ∫ u in β..(β + h), F1 u u) - (h⁻¹ * ∫ u in α..(α + h), F1 u u) -
          (1 / 2) * ((∫ x in α..β, F2 (x + h) (x + h)) + (∫ x in α..β, F2 x x)) +
          (M3 / 3) * (β - α) * h)
        (𝓝[>] 0) (𝓝 (F1 β β - F1 α α - ∫ x in α..β, F2 x x)) := by
      simpa using (ht1.sub ht2).add ht3
    refine ge_of_tendsto ht_all ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hβ.1.2)] with h ⟨hh0, hhb⟩
    exact h_ineq h hh0 (by linarith)

-- ============================================================================
-- Section 4D: Step D Exact Fubini-Triangle Constancy (`const_of_diag_ftc`)
-- ============================================================================

lemma const_of_diag_ftc_le {a b M1 M2 : ℝ} {h h1 h2 : ℝ → ℝ → ℝ}
    {αs β : ℝ} {E : Set ℝ}
    (hαs : αs ∈ Ioo a b) (hβE : β ∈ E) (hE_sub : E ⊆ Ioo a b) (hαβ : αs ≤ β)
    (hE_full : volume (Ioo a b \ E) = 0)
    (hh1_meas : Measurable (Function.uncurry h1))
    (hh2_meas : Measurable (Function.uncurry h2))
    (hh1_bd : ∀ x ∈ Ioo a b, ∀ r, |h1 x r| ≤ M1)
    (hh2_bd : ∀ x ∈ Ioo a b, ∀ r, |h2 x r| ≤ M2)
    (hd1 : ∀ x ∈ Ioo a b, ∀ r, HasDerivAt (h x) (h1 x r) r)
    (hd2 : ∀ x ∈ Ioo a b, ∀ r, HasDerivAt (h1 x) (h2 x r) r)
    (hdiag : ∀ x ∈ E, ∀ z, h x (x + z) - h αs (αs + z) = ∫ s in αs..x, h1 s (s + z))
    (r : ℝ) :
    h β r = h αs r := by
  have hM2 : 0 ≤ M2 := le_trans (abs_nonneg (h2 αs 0)) (hh2_bd αs hαs 0)
  have hβIoo : β ∈ Ioo a b := hE_sub hβE
  have hderiv_diag : ∀ x ∈ E, αs ≤ x → x ≤ β → ∀ z,
      h1 x (x + z) - h1 αs (αs + z) = ∫ s in αs..x, h2 s (s + z) := by
    intro x hxE hαx hxβ z₀
    have hxIoo : x ∈ Ioo a b := hE_sub hxE
    have hIoc_sub : Ioc αs x ⊆ Ioo a b := fun s hs =>
      ⟨lt_trans hαs.1 hs.1, lt_of_le_of_lt hs.2 hxIoo.2⟩
    have hlhs : HasDerivAt (fun z => h x (x + z) - h αs (αs + z))
        (h1 x (x + z₀) - h1 αs (αs + z₀)) z₀ := by
      have d1 : HasDerivAt (fun z => h x (x + z)) (h1 x (x + z₀)) z₀ := by
        simpa [mul_one] using (hd1 x hxIoo (x + z₀)).comp z₀ ((hasDerivAt_id z₀).const_add x)
      have d2 : HasDerivAt (fun z => h αs (αs + z)) (h1 αs (αs + z₀)) z₀ := by
        simpa [mul_one] using (hd1 αs hαs (αs + z₀)).comp z₀ ((hasDerivAt_id z₀).const_add αs)
      exact d1.sub d2
    have hrhs_eq : (fun z => ∫ s in αs..x, h1 s (s + z)) =
        (fun z => ∫ s, h1 s (s + z) ∂volume.restrict (Ioc αs x)) := by
      ext z; exact intervalIntegral.integral_of_le hαx
    have hfin : volume (Ioc αs x) < ∞ := by simp
    have hm1 : ∀ z, AEStronglyMeasurable (fun s => h1 s (s + z)) (volume.restrict (Ioc αs x)) :=
      fun z => (hh1_meas.comp (measurable_id.prodMk (measurable_id.add measurable_const))).aestronglyMeasurable
    have hm2 : ∀ z, AEStronglyMeasurable (fun s => h2 s (s + z)) (volume.restrict (Ioc αs x)) :=
      fun z => (hh2_meas.comp (measurable_id.prodMk (measurable_id.add measurable_const))).aestronglyMeasurable
    have hi1 : Integrable (fun s => h1 s (s + z₀)) (volume.restrict (Ioc αs x)) :=
      (integrableOn_const hfin.ne (C := M1)).mono' (hm1 z₀)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => by
          simpa [Real.norm_eq_abs] using hh1_bd s (hIoc_sub hs) (s + z₀)))
    have hbd_int : Integrable (fun _ : ℝ => M2) (volume.restrict (Ioc αs x)) :=
      integrableOn_const hfin.ne
    have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := 1) zero_lt_one
      (F := fun z s => h1 s (s + z)) (F' := fun z s => h2 s (s + z))
      (Eventually.of_forall hm1) hi1 (hm2 z₀)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs z _ => by
        simpa [Real.norm_eq_abs] using hh2_bd s (hIoc_sub hs) (s + z)))
      hbd_int
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs z _ => by
        simpa [mul_one] using (hd2 s (hIoc_sub hs) (s + z)).comp z
          ((hasDerivAt_id z).const_add s)))).2
    have hrhs : HasDerivAt (fun z => ∫ s in αs..x, h1 s (s + z))
        (∫ s in αs..x, h2 s (s + z₀)) z₀ := by
      rw [hrhs_eq, intervalIntegral.integral_of_le hαx]
      exact hder
    have hfun_eq : (fun z => h x (x + z) - h αs (αs + z)) =
        (fun z => ∫ s in αs..x, h1 s (s + z)) := funext (hdiag x hxE)
    rw [hfun_eq] at hlhs
    exact hlhs.unique hrhs
  have hIoc_β_sub : Ioc αs β ⊆ Ioo a b := fun s hs =>
    ⟨lt_trans hαs.1 hs.1, lt_of_le_of_lt hs.2 hβIoo.2⟩
  have hμ_fin : IsFiniteMeasure (volume.restrict (Ioc αs β)) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  have hae_E : ∀ᵐ x ∂volume.restrict (Ioc αs β), x ∈ E := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
    exact measure_mono_null (fun x hx => by
      simp only [mem_setOf_eq, Classical.not_imp] at hx
      exact ⟨hIoc_β_sub hx.1, hx.2⟩) hE_full
  have hae_eq : ∀ᵐ x ∂volume.restrict (Ioc αs β),
      h1 x r - h1 αs (αs + r - x) =
        ∫ s in Ioc αs β, (if s ≤ x then h2 s (s + r - x) else 0) := by
    filter_upwards [hae_E, ae_restrict_mem measurableSet_Ioc] with x hxE hxI
    have hstep := hderiv_diag x hxE hxI.1.le hxI.2 (r - x)
    have hr1 : x + (r - x) = r := by ring
    have hr2 : αs + (r - x) = αs + r - x := by ring
    rw [hr1, hr2, intervalIntegral.integral_of_le hxI.1.le] at hstep
    rw [hstep]
    have hsub : Ioc αs x ⊆ Ioc αs β := Ioc_subset_Ioc_right hxI.2
    have hind : ∀ s ∈ Ioc αs β,
        (if s ≤ x then h2 s (s + r - x) else 0) =
          (Ioc αs x).indicator (fun s => h2 s (s + (r - x))) s := by
      intro s hs
      by_cases hsx : s ≤ x
      · rw [if_pos hsx, Set.indicator_of_mem (show s ∈ Ioc αs x from ⟨hs.1, hsx⟩)]; congr 1; ring
      · rw [if_neg hsx, Set.indicator_of_notMem (fun h => hsx h.2)]
    rw [setIntegral_congr_fun measurableSet_Ioc hind,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
  let μ := volume.restrict (Ioc αs β)
  have hprod_meas : Measurable (fun p : ℝ × ℝ =>
      if p.2 ≤ p.1 then h2 p.2 (p.2 + r - p.1) else 0) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hval : Measurable (fun p : ℝ × ℝ => h2 p.2 (p.2 + r - p.1)) :=
      hh2_meas.comp (measurable_snd.prodMk ((measurable_snd.add measurable_const).sub measurable_fst))
    exact Measurable.ite hset hval measurable_const
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      if p.2 ≤ p.1 then h2 p.2 (p.2 + r - p.1) else 0) (μ.prod μ) := by
    refine (integrable_const M2).mono' hprod_meas.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p ∂(μ.prod μ), p.2 ∈ Ioc αs β :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    simp only [Real.norm_eq_abs]
    split_ifs
    · exact hh2_bd p.2 (hIoc_β_sub hp) _
    · simpa using hM2
  have hswap : (∫ x, (∫ s, (if s ≤ x then h2 s (s + r - x) else 0) ∂μ) ∂μ) =
      ∫ s, (∫ x, (if s ≤ x then h2 s (s + r - x) else 0) ∂μ) ∂μ :=
    MeasureTheory.integral_integral_swap hprod_int
  have hEq_int : (∫ x, (h1 x r - h1 αs (αs + r - x)) ∂μ) =
      ∫ s, (∫ x, (if s ≤ x then h2 s (s + r - x) else 0) ∂μ) ∂μ := by
    rw [← hswap]
    exact integral_congr_ae hae_eq
  have hI1 : Integrable (fun x => h1 x r) μ :=
    (integrable_const M1).mono'
      (hh1_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => by
        simpa [Real.norm_eq_abs] using hh1_bd x (hIoc_β_sub hx) r))
  have hI2 : Integrable (fun x => h1 αs (αs + r - x)) μ :=
    (integrable_const M1).mono'
      (hh1_meas.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using hh1_bd αs hαs (αs + r - x))
  have hlhs_eval : (∫ x, (h1 x r - h1 αs (αs + r - x)) ∂μ) =
      (∫ x in αs..β, h1 x r) - (h αs r - h αs (αs + r - β)) := by
    rw [integral_sub hI1 hI2, ← intervalIntegral.integral_of_le hαβ,
      ← intervalIntegral.integral_of_le hαβ]
    congr 1
    have hftc : ∫ x in αs..β, h1 αs (αs + r - x) =
        (-h αs (αs + r - β)) - (-h αs (αs + r - αs)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -h αs (αs + r - t)) ?_ ?_
      · intro x _
        have hsub : HasDerivAt (fun t : ℝ => αs + r - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (αs + r)
        have hc := ((hd1 αs hαs (αs + r - x)).comp x hsub).neg
        convert hc using 1; ring
      · have hcont : Continuous (h1 αs) := continuous_iff_continuousAt.mpr fun t =>
          (hd2 αs hαs t).continuousAt
        exact (hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    have hr0 : αs + r - αs = r := by ring
    rw [hftc, hr0]; ring
  have hrhs_inner : ∀ s ∈ Ioc αs β,
      (∫ x, (if s ≤ x then h2 s (s + r - x) else 0) ∂μ) =
        h1 s r - h1 s (s + r - β) := by
    intro s hs
    have hsIoo : s ∈ Ioo a b := hIoc_β_sub hs
    have hind : ∀ x ∈ Ioc αs β,
        (if s ≤ x then h2 s (s + r - x) else 0) =
          (Icc s β).indicator (fun x => h2 s (s + r - x)) x := by
      intro x hx
      by_cases hsx : s ≤ x
      · rw [if_pos hsx, Set.indicator_of_mem (show x ∈ Icc s β from ⟨hsx, hx.2⟩)]
      · rw [if_neg hsx, Set.indicator_of_notMem (fun h => hsx h.1)]
    have hsub : Icc s β ⊆ Ioc αs β := fun x hx => ⟨lt_of_lt_of_le hs.1 hx.1, hx.2⟩
    have hstep1 : (∫ x, (if s ≤ x then h2 s (s + r - x) else 0) ∂μ) =
        ∫ x in s..β, h2 s (s + r - x) := by
      change (∫ x in Ioc αs β, (if s ≤ x then h2 s (s + r - x) else 0)) = _
      rw [setIntegral_congr_fun measurableSet_Ioc hind,
        setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2]
    rw [hstep1]
    have hftc : ∫ x in s..β, h2 s (s + r - x) =
        (-h1 s (s + r - β)) - (-h1 s (s + r - s)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -h1 s (s + r - t)) ?_ ?_
      · intro x _
        have hsub' : HasDerivAt (fun t : ℝ => s + r - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (s + r)
        have hc := ((hd2 s hsIoo (s + r - x)).comp x hsub').neg
        convert hc using 1; ring
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
        refine (integrableOn_const (by simp : volume (Ioc s β) ≠ ∞) (C := M2)).mono'
          (hh2_meas.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            simpa [Real.norm_eq_abs] using hh2_bd s hsIoo (s + r - x))
    have hrs : s + r - s = r := by ring
    rw [hftc, hrs]; ring
  have hI3 : Integrable (fun s => h1 s (s + r - β)) μ :=
    (integrable_const M1).mono'
      (hh1_meas.comp (measurable_id.prodMk ((measurable_id.add measurable_const).sub measurable_const))).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => by
        simpa [Real.norm_eq_abs] using hh1_bd s (hIoc_β_sub hs) (s + r - β)))
  have hrhs_eval : (∫ s, (∫ x, (if s ≤ x then h2 s (s + r - x) else 0) ∂μ) ∂μ) =
      (∫ s in αs..β, h1 s r) - (∫ s in αs..β, h1 s (s + r - β)) := by
    have hcong : (∫ s, (∫ x, (if s ≤ x then h2 s (s + r - x) else 0) ∂μ) ∂μ) =
        ∫ s, (h1 s r - h1 s (s + r - β)) ∂μ :=
      setIntegral_congr_fun measurableSet_Ioc hrhs_inner
    rw [hcong, integral_sub hI1 hI3, ← intervalIntegral.integral_of_le hαβ,
      ← intervalIntegral.integral_of_le hαβ]
  rw [hlhs_eval, hrhs_eval] at hEq_int
  have hβ_diag := hdiag β hβE (r - β)
  have hrβ1 : β + (r - β) = r := by ring
  have hrβ2 : αs + (r - β) = αs + r - β := by ring
  have hrβ3 : (∫ s in αs..β, h1 s (s + (r - β))) = ∫ s in αs..β, h1 s (s + r - β) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    congr 1; ring
  rw [hrβ1, hrβ2, hrβ3] at hβ_diag
  linarith

lemma const_of_diag_ftc {a b M1 M2 : ℝ} {h h1 h2 : ℝ → ℝ → ℝ}
    {αs : ℝ} {E : Set ℝ}
    (hαs : αs ∈ Ioo a b) (hE_sub : E ⊆ Ioo a b)
    (hE_full : volume (Ioo a b \ E) = 0)
    (hh1_meas : Measurable (Function.uncurry h1))
    (hh2_meas : Measurable (Function.uncurry h2))
    (hh1_bd : ∀ x ∈ Ioo a b, ∀ r, |h1 x r| ≤ M1)
    (hh2_bd : ∀ x ∈ Ioo a b, ∀ r, |h2 x r| ≤ M2)
    (hd1 : ∀ x ∈ Ioo a b, ∀ r, HasDerivAt (h x) (h1 x r) r)
    (hd2 : ∀ x ∈ Ioo a b, ∀ r, HasDerivAt (h1 x) (h2 x r) r)
    (hdiag : ∀ x ∈ E, ∀ z, h x (x + z) - h αs (αs + z) = ∫ s in αs..x, h1 s (s + z)) :
    ∀ β ∈ E, ∀ r, h β r = h αs r := by
  intro β hβE r
  rcases le_total αs β with hle | hge
  · exact const_of_diag_ftc_le hαs hβE hE_sub hle hE_full hh1_meas hh2_meas
      hh1_bd hh2_bd hd1 hd2 hdiag r
  · let h' : ℝ → ℝ → ℝ := fun x r => h (-x) (-r)
    let h1' : ℝ → ℝ → ℝ := fun x r => -h1 (-x) (-r)
    let h2' : ℝ → ℝ → ℝ := fun x r => h2 (-x) (-r)
    let E' : Set ℝ := (fun x => -x) ⁻¹' E
    have hE'_full : volume (Ioo (-b) (-a) \ E') = 0 := by
      have hpre : Ioo (-b) (-a) \ E' = (fun x => -x) ⁻¹' (Ioo a b \ E) := by
        ext x; simp only [E', mem_diff, mem_Ioo, mem_preimage]
        constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
      rw [hpre]
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (Ioo a b \ E)
      simpa [MeasurableEquiv.neg] using hmp.trans hE_full
    have hres := const_of_diag_ftc_le (a := -b) (b := -a) (M1 := M1) (M2 := M2)
      (h := h') (h1 := h1') (h2 := h2') (αs := -αs) (β := -β) (E := E')
      ⟨by linarith [hαs.2], by linarith [hαs.1]⟩
      (by simpa [E'] using hβE)
      (fun x hx => by
        have hmem := hE_sub hx
        exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)
      (by linarith)
      hE'_full
      ((hh1_meas.comp (measurable_fst.neg.prodMk measurable_snd.neg)).neg)
      (hh2_meas.comp (measurable_fst.neg.prodMk measurable_snd.neg))
      (fun x hx r' => by
        simp only [h1', abs_neg]
        exact hh1_bd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-r'))
      (fun x hx r' => hh2_bd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-r'))
      (fun x hx r' => by
        have hx' : -x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        simpa [h', h1'] using (hd1 (-x) hx' (-r')).comp r' (hasDerivAt_neg r'))
      (fun x hx r' => by
        have hx' : -x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        simpa [h1', h2'] using ((hd2 (-x) hx' (-r')).comp r' (hasDerivAt_neg r')).neg)
      (fun x hxE' z' => by
        have hneg := hdiag (-x) hxE' (-z')
        have hsub : ∫ s in (-αs)..x, -h1 (-s) (-(s + z')) =
            ∫ u in αs..(-x), h1 u (u + (-z')) := by
          rw [intervalIntegral.integral_neg]
          have hc := intervalIntegral.integral_comp_neg (f := fun u => h1 u (u + (-z')))
            (a := -αs) (b := x)
          rw [neg_neg] at hc
          have hfeq : (fun s => h1 (-s) (-(s + z'))) = (fun s => h1 (-s) (-s + -z')) := by
            ext s; congr 1; ring
          rw [hfeq, hc, intervalIntegral.integral_symm]
          ring
        have heq1 : h' x (x + z') - h' (-αs) (-αs + z') =
            h (-x) (-x + -z') - h αs (αs + -z') := by
          simp only [h', neg_neg]
          congr 1 <;> congr 1 <;> ring
        rw [heq1, hsub]
        exact hneg)
      (-r)
    simpa [h', neg_neg] using hres

-- ============================================================================
-- Section 4E: Box Patching on Open Connected Sets in ℝ² (Arbitrary Codomain!)
-- ============================================================================

lemma ae_const_on_box_of_indep {α : Type*} {a b c d : ℝ} (hab : a < b)
    (f : ℝ × ℝ → α) (g : ℝ → α) (h : ℝ → α)
    (h1 : ∀ᵐ p ∂(volume.restrict (Ioo a b ×ˢ Ioo c d)), f p = g p.2)
    (h2 : ∀ᵐ p ∂(volume.restrict (Ioo a b ×ˢ Ioo c d)), f p = h p.1) :
    ∃ val : α, ∀ᵐ p ∂(volume.restrict (Ioo a b ×ˢ Ioo c d)), f p = val := by
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo c d) =
      (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)) := by
    rw [Measure.prod_restrict]; rfl
  rw [hprod] at h1 h2 ⊢
  have hboth := Measure.ae_ae_of_ae_prod (h1.and h2)
  have hne : (volume.restrict (Ioo a b)) ≠ 0 := by
    intro h0
    have hpos : 0 < volume (Ioo a b) := by rw [Real.volume_Ioo]; simp [hab]
    have : volume.restrict (Ioo a b) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_univ] at this
    exact hpos.ne' this
  haveI : NeZero (volume.restrict (Ioo a b)) := ⟨hne⟩
  rcases hboth.exists with ⟨x₀, hx₀⟩
  refine ⟨h x₀, ?_⟩
  have hg_eq : ∀ᵐ y ∂(volume.restrict (Ioo c d)), g y = h x₀ :=
    hx₀.mono fun y ⟨h1y, h2y⟩ => h1y.symm.trans h2y
  have hg_prod : ∀ᵐ p ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))),
      g p.2 = h x₀ :=
    Measure.quasiMeasurePreserving_snd.ae hg_eq
  filter_upwards [h1, hg_prod] with p hp1 hp2
  exact hp1.trans hp2

lemma ae_const_on_open_connected_of_boxes {α : Type*}
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_ne : U.Nonempty)
    (f : ℝ × ℝ → α)
    (hlocal : ∀ a b c d : ℝ, a < b → c < d → Ioo a b ×ˢ Ioo c d ⊆ U →
      ∃ val : α, ∀ᵐ p ∂(volume.restrict (Ioo a b ×ˢ Ioo c d)), f p = val) :
    ∃ val : α, ∀ᵐ p ∂(volume.restrict U), f p = val := by
  let box : ℚ × ℚ × ℚ × ℚ → Set (ℝ × ℝ) := fun q =>
    Ioo (q.1 : ℝ) q.2.1 ×ˢ Ioo (q.2.2.1 : ℝ) q.2.2.2
  let B : Set (ℚ × ℚ × ℚ × ℚ) :=
    {q | q.1 < q.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ box q ⊆ U}
  have hbox_open : ∀ q, IsOpen (box q) := fun q => isOpen_Ioo.prod isOpen_Ioo
  have hcover : U = ⋃ q ∈ B, box q := by
    ext p
    constructor
    · intro hp
      rcases Metric.isOpen_iff.mp hU_open p hp with ⟨ε, hε, hball⟩
      rcases exists_rat_btwn (show p.1 - ε / 2 < p.1 by linarith) with ⟨q1, hq1a, hq1b⟩
      rcases exists_rat_btwn (show p.1 < p.1 + ε / 2 by linarith) with ⟨q2, hq2a, hq2b⟩
      rcases exists_rat_btwn (show p.2 - ε / 2 < p.2 by linarith) with ⟨q3, hq3a, hq3b⟩
      rcases exists_rat_btwn (show p.2 < p.2 + ε / 2 by linarith) with ⟨q4, hq4a, hq4b⟩
      refine mem_iUnion₂.mpr ⟨(q1, q2, q3, q4), ?_, ⟨⟨hq1b, hq2a⟩, ⟨hq3b, hq4a⟩⟩⟩
      refine ⟨by exact_mod_cast lt_trans hq1b hq2a, by exact_mod_cast lt_trans hq3b hq4a, ?_⟩
      rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · intro hp
      rcases mem_iUnion₂.mp hp with ⟨q, hqB, hpq⟩
      exact hqB.2.2 hpq
  have hval_ex : ∀ q : B, ∃ val : α, ∀ᵐ p ∂(volume.restrict (box q.1)), f p = val := fun q =>
    hlocal q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2
      (by exact_mod_cast q.2.1) (by exact_mod_cast q.2.2.1) q.2.2.2
  choose val hval using hval_ex
  have hoverlap : ∀ q1 q2 : B, (box q1.1 ∩ box q2.1).Nonempty → val q1 = val q2 := by
    intro q1 q2 hne
    have hopen_inter : IsOpen (box q1.1 ∩ box q2.1) := (hbox_open q1.1).inter (hbox_open q2.1)
    have hpos : 0 < volume (box q1.1 ∩ box q2.1) := hopen_inter.measure_pos volume hne
    have hne_m : volume.restrict (box q1.1 ∩ box q2.1) ≠ 0 := by
      intro h0
      have : volume.restrict (box q1.1 ∩ box q2.1) Set.univ = 0 := by rw [h0]; rfl
      rw [Measure.restrict_apply_univ] at this
      exact hpos.ne' this
    haveI : NeZero (volume.restrict (box q1.1 ∩ box q2.1)) := ⟨hne_m⟩
    have ha1 := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left (s := box q1.1) (t := box q2.1)) (hval q1)
    have ha2 := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_right (s := box q1.1) (t := box q2.1)) (hval q2)
    rcases (ha1.and ha2).exists with ⟨p, hp1, hp2⟩
    exact hp1.symm.trans hp2
  rcases hU_ne with ⟨p₀, hp₀⟩
  rw [hcover] at hp₀
  rcases mem_iUnion₂.mp hp₀ with ⟨q₀, hq₀B, hp₀q₀⟩
  let v₀ : α := val ⟨q₀, hq₀B⟩
  let U₁ : Set (ℝ × ℝ) := ⋃ (q : B) (_ : val q = v₀), box q.1
  let U₂ : Set (ℝ × ℝ) := ⋃ (q : B) (_ : val q ≠ v₀), box q.1
  have hU₁_open : IsOpen U₁ := isOpen_iUnion fun q => isOpen_iUnion fun _ => hbox_open q.1
  have hU₂_open : IsOpen U₂ := isOpen_iUnion fun q => isOpen_iUnion fun _ => hbox_open q.1
  have hU_sub : U ⊆ U₁ ∪ U₂ := by
    intro p hp
    rw [hcover] at hp
    rcases mem_iUnion₂.mp hp with ⟨q, hqB, hpq⟩
    by_cases hqv : val ⟨q, hqB⟩ = v₀
    · exact Or.inl (mem_iUnion₂.mpr ⟨⟨q, hqB⟩, hqv, hpq⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨⟨q, hqB⟩, hqv, hpq⟩)
  have hdisj : U₁ ∩ U₂ = ∅ := by
    ext p
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hp1 hp2
    rcases mem_iUnion₂.mp hp1 with ⟨q1, hq1v, hpq1⟩
    rcases mem_iUnion₂.mp hp2 with ⟨q2, hq2v, hpq2⟩
    have heq := hoverlap q1 q2 ⟨p, hpq1, hpq2⟩
    exact hq2v (heq.symm.trans hq1v)
  have hall_eq : ∀ q : B, val q = v₀ := by
    intro q
    by_contra hne
    have hq_ne : (box q.1).Nonempty := by
      refine ⟨((q.1.1 + q.1.2.1) / 2, (q.1.2.2.1 + q.1.2.2.2) / 2), ?_, ?_⟩
      · have h12 : (q.1.1 : ℝ) < q.1.2.1 := by exact_mod_cast q.2.1
        exact ⟨by linarith, by linarith⟩
      · have h34 : (q.1.2.2.1 : ℝ) < q.1.2.2.2 := by exact_mod_cast q.2.2.1
        exact ⟨by linarith, by linarith⟩
    rcases hq_ne with ⟨p₂, hp₂⟩
    have hne1 : (U ∩ U₁).Nonempty :=
      ⟨p₀, hq₀B.2.2 hp₀q₀, mem_iUnion₂.mpr ⟨⟨q₀, hq₀B⟩, rfl, hp₀q₀⟩⟩
    have hne2 : (U ∩ U₂).Nonempty :=
      ⟨p₂, q.2.2.2 hp₂, mem_iUnion₂.mpr ⟨q, hne, hp₂⟩⟩
    rcases hU_conn U₁ U₂ hU₁_open hU₂_open hU_sub hne1 hne2 with ⟨p, _, hp12⟩
    rw [hdisj] at hp12
    exact hp12
  refine ⟨v₀, ?_⟩
  rw [ae_iff, Measure.restrict_apply' hU_open.measurableSet]
  have hsub_null : {p | ¬ f p = v₀} ∩ U ⊆ ⋃ q : B, ({p | ¬ f p = val q} ∩ box q.1) := by
    rintro p ⟨hpf, hpU⟩
    rw [hcover] at hpU
    rcases mem_iUnion₂.mp hpU with ⟨q, hqB, hpq⟩
    refine mem_iUnion.mpr ⟨⟨q, hqB⟩, ?_, hpq⟩
    rw [hall_eq ⟨q, hqB⟩]
    exact hpf
  refine measure_mono_null hsub_null (measure_iUnion_null fun q => ?_)
  have hq_ae := hval q
  rw [ae_iff, Measure.restrict_apply' (hbox_open q.1).measurableSet] at hq_ae
  exact hq_ae

end FrontierRL.StrategicBandits525

end Stage4_EnvelopeBox

-- ============================================================================
-- Stage5A_PathKernel
-- ============================================================================

section Stage5A_PathKernel

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Metric

namespace FrontierRL.StrategicBandits525

noncomputable section

-- ============================================================================
-- Helper measure lemmas reused in Stages 5A and 5B.

lemma measure_prod_mono {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ μ₂ : Measure α} {ν₁ ν₂ : Measure β} [SFinite ν₁] [SFinite ν₂]
    (hμ : μ₁ ≤ μ₂) (hν : ν₁ ≤ ν₂) : μ₁.prod ν₁ ≤ μ₂.prod ν₂ := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.prod_apply hs, Measure.prod_apply hs]
  exact (lintegral_mono fun x => hν _).trans (lintegral_mono' hμ le_rfl)

lemma measurePreserving_prodAssoc {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ)
      ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) := by
  refine ⟨(MeasurableEquiv.prodAssoc).measurable, ?_⟩
  symm
  refine Measure.prod_eq fun A BC hA hBC => ?_
  rw [Measure.map_apply (MeasurableEquiv.prodAssoc).measurable (hA.prod hBC),
    Measure.prod_apply ((MeasurableEquiv.prodAssoc).measurable (hA.prod hBC))]
  have hslice : ∀ p : α × β,
      ρ (Prod.mk p ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' (A ×ˢ BC))) =
        A.indicator (1 : α → ℝ≥0∞) p.1 * ρ (Prod.mk p.2 ⁻¹' BC) := by
    rintro ⟨a, b⟩
    by_cases ha : a ∈ A
    · have hs : Prod.mk (a, b) ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' (A ×ˢ BC)) =
          Prod.mk b ⁻¹' BC := by ext c; simp [MeasurableEquiv.prodAssoc, ha]
      rw [hs, Set.indicator_of_mem ha, Pi.one_apply, one_mul]
    · have hs : Prod.mk (a, b) ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' (A ×ˢ BC)) = ∅ := by
        ext c; simp [MeasurableEquiv.prodAssoc, ha]
      rw [hs, measure_empty, Set.indicator_of_notMem ha, zero_mul]
  simp_rw [hslice]
  rw [lintegral_prod_mul (measurable_one.indicator hA).aemeasurable
    (measurable_measure_prodMk_left hBC).aemeasurable,
    lintegral_indicator_one hA, ← Measure.prod_apply hBC]

lemma measurePreserving_fin1_eval {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (fun f : Fin 1 → α => f 0) (Measure.pi fun _ : Fin 1 => μ) μ := by
  refine ⟨measurable_pi_apply 0, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply 0) hs]
  have hpre : (fun f : Fin 1 → α => f 0) ⁻¹' s = Set.univ.pi (fun _ : Fin 1 => s) := by
    ext f; simp [Fin.forall_fin_one]
  rw [hpre, Measure.pi_pi]
  simp

-- Section 5A.1: Gap/Midpoint Bijection Φ and Measure Preservation
-- ============================================================================

def DSet (Δ : ℝ) : Set ℝ := Set.Ioo Δ 1 ∪ Set.Ioo (-1) (-Δ)

def I_mid (d : ℝ) : Set ℝ := Set.Ioo (|d| / 2 - 1) (1 - |d| / 2)

def OmegaC (k : ℕ) (d : Fin k → ℝ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun j => I_mid (d j)

def Phi1 (p : ℝ × ℝ) : ℝ × ℝ := (p.2 + p.1 / 2, p.2 - p.1 / 2)
def Phi1Inv (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - p.2, (p.1 + p.2) / 2)

def Phi (k : ℕ) (d c : Fin k → ℝ) : Fin k → ℝ × ℝ :=
  fun j => Phi1 (d j, c j)

def PhiInv (k : ℕ) (w : Fin k → ℝ × ℝ) : (Fin k → ℝ) × (Fin k → ℝ) :=
  (fun j => (Phi1Inv (w j)).1, fun j => (Phi1Inv (w j)).2)

lemma isOpen_DSet (Δ : ℝ) : IsOpen (DSet Δ) := isOpen_Ioo.union isOpen_Ioo
lemma isOpen_I_mid (d : ℝ) : IsOpen (I_mid d) := isOpen_Ioo
lemma isOpen_OmegaC (k : ℕ) (d : Fin k → ℝ) : IsOpen (OmegaC k d) :=
  isOpen_set_pi finite_univ fun j _ => isOpen_I_mid (d j)

lemma DSet_nonempty {Δ : ℝ} (hΔ1 : Δ < 1) : (DSet Δ).Nonempty :=
  ⟨(Δ + 1) / 2, Or.inl ⟨by linarith, by linarith⟩⟩

lemma I_mid_nonempty {d : ℝ} (hd : |d| < 2) : (I_mid d).Nonempty :=
  ⟨0, by simp only [I_mid, mem_Ioo]; constructor <;> linarith⟩

lemma abs_lt_one_of_mem_DSet {Δ d : ℝ} (hΔ0 : 0 < Δ) (hd : d ∈ DSet Δ) : |d| < 1 := by
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact abs_lt.mpr ⟨by linarith, h2⟩
  · exact abs_lt.mpr ⟨h1, by linarith⟩

lemma OmegaC_nonempty {Δ : ℝ} (hΔ0 : 0 < Δ) {k : ℕ} {d : Fin k → ℝ}
    (hd : ∀ j, d j ∈ DSet Δ) : (OmegaC k d).Nonempty :=
  ⟨0, fun j _ => by
    have hlt := abs_lt_one_of_mem_DSet hΔ0 (hd j)
    simp only [Pi.zero_apply, I_mid, mem_Ioo]
    constructor <;> linarith⟩

lemma Phi1_Phi1Inv (p : ℝ × ℝ) : Phi1 (Phi1Inv p) = p := by
  ext <;> simp [Phi1, Phi1Inv] <;> ring

lemma Phi1Inv_Phi1 (p : ℝ × ℝ) : Phi1Inv (Phi1 p) = p := by
  ext <;> simp [Phi1, Phi1Inv]

lemma Phi1_mem_RSet_iff {Δ : ℝ} (hΔ0 : 0 < Δ) (d c : ℝ) :
    Phi1 (d, c) ∈ RSet Δ ↔ d ∈ DSet Δ ∧ c ∈ I_mid d := by
  simp only [Phi1, RSet, RPlus, RMinus, DSet, I_mid, mem_union, mem_setOf_eq, mem_Ioo]
  have hsub1 : (c + d / 2) - (c - d / 2) = d := by ring
  have hsub2 : (c - d / 2) - (c + d / 2) = -d := by ring
  rw [hsub1, hsub2]
  constructor
  · rintro (⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩)
    · refine ⟨Or.inl ⟨h5, h6⟩, ?_⟩
      rw [abs_of_pos (by linarith)]
      exact ⟨by linarith, by linarith⟩
    · refine ⟨Or.inr ⟨by linarith, by linarith⟩, ?_⟩
      rw [abs_of_neg (by linarith)]
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), ⟨hc1, hc2⟩⟩
    · left
      rw [abs_of_pos (by linarith)] at hc1 hc2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h1, h2⟩
    · right
      rw [abs_of_neg (by linarith)] at hc1 hc2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma Phi_mem_pi_RSet_iff {Δ : ℝ} (hΔ0 : 0 < Δ) {k : ℕ} (d c : Fin k → ℝ) :
    (∀ j, Phi k d c j ∈ RSet Δ) ↔ (∀ j, d j ∈ DSet Δ) ∧ c ∈ OmegaC k d := by
  simp only [Phi, Phi1_mem_RSet_iff hΔ0, OmegaC, mem_univ_pi]
  exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩, fun h j => ⟨h.1 j, h.2 j⟩⟩

def measurableEquiv_Phi1 : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := Phi1
  invFun := Phi1Inv
  left_inv := Phi1Inv_Phi1
  right_inv := Phi1_Phi1Inv
  measurable_toFun := by change Measurable Phi1; unfold Phi1; fun_prop
  measurable_invFun := by change Measurable Phi1Inv; unfold Phi1Inv; fun_prop

lemma measurePreserving_shear1 :
    MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 + p.1 / 2)) (volume.prod volume)
      (volume.prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ => (p.1, p.2 + p.1 / 2)) := by fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply hs, Measure.prod_apply (hm hs)]
  refine lintegral_congr fun x => ?_
  have hpre : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => (p.1, p.2 + p.1 / 2)) ⁻¹' s) =
      (fun y => y + x / 2) ⁻¹' (Prod.mk x ⁻¹' s) := rfl
  rw [hpre]
  exact (measurePreserving_add_right (volume : Measure ℝ) (x / 2)).measure_preimage
    (measurable_prodMk_left hs).nullMeasurableSet

lemma measurePreserving_shear2 :
    MeasurePreserving (fun p : ℝ × ℝ => (p.2 - p.1, p.2)) (volume.prod volume)
      (volume.prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ => (p.2 - p.1, p.2)) := by fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm hs, Measure.prod_apply_symm (hm hs)]
  refine lintegral_congr fun y => ?_
  have hpre : (fun x => (x, y)) ⁻¹' ((fun p : ℝ × ℝ => (p.2 - p.1, p.2)) ⁻¹' s) =
      (fun x => y - x) ⁻¹' ((fun x => (x, y)) ⁻¹' s) := rfl
  rw [hpre]
  have hmp_sub : MeasurePreserving (fun x : ℝ => y - x) volume volume := by
    have hcomp : (fun x : ℝ => y - x) = (fun x : ℝ => y + x) ∘ (fun x : ℝ => -x) := by
      funext x; simp [sub_eq_add_neg]
    rw [hcomp]
    exact (measurePreserving_add_left (volume : Measure ℝ) y).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  exact hmp_sub.measure_preimage (measurable_prodMk_right hs).nullMeasurableSet

lemma measurePreserving_Phi1 :
    MeasurePreserving Phi1 (volume.prod volume) (volume.prod volume) := by
  have hcomp : Phi1 = Prod.swap ∘ (fun p : ℝ × ℝ => (p.2 - p.1, p.2)) ∘
      (fun p : ℝ × ℝ => (p.1, p.2 + p.1 / 2)) := by
    funext ⟨d, c⟩
    apply Prod.ext
    · simp [Phi1]
    · simp [Phi1]; ring
  rw [hcomp]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).comp
    (measurePreserving_shear2.comp measurePreserving_shear1)

def measurableEquiv_Phi (k : ℕ) : ((Fin k → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin k → ℝ × ℝ) where
  toFun p := Phi k p.1 p.2
  invFun := PhiInv k
  left_inv p := by
    ext j <;> simp [Phi, PhiInv, Phi1Inv_Phi1]
  right_inv w := by
    ext j <;> simp [Phi, PhiInv, Phi1_Phi1Inv]
  measurable_toFun := by
    unfold Phi Phi1
    refine measurable_pi_lambda _ fun j => ?_
    exact ((measurable_pi_apply j).comp measurable_snd |>.add
      (((measurable_pi_apply j).comp measurable_fst).div_const 2)).prodMk
      ((measurable_pi_apply j).comp measurable_snd |>.sub
        (((measurable_pi_apply j).comp measurable_fst).div_const 2))
  measurable_invFun := by
    unfold PhiInv Phi1Inv
    refine (measurable_pi_lambda _ fun j => ?_).prodMk (measurable_pi_lambda _ fun j => ?_)
    · exact ((measurable_fst.comp (measurable_pi_apply j)).sub
        (measurable_snd.comp (measurable_pi_apply j)))
    · exact (((measurable_fst.comp (measurable_pi_apply j)).add
        (measurable_snd.comp (measurable_pi_apply j))).div_const 2)

lemma measurePreserving_Phi (k : ℕ) :
    MeasurePreserving (fun p : (Fin k → ℝ) × (Fin k → ℝ) => Phi k p.1 p.2)
      (volume.prod volume) volume := by
  induction k with
  | zero =>
    have hm : Measurable (fun p : (Fin 0 → ℝ) × (Fin 0 → ℝ) => Phi 0 p.1 p.2) :=
      (measurableEquiv_Phi 0).measurable
    refine ⟨hm, ?_⟩
    have hvol0 : ∀ (α : Type) [MeasurableSpace α] (μ : Measure α),
        (Measure.pi fun _ : Fin 0 => μ) = Measure.dirac Fin.elim0 := by
      intro α _ μ
      ext s hs
      rw [Measure.dirac_apply' _ hs]
      by_cases hmem : Fin.elim0 ∈ s
      · have hs' : s = Set.univ := by ext x; simp [Subsingleton.elim x Fin.elim0, hmem]
        simp [hs']
      · have hs' : s = ∅ := by ext x; simp [Subsingleton.elim x Fin.elim0, hmem]
        simp [hs']
    have hv1 : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac Fin.elim0 := hvol0 ℝ volume
    have hv2 : (volume : Measure (Fin 0 → ℝ × ℝ)) = Measure.dirac Fin.elim0 := hvol0 (ℝ × ℝ) volume
    rw [hv1, hv2, Measure.dirac_prod_dirac, Measure.map_dirac hm]
    congr 1; funext j; exact j.elim0
  | succ k ihk =>
    have mp_split := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).prod
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0)
    have mp_inter := measurePreserving_prod_interchange
      (volume : Measure ℝ) (volume : Measure (Fin k → ℝ))
      (volume : Measure ℝ) (volume : Measure (Fin k → ℝ))
    have mp_body := measurePreserving_Phi1.prod ihk
    have mp_join := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ × ℝ) 0).symm
    have hmp := mp_join.comp (mp_body.comp (mp_inter.comp mp_split))
    convert hmp using 1
    funext ⟨d, c⟩
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [Phi, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    · simp [Phi, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.tail]

lemma ae_Phi_of_ae_pi_RSet {Δ : ℝ} (hΔ0 : 0 < Δ) {k : ℕ} {P : (Fin k → ℝ × ℝ) → Prop}
    (hP : ∀ᵐ w ∂(Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)), P w) :
    ∀ᵐ d ∂(Measure.pi fun _ : Fin k => volume.restrict (DSet Δ)),
      ∀ᵐ c ∂(volume.restrict (OmegaC k d)), P (Phi k d c) := by
  have hpi_eq : (Measure.pi fun _ : Fin k => (volume : Measure (ℝ × ℝ)).restrict (RSet Δ)) =
      (volume : Measure (Fin k → ℝ × ℝ)).restrict (Set.univ.pi fun _ : Fin k => RSet Δ) :=
    (Measure.restrict_pi_pi (fun _ : Fin k => (volume : Measure (ℝ × ℝ)))
      (fun _ : Fin k => RSet Δ)).symm
  have hpi_D : (Measure.pi fun _ : Fin k => (volume : Measure ℝ).restrict (DSet Δ)) =
      (volume : Measure (Fin k → ℝ)).restrict (Set.univ.pi fun _ : Fin k => DSet Δ) :=
    (Measure.restrict_pi_pi (fun _ : Fin k => (volume : Measure ℝ))
      (fun _ : Fin k => DSet Δ)).symm
  rw [hpi_eq, ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_RSet Δ)] at hP
  rw [ae_iff] at hP
  have hnull_pre : (volume.prod volume)
      ((fun p : (Fin k → ℝ) × (Fin k → ℝ) => Phi k p.1 p.2) ⁻¹'
        {w | ¬(w ∈ Set.univ.pi (fun _ => RSet Δ) → P w)}) = 0 := by
    rw [(measurePreserving_Phi k).measure_preimage_emb (measurableEquiv_Phi k).measurableEmbedding]
    exact hP
  have hae_prod : ∀ᵐ p ∂((volume : Measure (Fin k → ℝ)).prod volume),
      Phi k p.1 p.2 ∈ Set.univ.pi (fun _ => RSet Δ) → P (Phi k p.1 p.2) := by
    rw [ae_iff]; exact hnull_pre
  have hae_ae := Measure.ae_ae_of_ae_prod hae_prod
  rw [hpi_D, ae_restrict_iff' (MeasurableSet.univ_pi fun _ => (isOpen_DSet Δ).measurableSet)]
  filter_upwards [hae_ae] with d hd hdD
  rw [ae_restrict_iff' (isOpen_OmegaC k d).measurableSet]
  filter_upwards [hd] with c hc hcO
  exact hc (mem_univ_pi.mpr ((Phi_mem_pi_RSet_iff hΔ0 d c).mpr ⟨fun j => hdD j trivial, hcO⟩))

-- ============================================================================
-- Section 5A.2: Recursive Path Kernel, Bar Path Kernel, and Noise Decomposition
-- ============================================================================

noncomputable def pathKernel (M : Mechanism) :
    (t k : ℕ) → History t → (Fin k → ℝ × ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ
  | _, 0, _, _, _, _ => 0
  | t, k + 1, h, rep, d, y =>
    let q := M.p t h (rep 0).1 (rep 0).2
    let rep' : Fin k → ℝ × ℝ := fun j => rep j.succ
    let d' : Fin k → ℝ := fun j => d j.succ
    let y' : Fin k → ℝ := fun j => y j.succ
    q * (1 + pathKernel M (t + 1) k (extHist h (rep 0) true (y 0 + d 0 / 2)) rep' d' y') +
    (1 - q) * pathKernel M (t + 1) k (extHist h (rep 0) false (y 0 - d 0 / 2)) rep' d' y'

lemma pathKernel_nonneg (M : Mechanism) :
    ∀ k t (h : History t) (rep : Fin k → ℝ × ℝ) (d y : Fin k → ℝ),
      0 ≤ pathKernel M t k h rep d y
  | 0, _, _, _, _, _ => le_rfl
  | k + 1, t, h, rep, d, y => by
    simp only [pathKernel]
    have hq0 := M.p_nonneg t h (rep 0).1 (rep 0).2
    have hq1 := M.p_le_one t h (rep 0).1 (rep 0).2
    have h1 := pathKernel_nonneg M k (t + 1) (extHist h (rep 0) true (y 0 + d 0 / 2))
      (fun j => rep j.succ) (fun j => d j.succ) (fun j => y j.succ)
    have h2 := pathKernel_nonneg M k (t + 1) (extHist h (rep 0) false (y 0 - d 0 / 2))
      (fun j => rep j.succ) (fun j => d j.succ) (fun j => y j.succ)
    nlinarith

lemma pathKernel_le (M : Mechanism) :
    ∀ k t (h : History t) (rep : Fin k → ℝ × ℝ) (d y : Fin k → ℝ),
      pathKernel M t k h rep d y ≤ (k : ℝ)
  | 0, _, _, _, _, _ => by simp [pathKernel]
  | k + 1, t, h, rep, d, y => by
    simp only [pathKernel, Nat.cast_add, Nat.cast_one]
    have hq0 := M.p_nonneg t h (rep 0).1 (rep 0).2
    have hq1 := M.p_le_one t h (rep 0).1 (rep 0).2
    have h1 := pathKernel_le M k (t + 1) (extHist h (rep 0) true (y 0 + d 0 / 2))
      (fun j => rep j.succ) (fun j => d j.succ) (fun j => y j.succ)
    have h2 := pathKernel_le M k (t + 1) (extHist h (rep 0) false (y 0 - d 0 / 2))
      (fun j => rep j.succ) (fun j => d j.succ) (fun j => y j.succ)
    nlinarith

lemma measurable_pathKernel (M : Mechanism) :
    ∀ k t, Measurable (fun z : History t × (Fin k → ℝ × ℝ) × (Fin k → ℝ) × (Fin k → ℝ) =>
      pathKernel M t k z.1 z.2.1 z.2.2.1 z.2.2.2)
  | 0, _ => measurable_const
  | k + 1, t => by
    have hih := measurable_pathKernel M k (t + 1)
    have hq : Measurable (fun z : History t × (Fin (k + 1) → ℝ × ℝ) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) =>
        M.p t z.1 (z.2.1 0).1 (z.2.1 0).2) :=
      M.p_meas_comp t measurable_fst (by fun_prop) (by fun_prop)
    have hm1 : Measurable (fun z : History t × (Fin (k + 1) → ℝ × ℝ) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) =>
        pathKernel M (t + 1) k (extHist z.1 (z.2.1 0) true (z.2.2.2 0 + z.2.2.1 0 / 2))
          (fun j => z.2.1 j.succ) (fun j => z.2.2.1 j.succ) (fun j => z.2.2.2 j.succ)) :=
      hih.comp (show Measurable (fun z : History t × (Fin (k + 1) → ℝ × ℝ) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) =>
        (extHist z.1 (z.2.1 0) true (z.2.2.2 0 + z.2.2.1 0 / 2),
          ((fun j : Fin k => z.2.1 j.succ), ((fun j : Fin k => z.2.2.1 j.succ), (fun j : Fin k => z.2.2.2 j.succ))))) by fun_prop)
    have hm2 : Measurable (fun z : History t × (Fin (k + 1) → ℝ × ℝ) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) =>
        pathKernel M (t + 1) k (extHist z.1 (z.2.1 0) false (z.2.2.2 0 - z.2.2.1 0 / 2))
          (fun j => z.2.1 j.succ) (fun j => z.2.2.1 j.succ) (fun j => z.2.2.2 j.succ)) :=
      hih.comp (show Measurable (fun z : History t × (Fin (k + 1) → ℝ × ℝ) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) =>
        (extHist z.1 (z.2.1 0) false (z.2.2.2 0 - z.2.2.1 0 / 2),
          ((fun j : Fin k => z.2.1 j.succ), ((fun j : Fin k => z.2.2.1 j.succ), (fun j : Fin k => z.2.2.2 j.succ))))) by fun_prop)
    exact (hq.mul (measurable_const.add hm1)).add ((measurable_const.sub hq).mul hm2)

lemma integrable_gaussKernelProd {m : ℕ} {σ : ℝ} (c : Fin m → ℝ) :
    Integrable (fun y : Fin m → ℝ => gaussKernelProd σ c y) volume :=
  integrable_fintype_prod_volume m (fun k u => gaussPDF σ (c k - u)) fun k =>
    (integrable_gaussPDF σ).comp_sub_left (c k)

lemma integral_gaussKernelProd {m : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ∀ (c : Fin m → ℝ), ∫ y : Fin m → ℝ, gaussKernelProd σ c y = 1 := by
  induction m with
  | zero =>
    intro c
    have hvol0 : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac Fin.elim0 := by
      have : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := rfl
      rw [this]; ext s hs; rw [Measure.dirac_apply' _ hs]
      by_cases hm : Fin.elim0 ∈ s
      · have hs' : s = Set.univ := by ext x; simp [Subsingleton.elim x Fin.elim0, hm]
        simp [hs']
      · have hs' : s = ∅ := by ext x; simp [Subsingleton.elim x Fin.elim0, hm]
        simp [hs']
    rw [hvol0, integral_dirac]
    simp [gaussKernelProd]
  | succ m ihm =>
    intro c
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hpull := hmp.integral_comp' (g := fun p : ℝ × (Fin m → ℝ) =>
      gaussPDF σ (c 0 - p.1) * gaussKernelProd σ (fun j => c j.succ) p.2)
    have hcongr : (∫ y : Fin (m + 1) → ℝ, gaussKernelProd σ c y) =
        ∫ x : Fin (m + 1) → ℝ,
          gaussPDF σ (c 0 - (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 x).1) *
          gaussKernelProd σ (fun j => c j.succ)
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 x).2 := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [gaussKernelProd, Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail]
    rw [hcongr, hpull, Measure.volume_eq_prod,
      integral_prod_mul (f := fun x => gaussPDF σ (c 0 - x))
        (g := fun y => gaussKernelProd σ (fun j => c j.succ) y),
      integral_sub_left_eq_self (gaussPDF σ) volume (c 0),
      integral_gaussPDF hσ, ihm _, mul_one]

lemma condUtil_gauss_eq_conv (M : Mechanism) {σ : ℝ} (hσ : 0 < σ) :
    ∀ k t (h : History t) (rep : Fin k → ℝ × ℝ) (d c : Fin k → ℝ),
      condUtil M (gaussMeasure σ) t k h rep (Phi k d c) =
        ∫ y, pathKernel M t k h rep d y * gaussKernelProd σ c y
  | 0, _, _, _, _, _ => by simp [condUtil, pathKernel]
  | k + 1, t, h, rep, d, c => by
    simp only [condUtil, Phi, Phi1]
    set q := M.p t h (rep 0).1 (rep 0).2
    set rep' : Fin k → ℝ × ℝ := fun j => rep j.succ
    set d' : Fin k → ℝ := fun j => d j.succ
    set c' : Fin k → ℝ := fun j => c j.succ
    have hshift : ∀ (b : Bool) (δ : ℝ),
        (∫ ξ, condUtil M (gaussMeasure σ) (t + 1) k
            (extHist h (rep 0) b ((c 0 + δ) + ξ)) rep' (Phi k d' c') ∂(gaussMeasure σ)) =
          ∫ y0, (∫ y', pathKernel M (t + 1) k (extHist h (rep 0) b (y0 + δ)) rep' d' y' *
              gaussKernelProd σ c' y') * gaussPDF σ (c 0 - y0) := by
      intro b δ
      have h1 := integral_gaussMeasure_shift hσ (c 0)
        (fun y0 => condUtil M (gaussMeasure σ) (t + 1) k
          (extHist h (rep 0) b (y0 + δ)) rep' (Phi k d' c'))
      have hfun : (fun ξ => condUtil M (gaussMeasure σ) (t + 1) k
            (extHist h (rep 0) b ((c 0 + δ) + ξ)) rep' (Phi k d' c')) =
          fun ξ => condUtil M (gaussMeasure σ) (t + 1) k
            (extHist h (rep 0) b ((c 0 + ξ) + δ)) rep' (Phi k d' c') := by
        funext ξ
        have ha : c 0 + δ + ξ = c 0 + ξ + δ := by ring
        rw [ha]
      rw [hfun, h1]
      refine integral_congr_ae (Eventually.of_forall fun y0 => ?_)
      dsimp only
      rw [condUtil_gauss_eq_conv M hσ k (t + 1) _ rep' d' c', ← gaussPDF_even σ (y0 - c 0)]
      have hneg : -(y0 - c 0) = c 0 - y0 := by ring
      rw [hneg]; ring
    have hbranch1 := hshift true (d 0 / 2)
    have hbranch2 := hshift false (-(d 0 / 2))
    simp only [← sub_eq_add_neg] at hbranch2
    change q * (1 + ∫ ξ, condUtil M (gaussMeasure σ) (t + 1) k
        (extHist h (rep 0) true (c 0 + d 0 / 2 + ξ)) rep' (Phi k d' c') ∂(gaussMeasure σ)) +
      (1 - q) * ∫ ξ, condUtil M (gaussMeasure σ) (t + 1) k
        (extHist h (rep 0) false (c 0 - d 0 / 2 + ξ)) rep' (Phi k d' c') ∂(gaussMeasure σ) = _
    rw [hbranch1, hbranch2]
    have h1_int : Integrable (fun y0 => gaussPDF σ (c 0 - y0)) volume :=
      (integrable_gaussPDF σ).comp_sub_left (c 0)
    have h1_val : ∫ y0, gaussPDF σ (c 0 - y0) = 1 := by
      rw [integral_sub_left_eq_self (gaussPDF σ) volume (c 0), integral_gaussPDF hσ]
    have hmk_int : ∀ (b : Bool) (δ : ℝ),
        Integrable (fun p : ℝ × (Fin k → ℝ) =>
          pathKernel M (t + 1) k (extHist h (rep 0) b (p.1 + δ)) rep' d' p.2 *
            (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2)) (volume.prod volume) := by
      intro b δ
      have hm : Measurable (fun p : ℝ × (Fin k → ℝ) =>
          pathKernel M (t + 1) k (extHist h (rep 0) b (p.1 + δ)) rep' d' p.2 *
            (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2)) := by
        have hmK : Measurable (fun p : ℝ × (Fin k → ℝ) =>
            pathKernel M (t + 1) k (extHist h (rep 0) b (p.1 + δ)) rep' d' p.2) :=
          (measurable_pathKernel M k (t + 1)).comp
            (show Measurable (fun p : ℝ × (Fin k → ℝ) =>
              (extHist h (rep 0) b (p.1 + δ), (rep', (d', p.2)))) by fun_prop)
        have hmG : Measurable (fun p : ℝ × (Fin k → ℝ) =>
            gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2) := by
          unfold gaussKernelProd; fun_prop
        exact hmK.mul hmG
      have hdom : Integrable (fun p : ℝ × (Fin k → ℝ) =>
          (k : ℝ) * (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2)) (volume.prod volume) :=
        (h1_int.mul_prod (integrable_gaussKernelProd c')).const_mul (k : ℝ)
      refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pathKernel_nonneg M k (t + 1) _ _ _ _),
        abs_of_nonneg (mul_nonneg (gaussPDF_nonneg σ _) (gaussKernelProd_nonneg σ _ _))]
      exact mul_le_mul_of_nonneg_right (pathKernel_le M k (t + 1) _ _ _ _)
        (mul_nonneg (gaussPDF_nonneg σ _) (gaussKernelProd_nonneg σ _ _))
    have hint1 := hmk_int true (d 0 / 2)
    have hint2 := hmk_int false (-(d 0 / 2))
    have hq_int : Integrable (fun p : ℝ × (Fin k → ℝ) =>
        q * (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2)) (volume.prod volume) :=
      (h1_int.mul_prod (integrable_gaussKernelProd c')).const_mul q
    have hq_val : ∫ p : ℝ × (Fin k → ℝ), q * (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2)
        ∂(volume.prod volume) = q := by
      rw [integral_const_mul,
        integral_prod_mul (f := fun x => gaussPDF σ (c 0 - x)) (g := fun y => gaussKernelProd σ c' y),
        h1_val, integral_gaussKernelProd hσ c', mul_one, mul_one]
    have hprod1 : (∫ y0, (∫ y', pathKernel M (t + 1) k (extHist h (rep 0) true (y0 + d 0 / 2)) rep' d' y' *
          gaussKernelProd σ c' y') * gaussPDF σ (c 0 - y0)) =
        ∫ p : ℝ × (Fin k → ℝ), pathKernel M (t + 1) k (extHist h (rep 0) true (p.1 + d 0 / 2)) rep' d' p.2 *
          (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2) ∂(volume.prod volume) := by
      rw [integral_prod _ hint1]
      refine integral_congr_ae (Eventually.of_forall fun y0 => ?_)
      dsimp only
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y' => by ring)
    have hprod2 : (∫ y0, (∫ y', pathKernel M (t + 1) k (extHist h (rep 0) false (y0 - d 0 / 2)) rep' d' y' *
          gaussKernelProd σ c' y') * gaussPDF σ (c 0 - y0)) =
        ∫ p : ℝ × (Fin k → ℝ), pathKernel M (t + 1) k (extHist h (rep 0) false (p.1 + -(d 0 / 2))) rep' d' p.2 *
          (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2) ∂(volume.prod volume) := by
      rw [integral_prod _ hint2]
      refine integral_congr_ae (Eventually.of_forall fun y0 => ?_)
      dsimp only
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
      simp only [← sub_eq_add_neg]; ring
    rw [hprod1, hprod2]
    have hcomb : q * (1 + ∫ p : ℝ × (Fin k → ℝ),
          pathKernel M (t + 1) k (extHist h (rep 0) true (p.1 + d 0 / 2)) rep' d' p.2 *
            (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2) ∂(volume.prod volume)) +
        (1 - q) * ∫ p : ℝ × (Fin k → ℝ),
          pathKernel M (t + 1) k (extHist h (rep 0) false (p.1 + -(d 0 / 2))) rep' d' p.2 *
            (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2) ∂(volume.prod volume) =
        ∫ p : ℝ × (Fin k → ℝ),
          (q * (1 + pathKernel M (t + 1) k (extHist h (rep 0) true (p.1 + d 0 / 2)) rep' d' p.2) +
           (1 - q) * pathKernel M (t + 1) k (extHist h (rep 0) false (p.1 - d 0 / 2)) rep' d' p.2) *
          (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2) ∂(volume.prod volume) := by
      have h1 : q * (1 + ∫ p, pathKernel M (t + 1) k (extHist h (rep 0) true (p.1 + d 0 / 2)) rep' d' p.2 *
            (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2) ∂(volume.prod volume)) +
          (1 - q) * ∫ p, pathKernel M (t + 1) k (extHist h (rep 0) false (p.1 + -(d 0 / 2))) rep' d' p.2 *
            (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2) ∂(volume.prod volume) =
          (∫ p, q * (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2) ∂(volume.prod volume)) +
          (∫ p, q * (pathKernel M (t + 1) k (extHist h (rep 0) true (p.1 + d 0 / 2)) rep' d' p.2 *
            (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2)) ∂(volume.prod volume)) +
          (∫ p, (1 - q) * (pathKernel M (t + 1) k (extHist h (rep 0) false (p.1 + -(d 0 / 2))) rep' d' p.2 *
            (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2)) ∂(volume.prod volume)) := by
        rw [hq_val, integral_const_mul, integral_const_mul]; ring
      have hsum12 : Integrable (fun p : ℝ × (Fin k → ℝ) =>
          q * (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2) +
          q * (pathKernel M (t + 1) k (extHist h (rep 0) true (p.1 + d 0 / 2)) rep' d' p.2 *
            (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2))) (volume.prod volume) :=
        hq_int.add (hint1.const_mul q)
      rw [h1, ← integral_add hq_int (hint1.const_mul q),
        ← integral_add hsum12 (hint2.const_mul (1 - q))]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [← sub_eq_add_neg]; ring
    rw [hcomb]
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    rw [← Measure.volume_eq_prod, ← hmp.integral_comp' (g := fun p : ℝ × (Fin k → ℝ) =>
      (q * (1 + pathKernel M (t + 1) k (extHist h (rep 0) true (p.1 + d 0 / 2)) rep' d' p.2) +
       (1 - q) * pathKernel M (t + 1) k (extHist h (rep 0) false (p.1 - d 0 / 2)) rep' d' p.2) *
      (gaussPDF σ (c 0 - p.1) * gaussKernelProd σ c' p.2))]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [MeasurableEquiv.piFinSuccAbove_apply,
      pathKernel, gaussKernelProd, Fin.prod_univ_succ, q, rep', d', c']
    rfl

lemma integrable_qpExp {α : Type*} [MeasurableSpace α] {μ : Measure α} {ν : ℝ} (qp : QParam ν) :
    ∀ (m : ℕ) (F : (Fin m → ℝ) → α → ℝ), (∀ z, Integrable (F z) μ) →
      Integrable (fun a => qpExp qp m (fun z => F z a)) μ
  | 0, F, hF => by simpa [qpExp] using hF Fin.elim0
  | m + 1, F, hF => by
    simp only [qpExp]
    have hstep : ∀ z0 : ℝ, Integrable (fun a => qpExp qp m (fun z' => F (Fin.cons z0 z') a)) μ :=
      fun z0 => integrable_qpExp qp m (fun z' a => F (Fin.cons z0 z') a) (fun z' => hF _)
    cases qp with
    | dirac0 => simpa [qpExp1] using hstep 0
    | threePt u v q' _ _ _ _ =>
      simp only [qpExp1]
      exact (((hstep 0).const_mul _).add ((hstep (-(u : ℝ))).const_mul _)).add
        ((hstep (v : ℝ)).const_mul _)

lemma integral_qpExp_comm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ν : ℝ} (qp : QParam ν) :
    ∀ (m : ℕ) (F : (Fin m → ℝ) → α → ℝ), (∀ z, Integrable (F z) μ) →
      ∫ a, qpExp qp m (fun z => F z a) ∂μ = qpExp qp m (fun z => ∫ a, F z a ∂μ)
  | 0, F, _ => by simp [qpExp]
  | m + 1, F, hF => by
    simp only [qpExp]
    have hint : ∀ z0 : ℝ, Integrable (fun a => qpExp qp m (fun z' => F (Fin.cons z0 z') a)) μ :=
      fun z0 => integrable_qpExp qp m (fun z' a => F (Fin.cons z0 z') a) fun z' => hF _
    have hcomm : ∀ z0 : ℝ,
        ∫ a, qpExp qp m (fun z' => F (Fin.cons z0 z') a) ∂μ =
          qpExp qp m (fun z' => ∫ a, F (Fin.cons z0 z') a ∂μ) :=
      fun z0 => integral_qpExp_comm qp m (fun z' a => F (Fin.cons z0 z') a) fun z' => hF _
    cases qp with
    | dirac0 => simp only [qpExp1]; exact hcomm 0
    | threePt u v q' _ _ _ _ =>
      simp only [qpExp1]
      have h12 : Integrable (fun a =>
          (1 - (q' : ℝ) * (1 + (u : ℝ) / (v : ℝ))) *
            qpExp (QParam.threePt u v q' ‹_› ‹_› ‹_› ‹_›) m (fun z' => F (Fin.cons 0 z') a) +
          (q' : ℝ) *
            qpExp (QParam.threePt u v q' ‹_› ‹_› ‹_› ‹_›) m (fun z' => F (Fin.cons (-(u : ℝ)) z') a)) μ :=
        ((hint 0).const_mul _).add ((hint (-(u : ℝ))).const_mul _)
      rw [integral_add h12 ((hint (v : ℝ)).const_mul _),
        integral_add ((hint 0).const_mul _) ((hint (-(u : ℝ))).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        hcomm 0, hcomm (-(u : ℝ)), hcomm (v : ℝ)]

lemma condUtil_qpConvGauss_eq_qpExp {ν σ : ℝ} (hσ : 0 < σ) (qp : QParam ν) (M : Mechanism) :
    ∀ k t (h : History t) (rep : Fin k → ℝ × ℝ) (d c : Fin k → ℝ),
      condUtil M (qpConvGauss qp σ) t k h rep (Phi k d c) =
        qpExp qp k (fun z => condUtil M (gaussMeasure σ) t k h rep (Phi k d (fun j => c j + z j)))
  | 0, _, _, _, _, _ => by simp [condUtil, qpExp]
  | k + 1, t, h, rep, d, c => by
    haveI := isProbabilityMeasure_qpConvGauss hσ qp
    simp only [condUtil, qpExp, Phi, Phi1]
    set q := M.p t h (rep 0).1 (rep 0).2
    set rep' : Fin k → ℝ × ℝ := fun j => rep j.succ
    set d' : Fin k → ℝ := fun j => d j.succ
    set c' : Fin k → ℝ := fun j => c j.succ
    have hbranch : ∀ (b : Bool) (δ : ℝ),
        (∫ ξ, condUtil M (qpConvGauss qp σ) (t + 1) k
            (extHist h (rep 0) b ((c 0 + δ) + ξ)) rep' (Phi k d' c') ∂(qpConvGauss qp σ)) =
          qpExp1 qp fun z0 => qpExp qp k fun z' =>
            ∫ Z, condUtil M (gaussMeasure σ) (t + 1) k
              (extHist h (rep 0) b (((c 0 + z0) + δ) + Z)) rep'
              (Phi k d' (fun j => c' j + z' j)) ∂(gaussMeasure σ) := by
      intro b δ
      have h1 := integral_qpConvGauss hσ qp
        (fun ξ => condUtil M (qpConvGauss qp σ) (t + 1) k
          (extHist h (rep 0) b ((c 0 + δ) + ξ)) rep' (Phi k d' c'))
        (fun a => integrable_of_bounded (B := (k : ℝ))
          ((measurable_condUtil M (qpConvGauss qp σ) k (t + 1)).comp
            (show Measurable (fun Z : ℝ => (extHist h (rep 0) b ((c 0 + δ) + (a + Z)), (rep', Phi k d' c'))) by fun_prop))
          (fun Z => by
            rw [abs_of_nonneg (condUtil_nonneg M _ k (t + 1) _ _ _)]
            exact condUtil_le M _ k (t + 1) _ _ _))
      rw [h1]
      congr 1; ext z0
      have hih_in : ∀ Z : ℝ,
          condUtil M (qpConvGauss qp σ) (t + 1) k
            (extHist h (rep 0) b ((c 0 + δ) + (z0 + Z))) rep' (Phi k d' c') =
          qpExp qp k fun z' => condUtil M (gaussMeasure σ) (t + 1) k
            (extHist h (rep 0) b (((c 0 + z0) + δ) + Z)) rep'
            (Phi k d' (fun j => c' j + z' j)) := fun Z => by
        have ha : (c 0 + δ) + (z0 + Z) = ((c 0 + z0) + δ) + Z := by ring
        rw [ha]
        exact condUtil_qpConvGauss_eq_qpExp hσ qp M k (t + 1) _ rep' d' c'
      simp_rw [hih_in]
      exact integral_qpExp_comm qp k (fun z' Z => condUtil M (gaussMeasure σ) (t + 1) k
        (extHist h (rep 0) b (((c 0 + z0) + δ) + Z)) rep' (Phi k d' (fun j => c' j + z' j)))
        fun z' => integrable_of_bounded (B := (k : ℝ))
          ((measurable_condUtil M (gaussMeasure σ) k (t + 1)).comp
            (show Measurable (fun Z : ℝ => (extHist h (rep 0) b (((c 0 + z0) + δ) + Z),
              (rep', Phi k d' (fun j => c' j + z' j)))) by fun_prop))
          (fun Z => by
            rw [abs_of_nonneg (condUtil_nonneg M _ k (t + 1) _ _ _)]
            exact condUtil_le M _ k (t + 1) _ _ _)
    have hb1 := hbranch true (d 0 / 2)
    have hb2 := hbranch false (-(d 0 / 2))
    simp only [← sub_eq_add_neg] at hb2
    change q * (1 + ∫ ξ, condUtil M (qpConvGauss qp σ) (t + 1) k
        (extHist h (rep 0) true (c 0 + d 0 / 2 + ξ)) rep' (Phi k d' c') ∂(qpConvGauss qp σ)) +
      (1 - q) * ∫ ξ, condUtil M (qpConvGauss qp σ) (t + 1) k
        (extHist h (rep 0) false (c 0 - d 0 / 2 + ξ)) rep' (Phi k d' c') ∂(qpConvGauss qp σ) = _
    rw [hb1, hb2]
    have hlin : ∀ (A B : ℝ → (Fin k → ℝ) → ℝ),
        qpExp1 qp (fun z0 => qpExp qp k (fun z' => q * (1 + A z0 z') + (1 - q) * B z0 z')) =
        q * (1 + qpExp1 qp fun z0 => qpExp qp k fun z' => A z0 z') +
        (1 - q) * (qpExp1 qp fun z0 => qpExp qp k fun z' => B z0 z') := by
      intro A B
      simp_rw [qpExp_add, qpExp_const_mul, qpExp_add, qpExp_const,
        qpExp1_add, qpExp1_const_mul, qpExp1_add, qpExp1_const]
    rw [← hlin]
    simp only [Fin.cons_zero, Fin.cons_succ, Prod.mk.eta, d', c']
    rfl

noncomputable def barPathKernel (M : Mechanism) (Δ : ℝ) (t k : ℕ) (h : History t)
    (d y : Fin k → ℝ) : ℝ :=
  ∫ rep, pathKernel M t k h rep d y ∂(Measure.pi fun _ : Fin k => unifRSet Δ)

lemma barPathKernel_nonneg (M : Mechanism) (Δ : ℝ) (t k : ℕ) (h : History t)
    (d y : Fin k → ℝ) : 0 ≤ barPathKernel M Δ t k h d y :=
  integral_nonneg fun rep => pathKernel_nonneg M k t h rep d y

lemma barPathKernel_le (M : Mechanism) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d y : Fin k → ℝ) :
    barPathKernel M Δ t k h d y ≤ (k : ℝ) := by
  haveI := isProbabilityMeasure_unifRSet hΔ0 hΔ1
  exact integral_le_of_le_const (by positivity) fun rep => pathKernel_le M k t h rep d y

lemma measurable_barPathKernel (M : Mechanism) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (t k : ℕ) :
    Measurable (fun z : History t × (Fin k → ℝ) × (Fin k → ℝ) =>
      barPathKernel M Δ t k z.1 z.2.1 z.2.2) := by
  haveI := isProbabilityMeasure_unifRSet hΔ0 hΔ1
  have hm : Measurable (fun p : (History t × (Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → ℝ × ℝ) =>
      pathKernel M t k p.1.1 p.2 p.1.2.1 p.1.2.2) :=
    (measurable_pathKernel M k t).comp
      (show Measurable (fun p : (History t × (Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → ℝ × ℝ) =>
        (p.1.1, (p.2, (p.1.2.1, p.1.2.2)))) by fun_prop)
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : Fin k => unifRSet Δ)).measurable

lemma barU1_gauss_eq_conv (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ)
    (t k : ℕ) (h : History t) (d c : Fin k → ℝ) :
    barU1 M Δ (gaussMeasure σ) t k h (Phi k d c) =
      ∫ y, barPathKernel M Δ t k h d y * gaussKernelProd σ c y := by
  haveI := isProbabilityMeasure_unifRSet hΔ0 hΔ1
  unfold barU1 barPathKernel
  simp_rw [condUtil_gauss_eq_conv M hσ k t h _ d c]
  have hint : Integrable (fun p : (Fin k → ℝ × ℝ) × (Fin k → ℝ) =>
      pathKernel M t k h p.1 d p.2 * gaussKernelProd σ c p.2)
      ((Measure.pi fun _ : Fin k => unifRSet Δ).prod volume) := by
    have hm : Measurable (fun p : (Fin k → ℝ × ℝ) × (Fin k → ℝ) =>
        pathKernel M t k h p.1 d p.2 * gaussKernelProd σ c p.2) := by
      have hm1 : Measurable (fun p : (Fin k → ℝ × ℝ) × (Fin k → ℝ) => pathKernel M t k h p.1 d p.2) :=
        (measurable_pathKernel M k t).comp
          (show Measurable (fun p : (Fin k → ℝ × ℝ) × (Fin k → ℝ) => (h, (p.1, (d, p.2)))) by fun_prop)
      have hm2 : Measurable (fun p : (Fin k → ℝ × ℝ) × (Fin k → ℝ) => gaussKernelProd σ c p.2) := by
        unfold gaussKernelProd; fun_prop
      exact hm1.mul hm2
    have hdom : Integrable (fun p : (Fin k → ℝ × ℝ) × (Fin k → ℝ) =>
        (k : ℝ) * gaussKernelProd σ c p.2)
        ((Measure.pi fun _ : Fin k => unifRSet Δ).prod volume) := by
      have h1 : Integrable (fun _ : Fin k → ℝ × ℝ => (k : ℝ))
          (Measure.pi fun _ : Fin k => unifRSet Δ) := integrable_const _
      exact h1.mul_prod (integrable_gaussKernelProd c)
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pathKernel_nonneg M k t _ _ _ _),
      abs_of_nonneg (gaussKernelProd_nonneg σ _ _)]
    exact mul_le_mul_of_nonneg_right (pathKernel_le M k t _ _ _ _) (gaussKernelProd_nonneg σ _ _)
  rw [MeasureTheory.integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact integral_mul_const _ _

lemma barU1_qpConvGauss_eq_qpExp (M : Mechanism) {Δ ν σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hσ : 0 < σ) (qp : QParam ν) (t k : ℕ) (h : History t) (d c : Fin k → ℝ) :
    barU1 M Δ (qpConvGauss qp σ) t k h (Phi k d c) =
      qpExp qp k (fun z => barU1 M Δ (gaussMeasure σ) t k h (Phi k d (fun j => c j + z j))) := by
  haveI := isProbabilityMeasure_unifRSet hΔ0 hΔ1
  unfold barU1
  simp_rw [condUtil_qpConvGauss_eq_qpExp hσ qp M k t h _ d c]
  exact integral_qpExp_comm qp k (fun z rep =>
    condUtil M (gaussMeasure σ) t k h rep (Phi k d (fun j => c j + z j))) fun z =>
    integrable_of_bounded (B := (k : ℝ))
      ((measurable_condUtil M (gaussMeasure σ) k t).comp
        (show Measurable (fun rep : Fin k → ℝ × ℝ =>
          (h, (rep, Phi k d (fun j => c j + z j)))) by fun_prop))
      (fun rep => by
        rw [abs_of_nonneg (condUtil_nonneg M _ k t _ _ _)]
        exact condUtil_le M _ k t _ _ _)

-- ============================================================================
-- Section 5A.3: GoodSet, Joint Measurability, IH, and Base Case m = 1
-- ============================================================================

def GoodSet (M : Mechanism) (Δ ν : ℝ) (t m : ℕ) : Set (History t × (Fin m → ℝ × ℝ)) :=
  {p | 0 < piWeight M t p.1 →
    ∀ (qp : QParam ν) (ctx : Fin m → ℝ × ℝ), (∀ j, ctx j ∈ RSet Δ) →
      condUtil M (qpConvGauss qp (ν / 2)) t m p.1 p.2 ctx =
        barU1 M Δ (qpConvGauss qp (ν / 2)) t m p.1 ctx}

def IH (M : Mechanism) (Δ ν : ℝ) (t m : ℕ) : Prop :=
  ∀ᵐ p ∂((histMeasure Δ t).prod (Measure.pi fun _ : Fin m => volume.restrict (RSet Δ))),
    p ∈ GoodSet M Δ ν t m

lemma rat_dense_in_pi_RSet {Δ : ℝ} {m : ℕ} {f g : (Fin m → ℝ × ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ q : Fin m → ℚ × ℚ, (∀ j, (((q j).1 : ℝ), ((q j).2 : ℝ)) ∈ RSet Δ) →
      f (fun j => (((q j).1 : ℝ), ((q j).2 : ℝ))) = g (fun j => (((q j).1 : ℝ), ((q j).2 : ℝ)))) :
    ∀ ctx : Fin m → ℝ × ℝ, (∀ j, ctx j ∈ RSet Δ) → f ctx = g ctx := by
  intro ctx hctx
  have hopen : IsOpen (Set.univ.pi fun _ : Fin m => RSet Δ) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_RSet Δ
  have hmem : ctx ∈ Set.univ.pi fun _ : Fin m => RSet Δ := fun j _ => hctx j
  rcases Metric.isOpen_iff.mp hopen ctx hmem with ⟨ε₀, hε₀, hball₀⟩
  have hseq : ∀ n : ℕ, ∃ q : Fin m → ℚ × ℚ,
      (∀ j, (((q j).1 : ℝ), ((q j).2 : ℝ)) ∈ RSet Δ) ∧
      dist (fun j => (((q j).1 : ℝ), ((q j).2 : ℝ))) ctx < min ε₀ (1 / (n + 1 : ℝ)) := by
    intro n
    let δ := min ε₀ (1 / (n + 1 : ℝ))
    have hδ : 0 < δ := lt_min hε₀ (by positivity)
    have hcoord : ∀ j : Fin m, ∃ q : ℚ × ℚ,
        dist ((q.1 : ℝ), (q.2 : ℝ)) (ctx j) < δ := by
      intro j
      rcases exists_rat_btwn (show (ctx j).1 - δ < (ctx j).1 by linarith) with ⟨q1, hq1a, hq1b⟩
      rcases exists_rat_btwn (show (ctx j).2 - δ < (ctx j).2 by linarith) with ⟨q2, hq2a, hq2b⟩
      refine ⟨(q1, q2), ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hcoord
    have hdist : dist (fun j => (((q j).1 : ℝ), ((q j).2 : ℝ))) ctx < δ := by
      rw [dist_pi_lt_iff hδ]
      exact hq
    refine ⟨q, ?_, hdist⟩
    have hmem' : (fun j => (((q j).1 : ℝ), ((q j).2 : ℝ))) ∈ Set.univ.pi fun _ : Fin m => RSet Δ :=
      hball₀ (lt_of_lt_of_le hdist (min_le_left _ _))
    exact fun j => hmem' j trivial
  choose q hqR hqdist using hseq
  have htend : Tendsto (fun n => fun j : Fin m => (((q n j).1 : ℝ), ((q n j).2 : ℝ))) atTop (𝓝 ctx) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact lt_of_lt_of_le (hqdist n) ((min_le_right _ _).trans (h1.trans hN.le))
  have h1 : Tendsto (fun n => f (fun j => (((q n j).1 : ℝ), ((q n j).2 : ℝ)))) atTop (𝓝 (f ctx)) :=
    (hf.tendsto ctx).comp htend
  have h2 : Tendsto (fun n => g (fun j => (((q n j).1 : ℝ), ((q n j).2 : ℝ)))) atTop (𝓝 (g ctx)) :=
    (hg.tendsto ctx).comp htend
  have heq_seq : (fun n => f (fun j => (((q n j).1 : ℝ), ((q n j).2 : ℝ)))) =
      fun n => g (fun j => (((q n j).1 : ℝ), ((q n j).2 : ℝ))) :=
    funext fun n => heq (q n) (hqR n)
  rw [heq_seq] at h1
  exact tendsto_nhds_unique h1 h2

lemma measurableSet_GoodSet (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t m : ℕ) : MeasurableSet (GoodSet M Δ ν t m) := by
  have hσ : 0 < ν / 2 := by positivity
  let RatR : Set (Fin m → ℚ × ℚ) := {q | ∀ j, (((q j).1 : ℝ), ((q j).2 : ℝ)) ∈ RSet Δ}
  have heq : GoodSet M Δ ν t m =
      {p : History t × (Fin m → ℝ × ℝ) | ¬(0 < piWeight M t p.1)} ∪
      ⋂ (qp : QParam ν) (q : RatR),
        {p : History t × (Fin m → ℝ × ℝ) |
          condUtil M (qpConvGauss qp (ν / 2)) t m p.1 p.2 (fun j => (((q.1 j).1 : ℝ), ((q.1 j).2 : ℝ))) =
          barU1 M Δ (qpConvGauss qp (ν / 2)) t m p.1 (fun j => (((q.1 j).1 : ℝ), ((q.1 j).2 : ℝ)))} := by
    ext p
    simp only [GoodSet, mem_setOf_eq, mem_union, mem_iInter]
    constructor
    · intro hp
      by_cases hpi : 0 < piWeight M t p.1
      · exact Or.inr fun qp q => hp hpi qp _ q.2
      · exact Or.inl hpi
    · rintro (hnpi | hall) hpi qp ctx hctx
      · exact absurd hpi hnpi
      · exact rat_dense_in_pi_RSet (continuous_condUtil_ctx hσ qp M t m p.1 p.2)
          (continuous_barU1_ctx hΔ0 hΔ1 hσ qp M t m p.1)
          (fun q hq => hall qp ⟨q, hq⟩) ctx hctx
  rw [heq]
  have h1 : MeasurableSet {p : History t × (Fin m → ℝ × ℝ) | ¬(0 < piWeight M t p.1)} :=
    (measurableSet_lt measurable_const ((measurable_piWeight M t).comp measurable_fst)).compl
  refine h1.union (MeasurableSet.iInter fun qp => MeasurableSet.iInter fun q => ?_)
  haveI := isProbabilityMeasure_qpConvGauss hσ qp
  have hm1 : Measurable (fun p : History t × (Fin m → ℝ × ℝ) =>
      condUtil M (qpConvGauss qp (ν / 2)) t m p.1 p.2 (fun j => (((q.1 j).1 : ℝ), ((q.1 j).2 : ℝ)))) :=
    (measurable_condUtil M (qpConvGauss qp (ν / 2)) m t).comp
      (show Measurable (fun p : History t × (Fin m → ℝ × ℝ) =>
        (p.1, (p.2, fun j => (((q.1 j).1 : ℝ), ((q.1 j).2 : ℝ))))) by fun_prop)
  have hm2 : Measurable (fun p : History t × (Fin m → ℝ × ℝ) =>
      barU1 M Δ (qpConvGauss qp (ν / 2)) t m p.1 (fun j => (((q.1 j).1 : ℝ), ((q.1 j).2 : ℝ)))) :=
    (measurable_barU1 M hΔ0 hΔ1 (qpConvGauss qp (ν / 2)) t m).comp
      (show Measurable (fun p : History t × (Fin m → ℝ × ℝ) =>
        (p.1, fun j => (((q.1 j).1 : ℝ), ((q.1 j).2 : ℝ)))) by fun_prop)
  exact measurableSet_eq_fun hm1 hm2

-- Base case m = 1: `IH M Δ ν t 1`
lemma ih_base_one (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    {t : ℕ} (hNE : IsTruthfulNE M Δ ν (t + 1)) :
    IH M Δ ν t 1 := by
  have hσ : 0 < ν / 2 := by positivity
  have hG_sg : IsSubGaussian ν (gaussMeasure (ν / 2)) := by
    simpa [qpConvGauss_dirac0 hσ] using qpConvGauss_isSubGaussian hν QParam.dirac0
  have hG_eq : gaussMeasure (ν / 2) =
      volume.withDensity (fun r => ENNReal.ofReal (gaussPDF (ν / 2) r)) := by
    rw [gaussMeasure, gaussianReal_of_var_ne_zero _ (gaussVar_ne_zero hσ)]; rfl
  -- Step 1: Extract a.e. IC inequalities for Arm 1, Arm 2, and ties under `histMeasure Δ t`.
  have hIC1_all : ∀ᵐ h ∂(histMeasure Δ t), 0 < piWeight M t h →
      ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
        M.p t h q.2 q.1.2 ≤ M.p t h q.1.1 q.1.2 := by
    have hset : MeasurableSet {z : History t × (ℝ × ℝ) × ℝ |
        0 < piWeight M t z.1 → M.p t z.1 z.2.2 z.2.1.2 ≤ M.p t z.1 z.2.1.1 z.2.1.2} := by
      have hm1 : Measurable (fun z : History t × (ℝ × ℝ) × ℝ => piWeight M t z.1) :=
        (measurable_piWeight M t).comp measurable_fst
      have hm2 : Measurable (fun z : History t × (ℝ × ℝ) × ℝ => M.p t z.1 z.2.2 z.2.1.2) :=
        M.p_meas_comp t measurable_fst (by fun_prop) (by fun_prop)
      have hm3 : Measurable (fun z : History t × (ℝ × ℝ) × ℝ => M.p t z.1 z.2.1.1 z.2.1.2) :=
        M.p_meas_comp t measurable_fst (by fun_prop) (by fun_prop)
      convert (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm1).compl.union
        (measurableSet_le hm2 hm3) using 1
      ext z; simp [imp_iff_not_or]
    have hpi_pref : (Measure.pi fun _ : Fin t => volume.restrict (RSet Δ)) =
        (volume : Measure (Fin t → ℝ × ℝ)).restrict (Set.univ.pi fun _ : Fin t => RSet Δ) :=
      (Measure.restrict_pi_pi _ _).symm
    have hprod_ae : ∀ᵐ z ∂((histMeasure Δ t).prod
        ((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1)))),
        0 < piWeight M t z.1 → M.p t z.1 z.2.2 z.2.1.2 ≤ M.p t z.1 z.2.1.1 z.2.1.2 := by
      have hswap_meas : MeasurableSet
          {p : ((ℝ × ℝ) × ℝ) × History t |
            0 < piWeight M t p.2 → M.p t p.2 p.1.2 p.1.1.2 ≤ M.p t p.2 p.1.1.1 p.1.1.2} :=
        hset.preimage measurable_swap
      suffices hs : ∀ᵐ p ∂(((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))).prod
          (histMeasure Δ t)),
          0 < piWeight M t p.2 → M.p t p.2 p.1.2 p.1.1.2 ≤ M.p t p.2 p.1.1.1 p.1.1.2 by
        exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs
      rw [Measure.ae_prod_iff_ae_ae hswap_meas]
      have hq_mem : ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
          q.1 ∈ RSet Δ ∧ q.2 ∈ Ioo (-1 : ℝ) 1 :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_RSet Δ))).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo))
      filter_upwards [hq_mem] with q ⟨hq1, hq2⟩
      have hinner_meas : MeasurableSet
          {h : History t | 0 < piWeight M t h → M.p t h q.2 q.1.2 ≤ M.p t h q.1.1 q.1.2} :=
        hswap_meas.preimage measurable_prodMk_left
      rw [histMeasure, Measure.ae_prod_iff_ae_ae hinner_meas]
      rw [hpi_pref, ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_RSet Δ)]
      refine Eventually.of_forall fun pref hpref => ?_
      have hcond := cond_IC1_ae M (k := 0) hNE hG_sg (measurable_gaussPDF _) (gaussPDF_pos hσ)
        (integrable_gaussPDF _) (integral_gaussPDF hσ) hG_eq
        pref (fun s => RSet_subset_admissible hΔ0 (hpref s trivial))
        (fun _ => q.1) (fun _ => RSet_subset_admissible hΔ0 hq1)
        q.2 (Ioo_subset_Icc_self hq2)
      filter_upwards [hcond] with ph hph hpi
      simpa [condUtil_one, Fin.cons_zero] using hph hpi
    filter_upwards [Measure.ae_ae_of_ae_prod hprod_ae] with h hh hpi
    filter_upwards [hh] with q hq
    exact hq hpi
  have hIC2_all : ∀ᵐ h ∂(histMeasure Δ t), 0 < piWeight M t h →
      ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
        M.p t h q.1.1 q.1.2 ≤ M.p t h q.1.1 q.2 := by
    have hset : MeasurableSet {z : History t × (ℝ × ℝ) × ℝ |
        0 < piWeight M t z.1 → M.p t z.1 z.2.1.1 z.2.1.2 ≤ M.p t z.1 z.2.1.1 z.2.2} := by
      have hm1 : Measurable (fun z : History t × (ℝ × ℝ) × ℝ => piWeight M t z.1) :=
        (measurable_piWeight M t).comp measurable_fst
      have hm2 : Measurable (fun z : History t × (ℝ × ℝ) × ℝ => M.p t z.1 z.2.1.1 z.2.1.2) :=
        M.p_meas_comp t measurable_fst (by fun_prop) (by fun_prop)
      have hm3 : Measurable (fun z : History t × (ℝ × ℝ) × ℝ => M.p t z.1 z.2.1.1 z.2.2) :=
        M.p_meas_comp t measurable_fst (by fun_prop) (by fun_prop)
      convert (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm1).compl.union
        (measurableSet_le hm2 hm3) using 1
      ext z; simp [imp_iff_not_or]
    have hpi_pref : (Measure.pi fun _ : Fin t => volume.restrict (RSet Δ)) =
        (volume : Measure (Fin t → ℝ × ℝ)).restrict (Set.univ.pi fun _ : Fin t => RSet Δ) :=
      (Measure.restrict_pi_pi _ _).symm
    have hswap_meas : MeasurableSet
        {p : ((ℝ × ℝ) × ℝ) × History t |
          0 < piWeight M t p.2 → M.p t p.2 p.1.1.1 p.1.1.2 ≤ M.p t p.2 p.1.1.1 p.1.2} :=
      hset.preimage measurable_swap
    have hs : ∀ᵐ p ∂(((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))).prod
        (histMeasure Δ t)),
        0 < piWeight M t p.2 → M.p t p.2 p.1.1.1 p.1.1.2 ≤ M.p t p.2 p.1.1.1 p.1.2 := by
      rw [Measure.ae_prod_iff_ae_ae hswap_meas]
      have hq_mem : ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
          q.1 ∈ RSet Δ ∧ q.2 ∈ Ioo (-1 : ℝ) 1 :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_RSet Δ))).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo))
      filter_upwards [hq_mem] with q ⟨hq1, hq2⟩
      have hinner_meas : MeasurableSet
          {h : History t | 0 < piWeight M t h → M.p t h q.1.1 q.1.2 ≤ M.p t h q.1.1 q.2} :=
        hswap_meas.preimage measurable_prodMk_left
      rw [histMeasure, Measure.ae_prod_iff_ae_ae hinner_meas]
      rw [hpi_pref, ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_RSet Δ)]
      refine Eventually.of_forall fun pref hpref => ?_
      have hcond := cond_IC2_ae M (k := 0) hNE hG_sg (measurable_gaussPDF _) (gaussPDF_pos hσ)
        (integrable_gaussPDF _) (integral_gaussPDF hσ) hG_eq
        pref (fun s => RSet_subset_admissible hΔ0 (hpref s trivial))
        (fun _ => q.1) (fun _ => RSet_subset_admissible hΔ0 hq1)
        q.2 (Ioo_subset_Icc_self hq2)
      filter_upwards [hcond] with ph hph hpi
      simpa [condUtil_one, Fin.cons_zero] using hph hpi
    filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs)]
      with h hh hpi
    filter_upwards [hh] with q hq
    exact hq hpi
  let J : Set ℝ := Ioo (-1 + Δ) (1 - Δ)
  have hTie_all : ∀ᵐ h ∂(histMeasure Δ t), 0 < piWeight M t h →
      ∀ᵐ q ∂((volume.restrict J).prod ((volume.restrict (Ioo (-1 : ℝ) 1)).prod
          (volume.restrict (Ioo (-1 : ℝ) 1)))),
        M.p t h q.2.1 q.1 ≤ M.p t h q.1 q.1 ∧ M.p t h q.1 q.1 ≤ M.p t h q.1 q.2.2 := by
    have hset : MeasurableSet {z : History t × ℝ × ℝ × ℝ |
        0 < piWeight M t z.1 →
          M.p t z.1 z.2.2.1 z.2.1 ≤ M.p t z.1 z.2.1 z.2.1 ∧
          M.p t z.1 z.2.1 z.2.1 ≤ M.p t z.1 z.2.1 z.2.2.2} := by
      have hm0 : Measurable (fun z : History t × ℝ × ℝ × ℝ => piWeight M t z.1) :=
        (measurable_piWeight M t).comp measurable_fst
      have hm1 : Measurable (fun z : History t × ℝ × ℝ × ℝ => M.p t z.1 z.2.2.1 z.2.1) :=
        M.p_meas_comp t measurable_fst (by fun_prop) (by fun_prop)
      have hm2 : Measurable (fun z : History t × ℝ × ℝ × ℝ => M.p t z.1 z.2.1 z.2.1) :=
        M.p_meas_comp t measurable_fst (by fun_prop) (by fun_prop)
      have hm3 : Measurable (fun z : History t × ℝ × ℝ × ℝ => M.p t z.1 z.2.1 z.2.2.2) :=
        M.p_meas_comp t measurable_fst (by fun_prop) (by fun_prop)
      convert (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm0).compl.union
        ((measurableSet_le hm1 hm2).inter (measurableSet_le hm2 hm3)) using 1
      ext z; simp [imp_iff_not_or]
    have hpi_pref : (Measure.pi fun _ : Fin t => volume.restrict (RSet Δ)) =
        (volume : Measure (Fin t → ℝ × ℝ)).restrict (Set.univ.pi fun _ : Fin t => RSet Δ) :=
      (Measure.restrict_pi_pi _ _).symm
    have hswap_meas : MeasurableSet
        {p : (ℝ × ℝ × ℝ) × History t |
          0 < piWeight M t p.2 →
            M.p t p.2 p.1.2.1 p.1.1 ≤ M.p t p.2 p.1.1 p.1.1 ∧
            M.p t p.2 p.1.1 p.1.1 ≤ M.p t p.2 p.1.1 p.1.2.2} :=
      hset.preimage measurable_swap
    have hs : ∀ᵐ p ∂(((volume.restrict J).prod ((volume.restrict (Ioo (-1 : ℝ) 1)).prod
          (volume.restrict (Ioo (-1 : ℝ) 1)))).prod (histMeasure Δ t)),
        0 < piWeight M t p.2 →
          M.p t p.2 p.1.2.1 p.1.1 ≤ M.p t p.2 p.1.1 p.1.1 ∧
          M.p t p.2 p.1.1 p.1.1 ≤ M.p t p.2 p.1.1 p.1.2.2 := by
      rw [Measure.ae_prod_iff_ae_ae hswap_meas]
      have hq_mem : ∀ᵐ q ∂((volume.restrict J).prod ((volume.restrict (Ioo (-1 : ℝ) 1)).prod
            (volume.restrict (Ioo (-1 : ℝ) 1)))),
          q.1 ∈ J ∧ q.2.1 ∈ Ioo (-1 : ℝ) 1 ∧ q.2.2 ∈ Ioo (-1 : ℝ) 1 := by
        have h1 : ∀ᵐ q ∂((volume.restrict J).prod ((volume.restrict (Ioo (-1 : ℝ) 1)).prod
            (volume.restrict (Ioo (-1 : ℝ) 1)))), q.1 ∈ J :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_Ioo (a := -1 + Δ) (b := 1 - Δ)))
        have h2 : ∀ᵐ q ∂((volume.restrict J).prod ((volume.restrict (Ioo (-1 : ℝ) 1)).prod
            (volume.restrict (Ioo (-1 : ℝ) 1)))), q.2.1 ∈ Ioo (-1 : ℝ) 1 ∧ q.2.2 ∈ Ioo (-1 : ℝ) 1 :=
          Measure.quasiMeasurePreserving_snd.ae
            ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
              (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)))
        exact h1.and h2
      filter_upwards [hq_mem] with q ⟨hqJ, hqx', hqy'⟩
      have hinner_meas : MeasurableSet {h : History t |
          0 < piWeight M t h →
            M.p t h q.2.1 q.1 ≤ M.p t h q.1 q.1 ∧ M.p t h q.1 q.1 ≤ M.p t h q.1 q.2.2} :=
        hswap_meas.preimage measurable_prodMk_left
      rw [histMeasure, Measure.ae_prod_iff_ae_ae hinner_meas]
      rw [hpi_pref, ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_RSet Δ)]
      refine Eventually.of_forall fun pref hpref => ?_
      have htie : AdmissiblePair Δ q.1 q.1 :=
        tie_admissible (show q.1 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hqJ.1], by linarith [hqJ.2]⟩)
      have hc1 := cond_IC1_ae M (k := 0) hNE hG_sg (measurable_gaussPDF _) (gaussPDF_pos hσ)
        (integrable_gaussPDF _) (integral_gaussPDF hσ) hG_eq
        pref (fun s => RSet_subset_admissible hΔ0 (hpref s trivial))
        (fun _ => (q.1, q.1)) (fun _ => htie) q.2.1 (Ioo_subset_Icc_self hqx')
      have hc2 := cond_IC2_ae M (k := 0) hNE hG_sg (measurable_gaussPDF _) (gaussPDF_pos hσ)
        (integrable_gaussPDF _) (integral_gaussPDF hσ) hG_eq
        pref (fun s => RSet_subset_admissible hΔ0 (hpref s trivial))
        (fun _ => (q.1, q.1)) (fun _ => htie) q.2.2 (Ioo_subset_Icc_self hqy')
      filter_upwards [hc1, hc2] with ph h1 h2 hpi
      exact ⟨by simpa [condUtil_one, Fin.cons_zero] using h1 hpi,
             by simpa [condUtil_one, Fin.cons_zero] using h2 hpi⟩
    filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs)]
      with h hh hpi
    filter_upwards [hh] with q hq
    exact hq hpi
  -- Step 2: For each good history `h` with `piWeight M t h > 0`, show `M.p t h` is a.e. constant on `RSet Δ`.
  have hGS_meas : MeasurableSet {p : History t × (Fin 1 → ℝ × ℝ) | p ∈ GoodSet M Δ ν t 1} :=
    measurableSet_GoodSet M hΔ0 hΔ1 hν t 1
  rw [IH, Measure.ae_prod_iff_ae_ae hGS_meas]
  filter_upwards [hIC1_all, hIC2_all, hTie_all] with h hic1 hic2 htie
  by_cases hpi : 0 < piWeight M t h
  · specialize hic1 hpi; specialize hic2 hpi; specialize htie hpi
    -- Local box constancy inside `RSet Δ`
    have hlocal : ∀ a b c d : ℝ, a < b → c < d → Ioo a b ×ˢ Ioo c d ⊆ RSet Δ →
        ∃ val : ℝ, ∀ᵐ p ∂(volume.restrict (Ioo a b ×ˢ Ioo c d)), M.p t h p.1 p.2 = val := by
      intro a b c d hab hcd hsub
      have hab_sub : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := fun x hx => by
        have hmem := hsub (show (x, (c + d) / 2) ∈ Ioo a b ×ˢ Ioo c d from ⟨hx, by linarith, by linarith⟩)
        rcases hmem with h1 | h1 <;> exact h1.1
      have hcd_sub : Ioo c d ⊆ Ioo (-1 : ℝ) 1 := fun y hy => by
        have hmem := hsub (show ((a + b) / 2, y) ∈ Ioo a b ×ˢ Ioo c d from ⟨⟨by linarith, by linarith⟩, hy⟩)
        rcases hmem with h1 | h1 <;> exact h1.2.1
      -- Horizontal constancy on `Ioo a b ×ˢ Ioo c d`:
      have hhor : ∀ᵐ p ∂((volume.restrict (Ioo a b ×ˢ Ioo c d)).prod (volume.restrict (Ioo a b))),
          M.p t h p.2 p.1.2 ≤ M.p t h p.1.1 p.1.2 := by
        have hle : ((volume.restrict (Ioo a b ×ˢ Ioo c d)).prod (volume.restrict (Ioo a b))) ≤
            ((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) :=
          measure_prod_mono (Measure.restrict_mono hsub le_rfl) (Measure.restrict_mono hab_sub le_rfl)
        exact ae_mono hle hic1
      have hhor_sym : ∀ᵐ q ∂((volume.restrict (Ioo a b)).prod
          ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo a b)))),
          M.p t h q.2.2 q.2.1 = M.p t h q.1 q.2.1 := by
        have h1 : ∀ᵐ q ∂((volume.restrict (Ioo a b)).prod
            ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo a b)))),
            M.p t h q.2.2 q.2.1 ≤ M.p t h q.1 q.2.1 := by
          have hprod : (volume : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo c d) =
              (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)) := by
            rw [Measure.prod_restrict]; rfl
          rw [hprod] at hhor
          have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo a b))
            (volume.restrict (Ioo c d)) (volume.restrict (Ioo a b))
          exact hmp.symm.quasiMeasurePreserving.ae hhor
        let sw : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.2.2, q.2.1, q.1)
        have hmp_sw : MeasurePreserving sw
            ((volume.restrict (Ioo a b)).prod ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo a b))))
            ((volume.restrict (Ioo a b)).prod ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo a b)))) := by
          have h1s := Measure.measurePreserving_swap (μ := volume.restrict (Ioo c d)) (ν := volume.restrict (Ioo a b))
          have h1s' := Measure.measurePreserving_swap (μ := volume.restrict (Ioo a b)) (ν := volume.restrict (Ioo c d))
          have h2s := measurePreserving_prodAssoc (volume.restrict (Ioo a b)) (volume.restrict (Ioo a b)) (volume.restrict (Ioo c d))
          have h3s := Measure.measurePreserving_swap (μ := volume.restrict (Ioo a b)) (ν := volume.restrict (Ioo a b))
          have hsw_eq : sw =
              (Prod.map id Prod.swap) ∘ (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ) ∘
              (Prod.map Prod.swap id) ∘ (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm ∘
              (Prod.map id Prod.swap) := by
            funext ⟨x, y, x'⟩; rfl
          rw [hsw_eq]
          exact ((MeasurePreserving.id _).prod h1s').comp
            (h2s.comp ((h3s.prod (MeasurePreserving.id _)).comp
              (h2s.symm.comp ((MeasurePreserving.id _).prod h1s))))
        have h2 : ∀ᵐ q ∂((volume.restrict (Ioo a b)).prod
            ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo a b)))),
            M.p t h q.1 q.2.1 ≤ M.p t h q.2.2 q.2.1 :=
          hmp_sw.quasiMeasurePreserving.ae h1
        filter_upwards [h1, h2] with q hle1 hle2
        exact le_antisymm hle1 hle2
      have hhor_ae := Measure.ae_ae_of_ae_prod hhor_sym
      have hne_ab : volume.restrict (Ioo a b) ≠ 0 := by
        intro h0
        have hpos : 0 < volume (Ioo a b) := by rw [Real.volume_Ioo]; simp [hab]
        have : volume.restrict (Ioo a b) Set.univ = 0 := by rw [h0]; rfl
        rw [Measure.restrict_apply_univ] at this; exact hpos.ne' this
      haveI : NeZero (volume.restrict (Ioo a b)) := ⟨hne_ab⟩
      rcases hhor_ae.exists with ⟨x₀, hx₀⟩
      have hind1 : ∀ᵐ p ∂(volume.restrict (Ioo a b ×ˢ Ioo c d)),
          M.p t h p.1 p.2 = M.p t h x₀ p.2 := by
        have hprod : (volume : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo c d) =
            (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)) := by
          rw [Measure.prod_restrict]; rfl
        rw [hprod]
        exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hx₀
      -- Vertical constancy on `Ioo a b ×ˢ Ioo c d`:
      have hver : ∀ᵐ p ∂((volume.restrict (Ioo a b ×ˢ Ioo c d)).prod (volume.restrict (Ioo c d))),
          M.p t h p.1.1 p.1.2 ≤ M.p t h p.1.1 p.2 := by
        have hle : ((volume.restrict (Ioo a b ×ˢ Ioo c d)).prod (volume.restrict (Ioo c d))) ≤
            ((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) :=
          measure_prod_mono (Measure.restrict_mono hsub le_rfl) (Measure.restrict_mono hcd_sub le_rfl)
        exact ae_mono hle hic2
      have hver_sym : ∀ᵐ q ∂((volume.restrict (Ioo c d)).prod
          ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)))),
          M.p t h q.2.1 q.1 = M.p t h q.2.1 q.2.2 := by
        have hprod : (volume : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo c d) =
            (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)) := by
          rw [Measure.prod_restrict]; rfl
        rw [hprod] at hver
        let e : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun q => ((q.2.1, q.1), q.2.2)
        have hmpe : MeasurePreserving e
            ((volume.restrict (Ioo c d)).prod ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))))
            (((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))).prod (volume.restrict (Ioo c d))) := by
          have heq : e = (Prod.map Prod.swap id) ∘
              (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm := by
            funext ⟨y, x, y'⟩; rfl
          rw [heq]
          exact ((Measure.measurePreserving_swap).prod (MeasurePreserving.id _)).comp
            (measurePreserving_prodAssoc _ _ _).symm
        have h1 : ∀ᵐ q ∂((volume.restrict (Ioo c d)).prod
            ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)))),
            M.p t h q.2.1 q.1 ≤ M.p t h q.2.1 q.2.2 :=
          hmpe.quasiMeasurePreserving.ae hver
        let e2 : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun q => ((q.2.1, q.2.2), q.1)
        have hmpe2 : MeasurePreserving e2
            ((volume.restrict (Ioo c d)).prod ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))))
            (((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))).prod (volume.restrict (Ioo c d))) := by
          have heq : e2 = Prod.swap := by funext ⟨y, x, y'⟩; rfl
          rw [heq]; exact Measure.measurePreserving_swap
        have h2 : ∀ᵐ q ∂((volume.restrict (Ioo c d)).prod
            ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)))),
            M.p t h q.2.1 q.2.2 ≤ M.p t h q.2.1 q.1 :=
          hmpe2.quasiMeasurePreserving.ae hver
        filter_upwards [h1, h2] with q hle1 hle2
        exact le_antisymm hle1 hle2
      have hver_ae := Measure.ae_ae_of_ae_prod hver_sym
      have hne_cd : volume.restrict (Ioo c d) ≠ 0 := by
        intro h0
        have hpos : 0 < volume (Ioo c d) := by rw [Real.volume_Ioo]; simp [hcd]
        have : volume.restrict (Ioo c d) Set.univ = 0 := by rw [h0]; rfl
        rw [Measure.restrict_apply_univ] at this; exact hpos.ne' this
      haveI : NeZero (volume.restrict (Ioo c d)) := ⟨hne_cd⟩
      rcases hver_ae.exists with ⟨y₀, hy₀⟩
      have hind2 : ∀ᵐ p ∂(volume.restrict (Ioo a b ×ˢ Ioo c d)),
          M.p t h p.1 p.2 = M.p t h p.1 y₀ := by
        have hprod : (volume : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo c d) =
            (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)) := by
          rw [Measure.prod_restrict]; rfl
        rw [hprod]
        filter_upwards [hy₀] with p hp; exact hp.symm
      exact ae_const_on_box_of_indep hab (fun p => M.p t h p.1 p.2)
        (fun y => M.p t h x₀ y) (fun x => M.p t h x y₀) hind1 hind2
    -- Patch over `RPlus Δ` and `RMinus Δ` via connectedness!
    obtain ⟨cP, hcP⟩ := ae_const_on_open_connected_of_boxes (isOpen_RPlus Δ)
      (convex_RPlus Δ).isPreconnected (RPlus_nonempty hΔ0 hΔ1) (fun p => M.p t h p.1 p.2)
      (fun a b c d hab hcd hsub => hlocal a b c d hab hcd (hsub.trans subset_union_left))
    obtain ⟨cM, hcM⟩ := ae_const_on_open_connected_of_boxes (isOpen_RMinus Δ)
      (convex_RMinus Δ).isPreconnected (RMinus_nonempty hΔ0 hΔ1) (fun p => M.p t h p.1 p.2)
      (fun a b c d hab hcd hsub => hlocal a b c d hab hcd (hsub.trans subset_union_right))
    -- Tie bridge: show `cP = cM` using `htie` on `J = Ioo (-1 + Δ) (1 - Δ)`!
    have hc_eq : cP = cM := by
      have hJ_ne : volume.restrict J ≠ 0 := by
        intro h0
        have hpos : 0 < volume J := by rw [Real.volume_Ioo]; simp [show -1 + Δ < 1 - Δ by linarith]
        have : volume.restrict J Set.univ = 0 := by rw [h0]; rfl
        rw [Measure.restrict_apply_univ] at this; exact hpos.ne' this
      haveI : NeZero (volume.restrict J) := ⟨hJ_ne⟩
      -- Push `hcP` and `hcM` along horizontal/vertical slices for a.e. `μ ∈ J`
      have hP_hor : ∀ᵐ μ ∂(volume.restrict J), ∀ᵐ x' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
          (x', μ) ∈ RPlus Δ → M.p t h x' μ = cP := by
        have h1 : ∀ᵐ p ∂((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict J)),
            p ∈ RPlus Δ → M.p t h p.1 p.2 = cP := by
          have hle : (volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict J) ≤
              (volume : Measure (ℝ × ℝ)) := by
            rw [Measure.prod_restrict]; exact Measure.restrict_le_self
          have hcP' : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ RPlus Δ → M.p t h p.1 p.2 = cP :=
            (ae_restrict_iff' (measurableSet_RPlus Δ)).mp hcP
          exact ae_mono hle hcP'
        exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)
      have hP_ver : ∀ᵐ μ ∂(volume.restrict J), ∀ᵐ y' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
          (μ, y') ∈ RPlus Δ → M.p t h μ y' = cP := by
        have h1 : ∀ᵐ p ∂((volume.restrict J).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
            p ∈ RPlus Δ → M.p t h p.1 p.2 = cP := by
          have hle : (volume.restrict J).prod (volume.restrict (Ioo (-1 : ℝ) 1)) ≤
              (volume : Measure (ℝ × ℝ)) := by
            rw [Measure.prod_restrict]; exact Measure.restrict_le_self
          exact ae_mono hle ((ae_restrict_iff' (measurableSet_RPlus Δ)).mp hcP)
        exact Measure.ae_ae_of_ae_prod h1
      have hM_hor : ∀ᵐ μ ∂(volume.restrict J), ∀ᵐ x' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
          (x', μ) ∈ RMinus Δ → M.p t h x' μ = cM := by
        have h1 : ∀ᵐ p ∂((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict J)),
            p ∈ RMinus Δ → M.p t h p.1 p.2 = cM := by
          have hle : (volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict J) ≤
              (volume : Measure (ℝ × ℝ)) := by
            rw [Measure.prod_restrict]; exact Measure.restrict_le_self
          exact ae_mono hle ((ae_restrict_iff' (measurableSet_RMinus Δ)).mp hcM)
        exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)
      have hM_ver : ∀ᵐ μ ∂(volume.restrict J), ∀ᵐ y' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
          (μ, y') ∈ RMinus Δ → M.p t h μ y' = cM := by
        have h1 : ∀ᵐ p ∂((volume.restrict J).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
            p ∈ RMinus Δ → M.p t h p.1 p.2 = cM := by
          have hle : (volume.restrict J).prod (volume.restrict (Ioo (-1 : ℝ) 1)) ≤
              (volume : Measure (ℝ × ℝ)) := by
            rw [Measure.prod_restrict]; exact Measure.restrict_le_self
          exact ae_mono hle ((ae_restrict_iff' (measurableSet_RMinus Δ)).mp hcM)
        exact Measure.ae_ae_of_ae_prod h1
      have htie_ae := Measure.ae_ae_of_ae_prod htie
      have hμ_all := (ae_restrict_mem (measurableSet_Ioo (a := -1 + Δ) (b := 1 - Δ))).and
        (htie_ae.and (hP_hor.and (hP_ver.and (hM_hor.and hM_ver))))
      rcases hμ_all.exists with ⟨μ, hμJ, hμtie, hPh, hPv, hMh, hMv⟩
      -- For fixed `μ ∈ J = (-1+Δ, 1-Δ)`, both open intervals `Iup = (μ+Δ, min 1 (μ+1))`
      -- and `Idn = (max (-1) (μ-1), μ-Δ)` are nonempty subsets of `(-1, 1)`!
      let Iup : Set ℝ := Ioo (μ + Δ) (min 1 (μ + 1))
      let Idn : Set ℝ := Ioo (max (-1) (μ - 1)) (μ - Δ)
      have hIup_lt : μ + Δ < min 1 (μ + 1) := lt_min (by linarith [hμJ.2]) (by linarith)
      have hIdn_lt : max (-1) (μ - 1) < μ - Δ := max_lt (by linarith [hμJ.1]) (by linarith)
      have hIup_sub : Iup ⊆ Ioo (-1 : ℝ) 1 := fun x hx =>
        ⟨by linarith [hx.1, hμJ.1], lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
      have hIdn_sub : Idn ⊆ Ioo (-1 : ℝ) 1 := fun y hy =>
        ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, by linarith [hy.2, hμJ.2]⟩
      have hIup_ne : volume.restrict Iup ≠ 0 := by
        intro h0
        have hpos : 0 < volume Iup := by rw [Real.volume_Ioo]; simp [hIup_lt]
        have : volume.restrict Iup Set.univ = 0 := by rw [h0]; rfl
        rw [Measure.restrict_apply_univ] at this; exact hpos.ne' this
      have hIdn_ne : volume.restrict Idn ≠ 0 := by
        intro h0
        have hpos : 0 < volume Idn := by rw [Real.volume_Ioo]; simp [hIdn_lt]
        have : volume.restrict Idn Set.univ = 0 := by rw [h0]; rfl
        rw [Measure.restrict_apply_univ] at this; exact hpos.ne' this
      haveI : NeZero (volume.restrict Iup) := ⟨hIup_ne⟩
      haveI : NeZero (volume.restrict Idn) := ⟨hIdn_ne⟩
      -- Pick `(x', y') ∈ Iup × Idn` to sandwich `cP ≤ M.p t h μ μ ≤ cP`
      have hpair1 : ∀ᵐ p ∂((volume.restrict Iup).prod (volume.restrict Idn)),
          p.1 ∈ Iup ∧ p.2 ∈ Idn ∧
          M.p t h p.1 μ ≤ M.p t h μ μ ∧ M.p t h μ μ ≤ M.p t h μ p.2 ∧
          ((p.1, μ) ∈ RPlus Δ → M.p t h p.1 μ = cP) ∧
          ((μ, p.2) ∈ RPlus Δ → M.p t h μ p.2 = cP) := by
        have hle : (volume.restrict Iup).prod (volume.restrict Idn) ≤
            (volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 1)) :=
          measure_prod_mono (Measure.restrict_mono hIup_sub le_rfl)
            (Measure.restrict_mono hIdn_sub le_rfl)
        have h1 : ∀ᵐ p ∂((volume.restrict Iup).prod (volume.restrict Idn)), p.1 ∈ Iup :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (isOpen_Ioo : IsOpen Iup).measurableSet)
        have h2 : ∀ᵐ p ∂((volume.restrict Iup).prod (volume.restrict Idn)), p.2 ∈ Idn :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (isOpen_Ioo : IsOpen Idn).measurableSet)
        have h3 := ae_mono hle hμtie
        have h4 : ∀ᵐ p ∂((volume.restrict Iup).prod (volume.restrict Idn)),
            (p.1, μ) ∈ RPlus Δ → M.p t h p.1 μ = cP :=
          Measure.quasiMeasurePreserving_fst.ae (ae_mono (Measure.restrict_mono hIup_sub le_rfl) hPh)
        have h5 : ∀ᵐ p ∂((volume.restrict Iup).prod (volume.restrict Idn)),
            (μ, p.2) ∈ RPlus Δ → M.p t h μ p.2 = cP :=
          Measure.quasiMeasurePreserving_snd.ae (ae_mono (Measure.restrict_mono hIdn_sub le_rfl) hPv)
        filter_upwards [h1, h2, h3, h4, h5] with p hp1 hp2 hp3 hp4 hp5
        exact ⟨hp1, hp2, hp3.1, hp3.2, hp4, hp5⟩
      have hne_prod1 : (volume.restrict Iup).prod (volume.restrict Idn) ≠ 0 := by
        intro h0
        have h1 : 0 < volume Iup := by rw [Real.volume_Ioo]; simp [hIup_lt]
        have h2 : 0 < volume Idn := by rw [Real.volume_Ioo]; simp [hIdn_lt]
        have : ((volume.restrict Iup).prod (volume.restrict Idn)) (Set.univ ×ˢ Set.univ) = 0 := by
          rw [h0]; rfl
        rw [Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at this
        exact (ENNReal.mul_pos h1.ne' h2.ne').ne' this
      haveI : NeZero ((volume.restrict Iup).prod (volume.restrict Idn)) := ⟨hne_prod1⟩
      rcases hpair1.exists with ⟨⟨x1, y1⟩, hx1, hy1, hle1, hle2, heq1, heq2⟩
      have hx1_mem : (x1, μ) ∈ RPlus Δ :=
        ⟨hIup_sub hx1, ⟨by linarith [hμJ.1], by linarith [hμJ.2]⟩,
         by linarith [hx1.1], by linarith [lt_of_lt_of_le hx1.2 (min_le_right _ _)]⟩
      have hy1_mem : (μ, y1) ∈ RPlus Δ :=
        ⟨⟨by linarith [hμJ.1], by linarith [hμJ.2]⟩, hIdn_sub hy1,
         by linarith [hy1.2], by linarith [lt_of_le_of_lt (le_max_right _ _) hy1.1]⟩
      have hP_eq : M.p t h μ μ = cP := le_antisymm (by linarith [hle2, heq2 hy1_mem])
        (by linarith [hle1, heq1 hx1_mem])
      -- Pick `(x', y') ∈ Idn × Iup` to sandwich `cM ≤ M.p t h μ μ ≤ cM`
      have hpair2 : ∀ᵐ p ∂((volume.restrict Idn).prod (volume.restrict Iup)),
          p.1 ∈ Idn ∧ p.2 ∈ Iup ∧
          M.p t h p.1 μ ≤ M.p t h μ μ ∧ M.p t h μ μ ≤ M.p t h μ p.2 ∧
          ((p.1, μ) ∈ RMinus Δ → M.p t h p.1 μ = cM) ∧
          ((μ, p.2) ∈ RMinus Δ → M.p t h μ p.2 = cM) := by
        have hle : (volume.restrict Idn).prod (volume.restrict Iup) ≤
            (volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 1)) :=
          measure_prod_mono (Measure.restrict_mono hIdn_sub le_rfl)
            (Measure.restrict_mono hIup_sub le_rfl)
        have h1 : ∀ᵐ p ∂((volume.restrict Idn).prod (volume.restrict Iup)), p.1 ∈ Idn :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (isOpen_Ioo : IsOpen Idn).measurableSet)
        have h2 : ∀ᵐ p ∂((volume.restrict Idn).prod (volume.restrict Iup)), p.2 ∈ Iup :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (isOpen_Ioo : IsOpen Iup).measurableSet)
        have h3 := ae_mono hle hμtie
        have h4 : ∀ᵐ p ∂((volume.restrict Idn).prod (volume.restrict Iup)),
            (p.1, μ) ∈ RMinus Δ → M.p t h p.1 μ = cM :=
          Measure.quasiMeasurePreserving_fst.ae (ae_mono (Measure.restrict_mono hIdn_sub le_rfl) hMh)
        have h5 : ∀ᵐ p ∂((volume.restrict Idn).prod (volume.restrict Iup)),
            (μ, p.2) ∈ RMinus Δ → M.p t h μ p.2 = cM :=
          Measure.quasiMeasurePreserving_snd.ae (ae_mono (Measure.restrict_mono hIup_sub le_rfl) hMv)
        filter_upwards [h1, h2, h3, h4, h5] with p hp1 hp2 hp3 hp4 hp5
        exact ⟨hp1, hp2, hp3.1, hp3.2, hp4, hp5⟩
      have hne_prod2 : (volume.restrict Idn).prod (volume.restrict Iup) ≠ 0 := by
        intro h0
        have h1 : 0 < volume Idn := by rw [Real.volume_Ioo]; simp [hIdn_lt]
        have h2 : 0 < volume Iup := by rw [Real.volume_Ioo]; simp [hIup_lt]
        have : ((volume.restrict Idn).prod (volume.restrict Iup)) (Set.univ ×ˢ Set.univ) = 0 := by
          rw [h0]; rfl
        rw [Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at this
        exact (ENNReal.mul_pos h1.ne' h2.ne').ne' this
      haveI : NeZero ((volume.restrict Idn).prod (volume.restrict Iup)) := ⟨hne_prod2⟩
      rcases hpair2.exists with ⟨⟨x2, y2⟩, hx2, hy2, hle1', hle2', heq1', heq2'⟩
      have hx2_mem : (x2, μ) ∈ RMinus Δ :=
        ⟨hIdn_sub hx2, ⟨by linarith [hμJ.1], by linarith [hμJ.2]⟩,
         by linarith [hx2.2], by linarith [lt_of_le_of_lt (le_max_right _ _) hx2.1]⟩
      have hy2_mem : (μ, y2) ∈ RMinus Δ :=
        ⟨⟨by linarith [hμJ.1], by linarith [hμJ.2]⟩, hIup_sub hy2,
         by linarith [hy2.1], by linarith [lt_of_lt_of_le hy2.2 (min_le_right _ _)]⟩
      have hM_eq : M.p t h μ μ = cM := le_antisymm (by linarith [hle2', heq2' hy2_mem])
        (by linarith [hle1', heq1' hx2_mem])
      exact hP_eq.symm.trans hM_eq
    -- Combine on `RSet Δ = RPlus Δ ∪ RMinus Δ` and equate with `barU1`!
    have hRSet_ae : ∀ᵐ p ∂(volume.restrict (RSet Δ)), M.p t h p.1 p.2 = cP := by
      rw [ae_iff, Measure.restrict_apply' (measurableSet_RSet Δ), RSet]
      have hsub : {p | ¬M.p t h p.1 p.2 = cP} ∩ (RPlus Δ ∪ RMinus Δ) =
          ({p | ¬M.p t h p.1 p.2 = cP} ∩ RPlus Δ) ∪ ({p | ¬M.p t h p.1 p.2 = cP} ∩ RMinus Δ) :=
        inter_union_distrib_left _ _ _
      rw [hsub]
      refine measure_union_null ?_ ?_
      · rw [ae_iff, Measure.restrict_apply' (measurableSet_RPlus Δ)] at hcP; exact hcP
      · rw [hc_eq]; rw [ae_iff, Measure.restrict_apply' (measurableSet_RMinus Δ)] at hcM; exact hcM
    have hpi1 : ∀ᵐ rep ∂(Measure.pi fun _ : Fin 1 => volume.restrict (RSet Δ)),
        M.p t h (rep 0).1 (rep 0).2 = cP :=
      (measurePreserving_fin1_eval (volume.restrict (RSet Δ))).quasiMeasurePreserving.ae hRSet_ae
    have hbar_eq : ∀ (P : Measure ℝ) (ctx : Fin 1 → ℝ × ℝ), barU1 M Δ P t 1 h ctx = cP := by
      intro P ctx
      haveI := isProbabilityMeasure_unifRSet hΔ0 hΔ1
      unfold barU1
      simp_rw [condUtil_one]
      have hae_unif : ∀ᵐ rep ∂(Measure.pi fun _ : Fin 1 => unifRSet Δ),
          M.p t h (rep 0).1 (rep 0).2 = cP :=
        (measurePreserving_fin1_eval (unifRSet Δ)).quasiMeasurePreserving.ae
          ((ae_unifRSet_iff Δ).mpr hRSet_ae)
      rw [integral_congr_ae hae_unif, integral_const, measureReal_univ_eq_one, one_smul]
    filter_upwards [hpi1] with rep hrep
    intro _ qp ctx _
    rw [condUtil_one, hbar_eq, hrep]
  · refine Eventually.of_forall fun rep => ?_
    intro hpi'
    exact absurd hpi' hpi

end

end FrontierRL.StrategicBandits525

end Stage5A_PathKernel

-- ============================================================================
-- Stage5B_Kernels
-- ============================================================================

section Stage5B_Kernels

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Metric

namespace FrontierRL.StrategicBandits525

noncomputable section

-- ============================================================================
-- Section 5B.1: qpExp calculus, a.e. IC & interval helpers
-- ============================================================================

lemma abs_qpExp_le {ν : ℝ} (qp : QParam ν) :
    ∀ (m : ℕ) {f : (Fin m → ℝ) → ℝ} {B : ℝ}, 0 ≤ B → (∀ z, |f z| ≤ B) →
      |qpExp qp m f| ≤ B
  | 0, f, _, _, hbd => by simpa [qpExp] using hbd Fin.elim0
  | m + 1, f, B, hB, hbd => by
    simp only [qpExp]
    refine (abs_qpExp1_le qp _).trans ?_
    have hle : ∀ z0, |qpExp qp m (fun z' => f (Fin.cons z0 z'))| ≤ B := fun z0 =>
      abs_qpExp_le qp m hB (fun z' => hbd (Fin.cons z0 z'))
    exact (qpExp1_mono qp hle).trans (le_of_eq (qpExp1_const qp B))

lemma hasDerivAt_qpExp1 {ν : ℝ} (qp : QParam ν) {f f' : ℝ → ℝ → ℝ} {r₀ : ℝ}
    (hd : ∀ z, HasDerivAt (f z) (f' z r₀) r₀) :
    HasDerivAt (fun r => qpExp1 qp (fun z => f z r)) (qpExp1 qp (fun z => f' z r₀)) r₀ := by
  cases qp with
  | dirac0 => simpa [qpExp1] using hd 0
  | threePt u v q _ _ _ _ =>
    simp only [qpExp1]
    exact (((hd 0).const_mul _).add ((hd (-(u : ℝ))).const_mul _)).add
      ((hd (v : ℝ)).const_mul _)

lemma hasDerivAt_qpExp {ν : ℝ} (qp : QParam ν) :
    ∀ (m : ℕ) {f f' : (Fin m → ℝ) → ℝ → ℝ} {r₀ : ℝ},
      (∀ z, HasDerivAt (f z) (f' z r₀) r₀) →
      HasDerivAt (fun r => qpExp qp m (fun z => f z r))
        (qpExp qp m (fun z => f' z r₀)) r₀
  | 0, _, _, _, hd => by simpa [qpExp] using hd Fin.elim0
  | m + 1, f, f', r₀, hd => by
    simp only [qpExp]
    exact hasDerivAt_qpExp1 qp
      (f := fun z0 r => qpExp qp m (fun z' => f (Fin.cons z0 z') r))
      (f' := fun z0 r => qpExp qp m (fun z' => f' (Fin.cons z0 z') r))
      fun z0 => hasDerivAt_qpExp qp m (f := fun z' r => f (Fin.cons z0 z') r)
        (f' := fun z' r => f' (Fin.cons z0 z') r) (fun z' => hd (Fin.cons z0 z'))

lemma continuous_qpExp1 {ν : ℝ} (qp : QParam ν) {f : ℝ → ℝ → ℝ}
    (hc : ∀ z, Continuous (f z)) :
    Continuous (fun r => qpExp1 qp (fun z => f z r)) := by
  cases qp with
  | dirac0 => simpa [qpExp1] using hc 0
  | threePt u v q _ _ _ _ =>
    simp only [qpExp1]
    exact ((continuous_const.mul (hc 0)).add (continuous_const.mul (hc (-(u : ℝ))))).add
      (continuous_const.mul (hc (v : ℝ)))

lemma continuous_qpExp {ν : ℝ} (qp : QParam ν) :
    ∀ (m : ℕ) {f : (Fin m → ℝ) → ℝ → ℝ},
      (∀ z, Continuous (f z)) →
      Continuous (fun r => qpExp qp m (fun z => f z r))
  | 0, _, hc => by simpa [qpExp] using hc Fin.elim0
  | m + 1, f, hc => by
    simp only [qpExp]
    exact continuous_qpExp1 qp fun z0 =>
      continuous_qpExp qp m (f := fun z' r => f (Fin.cons z0 z') r)
        (fun z' => hc (Fin.cons z0 z'))

lemma measurable_qpExp {α : Type*} [MeasurableSpace α] {ν : ℝ} (qp : QParam ν) :
    ∀ (m : ℕ) {f : α → (Fin m → ℝ) → ℝ},
      (∀ z, Measurable (fun a => f a z)) →
      Measurable (fun a => qpExp qp m (f a))
  | 0, _, hm => by simpa [qpExp] using hm Fin.elim0
  | m + 1, f, hm => by
    simp only [qpExp]
    have hstep : ∀ z0 : ℝ, Measurable (fun a => qpExp qp m (fun z' => f a (Fin.cons z0 z'))) :=
      fun z0 => measurable_qpExp qp m (fun z' => hm (Fin.cons z0 z'))
    cases qp with
    | dirac0 => simpa [qpExp1] using hstep 0
    | threePt u v q _ _ _ _ =>
      simp only [qpExp1]
      exact (((hstep 0).const_mul _).add ((hstep (-(u : ℝ))).const_mul _)).add
        ((hstep (v : ℝ)).const_mul _)

lemma intervalIntegral_qpExp_comm {ν : ℝ} (qp : QParam ν) {m : ℕ}
    {F : (Fin m → ℝ) → ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hF : ∀ z, Integrable (F z) (volume.restrict (Ioc α β))) :
    ∫ x in α..β, qpExp qp m (fun z => F z x) =
      qpExp qp m (fun z => ∫ x in α..β, F z x) := by
  simp_rw [intervalIntegral.integral_of_le hαβ]
  exact integral_qpExp_comm qp m F hF

lemma measurable_intervalIntegral {α : Type*} [MeasurableSpace α]
    {f : α → ℝ → ℝ} (hf : Measurable (fun p : α × ℝ => f p.1 p.2)) :
    Measurable (fun q : α × ℝ × ℝ => ∫ x in q.2.1..q.2.2, f q.1 x) := by
  have h1 : Measurable (fun q : α × ℝ × ℝ =>
      ∫ x, (if q.2.1 < x ∧ x ≤ q.2.2 then f q.1 x else 0) ∂volume) := by
    have hm : Measurable (fun p : (α × ℝ × ℝ) × ℝ =>
        if p.1.2.1 < p.2 ∧ p.2 ≤ p.1.2.2 then f p.1.1 p.2 else 0) := by
      have hset : MeasurableSet {p : (α × ℝ × ℝ) × ℝ | p.1.2.1 < p.2 ∧ p.2 ≤ p.1.2.2} :=
        (measurableSet_lt (by fun_prop) measurable_snd).inter
          (measurableSet_le measurable_snd (by fun_prop))
      exact Measurable.ite hset (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        measurable_const
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have h2 : Measurable (fun q : α × ℝ × ℝ =>
      ∫ x, (if q.2.2 < x ∧ x ≤ q.2.1 then f q.1 x else 0) ∂volume) := by
    have hm : Measurable (fun p : (α × ℝ × ℝ) × ℝ =>
        if p.1.2.2 < p.2 ∧ p.2 ≤ p.1.2.1 then f p.1.1 p.2 else 0) := by
      have hset : MeasurableSet {p : (α × ℝ × ℝ) × ℝ | p.1.2.2 < p.2 ∧ p.2 ≤ p.1.2.1} :=
        (measurableSet_lt (by fun_prop) measurable_snd).inter
          (measurableSet_le measurable_snd (by fun_prop))
      exact Measurable.ite hset (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        measurable_const
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have heq : (fun q : α × ℝ × ℝ => ∫ x in q.2.1..q.2.2, f q.1 x) =
      fun q => (∫ x, (if q.2.1 < x ∧ x ≤ q.2.2 then f q.1 x else 0) ∂volume) -
        (∫ x, (if q.2.2 < x ∧ x ≤ q.2.1 then f q.1 x else 0) ∂volume) := by
    funext ⟨a0, u, v⟩
    change (∫ x in Ioc u v, f a0 x) - (∫ x in Ioc v u, f a0 x) = _
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    simp only [Set.indicator, mem_Ioc]
  rw [heq]
  exact h1.sub h2

lemma neZero_volume_restrict_Ioo {a b : ℝ} (hab : a < b) :
    NeZero (volume.restrict (Ioo a b)) := by
  refine ⟨fun h0 => ?_⟩
  have hpos : 0 < volume (Ioo a b) := by rw [Real.volume_Ioo]; simp [hab]
  have : volume.restrict (Ioo a b) Set.univ = 0 := by rw [h0]; rfl
  rw [Measure.restrict_apply_univ] at this
  exact hpos.ne' this

-- Upgrade a.e. IC on `Ioo a b × Ioo a b` to a full-measure set `A ⊆ Ioo a b`
-- using Lipschitzness in the second argument!
lemma ae_ic_to_full_set_ic {a b M1 : ℝ} (hM1 : 0 ≤ M1)
    {F F1 : ℝ → ℝ → ℝ}
    (hF1 : ∀ x ∈ Ioo a b, ∀ r, HasDerivAt (F x) (F1 x r) r)
    (hF1_bd : ∀ x ∈ Ioo a b, ∀ r, |F1 x r| ≤ M1)
    (hAE : ∀ᵐ p ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))),
      F p.1 p.2 ≤ F p.2 p.2) :
    ∃ A ⊆ Ioo a b, volume (Ioo a b \ A) = 0 ∧ ∀ x' ∈ A, ∀ x ∈ A, F x' x ≤ F x x := by
  have hLip : ∀ z ∈ Ioo a b, ∀ r1 r2, |F z r1 - F z r2| ≤ M1 * |r1 - r2| := by
    intro z hz r1 r2
    have hdiff : Differentiable ℝ (F z) := fun r => (hF1 z hz r).differentiableAt
    have hnorm : ∀ r, ‖deriv (F z) r‖ ≤ M1 := fun r => by
      rw [(hF1 z hz r).deriv, Real.norm_eq_abs]; exact hF1_bd z hz r
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun r _ => hdiff r) (fun r _ => hnorm r) convex_univ (mem_univ r2) (mem_univ r1)
    simpa [Real.norm_eq_abs] using hmv
  let A1 : Set ℝ := {x' ∈ Ioo a b | ∀ᵐ x ∂(volume.restrict (Ioo a b)), F x' x ≤ F x x}
  let A2 : Set ℝ := {x ∈ Ioo a b | ∀ᵐ x' ∂(volume.restrict (Ioo a b)), F x' x ≤ F x x}
  let A : Set ℝ := A1 ∩ A2
  have hA1 : ∀ᵐ x' ∂(volume.restrict (Ioo a b)), x' ∈ A1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ae_of_ae_prod hAE] with x' h1 h2
    exact ⟨h1, h2⟩
  have hA2 : ∀ᵐ x ∂(volume.restrict (Ioo a b)), x ∈ A2 := by
    have hsw := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hAE
    filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ae_of_ae_prod hsw] with x h1 h2
    exact ⟨h1, h2⟩
  have hA_ae : ∀ᵐ x ∂(volume.restrict (Ioo a b)), x ∈ A := hA1.and hA2
  refine ⟨A, fun _ hx => hx.1.1, ?_, ?_⟩
  · rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hA_ae
    simpa [Set.diff_eq, Set.inter_comm] using hA_ae
  · intro x1 hx1 x2 hx2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ := min (min (x2 - a) (b - x2)) (ε / (2 * M1 + 1))
    have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hx2.1.1.1) (sub_pos.mpr hx2.1.1.2))
      (div_pos hε (by linarith))
    let J := Ioo (x2 - δ) (x2 + δ)
    have hJ_sub : J ⊆ Ioo a b := fun y hy => by
      have h1 : δ ≤ x2 - a := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : δ ≤ b - x2 := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    haveI := neZero_volume_restrict_Ioo (a := x2 - δ) (b := x2 + δ) (by linarith)
    have h1 : ∀ᵐ y ∂(volume.restrict J), F x1 y ≤ F y y :=
      ae_mono (Measure.restrict_mono hJ_sub le_rfl) hx1.1.2
    have h2 : ∀ᵐ y ∂(volume.restrict J), F y x2 ≤ F x2 x2 :=
      ae_mono (Measure.restrict_mono hJ_sub le_rfl) hx2.2.2
    have h3 : ∀ᵐ y ∂(volume.restrict J), y ∈ J := ae_restrict_mem measurableSet_Ioo
    rcases (h1.and (h2.and h3)).exists with ⟨x3, h13, h32, hx3J⟩
    have hx3_ab : x3 ∈ Ioo a b := hJ_sub hx3J
    have hdist : |x3 - x2| ≤ δ := abs_le.mpr ⟨by linarith [hx3J.1], by linarith [hx3J.2]⟩
    have hdist' : |x2 - x3| ≤ δ := by rw [abs_sub_comm]; exact hdist
    have hL1 : F x1 x2 - F x1 x3 ≤ M1 * δ :=
      (le_abs_self _).trans ((hLip x1 hx1.1.1 x2 x3).trans (mul_le_mul_of_nonneg_left hdist' hM1))
    have hL2 : F x3 x3 - F x3 x2 ≤ M1 * δ :=
      (le_abs_self _).trans ((hLip x3 hx3_ab x3 x2).trans (mul_le_mul_of_nonneg_left hdist hM1))
    have hδ_eps : 2 * M1 * δ ≤ ε := by
      have hle : δ ≤ ε / (2 * M1 + 1) := min_le_right _ _
      have hpos : 0 < 2 * M1 + 1 := by linarith
      have hmul : (2 * M1 + 1) * δ ≤ ε := (le_div_iff₀' hpos).mp hle
      linarith
    linarith

-- Extend an a.e. property on `Ioc α β` for a.e. `(α, β)` to all of `Ioo a b`.
lemma ae_Ioo_of_ae_Ioc_pairs {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hP : ∀ᵐ q ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))),
      q.1 < q.2 → ∀ᵐ x ∂(volume.restrict (Ioc q.1 q.2)), P x) :
    ∀ᵐ x ∂(volume.restrict (Ioo a b)), P x := by
  have hex : ∀ n : ℕ, ∃ α β : ℝ, a < α ∧ α < a + (b - a) / (3 * (n + 1 : ℝ)) ∧
      b - (b - a) / (3 * (n + 1 : ℝ)) < β ∧ β < b ∧
      ∀ᵐ x ∂(volume.restrict (Ioc α β)), P x := by
    intro n
    set δ := (b - a) / (3 * (n + 1 : ℝ))
    have hδ : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
    have hδ3 : 3 * δ ≤ b - a := by
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      have h2 : 3 * δ = (b - a) / (n + 1 : ℝ) := by
        dsimp only [δ]; field_simp
      rw [h2]; exact div_le_self (sub_pos.mpr hab).le h1
    let IL := Ioo a (a + δ)
    let IR := Ioo (b - δ) b
    have hIL_sub : IL ⊆ Ioo a b := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    have hIR_sub : IR ⊆ Ioo a b := fun x hx => ⟨by linarith [hx.1], hx.2⟩
    have hle : (volume.restrict IL).prod (volume.restrict IR) ≤
        (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)) :=
      measure_prod_mono (Measure.restrict_mono hIL_sub le_rfl) (Measure.restrict_mono hIR_sub le_rfl)
    have hne : (volume.restrict IL).prod (volume.restrict IR) ≠ 0 := by
      intro h0
      have h1 : 0 < volume IL := by rw [Real.volume_Ioo]; simp [hδ]
      have h2 : 0 < volume IR := by rw [Real.volume_Ioo]; simp [hδ]
      have : ((volume.restrict IL).prod (volume.restrict IR)) (Set.univ ×ˢ Set.univ) = 0 := by
        rw [h0]; rfl
      rw [Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at this
      exact (ENNReal.mul_pos h1.ne' h2.ne').ne' this
    haveI : NeZero ((volume.restrict IL).prod (volume.restrict IR)) := ⟨hne⟩
    have hm1 : ∀ᵐ q ∂((volume.restrict IL).prod (volume.restrict IR)), q.1 ∈ IL :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (isOpen_Ioo : IsOpen IL).measurableSet)
    have hm2 : ∀ᵐ q ∂((volume.restrict IL).prod (volume.restrict IR)), q.2 ∈ IR :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (isOpen_Ioo : IsOpen IR).measurableSet)
    have hm3 := ae_mono hle hP
    rcases (hm1.and (hm2.and hm3)).exists with ⟨⟨α, β⟩, hα, hβ, hαβ⟩
    exact ⟨α, β, hα.1, hα.2, hβ.1, hβ.2, hαβ (by linarith [hα.2, hβ.1])⟩
  choose α β hα1 hα2 hβ1 hβ2 hIoc using hex
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
  have hsub : {x | ¬P x} ∩ Ioo a b ⊆ ⋃ n : ℕ, ({x | ¬P x} ∩ Ioc (α n) (β n)) := by
    intro x ⟨hnp, hxa, hxb⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (lt_min (sub_pos.mpr hxa) (sub_pos.mpr hxb))
      (show 0 < (b - a) / 3 by linarith))
    have hδ_lt : (b - a) / (3 * (n + 1 : ℝ)) < min (x - a) (b - x) := by
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      have heq : (b - a) / (3 * (n + 1 : ℝ)) = ((b - a) / 3) * (1 / (n + 1 : ℝ)) := by field_simp
      rw [heq]
      have hpos3 : 0 < (b - a) / 3 := by linarith
      calc ((b - a) / 3) * (1 / (n + 1 : ℝ))
          < ((b - a) / 3) * (min (x - a) (b - x) / ((b - a) / 3)) :=
            mul_lt_mul_of_pos_left hn hpos3
        _ = min (x - a) (b - x) := mul_div_cancel₀ _ hpos3.ne'
    have hlt1 : α n < x := lt_trans (hα2 n) (by linarith [lt_of_lt_of_le hδ_lt (min_le_left _ _)])
    have hlt2 : x < β n := lt_trans (by linarith [lt_of_lt_of_le hδ_lt (min_le_right _ _)]) (hβ1 n)
    exact mem_iUnion.mpr ⟨n, hnp, hlt1, hlt2.le⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  have hn := hIoc n
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hn
  exact hn

-- ============================================================================
-- Section 5B.2: Kernels psi1, w1, derivatives, Sval, F_qp, W_qp, V_qp
-- ============================================================================

def K1 (M : Mechanism) (Δ σ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y : ℝ) (u : Fin k → ℝ) (rt : ℝ) : ℝ :=
  M.p t h x y * barU1 M Δ (gaussMeasure σ) (t + 1) k (extHist h (x, y) true rt) (Phi k d u)

def K2 (M : Mechanism) (Δ σ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y : ℝ) (u : Fin k → ℝ) (rt : ℝ) : ℝ :=
  (1 - M.p t h x y) * barU1 M Δ (gaussMeasure σ) (t + 1) k (extHist h (x, y) false rt) (Phi k d u)

def psi1 (M : Mechanism) (Δ σ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y r : ℝ) (u : Fin k → ℝ) : ℝ :=
  gaussConv0 σ (K1 M Δ σ t k h d x y u) r

def dpsi1 (M : Mechanism) (Δ σ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y r : ℝ) (u : Fin k → ℝ) : ℝ :=
  gaussConv1 σ (K1 M Δ σ t k h d x y u) r

def d2psi1 (M : Mechanism) (Δ σ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y r : ℝ) (u : Fin k → ℝ) : ℝ :=
  gaussConv2 σ (K1 M Δ σ t k h d x y u) r

def d3psi1 (M : Mechanism) (Δ σ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y r : ℝ) (u : Fin k → ℝ) : ℝ :=
  gaussConv3 σ (K1 M Δ σ t k h d x y u) r

def w1 (M : Mechanism) (Δ σ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y r : ℝ) (u : Fin k → ℝ) : ℝ :=
  gaussConv0 σ (K2 M Δ σ t k h d x y u) r

def dw1 (M : Mechanism) (Δ σ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y r : ℝ) (u : Fin k → ℝ) : ℝ :=
  gaussConv1 σ (K2 M Δ σ t k h d x y u) r

def d2w1 (M : Mechanism) (Δ σ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y r : ℝ) (u : Fin k → ℝ) : ℝ :=
  gaussConv2 σ (K2 M Δ σ t k h d x y u) r

def d3w1 (M : Mechanism) (Δ σ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y r : ℝ) (u : Fin k → ℝ) : ℝ :=
  gaussConv3 σ (K2 M Δ σ t k h d x y u) r

def Sval (M : Mechanism) (Δ σ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y z0 : ℝ) (u : Fin k → ℝ) : ℝ :=
  M.p t h x y + psi1 M Δ σ t k h d x y (x + z0) u + w1 M Δ σ t k h d x y (y + z0) u

def F_qp (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d c : Fin k → ℝ)
    (qp : QParam ν) (x y r : ℝ) : ℝ :=
  qpExp qp (k + 1) (fun z => psi1 M Δ (ν / 2) t k h d x y (r + z 0) (fun i => z i.succ + c i))

def dF_qp (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d c : Fin k → ℝ)
    (qp : QParam ν) (x y r : ℝ) : ℝ :=
  qpExp qp (k + 1) (fun z => dpsi1 M Δ (ν / 2) t k h d x y (r + z 0) (fun i => z i.succ + c i))

def d2F_qp (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d c : Fin k → ℝ)
    (qp : QParam ν) (x y r : ℝ) : ℝ :=
  qpExp qp (k + 1) (fun z => d2psi1 M Δ (ν / 2) t k h d x y (r + z 0) (fun i => z i.succ + c i))

def d3F_qp (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d c : Fin k → ℝ)
    (qp : QParam ν) (x y r : ℝ) : ℝ :=
  qpExp qp (k + 1) (fun z => d3psi1 M Δ (ν / 2) t k h d x y (r + z 0) (fun i => z i.succ + c i))

def W_qp (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d c : Fin k → ℝ)
    (qp : QParam ν) (x y r : ℝ) : ℝ :=
  qpExp qp (k + 1) (fun z => w1 M Δ (ν / 2) t k h d x y (r + z 0) (fun i => z i.succ + c i))

def dW_qp (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d c : Fin k → ℝ)
    (qp : QParam ν) (x y r : ℝ) : ℝ :=
  qpExp qp (k + 1) (fun z => dw1 M Δ (ν / 2) t k h d x y (r + z 0) (fun i => z i.succ + c i))

def d2W_qp (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d c : Fin k → ℝ)
    (qp : QParam ν) (x y r : ℝ) : ℝ :=
  qpExp qp (k + 1) (fun z => d2w1 M Δ (ν / 2) t k h d x y (r + z 0) (fun i => z i.succ + c i))

def d3W_qp (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d c : Fin k → ℝ)
    (qp : QParam ν) (x y r : ℝ) : ℝ :=
  qpExp qp (k + 1) (fun z => d3w1 M Δ (ν / 2) t k h d x y (r + z 0) (fun i => z i.succ + c i))

def V_qp (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d c : Fin k → ℝ)
    (qp : QParam ν) (x y : ℝ) : ℝ :=
  M.p t h x y + F_qp M Δ ν t k h d c qp x y x + W_qp M Δ ν t k h d c qp x y y

lemma V_qp_eq_qpExp (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d c : Fin k → ℝ)
    (qp : QParam ν) (x y : ℝ) :
    V_qp M Δ ν t k h d c qp x y =
      qpExp qp (k + 1) (fun z => Sval M Δ (ν / 2) t k h d x y (z 0) (fun i => z i.succ + c i)) := by
  simp only [V_qp, F_qp, W_qp, Sval]
  rw [qpExp_add, qpExp_add, qpExp_const]

lemma abs_K1_le (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y : ℝ) (u : Fin k → ℝ) (rt : ℝ) :
    |K1 M Δ σ t k h d x y u rt| ≤ (k : ℝ) := by
  have hnn : 0 ≤ K1 M Δ σ t k h d x y u rt :=
    mul_nonneg (M.p_nonneg t h x y) (barU1_nonneg M Δ _ (t + 1) k _ _)
  rw [abs_of_nonneg hnn]
  unfold K1
  have h1 := M.p_le_one t h x y
  have h2 := barU1_le M hΔ0 hΔ1 (gaussMeasure σ) (t + 1) k (extHist h (x, y) true rt) (Phi k d u)
  have h2nn := barU1_nonneg M Δ (gaussMeasure σ) (t + 1) k (extHist h (x, y) true rt) (Phi k d u)
  nlinarith

lemma abs_K2_le (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y : ℝ) (u : Fin k → ℝ) (rt : ℝ) :
    |K2 M Δ σ t k h d x y u rt| ≤ (k : ℝ) := by
  have hq0 := M.p_nonneg t h x y
  have hq1 := M.p_le_one t h x y
  have hnn : 0 ≤ K2 M Δ σ t k h d x y u rt :=
    mul_nonneg (by linarith) (barU1_nonneg M Δ _ (t + 1) k _ _)
  rw [abs_of_nonneg hnn]
  unfold K2
  have h2 := barU1_le M hΔ0 hΔ1 (gaussMeasure σ) (t + 1) k (extHist h (x, y) false rt) (Phi k d u)
  have h2nn := barU1_nonneg M Δ (gaussMeasure σ) (t + 1) k (extHist h (x, y) false rt) (Phi k d u)
  nlinarith

lemma measurable_K1_joint (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) :
    Measurable (fun p : (ℝ × ℝ × (Fin k → ℝ)) × ℝ =>
      K1 M Δ σ t k h d p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold K1
  have hm1 : Measurable (fun p : (ℝ × ℝ × (Fin k → ℝ)) × ℝ => M.p t h p.1.1 p.1.2.1) :=
    M.p_meas_comp t measurable_const (by fun_prop) (by fun_prop)
  have hmPhi : Measurable (fun u : Fin k → ℝ => Phi k d u) :=
    (measurableEquiv_Phi k).measurable.comp (measurable_const.prodMk measurable_id)
  have hm2 : Measurable (fun p : (ℝ × ℝ × (Fin k → ℝ)) × ℝ =>
      barU1 M Δ (gaussMeasure σ) (t + 1) k (extHist h (p.1.1, p.1.2.1) true p.2) (Phi k d p.1.2.2)) :=
    (measurable_barU1 M hΔ0 hΔ1 (gaussMeasure σ) (t + 1) k).comp
      ((measurable_extHist.comp (measurable_const.prodMk
        (((by fun_prop : Measurable (fun p : (ℝ × ℝ × (Fin k → ℝ)) × ℝ => (p.1.1, p.1.2.1)))).prodMk
          (measurable_const.prodMk measurable_snd)))).prodMk
        (hmPhi.comp (by fun_prop)))
  exact hm1.mul hm2

lemma measurable_K2_joint (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) :
    Measurable (fun p : (ℝ × ℝ × (Fin k → ℝ)) × ℝ =>
      K2 M Δ σ t k h d p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold K2
  have hm1 : Measurable (fun p : (ℝ × ℝ × (Fin k → ℝ)) × ℝ => 1 - M.p t h p.1.1 p.1.2.1) :=
    measurable_const.sub (M.p_meas_comp t measurable_const (by fun_prop) (by fun_prop))
  have hmPhi : Measurable (fun u : Fin k → ℝ => Phi k d u) :=
    (measurableEquiv_Phi k).measurable.comp (measurable_const.prodMk measurable_id)
  have hm2 : Measurable (fun p : (ℝ × ℝ × (Fin k → ℝ)) × ℝ =>
      barU1 M Δ (gaussMeasure σ) (t + 1) k (extHist h (p.1.1, p.1.2.1) false p.2) (Phi k d p.1.2.2)) :=
    (measurable_barU1 M hΔ0 hΔ1 (gaussMeasure σ) (t + 1) k).comp
      ((measurable_extHist.comp (measurable_const.prodMk
        (((by fun_prop : Measurable (fun p : (ℝ × ℝ × (Fin k → ℝ)) × ℝ => (p.1.1, p.1.2.1)))).prodMk
          (measurable_const.prodMk measurable_snd)))).prodMk
        (hmPhi.comp (by fun_prop)))
  exact hm1.mul hm2

lemma measurable_K1_rt (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y : ℝ) (u : Fin k → ℝ) :
    Measurable (K1 M Δ σ t k h d x y u) :=
  (measurable_K1_joint M (σ := σ) hΔ0 hΔ1 t k h d).comp
    (show Measurable (fun rt : ℝ => ((x, (y, u)), rt)) by fun_prop)

lemma measurable_K2_rt (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y : ℝ) (u : Fin k → ℝ) :
    Measurable (K2 M Δ σ t k h d x y u) :=
  (measurable_K2_joint M (σ := σ) hΔ0 hΔ1 t k h d).comp
    (show Measurable (fun rt : ℝ => ((x, (y, u)), rt)) by fun_prop)

lemma measurable_gaussConv_joint {α : Type*} [MeasurableSpace α]
    {K : α → ℝ → ℝ} (hK : Measurable (fun p : α × ℝ => K p.1 p.2))
    {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun q : α × ℝ => ∫ y, K q.1 y * g (q.2 - y)) := by
  have hm : Measurable (fun p : (α × ℝ) × ℝ => K p.1.1 p.2 * g (p.1.2 - p.2)) :=
    (hK.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hg.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma measurable_psi_derivs (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) :
    Measurable (fun q : (ℝ × ℝ × (Fin k → ℝ)) × ℝ => psi1 M Δ σ t k h d q.1.1 q.1.2.1 q.2 q.1.2.2) ∧
    Measurable (fun q : (ℝ × ℝ × (Fin k → ℝ)) × ℝ => dpsi1 M Δ σ t k h d q.1.1 q.1.2.1 q.2 q.1.2.2) ∧
    Measurable (fun q : (ℝ × ℝ × (Fin k → ℝ)) × ℝ => d2psi1 M Δ σ t k h d q.1.1 q.1.2.1 q.2 q.1.2.2) ∧
    Measurable (fun q : (ℝ × ℝ × (Fin k → ℝ)) × ℝ => d3psi1 M Δ σ t k h d q.1.1 q.1.2.1 q.2 q.1.2.2) := by
  have hK : Measurable (fun p : (ℝ × ℝ × (Fin k → ℝ)) × ℝ =>
      K1 M Δ σ t k h d p.1.1 p.1.2.1 p.1.2.2 p.2) :=
    measurable_K1_joint M (σ := σ) hΔ0 hΔ1 t k h d
  have hm1 : Measurable (gaussPDF1 σ) := (continuous_gaussPDF1 σ).measurable
  have hm2 : Measurable (gaussPDF2 σ) := (continuous_gaussPDF2 σ).measurable
  have hm3 : Measurable (gaussPDF3 σ) := (continuous_gaussPDF3 σ).measurable
  exact ⟨measurable_gaussConv_joint
           (K := fun (a : ℝ × ℝ × (Fin k → ℝ)) rt => K1 M Δ σ t k h d a.1 a.2.1 a.2.2 rt)
           hK (measurable_gaussPDF σ),
         measurable_gaussConv_joint
           (K := fun (a : ℝ × ℝ × (Fin k → ℝ)) rt => K1 M Δ σ t k h d a.1 a.2.1 a.2.2 rt) hK hm1,
         measurable_gaussConv_joint
           (K := fun (a : ℝ × ℝ × (Fin k → ℝ)) rt => K1 M Δ σ t k h d a.1 a.2.1 a.2.2 rt) hK hm2,
         measurable_gaussConv_joint
           (K := fun (a : ℝ × ℝ × (Fin k → ℝ)) rt => K1 M Δ σ t k h d a.1 a.2.1 a.2.2 rt) hK hm3⟩

lemma measurable_w_derivs (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) :
    Measurable (fun q : (ℝ × ℝ × (Fin k → ℝ)) × ℝ => w1 M Δ σ t k h d q.1.1 q.1.2.1 q.2 q.1.2.2) ∧
    Measurable (fun q : (ℝ × ℝ × (Fin k → ℝ)) × ℝ => dw1 M Δ σ t k h d q.1.1 q.1.2.1 q.2 q.1.2.2) ∧
    Measurable (fun q : (ℝ × ℝ × (Fin k → ℝ)) × ℝ => d2w1 M Δ σ t k h d q.1.1 q.1.2.1 q.2 q.1.2.2) ∧
    Measurable (fun q : (ℝ × ℝ × (Fin k → ℝ)) × ℝ => d3w1 M Δ σ t k h d q.1.1 q.1.2.1 q.2 q.1.2.2) := by
  have hK : Measurable (fun p : (ℝ × ℝ × (Fin k → ℝ)) × ℝ =>
      K2 M Δ σ t k h d p.1.1 p.1.2.1 p.1.2.2 p.2) :=
    measurable_K2_joint M (σ := σ) hΔ0 hΔ1 t k h d
  have hm1 : Measurable (gaussPDF1 σ) := (continuous_gaussPDF1 σ).measurable
  have hm2 : Measurable (gaussPDF2 σ) := (continuous_gaussPDF2 σ).measurable
  have hm3 : Measurable (gaussPDF3 σ) := (continuous_gaussPDF3 σ).measurable
  exact ⟨measurable_gaussConv_joint
           (K := fun (a : ℝ × ℝ × (Fin k → ℝ)) rt => K2 M Δ σ t k h d a.1 a.2.1 a.2.2 rt)
           hK (measurable_gaussPDF σ),
         measurable_gaussConv_joint
           (K := fun (a : ℝ × ℝ × (Fin k → ℝ)) rt => K2 M Δ σ t k h d a.1 a.2.1 a.2.2 rt) hK hm1,
         measurable_gaussConv_joint
           (K := fun (a : ℝ × ℝ × (Fin k → ℝ)) rt => K2 M Δ σ t k h d a.1 a.2.1 a.2.2 rt) hK hm2,
         measurable_gaussConv_joint
           (K := fun (a : ℝ × ℝ × (Fin k → ℝ)) rt => K2 M Δ σ t k h d a.1 a.2.1 a.2.2 rt) hK hm3⟩

lemma abs_psi_derivs_le (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y r : ℝ) (u : Fin k → ℝ) :
    |psi1 M Δ σ t k h d x y r u| ≤ (k : ℝ) ∧
    |dpsi1 M Δ σ t k h d x y r u| ≤ (k : ℝ) * gaussNorm1 σ ∧
    |d2psi1 M Δ σ t k h d x y r u| ≤ (k : ℝ) * gaussNorm2 σ ∧
    |d3psi1 M Δ σ t k h d x y r u| ≤ (k : ℝ) * gaussNorm3 σ :=
  abs_gaussConv_le hσ (abs_K1_le M hΔ0 hΔ1 t k h d x y u) r

lemma abs_w_derivs_le (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y r : ℝ) (u : Fin k → ℝ) :
    |w1 M Δ σ t k h d x y r u| ≤ (k : ℝ) ∧
    |dw1 M Δ σ t k h d x y r u| ≤ (k : ℝ) * gaussNorm1 σ ∧
    |d2w1 M Δ σ t k h d x y r u| ≤ (k : ℝ) * gaussNorm2 σ ∧
    |d3w1 M Δ σ t k h d x y r u| ≤ (k : ℝ) * gaussNorm3 σ :=
  abs_gaussConv_le hσ (abs_K2_le M hΔ0 hΔ1 t k h d x y u) r

lemma smooth_psi1 (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y : ℝ) (u : Fin k → ℝ) :
    (∀ r, HasDerivAt (fun r' => psi1 M Δ σ t k h d x y r' u) (dpsi1 M Δ σ t k h d x y r u) r) ∧
    (∀ r, HasDerivAt (fun r' => dpsi1 M Δ σ t k h d x y r' u) (d2psi1 M Δ σ t k h d x y r u) r) ∧
    (∀ r, HasDerivAt (fun r' => d2psi1 M Δ σ t k h d x y r' u) (d3psi1 M Δ σ t k h d x y r u) r) ∧
    Continuous (fun r' => d3psi1 M Δ σ t k h d x y r' u) :=
  ⟨fun r => hasDerivAt_gaussConv0 hσ (measurable_K1_rt M hΔ0 hΔ1 t k h d x y u)
      (abs_K1_le M hΔ0 hΔ1 t k h d x y u) r,
   fun r => hasDerivAt_gaussConv1 hσ (measurable_K1_rt M hΔ0 hΔ1 t k h d x y u)
      (abs_K1_le M hΔ0 hΔ1 t k h d x y u) r,
   fun r => hasDerivAt_gaussConv2 hσ (measurable_K1_rt M hΔ0 hΔ1 t k h d x y u)
      (abs_K1_le M hΔ0 hΔ1 t k h d x y u) r,
   continuous_gaussConv3 hσ (measurable_K1_rt M hΔ0 hΔ1 t k h d x y u)
      (abs_K1_le M hΔ0 hΔ1 t k h d x y u)⟩

lemma smooth_w1 (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y : ℝ) (u : Fin k → ℝ) :
    (∀ r, HasDerivAt (fun r' => w1 M Δ σ t k h d x y r' u) (dw1 M Δ σ t k h d x y r u) r) ∧
    (∀ r, HasDerivAt (fun r' => dw1 M Δ σ t k h d x y r' u) (d2w1 M Δ σ t k h d x y r u) r) ∧
    (∀ r, HasDerivAt (fun r' => d2w1 M Δ σ t k h d x y r' u) (d3w1 M Δ σ t k h d x y r u) r) ∧
    Continuous (fun r' => d3w1 M Δ σ t k h d x y r' u) :=
  ⟨fun r => hasDerivAt_gaussConv0 hσ (measurable_K2_rt M hΔ0 hΔ1 t k h d x y u)
      (abs_K2_le M hΔ0 hΔ1 t k h d x y u) r,
   fun r => hasDerivAt_gaussConv1 hσ (measurable_K2_rt M hΔ0 hΔ1 t k h d x y u)
      (abs_K2_le M hΔ0 hΔ1 t k h d x y u) r,
   fun r => hasDerivAt_gaussConv2 hσ (measurable_K2_rt M hΔ0 hΔ1 t k h d x y u)
      (abs_K2_le M hΔ0 hΔ1 t k h d x y u) r,
   continuous_gaussConv3 hσ (measurable_K2_rt M hΔ0 hΔ1 t k h d x y u)
      (abs_K2_le M hΔ0 hΔ1 t k h d x y u)⟩

lemma smooth_F_qp (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (d c : Fin k → ℝ) (qp : QParam ν) (x y : ℝ) :
    (∀ r, HasDerivAt (fun r' => F_qp M Δ ν t k h d c qp x y r') (dF_qp M Δ ν t k h d c qp x y r) r) ∧
    (∀ r, HasDerivAt (fun r' => dF_qp M Δ ν t k h d c qp x y r') (d2F_qp M Δ ν t k h d c qp x y r) r) ∧
    (∀ r, HasDerivAt (fun r' => d2F_qp M Δ ν t k h d c qp x y r') (d3F_qp M Δ ν t k h d c qp x y r) r) ∧
    Continuous (fun r' => d3F_qp M Δ ν t k h d c qp x y r') := by
  have hσ : 0 < ν / 2 := by positivity
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, ?_⟩
  · exact hasDerivAt_qpExp qp (k + 1)
      (f := fun z r' => psi1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      (f' := fun z r' => dpsi1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      fun z => by
        simpa [mul_one] using ((smooth_psi1 M hΔ0 hΔ1 hσ t k h d x y _).1 (r + z 0)).comp r
          ((hasDerivAt_id r).add_const (z 0))
  · exact hasDerivAt_qpExp qp (k + 1)
      (f := fun z r' => dpsi1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      (f' := fun z r' => d2psi1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      fun z => by
        simpa [mul_one] using ((smooth_psi1 M hΔ0 hΔ1 hσ t k h d x y _).2.1 (r + z 0)).comp r
          ((hasDerivAt_id r).add_const (z 0))
  · exact hasDerivAt_qpExp qp (k + 1)
      (f := fun z r' => d2psi1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      (f' := fun z r' => d3psi1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      fun z => by
        simpa [mul_one] using ((smooth_psi1 M hΔ0 hΔ1 hσ t k h d x y _).2.2.1 (r + z 0)).comp r
          ((hasDerivAt_id r).add_const (z 0))
  · exact continuous_qpExp qp (k + 1)
      (f := fun z r' => d3psi1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      fun z => (smooth_psi1 M hΔ0 hΔ1 hσ t k h d x y _).2.2.2.comp (continuous_id.add continuous_const)

lemma smooth_W_qp (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (d c : Fin k → ℝ) (qp : QParam ν) (x y : ℝ) :
    (∀ r, HasDerivAt (fun r' => W_qp M Δ ν t k h d c qp x y r') (dW_qp M Δ ν t k h d c qp x y r) r) ∧
    (∀ r, HasDerivAt (fun r' => dW_qp M Δ ν t k h d c qp x y r') (d2W_qp M Δ ν t k h d c qp x y r) r) ∧
    (∀ r, HasDerivAt (fun r' => d2W_qp M Δ ν t k h d c qp x y r') (d3W_qp M Δ ν t k h d c qp x y r) r) ∧
    Continuous (fun r' => d3W_qp M Δ ν t k h d c qp x y r') := by
  have hσ : 0 < ν / 2 := by positivity
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, ?_⟩
  · exact hasDerivAt_qpExp qp (k + 1)
      (f := fun z r' => w1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      (f' := fun z r' => dw1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      fun z => by
        simpa [mul_one] using ((smooth_w1 M hΔ0 hΔ1 hσ t k h d x y _).1 (r + z 0)).comp r
          ((hasDerivAt_id r).add_const (z 0))
  · exact hasDerivAt_qpExp qp (k + 1)
      (f := fun z r' => dw1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      (f' := fun z r' => d2w1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      fun z => by
        simpa [mul_one] using ((smooth_w1 M hΔ0 hΔ1 hσ t k h d x y _).2.1 (r + z 0)).comp r
          ((hasDerivAt_id r).add_const (z 0))
  · exact hasDerivAt_qpExp qp (k + 1)
      (f := fun z r' => d2w1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      (f' := fun z r' => d3w1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      fun z => by
        simpa [mul_one] using ((smooth_w1 M hΔ0 hΔ1 hσ t k h d x y _).2.2.1 (r + z 0)).comp r
          ((hasDerivAt_id r).add_const (z 0))
  · exact continuous_qpExp qp (k + 1)
      (f := fun z r' => d3w1 M Δ (ν / 2) t k h d x y (r' + z 0) (fun i => z i.succ + c i))
      fun z => (smooth_w1 M hΔ0 hΔ1 hσ t k h d x y _).2.2.2.comp (continuous_id.add continuous_const)

-- ============================================================================
-- Section 5B.3: gaussWeightedConv representations for Steps B, C, E
-- ============================================================================

def psiShiftKernel (M : Mechanism) (Δ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y shift : ℝ) (yvec : Fin (k + 1) → ℝ) : ℝ :=
  M.p t h x y *
    barPathKernel M Δ (t + 1) k (extHist h (x, y) true (yvec 0 + shift)) d (fun j => yvec j.succ)

def wShiftKernel (M : Mechanism) (Δ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y shift : ℝ) (yvec : Fin (k + 1) → ℝ) : ℝ :=
  (1 - M.p t h x y) *
    barPathKernel M Δ (t + 1) k (extHist h (x, y) false (yvec 0 + shift)) d (fun j => yvec j.succ)

lemma abs_psiShiftKernel_le (M : Mechanism) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y shift : ℝ) (yvec : Fin (k + 1) → ℝ) :
    |psiShiftKernel M Δ t k h d x y shift yvec| ≤ (k : ℝ) := by
  have hnn : 0 ≤ psiShiftKernel M Δ t k h d x y shift yvec :=
    mul_nonneg (M.p_nonneg t h x y) (barPathKernel_nonneg M Δ (t + 1) k _ d _)
  rw [abs_of_nonneg hnn]
  unfold psiShiftKernel
  have h1 := M.p_le_one t h x y
  have h2 := barPathKernel_le M hΔ0 hΔ1 (t + 1) k (extHist h (x, y) true (yvec 0 + shift)) d
    (fun j => yvec j.succ)
  have h2nn := barPathKernel_nonneg M Δ (t + 1) k (extHist h (x, y) true (yvec 0 + shift)) d
    (fun j => yvec j.succ)
  nlinarith

lemma abs_wShiftKernel_le (M : Mechanism) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y shift : ℝ) (yvec : Fin (k + 1) → ℝ) :
    |wShiftKernel M Δ t k h d x y shift yvec| ≤ (k : ℝ) := by
  have hq0 := M.p_nonneg t h x y
  have hq1 := M.p_le_one t h x y
  have hnn : 0 ≤ wShiftKernel M Δ t k h d x y shift yvec :=
    mul_nonneg (by linarith) (barPathKernel_nonneg M Δ (t + 1) k _ d _)
  rw [abs_of_nonneg hnn]
  unfold wShiftKernel
  have h2 := barPathKernel_le M hΔ0 hΔ1 (t + 1) k (extHist h (x, y) false (yvec 0 + shift)) d
    (fun j => yvec j.succ)
  have h2nn := barPathKernel_nonneg M Δ (t + 1) k (extHist h (x, y) false (yvec 0 + shift)) d
    (fun j => yvec j.succ)
  nlinarith

lemma measurable_psiShiftKernel_joint (M : Mechanism) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) :
    Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (k + 1) → ℝ) =>
      psiShiftKernel M Δ t k h d q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  unfold psiShiftKernel
  have hm1 : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (k + 1) → ℝ) => M.p t h q.1.1 q.1.2.1) :=
    M.p_meas_comp t measurable_const (by fun_prop) (by fun_prop)
  have hm2 : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (k + 1) → ℝ) =>
      barPathKernel M Δ (t + 1) k (extHist h (q.1.1, q.1.2.1) true (q.2 0 + q.1.2.2)) d
        (fun j => q.2 j.succ)) :=
    (measurable_barPathKernel M hΔ0 hΔ1 (t + 1) k).comp
      ((measurable_extHist.comp (measurable_const.prodMk
        (((by fun_prop : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (k + 1) → ℝ) => (q.1.1, q.1.2.1)))).prodMk
          (measurable_const.prodMk (by fun_prop))))).prodMk
        (measurable_const.prodMk (by fun_prop)))
  exact hm1.mul hm2

lemma measurable_wShiftKernel_joint (M : Mechanism) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) :
    Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (k + 1) → ℝ) =>
      wShiftKernel M Δ t k h d q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  unfold wShiftKernel
  have hm1 : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (k + 1) → ℝ) => 1 - M.p t h q.1.1 q.1.2.1) :=
    measurable_const.sub (M.p_meas_comp t measurable_const (by fun_prop) (by fun_prop))
  have hm2 : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (k + 1) → ℝ) =>
      barPathKernel M Δ (t + 1) k (extHist h (q.1.1, q.1.2.1) false (q.2 0 + q.1.2.2)) d
        (fun j => q.2 j.succ)) :=
    (measurable_barPathKernel M hΔ0 hΔ1 (t + 1) k).comp
      ((measurable_extHist.comp (measurable_const.prodMk
        (((by fun_prop : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (k + 1) → ℝ) => (q.1.1, q.1.2.1)))).prodMk
          (measurable_const.prodMk (by fun_prop))))).prodMk
        (measurable_const.prodMk (by fun_prop)))
  exact hm1.mul hm2

lemma integrable_gaussWeightedConv_term {k : ℕ} {σ B : ℝ} (hσ : 0 < σ)
    {F₀ F₁ : (Fin (k + 1) → ℝ) → ℝ} (hF₀_meas : Measurable F₀) (hF₁_meas : Measurable F₁)
    (hF₀_bd : ∀ y, |F₀ y| ≤ B) (hF₁_bd : ∀ y, |F₁ y| ≤ B) (z : Fin (k + 1) → ℝ) :
    Integrable (fun y : Fin (k + 1) → ℝ =>
      (F₀ y + -((z 0 - y 0) / σ ^ 2) * F₁ y) * gaussKernelProd σ z y) volume := by
  have hm : Measurable (fun y : Fin (k + 1) → ℝ =>
      (F₀ y + -((z 0 - y 0) / σ ^ 2) * F₁ y) * gaussKernelProd σ z y) := by
    have hG : Measurable (fun y : Fin (k + 1) → ℝ => gaussKernelProd σ z y) := by
      unfold gaussKernelProd; fun_prop
    exact (hF₀_meas.add (((measurable_const.sub (measurable_pi_apply 0)).div_const _).neg.mul
      hF₁_meas)).mul hG
  have hdom0 : Integrable (fun y : Fin (k + 1) → ℝ => B * gaussKernelProd σ z y) volume :=
    (integrable_gaussKernelProd z).const_mul B
  have hdom1 : Integrable (fun y : Fin (k + 1) → ℝ =>
      B * (|gaussPDF1 σ (z 0 - y 0)| * gaussKernelProd σ (fun j => z j.succ) (fun j => y j.succ)))
      volume := by
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hprod : Integrable (fun p : ℝ × (Fin k → ℝ) =>
        |gaussPDF1 σ (z 0 - p.1)| * gaussKernelProd σ (fun j => z j.succ) p.2) volume := by
      rw [Measure.volume_eq_prod]
      exact ((integrable_gaussPDF_derivs hσ).2.1.norm.comp_sub_left (z 0)).mul_prod
        (integrable_gaussKernelProd (fun j => z j.succ))
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).measurableEmbedding).mpr hprod
    exact hcomp.const_mul B
  refine (hdom0.add hdom1).mono' hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, add_mul]
  calc |F₀ y * gaussKernelProd σ z y + -((z 0 - y 0) / σ ^ 2) * F₁ y * gaussKernelProd σ z y|
      ≤ |F₀ y * gaussKernelProd σ z y| + |-((z 0 - y 0) / σ ^ 2) * F₁ y * gaussKernelProd σ z y| :=
        abs_add_le _ _
    _ ≤ B * gaussKernelProd σ z y +
        B * (|gaussPDF1 σ (z 0 - y 0)| * gaussKernelProd σ (fun j => z j.succ) (fun j => y j.succ)) := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_of_nonneg (gaussKernelProd_nonneg σ z y)]
          exact mul_le_mul_of_nonneg_right (hF₀_bd y) (gaussKernelProd_nonneg σ z y)
        · have heq : -((z 0 - y 0) / σ ^ 2) * F₁ y * gaussKernelProd σ z y =
              F₁ y * (gaussPDF1 σ (z 0 - y 0) *
                gaussKernelProd σ (fun j => z j.succ) (fun j => y j.succ)) := by
            simp only [gaussKernelProd, Fin.prod_univ_succ, gaussPDF1]
            ring
          rw [heq, abs_mul, abs_mul, abs_of_nonneg (gaussKernelProd_nonneg σ _ _)]
          exact mul_le_mul_of_nonneg_right (hF₁_bd y)
            (mul_nonneg (abs_nonneg _) (gaussKernelProd_nonneg σ _ _))

lemma gaussWeightedConv_const {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (z : Fin (k + 1) → ℝ) :
    gaussWeightedConv σ (fun _ : Fin (k + 1) → ℝ => c) 0 z = c := by
  simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, mul_zero, add_zero,
    integral_const_mul, integral_gaussKernelProd hσ z, mul_one]

lemma gaussWeightedConv_add {k : ℕ} {σ B : ℝ} (hσ : 0 < σ)
    {F₀ F₁ G₀ G₁ : (Fin (k + 1) → ℝ) → ℝ}
    (hF₀m : Measurable F₀) (hF₁m : Measurable F₁) (hG₀m : Measurable G₀) (hG₁m : Measurable G₁)
    (hF₀b : ∀ y, |F₀ y| ≤ B) (hF₁b : ∀ y, |F₁ y| ≤ B)
    (hG₀b : ∀ y, |G₀ y| ≤ B) (hG₁b : ∀ y, |G₁ y| ≤ B)
    (z : Fin (k + 1) → ℝ) :
    gaussWeightedConv σ (fun y => F₀ y + G₀ y) (fun y => F₁ y + G₁ y) z =
      gaussWeightedConv σ F₀ F₁ z + gaussWeightedConv σ G₀ G₁ z := by
  simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Fin.mk_zero]
  have hiF := integrable_gaussWeightedConv_term hσ hF₀m hF₁m hF₀b hF₁b z
  have hiG := integrable_gaussWeightedConv_term hσ hG₀m hG₁m hG₀b hG₁b z
  rw [← integral_add hiF hiG]
  refine integral_congr_ae (Eventually.of_forall fun y => by ring)

lemma gaussWeightedConv_sub {k : ℕ} {σ B : ℝ} (hσ : 0 < σ)
    {F₀ F₁ G₀ G₁ : (Fin (k + 1) → ℝ) → ℝ}
    (hF₀m : Measurable F₀) (hF₁m : Measurable F₁) (hG₀m : Measurable G₀) (hG₁m : Measurable G₁)
    (hF₀b : ∀ y, |F₀ y| ≤ B) (hF₁b : ∀ y, |F₁ y| ≤ B)
    (hG₀b : ∀ y, |G₀ y| ≤ B) (hG₁b : ∀ y, |G₁ y| ≤ B)
    (z : Fin (k + 1) → ℝ) :
    gaussWeightedConv σ (fun y => F₀ y - G₀ y) (fun y => F₁ y - G₁ y) z =
      gaussWeightedConv σ F₀ F₁ z - gaussWeightedConv σ G₀ G₁ z := by
  simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Fin.mk_zero]
  have hiF := integrable_gaussWeightedConv_term hσ hF₀m hF₁m hF₀b hF₁b z
  have hiG := integrable_gaussWeightedConv_term hσ hG₀m hG₁m hG₀b hG₁b z
  rw [← integral_sub hiF hiG]
  refine integral_congr_ae (Eventually.of_forall fun y => by ring)

lemma psi1_eq_gaussWeightedConv (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y shift : ℝ) (z : Fin (k + 1) → ℝ) :
    psi1 M Δ σ t k h d x y (shift + z 0) (fun i => z i.succ) =
      gaussWeightedConv σ (psiShiftKernel M Δ t k h d x y shift) 0 z := by
  dsimp only [psi1, gaussConv0, K1]
  simp_rw [barU1_gauss_eq_conv M hΔ0 hΔ1 hσ]
  have htrans := integral_add_right_eq_self (μ := volume)
    (fun rt => M.p t h x y *
      (∫ y', barPathKernel M Δ (t + 1) k (extHist h (x, y) true rt) d y' *
        gaussKernelProd σ (fun i => z i.succ) y') *
      gaussPDF σ (shift + z 0 - rt)) shift
  rw [← htrans]
  have hint : Integrable (fun p : ℝ × (Fin k → ℝ) =>
      M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true (p.1 + shift)) d p.2 *
      (gaussPDF σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2))
      (volume.prod volume) := by
    have hm1 : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true (p.1 + shift)) d p.2) :=
      measurable_const.mul ((measurable_barPathKernel M hΔ0 hΔ1 (t + 1) k).comp
        ((measurable_extHist.comp (measurable_const.prodMk
          (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.add measurable_const))))).prodMk
          (measurable_const.prodMk measurable_snd)))
    have hm2 : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        gaussPDF σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2) := by
      unfold gaussKernelProd; fun_prop
    have hdom : Integrable (fun p : ℝ × (Fin k → ℝ) =>
        (k : ℝ) * (gaussPDF σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2))
        (volume.prod volume) :=
      (((integrable_gaussPDF σ).comp_sub_left (z 0)).mul_prod
        (integrable_gaussKernelProd (fun i => z i.succ))).const_mul (k : ℝ)
    refine hdom.mono' (hm1.mul hm2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (gaussPDF_nonneg σ _) (gaussKernelProd_nonneg σ _ _))]
    have hbd := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x y shift (Fin.cons p.1 p.2)
    simpa [psiShiftKernel] using mul_le_mul_of_nonneg_right hbd
      (mul_nonneg (gaussPDF_nonneg σ _) (gaussKernelProd_nonneg σ _ _))
  have heq1 : (∫ y0, M.p t h x y *
        (∫ y', barPathKernel M Δ (t + 1) k (extHist h (x, y) true (y0 + shift)) d y' *
          gaussKernelProd σ (fun i => z i.succ) y') *
        gaussPDF σ (shift + z 0 - (y0 + shift))) =
      ∫ p : ℝ × (Fin k → ℝ),
        M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true (p.1 + shift)) d p.2 *
        (gaussPDF σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2)
      ∂(volume.prod volume) := by
    rw [integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun y0 => ?_)
    dsimp only
    have hsub : shift + z 0 - (y0 + shift) = z 0 - y0 := by ring
    rw [hsub, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y' => by ring)
  rw [heq1]
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  rw [← Measure.volume_eq_prod, ← hmp.integral_comp' (g := fun p : ℝ × (Fin k → ℝ) =>
    M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true (p.1 + shift)) d p.2 *
    (gaussPDF σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2))]
  simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, mul_zero, add_zero]
  refine integral_congr_ae (Eventually.of_forall fun yvec => ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_apply, psiShiftKernel, gaussKernelProd,
    Fin.prod_univ_succ]
  rfl

lemma dpsi1_eq_gaussWeightedConv (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y shift : ℝ) (z : Fin (k + 1) → ℝ) :
    dpsi1 M Δ σ t k h d x y (shift + z 0) (fun i => z i.succ) =
      gaussWeightedConv σ 0 (psiShiftKernel M Δ t k h d x y shift) z := by
  dsimp only [dpsi1, gaussConv1, K1]
  simp_rw [barU1_gauss_eq_conv M hΔ0 hΔ1 hσ]
  have htrans := integral_add_right_eq_self (μ := volume)
    (fun rt => M.p t h x y *
      (∫ y', barPathKernel M Δ (t + 1) k (extHist h (x, y) true rt) d y' *
        gaussKernelProd σ (fun i => z i.succ) y') *
      gaussPDF1 σ (shift + z 0 - rt)) shift
  rw [← htrans]
  have hint : Integrable (fun p : ℝ × (Fin k → ℝ) =>
      M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true (p.1 + shift)) d p.2 *
      (gaussPDF1 σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2))
      (volume.prod volume) := by
    have hm1 : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true (p.1 + shift)) d p.2) :=
      measurable_const.mul ((measurable_barPathKernel M hΔ0 hΔ1 (t + 1) k).comp
        ((measurable_extHist.comp (measurable_const.prodMk
          (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.add measurable_const))))).prodMk
          (measurable_const.prodMk measurable_snd)))
    have hm2 : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        gaussPDF1 σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2) := by
      have hm1' : Measurable (gaussPDF1 σ) := (continuous_gaussPDF1 σ).measurable
      have hmG : Measurable (fun y' : Fin k → ℝ => gaussKernelProd σ (fun i => z i.succ) y') := by
        unfold gaussKernelProd; fun_prop
      exact (hm1'.comp (measurable_const.sub measurable_fst)).mul (hmG.comp measurable_snd)
    have hdom : Integrable (fun p : ℝ × (Fin k → ℝ) =>
        (k : ℝ) * (|gaussPDF1 σ (z 0 - p.1)| * gaussKernelProd σ (fun i => z i.succ) p.2))
        (volume.prod volume) :=
      (((integrable_gaussPDF_derivs hσ).2.1.norm.comp_sub_left (z 0)).mul_prod
        (integrable_gaussKernelProd (fun i => z i.succ))).const_mul (k : ℝ)
    refine hdom.mono' (hm1.mul hm2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul (gaussPDF1 _ _), abs_of_nonneg (gaussKernelProd_nonneg σ _ _)]
    have hbd := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x y shift (Fin.cons p.1 p.2)
    simpa [psiShiftKernel] using mul_le_mul_of_nonneg_right hbd
      (mul_nonneg (abs_nonneg _) (gaussKernelProd_nonneg σ _ _))
  have heq1 : (∫ y0, M.p t h x y *
        (∫ y', barPathKernel M Δ (t + 1) k (extHist h (x, y) true (y0 + shift)) d y' *
          gaussKernelProd σ (fun i => z i.succ) y') *
        gaussPDF1 σ (shift + z 0 - (y0 + shift))) =
      ∫ p : ℝ × (Fin k → ℝ),
        M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true (p.1 + shift)) d p.2 *
        (gaussPDF1 σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2)
      ∂(volume.prod volume) := by
    rw [integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun y0 => ?_)
    dsimp only
    have hsub : shift + z 0 - (y0 + shift) = z 0 - y0 := by ring
    rw [hsub, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y' => by ring)
  rw [heq1]
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  rw [← Measure.volume_eq_prod, ← hmp.integral_comp' (g := fun p : ℝ × (Fin k → ℝ) =>
    M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true (p.1 + shift)) d p.2 *
    (gaussPDF1 σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2))]
  simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, zero_add, Fin.mk_zero]
  refine integral_congr_ae (Eventually.of_forall fun yvec => ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_apply, psiShiftKernel, gaussKernelProd,
    Fin.prod_univ_succ, gaussPDF1]
  change M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true (yvec 0 + shift)) d
      (fun j => yvec j.succ) *
      (-((z 0 - yvec 0) / σ ^ 2) * gaussPDF σ (z 0 - yvec 0) *
        ∏ j : Fin k, gaussPDF σ (z j.succ - yvec j.succ)) = _
  ring

lemma w1_eq_gaussWeightedConv (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y shift : ℝ) (z : Fin (k + 1) → ℝ) :
    w1 M Δ σ t k h d x y (shift + z 0) (fun i => z i.succ) =
      gaussWeightedConv σ (wShiftKernel M Δ t k h d x y shift) 0 z := by
  dsimp only [w1, gaussConv0, K2]
  simp_rw [barU1_gauss_eq_conv M hΔ0 hΔ1 hσ]
  have htrans := integral_add_right_eq_self (μ := volume)
    (fun rt => (1 - M.p t h x y) *
      (∫ y', barPathKernel M Δ (t + 1) k (extHist h (x, y) false rt) d y' *
        gaussKernelProd σ (fun i => z i.succ) y') *
      gaussPDF σ (shift + z 0 - rt)) shift
  rw [← htrans]
  have hint : Integrable (fun p : ℝ × (Fin k → ℝ) =>
      (1 - M.p t h x y) * barPathKernel M Δ (t + 1) k (extHist h (x, y) false (p.1 + shift)) d p.2 *
      (gaussPDF σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2))
      (volume.prod volume) := by
    have hm1 : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        (1 - M.p t h x y) * barPathKernel M Δ (t + 1) k (extHist h (x, y) false (p.1 + shift)) d p.2) :=
      measurable_const.mul ((measurable_barPathKernel M hΔ0 hΔ1 (t + 1) k).comp
        ((measurable_extHist.comp (measurable_const.prodMk
          (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.add measurable_const))))).prodMk
          (measurable_const.prodMk measurable_snd)))
    have hm2 : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        gaussPDF σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2) := by
      unfold gaussKernelProd; fun_prop
    have hdom : Integrable (fun p : ℝ × (Fin k → ℝ) =>
        (k : ℝ) * (gaussPDF σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2))
        (volume.prod volume) :=
      (((integrable_gaussPDF σ).comp_sub_left (z 0)).mul_prod
        (integrable_gaussKernelProd (fun i => z i.succ))).const_mul (k : ℝ)
    refine hdom.mono' (hm1.mul hm2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (gaussPDF_nonneg σ _) (gaussKernelProd_nonneg σ _ _))]
    have hbd := abs_wShiftKernel_le M hΔ0 hΔ1 t k h d x y shift (Fin.cons p.1 p.2)
    simpa [wShiftKernel] using mul_le_mul_of_nonneg_right hbd
      (mul_nonneg (gaussPDF_nonneg σ _) (gaussKernelProd_nonneg σ _ _))
  have heq1 : (∫ y0, (1 - M.p t h x y) *
        (∫ y', barPathKernel M Δ (t + 1) k (extHist h (x, y) false (y0 + shift)) d y' *
          gaussKernelProd σ (fun i => z i.succ) y') *
        gaussPDF σ (shift + z 0 - (y0 + shift))) =
      ∫ p : ℝ × (Fin k → ℝ),
        (1 - M.p t h x y) * barPathKernel M Δ (t + 1) k (extHist h (x, y) false (p.1 + shift)) d p.2 *
        (gaussPDF σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2)
      ∂(volume.prod volume) := by
    rw [integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun y0 => ?_)
    dsimp only
    have hsub : shift + z 0 - (y0 + shift) = z 0 - y0 := by ring
    rw [hsub, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y' => by ring)
  rw [heq1]
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  rw [← Measure.volume_eq_prod, ← hmp.integral_comp' (g := fun p : ℝ × (Fin k → ℝ) =>
    (1 - M.p t h x y) * barPathKernel M Δ (t + 1) k (extHist h (x, y) false (p.1 + shift)) d p.2 *
    (gaussPDF σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2))]
  simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, mul_zero, add_zero]
  refine integral_congr_ae (Eventually.of_forall fun yvec => ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_apply, wShiftKernel, gaussKernelProd,
    Fin.prod_univ_succ]
  rfl

lemma dw1_eq_gaussWeightedConv (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y shift : ℝ) (z : Fin (k + 1) → ℝ) :
    dw1 M Δ σ t k h d x y (shift + z 0) (fun i => z i.succ) =
      gaussWeightedConv σ 0 (wShiftKernel M Δ t k h d x y shift) z := by
  dsimp only [dw1, gaussConv1, K2]
  simp_rw [barU1_gauss_eq_conv M hΔ0 hΔ1 hσ]
  have htrans := integral_add_right_eq_self (μ := volume)
    (fun rt => (1 - M.p t h x y) *
      (∫ y', barPathKernel M Δ (t + 1) k (extHist h (x, y) false rt) d y' *
        gaussKernelProd σ (fun i => z i.succ) y') *
      gaussPDF1 σ (shift + z 0 - rt)) shift
  rw [← htrans]
  have hint : Integrable (fun p : ℝ × (Fin k → ℝ) =>
      (1 - M.p t h x y) * barPathKernel M Δ (t + 1) k (extHist h (x, y) false (p.1 + shift)) d p.2 *
      (gaussPDF1 σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2))
      (volume.prod volume) := by
    have hm1 : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        (1 - M.p t h x y) * barPathKernel M Δ (t + 1) k (extHist h (x, y) false (p.1 + shift)) d p.2) :=
      measurable_const.mul ((measurable_barPathKernel M hΔ0 hΔ1 (t + 1) k).comp
        ((measurable_extHist.comp (measurable_const.prodMk
          (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.add measurable_const))))).prodMk
          (measurable_const.prodMk measurable_snd)))
    have hm2 : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        gaussPDF1 σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2) := by
      have hm1' : Measurable (gaussPDF1 σ) := (continuous_gaussPDF1 σ).measurable
      have hmG : Measurable (fun y' : Fin k → ℝ => gaussKernelProd σ (fun i => z i.succ) y') := by
        unfold gaussKernelProd; fun_prop
      exact (hm1'.comp (measurable_const.sub measurable_fst)).mul (hmG.comp measurable_snd)
    have hdom : Integrable (fun p : ℝ × (Fin k → ℝ) =>
        (k : ℝ) * (|gaussPDF1 σ (z 0 - p.1)| * gaussKernelProd σ (fun i => z i.succ) p.2))
        (volume.prod volume) :=
      (((integrable_gaussPDF_derivs hσ).2.1.norm.comp_sub_left (z 0)).mul_prod
        (integrable_gaussKernelProd (fun i => z i.succ))).const_mul (k : ℝ)
    refine hdom.mono' (hm1.mul hm2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul (gaussPDF1 _ _), abs_of_nonneg (gaussKernelProd_nonneg σ _ _)]
    have hbd := abs_wShiftKernel_le M hΔ0 hΔ1 t k h d x y shift (Fin.cons p.1 p.2)
    simpa [wShiftKernel] using mul_le_mul_of_nonneg_right hbd
      (mul_nonneg (abs_nonneg _) (gaussKernelProd_nonneg σ _ _))
  have heq1 : (∫ y0, (1 - M.p t h x y) *
        (∫ y', barPathKernel M Δ (t + 1) k (extHist h (x, y) false (y0 + shift)) d y' *
          gaussKernelProd σ (fun i => z i.succ) y') *
        gaussPDF1 σ (shift + z 0 - (y0 + shift))) =
      ∫ p : ℝ × (Fin k → ℝ),
        (1 - M.p t h x y) * barPathKernel M Δ (t + 1) k (extHist h (x, y) false (p.1 + shift)) d p.2 *
        (gaussPDF1 σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2)
      ∂(volume.prod volume) := by
    rw [integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun y0 => ?_)
    dsimp only
    have hsub : shift + z 0 - (y0 + shift) = z 0 - y0 := by ring
    rw [hsub, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y' => by ring)
  rw [heq1]
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  rw [← Measure.volume_eq_prod, ← hmp.integral_comp' (g := fun p : ℝ × (Fin k → ℝ) =>
    (1 - M.p t h x y) * barPathKernel M Δ (t + 1) k (extHist h (x, y) false (p.1 + shift)) d p.2 *
    (gaussPDF1 σ (z 0 - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2))]
  simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, zero_add, Fin.mk_zero]
  refine integral_congr_ae (Eventually.of_forall fun yvec => ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_apply, wShiftKernel, gaussKernelProd,
    Fin.prod_univ_succ, gaussPDF1]
  change (1 - M.p t h x y) * barPathKernel M Δ (t + 1) k (extHist h (x, y) false (yvec 0 + shift)) d
      (fun j => yvec j.succ) *
      (-((z 0 - yvec 0) / σ ^ 2) * gaussPDF σ (z 0 - yvec 0) *
        ∏ j : Fin k, gaussPDF σ (z j.succ - yvec j.succ)) = _
  ring

lemma integral_dpsi1_eq_gaussWeightedConv (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hσ : 0 < σ) (t k : ℕ) (h : History t) (d : Fin k → ℝ) {α β : ℝ} (hαβ : α ≤ β)
    (y : ℝ) (z : Fin (k + 1) → ℝ) :
    ∫ x in α..β, dpsi1 M Δ σ t k h d x y (x + z 0) (fun i => z i.succ) =
      gaussWeightedConv σ 0
        (fun yvec => ∫ x in α..β, psiShiftKernel M Δ t k h d x y x yvec) z := by
  rw [intervalIntegral.integral_of_le hαβ]
  simp_rw [dpsi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d _ y _ z]
  simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, zero_add]
  have hint : Integrable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
      -((z 0 - p.2 0) / σ ^ 2) * psiShiftKernel M Δ t k h d p.1 y p.1 p.2 *
        gaussKernelProd σ z p.2)
      ((volume.restrict (Ioc α β)).prod volume) := by
    have hmK : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        psiShiftKernel M Δ t k h d p.1 y p.1 p.2) :=
      (measurable_psiShiftKernel_joint M hΔ0 hΔ1 t k h d).comp
        ((measurable_fst.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    have hmG : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        -((z 0 - p.2 0) / σ ^ 2) * gaussKernelProd σ z p.2) := by
      unfold gaussKernelProd; fun_prop
    have hm : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        -((z 0 - p.2 0) / σ ^ 2) * psiShiftKernel M Δ t k h d p.1 y p.1 p.2 *
          gaussKernelProd σ z p.2) := by
      have heq : (fun p : ℝ × (Fin (k + 1) → ℝ) =>
          -((z 0 - p.2 0) / σ ^ 2) * psiShiftKernel M Δ t k h d p.1 y p.1 p.2 *
            gaussKernelProd σ z p.2) =
          fun p => psiShiftKernel M Δ t k h d p.1 y p.1 p.2 *
            (-((z 0 - p.2 0) / σ ^ 2) * gaussKernelProd σ z p.2) := by funext p; ring
      rw [heq]; exact hmK.mul hmG
    have hdom_y : Integrable (fun yvec : Fin (k + 1) → ℝ =>
        (k : ℝ) * (|gaussPDF1 σ (z 0 - yvec 0)| *
          gaussKernelProd σ (fun i => z i.succ) (fun i => yvec i.succ))) volume := by
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      have hprod : Integrable (fun q : ℝ × (Fin k → ℝ) =>
          |gaussPDF1 σ (z 0 - q.1)| * gaussKernelProd σ (fun i => z i.succ) q.2) volume := by
        rw [Measure.volume_eq_prod]
        exact ((integrable_gaussPDF_derivs hσ).2.1.norm.comp_sub_left (z 0)).mul_prod
          (integrable_gaussKernelProd (fun i => z i.succ))
      exact ((hmp.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).measurableEmbedding).mpr
        hprod).const_mul (k : ℝ)
    have hdom : Integrable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        (1 : ℝ) * ((k : ℝ) * (|gaussPDF1 σ (z 0 - p.2 0)| *
          gaussKernelProd σ (fun i => z i.succ) (fun i => p.2 i.succ))))
        ((volume.restrict (Ioc α β)).prod volume) := by
      have hfin : IsFiniteMeasure (volume.restrict (Ioc α β)) :=
        ⟨by rw [Measure.restrict_apply_univ]; simp⟩
      exact (integrable_const (1 : ℝ)).mul_prod hdom_y
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, one_mul]
    have heq : -((z 0 - p.2 0) / σ ^ 2) * psiShiftKernel M Δ t k h d p.1 y p.1 p.2 *
        gaussKernelProd σ z p.2 =
        psiShiftKernel M Δ t k h d p.1 y p.1 p.2 *
          (gaussPDF1 σ (z 0 - p.2 0) * gaussKernelProd σ (fun i => z i.succ) (fun i => p.2 i.succ)) := by
      simp only [gaussKernelProd, Fin.prod_univ_succ, gaussPDF1]; ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg (gaussKernelProd_nonneg σ _ _)]
    exact mul_le_mul_of_nonneg_right (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d p.1 y p.1 p.2)
      (mul_nonneg (abs_nonneg _) (gaussKernelProd_nonneg σ _ _))
  rw [MeasureTheory.integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun yvec => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le hαβ, ← integral_const_mul, ← integral_mul_const]

lemma integral_dw1_eq_gaussWeightedConv (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hσ : 0 < σ) (t k : ℕ) (h : History t) (d : Fin k → ℝ) {γ δ : ℝ} (hγδ : γ ≤ δ)
    (x : ℝ) (z : Fin (k + 1) → ℝ) :
    ∫ y in γ..δ, dw1 M Δ σ t k h d x y (y + z 0) (fun i => z i.succ) =
      gaussWeightedConv σ 0
        (fun yvec => ∫ y in γ..δ, wShiftKernel M Δ t k h d x y y yvec) z := by
  rw [intervalIntegral.integral_of_le hγδ]
  simp_rw [dw1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d x _ _ z]
  simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, zero_add]
  have hint : Integrable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
      -((z 0 - p.2 0) / σ ^ 2) * wShiftKernel M Δ t k h d x p.1 p.1 p.2 *
        gaussKernelProd σ z p.2)
      ((volume.restrict (Ioc γ δ)).prod volume) := by
    have hmK : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        wShiftKernel M Δ t k h d x p.1 p.1 p.2) :=
      (measurable_wShiftKernel_joint M hΔ0 hΔ1 t k h d).comp
        ((measurable_const.prodMk (measurable_fst.prodMk measurable_fst)).prodMk measurable_snd)
    have hmG : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        -((z 0 - p.2 0) / σ ^ 2) * gaussKernelProd σ z p.2) := by
      unfold gaussKernelProd; fun_prop
    have hm : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        -((z 0 - p.2 0) / σ ^ 2) * wShiftKernel M Δ t k h d x p.1 p.1 p.2 *
          gaussKernelProd σ z p.2) := by
      have heq : (fun p : ℝ × (Fin (k + 1) → ℝ) =>
          -((z 0 - p.2 0) / σ ^ 2) * wShiftKernel M Δ t k h d x p.1 p.1 p.2 *
            gaussKernelProd σ z p.2) =
          fun p => wShiftKernel M Δ t k h d x p.1 p.1 p.2 *
            (-((z 0 - p.2 0) / σ ^ 2) * gaussKernelProd σ z p.2) := by funext p; ring
      rw [heq]; exact hmK.mul hmG
    have hdom_y : Integrable (fun yvec : Fin (k + 1) → ℝ =>
        (k : ℝ) * (|gaussPDF1 σ (z 0 - yvec 0)| *
          gaussKernelProd σ (fun i => z i.succ) (fun i => yvec i.succ))) volume := by
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      have hprod : Integrable (fun q : ℝ × (Fin k → ℝ) =>
          |gaussPDF1 σ (z 0 - q.1)| * gaussKernelProd σ (fun i => z i.succ) q.2) volume := by
        rw [Measure.volume_eq_prod]
        exact ((integrable_gaussPDF_derivs hσ).2.1.norm.comp_sub_left (z 0)).mul_prod
          (integrable_gaussKernelProd (fun i => z i.succ))
      exact ((hmp.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).measurableEmbedding).mpr
        hprod).const_mul (k : ℝ)
    have hdom : Integrable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        (1 : ℝ) * ((k : ℝ) * (|gaussPDF1 σ (z 0 - p.2 0)| *
          gaussKernelProd σ (fun i => z i.succ) (fun i => p.2 i.succ))))
        ((volume.restrict (Ioc γ δ)).prod volume) := by
      have hfin : IsFiniteMeasure (volume.restrict (Ioc γ δ)) :=
        ⟨by rw [Measure.restrict_apply_univ]; simp⟩
      exact (integrable_const (1 : ℝ)).mul_prod hdom_y
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, one_mul]
    have heq : -((z 0 - p.2 0) / σ ^ 2) * wShiftKernel M Δ t k h d x p.1 p.1 p.2 *
        gaussKernelProd σ z p.2 =
        wShiftKernel M Δ t k h d x p.1 p.1 p.2 *
          (gaussPDF1 σ (z 0 - p.2 0) * gaussKernelProd σ (fun i => z i.succ) (fun i => p.2 i.succ)) := by
      simp only [gaussKernelProd, Fin.prod_univ_succ, gaussPDF1]; ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg (gaussKernelProd_nonneg σ _ _)]
    exact mul_le_mul_of_nonneg_right (abs_wShiftKernel_le M hΔ0 hΔ1 t k h d x p.1 p.1 p.2)
      (mul_nonneg (abs_nonneg _) (gaussKernelProd_nonneg σ _ _))
  rw [MeasureTheory.integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun yvec => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le hγδ, ← integral_const_mul, ← integral_mul_const]

-- Step E helper: view `psi1 ... x y b₀ (fun i => z i.succ)` (independent of `z 0`) as a `gaussWeightedConv`!
def psiFixedRKernel (M : Mechanism) (Δ σ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y b₀ : ℝ) (yvec : Fin (k + 1) → ℝ) : ℝ :=
  ∫ y0, M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true y0) d (fun j => yvec j.succ) *
    gaussPDF σ (b₀ - y0)

lemma abs_psiFixedRKernel_le (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y b₀ : ℝ) (yvec : Fin (k + 1) → ℝ) :
    |psiFixedRKernel M Δ σ t k h d x y b₀ yvec| ≤ (k : ℝ) := by
  unfold psiFixedRKernel
  calc |∫ y0, M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true y0) d
          (fun j => yvec j.succ) * gaussPDF σ (b₀ - y0)|
      ≤ ∫ y0, |M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true y0) d
          (fun j => yvec j.succ) * gaussPDF σ (b₀ - y0)| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun y0 => M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true y0) d
            (fun j => yvec j.succ) * gaussPDF σ (b₀ - y0))
    _ ≤ ∫ y0, (k : ℝ) * gaussPDF σ (b₀ - y0) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (((integrable_gaussPDF σ).comp_sub_left b₀).const_mul (k : ℝ))
          (Eventually.of_forall fun y0 => ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (gaussPDF_nonneg σ _)]
        have hbd := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x y 0 (Fin.cons y0 (fun j => yvec j.succ))
        simp only [psiShiftKernel, Fin.cons_zero, Fin.cons_succ, add_zero] at hbd
        exact mul_le_mul_of_nonneg_right hbd (gaussPDF_nonneg σ _)
    _ = (k : ℝ) := by
        rw [integral_const_mul, integral_sub_left_eq_self (gaussPDF σ) volume b₀,
          integral_gaussPDF hσ, mul_one]

lemma measurable_psiFixedRKernel (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y b₀ : ℝ) :
    Measurable (psiFixedRKernel M Δ σ t k h d x y b₀) := by
  unfold psiFixedRKernel
  have hm : Measurable (fun p : (Fin (k + 1) → ℝ) × ℝ =>
      M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true p.2) d
        (fun j => p.1 j.succ) * gaussPDF σ (b₀ - p.2)) := by
    have hm1 : Measurable (fun p : (Fin (k + 1) → ℝ) × ℝ =>
        barPathKernel M Δ (t + 1) k (extHist h (x, y) true p.2) d (fun j => p.1 j.succ)) :=
      (measurable_barPathKernel M hΔ0 hΔ1 (t + 1) k).comp
        ((measurable_extHist.comp (measurable_const.prodMk
          (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))).prodMk
          (measurable_const.prodMk (by fun_prop)))
    exact (measurable_const.mul hm1).mul
      ((measurable_gaussPDF σ).comp (measurable_const.sub measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma psi1_fixedR_eq_gaussWeightedConv (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hσ : 0 < σ) (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y b₀ : ℝ) (z : Fin (k + 1) → ℝ) :
    psi1 M Δ σ t k h d x y b₀ (fun i => z i.succ) =
      gaussWeightedConv σ (psiFixedRKernel M Δ σ t k h d x y b₀) 0 z := by
  have h1 := psi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d x y 0 (Fin.cons b₀ (fun i => z i.succ))
  simp only [Fin.cons_zero, Fin.cons_succ, zero_add] at h1
  rw [h1]
  simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, mul_zero, add_zero]
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have hint_lhs : Integrable (fun p : ℝ × (Fin k → ℝ) =>
      M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true p.1) d p.2 *
      (gaussPDF σ (b₀ - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2))
      (volume.prod volume) := by
    have hm1 : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true p.1) d p.2) :=
      measurable_const.mul ((measurable_barPathKernel M hΔ0 hΔ1 (t + 1) k).comp
        ((measurable_extHist.comp (measurable_const.prodMk
          (measurable_const.prodMk (measurable_const.prodMk measurable_fst)))).prodMk
          (measurable_const.prodMk measurable_snd)))
    have hm2 : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        gaussPDF σ (b₀ - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2) := by
      unfold gaussKernelProd; fun_prop
    have hdom : Integrable (fun p : ℝ × (Fin k → ℝ) =>
        (k : ℝ) * (gaussPDF σ (b₀ - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2))
        (volume.prod volume) :=
      (((integrable_gaussPDF σ).comp_sub_left b₀).mul_prod
        (integrable_gaussKernelProd (fun i => z i.succ))).const_mul (k : ℝ)
    refine hdom.mono' (hm1.mul hm2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (gaussPDF_nonneg σ _) (gaussKernelProd_nonneg σ _ _))]
    have hbd := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x y 0 (Fin.cons p.1 p.2)
    simp only [psiShiftKernel, Fin.cons_zero, Fin.cons_succ, add_zero] at hbd
    exact mul_le_mul_of_nonneg_right hbd
      (mul_nonneg (gaussPDF_nonneg σ _) (gaussKernelProd_nonneg σ _ _))
  have hlhs : (∫ yvec, psiShiftKernel M Δ t k h d x y 0 yvec *
        gaussKernelProd σ (Fin.cons b₀ (fun i => z i.succ)) yvec) =
      ∫ y', (∫ y0, M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true y0) d y' *
          gaussPDF σ (b₀ - y0)) * gaussKernelProd σ (fun i => z i.succ) y' := by
    have hcongr : (∫ yvec, psiShiftKernel M Δ t k h d x y 0 yvec *
          gaussKernelProd σ (Fin.cons b₀ (fun i => z i.succ)) yvec) =
        ∫ p : ℝ × (Fin k → ℝ),
          M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true p.1) d p.2 *
          (gaussPDF σ (b₀ - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2)
        ∂(volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← hmp.integral_comp' (g := fun p : ℝ × (Fin k → ℝ) =>
        M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true p.1) d p.2 *
        (gaussPDF σ (b₀ - p.1) * gaussKernelProd σ (fun i => z i.succ) p.2))]
      refine integral_congr_ae (Eventually.of_forall fun yvec => ?_)
      simp only [MeasurableEquiv.piFinSuccAbove_apply, psiShiftKernel, add_zero, gaussKernelProd,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rfl
    rw [hcongr, integral_prod_symm _ hint_lhs]
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y0 => by ring)
  have hrhs : (∫ yvec, psiFixedRKernel M Δ σ t k h d x y b₀ yvec * gaussKernelProd σ z yvec) =
      ∫ y', (∫ y0, M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true y0) d y' *
          gaussPDF σ (b₀ - y0)) * gaussKernelProd σ (fun i => z i.succ) y' := by
    have hcongr : (∫ yvec, psiFixedRKernel M Δ σ t k h d x y b₀ yvec * gaussKernelProd σ z yvec) =
        ∫ p : ℝ × (Fin k → ℝ),
          gaussPDF σ (z 0 - p.1) *
          ((∫ y0, M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true y0) d p.2 *
            gaussPDF σ (b₀ - y0)) * gaussKernelProd σ (fun i => z i.succ) p.2)
        ∂(volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← hmp.integral_comp' (g := fun p : ℝ × (Fin k → ℝ) =>
        gaussPDF σ (z 0 - p.1) *
        ((∫ y0, M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true y0) d p.2 *
          gaussPDF σ (b₀ - y0)) * gaussKernelProd σ (fun i => z i.succ) p.2))]
      refine integral_congr_ae (Eventually.of_forall fun yvec => ?_)
      have hp0 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0) yvec).1 = yvec 0 := rfl
      have hp1 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0) yvec).2 =
          fun j => yvec j.succ := rfl
      dsimp only
      rw [hp0, hp1]
      simp only [psiFixedRKernel, gaussKernelProd, Fin.prod_univ_succ]
      ring
    rw [hcongr, integral_prod_mul (f := fun y0' => gaussPDF σ (z 0 - y0'))
      (g := fun y' => (∫ y0, M.p t h x y * barPathKernel M Δ (t + 1) k (extHist h (x, y) true y0) d y' *
        gaussPDF σ (b₀ - y0)) * gaussKernelProd σ (fun i => z i.succ) y'),
      integral_sub_left_eq_self (gaussPDF σ) volume (z 0), integral_gaussPDF hσ, one_mul]
  rw [hlhs, hrhs]

-- ============================================================================
-- Section 5B.4: Steps B, C, D on an open box `Ioo a b ×ˢ Ioo c_y d_y`
-- ============================================================================

-- Differentiate (E1) in z0 to get (dE1)
lemma deriv_E1_z0 (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    {y α β : ℝ} (hαβ : α ≤ β) (u : Fin k → ℝ)
    (hE1 : ∀ z0, Sval M Δ σ t k h d β y z0 u - Sval M Δ σ t k h d α y z0 u =
      ∫ x in α..β, dpsi1 M Δ σ t k h d x y (x + z0) u) (z0 : ℝ) :
    dw1 M Δ σ t k h d β y (y + z0) u - dw1 M Δ σ t k h d α y (y + z0) u =
      -(dpsi1 M Δ σ t k h d β y (β + z0) u - dpsi1 M Δ σ t k h d α y (α + z0) u -
        ∫ x in α..β, d2psi1 M Δ σ t k h d x y (x + z0) u) := by
  have hlhs : HasDerivAt
      (fun z => Sval M Δ σ t k h d β y z u - Sval M Δ σ t k h d α y z u)
      ((dpsi1 M Δ σ t k h d β y (β + z0) u + dw1 M Δ σ t k h d β y (y + z0) u) -
       (dpsi1 M Δ σ t k h d α y (α + z0) u + dw1 M Δ σ t k h d α y (y + z0) u)) z0 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun z => Sval M Δ σ t k h d x y z u)
        (dpsi1 M Δ σ t k h d x y (x + z0) u + dw1 M Δ σ t k h d x y (y + z0) u) z0 := fun x => by
      have d1 : HasDerivAt (fun z => psi1 M Δ σ t k h d x y (x + z) u)
          (dpsi1 M Δ σ t k h d x y (x + z0) u) z0 := by
        simpa [mul_one] using ((smooth_psi1 M hΔ0 hΔ1 hσ t k h d x y u).1 (x + z0)).comp z0
          ((hasDerivAt_id z0).const_add x)
      have d2 : HasDerivAt (fun z => w1 M Δ σ t k h d x y (y + z) u)
          (dw1 M Δ σ t k h d x y (y + z0) u) z0 := by
        simpa [mul_one] using ((smooth_w1 M hΔ0 hΔ1 hσ t k h d x y u).1 (y + z0)).comp z0
          ((hasDerivAt_id z0).const_add y)
      simpa [Sval] using ((hasDerivAt_const z0 (M.p t h x y)).add d1).add d2
    exact (hd β).sub (hd α)
  have hfin : volume (Ioc α β) < ∞ := by simp
  have hmd := measurable_psi_derivs M (σ := σ) hΔ0 hΔ1 t k h d
  have hm1 : ∀ z : ℝ, AEStronglyMeasurable
      (fun x => dpsi1 M Δ σ t k h d x y (x + z) u) (volume.restrict (Ioc α β)) := fun z =>
    (hmd.2.1.comp (show Measurable (fun x : ℝ => ((x, (y, u)), x + z)) by fun_prop)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable
      (fun x => d2psi1 M Δ σ t k h d x y (x + z0) u) (volume.restrict (Ioc α β)) :=
    (hmd.2.2.1.comp (show Measurable (fun x : ℝ => ((x, (y, u)), x + z0)) by fun_prop)).aestronglyMeasurable
  have hi1 : Integrable (fun x => dpsi1 M Δ σ t k h d x y (x + z0) u) (volume.restrict (Ioc α β)) :=
    (integrableOn_const hfin.ne (C := (k : ℝ) * gaussNorm1 σ)).mono' (hm1 z0)
      (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x y (x + z0) u).2.1)
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := 1) zero_lt_one
    (F := fun z x => dpsi1 M Δ σ t k h d x y (x + z) u)
    (F' := fun z x => d2psi1 M Δ σ t k h d x y (x + z) u)
    (Eventually.of_forall hm1) hi1 hm2
    (Eventually.of_forall fun x z _ => by
      simpa [Real.norm_eq_abs] using (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x y (x + z) u).2.2.1)
    (integrableOn_const hfin.ne (C := (k : ℝ) * gaussNorm2 σ))
    (Eventually.of_forall fun x z _ => by
      simpa [mul_one] using ((smooth_psi1 M hΔ0 hΔ1 hσ t k h d x y u).2.1 (x + z)).comp z
        ((hasDerivAt_id z).const_add x))).2
  have hrhs : HasDerivAt (fun z => ∫ x in α..β, dpsi1 M Δ σ t k h d x y (x + z) u)
      (∫ x in α..β, d2psi1 M Δ σ t k h d x y (x + z0) u) z0 := by
    have hfun : (fun z => ∫ x in α..β, dpsi1 M Δ σ t k h d x y (x + z) u) =
        fun z => ∫ x, dpsi1 M Δ σ t k h d x y (x + z) u ∂(volume.restrict (Ioc α β)) :=
      funext fun z => intervalIntegral.integral_of_le hαβ
    rw [hfun, intervalIntegral.integral_of_le hαβ]
    exact hder
  have hfun_eq : (fun z => Sval M Δ σ t k h d β y z u - Sval M Δ σ t k h d α y z u) =
      fun z => ∫ x in α..β, dpsi1 M Δ σ t k h d x y (x + z) u := funext hE1
  rw [hfun_eq] at hlhs
  linarith [hlhs.unique hrhs]

-- Differentiate (E2) in z0 to get (dE2)
lemma deriv_E2_z0 (M : Mechanism) {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 0 < σ)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    {x γ δ : ℝ} (hγδ : γ ≤ δ) (u : Fin k → ℝ)
    (hE2 : ∀ z0, Sval M Δ σ t k h d x δ z0 u - Sval M Δ σ t k h d x γ z0 u =
      ∫ y in γ..δ, dw1 M Δ σ t k h d x y (y + z0) u) (z0 : ℝ) :
    dpsi1 M Δ σ t k h d x δ (x + z0) u - dpsi1 M Δ σ t k h d x γ (x + z0) u =
      -(dw1 M Δ σ t k h d x δ (δ + z0) u - dw1 M Δ σ t k h d x γ (γ + z0) u -
        ∫ y in γ..δ, d2w1 M Δ σ t k h d x y (y + z0) u) := by
  have hlhs : HasDerivAt
      (fun z => Sval M Δ σ t k h d x δ z u - Sval M Δ σ t k h d x γ z u)
      ((dpsi1 M Δ σ t k h d x δ (x + z0) u + dw1 M Δ σ t k h d x δ (δ + z0) u) -
       (dpsi1 M Δ σ t k h d x γ (x + z0) u + dw1 M Δ σ t k h d x γ (γ + z0) u)) z0 := by
    have hd : ∀ y : ℝ, HasDerivAt (fun z => Sval M Δ σ t k h d x y z u)
        (dpsi1 M Δ σ t k h d x y (x + z0) u + dw1 M Δ σ t k h d x y (y + z0) u) z0 := fun y => by
      have d1 : HasDerivAt (fun z => psi1 M Δ σ t k h d x y (x + z) u)
          (dpsi1 M Δ σ t k h d x y (x + z0) u) z0 := by
        simpa [mul_one] using ((smooth_psi1 M hΔ0 hΔ1 hσ t k h d x y u).1 (x + z0)).comp z0
          ((hasDerivAt_id z0).const_add x)
      have d2 : HasDerivAt (fun z => w1 M Δ σ t k h d x y (y + z) u)
          (dw1 M Δ σ t k h d x y (y + z0) u) z0 := by
        simpa [mul_one] using ((smooth_w1 M hΔ0 hΔ1 hσ t k h d x y u).1 (y + z0)).comp z0
          ((hasDerivAt_id z0).const_add y)
      simpa [Sval] using ((hasDerivAt_const z0 (M.p t h x y)).add d1).add d2
    exact (hd δ).sub (hd γ)
  have hfin : volume (Ioc γ δ) < ∞ := by simp
  have hmd := measurable_w_derivs M (σ := σ) hΔ0 hΔ1 t k h d
  have hm1 : ∀ z : ℝ, AEStronglyMeasurable
      (fun y => dw1 M Δ σ t k h d x y (y + z) u) (volume.restrict (Ioc γ δ)) := fun z =>
    (hmd.2.1.comp (show Measurable (fun y : ℝ => ((x, (y, u)), y + z)) by fun_prop)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable
      (fun y => d2w1 M Δ σ t k h d x y (y + z0) u) (volume.restrict (Ioc γ δ)) :=
    (hmd.2.2.1.comp (show Measurable (fun y : ℝ => ((x, (y, u)), y + z0)) by fun_prop)).aestronglyMeasurable
  have hi1 : Integrable (fun y => dw1 M Δ σ t k h d x y (y + z0) u) (volume.restrict (Ioc γ δ)) :=
    (integrableOn_const hfin.ne (C := (k : ℝ) * gaussNorm1 σ)).mono' (hm1 z0)
      (Eventually.of_forall fun y => by
        simpa [Real.norm_eq_abs] using (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x y (y + z0) u).2.1)
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := 1) zero_lt_one
    (F := fun z y => dw1 M Δ σ t k h d x y (y + z) u)
    (F' := fun z y => d2w1 M Δ σ t k h d x y (y + z) u)
    (Eventually.of_forall hm1) hi1 hm2
    (Eventually.of_forall fun y z _ => by
      simpa [Real.norm_eq_abs] using (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x y (y + z) u).2.2.1)
    (integrableOn_const hfin.ne (C := (k : ℝ) * gaussNorm2 σ))
    (Eventually.of_forall fun y z _ => by
      simpa [mul_one] using ((smooth_w1 M hΔ0 hΔ1 hσ t k h d x y u).2.1 (y + z)).comp z
        ((hasDerivAt_id z).const_add y))).2
  have hrhs : HasDerivAt (fun z => ∫ y in γ..δ, dw1 M Δ σ t k h d x y (y + z) u)
      (∫ y in γ..δ, d2w1 M Δ σ t k h d x y (y + z0) u) z0 := by
    have hfun : (fun z => ∫ y in γ..δ, dw1 M Δ σ t k h d x y (y + z) u) =
        fun z => ∫ y, dw1 M Δ σ t k h d x y (y + z) u ∂(volume.restrict (Ioc γ δ)) :=
      funext fun z => intervalIntegral.integral_of_le hγδ
    rw [hfun, intervalIntegral.integral_of_le hγδ]
    exact hder
  have hfun_eq : (fun z => Sval M Δ σ t k h d x δ z u - Sval M Δ σ t k h d x γ z u) =
      fun z => ∫ y in γ..δ, dw1 M Δ σ t k h d x y (y + z) u := funext hE2
  rw [hfun_eq] at hlhs
  linarith [hlhs.unique hrhs]

-- Local box constancy (Steps B + C + D): on any open box `Ioo a b ×ˢ Ioo c_y d_y`,
-- Arm 1 + Arm 2 IC across all `QParam ν` forces `(r1, r2, u) ↦ p_t + psi1 + w1` to be a.e. constant in `(x, y)`!
-- Joint measurability of V_qp, dF_qp, d2F_qp, dW_qp, d2W_qp in (c, x, y)
lemma measurable_V_qp (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (qp : QParam ν) :
    Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ => V_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2) := by
  have hmp_psi := measurable_psi_derivs M (σ := ν / 2) hΔ0 hΔ1 t k h d
  have hmp_w := measurable_w_derivs M (σ := ν / 2) hΔ0 hΔ1 t k h d
  have hm_p : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ => M.p t h q.2.1 q.2.2) :=
    M.p_meas_comp t measurable_const (by fun_prop) (by fun_prop)
  have hm_F : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ => F_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2 q.2.1) :=
    measurable_qpExp qp (k + 1) fun z => hmp_psi.1.comp
      (show Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ =>
        ((q.2.1, (q.2.2, fun i : Fin k => z i.succ + q.1 i)), q.2.1 + z 0)) by fun_prop)
  have hm_W : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ => W_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2 q.2.2) :=
    measurable_qpExp qp (k + 1) fun z => hmp_w.1.comp
      (show Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ =>
        ((q.2.1, (q.2.2, fun i : Fin k => z i.succ + q.1 i)), q.2.2 + z 0)) by fun_prop)
  exact (hm_p.add hm_F).add hm_W

lemma measurable_dF_qp (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (qp : QParam ν) :
    Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ => dF_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2 q.2.1) :=
  measurable_qpExp qp (k + 1) fun z => (measurable_psi_derivs M (σ := ν / 2) hΔ0 hΔ1 t k h d).2.1.comp
    (show Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ =>
      ((q.2.1, (q.2.2, fun i : Fin k => z i.succ + q.1 i)), q.2.1 + z 0)) by fun_prop)

lemma measurable_d2F_qp (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (qp : QParam ν) :
    Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ => d2F_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2 q.2.1) :=
  measurable_qpExp qp (k + 1) fun z => (measurable_psi_derivs M (σ := ν / 2) hΔ0 hΔ1 t k h d).2.2.1.comp
    (show Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ =>
      ((q.2.1, (q.2.2, fun i : Fin k => z i.succ + q.1 i)), q.2.1 + z 0)) by fun_prop)

lemma measurable_dW_qp (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (qp : QParam ν) :
    Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ => dW_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2 q.2.2) :=
  measurable_qpExp qp (k + 1) fun z => (measurable_w_derivs M (σ := ν / 2) hΔ0 hΔ1 t k h d).2.1.comp
    (show Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ =>
      ((q.2.1, (q.2.2, fun i : Fin k => z i.succ + q.1 i)), q.2.2 + z 0)) by fun_prop)

lemma measurable_d2W_qp (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (qp : QParam ν) :
    Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ => d2W_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2 q.2.2) :=
  measurable_qpExp qp (k + 1) fun z => (measurable_w_derivs M (σ := ν / 2) hΔ0 hΔ1 t k h d).2.2.1.comp
    (show Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ =>
      ((q.2.1, (q.2.2, fun i : Fin k => z i.succ + q.1 i)), q.2.2 + z 0)) by fun_prop)

lemma rat_dense_eq_pi {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hrat : ∀ q : Fin m → ℚ, f (fun j => (q j : ℝ)) = g (fun j => (q j : ℝ))) :
    ∀ z : Fin m → ℝ, f z = g z := by
  intro z
  have hseq : ∀ n : ℕ, ∃ q : Fin m → ℚ, dist (fun j => (q j : ℝ)) z < 1 / (n + 1 : ℝ) := fun n => by
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hc : ∀ j : Fin m, ∃ q : ℚ, dist (q : ℝ) (z j) < 1 / (n + 1 : ℝ) := fun j => by
      rcases exists_rat_btwn (show z j - 1 / (n + 1 : ℝ) < z j by linarith) with ⟨q, hq1, hq2⟩
      exact ⟨q, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
    choose q hq using hc
    exact ⟨q, (dist_pi_lt_iff hpos).mpr hq⟩
  choose q hq using hseq
  have htend : Tendsto (fun n => fun j : Fin m => (q n j : ℝ)) atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => lt_of_lt_of_le (hq n) ?_⟩
    have h1 : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact h1.trans hN.le
  have ht1 := (hf.tendsto z).comp htend
  have ht2 := (hg.tendsto z).comp htend
  have heq : (f ∘ fun n j => (q n j : ℝ)) = g ∘ fun n j => (q n j : ℝ) :=
    funext fun n => hrat (q n)
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

end

end FrontierRL.StrategicBandits525

end Stage5B_Kernels

-- ============================================================================
-- Stage5B_BoxConst
-- ============================================================================

section Stage5B_BoxConst

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Metric

namespace FrontierRL.StrategicBandits525

noncomputable section

-- ============================================================================
-- Section 5B.4: Modular Box Constancy (Steps B, C, D on Ioo a b × Ioo c_y d_y)
-- ============================================================================

private lemma measurable_comp_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {g : β → γ} {f : α → β} {h : α → γ}
    (hg : Measurable g) (hf : Measurable f) (heq : ∀ x, g (f x) = h x) :
    Measurable h := by
  have : h = g ∘ f := funext fun x => (heq x).symm
  rw [this]; exact hg.comp hf

private lemma measurableSet_imp {α : Type*} [MeasurableSpace α] {P Q : α → Prop}
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  have heq : {x | P x → Q x} = {x | P x}ᶜ ∪ {x | Q x} := by
    ext x; simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [heq]; exact hP.compl.union hQ

private lemma measurable_intervalIntegral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : β → ℝ → ℝ} (hf : Measurable (fun p : β × ℝ => f p.1 p.2))
    {g : α → β} (hg : Measurable g)
    {l u : α → ℝ} (hl : Measurable l) (hu : Measurable u) :
    Measurable (fun a : α => ∫ x in l a..u a, f (g a) x) := by
  have h1 : Measurable (fun p : α × ℝ => if l p.1 < p.2 ∧ p.2 ≤ u p.1 then f (g p.1) p.2 else 0) := by
    have hs : MeasurableSet {p : α × ℝ | l p.1 < p.2 ∧ p.2 ≤ u p.1} :=
      (measurableSet_lt (hl.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hu.comp measurable_fst))
    exact Measurable.ite hs (hf.comp ((hg.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have h2 : Measurable (fun p : α × ℝ => if u p.1 < p.2 ∧ p.2 ≤ l p.1 then f (g p.1) p.2 else 0) := by
    have hs : MeasurableSet {p : α × ℝ | u p.1 < p.2 ∧ p.2 ≤ l p.1} :=
      (measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hl.comp measurable_fst))
    exact Measurable.ite hs (hf.comp ((hg.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have heq : (fun a : α => ∫ x in l a..u a, f (g a) x) =
      fun a => (∫ x, (if l a < x ∧ x ≤ u a then f (g a) x else 0) ∂volume) -
        (∫ x, (if u a < x ∧ x ≤ l a then f (g a) x else 0) ∂volume) := by
    funext a
    change (∫ x in Ioc (l a) (u a), f (g a) x) - (∫ x in Ioc (u a) (l a), f (g a) x) = _
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    simp only [Set.indicator, mem_Ioc]
  rw [heq]
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.sub
    (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private lemma measurable_psiShiftKernel_cur (M : Mechanism) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y r0 : ℝ) :
    Measurable (psiShiftKernel M Δ t k h d x y r0) :=
  (measurable_psiShiftKernel_joint M hΔ0 hΔ1 t k h d).comp
    ((measurable_const (a := (x, (y, r0)))).prodMk measurable_id)

private lemma measurable_wShiftKernel_cur (M : Mechanism) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (x y r0 : ℝ) :
    Measurable (wShiftKernel M Δ t k h d x y r0) :=
  (measurable_wShiftKernel_joint M hΔ0 hΔ1 t k h d).comp
    ((measurable_const (a := (x, (y, r0)))).prodMk measurable_id)

def BoxEnvMon1 (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (a b c_y d_y : ℝ) (qp : QParam ν) : Prop :=
  ∀ᵐ q ∂((volume.restrict (OmegaC k d)).prod
      ((volume.restrict (Ioo c_y d_y)).prod
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))))),
    q.2.2.1 < q.2.2.2 →
      (V_qp M Δ ν t k h d q.1 qp q.2.2.2 q.2.1 - V_qp M Δ ν t k h d q.1 qp q.2.2.1 q.2.1 =
        ∫ x in q.2.2.1..q.2.2.2, dF_qp M Δ ν t k h d q.1 qp x q.2.1 x) ∧
      (0 ≤ dF_qp M Δ ν t k h d q.1 qp q.2.2.2 q.2.1 q.2.2.2 -
        dF_qp M Δ ν t k h d q.1 qp q.2.2.1 q.2.1 q.2.2.1 -
        ∫ x in q.2.2.1..q.2.2.2, d2F_qp M Δ ν t k h d q.1 qp x q.2.1 x)

def BoxEnvMon2 (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (a b c_y d_y : ℝ) (qp : QParam ν) : Prop :=
  ∀ᵐ q ∂((volume.restrict (OmegaC k d)).prod
      ((volume.restrict (Ioo a b)).prod
        ((volume.restrict (Ioo c_y d_y)).prod (volume.restrict (Ioo c_y d_y))))),
    q.2.2.1 < q.2.2.2 →
      (V_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.2 - V_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.1 =
        ∫ y in q.2.2.1..q.2.2.2, dW_qp M Δ ν t k h d q.1 qp q.2.1 y y) ∧
      (dW_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.2 q.2.2.2 -
        dW_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.1 q.2.2.1 -
        ∫ y in q.2.2.1..q.2.2.2, d2W_qp M Δ ν t k h d q.1 qp q.2.1 y y ≤ 0)

def BoxE1 (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (a b c_y d_y : ℝ) : Prop :=
  ∀ᵐ q ∂((volume.restrict (Ioo c_y d_y)).prod
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))),
    q.2.1 < q.2.2 → ∀ z0 u,
      Sval M Δ (ν / 2) t k h d q.2.2 q.1 z0 u - Sval M Δ (ν / 2) t k h d q.2.1 q.1 z0 u =
        ∫ x in q.2.1..q.2.2, dpsi1 M Δ (ν / 2) t k h d x q.1 (x + z0) u

def BoxE2 (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (a b c_y d_y : ℝ) : Prop :=
  ∀ᵐ q ∂((volume.restrict (Ioo a b)).prod
      ((volume.restrict (Ioo c_y d_y)).prod (volume.restrict (Ioo c_y d_y)))),
    q.2.1 < q.2.2 → ∀ z0 u,
      Sval M Δ (ν / 2) t k h d q.1 q.2.2 z0 u - Sval M Δ (ν / 2) t k h d q.1 q.2.1 z0 u =
        ∫ y in q.2.1..q.2.2, dw1 M Δ (ν / 2) t k h d q.1 y (y + z0) u

def BoxCross1 (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (a b c_y d_y : ℝ) : Prop :=
  ∀ᵐ q ∂((volume.restrict (Ioo a b)).prod
      ((volume.restrict (Ioo c_y d_y)).prod (volume.restrict (Ioo c_y d_y)))),
    ∀ r u, dpsi1 M Δ (ν / 2) t k h d q.1 q.2.2 r u = dpsi1 M Δ (ν / 2) t k h d q.1 q.2.1 r u

def BoxCross2 (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (a b c_y d_y : ℝ) : Prop :=
  ∀ᵐ q ∂((volume.restrict (Ioo c_y d_y)).prod
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))),
    ∀ r u, dw1 M Δ (ν / 2) t k h d q.2.2 q.1 r u = dw1 M Δ (ν / 2) t k h d q.2.1 q.1 r u

def BoxVan1 (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (a b c_y d_y : ℝ) (qp : QParam ν) : Prop :=
  ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
    ∀ᵐ q ∂((volume.restrict (Ioo a b)).prod
        ((volume.restrict (Ioo c_y d_y)).prod (volume.restrict (Ioo c_y d_y)))),
      q.2.1 < q.2.2 → dF_qp M Δ ν t k h d c qp q.1 q.2.2 q.1 -
        dF_qp M Δ ν t k h d c qp q.1 q.2.1 q.1 = 0

def BoxVan2 (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (a b c_y d_y : ℝ) (qp : QParam ν) : Prop :=
  ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
    ∀ᵐ q ∂((volume.restrict (Ioo c_y d_y)).prod
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))),
      q.2.1 < q.2.2 → dW_qp M Δ ν t k h d c qp q.2.2 q.1 q.1 -
        dW_qp M Δ ν t k h d c qp q.2.1 q.1 q.1 = 0

def BoxSign1 (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (a b c_y d_y : ℝ) (qp : QParam ν) : Prop :=
  ∀ᵐ q ∂((volume.restrict (OmegaC k d)).prod
      ((volume.restrict (Ioo c_y d_y)).prod
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))))),
    q.2.2.1 < q.2.2.2 →
      dW_qp M Δ ν t k h d q.1 qp q.2.2.2 q.2.1 q.2.1 -
      dW_qp M Δ ν t k h d q.1 qp q.2.2.1 q.2.1 q.2.1 ≤ 0

def BoxSign2 (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (a b c_y d_y : ℝ) (qp : QParam ν) : Prop :=
  ∀ᵐ q ∂((volume.restrict (OmegaC k d)).prod
      ((volume.restrict (Ioo a b)).prod
        ((volume.restrict (Ioo c_y d_y)).prod (volume.restrict (Ioo c_y d_y))))),
    q.2.2.1 < q.2.2.2 →
      0 ≤ dF_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.2 q.2.1 -
        dF_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.1 q.2.1

lemma box_env_mon_arm1 (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) {a b c_y d_y : ℝ}
    (hIC1_box : ∀ qp : QParam ν, ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ y ∂(volume.restrict (Ioo c_y d_y)),
        ∀ᵐ p ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))),
          M.p t h p.1 y + F_qp M Δ ν t k h d c qp p.1 y p.2 + W_qp M Δ ν t k h d c qp p.1 y y ≤
          V_qp M Δ ν t k h d c qp p.2 y) (qp : QParam ν) :
    BoxEnvMon1 M Δ ν t k h d a b c_y d_y qp := by
  unfold BoxEnvMon1
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  have hgn := gaussNorm_nonneg σ
  have hm_V := measurable_V_qp M hΔ0 hΔ1 t k h d qp
  have hm_dF := measurable_dF_qp M hΔ0 hΔ1 t k h d qp
  have hm_d2F := measurable_d2F_qp M hΔ0 hΔ1 t k h d qp
  have hm_arg1 : Measurable (fun p : ((Fin k → ℝ) × ℝ) × ℝ => (p.1.1, (p.2, p.1.2))) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hm1 : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ × ℝ => q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm2 : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ × ℝ => q.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hmy : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ × ℝ => q.2.1) :=
    measurable_fst.comp measurable_snd
  have hmeas_int1 : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ × ℝ =>
      ∫ x in q.2.2.1..q.2.2.2, dF_qp M Δ ν t k h d q.1 qp x q.2.1 x) :=
    measurable_intervalIntegral_comp
      (f := fun (p : (Fin k → ℝ) × ℝ) (x : ℝ) => dF_qp M Δ ν t k h d p.1 qp x p.2 x)
      (hm_dF.comp hm_arg1) (measurable_fst.prodMk hmy) hm1 hm2
  have hmeas_int2 : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ × ℝ =>
      ∫ x in q.2.2.1..q.2.2.2, d2F_qp M Δ ν t k h d q.1 qp x q.2.1 x) :=
    measurable_intervalIntegral_comp
      (f := fun (p : (Fin k → ℝ) × ℝ) (x : ℝ) => d2F_qp M Δ ν t k h d p.1 qp x p.2 x)
      (hm_d2F.comp hm_arg1) (measurable_fst.prodMk hmy) hm1 hm2
  have hset : MeasurableSet {q : (Fin k → ℝ) × ℝ × ℝ × ℝ |
      q.2.2.1 < q.2.2.2 →
        (V_qp M Δ ν t k h d q.1 qp q.2.2.2 q.2.1 - V_qp M Δ ν t k h d q.1 qp q.2.2.1 q.2.1 =
          ∫ x in q.2.2.1..q.2.2.2, dF_qp M Δ ν t k h d q.1 qp x q.2.1 x) ∧
        (0 ≤ dF_qp M Δ ν t k h d q.1 qp q.2.2.2 q.2.1 q.2.2.2 -
          dF_qp M Δ ν t k h d q.1 qp q.2.2.1 q.2.1 q.2.2.1 -
          ∫ x in q.2.2.1..q.2.2.2, d2F_qp M Δ ν t k h d q.1 qp x q.2.1 x)} := by
    have hm_lt : MeasurableSet {q : (Fin k → ℝ) × ℝ × ℝ × ℝ | q.2.2.1 < q.2.2.2} :=
      measurableSet_lt hm1 hm2
    have hm_eq : MeasurableSet {q : (Fin k → ℝ) × ℝ × ℝ × ℝ |
        V_qp M Δ ν t k h d q.1 qp q.2.2.2 q.2.1 - V_qp M Δ ν t k h d q.1 qp q.2.2.1 q.2.1 =
        ∫ x in q.2.2.1..q.2.2.2, dF_qp M Δ ν t k h d q.1 qp x q.2.1 x} :=
      measurableSet_eq_fun
        ((hm_V.comp (measurable_fst.prodMk (hm2.prodMk hmy))).sub
          (hm_V.comp (measurable_fst.prodMk (hm1.prodMk hmy)))) hmeas_int1
    have hm_le : MeasurableSet {q : (Fin k → ℝ) × ℝ × ℝ × ℝ |
        0 ≤ dF_qp M Δ ν t k h d q.1 qp q.2.2.2 q.2.1 q.2.2.2 -
          dF_qp M Δ ν t k h d q.1 qp q.2.2.1 q.2.1 q.2.2.1 -
          ∫ x in q.2.2.1..q.2.2.2, d2F_qp M Δ ν t k h d q.1 qp x q.2.1 x} :=
      measurableSet_le (measurable_const (a := (0 : ℝ)))
        (((hm_dF.comp (measurable_fst.prodMk (hm2.prodMk hmy))).sub
          (hm_dF.comp (measurable_fst.prodMk (hm1.prodMk hmy)))).sub hmeas_int2)
    exact measurableSet_imp hm_lt (hm_eq.inter hm_le)
  rw [Measure.ae_prod_iff_ae_ae hset]
  filter_upwards [hIC1_box qp] with c hc
  refine (Measure.ae_prod_iff_ae_ae (hset.preimage (measurable_prodMk_left (x := c)))).mpr ?_
  filter_upwards [hc] with y hy
  let F : ℝ → ℝ → ℝ := fun x' r =>
    M.p t h x' y + F_qp M Δ ν t k h d c qp x' y r + W_qp M Δ ν t k h d c qp x' y y
  let F1 : ℝ → ℝ → ℝ := fun x' r => dF_qp M Δ ν t k h d c qp x' y r
  let F2 : ℝ → ℝ → ℝ := fun x' r => d2F_qp M Δ ν t k h d c qp x' y r
  let F3 : ℝ → ℝ → ℝ := fun x' r => d3F_qp M Δ ν t k h d c qp x' y r
  have hF1 : ∀ x' ∈ Ioo a b, ∀ r, HasDerivAt (F x') (F1 x' r) r := fun x' _ r => by
    have hd := ((hasDerivAt_const r (M.p t h x' y)).add
      ((smooth_F_qp M hΔ0 hΔ1 hν t k h d c qp x' y).1 r)).add
      (hasDerivAt_const r (W_qp M Δ ν t k h d c qp x' y y))
    simpa only [zero_add, add_zero] using hd
  have hF2 : ∀ x' ∈ Ioo a b, ∀ r, HasDerivAt (F1 x') (F2 x' r) r := fun x' _ r =>
    (smooth_F_qp M hΔ0 hΔ1 hν t k h d c qp x' y).2.1 r
  have hF3 : ∀ x' ∈ Ioo a b, ∀ r, HasDerivAt (F2 x') (F3 x' r) r := fun x' _ r =>
    (smooth_F_qp M hΔ0 hΔ1 hν t k h d c qp x' y).2.2.1 r
  have hF3c : ∀ x' ∈ Ioo a b, Continuous (F3 x') := fun x' _ =>
    (smooth_F_qp M hΔ0 hΔ1 hν t k h d c qp x' y).2.2.2
  have hF1_bd : ∀ x' r, |F1 x' r| ≤ (k : ℝ) * gaussNorm1 σ := fun x' r =>
    abs_qpExp_le qp (k + 1) (mul_nonneg (Nat.cast_nonneg k) hgn.1)
      fun z => (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x' y _ _).2.1
  have hF2_bd : ∀ x' r, |F2 x' r| ≤ (k : ℝ) * gaussNorm2 σ := fun x' r =>
    abs_qpExp_le qp (k + 1) (mul_nonneg (Nat.cast_nonneg k) hgn.2.1)
      fun z => (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x' y _ _).2.2.1
  have hF3_bd : ∀ x' r, |F3 x' r| ≤ (k : ℝ) * gaussNorm3 σ := fun x' r =>
    abs_qpExp_le qp (k + 1) (mul_nonneg (Nat.cast_nonneg k) hgn.2.2)
      fun z => (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x' y _ _).2.2.2
  have hV_bd : ∀ x', |F x' x'| ≤ 1 + 2 * (k : ℝ) := fun x' => by
    have hp := M.p_nonneg t h x' y; have hp1 := M.p_le_one t h x' y
    have h1 : |F_qp M Δ ν t k h d c qp x' y x'| ≤ (k : ℝ) :=
      abs_qpExp_le qp (k + 1) (Nat.cast_nonneg k)
        fun z => (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x' y _ _).1
    have h2 : |W_qp M Δ ν t k h d c qp x' y y| ≤ (k : ℝ) :=
      abs_qpExp_le qp (k + 1) (Nat.cast_nonneg k)
        fun z => (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x' y _ _).1
    have h0 : |M.p t h x' y| ≤ 1 := by rw [abs_of_nonneg hp]; exact hp1
    calc |M.p t h x' y + F_qp M Δ ν t k h d c qp x' y x' + W_qp M Δ ν t k h d c qp x' y y|
        ≤ |M.p t h x' y + F_qp M Δ ν t k h d c qp x' y x'| + |W_qp M Δ ν t k h d c qp x' y y| :=
          abs_add_le _ _
      _ ≤ |M.p t h x' y| + |F_qp M Δ ν t k h d c qp x' y x'| + |W_qp M Δ ν t k h d c qp x' y y| := by
          linarith [abs_add_le (M.p t h x' y) (F_qp M Δ ν t k h d c qp x' y x')]
      _ ≤ 1 + 2 * (k : ℝ) := by linarith
  obtain ⟨A, _, hA_null, hA_ic⟩ := ae_ic_to_full_set_ic (mul_nonneg (Nat.cast_nonneg k) hgn.1)
    hF1 (fun x' _ r => hF1_bd x' r) hy
  have hm_cx : Measurable (fun x : ℝ => (c, (x, y))) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hVm : AEStronglyMeasurable (fun x => F x x) volume :=
    (hm_V.comp hm_cx).aestronglyMeasurable
  have hg1m : AEStronglyMeasurable (fun x => F1 x x) volume :=
    (hm_dF.comp hm_cx).aestronglyMeasurable
  have hg2m : AEStronglyMeasurable (fun x => F2 x x) volume :=
    (hm_d2F.comp hm_cx).aestronglyMeasurable
  obtain ⟨L1, _, hL1_null, hL1_eq⟩ := envelope_of_sandwich (mul_nonneg (Nat.cast_nonneg k) hgn.1)
    hA_null hVm hg1m hV_bd (fun x => hF1_bd x x) hF1 hF2
    (fun x hx => continuous_iff_continuousAt.mpr fun r => (hF3 x hx r).continuousAt)
    (fun x _ r => hF2_bd x r) hA_ic
  obtain ⟨L2, _, hL2_null, hL2_le⟩ := monotonicity_limit (mul_nonneg (Nat.cast_nonneg k) hgn.2.1)
    hA_null hg1m hg2m (fun x => hF1_bd x x) (fun x => hF2_bd x x)
    hF1 hF2 hF3 hF3c (fun x _ r => hF3_bd x r) hA_ic
  have hL_ae : ∀ᵐ x ∂(volume.restrict (Ioo a b)), x ∈ L1 ∩ L2 := by
    have h1 : ∀ᵐ x ∂(volume.restrict (Ioo a b)), x ∈ L1 := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm]
      exact hL1_null
    have h2 : ∀ᵐ x ∂(volume.restrict (Ioo a b)), x ∈ L2 := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm]
      exact hL2_null
    exact h1.and h2
  have hprod_L : ∀ᵐ p ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))),
      p.1 ∈ L1 ∩ L2 := Measure.quasiMeasurePreserving_fst.ae hL_ae
  have hprod_R : ∀ᵐ p ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))),
      p.2 ∈ L1 ∩ L2 := Measure.quasiMeasurePreserving_snd.ae hL_ae
  filter_upwards [hprod_L, hprod_R] with p ⟨hp11, hp12⟩ ⟨hp21, hp22⟩ hlt
  exact ⟨hL1_eq p.1 hp11 p.2 hp21 hlt, hL2_le p.1 hp12 p.2 hp22 hlt⟩

lemma box_env_mon_arm2 (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) {a b c_y d_y : ℝ}
    (hIC2_box : ∀ qp : QParam ν, ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ x ∂(volume.restrict (Ioo a b)),
        ∀ᵐ p ∂((volume.restrict (Ioo c_y d_y)).prod (volume.restrict (Ioo c_y d_y))),
          V_qp M Δ ν t k h d c qp x p.2 ≤
          M.p t h x p.1 + F_qp M Δ ν t k h d c qp x p.1 x + W_qp M Δ ν t k h d c qp x p.1 p.2)
    (qp : QParam ν) :
    BoxEnvMon2 M Δ ν t k h d a b c_y d_y qp := by
  unfold BoxEnvMon2
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  have hgn := gaussNorm_nonneg σ
  have hm_V := measurable_V_qp M hΔ0 hΔ1 t k h d qp
  have hm_dW := measurable_dW_qp M hΔ0 hΔ1 t k h d qp
  have hm_d2W := measurable_d2W_qp M hΔ0 hΔ1 t k h d qp
  have hm_arg2 : Measurable (fun p : ((Fin k → ℝ) × ℝ) × ℝ => (p.1.1, (p.1.2, p.2))) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hm1 : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ × ℝ => q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm2 : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ × ℝ => q.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hmx : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ × ℝ => q.2.1) :=
    measurable_fst.comp measurable_snd
  have hmeas_int1 : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ × ℝ =>
      ∫ y in q.2.2.1..q.2.2.2, dW_qp M Δ ν t k h d q.1 qp q.2.1 y y) :=
    measurable_intervalIntegral_comp
      (f := fun (p : (Fin k → ℝ) × ℝ) (y : ℝ) => dW_qp M Δ ν t k h d p.1 qp p.2 y y)
      (hm_dW.comp hm_arg2) (measurable_fst.prodMk hmx) hm1 hm2
  have hmeas_int2 : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ × ℝ =>
      ∫ y in q.2.2.1..q.2.2.2, d2W_qp M Δ ν t k h d q.1 qp q.2.1 y y) :=
    measurable_intervalIntegral_comp
      (f := fun (p : (Fin k → ℝ) × ℝ) (y : ℝ) => d2W_qp M Δ ν t k h d p.1 qp p.2 y y)
      (hm_d2W.comp hm_arg2) (measurable_fst.prodMk hmx) hm1 hm2
  have hset : MeasurableSet {q : (Fin k → ℝ) × ℝ × ℝ × ℝ |
      q.2.2.1 < q.2.2.2 →
        (V_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.2 - V_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.1 =
          ∫ y in q.2.2.1..q.2.2.2, dW_qp M Δ ν t k h d q.1 qp q.2.1 y y) ∧
        (dW_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.2 q.2.2.2 -
          dW_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.1 q.2.2.1 -
          ∫ y in q.2.2.1..q.2.2.2, d2W_qp M Δ ν t k h d q.1 qp q.2.1 y y ≤ 0)} := by
    have hm_lt : MeasurableSet {q : (Fin k → ℝ) × ℝ × ℝ × ℝ | q.2.2.1 < q.2.2.2} :=
      measurableSet_lt hm1 hm2
    have hm_eq : MeasurableSet {q : (Fin k → ℝ) × ℝ × ℝ × ℝ |
        V_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.2 - V_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.1 =
        ∫ y in q.2.2.1..q.2.2.2, dW_qp M Δ ν t k h d q.1 qp q.2.1 y y} :=
      measurableSet_eq_fun
        ((hm_V.comp (measurable_fst.prodMk (hmx.prodMk hm2))).sub
          (hm_V.comp (measurable_fst.prodMk (hmx.prodMk hm1)))) hmeas_int1
    have hm_le : MeasurableSet {q : (Fin k → ℝ) × ℝ × ℝ × ℝ |
        dW_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.2 q.2.2.2 -
          dW_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.1 q.2.2.1 -
          ∫ y in q.2.2.1..q.2.2.2, d2W_qp M Δ ν t k h d q.1 qp q.2.1 y y ≤ 0} :=
      measurableSet_le
        (((hm_dW.comp (measurable_fst.prodMk (hmx.prodMk hm2))).sub
          (hm_dW.comp (measurable_fst.prodMk (hmx.prodMk hm1)))).sub hmeas_int2)
        (measurable_const (a := (0 : ℝ)))
    exact measurableSet_imp hm_lt (hm_eq.inter hm_le)
  rw [Measure.ae_prod_iff_ae_ae hset]
  filter_upwards [hIC2_box qp] with c hc
  refine (Measure.ae_prod_iff_ae_ae (hset.preimage (measurable_prodMk_left (x := c)))).mpr ?_
  filter_upwards [hc] with x hx
  let F : ℝ → ℝ → ℝ := fun y' r =>
    -(M.p t h x y' + F_qp M Δ ν t k h d c qp x y' x + W_qp M Δ ν t k h d c qp x y' r)
  let F1 : ℝ → ℝ → ℝ := fun y' r => -(dW_qp M Δ ν t k h d c qp x y' r)
  let F2 : ℝ → ℝ → ℝ := fun y' r => -(d2W_qp M Δ ν t k h d c qp x y' r)
  let F3 : ℝ → ℝ → ℝ := fun y' r => -(d3W_qp M Δ ν t k h d c qp x y' r)
  have hF1 : ∀ y' ∈ Ioo c_y d_y, ∀ r, HasDerivAt (F y') (F1 y' r) r := fun y' _ r => by
    have hd := ((hasDerivAt_const r (M.p t h x y' + F_qp M Δ ν t k h d c qp x y' x)).add
      ((smooth_W_qp M hΔ0 hΔ1 hν t k h d c qp x y').1 r)).neg
    simpa only [zero_add] using hd
  have hF2 : ∀ y' ∈ Ioo c_y d_y, ∀ r, HasDerivAt (F1 y') (F2 y' r) r := fun y' _ r =>
    ((smooth_W_qp M hΔ0 hΔ1 hν t k h d c qp x y').2.1 r).neg
  have hF3 : ∀ y' ∈ Ioo c_y d_y, ∀ r, HasDerivAt (F2 y') (F3 y' r) r := fun y' _ r =>
    ((smooth_W_qp M hΔ0 hΔ1 hν t k h d c qp x y').2.2.1 r).neg
  have hF3c : ∀ y' ∈ Ioo c_y d_y, Continuous (F3 y') := fun y' _ =>
    (smooth_W_qp M hΔ0 hΔ1 hν t k h d c qp x y').2.2.2.neg
  have hF1_bd : ∀ y' r, |F1 y' r| ≤ (k : ℝ) * gaussNorm1 σ := fun y' r => by
    dsimp only [F1]; rw [abs_neg]
    exact abs_qpExp_le qp (k + 1) (mul_nonneg (Nat.cast_nonneg k) hgn.1)
      fun z => (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x y' _ _).2.1
  have hF2_bd : ∀ y' r, |F2 y' r| ≤ (k : ℝ) * gaussNorm2 σ := fun y' r => by
    dsimp only [F2]; rw [abs_neg]
    exact abs_qpExp_le qp (k + 1) (mul_nonneg (Nat.cast_nonneg k) hgn.2.1)
      fun z => (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x y' _ _).2.2.1
  have hF3_bd : ∀ y' r, |F3 y' r| ≤ (k : ℝ) * gaussNorm3 σ := fun y' r => by
    dsimp only [F3]; rw [abs_neg]
    exact abs_qpExp_le qp (k + 1) (mul_nonneg (Nat.cast_nonneg k) hgn.2.2)
      fun z => (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x y' _ _).2.2.2
  have hV_bd : ∀ y', |F y' y'| ≤ 1 + 2 * (k : ℝ) := fun y' => by
    dsimp only [F]; rw [abs_neg]
    have hp := M.p_nonneg t h x y'; have hp1 := M.p_le_one t h x y'
    have h1 : |F_qp M Δ ν t k h d c qp x y' x| ≤ (k : ℝ) :=
      abs_qpExp_le qp (k + 1) (Nat.cast_nonneg k)
        fun z => (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x y' _ _).1
    have h2 : |W_qp M Δ ν t k h d c qp x y' y'| ≤ (k : ℝ) :=
      abs_qpExp_le qp (k + 1) (Nat.cast_nonneg k)
        fun z => (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x y' _ _).1
    have h0 : |M.p t h x y'| ≤ 1 := by rw [abs_of_nonneg hp]; exact hp1
    calc |M.p t h x y' + F_qp M Δ ν t k h d c qp x y' x + W_qp M Δ ν t k h d c qp x y' y'|
        ≤ |M.p t h x y' + F_qp M Δ ν t k h d c qp x y' x| + |W_qp M Δ ν t k h d c qp x y' y'| :=
          abs_add_le _ _
      _ ≤ |M.p t h x y'| + |F_qp M Δ ν t k h d c qp x y' x| + |W_qp M Δ ν t k h d c qp x y' y'| := by
          linarith [abs_add_le (M.p t h x y') (F_qp M Δ ν t k h d c qp x y' x)]
      _ ≤ 1 + 2 * (k : ℝ) := by linarith
  have hx_neg : ∀ᵐ p ∂((volume.restrict (Ioo c_y d_y)).prod (volume.restrict (Ioo c_y d_y))),
      F p.1 p.2 ≤ F p.2 p.2 := by
    filter_upwards [hx] with p hp
    dsimp only [F, V_qp] at hp ⊢; linarith
  obtain ⟨A, _, hA_null, hA_ic⟩ := ae_ic_to_full_set_ic (mul_nonneg (Nat.cast_nonneg k) hgn.1)
    hF1 (fun y' _ r => hF1_bd y' r) hx_neg
  have hm_cy : Measurable (fun y : ℝ => (c, (x, y))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hVm : AEStronglyMeasurable (fun y => F y y) volume :=
    ((hm_V.comp hm_cy).neg).aestronglyMeasurable
  have hg1m : AEStronglyMeasurable (fun y => F1 y y) volume :=
    ((hm_dW.comp hm_cy).neg).aestronglyMeasurable
  have hg2m : AEStronglyMeasurable (fun y => F2 y y) volume :=
    ((hm_d2W.comp hm_cy).neg).aestronglyMeasurable
  obtain ⟨L1, _, hL1_null, hL1_eq⟩ := envelope_of_sandwich (mul_nonneg (Nat.cast_nonneg k) hgn.1)
    hA_null hVm hg1m hV_bd (fun y => hF1_bd y y) hF1 hF2
    (fun y hy => continuous_iff_continuousAt.mpr fun r => (hF3 y hy r).continuousAt)
    (fun y _ r => hF2_bd y r) hA_ic
  obtain ⟨L2, _, hL2_null, hL2_le⟩ := monotonicity_limit (mul_nonneg (Nat.cast_nonneg k) hgn.2.1)
    hA_null hg1m hg2m (fun y => hF1_bd y y) (fun y => hF2_bd y y)
    hF1 hF2 hF3 hF3c (fun y _ r => hF3_bd y r) hA_ic
  have hL_ae : ∀ᵐ y ∂(volume.restrict (Ioo c_y d_y)), y ∈ L1 ∩ L2 := by
    have h1 : ∀ᵐ y ∂(volume.restrict (Ioo c_y d_y)), y ∈ L1 := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm]
      exact hL1_null
    have h2 : ∀ᵐ y ∂(volume.restrict (Ioo c_y d_y)), y ∈ L2 := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm]
      exact hL2_null
    exact h1.and h2
  have hprod_L : ∀ᵐ p ∂((volume.restrict (Ioo c_y d_y)).prod (volume.restrict (Ioo c_y d_y))),
      p.1 ∈ L1 ∩ L2 := Measure.quasiMeasurePreserving_fst.ae hL_ae
  have hprod_R : ∀ᵐ p ∂((volume.restrict (Ioo c_y d_y)).prod (volume.restrict (Ioo c_y d_y))),
      p.2 ∈ L1 ∩ L2 := Measure.quasiMeasurePreserving_snd.ae hL_ae
  filter_upwards [hprod_L, hprod_R] with p ⟨hp11, hp12⟩ ⟨hp21, hp22⟩ hlt
  have he1 := hL1_eq p.1 hp11 p.2 hp21 hlt
  have hm2 := hL2_le p.1 hp12 p.2 hp22 hlt
  simp only [F, F1, F2, intervalIntegral.integral_neg] at he1 hm2
  exact ⟨by dsimp only [V_qp]; linarith, by linarith⟩

lemma box_E1_pointwise (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (hd : ∀ j, d j ∈ DSet Δ) {a b c_y d_y : ℝ}
    (hEnvMon1 : ∀ qp : QParam ν, BoxEnvMon1 M Δ ν t k h d a b c_y d_y qp) :
    BoxE1 M Δ ν t k h d a b c_y d_y := by
  unfold BoxE1
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  have hmp_psi := measurable_psi_derivs M (σ := σ) hΔ0 hΔ1 t k h d
  have hswap : ∀ qp : QParam ν,
      ∀ᵐ q ∂((volume.restrict (Ioo c_y d_y)).prod
          ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))),
        ∀ᵐ c ∂(volume.restrict (OmegaC k d)), q.2.1 < q.2.2 →
          V_qp M Δ ν t k h d c qp q.2.2 q.1 - V_qp M Δ ν t k h d c qp q.2.1 q.1 =
            ∫ x in q.2.1..q.2.2, dF_qp M Δ ν t k h d c qp x q.1 x := fun qp => by
    have h1 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hEnvMon1 qp)
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with q hq
    filter_upwards [hq] with c hc hlt
    exact (hc hlt).1
  filter_upwards [ae_all_iff.mpr hswap] with ⟨y, α, β⟩ hqp hlt
  let F0 : (Fin (k + 1) → ℝ) → ℝ := fun yvec =>
    (M.p t h β y - M.p t h α y) +
    (psiShiftKernel M Δ t k h d β y β yvec + wShiftKernel M Δ t k h d β y y yvec) -
    (psiShiftKernel M Δ t k h d α y α yvec + wShiftKernel M Δ t k h d α y y yvec)
  let F1 : (Fin (k + 1) → ℝ) → ℝ := fun yvec =>
    -(∫ x in α..β, psiShiftKernel M Δ t k h d x y x yvec)
  let B := 2 + (4 + (β - α)) * (k : ℝ)
  have hB : 0 ≤ B := by
    dsimp only [B]
    have : 0 ≤ β - α := by linarith
    positivity
  have hm_p := measurable_psiShiftKernel_joint M hΔ0 hΔ1 t k h d
  have hF0m : Measurable F0 :=
    (measurable_const.add
      ((measurable_psiShiftKernel_cur M hΔ0 hΔ1 t k h d β y β).add
       (measurable_wShiftKernel_cur M hΔ0 hΔ1 t k h d β y y))).sub
      ((measurable_psiShiftKernel_cur M hΔ0 hΔ1 t k h d α y α).add
       (measurable_wShiftKernel_cur M hΔ0 hΔ1 t k h d α y y))
  have hF1m : Measurable F1 := by
    have hm_int : Measurable (fun q : (Fin (k + 1) → ℝ) × ℝ =>
        psiShiftKernel M Δ t k h d q.2 y q.2 q.1) :=
      hm_p.comp ((measurable_snd.prodMk ((measurable_const (a := y)).prodMk measurable_snd)).prodMk measurable_fst)
    exact (measurable_intervalIntegral_comp (f := fun yvec x =>
      psiShiftKernel M Δ t k h d x y x yvec) hm_int measurable_id measurable_const measurable_const).neg
  have hF0b : ∀ yvec, |F0 yvec| ≤ B := fun yvec => by
    have h1 : |M.p t h β y - M.p t h α y| ≤ 2 := by
      have := M.p_nonneg t h β y; have := M.p_le_one t h β y
      have := M.p_nonneg t h α y; have := M.p_le_one t h α y
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d β y β yvec
    have h3 := abs_wShiftKernel_le M hΔ0 hΔ1 t k h d β y y yvec
    have h4 := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d α y α yvec
    have h5 := abs_wShiftKernel_le M hΔ0 hΔ1 t k h d α y y yvec
    have hba : 0 ≤ (β - α) * (k : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg k)
    dsimp only [F0, B]
    have ha1 := abs_sub ((M.p t h β y - M.p t h α y) +
      (psiShiftKernel M Δ t k h d β y β yvec + wShiftKernel M Δ t k h d β y y yvec))
      (psiShiftKernel M Δ t k h d α y α yvec + wShiftKernel M Δ t k h d α y y yvec)
    have ha2 := abs_add_le (M.p t h β y - M.p t h α y)
      (psiShiftKernel M Δ t k h d β y β yvec + wShiftKernel M Δ t k h d β y y yvec)
    have ha3 := abs_add_le (psiShiftKernel M Δ t k h d β y β yvec)
      (wShiftKernel M Δ t k h d β y y yvec)
    have ha4 := abs_add_le (psiShiftKernel M Δ t k h d α y α yvec)
      (wShiftKernel M Δ t k h d α y y yvec)
    linarith
  have hF1b : ∀ yvec, |F1 yvec| ≤ B := fun yvec => by
    dsimp only [F1, B]
    rw [abs_neg, intervalIntegral.integral_of_le hlt.le]
    have hfin : volume (Ioc α β) < ∞ := by simp
    calc |∫ x in Ioc α β, psiShiftKernel M Δ t k h d x y x yvec|
        ≤ ∫ x in Ioc α β, |psiShiftKernel M Δ t k h d x y x yvec| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x => psiShiftKernel M Δ t k h d x y x yvec)
      _ ≤ ∫ _ in Ioc α β, (k : ℝ) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrableOn_const hfin.ne)
            (Eventually.of_forall fun x => abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x y x yvec)
      _ = (β - α) * (k : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]
      _ ≤ 2 + (4 + (β - α)) * (k : ℝ) := by have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have hg_eq : ∀ z : Fin (k + 1) → ℝ,
      gaussWeightedConv σ F0 F1 z =
        Sval M Δ σ t k h d β y (z 0) (fun i => z i.succ) -
        Sval M Δ σ t k h d α y (z 0) (fun i => z i.succ) -
        ∫ x in α..β, dpsi1 M Δ σ t k h d x y (x + z 0) (fun i => z i.succ) := fun z => by
    have hpart0 : gaussWeightedConv σ F0 0 z =
        Sval M Δ σ t k h d β y (z 0) (fun i => z i.succ) -
        Sval M Δ σ t k h d α y (z 0) (fun i => z i.succ) := by
      simp only [Sval]
      rw [psi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d β y β z,
        w1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d β y y z,
        psi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d α y α z,
        w1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d α y y z]
      simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, mul_zero, add_zero]
      have hi : ∀ (G : (Fin (k + 1) → ℝ) → ℝ), Measurable G → (∀ yvec, |G yvec| ≤ B) →
          Integrable (fun yvec => G yvec * gaussKernelProd σ z yvec) volume := fun G hGm hGb =>
        ((integrable_gaussKernelProd z).const_mul B).mono'
          (hGm.mul (by unfold gaussKernelProd; fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun yvec => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernelProd_nonneg σ z yvec)]
            exact mul_le_mul_of_nonneg_right (hGb yvec) (gaussKernelProd_nonneg σ z yvec))
      have hc_eq : M.p t h β y - M.p t h α y =
          ∫ yvec, (M.p t h β y - M.p t h α y) * gaussKernelProd σ z yvec := by
        rw [integral_const_mul, integral_gaussKernelProd hσ z, mul_one]
      have hba : 0 ≤ (β - α) * (k : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg k)
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hi0 := hi (fun _ => M.p t h β y - M.p t h α y) measurable_const (fun _ => by
        have := M.p_nonneg t h β y; have := M.p_le_one t h β y
        have := M.p_nonneg t h α y; have := M.p_le_one t h α y
        calc |M.p t h β y - M.p t h α y| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          _ ≤ B := by dsimp only [B]; linarith)
      have hi1 := hi (psiShiftKernel M Δ t k h d β y β)
        (measurable_psiShiftKernel_cur M hΔ0 hΔ1 t k h d β y β)
        (fun yvec => (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d β y β yvec).trans (by dsimp only [B]; linarith))
      have hi2 := hi (wShiftKernel M Δ t k h d β y y)
        (measurable_wShiftKernel_cur M hΔ0 hΔ1 t k h d β y y)
        (fun yvec => (abs_wShiftKernel_le M hΔ0 hΔ1 t k h d β y y yvec).trans (by dsimp only [B]; linarith))
      have hi3 := hi (psiShiftKernel M Δ t k h d α y α)
        (measurable_psiShiftKernel_cur M hΔ0 hΔ1 t k h d α y α)
        (fun yvec => (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d α y α yvec).trans (by dsimp only [B]; linarith))
      have hi4 := hi (wShiftKernel M Δ t k h d α y y)
        (measurable_wShiftKernel_cur M hΔ0 hΔ1 t k h d α y y)
        (fun yvec => (abs_wShiftKernel_le M hΔ0 hΔ1 t k h d α y y yvec).trans (by dsimp only [B]; linarith))
      have h12 : Integrable (fun yvec =>
          psiShiftKernel M Δ t k h d β y β yvec * gaussKernelProd σ z yvec +
          wShiftKernel M Δ t k h d β y y yvec * gaussKernelProd σ z yvec) volume := hi1.add hi2
      have h34 : Integrable (fun yvec =>
          psiShiftKernel M Δ t k h d α y α yvec * gaussKernelProd σ z yvec +
          wShiftKernel M Δ t k h d α y y yvec * gaussKernelProd σ z yvec) volume := hi3.add hi4
      have h012 : Integrable (fun yvec =>
          (M.p t h β y - M.p t h α y) * gaussKernelProd σ z yvec +
          (psiShiftKernel M Δ t k h d β y β yvec * gaussKernelProd σ z yvec +
           wShiftKernel M Δ t k h d β y y yvec * gaussKernelProd σ z yvec)) volume := hi0.add h12
      have hsum_eq : (∫ yvec, F0 yvec * gaussKernelProd σ z yvec) =
          (∫ yvec, (M.p t h β y - M.p t h α y) * gaussKernelProd σ z yvec) +
          ((∫ yvec, psiShiftKernel M Δ t k h d β y β yvec * gaussKernelProd σ z yvec) +
           (∫ yvec, wShiftKernel M Δ t k h d β y y yvec * gaussKernelProd σ z yvec)) -
          ((∫ yvec, psiShiftKernel M Δ t k h d α y α yvec * gaussKernelProd σ z yvec) +
           (∫ yvec, wShiftKernel M Δ t k h d α y y yvec * gaussKernelProd σ z yvec)) := by
        rw [← integral_add hi1 hi2, ← integral_add hi3 hi4,
          ← integral_add hi0 h12, ← integral_sub h012 h34]
        refine integral_congr_ae (Eventually.of_forall fun yvec => by dsimp only [F0]; ring)
      rw [hsum_eq, ← hc_eq]; ring
    have hpart1 : gaussWeightedConv σ 0 F1 z =
        -(∫ x in α..β, dpsi1 M Δ σ t k h d x y (x + z 0) (fun i => z i.succ)) := by
      rw [integral_dpsi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d hlt.le y z]
      simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, zero_add, F1]
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun yvec => by ring)
    have hadd := gaussWeightedConv_add hσ (F₀ := F0) (F₁ := 0) (G₀ := 0) (G₁ := F1)
      hF0m measurable_const measurable_const hF1m
      hF0b (fun _ => by simpa using hB) (fun _ => by simpa using hB) hF1b z
    have hF0_eq : (fun yvec => F0 yvec + (0 : (Fin (k + 1) → ℝ) → ℝ) yvec) = F0 := by funext _; simp
    have hF1_eq : (fun yvec => (0 : (Fin (k + 1) → ℝ) → ℝ) yvec + F1 yvec) = F1 := by funext _; simp
    rw [hF0_eq, hF1_eq, hpart0, hpart1] at hadd
    linarith
  have hg_bd : ∀ z : Fin (k + 1) → ℝ,
      |gaussWeightedConv σ F0 F1 z| ≤ 2 + 4 * (k : ℝ) + (β - α) * ((k : ℝ) * gaussNorm1 σ) := fun z => by
    rw [hg_eq z]
    have hSbd : ∀ x', |Sval M Δ σ t k h d x' y (z 0) (fun i => z i.succ)| ≤ 1 + 2 * (k : ℝ) := fun x' => by
      have hp := M.p_nonneg t h x' y; have hp1 := M.p_le_one t h x' y
      have h1 := (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x' y (x' + z 0) (fun i => z i.succ)).1
      have h2 := (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x' y (y + z 0) (fun i => z i.succ)).1
      dsimp only [Sval]
      have ha1 := abs_add_le (M.p t h x' y + psi1 M Δ σ t k h d x' y (x' + z 0) (fun i => z i.succ))
        (w1 M Δ σ t k h d x' y (y + z 0) (fun i => z i.succ))
      have ha2 := abs_add_le (M.p t h x' y) (psi1 M Δ σ t k h d x' y (x' + z 0) (fun i => z i.succ))
      rw [abs_of_nonneg hp] at ha2
      linarith
    have hint_bd : |∫ x in α..β, dpsi1 M Δ σ t k h d x y (x + z 0) (fun i => z i.succ)| ≤
        (β - α) * ((k : ℝ) * gaussNorm1 σ) := by
      rw [intervalIntegral.integral_of_le hlt.le]
      have hfin : volume (Ioc α β) < ∞ := by simp
      calc |∫ x in Ioc α β, dpsi1 M Δ σ t k h d x y (x + z 0) (fun i => z i.succ)|
          ≤ ∫ x in Ioc α β, |dpsi1 M Δ σ t k h d x y (x + z 0) (fun i => z i.succ)| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun x => dpsi1 M Δ σ t k h d x y (x + z 0) (fun i => z i.succ))
        _ ≤ ∫ _ in Ioc α β, (k : ℝ) * gaussNorm1 σ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrableOn_const hfin.ne)
              (Eventually.of_forall fun x =>
                (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x y (x + z 0) (fun i => z i.succ)).2.1)
        _ = (β - α) * ((k : ℝ) * gaussNorm1 σ) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]
    have ha1 := abs_sub (Sval M Δ σ t k h d β y (z 0) (fun i => z i.succ) -
      Sval M Δ σ t k h d α y (z 0) (fun i => z i.succ))
      (∫ x in α..β, dpsi1 M Δ σ t k h d x y (x + z 0) (fun i => z i.succ))
    have ha2 := abs_sub (Sval M Δ σ t k h d β y (z 0) (fun i => z i.succ))
      (Sval M Δ σ t k h d α y (z 0) (fun i => z i.succ))
    linarith [hSbd β, hSbd α]
  have hzero := threePt_binomial_vanishing_implies_zero hν hσ hB hF0m hF1m hF0b hF1b
    hg_bd (isOpen_OmegaC k d) (OmegaC_nonempty hΔ0 hd) (fun qp => by
      filter_upwards [hqp qp] with c hc
      have hvan_c := hc hlt
      simp_rw [hg_eq, Fin.cons_zero, Fin.cons_succ]
      rw [qpExp_sub, qpExp_sub, ← V_qp_eq_qpExp, ← V_qp_eq_qpExp]
      have hcomm : qpExp qp (k + 1) (fun z =>
            ∫ x in α..β, dpsi1 M Δ σ t k h d x y (x + z 0) (fun i => z i.succ + c i)) =
          ∫ x in α..β, dF_qp M Δ ν t k h d c qp x y x := by
        symm
        exact intervalIntegral_qpExp_comm qp hlt.le fun z => by
          have hfin : volume (Ioc α β) < ∞ := by simp
          exact (integrableOn_const hfin.ne (C := (k : ℝ) * gaussNorm1 σ)).mono'
            (hmp_psi.2.1.comp (show Measurable (fun x : ℝ =>
              ((x, (y, fun i : Fin k => z i.succ + c i)), x + z 0)) by fun_prop)).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              simpa [Real.norm_eq_abs] using
                (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x y (x + z 0) _).2.1)
      rw [hcomm]; linarith)
  intro z0 u
  have hz := hzero (Fin.cons z0 u)
  rw [hg_eq] at hz
  simp only [Fin.cons_zero, Fin.cons_succ] at hz
  linarith

lemma box_E2_pointwise (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (hd : ∀ j, d j ∈ DSet Δ) {a b c_y d_y : ℝ}
    (hEnvMon2 : ∀ qp : QParam ν, BoxEnvMon2 M Δ ν t k h d a b c_y d_y qp) :
    BoxE2 M Δ ν t k h d a b c_y d_y := by
  unfold BoxE2
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  have hmp_w := measurable_w_derivs M (σ := σ) hΔ0 hΔ1 t k h d
  have hswap : ∀ qp : QParam ν,
      ∀ᵐ q ∂((volume.restrict (Ioo a b)).prod
          ((volume.restrict (Ioo c_y d_y)).prod (volume.restrict (Ioo c_y d_y)))),
        ∀ᵐ c ∂(volume.restrict (OmegaC k d)), q.2.1 < q.2.2 →
          V_qp M Δ ν t k h d c qp q.1 q.2.2 - V_qp M Δ ν t k h d c qp q.1 q.2.1 =
            ∫ y in q.2.1..q.2.2, dW_qp M Δ ν t k h d c qp q.1 y y := fun qp => by
    have h1 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hEnvMon2 qp)
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with q hq
    filter_upwards [hq] with c hc hlt
    exact (hc hlt).1
  filter_upwards [ae_all_iff.mpr hswap] with ⟨x, γ, δ⟩ hqp hlt
  let F0 : (Fin (k + 1) → ℝ) → ℝ := fun yvec =>
    (M.p t h x δ - M.p t h x γ) +
    (psiShiftKernel M Δ t k h d x δ x yvec + wShiftKernel M Δ t k h d x δ δ yvec) -
    (psiShiftKernel M Δ t k h d x γ x yvec + wShiftKernel M Δ t k h d x γ γ yvec)
  let F1 : (Fin (k + 1) → ℝ) → ℝ := fun yvec =>
    -(∫ y in γ..δ, wShiftKernel M Δ t k h d x y y yvec)
  let B := 2 + (4 + (δ - γ)) * (k : ℝ)
  have hB : 0 ≤ B := by
    dsimp only [B]
    have : 0 ≤ δ - γ := by linarith
    positivity
  have hm_w := measurable_wShiftKernel_joint M hΔ0 hΔ1 t k h d
  have hF0m : Measurable F0 :=
    (measurable_const.add
      ((measurable_psiShiftKernel_cur M hΔ0 hΔ1 t k h d x δ x).add
       (measurable_wShiftKernel_cur M hΔ0 hΔ1 t k h d x δ δ))).sub
      ((measurable_psiShiftKernel_cur M hΔ0 hΔ1 t k h d x γ x).add
       (measurable_wShiftKernel_cur M hΔ0 hΔ1 t k h d x γ γ))
  have hF1m : Measurable F1 := by
    have hm_int : Measurable (fun q : (Fin (k + 1) → ℝ) × ℝ =>
        wShiftKernel M Δ t k h d x q.2 q.2 q.1) :=
      hm_w.comp (((measurable_const (a := x)).prodMk (measurable_snd.prodMk measurable_snd)).prodMk measurable_fst)
    exact (measurable_intervalIntegral_comp (f := fun yvec y =>
      wShiftKernel M Δ t k h d x y y yvec) hm_int measurable_id measurable_const measurable_const).neg
  have hF0b : ∀ yvec, |F0 yvec| ≤ B := fun yvec => by
    have h1 : |M.p t h x δ - M.p t h x γ| ≤ 2 := by
      have := M.p_nonneg t h x δ; have := M.p_le_one t h x δ
      have := M.p_nonneg t h x γ; have := M.p_le_one t h x γ
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x δ x yvec
    have h3 := abs_wShiftKernel_le M hΔ0 hΔ1 t k h d x δ δ yvec
    have h4 := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x γ x yvec
    have h5 := abs_wShiftKernel_le M hΔ0 hΔ1 t k h d x γ γ yvec
    have hdg : 0 ≤ (δ - γ) * (k : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg k)
    dsimp only [F0, B]
    have ha1 := abs_sub ((M.p t h x δ - M.p t h x γ) +
      (psiShiftKernel M Δ t k h d x δ x yvec + wShiftKernel M Δ t k h d x δ δ yvec))
      (psiShiftKernel M Δ t k h d x γ x yvec + wShiftKernel M Δ t k h d x γ γ yvec)
    have ha2 := abs_add_le (M.p t h x δ - M.p t h x γ)
      (psiShiftKernel M Δ t k h d x δ x yvec + wShiftKernel M Δ t k h d x δ δ yvec)
    have ha3 := abs_add_le (psiShiftKernel M Δ t k h d x δ x yvec)
      (wShiftKernel M Δ t k h d x δ δ yvec)
    have ha4 := abs_add_le (psiShiftKernel M Δ t k h d x γ x yvec)
      (wShiftKernel M Δ t k h d x γ γ yvec)
    linarith
  have hF1b : ∀ yvec, |F1 yvec| ≤ B := fun yvec => by
    dsimp only [F1, B]
    rw [abs_neg, intervalIntegral.integral_of_le hlt.le]
    have hfin : volume (Ioc γ δ) < ∞ := by simp
    calc |∫ y in Ioc γ δ, wShiftKernel M Δ t k h d x y y yvec|
        ≤ ∫ y in Ioc γ δ, |wShiftKernel M Δ t k h d x y y yvec| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun y => wShiftKernel M Δ t k h d x y y yvec)
      _ ≤ ∫ _ in Ioc γ δ, (k : ℝ) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrableOn_const hfin.ne)
            (Eventually.of_forall fun y => abs_wShiftKernel_le M hΔ0 hΔ1 t k h d x y y yvec)
      _ = (δ - γ) * (k : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]
      _ ≤ 2 + (4 + (δ - γ)) * (k : ℝ) := by have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have hg_eq : ∀ z : Fin (k + 1) → ℝ,
      gaussWeightedConv σ F0 F1 z =
        Sval M Δ σ t k h d x δ (z 0) (fun i => z i.succ) -
        Sval M Δ σ t k h d x γ (z 0) (fun i => z i.succ) -
        ∫ y in γ..δ, dw1 M Δ σ t k h d x y (y + z 0) (fun i => z i.succ) := fun z => by
    have hpart0 : gaussWeightedConv σ F0 0 z =
        Sval M Δ σ t k h d x δ (z 0) (fun i => z i.succ) -
        Sval M Δ σ t k h d x γ (z 0) (fun i => z i.succ) := by
      simp only [Sval]
      rw [psi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d x δ x z,
        w1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d x δ δ z,
        psi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d x γ x z,
        w1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d x γ γ z]
      simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, mul_zero, add_zero]
      have hi : ∀ (G : (Fin (k + 1) → ℝ) → ℝ), Measurable G → (∀ yvec, |G yvec| ≤ B) →
          Integrable (fun yvec => G yvec * gaussKernelProd σ z yvec) volume := fun G hGm hGb =>
        ((integrable_gaussKernelProd z).const_mul B).mono'
          (hGm.mul (by unfold gaussKernelProd; fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun yvec => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernelProd_nonneg σ z yvec)]
            exact mul_le_mul_of_nonneg_right (hGb yvec) (gaussKernelProd_nonneg σ z yvec))
      have hc_eq : M.p t h x δ - M.p t h x γ =
          ∫ yvec, (M.p t h x δ - M.p t h x γ) * gaussKernelProd σ z yvec := by
        rw [integral_const_mul, integral_gaussKernelProd hσ z, mul_one]
      have hdg : 0 ≤ (δ - γ) * (k : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg k)
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hi0 := hi (fun _ => M.p t h x δ - M.p t h x γ) measurable_const (fun _ => by
        have := M.p_nonneg t h x δ; have := M.p_le_one t h x δ
        have := M.p_nonneg t h x γ; have := M.p_le_one t h x γ
        calc |M.p t h x δ - M.p t h x γ| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          _ ≤ B := by dsimp only [B]; linarith)
      have hi1 := hi (psiShiftKernel M Δ t k h d x δ x)
        (measurable_psiShiftKernel_cur M hΔ0 hΔ1 t k h d x δ x)
        (fun yvec => (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x δ x yvec).trans (by dsimp only [B]; linarith))
      have hi2 := hi (wShiftKernel M Δ t k h d x δ δ)
        (measurable_wShiftKernel_cur M hΔ0 hΔ1 t k h d x δ δ)
        (fun yvec => (abs_wShiftKernel_le M hΔ0 hΔ1 t k h d x δ δ yvec).trans (by dsimp only [B]; linarith))
      have hi3 := hi (psiShiftKernel M Δ t k h d x γ x)
        (measurable_psiShiftKernel_cur M hΔ0 hΔ1 t k h d x γ x)
        (fun yvec => (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x γ x yvec).trans (by dsimp only [B]; linarith))
      have hi4 := hi (wShiftKernel M Δ t k h d x γ γ)
        (measurable_wShiftKernel_cur M hΔ0 hΔ1 t k h d x γ γ)
        (fun yvec => (abs_wShiftKernel_le M hΔ0 hΔ1 t k h d x γ γ yvec).trans (by dsimp only [B]; linarith))
      have h12 : Integrable (fun yvec =>
          psiShiftKernel M Δ t k h d x δ x yvec * gaussKernelProd σ z yvec +
          wShiftKernel M Δ t k h d x δ δ yvec * gaussKernelProd σ z yvec) volume := hi1.add hi2
      have h34 : Integrable (fun yvec =>
          psiShiftKernel M Δ t k h d x γ x yvec * gaussKernelProd σ z yvec +
          wShiftKernel M Δ t k h d x γ γ yvec * gaussKernelProd σ z yvec) volume := hi3.add hi4
      have h012 : Integrable (fun yvec =>
          (M.p t h x δ - M.p t h x γ) * gaussKernelProd σ z yvec +
          (psiShiftKernel M Δ t k h d x δ x yvec * gaussKernelProd σ z yvec +
           wShiftKernel M Δ t k h d x δ δ yvec * gaussKernelProd σ z yvec)) volume := hi0.add h12
      have hsum_eq : (∫ yvec, F0 yvec * gaussKernelProd σ z yvec) =
          (∫ yvec, (M.p t h x δ - M.p t h x γ) * gaussKernelProd σ z yvec) +
          ((∫ yvec, psiShiftKernel M Δ t k h d x δ x yvec * gaussKernelProd σ z yvec) +
           (∫ yvec, wShiftKernel M Δ t k h d x δ δ yvec * gaussKernelProd σ z yvec)) -
          ((∫ yvec, psiShiftKernel M Δ t k h d x γ x yvec * gaussKernelProd σ z yvec) +
           (∫ yvec, wShiftKernel M Δ t k h d x γ γ yvec * gaussKernelProd σ z yvec)) := by
        rw [← integral_add hi1 hi2, ← integral_add hi3 hi4,
          ← integral_add hi0 h12, ← integral_sub h012 h34]
        refine integral_congr_ae (Eventually.of_forall fun yvec => by dsimp only [F0]; ring)
      rw [hsum_eq, ← hc_eq]; ring
    have hpart1 : gaussWeightedConv σ 0 F1 z =
        -(∫ y in γ..δ, dw1 M Δ σ t k h d x y (y + z 0) (fun i => z i.succ)) := by
      rw [integral_dw1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d hlt.le x z]
      simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, zero_add, F1]
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun yvec => by ring)
    have hadd := gaussWeightedConv_add hσ (F₀ := F0) (F₁ := 0) (G₀ := 0) (G₁ := F1)
      hF0m measurable_const measurable_const hF1m
      hF0b (fun _ => by simpa using hB) (fun _ => by simpa using hB) hF1b z
    have hF0_eq : (fun yvec => F0 yvec + (0 : (Fin (k + 1) → ℝ) → ℝ) yvec) = F0 := by funext _; simp
    have hF1_eq : (fun yvec => (0 : (Fin (k + 1) → ℝ) → ℝ) yvec + F1 yvec) = F1 := by funext _; simp
    rw [hF0_eq, hF1_eq, hpart0, hpart1] at hadd
    linarith
  have hg_bd : ∀ z : Fin (k + 1) → ℝ,
      |gaussWeightedConv σ F0 F1 z| ≤ 2 + 4 * (k : ℝ) + (δ - γ) * ((k : ℝ) * gaussNorm1 σ) := fun z => by
    rw [hg_eq z]
    have hSbd : ∀ y', |Sval M Δ σ t k h d x y' (z 0) (fun i => z i.succ)| ≤ 1 + 2 * (k : ℝ) := fun y' => by
      have hp := M.p_nonneg t h x y'; have hp1 := M.p_le_one t h x y'
      have h1 := (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x y' (x + z 0) (fun i => z i.succ)).1
      have h2 := (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x y' (y' + z 0) (fun i => z i.succ)).1
      dsimp only [Sval]
      have ha1 := abs_add_le (M.p t h x y' + psi1 M Δ σ t k h d x y' (x + z 0) (fun i => z i.succ))
        (w1 M Δ σ t k h d x y' (y' + z 0) (fun i => z i.succ))
      have ha2 := abs_add_le (M.p t h x y') (psi1 M Δ σ t k h d x y' (x + z 0) (fun i => z i.succ))
      rw [abs_of_nonneg hp] at ha2
      linarith
    have hint_bd : |∫ y in γ..δ, dw1 M Δ σ t k h d x y (y + z 0) (fun i => z i.succ)| ≤
        (δ - γ) * ((k : ℝ) * gaussNorm1 σ) := by
      rw [intervalIntegral.integral_of_le hlt.le]
      have hfin : volume (Ioc γ δ) < ∞ := by simp
      calc |∫ y in Ioc γ δ, dw1 M Δ σ t k h d x y (y + z 0) (fun i => z i.succ)|
          ≤ ∫ y in Ioc γ δ, |dw1 M Δ σ t k h d x y (y + z 0) (fun i => z i.succ)| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun y => dw1 M Δ σ t k h d x y (y + z 0) (fun i => z i.succ))
        _ ≤ ∫ _ in Ioc γ δ, (k : ℝ) * gaussNorm1 σ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrableOn_const hfin.ne)
              (Eventually.of_forall fun y =>
                (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x y (y + z 0) (fun i => z i.succ)).2.1)
        _ = (δ - γ) * ((k : ℝ) * gaussNorm1 σ) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]
    have ha1 := abs_sub (Sval M Δ σ t k h d x δ (z 0) (fun i => z i.succ) -
      Sval M Δ σ t k h d x γ (z 0) (fun i => z i.succ))
      (∫ y in γ..δ, dw1 M Δ σ t k h d x y (y + z 0) (fun i => z i.succ))
    have ha2 := abs_sub (Sval M Δ σ t k h d x δ (z 0) (fun i => z i.succ))
      (Sval M Δ σ t k h d x γ (z 0) (fun i => z i.succ))
    linarith [hSbd δ, hSbd γ]
  have hzero := threePt_binomial_vanishing_implies_zero hν hσ hB hF0m hF1m hF0b hF1b
    hg_bd (isOpen_OmegaC k d) (OmegaC_nonempty hΔ0 hd) (fun qp => by
      filter_upwards [hqp qp] with c hc
      have hvan_c := hc hlt
      simp_rw [hg_eq, Fin.cons_zero, Fin.cons_succ]
      rw [qpExp_sub, qpExp_sub, ← V_qp_eq_qpExp, ← V_qp_eq_qpExp]
      have hcomm : qpExp qp (k + 1) (fun z =>
            ∫ y in γ..δ, dw1 M Δ σ t k h d x y (y + z 0) (fun i => z i.succ + c i)) =
          ∫ y in γ..δ, dW_qp M Δ ν t k h d c qp x y y := by
        symm
        exact intervalIntegral_qpExp_comm qp hlt.le fun z => by
          have hfin : volume (Ioc γ δ) < ∞ := by simp
          exact (integrableOn_const hfin.ne (C := (k : ℝ) * gaussNorm1 σ)).mono'
            (hmp_w.2.1.comp (show Measurable (fun y : ℝ =>
              ((x, (y, fun i : Fin k => z i.succ + c i)), y + z 0)) by fun_prop)).aestronglyMeasurable
            (Eventually.of_forall fun y => by
              simpa [Real.norm_eq_abs] using
                (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x y (y + z 0) _).2.1)
      rw [hcomm]; linarith)
  intro z0 u
  have hz := hzero (Fin.cons z0 u)
  rw [hg_eq] at hz
  simp only [Fin.cons_zero, Fin.cons_succ] at hz
  linarith

-- Step C0: (Sign-1) and (Sign-2)
private lemma box_sign_bounds (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) {a b c_y d_y : ℝ}
    (hEnvMon1 : ∀ qp : QParam ν, BoxEnvMon1 M Δ ν t k h d a b c_y d_y qp)
    (hEnvMon2 : ∀ qp : QParam ν, BoxEnvMon2 M Δ ν t k h d a b c_y d_y qp)
    (hE1_all : BoxE1 M Δ ν t k h d a b c_y d_y)
    (hE2_all : BoxE2 M Δ ν t k h d a b c_y d_y)
    (qp : QParam ν) :
    BoxSign1 M Δ ν t k h d a b c_y d_y qp ∧ BoxSign2 M Δ ν t k h d a b c_y d_y qp := by
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  set μC := volume.restrict (OmegaC k d)
  set μX := volume.restrict (Ioo a b)
  set μY := volume.restrict (Ioo c_y d_y)
  have hmp_psi := measurable_psi_derivs M (σ := σ) hΔ0 hΔ1 t k h d
  have hmp_w := measurable_w_derivs M (σ := σ) hΔ0 hΔ1 t k h d
  have hSign1 : ∀ᵐ q ∂(μC.prod (μY.prod (μX.prod μX))),
        q.2.2.1 < q.2.2.2 →
          dW_qp M Δ ν t k h d q.1 qp q.2.2.2 q.2.1 q.2.1 -
          dW_qp M Δ ν t k h d q.1 qp q.2.2.1 q.2.1 q.2.1 ≤ 0 := by
    have hE1_prod : ∀ᵐ q ∂(μC.prod (μY.prod (μX.prod μX))),
        q.2.2.1 < q.2.2.2 → ∀ z0 u,
          Sval M Δ σ t k h d q.2.2.2 q.2.1 z0 u - Sval M Δ σ t k h d q.2.2.1 q.2.1 z0 u =
            ∫ x in q.2.2.1..q.2.2.2, dpsi1 M Δ σ t k h d x q.2.1 (x + z0) u :=
      Measure.quasiMeasurePreserving_snd.ae hE1_all
    filter_upwards [hEnvMon1 qp, hE1_prod] with ⟨c, y, α, β⟩ hmon hE1 hlt
    have hpt : ∀ z : Fin (k + 1) → ℝ,
        dw1 M Δ σ t k h d β y (y + z 0) (fun i => z i.succ + c i) -
        dw1 M Δ σ t k h d α y (y + z 0) (fun i => z i.succ + c i) =
        -(dpsi1 M Δ σ t k h d β y (β + z 0) (fun i => z i.succ + c i) -
          dpsi1 M Δ σ t k h d α y (α + z 0) (fun i => z i.succ + c i) -
          ∫ x in α..β, d2psi1 M Δ σ t k h d x y (x + z 0) (fun i => z i.succ + c i)) := fun z =>
      deriv_E1_z0 M hΔ0 hΔ1 hσ t k h d hlt.le (fun i => z i.succ + c i)
        (fun z0 => hE1 hlt z0 _) (z 0)
    have hqp_eq : dW_qp M Δ ν t k h d c qp β y y - dW_qp M Δ ν t k h d c qp α y y =
        -(dF_qp M Δ ν t k h d c qp β y β - dF_qp M Δ ν t k h d c qp α y α -
          ∫ x in α..β, d2F_qp M Δ ν t k h d c qp x y x) := by
      have h1 : dW_qp M Δ ν t k h d c qp β y y - dW_qp M Δ ν t k h d c qp α y y =
          qpExp qp (k + 1) (fun z =>
            dw1 M Δ σ t k h d β y (y + z 0) (fun i => z i.succ + c i) -
            dw1 M Δ σ t k h d α y (y + z 0) (fun i => z i.succ + c i)) :=
        (qpExp_sub qp (k + 1) _ _).symm
      rw [h1]; simp_rw [hpt]
      have hneg : ∀ f : (Fin (k + 1) → ℝ) → ℝ,
          qpExp qp (k + 1) (fun z => -f z) = -(qpExp qp (k + 1) f) := fun f => by
        simpa using qpExp_const_mul qp (k + 1) (-1) f
      rw [hneg, qpExp_sub, qpExp_sub]
      have hcomm : qpExp qp (k + 1) (fun z =>
            ∫ x in α..β, d2psi1 M Δ σ t k h d x y (x + z 0) (fun i => z i.succ + c i)) =
          ∫ x in α..β, d2F_qp M Δ ν t k h d c qp x y x := by
        dsimp only [d2F_qp, σ]
        exact (intervalIntegral_qpExp_comm qp
          (F := fun z x => d2psi1 M Δ (ν / 2) t k h d x y (x + z 0) (fun i => z i.succ + c i))
          hlt.le fun z => by
            have hfin : volume (Ioc α β) < ∞ := by simp
            exact (integrableOn_const hfin.ne (C := (k : ℝ) * gaussNorm2 σ)).mono'
              (hmp_psi.2.2.1.comp
                ((measurable_id.prodMk (measurable_const (a := (y, fun i : Fin k => z i.succ + c i)))).prodMk
                  (measurable_id.add (measurable_const (a := z 0))))).aestronglyMeasurable
              (Eventually.of_forall fun x => by
                simpa [Real.norm_eq_abs] using
                  (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x y (x + z 0) _).2.2.1)).symm
      rw [hcomm]; rfl
    linarith [(hmon hlt).2]
  have hSign2 : ∀ᵐ q ∂(μC.prod (μX.prod (μY.prod μY))),
        q.2.2.1 < q.2.2.2 →
          0 ≤ dF_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.2 q.2.1 -
            dF_qp M Δ ν t k h d q.1 qp q.2.1 q.2.2.1 q.2.1 := by
    have hE2_prod : ∀ᵐ q ∂(μC.prod (μX.prod (μY.prod μY))),
        q.2.2.1 < q.2.2.2 → ∀ z0 u,
          Sval M Δ σ t k h d q.2.1 q.2.2.2 z0 u - Sval M Δ σ t k h d q.2.1 q.2.2.1 z0 u =
            ∫ y in q.2.2.1..q.2.2.2, dw1 M Δ σ t k h d q.2.1 y (y + z0) u :=
      Measure.quasiMeasurePreserving_snd.ae hE2_all
    filter_upwards [hEnvMon2 qp, hE2_prod] with ⟨c, x, γ, δ⟩ hmon hE2 hlt
    have hpt : ∀ z : Fin (k + 1) → ℝ,
        dpsi1 M Δ σ t k h d x δ (x + z 0) (fun i => z i.succ + c i) -
        dpsi1 M Δ σ t k h d x γ (x + z 0) (fun i => z i.succ + c i) =
        -(dw1 M Δ σ t k h d x δ (δ + z 0) (fun i => z i.succ + c i) -
          dw1 M Δ σ t k h d x γ (γ + z 0) (fun i => z i.succ + c i) -
          ∫ y in γ..δ, d2w1 M Δ σ t k h d x y (y + z 0) (fun i => z i.succ + c i)) := fun z =>
      deriv_E2_z0 M hΔ0 hΔ1 hσ t k h d hlt.le (fun i => z i.succ + c i)
        (fun z0 => hE2 hlt z0 _) (z 0)
    have hqp_eq : dF_qp M Δ ν t k h d c qp x δ x - dF_qp M Δ ν t k h d c qp x γ x =
        -(dW_qp M Δ ν t k h d c qp x δ δ - dW_qp M Δ ν t k h d c qp x γ γ -
          ∫ y in γ..δ, d2W_qp M Δ ν t k h d c qp x y y) := by
      have h1 : dF_qp M Δ ν t k h d c qp x δ x - dF_qp M Δ ν t k h d c qp x γ x =
          qpExp qp (k + 1) (fun z =>
            dpsi1 M Δ σ t k h d x δ (x + z 0) (fun i => z i.succ + c i) -
            dpsi1 M Δ σ t k h d x γ (x + z 0) (fun i => z i.succ + c i)) :=
        (qpExp_sub qp (k + 1) _ _).symm
      rw [h1]; simp_rw [hpt]
      have hneg : ∀ f : (Fin (k + 1) → ℝ) → ℝ,
          qpExp qp (k + 1) (fun z => -f z) = -(qpExp qp (k + 1) f) := fun f => by
        simpa using qpExp_const_mul qp (k + 1) (-1) f
      rw [hneg, qpExp_sub, qpExp_sub]
      have hcomm : qpExp qp (k + 1) (fun z =>
            ∫ y in γ..δ, d2w1 M Δ σ t k h d x y (y + z 0) (fun i => z i.succ + c i)) =
          ∫ y in γ..δ, d2W_qp M Δ ν t k h d c qp x y y := by
        dsimp only [d2W_qp, σ]
        exact (intervalIntegral_qpExp_comm qp
          (F := fun z y => d2w1 M Δ (ν / 2) t k h d x y (y + z 0) (fun i => z i.succ + c i))
          hlt.le fun z => by
            have hfin : volume (Ioc γ δ) < ∞ := by simp
            exact (integrableOn_const hfin.ne (C := (k : ℝ) * gaussNorm2 σ)).mono'
              (hmp_w.2.2.1.comp
                (((measurable_const (a := x)).prodMk
                  (measurable_id.prodMk (measurable_const (a := fun i : Fin k => z i.succ + c i)))).prodMk
                  (measurable_id.add (measurable_const (a := z 0))))).aestronglyMeasurable
              (Eventually.of_forall fun y => by
                simpa [Real.norm_eq_abs] using
                  (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x y (y + z 0) _).2.2.1)).symm
      rw [hcomm]; rfl
    linarith [(hmon hlt).2]
  exact ⟨hSign1, hSign2⟩

-- Step C1: Two-player box squeeze -> vanishing of cross-differences for each `qp`
private lemma box_squeeze_vanish (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    {a b c_y d_y : ℝ} (hab : a < b) (hcd : c_y < d_y)
    (hEnvMon1 : ∀ qp : QParam ν, BoxEnvMon1 M Δ ν t k h d a b c_y d_y qp)
    (hEnvMon2 : ∀ qp : QParam ν, BoxEnvMon2 M Δ ν t k h d a b c_y d_y qp)
    (hE1_all : BoxE1 M Δ ν t k h d a b c_y d_y)
    (hE2_all : BoxE2 M Δ ν t k h d a b c_y d_y)
    (qp : QParam ν) :
    BoxVan1 M Δ ν t k h d a b c_y d_y qp ∧ BoxVan2 M Δ ν t k h d a b c_y d_y qp := by
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  set μC := volume.restrict (OmegaC k d)
  set μX := volume.restrict (Ioo a b)
  set μY := volume.restrict (Ioo c_y d_y)
  have hgn := gaussNorm_nonneg σ
  obtain ⟨hSign1, hSign2⟩ :=
    box_sign_bounds M hΔ0 hΔ1 hν t k h d hEnvMon1 hEnvMon2 hE1_all hE2_all qp
  -- Two-player box squeeze
  have hm_V := measurable_V_qp M hΔ0 hΔ1 t k h d qp
  have hm_dF := measurable_dF_qp M hΔ0 hΔ1 t k h d qp
  have hm_dW := measurable_dW_qp M hΔ0 hΔ1 t k h d qp
  have hboth : ∀ᵐ c ∂μC,
      (∀ᵐ q ∂(μX.prod (μY.prod μY)),
        q.2.1 < q.2.2 → dF_qp M Δ ν t k h d c qp q.1 q.2.2 q.1 -
          dF_qp M Δ ν t k h d c qp q.1 q.2.1 q.1 = 0) ∧
      (∀ᵐ q ∂(μY.prod (μX.prod μX)),
        q.2.1 < q.2.2 → dW_qp M Δ ν t k h d c qp q.2.2 q.1 q.1 -
          dW_qp M Δ ν t k h d c qp q.2.1 q.1 q.1 = 0) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hEnvMon1 qp),
      Measure.ae_ae_of_ae_prod (hEnvMon2 qp),
      Measure.ae_ae_of_ae_prod hSign1,
      Measure.ae_ae_of_ae_prod hSign2] with c hE1 hE2 hS1 hS2
    have hqmp_x : Measure.QuasiMeasurePreserving (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1)
        ((μX.prod μX).prod (μY.prod μY)) (μX.prod μX) := Measure.quasiMeasurePreserving_fst
    have hqmp_y : Measure.QuasiMeasurePreserving (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2)
        ((μX.prod μX).prod (μY.prod μY)) (μY.prod μY) := Measure.quasiMeasurePreserving_snd
    have hE1_swap : ∀ᵐ ab ∂(μX.prod μX), ∀ᵐ y ∂μY, ab.1 < ab.2 →
        V_qp M Δ ν t k h d c qp ab.2 y - V_qp M Δ ν t k h d c qp ab.1 y =
          ∫ x in ab.1..ab.2, dF_qp M Δ ν t k h d c qp x y x :=
      (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hE1)).mono
        fun ab hab => hab.mono fun y hy hlt => (hy hlt).1
    have hE2_swap : ∀ᵐ gd ∂(μY.prod μY), ∀ᵐ x ∂μX, gd.1 < gd.2 →
        V_qp M Δ ν t k h d c qp x gd.2 - V_qp M Δ ν t k h d c qp x gd.1 =
          ∫ y in gd.1..gd.2, dW_qp M Δ ν t k h d c qp x y y :=
      (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hE2)).mono
        fun gd hgd => hgd.mono fun x hx hlt => (hx hlt).1
    have hS1_swap : ∀ᵐ ab ∂(μX.prod μX), ∀ᵐ y ∂μY, ab.1 < ab.2 →
        dW_qp M Δ ν t k h d c qp ab.2 y y - dW_qp M Δ ν t k h d c qp ab.1 y y ≤ 0 :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hS1)
    have hS2_swap : ∀ᵐ gd ∂(μY.prod μY), ∀ᵐ x ∂μX, gd.1 < gd.2 →
        0 ≤ dF_qp M Δ ν t k h d c qp x gd.2 x - dF_qp M Δ ν t k h d c qp x gd.1 x :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hS2)
    have hbox_4 : ∀ᵐ p ∂((μX.prod μX).prod (μY.prod μY)),
        p.1.1 < p.1.2 → p.2.1 < p.2.2 →
          (∀ᵐ x ∂(volume.restrict (Ioc p.1.1 p.1.2)),
            dF_qp M Δ ν t k h d c qp x p.2.2 x - dF_qp M Δ ν t k h d c qp x p.2.1 x = 0) ∧
          (∀ᵐ y ∂(volume.restrict (Ioc p.2.1 p.2.2)),
            dW_qp M Δ ν t k h d c qp p.1.2 y y - dW_qp M Δ ν t k h d c qp p.1.1 y y = 0) := by
      have h1 : ∀ᵐ p ∂((μX.prod μX).prod (μY.prod μY)),
          (p.1.1 < p.1.2 →
            V_qp M Δ ν t k h d c qp p.1.2 p.2.1 - V_qp M Δ ν t k h d c qp p.1.1 p.2.1 =
              ∫ x in p.1.1..p.1.2, dF_qp M Δ ν t k h d c qp x p.2.1 x) ∧
          (p.1.1 < p.1.2 →
            V_qp M Δ ν t k h d c qp p.1.2 p.2.2 - V_qp M Δ ν t k h d c qp p.1.1 p.2.2 =
              ∫ x in p.1.1..p.1.2, dF_qp M Δ ν t k h d c qp x p.2.2 x) := by
        have hq1 : ∀ᵐ ab ∂(μX.prod μX), ∀ᵐ gd ∂(μY.prod μY),
            (ab.1 < ab.2 →
              V_qp M Δ ν t k h d c qp ab.2 gd.1 - V_qp M Δ ν t k h d c qp ab.1 gd.1 =
                ∫ x in ab.1..ab.2, dF_qp M Δ ν t k h d c qp x gd.1 x) ∧
            (ab.1 < ab.2 →
              V_qp M Δ ν t k h d c qp ab.2 gd.2 - V_qp M Δ ν t k h d c qp ab.1 gd.2 =
                ∫ x in ab.1..ab.2, dF_qp M Δ ν t k h d c qp x gd.2 x) := by
          filter_upwards [hE1_swap] with ab hab
          exact (Measure.quasiMeasurePreserving_fst.ae hab).and
            (Measure.quasiMeasurePreserving_snd.ae hab)
        have hm_dF_c : Measurable (fun p : ℝ × ℝ => dF_qp M Δ ν t k h d c qp p.2 p.1 p.2) :=
          hm_dF.comp (show Measurable (fun p : ℝ × ℝ => (c, (p.2, p.1))) from
            (measurable_const (a := c)).prodMk (measurable_snd.prodMk measurable_fst))
        have hmeas_1 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) |
            (p.1.1 < p.1.2 →
              V_qp M Δ ν t k h d c qp p.1.2 p.2.1 - V_qp M Δ ν t k h d c qp p.1.1 p.2.1 =
                ∫ x in p.1.1..p.1.2, dF_qp M Δ ν t k h d c qp x p.2.1 x) ∧
            (p.1.1 < p.1.2 →
              V_qp M Δ ν t k h d c qp p.1.2 p.2.2 - V_qp M Δ ν t k h d c qp p.1.1 p.2.2 =
                ∫ x in p.1.1..p.1.2, dF_qp M Δ ν t k h d c qp x p.2.2 x)} := by
          have mk : ∀ (proj : (ℝ × ℝ) × (ℝ × ℝ) → ℝ), Measurable proj →
              MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) |
                p.1.1 < p.1.2 →
                  V_qp M Δ ν t k h d c qp p.1.2 (proj p) - V_qp M Δ ν t k h d c qp p.1.1 (proj p) =
                    ∫ x in p.1.1..p.1.2, dF_qp M Δ ν t k h d c qp x (proj p) x} := fun proj hp => by
            have hm11 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1) := measurable_fst.comp measurable_fst
            have hm12 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2) := measurable_snd.comp measurable_fst
            have hlt : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < p.1.2} :=
              measurableSet_lt hm11 hm12
            have heq : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) |
                V_qp M Δ ν t k h d c qp p.1.2 (proj p) - V_qp M Δ ν t k h d c qp p.1.1 (proj p) =
                  ∫ x in p.1.1..p.1.2, dF_qp M Δ ν t k h d c qp x (proj p) x} :=
              measurableSet_eq_fun
                ((hm_V.comp ((measurable_const (a := c)).prodMk (hm12.prodMk hp))).sub
                 (hm_V.comp ((measurable_const (a := c)).prodMk (hm11.prodMk hp))))
                (measurable_intervalIntegral_comp
                  (f := fun y x => dF_qp M Δ ν t k h d c qp x y x) hm_dF_c hp hm11 hm12)
            exact measurableSet_imp hlt heq
          exact (mk (fun p => p.2.1) (measurable_fst.comp measurable_snd)).inter
            (mk (fun p => p.2.2) (measurable_snd.comp measurable_snd))
        exact (Measure.ae_prod_iff_ae_ae hmeas_1).mpr hq1
      have h2 : ∀ᵐ p ∂((μX.prod μX).prod (μY.prod μY)),
          (p.2.1 < p.2.2 →
            V_qp M Δ ν t k h d c qp p.1.1 p.2.2 - V_qp M Δ ν t k h d c qp p.1.1 p.2.1 =
              ∫ y in p.2.1..p.2.2, dW_qp M Δ ν t k h d c qp p.1.1 y y) ∧
          (p.2.1 < p.2.2 →
            V_qp M Δ ν t k h d c qp p.1.2 p.2.2 - V_qp M Δ ν t k h d c qp p.1.2 p.2.1 =
              ∫ y in p.2.1..p.2.2, dW_qp M Δ ν t k h d c qp p.1.2 y y) := by
        have hq2 : ∀ᵐ gd ∂(μY.prod μY), ∀ᵐ ab ∂(μX.prod μX),
            (gd.1 < gd.2 →
              V_qp M Δ ν t k h d c qp ab.1 gd.2 - V_qp M Δ ν t k h d c qp ab.1 gd.1 =
                ∫ y in gd.1..gd.2, dW_qp M Δ ν t k h d c qp ab.1 y y) ∧
            (gd.1 < gd.2 →
              V_qp M Δ ν t k h d c qp ab.2 gd.2 - V_qp M Δ ν t k h d c qp ab.2 gd.1 =
                ∫ y in gd.1..gd.2, dW_qp M Δ ν t k h d c qp ab.2 y y) := by
          filter_upwards [hE2_swap] with gd hgd
          exact (Measure.quasiMeasurePreserving_fst.ae hgd).and
            (Measure.quasiMeasurePreserving_snd.ae hgd)
        have hm_dW_c : Measurable (fun p : ℝ × ℝ => dW_qp M Δ ν t k h d c qp p.1 p.2 p.2) :=
          hm_dW.comp (show Measurable (fun p : ℝ × ℝ => (c, (p.1, p.2))) from
            (measurable_const (a := c)).prodMk (measurable_fst.prodMk measurable_snd))
        have hmeas_2 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) |
            (p.1.1 < p.1.2 →
              V_qp M Δ ν t k h d c qp p.2.1 p.1.2 - V_qp M Δ ν t k h d c qp p.2.1 p.1.1 =
                ∫ y in p.1.1..p.1.2, dW_qp M Δ ν t k h d c qp p.2.1 y y) ∧
            (p.1.1 < p.1.2 →
              V_qp M Δ ν t k h d c qp p.2.2 p.1.2 - V_qp M Δ ν t k h d c qp p.2.2 p.1.1 =
                ∫ y in p.1.1..p.1.2, dW_qp M Δ ν t k h d c qp p.2.2 y y)} := by
          have mk : ∀ (proj : (ℝ × ℝ) × (ℝ × ℝ) → ℝ), Measurable proj →
              MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) |
                p.1.1 < p.1.2 →
                  V_qp M Δ ν t k h d c qp (proj p) p.1.2 - V_qp M Δ ν t k h d c qp (proj p) p.1.1 =
                    ∫ y in p.1.1..p.1.2, dW_qp M Δ ν t k h d c qp (proj p) y y} := fun proj hp => by
            have hm11 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1) := measurable_fst.comp measurable_fst
            have hm12 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2) := measurable_snd.comp measurable_fst
            have hlt : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < p.1.2} :=
              measurableSet_lt hm11 hm12
            have heq : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) |
                V_qp M Δ ν t k h d c qp (proj p) p.1.2 - V_qp M Δ ν t k h d c qp (proj p) p.1.1 =
                  ∫ y in p.1.1..p.1.2, dW_qp M Δ ν t k h d c qp (proj p) y y} :=
              measurableSet_eq_fun
                ((hm_V.comp ((measurable_const (a := c)).prodMk (hp.prodMk hm12))).sub
                 (hm_V.comp ((measurable_const (a := c)).prodMk (hp.prodMk hm11))))
                (measurable_intervalIntegral_comp
                  (f := fun x y => dW_qp M Δ ν t k h d c qp x y y) hm_dW_c hp hm11 hm12)
            exact measurableSet_imp hlt heq
          exact (mk (fun p => p.2.1) (measurable_fst.comp measurable_snd)).inter
            (mk (fun p => p.2.2) (measurable_snd.comp measurable_snd))
        exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae
          ((Measure.ae_prod_iff_ae_ae hmeas_2).mpr hq2)
      have h3 : ∀ᵐ p ∂((μX.prod μX).prod (μY.prod μY)),
          p.1.1 ∈ Ioo a b ∧ p.1.2 ∈ Ioo a b ∧ p.2.1 ∈ Ioo c_y d_y ∧ p.2.2 ∈ Ioo c_y d_y := by
        have hx1 : ∀ᵐ p ∂(μX.prod μX), p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a b :=
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
            (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo))
        have hy1 : ∀ᵐ p ∂(μY.prod μY), p.1 ∈ Ioo c_y d_y ∧ p.2 ∈ Ioo c_y d_y :=
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
            (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo))
        filter_upwards [hqmp_x.ae hx1, hqmp_y.ae hy1] with p ⟨h1, h2⟩ ⟨h3, h4⟩
        exact ⟨h1, h2, h3, h4⟩
      filter_upwards [h1, h2, h3, hqmp_x.ae hS1_swap, hqmp_y.ae hS2_swap] with
        ⟨⟨α, β⟩, ⟨γ, δ⟩⟩ ⟨he1γ, he1δ⟩ ⟨he2α, he2β⟩ ⟨hα, hβ, hγ, hδ⟩ hs1 hs2 hαβ hγδ
      have hIocX_sub : Ioc α β ⊆ Ioo a b := fun x hx => ⟨lt_trans hα.1 hx.1, lt_of_le_of_lt hx.2 hβ.2⟩
      have hIocY_sub : Ioc γ δ ⊆ Ioo c_y d_y := fun y hy => ⟨lt_trans hγ.1 hy.1, lt_of_le_of_lt hy.2 hδ.2⟩
      have hfinX : volume (Ioc α β) < ∞ := by simp
      have hfinY : volume (Ioc γ δ) < ∞ := by simp
      have hint_x : ∀ y', Integrable (fun x => dF_qp M Δ ν t k h d c qp x y' x)
          (volume.restrict (Ioc α β)) := fun y' =>
        (integrableOn_const hfinX.ne (C := (k : ℝ) * gaussNorm1 σ)).mono'
          (hm_dF.comp ((measurable_const (a := c)).prodMk (measurable_id.prodMk (measurable_const (a := y'))))).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            simpa [Real.norm_eq_abs] using abs_qpExp_le qp (k + 1)
              (mul_nonneg (Nat.cast_nonneg k) hgn.1)
              fun z => (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x y' _ _).2.1)
      have hint_y : ∀ x', Integrable (fun y => dW_qp M Δ ν t k h d c qp x' y y)
          (volume.restrict (Ioc γ δ)) := fun x' =>
        (integrableOn_const hfinY.ne (C := (k : ℝ) * gaussNorm1 σ)).mono'
          (hm_dW.comp ((measurable_const (a := c)).prodMk ((measurable_const (a := x')).prodMk measurable_id))).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            simpa [Real.norm_eq_abs] using abs_qpExp_le qp (k + 1)
              (mul_nonneg (Nat.cast_nonneg k) hgn.1)
              fun z => (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x' y _ _).2.1)
      have hbox_eq : (∫ x in Ioc α β, (dF_qp M Δ ν t k h d c qp x δ x - dF_qp M Δ ν t k h d c qp x γ x)) =
          ∫ y in Ioc γ δ, (dW_qp M Δ ν t k h d c qp β y y - dW_qp M Δ ν t k h d c qp α y y) := by
        rw [integral_sub (hint_x δ) (hint_x γ), integral_sub (hint_y β) (hint_y α),
          ← intervalIntegral.integral_of_le hαβ.le, ← intervalIntegral.integral_of_le hαβ.le,
          ← intervalIntegral.integral_of_le hγδ.le, ← intervalIntegral.integral_of_le hγδ.le,
          ← he1δ hαβ, ← he1γ hαβ, ← he2β hγδ, ← he2α hγδ]
        ring
      have hnn_x : ∀ᵐ x ∂(volume.restrict (Ioc α β)),
          0 ≤ dF_qp M Δ ν t k h d c qp x δ x - dF_qp M Δ ν t k h d c qp x γ x := by
        have hxs : ∀ᵐ x ∂(volume.restrict (Ioc α β)),
            γ < δ → 0 ≤ dF_qp M Δ ν t k h d c qp x δ x - dF_qp M Δ ν t k h d c qp x γ x :=
          ae_mono (Measure.restrict_mono hIocX_sub le_rfl) hs2
        filter_upwards [hxs] with x hx; exact hx hγδ
      have hnp_y : ∀ᵐ y ∂(volume.restrict (Ioc γ δ)),
          0 ≤ dW_qp M Δ ν t k h d c qp α y y - dW_qp M Δ ν t k h d c qp β y y := by
        have hys : ∀ᵐ y ∂(volume.restrict (Ioc γ δ)),
            α < β → dW_qp M Δ ν t k h d c qp β y y - dW_qp M Δ ν t k h d c qp α y y ≤ 0 :=
          ae_mono (Measure.restrict_mono hIocY_sub le_rfl) hs1
        filter_upwards [hys] with y hy; linarith [hy hαβ]
      have hge0 : 0 ≤ ∫ x in Ioc α β,
          (dF_qp M Δ ν t k h d c qp x δ x - dF_qp M Δ ν t k h d c qp x γ x) :=
        integral_nonneg_of_ae hnn_x
      have hpos_y : 0 ≤ ∫ y in Ioc γ δ,
          (dW_qp M Δ ν t k h d c qp α y y - dW_qp M Δ ν t k h d c qp β y y) :=
        integral_nonneg_of_ae hnp_y
      have hneg_y : (∫ y in Ioc γ δ,
          (dW_qp M Δ ν t k h d c qp α y y - dW_qp M Δ ν t k h d c qp β y y)) =
          -(∫ y in Ioc γ δ, (dW_qp M Δ ν t k h d c qp β y y - dW_qp M Δ ν t k h d c qp α y y)) := by
        rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun _ => by ring)
      have hzero_x : ∫ x in Ioc α β,
          (dF_qp M Δ ν t k h d c qp x δ x - dF_qp M Δ ν t k h d c qp x γ x) = 0 := by linarith
      have hzero_y : ∫ y in Ioc γ δ,
          (dW_qp M Δ ν t k h d c qp α y y - dW_qp M Δ ν t k h d c qp β y y) = 0 := by linarith
      constructor
      · exact (integral_eq_zero_iff_of_nonneg_ae hnn_x ((hint_x δ).sub (hint_x γ))).mp hzero_x
      · filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnp_y ((hint_y α).sub (hint_y β))).mp
          hzero_y] with y hy
        dsimp only [Pi.zero_apply] at hy
        linarith
    constructor
    · have hgd : ∀ᵐ gd ∂(μY.prod μY), gd.1 < gd.2 →
          ∀ᵐ x ∂μX, dF_qp M Δ ν t k h d c qp x gd.2 x - dF_qp M Δ ν t k h d c qp x gd.1 x = 0 := by
        have hsw := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hbox_4)
        filter_upwards [hsw] with gd hgd hlt
        exact ae_Ioo_of_ae_Ioc_pairs hab (hgd.mono fun ab hab' hαβ => (hab' hαβ hlt).1)
      have hmeas_F : MeasurableSet {q : (ℝ × ℝ) × ℝ |
          q.1.1 < q.1.2 →
            dF_qp M Δ ν t k h d c qp q.2 q.1.2 q.2 - dF_qp M Δ ν t k h d c qp q.2 q.1.1 q.2 = 0} := by
        have hm11 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.1) := measurable_fst.comp measurable_fst
        have hm12 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.2) := measurable_snd.comp measurable_fst
        have hlt : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 < q.1.2} :=
          measurableSet_lt hm11 hm12
        have heq : MeasurableSet {q : (ℝ × ℝ) × ℝ |
            dF_qp M Δ ν t k h d c qp q.2 q.1.2 q.2 - dF_qp M Δ ν t k h d c qp q.2 q.1.1 q.2 = 0} :=
          measurableSet_eq_fun
            ((hm_dF.comp ((measurable_const (a := c)).prodMk (measurable_snd.prodMk hm12))).sub
              (hm_dF.comp ((measurable_const (a := c)).prodMk (measurable_snd.prodMk hm11))))
            (measurable_const (a := (0 : ℝ)))
        exact measurableSet_imp hlt heq
      have hprod_F : ∀ᵐ q ∂((μY.prod μY).prod μX),
          q.1.1 < q.1.2 →
            dF_qp M Δ ν t k h d c qp q.2 q.1.2 q.2 - dF_qp M Δ ν t k h d c qp q.2 q.1.1 q.2 = 0 := by
        rw [Measure.ae_prod_iff_ae_ae hmeas_F]
        filter_upwards [hgd] with gd hgd
        by_cases hlt : gd.1 < gd.2
        · filter_upwards [hgd hlt] with x hx _; exact hx
        · exact Eventually.of_forall fun _ h => absurd h hlt
      exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_F
    · have hab' : ∀ᵐ ab ∂(μX.prod μX), ab.1 < ab.2 →
          ∀ᵐ y ∂μY, dW_qp M Δ ν t k h d c qp ab.2 y y - dW_qp M Δ ν t k h d c qp ab.1 y y = 0 := by
        filter_upwards [Measure.ae_ae_of_ae_prod hbox_4] with ab hab_ae hlt
        exact ae_Ioo_of_ae_Ioc_pairs hcd (hab_ae.mono fun gd hgd hγδ => (hgd hlt hγδ).2)
      have hmeas_W : MeasurableSet {q : (ℝ × ℝ) × ℝ |
          q.1.1 < q.1.2 →
            dW_qp M Δ ν t k h d c qp q.1.2 q.2 q.2 - dW_qp M Δ ν t k h d c qp q.1.1 q.2 q.2 = 0} := by
        have hm11 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.1) := measurable_fst.comp measurable_fst
        have hm12 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.2) := measurable_snd.comp measurable_fst
        have hlt : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 < q.1.2} :=
          measurableSet_lt hm11 hm12
        have heq : MeasurableSet {q : (ℝ × ℝ) × ℝ |
            dW_qp M Δ ν t k h d c qp q.1.2 q.2 q.2 - dW_qp M Δ ν t k h d c qp q.1.1 q.2 q.2 = 0} :=
          measurableSet_eq_fun
            ((hm_dW.comp ((measurable_const (a := c)).prodMk (hm12.prodMk measurable_snd))).sub
              (hm_dW.comp ((measurable_const (a := c)).prodMk (hm11.prodMk measurable_snd))))
            (measurable_const (a := (0 : ℝ)))
        exact measurableSet_imp hlt heq
      have hprod_W : ∀ᵐ q ∂((μX.prod μX).prod μY),
          q.1.1 < q.1.2 →
            dW_qp M Δ ν t k h d c qp q.1.2 q.2 q.2 - dW_qp M Δ ν t k h d c qp q.1.1 q.2 q.2 = 0 := by
        rw [Measure.ae_prod_iff_ae_ae hmeas_W]
        filter_upwards [hab'] with ab hab_ae
        by_cases hlt : ab.1 < ab.2
        · filter_upwards [hab_ae hlt] with y hy _; exact hy
        · exact Eventually.of_forall fun _ h => absurd h hlt
      exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_W
  exact ⟨hboth.mono fun _ hc => hc.1, hboth.mono fun _ hc => hc.2⟩

-- Step C2a: Cross-0 vanishing of `dpsi1` in `y`
private lemma box_cross_zero_arm1 (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (hd : ∀ j, d j ∈ DSet Δ)
    {a b c_y d_y : ℝ}
    (hBoxVan1 : ∀ qp : QParam ν, BoxVan1 M Δ ν t k h d a b c_y d_y qp) :
    BoxCross1 M Δ ν t k h d a b c_y d_y := by
  unfold BoxCross1
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  set μC := volume.restrict (OmegaC k d)
  set μX := volume.restrict (Ioo a b)
  set μY := volume.restrict (Ioo c_y d_y)
  have hgn := gaussNorm_nonneg σ
  have hlt_case : ∀ᵐ q ∂(μX.prod (μY.prod μY)), q.2.1 < q.2.2 →
      ∀ r u, dpsi1 M Δ σ t k h d q.1 q.2.2 r u = dpsi1 M Δ σ t k h d q.1 q.2.1 r u := by
    have hqp_swap : ∀ qp : QParam ν, ∀ᵐ q ∂(μX.prod (μY.prod μY)), ∀ᵐ c ∂μC,
        q.2.1 < q.2.2 →
          dF_qp M Δ ν t k h d c qp q.1 q.2.2 q.1 - dF_qp M Δ ν t k h d c qp q.1 q.2.1 q.1 = 0 :=
      fun qp => by
        have hm_dF := measurable_dF_qp M hΔ0 hΔ1 t k h d qp
        have hmeas : MeasurableSet {p : (Fin k → ℝ) × ℝ × ℝ × ℝ |
            p.2.2.1 < p.2.2.2 →
              dF_qp M Δ ν t k h d p.1 qp p.2.1 p.2.2.2 p.2.1 -
                dF_qp M Δ ν t k h d p.1 qp p.2.1 p.2.2.1 p.2.1 = 0} := by
          have hmx : Measurable (fun p : (Fin k → ℝ) × ℝ × ℝ × ℝ => p.2.1) :=
            measurable_fst.comp measurable_snd
          have hm1 : Measurable (fun p : (Fin k → ℝ) × ℝ × ℝ × ℝ => p.2.2.1) :=
            measurable_fst.comp (measurable_snd.comp measurable_snd)
          have hm2 : Measurable (fun p : (Fin k → ℝ) × ℝ × ℝ × ℝ => p.2.2.2) :=
            measurable_snd.comp (measurable_snd.comp measurable_snd)
          have hlt : MeasurableSet {p : (Fin k → ℝ) × ℝ × ℝ × ℝ | p.2.2.1 < p.2.2.2} :=
            measurableSet_lt hm1 hm2
          have heq : MeasurableSet {p : (Fin k → ℝ) × ℝ × ℝ × ℝ |
              dF_qp M Δ ν t k h d p.1 qp p.2.1 p.2.2.2 p.2.1 -
                dF_qp M Δ ν t k h d p.1 qp p.2.1 p.2.2.1 p.2.1 = 0} :=
            measurableSet_eq_fun
              ((hm_dF.comp (measurable_fst.prodMk (hmx.prodMk hm2))).sub
                (hm_dF.comp (measurable_fst.prodMk (hmx.prodMk hm1))))
              (measurable_const (a := (0 : ℝ)))
          exact measurableSet_imp hlt heq
        have hprod : ∀ᵐ p ∂(μC.prod (μX.prod (μY.prod μY))),
            p.2.2.1 < p.2.2.2 →
              dF_qp M Δ ν t k h d p.1 qp p.2.1 p.2.2.2 p.2.1 -
                dF_qp M Δ ν t k h d p.1 qp p.2.1 p.2.2.1 p.2.1 = 0 :=
          (Measure.ae_prod_iff_ae_ae hmeas).mpr (hBoxVan1 qp)
        exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
    filter_upwards [ae_all_iff.mpr hqp_swap] with ⟨x, γ, δ⟩ hqp hlt
    let F1 : (Fin (k + 1) → ℝ) → ℝ := fun yvec =>
      psiShiftKernel M Δ t k h d x δ x yvec - psiShiftKernel M Δ t k h d x γ x yvec
    have hF1m : Measurable F1 :=
      (measurable_psiShiftKernel_cur M hΔ0 hΔ1 t k h d x δ x).sub
        (measurable_psiShiftKernel_cur M hΔ0 hΔ1 t k h d x γ x)
    have hF1b : ∀ yvec, |F1 yvec| ≤ 2 * (k : ℝ) := fun yvec => by
      dsimp only [F1]
      have h1 := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x δ x yvec
      have h2 := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x γ x yvec
      linarith [abs_sub (psiShiftKernel M Δ t k h d x δ x yvec)
        (psiShiftKernel M Δ t k h d x γ x yvec)]
    have hg_eq : ∀ z : Fin (k + 1) → ℝ,
        gaussWeightedConv σ 0 F1 z =
          dpsi1 M Δ σ t k h d x δ (x + z 0) (fun i => z i.succ) -
          dpsi1 M Δ σ t k h d x γ (x + z 0) (fun i => z i.succ) := fun z => by
      rw [dpsi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d x δ x z,
        dpsi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d x γ x z]
      have hsub := gaussWeightedConv_sub hσ (F₀ := 0) (G₀ := 0)
        measurable_const (measurable_psiShiftKernel_cur M hΔ0 hΔ1 t k h d x δ x)
        measurable_const (measurable_psiShiftKernel_cur M hΔ0 hΔ1 t k h d x γ x)
        (fun _ => by simp)
        (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x δ x)
        (fun _ => by simp)
        (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x γ x) z
      have h0 : (fun _ : Fin (k + 1) → ℝ => (0 : ℝ) - 0) = 0 := by funext _; simp
      simpa [F1, h0] using hsub
    have hg_bd : ∀ z, |gaussWeightedConv σ 0 F1 z| ≤ 2 * ((k : ℝ) * gaussNorm1 σ) := fun z => by
      rw [hg_eq z]
      have h1 := (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x δ (x + z 0) (fun i => z i.succ)).2.1
      have h2 := (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x γ (x + z 0) (fun i => z i.succ)).2.1
      linarith [abs_sub (dpsi1 M Δ σ t k h d x δ (x + z 0) (fun i => z i.succ))
        (dpsi1 M Δ σ t k h d x γ (x + z 0) (fun i => z i.succ))]
    have hzero := threePt_binomial_vanishing_implies_zero hν hσ (F₀ := 0) (by positivity)
      measurable_const hF1m (fun _ => by simp)
      hF1b hg_bd (isOpen_OmegaC k d) (OmegaC_nonempty hΔ0 hd) (fun qp => by
        filter_upwards [hqp qp] with c hc
        simp_rw [hg_eq, Fin.cons_zero, Fin.cons_succ]
        rw [qpExp_sub]
        exact hc hlt)
    intro r u
    have hz := hzero (Fin.cons (r - x) u)
    rw [hg_eq] at hz
    simp only [Fin.cons_zero, Fin.cons_succ, add_sub_cancel] at hz
    linarith
  have hsw : MeasurePreserving (Prod.map id Prod.swap)
      (μX.prod (μY.prod μY)) (μX.prod (μY.prod μY)) :=
    (MeasurePreserving.id μX).prod Measure.measurePreserving_swap
  filter_upwards [hlt_case, hsw.quasiMeasurePreserving.ae hlt_case] with ⟨x, γ, δ⟩ h1 h2 r u
  rcases lt_trichotomy γ δ with hlt | heq | hgt
  · exact h1 hlt r u
  · rw [heq]
  · exact (h2 hgt r u).symm

private lemma box_van2_swap (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) {a b c_y d_y : ℝ}
    (hBoxVan2 : ∀ qp : QParam ν, BoxVan2 M Δ ν t k h d a b c_y d_y qp) (qp : QParam ν) :
    ∀ᵐ q ∂((volume.restrict (Ioo c_y d_y)).prod
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))),
      ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
        q.2.1 < q.2.2 →
          dW_qp M Δ ν t k h d c qp q.2.2 q.1 q.1 - dW_qp M Δ ν t k h d c qp q.2.1 q.1 q.1 = 0 := by
  have hm_dW := measurable_dW_qp M hΔ0 hΔ1 t k h d qp
  have hmeas : MeasurableSet {p : (Fin k → ℝ) × ℝ × ℝ × ℝ |
      p.2.2.1 < p.2.2.2 →
        dW_qp M Δ ν t k h d p.1 qp p.2.2.2 p.2.1 p.2.1 -
          dW_qp M Δ ν t k h d p.1 qp p.2.2.1 p.2.1 p.2.1 = 0} := by
    have hmy : Measurable (fun p : (Fin k → ℝ) × ℝ × ℝ × ℝ => p.2.1) :=
      measurable_fst.comp measurable_snd
    have hm1 : Measurable (fun p : (Fin k → ℝ) × ℝ × ℝ × ℝ => p.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hm2 : Measurable (fun p : (Fin k → ℝ) × ℝ × ℝ × ℝ => p.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hlt : MeasurableSet {p : (Fin k → ℝ) × ℝ × ℝ × ℝ | p.2.2.1 < p.2.2.2} :=
      measurableSet_lt hm1 hm2
    have h1 : Measurable (fun p : (Fin k → ℝ) × ℝ × ℝ × ℝ =>
        dW_qp M Δ ν t k h d p.1 qp p.2.2.2 p.2.1 p.2.1) :=
      measurable_comp_eq hm_dW (measurable_fst.prodMk (hm2.prodMk hmy)) (fun _ => rfl)
    have h2 : Measurable (fun p : (Fin k → ℝ) × ℝ × ℝ × ℝ =>
        dW_qp M Δ ν t k h d p.1 qp p.2.2.1 p.2.1 p.2.1) :=
      measurable_comp_eq hm_dW (measurable_fst.prodMk (hm1.prodMk hmy)) (fun _ => rfl)
    have heq : MeasurableSet {p : (Fin k → ℝ) × ℝ × ℝ × ℝ |
        dW_qp M Δ ν t k h d p.1 qp p.2.2.2 p.2.1 p.2.1 -
          dW_qp M Δ ν t k h d p.1 qp p.2.2.1 p.2.1 p.2.1 = 0} :=
      measurableSet_eq_fun (h1.sub h2) (measurable_const (a := (0 : ℝ)))
    exact measurableSet_imp hlt heq
  have hprod : ∀ᵐ p ∂((volume.restrict (OmegaC k d)).prod
      ((volume.restrict (Ioo c_y d_y)).prod
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))))),
      p.2.2.1 < p.2.2.2 →
        dW_qp M Δ ν t k h d p.1 qp p.2.2.2 p.2.1 p.2.1 -
          dW_qp M Δ ν t k h d p.1 qp p.2.2.1 p.2.1 p.2.1 = 0 :=
    (Measure.ae_prod_iff_ae_ae hmeas).mpr (hBoxVan2 qp)
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)

-- Step C2b: Cross-0 vanishing of `dw1` in `x`
private lemma box_cross_zero_arm2 (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (hd : ∀ j, d j ∈ DSet Δ)
    {a b c_y d_y : ℝ}
    (hBoxVan2 : ∀ qp : QParam ν, BoxVan2 M Δ ν t k h d a b c_y d_y qp) :
    BoxCross2 M Δ ν t k h d a b c_y d_y := by
  unfold BoxCross2
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  set μX := volume.restrict (Ioo a b)
  set μY := volume.restrict (Ioo c_y d_y)
  have hgn := gaussNorm_nonneg σ
  have hlt_case : ∀ᵐ q ∂(μY.prod (μX.prod μX)), q.2.1 < q.2.2 →
      ∀ r u, dw1 M Δ σ t k h d q.2.2 q.1 r u = dw1 M Δ σ t k h d q.2.1 q.1 r u := by
    have hqp_swap := box_van2_swap M hΔ0 hΔ1 t k h d hBoxVan2
    filter_upwards [ae_all_iff.mpr hqp_swap] with ⟨y, α, β⟩ hqp hlt
    let F1 : (Fin (k + 1) → ℝ) → ℝ := fun yvec =>
      wShiftKernel M Δ t k h d β y y yvec - wShiftKernel M Δ t k h d α y y yvec
    have hF1m : Measurable F1 :=
      (measurable_wShiftKernel_cur M hΔ0 hΔ1 t k h d β y y).sub
        (measurable_wShiftKernel_cur M hΔ0 hΔ1 t k h d α y y)
    have hF1b : ∀ yvec, |F1 yvec| ≤ 2 * (k : ℝ) := fun yvec => by
      dsimp only [F1]
      have h1 := abs_wShiftKernel_le M hΔ0 hΔ1 t k h d β y y yvec
      have h2 := abs_wShiftKernel_le M hΔ0 hΔ1 t k h d α y y yvec
      linarith [abs_sub (wShiftKernel M Δ t k h d β y y yvec)
        (wShiftKernel M Δ t k h d α y y yvec)]
    have hg_eq : ∀ z : Fin (k + 1) → ℝ,
        gaussWeightedConv σ 0 F1 z =
          dw1 M Δ σ t k h d β y (y + z 0) (fun i => z i.succ) -
          dw1 M Δ σ t k h d α y (y + z 0) (fun i => z i.succ) := fun z => by
      rw [dw1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d β y y z,
        dw1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d α y y z]
      have hsub := gaussWeightedConv_sub hσ (F₀ := 0) (G₀ := 0)
        measurable_const (measurable_wShiftKernel_cur M hΔ0 hΔ1 t k h d β y y)
        measurable_const (measurable_wShiftKernel_cur M hΔ0 hΔ1 t k h d α y y)
        (fun _ => by simp)
        (abs_wShiftKernel_le M hΔ0 hΔ1 t k h d β y y)
        (fun _ => by simp)
        (abs_wShiftKernel_le M hΔ0 hΔ1 t k h d α y y) z
      have h0 : (fun _ : Fin (k + 1) → ℝ => (0 : ℝ) - 0) = 0 := by funext _; simp
      simpa [F1, h0] using hsub
    have hg_bd : ∀ z, |gaussWeightedConv σ 0 F1 z| ≤ 2 * ((k : ℝ) * gaussNorm1 σ) := fun z => by
      rw [hg_eq z]
      have h1 := (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d β y (y + z 0) (fun i => z i.succ)).2.1
      have h2 := (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d α y (y + z 0) (fun i => z i.succ)).2.1
      linarith [abs_sub (dw1 M Δ σ t k h d β y (y + z 0) (fun i => z i.succ))
        (dw1 M Δ σ t k h d α y (y + z 0) (fun i => z i.succ))]
    have hzero := threePt_binomial_vanishing_implies_zero hν hσ (F₀ := 0) (by positivity)
      measurable_const hF1m (fun _ => by simp)
      hF1b hg_bd (isOpen_OmegaC k d) (OmegaC_nonempty hΔ0 hd) (fun qp => by
        filter_upwards [hqp qp] with c hc
        simp_rw [hg_eq, Fin.cons_zero, Fin.cons_succ]
        rw [qpExp_sub]
        exact hc hlt)
    intro r u
    have hz := hzero (Fin.cons (r - y) u)
    rw [hg_eq] at hz
    simp only [Fin.cons_zero, Fin.cons_succ, add_sub_cancel] at hz
    linarith
  have hsw : MeasurePreserving (Prod.map id Prod.swap)
      (μY.prod (μX.prod μX)) (μY.prod (μX.prod μX)) :=
    (MeasurePreserving.id μY).prod Measure.measurePreserving_swap
  filter_upwards [hlt_case, hsw.quasiMeasurePreserving.ae hlt_case] with ⟨y, α, β⟩ h1 h2 r u
  rcases lt_trichotomy α β with hlt | heq | hgt
  · exact h1 hlt r u
  · rw [heq]
  · exact (h2 hgt r u).symm

lemma box_cross_zero (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (hd : ∀ j, d j ∈ DSet Δ)
    {a b c_y d_y : ℝ} (hab : a < b) (hcd : c_y < d_y)
    (hEnvMon1 : ∀ qp : QParam ν, BoxEnvMon1 M Δ ν t k h d a b c_y d_y qp)
    (hEnvMon2 : ∀ qp : QParam ν, BoxEnvMon2 M Δ ν t k h d a b c_y d_y qp)
    (hE1_all : BoxE1 M Δ ν t k h d a b c_y d_y)
    (hE2_all : BoxE2 M Δ ν t k h d a b c_y d_y) :
    BoxCross1 M Δ ν t k h d a b c_y d_y ∧ BoxCross2 M Δ ν t k h d a b c_y d_y := by
  have hBoxVan :=
    box_squeeze_vanish M hΔ0 hΔ1 hν t k h d hab hcd hEnvMon1 hEnvMon2 hE1_all hE2_all
  exact ⟨box_cross_zero_arm1 M hΔ0 hΔ1 hν t k h d hd (fun qp => (hBoxVan qp).1),
    box_cross_zero_arm2 M hΔ0 hΔ1 hν t k h d hd (fun qp => (hBoxVan qp).2)⟩

-- Step D1 & D2: `dpsi1` and `dw1` are a.e. constant on the box `Ioo a b ×ˢ Ioo c_y d_y`
lemma box_const_derivs (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    {a b c_y d_y : ℝ} (hab : a < b) (hcd : c_y < d_y)
    (hE1_all : BoxE1 M Δ ν t k h d a b c_y d_y)
    (hE2_all : BoxE2 M Δ ν t k h d a b c_y d_y)
    (hCross_dpsi : BoxCross1 M Δ ν t k h d a b c_y d_y)
    (hCross_dw : BoxCross2 M Δ ν t k h d a b c_y d_y) :
    (∃ F_dpsi : ℝ × (Fin k → ℝ) → ℝ,
      ∀ᵐ p ∂(volume.restrict (Ioo a b ×ˢ Ioo c_y d_y)),
        (fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ (ν / 2) t k h d p.1 p.2 ru.1 ru.2) = F_dpsi) ∧
    (∃ F_dw : ℝ × (Fin k → ℝ) → ℝ,
      ∀ᵐ p ∂(volume.restrict (Ioo a b ×ˢ Ioo c_y d_y)),
        (fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ (ν / 2) t k h d p.1 p.2 ru.1 ru.2) = F_dw) := by
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  set μX := volume.restrict (Ioo a b)
  set μY := volume.restrict (Ioo c_y d_y)
  haveI := neZero_volume_restrict_Ioo hab
  haveI := neZero_volume_restrict_Ioo hcd
  have hmp_psi := measurable_psi_derivs M (σ := σ) hΔ0 hΔ1 t k h d
  have hmp_w := measurable_w_derivs M (σ := σ) hΔ0 hΔ1 t k h d
  have hprod_box : (volume : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo c_y d_y) = μX.prod μY := by
    rw [Measure.prod_restrict]; rfl
  have hre1 : MeasurePreserving (fun q : ℝ × ℝ × ℝ => (q.2.2, (q.1, q.2.1)))
      (μX.prod (μX.prod μY)) (μY.prod (μX.prod μX)) := by
    have heq : (fun q : ℝ × ℝ × ℝ => (q.2.2, (q.1, q.2.1))) =
        Prod.swap ∘ (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm := by
      funext ⟨α, β, y⟩; rfl
    rw [heq]
    exact Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc μX μX μY).symm
  have hre2 : MeasurePreserving (fun q : ℝ × ℝ × ℝ => (q.2.1, (q.1, q.2.2)))
      (μY.prod (μX.prod μY)) (μX.prod (μY.prod μY)) := by
    have heq : (fun q : ℝ × ℝ × ℝ => (q.2.1, (q.1, q.2.2))) =
        (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ) ∘
        (Prod.map Prod.swap id) ∘ (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm := by
      funext ⟨γ, x, δ⟩; rfl
    rw [heq]
    exact (measurePreserving_prodAssoc μX μY μY).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp
        (measurePreserving_prodAssoc μY μX μY).symm)
  constructor
  · have hdiag_dpsi : ∀ᵐ q ∂(μY.prod (μX.prod μX)),
        ∀ z0 u, dpsi1 M Δ σ t k h d q.2.2 q.1 (q.2.2 + z0) u -
          dpsi1 M Δ σ t k h d q.2.1 q.1 (q.2.1 + z0) u =
          ∫ x in q.2.1..q.2.2, d2psi1 M Δ σ t k h d x q.1 (x + z0) u := by
      have hsw : MeasurePreserving (Prod.map id Prod.swap)
          (μY.prod (μX.prod μX)) (μY.prod (μX.prod μX)) :=
        (MeasurePreserving.id μY).prod Measure.measurePreserving_swap
      filter_upwards [hE1_all, hsw.quasiMeasurePreserving.ae hE1_all, hCross_dw] with
        ⟨y, α, β⟩ hE1_f hE1_b hcw z0 u
      rcases lt_trichotomy α β with hlt | heq | hgt
      · have hd1 := deriv_E1_z0 M hΔ0 hΔ1 hσ t k h d hlt.le u (fun z => hE1_f hlt z u) z0
        have hc0 := hcw (y + z0) u; linarith
      · subst heq; simp
      · have hd1 := deriv_E1_z0 M hΔ0 hΔ1 hσ t k h d hgt.le u (fun z => hE1_b hgt z u) z0
        have hc0 := hcw (y + z0) u
        dsimp only [Prod.map_apply, id_eq, Prod.swap_prod_mk] at hd1 hc0
        rw [intervalIntegral.integral_symm]; linarith
    have hhor_dpsi_y : ∀ᵐ y ∂μY, ∃ αs ∈ Ioo a b, ∀ᵐ x ∂μX,
        (fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d x y ru.1 ru.2) =
        (fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d αs y ru.1 ru.2) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hdiag_dpsi] with y hy
      have hα_ae := (ae_restrict_mem measurableSet_Ioo).and (Measure.ae_ae_of_ae_prod hy)
      rcases hα_ae.exists with ⟨αs, hαs, hβ_ae⟩
      refine ⟨αs, hαs, ?_⟩
      let E : Set ℝ := {β ∈ Ioo a b | ∀ z0 u,
        dpsi1 M Δ σ t k h d β y (β + z0) u - dpsi1 M Δ σ t k h d αs y (αs + z0) u =
          ∫ x in αs..β, d2psi1 M Δ σ t k h d x y (x + z0) u}
      have hE_ae : ∀ᵐ β ∂μX, β ∈ E := (ae_restrict_mem measurableSet_Ioo).and hβ_ae
      have hE_null : volume (Ioo a b \ E) = 0 := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hE_ae
        simpa [Set.diff_eq, Set.inter_comm] using hE_ae
      filter_upwards [hE_ae] with β hβE
      funext ⟨r, u⟩
      exact const_of_diag_ftc (a := a) (b := b)
        (M1 := (k : ℝ) * gaussNorm2 σ) (M2 := (k : ℝ) * gaussNorm3 σ)
        (h := fun x r' => dpsi1 M Δ σ t k h d x y r' u)
        (h1 := fun x r' => d2psi1 M Δ σ t k h d x y r' u)
        (h2 := fun x r' => d3psi1 M Δ σ t k h d x y r' u)
        hαs (fun _ hx => hx.1) hE_null
        (hmp_psi.2.2.1.comp (show Measurable (fun p : ℝ × ℝ => ((p.1, (y, u)), p.2)) by fun_prop))
        (hmp_psi.2.2.2.comp (show Measurable (fun p : ℝ × ℝ => ((p.1, (y, u)), p.2)) by fun_prop))
        (fun x _ r' => (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x y r' u).2.2.1)
        (fun x _ r' => (abs_psi_derivs_le M hΔ0 hΔ1 hσ t k h d x y r' u).2.2.2)
        (fun x _ r' => (smooth_psi1 M hΔ0 hΔ1 hσ t k h d x y u).2.1 r')
        (fun x _ r' => (smooth_psi1 M hΔ0 hΔ1 hσ t k h d x y u).2.2.1 r')
        (fun x hxE z0 => hxE.2 z0 u) β hβE r
    have hhor_pair : ∀ᵐ q ∂(μY.prod (μX.prod μX)),
        (fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d q.2.2 q.1 ru.1 ru.2) =
        (fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d q.2.1 q.1 ru.1 ru.2) := by
      have h1 : ∀ᵐ y ∂μY, ∀ᵐ p ∂(μX.prod μX),
          (fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d p.2 y ru.1 ru.2) =
          (fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d p.1 y ru.1 ru.2) := by
        filter_upwards [hhor_dpsi_y] with y ⟨αs, _, hαs⟩
        filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μX) (ν := μX)).ae hαs,
          (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := μX)).ae hαs] with p hp1 hp2
        exact hp2.trans hp1.symm
      have hmeas_eq : MeasurableSet {q : ℝ × ℝ × ℝ |
          (fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d q.2.2 q.1 ru.1 ru.2) =
          (fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d q.2.1 q.1 ru.1 ru.2)} := by
        have heq_rat : {q : ℝ × ℝ × ℝ |
            (fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d q.2.2 q.1 ru.1 ru.2) =
            (fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d q.2.1 q.1 ru.1 ru.2)} =
            ⋂ (qz : Fin (k + 1) → ℚ), {q : ℝ × ℝ × ℝ |
              dpsi1 M Δ σ t k h d q.2.2 q.1 (qz 0 : ℝ) (fun i => (qz i.succ : ℝ)) =
              dpsi1 M Δ σ t k h d q.2.1 q.1 (qz 0 : ℝ) (fun i => (qz i.succ : ℝ))} := by
          ext ⟨y, α, β⟩
          simp only [mem_setOf_eq, mem_iInter]
          constructor
          · intro h qz; exact congr_fun h ((qz 0 : ℝ), fun i => (qz i.succ : ℝ))
          · intro hrat
            have hcont : ∀ x : ℝ, Continuous (fun z : Fin (k + 1) → ℝ =>
                dpsi1 M Δ σ t k h d x y (z 0) (fun i => z i.succ)) := fun x => by
              have hfun : (fun z : Fin (k + 1) → ℝ =>
                  dpsi1 M Δ σ t k h d x y (z 0) (fun i => z i.succ)) =
                  gaussWeightedConv σ 0 (psiShiftKernel M Δ t k h d x y 0) := by
                funext z
                have h0 := dpsi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d x y 0 z
                simpa only [zero_add] using h0
              rw [hfun]
              exact continuous_gaussWeightedConv hσ (Nat.cast_nonneg k) measurable_const
                (measurable_psiShiftKernel_cur M hΔ0 hΔ1 t k h d x y 0)
                (fun _ => by simp)
                (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d x y 0)
            funext ⟨r, u⟩
            have hpt := rat_dense_eq_pi (hcont β) (hcont α) hrat (Fin.cons r u)
            simpa only [Fin.cons_zero, Fin.cons_succ] using hpt
        rw [heq_rat]
        refine MeasurableSet.iInter fun qz => measurableSet_eq_fun
          (hmp_psi.2.1.comp (show Measurable (fun q : ℝ × ℝ × ℝ =>
            ((q.2.2, (q.1, fun i : Fin k => (qz i.succ : ℝ))), (qz 0 : ℝ))) by fun_prop))
          (hmp_psi.2.1.comp (show Measurable (fun q : ℝ × ℝ × ℝ =>
            ((q.2.1, (q.1, fun i : Fin k => (qz i.succ : ℝ))), (qz 0 : ℝ))) by fun_prop))
      exact (Measure.ae_prod_iff_ae_ae hmeas_eq).mpr h1
    rcases (Measure.ae_ae_of_ae_prod (hre1.quasiMeasurePreserving.ae hhor_pair)).exists with ⟨x₀, hx₀⟩
    rcases (Measure.ae_ae_of_ae_prod (hre2.quasiMeasurePreserving.ae hCross_dpsi)).exists with ⟨y₀, hy₀⟩
    have h2 : ∀ᵐ p ∂(μX.prod μY),
        (fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d p.1 p.2 ru.1 ru.2) =
        (fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d p.1 y₀ ru.1 ru.2) := by
      filter_upwards [hy₀] with p hp; funext ⟨r, u⟩; exact hp r u
    exact ae_const_on_box_of_indep hab
      (fun p => fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d p.1 p.2 ru.1 ru.2)
      (fun y => fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d x₀ y ru.1 ru.2)
      (fun x => fun ru : ℝ × (Fin k → ℝ) => dpsi1 M Δ σ t k h d x y₀ ru.1 ru.2)
      (by rw [hprod_box]; exact hx₀) (by rw [hprod_box]; exact h2)
  · have hdiag_dw : ∀ᵐ q ∂(μX.prod (μY.prod μY)),
        ∀ z0 u, dw1 M Δ σ t k h d q.1 q.2.2 (q.2.2 + z0) u -
          dw1 M Δ σ t k h d q.1 q.2.1 (q.2.1 + z0) u =
          ∫ y in q.2.1..q.2.2, d2w1 M Δ σ t k h d q.1 y (y + z0) u := by
      have hsw : MeasurePreserving (Prod.map id Prod.swap)
          (μX.prod (μY.prod μY)) (μX.prod (μY.prod μY)) :=
        (MeasurePreserving.id μX).prod Measure.measurePreserving_swap
      filter_upwards [hE2_all, hsw.quasiMeasurePreserving.ae hE2_all, hCross_dpsi] with
        ⟨x, γ, δ⟩ hE2_f hE2_b hcp z0 u
      rcases lt_trichotomy γ δ with hlt | heq | hgt
      · have hd2 := deriv_E2_z0 M hΔ0 hΔ1 hσ t k h d hlt.le u (fun z => hE2_f hlt z u) z0
        have hc0 := hcp (x + z0) u; linarith
      · subst heq; simp
      · have hd2 := deriv_E2_z0 M hΔ0 hΔ1 hσ t k h d hgt.le u (fun z => hE2_b hgt z u) z0
        have hc0 := hcp (x + z0) u
        dsimp only [Prod.map_apply, id_eq, Prod.swap_prod_mk] at hd2 hc0
        rw [intervalIntegral.integral_symm]; linarith
    have hver_dw_x : ∀ᵐ x ∂μX, ∃ γs ∈ Ioo c_y d_y, ∀ᵐ y ∂μY,
        (fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d x y ru.1 ru.2) =
        (fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d x γs ru.1 ru.2) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hdiag_dw] with x hx
      have hγ_ae := (ae_restrict_mem measurableSet_Ioo).and (Measure.ae_ae_of_ae_prod hx)
      rcases hγ_ae.exists with ⟨γs, hγs, hδ_ae⟩
      refine ⟨γs, hγs, ?_⟩
      let E : Set ℝ := {δ ∈ Ioo c_y d_y | ∀ z0 u,
        dw1 M Δ σ t k h d x δ (δ + z0) u - dw1 M Δ σ t k h d x γs (γs + z0) u =
          ∫ y in γs..δ, d2w1 M Δ σ t k h d x y (y + z0) u}
      have hE_ae : ∀ᵐ δ ∂μY, δ ∈ E := (ae_restrict_mem measurableSet_Ioo).and hδ_ae
      have hE_null : volume (Ioo c_y d_y \ E) = 0 := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hE_ae
        simpa [Set.diff_eq, Set.inter_comm] using hE_ae
      filter_upwards [hE_ae] with δ hδE
      funext ⟨r, u⟩
      exact const_of_diag_ftc (a := c_y) (b := d_y)
        (M1 := (k : ℝ) * gaussNorm2 σ) (M2 := (k : ℝ) * gaussNorm3 σ)
        (h := fun y r' => dw1 M Δ σ t k h d x y r' u)
        (h1 := fun y r' => d2w1 M Δ σ t k h d x y r' u)
        (h2 := fun y r' => d3w1 M Δ σ t k h d x y r' u)
        hγs (fun _ hy => hy.1) hE_null
        (hmp_w.2.2.1.comp (show Measurable (fun p : ℝ × ℝ => ((x, (p.1, u)), p.2)) by fun_prop))
        (hmp_w.2.2.2.comp (show Measurable (fun p : ℝ × ℝ => ((x, (p.1, u)), p.2)) by fun_prop))
        (fun y _ r' => (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x y r' u).2.2.1)
        (fun y _ r' => (abs_w_derivs_le M hΔ0 hΔ1 hσ t k h d x y r' u).2.2.2)
        (fun y _ r' => (smooth_w1 M hΔ0 hΔ1 hσ t k h d x y u).2.1 r')
        (fun y _ r' => (smooth_w1 M hΔ0 hΔ1 hσ t k h d x y u).2.2.1 r')
        (fun y hyE z0 => hyE.2 z0 u) δ hδE r
    have hver_pair : ∀ᵐ q ∂(μX.prod (μY.prod μY)),
        (fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d q.1 q.2.2 ru.1 ru.2) =
        (fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d q.1 q.2.1 ru.1 ru.2) := by
      have h1 : ∀ᵐ x ∂μX, ∀ᵐ p ∂(μY.prod μY),
          (fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d x p.2 ru.1 ru.2) =
          (fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d x p.1 ru.1 ru.2) := by
        filter_upwards [hver_dw_x] with x ⟨γs, _, hγs⟩
        filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μY) (ν := μY)).ae hγs,
          (Measure.quasiMeasurePreserving_snd (μ := μY) (ν := μY)).ae hγs] with p hp1 hp2
        exact hp2.trans hp1.symm
      have hmeas_eq : MeasurableSet {q : ℝ × ℝ × ℝ |
          (fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d q.1 q.2.2 ru.1 ru.2) =
          (fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d q.1 q.2.1 ru.1 ru.2)} := by
        have heq_rat : {q : ℝ × ℝ × ℝ |
            (fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d q.1 q.2.2 ru.1 ru.2) =
            (fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d q.1 q.2.1 ru.1 ru.2)} =
            ⋂ (qz : Fin (k + 1) → ℚ), {q : ℝ × ℝ × ℝ |
              dw1 M Δ σ t k h d q.1 q.2.2 (qz 0 : ℝ) (fun i => (qz i.succ : ℝ)) =
              dw1 M Δ σ t k h d q.1 q.2.1 (qz 0 : ℝ) (fun i => (qz i.succ : ℝ))} := by
          ext ⟨x, γ, δ⟩
          simp only [mem_setOf_eq, mem_iInter]
          constructor
          · intro h qz; exact congr_fun h ((qz 0 : ℝ), fun i => (qz i.succ : ℝ))
          · intro hrat
            have hcont : ∀ y : ℝ, Continuous (fun z : Fin (k + 1) → ℝ =>
                dw1 M Δ σ t k h d x y (z 0) (fun i => z i.succ)) := fun y => by
              have hfun : (fun z : Fin (k + 1) → ℝ =>
                  dw1 M Δ σ t k h d x y (z 0) (fun i => z i.succ)) =
                  gaussWeightedConv σ 0 (wShiftKernel M Δ t k h d x y 0) := by
                funext z
                have h0 := dw1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d x y 0 z
                simpa only [zero_add] using h0
              rw [hfun]
              exact continuous_gaussWeightedConv hσ (Nat.cast_nonneg k) measurable_const
                (measurable_wShiftKernel_cur M hΔ0 hΔ1 t k h d x y 0)
                (fun _ => by simp)
                (abs_wShiftKernel_le M hΔ0 hΔ1 t k h d x y 0)
            funext ⟨r, u⟩
            have hpt := rat_dense_eq_pi (hcont δ) (hcont γ) hrat (Fin.cons r u)
            simpa only [Fin.cons_zero, Fin.cons_succ] using hpt
        rw [heq_rat]
        refine MeasurableSet.iInter fun qz => measurableSet_eq_fun
          (hmp_w.2.1.comp (show Measurable (fun q : ℝ × ℝ × ℝ =>
            ((q.1, (q.2.2, fun i : Fin k => (qz i.succ : ℝ))), (qz 0 : ℝ))) by fun_prop))
          (hmp_w.2.1.comp (show Measurable (fun q : ℝ × ℝ × ℝ =>
            ((q.1, (q.2.1, fun i : Fin k => (qz i.succ : ℝ))), (qz 0 : ℝ))) by fun_prop))
      exact (Measure.ae_prod_iff_ae_ae hmeas_eq).mpr h1
    rcases (Measure.ae_ae_of_ae_prod (hre1.quasiMeasurePreserving.ae hCross_dw)).exists with ⟨x₀, hx₀⟩
    rcases (Measure.ae_ae_of_ae_prod (hre2.quasiMeasurePreserving.ae hver_pair)).exists with ⟨y₀, hy₀⟩
    have h1 : ∀ᵐ p ∂(μX.prod μY),
        (fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d p.1 p.2 ru.1 ru.2) =
        (fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d x₀ p.2 ru.1 ru.2) := by
      filter_upwards [hx₀] with p hp; funext ⟨r, u⟩; exact hp r u
    exact ae_const_on_box_of_indep hab
      (fun p => fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d p.1 p.2 ru.1 ru.2)
      (fun y => fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d x₀ y ru.1 ru.2)
      (fun x => fun ru : ℝ × (Fin k → ℝ) => dw1 M Δ σ t k h d x y₀ ru.1 ru.2)
      (by rw [hprod_box]; exact h1) (by rw [hprod_box]; exact hy₀)

-- Step D3 + full theorem: local box constancy of `(r1, r2, u) ↦ p_t + psi1 + w1`!
theorem box_const_Sval (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (d : Fin k → ℝ) (hd : ∀ j, d j ∈ DSet Δ)
    {a b c_y d_y : ℝ} (hab : a < b) (hcd : c_y < d_y)
    (hIC1_box : ∀ qp : QParam ν, ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ y ∂(volume.restrict (Ioo c_y d_y)),
        ∀ᵐ p ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))),
          M.p t h p.1 y + F_qp M Δ ν t k h d c qp p.1 y p.2 + W_qp M Δ ν t k h d c qp p.1 y y ≤
          V_qp M Δ ν t k h d c qp p.2 y)
    (hIC2_box : ∀ qp : QParam ν, ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ x ∂(volume.restrict (Ioo a b)),
        ∀ᵐ p ∂((volume.restrict (Ioo c_y d_y)).prod (volume.restrict (Ioo c_y d_y))),
          V_qp M Δ ν t k h d c qp x p.2 ≤
          M.p t h x p.1 + F_qp M Δ ν t k h d c qp x p.1 x + W_qp M Δ ν t k h d c qp x p.1 p.2) :
    ∃ val : ℝ × ℝ × (Fin k → ℝ) → ℝ,
      ∀ᵐ p ∂(volume.restrict (Ioo a b ×ˢ Ioo c_y d_y)),
        (fun ru : ℝ × ℝ × (Fin k → ℝ) =>
          M.p t h p.1 p.2 + psi1 M Δ (ν / 2) t k h d p.1 p.2 ru.1 ru.2.2 +
          w1 M Δ (ν / 2) t k h d p.1 p.2 ru.2.1 ru.2.2) = val := by
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  set μX := volume.restrict (Ioo a b)
  set μY := volume.restrict (Ioo c_y d_y)
  haveI := neZero_volume_restrict_Ioo hab
  haveI := neZero_volume_restrict_Ioo hcd
  have hprod_box : (volume : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo c_y d_y) = μX.prod μY := by
    rw [Measure.prod_restrict]; rfl
  have hEnvMon1 := box_env_mon_arm1 M hΔ0 hΔ1 hν t k h d hIC1_box
  have hEnvMon2 := box_env_mon_arm2 M hΔ0 hΔ1 hν t k h d hIC2_box
  have hE1_all := box_E1_pointwise M hΔ0 hΔ1 hν t k h d hd hEnvMon1
  have hE2_all := box_E2_pointwise M hΔ0 hΔ1 hν t k h d hd hEnvMon2
  obtain ⟨hCross_dpsi, hCross_dw⟩ :=
    box_cross_zero M hΔ0 hΔ1 hν t k h d hd hab hcd hEnvMon1 hEnvMon2 hE1_all hE2_all
  obtain ⟨⟨F_dpsi, hF_dpsi⟩, ⟨F_dw, hF_dw⟩⟩ :=
    box_const_derivs M hΔ0 hΔ1 hν t k h d hab hcd hE1_all hE2_all hCross_dpsi hCross_dw
  have hne_box : volume.restrict (Ioo a b ×ˢ Ioo c_y d_y) ≠ 0 := by
    intro h0
    have h1 : 0 < volume (Ioo a b) := by rw [Real.volume_Ioo]; simp [hab]
    have h2 : 0 < volume (Ioo c_y d_y) := by rw [Real.volume_Ioo]; simp [hcd]
    have : volume.restrict (Ioo a b ×ˢ Ioo c_y d_y) (Set.univ ×ˢ Set.univ) = 0 := by rw [h0]; rfl
    rw [hprod_box, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at this
    exact (ENNReal.mul_pos h1.ne' h2.ne').ne' this
  haveI : NeZero (volume.restrict (Ioo a b ×ˢ Ioo c_y d_y)) := ⟨hne_box⟩
  rcases (hF_dpsi.and hF_dw).exists with ⟨⟨x₀, y₀⟩, hx₀_psi, hx₀_w⟩
  have hdpsi_eq0 : ∀ᵐ p ∂(μX.prod μY),
      ∀ r u, dpsi1 M Δ σ t k h d p.1 p.2 r u = dpsi1 M Δ σ t k h d x₀ y₀ r u := by
    rw [← hprod_box]
    filter_upwards [hF_dpsi] with p hp r u
    exact (congr_fun hp (r, u)).trans (congr_fun hx₀_psi (r, u)).symm
  have hdw_eq0 : ∀ᵐ p ∂(μX.prod μY),
      ∀ r u, dw1 M Δ σ t k h d p.1 p.2 r u = dw1 M Δ σ t k h d x₀ y₀ r u := by
    rw [← hprod_box]
    filter_upwards [hF_dw] with p hp r u
    exact (congr_fun hp (r, u)).trans (congr_fun hx₀_w (r, u)).symm
  have hdecomp_psi : ∀ x y : ℝ,
      (∀ r u, dpsi1 M Δ σ t k h d x y r u = dpsi1 M Δ σ t k h d x₀ y₀ r u) →
      ∀ r u, psi1 M Δ σ t k h d x y r u - psi1 M Δ σ t k h d x₀ y₀ r u =
        psi1 M Δ σ t k h d x y 0 u - psi1 M Δ σ t k h d x₀ y₀ 0 u := fun x y hd_eq r u => by
    have hder0 : ∀ r' : ℝ, HasDerivAt
        (fun r'' => psi1 M Δ σ t k h d x y r'' u - psi1 M Δ σ t k h d x₀ y₀ r'' u) 0 r' := fun r' => by
      have h1 := ((smooth_psi1 M hΔ0 hΔ1 hσ t k h d x y u).1 r').sub
        ((smooth_psi1 M hΔ0 hΔ1 hσ t k h d x₀ y₀ u).1 r')
      rwa [hd_eq r' u, sub_self] at h1
    exact is_const_of_deriv_eq_zero (fun r' => (hder0 r').differentiableAt)
      (fun r' => (hder0 r').deriv) r 0
  have hdecomp_w : ∀ x y : ℝ,
      (∀ r u, dw1 M Δ σ t k h d x y r u = dw1 M Δ σ t k h d x₀ y₀ r u) →
      ∀ r u, w1 M Δ σ t k h d x y r u - w1 M Δ σ t k h d x₀ y₀ r u =
        w1 M Δ σ t k h d x y 0 u - w1 M Δ σ t k h d x₀ y₀ 0 u := fun x y hd_eq r u => by
    have hder0 : ∀ r' : ℝ, HasDerivAt
        (fun r'' => w1 M Δ σ t k h d x y r'' u - w1 M Δ σ t k h d x₀ y₀ r'' u) 0 r' := fun r' => by
      have h1 := ((smooth_w1 M hΔ0 hΔ1 hσ t k h d x y u).1 r').sub
        ((smooth_w1 M hΔ0 hΔ1 hσ t k h d x₀ y₀ u).1 r')
      rwa [hd_eq r' u, sub_self] at h1
    exact is_const_of_deriv_eq_zero (fun r' => (hder0 r').differentiableAt)
      (fun r' => (hder0 r').deriv) r 0
  let Kconst : ℝ → ℝ → (Fin k → ℝ) → ℝ := fun x y u =>
    M.p t h x y + (psi1 M Δ σ t k h d x y 0 u - psi1 M Δ σ t k h d x₀ y₀ 0 u) +
    (w1 M Δ σ t k h d x y 0 u - w1 M Δ σ t k h d x₀ y₀ 0 u)
  have hK_hor_pair : ∀ᵐ q ∂(μY.prod (μX.prod μX)),
      (fun u => Kconst q.2.2 q.1 u) = (fun u => Kconst q.2.1 q.1 u) := by
    have hsw : MeasurePreserving (Prod.map id Prod.swap)
        (μY.prod (μX.prod μX)) (μY.prod (μX.prod μX)) :=
      (MeasurePreserving.id μY).prod Measure.measurePreserving_swap
    have hgood_xy : ∀ᵐ y ∂μY, ∀ᵐ x ∂μX,
        (∀ r u, dpsi1 M Δ σ t k h d x y r u = dpsi1 M Δ σ t k h d x₀ y₀ r u) ∧
        (∀ r u, dw1 M Δ σ t k h d x y r u = dw1 M Δ σ t k h d x₀ y₀ r u) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        (hdpsi_eq0.and hdw_eq0))
    have h1 : ∀ᵐ q ∂(μY.prod (μX.prod μX)),
        (∀ r u, dpsi1 M Δ σ t k h d q.2.1 q.1 r u = dpsi1 M Δ σ t k h d x₀ y₀ r u) ∧
        (∀ r u, dw1 M Δ σ t k h d q.2.1 q.1 r u = dw1 M Δ σ t k h d x₀ y₀ r u) := by
      have hmp : MeasurePreserving (fun q : ℝ × ℝ × ℝ => ((q.2.1, q.1), q.2.2))
          (μY.prod (μX.prod μX)) ((μX.prod μY).prod μX) := by
        have heq : (fun q : ℝ × ℝ × ℝ => ((q.2.1, q.1), q.2.2)) =
            (Prod.map Prod.swap id) ∘ (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm := by
          funext ⟨y, α, β⟩; rfl
        rw [heq]
        exact (Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp
          (measurePreserving_prodAssoc μY μX μX).symm
      exact hmp.quasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_fst.ae (hdpsi_eq0.and hdw_eq0))
    have h2 := hsw.quasiMeasurePreserving.ae h1
    have h3 : ∀ᵐ q ∂(μY.prod (μX.prod μX)),
        ∀ᵐ x ∂μX, ∀ r u, dpsi1 M Δ σ t k h d x q.1 r u = dpsi1 M Δ σ t k h d x₀ y₀ r u :=
      Measure.quasiMeasurePreserving_fst.ae (hgood_xy.mono fun _ hy => hy.mono fun _ hx => hx.1)
    have hmem_ab : ∀ᵐ q ∂(μY.prod (μX.prod μX)), q.2.1 ∈ Ioo a b ∧ q.2.2 ∈ Ioo a b :=
      Measure.quasiMeasurePreserving_snd.ae
        ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
         (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)))
    filter_upwards [hE1_all, hsw.quasiMeasurePreserving.ae hE1_all, h1, h2, h3, hmem_ab] with
      ⟨y, α, β⟩ hE1_f hE1_b ⟨hα_p, hα_w⟩ ⟨hβ_p, hβ_w⟩ hx_ae ⟨hα_ab, hβ_ab⟩
    have hstep : ∀ {α' β' : ℝ}, α' ∈ Ioo a b → β' ∈ Ioo a b → α' < β' →
        (∀ r u, dpsi1 M Δ σ t k h d α' y r u = dpsi1 M Δ σ t k h d x₀ y₀ r u) →
        (∀ r u, dw1 M Δ σ t k h d α' y r u = dw1 M Δ σ t k h d x₀ y₀ r u) →
        (∀ r u, dpsi1 M Δ σ t k h d β' y r u = dpsi1 M Δ σ t k h d x₀ y₀ r u) →
        (∀ r u, dw1 M Δ σ t k h d β' y r u = dw1 M Δ σ t k h d x₀ y₀ r u) →
        (∀ z0 u, Sval M Δ σ t k h d β' y z0 u - Sval M Δ σ t k h d α' y z0 u =
          ∫ x in α'..β', dpsi1 M Δ σ t k h d x y (x + z0) u) →
        ∀ u, Kconst β' y u = Kconst α' y u := by
      intro α' β' hα' hβ' hlt hαp hαw hβp hβw hE1 u
      have hIoc_sub : Ioc α' β' ⊆ Ioo a b := fun x hx => ⟨lt_trans hα'.1 hx.1, lt_of_le_of_lt hx.2 hβ'.2⟩
      have hE1_0 := hE1 0 u
      dsimp only [Sval] at hE1_0
      simp only [add_zero] at hE1_0
      have hint_eq : (∫ x in α'..β', dpsi1 M Δ σ t k h d x y x u) =
          psi1 M Δ σ t k h d x₀ y₀ β' u - psi1 M Δ σ t k h d x₀ y₀ α' u := by
        rw [intervalIntegral.integral_of_le hlt.le]
        have hcongr : (∫ x in Ioc α' β', dpsi1 M Δ σ t k h d x y x u) =
            ∫ x in Ioc α' β', dpsi1 M Δ σ t k h d x₀ y₀ x u := by
          refine integral_congr_ae ?_
          have hxs : ∀ᵐ x ∂(volume.restrict (Ioc α' β')),
              ∀ r u', dpsi1 M Δ σ t k h d x y r u' = dpsi1 M Δ σ t k h d x₀ y₀ r u' :=
            ae_mono (Measure.restrict_mono hIoc_sub le_rfl) hx_ae
          filter_upwards [hxs] with x hx; exact hx x u
        rw [hcongr, ← intervalIntegral.integral_of_le hlt.le]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => (smooth_psi1 M hΔ0 hΔ1 hσ t k h d x₀ y₀ u).1 x) ?_
        exact (continuous_iff_continuousAt.mpr fun x =>
          ((smooth_psi1 M hΔ0 hΔ1 hσ t k h d x₀ y₀ u).2.1 x).continuousAt).intervalIntegrable _ _
      have h1 := hdecomp_psi β' y hβp β' u; have h2 := hdecomp_w β' y hβw y u
      have h3 := hdecomp_psi α' y hαp α' u; have h4 := hdecomp_w α' y hαw y u
      dsimp only [Kconst]; linarith
    funext u
    rcases lt_trichotomy α β with hlt | heq | hgt
    · exact hstep hα_ab hβ_ab hlt hα_p hα_w hβ_p hβ_w (hE1_f hlt) u
    · rw [heq]
    · exact (hstep hβ_ab hα_ab hgt hβ_p hβ_w hα_p hα_w (hE1_b hgt) u).symm
  have hK_ver_pair : ∀ᵐ q ∂(μX.prod (μY.prod μY)),
      (fun u => Kconst q.1 q.2.2 u) = (fun u => Kconst q.1 q.2.1 u) := by
    have hsw : MeasurePreserving (Prod.map id Prod.swap)
        (μX.prod (μY.prod μY)) (μX.prod (μY.prod μY)) :=
      (MeasurePreserving.id μX).prod Measure.measurePreserving_swap
    have hgood_xy : ∀ᵐ x ∂μX, ∀ᵐ y ∂μY,
        (∀ r u, dpsi1 M Δ σ t k h d x y r u = dpsi1 M Δ σ t k h d x₀ y₀ r u) ∧
        (∀ r u, dw1 M Δ σ t k h d x y r u = dw1 M Δ σ t k h d x₀ y₀ r u) :=
      Measure.ae_ae_of_ae_prod (hdpsi_eq0.and hdw_eq0)
    have h1 : ∀ᵐ q ∂(μX.prod (μY.prod μY)),
        (∀ r u, dpsi1 M Δ σ t k h d q.1 q.2.1 r u = dpsi1 M Δ σ t k h d x₀ y₀ r u) ∧
        (∀ r u, dw1 M Δ σ t k h d q.1 q.2.1 r u = dw1 M Δ σ t k h d x₀ y₀ r u) :=
      (measurePreserving_prodAssoc μX μY μY).symm.quasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_fst.ae (hdpsi_eq0.and hdw_eq0))
    have h2 := hsw.quasiMeasurePreserving.ae h1
    have h3 : ∀ᵐ q ∂(μX.prod (μY.prod μY)),
        ∀ᵐ y ∂μY, ∀ r u, dw1 M Δ σ t k h d q.1 y r u = dw1 M Δ σ t k h d x₀ y₀ r u :=
      Measure.quasiMeasurePreserving_fst.ae (hgood_xy.mono fun _ hx => hx.mono fun _ hy => hy.2)
    have hmem_gd : ∀ᵐ q ∂(μX.prod (μY.prod μY)), q.2.1 ∈ Ioo c_y d_y ∧ q.2.2 ∈ Ioo c_y d_y :=
      Measure.quasiMeasurePreserving_snd.ae
        ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
         (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)))
    filter_upwards [hE2_all, hsw.quasiMeasurePreserving.ae hE2_all, h1, h2, h3, hmem_gd] with
      ⟨x, γ, δ⟩ hE2_f hE2_b ⟨hγ_p, hγ_w⟩ ⟨hδ_p, hδ_w⟩ hy_ae ⟨hγ_cd, hδ_cd⟩
    have hstep : ∀ {γ' δ' : ℝ}, γ' ∈ Ioo c_y d_y → δ' ∈ Ioo c_y d_y → γ' < δ' →
        (∀ r u, dpsi1 M Δ σ t k h d x γ' r u = dpsi1 M Δ σ t k h d x₀ y₀ r u) →
        (∀ r u, dw1 M Δ σ t k h d x γ' r u = dw1 M Δ σ t k h d x₀ y₀ r u) →
        (∀ r u, dpsi1 M Δ σ t k h d x δ' r u = dpsi1 M Δ σ t k h d x₀ y₀ r u) →
        (∀ r u, dw1 M Δ σ t k h d x δ' r u = dw1 M Δ σ t k h d x₀ y₀ r u) →
        (∀ z0 u, Sval M Δ σ t k h d x δ' z0 u - Sval M Δ σ t k h d x γ' z0 u =
          ∫ y in γ'..δ', dw1 M Δ σ t k h d x y (y + z0) u) →
        ∀ u, Kconst x δ' u = Kconst x γ' u := by
      intro γ' δ' hγ' hδ' hlt hγp hγw hδp hδw hE2 u
      have hIoc_sub : Ioc γ' δ' ⊆ Ioo c_y d_y := fun y hy => ⟨lt_trans hγ'.1 hy.1, lt_of_le_of_lt hy.2 hδ'.2⟩
      have hE2_0 := hE2 0 u
      dsimp only [Sval] at hE2_0
      simp only [add_zero] at hE2_0
      have hint_eq : (∫ y in γ'..δ', dw1 M Δ σ t k h d x y y u) =
          w1 M Δ σ t k h d x₀ y₀ δ' u - w1 M Δ σ t k h d x₀ y₀ γ' u := by
        rw [intervalIntegral.integral_of_le hlt.le]
        have hcongr : (∫ y in Ioc γ' δ', dw1 M Δ σ t k h d x y y u) =
            ∫ y in Ioc γ' δ', dw1 M Δ σ t k h d x₀ y₀ y u := by
          refine integral_congr_ae ?_
          have hys : ∀ᵐ y ∂(volume.restrict (Ioc γ' δ')),
              ∀ r u', dw1 M Δ σ t k h d x y r u' = dw1 M Δ σ t k h d x₀ y₀ r u' :=
            ae_mono (Measure.restrict_mono hIoc_sub le_rfl) hy_ae
          filter_upwards [hys] with y hy; exact hy y u
        rw [hcongr, ← intervalIntegral.integral_of_le hlt.le]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ => (smooth_w1 M hΔ0 hΔ1 hσ t k h d x₀ y₀ u).1 y) ?_
        exact (continuous_iff_continuousAt.mpr fun y =>
          ((smooth_w1 M hΔ0 hΔ1 hσ t k h d x₀ y₀ u).2.1 y).continuousAt).intervalIntegrable _ _
      have h1 := hdecomp_psi x δ' hδp x u; have h2 := hdecomp_w x δ' hδw δ' u
      have h3 := hdecomp_psi x γ' hγp x u; have h4 := hdecomp_w x γ' hγw γ' u
      dsimp only [Kconst]; linarith
    funext u
    rcases lt_trichotomy γ δ with hlt | heq | hgt
    · exact hstep hγ_cd hδ_cd hlt hγ_p hγ_w hδ_p hδ_w (hE2_f hlt) u
    · rw [heq]
    · exact (hstep hδ_cd hγ_cd hgt hδ_p hδ_w hγ_p hγ_w (hE2_b hgt) u).symm
  have hre1 : MeasurePreserving (fun q : ℝ × ℝ × ℝ => (q.2.2, (q.1, q.2.1)))
      (μX.prod (μX.prod μY)) (μY.prod (μX.prod μX)) := by
    have heq : (fun q : ℝ × ℝ × ℝ => (q.2.2, (q.1, q.2.1))) =
        Prod.swap ∘ (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm := by
      funext ⟨α, β, y⟩; rfl
    rw [heq]
    exact Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc μX μX μY).symm
  rcases (Measure.ae_ae_of_ae_prod (hre1.quasiMeasurePreserving.ae hK_hor_pair)).exists with ⟨x₁, hx₁⟩
  have hre2 : MeasurePreserving (fun q : ℝ × ℝ × ℝ => (q.2.1, (q.1, q.2.2)))
      (μY.prod (μX.prod μY)) (μX.prod (μY.prod μY)) := by
    have heq : (fun q : ℝ × ℝ × ℝ => (q.2.1, (q.1, q.2.2))) =
        (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ) ∘
        (Prod.map Prod.swap id) ∘ (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm := by
      funext ⟨γ, x, δ⟩; rfl
    rw [heq]
    exact (measurePreserving_prodAssoc μX μY μY).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp
        (measurePreserving_prodAssoc μY μX μY).symm)
  rcases (Measure.ae_ae_of_ae_prod (hre2.quasiMeasurePreserving.ae hK_ver_pair)).exists with ⟨y₁, hy₁⟩
  obtain ⟨K_val, hK_val⟩ := ae_const_on_box_of_indep hab
    (fun p : ℝ × ℝ => fun u => Kconst p.1 p.2 u)
    (fun y => fun u => Kconst x₁ y u)
    (fun x => fun u => Kconst x y₁ u)
    (by rw [hprod_box]; exact hx₁)
    (by rw [hprod_box]; exact hy₁)
  refine ⟨fun ru => K_val ru.2.2 + psi1 M Δ σ t k h d x₀ y₀ ru.1 ru.2.2 +
      w1 M Δ σ t k h d x₀ y₀ ru.2.1 ru.2.2, ?_⟩
  rw [hprod_box] at hK_val ⊢
  filter_upwards [hK_val, hdpsi_eq0, hdw_eq0] with p hKp hpp hpw
  funext ⟨r1, r2, u⟩
  have h1 := hdecomp_psi p.1 p.2 hpp r1 u
  have h2 := hdecomp_w p.1 p.2 hpw r2 u
  have hK := congr_fun hKp u
  dsimp only [Kconst] at hK
  linarith

end

end FrontierRL.StrategicBandits525

end Stage5B_BoxConst

-- ============================================================================
-- Stage5C_Induction
-- ============================================================================

section Stage5C_Induction

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Metric

namespace FrontierRL.StrategicBandits525

noncomputable section

-- ============================================================================
-- Section 5C.1: Step A — GoodFut, (Rep), and Fubini IC Extraction
-- ============================================================================

private lemma measurable_comp_eq_5c {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {g : β → γ} {f : α → β} {h : α → γ}
    (hg : Measurable g) (hf : Measurable f) (heq : ∀ x, g (f x) = h x) :
    Measurable h := by
  have : h = g ∘ f := funext fun x => (heq x).symm
  rw [this]; exact hg.comp hf

private lemma measurable_finCons {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {k : ℕ}
    {a : α → β} {w : α → Fin k → β} (ha : Measurable a) (hw : Measurable w) :
    Measurable (fun x : α => (Fin.cons (a x) (w x) : Fin (k + 1) → β)) :=
  measurable_pi_lambda (fun x => (Fin.cons (a x) (w x) : Fin (k + 1) → β)) fun j : Fin (k + 1) =>
    Fin.cases (motive := fun j => Measurable (fun x => (Fin.cons (a x) (w x) : Fin (k + 1) → β) j))
      (by simpa only [Fin.cons_zero] using ha)
      (fun i => by simpa only [Fin.cons_succ] using (measurable_pi_apply i).comp hw) j

private lemma measurableSet_imp_5c {α : Type*} [MeasurableSpace α] {P Q : α → Prop}
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  have heq : {x | P x → Q x} = {x | P x}ᶜ ∪ {x | Q x} := by
    ext x; simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [heq]; exact hP.compl.union hQ

lemma ae_shift_qpConvGauss_of_ae_volume {ν σ : ℝ} (qp : QParam ν) (μ : ℝ)
    {P : ℝ → Prop} (hP : ∀ᵐ rt ∂volume, P rt) :
    ∀ᵐ ξ ∂(qpConvGauss qp σ), P (μ + ξ) := by
  have hshift : ∀ᵐ ξ ∂volume, P (μ + ξ) :=
    (measurePreserving_add_left volume μ).quasiMeasurePreserving.ae hP
  rw [qpConvGauss]
  exact withDensity_absolutelyContinuous volume _ hshift

def GoodFut (M : Mechanism) (Δ ν : ℝ) (t k : ℕ) (h : History t) :
    Set ((ℝ × ℝ) × (Fin k → ℝ × ℝ)) :=
  {p | ∀ b : Bool, ∀ᵐ rt ∂volume, (extHist h p.1 b rt, p.2) ∈ GoodSet M Δ ν (t + 1) k}

lemma condUtil_eq_rep (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (hpi : 0 < piWeight M t h)
    {p : (ℝ × ℝ) × (Fin k → ℝ × ℝ)} (hp : p ∈ GoodFut M Δ ν t k h)
    {d c : Fin k → ℝ} (hdc : ∀ j, Phi k d c j ∈ RSet Δ) (μ ν_ : ℝ) (qp : QParam ν) :
    condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons p.1 p.2)
        (Fin.cons (μ, ν_) (Phi k d c)) =
      M.p t h p.1.1 p.1.2 +
      F_qp M Δ ν t k h d c qp p.1.1 p.1.2 μ +
      W_qp M Δ ν t k h d c qp p.1.1 p.1.2 ν_ := by
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  set P := qpConvGauss qp σ
  haveI := isProbabilityMeasure_qpConvGauss hσ qp
  haveI : IsProbabilityMeasure (gaussMeasure σ) := by unfold gaussMeasure; infer_instance
  simp only [condUtil, Fin.cons_zero, Fin.cons_succ]
  set q := M.p t h p.1.1 p.1.2
  have hq0 : 0 ≤ q := M.p_nonneg t h p.1.1 p.1.2
  have hq1 : q ≤ 1 := M.p_le_one t h p.1.1 p.1.2
  have hbr1 : q * ∫ ξ, condUtil M P (t + 1) k (extHist h p.1 true (μ + ξ)) p.2 (Phi k d c) ∂P =
      F_qp M Δ ν t k h d c qp p.1.1 p.1.2 μ := by
    by_cases hq_zero : q = 0
    · rw [hq_zero, zero_mul]
      symm
      have hpsi0 : ∀ (r : ℝ) (u : Fin k → ℝ), psi1 M Δ σ t k h d p.1.1 p.1.2 r u = 0 := fun r u => by
        simp only [psi1, gaussConv0, K1, q] at hq_zero ⊢
        simp [hq_zero]
      dsimp only [F_qp]
      have hfun : (fun z : Fin (k + 1) → ℝ =>
          psi1 M Δ (ν / 2) t k h d p.1.1 p.1.2 (μ + z 0) (fun i => z i.succ + c i)) =
          fun _ => 0 := funext fun z => hpsi0 _ _
      rw [hfun, qpExp_const]
    · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
      have hae : ∀ᵐ ξ ∂P, condUtil M P (t + 1) k (extHist h p.1 true (μ + ξ)) p.2 (Phi k d c) =
          barU1 M Δ P (t + 1) k (extHist h p.1 true (μ + ξ)) (Phi k d c) := by
        filter_upwards [ae_shift_qpConvGauss_of_ae_volume (σ := σ) qp μ (hp true)] with ξ hξ
        have hpi' : 0 < piWeight M (t + 1) (extHist h p.1 true (μ + ξ)) := by
          rw [piWeight_extHist]; simp only [↓reduceIte]; exact mul_pos hpi hq_pos
        exact hξ hpi' qp (Phi k d c) hdc
      rw [integral_congr_ae hae]
      have hint_sh : ∀ a : ℝ, Integrable (fun Z =>
          barU1 M Δ P (t + 1) k (extHist h p.1 true (μ + (a + Z))) (Phi k d c)) (gaussMeasure σ) :=
        fun a => integrable_of_bounded (B := (k : ℝ))
          ((measurable_barU1 M hΔ0 hΔ1 P (t + 1) k).comp
            ((measurable_extHist.comp ((measurable_const (a := h)).prodMk
              ((measurable_const (a := p.1)).prodMk ((measurable_const (a := true)).prodMk
                ((measurable_const (a := μ)).add ((measurable_const (a := a)).add measurable_id)))))).prodMk
              (measurable_const (a := Phi k d c))))
          (fun Z => by
            rw [abs_of_nonneg (barU1_nonneg M Δ P (t + 1) k _ _)]
            exact barU1_le M hΔ0 hΔ1 P (t + 1) k _ _)
      rw [integral_qpConvGauss hσ qp _ hint_sh, ← qpExp1_const_mul]
      dsimp only [F_qp, qpExp, P]
      congr 1; funext z0
      have hbar_rw : (fun Z => barU1 M Δ (qpConvGauss qp σ) (t + 1) k
            (extHist h p.1 true (μ + (z0 + Z))) (Phi k d c)) =
          fun Z => qpExp qp k (fun z' => barU1 M Δ (gaussMeasure σ) (t + 1) k
            (extHist h p.1 true (μ + (z0 + Z))) (Phi k d (fun j => c j + z' j))) :=
        funext fun Z => barU1_qpConvGauss_eq_qpExp M hΔ0 hΔ1 hσ qp (t + 1) k _ d c
      rw [hbar_rw]
      have hint_g : ∀ z' : Fin k → ℝ, Integrable (fun Z =>
          barU1 M Δ (gaussMeasure σ) (t + 1) k (extHist h p.1 true (μ + (z0 + Z)))
            (Phi k d (fun j => c j + z' j))) (gaussMeasure σ) := fun z' =>
        integrable_of_bounded (B := (k : ℝ))
          ((measurable_barU1 M hΔ0 hΔ1 (gaussMeasure σ) (t + 1) k).comp
            ((measurable_extHist.comp ((measurable_const (a := h)).prodMk
              ((measurable_const (a := p.1)).prodMk ((measurable_const (a := true)).prodMk
                ((measurable_const (a := μ)).add ((measurable_const (a := z0)).add measurable_id)))))).prodMk
              (measurable_const (a := Phi k d (fun j => c j + z' j)))))
          (fun Z => by
            rw [abs_of_nonneg (barU1_nonneg M Δ (gaussMeasure σ) (t + 1) k _ _)]
            exact barU1_le M hΔ0 hΔ1 (gaussMeasure σ) (t + 1) k _ _)
      rw [integral_qpExp_comm qp k _ hint_g, ← qpExp_const_mul]
      congr 1; funext z'
      rw [← integral_const_mul]
      have hshift_eq : (fun Z => q * barU1 M Δ (gaussMeasure σ) (t + 1) k
            (extHist h p.1 true (μ + (z0 + Z))) (Phi k d (fun j => c j + z' j))) =
          fun Z => K1 M Δ σ t k h d p.1.1 p.1.2 (fun j => z' j + c j) ((μ + z0) + Z) := by
        funext Z
        have hadd : μ + (z0 + Z) = (μ + z0) + Z := by ring
        have hc_comm : (fun j : Fin k => c j + z' j) = fun j => z' j + c j := funext fun j => add_comm _ _
        simp only [K1, q, hadd, hc_comm]
      rw [hshift_eq, integral_gaussMeasure_shift hσ (μ + z0) _]
      simp only [psi1, gaussConv0, Fin.cons_zero, Fin.cons_succ]
      refine integral_congr_ae (Eventually.of_forall fun rt => ?_)
      dsimp only
      have hev : gaussPDF σ (rt - (μ + z0)) = gaussPDF σ ((μ + z0) - rt) := by
        rw [← gaussPDF_even, neg_sub]
      rw [hev]; ring
  have hbr2 : (1 - q) * ∫ ξ, condUtil M P (t + 1) k (extHist h p.1 false (ν_ + ξ)) p.2 (Phi k d c) ∂P =
      W_qp M Δ ν t k h d c qp p.1.1 p.1.2 ν_ := by
    by_cases h1q_zero : 1 - q = 0
    · rw [h1q_zero, zero_mul]
      symm
      have hw0 : ∀ (r : ℝ) (u : Fin k → ℝ), w1 M Δ σ t k h d p.1.1 p.1.2 r u = 0 := fun r u => by
        simp only [w1, gaussConv0, K2, q] at h1q_zero ⊢
        simp [h1q_zero]
      dsimp only [W_qp]
      have hfun : (fun z : Fin (k + 1) → ℝ =>
          w1 M Δ (ν / 2) t k h d p.1.1 p.1.2 (ν_ + z 0) (fun i => z i.succ + c i)) =
          fun _ => 0 := funext fun z => hw0 _ _
      rw [hfun, qpExp_const]
    · have h1q_pos : 0 < 1 - q := lt_of_le_of_ne (by linarith) (Ne.symm h1q_zero)
      have hae : ∀ᵐ ξ ∂P, condUtil M P (t + 1) k (extHist h p.1 false (ν_ + ξ)) p.2 (Phi k d c) =
          barU1 M Δ P (t + 1) k (extHist h p.1 false (ν_ + ξ)) (Phi k d c) := by
        filter_upwards [ae_shift_qpConvGauss_of_ae_volume (σ := σ) qp ν_ (hp false)] with ξ hξ
        have hpi' : 0 < piWeight M (t + 1) (extHist h p.1 false (ν_ + ξ)) := by
          rw [piWeight_extHist]; simp only [Bool.false_eq_true, ↓reduceIte]; exact mul_pos hpi h1q_pos
        exact hξ hpi' qp (Phi k d c) hdc
      rw [integral_congr_ae hae]
      have hint_sh : ∀ a : ℝ, Integrable (fun Z =>
          barU1 M Δ P (t + 1) k (extHist h p.1 false (ν_ + (a + Z))) (Phi k d c)) (gaussMeasure σ) :=
        fun a => integrable_of_bounded (B := (k : ℝ))
          ((measurable_barU1 M hΔ0 hΔ1 P (t + 1) k).comp
            ((measurable_extHist.comp ((measurable_const (a := h)).prodMk
              ((measurable_const (a := p.1)).prodMk ((measurable_const (a := false)).prodMk
                ((measurable_const (a := ν_)).add ((measurable_const (a := a)).add measurable_id)))))).prodMk
              (measurable_const (a := Phi k d c))))
          (fun Z => by
            rw [abs_of_nonneg (barU1_nonneg M Δ P (t + 1) k _ _)]
            exact barU1_le M hΔ0 hΔ1 P (t + 1) k _ _)
      rw [integral_qpConvGauss hσ qp _ hint_sh, ← qpExp1_const_mul]
      dsimp only [W_qp, qpExp, P]
      congr 1; funext z0
      have hbar_rw : (fun Z => barU1 M Δ (qpConvGauss qp σ) (t + 1) k
            (extHist h p.1 false (ν_ + (z0 + Z))) (Phi k d c)) =
          fun Z => qpExp qp k (fun z' => barU1 M Δ (gaussMeasure σ) (t + 1) k
            (extHist h p.1 false (ν_ + (z0 + Z))) (Phi k d (fun j => c j + z' j))) :=
        funext fun Z => barU1_qpConvGauss_eq_qpExp M hΔ0 hΔ1 hσ qp (t + 1) k _ d c
      rw [hbar_rw]
      have hint_g : ∀ z' : Fin k → ℝ, Integrable (fun Z =>
          barU1 M Δ (gaussMeasure σ) (t + 1) k (extHist h p.1 false (ν_ + (z0 + Z)))
            (Phi k d (fun j => c j + z' j))) (gaussMeasure σ) := fun z' =>
        integrable_of_bounded (B := (k : ℝ))
          ((measurable_barU1 M hΔ0 hΔ1 (gaussMeasure σ) (t + 1) k).comp
            ((measurable_extHist.comp ((measurable_const (a := h)).prodMk
              ((measurable_const (a := p.1)).prodMk ((measurable_const (a := false)).prodMk
                ((measurable_const (a := ν_)).add ((measurable_const (a := z0)).add measurable_id)))))).prodMk
              (measurable_const (a := Phi k d (fun j => c j + z' j)))))
          (fun Z => by
            rw [abs_of_nonneg (barU1_nonneg M Δ (gaussMeasure σ) (t + 1) k _ _)]
            exact barU1_le M hΔ0 hΔ1 (gaussMeasure σ) (t + 1) k _ _)
      rw [integral_qpExp_comm qp k _ hint_g, ← qpExp_const_mul]
      congr 1; funext z'
      rw [← integral_const_mul]
      have hshift_eq : (fun Z => (1 - q) * barU1 M Δ (gaussMeasure σ) (t + 1) k
            (extHist h p.1 false (ν_ + (z0 + Z))) (Phi k d (fun j => c j + z' j))) =
          fun Z => K2 M Δ σ t k h d p.1.1 p.1.2 (fun j => z' j + c j) ((ν_ + z0) + Z) := by
        funext Z
        have hadd : ν_ + (z0 + Z) = (ν_ + z0) + Z := by ring
        have hc_comm : (fun j : Fin k => c j + z' j) = fun j => z' j + c j := funext fun j => add_comm _ _
        simp only [K2, q, hadd, hc_comm]
      rw [hshift_eq, integral_gaussMeasure_shift hσ (ν_ + z0) _]
      simp only [w1, gaussConv0, Fin.cons_zero, Fin.cons_succ]
      refine integral_congr_ae (Eventually.of_forall fun rt => ?_)
      dsimp only
      have hev : gaussPDF σ (rt - (ν_ + z0)) = gaussPDF σ ((ν_ + z0) - rt) := by
        rw [← gaussPDF_even, neg_sub]
      rw [hev]; ring
  linarith [hbr1, hbr2]

lemma goodFut_ae_of_IH (M : Mechanism) {Δ ν : ℝ} {t k : ℕ}
    (hIH : IH M Δ ν (t + 1) k) :
    ∀ᵐ h ∂(histMeasure Δ t),
      ∀ᵐ p ∂((volume.restrict (RSet Δ)).prod (Measure.pi fun _ : Fin k => volume.restrict (RSet Δ))),
        p ∈ GoodFut M Δ ν t k h := by
  set μH := histMeasure Δ t
  set μR := volume.restrict (RSet Δ)
  set μW := Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)
  have hmp1 := (measurePreserving_extHist Δ t).prod (MeasurePreserving.id μW)
  have hae1 : ∀ᵐ z ∂((μH.prod (μR.prod ((Measure.count : Measure Bool).prod volume))).prod μW),
      (extHist z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2, z.2) ∈ GoodSet M Δ ν (t + 1) k :=
    hmp1.quasiMeasurePreserving.ae hIH
  let re : (History t × (ℝ × ℝ) × (Fin k → ℝ × ℝ)) × Bool × ℝ →
      (History t × (ℝ × ℝ) × Bool × ℝ) × (Fin k → ℝ × ℝ) :=
    fun q => ((q.1.1, (q.1.2.1, q.2)), q.1.2.2)
  have hmp_re : MeasurePreserving re
      ((μH.prod (μR.prod μW)).prod ((Measure.count : Measure Bool).prod volume))
      ((μH.prod (μR.prod ((Measure.count : Measure Bool).prod volume))).prod μW) := by
    let e1 := measurePreserving_prodAssoc μH μR μW
    let e2 := measurePreserving_prodAssoc (μH.prod μR) μW ((Measure.count : Measure Bool).prod (volume : Measure ℝ))
    let e3 := (MeasurePreserving.id (μH.prod μR)).prod
      (Measure.measurePreserving_swap (μ := μW) (ν := (Measure.count : Measure Bool).prod (volume : Measure ℝ)))
    let e4 := (measurePreserving_prodAssoc (μH.prod μR) ((Measure.count : Measure Bool).prod (volume : Measure ℝ)) μW).symm
    let e5 := (measurePreserving_prodAssoc μH μR ((Measure.count : Measure Bool).prod (volume : Measure ℝ))).prod
      (MeasurePreserving.id μW)
    have hcomp : re = (fun a => ((a.1.1.1, (a.1.1.2, a.1.2)), a.2)) ∘
        (fun a => ((a.1, a.2.1), a.2.2)) ∘
        (Prod.map id Prod.swap) ∘
        (fun a => (a.1.1, (a.1.2, a.2))) ∘
        (Prod.map (fun a => ((a.1, a.2.1), a.2.2)) id) := by
      funext ⟨⟨h, xy, w⟩, b, rt⟩; rfl
    rw [hcomp]
    exact e5.comp (e4.comp (e3.comp (e2.comp (e1.symm.prod (MeasurePreserving.id _)))))
  have hae2 := Measure.ae_ae_of_ae_prod (hmp_re.quasiMeasurePreserving.ae hae1)
  filter_upwards [Measure.ae_ae_of_ae_prod hae2] with h hh
  filter_upwards [hh] with p hp b
  have hb := Measure.ae_ae_of_ae_prod hp
  have hcount : ∀ᵐ x ∂(Measure.count : Measure Bool),
      ∀ᵐ rt ∂volume, (extHist h p.1 x rt, p.2) ∈ GoodSet M Δ ν (t + 1) k := hb
  rw [ae_iff] at hcount
  by_contra hnot
  have hmem : b ∈ {x : Bool | ¬∀ᵐ rt ∂volume, (extHist h p.1 x rt, p.2) ∈ GoodSet M Δ ν (t + 1) k} := hnot
  have hpos : (0 : ℝ≥0∞) < Measure.count {x : Bool | ¬∀ᵐ rt ∂volume, (extHist h p.1 x rt, p.2) ∈ GoodSet M Δ ν (t + 1) k} := by
    have hle : Measure.count ({b} : Set Bool) ≤
        Measure.count {x : Bool | ¬∀ᵐ rt ∂volume, (extHist h p.1 x rt, p.2) ∈ GoodSet M Δ ν (t + 1) k} :=
      measure_mono (singleton_subset_iff.mpr hmem)
    rw [Measure.count_singleton] at hle
    exact lt_of_lt_of_le zero_lt_one hle
  exact hpos.ne' hcount

-- Helper: extract Arm 1 IC at round t for a given `qp`
private lemma extract_ic1_step (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hν : 0 < ν)
    {t k : ℕ} (hNE : IsTruthfulNE M Δ ν (t + (k + 1))) (qp : QParam ν) :
    ∀ᵐ h ∂(histMeasure Δ t), 0 < piWeight M t h →
      ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod
          ((Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)).prod
            (volume.restrict (Ioo (-1 : ℝ) 1)))),
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons (q.2.2, q.1.2) q.2.1)
          (Fin.cons q.1 q.2.1) ≤
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons q.1 q.2.1)
          (Fin.cons q.1 q.2.1) := by
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  set P := qpConvGauss qp σ
  have hP_sg : IsSubGaussian ν P := qpConvGauss_isSubGaussian hν qp
  haveI := isProbabilityMeasure_qpConvGauss hσ qp
  have hP_eq : P = volume.withDensity (fun r => ENNReal.ofReal (qpDensity qp σ r)) := rfl
  set μQ := (volume.restrict (RSet Δ)).prod
    ((Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1)))
  have hm_cu := measurable_condUtil M P (k + 1) t
  have hswap_meas : MeasurableSet {p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t |
      0 < piWeight M t p.2 →
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.2.2, p.1.1.2) p.1.2.1) (Fin.cons p.1.1 p.1.2.1) ≤
        condUtil M P t (k + 1) p.2 (Fin.cons p.1.1 p.1.2.1) (Fin.cons p.1.1 p.1.2.1)} := by
    have hp1 : Measurable (fun p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t => p.1.1) :=
      measurable_fst.comp measurable_fst
    have hp_w : Measurable (fun p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t => p.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hp_x' : Measurable (fun p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t => p.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    have hp_dev := measurable_finCons (hp_x'.prodMk (measurable_snd.comp hp1)) hp_w
    have hp_tr := measurable_finCons hp1 hp_w
    have hm1 : Measurable (fun p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t => piWeight M t p.2) :=
      (measurable_piWeight M t).comp measurable_snd
    have hm2 : Measurable (fun p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t =>
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.2.2, p.1.1.2) p.1.2.1) (Fin.cons p.1.1 p.1.2.1)) :=
      measurable_comp_eq_5c hm_cu (measurable_snd.prodMk (hp_dev.prodMk hp_tr)) (fun _ => rfl)
    have hm3 : Measurable (fun p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t =>
        condUtil M P t (k + 1) p.2 (Fin.cons p.1.1 p.1.2.1) (Fin.cons p.1.1 p.1.2.1)) :=
      measurable_comp_eq_5c hm_cu (measurable_snd.prodMk (hp_tr.prodMk hp_tr)) (fun _ => rfl)
    exact measurableSet_imp_5c (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm1)
      (measurableSet_le hm2 hm3)
  have hpi_pref : (Measure.pi fun _ : Fin t => volume.restrict (RSet Δ)) =
      (volume : Measure (Fin t → ℝ × ℝ)).restrict (Set.univ.pi fun _ : Fin t => RSet Δ) :=
    (Measure.restrict_pi_pi _ _).symm
  have hpi_w : (Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)) =
      (volume : Measure (Fin k → ℝ × ℝ)).restrict (Set.univ.pi fun _ : Fin k => RSet Δ) :=
    (Measure.restrict_pi_pi _ _).symm
  have hs : ∀ᵐ p ∂(μQ.prod (histMeasure Δ t)),
      0 < piWeight M t p.2 →
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.2.2, p.1.1.2) p.1.2.1) (Fin.cons p.1.1 p.1.2.1) ≤
        condUtil M P t (k + 1) p.2 (Fin.cons p.1.1 p.1.2.1) (Fin.cons p.1.1 p.1.2.1) := by
    rw [Measure.ae_prod_iff_ae_ae hswap_meas]
    have hq1 : ∀ᵐ q ∂μQ, q.1 ∈ RSet Δ :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_RSet Δ))
    have hW_ae : ∀ᵐ w ∂(Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)), ∀ j, w j ∈ RSet Δ := by
      rw [hpi_w]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_RSet Δ)]
        with w hw j; exact hw j trivial
    have hq2 : ∀ᵐ q ∂μQ, (∀ j, q.2.1 j ∈ RSet Δ) ∧ q.2.2 ∈ Ioo (-1 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae
        ((Measure.quasiMeasurePreserving_fst.ae hW_ae).and
         (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)))
    filter_upwards [hq1, hq2] with q hqR ⟨hqW, hqx'⟩
    refine (Measure.ae_prod_iff_ae_ae (hswap_meas.preimage (measurable_prodMk_left (x := q)))).mpr ?_
    rw [hpi_pref, ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_RSet Δ)]
    refine Eventually.of_forall fun pref hpref => ?_
    let suf : Fin (k + 1) → ℝ × ℝ := Fin.cons q.1 q.2.1
    have hsuf : ∀ s : Fin (k + 1), AdmissiblePair Δ (suf s).1 (suf s).2 := fun s =>
      Fin.cases (motive := fun s => AdmissiblePair Δ (suf s).1 (suf s).2)
        (by simpa only [suf, Fin.cons_zero] using RSet_subset_admissible hΔ0 hqR)
        (fun j => by simpa only [suf, Fin.cons_succ] using RSet_subset_admissible hΔ0 (hqW j)) s
    have hcond := cond_IC1_ae M (k := k) hNE hP_sg (measurable_qpDensity qp σ) (qpDensity_pos hσ qp)
      (integrable_qpDensity qp σ) (integral_qpDensity hσ qp) hP_eq
      pref (fun s => RSet_subset_admissible hΔ0 (hpref s trivial))
      suf hsuf q.2.2 (Ioo_subset_Icc_self hqx')
    filter_upwards [hcond] with ph hph hpi
    simpa only [suf, Fin.cons_zero, Fin.cons_succ] using hph hpi
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs)]
    with h hh hpi
  filter_upwards [hh] with q hq
  exact hq hpi

-- Helper: extract Arm 2 IC at round t for a given `qp`
private lemma extract_ic2_step (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hν : 0 < ν)
    {t k : ℕ} (hNE : IsTruthfulNE M Δ ν (t + (k + 1))) (qp : QParam ν) :
    ∀ᵐ h ∂(histMeasure Δ t), 0 < piWeight M t h →
      ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod
          ((Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)).prod
            (volume.restrict (Ioo (-1 : ℝ) 1)))),
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons q.1 q.2.1)
          (Fin.cons q.1 q.2.1) ≤
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons (q.1.1, q.2.2) q.2.1)
          (Fin.cons q.1 q.2.1) := by
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  set P := qpConvGauss qp σ
  have hP_sg : IsSubGaussian ν P := qpConvGauss_isSubGaussian hν qp
  haveI := isProbabilityMeasure_qpConvGauss hσ qp
  have hP_eq : P = volume.withDensity (fun r => ENNReal.ofReal (qpDensity qp σ r)) := rfl
  set μQ := (volume.restrict (RSet Δ)).prod
    ((Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1)))
  have hm_cu := measurable_condUtil M P (k + 1) t
  have hswap_meas : MeasurableSet {p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t |
      0 < piWeight M t p.2 →
        condUtil M P t (k + 1) p.2 (Fin.cons p.1.1 p.1.2.1) (Fin.cons p.1.1 p.1.2.1) ≤
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.1.1, p.1.2.2) p.1.2.1) (Fin.cons p.1.1 p.1.2.1)} := by
    have hp1 : Measurable (fun p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t => p.1.1) :=
      measurable_fst.comp measurable_fst
    have hp_w : Measurable (fun p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t => p.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hp_y' : Measurable (fun p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t => p.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    have hp_dev := measurable_finCons ((measurable_fst.comp hp1).prodMk hp_y') hp_w
    have hp_tr := measurable_finCons hp1 hp_w
    have hm1 : Measurable (fun p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t => piWeight M t p.2) :=
      (measurable_piWeight M t).comp measurable_snd
    have hm2 : Measurable (fun p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t =>
        condUtil M P t (k + 1) p.2 (Fin.cons p.1.1 p.1.2.1) (Fin.cons p.1.1 p.1.2.1)) :=
      measurable_comp_eq_5c hm_cu (measurable_snd.prodMk (hp_tr.prodMk hp_tr)) (fun _ => rfl)
    have hm3 : Measurable (fun p : ((ℝ × ℝ) × (Fin k → ℝ × ℝ) × ℝ) × History t =>
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.1.1, p.1.2.2) p.1.2.1) (Fin.cons p.1.1 p.1.2.1)) :=
      measurable_comp_eq_5c hm_cu (measurable_snd.prodMk (hp_dev.prodMk hp_tr)) (fun _ => rfl)
    exact measurableSet_imp_5c (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm1)
      (measurableSet_le hm2 hm3)
  have hpi_pref : (Measure.pi fun _ : Fin t => volume.restrict (RSet Δ)) =
      (volume : Measure (Fin t → ℝ × ℝ)).restrict (Set.univ.pi fun _ : Fin t => RSet Δ) :=
    (Measure.restrict_pi_pi _ _).symm
  have hpi_w : (Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)) =
      (volume : Measure (Fin k → ℝ × ℝ)).restrict (Set.univ.pi fun _ : Fin k => RSet Δ) :=
    (Measure.restrict_pi_pi _ _).symm
  have hs : ∀ᵐ p ∂(μQ.prod (histMeasure Δ t)),
      0 < piWeight M t p.2 →
        condUtil M P t (k + 1) p.2 (Fin.cons p.1.1 p.1.2.1) (Fin.cons p.1.1 p.1.2.1) ≤
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.1.1, p.1.2.2) p.1.2.1) (Fin.cons p.1.1 p.1.2.1) := by
    rw [Measure.ae_prod_iff_ae_ae hswap_meas]
    have hq1 : ∀ᵐ q ∂μQ, q.1 ∈ RSet Δ :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_RSet Δ))
    have hW_ae : ∀ᵐ w ∂(Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)), ∀ j, w j ∈ RSet Δ := by
      rw [hpi_w]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_RSet Δ)]
        with w hw j; exact hw j trivial
    have hq2 : ∀ᵐ q ∂μQ, (∀ j, q.2.1 j ∈ RSet Δ) ∧ q.2.2 ∈ Ioo (-1 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae
        ((Measure.quasiMeasurePreserving_fst.ae hW_ae).and
         (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)))
    filter_upwards [hq1, hq2] with q hqR ⟨hqW, hqy'⟩
    refine (Measure.ae_prod_iff_ae_ae (hswap_meas.preimage (measurable_prodMk_left (x := q)))).mpr ?_
    rw [hpi_pref, ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_RSet Δ)]
    refine Eventually.of_forall fun pref hpref => ?_
    let suf : Fin (k + 1) → ℝ × ℝ := Fin.cons q.1 q.2.1
    have hsuf : ∀ s : Fin (k + 1), AdmissiblePair Δ (suf s).1 (suf s).2 := fun s =>
      Fin.cases (motive := fun s => AdmissiblePair Δ (suf s).1 (suf s).2)
        (by simpa only [suf, Fin.cons_zero] using RSet_subset_admissible hΔ0 hqR)
        (fun j => by simpa only [suf, Fin.cons_succ] using RSet_subset_admissible hΔ0 (hqW j)) s
    have hcond := cond_IC2_ae M (k := k) hNE hP_sg (measurable_qpDensity qp σ) (qpDensity_pos hσ qp)
      (integrable_qpDensity qp σ) (integral_qpDensity hσ qp) hP_eq
      pref (fun s => RSet_subset_admissible hΔ0 (hpref s trivial))
      suf hsuf q.2.2 (Ioo_subset_Icc_self hqy')
    filter_upwards [hcond] with ph hph hpi
    simpa only [suf, Fin.cons_zero, Fin.cons_succ] using hph hpi
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs)]
    with h hh hpi
  filter_upwards [hh] with q hq
  exact hq hpi

-- Helper: extract tie IC at round t for `P = gaussMeasure (ν / 2)`
private lemma extract_tie_step (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hν : 0 < ν)
    {t k : ℕ} (hNE : IsTruthfulNE M Δ ν (t + (k + 1))) :
    ∀ᵐ h ∂(histMeasure Δ t), 0 < piWeight M t h →
      ∀ᵐ q ∂((volume.restrict (Ioo (-1 + Δ) (1 - Δ))).prod
          ((Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)).prod
            ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 1))))),
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.2.2.1, q.1) q.2.1)
          (Fin.cons (q.1, q.1) q.2.1) ≤
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.1, q.1) q.2.1)
          (Fin.cons (q.1, q.1) q.2.1) ∧
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.1, q.1) q.2.1)
          (Fin.cons (q.1, q.1) q.2.1) ≤
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.1, q.2.2.2) q.2.1)
          (Fin.cons (q.1, q.1) q.2.1) := by
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  set P := gaussMeasure σ
  have hG_sg : IsSubGaussian ν P := by
    dsimp only [P, σ]
    rw [← qpConvGauss_dirac0 hσ]
    exact qpConvGauss_isSubGaussian hν QParam.dirac0
  haveI : IsProbabilityMeasure P := by unfold P gaussMeasure; infer_instance
  have hG_eq : P = volume.withDensity (fun r => ENNReal.ofReal (gaussPDF σ r)) := by
    dsimp only [P]
    rw [gaussMeasure, gaussianReal_of_var_ne_zero _ (gaussVar_ne_zero hσ)]; rfl
  set J : Set ℝ := Ioo (-1 + Δ) (1 - Δ)
  set μQ := (volume.restrict J).prod
    ((Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)).prod
      ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 1))))
  have hm_cu := measurable_condUtil M P (k + 1) t
  have hswap_meas : MeasurableSet {p : (ℝ × (Fin k → ℝ × ℝ) × ℝ × ℝ) × History t |
      0 < piWeight M t p.2 →
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.2.2.1, p.1.1) p.1.2.1) (Fin.cons (p.1.1, p.1.1) p.1.2.1) ≤
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.1, p.1.1) p.1.2.1) (Fin.cons (p.1.1, p.1.1) p.1.2.1) ∧
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.1, p.1.1) p.1.2.1) (Fin.cons (p.1.1, p.1.1) p.1.2.1) ≤
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.1, p.1.2.2.2) p.1.2.1) (Fin.cons (p.1.1, p.1.1) p.1.2.1)} := by
    have hμ : Measurable (fun p : (ℝ × (Fin k → ℝ × ℝ) × ℝ × ℝ) × History t => p.1.1) :=
      measurable_fst.comp measurable_fst
    have hw : Measurable (fun p : (ℝ × (Fin k → ℝ × ℝ) × ℝ × ℝ) × History t => p.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hx' : Measurable (fun p : (ℝ × (Fin k → ℝ × ℝ) × ℝ × ℝ) × History t => p.1.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    have hy' : Measurable (fun p : (ℝ × (Fin k → ℝ × ℝ) × ℝ × ℝ) × History t => p.1.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    have htr := measurable_finCons (hμ.prodMk hμ) hw
    have hd1 := measurable_finCons (hx'.prodMk hμ) hw
    have hd2 := measurable_finCons (hμ.prodMk hy') hw
    have hm0 : Measurable (fun p : (ℝ × (Fin k → ℝ × ℝ) × ℝ × ℝ) × History t => piWeight M t p.2) :=
      (measurable_piWeight M t).comp measurable_snd
    have hm_tr : Measurable (fun p : (ℝ × (Fin k → ℝ × ℝ) × ℝ × ℝ) × History t =>
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.1, p.1.1) p.1.2.1) (Fin.cons (p.1.1, p.1.1) p.1.2.1)) :=
      measurable_comp_eq_5c hm_cu (measurable_snd.prodMk (htr.prodMk htr)) (fun _ => rfl)
    have hm_d1 : Measurable (fun p : (ℝ × (Fin k → ℝ × ℝ) × ℝ × ℝ) × History t =>
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.2.2.1, p.1.1) p.1.2.1) (Fin.cons (p.1.1, p.1.1) p.1.2.1)) :=
      measurable_comp_eq_5c hm_cu (measurable_snd.prodMk (hd1.prodMk htr)) (fun _ => rfl)
    have hm_d2 : Measurable (fun p : (ℝ × (Fin k → ℝ × ℝ) × ℝ × ℝ) × History t =>
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.1, p.1.2.2.2) p.1.2.1) (Fin.cons (p.1.1, p.1.1) p.1.2.1)) :=
      measurable_comp_eq_5c hm_cu (measurable_snd.prodMk (hd2.prodMk htr)) (fun _ => rfl)
    exact measurableSet_imp_5c (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm0)
      ((measurableSet_le hm_d1 hm_tr).inter (measurableSet_le hm_tr hm_d2))
  have hpi_pref : (Measure.pi fun _ : Fin t => volume.restrict (RSet Δ)) =
      (volume : Measure (Fin t → ℝ × ℝ)).restrict (Set.univ.pi fun _ : Fin t => RSet Δ) :=
    (Measure.restrict_pi_pi _ _).symm
  have hpi_w : (Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)) =
      (volume : Measure (Fin k → ℝ × ℝ)).restrict (Set.univ.pi fun _ : Fin k => RSet Δ) :=
    (Measure.restrict_pi_pi _ _).symm
  have hs : ∀ᵐ p ∂(μQ.prod (histMeasure Δ t)),
      0 < piWeight M t p.2 →
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.2.2.1, p.1.1) p.1.2.1) (Fin.cons (p.1.1, p.1.1) p.1.2.1) ≤
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.1, p.1.1) p.1.2.1) (Fin.cons (p.1.1, p.1.1) p.1.2.1) ∧
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.1, p.1.1) p.1.2.1) (Fin.cons (p.1.1, p.1.1) p.1.2.1) ≤
        condUtil M P t (k + 1) p.2 (Fin.cons (p.1.1, p.1.2.2.2) p.1.2.1) (Fin.cons (p.1.1, p.1.1) p.1.2.1) := by
    rw [Measure.ae_prod_iff_ae_ae hswap_meas]
    have hq1 : ∀ᵐ q ∂μQ, q.1 ∈ J :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (isOpen_Ioo : IsOpen J).measurableSet)
    have hW_ae : ∀ᵐ w ∂(Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)), ∀ j, w j ∈ RSet Δ := by
      rw [hpi_w]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_RSet Δ)]
        with w hw j; exact hw j trivial
    have hq2 : ∀ᵐ q ∂μQ, (∀ j, q.2.1 j ∈ RSet Δ) ∧ q.2.2.1 ∈ Ioo (-1 : ℝ) 1 ∧ q.2.2.2 ∈ Ioo (-1 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae
        ((Measure.quasiMeasurePreserving_fst.ae hW_ae).and
         (Measure.quasiMeasurePreserving_snd.ae
           ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
            (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)))))
    filter_upwards [hq1, hq2] with q hqJ ⟨hqW, hqx', hqy'⟩
    refine (Measure.ae_prod_iff_ae_ae (hswap_meas.preimage (measurable_prodMk_left (x := q)))).mpr ?_
    rw [hpi_pref, ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_RSet Δ)]
    refine Eventually.of_forall fun pref hpref => ?_
    have htie : AdmissiblePair Δ q.1 q.1 :=
      tie_admissible (show q.1 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hqJ.1], by linarith [hqJ.2]⟩)
    let suf : Fin (k + 1) → ℝ × ℝ := Fin.cons (q.1, q.1) q.2.1
    have hsuf : ∀ s : Fin (k + 1), AdmissiblePair Δ (suf s).1 (suf s).2 := fun s =>
      Fin.cases (motive := fun s => AdmissiblePair Δ (suf s).1 (suf s).2)
        (by simpa only [suf, Fin.cons_zero] using htie)
        (fun j => by simpa only [suf, Fin.cons_succ] using RSet_subset_admissible hΔ0 (hqW j)) s
    have hc1 := cond_IC1_ae M (k := k) hNE hG_sg (measurable_gaussPDF _) (gaussPDF_pos hσ)
      (integrable_gaussPDF _) (integral_gaussPDF hσ) hG_eq
      pref (fun s => RSet_subset_admissible hΔ0 (hpref s trivial))
      suf hsuf q.2.2.1 (Ioo_subset_Icc_self hqx')
    have hc2 := cond_IC2_ae M (k := k) hNE hG_sg (measurable_gaussPDF _) (gaussPDF_pos hσ)
      (integrable_gaussPDF _) (integral_gaussPDF hσ) hG_eq
      pref (fun s => RSet_subset_admissible hΔ0 (hpref s trivial))
      suf hsuf q.2.2.2 (Ioo_subset_Icc_self hqy')
    filter_upwards [hc1, hc2] with ph h1 h2 hpi
    exact ⟨by simpa only [suf, Fin.cons_zero, Fin.cons_succ] using h1 hpi,
           by simpa only [suf, Fin.cons_zero, Fin.cons_succ] using h2 hpi⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs)]
    with h hh hpi
  filter_upwards [hh] with q hq
  exact hq hpi

-- ============================================================================
-- Section 5C.2: Connectedness Patching on RPlus and RMinus + Step E Gluing
-- ============================================================================

def PhiTot (M : Mechanism) (Δ σ : ℝ) (t k : ℕ) (h : History t) (d : Fin k → ℝ)
    (x y : ℝ) (ru : ℝ × ℝ × (Fin k → ℝ)) : ℝ :=
  M.p t h x y + psi1 M Δ σ t k h d x y ru.1 ru.2.2 + w1 M Δ σ t k h d x y ru.2.1 ru.2.2

private lemma box_ic_from_slice (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (hpi : 0 < piWeight M t h)
    (d : Fin k → ℝ) (hd : ∀ j, d j ∈ DSet Δ) {a b c_y d_y : ℝ}
    (hab : a < b) (hcd : c_y < d_y) (hsub : Ioo a b ×ˢ Ioo c_y d_y ⊆ RSet Δ)
    (hGF_d : ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ xy ∂(volume.restrict (RSet Δ)), (xy, Phi k d c) ∈ GoodFut M Δ ν t k h)
    (hIC1_d : ∀ qp : QParam ν, ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons (q.2, q.1.2) (Phi k d c))
          (Fin.cons q.1 (Phi k d c)) ≤
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons q.1 (Phi k d c))
          (Fin.cons q.1 (Phi k d c)))
    (hIC2_d : ∀ qp : QParam ν, ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons q.1 (Phi k d c))
          (Fin.cons q.1 (Phi k d c)) ≤
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons (q.1.1, q.2) (Phi k d c))
          (Fin.cons q.1 (Phi k d c))) :
    ∃ val : ℝ × ℝ × (Fin k → ℝ) → ℝ,
      ∀ᵐ p ∂(volume.restrict (Ioo a b ×ˢ Ioo c_y d_y)),
        PhiTot M Δ (ν / 2) t k h d p.1 p.2 = val := by
  have hab_sub : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := fun x hx => by
    have hmem := hsub (show (x, (c_y + d_y) / 2) ∈ Ioo a b ×ˢ Ioo c_y d_y from ⟨hx, by linarith, by linarith⟩)
    rcases hmem with h1 | h1 <;> exact h1.1
  have hcd_sub : Ioo c_y d_y ⊆ Ioo (-1 : ℝ) 1 := fun y hy => by
    have hmem := hsub (show ((a + b) / 2, y) ∈ Ioo a b ×ˢ Ioo c_y d_y from ⟨⟨by linarith, by linarith⟩, hy⟩)
    rcases hmem with h1 | h1 <;> exact h1.2.1
  set μC := volume.restrict (OmegaC k d)
  set μX := volume.restrict (Ioo a b)
  set μY := volume.restrict (Ioo c_y d_y)
  have hprod_box : (volume : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo c_y d_y) = μX.prod μY := by
    rw [Measure.prod_restrict]; rfl
  have hIC1_box : ∀ qp : QParam ν, ∀ᵐ c ∂μC, ∀ᵐ y ∂μY, ∀ᵐ p ∂(μX.prod μX),
      M.p t h p.1 y + F_qp M Δ ν t k h d c qp p.1 y p.2 + W_qp M Δ ν t k h d c qp p.1 y y ≤
      V_qp M Δ ν t k h d c qp p.2 y := fun qp => by
    filter_upwards [ae_restrict_mem (isOpen_OmegaC k d).measurableSet, hGF_d, hIC1_d qp] with c hcO hGF hIC
    have hdc : ∀ j, Phi k d c j ∈ RSet Δ := (Phi_mem_pi_RSet_iff hΔ0 d c).mpr ⟨hd, hcO⟩
    have hGF_box : ∀ᵐ p ∂(μX.prod μY), (p, Phi k d c) ∈ GoodFut M Δ ν t k h := by
      rw [← hprod_box]; exact ae_mono (Measure.restrict_mono hsub le_rfl) hGF
    have hIC_box : ∀ᵐ q ∂((μX.prod μY).prod μX),
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons (q.2, q.1.2) (Phi k d c))
          (Fin.cons q.1 (Phi k d c)) ≤
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons q.1 (Phi k d c))
          (Fin.cons q.1 (Phi k d c)) := by
      rw [← hprod_box]
      exact ae_mono (measure_prod_mono (Measure.restrict_mono hsub le_rfl)
        (Measure.restrict_mono hab_sub le_rfl)) hIC
    let re : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun q => ((q.2.2, q.1), q.2.1)
    have hmp_re : MeasurePreserving re (μY.prod (μX.prod μX)) ((μX.prod μY).prod μX) := by
      have heq : re = (Prod.map Prod.swap id) ∘
          (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm ∘
          (Prod.map id Prod.swap) := by funext ⟨y, x', x⟩; rfl
      rw [heq]
      exact ((Measure.measurePreserving_swap).prod (MeasurePreserving.id _)).comp
        ((measurePreserving_prodAssoc μY μX μX).symm.comp
          ((MeasurePreserving.id _).prod Measure.measurePreserving_swap))
    have hGF_swap : ∀ᵐ y ∂μY, ∀ᵐ x ∂μX, ((x, y), Phi k d c) ∈ GoodFut M Δ ν t k h :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hGF_box)
    filter_upwards [hGF_swap, Measure.ae_ae_of_ae_prod (hmp_re.quasiMeasurePreserving.ae hIC_box)]
      with y hGF_y hIC_y
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGF_y,
      Measure.quasiMeasurePreserving_snd.ae hGF_y, hIC_y] with p hp1 hp2 hic
    have hL := condUtil_eq_rep M hΔ0 hΔ1 hν t k h hpi hp1 hdc p.2 y qp
    have hR := condUtil_eq_rep M hΔ0 hΔ1 hν t k h hpi hp2 hdc p.2 y qp
    dsimp only [re] at hic
    rw [hL, hR] at hic
    exact hic
  have hIC2_box : ∀ qp : QParam ν, ∀ᵐ c ∂μC, ∀ᵐ x ∂μX, ∀ᵐ p ∂(μY.prod μY),
      V_qp M Δ ν t k h d c qp x p.2 ≤
      M.p t h x p.1 + F_qp M Δ ν t k h d c qp x p.1 x + W_qp M Δ ν t k h d c qp x p.1 p.2 := fun qp => by
    filter_upwards [ae_restrict_mem (isOpen_OmegaC k d).measurableSet, hGF_d, hIC2_d qp] with c hcO hGF hIC
    have hdc : ∀ j, Phi k d c j ∈ RSet Δ := (Phi_mem_pi_RSet_iff hΔ0 d c).mpr ⟨hd, hcO⟩
    have hGF_box : ∀ᵐ p ∂(μX.prod μY), (p, Phi k d c) ∈ GoodFut M Δ ν t k h := by
      rw [← hprod_box]; exact ae_mono (Measure.restrict_mono hsub le_rfl) hGF
    have hIC_box : ∀ᵐ q ∂((μX.prod μY).prod μY),
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons q.1 (Phi k d c))
          (Fin.cons q.1 (Phi k d c)) ≤
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons (q.1.1, q.2) (Phi k d c))
          (Fin.cons q.1 (Phi k d c)) := by
      rw [← hprod_box]
      exact ae_mono (measure_prod_mono (Measure.restrict_mono hsub le_rfl)
        (Measure.restrict_mono hcd_sub le_rfl)) hIC
    let re : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun q => ((q.1, q.2.2), q.2.1)
    have hmp_re : MeasurePreserving re (μX.prod (μY.prod μY)) ((μX.prod μY).prod μY) := by
      have heq : re = (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm ∘
          (Prod.map id Prod.swap) := by funext ⟨x, y', y⟩; rfl
      rw [heq]
      exact (measurePreserving_prodAssoc μX μY μY).symm.comp
        ((MeasurePreserving.id _).prod Measure.measurePreserving_swap)
    have hGF_x : ∀ᵐ x ∂μX, ∀ᵐ y ∂μY, ((x, y), Phi k d c) ∈ GoodFut M Δ ν t k h :=
      Measure.ae_ae_of_ae_prod hGF_box
    filter_upwards [hGF_x, Measure.ae_ae_of_ae_prod (hmp_re.quasiMeasurePreserving.ae hIC_box)]
      with x hGF_x' hIC_x
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGF_x',
      Measure.quasiMeasurePreserving_snd.ae hGF_x', hIC_x] with p hp1 hp2 hic
    have hL := condUtil_eq_rep M hΔ0 hΔ1 hν t k h hpi hp2 hdc x p.2 qp
    have hR := condUtil_eq_rep M hΔ0 hΔ1 hν t k h hpi hp1 hdc x p.2 qp
    dsimp only [re] at hic
    rw [hL, hR] at hic
    exact hic
  exact box_const_Sval M hΔ0 hΔ1 hν t k h d hd hab hcd hIC1_box hIC2_box

-- Step E1: Tie bridge gives `ΔC + Δψ r u + Δw r u = 0` for all `r, u`
private lemma stepE_tie_bridge (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (hpi : 0 < piWeight M t h)
    (d : Fin k → ℝ) (hd : ∀ j, d j ∈ DSet Δ)
    (hGF_d : ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ xy ∂(volume.restrict (RSet Δ)), (xy, Phi k d c) ∈ GoodFut M Δ ν t k h)
    (hTie_d : ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ q ∂((volume.restrict (Ioo (-1 + Δ) (1 - Δ))).prod
          ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 1)))),
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.2.1, q.1) (Phi k d c))
          (Fin.cons (q.1, q.1) (Phi k d c)) ≤
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.1, q.1) (Phi k d c))
          (Fin.cons (q.1, q.1) (Phi k d c)) ∧
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.1, q.1) (Phi k d c))
          (Fin.cons (q.1, q.1) (Phi k d c)) ≤
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.1, q.2.2) (Phi k d c))
          (Fin.cons (q.1, q.1) (Phi k d c)))
    {xP yP xM yM : ℝ}
    (hConstP : ∀ᵐ p ∂(volume.restrict (RPlus Δ)),
      PhiTot M Δ (ν / 2) t k h d p.1 p.2 = PhiTot M Δ (ν / 2) t k h d xP yP)
    (hConstM : ∀ᵐ p ∂(volume.restrict (RMinus Δ)),
      PhiTot M Δ (ν / 2) t k h d p.1 p.2 = PhiTot M Δ (ν / 2) t k h d xM yM) :
    ∀ (r : ℝ) (u : Fin k → ℝ),
      PhiTot M Δ (ν / 2) t k h d xP yP (r, r, u) = PhiTot M Δ (ν / 2) t k h d xM yM (r, r, u) := by
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  set J : Set ℝ := Ioo (-1 + Δ) (1 - Δ)
  have hJ_lt : -1 + Δ < 1 - Δ := by linarith
  -- Show `PhiTot xP yP (μ, μ, c) = PhiTot xM yM (μ, μ, c)` for a.e. `(c, μ) ∈ OmegaC × J`
  have hae_diag : ∀ᵐ c ∂(volume.restrict (OmegaC k d)), ∀ᵐ μ ∂(volume.restrict J),
      PhiTot M Δ σ t k h d xP yP (μ, μ, c) = PhiTot M Δ σ t k h d xM yM (μ, μ, c) := by
    have hP_hor : ∀ᵐ μ ∂(volume.restrict J), ∀ᵐ x' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
        (x', μ) ∈ RPlus Δ → PhiTot M Δ σ t k h d x' μ = PhiTot M Δ σ t k h d xP yP := by
      have h1 : ∀ᵐ p ∂((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict J)),
          p ∈ RPlus Δ → PhiTot M Δ σ t k h d p.1 p.2 = PhiTot M Δ σ t k h d xP yP := by
        have hle : (volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict J) ≤ (volume : Measure (ℝ × ℝ)) := by
          rw [Measure.prod_restrict]; exact Measure.restrict_le_self
        exact ae_mono hle ((ae_restrict_iff' (measurableSet_RPlus Δ)).mp hConstP)
      exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)
    have hP_ver : ∀ᵐ μ ∂(volume.restrict J), ∀ᵐ y' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
        (μ, y') ∈ RPlus Δ → PhiTot M Δ σ t k h d μ y' = PhiTot M Δ σ t k h d xP yP := by
      have h1 : ∀ᵐ p ∂((volume.restrict J).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
          p ∈ RPlus Δ → PhiTot M Δ σ t k h d p.1 p.2 = PhiTot M Δ σ t k h d xP yP := by
        have hle : (volume.restrict J).prod (volume.restrict (Ioo (-1 : ℝ) 1)) ≤ (volume : Measure (ℝ × ℝ)) := by
          rw [Measure.prod_restrict]; exact Measure.restrict_le_self
        exact ae_mono hle ((ae_restrict_iff' (measurableSet_RPlus Δ)).mp hConstP)
      exact Measure.ae_ae_of_ae_prod h1
    have hM_hor : ∀ᵐ μ ∂(volume.restrict J), ∀ᵐ x' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
        (x', μ) ∈ RMinus Δ → PhiTot M Δ σ t k h d x' μ = PhiTot M Δ σ t k h d xM yM := by
      have h1 : ∀ᵐ p ∂((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict J)),
          p ∈ RMinus Δ → PhiTot M Δ σ t k h d p.1 p.2 = PhiTot M Δ σ t k h d xM yM := by
        have hle : (volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict J) ≤ (volume : Measure (ℝ × ℝ)) := by
          rw [Measure.prod_restrict]; exact Measure.restrict_le_self
        exact ae_mono hle ((ae_restrict_iff' (measurableSet_RMinus Δ)).mp hConstM)
      exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)
    have hM_ver : ∀ᵐ μ ∂(volume.restrict J), ∀ᵐ y' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
        (μ, y') ∈ RMinus Δ → PhiTot M Δ σ t k h d μ y' = PhiTot M Δ σ t k h d xM yM := by
      have h1 : ∀ᵐ p ∂((volume.restrict J).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
          p ∈ RMinus Δ → PhiTot M Δ σ t k h d p.1 p.2 = PhiTot M Δ σ t k h d xM yM := by
        have hle : (volume.restrict J).prod (volume.restrict (Ioo (-1 : ℝ) 1)) ≤ (volume : Measure (ℝ × ℝ)) := by
          rw [Measure.prod_restrict]; exact Measure.restrict_le_self
        exact ae_mono hle ((ae_restrict_iff' (measurableSet_RMinus Δ)).mp hConstM)
      exact Measure.ae_ae_of_ae_prod h1
    filter_upwards [ae_restrict_mem (isOpen_OmegaC k d).measurableSet, hGF_d, hTie_d] with c hcO hGF hTie
    have hdc : ∀ j, Phi k d c j ∈ RSet Δ := (Phi_mem_pi_RSet_iff hΔ0 d c).mpr ⟨hd, hcO⟩
    have hGF_hor : ∀ᵐ μ ∂(volume.restrict J), ∀ᵐ x' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
        (x', μ) ∈ RSet Δ → ((x', μ), Phi k d c) ∈ GoodFut M Δ ν t k h := by
      have h1 : ∀ᵐ p ∂((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict J)),
          p ∈ RSet Δ → (p, Phi k d c) ∈ GoodFut M Δ ν t k h := by
        have hle : (volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict J) ≤ (volume : Measure (ℝ × ℝ)) := by
          rw [Measure.prod_restrict]; exact Measure.restrict_le_self
        exact ae_mono hle ((ae_restrict_iff' (measurableSet_RSet Δ)).mp hGF)
      exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)
    have hGF_ver : ∀ᵐ μ ∂(volume.restrict J), ∀ᵐ y' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
        (μ, y') ∈ RSet Δ → ((μ, y'), Phi k d c) ∈ GoodFut M Δ ν t k h := by
      have h1 : ∀ᵐ p ∂((volume.restrict J).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
          p ∈ RSet Δ → (p, Phi k d c) ∈ GoodFut M Δ ν t k h := by
        have hle : (volume.restrict J).prod (volume.restrict (Ioo (-1 : ℝ) 1)) ≤ (volume : Measure (ℝ × ℝ)) := by
          rw [Measure.prod_restrict]; exact Measure.restrict_le_self
        exact ae_mono hle ((ae_restrict_iff' (measurableSet_RSet Δ)).mp hGF)
      exact Measure.ae_ae_of_ae_prod h1
    filter_upwards [ae_restrict_mem (isOpen_Ioo : IsOpen J).measurableSet,
      Measure.ae_ae_of_ae_prod hTie, hP_hor, hP_ver, hM_hor, hM_ver, hGF_hor, hGF_ver]
      with μ hμJ hμtie hPh hPv hMh hMv hGFh hGFv
    let Iup : Set ℝ := Ioo (μ + Δ) (min 1 (μ + 1))
    let Idn : Set ℝ := Ioo (max (-1) (μ - 1)) (μ - Δ)
    have hIup_lt : μ + Δ < min 1 (μ + 1) := lt_min (by linarith [hμJ.2]) (by linarith)
    have hIdn_lt : max (-1) (μ - 1) < μ - Δ := max_lt (by linarith [hμJ.1]) (by linarith)
    have hIup_sub : Iup ⊆ Ioo (-1 : ℝ) 1 := fun x hx =>
      ⟨by linarith [hx.1, hμJ.1], lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
    have hIdn_sub : Idn ⊆ Ioo (-1 : ℝ) 1 := fun y hy =>
      ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, by linarith [hy.2, hμJ.2]⟩
    haveI := neZero_volume_restrict_Ioo hIup_lt
    haveI := neZero_volume_restrict_Ioo hIdn_lt
    have hrep_d0 : ∀ {x y : ℝ}, ((x, y), Phi k d c) ∈ GoodFut M Δ ν t k h →
        condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (x, y) (Phi k d c))
          (Fin.cons (μ, μ) (Phi k d c)) = PhiTot M Δ σ t k h d x y (μ, μ, c) := by
      intro x y hxy
      have h0 := condUtil_eq_rep M hΔ0 hΔ1 hν t k h hpi hxy hdc μ μ QParam.dirac0
      rw [qpConvGauss_dirac0 hσ] at h0
      rw [h0]
      simp only [F_qp, W_qp, qpExp_dirac0_gen, Pi.zero_apply, add_zero, zero_add, PhiTot, σ]
    -- Sandwich M0 = PhiTot xP yP (μ, μ, c) using Iup × Idn
    have hne1 : (volume.restrict Iup).prod (volume.restrict Idn) ≠ 0 := by
      intro h0
      have h1 : 0 < volume Iup := by rw [Real.volume_Ioo]; simp [hIup_lt]
      have h2 : 0 < volume Idn := by rw [Real.volume_Ioo]; simp [hIdn_lt]
      have : ((volume.restrict Iup).prod (volume.restrict Idn)) (Set.univ ×ˢ Set.univ) = 0 := by rw [h0]; rfl
      rw [Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at this
      exact (ENNReal.mul_pos h1.ne' h2.ne').ne' this
    haveI : NeZero ((volume.restrict Iup).prod (volume.restrict Idn)) := ⟨hne1⟩
    have hpair1 : ∀ᵐ p ∂((volume.restrict Iup).prod (volume.restrict Idn)),
        p.1 ∈ Iup ∧ p.2 ∈ Idn ∧
        (condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (p.1, μ) (Phi k d c))
          (Fin.cons (μ, μ) (Phi k d c)) ≤
         condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (μ, μ) (Phi k d c))
          (Fin.cons (μ, μ) (Phi k d c)) ∧
         condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (μ, μ) (Phi k d c))
          (Fin.cons (μ, μ) (Phi k d c)) ≤
         condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (μ, p.2) (Phi k d c))
          (Fin.cons (μ, μ) (Phi k d c))) ∧
        ((p.1, μ) ∈ RPlus Δ → PhiTot M Δ σ t k h d p.1 μ = PhiTot M Δ σ t k h d xP yP) ∧
        ((μ, p.2) ∈ RPlus Δ → PhiTot M Δ σ t k h d μ p.2 = PhiTot M Δ σ t k h d xP yP) ∧
        ((p.1, μ) ∈ RSet Δ → ((p.1, μ), Phi k d c) ∈ GoodFut M Δ ν t k h) ∧
        ((μ, p.2) ∈ RSet Δ → ((μ, p.2), Phi k d c) ∈ GoodFut M Δ ν t k h) := by
      have hle : (volume.restrict Iup).prod (volume.restrict Idn) ≤
          (volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 1)) :=
        measure_prod_mono (Measure.restrict_mono hIup_sub le_rfl)
          (Measure.restrict_mono hIdn_sub le_rfl)
      filter_upwards [
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (isOpen_Ioo : IsOpen Iup).measurableSet),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (isOpen_Ioo : IsOpen Idn).measurableSet),
        ae_mono hle hμtie,
        Measure.quasiMeasurePreserving_fst.ae (ae_mono (Measure.restrict_mono hIup_sub le_rfl) hPh),
        Measure.quasiMeasurePreserving_snd.ae (ae_mono (Measure.restrict_mono hIdn_sub le_rfl) hPv),
        Measure.quasiMeasurePreserving_fst.ae (ae_mono (Measure.restrict_mono hIup_sub le_rfl) hGFh),
        Measure.quasiMeasurePreserving_snd.ae (ae_mono (Measure.restrict_mono hIdn_sub le_rfl) hGFv)]
        with p hp1 hp2 hp3 hp4 hp5 hp6 hp7
      exact ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩
    rcases hpair1.exists with ⟨⟨x1, y1⟩, hx1, hy1, ⟨hle1, hle2⟩, heq1, heq2, hgf1, hgf2⟩
    have hx1_mem : (x1, μ) ∈ RPlus Δ :=
      ⟨hIup_sub hx1, ⟨by linarith [hμJ.1], by linarith [hμJ.2]⟩,
       by linarith [hx1.1], by linarith [lt_of_lt_of_le hx1.2 (min_le_right _ _)]⟩
    have hy1_mem : (μ, y1) ∈ RPlus Δ :=
      ⟨⟨by linarith [hμJ.1], by linarith [hμJ.2]⟩, hIdn_sub hy1,
       by linarith [hy1.2], by linarith [lt_of_le_of_lt (le_max_right _ _) hy1.1]⟩
    have hP_eq : condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (μ, μ) (Phi k d c))
        (Fin.cons (μ, μ) (Phi k d c)) = PhiTot M Δ σ t k h d xP yP (μ, μ, c) := by
      rw [hrep_d0 (hgf1 (Or.inl hx1_mem)), congr_fun (heq1 hx1_mem) (μ, μ, c)] at hle1
      rw [hrep_d0 (hgf2 (Or.inl hy1_mem)), congr_fun (heq2 hy1_mem) (μ, μ, c)] at hle2
      exact le_antisymm hle2 hle1
    -- Sandwich M0 = PhiTot xM yM (μ, μ, c) using Idn × Iup
    have hne2 : (volume.restrict Idn).prod (volume.restrict Iup) ≠ 0 := by
      intro h0
      have h1 : 0 < volume Idn := by rw [Real.volume_Ioo]; simp [hIdn_lt]
      have h2 : 0 < volume Iup := by rw [Real.volume_Ioo]; simp [hIup_lt]
      have : ((volume.restrict Idn).prod (volume.restrict Iup)) (Set.univ ×ˢ Set.univ) = 0 := by rw [h0]; rfl
      rw [Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at this
      exact (ENNReal.mul_pos h1.ne' h2.ne').ne' this
    haveI : NeZero ((volume.restrict Idn).prod (volume.restrict Iup)) := ⟨hne2⟩
    have hpair2 : ∀ᵐ p ∂((volume.restrict Idn).prod (volume.restrict Iup)),
        p.1 ∈ Idn ∧ p.2 ∈ Iup ∧
        (condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (p.1, μ) (Phi k d c))
          (Fin.cons (μ, μ) (Phi k d c)) ≤
         condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (μ, μ) (Phi k d c))
          (Fin.cons (μ, μ) (Phi k d c)) ∧
         condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (μ, μ) (Phi k d c))
          (Fin.cons (μ, μ) (Phi k d c)) ≤
         condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (μ, p.2) (Phi k d c))
          (Fin.cons (μ, μ) (Phi k d c))) ∧
        ((p.1, μ) ∈ RMinus Δ → PhiTot M Δ σ t k h d p.1 μ = PhiTot M Δ σ t k h d xM yM) ∧
        ((μ, p.2) ∈ RMinus Δ → PhiTot M Δ σ t k h d μ p.2 = PhiTot M Δ σ t k h d xM yM) ∧
        ((p.1, μ) ∈ RSet Δ → ((p.1, μ), Phi k d c) ∈ GoodFut M Δ ν t k h) ∧
        ((μ, p.2) ∈ RSet Δ → ((μ, p.2), Phi k d c) ∈ GoodFut M Δ ν t k h) := by
      have hle : (volume.restrict Idn).prod (volume.restrict Iup) ≤
          (volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 1)) :=
        measure_prod_mono (Measure.restrict_mono hIdn_sub le_rfl)
          (Measure.restrict_mono hIup_sub le_rfl)
      filter_upwards [
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (isOpen_Ioo : IsOpen Idn).measurableSet),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (isOpen_Ioo : IsOpen Iup).measurableSet),
        ae_mono hle hμtie,
        Measure.quasiMeasurePreserving_fst.ae (ae_mono (Measure.restrict_mono hIdn_sub le_rfl) hMh),
        Measure.quasiMeasurePreserving_snd.ae (ae_mono (Measure.restrict_mono hIup_sub le_rfl) hMv),
        Measure.quasiMeasurePreserving_fst.ae (ae_mono (Measure.restrict_mono hIdn_sub le_rfl) hGFh),
        Measure.quasiMeasurePreserving_snd.ae (ae_mono (Measure.restrict_mono hIup_sub le_rfl) hGFv)]
        with p hp1 hp2 hp3 hp4 hp5 hp6 hp7
      exact ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩
    rcases hpair2.exists with ⟨⟨x2, y2⟩, hx2, hy2, ⟨hle1', hle2'⟩, heq1', heq2', hgf1', hgf2'⟩
    have hx2_mem : (x2, μ) ∈ RMinus Δ :=
      ⟨hIdn_sub hx2, ⟨by linarith [hμJ.1], by linarith [hμJ.2]⟩,
       by linarith [hx2.2], by linarith [lt_of_le_of_lt (le_max_right _ _) hx2.1]⟩
    have hy2_mem : (μ, y2) ∈ RMinus Δ :=
      ⟨⟨by linarith [hμJ.1], by linarith [hμJ.2]⟩, hIup_sub hy2,
       by linarith [hy2.1], by linarith [lt_of_lt_of_le hy2.2 (min_le_right _ _)]⟩
    have hM_eq : condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (μ, μ) (Phi k d c))
        (Fin.cons (μ, μ) (Phi k d c)) = PhiTot M Δ σ t k h d xM yM (μ, μ, c) := by
      rw [hrep_d0 (hgf1' (Or.inr hx2_mem)), congr_fun (heq1' hx2_mem) (μ, μ, c)] at hle1'
      rw [hrep_d0 (hgf2' (Or.inr hy2_mem)), congr_fun (heq2' hy2_mem) (μ, μ, c)] at hle2'
      exact le_antisymm hle2' hle1'
    exact hP_eq.symm.trans hM_eq
  -- Express `PhiTot xP yP (z 0, z 0, fun i => z i.succ) - PhiTot xM yM (z 0, z 0, fun i => z i.succ)`
  -- as `gaussWeightedConv σ F0 0 z` and apply `gaussWeightedConv_eq_zero_of_open`!
  let F0 : (Fin (k + 1) → ℝ) → ℝ := fun yvec =>
    (M.p t h xP yP - M.p t h xM yM) +
    (psiShiftKernel M Δ t k h d xP yP 0 yvec + wShiftKernel M Δ t k h d xP yP 0 yvec) -
    (psiShiftKernel M Δ t k h d xM yM 0 yvec + wShiftKernel M Δ t k h d xM yM 0 yvec)
  let B : ℝ := 2 + 4 * (k : ℝ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hm_p := measurable_psiShiftKernel_joint M hΔ0 hΔ1 t k h d
  have hm_w := measurable_wShiftKernel_joint M hΔ0 hΔ1 t k h d
  have hF0m : Measurable F0 :=
    (measurable_const.add
      ((hm_p.comp ((measurable_const (a := (xP, (yP, (0 : ℝ))))).prodMk measurable_id)).add
       (hm_w.comp ((measurable_const (a := (xP, (yP, (0 : ℝ))))).prodMk measurable_id)))).sub
      ((hm_p.comp ((measurable_const (a := (xM, (yM, (0 : ℝ))))).prodMk measurable_id)).add
       (hm_w.comp ((measurable_const (a := (xM, (yM, (0 : ℝ))))).prodMk measurable_id)))
  have hF0b : ∀ yvec, |F0 yvec| ≤ B := fun yvec => by
    have h0 : |M.p t h xP yP - M.p t h xM yM| ≤ 2 := by
      have := M.p_nonneg t h xP yP; have := M.p_le_one t h xP yP
      have := M.p_nonneg t h xM yM; have := M.p_le_one t h xM yM
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d xP yP 0 yvec
    have h2 := abs_wShiftKernel_le M hΔ0 hΔ1 t k h d xP yP 0 yvec
    have h3 := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d xM yM 0 yvec
    have h4 := abs_wShiftKernel_le M hΔ0 hΔ1 t k h d xM yM 0 yvec
    dsimp only [F0, B]
    have ha1 := abs_sub ((M.p t h xP yP - M.p t h xM yM) +
      (psiShiftKernel M Δ t k h d xP yP 0 yvec + wShiftKernel M Δ t k h d xP yP 0 yvec))
      (psiShiftKernel M Δ t k h d xM yM 0 yvec + wShiftKernel M Δ t k h d xM yM 0 yvec)
    have ha2 := abs_add_le (M.p t h xP yP - M.p t h xM yM)
      (psiShiftKernel M Δ t k h d xP yP 0 yvec + wShiftKernel M Δ t k h d xP yP 0 yvec)
    have ha3 := abs_add_le (psiShiftKernel M Δ t k h d xP yP 0 yvec) (wShiftKernel M Δ t k h d xP yP 0 yvec)
    have ha4 := abs_add_le (psiShiftKernel M Δ t k h d xM yM 0 yvec) (wShiftKernel M Δ t k h d xM yM 0 yvec)
    linarith
  have hg_eq : ∀ z : Fin (k + 1) → ℝ,
      gaussWeightedConv σ F0 0 z =
        PhiTot M Δ σ t k h d xP yP (z 0, z 0, fun i => z i.succ) -
        PhiTot M Δ σ t k h d xM yM (z 0, z 0, fun i => z i.succ) := fun z => by
    simp only [PhiTot]
    have hp1 := psi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d xP yP 0 z
    have hw1 := w1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d xP yP 0 z
    have hp2 := psi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d xM yM 0 z
    have hw2 := w1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d xM yM 0 z
    simp only [zero_add] at hp1 hw1 hp2 hw2
    rw [hp1, hw1, hp2, hw2]
    simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, mul_zero, add_zero]
    have hi : ∀ (G : (Fin (k + 1) → ℝ) → ℝ), Measurable G → (∀ yvec, |G yvec| ≤ B) →
        Integrable (fun yvec => G yvec * gaussKernelProd σ z yvec) volume := fun G hGm hGb =>
      ((integrable_gaussKernelProd z).const_mul B).mono'
        (hGm.mul (by unfold gaussKernelProd; fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun yvec => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernelProd_nonneg σ z yvec)]
          exact mul_le_mul_of_nonneg_right (hGb yvec) (gaussKernelProd_nonneg σ z yvec))
    have hc_eq : M.p t h xP yP - M.p t h xM yM =
        ∫ yvec, (M.p t h xP yP - M.p t h xM yM) * gaussKernelProd σ z yvec := by
      rw [integral_const_mul, integral_gaussKernelProd hσ z, mul_one]
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hi0 := hi (fun _ => M.p t h xP yP - M.p t h xM yM) measurable_const (fun _ => by
      have := M.p_nonneg t h xP yP; have := M.p_le_one t h xP yP
      have := M.p_nonneg t h xM yM; have := M.p_le_one t h xM yM
      calc |M.p t h xP yP - M.p t h xM yM| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        _ ≤ B := by dsimp only [B]; linarith)
    have hi1 := hi (psiShiftKernel M Δ t k h d xP yP 0)
      (hm_p.comp ((measurable_const (a := (xP, (yP, (0 : ℝ))))).prodMk measurable_id))
      (fun yvec => (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d xP yP 0 yvec).trans (by dsimp only [B]; linarith))
    have hi2 := hi (wShiftKernel M Δ t k h d xP yP 0)
      (hm_w.comp ((measurable_const (a := (xP, (yP, (0 : ℝ))))).prodMk measurable_id))
      (fun yvec => (abs_wShiftKernel_le M hΔ0 hΔ1 t k h d xP yP 0 yvec).trans (by dsimp only [B]; linarith))
    have hi3 := hi (psiShiftKernel M Δ t k h d xM yM 0)
      (hm_p.comp ((measurable_const (a := (xM, (yM, (0 : ℝ))))).prodMk measurable_id))
      (fun yvec => (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d xM yM 0 yvec).trans (by dsimp only [B]; linarith))
    have hi4 := hi (wShiftKernel M Δ t k h d xM yM 0)
      (hm_w.comp ((measurable_const (a := (xM, (yM, (0 : ℝ))))).prodMk measurable_id))
      (fun yvec => (abs_wShiftKernel_le M hΔ0 hΔ1 t k h d xM yM 0 yvec).trans (by dsimp only [B]; linarith))
    have h12 : Integrable (fun yvec =>
        psiShiftKernel M Δ t k h d xP yP 0 yvec * gaussKernelProd σ z yvec +
        wShiftKernel M Δ t k h d xP yP 0 yvec * gaussKernelProd σ z yvec) volume := hi1.add hi2
    have h34 : Integrable (fun yvec =>
        psiShiftKernel M Δ t k h d xM yM 0 yvec * gaussKernelProd σ z yvec +
        wShiftKernel M Δ t k h d xM yM 0 yvec * gaussKernelProd σ z yvec) volume := hi3.add hi4
    have h012 : Integrable (fun yvec =>
        (M.p t h xP yP - M.p t h xM yM) * gaussKernelProd σ z yvec +
        (psiShiftKernel M Δ t k h d xP yP 0 yvec * gaussKernelProd σ z yvec +
         wShiftKernel M Δ t k h d xP yP 0 yvec * gaussKernelProd σ z yvec)) volume := hi0.add h12
    have hsum : (∫ yvec, F0 yvec * gaussKernelProd σ z yvec) =
        (∫ yvec, (M.p t h xP yP - M.p t h xM yM) * gaussKernelProd σ z yvec) +
        ((∫ yvec, psiShiftKernel M Δ t k h d xP yP 0 yvec * gaussKernelProd σ z yvec) +
         (∫ yvec, wShiftKernel M Δ t k h d xP yP 0 yvec * gaussKernelProd σ z yvec)) -
        ((∫ yvec, psiShiftKernel M Δ t k h d xM yM 0 yvec * gaussKernelProd σ z yvec) +
         (∫ yvec, wShiftKernel M Δ t k h d xM yM 0 yvec * gaussKernelProd σ z yvec)) := by
      rw [← integral_add hi1 hi2, ← integral_add hi3 hi4,
        ← integral_add hi0 h12, ← integral_sub h012 h34]
      refine integral_congr_ae (Eventually.of_forall fun yvec => by dsimp only [F0]; ring)
    rw [hsum, ← hc_eq]; ring
  have hcont : Continuous (gaussWeightedConv σ F0 0) :=
    continuous_gaussWeightedConv hσ hB hF0m measurable_const hF0b (fun _ => by simpa using hB)
  let U : Set (Fin (k + 1) → ℝ) := Set.univ.pi (Fin.cases J (fun j => I_mid (d j)))
  have hU_open : IsOpen U := isOpen_set_pi finite_univ fun j _ =>
    Fin.cases (isOpen_Ioo : IsOpen J) (fun _ => isOpen_Ioo) j
  have hU_ne : U.Nonempty := by
    rcases OmegaC_nonempty hΔ0 hd with ⟨c0, hc0⟩
    refine ⟨Fin.cons 0 c0, fun j _ => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero, J]; constructor <;> linarith
    · simpa only [Fin.cons_succ] using hc0 i trivial
  have hzero_U : ∀ z ∈ U, gaussWeightedConv σ F0 0 z = 0 := by
    intro z hz
    -- Density of the full-measure set in open `U`
    have hae_U : ∀ᵐ w ∂(volume.restrict U), gaussWeightedConv σ F0 0 w = 0 := by
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0) ⁻¹' (J ×ˢ OmegaC k d) = U := by
        ext w
        simp only [mem_preimage, mem_prod, MeasurableEquiv.piFinSuccAbove_apply, U, mem_univ_pi, OmegaC]
        constructor
        · rintro ⟨h0, h1⟩ j
          refine Fin.cases ?_ (fun i => ?_) j
          · exact h0
          · exact h1 i
        · intro hw
          exact ⟨hw 0, fun i => hw i.succ⟩
      have hprod_ae : ∀ᵐ p ∂((volume.restrict J).prod (volume.restrict (OmegaC k d))),
          gaussWeightedConv σ F0 0 (Fin.cons p.1 p.2) = 0 := by
        have hswap_ae : ∀ᵐ p ∂((volume.restrict (OmegaC k d)).prod (volume.restrict J)),
            gaussWeightedConv σ F0 0 (Fin.cons p.2 p.1) = 0 := by
          have hmeas_z : MeasurableSet {p : (Fin k → ℝ) × ℝ | gaussWeightedConv σ F0 0 (Fin.cons p.2 p.1) = 0} :=
            measurableSet_eq_fun (hcont.measurable.comp (measurable_finCons measurable_snd measurable_fst))
              (measurable_const (a := (0 : ℝ)))
          rw [Measure.ae_prod_iff_ae_ae hmeas_z]
          filter_upwards [hae_diag] with c hc
          filter_upwards [hc] with μ hμ
          rw [hg_eq]; simp only [Fin.cons_zero, Fin.cons_succ]; linarith
        exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap_ae
      have hpr : (volume.restrict J).prod (volume.restrict (OmegaC k d)) =
          (volume : Measure (ℝ × (Fin k → ℝ))).restrict (J ×ˢ OmegaC k d) := by
        rw [Measure.prod_restrict]; rfl
      rw [hpr] at hprod_ae
      have hU_ae : ∀ᵐ w ∂volume, w ∈ U → gaussWeightedConv σ F0 0 w = 0 := by
        have h1 : ∀ᵐ p ∂(volume : Measure (ℝ × (Fin k → ℝ))),
            p ∈ J ×ˢ OmegaC k d → gaussWeightedConv σ F0 0 (Fin.cons p.1 p.2) = 0 :=
          (ae_restrict_iff' ((isOpen_Ioo : IsOpen J).measurableSet.prod (isOpen_OmegaC k d).measurableSet)).mp hprod_ae
        filter_upwards [hmp.quasiMeasurePreserving.ae h1] with w hw hwU
        have hmem : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0) w ∈ J ×ˢ OmegaC k d := by
          rwa [← hpre] at hwU
        have heq_w : Fin.cons (w 0) (fun i => w i.succ) = w := by
          funext j; refine Fin.cases rfl (fun _ => rfl) j
        have h2 := hw hmem
        have hfst : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0) w).1 = w 0 := rfl
        have hsnd : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0) w).2 =
            fun i => w i.succ := rfl
        rw [hfst, hsnd, heq_w] at h2
        exact h2
      exact (ae_restrict_iff' hU_open.measurableSet).mpr hU_ae
    by_contra hne
    have hpos_dist : 0 < |gaussWeightedConv σ F0 0 z| := abs_pos.mpr hne
    rcases Metric.continuous_iff.mp hcont z (|gaussWeightedConv σ F0 0 z| / 2) (by positivity) with ⟨δ1, hδ1, hball1⟩
    rcases Metric.isOpen_iff.mp hU_open z hz with ⟨δ2, hδ2, hball2⟩
    let δ := min δ1 δ2
    have hδ : 0 < δ := lt_min hδ1 hδ2
    have hB_sub : Metric.ball z δ ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hball2
    have hB_pos : 0 < volume (Metric.ball z δ) := Metric.isOpen_ball.measure_pos volume ⟨z, Metric.mem_ball_self hδ⟩
    have hB_ne : volume.restrict (Metric.ball z δ) ≠ 0 := by
      intro h0
      have : volume.restrict (Metric.ball z δ) Set.univ = 0 := by rw [h0]; rfl
      rw [Measure.restrict_apply_univ] at this; exact hB_pos.ne' this
    haveI : NeZero (volume.restrict (Metric.ball z δ)) := ⟨hB_ne⟩
    have h1 : ∀ᵐ w ∂(volume.restrict (Metric.ball z δ)), gaussWeightedConv σ F0 0 w = 0 :=
      ae_mono (Measure.restrict_mono hB_sub le_rfl) hae_U
    have h2 : ∀ᵐ w ∂(volume.restrict (Metric.ball z δ)), w ∈ Metric.ball z δ :=
      ae_restrict_mem Metric.isOpen_ball.measurableSet
    rcases (h1.and h2).exists with ⟨w, hw0, hwB⟩
    have hdw := hball1 w (lt_of_lt_of_le (Metric.mem_ball.mp hwB) (min_le_left _ _))
    rw [Real.dist_eq, hw0, zero_sub, abs_neg] at hdw
    linarith
  have hall := gaussWeightedConv_eq_zero_of_open hσ hB (F₁ := 0) hF0m measurable_const hF0b
    (fun _ => by simpa using hB) hU_open hU_ne hzero_U
  intro r u
  have hz := hall (Fin.cons r u)
  rw [hg_eq] at hz
  simp only [Fin.cons_zero, Fin.cons_succ] at hz
  linarith

-- Step E2: Opposite-order jumps glue `RPlus` and `RMinus` into full `RSet Δ` constancy!
private lemma stepE_glue_RSet (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (hpi : 0 < piWeight M t h)
    (d : Fin k → ℝ) (hd : ∀ j, d j ∈ DSet Δ)
    (hGF_d : ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ xy ∂(volume.restrict (RSet Δ)), (xy, Phi k d c) ∈ GoodFut M Δ ν t k h)
    (hIC1_d0 : ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.2, q.1.2) (Phi k d c))
          (Fin.cons q.1 (Phi k d c)) ≤
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons q.1 (Phi k d c))
          (Fin.cons q.1 (Phi k d c)))
    (hIC2_d0 : ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons q.1 (Phi k d c))
          (Fin.cons q.1 (Phi k d c)) ≤
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.1.1, q.2) (Phi k d c))
          (Fin.cons q.1 (Phi k d c)))
    {xP yP xM yM : ℝ}
    (hConstP : ∀ᵐ p ∂(volume.restrict (RPlus Δ)),
      PhiTot M Δ (ν / 2) t k h d p.1 p.2 = PhiTot M Δ (ν / 2) t k h d xP yP)
    (hConstM : ∀ᵐ p ∂(volume.restrict (RMinus Δ)),
      PhiTot M Δ (ν / 2) t k h d p.1 p.2 = PhiTot M Δ (ν / 2) t k h d xM yM)
    (hDiag0 : ∀ (r : ℝ) (u : Fin k → ℝ),
      PhiTot M Δ (ν / 2) t k h d xP yP (r, r, u) = PhiTot M Δ (ν / 2) t k h d xM yM (r, r, u)) :
    ∀ᵐ p ∂(volume.restrict (RSet Δ)),
      PhiTot M Δ (ν / 2) t k h d p.1 p.2 = PhiTot M Δ (ν / 2) t k h d xP yP := by
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  let Δψ : ℝ → (Fin k → ℝ) → ℝ := fun r u =>
    psi1 M Δ σ t k h d xP yP r u - psi1 M Δ σ t k h d xM yM r u
  have hdiff_eq : ∀ (a b : ℝ) (u : Fin k → ℝ),
      PhiTot M Δ σ t k h d xP yP (a, b, u) - PhiTot M Δ σ t k h d xM yM (a, b, u) =
        Δψ a u - Δψ b u := fun a b u => by
    have hd := hDiag0 b u
    simp only [PhiTot, Δψ] at hd ⊢
    linarith
  -- Open set `Ωab = {(a, b) | -1 < b < a < 1 - Δ ∧ Δ < a - b < 1}`
  let Ωab : Set (ℝ × ℝ) :=
    {p | -1 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 - Δ ∧ Δ < p.1 - p.2 ∧ p.1 - p.2 < 1}
  have hΩab_open : IsOpen Ωab :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt continuous_const (continuous_fst.sub continuous_snd)).inter
            (isOpen_lt (continuous_fst.sub continuous_snd) continuous_const))))
  have hΩab_sub_P : Ωab ⊆ RPlus Δ := fun p hp =>
    ⟨⟨by linarith [hp.1, hp.2.1], by linarith [hp.2.2.1]⟩,
     ⟨hp.1, by linarith [hp.2.1, hp.2.2.1]⟩, hp.2.2.2.1, hp.2.2.2.2⟩
  have hΩab_swap_M : Prod.swap ⁻¹' RMinus Δ ⊇ Ωab := by
    rintro ⟨a, b⟩ ⟨h1, h2, h3, h4, h5⟩
    simp only [RMinus, mem_preimage, mem_setOf_eq, Prod.swap_prod_mk, mem_Ioo]
    exact ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith⟩, h4, h5⟩
  -- For a.e. `c ∈ OmegaC k d` and a.e. `(a, b) ∈ Ωab`, `Δψ a c = Δψ b c`
  have hM_ver : ∀ᵐ a ∂(volume.restrict (Ioo (-1 : ℝ) (1 - Δ))),
      ∀ᵐ y' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
        (a, y') ∈ RMinus Δ → PhiTot M Δ σ t k h d a y' = PhiTot M Δ σ t k h d xM yM := by
    have hle : (volume.restrict (Ioo (-1 : ℝ) (1 - Δ))).prod (volume.restrict (Ioo (-1 : ℝ) 1)) ≤
        (volume : Measure (ℝ × ℝ)) := by rw [Measure.prod_restrict]; exact Measure.restrict_le_self
    exact Measure.ae_ae_of_ae_prod (ae_mono hle ((ae_restrict_iff' (measurableSet_RMinus Δ)).mp hConstM))
  have hP_hor : ∀ᵐ a ∂(volume.restrict (Ioo (-1 : ℝ) (1 - Δ))),
      ∀ᵐ x' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
        (x', a) ∈ RPlus Δ → PhiTot M Δ σ t k h d x' a = PhiTot M Δ σ t k h d xP yP := by
    have hle : (volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) (1 - Δ))) ≤
        (volume : Measure (ℝ × ℝ)) := by rw [Measure.prod_restrict]; exact Measure.restrict_le_self
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (ae_mono hle ((ae_restrict_iff' (measurableSet_RPlus Δ)).mp hConstP)))
  have hΩab_ae : ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ p ∂(volume.restrict Ωab), Δψ p.1 c = Δψ p.2 c := by
    filter_upwards [ae_restrict_mem (isOpen_OmegaC k d).measurableSet, hGF_d, hIC1_d0, hIC2_d0]
      with c hcO hGF hIC1 hIC2
    have hdc : ∀ j, Phi k d c j ∈ RSet Δ := (Phi_mem_pi_RSet_iff hΔ0 d c).mpr ⟨hd, hcO⟩
    have hrep_d0 : ∀ {x y μ ν_ : ℝ}, ((x, y), Phi k d c) ∈ GoodFut M Δ ν t k h →
        condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (x, y) (Phi k d c))
          (Fin.cons (μ, ν_) (Phi k d c)) = PhiTot M Δ σ t k h d x y (μ, ν_, c) := by
      intro x y μ ν_ hxy
      have h0 := condUtil_eq_rep M hΔ0 hΔ1 hν t k h hpi hxy hdc μ ν_ QParam.dirac0
      rw [qpConvGauss_dirac0 hσ] at h0; rw [h0]
      simp only [F_qp, W_qp, qpExp_dirac0_gen, Pi.zero_apply, add_zero, zero_add, PhiTot, σ]
    have hGF_P : ∀ᵐ p ∂(volume.restrict Ωab), (p, Phi k d c) ∈ GoodFut M Δ ν t k h :=
      ae_mono (Measure.restrict_mono (hΩab_sub_P.trans subset_union_left) le_rfl) hGF
    have hGF_M : ∀ᵐ p ∂(volume.restrict Ωab), ((p.2, p.1), Phi k d c) ∈ GoodFut M Δ ν t k h := by
      have h1 : ∀ᵐ p ∂volume, p ∈ RSet Δ → (p, Phi k d c) ∈ GoodFut M Δ ν t k h :=
        (ae_restrict_iff' (measurableSet_RSet Δ)).mp hGF
      have h2 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
      rw [ae_restrict_iff' hΩab_open.measurableSet]
      filter_upwards [h2] with p hp hpΩ
      exact hp (Or.inr (hΩab_swap_M hpΩ))
    have hC_P : ∀ᵐ p ∂(volume.restrict Ωab),
        PhiTot M Δ σ t k h d p.1 p.2 = PhiTot M Δ σ t k h d xP yP :=
      ae_mono (Measure.restrict_mono hΩab_sub_P le_rfl) hConstP
    have hC_M : ∀ᵐ p ∂(volume.restrict Ωab),
        PhiTot M Δ σ t k h d p.2 p.1 = PhiTot M Δ σ t k h d xM yM := by
      have h1 := (ae_restrict_iff' (measurableSet_RMinus Δ)).mp hConstM
      have h2 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
      rw [ae_restrict_iff' hΩab_open.measurableSet]
      filter_upwards [h2] with p hp hpΩ
      exact hp (hΩab_swap_M hpΩ)
    have hIC2_P : ∀ᵐ p ∂(volume.restrict Ωab), ∀ᵐ y' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
        condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons p (Phi k d c)) (Fin.cons p (Phi k d c)) ≤
        condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (p.1, y') (Phi k d c)) (Fin.cons p (Phi k d c)) :=
      Measure.ae_ae_of_ae_prod (ae_mono (measure_prod_mono
        (Measure.restrict_mono (hΩab_sub_P.trans subset_union_left) le_rfl) le_rfl) hIC2)
    have hIC1_M : ∀ᵐ p ∂(volume.restrict Ωab), ∀ᵐ x' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
        condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (x', p.1) (Phi k d c)) (Fin.cons (p.2, p.1) (Phi k d c)) ≤
        condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (p.2, p.1) (Phi k d c)) (Fin.cons (p.2, p.1) (Phi k d c)) := by
      have h1 := Measure.ae_ae_of_ae_prod hIC1
      have h2 : ∀ᵐ p ∂volume, p ∈ RSet Δ → ∀ᵐ x' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
          condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (x', p.2) (Phi k d c)) (Fin.cons p (Phi k d c)) ≤
          condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons p (Phi k d c)) (Fin.cons p (Phi k d c)) :=
        (ae_restrict_iff' (measurableSet_RSet Δ)).mp h1
      have h3 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h2
      rw [ae_restrict_iff' hΩab_open.measurableSet]
      filter_upwards [h3] with p hp hpΩ
      exact hp (Or.inr (hΩab_swap_M hpΩ))
    have hGF_ver : ∀ᵐ a ∂(volume.restrict (Ioo (-1 : ℝ) (1 - Δ))),
        ∀ᵐ y' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
          (a, y') ∈ RSet Δ → ((a, y'), Phi k d c) ∈ GoodFut M Δ ν t k h := by
      have hle : (volume.restrict (Ioo (-1 : ℝ) (1 - Δ))).prod (volume.restrict (Ioo (-1 : ℝ) 1)) ≤
          (volume : Measure (ℝ × ℝ)) := by rw [Measure.prod_restrict]; exact Measure.restrict_le_self
      exact Measure.ae_ae_of_ae_prod (ae_mono hle ((ae_restrict_iff' (measurableSet_RSet Δ)).mp hGF))
    have hGF_hor : ∀ᵐ a ∂(volume.restrict (Ioo (-1 : ℝ) (1 - Δ))),
        ∀ᵐ x' ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
          (x', a) ∈ RSet Δ → ((x', a), Phi k d c) ∈ GoodFut M Δ ν t k h := by
      have hle : (volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) (1 - Δ))) ≤
          (volume : Measure (ℝ × ℝ)) := by rw [Measure.prod_restrict]; exact Measure.restrict_le_self
      exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        (ae_mono hle ((ae_restrict_iff' (measurableSet_RSet Δ)).mp hGF)))
    have hlift_a : ∀ {P : ℝ → Prop},
        (∀ᵐ a ∂(volume.restrict (Ioo (-1 : ℝ) (1 - Δ))), P a) →
        ∀ᵐ p ∂(volume.restrict Ωab), P p.1 := by
      intro P hPa
      have hle : (volume : Measure (ℝ × ℝ)).restrict Ωab ≤
          (volume.restrict (Ioo (-1 : ℝ) (1 - Δ))).prod volume := by
        have hsub' : Ωab ⊆ Ioo (-1 : ℝ) (1 - Δ) ×ˢ Set.univ := fun p hp =>
          ⟨⟨by linarith [hp.1, hp.2.1], hp.2.2.1⟩, trivial⟩
        calc (volume : Measure (ℝ × ℝ)).restrict Ωab
            ≤ (volume : Measure (ℝ × ℝ)).restrict (Ioo (-1 : ℝ) (1 - Δ) ×ˢ Set.univ) :=
              Measure.restrict_mono hsub' le_rfl
          _ = (volume.restrict (Ioo (-1 : ℝ) (1 - Δ))).prod (volume.restrict Set.univ) := by
              rw [Measure.prod_restrict]; rfl
          _ = (volume.restrict (Ioo (-1 : ℝ) (1 - Δ))).prod volume := by rw [Measure.restrict_univ]
      exact ae_mono hle (Measure.quasiMeasurePreserving_fst.ae hPa)
    filter_upwards [ae_restrict_mem hΩab_open.measurableSet, hGF_P, hGF_M, hC_P, hC_M,
      hIC2_P, hIC1_M, hlift_a hM_ver, hlift_a hP_hor, hlift_a hGF_ver, hlift_a hGF_hor]
      with ⟨a, b⟩ hΩ hgfP hgfM hcP hcM hic2 hic1 hmver hphor hgfver hgfhor
    let Ka : Set ℝ := Ioo (a + Δ) (min 1 (a + 1))
    have hKa_lt : a + Δ < min 1 (a + 1) := lt_min (by linarith [hΩ.2.2.1]) (by linarith)
    have hKa_sub : Ka ⊆ Ioo (-1 : ℝ) 1 := fun z hz =>
      ⟨by linarith [hz.1, hΩ.1, hΩ.2.1], lt_of_lt_of_le hz.2 (min_le_left _ _)⟩
    haveI := neZero_volume_restrict_Ioo hKa_lt
    -- Direction 1: jump from `(a, b) ∈ RPlus` vertically to `y' ∈ Ka` so `(a, y') ∈ RMinus`
    have h1a : ∀ᵐ y' ∂(volume.restrict Ka),
        condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (a, b) (Phi k d c)) (Fin.cons (a, b) (Phi k d c)) ≤
        condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (a, y') (Phi k d c)) (Fin.cons (a, b) (Phi k d c)) :=
      ae_mono (Measure.restrict_mono hKa_sub le_rfl) hic2
    have h1b : ∀ᵐ y' ∂(volume.restrict Ka),
        (a, y') ∈ RMinus Δ → PhiTot M Δ σ t k h d a y' = PhiTot M Δ σ t k h d xM yM :=
      ae_mono (Measure.restrict_mono hKa_sub le_rfl) hmver
    have h1c : ∀ᵐ y' ∂(volume.restrict Ka),
        (a, y') ∈ RSet Δ → ((a, y'), Phi k d c) ∈ GoodFut M Δ ν t k h :=
      ae_mono (Measure.restrict_mono hKa_sub le_rfl) hgfver
    have h1_ae := (ae_restrict_mem (isOpen_Ioo : IsOpen Ka).measurableSet).and (h1a.and (h1b.and h1c))
    rcases h1_ae.exists with ⟨y', hy'Ka, hic2', hmver', hgfver'⟩
    have hay'_M : (a, y') ∈ RMinus Δ :=
      ⟨⟨by linarith [hΩ.1, hΩ.2.1], by linarith [hΩ.2.2.1]⟩, hKa_sub hy'Ka,
       by linarith [hy'Ka.1], by linarith [lt_of_lt_of_le hy'Ka.2 (min_le_right _ _)]⟩
    rw [hrep_d0 hgfP, hrep_d0 (hgfver' (Or.inr hay'_M)),
      congr_fun hcP (a, b, c), congr_fun (hmver' hay'_M) (a, b, c)] at hic2'
    have hle_ab : Δψ a c ≤ Δψ b c := by linarith [hdiff_eq a b c]
    -- Direction 2: jump from `(b, a) ∈ RMinus` horizontally to `x' ∈ Ka` so `(x', a) ∈ RPlus`
    have h2a : ∀ᵐ x' ∂(volume.restrict Ka),
        condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (x', a) (Phi k d c)) (Fin.cons (b, a) (Phi k d c)) ≤
        condUtil M (gaussMeasure σ) t (k + 1) h (Fin.cons (b, a) (Phi k d c)) (Fin.cons (b, a) (Phi k d c)) :=
      ae_mono (Measure.restrict_mono hKa_sub le_rfl) hic1
    have h2b : ∀ᵐ x' ∂(volume.restrict Ka),
        (x', a) ∈ RPlus Δ → PhiTot M Δ σ t k h d x' a = PhiTot M Δ σ t k h d xP yP :=
      ae_mono (Measure.restrict_mono hKa_sub le_rfl) hphor
    have h2c : ∀ᵐ x' ∂(volume.restrict Ka),
        (x', a) ∈ RSet Δ → ((x', a), Phi k d c) ∈ GoodFut M Δ ν t k h :=
      ae_mono (Measure.restrict_mono hKa_sub le_rfl) hgfhor
    have h2_ae := (ae_restrict_mem (isOpen_Ioo : IsOpen Ka).measurableSet).and (h2a.and (h2b.and h2c))
    rcases h2_ae.exists with ⟨x', hx'Ka, hic1', hphor', hgfhor'⟩
    have hx'a_P : (x', a) ∈ RPlus Δ :=
      ⟨hKa_sub hx'Ka, ⟨by linarith [hΩ.1, hΩ.2.1], by linarith [hΩ.2.2.1]⟩,
       by linarith [hx'Ka.1], by linarith [lt_of_lt_of_le hx'Ka.2 (min_le_right _ _)]⟩
    rw [hrep_d0 (hgfhor' (Or.inl hx'a_P)), hrep_d0 hgfM,
      congr_fun (hphor' hx'a_P) (b, a, c), congr_fun hcM (b, a, c)] at hic1'
    have hle_ba : Δψ b c ≤ Δψ a c := by linarith [hdiff_eq b a c]
    exact le_antisymm hle_ab hle_ba
  -- Continuity of `Δψ` implies `Δψ a c = Δψ (-Δ) c` for all `a ∈ Ioo 0 (1 - Δ)`, `c ∈ OmegaC k d`
  let b₀ : ℝ := -Δ
  let F0 : (Fin (k + 1) → ℝ) → ℝ := fun yvec =>
    (psiShiftKernel M Δ t k h d xP yP 0 yvec - psiShiftKernel M Δ t k h d xM yM 0 yvec) -
    (psiFixedRKernel M Δ σ t k h d xP yP b₀ yvec - psiFixedRKernel M Δ σ t k h d xM yM b₀ yvec)
  let B : ℝ := 4 * (k : ℝ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hm_p := measurable_psiShiftKernel_joint M hΔ0 hΔ1 t k h d
  have hF0m : Measurable F0 :=
    ((hm_p.comp ((measurable_const (a := (xP, (yP, (0 : ℝ))))).prodMk measurable_id)).sub
     (hm_p.comp ((measurable_const (a := (xM, (yM, (0 : ℝ))))).prodMk measurable_id))).sub
    ((measurable_psiFixedRKernel M hΔ0 hΔ1 t k h d xP yP b₀).sub
     (measurable_psiFixedRKernel M hΔ0 hΔ1 t k h d xM yM b₀))
  have hF0b : ∀ yvec, |F0 yvec| ≤ B := fun yvec => by
    have h1 := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d xP yP 0 yvec
    have h2 := abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d xM yM 0 yvec
    have h3 := abs_psiFixedRKernel_le M hΔ0 hΔ1 hσ t k h d xP yP b₀ yvec
    have h4 := abs_psiFixedRKernel_le M hΔ0 hΔ1 hσ t k h d xM yM b₀ yvec
    dsimp only [F0, B]
    have ha1 := abs_sub (psiShiftKernel M Δ t k h d xP yP 0 yvec - psiShiftKernel M Δ t k h d xM yM 0 yvec)
      (psiFixedRKernel M Δ σ t k h d xP yP b₀ yvec - psiFixedRKernel M Δ σ t k h d xM yM b₀ yvec)
    have ha2 := abs_sub (psiShiftKernel M Δ t k h d xP yP 0 yvec) (psiShiftKernel M Δ t k h d xM yM 0 yvec)
    have ha3 := abs_sub (psiFixedRKernel M Δ σ t k h d xP yP b₀ yvec) (psiFixedRKernel M Δ σ t k h d xM yM b₀ yvec)
    linarith
  have hg_eq : ∀ z : Fin (k + 1) → ℝ,
      gaussWeightedConv σ F0 0 z = Δψ (z 0) (fun i => z i.succ) - Δψ b₀ (fun i => z i.succ) := fun z => by
    simp only [Δψ]
    have hp1 := psi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d xP yP 0 z
    have hp2 := psi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d xM yM 0 z
    simp only [zero_add] at hp1 hp2
    have hf1 := psi1_fixedR_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d xP yP b₀ z
    have hf2 := psi1_fixedR_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d xM yM b₀ z
    rw [hp1, hp2, hf1, hf2]
    simp only [gaussWeightedConv, Nat.succ_pos, ↓reduceDIte, Pi.zero_apply, mul_zero, add_zero]
    have hi : ∀ (G : (Fin (k + 1) → ℝ) → ℝ), Measurable G → (∀ yvec, |G yvec| ≤ B) →
        Integrable (fun yvec => G yvec * gaussKernelProd σ z yvec) volume := fun G hGm hGb =>
      ((integrable_gaussKernelProd z).const_mul B).mono'
        (hGm.mul (by unfold gaussKernelProd; fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun yvec => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernelProd_nonneg σ z yvec)]
          exact mul_le_mul_of_nonneg_right (hGb yvec) (gaussKernelProd_nonneg σ z yvec))
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hi1 := hi (psiShiftKernel M Δ t k h d xP yP 0)
      (hm_p.comp ((measurable_const (a := (xP, (yP, (0 : ℝ))))).prodMk measurable_id))
      (fun yvec => (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d xP yP 0 yvec).trans (by dsimp only [B]; linarith))
    have hi2 := hi (psiShiftKernel M Δ t k h d xM yM 0)
      (hm_p.comp ((measurable_const (a := (xM, (yM, (0 : ℝ))))).prodMk measurable_id))
      (fun yvec => (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d xM yM 0 yvec).trans (by dsimp only [B]; linarith))
    have hi3 := hi (psiFixedRKernel M Δ σ t k h d xP yP b₀)
      (measurable_psiFixedRKernel M hΔ0 hΔ1 t k h d xP yP b₀)
      (fun yvec => (abs_psiFixedRKernel_le M hΔ0 hΔ1 hσ t k h d xP yP b₀ yvec).trans (by dsimp only [B]; linarith))
    have hi4 := hi (psiFixedRKernel M Δ σ t k h d xM yM b₀)
      (measurable_psiFixedRKernel M hΔ0 hΔ1 t k h d xM yM b₀)
      (fun yvec => (abs_psiFixedRKernel_le M hΔ0 hΔ1 hσ t k h d xM yM b₀ yvec).trans (by dsimp only [B]; linarith))
    have h12 : Integrable (fun yvec =>
        psiShiftKernel M Δ t k h d xP yP 0 yvec * gaussKernelProd σ z yvec -
        psiShiftKernel M Δ t k h d xM yM 0 yvec * gaussKernelProd σ z yvec) volume := hi1.sub hi2
    have h34 : Integrable (fun yvec =>
        psiFixedRKernel M Δ σ t k h d xP yP b₀ yvec * gaussKernelProd σ z yvec -
        psiFixedRKernel M Δ σ t k h d xM yM b₀ yvec * gaussKernelProd σ z yvec) volume := hi3.sub hi4
    rw [← integral_sub hi1 hi2, ← integral_sub hi3 hi4, ← integral_sub h12 h34]
    refine integral_congr_ae (Eventually.of_forall fun yvec => by dsimp only [F0]; ring)
  have hcont_Δψ : Continuous (fun z : Fin (k + 1) → ℝ => Δψ (z 0) (fun i => z i.succ)) := by
    have hfun : (fun z : Fin (k + 1) → ℝ => Δψ (z 0) (fun i => z i.succ)) =
        fun z => gaussWeightedConv σ (psiShiftKernel M Δ t k h d xP yP 0) 0 z -
          gaussWeightedConv σ (psiShiftKernel M Δ t k h d xM yM 0) 0 z := by
      funext z; simp only [Δψ]
      have h1 := psi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d xP yP 0 z
      have h2 := psi1_eq_gaussWeightedConv M hΔ0 hΔ1 hσ t k h d xM yM 0 z
      simp only [zero_add] at h1 h2; rw [h1, h2]
    rw [hfun]
    exact (continuous_gaussWeightedConv hσ (F₁ := 0) (Nat.cast_nonneg k)
      (hm_p.comp ((measurable_const (a := (xP, (yP, (0 : ℝ))))).prodMk measurable_id)) measurable_const
      (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d xP yP 0) (fun _ => by simp)).sub
      (continuous_gaussWeightedConv hσ (F₁ := 0) (Nat.cast_nonneg k)
      (hm_p.comp ((measurable_const (a := (xM, (yM, (0 : ℝ))))).prodMk measurable_id)) measurable_const
      (abs_psiShiftKernel_le M hΔ0 hΔ1 t k h d xM yM 0) (fun _ => by simp))
  have hall_Ωab : ∀ (a b : ℝ) (c : Fin k → ℝ), (a, b) ∈ Ωab → c ∈ OmegaC k d → Δψ a c = Δψ b c := by
    intro a b c hab hc
    let G : (ℝ × ℝ) × (Fin k → ℝ) → ℝ := fun q => Δψ q.1.1 q.2 - Δψ q.1.2 q.2
    have hc1 : Continuous (fun q : (ℝ × ℝ) × (Fin k → ℝ) => (Fin.cons q.1.1 q.2 : Fin (k + 1) → ℝ)) :=
      continuous_pi fun j : Fin (k + 1) =>
        Fin.cases (motive := fun j => Continuous (fun q : (ℝ × ℝ) × (Fin k → ℝ) => (Fin.cons q.1.1 q.2 : Fin (k + 1) → ℝ) j))
          (by simpa only [Fin.cons_zero] using continuous_fst.comp continuous_fst)
          (fun i => by simpa only [Fin.cons_succ] using (continuous_apply i).comp continuous_snd) j
    have hc2 : Continuous (fun q : (ℝ × ℝ) × (Fin k → ℝ) => (Fin.cons q.1.2 q.2 : Fin (k + 1) → ℝ)) :=
      continuous_pi fun j : Fin (k + 1) =>
        Fin.cases (motive := fun j => Continuous (fun q : (ℝ × ℝ) × (Fin k → ℝ) => (Fin.cons q.1.2 q.2 : Fin (k + 1) → ℝ) j))
          (by simpa only [Fin.cons_zero] using continuous_snd.comp continuous_fst)
          (fun i => by simpa only [Fin.cons_succ] using (continuous_apply i).comp continuous_snd) j
    have hGc : Continuous G := by
      have heqG : G = fun q => (fun z : Fin (k + 1) → ℝ => Δψ (z 0) (fun i => z i.succ)) (Fin.cons q.1.1 q.2) -
          (fun z : Fin (k + 1) → ℝ => Δψ (z 0) (fun i => z i.succ)) (Fin.cons q.1.2 q.2) := by
        funext q; simp only [G, Fin.cons_zero, Fin.cons_succ]
      rw [heqG]
      exact (hcont_Δψ.comp hc1).sub (hcont_Δψ.comp hc2)
    have hprod_ae : ∀ᵐ q ∂((volume.restrict Ωab).prod (volume.restrict (OmegaC k d))), G q = 0 := by
      have hsw_ae : ∀ᵐ q ∂((volume.restrict (OmegaC k d)).prod (volume.restrict Ωab)),
          Δψ q.2.1 q.1 - Δψ q.2.2 q.1 = 0 := by
        have hmeas_G : MeasurableSet {q : (Fin k → ℝ) × ℝ × ℝ | Δψ q.2.1 q.1 - Δψ q.2.2 q.1 = 0} :=
          measurableSet_eq_fun (measurable_comp_eq_5c hGc.measurable measurable_swap (fun _ => rfl))
            (measurable_const (a := (0 : ℝ)))
        rw [Measure.ae_prod_iff_ae_ae hmeas_G]
        filter_upwards [hΩab_ae] with c' hc'
        filter_upwards [hc'] with p hp
        linarith
      exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hsw_ae
    have hpr : (volume.restrict Ωab).prod (volume.restrict (OmegaC k d)) =
        (volume : Measure ((ℝ × ℝ) × (Fin k → ℝ))).restrict (Ωab ×ˢ OmegaC k d) := by
      rw [Measure.prod_restrict]; rfl
    rw [hpr] at hprod_ae
    by_contra hne
    have hGne : G ((a, b), c) ≠ 0 := sub_ne_zero.mpr hne
    have hGpos : 0 < |G ((a, b), c)| := abs_pos.mpr hGne
    rcases Metric.continuous_iff.mp hGc ((a, b), c) (|G ((a, b), c)| / 2) (by positivity) with ⟨δ1, hδ1, hb1⟩
    rcases Metric.isOpen_iff.mp (hΩab_open.prod (isOpen_OmegaC k d)) ((a, b), c) ⟨hab, hc⟩ with ⟨δ2, hδ2, hb2⟩
    let δ := min δ1 δ2
    have hδ : 0 < δ := lt_min hδ1 hδ2
    have hBsub : Metric.ball ((a, b), c) δ ⊆ Ωab ×ˢ OmegaC k d :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans hb2
    have hBpos : 0 < volume (Metric.ball ((a, b), c) δ) :=
      Metric.isOpen_ball.measure_pos volume ⟨((a, b), c), Metric.mem_ball_self hδ⟩
    have hBne : volume.restrict (Metric.ball ((a, b), c) δ) ≠ 0 := by
      intro h0
      have : volume.restrict (Metric.ball ((a, b), c) δ) Set.univ = 0 := by rw [h0]; rfl
      rw [Measure.restrict_apply_univ] at this; exact hBpos.ne' this
    haveI : NeZero (volume.restrict (Metric.ball ((a, b), c) δ)) := ⟨hBne⟩
    have h1 : ∀ᵐ q ∂(volume.restrict (Metric.ball ((a, b), c) δ)), G q = 0 :=
      ae_mono (Measure.restrict_mono hBsub le_rfl) hprod_ae
    have h2 : ∀ᵐ q ∂(volume.restrict (Metric.ball ((a, b), c) δ)), q ∈ Metric.ball ((a, b), c) δ :=
      ae_restrict_mem Metric.isOpen_ball.measurableSet
    rcases (h1.and h2).exists with ⟨q, hq0, hqB⟩
    have hdq := hb1 q (lt_of_lt_of_le (Metric.mem_ball.mp hqB) (min_le_left _ _))
    rw [Real.dist_eq, hq0, zero_sub, abs_neg] at hdq
    linarith
  let U : Set (Fin (k + 1) → ℝ) := Set.univ.pi (Fin.cases (Ioo 0 (1 - Δ)) (fun j => I_mid (d j)))
  have hU_open : IsOpen U := isOpen_set_pi finite_univ fun j _ =>
    Fin.cases isOpen_Ioo (fun _ => isOpen_Ioo) j
  have hU_ne : U.Nonempty := by
    rcases OmegaC_nonempty hΔ0 hd with ⟨c0, hc0⟩
    refine ⟨Fin.cons ((1 - Δ) / 2) c0, fun j _ => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]; constructor <;> linarith
    · simpa only [Fin.cons_succ] using hc0 i trivial
  have hzero_U : ∀ z ∈ U, gaussWeightedConv σ F0 0 z = 0 := fun z hz => by
    rw [hg_eq]
    have hz0 : z 0 ∈ Ioo 0 (1 - Δ) := hz 0 trivial
    have hzc : (fun i => z i.succ) ∈ OmegaC k d := fun i _ => hz i.succ trivial
    have hmem_Ω : (z 0, b₀) ∈ Ωab :=
      ⟨by dsimp only [b₀]; linarith, by dsimp only [b₀]; linarith [hz0.1],
       hz0.2, by dsimp only [b₀]; linarith [hz0.1], by dsimp only [b₀]; linarith [hz0.2]⟩
    linarith [hall_Ωab (z 0) b₀ (fun i => z i.succ) hmem_Ω hzc]
  have hall_z := gaussWeightedConv_eq_zero_of_open hσ hB (F₁ := 0) hF0m measurable_const hF0b
    (fun _ => by simpa using hB) hU_open hU_ne hzero_U
  have hΔψ_const : ∀ (r : ℝ) (u : Fin k → ℝ), Δψ r u = Δψ b₀ u := fun r u => by
    have hz := hall_z (Fin.cons r u)
    rw [hg_eq] at hz
    simp only [Fin.cons_zero, Fin.cons_succ] at hz
    linarith
  have hPM_eq : PhiTot M Δ σ t k h d xM yM = PhiTot M Δ σ t k h d xP yP := by
    funext ⟨r1, r2, u⟩
    have hd := hdiff_eq r1 r2 u
    rw [hΔψ_const r1 u, hΔψ_const r2 u, sub_self] at hd
    linarith
  rw [ae_iff, Measure.restrict_apply' (measurableSet_RSet Δ), RSet]
  have hsub : {p | ¬PhiTot M Δ σ t k h d p.1 p.2 = PhiTot M Δ σ t k h d xP yP} ∩ (RPlus Δ ∪ RMinus Δ) =
      ({p | ¬PhiTot M Δ σ t k h d p.1 p.2 = PhiTot M Δ σ t k h d xP yP} ∩ RPlus Δ) ∪
      ({p | ¬PhiTot M Δ σ t k h d p.1 p.2 = PhiTot M Δ σ t k h d xP yP} ∩ RMinus Δ) :=
    inter_union_distrib_left _ _ _
  rw [hsub]
  refine measure_union_null ?_ ?_
  · rw [ae_iff, Measure.restrict_apply' (measurableSet_RPlus Δ)] at hConstP; exact hConstP
  · rw [hPM_eq] at hConstM
    rw [ae_iff, Measure.restrict_apply' (measurableSet_RMinus Δ)] at hConstM; exact hConstM

-- Combined per-slice collapse: for a fixed good `(h, d)`, `PhiTot` is a.e. constant on all of `RSet Δ`!
private lemma slice_const_RSet (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (t k : ℕ) (h : History t) (hpi : 0 < piWeight M t h)
    (d : Fin k → ℝ) (hd : ∀ j, d j ∈ DSet Δ)
    (hGF_d : ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ xy ∂(volume.restrict (RSet Δ)), (xy, Phi k d c) ∈ GoodFut M Δ ν t k h)
    (hIC1_d : ∀ qp : QParam ν, ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons (q.2, q.1.2) (Phi k d c))
          (Fin.cons q.1 (Phi k d c)) ≤
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons q.1 (Phi k d c))
          (Fin.cons q.1 (Phi k d c)))
    (hIC2_d : ∀ qp : QParam ν, ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod (volume.restrict (Ioo (-1 : ℝ) 1))),
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons q.1 (Phi k d c))
          (Fin.cons q.1 (Phi k d c)) ≤
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons (q.1.1, q.2) (Phi k d c))
          (Fin.cons q.1 (Phi k d c)))
    (hTie_d : ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
      ∀ᵐ q ∂((volume.restrict (Ioo (-1 + Δ) (1 - Δ))).prod
          ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 1)))),
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.2.1, q.1) (Phi k d c))
          (Fin.cons (q.1, q.1) (Phi k d c)) ≤
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.1, q.1) (Phi k d c))
          (Fin.cons (q.1, q.1) (Phi k d c)) ∧
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.1, q.1) (Phi k d c))
          (Fin.cons (q.1, q.1) (Phi k d c)) ≤
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.1, q.2.2) (Phi k d c))
          (Fin.cons (q.1, q.1) (Phi k d c))) :
    ∃ (val : ℝ × ℝ × (Fin k → ℝ) → ℝ),
      ∀ᵐ p ∂(volume.restrict (RSet Δ)), PhiTot M Δ (ν / 2) t k h d p.1 p.2 = val := by
  have hσ : 0 < ν / 2 := by positivity
  obtain ⟨vP, hvP⟩ := ae_const_on_open_connected_of_boxes (isOpen_RPlus Δ)
    (convex_RPlus Δ).isPreconnected (RPlus_nonempty hΔ0 hΔ1)
    (fun p : ℝ × ℝ => PhiTot M Δ (ν / 2) t k h d p.1 p.2)
    (fun a b c_y d_y hab hcd hsub => box_ic_from_slice M hΔ0 hΔ1 hν t k h hpi d hd hab hcd
      (hsub.trans subset_union_left) hGF_d hIC1_d hIC2_d)
  obtain ⟨vM, hvM⟩ := ae_const_on_open_connected_of_boxes (isOpen_RMinus Δ)
    (convex_RMinus Δ).isPreconnected (RMinus_nonempty hΔ0 hΔ1)
    (fun p : ℝ × ℝ => PhiTot M Δ (ν / 2) t k h d p.1 p.2)
    (fun a b c_y d_y hab hcd hsub => box_ic_from_slice M hΔ0 hΔ1 hν t k h hpi d hd hab hcd
      (hsub.trans subset_union_right) hGF_d hIC1_d hIC2_d)
  have hneP : volume.restrict (RPlus Δ) ≠ 0 := by
    intro h0
    have hpos : 0 < volume (RPlus Δ) := (isOpen_RPlus Δ).measure_pos volume (RPlus_nonempty hΔ0 hΔ1)
    have : volume.restrict (RPlus Δ) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_univ] at this; exact hpos.ne' this
  have hneM : volume.restrict (RMinus Δ) ≠ 0 := by
    intro h0
    have hpos : 0 < volume (RMinus Δ) := (isOpen_RMinus Δ).measure_pos volume (RMinus_nonempty hΔ0 hΔ1)
    have : volume.restrict (RMinus Δ) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_univ] at this; exact hpos.ne' this
  haveI : NeZero (volume.restrict (RPlus Δ)) := ⟨hneP⟩
  haveI : NeZero (volume.restrict (RMinus Δ)) := ⟨hneM⟩
  rcases hvP.exists with ⟨⟨xP, yP⟩, hxP⟩
  rcases hvM.exists with ⟨⟨xM, yM⟩, hxM⟩
  have hConstP : ∀ᵐ p ∂(volume.restrict (RPlus Δ)),
      PhiTot M Δ (ν / 2) t k h d p.1 p.2 = PhiTot M Δ (ν / 2) t k h d xP yP :=
    hvP.mono fun _ hp => hp.trans hxP.symm
  have hConstM : ∀ᵐ p ∂(volume.restrict (RMinus Δ)),
      PhiTot M Δ (ν / 2) t k h d p.1 p.2 = PhiTot M Δ (ν / 2) t k h d xM yM :=
    hvM.mono fun _ hp => hp.trans hxM.symm
  have hDiag0 := stepE_tie_bridge M hΔ0 hΔ1 hν t k h hpi d hd hGF_d hTie_d hConstP hConstM
  have hIC1_d0 := hIC1_d QParam.dirac0
  have hIC2_d0 := hIC2_d QParam.dirac0
  rw [qpConvGauss_dirac0 hσ] at hIC1_d0 hIC2_d0
  exact ⟨PhiTot M Δ (ν / 2) t k h d xP yP,
    stepE_glue_RSet M hΔ0 hΔ1 hν t k h hpi d hd hGF_d hIC1_d0 hIC2_d0 hConstP hConstM hDiag0⟩

-- ============================================================================
-- Section 5C.3: Step F (Countable Dense Extension) & Inductive Step
-- ============================================================================

private lemma ae_swap12 {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {ξ : Measure γ} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ]
    {P : α × β × γ → Prop} (hP : ∀ᵐ q ∂(μ.prod (ν.prod ξ)), P q) :
    ∀ᵐ b ∂ν, ∀ᵐ q ∂(μ.prod ξ), P (q.1, b, q.2) := by
  let re : β × α × γ → α × β × γ := fun p => (p.2.1, p.1, p.2.2)
  have hmp : MeasurePreserving re (ν.prod (μ.prod ξ)) (μ.prod (ν.prod ξ)) := by
    have heq : re = (MeasurableEquiv.prodAssoc : (α × β) × γ → _) ∘
        (Prod.map Prod.swap id) ∘
        (MeasurableEquiv.prodAssoc : (β × α) × γ ≃ᵐ _).symm := by
      funext ⟨b, a, c⟩; rfl
    rw [heq]
    exact (measurePreserving_prodAssoc _ _ _).comp
      (((Measure.measurePreserving_swap).prod (MeasurePreserving.id _)).comp
        (measurePreserving_prodAssoc _ _ _).symm)
  exact Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae hP)

private lemma ae_Phi_swap12 {Δ : ℝ} (hΔ0 : 0 < Δ) {k : ℕ}
    {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ξ : Measure γ} [SigmaFinite μ] [SigmaFinite ξ]
    {P : α × (Fin k → ℝ × ℝ) × γ → Prop}
    (hP : ∀ᵐ q ∂(μ.prod ((Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)).prod ξ)), P q) :
    ∀ᵐ d ∂(Measure.pi fun _ : Fin k => volume.restrict (DSet Δ)),
      ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
        ∀ᵐ q ∂(μ.prod ξ), P (q.1, Phi k d c, q.2) := by
  let Q : (Fin k → ℝ × ℝ) → Prop := fun w => ∀ᵐ q ∂(μ.prod ξ), P (q.1, w, q.2)
  have h1 : ∀ᵐ w ∂(Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)), Q w := ae_swap12 hP
  exact ae_Phi_of_ae_pi_RSet hΔ0 (P := Q) h1

private lemma ae_Phi_swap {Δ : ℝ} (hΔ0 : 0 < Δ) {k : ℕ}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {P : α × (Fin k → ℝ × ℝ) → Prop}
    (hP : ∀ᵐ p ∂(μ.prod (Measure.pi fun _ : Fin k => volume.restrict (RSet Δ))), P p) :
    ∀ᵐ d ∂(Measure.pi fun _ : Fin k => volume.restrict (DSet Δ)),
      ∀ᵐ c ∂(volume.restrict (OmegaC k d)),
        ∀ᵐ a ∂μ, P (a, Phi k d c) :=
  ae_Phi_of_ae_pi_RSet hΔ0 (P := fun w => ∀ᵐ a ∂μ, P (a, w))
    (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hP))

-- Helper: transform `(GF)`, `(IC1)`, `(IC2)`, `(Tie)` to `d`-slices and apply `slice_const_RSet`
private lemma ih_step_D_const (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    {t k : ℕ} (h : History t) (hpi : 0 < piWeight M t h)
    (hGF_h : ∀ᵐ p ∂((volume.restrict (RSet Δ)).prod
        (Measure.pi fun _ : Fin k => volume.restrict (RSet Δ))), p ∈ GoodFut M Δ ν t k h)
    (hIC1_h : ∀ qp : QParam ν,
      ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod
        ((Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)).prod
          (volume.restrict (Ioo (-1 : ℝ) 1)))),
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons (q.2.2, q.1.2) q.2.1)
          (Fin.cons q.1 q.2.1) ≤
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons q.1 q.2.1)
          (Fin.cons q.1 q.2.1))
    (hIC2_h : ∀ qp : QParam ν,
      ∀ᵐ q ∂((volume.restrict (RSet Δ)).prod
        ((Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)).prod
          (volume.restrict (Ioo (-1 : ℝ) 1)))),
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons q.1 q.2.1)
          (Fin.cons q.1 q.2.1) ≤
        condUtil M (qpConvGauss qp (ν / 2)) t (k + 1) h (Fin.cons (q.1.1, q.2.2) q.2.1)
          (Fin.cons q.1 q.2.1))
    (hTie_h : ∀ᵐ q ∂((volume.restrict (Ioo (-1 + Δ) (1 - Δ))).prod
        ((Measure.pi fun _ : Fin k => volume.restrict (RSet Δ)).prod
          ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 1))))),
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.2.2.1, q.1) q.2.1)
          (Fin.cons (q.1, q.1) q.2.1) ≤
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.1, q.1) q.2.1)
          (Fin.cons (q.1, q.1) q.2.1) ∧
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.1, q.1) q.2.1)
          (Fin.cons (q.1, q.1) q.2.1) ≤
        condUtil M (gaussMeasure (ν / 2)) t (k + 1) h (Fin.cons (q.1, q.2.2.2) q.2.1)
          (Fin.cons (q.1, q.1) q.2.1)) :
    ∀ᵐ d ∂(Measure.pi fun _ : Fin k => volume.restrict (DSet Δ)), (∀ j, d j ∈ DSet Δ) ∧
      ∃ val : ℝ × ℝ × (Fin k → ℝ) → ℝ,
        ∀ᵐ xy ∂(volume.restrict (RSet Δ)), PhiTot M Δ (ν / 2) t k h d xy.1 xy.2 = val := by
  have hGF_d := ae_Phi_swap hΔ0 hGF_h
  have hIC1_d := ae_all_iff.mpr fun qp => ae_Phi_swap12 hΔ0 (hIC1_h qp)
  have hIC2_d := ae_all_iff.mpr fun qp => ae_Phi_swap12 hΔ0 (hIC2_h qp)
  have hTie_d := ae_Phi_swap12 hΔ0 hTie_h
  have hpi_D : (Measure.pi fun _ : Fin k => volume.restrict (DSet Δ)) =
      (volume : Measure (Fin k → ℝ)).restrict (Set.univ.pi fun _ : Fin k => DSet Δ) :=
    (Measure.restrict_pi_pi _ _).symm
  have hmemD : ∀ᵐ d ∂(Measure.pi fun _ : Fin k => volume.restrict (DSet Δ)), ∀ j, d j ∈ DSet Δ := by
    rw [hpi_D]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => (isOpen_DSet Δ).measurableSet)]
      with d hd j; exact hd j trivial
  filter_upwards [hmemD, hGF_d, hIC1_d, hIC2_d, hTie_d] with d hd hgf hic1 hic2 htie
  exact ⟨hd, slice_const_RSet M hΔ0 hΔ1 hν t k h hpi d hd hgf hic1 hic2 htie⟩

theorem ih_step (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    {t k : ℕ} (hIH : IH M Δ ν (t + 1) k) (hNE : IsTruthfulNE M Δ ν (t + (k + 1))) :
    IH M Δ ν t (k + 1) := by
  set σ := ν / 2
  have hσ : 0 < σ := by positivity
  have hGF_all := goodFut_ae_of_IH M hIH
  have hIC1_all := ae_all_iff.mpr fun qp => extract_ic1_step M hΔ0 hν hNE qp
  have hIC2_all := ae_all_iff.mpr fun qp => extract_ic2_step M hΔ0 hν hNE qp
  have hTie_all := extract_tie_step M hΔ0 hν hNE
  have hGS_meas : MeasurableSet {p : History t × (Fin (k + 1) → ℝ × ℝ) | p ∈ GoodSet M Δ ν t (k + 1)} :=
    measurableSet_GoodSet M hΔ0 hΔ1 hν t (k + 1)
  rw [IH, Measure.ae_prod_iff_ae_ae hGS_meas]
  filter_upwards [hGF_all, hIC1_all, hIC2_all, hTie_all] with h hGF_h hIC1_h hIC2_h hTie_h
  by_cases hpi : 0 < piWeight M t h
  · -- Transform `(GF)`, `(IC1)`, `(IC2)`, `(Tie)` to `d`-slices via `ih_step_D_const`
    set μD := Measure.pi fun _ : Fin k => volume.restrict (DSet Δ)
    have hpi_D : μD = (volume : Measure (Fin k → ℝ)).restrict (Set.univ.pi fun _ : Fin k => DSet Δ) :=
      (Measure.restrict_pi_pi _ _).symm
    have hD_const : ∀ᵐ d ∂μD, (∀ j, d j ∈ DSet Δ) ∧
        ∃ val : ℝ × ℝ × (Fin k → ℝ) → ℝ,
          ∀ᵐ xy ∂(volume.restrict (RSet Δ)), PhiTot M Δ σ t k h d xy.1 xy.2 = val :=
      ih_step_D_const M hΔ0 hΔ1 hν h hpi hGF_h (fun qp => hIC1_h qp hpi)
        (fun qp => hIC2_h qp hpi) (hTie_h hpi)
    -- Pick a countable dense subset `d_pick` inside the full-measure set `D'`
    let RatD := {q : Fin k → ℚ // ∀ j, (q j : ℝ) ∈ DSet Δ}
    have hex_pick : ∀ idx : RatD × ℕ,
        ∃ d : Fin k → ℝ, dist d (fun j => (idx.1.1 j : ℝ)) < 1 / (idx.2 + 1 : ℝ) ∧
          (∀ j, d j ∈ DSet Δ) ∧
          ∃ val : ℝ × ℝ × (Fin k → ℝ) → ℝ,
            ∀ᵐ xy ∂(volume.restrict (RSet Δ)), PhiTot M Δ σ t k h d xy.1 xy.2 = val := by
      rintro ⟨⟨q, hq⟩, n⟩
      let qR : Fin k → ℝ := fun j => (q j : ℝ)
      let Bopen : Set (Fin k → ℝ) :=
        Metric.ball qR (1 / (n + 1 : ℝ)) ∩ Set.univ.pi fun _ : Fin k => DSet Δ
      have hB_open : IsOpen Bopen :=
        Metric.isOpen_ball.inter (isOpen_set_pi finite_univ fun _ _ => isOpen_DSet Δ)
      have hB_ne : Bopen.Nonempty := ⟨qR, Metric.mem_ball_self (by positivity), fun j _ => hq j⟩
      have hB_pos : 0 < volume Bopen := hB_open.measure_pos volume hB_ne
      have hB_nez : volume.restrict Bopen ≠ 0 := by
        intro h0
        have : volume.restrict Bopen Set.univ = 0 := by rw [h0]; rfl
        rw [Measure.restrict_apply_univ] at this; exact hB_pos.ne' this
      haveI : NeZero (volume.restrict Bopen) := ⟨hB_nez⟩
      have hle : volume.restrict Bopen ≤ μD := by
        rw [hpi_D]; exact Measure.restrict_mono inter_subset_right le_rfl
      rcases ((ae_restrict_mem hB_open.measurableSet).and (ae_mono hle hD_const)).exists
        with ⟨d, ⟨hdB, _⟩, hdD, hval⟩
      exact ⟨d, Metric.mem_ball.mp hdB, hdD, hval⟩
    choose d_pick hd_dist hd_mem hd_val using hex_pick
    choose V_pick hV_pick using hd_val
    -- Full-measure set of `rep : Fin (k + 1) → ℝ × ℝ`
    have hA_all : ∀ᵐ xy ∂(volume.restrict (RSet Δ)),
        ∀ idx : RatD × ℕ, PhiTot M Δ σ t k h (d_pick idx) xy.1 xy.2 = V_pick idx :=
      ae_all_iff.mpr hV_pick
    have hrep_split : MeasurePreserving
        (fun rep : Fin (k + 1) → ℝ × ℝ => (rep 0, fun j : Fin k => rep j.succ))
        (Measure.pi fun _ : Fin (k + 1) => volume.restrict (RSet Δ))
        ((volume.restrict (RSet Δ)).prod (Measure.pi fun _ : Fin k => volume.restrict (RSet Δ))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => volume.restrict (RSet Δ)) 0
    have hE_ae : ∀ᵐ rep ∂(Measure.pi fun _ : Fin (k + 1) => volume.restrict (RSet Δ)),
        (rep 0, fun j : Fin k => rep j.succ) ∈ GoodFut M Δ ν t k h ∧
        ∀ idx : RatD × ℕ, PhiTot M Δ σ t k h (d_pick idx) (rep 0).1 (rep 0).2 = V_pick idx :=
      hrep_split.quasiMeasurePreserving.ae (hGF_h.and (Measure.quasiMeasurePreserving_fst.ae hA_all))
    -- On every `rep` in this full-measure set, `condUtil = V_exp` on dense `(μν, Phi (d_pick idx) c)`!
    have hrep_val : ∀ (rep : Fin (k + 1) → ℝ × ℝ),
        (rep 0, fun j : Fin k => rep j.succ) ∈ GoodFut M Δ ν t k h →
        (∀ idx : RatD × ℕ, PhiTot M Δ σ t k h (d_pick idx) (rep 0).1 (rep 0).2 = V_pick idx) →
        ∀ (qp : QParam ν) (μν : ℝ × ℝ) (idx : RatD × ℕ) (c : Fin k → ℝ),
          c ∈ OmegaC k (d_pick idx) →
          condUtil M (qpConvGauss qp σ) t (k + 1) h rep (Fin.cons μν (Phi k (d_pick idx) c)) =
            qpExp qp (k + 1) (fun z => V_pick idx (μν.1 + z 0, μν.2 + z 0, fun i => z i.succ + c i)) := by
      intro rep hgf hA qp μν idx c hcO
      have heq_rep : rep = Fin.cons (rep 0) (fun j => rep j.succ) := by
        funext j; refine Fin.cases rfl (fun _ => rfl) j
      have hdc : ∀ j, Phi k (d_pick idx) c j ∈ RSet Δ :=
        (Phi_mem_pi_RSet_iff hΔ0 (d_pick idx) c).mpr ⟨hd_mem idx, hcO⟩
      rw [heq_rep, condUtil_eq_rep M hΔ0 hΔ1 hν t k h hpi hgf hdc μν.1 μν.2 qp]
      have h1 : M.p t h (rep 0).1 (rep 0).2 +
          F_qp M Δ ν t k h (d_pick idx) c qp (rep 0).1 (rep 0).2 μν.1 +
          W_qp M Δ ν t k h (d_pick idx) c qp (rep 0).1 (rep 0).2 μν.2 =
          qpExp qp (k + 1) (fun z =>
            PhiTot M Δ σ t k h (d_pick idx) (rep 0).1 (rep 0).2
              (μν.1 + z 0, μν.2 + z 0, fun i => z i.succ + c i)) := by
        have hconst : M.p t h (rep 0).1 (rep 0).2 =
            qpExp qp (k + 1) (fun _ => M.p t h (rep 0).1 (rep 0).2) := (qpExp_const qp (k + 1) _).symm
        dsimp only [F_qp, W_qp, PhiTot, σ]
        conv_lhs => rw [hconst]
        rw [← qpExp_add, ← qpExp_add]
      rw [h1]
      congr 1; funext z
      exact congr_fun (hA idx) _
    -- Identify that constant with `barU1` by averaging over `Measure.pi fun _ => unifRSet Δ`!
    have hE_unif : ∀ᵐ rep ∂(Measure.pi fun _ : Fin (k + 1) => unifRSet Δ),
        (rep 0, fun j : Fin k => rep j.succ) ∈ GoodFut M Δ ν t k h ∧
        ∀ idx : RatD × ℕ, PhiTot M Δ σ t k h (d_pick idx) (rep 0).1 (rep 0).2 = V_pick idx := by
      haveI := isProbabilityMeasure_unifRSet hΔ0 hΔ1
      have hsc : (Measure.pi fun _ : Fin (k + 1) => unifRSet Δ) =
          ((volume (RSet Δ))⁻¹ ^ (k + 1)) • (Measure.pi fun _ : Fin (k + 1) => volume.restrict (RSet Δ)) := by
        have h1 : ∀ m : ℕ, (Measure.pi fun _ : Fin m => unifRSet Δ) =
            ((volume (RSet Δ))⁻¹ ^ m) • (Measure.pi fun _ : Fin m => volume.restrict (RSet Δ)) := by
          intro m
          induction m with
          | zero =>
            simp only [pow_zero, one_smul]
            ext s hs
            by_cases h0 : (Fin.elim0 : Fin 0 → ℝ × ℝ) ∈ s
            · have hs' : s = Set.univ := by ext x; simp [Subsingleton.elim x Fin.elim0, h0]
              simp [hs']
            · have hs' : s = ∅ := by ext x; simp [Subsingleton.elim x Fin.elim0, h0]
              simp [hs']
          | succ m ihm =>
            have mp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unifRSet Δ) 0
            have mp2 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => volume.restrict (RSet Δ)) 0
            have hsmul : (unifRSet Δ).prod (Measure.pi fun _ : Fin m => unifRSet Δ) =
                ((volume (RSet Δ))⁻¹ ^ (m + 1)) •
                ((volume.restrict (RSet Δ)).prod (Measure.pi fun _ : Fin m => volume.restrict (RSet Δ))) := by
              rw [ihm, unifRSet, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, pow_succ']
            rw [← mp1.symm.map_eq, ← mp2.symm.map_eq, hsmul, Measure.map_smul]
        exact h1 (k + 1)
      rw [hsc, ae_iff, Measure.smul_apply, smul_eq_mul, ae_iff.mp hE_ae, mul_zero]
    have hbar_eq : ∀ (qp : QParam ν) (μν : ℝ × ℝ) (idx : RatD × ℕ) (c : Fin k → ℝ),
        c ∈ OmegaC k (d_pick idx) →
        barU1 M Δ (qpConvGauss qp σ) t (k + 1) h (Fin.cons μν (Phi k (d_pick idx) c)) =
          qpExp qp (k + 1) (fun z => V_pick idx (μν.1 + z 0, μν.2 + z 0, fun i => z i.succ + c i)) := by
      intro qp μν idx c hcO
      haveI := isProbabilityMeasure_unifRSet hΔ0 hΔ1
      unfold barU1
      have hae_eq : ∀ᵐ rep ∂(Measure.pi fun _ : Fin (k + 1) => unifRSet Δ),
          condUtil M (qpConvGauss qp σ) t (k + 1) h rep (Fin.cons μν (Phi k (d_pick idx) c)) =
            qpExp qp (k + 1) (fun z => V_pick idx (μν.1 + z 0, μν.2 + z 0, fun i => z i.succ + c i)) :=
        hE_unif.mono fun rep ⟨hgf, hA⟩ => hrep_val rep hgf hA qp μν idx c hcO
      rw [integral_congr_ae hae_eq, integral_const, measureReal_univ_eq_one, one_smul]
    -- Extend from dense `{Fin.cons μν (Phi (d_pick idx) c)}` to ALL `ctx ∈ univ.pi (fun _ => RSet Δ)`!
    filter_upwards [hE_ae] with rep ⟨hgf, hA⟩ _ qp ctx hctx
    have hcont1 := continuous_condUtil_ctx hσ qp M t (k + 1) h rep
    have hcont2 := continuous_barU1_ctx hΔ0 hΔ1 hσ qp M t (k + 1) h
    let μν0 := ctx 0
    let w0 : Fin k → ℝ × ℝ := fun j => ctx j.succ
    let dc0 := PhiInv k w0
    have hμν0 : μν0 ∈ RSet Δ := hctx 0
    have hw0 : ∀ j, w0 j ∈ RSet Δ := fun j => hctx j.succ
    have hdc0 : (∀ j, dc0.1 j ∈ DSet Δ) ∧ dc0.2 ∈ OmegaC k dc0.1 :=
      (Phi_mem_pi_RSet_iff hΔ0 dc0.1 dc0.2).mp (by
        intro j
        have heq : Phi k dc0.1 dc0.2 j = w0 j := by simp [dc0, Phi, PhiInv, Phi1_Phi1Inv]
        rw [heq]; exact hw0 j)
    -- Open neighborhood around `dc0.1` inside which `dc0.2 ∈ OmegaC k d'`
    have hopen_O : IsOpen {d' : Fin k → ℝ | (∀ j, d' j ∈ DSet Δ) ∧ dc0.2 ∈ OmegaC k d'} := by
      have h1 : IsOpen {d' : Fin k → ℝ | ∀ j, d' j ∈ DSet Δ} := by
        have heq1 : {d' : Fin k → ℝ | ∀ j, d' j ∈ DSet Δ} = Set.univ.pi (fun _ : Fin k => DSet Δ) := by
          ext d'; simp
        rw [heq1]
        exact isOpen_set_pi finite_univ fun _ _ => isOpen_DSet Δ
      have h2 : IsOpen {d' : Fin k → ℝ | dc0.2 ∈ OmegaC k d'} := by
        have heq : {d' : Fin k → ℝ | dc0.2 ∈ OmegaC k d'} =
            ⋂ j : Fin k, {d' : Fin k → ℝ | |d' j| / 2 - 1 < dc0.2 j ∧ dc0.2 j < 1 - |d' j| / 2} := by
          ext d'; simp only [mem_setOf_eq, OmegaC, I_mid, mem_univ_pi, mem_Ioo, mem_iInter]
        rw [heq]
        refine isOpen_iInter_of_finite fun j =>
          (isOpen_lt ((((continuous_apply j).abs).div_const 2).sub continuous_const) continuous_const).inter
          (isOpen_lt continuous_const (continuous_const.sub (((continuous_apply j).abs).div_const 2)))
      exact h1.inter h2
    rcases Metric.isOpen_iff.mp hopen_O dc0.1 hdc0 with ⟨ε₀, hε₀, hball₀⟩
    have hseq : ∀ n : ℕ, ∃ idx : RatD × ℕ,
        dist (d_pick idx) dc0.1 < min ε₀ (1 / (n + 1 : ℝ)) := by
      intro n
      set δ := min ε₀ (1 / (n + 1 : ℝ))
      have hδ : 0 < δ := lt_min hε₀ (by positivity)
      have hq_ex : ∀ j : Fin k, ∃ q : ℚ, dist (q : ℝ) (dc0.1 j) < δ / 2 := fun j => by
        rcases exists_rat_btwn (show dc0.1 j - δ / 2 < dc0.1 j by linarith) with ⟨q, hq1, hq2⟩
        exact ⟨q, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
      choose q hq using hq_ex
      have hdist_q : dist (fun j => (q j : ℝ)) dc0.1 < δ / 2 := (dist_pi_lt_iff (by positivity)).mpr hq
      have hq_mem : ∀ j, (q j : ℝ) ∈ DSet Δ :=
        (hball₀ (Metric.mem_ball.mpr (lt_of_lt_of_le (by linarith) (min_le_left _ _)))).1
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / 2 by positivity)
      refine ⟨(⟨q, hq_mem⟩, N), ?_⟩
      calc dist (d_pick (⟨q, hq_mem⟩, N)) dc0.1
          ≤ dist (d_pick (⟨q, hq_mem⟩, N)) (fun j => (q j : ℝ)) + dist (fun j => (q j : ℝ)) dc0.1 :=
            dist_triangle _ _ _
        _ < 1 / (N + 1 : ℝ) + δ / 2 := add_lt_add (hd_dist (⟨q, hq_mem⟩, N)) hdist_q
        _ < δ / 2 + δ / 2 := by linarith
        _ = δ := by ring
    choose idx hidx using hseq
    have htend_d : Tendsto (fun n => d_pick (idx n)) atTop (𝓝 dc0.1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => lt_of_lt_of_le (hidx n) ((min_le_right _ _).trans ?_)⟩
      exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
    have hcont_Phi : Continuous (fun d' : Fin k → ℝ => (Fin.cons μν0 (Phi k d' dc0.2) : Fin (k + 1) → ℝ × ℝ)) :=
      continuous_pi fun j : Fin (k + 1) =>
        Fin.cases (motive := fun j => Continuous (fun d' : Fin k → ℝ =>
            (Fin.cons μν0 (Phi k d' dc0.2) : Fin (k + 1) → ℝ × ℝ) j))
          (by simpa only [Fin.cons_zero] using continuous_const)
          (fun i => by
            simpa only [Fin.cons_succ, Phi, Phi1] using
              (continuous_const.add ((continuous_apply i).div_const 2)).prodMk
                (continuous_const.sub ((continuous_apply i).div_const 2))) j
    have hlim_eq : Fin.cons μν0 (Phi k dc0.1 dc0.2) = ctx := by
      funext j
      refine Fin.cases rfl (fun i => ?_) j
      simp [dc0, w0, Phi, PhiInv, Phi1_Phi1Inv]
    have htend_ctx : Tendsto (fun n => Fin.cons μν0 (Phi k (d_pick (idx n)) dc0.2)) atTop (𝓝 ctx) := by
      rw [← hlim_eq]; exact (hcont_Phi.tendsto dc0.1).comp htend_d
    have h1 : Tendsto (fun n => condUtil M (qpConvGauss qp σ) t (k + 1) h rep
        (Fin.cons μν0 (Phi k (d_pick (idx n)) dc0.2))) atTop
        (𝓝 (condUtil M (qpConvGauss qp σ) t (k + 1) h rep ctx)) :=
      (hcont1.tendsto ctx).comp htend_ctx
    have h2 : Tendsto (fun n => barU1 M Δ (qpConvGauss qp σ) t (k + 1) h
        (Fin.cons μν0 (Phi k (d_pick (idx n)) dc0.2))) atTop
        (𝓝 (barU1 M Δ (qpConvGauss qp σ) t (k + 1) h ctx)) :=
      (hcont2.tendsto ctx).comp htend_ctx
    have heq_n : (fun n => condUtil M (qpConvGauss qp σ) t (k + 1) h rep
        (Fin.cons μν0 (Phi k (d_pick (idx n)) dc0.2))) =
        fun n => barU1 M Δ (qpConvGauss qp σ) t (k + 1) h
          (Fin.cons μν0 (Phi k (d_pick (idx n)) dc0.2)) := by
      funext n
      have hcO : dc0.2 ∈ OmegaC k (d_pick (idx n)) :=
        (hball₀ (lt_of_lt_of_le (hidx n) (min_le_left _ _))).2
      rw [hrep_val rep hgf hA qp μν0 (idx n) dc0.2 hcO,
        hbar_eq qp μν0 (idx n) dc0.2 hcO]
    rw [heq_n] at h1
    exact tendsto_nhds_unique h1 h2
  · exact Eventually.of_forall fun rep hpi' => absurd hpi' hpi

-- ============================================================================
-- Section 5C.4: Theorem 1 — Full Backward Induction & Root `(Blind)`
-- ============================================================================

theorem backward_induction_IH (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    {T : ℕ} (hNE : IsTruthfulNE M Δ ν T) :
    ∀ (m : ℕ), 1 ≤ m → m ≤ T → IH M Δ ν (T - m) m := by
  intro m hm1 hmT
  induction m with
  | zero => omega
  | succ m' ihm =>
    cases m' with
    | zero =>
      have hT : (T - 1) + 1 = T := by omega
      exact ih_base_one M hΔ0 hΔ1 hν (t := T - 1) (hT.symm ▸ hNE)
    | succ k =>
      have hIH_prev : IH M Δ ν (T - (k + 1)) (k + 1) := ihm (by omega) (by omega)
      have ht_succ : (T - (k + 2)) + 1 = T - (k + 1) := by omega
      have ht_tot : (T - (k + 2)) + ((k + 1) + 1) = T := by omega
      exact ih_step M hΔ0 hΔ1 hν (t := T - (k + 2)) (k := k + 1)
        (ht_succ.symm ▸ hIH_prev) (ht_tot.symm ▸ hNE)

-- Corollary (Blind): At the root t = 0 under P = gaussMeasure (ν / 2), truthful utility
-- agrees with fixed-report utility `w₀` for a.e. `ctx ∈ (RSet Δ)^T`!
theorem root_report_blind (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    {T : ℕ} (hT : 1 ≤ T) (hNE : IsTruthfulNE M Δ ν T) :
    ∃ w₀ : Fin T → ℝ × ℝ, (∀ j, w₀ j ∈ RSet Δ) ∧
      ∀ᵐ ctx ∂(Measure.pi fun _ : Fin T => volume.restrict (RSet Δ)),
        condUtil M (gaussMeasure (ν / 2)) 0 T emptyHist ctx ctx =
          condUtil M (gaussMeasure (ν / 2)) 0 T emptyHist w₀ ctx := by
  have hσ : 0 < ν / 2 := by positivity
  have hIH0 : IH M Δ ν 0 T := by
    have h0 := backward_induction_IH M hΔ0 hΔ1 hν hNE T hT le_rfl
    rwa [Nat.sub_self] at h0
  -- Show `histMeasure Δ 0 = Measure.dirac emptyHist`
  have hdirac0 : histMeasure Δ 0 = Measure.dirac emptyHist := by
    have hpi0 : ∀ (α : Type) [MeasurableSpace α] (μ : Measure α),
        (Measure.pi fun _ : Fin 0 => μ) = Measure.dirac Fin.elim0 := fun α _ μ => by
      ext s hs
      rw [Measure.dirac_apply' _ hs]
      by_cases h0 : (Fin.elim0 : Fin 0 → α) ∈ s
      · have hs' : s = Set.univ := by ext x; simp [Subsingleton.elim x Fin.elim0, h0]
        simp [hs']
      · have hs' : s = ∅ := by ext x; simp [Subsingleton.elim x Fin.elim0, h0]
        simp [hs']
    unfold histMeasure pubMeasure emptyHist emptyPubHist
    rw [hpi0 _ _, hpi0 _ _, hpi0 _ _, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac]
  have hGS_root : ∀ᵐ rep ∂(Measure.pi fun _ : Fin T => volume.restrict (RSet Δ)),
      (emptyHist, rep) ∈ GoodSet M Δ ν 0 T := by
    have hGS_meas : MeasurableSet {p : History 0 × (Fin T → ℝ × ℝ) | p ∈ GoodSet M Δ ν 0 T} :=
      measurableSet_GoodSet M hΔ0 hΔ1 hν 0 T
    rw [IH, hdirac0, Measure.ae_prod_iff_ae_ae hGS_meas] at hIH0
    by_contra hbad
    have hset_eq : {h : History 0 | ¬∀ᵐ rep ∂(Measure.pi fun _ : Fin T => volume.restrict (RSet Δ)),
        (h, rep) ∈ GoodSet M Δ ν 0 T} = Set.univ := by
      ext h
      have hh : h = emptyHist := by rcases h with ⟨r, a, b⟩; ext i <;> exact i.elim0
      subst hh; simpa using hbad
    rw [ae_iff, hset_eq, Measure.dirac_apply' emptyHist MeasurableSet.univ] at hIH0
    simp at hIH0
  have hpi_T : (Measure.pi fun _ : Fin T => volume.restrict (RSet Δ)) =
      (volume : Measure (Fin T → ℝ × ℝ)).restrict (Set.univ.pi fun _ : Fin T => RSet Δ) :=
    (Measure.restrict_pi_pi _ _).symm
  have hmem_T : ∀ᵐ rep ∂(Measure.pi fun _ : Fin T => volume.restrict (RSet Δ)),
      ∀ j, rep j ∈ RSet Δ := by
    rw [hpi_T]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_RSet Δ)]
      with rep hrep j; exact hrep j trivial
  have hne_T : (Measure.pi fun _ : Fin T => volume.restrict (RSet Δ)) ≠ 0 := by
    intro h0
    have hpos : 0 < volume (RSet Δ) := (isOpen_RSet Δ).measure_pos volume
      (let ⟨p, hp⟩ := RPlus_nonempty hΔ0 hΔ1; ⟨p, Or.inl hp⟩)
    have h1 : (Measure.pi fun _ : Fin T => volume.restrict (RSet Δ)) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.pi_univ] at h1
    simp only [Measure.restrict_apply_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact (pow_ne_zero T hpos.ne') h1
  haveI : NeZero (Measure.pi fun _ : Fin T => volume.restrict (RSet Δ)) := ⟨hne_T⟩
  rcases (hGS_root.and hmem_T).exists with ⟨w₀, hw₀_gs, hw₀_mem⟩
  refine ⟨w₀, hw₀_mem, ?_⟩
  filter_upwards [hGS_root, hmem_T] with ctx hctx_gs hctx_mem
  have hpi0 : 0 < piWeight M 0 emptyHist := by simp [piWeight]
  have h1 := hctx_gs hpi0 QParam.dirac0 ctx hctx_mem
  have h2 := hw₀_gs hpi0 QParam.dirac0 ctx hctx_mem
  rw [qpConvGauss_dirac0 hσ] at h1 h2
  exact h1.trans h2.symm

end

end FrontierRL.StrategicBandits525

end Stage5C_Induction

-- ============================================================================
-- Stage6_Theorem2_Kuhn
-- ============================================================================

section Stage6_Theorem2_Kuhn

namespace FrontierRL.StrategicBandits525

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real Topology BigOperators Classical

noncomputable section

-- ============================================================================
-- Section 6.1: Jittered Zigzag Non-Transitive Bandit Dice (Theorem 2)
-- ============================================================================

def zigzagRho (Δ : ℝ) (r s : ℕ) : ℝ :=
  min ((r : ℝ) / (s : ℝ) - Δ) (1 - (r : ℝ) / (s : ℝ)) / 8

def zigzagMeff (Δ : ℝ) (r s : ℕ) : ℝ :=
  1 - 2 * zigzagRho Δ r s

def zigzagDeff (Δ : ℝ) (r s : ℕ) : ℝ :=
  ((r : ℝ) / (s : ℝ)) * zigzagMeff Δ r s

def zigzagC0 (Δ : ℝ) (r s : ℕ) : ℝ :=
  zigzagMeff Δ r s / (2 * (s : ℝ)) * ((r : ℝ) - (s : ℝ) + 1)

def zigzagIdx (r s : ℕ) (a : Fin (r + s)) : ℤ :=
  (a.1 : ℤ) - ((s : ℤ) - 1)

def zigzagTau (r s : ℕ) : Fin (r + s) ≃ Fin (r + s) where
  toFun a := if h : a.1 < s then ⟨a.1 + r, by omega⟩ else ⟨a.1 - s, by omega⟩
  invFun b := if h : b.1 < r then ⟨b.1 + s, by omega⟩ else ⟨b.1 - r, by omega⟩
  left_inv a := by
    ext
    by_cases h : a.1 < s
    · simp only [h, ↓reduceDIte]
      have hnot : ¬a.1 + r < r := by omega
      simp only [hnot, ↓reduceDIte]; omega
    · simp only [h, ↓reduceDIte]
      have hlt : a.1 - s < r := by omega
      simp only [hlt, ↓reduceDIte]; omega
  right_inv b := by
    ext
    by_cases h : b.1 < r
    · simp only [h, ↓reduceDIte]
      have hnot : ¬b.1 + s < s := by omega
      simp only [hnot, ↓reduceDIte]; omega
    · simp only [h, ↓reduceDIte]
      have hlt : b.1 - r < s := by omega
      simp only [hlt, ↓reduceDIte]; omega

def zigzagZ (Δ : ℝ) (r s : ℕ) (a : Fin (r + s)) : ℝ :=
  zigzagMeff Δ r s / (s : ℝ) * (zigzagIdx r s a : ℝ) - zigzagC0 Δ r s

lemma zigzagRho_pos {Δ : ℝ} {r s : ℕ} (hrs : r < s) (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) :
    0 < zigzagRho Δ r s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hlt1 : (r : ℝ) / (s : ℝ) < 1 := (div_lt_one hs_pos).mpr (by exact_mod_cast hrs)
  unfold zigzagRho
  have hmin : 0 < min ((r : ℝ) / (s : ℝ) - Δ) (1 - (r : ℝ) / (s : ℝ)) :=
    lt_min (by linarith) (by linarith)
  linarith

lemma zigzag_param_ineqs {Δ : ℝ} {r s : ℕ} (hΔ0 : 0 < Δ) (hrs : r < s)
    (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) :
    0 < zigzagRho Δ r s ∧
    0 < zigzagMeff Δ r s ∧
    Δ < zigzagDeff Δ r s - zigzagRho Δ r s / 2 ∧
    zigzagDeff Δ r s + zigzagRho Δ r s / 2 < 1 ∧
    Δ < zigzagMeff Δ r s - zigzagRho Δ r s / 2 ∧
    zigzagMeff Δ r s + zigzagRho Δ r s / 2 < 1 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hq_pos : 0 < (r : ℝ) / (s : ℝ) := lt_trans hΔ0 hΔ_lt
  have hq_lt1 : (r : ℝ) / (s : ℝ) < 1 := (div_lt_one hs_pos).mpr (by exact_mod_cast hrs)
  have hρ_pos : 0 < zigzagRho Δ r s := zigzagRho_pos hrs hΔ_lt
  have hρ_le1 : zigzagRho Δ r s ≤ ((r : ℝ) / (s : ℝ) - Δ) / 8 := by
    unfold zigzagRho; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hρ_le2 : zigzagRho Δ r s ≤ (1 - (r : ℝ) / (s : ℝ)) / 8 := by
    unfold zigzagRho; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hρ_lt_quarter : zigzagRho Δ r s < 1 / 8 := by linarith
  have hMeff_pos : 0 < zigzagMeff Δ r s := by unfold zigzagMeff; linarith
  have hDeff_eq : zigzagDeff Δ r s = (r : ℝ) / (s : ℝ) - 2 * ((r : ℝ) / (s : ℝ)) * zigzagRho Δ r s := by
    unfold zigzagDeff zigzagMeff; ring
  have h2qρ : 2 * ((r : ℝ) / (s : ℝ)) * zigzagRho Δ r s < 2 * zigzagRho Δ r s := by nlinarith
  have hDeff_lt_Meff : zigzagDeff Δ r s < zigzagMeff Δ r s := by
    unfold zigzagDeff; nlinarith
  refine ⟨hρ_pos, hMeff_pos, ?_, ?_, ?_, ?_⟩
  · linarith
  · unfold zigzagMeff at *; linarith
  · linarith
  · unfold zigzagMeff; linarith

lemma zigzagZ_bounds {Δ : ℝ} {r s : ℕ} (hΔ0 : 0 < Δ) (hrs : r < s)
    (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) (a : Fin (r + s)) :
    -1 + 2 * zigzagRho Δ r s < zigzagZ Δ r s a ∧
      zigzagZ Δ r s a < 1 - 2 * zigzagRho Δ r s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hM_pos : 0 < zigzagMeff Δ r s := (zigzag_param_ineqs hΔ0 hrs hΔ_lt).2.1
  have ha_ge : (0 : ℝ) ≤ (a.1 : ℝ) := Nat.cast_nonneg a.1
  have ha_le : (a.1 : ℝ) ≤ (r : ℝ) + (s : ℝ) - 1 := by
    have : a.1 + 1 ≤ r + s := a.2
    have hcast : (a.1 : ℝ) + 1 ≤ (r : ℝ) + (s : ℝ) := by exact_mod_cast this
    linarith
  have hidx : (zigzagIdx r s a : ℝ) = (a.1 : ℝ) - (s : ℝ) + 1 := by
    unfold zigzagIdx; push_cast; ring
  have hz_eq : zigzagZ Δ r s a =
      zigzagMeff Δ r s / (2 * (s : ℝ)) * (2 * (a.1 : ℝ) - (r : ℝ) - (s : ℝ) + 1) := by
    unfold zigzagZ zigzagC0
    rw [hidx]; field_simp; ring
  have hr_lt_s : (r : ℝ) < (s : ℝ) := by exact_mod_cast hrs
  have hcoeff_pos : 0 < zigzagMeff Δ r s / (2 * (s : ℝ)) := by positivity
  have hlo : -(2 * (s : ℝ)) < 2 * (a.1 : ℝ) - (r : ℝ) - (s : ℝ) + 1 := by linarith
  have hhi : 2 * (a.1 : ℝ) - (r : ℝ) - (s : ℝ) + 1 < 2 * (s : ℝ) := by linarith
  have hlt1 : zigzagMeff Δ r s / (2 * (s : ℝ)) * (-(2 * (s : ℝ))) < zigzagZ Δ r s a := by
    rw [hz_eq]; exact mul_lt_mul_of_pos_left hlo hcoeff_pos
  have hlt2 : zigzagZ Δ r s a < zigzagMeff Δ r s / (2 * (s : ℝ)) * (2 * (s : ℝ)) := by
    rw [hz_eq]; exact mul_lt_mul_of_pos_left hhi hcoeff_pos
  have hc1 : zigzagMeff Δ r s / (2 * (s : ℝ)) * (-(2 * (s : ℝ))) = -zigzagMeff Δ r s := by
    field_simp
  have hc2 : zigzagMeff Δ r s / (2 * (s : ℝ)) * (2 * (s : ℝ)) = zigzagMeff Δ r s := by
    field_simp
  rw [hc1] at hlt1; rw [hc2] at hlt2
  unfold zigzagMeff at hlt1 hlt2
  exact ⟨by linarith, by linarith⟩

lemma zigzagZ_tau_sub_pos {Δ : ℝ} {r s : ℕ}
    {a : Fin (r + s)} (ha : a.1 < s) :
    zigzagZ Δ r s (zigzagTau r s a) - zigzagZ Δ r s a = zigzagDeff Δ r s := by
  have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have htau : (zigzagTau r s a).1 = a.1 + r := by simp [zigzagTau, ha]
  unfold zigzagZ zigzagDeff zigzagIdx
  rw [htau]
  push_cast
  field_simp
  ring

lemma zigzagZ_tau_sub_neg {Δ : ℝ} {r s : ℕ} (hrs : r < s)
    {a : Fin (r + s)} (ha : ¬a.1 < s) :
    zigzagZ Δ r s (zigzagTau r s a) - zigzagZ Δ r s a = -zigzagMeff Δ r s := by
  have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have htau : (zigzagTau r s a).1 = a.1 - s := by simp [zigzagTau, ha]
  have hs_le : s ≤ a.1 := Nat.le_of_not_lt ha
  unfold zigzagZ zigzagIdx
  rw [htau, Nat.cast_sub hs_le]
  push_cast
  field_simp
  ring

lemma zigzag_box_mem_pos {Δ : ℝ} {r s : ℕ} (hΔ0 : 0 < Δ) (hrs : r < s)
    (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) {a : Fin (r + s)} (ha : a.1 < s)
    {x y : ℝ}
    (hx : x ∈ Icc (zigzagZ Δ r s (zigzagTau r s a) - zigzagRho Δ r s / 4)
                  (zigzagZ Δ r s (zigzagTau r s a) + zigzagRho Δ r s / 4))
    (hy : y ∈ Icc (zigzagZ Δ r s a - zigzagRho Δ r s / 4)
                  (zigzagZ Δ r s a + zigzagRho Δ r s / 4)) :
    (x, y) ∈ RPlus Δ ∧ (y, x) ∈ RMinus Δ := by
  rcases zigzag_param_ineqs hΔ0 hrs hΔ_lt with ⟨hρ, _, hDlo, hDhi, _, _⟩
  rcases zigzagZ_bounds hΔ0 hrs hΔ_lt (zigzagTau r s a) with ⟨hz1_lo, hz1_hi⟩
  rcases zigzagZ_bounds hΔ0 hrs hΔ_lt a with ⟨hz2_lo, hz2_hi⟩
  have hdiff := zigzagZ_tau_sub_pos (Δ := Δ) ha
  have hx_ioo : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy_ioo : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hd_lo : Δ < x - y := by linarith [hx.1, hy.2]
  have hd_hi : x - y < 1 := by linarith [hx.2, hy.1]
  exact ⟨⟨hx_ioo, hy_ioo, hd_lo, hd_hi⟩, ⟨hy_ioo, hx_ioo, hd_lo, hd_hi⟩⟩

lemma zigzag_box_mem_neg {Δ : ℝ} {r s : ℕ} (hΔ0 : 0 < Δ) (hrs : r < s)
    (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) {a : Fin (r + s)} (ha : ¬a.1 < s)
    {x y : ℝ}
    (hx : x ∈ Icc (zigzagZ Δ r s (zigzagTau r s a) - zigzagRho Δ r s / 4)
                  (zigzagZ Δ r s (zigzagTau r s a) + zigzagRho Δ r s / 4))
    (hy : y ∈ Icc (zigzagZ Δ r s a - zigzagRho Δ r s / 4)
                  (zigzagZ Δ r s a + zigzagRho Δ r s / 4)) :
    (x, y) ∈ RMinus Δ ∧ (y, x) ∈ RPlus Δ := by
  rcases zigzag_param_ineqs hΔ0 hrs hΔ_lt with ⟨hρ, _, _, _, hMlo, hMhi⟩
  rcases zigzagZ_bounds hΔ0 hrs hΔ_lt (zigzagTau r s a) with ⟨hz1_lo, hz1_hi⟩
  rcases zigzagZ_bounds hΔ0 hrs hΔ_lt a with ⟨hz2_lo, hz2_hi⟩
  have hdiff := zigzagZ_tau_sub_neg (Δ := Δ) hrs ha
  have hx_ioo : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy_ioo : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hd_lo : Δ < y - x := by linarith [hx.2, hy.1]
  have hd_hi : y - x < 1 := by linarith [hx.1, hy.2]
  exact ⟨⟨hx_ioo, hy_ioo, hd_lo, hd_hi⟩, ⟨hy_ioo, hx_ioo, hd_lo, hd_hi⟩⟩

-- Uniform probability measures on intervals and jitter boxes.

def unifIcc (c δ : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2 * δ))⁻¹ • volume.restrict (Icc (c - δ) (c + δ))

def unifBox (c1 c2 δ : ℝ) : Measure (ℝ × ℝ) :=
  (unifIcc c1 δ).prod (unifIcc c2 δ)

lemma volume_Icc_symm (c δ : ℝ) :
    volume (Icc (c - δ) (c + δ)) = ENNReal.ofReal (2 * δ) := by
  rw [Real.volume_Icc]; congr 1; ring

lemma isProbabilityMeasure_unifIcc {c δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (unifIcc c δ) := by
  refine ⟨?_⟩
  simp only [unifIcc, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, volume_Icc_symm]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top

lemma isProbabilityMeasure_unifBox {c1 c2 δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (unifBox c1 c2 δ) := by
  haveI := isProbabilityMeasure_unifIcc (c := c1) hδ
  haveI := isProbabilityMeasure_unifIcc (c := c2) hδ
  unfold unifBox; infer_instance

lemma unifBox_ae_mem {c1 c2 δ : ℝ} :
    ∀ᵐ p ∂(unifBox c1 c2 δ), p.1 ∈ Icc (c1 - δ) (c1 + δ) ∧ p.2 ∈ Icc (c2 - δ) (c2 + δ) := by
  have h1 : ∀ᵐ x ∂(unifIcc c1 δ), x ∈ Icc (c1 - δ) (c1 + δ) := by
    have hset : {a : ℝ | a ∉ Icc (c1 - δ) (c1 + δ)} = (Icc (c1 - δ) (c1 + δ))ᶜ := rfl
    rw [unifIcc, ae_iff, Measure.smul_apply, smul_eq_mul, hset,
      Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty, mul_zero]
  have h2 : ∀ᵐ y ∂(unifIcc c2 δ), y ∈ Icc (c2 - δ) (c2 + δ) := by
    have hset : {a : ℝ | a ∉ Icc (c2 - δ) (c2 + δ)} = (Icc (c2 - δ) (c2 + δ))ᶜ := rfl
    rw [unifIcc, ae_iff, Measure.smul_apply, smul_eq_mul, hset,
      Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty, mul_zero]
  exact (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h2)

lemma unifBox_ac_restrict {c1 c2 δ : ℝ} {S : Set (ℝ × ℝ)}
    (hsub : Icc (c1 - δ) (c1 + δ) ×ˢ Icc (c2 - δ) (c2 + δ) ⊆ S) :
    unifBox c1 c2 δ ≪ volume.restrict S := by
  have heq : unifBox c1 c2 δ =
      ((ENNReal.ofReal (2 * δ))⁻¹ * (ENNReal.ofReal (2 * δ))⁻¹) •
        (volume : Measure (ℝ × ℝ)).restrict (Icc (c1 - δ) (c1 + δ) ×ˢ Icc (c2 - δ) (c2 + δ)) := by
    unfold unifBox unifIcc
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict]; rfl
  rw [heq]
  refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  have hle : volume.restrict (Icc (c1 - δ) (c1 + δ) ×ˢ Icc (c2 - δ) (c2 + δ)) s ≤
      volume.restrict S s := Measure.restrict_mono hsub le_rfl s
  rw [hs] at hle
  rw [nonpos_iff_eq_zero.mp hle, mul_zero]

def proc1Round (Δ : ℝ) (r s : ℕ) : Measure (ℝ × ℝ) :=
  ((r + s : ℝ≥0∞)⁻¹) • ∑ a : Fin (r + s),
    unifBox (zigzagZ Δ r s (zigzagTau r s a)) (zigzagZ Δ r s a) (zigzagRho Δ r s / 4)

def proc2Round (Δ : ℝ) (r s : ℕ) : Measure (ℝ × ℝ) :=
  ((r + s : ℝ≥0∞)⁻¹) • ∑ a : Fin (r + s),
    unifBox (zigzagZ Δ r s a) (zigzagZ Δ r s (zigzagTau r s a)) (zigzagRho Δ r s / 4)

def marginRound (Δ : ℝ) (r s : ℕ) : Measure ℝ :=
  ((r + s : ℝ≥0∞)⁻¹) • ∑ a : Fin (r + s),
    unifIcc (zigzagZ Δ r s a) (zigzagRho Δ r s / 4)

lemma isProbabilityMeasure_proc1Round {Δ : ℝ} {r s : ℕ} (hrs : r < s)
    (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) :
    IsProbabilityMeasure (proc1Round Δ r s) := by
  have hδ : 0 < zigzagRho Δ r s / 4 := by linarith [zigzagRho_pos hrs hΔ_lt]
  refine ⟨?_⟩
  simp only [proc1Round, Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
  have h1 : ∀ a : Fin (r + s),
      unifBox (zigzagZ Δ r s (zigzagTau r s a)) (zigzagZ Δ r s a) (zigzagRho Δ r s / 4) Set.univ = 1 := by
    intro a; haveI := isProbabilityMeasure_unifBox (c1 := zigzagZ Δ r s (zigzagTau r s a))
      (c2 := zigzagZ Δ r s a) hδ
    exact measure_univ
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_add]
  have hne0 : ((r : ℝ≥0∞) + (s : ℝ≥0∞)) ≠ 0 := by
    rw [← Nat.cast_add]; exact Nat.cast_ne_zero.mpr (by omega)
  have hnetop : ((r : ℝ≥0∞) + (s : ℝ≥0∞)) ≠ ⊤ := by
    rw [← Nat.cast_add]; exact ENNReal.natCast_ne_top _
  exact ENNReal.inv_mul_cancel hne0 hnetop

lemma isProbabilityMeasure_proc2Round {Δ : ℝ} {r s : ℕ} (hrs : r < s)
    (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) :
    IsProbabilityMeasure (proc2Round Δ r s) := by
  have hδ : 0 < zigzagRho Δ r s / 4 := by linarith [zigzagRho_pos hrs hΔ_lt]
  refine ⟨?_⟩
  simp only [proc2Round, Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
  have h1 : ∀ a : Fin (r + s),
      unifBox (zigzagZ Δ r s a) (zigzagZ Δ r s (zigzagTau r s a)) (zigzagRho Δ r s / 4) Set.univ = 1 := by
    intro a; haveI := isProbabilityMeasure_unifBox (c1 := zigzagZ Δ r s a)
      (c2 := zigzagZ Δ r s (zigzagTau r s a)) hδ
    exact measure_univ
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_add]
  have hne0 : ((r : ℝ≥0∞) + (s : ℝ≥0∞)) ≠ 0 := by
    rw [← Nat.cast_add]; exact Nat.cast_ne_zero.mpr (by omega)
  have hnetop : ((r : ℝ≥0∞) + (s : ℝ≥0∞)) ≠ ⊤ := by
    rw [← Nat.cast_add]; exact ENNReal.natCast_ne_top _
  exact ENNReal.inv_mul_cancel hne0 hnetop

lemma map_finset_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (t : Finset ι) (μ : ι → Measure α) :
    (∑ i ∈ t, μ i).map f = ∑ i ∈ t, (μ i).map f := by
  ext s hs
  simp [Measure.map_apply hf hs, Measure.finset_sum_apply]

lemma proc1Round_ac_RSet {Δ : ℝ} {r s : ℕ} (hΔ0 : 0 < Δ) (hrs : r < s)
    (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) :
    proc1Round Δ r s ≪ volume.restrict (RSet Δ) := by
  refine Measure.AbsolutelyContinuous.mk fun E _ hE => ?_
  simp only [proc1Round, Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
  have hzero : ∀ a : Fin (r + s),
      unifBox (zigzagZ Δ r s (zigzagTau r s a)) (zigzagZ Δ r s a) (zigzagRho Δ r s / 4) E = 0 := by
    intro a
    refine unifBox_ac_restrict (S := RSet Δ) (fun p hp => ?_) hE
    by_cases ha : a.1 < s
    · exact Or.inl (zigzag_box_mem_pos hΔ0 hrs hΔ_lt ha hp.1 hp.2).1
    · exact Or.inr (zigzag_box_mem_neg hΔ0 hrs hΔ_lt ha hp.1 hp.2).1
  simp [hzero]

lemma proc2Round_ac_RSet {Δ : ℝ} {r s : ℕ} (hΔ0 : 0 < Δ) (hrs : r < s)
    (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) :
    proc2Round Δ r s ≪ volume.restrict (RSet Δ) := by
  refine Measure.AbsolutelyContinuous.mk fun E _ hE => ?_
  simp only [proc2Round, Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
  have hzero : ∀ a : Fin (r + s),
      unifBox (zigzagZ Δ r s a) (zigzagZ Δ r s (zigzagTau r s a)) (zigzagRho Δ r s / 4) E = 0 := by
    intro a
    refine unifBox_ac_restrict (S := RSet Δ) (fun p hp => ?_) hE
    by_cases ha : a.1 < s
    · exact Or.inr (zigzag_box_mem_pos hΔ0 hrs hΔ_lt ha hp.2 hp.1).2
    · exact Or.inl (zigzag_box_mem_neg hΔ0 hrs hΔ_lt ha hp.2 hp.1).2
  simp [hzero]

lemma proc1Round_map_fst {Δ : ℝ} {r s : ℕ} (hrs : r < s) (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) :
    (proc1Round Δ r s).map Prod.fst = marginRound Δ r s := by
  have hδ : 0 < zigzagRho Δ r s / 4 := by linarith [zigzagRho_pos hrs hΔ_lt]
  unfold proc1Round marginRound
  rw [Measure.map_smul, map_finset_sum_measure measurable_fst]
  congr 1
  have hterm : ∀ a : Fin (r + s),
      (unifBox (zigzagZ Δ r s (zigzagTau r s a)) (zigzagZ Δ r s a) (zigzagRho Δ r s / 4)).map Prod.fst =
        unifIcc (zigzagZ Δ r s (zigzagTau r s a)) (zigzagRho Δ r s / 4) := fun a => by
    haveI := isProbabilityMeasure_unifIcc (c := zigzagZ Δ r s a) hδ
    unfold unifBox; simp [Measure.map_fst_prod]
  simp_rw [hterm]
  exact Equiv.sum_comp (zigzagTau r s) (fun a => unifIcc (zigzagZ Δ r s a) (zigzagRho Δ r s / 4))

lemma proc1Round_map_snd {Δ : ℝ} {r s : ℕ} (hrs : r < s) (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) :
    (proc1Round Δ r s).map Prod.snd = marginRound Δ r s := by
  have hδ : 0 < zigzagRho Δ r s / 4 := by linarith [zigzagRho_pos hrs hΔ_lt]
  unfold proc1Round marginRound
  rw [Measure.map_smul, map_finset_sum_measure measurable_snd]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  haveI := isProbabilityMeasure_unifIcc (c := zigzagZ Δ r s (zigzagTau r s a)) hδ
  haveI := isProbabilityMeasure_unifIcc (c := zigzagZ Δ r s a) hδ
  unfold unifBox; simp [Measure.map_snd_prod]

lemma proc2Round_map_fst {Δ : ℝ} {r s : ℕ} (hrs : r < s) (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) :
    (proc2Round Δ r s).map Prod.fst = marginRound Δ r s := by
  have hδ : 0 < zigzagRho Δ r s / 4 := by linarith [zigzagRho_pos hrs hΔ_lt]
  unfold proc2Round marginRound
  rw [Measure.map_smul, map_finset_sum_measure measurable_fst]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  haveI := isProbabilityMeasure_unifIcc (c := zigzagZ Δ r s (zigzagTau r s a)) hδ
  haveI := isProbabilityMeasure_unifIcc (c := zigzagZ Δ r s a) hδ
  unfold unifBox; simp [Measure.map_fst_prod]

lemma proc2Round_map_snd {Δ : ℝ} {r s : ℕ} (hrs : r < s) (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) :
    (proc2Round Δ r s).map Prod.snd = marginRound Δ r s := by
  have hδ : 0 < zigzagRho Δ r s / 4 := by linarith [zigzagRho_pos hrs hΔ_lt]
  unfold proc2Round marginRound
  rw [Measure.map_smul, map_finset_sum_measure measurable_snd]
  congr 1
  have hterm : ∀ a : Fin (r + s),
      (unifBox (zigzagZ Δ r s a) (zigzagZ Δ r s (zigzagTau r s a)) (zigzagRho Δ r s / 4)).map Prod.snd =
        unifIcc (zigzagZ Δ r s (zigzagTau r s a)) (zigzagRho Δ r s / 4) := fun a => by
    haveI := isProbabilityMeasure_unifIcc (c := zigzagZ Δ r s a) hδ
    haveI := isProbabilityMeasure_unifIcc (c := zigzagZ Δ r s (zigzagTau r s a)) hδ
    unfold unifBox; simp [Measure.map_snd_prod]
  simp_rw [hterm]
  exact Equiv.sum_comp (zigzagTau r s) (fun a => unifIcc (zigzagZ Δ r s a) (zigzagRho Δ r s / 4))

-- Absolute continuity of product measures on `Fin m`.

lemma pi_ac_of_ac {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [SigmaFinite μ] [SigmaFinite ν] (hac : μ ≪ ν) :
    ∀ m : ℕ, (Measure.pi fun _ : Fin m => μ) ≪ (Measure.pi fun _ : Fin m => ν)
  | 0 => by
    refine Measure.AbsolutelyContinuous.mk fun E _ hE => ?_
    by_cases h0 : (Fin.elim0 : Fin 0 → α) ∈ E
    · have hE' : E = Set.univ := by ext x; simp [Subsingleton.elim x Fin.elim0, h0]
      rw [hE', Measure.pi_univ] at hE; simp at hE
    · have hE' : E = ∅ := by ext x; simp [Subsingleton.elim x Fin.elim0, h0]
      simp [hE']
  | m + 1 => by
    have hih := pi_ac_of_ac hac m
    have mp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
    have mp2 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0
    rw [← mp1.symm.map_eq, ← mp2.symm.map_eq]
    exact (hac.prod hih).map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0).symm.measurable

-- Bandit indistinguishability under fixed reports `w₀` when 1-round marginals match.

lemma integral_condUtil_eq_of_same_marginals (M : Mechanism) (P : Measure ℝ) [IsProbabilityMeasure P]
    {μ₁ μ₂ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hfst : μ₁.map Prod.fst = μ₂.map Prod.fst) (hsnd : μ₁.map Prod.snd = μ₂.map Prod.snd) :
    ∀ (m t : ℕ) (h : History t) (w₀ : Fin m → ℝ × ℝ),
      ∫ ctx, condUtil M P t m h w₀ ctx ∂(Measure.pi fun _ : Fin m => μ₁) =
      ∫ ctx, condUtil M P t m h w₀ ctx ∂(Measure.pi fun _ : Fin m => μ₂)
  | 0, _, _, _ => by simp [condUtil]
  | m + 1, t, h, w₀ => by
    have mp1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ₁) 0).symm
    have mp2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ₂) 0).symm
    have hsymm_eq : ∀ (p : (ℝ × ℝ) × (Fin m → ℝ × ℝ)),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) 0).symm p =
          Fin.cons p.1 p.2 := fun p => by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp
    have hcu_m : Measurable (fun ctx : Fin (m + 1) → ℝ × ℝ => condUtil M P t (m + 1) h w₀ ctx) :=
      (measurable_condUtil M P (m + 1) t).comp
        ((measurable_const (a := h)).prodMk ((measurable_const (a := w₀)).prodMk measurable_id))
    rw [← mp1.integral_comp' (g := fun ctx => condUtil M P t (m + 1) h w₀ ctx),
        ← mp2.integral_comp' (g := fun ctx => condUtil M P t (m + 1) h w₀ ctx)]
    simp_rw [hsymm_eq]
    have hprod_int : ∀ (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ],
        Integrable (fun p : (ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
          condUtil M P t (m + 1) h w₀ (Fin.cons p.1 p.2))
          (ρ.prod (Measure.pi fun _ : Fin m => ρ)) := fun ρ _ =>
      integrable_of_bounded (B := ((m + 1 : ℕ) : ℝ))
        (hcu_m.comp (measurable_pi_lambda _ fun j =>
          Fin.cases (motive := fun j => Measurable (fun p : (ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
              (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ × ℝ) j))
            (by simpa only [Fin.cons_zero] using measurable_fst)
            (fun i => by simpa only [Fin.cons_succ] using (measurable_pi_apply i).comp measurable_snd) j))
        (fun p => by
          rw [abs_of_nonneg (condUtil_nonneg M P (m + 1) t _ _ _)]
          exact condUtil_le M P (m + 1) t _ _ _)
    rw [integral_prod _ (hprod_int μ₁), integral_prod _ (hprod_int μ₂)]
    set q := M.p t h (w₀ 0).1 (w₀ 0).2
    let w' : Fin m → ℝ × ℝ := fun k => w₀ k.succ
    let g1 : ℝ → ℝ := fun μ0 =>
      q * (1 + ∫ ξ, (∫ ctx', condUtil M P (t + 1) m (extHist h (w₀ 0) true (μ0 + ξ)) w' ctx'
        ∂(Measure.pi fun _ : Fin m => μ₁)) ∂P)
    let g2 : ℝ → ℝ := fun ν0 =>
      (1 - q) * ∫ ξ, (∫ ctx', condUtil M P (t + 1) m (extHist h (w₀ 0) false (ν0 + ξ)) w' ctx'
        ∂(Measure.pi fun _ : Fin m => μ₁)) ∂P
    have hinner : ∀ (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ]
        (hih_eq : ∀ (h' : History (t + 1)),
          ∫ ctx', condUtil M P (t + 1) m h' w' ctx' ∂(Measure.pi fun _ : Fin m => ρ) =
          ∫ ctx', condUtil M P (t + 1) m h' w' ctx' ∂(Measure.pi fun _ : Fin m => μ₁))
        (p : ℝ × ℝ),
        ∫ ctx', condUtil M P t (m + 1) h w₀ (Fin.cons p ctx') ∂(Measure.pi fun _ : Fin m => ρ) =
          g1 p.1 + g2 p.2 := by
      intro ρ _ hih_eq p
      simp only [condUtil, Fin.cons_zero, Fin.cons_succ]
      have hm_br : ∀ (b : Bool) (c : ℝ), Measurable (fun z : (Fin m → ℝ × ℝ) × ℝ =>
          condUtil M P (t + 1) m (extHist h (w₀ 0) b (c + z.2)) w' z.1) := fun b c =>
        (measurable_condUtil M P m (t + 1)).comp
          ((measurable_extHist.comp ((measurable_const (a := h)).prodMk
            ((measurable_const (a := w₀ 0)).prodMk ((measurable_const (a := b)).prodMk
              ((measurable_const (a := c)).add measurable_snd))))).prodMk
            ((measurable_const (a := w')).prodMk measurable_fst))
      have hint_br : ∀ (b : Bool) (c : ℝ),
          Integrable (fun z : (Fin m → ℝ × ℝ) × ℝ =>
            condUtil M P (t + 1) m (extHist h (w₀ 0) b (c + z.2)) w' z.1)
            ((Measure.pi fun _ : Fin m => ρ).prod P) := fun b c =>
        integrable_of_bounded (B := (m : ℝ)) (hm_br b c) fun z => by
          rw [abs_of_nonneg (condUtil_nonneg M P m (t + 1) _ _ _)]
          exact condUtil_le M P m (t + 1) _ _ _
      have hint_i1 : Integrable (fun ctx' => q * (1 + ∫ ξ, condUtil M P (t + 1) m
          (extHist h (w₀ 0) true (p.1 + ξ)) w' ctx' ∂P)) (Measure.pi fun _ : Fin m => ρ) :=
        integrable_of_bounded (B := (m + 1 : ℝ))
          (measurable_const.mul (measurable_const.add
            ((hm_br true p.1).stronglyMeasurable.integral_prod_right' (ν := P)).measurable))
          fun ctx' => by
            have hq0 := M.p_nonneg t h (w₀ 0).1 (w₀ 0).2
            have hq1 := M.p_le_one t h (w₀ 0).1 (w₀ 0).2
            have hi0 : 0 ≤ ∫ ξ, condUtil M P (t + 1) m (extHist h (w₀ 0) true (p.1 + ξ)) w' ctx' ∂P :=
              integral_nonneg fun _ => condUtil_nonneg M P m (t + 1) _ _ _
            have hi1 : ∫ ξ, condUtil M P (t + 1) m (extHist h (w₀ 0) true (p.1 + ξ)) w' ctx' ∂P ≤ (m : ℝ) :=
              integral_le_of_le_const (Nat.cast_nonneg m) fun _ => condUtil_le M P m (t + 1) _ _ _
            rw [abs_of_nonneg (by nlinarith)]; nlinarith
      have hint_i2 : Integrable (fun ctx' => (1 - q) * ∫ ξ, condUtil M P (t + 1) m
          (extHist h (w₀ 0) false (p.2 + ξ)) w' ctx' ∂P) (Measure.pi fun _ : Fin m => ρ) :=
        integrable_of_bounded (B := (m : ℝ))
          (measurable_const.mul
            ((hm_br false p.2).stronglyMeasurable.integral_prod_right' (ν := P)).measurable)
          fun ctx' => by
            have hq0 := M.p_nonneg t h (w₀ 0).1 (w₀ 0).2
            have hq1 := M.p_le_one t h (w₀ 0).1 (w₀ 0).2
            have hi0 : 0 ≤ ∫ ξ, condUtil M P (t + 1) m (extHist h (w₀ 0) false (p.2 + ξ)) w' ctx' ∂P :=
              integral_nonneg fun _ => condUtil_nonneg M P m (t + 1) _ _ _
            have hi1 : ∫ ξ, condUtil M P (t + 1) m (extHist h (w₀ 0) false (p.2 + ξ)) w' ctx' ∂P ≤ (m : ℝ) :=
              integral_le_of_le_const (Nat.cast_nonneg m) fun _ => condUtil_le M P m (t + 1) _ _ _
            rw [abs_of_nonneg (by nlinarith)]; nlinarith
      have hsw1 := integral_integral_swap (f := fun ctx' ξ =>
          condUtil M P (t + 1) m (extHist h (w₀ 0) true (p.1 + ξ)) w' ctx') (hint_br true p.1)
      have hsw2 := integral_integral_swap (f := fun ctx' ξ =>
          condUtil M P (t + 1) m (extHist h (w₀ 0) false (p.2 + ξ)) w' ctx') (hint_br false p.2)
      rw [integral_add hint_i1 hint_i2, integral_const_mul, integral_const_mul,
          integral_add (integrable_const 1) ((hint_br true p.1).integral_prod_left),
          integral_const, measureReal_univ_eq_one, one_smul, hsw1, hsw2]
      simp_rw [hih_eq]
      rfl
    have h1 := fun p => hinner μ₁ (fun _ => rfl) p
    have h2 := fun p => hinner μ₂ (fun h' =>
      (integral_condUtil_eq_of_same_marginals M P hfst hsnd m (t + 1) h' w').symm) p
    simp_rw [h1, h2]
    have hm_g1 : Measurable g1 := by
      have hm_inner : Measurable (fun z : (ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
          condUtil M P (t + 1) m (extHist h (w₀ 0) true (z.1.1 + z.1.2)) w' z.2) :=
        (measurable_condUtil M P m (t + 1)).comp
          ((measurable_extHist.comp ((measurable_const (a := h)).prodMk
            ((measurable_const (a := w₀ 0)).prodMk ((measurable_const (a := true)).prodMk
              ((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)))))).prodMk
            ((measurable_const (a := w')).prodMk measurable_snd))
      have hm1 := (hm_inner.stronglyMeasurable.integral_prod_right'
        (ν := Measure.pi fun _ : Fin m => μ₁)).measurable
      have hm2 := (hm1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
      exact measurable_const.mul (measurable_const.add hm2)
    have hm_g2 : Measurable g2 := by
      have hm_inner : Measurable (fun z : (ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
          condUtil M P (t + 1) m (extHist h (w₀ 0) false (z.1.1 + z.1.2)) w' z.2) :=
        (measurable_condUtil M P m (t + 1)).comp
          ((measurable_extHist.comp ((measurable_const (a := h)).prodMk
            ((measurable_const (a := w₀ 0)).prodMk ((measurable_const (a := false)).prodMk
              ((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)))))).prodMk
            ((measurable_const (a := w')).prodMk measurable_snd))
      have hm1 := (hm_inner.stronglyMeasurable.integral_prod_right'
        (ν := Measure.pi fun _ : Fin m => μ₁)).measurable
      have hm2 := (hm1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
      exact measurable_const.mul hm2
    have hbd_g1 : ∀ μ0 : ℝ, |g1 μ0| ≤ (m + 1 : ℝ) := fun μ0 => by
      have hq0 := M.p_nonneg t h (w₀ 0).1 (w₀ 0).2
      have hq1 := M.p_le_one t h (w₀ 0).1 (w₀ 0).2
      have hi0 : 0 ≤ ∫ ξ, (∫ ctx', condUtil M P (t + 1) m (extHist h (w₀ 0) true (μ0 + ξ)) w' ctx'
          ∂(Measure.pi fun _ : Fin m => μ₁)) ∂P :=
        integral_nonneg fun _ => integral_nonneg fun _ => condUtil_nonneg M P m (t + 1) _ _ _
      have hi1 : ∫ ξ, (∫ ctx', condUtil M P (t + 1) m (extHist h (w₀ 0) true (μ0 + ξ)) w' ctx'
          ∂(Measure.pi fun _ : Fin m => μ₁)) ∂P ≤ (m : ℝ) :=
        integral_le_of_le_const (Nat.cast_nonneg m) fun _ =>
          integral_le_of_le_const (Nat.cast_nonneg m) fun _ => condUtil_le M P m (t + 1) _ _ _
      dsimp only [g1]; rw [abs_of_nonneg (by nlinarith)]; nlinarith
    have hbd_g2 : ∀ ν0 : ℝ, |g2 ν0| ≤ (m : ℝ) := fun ν0 => by
      have hq0 := M.p_nonneg t h (w₀ 0).1 (w₀ 0).2
      have hq1 := M.p_le_one t h (w₀ 0).1 (w₀ 0).2
      have hi0 : 0 ≤ ∫ ξ, (∫ ctx', condUtil M P (t + 1) m (extHist h (w₀ 0) false (ν0 + ξ)) w' ctx'
          ∂(Measure.pi fun _ : Fin m => μ₁)) ∂P :=
        integral_nonneg fun _ => integral_nonneg fun _ => condUtil_nonneg M P m (t + 1) _ _ _
      have hi1 : ∫ ξ, (∫ ctx', condUtil M P (t + 1) m (extHist h (w₀ 0) false (ν0 + ξ)) w' ctx'
          ∂(Measure.pi fun _ : Fin m => μ₁)) ∂P ≤ (m : ℝ) :=
        integral_le_of_le_const (Nat.cast_nonneg m) fun _ =>
          integral_le_of_le_const (Nat.cast_nonneg m) fun _ => condUtil_le M P m (t + 1) _ _ _
      dsimp only [g2]; rw [abs_of_nonneg (by nlinarith)]; nlinarith
    have hint1 : ∀ (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ],
        Integrable (fun p : ℝ × ℝ => g1 p.1) ρ := fun ρ _ =>
      integrable_of_bounded (hm_g1.comp measurable_fst) fun p => hbd_g1 p.1
    have hint2 : ∀ (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ],
        Integrable (fun p : ℝ × ℝ => g2 p.2) ρ := fun ρ _ =>
      integrable_of_bounded (hm_g2.comp measurable_snd) fun p => hbd_g2 p.2
    rw [integral_add (hint1 μ₁) (hint2 μ₁), integral_add (hint1 μ₂) (hint2 μ₂)]
    have heq_f1 : ∫ p : ℝ × ℝ, g1 p.1 ∂μ₁ = ∫ p : ℝ × ℝ, g1 p.1 ∂μ₂ := by
      rw [← integral_map measurable_fst.aemeasurable hm_g1.aestronglyMeasurable,
          ← integral_map measurable_fst.aemeasurable hm_g1.aestronglyMeasurable, hfst]
    have heq_f2 : ∫ p : ℝ × ℝ, g2 p.2 ∂μ₁ = ∫ p : ℝ × ℝ, g2 p.2 ∂μ₂ := by
      rw [← integral_map measurable_snd.aemeasurable hm_g2.aestronglyMeasurable,
          ← integral_map measurable_snd.aemeasurable hm_g2.aestronglyMeasurable, hsnd]
    rw [heq_f1, heq_f2]

-- Win-rate expectations under Process 1 and Process 2.

lemma integral_win_proc1Round {Δ : ℝ} {r s : ℕ} (hΔ0 : 0 < Δ) (hrs : r < s)
    (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) :
    ∫ p : ℝ × ℝ, (if p.2 < p.1 then (1 : ℝ) else 0) ∂(proc1Round Δ r s) =
      (s : ℝ) / ((r : ℝ) + (s : ℝ)) := by
  have hδ : 0 < zigzagRho Δ r s / 4 := by linarith [zigzagRho_pos hrs hΔ_lt]
  have hm_ind : Measurable (fun p : ℝ × ℝ => if p.2 < p.1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const measurable_const
  unfold proc1Round
  rw [integral_smul_measure, integral_finset_sum_measure]
  · have hterm : ∀ a : Fin (r + s),
        ∫ p : ℝ × ℝ, (if p.2 < p.1 then (1 : ℝ) else 0)
          ∂(unifBox (zigzagZ Δ r s (zigzagTau r s a)) (zigzagZ Δ r s a) (zigzagRho Δ r s / 4)) =
          if a.1 < s then (1 : ℝ) else 0 := by
      intro a
      haveI := isProbabilityMeasure_unifBox (c1 := zigzagZ Δ r s (zigzagTau r s a))
        (c2 := zigzagZ Δ r s a) hδ
      by_cases ha : a.1 < s
      · simp only [ha, ↓reduceIte]
        have hae : ∀ᵐ p ∂(unifBox (zigzagZ Δ r s (zigzagTau r s a)) (zigzagZ Δ r s a)
            (zigzagRho Δ r s / 4)), (if p.2 < p.1 then (1 : ℝ) else 0) = 1 :=
          unifBox_ae_mem.mono fun p ⟨hx, hy⟩ => by
            have hmem := (zigzag_box_mem_pos hΔ0 hrs hΔ_lt ha hx hy).1
            have hlt : p.2 < p.1 := by linarith [hmem.2.2.1]
            simp [hlt]
        rw [integral_congr_ae hae, integral_const, measureReal_univ_eq_one, smul_eq_mul, mul_one]
      · simp only [ha, ↓reduceIte]
        have hae : ∀ᵐ p ∂(unifBox (zigzagZ Δ r s (zigzagTau r s a)) (zigzagZ Δ r s a)
            (zigzagRho Δ r s / 4)), (if p.2 < p.1 then (1 : ℝ) else 0) = 0 :=
          unifBox_ae_mem.mono fun p ⟨hx, hy⟩ => by
            have hmem := (zigzag_box_mem_neg hΔ0 hrs hΔ_lt ha hx hy).1
            have hnot : ¬p.2 < p.1 := by linarith [hmem.2.2.1]
            simp [hnot]
        rw [integral_congr_ae hae, integral_zero]
    simp_rw [hterm]
    have hsum : (∑ a : Fin (r + s), if a.1 < s then (1 : ℝ) else 0) = (s : ℝ) := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter fun a : Fin (r + s) => a.1 < s).card = s := by
        let e : Fin s ↪ Fin (r + s) :=
          ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (congr_arg (Fin.val : Fin (r + s) → ℕ) h)⟩
        have heq : (Finset.univ.filter fun a : Fin (r + s) => a.1 < s) =
            (Finset.univ : Finset (Fin s)).map e := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e,
            Function.Embedding.coeFn_mk]
          constructor
          · intro ha; exact ⟨⟨a.1, ha⟩, by ext; rfl⟩
          · rintro ⟨i, hi⟩; rw [← hi]; exact i.2
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hcard
    rw [hsum, smul_eq_mul, ENNReal.toReal_inv]
    have hcast : ((r : ℝ≥0∞) + (s : ℝ≥0∞)).toReal = (r : ℝ) + (s : ℝ) := by
      rw [← Nat.cast_add, ENNReal.toReal_natCast, Nat.cast_add]
    rw [hcast, inv_mul_eq_div]
  · intro a _
    haveI := isProbabilityMeasure_unifBox (c1 := zigzagZ Δ r s (zigzagTau r s a))
      (c2 := zigzagZ Δ r s a) hδ
    exact integrable_of_bounded (B := 1) hm_ind fun p => by split_ifs <;> norm_num

lemma integral_win_proc2Round {Δ : ℝ} {r s : ℕ} (hΔ0 : 0 < Δ) (hrs : r < s)
    (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) :
    ∫ p : ℝ × ℝ, (if p.2 < p.1 then (1 : ℝ) else 0) ∂(proc2Round Δ r s) =
      (r : ℝ) / ((r : ℝ) + (s : ℝ)) := by
  have hδ : 0 < zigzagRho Δ r s / 4 := by linarith [zigzagRho_pos hrs hΔ_lt]
  have hm_ind : Measurable (fun p : ℝ × ℝ => if p.2 < p.1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const measurable_const
  unfold proc2Round
  rw [integral_smul_measure, integral_finset_sum_measure]
  · have hterm : ∀ a : Fin (r + s),
        ∫ p : ℝ × ℝ, (if p.2 < p.1 then (1 : ℝ) else 0)
          ∂(unifBox (zigzagZ Δ r s a) (zigzagZ Δ r s (zigzagTau r s a)) (zigzagRho Δ r s / 4)) =
          if ¬a.1 < s then (1 : ℝ) else 0 := by
      intro a
      haveI := isProbabilityMeasure_unifBox (c1 := zigzagZ Δ r s a)
        (c2 := zigzagZ Δ r s (zigzagTau r s a)) hδ
      by_cases ha : a.1 < s
      · simp only [ha, not_true_eq_false, ↓reduceIte]
        have hae : ∀ᵐ p ∂(unifBox (zigzagZ Δ r s a) (zigzagZ Δ r s (zigzagTau r s a))
            (zigzagRho Δ r s / 4)), (if p.2 < p.1 then (1 : ℝ) else 0) = 0 :=
          unifBox_ae_mem.mono fun p ⟨hx, hy⟩ => by
            have hmem := (zigzag_box_mem_pos hΔ0 hrs hΔ_lt ha hy hx).2
            have hnot : ¬p.2 < p.1 := by linarith [hmem.2.2.1]
            simp [hnot]
        rw [integral_congr_ae hae, integral_zero]
      · simp only [ha, not_false_eq_true, ↓reduceIte]
        have hae : ∀ᵐ p ∂(unifBox (zigzagZ Δ r s a) (zigzagZ Δ r s (zigzagTau r s a))
            (zigzagRho Δ r s / 4)), (if p.2 < p.1 then (1 : ℝ) else 0) = 1 :=
          unifBox_ae_mem.mono fun p ⟨hx, hy⟩ => by
            have hmem := (zigzag_box_mem_neg hΔ0 hrs hΔ_lt ha hy hx).2
            have hlt : p.2 < p.1 := by linarith [hmem.2.2.1]
            simp [hlt]
        rw [integral_congr_ae hae, integral_const, measureReal_univ_eq_one, smul_eq_mul, mul_one]
    simp_rw [hterm]
    have hsum : (∑ a : Fin (r + s), if ¬a.1 < s then (1 : ℝ) else 0) = (r : ℝ) := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter fun a : Fin (r + s) => ¬a.1 < s).card = r := by
        let e : Fin r ↪ Fin (r + s) :=
          ⟨fun i => ⟨i.1 + s, by omega⟩, fun i j h => Fin.ext (by
            have hv : i.1 + s = j.1 + s := congr_arg (Fin.val : Fin (r + s) → ℕ) h
            omega)⟩
        have heq : (Finset.univ.filter fun a : Fin (r + s) => ¬a.1 < s) =
            (Finset.univ : Finset (Fin r)).map e := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e,
            Function.Embedding.coeFn_mk]
          constructor
          · intro ha; exact ⟨⟨a.1 - s, by omega⟩, by ext; dsimp; omega⟩
          · rintro ⟨i, hi⟩; rw [← hi]; dsimp only; omega
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hcard
    rw [hsum, smul_eq_mul, ENNReal.toReal_inv]
    have hcast : ((r : ℝ≥0∞) + (s : ℝ≥0∞)).toReal = (r : ℝ) + (s : ℝ) := by
      rw [← Nat.cast_add, ENNReal.toReal_natCast, Nat.cast_add]
    rw [hcast, inv_mul_eq_div]
  · intro a _
    haveI := isProbabilityMeasure_unifBox (c1 := zigzagZ Δ r s a)
      (c2 := zigzagZ Δ r s (zigzagTau r s a)) hδ
    exact integrable_of_bounded (B := 1) hm_ind fun p => by split_ifs <;> norm_num

-- Coordinate projection integral on `Measure.pi`.

lemma integral_pi_eval_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (T : ℕ) (f : α → ℝ) (hf : Measurable f) (j : Fin T) :
    ∫ x : Fin T → α, f (x j) ∂(Measure.pi fun _ : Fin T => μ) = ∫ a, f a ∂μ := by
  have hmp : MeasurePreserving (Function.eval j) (Measure.pi fun _ : Fin T => μ) μ :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin T => μ) j
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable]

-- Theorem 2 (Rational version): for any rational `r/s ∈ (Δ, 1)`, some admissible `ctx`
-- incurs truthful regret at least `Δ * (s - r) / (2 * (r + s)) * T`.

theorem regret_lower_bound_rational (M : Mechanism) {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hν : 0 < ν) {T : ℕ} (hT : 1 ≤ T) (hNE : IsTruthfulNE M Δ ν T)
    {r s : ℕ} (hrs : r < s) (hΔ_lt : Δ < (r : ℝ) / (s : ℝ)) :
    ∃ ctx : Fin T → ℝ × ℝ, (∀ j, AdmissiblePair Δ (ctx j).1 (ctx j).2) ∧
      (Δ * ((s : ℝ) - (r : ℝ)) / (2 * ((r : ℝ) + (s : ℝ)))) * (T : ℝ) ≤
        regretTruthful M T ctx (gaussMeasure (ν / 2)) := by
  set G := gaussMeasure (ν / 2)
  haveI : IsProbabilityMeasure G := by unfold G gaussMeasure; infer_instance
  haveI := isProbabilityMeasure_proc1Round hrs hΔ_lt
  haveI := isProbabilityMeasure_proc2Round hrs hΔ_lt
  set P1 : Measure (Fin T → ℝ × ℝ) := Measure.pi fun _ : Fin T => proc1Round Δ r s
  set P2 : Measure (Fin T → ℝ × ℝ) := Measure.pi fun _ : Fin T => proc2Round Δ r s
  haveI : IsProbabilityMeasure P1 := by unfold P1; infer_instance
  haveI : IsProbabilityMeasure P2 := by unfold P2; infer_instance
  -- Step 1: Apply `(Blind)` and absolute continuity `P1, P2 ≪ Measure.pi (volume.restrict (RSet Δ))`.
  rcases root_report_blind M hΔ0 hΔ1 hν hT hNE with ⟨w₀, _, hBlind⟩
  have hP1_ac : P1 ≪ Measure.pi fun _ : Fin T => volume.restrict (RSet Δ) :=
    pi_ac_of_ac (proc1Round_ac_RSet hΔ0 hrs hΔ_lt) T
  have hP2_ac : P2 ≪ Measure.pi fun _ : Fin T => volume.restrict (RSet Δ) :=
    pi_ac_of_ac (proc2Round_ac_RSet hΔ0 hrs hΔ_lt) T
  have hU1_eq_w0 : ∫ ctx, condUtil M G 0 T emptyHist ctx ctx ∂P1 =
      ∫ ctx, condUtil M G 0 T emptyHist w₀ ctx ∂P1 :=
    integral_congr_ae (hP1_ac hBlind)
  have hU2_eq_w0 : ∫ ctx, condUtil M G 0 T emptyHist ctx ctx ∂P2 =
      ∫ ctx, condUtil M G 0 T emptyHist w₀ ctx ∂P2 :=
    integral_congr_ae (hP2_ac hBlind)
  -- Step 2: Bandit indistinguishability under fixed `w₀`.
  have hfst : (proc1Round Δ r s).map Prod.fst = (proc2Round Δ r s).map Prod.fst := by
    rw [proc1Round_map_fst hrs hΔ_lt, proc2Round_map_fst hrs hΔ_lt]
  have hsnd : (proc1Round Δ r s).map Prod.snd = (proc2Round Δ r s).map Prod.snd := by
    rw [proc1Round_map_snd hrs hΔ_lt, proc2Round_map_snd hrs hΔ_lt]
  have hU_eq : ∫ ctx, condUtil M G 0 T emptyHist ctx ctx ∂P1 =
      ∫ ctx, condUtil M G 0 T emptyHist ctx ctx ∂P2 := by
    rw [hU1_eq_w0, hU2_eq_w0]
    exact integral_condUtil_eq_of_same_marginals M G hfst hsnd T 0 emptyHist w₀
  -- Step 3: Support in `(RSet Δ)^T` (hence admissible and non-tie).
  have hR_ae : ∀ᵐ ctx ∂(Measure.pi fun _ : Fin T => volume.restrict (RSet Δ)),
      ∀ j, ctx j ∈ RSet Δ := by
    have hpi : (Measure.pi fun _ : Fin T => volume.restrict (RSet Δ)) =
        (volume : Measure (Fin T → ℝ × ℝ)).restrict (Set.univ.pi fun _ : Fin T => RSet Δ) :=
      (Measure.restrict_pi_pi _ _).symm
    rw [hpi]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_RSet Δ)]
      with ctx hctx j; exact hctx j trivial
  have hP1_R : ∀ᵐ ctx ∂P1, ∀ j, ctx j ∈ RSet Δ := hP1_ac hR_ae
  have hP2_R : ∀ᵐ ctx ∂P2, ∀ j, ctx j ∈ RSet Δ := hP2_ac hR_ae
  have hR_ne : ∀ p ∈ RSet Δ, p.1 ≠ p.2 := fun p hp => by
    rcases hp with h | h <;> linarith [h.2.2.1]
  -- Step 4: Integrability of utility, regret, and win counts under `P1` and `P2`.
  have hm_u : Measurable (fun ctx : Fin T → ℝ × ℝ => condUtil M G 0 T emptyHist ctx ctx) :=
    (measurable_condUtil M G T 0).comp
      ((measurable_const (a := emptyHist)).prodMk (measurable_id.prodMk measurable_id))
  have hm_r : Measurable (fun ctx : Fin T → ℝ × ℝ => regretTruthful M T ctx G) :=
    (measurable_condRegret M G T 0).comp
      ((measurable_const (a := emptyHist)).prodMk (measurable_id.prodMk measurable_id))
  have hm_w1 : Measurable (fun p : ℝ × ℝ => if p.2 < p.1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const measurable_const
  have hm_win : Measurable (fun ctx : Fin T → ℝ × ℝ =>
      ∑ j : Fin T, if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0) :=
    Finset.measurable_sum _ fun j _ => hm_w1.comp (measurable_pi_apply j)
  have hint_u : ∀ (ρ : Measure (Fin T → ℝ × ℝ)) [IsProbabilityMeasure ρ],
      Integrable (fun ctx => condUtil M G 0 T emptyHist ctx ctx) ρ := fun ρ _ =>
    integrable_of_bounded (B := (T : ℝ)) hm_u fun ctx => by
      rw [abs_of_nonneg (condUtil_nonneg M G T 0 _ _ _)]; exact condUtil_le M G T 0 _ _ _
  have hint_r : ∀ (ρ : Measure (Fin T → ℝ × ℝ)) [IsProbabilityMeasure ρ],
      (∀ᵐ ctx ∂ρ, ∀ j, ctx j ∈ RSet Δ) →
      Integrable (fun ctx => regretTruthful M T ctx G) ρ := fun ρ _ hρR =>
    (integrable_const (T : ℝ)).mono' hm_r.aestronglyMeasurable (hρR.mono fun ctx hctx => by
      unfold regretTruthful
      rw [Real.norm_eq_abs, abs_of_nonneg (condRegret_nonneg M G T 0 _ _ _)]
      exact condRegret_le M G T 0 _ _ _ fun j => (RSet_subset_admissible hΔ0 (hctx j)).2.2.1)
  have hint_win : ∀ (ρ : Measure (Fin T → ℝ × ℝ)) [IsProbabilityMeasure ρ],
      Integrable (fun ctx => ∑ j : Fin T, if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0) ρ := fun ρ _ =>
    integrable_of_bounded (B := (T : ℝ)) hm_win fun ctx => by
      have h0 : 0 ≤ ∑ j : Fin T, if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
      have h1 : (∑ j : Fin T, if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0) ≤ (T : ℝ) := by
        calc (∑ j : Fin T, if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0)
            ≤ ∑ _j : Fin T, (1 : ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
          _ = (T : ℝ) := by simp
      rw [abs_of_nonneg h0]; exact h1
  -- Step 5: Compute expected win counts and integrate the regret inequalities.
  have hwin1 : ∫ ctx, (∑ j : Fin T, if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0) ∂P1 =
      ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * (T : ℝ) := by
    have hsum_int : ∫ ctx, (∑ j ∈ (Finset.univ : Finset (Fin T)),
        if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0) ∂P1 =
        ∑ j : Fin T, ∫ ctx, (if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0) ∂P1 :=
      integral_finset_sum Finset.univ fun j _ =>
        integrable_of_bounded (B := 1) (hm_w1.comp (measurable_pi_apply j)) fun ctx => by
          split_ifs <;> norm_num
    rw [hsum_int]
    have hterm : ∀ j : Fin T,
        ∫ ctx, (if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0) ∂P1 = (s : ℝ) / ((r : ℝ) + (s : ℝ)) := fun j => by
      rw [integral_pi_eval_const T _ hm_w1 j]
      exact integral_win_proc1Round hΔ0 hrs hΔ_lt
    simp_rw [hterm]
    simp [mul_comm]
  have hwin2 : ∫ ctx, (∑ j : Fin T, if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0) ∂P2 =
      ((r : ℝ) / ((r : ℝ) + (s : ℝ))) * (T : ℝ) := by
    have hsum_int : ∫ ctx, (∑ j ∈ (Finset.univ : Finset (Fin T)),
        if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0) ∂P2 =
        ∑ j : Fin T, ∫ ctx, (if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0) ∂P2 :=
      integral_finset_sum Finset.univ fun j _ =>
        integrable_of_bounded (B := 1) (hm_w1.comp (measurable_pi_apply j)) fun ctx => by
          split_ifs <;> norm_num
    rw [hsum_int]
    have hterm : ∀ j : Fin T,
        ∫ ctx, (if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0) ∂P2 = (r : ℝ) / ((r : ℝ) + (s : ℝ)) := fun j => by
      rw [integral_pi_eval_const T _ hm_w1 j]
      exact integral_win_proc2Round hΔ0 hrs hΔ_lt
    simp_rw [hterm]
    simp [mul_comm]
  have hge1 : ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * (T : ℝ) -
      (∫ ctx, regretTruthful M T ctx G ∂P1) / Δ ≤
      ∫ ctx, condUtil M G 0 T emptyHist ctx ctx ∂P1 := by
    have hsub_int : Integrable (fun ctx =>
        (∑ j : Fin T, if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0) -
        regretTruthful M T ctx G / Δ) P1 :=
      (hint_win P1).sub ((hint_r P1 hP1_R).div_const Δ)
    have hmono := integral_mono_ae hsub_int (hint_u P1)
      (hP1_R.mono fun ctx hctx => condUtil_ge_sub_regret M G hΔ0 T 0 emptyHist ctx ctx
        fun j => RSet_subset_admissible hΔ0 (hctx j))
    rw [integral_sub (hint_win P1) ((hint_r P1 hP1_R).div_const Δ), integral_div, hwin1] at hmono
    exact hmono
  have hle2 : ∫ ctx, condUtil M G 0 T emptyHist ctx ctx ∂P2 ≤
      ((r : ℝ) / ((r : ℝ) + (s : ℝ))) * (T : ℝ) +
      (∫ ctx, regretTruthful M T ctx G ∂P2) / Δ := by
    have hadd_int : Integrable (fun ctx =>
        (∑ j : Fin T, if (ctx j).2 < (ctx j).1 then (1 : ℝ) else 0) +
        regretTruthful M T ctx G / Δ) P2 :=
      (hint_win P2).add ((hint_r P2 hP2_R).div_const Δ)
    have hmono := integral_mono_ae (hint_u P2) hadd_int
      (hP2_R.mono fun ctx hctx => condUtil_le_add_regret M G hΔ0 T 0 emptyHist ctx ctx
        (fun j => RSet_subset_admissible hΔ0 (hctx j)) (fun j => hR_ne _ (hctx j)))
    rw [integral_add (hint_win P2) ((hint_r P2 hP2_R).div_const Δ), integral_div, hwin2] at hmono
    exact hmono
  -- Step 6: Subtract and extract a single witness `ctx` in the support of `P1` or `P2`.
  set rhs := (Δ * ((s : ℝ) - (r : ℝ)) / (2 * ((r : ℝ) + (s : ℝ)))) * (T : ℝ)
  have hsum_reg : 2 * rhs ≤ (∫ ctx, regretTruthful M T ctx G ∂P1) + (∫ ctx, regretTruthful M T ctx G ∂P2) := by
    have hcomb : (((s : ℝ) - (r : ℝ)) / ((r : ℝ) + (s : ℝ))) * (T : ℝ) ≤
        ((∫ ctx, regretTruthful M T ctx G ∂P1) + (∫ ctx, regretTruthful M T ctx G ∂P2)) / Δ := by
      have hsub : ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * (T : ℝ) - ((r : ℝ) / ((r : ℝ) + (s : ℝ))) * (T : ℝ) =
          (((s : ℝ) - (r : ℝ)) / ((r : ℝ) + (s : ℝ))) * (T : ℝ) := by ring
      have hdiv : (∫ ctx, regretTruthful M T ctx G ∂P1) / Δ + (∫ ctx, regretTruthful M T ctx G ∂P2) / Δ =
          ((∫ ctx, regretTruthful M T ctx G ∂P1) + (∫ ctx, regretTruthful M T ctx G ∂P2)) / Δ := by ring
      linarith
    have hmul := (le_div_iff₀ hΔ0).mp hcomb
    have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hsr_ne : (r : ℝ) + (s : ℝ) ≠ 0 := by positivity
    have hrhs_eq : 2 * rhs = (((s : ℝ) - (r : ℝ)) / ((r : ℝ) + (s : ℝ))) * (T : ℝ) * Δ := by
      dsimp only [rhs]; field_simp
    linarith
  have hex_of_ge : ∀ (ρ : Measure (Fin T → ℝ × ℝ)) [IsProbabilityMeasure ρ],
      (∀ᵐ ctx ∂ρ, ∀ j, ctx j ∈ RSet Δ) →
      rhs ≤ ∫ ctx, regretTruthful M T ctx G ∂ρ →
      ∃ ctx : Fin T → ℝ × ℝ, (∀ j, AdmissiblePair Δ (ctx j).1 (ctx j).2) ∧
        rhs ≤ regretTruthful M T ctx G := by
    intro ρ _ hρR hge
    by_contra hnone
    push_neg at hnone
    have hlt_ae : ∀ᵐ ctx ∂ρ, regretTruthful M T ctx G < rhs :=
      hρR.mono fun ctx hctx => hnone ctx fun j => RSet_subset_admissible hΔ0 (hctx j)
    have hpos_ae : ∀ᵐ ctx ∂ρ, (0 : ℝ) < rhs - regretTruthful M T ctx G :=
      hlt_ae.mono fun ctx h => sub_pos.mpr h
    have hpos_int : 0 < ∫ ctx, (rhs - regretTruthful M T ctx G) ∂ρ :=
      integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h => h.le)
        ((integrable_const rhs).sub (hint_r ρ hρR)) |>.mpr (by
          have hsupp : ∀ᵐ ctx ∂ρ, ctx ∈ Function.support (fun ctx => rhs - regretTruthful M T ctx G) :=
            hpos_ae.mono fun ctx h => ne_of_gt h
          have hcompl : ρ (Function.support (fun ctx => rhs - regretTruthful M T ctx G))ᶜ = 0 :=
            ae_iff.mp hsupp
          have h1 : ρ (Function.support (fun ctx => rhs - regretTruthful M T ctx G)) = 1 := by
            have htot := measure_add_measure_compl
              (μ := ρ) (s := Function.support (fun ctx => rhs - regretTruthful M T ctx G))
              ((measurableSet_eq_fun (measurable_const.sub hm_r) measurable_const).compl)
            rw [hcompl, add_zero, measure_univ] at htot; exact htot
          rw [h1]; exact zero_lt_one)
    rw [integral_sub (integrable_const rhs) (hint_r ρ hρR), integral_const,
        measureReal_univ_eq_one, smul_eq_mul, one_mul] at hpos_int
    linarith
  rcases le_or_gt rhs (∫ ctx, regretTruthful M T ctx G ∂P1) with h1 | h1
  · exact hex_of_ge P1 hP1_R h1
  · exact hex_of_ge P2 hP2_R (by linarith)

-- Main Disproof Theorem 1: explicit universal constant `Δ * (1 - Δ) / (2 * (3 + Δ))`.

theorem frl525_disproof {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (T : ℕ) (M : Mechanism) (hNE : IsTruthfulNE M Δ ν T) :
    ∃ ctx : Fin T → ℝ × ℝ, (∀ j, AdmissiblePair Δ (ctx j).1 (ctx j).2) ∧
      (Δ * (1 - Δ) / (2 * (3 + Δ))) * (T : ℝ) ≤
        regretTruthful M T ctx (gaussMeasure (ν / 2)) := by
  by_cases hT : T = 0
  · subst hT
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    simp [regretTruthful, condRegret]
  · have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr hT
    rcases exists_rat_btwn (show Δ < (1 + Δ) / 2 by linarith) with ⟨q, hq1, hq2⟩
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast lt_trans hΔ0 hq1
    have hq_lt1 : q < 1 := by exact_mod_cast lt_trans hq2 (show (1 + Δ) / 2 < 1 by linarith)
    set r : ℕ := q.num.toNat
    set s : ℕ := q.den
    have hr_cast : (r : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hq_pos).le
    have hs_pos : 0 < s := q.pos
    have hq_eq : (q : ℝ) = (r : ℝ) / (s : ℝ) := by
      rw [Rat.cast_def]
      congr 1
      exact_mod_cast hr_cast.symm
    have hrs : r < s := by
      have h1 : ((r : ℝ) / (s : ℝ)) < 1 := by rw [← hq_eq]; exact_mod_cast hq_lt1
      have h2 : (r : ℝ) < (s : ℝ) := (div_lt_one (by exact_mod_cast hs_pos)).mp h1
      exact_mod_cast h2
    have hΔ_lt : Δ < (r : ℝ) / (s : ℝ) := by rw [← hq_eq]; exact hq1
    rcases regret_lower_bound_rational M hΔ0 hΔ1 hν hT1 hNE hrs hΔ_lt with ⟨ctx, hadm, hreg⟩
    refine ⟨ctx, hadm, le_trans ?_ hreg⟩
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg T)
    have hq_le : (r : ℝ) / (s : ℝ) ≤ (1 + Δ) / 2 := by rw [← hq_eq]; exact hq2.le
    have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hsr_pos : (0 : ℝ) < (r : ℝ) + (s : ℝ) := by positivity
    have h3Δ_pos : (0 : ℝ) < 3 + Δ := by linarith
    have hrat : (1 - Δ) / (3 + Δ) ≤ ((s : ℝ) - (r : ℝ)) / ((r : ℝ) + (s : ℝ)) := by
      rw [div_le_div_iff₀ h3Δ_pos hsr_pos]
      have h2r : 2 * (r : ℝ) ≤ (1 + Δ) * (s : ℝ) := by
        have := (div_le_iff₀ hs_posR).mp hq_le
        linarith
      nlinarith
    have hhalf : 0 ≤ Δ / 2 := by positivity
    calc Δ * (1 - Δ) / (2 * (3 + Δ))
        = (Δ / 2) * ((1 - Δ) / (3 + Δ)) := by field_simp
      _ ≤ (Δ / 2) * (((s : ℝ) - (r : ℝ)) / ((r : ℝ) + (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hrat hhalf
      _ = Δ * ((s : ℝ) - (r : ℝ)) / (2 * ((r : ℝ) + (s : ℝ))) := by field_simp

-- Main Disproof Theorem 2 (Sharp Supremum): for every `ε > 0`, some admissible `ctx`
-- attains truthful regret at least `(Δ * (1 - Δ) / (2 * (1 + Δ)) - ε) * T`.

theorem frl525_disproof_sharp_sup {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (T : ℕ) (M : Mechanism) (hNE : IsTruthfulNE M Δ ν T) :
    ∀ ε > 0, ∃ ctx : Fin T → ℝ × ℝ, (∀ j, AdmissiblePair Δ (ctx j).1 (ctx j).2) ∧
      ((Δ * (1 - Δ) / (2 * (1 + Δ))) - ε) * (T : ℝ) ≤
        regretTruthful M T ctx (gaussMeasure (ν / 2)) := by
  intro ε hε
  by_cases hT : T = 0
  · subst hT
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    simp [regretTruthful, condRegret]
  · have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr hT
    set δ : ℝ := min (1 - Δ) (ε * (1 + Δ) ^ 2 / Δ)
    have hδ : 0 < δ := lt_min (by linarith) (by positivity)
    rcases exists_rat_btwn (show Δ < Δ + δ by linarith) with ⟨q, hq1, hq2⟩
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast lt_trans hΔ0 hq1
    have hq_lt1 : (q : ℝ) < 1 := lt_of_lt_of_le hq2 (by
      have : δ ≤ 1 - Δ := min_le_left _ _; linarith)
    set r : ℕ := q.num.toNat
    set s : ℕ := q.den
    have hr_cast : (r : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hq_pos).le
    have hs_pos : 0 < s := q.pos
    have hq_eq : (q : ℝ) = (r : ℝ) / (s : ℝ) := by
      rw [Rat.cast_def]; congr 1; exact_mod_cast hr_cast.symm
    have hrs : r < s := by
      have h1 : ((r : ℝ) / (s : ℝ)) < 1 := by rw [← hq_eq]; exact hq_lt1
      have h2 : (r : ℝ) < (s : ℝ) := (div_lt_one (by exact_mod_cast hs_pos)).mp h1
      exact_mod_cast h2
    have hΔ_lt : Δ < (r : ℝ) / (s : ℝ) := by rw [← hq_eq]; exact hq1
    rcases regret_lower_bound_rational M hΔ0 hΔ1 hν hT1 hNE hrs hΔ_lt with ⟨ctx, hadm, hreg⟩
    refine ⟨ctx, hadm, le_trans ?_ hreg⟩
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg T)
    set x := (r : ℝ) / (s : ℝ)
    have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hx_eq : ((s : ℝ) - (r : ℝ)) / ((r : ℝ) + (s : ℝ)) = (1 - x) / (1 + x) := by
      dsimp only [x]; field_simp; ring
    have hdiff : Δ * (1 - Δ) / (2 * (1 + Δ)) - Δ * ((s : ℝ) - (r : ℝ)) / (2 * ((r : ℝ) + (s : ℝ))) =
        Δ * (x - Δ) / ((1 + Δ) * (1 + x)) := by
      have hsr_ne : (r : ℝ) + (s : ℝ) ≠ 0 := by positivity
      have h1x_ne : (1 + x) ≠ 0 := by positivity
      have hrewrite : Δ * ((s : ℝ) - (r : ℝ)) / (2 * ((r : ℝ) + (s : ℝ))) =
          Δ * (1 - x) / (2 * (1 + x)) := by
        calc Δ * ((s : ℝ) - (r : ℝ)) / (2 * ((r : ℝ) + (s : ℝ)))
            = (Δ / 2) * (((s : ℝ) - (r : ℝ)) / ((r : ℝ) + (s : ℝ))) := by field_simp
          _ = (Δ / 2) * ((1 - x) / (1 + x)) := by rw [hx_eq]
          _ = Δ * (1 - x) / (2 * (1 + x)) := by field_simp
      rw [hrewrite]
      have h1Δ : (1 + Δ) ≠ 0 := by linarith
      field_simp; ring
    have hgap_le : Δ * (x - Δ) / ((1 + Δ) * (1 + x)) ≤ ε := by
      have hx_le : x - Δ ≤ δ := by
        have : x < Δ + δ := by rw [← hq_eq]; exact hq2
        linarith
      have hδ_le : δ ≤ ε * (1 + Δ) ^ 2 / Δ := min_le_right _ _
      have hnum : Δ * (x - Δ) ≤ ε * (1 + Δ) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left (hx_le.trans hδ_le) hΔ0.le
        have h2 : Δ * (ε * (1 + Δ) ^ 2 / Δ) = ε * (1 + Δ) ^ 2 := by field_simp
        linarith
      have hden_ge : (1 + Δ) ^ 2 ≤ (1 + Δ) * (1 + x) := by nlinarith
      have hden_pos : 0 < (1 + Δ) * (1 + x) := by nlinarith
      rw [div_le_iff₀ hden_pos]
      nlinarith
    linarith

-- ============================================================================
-- Section 6.2: Kuhn Behavioral-Strategy Reduction for Correlated-Seed Mechanisms
-- ============================================================================

structure RandomizedMechanism (Ω : Type*) [MeasurableSpace Ω] (μΩ : Measure Ω)
    [IsProbabilityMeasure μΩ] where
  q : (t : ℕ) → Ω → History t → ℝ → ℝ → ℝ
  q_nonneg : ∀ t ω h x y, 0 ≤ q t ω h x y
  q_le_one : ∀ t ω h x y, q t ω h x y ≤ 1
  q_meas : ∀ t, Measurable (fun z : Ω × History t × ℝ × ℝ => q t z.1 z.2.1 z.2.2.1 z.2.2.2)

def seedMech {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω} [IsProbabilityMeasure μΩ]
    (R : RandomizedMechanism Ω μΩ) (ω : Ω) : Mechanism where
  p t h x y := R.q t ω h x y
  p_nonneg t h x y := R.q_nonneg t ω h x y
  p_le_one t h x y := R.q_le_one t ω h x y
  p_meas t := (R.q_meas t).comp ((measurable_const (a := ω)).prodMk measurable_id)

def randStrategyUtil {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω} [IsProbabilityMeasure μΩ]
    (R : RandomizedMechanism Ω μΩ) (P : Measure ℝ) (σ₁ σ₂ : Strategy) (T : ℕ)
    (ctx : Fin T → ℝ × ℝ) : ℝ :=
  ∫ ω, strategyUtil (seedMech R ω) P σ₁ σ₂ 0 T emptyHist ctx ∂μΩ

def randCondUtil {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω} [IsProbabilityMeasure μΩ]
    (R : RandomizedMechanism Ω μΩ) (P : Measure ℝ) (T : ℕ)
    (rep ctx : Fin T → ℝ × ℝ) : ℝ :=
  ∫ ω, condUtil (seedMech R ω) P 0 T emptyHist rep ctx ∂μΩ

def randRegretTruthful {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω} [IsProbabilityMeasure μΩ]
    (R : RandomizedMechanism Ω μΩ) (T : ℕ) (ctx : Fin T → ℝ × ℝ) (P : Measure ℝ) : ℝ :=
  ∫ ω, regretTruthful (seedMech R ω) T ctx P ∂μΩ

def IsTruthfulNERand {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω} [IsProbabilityMeasure μΩ]
    (R : RandomizedMechanism Ω μΩ) (Δ ν : ℝ) (T : ℕ) : Prop :=
  ∀ (ctx : Fin T → ℝ × ℝ) (hadm : ∀ s, AdmissiblePair Δ (ctx s).1 (ctx s).2)
    (P : Measure ℝ), IsSubGaussian ν P →
    (∀ σ₁ : Strategy,
      randStrategyUtil R P σ₁ (truthful2 ctx fun s => (hadm s).2.1) T ctx ≤
      randCondUtil R P T ctx ctx) ∧
    (∀ σ₂ : Strategy,
      randCondUtil R P T ctx ctx ≤
      randStrategyUtil R P (truthful1 ctx fun s => (hadm s).1) σ₂ T ctx)

lemma measurable_seedPiWeight {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) :
    ∀ t : ℕ, Measurable (fun z : Ω × History t => piWeight (seedMech R z.1) t z.2)
  | 0 => measurable_const
  | t + 1 => by
    have hih := measurable_seedPiWeight R t
    have hprev : Measurable (fun z : Ω × History (t + 1) =>
        (z.1, (Fin.init z.2.1, Fin.init z.2.2.1, Fin.init z.2.2.2))) :=
      measurable_fst.prodMk
        (((measurable_pi_lambda _ fun i => (measurable_pi_apply i.castSucc).comp (measurable_fst.comp measurable_snd)).prodMk
         ((measurable_pi_lambda _ fun i => (measurable_pi_apply i.castSucc).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          (measurable_pi_lambda _ fun i => (measurable_pi_apply i.castSucc).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
    have hq : Measurable (fun z : Ω × History (t + 1) =>
        R.q t z.1 (Fin.init z.2.1, Fin.init z.2.2.1, Fin.init z.2.2.2)
          (z.2.1 (Fin.last t)).1 (z.2.1 (Fin.last t)).2) :=
      (R.q_meas t).comp (measurable_fst.prodMk
        ((measurable_snd.comp hprev).prodMk
          (((measurable_fst.comp ((measurable_pi_apply (Fin.last t)).comp (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp ((measurable_pi_apply (Fin.last t)).comp (measurable_fst.comp measurable_snd)))))))
    have hset : MeasurableSet {z : Ω × History (t + 1) | z.2.2.1 (Fin.last t) = true} :=
      (measurableSet_singleton true).preimage
        ((measurable_pi_apply (Fin.last t)).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    exact (hih.comp hprev).mul (Measurable.ite hset hq (measurable_const.sub hq))

lemma measurable_seedStrategyUtil {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) (P : Measure ℝ) [SFinite P]
    (σ₁ σ₂ : Strategy) :
    ∀ m t, Measurable (fun z : Ω × History t × (Fin m → ℝ × ℝ) =>
      strategyUtil (seedMech R z.1) P σ₁ σ₂ t m z.2.1 z.2.2)
  | 0, _ => measurable_const
  | m + 1, t => by
    have hih := measurable_seedStrategyUtil R P σ₁ σ₂ m (t + 1)
    have hhist : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) => z.2.1) :=
      measurable_fst.comp measurable_snd
    have hctx : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) => z.2.2) :=
      measurable_snd.comp measurable_snd
    have hx : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) => σ₁.act t z.2.1.2) :=
      (σ₁.act_meas t).comp (measurable_snd.comp hhist)
    have hy : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) => σ₂.act t z.2.1.2) :=
      (σ₂.act_meas t).comp (measurable_snd.comp hhist)
    have hq : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) =>
        R.q t z.1 z.2.1 (σ₁.act t z.2.1.2) (σ₂.act t z.2.1.2)) :=
      (R.q_meas t).comp (measurable_fst.prodMk (hhist.prodMk (hx.prodMk hy)))
    have htail : Measurable (fun p : (Ω × History t × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        (fun k : Fin m => p.1.2.2 k.succ)) :=
      measurable_pi_lambda _ fun k => (measurable_pi_apply k.succ).comp (hctx.comp measurable_fst)
    have hf1 : Measurable (fun p : (Ω × History t × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        strategyUtil (seedMech R p.1.1) P σ₁ σ₂ (t + 1) m
          (extHist p.1.2.1 (σ₁.act t p.1.2.1.2, σ₂.act t p.1.2.1.2) true ((p.1.2.2 0).1 + p.2))
          (fun k => p.1.2.2 k.succ)) :=
      hih.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_extHist.comp ((hhist.comp measurable_fst).prodMk
          (((hx.comp measurable_fst).prodMk (hy.comp measurable_fst)).prodMk
            ((measurable_const (a := true)).prodMk
              ((measurable_fst.comp ((measurable_pi_apply 0).comp (hctx.comp measurable_fst))).add measurable_snd))))).prodMk
          htail))
    have hf2 : Measurable (fun p : (Ω × History t × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        strategyUtil (seedMech R p.1.1) P σ₁ σ₂ (t + 1) m
          (extHist p.1.2.1 (σ₁.act t p.1.2.1.2, σ₂.act t p.1.2.1.2) false ((p.1.2.2 0).2 + p.2))
          (fun k => p.1.2.2 k.succ)) :=
      hih.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_extHist.comp ((hhist.comp measurable_fst).prodMk
          (((hx.comp measurable_fst).prodMk (hy.comp measurable_fst)).prodMk
            ((measurable_const (a := false)).prodMk
              ((measurable_snd.comp ((measurable_pi_apply 0).comp (hctx.comp measurable_fst))).add measurable_snd))))).prodMk
          htail))
    have hi1 := (hf1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    have hi2 := (hf2.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    exact (hq.mul (measurable_const.add hi1)).add ((measurable_const.sub hq).mul hi2)

lemma measurable_seedCondUtil {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) (P : Measure ℝ) [SFinite P] :
    ∀ m t, Measurable (fun z : Ω × History t × (Fin m → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
      condUtil (seedMech R z.1) P t m z.2.1 z.2.2.1 z.2.2.2)
  | 0, _ => measurable_const
  | m + 1, t => by
    have hih := measurable_seedCondUtil R P m (t + 1)
    have hhist : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) => z.2.1) :=
      measurable_fst.comp measurable_snd
    have hrep : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) => z.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hctx : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) => z.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hr0 : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) => z.2.2.1 0) :=
      (measurable_pi_apply 0).comp hrep
    have hq : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) =>
        R.q t z.1 z.2.1 (z.2.2.1 0).1 (z.2.2.1 0).2) :=
      (R.q_meas t).comp (measurable_fst.prodMk (hhist.prodMk ((measurable_fst.comp hr0).prodMk (measurable_snd.comp hr0))))
    have hrtail : Measurable (fun p : (Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        (fun k : Fin m => p.1.2.2.1 k.succ)) :=
      measurable_pi_lambda _ fun k => (measurable_pi_apply k.succ).comp (hrep.comp measurable_fst)
    have hctail : Measurable (fun p : (Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        (fun k : Fin m => p.1.2.2.2 k.succ)) :=
      measurable_pi_lambda _ fun k => (measurable_pi_apply k.succ).comp (hctx.comp measurable_fst)
    have hf1 : Measurable (fun p : (Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        condUtil (seedMech R p.1.1) P (t + 1) m
          (extHist p.1.2.1 (p.1.2.2.1 0) true ((p.1.2.2.2 0).1 + p.2))
          (fun k => p.1.2.2.1 k.succ) (fun k => p.1.2.2.2 k.succ)) :=
      hih.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_extHist.comp ((hhist.comp measurable_fst).prodMk
          ((hr0.comp measurable_fst).prodMk ((measurable_const (a := true)).prodMk
            ((measurable_fst.comp ((measurable_pi_apply 0).comp (hctx.comp measurable_fst))).add measurable_snd))))).prodMk
          (hrtail.prodMk hctail)))
    have hf2 : Measurable (fun p : (Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        condUtil (seedMech R p.1.1) P (t + 1) m
          (extHist p.1.2.1 (p.1.2.2.1 0) false ((p.1.2.2.2 0).2 + p.2))
          (fun k => p.1.2.2.1 k.succ) (fun k => p.1.2.2.2 k.succ)) :=
      hih.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_extHist.comp ((hhist.comp measurable_fst).prodMk
          ((hr0.comp measurable_fst).prodMk ((measurable_const (a := false)).prodMk
            ((measurable_snd.comp ((measurable_pi_apply 0).comp (hctx.comp measurable_fst))).add measurable_snd))))).prodMk
          (hrtail.prodMk hctail)))
    have hi1 := (hf1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    have hi2 := (hf2.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    exact (hq.mul (measurable_const.add hi1)).add ((measurable_const.sub hq).mul hi2)

lemma measurable_seedCondRegret {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) (P : Measure ℝ) [SFinite P] :
    ∀ m t, Measurable (fun z : Ω × History t × (Fin m → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
      condRegret (seedMech R z.1) P t m z.2.1 z.2.2.1 z.2.2.2)
  | 0, _ => measurable_const
  | m + 1, t => by
    have hih := measurable_seedCondRegret R P m (t + 1)
    have hhist : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) => z.2.1) :=
      measurable_fst.comp measurable_snd
    have hrep : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) => z.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hctx : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) => z.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hr0 : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) => z.2.2.1 0) :=
      (measurable_pi_apply 0).comp hrep
    have hc0 : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) => z.2.2.2 0) :=
      (measurable_pi_apply 0).comp hctx
    have hμ : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) => (z.2.2.2 0).1) :=
      measurable_fst.comp hc0
    have hν : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) => (z.2.2.2 0).2) :=
      measurable_snd.comp hc0
    have hq : Measurable (fun z : Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) =>
        R.q t z.1 z.2.1 (z.2.2.1 0).1 (z.2.2.1 0).2) :=
      (R.q_meas t).comp (measurable_fst.prodMk (hhist.prodMk ((measurable_fst.comp hr0).prodMk (measurable_snd.comp hr0))))
    have hrtail : Measurable (fun p : (Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        (fun k : Fin m => p.1.2.2.1 k.succ)) :=
      measurable_pi_lambda _ fun k => (measurable_pi_apply k.succ).comp (hrep.comp measurable_fst)
    have hctail : Measurable (fun p : (Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        (fun k : Fin m => p.1.2.2.2 k.succ)) :=
      measurable_pi_lambda _ fun k => (measurable_pi_apply k.succ).comp (hctx.comp measurable_fst)
    have hf1 : Measurable (fun p : (Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        condRegret (seedMech R p.1.1) P (t + 1) m
          (extHist p.1.2.1 (p.1.2.2.1 0) true ((p.1.2.2.2 0).1 + p.2))
          (fun k => p.1.2.2.1 k.succ) (fun k => p.1.2.2.2 k.succ)) :=
      hih.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_extHist.comp ((hhist.comp measurable_fst).prodMk
          ((hr0.comp measurable_fst).prodMk ((measurable_const (a := true)).prodMk
            ((hμ.comp measurable_fst).add measurable_snd))))).prodMk
          (hrtail.prodMk hctail)))
    have hf2 : Measurable (fun p : (Ω × History t × (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) × ℝ =>
        condRegret (seedMech R p.1.1) P (t + 1) m
          (extHist p.1.2.1 (p.1.2.2.1 0) false ((p.1.2.2.2 0).2 + p.2))
          (fun k => p.1.2.2.1 k.succ) (fun k => p.1.2.2.2 k.succ)) :=
      hih.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_extHist.comp ((hhist.comp measurable_fst).prodMk
          ((hr0.comp measurable_fst).prodMk ((measurable_const (a := false)).prodMk
            ((hν.comp measurable_fst).add measurable_snd))))).prodMk
          (hrtail.prodMk hctail)))
    have hi1 := (hf1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    have hi2 := (hf2.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    exact (hq.mul (((hμ.max hν).sub hμ).add hi1)).add
      ((measurable_const.sub hq).mul (((hμ.max hν).sub hν).add hi2))

def barPiWeight {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω} [IsProbabilityMeasure μΩ]
    (R : RandomizedMechanism Ω μΩ) (t : ℕ) (h : History t) : ℝ :=
  ∫ ω, piWeight (seedMech R ω) t h ∂μΩ

def barPiWeightTrue {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω} [IsProbabilityMeasure μΩ]
    (R : RandomizedMechanism Ω μΩ) (t : ℕ) (h : History t) (x y : ℝ) : ℝ :=
  ∫ ω, piWeight (seedMech R ω) t h * R.q t ω h x y ∂μΩ

lemma barPiWeight_nonneg {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω} [IsProbabilityMeasure μΩ]
    (R : RandomizedMechanism Ω μΩ) (t : ℕ) (h : History t) : 0 ≤ barPiWeight R t h :=
  integral_nonneg fun ω => piWeight_nonneg (seedMech R ω) t h

lemma barPiWeightTrue_nonneg {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) (t : ℕ) (h : History t) (x y : ℝ) :
    0 ≤ barPiWeightTrue R t h x y :=
  integral_nonneg fun ω => mul_nonneg (piWeight_nonneg (seedMech R ω) t h) (R.q_nonneg t ω h x y)

lemma barPiWeightTrue_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω} [IsProbabilityMeasure μΩ]
    (R : RandomizedMechanism Ω μΩ) (t : ℕ) (h : History t) (x y : ℝ) :
    barPiWeightTrue R t h x y ≤ barPiWeight R t h := by
  have hint1 : Integrable (fun ω => piWeight (seedMech R ω) t h * R.q t ω h x y) μΩ :=
    integrable_of_bounded (B := 1)
      (((measurable_seedPiWeight R t).comp (measurable_id.prodMk (measurable_const (a := h)))).mul
       ((R.q_meas t).comp (measurable_id.prodMk (measurable_const (a := (h, (x, y)))))))
      fun ω => by
        have h1 := piWeight_nonneg (seedMech R ω) t h
        have h2 := piWeight_le_one (seedMech R ω) t h
        have h3 := R.q_nonneg t ω h x y
        have h4 := R.q_le_one t ω h x y
        rw [abs_of_nonneg (mul_nonneg h1 h3)]; nlinarith
  have hint2 : Integrable (fun ω => piWeight (seedMech R ω) t h) μΩ :=
    integrable_of_bounded (B := 1)
      ((measurable_seedPiWeight R t).comp (measurable_id.prodMk (measurable_const (a := h))))
      fun ω => by
        rw [abs_of_nonneg (piWeight_nonneg (seedMech R ω) t h)]
        exact piWeight_le_one (seedMech R ω) t h
  exact integral_mono hint1 hint2 fun ω =>
    mul_le_of_le_one_right (piWeight_nonneg (seedMech R ω) t h) (R.q_le_one t ω h x y)

def kuhnBehavioral {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω} [IsProbabilityMeasure μΩ]
    (R : RandomizedMechanism Ω μΩ) : Mechanism where
  p t h x y := if 0 < barPiWeight R t h then barPiWeightTrue R t h x y / barPiWeight R t h else 1 / 2
  p_nonneg t h x y := by
    split_ifs with hpos
    · exact div_nonneg (barPiWeightTrue_nonneg R t h x y) hpos.le
    · norm_num
  p_le_one t h x y := by
    split_ifs with hpos
    · exact (div_le_one hpos).mpr (barPiWeightTrue_le R t h x y)
    · norm_num
  p_meas t := by
    have hm1 : Measurable (fun z : History t × ℝ × ℝ => barPiWeight R t z.1) := by
      have hm_in : Measurable (fun p : (History t × ℝ × ℝ) × Ω => piWeight (seedMech R p.2) t p.1.1) :=
        (measurable_seedPiWeight R t).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
      exact (hm_in.stronglyMeasurable.integral_prod_right' (ν := μΩ)).measurable
    have hm2 : Measurable (fun z : History t × ℝ × ℝ => barPiWeightTrue R t z.1 z.2.1 z.2.2) := by
      have hm_in : Measurable (fun p : (History t × ℝ × ℝ) × Ω =>
          piWeight (seedMech R p.2) t p.1.1 * R.q t p.2 p.1.1 p.1.2.1 p.1.2.2) :=
        ((measurable_seedPiWeight R t).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
        ((R.q_meas t).comp (measurable_snd.prodMk measurable_fst))
      exact (hm_in.stronglyMeasurable.integral_prod_right' (ν := μΩ)).measurable
    exact Measurable.ite (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm1)
      (hm2.div hm1) measurable_const

lemma barPiWeight_mul_kuhn_true {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) (t : ℕ) (h : History t)
    (x y r : ℝ) :
    barPiWeight R t h * (kuhnBehavioral R).p t h x y =
      barPiWeight R (t + 1) (extHist h (x, y) true r) := by
  have heq_ext : barPiWeight R (t + 1) (extHist h (x, y) true r) = barPiWeightTrue R t h x y := by
    unfold barPiWeight barPiWeightTrue
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [piWeight_extHist]; simp [seedMech]
  rw [heq_ext]
  dsimp only [kuhnBehavioral]
  split_ifs with hpos
  · exact mul_div_cancel₀ _ hpos.ne'
  · have h0 : barPiWeight R t h = 0 := le_antisymm (not_lt.mp hpos) (barPiWeight_nonneg R t h)
    have htrue0 : barPiWeightTrue R t h x y = 0 :=
      le_antisymm (h0 ▸ barPiWeightTrue_le R t h x y) (barPiWeightTrue_nonneg R t h x y)
    rw [h0, htrue0, zero_mul]

lemma barPiWeight_mul_kuhn_false {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) (t : ℕ) (h : History t)
    (x y r : ℝ) :
    barPiWeight R t h * (1 - (kuhnBehavioral R).p t h x y) =
      barPiWeight R (t + 1) (extHist h (x, y) false r) := by
  have hint_pi : Integrable (fun ω => piWeight (seedMech R ω) t h) μΩ :=
    integrable_of_bounded (B := 1)
      ((measurable_seedPiWeight R t).comp (measurable_id.prodMk (measurable_const (a := h))))
      fun ω => by
        rw [abs_of_nonneg (piWeight_nonneg (seedMech R ω) t h)]
        exact piWeight_le_one (seedMech R ω) t h
  have hint_tr : Integrable (fun ω => piWeight (seedMech R ω) t h * R.q t ω h x y) μΩ :=
    integrable_of_bounded (B := 1)
      (((measurable_seedPiWeight R t).comp (measurable_id.prodMk (measurable_const (a := h)))).mul
       ((R.q_meas t).comp (measurable_id.prodMk (measurable_const (a := (h, (x, y)))))))
      fun ω => by
        have h1 := piWeight_nonneg (seedMech R ω) t h
        have h2 := piWeight_le_one (seedMech R ω) t h
        have h3 := R.q_nonneg t ω h x y
        have h4 := R.q_le_one t ω h x y
        rw [abs_of_nonneg (mul_nonneg h1 h3)]; nlinarith
  have heq_ext : barPiWeight R (t + 1) (extHist h (x, y) false r) =
      barPiWeight R t h - barPiWeightTrue R t h x y := by
    unfold barPiWeight barPiWeightTrue
    rw [← integral_sub hint_pi hint_tr]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [piWeight_extHist]; simp only [Bool.false_eq_true, ↓reduceIte, seedMech]; ring
  rw [heq_ext, mul_sub, mul_one, barPiWeight_mul_kuhn_true R t h x y r]
  unfold barPiWeight barPiWeightTrue
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [piWeight_extHist]; simp [seedMech]

lemma weighted_strategyUtil_kuhn {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) (P : Measure ℝ)
    [IsProbabilityMeasure P] (σ₁ σ₂ : Strategy) :
    ∀ (m t : ℕ) (h : History t) (ctx : Fin m → ℝ × ℝ),
      barPiWeight R t h * strategyUtil (kuhnBehavioral R) P σ₁ σ₂ t m h ctx =
      ∫ ω, piWeight (seedMech R ω) t h * strategyUtil (seedMech R ω) P σ₁ σ₂ t m h ctx ∂μΩ
  | 0, _, _, _ => by simp [strategyUtil]
  | m + 1, t, h, ctx => by
    set x := σ₁.act t h.2
    set y := σ₂.act t h.2
    set μ := (ctx 0).1
    set ν_ := (ctx 0).2
    let ctx' : Fin m → ℝ × ℝ := fun k => ctx k.succ
    have hstep_lhs : barPiWeight R t h * strategyUtil (kuhnBehavioral R) P σ₁ σ₂ t (m + 1) h ctx =
        barPiWeight R (t + 1) (extHist h (x, y) true 0) +
        (∫ ξ, barPiWeight R (t + 1) (extHist h (x, y) true (μ + ξ)) *
          strategyUtil (kuhnBehavioral R) P σ₁ σ₂ (t + 1) m (extHist h (x, y) true (μ + ξ)) ctx' ∂P) +
        (∫ ξ, barPiWeight R (t + 1) (extHist h (x, y) false (ν_ + ξ)) *
          strategyUtil (kuhnBehavioral R) P σ₁ σ₂ (t + 1) m (extHist h (x, y) false (ν_ + ξ)) ctx' ∂P) := by
      simp only [strategyUtil]
      have hconst1 : ∀ r : ℝ, barPiWeight R (t + 1) (extHist h (x, y) true r) =
          barPiWeight R t h * (kuhnBehavioral R).p t h x y :=
        fun r => (barPiWeight_mul_kuhn_true R t h x y r).symm
      have hconst2 : ∀ r : ℝ, barPiWeight R (t + 1) (extHist h (x, y) false r) =
          barPiWeight R t h * (1 - (kuhnBehavioral R).p t h x y) :=
        fun r => (barPiWeight_mul_kuhn_false R t h x y r).symm
      simp_rw [hconst1, hconst2, integral_const_mul]
      ring
    rw [hstep_lhs]
    have hih1 : ∀ ξ : ℝ,
        barPiWeight R (t + 1) (extHist h (x, y) true (μ + ξ)) *
          strategyUtil (kuhnBehavioral R) P σ₁ σ₂ (t + 1) m (extHist h (x, y) true (μ + ξ)) ctx' =
        ∫ ω, piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true (μ + ξ)) *
          strategyUtil (seedMech R ω) P σ₁ σ₂ (t + 1) m (extHist h (x, y) true (μ + ξ)) ctx' ∂μΩ :=
      fun ξ => weighted_strategyUtil_kuhn R P σ₁ σ₂ m (t + 1) _ _
    have hih2 : ∀ ξ : ℝ,
        barPiWeight R (t + 1) (extHist h (x, y) false (ν_ + ξ)) *
          strategyUtil (kuhnBehavioral R) P σ₁ σ₂ (t + 1) m (extHist h (x, y) false (ν_ + ξ)) ctx' =
        ∫ ω, piWeight (seedMech R ω) (t + 1) (extHist h (x, y) false (ν_ + ξ)) *
          strategyUtil (seedMech R ω) P σ₁ σ₂ (t + 1) m (extHist h (x, y) false (ν_ + ξ)) ctx' ∂μΩ :=
      fun ξ => weighted_strategyUtil_kuhn R P σ₁ σ₂ m (t + 1) _ _
    simp_rw [hih1, hih2]
    have hint_prod : ∀ (b : Bool) (c : ℝ),
        Integrable (fun p : ℝ × Ω =>
          piWeight (seedMech R p.2) (t + 1) (extHist h (x, y) b (c + p.1)) *
            strategyUtil (seedMech R p.2) P σ₁ σ₂ (t + 1) m (extHist h (x, y) b (c + p.1)) ctx')
          (P.prod μΩ) := fun b c =>
      integrable_of_bounded (B := (m : ℝ))
        ((((measurable_seedPiWeight R (t + 1)).comp (measurable_snd.prodMk
            (measurable_extHist.comp ((measurable_const (a := h)).prodMk
              ((measurable_const (a := (x, y))).prodMk ((measurable_const (a := b)).prodMk
                ((measurable_const (a := c)).add measurable_fst)))))))).mul
         ((measurable_seedStrategyUtil R P σ₁ σ₂ m (t + 1)).comp (measurable_snd.prodMk
            ((measurable_extHist.comp ((measurable_const (a := h)).prodMk
              ((measurable_const (a := (x, y))).prodMk ((measurable_const (a := b)).prodMk
                ((measurable_const (a := c)).add measurable_fst))))).prodMk
             (measurable_const (a := ctx'))))))
        fun p => by
          have h1 := piWeight_nonneg (seedMech R p.2) (t + 1) (extHist h (x, y) b (c + p.1))
          have h2 := piWeight_le_one (seedMech R p.2) (t + 1) (extHist h (x, y) b (c + p.1))
          have h3 := strategyUtil_nonneg (seedMech R p.2) P σ₁ σ₂ m (t + 1) (extHist h (x, y) b (c + p.1)) ctx'
          have h4 := strategyUtil_le (seedMech R p.2) P σ₁ σ₂ m (t + 1) (extHist h (x, y) b (c + p.1)) ctx'
          rw [abs_of_nonneg (mul_nonneg h1 h3)]; nlinarith
    have hsw1 := integral_integral_swap (f := fun ξ ω =>
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true (μ + ξ)) *
          strategyUtil (seedMech R ω) P σ₁ σ₂ (t + 1) m (extHist h (x, y) true (μ + ξ)) ctx')
      (hint_prod true μ)
    have hsw2 := integral_integral_swap (f := fun ξ ω =>
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) false (ν_ + ξ)) *
          strategyUtil (seedMech R ω) P σ₁ σ₂ (t + 1) m (extHist h (x, y) false (ν_ + ξ)) ctx')
      (hint_prod false ν_)
    rw [hsw1, hsw2]
    dsimp only
    have hint_t0 : Integrable (fun ω => piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true 0)) μΩ :=
      integrable_of_bounded (B := 1)
        ((measurable_seedPiWeight R (t + 1)).comp
          (measurable_id.prodMk (measurable_const (a := extHist h (x, y) true 0))))
        fun ω => by
          rw [abs_of_nonneg (piWeight_nonneg (seedMech R ω) (t + 1) _)]
          exact piWeight_le_one (seedMech R ω) (t + 1) _
    have hint_t1 : Integrable (fun ω => ∫ ξ,
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true (μ + ξ)) *
          strategyUtil (seedMech R ω) P σ₁ σ₂ (t + 1) m (extHist h (x, y) true (μ + ξ)) ctx' ∂P) μΩ :=
      (hint_prod true μ).integral_prod_right
    have hint_t2 : Integrable (fun ω => ∫ ξ,
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) false (ν_ + ξ)) *
          strategyUtil (seedMech R ω) P σ₁ σ₂ (t + 1) m (extHist h (x, y) false (ν_ + ξ)) ctx' ∂P) μΩ :=
      (hint_prod false ν_).integral_prod_right
    have hint_t01 : Integrable (fun ω =>
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true 0) +
        ∫ ξ, piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true (μ + ξ)) *
          strategyUtil (seedMech R ω) P σ₁ σ₂ (t + 1) m (extHist h (x, y) true (μ + ξ)) ctx' ∂P) μΩ :=
      hint_t0.add hint_t1
    unfold barPiWeight
    rw [← integral_add hint_t0 hint_t1, ← integral_add hint_t01 hint_t2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    simp only [piWeight_extHist, ↓reduceIte, Bool.false_eq_true, strategyUtil, seedMech,
      integral_const_mul]
    ring

lemma weighted_condUtil_kuhn {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∀ (m t : ℕ) (h : History t) (rep ctx : Fin m → ℝ × ℝ),
      barPiWeight R t h * condUtil (kuhnBehavioral R) P t m h rep ctx =
      ∫ ω, piWeight (seedMech R ω) t h * condUtil (seedMech R ω) P t m h rep ctx ∂μΩ
  | 0, _, _, _, _ => by simp [condUtil]
  | m + 1, t, h, rep, ctx => by
    set x := (rep 0).1
    set y := (rep 0).2
    set μ := (ctx 0).1
    set ν_ := (ctx 0).2
    let rep' : Fin m → ℝ × ℝ := fun k => rep k.succ
    let ctx' : Fin m → ℝ × ℝ := fun k => ctx k.succ
    have hstep_lhs : barPiWeight R t h * condUtil (kuhnBehavioral R) P t (m + 1) h rep ctx =
        barPiWeight R (t + 1) (extHist h (x, y) true 0) +
        (∫ ξ, barPiWeight R (t + 1) (extHist h (x, y) true (μ + ξ)) *
          condUtil (kuhnBehavioral R) P (t + 1) m (extHist h (x, y) true (μ + ξ)) rep' ctx' ∂P) +
        (∫ ξ, barPiWeight R (t + 1) (extHist h (x, y) false (ν_ + ξ)) *
          condUtil (kuhnBehavioral R) P (t + 1) m (extHist h (x, y) false (ν_ + ξ)) rep' ctx' ∂P) := by
      simp only [condUtil]
      have hconst1 : ∀ r : ℝ, barPiWeight R (t + 1) (extHist h (x, y) true r) =
          barPiWeight R t h * (kuhnBehavioral R).p t h x y :=
        fun r => (barPiWeight_mul_kuhn_true R t h x y r).symm
      have hconst2 : ∀ r : ℝ, barPiWeight R (t + 1) (extHist h (x, y) false r) =
          barPiWeight R t h * (1 - (kuhnBehavioral R).p t h x y) :=
        fun r => (barPiWeight_mul_kuhn_false R t h x y r).symm
      simp_rw [hconst1, hconst2, integral_const_mul]
      ring
    rw [hstep_lhs]
    have hih1 := fun ξ => weighted_condUtil_kuhn R P m (t + 1) (extHist h (x, y) true (μ + ξ)) rep' ctx'
    have hih2 := fun ξ => weighted_condUtil_kuhn R P m (t + 1) (extHist h (x, y) false (ν_ + ξ)) rep' ctx'
    simp_rw [hih1, hih2]
    have hint_prod : ∀ (b : Bool) (c : ℝ),
        Integrable (fun p : ℝ × Ω =>
          piWeight (seedMech R p.2) (t + 1) (extHist h (x, y) b (c + p.1)) *
            condUtil (seedMech R p.2) P (t + 1) m (extHist h (x, y) b (c + p.1)) rep' ctx')
          (P.prod μΩ) := fun b c =>
      integrable_of_bounded (B := (m : ℝ))
        ((((measurable_seedPiWeight R (t + 1)).comp (measurable_snd.prodMk
            (measurable_extHist.comp ((measurable_const (a := h)).prodMk
              ((measurable_const (a := (x, y))).prodMk ((measurable_const (a := b)).prodMk
                ((measurable_const (a := c)).add measurable_fst)))))))).mul
         ((measurable_seedCondUtil R P m (t + 1)).comp (measurable_snd.prodMk
            ((measurable_extHist.comp ((measurable_const (a := h)).prodMk
              ((measurable_const (a := (x, y))).prodMk ((measurable_const (a := b)).prodMk
                ((measurable_const (a := c)).add measurable_fst))))).prodMk
             ((measurable_const (a := rep')).prodMk (measurable_const (a := ctx')))))))
        fun p => by
          have h1 := piWeight_nonneg (seedMech R p.2) (t + 1) (extHist h (x, y) b (c + p.1))
          have h2 := piWeight_le_one (seedMech R p.2) (t + 1) (extHist h (x, y) b (c + p.1))
          have h3 := condUtil_nonneg (seedMech R p.2) P m (t + 1) (extHist h (x, y) b (c + p.1)) rep' ctx'
          have h4 := condUtil_le (seedMech R p.2) P m (t + 1) (extHist h (x, y) b (c + p.1)) rep' ctx'
          rw [abs_of_nonneg (mul_nonneg h1 h3)]; nlinarith
    have hsw1 := integral_integral_swap (f := fun ξ ω =>
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true (μ + ξ)) *
          condUtil (seedMech R ω) P (t + 1) m (extHist h (x, y) true (μ + ξ)) rep' ctx')
      (hint_prod true μ)
    have hsw2 := integral_integral_swap (f := fun ξ ω =>
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) false (ν_ + ξ)) *
          condUtil (seedMech R ω) P (t + 1) m (extHist h (x, y) false (ν_ + ξ)) rep' ctx')
      (hint_prod false ν_)
    rw [hsw1, hsw2]
    dsimp only
    have hint_t0 : Integrable (fun ω => piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true 0)) μΩ :=
      integrable_of_bounded (B := 1)
        ((measurable_seedPiWeight R (t + 1)).comp
          (measurable_id.prodMk (measurable_const (a := extHist h (x, y) true 0))))
        fun ω => by
          rw [abs_of_nonneg (piWeight_nonneg (seedMech R ω) (t + 1) _)]
          exact piWeight_le_one (seedMech R ω) (t + 1) _
    have hint_t1 : Integrable (fun ω => ∫ ξ,
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true (μ + ξ)) *
          condUtil (seedMech R ω) P (t + 1) m (extHist h (x, y) true (μ + ξ)) rep' ctx' ∂P) μΩ :=
      (hint_prod true μ).integral_prod_right
    have hint_t2 : Integrable (fun ω => ∫ ξ,
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) false (ν_ + ξ)) *
          condUtil (seedMech R ω) P (t + 1) m (extHist h (x, y) false (ν_ + ξ)) rep' ctx' ∂P) μΩ :=
      (hint_prod false ν_).integral_prod_right
    have hint_t01 : Integrable (fun ω =>
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true 0) +
        ∫ ξ, piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true (μ + ξ)) *
          condUtil (seedMech R ω) P (t + 1) m (extHist h (x, y) true (μ + ξ)) rep' ctx' ∂P) μΩ :=
      hint_t0.add hint_t1
    unfold barPiWeight
    rw [← integral_add hint_t0 hint_t1, ← integral_add hint_t01 hint_t2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    simp only [piWeight_extHist, ↓reduceIte, Bool.false_eq_true, condUtil, seedMech,
      integral_const_mul]
    ring

lemma weighted_condRegret_kuhn {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∀ (m t : ℕ) (h : History t) (rep ctx : Fin m → ℝ × ℝ),
      (∀ k, |(ctx k).1 - (ctx k).2| ≤ 1) →
      barPiWeight R t h * condRegret (kuhnBehavioral R) P t m h rep ctx =
      ∫ ω, piWeight (seedMech R ω) t h * condRegret (seedMech R ω) P t m h rep ctx ∂μΩ
  | 0, _, _, _, _, _ => by simp [condRegret]
  | m + 1, t, h, rep, ctx, hgap => by
    set x := (rep 0).1
    set y := (rep 0).2
    set μ := (ctx 0).1
    set ν_ := (ctx 0).2
    let rep' : Fin m → ℝ × ℝ := fun k => rep k.succ
    let ctx' : Fin m → ℝ × ℝ := fun k => ctx k.succ
    have hgap' : ∀ k : Fin m, |(ctx' k).1 - (ctx' k).2| ≤ 1 := fun k => hgap k.succ
    have hstep_lhs : barPiWeight R t h * condRegret (kuhnBehavioral R) P t (m + 1) h rep ctx =
        barPiWeight R (t + 1) (extHist h (x, y) true 0) * (max μ ν_ - μ) +
        barPiWeight R (t + 1) (extHist h (x, y) false 0) * (max μ ν_ - ν_) +
        (∫ ξ, barPiWeight R (t + 1) (extHist h (x, y) true (μ + ξ)) *
          condRegret (kuhnBehavioral R) P (t + 1) m (extHist h (x, y) true (μ + ξ)) rep' ctx' ∂P) +
        (∫ ξ, barPiWeight R (t + 1) (extHist h (x, y) false (ν_ + ξ)) *
          condRegret (kuhnBehavioral R) P (t + 1) m (extHist h (x, y) false (ν_ + ξ)) rep' ctx' ∂P) := by
      simp only [condRegret]
      have hconst1 : ∀ r : ℝ, barPiWeight R (t + 1) (extHist h (x, y) true r) =
          barPiWeight R t h * (kuhnBehavioral R).p t h x y :=
        fun r => (barPiWeight_mul_kuhn_true R t h x y r).symm
      have hconst2 : ∀ r : ℝ, barPiWeight R (t + 1) (extHist h (x, y) false r) =
          barPiWeight R t h * (1 - (kuhnBehavioral R).p t h x y) :=
        fun r => (barPiWeight_mul_kuhn_false R t h x y r).symm
      simp_rw [hconst1, hconst2, integral_const_mul]
      ring
    rw [hstep_lhs]
    have hih1 := fun ξ => weighted_condRegret_kuhn R P m (t + 1) (extHist h (x, y) true (μ + ξ)) rep' ctx' hgap'
    have hih2 := fun ξ => weighted_condRegret_kuhn R P m (t + 1) (extHist h (x, y) false (ν_ + ξ)) rep' ctx' hgap'
    simp_rw [hih1, hih2]
    have hint_prod : ∀ (b : Bool) (c : ℝ),
        Integrable (fun p : ℝ × Ω =>
          piWeight (seedMech R p.2) (t + 1) (extHist h (x, y) b (c + p.1)) *
            condRegret (seedMech R p.2) P (t + 1) m (extHist h (x, y) b (c + p.1)) rep' ctx')
          (P.prod μΩ) := fun b c =>
      integrable_of_bounded (B := (m : ℝ))
        ((((measurable_seedPiWeight R (t + 1)).comp (measurable_snd.prodMk
            (measurable_extHist.comp ((measurable_const (a := h)).prodMk
              ((measurable_const (a := (x, y))).prodMk ((measurable_const (a := b)).prodMk
                ((measurable_const (a := c)).add measurable_fst)))))))).mul
         ((measurable_seedCondRegret R P m (t + 1)).comp (measurable_snd.prodMk
            ((measurable_extHist.comp ((measurable_const (a := h)).prodMk
              ((measurable_const (a := (x, y))).prodMk ((measurable_const (a := b)).prodMk
                ((measurable_const (a := c)).add measurable_fst))))).prodMk
             ((measurable_const (a := rep')).prodMk (measurable_const (a := ctx')))))))
        fun p => by
          have h1 := piWeight_nonneg (seedMech R p.2) (t + 1) (extHist h (x, y) b (c + p.1))
          have h2 := piWeight_le_one (seedMech R p.2) (t + 1) (extHist h (x, y) b (c + p.1))
          have h3 := condRegret_nonneg (seedMech R p.2) P m (t + 1) (extHist h (x, y) b (c + p.1)) rep' ctx'
          have h4 := condRegret_le (seedMech R p.2) P m (t + 1) (extHist h (x, y) b (c + p.1)) rep' ctx' hgap'
          rw [abs_of_nonneg (mul_nonneg h1 h3)]; nlinarith
    have hsw1 := integral_integral_swap (f := fun ξ ω =>
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true (μ + ξ)) *
          condRegret (seedMech R ω) P (t + 1) m (extHist h (x, y) true (μ + ξ)) rep' ctx')
      (hint_prod true μ)
    have hsw2 := integral_integral_swap (f := fun ξ ω =>
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) false (ν_ + ξ)) *
          condRegret (seedMech R ω) P (t + 1) m (extHist h (x, y) false (ν_ + ξ)) rep' ctx')
      (hint_prod false ν_)
    rw [hsw1, hsw2]
    dsimp only
    have hint_t0a : Integrable (fun ω =>
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true 0) * (max μ ν_ - μ)) μΩ :=
      (integrable_of_bounded (B := 1)
        ((measurable_seedPiWeight R (t + 1)).comp
          (measurable_id.prodMk (measurable_const (a := extHist h (x, y) true 0))))
        fun ω => by
          dsimp only [Function.comp_apply, id_eq]
          rw [abs_of_nonneg (piWeight_nonneg (seedMech R ω) (t + 1) _)]
          exact piWeight_le_one (seedMech R ω) (t + 1) _).mul_const _
    have hint_t0b : Integrable (fun ω =>
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) false 0) * (max μ ν_ - ν_)) μΩ :=
      (integrable_of_bounded (B := 1)
        ((measurable_seedPiWeight R (t + 1)).comp
          (measurable_id.prodMk (measurable_const (a := extHist h (x, y) false 0))))
        fun ω => by
          dsimp only [Function.comp_apply, id_eq]
          rw [abs_of_nonneg (piWeight_nonneg (seedMech R ω) (t + 1) _)]
          exact piWeight_le_one (seedMech R ω) (t + 1) _).mul_const _
    have hint_t1 : Integrable (fun ω => ∫ ξ,
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true (μ + ξ)) *
          condRegret (seedMech R ω) P (t + 1) m (extHist h (x, y) true (μ + ξ)) rep' ctx' ∂P) μΩ :=
      (hint_prod true μ).integral_prod_right
    have hint_t2 : Integrable (fun ω => ∫ ξ,
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) false (ν_ + ξ)) *
          condRegret (seedMech R ω) P (t + 1) m (extHist h (x, y) false (ν_ + ξ)) rep' ctx' ∂P) μΩ :=
      (hint_prod false ν_).integral_prod_right
    have hint_ab : Integrable (fun ω =>
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true 0) * (max μ ν_ - μ) +
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) false 0) * (max μ ν_ - ν_)) μΩ :=
      hint_t0a.add hint_t0b
    have hint_ab1 : Integrable (fun ω =>
        (piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true 0) * (max μ ν_ - μ) +
        piWeight (seedMech R ω) (t + 1) (extHist h (x, y) false 0) * (max μ ν_ - ν_)) +
        ∫ ξ, piWeight (seedMech R ω) (t + 1) (extHist h (x, y) true (μ + ξ)) *
          condRegret (seedMech R ω) P (t + 1) m (extHist h (x, y) true (μ + ξ)) rep' ctx' ∂P) μΩ :=
      hint_ab.add hint_t1
    unfold barPiWeight
    rw [← integral_mul_const, ← integral_mul_const, ← integral_add hint_t0a hint_t0b,
        ← integral_add hint_ab hint_t1, ← integral_add hint_ab1 hint_t2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    simp only [piWeight_extHist, ↓reduceIte, Bool.false_eq_true, condRegret, seedMech,
      integral_const_mul]
    ring

lemma strategyUtil_kuhn_eq_rand {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) (P : Measure ℝ)
    [IsProbabilityMeasure P] (σ₁ σ₂ : Strategy) (T : ℕ) (ctx : Fin T → ℝ × ℝ) :
    strategyUtil (kuhnBehavioral R) P σ₁ σ₂ 0 T emptyHist ctx =
      randStrategyUtil R P σ₁ σ₂ T ctx := by
  have h := weighted_strategyUtil_kuhn R P σ₁ σ₂ T 0 emptyHist ctx
  have h0 : barPiWeight R 0 emptyHist = 1 := by
    simp [barPiWeight, piWeight]
  rw [h0, one_mul] at h
  simpa [randStrategyUtil, piWeight] using h

lemma condUtil_kuhn_eq_rand {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) (P : Measure ℝ)
    [IsProbabilityMeasure P] (T : ℕ) (rep ctx : Fin T → ℝ × ℝ) :
    condUtil (kuhnBehavioral R) P 0 T emptyHist rep ctx =
      randCondUtil R P T rep ctx := by
  have h := weighted_condUtil_kuhn R P T 0 emptyHist rep ctx
  have h0 : barPiWeight R 0 emptyHist = 1 := by
    simp [barPiWeight, piWeight]
  rw [h0, one_mul] at h
  simpa [randCondUtil, piWeight] using h

lemma regretTruthful_kuhn_eq_rand {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) (P : Measure ℝ)
    [IsProbabilityMeasure P] (T : ℕ) (ctx : Fin T → ℝ × ℝ)
    (hgap : ∀ k, |(ctx k).1 - (ctx k).2| ≤ 1) :
    regretTruthful (kuhnBehavioral R) T ctx P = randRegretTruthful R T ctx P := by
  have h := weighted_condRegret_kuhn R P T 0 emptyHist ctx ctx hgap
  have h0 : barPiWeight R 0 emptyHist = 1 := by
    simp [barPiWeight, piWeight]
  rw [h0, one_mul] at h
  simpa [regretTruthful, randRegretTruthful, piWeight] using h

theorem isTruthfulNE_kuhn_of_rand {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] (R : RandomizedMechanism Ω μΩ) {Δ ν : ℝ} {T : ℕ}
    (hNE : IsTruthfulNERand R Δ ν T) :
    IsTruthfulNE (kuhnBehavioral R) Δ ν T := by
  intro ctx hadm P hP
  haveI : IsProbabilityMeasure P := hP.1
  rcases hNE ctx hadm P hP with ⟨h1, h2⟩
  refine ⟨fun σ₁ => ?_, fun σ₂ => ?_⟩
  · rw [strategyUtil_kuhn_eq_rand, condUtil_kuhn_eq_rand]; exact h1 σ₁
  · rw [strategyUtil_kuhn_eq_rand, condUtil_kuhn_eq_rand]; exact h2 σ₂

theorem frl525_disproof_rand {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (T : ℕ) (R : RandomizedMechanism Ω μΩ) (hNE : IsTruthfulNERand R Δ ν T) :
    ∃ ctx : Fin T → ℝ × ℝ, (∀ j, AdmissiblePair Δ (ctx j).1 (ctx j).2) ∧
      (Δ * (1 - Δ) / (2 * (3 + Δ))) * (T : ℝ) ≤
        randRegretTruthful R T ctx (gaussMeasure (ν / 2)) := by
  haveI : IsProbabilityMeasure (gaussMeasure (ν / 2)) := by unfold gaussMeasure; infer_instance
  rcases frl525_disproof hΔ0 hΔ1 hν T (kuhnBehavioral R) (isTruthfulNE_kuhn_of_rand R hNE)
    with ⟨ctx, hadm, hreg⟩
  refine ⟨ctx, hadm, ?_⟩
  rwa [regretTruthful_kuhn_eq_rand R (gaussMeasure (ν / 2)) T ctx (fun k => (hadm k).2.2.1)] at hreg

theorem frl525_disproof_sharp_sup_rand {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {Δ ν : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hν : 0 < ν)
    (T : ℕ) (R : RandomizedMechanism Ω μΩ) (hNE : IsTruthfulNERand R Δ ν T) :
    ∀ ε > 0, ∃ ctx : Fin T → ℝ × ℝ, (∀ j, AdmissiblePair Δ (ctx j).1 (ctx j).2) ∧
      ((Δ * (1 - Δ) / (2 * (1 + Δ))) - ε) * (T : ℝ) ≤
        randRegretTruthful R T ctx (gaussMeasure (ν / 2)) := by
  intro ε hε
  haveI : IsProbabilityMeasure (gaussMeasure (ν / 2)) := by unfold gaussMeasure; infer_instance
  rcases frl525_disproof_sharp_sup hΔ0 hΔ1 hν T (kuhnBehavioral R) (isTruthfulNE_kuhn_of_rand R hNE) ε hε
    with ⟨ctx, hadm, hreg⟩
  refine ⟨ctx, hadm, ?_⟩
  rwa [regretTruthful_kuhn_eq_rand R (gaussMeasure (ν / 2)) T ctx (fun k => (hadm k).2.2.1)] at hreg

-- ============================================================================
-- Section 6.3: Public Certificate Propositions
-- ============================================================================

namespace Certificate

def threePtSubGaussian : Prop :=
  ∀ {ν : ℝ}, 0 < ν → ∀ qp : QParam ν, IsSubGaussian ν (qpConvGauss qp (ν / 2))

def analyticVanishing : Prop :=
  ∀ {k : ℕ} {ν σ B B_g : ℝ}, 0 < ν → 0 < σ → 0 ≤ B →
    ∀ {F₀ F₁ : (Fin (k + 1) → ℝ) → ℝ},
      Measurable F₀ → Measurable F₁ → (∀ y, |F₀ y| ≤ B) → (∀ y, |F₁ y| ≤ B) →
      (∀ z, |gaussWeightedConv σ F₀ F₁ z| ≤ B_g) →
      ∀ {Ωc : Set (Fin k → ℝ)}, IsOpen Ωc → Ωc.Nonempty →
      (∀ qp : QParam ν, ∀ᵐ c ∂(volume.restrict Ωc),
        qpExp qp (k + 1) (fun z => gaussWeightedConv σ F₀ F₁
          (Fin.cons (z 0) (fun i => z i.succ + c i))) = 0) →
      ∀ z : Fin (k + 1) → ℝ, gaussWeightedConv σ F₀ F₁ z = 0

def backwardReportCollapse : Prop :=
  ∀ (M : Mechanism) {Δ ν : ℝ}, 0 < Δ → Δ < 1 → 0 < ν →
    ∀ {T : ℕ}, IsTruthfulNE M Δ ν T →
      ∀ (m : ℕ), 1 ≤ m → m ≤ T → IH M Δ ν (T - m) m

def rootReportBlind : Prop :=
  ∀ (M : Mechanism) {Δ ν : ℝ}, 0 < Δ → Δ < 1 → 0 < ν →
    ∀ {T : ℕ}, 1 ≤ T → IsTruthfulNE M Δ ν T →
      ∃ w₀ : Fin T → ℝ × ℝ, (∀ j, w₀ j ∈ RSet Δ) ∧
        ∀ᵐ ctx ∂(Measure.pi fun _ : Fin T => volume.restrict (RSet Δ)),
          condUtil M (gaussMeasure (ν / 2)) 0 T emptyHist ctx ctx =
            condUtil M (gaussMeasure (ν / 2)) 0 T emptyHist w₀ ctx

def mainDisproof : Prop :=
  ∀ {Δ ν : ℝ}, 0 < Δ → Δ < 1 → 0 < ν →
    ∀ (T : ℕ) (M : Mechanism), IsTruthfulNE M Δ ν T →
      ∃ ctx : Fin T → ℝ × ℝ, (∀ j, AdmissiblePair Δ (ctx j).1 (ctx j).2) ∧
        (Δ * (1 - Δ) / (2 * (3 + Δ))) * (T : ℝ) ≤
          regretTruthful M T ctx (gaussMeasure (ν / 2))

def sharpSupDisproof : Prop :=
  ∀ {Δ ν : ℝ}, 0 < Δ → Δ < 1 → 0 < ν →
    ∀ (T : ℕ) (M : Mechanism), IsTruthfulNE M Δ ν T →
      ∀ ε > 0, ∃ ctx : Fin T → ℝ × ℝ, (∀ j, AdmissiblePair Δ (ctx j).1 (ctx j).2) ∧
        ((Δ * (1 - Δ) / (2 * (1 + Δ))) - ε) * (T : ℝ) ≤
          regretTruthful M T ctx (gaussMeasure (ν / 2))

def randomizedDisproof : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μΩ : Measure Ω} [IsProbabilityMeasure μΩ]
    {Δ ν : ℝ}, 0 < Δ → Δ < 1 → 0 < ν →
    ∀ (T : ℕ) (R : RandomizedMechanism Ω μΩ), IsTruthfulNERand R Δ ν T →
      (∃ ctx : Fin T → ℝ × ℝ, (∀ j, AdmissiblePair Δ (ctx j).1 (ctx j).2) ∧
        (Δ * (1 - Δ) / (2 * (3 + Δ))) * (T : ℝ) ≤
          randRegretTruthful R T ctx (gaussMeasure (ν / 2))) ∧
      (∀ ε > 0, ∃ ctx : Fin T → ℝ × ℝ, (∀ j, AdmissiblePair Δ (ctx j).1 (ctx j).2) ∧
        ((Δ * (1 - Δ) / (2 * (1 + Δ))) - ε) * (T : ℝ) ≤
          randRegretTruthful R T ctx (gaussMeasure (ν / 2)))

theorem checkedThreePtSubGaussian : threePtSubGaussian := by
  intro ν hν qp
  exact qpConvGauss_isSubGaussian hν qp

theorem checkedAnalyticVanishing : analyticVanishing := by
  intro k ν σ B B_g hν hσ hB F₀ F₁ hF0 hF1 hb0 hb1 hgb Ωc hΩo hΩn hvan
  exact threePt_binomial_vanishing_implies_zero hν hσ hB hF0 hF1 hb0 hb1 hgb hΩo hΩn hvan

theorem checkedBackwardReportCollapse : backwardReportCollapse := by
  intro M Δ ν hΔ0 hΔ1 hν T hNE
  exact backward_induction_IH M hΔ0 hΔ1 hν hNE

theorem checkedRootReportBlind : rootReportBlind := by
  intro M Δ ν hΔ0 hΔ1 hν T hT hNE
  exact root_report_blind M hΔ0 hΔ1 hν hT hNE

theorem checkedMainDisproof : mainDisproof := by
  intro Δ ν hΔ0 hΔ1 hν T M hNE
  exact frl525_disproof hΔ0 hΔ1 hν T M hNE

theorem checkedSharpSupDisproof : sharpSupDisproof := by
  intro Δ ν hΔ0 hΔ1 hν T M hNE
  exact frl525_disproof_sharp_sup hΔ0 hΔ1 hν T M hNE

theorem checkedRandomizedDisproof : randomizedDisproof := by
  intro Ω _ μΩ _ Δ ν hΔ0 hΔ1 hν T R hNE
  exact ⟨frl525_disproof_rand hΔ0 hΔ1 hν T R hNE,
    frl525_disproof_sharp_sup_rand hΔ0 hΔ1 hν T R hNE⟩

end Certificate

end

end FrontierRL.StrategicBandits525

end Stage6_Theorem2_Kuhn

-- Public target comparisons and axiom reports.
example : FrontierRL.StrategicBandits525.Certificate.threePtSubGaussian := FrontierRL.StrategicBandits525.Certificate.checkedThreePtSubGaussian
#print axioms FrontierRL.StrategicBandits525.Certificate.checkedThreePtSubGaussian
example : FrontierRL.StrategicBandits525.Certificate.analyticVanishing := FrontierRL.StrategicBandits525.Certificate.checkedAnalyticVanishing
#print axioms FrontierRL.StrategicBandits525.Certificate.checkedAnalyticVanishing
example : FrontierRL.StrategicBandits525.Certificate.backwardReportCollapse := FrontierRL.StrategicBandits525.Certificate.checkedBackwardReportCollapse
#print axioms FrontierRL.StrategicBandits525.Certificate.checkedBackwardReportCollapse
example : FrontierRL.StrategicBandits525.Certificate.rootReportBlind := FrontierRL.StrategicBandits525.Certificate.checkedRootReportBlind
#print axioms FrontierRL.StrategicBandits525.Certificate.checkedRootReportBlind
example : FrontierRL.StrategicBandits525.Certificate.mainDisproof := FrontierRL.StrategicBandits525.Certificate.checkedMainDisproof
#print axioms FrontierRL.StrategicBandits525.Certificate.checkedMainDisproof
example : FrontierRL.StrategicBandits525.Certificate.sharpSupDisproof := FrontierRL.StrategicBandits525.Certificate.checkedSharpSupDisproof
#print axioms FrontierRL.StrategicBandits525.Certificate.checkedSharpSupDisproof
example : FrontierRL.StrategicBandits525.Certificate.randomizedDisproof := FrontierRL.StrategicBandits525.Certificate.checkedRandomizedDisproof
#print axioms FrontierRL.StrategicBandits525.Certificate.checkedRandomizedDisproof

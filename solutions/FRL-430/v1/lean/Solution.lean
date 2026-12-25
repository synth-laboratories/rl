import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProductMeasure

set_option autoImplicit false

namespace FrontierRL.KurtosisBandit430

section CoreAndDuality
open scoped ENNReal Topology BigOperators
open MeasureTheory Set Filter Real

-- Core moment, kurtosis, KL-inf, slice, and dual domain definitions.

noncomputable def mean (ν : Measure ℝ) : ℝ := ∫ x, x ∂ν

noncomputable def variance (ν : Measure ℝ) : ℝ := ∫ x, (x - mean ν) ^ 2 ∂ν

noncomputable def std (ν : Measure ℝ) : ℝ := Real.sqrt (variance ν)

noncomputable def fourthCentral (ν : Measure ℝ) : ℝ := ∫ x, (x - mean ν) ^ 4 ∂ν

noncomputable def kurtosis (ν : Measure ℝ) : ℝ := fourthCentral ν / (variance ν) ^ 2

def InKurtosisClass (κ₀ : ℝ) (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    Integrable (fun x : ℝ => x ^ 4) ν ∧
    0 < variance ν ∧
    kurtosis ν < κ₀

def InSlice (κ₀ μ σ : ℝ) (lam : Measure ℝ) : Prop :=
  IsProbabilityMeasure lam ∧
    Integrable (fun x : ℝ => x ^ 4) lam ∧
    mean lam = μ ∧
    variance lam = σ ^ 2 ∧
    kurtosis lam ≤ κ₀

noncomputable def D_inf (κ₀ : ℝ) (ν : Measure ℝ) (m : ℝ) : ℝ≥0∞ :=
  sInf { d : ℝ≥0∞ | ∃ lam : Measure ℝ, InKurtosisClass κ₀ lam ∧ m < mean lam ∧
    d = InformationTheory.klDiv ν lam }

noncomputable def D_slice (κ₀ : ℝ) (ν : Measure ℝ) (μ σ : ℝ) : ℝ≥0∞ :=
  sInf { d : ℝ≥0∞ | ∃ lam : Measure ℝ, InSlice κ₀ μ σ lam ∧
    d = InformationTheory.klDiv ν lam }

def W (κ₀ z : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  1 + θ 0 * z + θ 1 * (z ^ 2 - 1) + θ 2 * (z ^ 4 - κ₀)

noncomputable def W_loc (κ₀ μ σ x : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  W κ₀ ((x - μ) / σ) θ

def Theta (κ₀ : ℝ) : Set (Fin 3 → ℝ) :=
  { θ | 0 ≤ θ 2 ∧ ∀ z : ℝ, 0 ≤ W κ₀ z θ }

noncomputable def theta0 (κ₀ : ℝ) : Fin 3 → ℝ :=
  ![0, 0, 1 / (2 * κ₀)]

noncomputable def r0 (κ₀ : ℝ) : ℝ :=
  1 / (8 * (κ₀ + 3))

def Q0 (κ₀ : ℝ) : Set (Fin 3 → ℝ) :=
  { θ | θ 0 ∈ Icc (-r0 κ₀) (r0 κ₀) ∧
        θ 1 ∈ Icc (-r0 κ₀) (r0 κ₀) ∧
        θ 2 ∈ Icc (1 / (2 * κ₀) - r0 κ₀) (1 / (2 * κ₀) + r0 κ₀) }

noncomputable def affineMap (a b x : ℝ) : ℝ := (x - a) / b

def affineInv (a b z : ℝ) : ℝ := a + b * z

noncomputable def affineEquiv (a b : ℝ) (hb : 0 < b) : ℝ ≃ᵐ ℝ where
  toFun := affineMap a b
  invFun := affineInv a b
  left_inv x := by
    simp only [affineMap, affineInv]
    field_simp [hb.ne']
    ring
  right_inv z := by
    simp only [affineMap, affineInv]
    field_simp [hb.ne']
    ring
  measurable_toFun := by
    show Measurable (affineMap a b)
    unfold affineMap
    fun_prop
  measurable_invFun := by
    show Measurable (affineInv a b)
    unfold affineInv
    fun_prop

-- Elementary polynomial inequalities used in Lemma 1 and moment integrability.

lemma abs_le_one_add_pow_four (z : ℝ) : |z| ≤ 1 + z ^ 4 := by
  have h : 1 + z ^ 4 - |z| = (z ^ 2 - 1 / 2) ^ 2 + (|z| - 1 / 2) ^ 2 + 1 / 2 := by
    have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
    nlinarith
  linarith [sq_nonneg (z ^ 2 - 1 / 2), sq_nonneg (|z| - 1 / 2)]

lemma sq_le_one_add_pow_four (z : ℝ) : z ^ 2 ≤ 1 + z ^ 4 := by
  have h : 1 + z ^ 4 - z ^ 2 = (z ^ 2 - 1 / 2) ^ 2 + 3 / 4 := by ring
  linarith [sq_nonneg (z ^ 2 - 1 / 2)]

lemma cube_abs_le_one_add_pow_four (z : ℝ) : |z| ^ 3 ≤ 1 + z ^ 4 := by
  have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
  have h1 : 0 ≤ (|z| - 1) ^ 2 * (|z| ^ 2 + |z| + 1) := by positivity
  have h2 : |z| ^ 4 = z ^ 4 := by
    calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
    _ = (z ^ 2) ^ 2 := by rw [hsq]
    _ = z ^ 4 := by ring
  nlinarith

-- Basic infimum helpers for D_inf and D_slice.

lemma D_inf_le {κ₀ m : ℝ} {ν lam : Measure ℝ} (hlam : InKurtosisClass κ₀ lam)
    (hm : m < mean lam) : D_inf κ₀ ν m ≤ InformationTheory.klDiv ν lam :=
  sInf_le ⟨lam, hlam, hm, rfl⟩

lemma le_D_inf {κ₀ m : ℝ} {ν : Measure ℝ} {c : ℝ≥0∞}
    (hc : ∀ lam : Measure ℝ, InKurtosisClass κ₀ lam → m < mean lam →
      c ≤ InformationTheory.klDiv ν lam) : c ≤ D_inf κ₀ ν m :=
  le_sInf fun _ ⟨lam, hlam, hm, hd⟩ => hd ▸ hc lam hlam hm

lemma D_slice_le {κ₀ μ σ : ℝ} {ν lam : Measure ℝ} (hlam : InSlice κ₀ μ σ lam) :
    D_slice κ₀ ν μ σ ≤ InformationTheory.klDiv ν lam :=
  sInf_le ⟨lam, hlam, rfl⟩

lemma le_D_slice {κ₀ μ σ : ℝ} {ν : Measure ℝ} {c : ℝ≥0∞}
    (hc : ∀ lam : Measure ℝ, InSlice κ₀ μ σ lam → c ≤ InformationTheory.klDiv ν lam) :
    c ≤ D_slice κ₀ ν μ σ :=
  le_sInf fun _ ⟨lam, hlam, hd⟩ => hd ▸ hc lam hlam

lemma D_inf_mono_m {κ₀ : ℝ} {ν : Measure ℝ} {m₁ m₂ : ℝ} (h : m₁ ≤ m₂) :
    D_inf κ₀ ν m₁ ≤ D_inf κ₀ ν m₂ :=
  le_D_inf fun _ hlam hm => D_inf_le hlam (lt_of_le_of_lt h hm)

-- Integrability consequences of finite fourth moment.

lemma integrable_id_of_pow_four {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h4 : Integrable (fun x : ℝ => x ^ 4) ν) :
    Integrable (fun x : ℝ => x) ν := by
  refine ((integrable_const (1 : ℝ)).add h4).mono' (by fun_prop) ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using abs_le_one_add_pow_four x

lemma integrable_sq_of_pow_four {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h4 : Integrable (fun x : ℝ => x ^ 4) ν) :
    Integrable (fun x : ℝ => x ^ 2) ν := by
  refine ((integrable_const (1 : ℝ)).add h4).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  exact sq_le_one_add_pow_four x

lemma integrable_cube_of_pow_four {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h4 : Integrable (fun x : ℝ => x ^ 4) ν) :
    Integrable (fun x : ℝ => x ^ 3) ν := by
  refine ((integrable_const (1 : ℝ)).add h4).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_pow]
  exact cube_abs_le_one_add_pow_four x

lemma integrable_sub_sq_of_pow_four {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h4 : Integrable (fun x : ℝ => x ^ 4) ν) (m : ℝ) :
    Integrable (fun x : ℝ => (x - m) ^ 2) ν := by
  have h1 := integrable_id_of_pow_four h4
  have h2 := integrable_sq_of_pow_four h4
  have heq : (fun x : ℝ => (x - m) ^ 2) = fun x => x ^ 2 - (2 * m) * x + m ^ 2 := by
    ext x; ring
  rw [heq]
  exact (h2.sub (h1.const_mul (2 * m))).add (integrable_const (m ^ 2))

lemma integrable_sub_pow_four_of_pow_four {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h4 : Integrable (fun x : ℝ => x ^ 4) ν) (m : ℝ) :
    Integrable (fun x : ℝ => (x - m) ^ 4) ν := by
  have h1 := integrable_id_of_pow_four h4
  have h2 := integrable_sq_of_pow_four h4
  have h3 := integrable_cube_of_pow_four h4
  have heq : (fun x : ℝ => (x - m) ^ 4) =
      fun x => x ^ 4 - (4 * m) * x ^ 3 + (6 * m ^ 2) * x ^ 2 - (4 * m ^ 3) * x + m ^ 4 := by
    ext x; ring
  rw [heq]
  exact (((h4.sub (h3.const_mul (4 * m))).add (h2.const_mul (6 * m ^ 2))).sub
    (h1.const_mul (4 * m ^ 3))).add (integrable_const (m ^ 4))

lemma integrable_log_one_add_pow_four_of_pow_four {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h4 : Integrable (fun x : ℝ => x ^ 4) ν) :
    Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν := by
  refine ((integrable_const (1 : ℝ)).add h4).mono'
    ((Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards with x
  have hpos : 1 ≤ 1 + x ^ 4 := by nlinarith [sq_nonneg (x ^ 2)]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hpos)]
  have hlog : Real.log (1 + x ^ 4) ≤ (1 + x ^ 4) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  show Real.log (1 + x ^ 4) ≤ 1 + x ^ 4
  linarith

lemma integrable_log_one_add_pow_four_map_affine {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlog : Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν) (a b : ℝ) (hb : 0 < b) :
    Integrable (fun z : ℝ => Real.log (1 + z ^ 4)) (ν.map (affineMap a b)) := by
  have hm : Measurable (affineMap a b) := by unfold affineMap; fun_prop
  have hmeas_log : Measurable (fun z : ℝ => Real.log (1 + z ^ 4)) :=
    Real.measurable_log.comp (by fun_prop)
  rw [integrable_map_measure hmeas_log.aestronglyMeasurable hm.aemeasurable]
  have hC : 0 < (1 + 8 * (a / b) ^ 4) + 8 / b ^ 4 := by positivity
  refine ((integrable_const (Real.log ((1 + 8 * (a / b) ^ 4) + 8 / b ^ 4))).add hlog).mono'
    (hmeas_log.comp hm).aestronglyMeasurable ?_
  filter_upwards with x
  have h1 : 1 ≤ 1 + (affineMap a b x) ^ 4 := by
    have : 0 ≤ (affineMap a b x) ^ 4 := by positivity
    linarith
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1)]
  have hpow : (affineMap a b x) ^ 4 ≤ 8 * (x / b) ^ 4 + 8 * (a / b) ^ 4 := by
    unfold affineMap
    have hsplit : (x - a) / b = x / b + (-a / b) := by ring
    rw [hsplit]
    have h2 : ∀ u v : ℝ, (u + v) ^ 4 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
      intro u v
      have hsq : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
      have hsq2 : ((u + v) ^ 2) ^ 2 ≤ (2 * u ^ 2 + 2 * v ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hsq 2
      have hsq3 : (2 * u ^ 2 + 2 * v ^ 2) ^ 2 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
        nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
      nlinarith
    have hneg : (-a / b) ^ 4 = (a / b) ^ 4 := by ring
    simpa [hneg] using h2 (x / b) (-a / b)
  have hbound : 1 + (affineMap a b x) ^ 4 ≤
      ((1 + 8 * (a / b) ^ 4) + 8 / b ^ 4) * (1 + x ^ 4) := by
    have hx4 : 8 * (x / b) ^ 4 = (8 / b ^ 4) * x ^ 4 := by ring
    have hpos1 : 0 ≤ (1 + 8 * (a / b) ^ 4) * x ^ 4 := by positivity
    have hpos2 : 0 ≤ 8 / b ^ 4 := by positivity
    nlinarith
  show Real.log (1 + (affineMap a b x) ^ 4) ≤
    Real.log ((1 + 8 * (a / b) ^ 4) + 8 / b ^ 4) + Real.log (1 + x ^ 4)
  calc Real.log (1 + (affineMap a b x) ^ 4)
      ≤ Real.log (((1 + 8 * (a / b) ^ 4) + 8 / b ^ 4) * (1 + x ^ 4)) :=
        Real.log_le_log (by linarith) hbound
    _ = Real.log ((1 + 8 * (a / b) ^ 4) + 8 / b ^ 4) + Real.log (1 + x ^ 4) :=
        Real.log_mul hC.ne' (by positivity)

lemma variance_nonneg (ν : Measure ℝ) : 0 ≤ variance ν :=
  integral_nonneg fun x => sq_nonneg (x - mean ν)

lemma fourthCentral_nonneg (ν : Measure ℝ) : 0 ≤ fourthCentral ν :=
  integral_nonneg fun x => by positivity

-- Affine invariance of moments, kurtosis class, KL divergence, D_inf, and D_slice.

lemma integrable_pow_four_map_affine {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h4 : Integrable (fun x : ℝ => x ^ 4) ν) (a b : ℝ) :
    Integrable (fun z : ℝ => z ^ 4) (ν.map (affineMap a b)) := by
  have hm : Measurable (affineMap a b) := by unfold affineMap; fun_prop
  rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
  have heq : (fun z : ℝ => z ^ 4) ∘ affineMap a b = fun x => (1 / b ^ 4) * (x - a) ^ 4 := by
    ext x; simp only [Function.comp_apply, affineMap]; ring
  rw [heq]
  exact (integrable_sub_pow_four_of_pow_four h4 a).const_mul (1 / b ^ 4)

lemma mean_map_affine {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h1 : Integrable (fun x : ℝ => x) ν) (a b : ℝ) :
    mean (ν.map (affineMap a b)) = (mean ν - a) / b := by
  have hm : Measurable (affineMap a b) := by unfold affineMap; fun_prop
  unfold mean
  rw [integral_map hm.aemeasurable (by fun_prop)]
  simp only [affineMap, div_eq_mul_inv, integral_mul_const]
  rw [integral_sub h1 (integrable_const a), integral_const]
  simp [Measure.real]

lemma variance_map_affine {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h4 : Integrable (fun x : ℝ => x ^ 4) ν) (a b : ℝ) (hb : 0 < b) :
    variance (ν.map (affineMap a b)) = variance ν / b ^ 2 := by
  have hm : Measurable (affineMap a b) := by unfold affineMap; fun_prop
  have h1 := integrable_id_of_pow_four h4
  unfold variance
  rw [mean_map_affine h1 a b, integral_map hm.aemeasurable (by fun_prop)]
  have heq : (fun x : ℝ => (affineMap a b x - (mean ν - a) / b) ^ 2) =
      fun x => (1 / b ^ 2) * (x - mean ν) ^ 2 := by
    ext x
    unfold affineMap
    field_simp [hb.ne']
    ring
  rw [heq, integral_const_mul]
  ring

lemma fourthCentral_map_affine {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h4 : Integrable (fun x : ℝ => x ^ 4) ν) (a b : ℝ) (hb : 0 < b) :
    fourthCentral (ν.map (affineMap a b)) = fourthCentral ν / b ^ 4 := by
  have hm : Measurable (affineMap a b) := by unfold affineMap; fun_prop
  have h1 := integrable_id_of_pow_four h4
  unfold fourthCentral
  rw [mean_map_affine h1 a b, integral_map hm.aemeasurable (by fun_prop)]
  have heq : (fun x : ℝ => (affineMap a b x - (mean ν - a) / b) ^ 4) =
      fun x => (1 / b ^ 4) * (x - mean ν) ^ 4 := by
    ext x
    unfold affineMap
    field_simp [hb.ne']
    ring
  rw [heq, integral_const_mul]
  ring

lemma kurtosis_map_affine {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h4 : Integrable (fun x : ℝ => x ^ 4) ν) (a b : ℝ) (hb : 0 < b) :
    kurtosis (ν.map (affineMap a b)) = kurtosis ν := by
  unfold kurtosis
  rw [fourthCentral_map_affine h4 a b hb, variance_map_affine h4 a b hb]
  field_simp [hb.ne']

lemma inKurtosisClass_map_affine {κ₀ : ℝ} (a : ℝ) {b : ℝ} (hb : 0 < b) {ν : Measure ℝ}
    (hν : InKurtosisClass κ₀ ν) :
    InKurtosisClass κ₀ (ν.map (affineMap a b)) := by
  rcases hν with ⟨hprob, h4, hvar, hkurt⟩
  have hm : Measurable (affineMap a b) := by unfold affineMap; fun_prop
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable,
    integrable_pow_four_map_affine h4 a b, ?_, ?_⟩
  · rw [variance_map_affine h4 a b hb]
    exact div_pos hvar (pow_pos hb 2)
  · rw [kurtosis_map_affine h4 a b hb]
    exact hkurt

lemma inSlice_map_affine {κ₀ μ σ : ℝ} (a : ℝ) {b : ℝ} (hb : 0 < b) {lam : Measure ℝ}
    (hlam : InSlice κ₀ μ σ lam) :
    InSlice κ₀ ((μ - a) / b) (σ / b) (lam.map (affineMap a b)) := by
  rcases hlam with ⟨hprob, h4, hmean, hvar, hkurt⟩
  have hm : Measurable (affineMap a b) := by unfold affineMap; fun_prop
  have h1 := integrable_id_of_pow_four h4
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable,
    integrable_pow_four_map_affine h4 a b, ?_, ?_, ?_⟩
  · rw [mean_map_affine h1 a b, hmean]
  · rw [variance_map_affine h4 a b hb, hvar, div_pow]
  · rw [kurtosis_map_affine h4 a b hb]
    exact hkurt

-- KL divergence invariance under measurable equivalences.

lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  haveI : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  haveI : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map ν e
  rw [InformationTheory.klDiv_eq_lintegral_klFun, InformationTheory.klDiv_eq_lintegral_klFun]
  have hac_iff : (μ.map e) ≪ (ν.map e) ↔ μ ≪ ν := by
    constructor
    · intro h
      have h' := h.map e.symm.measurable
      rw [Measure.map_map e.symm.measurable e.measurable,
        Measure.map_map e.symm.measurable e.measurable] at h'
      simpa using h'
    · intro h
      exact h.map e.measurable
  by_cases hμν : μ ≪ ν
  · rw [if_pos (hac_iff.mpr hμν), if_pos hμν]
    let g : β → ℝ≥0∞ := fun y => μ.rnDeriv ν (e.symm y)
    have hg_meas : Measurable g := (Measure.measurable_rnDeriv μ ν).comp e.symm.measurable
    have hwd : (ν.map e).withDensity g = μ.map e := by
      ext s hs
      rw [withDensity_apply _ hs, setLIntegral_map hs hg_meas e.measurable,
        Measure.map_apply e.measurable hs]
      have hcomp : ∀ x ∈ e ⁻¹' s, g (e x) = μ.rnDeriv ν x := fun x _ => by simp [g]
      rw [setLIntegral_congr_fun (e.measurable hs) hcomp,
        ← withDensity_apply _ (e.measurable hs),
        Measure.withDensity_rnDeriv_eq μ ν hμν]
    have hrn : (μ.map e).rnDeriv (ν.map e) =ᵐ[ν.map e] g := by
      rw [← hwd]
      exact Measure.rnDeriv_withDensity (ν.map e) hg_meas
    have hcongr : (fun y => ENNReal.ofReal (InformationTheory.klFun
        (((μ.map e).rnDeriv (ν.map e) y).toReal))) =ᵐ[ν.map e]
        (fun y => ENNReal.ofReal (InformationTheory.klFun (g y).toReal)) := by
      filter_upwards [hrn] with y hy
      rw [hy]
    rw [lintegral_congr_ae hcongr,
      lintegral_map (by fun_prop) e.measurable]
    refine lintegral_congr fun x => ?_
    simp [g]
  · rw [if_neg (mt hac_iff.mp hμν), if_neg hμν]

lemma map_affine_comp_inv {a b : ℝ} (hb : 0 < b) (μ : Measure ℝ) :
    (μ.map (affineMap a b)).map (affineMap (-a / b) (1 / b)) = μ := by
  have hm1 : Measurable (affineMap a b) := by unfold affineMap; fun_prop
  have hm2 : Measurable (affineMap (-a / b) (1 / b)) := by unfold affineMap; fun_prop
  rw [Measure.map_map hm2 hm1]
  have hid : affineMap (-a / b) (1 / b) ∘ affineMap a b = id := by
    ext x
    simp only [Function.comp_apply, affineMap, id_eq]
    field_simp [hb.ne']
    ring
  rw [hid, Measure.map_id]

lemma D_inf_affine_inv {κ₀ m a b : ℝ} (hb : 0 < b) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    D_inf κ₀ (ν.map (affineMap a b)) ((m - a) / b) = D_inf κ₀ ν m := by
  apply le_antisymm
  · refine le_D_inf fun lam hlam hm => ?_
    haveI : IsProbabilityMeasure lam := hlam.1
    have hlam' := inKurtosisClass_map_affine a hb hlam
    have hmean' : (m - a) / b < mean (lam.map (affineMap a b)) := by
      rw [mean_map_affine (integrable_id_of_pow_four hlam.2.1) a b]
      exact div_lt_div_of_pos_right (sub_lt_sub_right hm a) hb
    calc D_inf κ₀ (ν.map (affineMap a b)) ((m - a) / b)
        ≤ InformationTheory.klDiv (ν.map (affineMap a b)) (lam.map (affineMap a b)) :=
          D_inf_le hlam' hmean'
      _ = InformationTheory.klDiv ν lam :=
          klDiv_map_measurableEquiv (affineEquiv a b hb) ν lam
  · refine le_D_inf fun lam' hlam' hm' => ?_
    haveI : IsProbabilityMeasure lam' := hlam'.1
    have hb_inv : 0 < 1 / b := one_div_pos.mpr hb
    let lam := lam'.map (affineMap (-a / b) (1 / b))
    have hlam : InKurtosisClass κ₀ lam := inKurtosisClass_map_affine (-a / b) hb_inv hlam'
    have hmean : m < mean lam := by
      rw [mean_map_affine (integrable_id_of_pow_four hlam'.2.1) (-a / b) (1 / b)]
      have h1 : (m - a) / b * b < mean lam' * b := mul_lt_mul_of_pos_right hm' hb
      have h2 : (m - a) / b * b = m - a := div_mul_cancel₀ _ hb.ne'
      have h3 : (mean lam' - -a / b) / (1 / b) = mean lam' * b + a := by
        field_simp [hb.ne']
        ring
      rw [h3]
      linarith
    have hback : lam.map (affineMap a b) = lam' := by
      have hm1 : Measurable (affineMap (-a / b) (1 / b)) := by unfold affineMap; fun_prop
      have hm2 : Measurable (affineMap a b) := by unfold affineMap; fun_prop
      rw [Measure.map_map hm2 hm1]
      have hid : affineMap a b ∘ affineMap (-a / b) (1 / b) = id := by
        ext z
        simp only [Function.comp_apply, affineMap, id_eq]
        field_simp [hb.ne']
        ring
      rw [hid, Measure.map_id]
    haveI : IsProbabilityMeasure lam := hlam.1
    calc D_inf κ₀ ν m
        ≤ InformationTheory.klDiv ν lam := D_inf_le hlam hmean
      _ = InformationTheory.klDiv (ν.map (affineMap a b)) (lam.map (affineMap a b)) :=
          (klDiv_map_measurableEquiv (affineEquiv a b hb) ν lam).symm
      _ = InformationTheory.klDiv (ν.map (affineMap a b)) lam' := by rw [hback]

lemma D_slice_affine_inv {κ₀ μ σ a b : ℝ} (hb : 0 < b) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    D_slice κ₀ (ν.map (affineMap a b)) ((μ - a) / b) (σ / b) = D_slice κ₀ ν μ σ := by
  apply le_antisymm
  · refine le_D_slice fun lam hlam => ?_
    haveI : IsProbabilityMeasure lam := hlam.1
    have hlam' := inSlice_map_affine a hb hlam
    calc D_slice κ₀ (ν.map (affineMap a b)) ((μ - a) / b) (σ / b)
        ≤ InformationTheory.klDiv (ν.map (affineMap a b)) (lam.map (affineMap a b)) :=
          D_slice_le hlam'
      _ = InformationTheory.klDiv ν lam :=
          klDiv_map_measurableEquiv (affineEquiv a b hb) ν lam
  · refine le_D_slice fun lam' hlam' => ?_
    haveI : IsProbabilityMeasure lam' := hlam'.1
    have hb_inv : 0 < 1 / b := one_div_pos.mpr hb
    let lam := lam'.map (affineMap (-a / b) (1 / b))
    have hlam0 := inSlice_map_affine (-a / b) hb_inv hlam'
    have hμeq : ((μ - a) / b - -a / b) / (1 / b) = μ := by
      field_simp [hb.ne']; ring
    have hσeq : (σ / b) / (1 / b) = σ := by
      field_simp [hb.ne']
    rw [hμeq, hσeq] at hlam0
    have hback : lam.map (affineMap a b) = lam' := by
      have hm1 : Measurable (affineMap (-a / b) (1 / b)) := by unfold affineMap; fun_prop
      have hm2 : Measurable (affineMap a b) := by unfold affineMap; fun_prop
      rw [Measure.map_map hm2 hm1]
      have hid : affineMap a b ∘ affineMap (-a / b) (1 / b) = id := by
        ext z
        simp only [Function.comp_apply, affineMap, id_eq]
        field_simp [hb.ne']
        ring
      rw [hid, Measure.map_id]
    haveI : IsProbabilityMeasure lam := hlam0.1
    calc D_slice κ₀ ν μ σ
        ≤ InformationTheory.klDiv ν lam := D_slice_le hlam0
      _ = InformationTheory.klDiv (ν.map (affineMap a b)) (lam.map (affineMap a b)) :=
          (klDiv_map_measurableEquiv (affineEquiv a b hb) ν lam).symm
      _ = InformationTheory.klDiv (ν.map (affineMap a b)) lam' := by rw [hback]

lemma D_slice_standardize {κ₀ μ σ : ℝ} (hσ : 0 < σ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    D_slice κ₀ ν μ σ = D_slice κ₀ (ν.map (affineMap μ σ)) 0 1 := by
  have h := D_slice_affine_inv (κ₀ := κ₀) (μ := μ) (σ := σ) (a := μ) (b := σ) hσ ν
  rw [sub_self, zero_div, div_self hσ.ne'] at h
  exact h.symm

-- Lemma 1: Geometry of the universal dual domain Theta(κ₀).

lemma W_affine_comb (κ₀ z : ℝ) (θ₁ θ₂ : Fin 3 → ℝ) (a b : ℝ) (hab : a + b = 1) :
    W κ₀ z (a • θ₁ + b • θ₂) = a * W κ₀ z θ₁ + b * W κ₀ z θ₂ := by
  simp only [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -hab

lemma W_continuous_theta (κ₀ z : ℝ) : Continuous (fun θ : Fin 3 → ℝ => W κ₀ z θ) := by
  unfold W
  fun_prop

lemma W_continuous_z (κ₀ : ℝ) (θ : Fin 3 → ℝ) : Continuous (fun z : ℝ => W κ₀ z θ) := by
  unfold W
  fun_prop

lemma zero_mem_Theta (κ₀ : ℝ) : (0 : Fin 3 → ℝ) ∈ Theta κ₀ := by
  refine ⟨le_rfl, fun z => ?_⟩
  simp [W]

lemma theta0_mem_Theta {κ₀ : ℝ} (hκ : 1 < κ₀) : theta0 κ₀ ∈ Theta κ₀ := by
  have hκ_pos : 0 < κ₀ := by linarith
  refine ⟨by simp [theta0]; positivity, fun z => ?_⟩
  simp only [W, theta0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : 1 / (2 * κ₀) * (z ^ 4 - κ₀) = z ^ 4 / (2 * κ₀) - 1 / 2 := by
    field_simp [hκ_pos.ne']
  have hz4 : 0 ≤ z ^ 4 / (2 * κ₀) := by positivity
  linarith

lemma W_theta0_ge_half {κ₀ : ℝ} (hκ : 1 < κ₀) (z : ℝ) :
    1 / 2 + z ^ 4 / (2 * κ₀) = W κ₀ z (theta0 κ₀) := by
  have hκ_pos : 0 < κ₀ := by linarith
  simp only [W, theta0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hκ_pos.ne']
  ring

lemma isClosed_Theta (κ₀ : ℝ) : IsClosed (Theta κ₀) := by
  have h : Theta κ₀ = { θ : Fin 3 → ℝ | 0 ≤ θ 2 } ∩
      ⋂ z : ℝ, { θ : Fin 3 → ℝ | 0 ≤ W κ₀ z θ } := by
    ext θ
    simp [Theta]
  rw [h]
  refine IsClosed.inter (isClosed_le continuous_const (continuous_apply 2)) ?_
  exact isClosed_iInter fun z => isClosed_le continuous_const (W_continuous_theta κ₀ z)

lemma convex_Theta (κ₀ : ℝ) : Convex ℝ (Theta κ₀) := by
  intro θ₁ h₁ θ₂ h₂ a b ha hb hab
  refine ⟨?_, fun z => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [h₁.1, h₂.1]
  · rw [W_affine_comb κ₀ z θ₁ θ₂ a b hab]
    exact add_nonneg (mul_nonneg ha (h₁.2 z)) (mul_nonneg hb (h₂.2 z))

lemma Theta_subset_box {κ₀ : ℝ} (hκ : 1 < κ₀) :
    Theta κ₀ ⊆ { θ : Fin 3 → ℝ |
      θ 0 ∈ Icc (-1) 1 ∧
      θ 1 ∈ Icc (-(κ₀ + 1) / (κ₀ - 1)) 1 ∧
      θ 2 ∈ Icc 0 (1 / (κ₀ - 1)) } := by
  intro θ hθ
  have hκ1 : 0 < κ₀ - 1 := by linarith
  have hκ0 : 0 < κ₀ := by linarith
  have hγ0 : 0 ≤ θ 2 := hθ.1
  have hW1 : 0 ≤ W κ₀ 1 θ := hθ.2 1
  have hWm1 : 0 ≤ W κ₀ (-1) θ := hθ.2 (-1)
  have hW0 : 0 ≤ W κ₀ 0 θ := hθ.2 0
  have hWs1 : 0 ≤ W κ₀ (Real.sqrt κ₀) θ := hθ.2 (Real.sqrt κ₀)
  have hWsm1 : 0 ≤ W κ₀ (-Real.sqrt κ₀) θ := hθ.2 (-Real.sqrt κ₀)
  simp only [W] at hW1 hWm1 hW0 hWs1 hWsm1
  have hsq : Real.sqrt κ₀ ^ 2 = κ₀ := Real.sq_sqrt hκ0.le
  have hsq4 : Real.sqrt κ₀ ^ 4 = κ₀ ^ 2 := by
    calc Real.sqrt κ₀ ^ 4 = (Real.sqrt κ₀ ^ 2) ^ 2 := by ring
    _ = κ₀ ^ 2 := by rw [hsq]
  have hnsq : (-Real.sqrt κ₀) ^ 2 = κ₀ := by rw [neg_sq, hsq]
  have hnsq4 : (-Real.sqrt κ₀) ^ 4 = κ₀ ^ 2 := by
    calc (-Real.sqrt κ₀) ^ 4 = ((-Real.sqrt κ₀) ^ 2) ^ 2 := by ring
    _ = κ₀ ^ 2 := by rw [hnsq]
  rw [hsq, hsq4] at hWs1
  rw [hnsq, hnsq4] at hWsm1
  have hγ_le : θ 2 ≤ 1 / (κ₀ - 1) := by
    rw [le_div_iff₀ hκ1]
    nlinarith
  have hα_hi : θ 0 ≤ 1 := by nlinarith
  have hα_lo : -1 ≤ θ 0 := by nlinarith
  have hβ_hi : θ 1 ≤ 1 := by nlinarith
  have hβ_lo : -(κ₀ + 1) / (κ₀ - 1) ≤ θ 1 := by
    rw [div_le_iff₀ hκ1]
    have hsum : 0 ≤ 2 + 2 * θ 1 * (κ₀ - 1) + 2 * θ 2 * (κ₀ ^ 2 - κ₀) := by linarith
    have hγk : θ 2 * (κ₀ ^ 2 - κ₀) ≤ κ₀ := by
      have hfac : κ₀ ^ 2 - κ₀ = κ₀ * (κ₀ - 1) := by ring
      rw [hfac, ← mul_assoc]
      have : θ 2 * κ₀ ≤ κ₀ / (κ₀ - 1) := by
        calc θ 2 * κ₀ ≤ (1 / (κ₀ - 1)) * κ₀ := mul_le_mul_of_nonneg_right hγ_le hκ0.le
        _ = κ₀ / (κ₀ - 1) := by ring
      have : θ 2 * (κ₀ - 1) ≤ 1 := (le_div_iff₀ hκ1).mp hγ_le
      nlinarith
    nlinarith
  exact ⟨⟨hα_lo, hα_hi⟩, ⟨hβ_lo, hβ_hi⟩, ⟨hγ0, hγ_le⟩⟩

lemma isCompact_Theta {κ₀ : ℝ} (hκ : 1 < κ₀) : IsCompact (Theta κ₀) := by
  let box : Set (Fin 3 → ℝ) :=
    Set.univ.pi ![Icc (-1 : ℝ) 1, Icc (-(κ₀ + 1) / (κ₀ - 1)) 1, Icc 0 (1 / (κ₀ - 1))]
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  have hsub : Theta κ₀ ⊆ box := by
    intro θ hθ i _
    have hb := Theta_subset_box hκ hθ
    fin_cases i
    · exact hb.1
    · exact hb.2.1
    · exact hb.2.2
  exact hbox_compact.of_isClosed_subset (isClosed_Theta κ₀) hsub

lemma Q0_W_ge_three_eighths {κ₀ : ℝ} (hκ : 1 < κ₀) {θ : Fin 3 → ℝ} (hθ : θ ∈ Q0 κ₀) (z : ℝ) :
    (3 : ℝ) / 8 ≤ W κ₀ z θ := by
  have hκ0 : 0 < κ₀ := by linarith
  have hκ3 : 0 < κ₀ + 3 := by linarith
  have hr0_pos : 0 < r0 κ₀ := by unfold r0; positivity
  have hr0_lt : r0 κ₀ < 1 / (4 * κ₀) := by
    unfold r0
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rcases hθ with ⟨⟨hα1, hα2⟩, ⟨hβ1, hβ2⟩, ⟨hγ1, hγ2⟩⟩
  have hα_abs : |θ 0| ≤ r0 κ₀ := abs_le.mpr ⟨hα1, hα2⟩
  have hβ_abs : |θ 1| ≤ r0 κ₀ := abs_le.mpr ⟨hβ1, hβ2⟩
  have hγ_lo : 1 / (4 * κ₀) ≤ θ 2 := by
    have : 1 / (2 * κ₀) - 1 / (4 * κ₀) = 1 / (4 * κ₀) := by field_simp [hκ0.ne']; ring
    linarith
  have h1 : -(r0 κ₀ * |z|) ≤ θ 0 * z := by
    have := neg_abs_le (θ 0 * z)
    rw [abs_mul] at this
    nlinarith [mul_le_mul_of_nonneg_right hα_abs (abs_nonneg z)]
  have h2 : -(r0 κ₀ * (z ^ 2 + 1)) ≤ θ 1 * (z ^ 2 - 1) := by
    have hle : |z ^ 2 - 1| ≤ z ^ 2 + 1 := abs_le.mpr ⟨by linarith [sq_nonneg z], by linarith⟩
    have := neg_abs_le (θ 1 * (z ^ 2 - 1))
    rw [abs_mul] at this
    have hmul : |θ 1| * |z ^ 2 - 1| ≤ r0 κ₀ * (z ^ 2 + 1) :=
      mul_le_mul hβ_abs hle (abs_nonneg _) hr0_pos.le
    linarith
  have h3 : (1 / (4 * κ₀)) * z ^ 4 - (1 / (2 * κ₀) + r0 κ₀) * κ₀ ≤ θ 2 * (z ^ 4 - κ₀) := by
    have hz4 : 0 ≤ z ^ 4 := by positivity
    nlinarith
  have h4 : (1 / (2 * κ₀) + r0 κ₀) * κ₀ = 1 / 2 + r0 κ₀ * κ₀ := by
    field_simp [hκ0.ne']
  have h5 : r0 κ₀ * (κ₀ + 3) = 1 / 8 := by
    unfold r0
    field_simp [hκ3.ne']
  have h6 : 2 * r0 κ₀ ≤ 1 / (4 * κ₀) := by
    unfold r0
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h7 : |z| + z ^ 2 ≤ 2 + 2 * z ^ 4 := by
    linarith [abs_le_one_add_pow_four z, sq_le_one_add_pow_four z]
  unfold W
  have hstep1 : 1 - r0 κ₀ * |z| - r0 κ₀ * (z ^ 2 + 1) + (1 / (4 * κ₀)) * z ^ 4 -
      (1 / 2 + r0 κ₀ * κ₀) ≤ 1 + θ 0 * z + θ 1 * (z ^ 2 - 1) + θ 2 * (z ^ 4 - κ₀) := by
    linarith
  have hstep2 : 1 / 2 - r0 κ₀ * (κ₀ + 3) + (1 / (4 * κ₀) - 2 * r0 κ₀) * z ^ 4 ≤
      1 - r0 κ₀ * |z| - r0 κ₀ * (z ^ 2 + 1) + (1 / (4 * κ₀)) * z ^ 4 -
      (1 / 2 + r0 κ₀ * κ₀) := by
    nlinarith
  have hstep3 : (3 : ℝ) / 8 ≤ 1 / 2 - r0 κ₀ * (κ₀ + 3) + (1 / (4 * κ₀) - 2 * r0 κ₀) * z ^ 4 := by
    have hz4 : 0 ≤ (1 / (4 * κ₀) - 2 * r0 κ₀) * z ^ 4 := mul_nonneg (by linarith) (by positivity)
    linarith
  linarith

lemma Q0_subset_Theta {κ₀ : ℝ} (hκ : 1 < κ₀) : Q0 κ₀ ⊆ Theta κ₀ := by
  intro θ hθ
  have hκ0 : 0 < κ₀ := by linarith
  have hr0_lt : r0 κ₀ < 1 / (4 * κ₀) := by
    unfold r0
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨?_, fun z => le_trans (by norm_num) (Q0_W_ge_three_eighths hκ hθ z)⟩
  have h1 : 1 / (2 * κ₀) - r0 κ₀ ≤ θ 2 := hθ.2.2.1
  have h2 : 1 / (4 * κ₀) ≤ 1 / (2 * κ₀) - r0 κ₀ := by
    have : 1 / (2 * κ₀) - 1 / (4 * κ₀) = 1 / (4 * κ₀) := by field_simp [hκ0.ne']; ring
    linarith
  have h3 : 0 ≤ 1 / (4 * κ₀) := by positivity
  linarith

lemma volume_Q0 {κ₀ : ℝ} (hκ : 1 < κ₀) :
    volume (Q0 κ₀) = ENNReal.ofReal ((1 / (4 * (κ₀ + 3))) ^ 3) := by
  have hκ3 : 0 < κ₀ + 3 := by linarith
  have hr0_pos : 0 < r0 κ₀ := by unfold r0; positivity
  have hQ0_pi : Q0 κ₀ = Set.univ.pi
      ![Icc (-r0 κ₀) (r0 κ₀), Icc (-r0 κ₀) (r0 κ₀),
        Icc (1 / (2 * κ₀) - r0 κ₀) (1 / (2 * κ₀) + r0 κ₀)] := by
    ext θ
    simp only [Q0, mem_setOf_eq, mem_univ_pi]
    constructor
    · intro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  rw [hQ0_pi]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.volume_Icc]
  have hlen : r0 κ₀ - -r0 κ₀ = 1 / (4 * (κ₀ + 3)) := by unfold r0; field_simp [hκ3.ne']; ring
  have hlen2 : (1 / (2 * κ₀) + r0 κ₀) - (1 / (2 * κ₀) - r0 κ₀) = 1 / (4 * (κ₀ + 3)) := by
    unfold r0; field_simp [hκ3.ne']; ring
  rw [hlen, hlen2]
  have hpos : 0 ≤ 1 / (4 * (κ₀ + 3)) := by positivity
  rw [← ENNReal.ofReal_mul hpos, ← ENNReal.ofReal_mul (mul_nonneg hpos hpos)]
  congr 1
  ring

lemma volume_Theta_bounds {κ₀ : ℝ} (hκ : 1 < κ₀) :
    0 < ENNReal.ofReal ((1 / (4 * (κ₀ + 3))) ^ 3) ∧
      ENNReal.ofReal ((1 / (4 * (κ₀ + 3))) ^ 3) ≤ volume (Theta κ₀) ∧
      volume (Theta κ₀) < ⊤ := by
  have hκ3 : 0 < κ₀ + 3 := by linarith
  refine ⟨ENNReal.ofReal_pos.mpr (by positivity), ?_, (isCompact_Theta hκ).measure_lt_top⟩
  rw [← volume_Q0 hκ]
  exact measure_mono (Q0_subset_Theta hκ)

lemma W_upper_bound {κ₀ : ℝ} (hκ : 1 < κ₀) {θ : Fin 3 → ℝ} (hθ : θ ∈ Theta κ₀) (z : ℝ) :
    0 ≤ W κ₀ z θ ∧ W κ₀ z θ ≤ (4 * κ₀ / (κ₀ - 1)) * (1 + z ^ 4) := by
  refine ⟨hθ.2 z, ?_⟩
  have hκ1 : 0 < κ₀ - 1 := by linarith
  have hbox := Theta_subset_box hκ hθ
  rcases hbox with ⟨⟨hα1, hα2⟩, ⟨hβ1, hβ2⟩, ⟨hγ1, hγ2⟩⟩
  have hαz : θ 0 * z ≤ 1 + z ^ 4 := by
    have h1 : θ 0 * z ≤ |θ 0 * z| := le_abs_self _
    rw [abs_mul] at h1
    have h2 : |θ 0| ≤ 1 := abs_le.mpr ⟨hα1, hα2⟩
    have h3 : |θ 0| * |z| ≤ 1 * |z| := mul_le_mul_of_nonneg_right h2 (abs_nonneg z)
    linarith [abs_le_one_add_pow_four z]
  have hβz : θ 1 * (z ^ 2 - 1) ≤ (1 + z ^ 4) + (κ₀ + 1) / (κ₀ - 1) := by
    by_cases hβpos : 0 ≤ θ 1
    · have h1 : θ 1 * z ^ 2 ≤ 1 * z ^ 2 := mul_le_mul_of_nonneg_right hβ2 (sq_nonneg z)
      have h2 : 0 ≤ (κ₀ + 1) / (κ₀ - 1) := by positivity
      have h3 := sq_le_one_add_pow_four z
      nlinarith
    · have h1 : θ 1 * z ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hβpos) (sq_nonneg z)
      have h2 : -θ 1 ≤ (κ₀ + 1) / (κ₀ - 1) := by
        have : -(κ₀ + 1) / (κ₀ - 1) = -((κ₀ + 1) / (κ₀ - 1)) := by ring
        linarith
      have h3 : 0 ≤ 1 + z ^ 4 := by positivity
      linarith
  have hγz : θ 2 * (z ^ 4 - κ₀) ≤ (1 / (κ₀ - 1)) * z ^ 4 := by
    have h1 : θ 2 * z ^ 4 ≤ (1 / (κ₀ - 1)) * z ^ 4 :=
      mul_le_mul_of_nonneg_right hγ2 (by positivity)
    have h2 : 0 ≤ θ 2 * κ₀ := mul_nonneg hγ1 (by linarith)
    linarith
  have hsum : W κ₀ z θ ≤ (3 + (κ₀ + 1) / (κ₀ - 1)) + (2 + 1 / (κ₀ - 1)) * z ^ 4 := by
    unfold W
    linarith
  have hc1 : 3 + (κ₀ + 1) / (κ₀ - 1) ≤ 4 * κ₀ / (κ₀ - 1) := by
    have : 3 + (κ₀ + 1) / (κ₀ - 1) = (4 * κ₀ - 2) / (κ₀ - 1) := by field_simp [hκ1.ne']; ring
    rw [this, div_le_div_iff_of_pos_right hκ1]
    linarith
  have hc2 : 2 + 1 / (κ₀ - 1) ≤ 4 * κ₀ / (κ₀ - 1) := by
    have : 2 + 1 / (κ₀ - 1) = (2 * κ₀ - 1) / (κ₀ - 1) := by field_simp [hκ1.ne']; ring
    rw [this, div_le_div_iff_of_pos_right hκ1]
    linarith
  have hz4 : 0 ≤ z ^ 4 := by positivity
  nlinarith

-- Bundled Lemma 1 statement.
theorem lemma1_geom {κ₀ : ℝ} (hκ : 1 < κ₀) :
    IsClosed (Theta κ₀) ∧
    Convex ℝ (Theta κ₀) ∧
    IsCompact (Theta κ₀) ∧
    (Theta κ₀ ⊆ { θ : Fin 3 → ℝ |
      θ 0 ∈ Icc (-1) 1 ∧
      θ 1 ∈ Icc (-(κ₀ + 1) / (κ₀ - 1)) 1 ∧
      θ 2 ∈ Icc 0 (1 / (κ₀ - 1)) }) ∧
    (Q0 κ₀ ⊆ Theta κ₀) ∧
    (∀ θ ∈ Q0 κ₀, ∀ z : ℝ, (3 : ℝ) / 8 ≤ W κ₀ z θ) ∧
    (0 < ENNReal.ofReal ((1 / (4 * (κ₀ + 3))) ^ 3) ∧
      ENNReal.ofReal ((1 / (4 * (κ₀ + 3))) ^ 3) ≤ volume (Theta κ₀) ∧
      volume (Theta κ₀) < ⊤) ∧
    (∀ θ ∈ Theta κ₀, ∀ z : ℝ, 0 ≤ W κ₀ z θ ∧ W κ₀ z θ ≤ (4 * κ₀ / (κ₀ - 1)) * (1 + z ^ 4)) :=
  ⟨isClosed_Theta κ₀, convex_Theta κ₀, isCompact_Theta hκ, Theta_subset_box hκ,
   Q0_subset_Theta hκ, fun _ hθ z => Q0_W_ge_three_eighths hκ hθ z,
   volume_Theta_bounds hκ, fun _ hθ z => W_upper_bound hκ hθ z⟩

-- Elementary log-bound for controlling the negative part of log-likelihood ratio.

lemma mul_neg_log_le_exp_neg_one {t : ℝ} (ht : 0 ≤ t) :
    t * max 0 (-Real.log t) ≤ Real.exp (-1) := by
  by_cases h0 : t = 0
  · subst h0; simp [Real.exp_nonneg]
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
  by_cases h1 : 1 ≤ t
  · have hlog : 0 ≤ Real.log t := Real.log_nonneg h1
    have hmax : max 0 (-Real.log t) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero]
    exact (Real.exp_pos _).le
  · push_neg at h1
    have hlog : Real.log t ≤ 0 := Real.log_nonpos ht h1.le
    have hmax : max 0 (-Real.log t) = -Real.log t := max_eq_right (by linarith)
    rw [hmax]
    have hu_pos : 0 < 1 / (Real.exp 1 * t) := by positivity
    have hle := Real.log_le_sub_one_of_pos hu_pos
    rw [one_div, Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' ht_pos.ne', Real.log_exp] at hle
    have hbound : -Real.log t ≤ 1 / (Real.exp 1 * t) := by
      rw [one_div]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbound ht_pos.le
    have hsimp : t * (1 / (Real.exp 1 * t)) = Real.exp (-1) := by
      rw [Real.exp_neg]
      field_simp [ht_pos.ne', (Real.exp_pos 1).ne']
    linarith

-- Master Radon-Nikodym and KL upper bound from a density lower bound.

lemma klDiv_le_of_withDensity_le {α : Type*} [MeasurableSpace α]
    {ν lam : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure lam]
    {G : α → ℝ} (hG_meas : Measurable G)
    (hG_pos : ∀ᵐ x ∂ν, 0 < G x)
    (hG_log : Integrable (fun x => Real.log (G x)) ν)
    (hle : ν.withDensity (fun x => ENNReal.ofReal (1 / G x)) ≤ lam) :
    ν ≪ lam ∧
      (ν.rnDeriv lam ≤ᵐ[ν] fun x => ENNReal.ofReal (G x)) ∧
      Integrable (llr ν lam) ν ∧
      InformationTheory.klDiv ν lam ≤ ENNReal.ofReal (∫ x, Real.log (G x) ∂ν) := by
  have hg_meas : Measurable (fun x => ENNReal.ofReal (1 / G x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div hG_meas)
  -- Step 1: Absolute continuity ν ≪ lam.
  have hac : ν ≪ lam := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hlam_s => ?_
    have h0 : (ν.withDensity (fun x => ENNReal.ofReal (1 / G x))) s = 0 :=
      le_antisymm (le_trans (hle s) hlam_s.le) (zero_le _)
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff hg_meas] at h0
    have hpos_r : ∀ᵐ x ∂(ν.restrict s), 0 < G x := ae_restrict_of_ae hG_pos
    have hfalse : ∀ᵐ x ∂(ν.restrict s), False := by
      filter_upwards [h0, hpos_r] with x hx0 hxpos
      have hpos1 : 0 < ENNReal.ofReal (1 / G x) := ENNReal.ofReal_pos.mpr (one_div_pos.mpr hxpos)
      exact hpos1.ne' hx0
    have hzero : ν.restrict s = 0 :=
      Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hfalse)
    rw [Measure.restrict_eq_zero] at hzero
    exact hzero
  -- Step 2: Pointwise bound ν.rnDeriv lam ≤ ENNReal.ofReal (G x) ν-a.e.
  let f : α → ℝ≥0∞ := ν.rnDeriv lam
  have hf_meas : Measurable f := Measure.measurable_rnDeriv ν lam
  have hwd : lam.withDensity f = ν := Measure.withDensity_rnDeriv_eq ν lam hac
  have hrn_le : f ≤ᵐ[ν] fun x => ENNReal.ofReal (G x) := by
    let B : Set α := { x | ENNReal.ofReal (G x) < f x ∧ 0 < G x }
    have hB_meas : MeasurableSet B :=
      (measurableSet_lt (ENNReal.measurable_ofReal.comp hG_meas) hf_meas).inter
        (measurableSet_lt measurable_const hG_meas)
    have hlint_eq : ∫⁻ x in B, ENNReal.ofReal (1 / G x) ∂ν =
        ∫⁻ x in B, f x * ENNReal.ofReal (1 / G x) ∂lam := by
      rw [← hwd, setLIntegral_withDensity_eq_setLIntegral_mul _ hf_meas hg_meas hB_meas]
      rfl
    have hlint_le : ∫⁻ x in B, f x * ENNReal.ofReal (1 / G x) ∂lam ≤ lam B := by
      rw [← hlint_eq, ← withDensity_apply _ hB_meas]
      exact hle B
    have hsplit : ∀ x ∈ B, f x * ENNReal.ofReal (1 / G x) =
        1 + (f x * ENNReal.ofReal (1 / G x) - 1) := by
      intro x hx
      have h1 : 1 < f x * ENNReal.ofReal (1 / G x) := by
        have hmul_eq : ENNReal.ofReal (G x) * ENNReal.ofReal (1 / G x) = 1 := by
          rw [← ENNReal.ofReal_mul hx.2.le, mul_one_div_cancel hx.2.ne', ENNReal.ofReal_one]
        rw [← hmul_eq]
        exact (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hx.2)).ne'
          ENNReal.ofReal_ne_top).mpr hx.1
      exact (add_tsub_cancel_of_le h1.le).symm
    have hadd : lam B + ∫⁻ x in B, (f x * ENNReal.ofReal (1 / G x) - 1) ∂lam ≤ lam B := by
      calc lam B + ∫⁻ x in B, (f x * ENNReal.ofReal (1 / G x) - 1) ∂lam
          = (∫⁻ _x in B, (1 : ℝ≥0∞) ∂lam) +
              ∫⁻ x in B, (f x * ENNReal.ofReal (1 / G x) - 1) ∂lam := by simp
        _ = ∫⁻ x in B, (1 + (f x * ENNReal.ofReal (1 / G x) - 1)) ∂lam :=
              (lintegral_add_left measurable_const _).symm
        _ = ∫⁻ x in B, f x * ENNReal.ofReal (1 / G x) ∂lam :=
              (setLIntegral_congr_fun hB_meas hsplit).symm
        _ ≤ lam B := hlint_le
    have hdiff_zero : ∫⁻ x in B, (f x * ENNReal.ofReal (1 / G x) - 1) ∂lam = 0 := by
      have hfin : lam B ≠ ⊤ := measure_ne_top lam B
      have hle0 : ∫⁻ x in B, (f x * ENNReal.ofReal (1 / G x) - 1) ∂lam ≤ 0 :=
        (ENNReal.add_le_add_iff_left hfin).mp (by simpa using hadd)
      exact le_antisymm hle0 (zero_le _)
    have hdiff_meas : Measurable (fun x => f x * ENNReal.ofReal (1 / G x) - 1) :=
      (hf_meas.mul hg_meas).sub measurable_const
    rw [lintegral_eq_zero_iff hdiff_meas] at hdiff_zero
    have hmemB : ∀ᵐ x ∂(lam.restrict B), x ∈ B := ae_restrict_mem hB_meas
    have hfalse : ∀ᵐ x ∂(lam.restrict B), False := by
      filter_upwards [hdiff_zero, hmemB] with x hx0 hxB
      have hmul_eq : ENNReal.ofReal (G x) * ENNReal.ofReal (1 / G x) = 1 := by
        rw [← ENNReal.ofReal_mul hxB.2.le, mul_one_div_cancel hxB.2.ne', ENNReal.ofReal_one]
      have h1 : 1 < f x * ENNReal.ofReal (1 / G x) := by
        rw [← hmul_eq]
        exact (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hxB.2)).ne'
          ENNReal.ofReal_ne_top).mpr hxB.1
      have hpos_sub : 0 < f x * ENNReal.ofReal (1 / G x) - 1 := tsub_pos_of_lt h1
      exact hpos_sub.ne' hx0
    have hlamB : lam B = 0 := by
      have hzero : lam.restrict B = 0 := by
        rw [← Measure.measure_univ_eq_zero]
        simpa using ae_iff.mp hfalse
      rwa [Measure.restrict_eq_zero] at hzero
    have hνB : ν B = 0 := hac hlamB
    have hnotB : ∀ᵐ x ∂ν, x ∉ B := by
      rw [ae_iff]
      simpa using hνB
    filter_upwards [hnotB, hG_pos] with x hxnot hxpos
    by_contra hgt
    push_neg at hgt
    exact hxnot ⟨hgt, hxpos⟩
  -- Step 3: Integrability of llr ν lam and KL bound.
  have hf_pos_ν : ∀ᵐ x ∂ν, 0 < f x := by
    have hset_meas : MeasurableSet { x | f x = 0 } := hf_meas (measurableSet_singleton 0)
    have hset : ν { x | f x = 0 } = 0 := by
      rw [← hwd, withDensity_apply _ hset_meas]
      have hzero : ∀ x ∈ { x | f x = 0 }, f x = 0 := fun _ hx => hx
      rw [setLIntegral_congr_fun hset_meas hzero]
      simp
    have hne : ∀ᵐ x ∂ν, f x ≠ 0 := by
      rw [ae_iff]
      simpa using hset
    filter_upwards [hne] with x hx
    exact pos_iff_ne_zero.mpr hx
  have hf_lt_top_lam : ∀ᵐ x ∂lam, f x < ⊤ := Measure.rnDeriv_lt_top ν lam
  have hllr_le : ∀ᵐ x ∂ν, llr ν lam x ≤ Real.log (G x) := by
    filter_upwards [hrn_le, hf_pos_ν, hG_pos] with x hxle hxpos hGpos
    have hlt_top : f x < ⊤ := lt_of_le_of_lt hxle ENNReal.ofReal_lt_top
    have htoReal_pos : 0 < (f x).toReal := ENNReal.toReal_pos hxpos.ne' hlt_top.ne
    have htoReal_le : (f x).toReal ≤ G x := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hxle
      rwa [ENNReal.toReal_ofReal hGpos.le] at this
    exact Real.log_le_log htoReal_pos htoReal_le
  have hneg_meas : Measurable (fun x => max (0 : ℝ) (-llr ν lam x)) :=
    measurable_const.max ((Real.measurable_log.comp hf_meas.ennreal_toReal).neg)
  have hneg_lint : ∫⁻ x, ENNReal.ofReal (max 0 (-llr ν lam x)) ∂ν < ⊤ := by
    have hrew : ∫⁻ x, ENNReal.ofReal (max 0 (-llr ν lam x)) ∂ν =
        ∫⁻ x, f x * ENNReal.ofReal (max 0 (-llr ν lam x)) ∂lam := by
      calc ∫⁻ x, ENNReal.ofReal (max 0 (-llr ν lam x)) ∂ν
          = ∫⁻ x, ENNReal.ofReal (max 0 (-llr ν lam x)) ∂(lam.withDensity f) := by rw [hwd]
        _ = ∫⁻ x, f x * ENNReal.ofReal (max 0 (-llr ν lam x)) ∂lam :=
            lintegral_withDensity_eq_lintegral_mul _ hf_meas
              (ENNReal.measurable_ofReal.comp hneg_meas)
    rw [hrew]
    have hpoint : ∀ᵐ x ∂lam, f x * ENNReal.ofReal (max 0 (-llr ν lam x)) ≤
        ENNReal.ofReal (Real.exp (-1)) := by
      filter_upwards [hf_lt_top_lam] with x hxtop
      have hfx : f x = ENNReal.ofReal (f x).toReal := (ENNReal.ofReal_toReal hxtop.ne).symm
      rw [hfx, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (mul_neg_log_le_exp_neg_one ENNReal.toReal_nonneg)
    calc ∫⁻ x, f x * ENNReal.ofReal (max 0 (-llr ν lam x)) ∂lam
        ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp (-1)) ∂lam := lintegral_mono_ae hpoint
      _ = ENNReal.ofReal (Real.exp (-1)) * lam univ := lintegral_const _
      _ = ENNReal.ofReal (Real.exp (-1)) := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hneg_int : Integrable (fun x => max (0 : ℝ) (-llr ν lam x)) ν :=
    (lintegral_ofReal_ne_top_iff_integrable hneg_meas.aestronglyMeasurable
      (ae_of_all _ fun _ => le_max_left _ _)).mp hneg_lint.ne
  have hllr_meas : AEStronglyMeasurable (llr ν lam) ν :=
    (Real.measurable_log.comp hf_meas.ennreal_toReal).aestronglyMeasurable
  have hllr_int : Integrable (llr ν lam) ν := by
    refine (hG_log.norm.add hneg_int).mono' hllr_meas ?_
    filter_upwards [hllr_le] with x hx
    rw [Real.norm_eq_abs]
    show |llr ν lam x| ≤ |Real.log (G x)| + max 0 (-llr ν lam x)
    by_cases h0 : 0 ≤ llr ν lam x
    · rw [abs_of_nonneg h0]
      have h1 : llr ν lam x ≤ |Real.log (G x)| := le_trans hx (le_abs_self _)
      have h2 : 0 ≤ max 0 (-llr ν lam x) := le_max_left _ _
      linarith
    · push_neg at h0
      rw [abs_of_neg h0]
      have h1 : -llr ν lam x ≤ max 0 (-llr ν lam x) := le_max_right _ _
      have h2 : 0 ≤ |Real.log (G x)| := abs_nonneg _
      linarith
  have hkl : InformationTheory.klDiv ν lam ≤ ENNReal.ofReal (∫ x, Real.log (G x) ∂ν) := by
    rw [InformationTheory.klDiv_of_ac_of_integrable hac hllr_int]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
    exact ENNReal.ofReal_le_ofReal (integral_mono_ae hllr_int hG_log hllr_le)
  exact ⟨hac, hrn_le, hllr_int, hkl⟩

lemma klDiv_le_neg_log_of_smul_le {α : Type*} [MeasurableSpace α]
    {ν lam : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure lam]
    {p : ℝ} (hp : 0 < p) (hle : ENNReal.ofReal p • ν ≤ lam) :
    InformationTheory.klDiv ν lam ≤ ENNReal.ofReal (-Real.log p) := by
  have hwd : ν.withDensity (fun _ => ENNReal.ofReal (1 / (1 / p))) = ENNReal.ofReal p • ν := by
    simp [withDensity_const]
  have h := klDiv_le_of_withDensity_le (G := fun _ => 1 / p) measurable_const
    (ae_of_all _ fun _ => one_div_pos.mpr hp) (integrable_const _) (hwd.symm ▸ hle)
  have hint : ∫ _x, Real.log (1 / p) ∂ν = -Real.log p := by
    rw [integral_const, one_div, Real.log_inv]
    simp [Measure.real]
  simpa [hint] using h.2.2.2

-- Lemma 2(1): Mixture perturbation KL bound.

lemma isProbabilityMeasure_convex_mix {α : Type*} [MeasurableSpace α]
    (lam eta : Measure α) [IsProbabilityMeasure lam] [IsProbabilityMeasure eta]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - ε) • lam + ENNReal.ofReal ε • eta) := by
  constructor
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0]
  simp

lemma klDiv_convex_mix_le {α : Type*} [MeasurableSpace α]
    (ν lam eta : Measure α) [IsProbabilityMeasure ν] [IsProbabilityMeasure lam]
    [IsProbabilityMeasure eta] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    InformationTheory.klDiv ν (ENNReal.ofReal (1 - ε) • lam + ENNReal.ofReal ε • eta) ≤
      InformationTheory.klDiv ν lam + ENNReal.ofReal (-Real.log (1 - ε)) := by
  haveI : IsProbabilityMeasure (ENNReal.ofReal (1 - ε) • lam + ENNReal.ofReal ε • eta) :=
    isProbabilityMeasure_convex_mix lam eta hε0.le hε1.le
  by_cases htop : InformationTheory.klDiv ν lam = ⊤
  · rw [htop, top_add]; exact le_top
  rw [← ne_eq, InformationTheory.klDiv_ne_top_iff] at htop
  rcases htop with ⟨hac, hllr_int⟩
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  let f := ν.rnDeriv lam
  have hf_meas : Measurable f := Measure.measurable_rnDeriv ν lam
  have hwd_lam : lam.withDensity f = ν := Measure.withDensity_rnDeriv_eq ν lam hac
  have hf_pos_ν : ∀ᵐ x ∂ν, 0 < f x := by
    have hset_meas : MeasurableSet { x | f x = 0 } := hf_meas (measurableSet_singleton 0)
    have hset : ν { x | f x = 0 } = 0 := by
      rw [← hwd_lam, withDensity_apply _ hset_meas]
      rw [setLIntegral_congr_fun hset_meas fun _ hx => hx]
      simp
    have hne : ∀ᵐ x ∂ν, f x ≠ 0 := by rw [ae_iff]; simpa using hset
    filter_upwards [hne] with x hx; exact pos_iff_ne_zero.mpr hx
  have hf_lt_top_ν : ∀ᵐ x ∂ν, f x < ⊤ := by
    have htop_lam : ∀ᵐ x ∂lam, f x < ⊤ := Measure.rnDeriv_lt_top ν lam
    exact hac.ae_le htop_lam
  let G : α → ℝ := fun x => (f x).toReal / (1 - ε)
  have hG_meas : Measurable G := hf_meas.ennreal_toReal.div_const (1 - ε)
  have hG_pos : ∀ᵐ x ∂ν, 0 < G x := by
    filter_upwards [hf_pos_ν, hf_lt_top_ν] with x hpos hlt
    exact div_pos (ENNReal.toReal_pos hpos.ne' hlt.ne) h1ε
  have hG_log_eq : (fun x => Real.log (G x)) =ᵐ[ν] fun x => llr ν lam x - Real.log (1 - ε) := by
    filter_upwards [hf_pos_ν, hf_lt_top_ν] with x hpos hlt
    have htoReal : 0 < (f x).toReal := ENNReal.toReal_pos hpos.ne' hlt.ne
    simp only [G, llr_def]
    exact Real.log_div htoReal.ne' h1ε.ne'
  have hG_log_int : Integrable (fun x => Real.log (G x)) ν :=
    (hllr_int.sub (integrable_const _)).congr hG_log_eq.symm
  have hle : ν.withDensity (fun x => ENNReal.ofReal (1 / G x)) ≤
      ENNReal.ofReal (1 - ε) • lam + ENNReal.ofReal ε • eta := by
    intro s
    have hsub : ν.withDensity (fun x => ENNReal.ofReal (1 / G x)) ≤
        ENNReal.ofReal (1 - ε) • lam := by
      refine Measure.le_iff.mpr fun t ht => ?_
      have h1G_meas : Measurable (fun a => ENNReal.ofReal (1 / G a)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.div hG_meas)
      rw [withDensity_apply _ ht, ← hwd_lam,
        setLIntegral_withDensity_eq_setLIntegral_mul _ hf_meas h1G_meas ht]
      have hpt : ∀ᵐ x ∂lam, f x * ENNReal.ofReal (1 / G x) ≤ ENNReal.ofReal (1 - ε) := by
        filter_upwards [Measure.rnDeriv_lt_top ν lam] with x hlt
        by_cases h0 : f x = 0
        · simp [h0]
        · have htoReal : 0 < (f x).toReal := ENNReal.toReal_pos h0 hlt.ne
          have hfx : f x = ENNReal.ofReal (f x).toReal := (ENNReal.ofReal_toReal hlt.ne).symm
          rw [hfx, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          have heq : (f x).toReal * (1 / G x) = 1 - ε := by
            simp only [G]
            field_simp [htoReal.ne', h1ε.ne']
          rw [heq]
      calc ∫⁻ x in t, f x * ENNReal.ofReal (1 / G x) ∂lam
          ≤ ∫⁻ _x in t, ENNReal.ofReal (1 - ε) ∂lam :=
            setLIntegral_mono_ae' ht (hpt.mono fun _ h _ => h)
        _ = ENNReal.ofReal (1 - ε) * lam t := setLIntegral_const _ _
        _ = (ENNReal.ofReal (1 - ε) • lam) t := rfl
    exact le_trans (hsub s) (Measure.le_add_right le_rfl s)
  have hres := klDiv_le_of_withDensity_le hG_meas hG_pos hG_log_int hle
  have hint_eq : ∫ x, Real.log (G x) ∂ν = ∫ x, llr ν lam x ∂ν + (-Real.log (1 - ε)) := by
    rw [integral_congr_ae hG_log_eq, integral_sub hllr_int (integrable_const _), integral_const]
    simp [Measure.real, sub_eq_add_neg]
  have hkl_nonneg : 0 ≤ ∫ x, llr ν lam x ∂ν := by
    have := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac hllr_int
    simpa [Measure.real] using this
  have hneglog_nonneg : 0 ≤ -Real.log (1 - ε) := by
    have : Real.log (1 - ε) ≤ 0 := Real.log_nonpos h1ε.le (by linarith)
    linarith
  calc InformationTheory.klDiv ν (ENNReal.ofReal (1 - ε) • lam + ENNReal.ofReal ε • eta)
      ≤ ENNReal.ofReal (∫ x, Real.log (G x) ∂ν) := hres.2.2.2
    _ = ENNReal.ofReal (∫ x, llr ν lam x ∂ν) + ENNReal.ofReal (-Real.log (1 - ε)) := by
        rw [hint_eq, ENNReal.ofReal_add hkl_nonneg hneglog_nonneg]
    _ = InformationTheory.klDiv ν lam + ENNReal.ofReal (-Real.log (1 - ε)) := by
        rw [InformationTheory.klDiv_of_ac_of_integrable hac hllr_int]
        simp [Measure.real]

-- Reusable two-point symmetric mixture moments helper (used in Lemma 2, Lemma 4, Lemma 5).

noncomputable def symTwoPoint (m r : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (m - r) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (m + r)

lemma isProbabilityMeasure_symTwoPoint (m r : ℝ) : IsProbabilityMeasure (symTwoPoint m r) := by
  unfold symTwoPoint
  have h := isProbabilityMeasure_convex_mix (Measure.dirac (m - r)) (Measure.dirac (m + r))
    (ε := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h
  exact h

lemma integrable_symTwoPoint (f : ℝ → ℝ) (m r : ℝ) : Integrable f (symTwoPoint m r) := by
  unfold symTwoPoint
  refine Integrable.add_measure ?_ ?_
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma integral_symTwoPoint (f : ℝ → ℝ) (m r : ℝ) :
    ∫ x, f x ∂(symTwoPoint m r) = (f (m - r) + f (m + r)) / 2 := by
  unfold symTwoPoint
  have h1 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac (m - r)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac (m + r)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
  ring

lemma integral_convex_mix {f : ℝ → ℝ} {lam eta : Measure ℝ}
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h1 : Integrable f lam) (h2 : Integrable f eta) :
    ∫ x, f x ∂(ENNReal.ofReal (1 - ε) • lam + ENNReal.ofReal ε • eta) =
      (1 - ε) * ∫ x, f x ∂lam + ε * ∫ x, f x ∂eta := by
  rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
      (h2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.toReal_ofReal (sub_nonneg.mpr hε1), ENNReal.toReal_ofReal hε0, smul_eq_mul]

lemma integrable_convex_mix {f : ℝ → ℝ} {lam eta : Measure ℝ}
    {ε : ℝ} (h1 : Integrable f lam) (h2 : Integrable f eta) :
    Integrable f (ENNReal.ofReal (1 - ε) • lam + ENNReal.ofReal ε • eta) :=
  (h1.smul_measure ENNReal.ofReal_ne_top).add_measure (h2.smul_measure ENNReal.ofReal_ne_top)

lemma symTwoPoint_mix_moments {lam : Measure ℝ} [IsProbabilityMeasure lam]
    (h4 : Integrable (fun x : ℝ => x ^ 4) lam)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (m r : ℝ) :
    let lam' := ENNReal.ofReal (1 - ε) • lam + ENNReal.ofReal ε • symTwoPoint m r
    IsProbabilityMeasure lam' ∧
    Integrable (fun x : ℝ => x ^ 4) lam' ∧
    mean lam' = (1 - ε) * mean lam + ε * m ∧
    variance lam' = (1 - ε) * (variance lam + (mean lam - mean lam') ^ 2) +
      ε * (r ^ 2 + (m - mean lam') ^ 2) ∧
    fourthCentral lam' = (1 - ε) * ∫ x, (x - mean lam') ^ 4 ∂lam +
      ε * ((m - r - mean lam') ^ 4 + (m + r - mean lam') ^ 4) / 2 := by
  haveI : IsProbabilityMeasure (symTwoPoint m r) := isProbabilityMeasure_symTwoPoint m r
  intro lam'
  have hprob' : IsProbabilityMeasure lam' := isProbabilityMeasure_convex_mix lam _ hε0 hε1
  have h4' : Integrable (fun x : ℝ => x ^ 4) lam' :=
    integrable_convex_mix h4 (integrable_symTwoPoint _ m r)
  have h1_lam := integrable_id_of_pow_four h4
  have hmean' : mean lam' = (1 - ε) * mean lam + ε * m := by
    unfold mean
    rw [integral_convex_mix hε0 hε1 h1_lam (integrable_symTwoPoint _ m r), integral_symTwoPoint]
    ring
  have hvar_shift : ∫ x, (x - mean lam') ^ 2 ∂lam =
      variance lam + (mean lam - mean lam') ^ 2 := by
    have hsplit : (fun x : ℝ => (x - mean lam') ^ 2) =
        fun x => (x - mean lam) ^ 2 + 2 * (mean lam - mean lam') * (x - mean lam) +
          (mean lam - mean lam') ^ 2 := by
      ext x; ring
    rw [hsplit]
    have ha := integrable_sub_sq_of_pow_four h4 (mean lam)
    have hb : Integrable (fun x : ℝ => 2 * (mean lam - mean lam') * (x - mean lam)) lam :=
      (h1_lam.sub (integrable_const _)).const_mul _
    have hab : Integrable (fun x : ℝ => (x - mean lam) ^ 2 +
        2 * (mean lam - mean lam') * (x - mean lam)) lam := ha.add hb
    rw [integral_add hab (integrable_const _), integral_add ha hb,
      integral_const_mul, integral_sub h1_lam (integrable_const _), integral_const, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    change variance lam + 2 * (mean lam - mean lam') * (mean lam - mean lam) +
      (mean lam - mean lam') ^ 2 = _
    ring
  have hvar' : variance lam' = (1 - ε) * (variance lam + (mean lam - mean lam') ^ 2) +
      ε * (r ^ 2 + (m - mean lam') ^ 2) := by
    unfold variance
    rw [integral_convex_mix hε0 hε1 (integrable_sub_sq_of_pow_four h4 _)
      (integrable_symTwoPoint _ m r), integral_symTwoPoint, hvar_shift]
    unfold variance
    ring
  have hfourth' : fourthCentral lam' = (1 - ε) * ∫ x, (x - mean lam') ^ 4 ∂lam +
      ε * ((m - r - mean lam') ^ 4 + (m + r - mean lam') ^ 4) / 2 := by
    unfold fourthCentral
    rw [integral_convex_mix hε0 hε1 (integrable_sub_pow_four_of_pow_four h4 _)
      (integrable_symTwoPoint _ m r), integral_symTwoPoint]
    ring
  exact ⟨hprob', h4', hmean', hvar', hfourth'⟩

-- Lemma 2(2): Equivalence of strict kurtosis infimum and non-strict slice infimum.

lemma D_inf_eq_iInf_D_slice {κ₀ : ℝ} (hκ : 1 < κ₀) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : ℝ) :
    D_inf κ₀ ν m = ⨅ (μ : ℝ) (_ : m ≤ μ) (σ : ℝ) (_ : 0 < σ), D_slice κ₀ ν μ σ := by
  apply le_antisymm
  · refine le_iInf fun μ₀ => le_iInf fun hμ₀ => le_iInf fun σ₀ => le_iInf fun hσ₀ => ?_
    refine le_D_slice fun lam hlam => ?_
    by_cases htop : InformationTheory.klDiv ν lam = ⊤
    · rw [htop]; exact le_top
    rcases hlam with ⟨hprob, h4, hmean, hvar, hkurt⟩
    haveI : IsProbabilityMeasure lam := hprob
    have hkurt4 : fourthCentral lam ≤ κ₀ * σ₀ ^ 4 := by
      unfold kurtosis at hkurt
      rw [hvar] at hkurt
      have hpos : 0 < (σ₀ ^ 2) ^ 2 := by positivity
      have := (div_le_iff₀ hpos).mp hkurt
      linarith
    -- For every ε ∈ (0, 1), pick h > 0 small enough so the mixture has kurtosis < κ₀.
    have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 →
        D_inf κ₀ ν m ≤ InformationTheory.klDiv ν lam + ENNReal.ofReal (-Real.log (1 - ε)) := by
      intro ε hε0 hε1
      -- Consider lam_h = (1 - ε) lam + ε symTwoPoint (μ₀ + h) σ₀.
      -- As h → 0⁺, fourthCentral lam_h → (1 - ε) fourthCentral lam + ε σ₀^4 < κ₀ σ₀^4,
      -- while variance lam_h ≥ σ₀^2.
      let g : ℝ → ℝ := fun h =>
        (1 - ε) * ∫ x, (x - (μ₀ + ε * h)) ^ 4 ∂lam +
          ε * ((((1 - ε) * h - σ₀) ^ 4 + ((1 - ε) * h + σ₀) ^ 4) / 2)
      have h1_lam := integrable_id_of_pow_four h4
      have h2_lam := integrable_sq_of_pow_four h4
      have h3_lam := integrable_cube_of_pow_four h4
      -- Express ∫ (x - (μ₀ + ε h))^4 dlam as a continuous polynomial in h.
      have hg_poly : ∀ h : ℝ,
          ∫ x, (x - (μ₀ + ε * h)) ^ 4 ∂lam =
            fourthCentral lam - 4 * (ε * h) * ∫ x, (x - μ₀) ^ 3 ∂lam +
              6 * (ε * h) ^ 2 * σ₀ ^ 2 - 4 * (ε * h) ^ 3 * 0 + (ε * h) ^ 4 := by
        intro h
        have hexp : (fun x : ℝ => (x - (μ₀ + ε * h)) ^ 4) =
            fun x => (x - μ₀) ^ 4 - (4 * (ε * h)) * (x - μ₀) ^ 3 +
              (6 * (ε * h) ^ 2) * (x - μ₀) ^ 2 - (4 * (ε * h) ^ 3) * (x - μ₀) + (ε * h) ^ 4 := by
          ext x; ring
        have ha := integrable_sub_pow_four_of_pow_four h4 μ₀
        have hb : Integrable (fun x : ℝ => (x - μ₀) ^ 3) lam := by
          have heq : (fun x : ℝ => (x - μ₀) ^ 3) =
              fun x => x ^ 3 - (3 * μ₀) * x ^ 2 + (3 * μ₀ ^ 2) * x - μ₀ ^ 3 := by ext x; ring
          rw [heq]
          exact ((h3_lam.sub (h2_lam.const_mul _)).add (h1_lam.const_mul _)).sub
            (integrable_const _)
        have hc := integrable_sub_sq_of_pow_four h4 μ₀
        have hd : Integrable (fun x : ℝ => x - μ₀) lam := h1_lam.sub (integrable_const _)
        have hab : Integrable (fun x : ℝ => (x - μ₀) ^ 4 - 4 * (ε * h) * (x - μ₀) ^ 3) lam :=
          ha.sub (hb.const_mul _)
        have habc : Integrable (fun x : ℝ => (x - μ₀) ^ 4 - 4 * (ε * h) * (x - μ₀) ^ 3 +
            6 * (ε * h) ^ 2 * (x - μ₀) ^ 2) lam := hab.add (hc.const_mul _)
        have habcd : Integrable (fun x : ℝ => (x - μ₀) ^ 4 - 4 * (ε * h) * (x - μ₀) ^ 3 +
            6 * (ε * h) ^ 2 * (x - μ₀) ^ 2 - 4 * (ε * h) ^ 3 * (x - μ₀)) lam :=
          habc.sub (hd.const_mul _)
        rw [hexp]
        rw [integral_add habcd (integrable_const _),
          integral_sub habc (hd.const_mul _),
          integral_add hab (hc.const_mul _),
          integral_sub ha (hb.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
        have hmean0 : ∫ x, (x - μ₀) ∂lam = 0 := by
          rw [integral_sub h1_lam (integrable_const _), integral_const]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
          change mean lam - μ₀ = 0
          linarith
        have hvar0 : ∫ x, (x - μ₀) ^ 2 ∂lam = σ₀ ^ 2 := by
          rw [← hmean]
          exact hvar
        have hfourth0 : ∫ x, (x - μ₀) ^ 4 ∂lam = fourthCentral lam := by
          rw [← hmean]; rfl
        rw [hmean0, hvar0, hfourth0]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      have hg_cont : Continuous g := by
        have hfun : g = fun h =>
            (1 - ε) * (fourthCentral lam - 4 * (ε * h) * ∫ x, (x - μ₀) ^ 3 ∂lam +
              6 * (ε * h) ^ 2 * σ₀ ^ 2 - 4 * (ε * h) ^ 3 * 0 + (ε * h) ^ 4) +
            ε * ((((1 - ε) * h - σ₀) ^ 4 + ((1 - ε) * h + σ₀) ^ 4) / 2) := by
          ext h; simp only [g, hg_poly]
        rw [hfun]
        fun_prop
      have hg0 : g 0 < κ₀ * σ₀ ^ 4 := by
        have hval : g 0 = (1 - ε) * fourthCentral lam + ε * σ₀ ^ 4 := by
          simp only [g, mul_zero, add_zero, zero_sub, zero_add]
          rw [← hmean]
          have hf4 : ∫ x, (x - mean lam) ^ 4 ∂lam = fourthCentral lam := rfl
          rw [hf4]
          ring
        rw [hval]
        have hσ4 : 0 < σ₀ ^ 4 := by positivity
        have h1 : (1 - ε) * fourthCentral lam ≤ (1 - ε) * (κ₀ * σ₀ ^ 4) :=
          mul_le_mul_of_nonneg_left hkurt4 (by linarith)
        have h2 : ε * σ₀ ^ 4 < ε * (κ₀ * σ₀ ^ 4) :=
          mul_lt_mul_of_pos_left (by nlinarith) hε0
        linarith
      have hnhds : ∀ᶠ h in 𝓝 (0 : ℝ), g h < κ₀ * σ₀ ^ 4 :=
        hg_cont.continuousAt.eventually (gt_mem_nhds hg0)
      rw [Metric.eventually_nhds_iff] at hnhds
      rcases hnhds with ⟨δ, hδ_pos, hδ⟩
      let h : ℝ := δ / 2
      have hh_pos : 0 < h := half_pos hδ_pos
      have hh_lt : g h < κ₀ * σ₀ ^ 4 := hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
        show δ / 2 < δ
        linarith)
      let eta := symTwoPoint (μ₀ + h) σ₀
      haveI : IsProbabilityMeasure eta := isProbabilityMeasure_symTwoPoint (μ₀ + h) σ₀
      let lam' := ENNReal.ofReal (1 - ε) • lam + ENNReal.ofReal ε • eta
      have hmom := symTwoPoint_mix_moments h4 hε0.le hε1.le (μ₀ + h) σ₀
      rcases hmom with ⟨hprob', h4', hmean', hvar', hfourth'⟩
      have hmean_val : mean lam' = μ₀ + ε * h := by
        rw [hmean', hmean]; ring
      have hmean_gt : m < mean lam' := by
        rw [hmean_val]; nlinarith
      have hvar_ge : σ₀ ^ 2 ≤ variance lam' := by
        rw [hvar', hmean, hvar, hmean_val]
        have hnonneg : 0 ≤ (1 - ε) * (μ₀ - (μ₀ + ε * h)) ^ 2 +
            ε * (μ₀ + h - (μ₀ + ε * h)) ^ 2 := by
          have : 0 ≤ 1 - ε := by linarith
          positivity
        nlinarith
      have hvar_pos : 0 < variance lam' := lt_of_lt_of_le (pow_pos hσ₀ 2) hvar_ge
      have hfourth_eq : fourthCentral lam' = g h := by
        rw [hfourth', hmean_val]
        simp only [g]
        congr 1
        ring
      have hkurt' : kurtosis lam' < κ₀ := by
        unfold kurtosis
        rw [div_lt_iff₀ (pow_pos hvar_pos 2), hfourth_eq]
        have hsq : σ₀ ^ 4 ≤ variance lam' ^ 2 := by
          have h1 : (σ₀ ^ 2) ^ 2 ≤ variance lam' ^ 2 :=
            pow_le_pow_left₀ (by positivity) hvar_ge 2
          linarith
        nlinarith
      have hclass : InKurtosisClass κ₀ lam' := ⟨hprob', h4', hvar_pos, hkurt'⟩
      calc D_inf κ₀ ν m
          ≤ InformationTheory.klDiv ν lam' := D_inf_le hclass hmean_gt
        _ ≤ InformationTheory.klDiv ν lam + ENNReal.ofReal (-Real.log (1 - ε)) :=
            klDiv_convex_mix_le ν lam eta hε0 hε1
    -- Let ε ↓ 0.
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    by_cases hδ_top : δ = ⊤
    · subst hδ_top; simp
    have hδ_pos_real : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ_top
    let ε : ℝ := (1 - Real.exp (-δ.toReal)) / 2
    have hexp_lt : Real.exp (-δ.toReal) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hε0 : 0 < ε := by simp only [ε]; linarith
    have hε1 : ε < 1 := by
      simp only [ε]
      have : 0 < Real.exp (-δ.toReal) := Real.exp_pos _
      linarith
    have h1ε_gt : Real.exp (-δ.toReal) ≤ 1 - ε := by
      simp only [ε]; linarith
    have hneglog_le : -Real.log (1 - ε) ≤ δ.toReal := by
      have hlog : -δ.toReal ≤ Real.log (1 - ε) := by
        rw [← Real.log_exp (-δ.toReal)]
        exact Real.log_le_log (Real.exp_pos _) h1ε_gt
      linarith
    calc D_inf κ₀ ν m
        ≤ InformationTheory.klDiv ν lam + ENNReal.ofReal (-Real.log (1 - ε)) :=
          hbound ε hε0 hε1
      _ ≤ InformationTheory.klDiv ν lam + ENNReal.ofReal δ.toReal :=
          add_le_add_left (ENNReal.ofReal_le_ofReal hneglog_le) _
      _ = InformationTheory.klDiv ν lam + δ := by rw [ENNReal.ofReal_toReal hδ_top]
  · refine le_D_inf fun lam hlam hm => ?_
    rcases hlam with ⟨hprob, h4, hvar, hkurt⟩
    have hσ_pos : 0 < std lam := Real.sqrt_pos.mpr hvar
    have hslice : InSlice κ₀ (mean lam) (std lam) lam :=
      ⟨hprob, h4, rfl, (Real.sq_sqrt hvar.le).symm, hkurt.le⟩
    calc (⨅ (μ : ℝ) (_ : m ≤ μ) (σ : ℝ) (_ : 0 < σ), D_slice κ₀ ν μ σ)
        ≤ D_slice κ₀ ν (mean lam) (std lam) :=
          iInf_le_of_le (mean lam) (iInf_le_of_le hm.le
            (iInf_le_of_le (std lam) (iInf_le _ hσ_pos)))
      _ ≤ InformationTheory.klDiv ν lam := D_slice_le hslice

-- Bundled Lemma 2 statement.
theorem lemma2_mixture_equiv {κ₀ : ℝ} (hκ : 1 < κ₀) :
    (∀ (ν lam eta : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure lam]
        [IsProbabilityMeasure eta] (ε : ℝ), 0 < ε → ε < 1 →
      InformationTheory.klDiv ν (ENNReal.ofReal (1 - ε) • lam + ENNReal.ofReal ε • eta) ≤
        InformationTheory.klDiv ν lam + ENNReal.ofReal (-Real.log (1 - ε))) ∧
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℝ),
      D_inf κ₀ ν m = ⨅ (μ : ℝ) (_ : m ≤ μ) (σ : ℝ) (_ : 0 < σ), D_slice κ₀ ν μ σ) :=
  ⟨fun ν lam eta _ _ _ _ hε0 hε1 => klDiv_convex_mix_le ν lam eta hε0 hε1,
   fun ν _ m => D_inf_eq_iInf_D_slice hκ ν m⟩

-- Pure finite-dimensional geometry in R^4 for Theorem 3 Step 4:
-- Conic Caratheodory, closedness of the 4D moment cone, and strict Euclidean cone separation.

def phi4 (κ₀ z : ℝ) : Fin 4 → ℝ := ![1, z, z ^ 2 - 1, z ^ 4 - κ₀]

def e4 : Fin 4 → ℝ := ![0, 0, 0, 1]

def MomentCone (κ₀ : ℝ) : Set (Fin 4 → ℝ) :=
  { w | ∃ (n : ℕ) (c z : Fin n → ℝ) (s : ℝ),
      (∀ j, 0 ≤ c j) ∧ 0 ≤ s ∧
      w = (∑ j : Fin n, c j • phi4 κ₀ (z j)) + s • e4 }

def dot4 (u v : Fin 4 → ℝ) : ℝ := ∑ i : Fin 4, u i * v i

lemma dot4_symm (u v : Fin 4 → ℝ) : dot4 u v = dot4 v u := by
  unfold dot4
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dot4_add_left (u₁ u₂ v : Fin 4 → ℝ) : dot4 (u₁ + u₂) v = dot4 u₁ v + dot4 u₂ v := by
  simp only [dot4, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot4_add_right (u v₁ v₂ : Fin 4 → ℝ) : dot4 u (v₁ + v₂) = dot4 u v₁ + dot4 u v₂ := by
  simp only [dot4, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot4_sub_right (u v₁ v₂ : Fin 4 → ℝ) : dot4 u (v₁ - v₂) = dot4 u v₁ - dot4 u v₂ := by
  simp only [dot4, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot4_smul_left (t : ℝ) (u v : Fin 4 → ℝ) : dot4 (t • u) v = t * dot4 u v := by
  simp only [dot4, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dot4_smul_right (t : ℝ) (u v : Fin 4 → ℝ) : dot4 u (t • v) = t * dot4 u v := by
  rw [dot4_symm, dot4_smul_left, dot4_symm]

lemma dot4_self_nonneg (u : Fin 4 → ℝ) : 0 ≤ dot4 u u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma dot4_self_pos_of_ne_zero {u : Fin 4 → ℝ} (hu : u ≠ 0) : 0 < dot4 u u := by
  have hex : ∃ i : Fin 4, u i ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hu (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hterm : 0 < u i₀ * u i₀ := mul_self_pos.mpr hi₀
  have hle : u i₀ * u i₀ ≤ dot4 u u :=
    Finset.single_le_sum (f := fun i => u i * u i) (fun i _ => mul_self_nonneg (u i))
      (Finset.mem_univ i₀)
  linarith

lemma zero_mem_MomentCone (κ₀ : ℝ) : (0 : Fin 4 → ℝ) ∈ MomentCone κ₀ :=
  ⟨0, Fin.elim0, Fin.elim0, 0, fun j => j.elim0, le_rfl, by simp⟩

lemma phi4_mem_MomentCone (κ₀ z : ℝ) : phi4 κ₀ z ∈ MomentCone κ₀ :=
  ⟨1, fun _ => 1, fun _ => z, 0, fun _ => zero_le_one, le_rfl, by simp⟩

lemma e4_mem_MomentCone (κ₀ : ℝ) : e4 ∈ MomentCone κ₀ :=
  ⟨0, Fin.elim0, Fin.elim0, 1, fun j => j.elim0, zero_le_one, by simp⟩

lemma smul_mem_MomentCone {κ₀ t : ℝ} (ht : 0 ≤ t) {w : Fin 4 → ℝ} (hw : w ∈ MomentCone κ₀) :
    t • w ∈ MomentCone κ₀ := by
  rcases hw with ⟨n, c, z, s, hc, hs, rfl⟩
  refine ⟨n, fun j => t * c j, z, t * s, fun j => mul_nonneg ht (hc j), mul_nonneg ht hs, ?_⟩
  rw [smul_add, Finset.smul_sum, mul_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul]

lemma add_mem_MomentCone {κ₀ : ℝ} {w₁ w₂ : Fin 4 → ℝ}
    (h₁ : w₁ ∈ MomentCone κ₀) (h₂ : w₂ ∈ MomentCone κ₀) :
    w₁ + w₂ ∈ MomentCone κ₀ := by
  rcases h₁ with ⟨n₁, c₁, z₁, s₁, hc₁, hs₁, rfl⟩
  rcases h₂ with ⟨n₂, c₂, z₂, s₂, hc₂, hs₂, rfl⟩
  refine ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append z₁ z₂, s₁ + s₂, ?_, add_nonneg hs₁ hs₂, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [hc₁ i]
    · simp [hc₂ i]
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, add_smul]
    abel

lemma convex_MomentCone (κ₀ : ℝ) : Convex ℝ (MomentCone κ₀) := by
  intro w₁ h₁ w₂ h₂ a b ha hb _
  exact add_mem_MomentCone (smul_mem_MomentCone ha h₁) (smul_mem_MomentCone hb h₂)

-- Conic Caratheodory in R^4: any finite nonnegative combination reduces to at most 4 terms.

lemma conic_caratheodory_fin4 :
    ∀ (n : ℕ) (c : Fin n → ℝ) (v : Fin n → Fin 4 → ℝ),
      (∀ j, 0 ≤ c j) →
      ∃ (m : ℕ) (_ : m ≤ 4) (c' : Fin m → ℝ) (idx : Fin m → Fin n),
        (∀ j, 0 ≤ c' j) ∧
        (∑ j : Fin n, c j • v j) = ∑ j : Fin m, c' j • v (idx j) := by
  intro n
  induction n with
  | zero =>
    intro c v _
    exact ⟨0, by omega, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  | succ k ih =>
    intro c v hc
    by_cases hk : k + 1 ≤ 4
    · exact ⟨k + 1, hk, c, id, hc, rfl⟩
    · -- First check if any coefficient is 0; if not, use linear dependence in R^4 to make one 0.
      have hdrop : ∀ (c1 : Fin (k + 1) → ℝ), (∀ j, 0 ≤ c1 j) →
          (∑ j : Fin (k + 1), c j • v j) = ∑ j : Fin (k + 1), c1 j • v j →
          (∃ j₀ : Fin (k + 1), c1 j₀ = 0) →
          ∃ (m : ℕ) (_ : m ≤ 4) (c' : Fin m → ℝ) (idx : Fin m → Fin (k + 1)),
            (∀ j, 0 ≤ c' j) ∧
            (∑ j : Fin (k + 1), c j • v j) = ∑ j : Fin m, c' j • v (idx j) := by
        intro c1 hc1 hsum ⟨j₀, hj₀⟩
        have hred : ∑ j : Fin (k + 1), c1 j • v j =
            ∑ i : Fin k, c1 (j₀.succAbove i) • v (j₀.succAbove i) := by
          rw [Fin.sum_univ_succAbove _ j₀, hj₀, zero_smul, zero_add]
        rcases ih (fun i => c1 (j₀.succAbove i)) (fun i => v (j₀.succAbove i))
          (fun i => hc1 _) with ⟨m, hm, c', idx, hc', heq⟩
        exact ⟨m, hm, c', fun j => j₀.succAbove (idx j), hc', by rw [hsum, hred, heq]⟩
      by_cases hzero : ∃ j₀ : Fin (k + 1), c j₀ = 0
      · exact hdrop c hc rfl hzero
      · push_neg at hzero
        have hc_pos : ∀ j, 0 < c j := fun j => lt_of_le_of_ne (hc j) (Ne.symm (hzero j))
        have hnotli : ¬ LinearIndependent ℝ v := by
          intro hli
          have hcard := hli.fintype_card_le_finrank
          simp only [Fintype.card_fin, Module.finrank_fin_fun] at hcard
          omega
        rw [Fintype.not_linearIndependent_iff] at hnotli
        rcases hnotli with ⟨a0, ha0_sum, j_ne, hj_ne⟩
        -- Ensure at least one coordinate of a is strictly positive.
        have hex_pos : ∃ a : Fin (k + 1) → ℝ,
            (∑ j : Fin (k + 1), a j • v j) = 0 ∧ ∃ j : Fin (k + 1), 0 < a j := by
          rcases lt_or_gt_of_ne hj_ne with hlt | hgt
          · refine ⟨fun j => -a0 j, ?_, j_ne, by linarith⟩
            simp only [neg_smul, Finset.sum_neg_distrib, ha0_sum, neg_zero]
          · exact ⟨a0, ha0_sum, j_ne, hgt⟩
        rcases hex_pos with ⟨a, ha_sum, j_pos, hj_pos⟩
        let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun j => 0 < a j)
        have hS_ne : S.Nonempty := ⟨j_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_pos⟩⟩
        rcases S.exists_min_image (fun j => c j / a j) hS_ne with ⟨j₀, hj₀_mem, hj₀_min⟩
        have ha_j₀ : 0 < a j₀ := (Finset.mem_filter.mp hj₀_mem).2
        let t : ℝ := c j₀ / a j₀
        have ht_pos : 0 < t := div_pos (hc_pos j₀) ha_j₀
        let c1 : Fin (k + 1) → ℝ := fun j => c j - t * a j
        have hc1_nonneg : ∀ j, 0 ≤ c1 j := by
          intro j
          by_cases haj : 0 < a j
          · have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩
            have hmin : t ≤ c j / a j := hj₀_min j hj_mem
            have hmul : t * a j ≤ c j := (le_div_iff₀ haj).mp hmin
            show 0 ≤ c j - t * a j
            linarith
          · push_neg at haj
            have hmul : t * a j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le haj
            show 0 ≤ c j - t * a j
            linarith [hc_pos j]
        have hc1_j₀ : c1 j₀ = 0 := by
          simp only [c1, t]
          field_simp [ha_j₀.ne']
          ring
        have hc1_sum : (∑ j : Fin (k + 1), c j • v j) = ∑ j : Fin (k + 1), c1 j • v j := by
          have hsub : (∑ j : Fin (k + 1), c1 j • v j) =
              (∑ j : Fin (k + 1), c j • v j) - t • ∑ j : Fin (k + 1), a j • v j := by
            simp only [c1, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, mul_smul]
          rw [hsub, ha_sum, smul_zero, sub_zero]
        exact hdrop c1 hc1_nonneg hc1_sum ⟨j₀, hc1_j₀⟩

lemma mem_MomentCone_iff_four {κ₀ : ℝ} {w : Fin 4 → ℝ} :
    w ∈ MomentCone κ₀ ↔
      ∃ (c z : Fin 4 → ℝ) (s : ℝ),
        (∀ j, 0 ≤ c j) ∧ 0 ≤ s ∧
        w = (∑ j : Fin 4, c j • phi4 κ₀ (z j)) + s • e4 := by
  constructor
  · rintro ⟨n, c, z, s, hc, hs, rfl⟩
    rcases conic_caratheodory_fin4 n c (fun j => phi4 κ₀ (z j)) hc with
      ⟨m, hm, c', idx, hc', heq⟩
    let c4 : Fin 4 → ℝ := fun j => if h : j.val < m then c' ⟨j.val, h⟩ else 0
    let z4 : Fin 4 → ℝ := fun j => if h : j.val < m then z (idx ⟨j.val, h⟩) else 0
    refine ⟨c4, z4, s, ?_, hs, ?_⟩
    · intro j
      dsimp only [c4]
      split_ifs with h
      · exact hc' ⟨j.val, h⟩
      · exact le_rfl
    · congr 1
      rw [heq]
      symm
      calc ∑ j : Fin 4, c4 j • phi4 κ₀ (z4 j)
          = ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j.val < m),
              c4 j • phi4 κ₀ (z4 j) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
            have hlt : ¬ j.val < m := by simpa using hnot
            simp [c4, hlt]
        _ = ∑ i : Fin m, c' i • phi4 κ₀ (z (idx i)) := by
            refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun j₁ _ j₂ _ heq' => Fin.ext (by simpa using congrArg Fin.val heq'))
              (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
              (fun j hj => by
                have hlt : j.val < m := (Finset.mem_filter.mp hj).2
                simp [c4, z4, hlt])
  · rintro ⟨c, z, s, hc, hs, hw⟩
    exact ⟨4, c, z, s, hc, hs, hw⟩

-- Closedness of MomentCone(κ₀) in R^4 via compactification u = z / (1 + |z|) ∈ [-1, 1].

lemma compactify_real_inv (z : ℝ) :
    let u := z / (1 + |z|)
    u ∈ Icc (-1 : ℝ) 1 ∧ 1 - |u| = 1 / (1 + |z|) ∧ z = u / (1 - |u|) := by
  intro u
  have hden : 0 < 1 + |z| := by positivity
  have habsu : |u| = |z| / (1 + |z|) := by
    simp only [u, abs_div, abs_of_pos hden]
  have h1mu : 1 - |u| = 1 / (1 + |z|) := by
    rw [habsu]
    field_simp [hden.ne']
    ring
  have habs_le : |u| ≤ 1 := by
    have : 0 < 1 / (1 + |z|) := one_div_pos.mpr hden
    linarith
  have hz : z = u / (1 - |u|) := by
    rw [h1mu]
    simp only [u]
    field_simp [hden.ne']
  exact ⟨abs_le.mp habs_le, h1mu, hz⟩

lemma isClosed_MomentCone {κ₀ : ℝ} (hκ : 1 < κ₀) : IsClosed (MomentCone κ₀) := by
  rw [← isSeqClosed_iff_isClosed]
  intro w_seq w hw_mem hw_lim
  have hchoose : ∀ n : ℕ, ∃ (c z : Fin 4 → ℝ) (s : ℝ),
      (∀ j, 0 ≤ c j) ∧ 0 ≤ s ∧
      w_seq n = (∑ j : Fin 4, c j • phi4 κ₀ (z j)) + s • e4 :=
    fun n => mem_MomentCone_iff_four.mp (hw_mem n)
  choose c z s hc hs hw_eq using hchoose
  -- Coordinates 0 and 3 bound c, s, and c * z^4 uniformly.
  have h0_lim : Tendsto (fun n => w_seq n 0) atTop (nhds (w 0)) :=
    (continuous_apply 0).continuousAt.tendsto.comp hw_lim
  have h3_lim : Tendsto (fun n => w_seq n 3 + κ₀ * w_seq n 0) atTop (nhds (w 3 + κ₀ * w 0)) :=
    ((continuous_apply 3).continuousAt.tendsto.comp hw_lim).add (tendsto_const_nhds.mul h0_lim)
  have h0_eq : ∀ n, ∑ j : Fin 4, c n j = w_seq n 0 := by
    intro n
    rw [hw_eq n]
    simp [phi4, e4]
  have h3_eq : ∀ n, (∑ j : Fin 4, c n j * (z n j) ^ 4) + s n = w_seq n 3 + κ₀ * w_seq n 0 := by
    intro n
    rw [hw_eq n]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phi4, e4,
      Matrix.cons_val_zero, Matrix.cons_val, mul_one, mul_zero, add_zero]
    have hsum : ∑ j : Fin 4, c n j * (z n j ^ 4 - κ₀) =
        (∑ j : Fin 4, c n j * z n j ^ 4) - κ₀ * (∑ j : Fin 4, c n j) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    linarith
  have h0_bdd : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ n, w_seq n 0 ≤ M0 := by
    rcases (h0_lim.isBoundedUnder_le) with ⟨M, hM⟩
    rw [Filter.eventually_map, Filter.eventually_atTop] at hM
    rcases hM with ⟨N, hN⟩
    let M0 := max 0 (max M ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun n => w_seq n 0)))
    refine ⟨M0, le_max_left _ _, fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact le_trans (hN n hn) (le_trans (le_max_left _ _) (le_max_right _ _))
    · push_neg at hn
      have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.le_sup' (fun m => w_seq m 0) hmem)
        (le_trans (le_max_right _ _) (le_max_right _ _))
  have h3_bdd : ∃ M3 : ℝ, 0 ≤ M3 ∧ ∀ n, w_seq n 3 + κ₀ * w_seq n 0 ≤ M3 := by
    rcases (h3_lim.isBoundedUnder_le) with ⟨M, hM⟩
    rw [Filter.eventually_map, Filter.eventually_atTop] at hM
    rcases hM with ⟨N, hN⟩
    let M3 := max 0 (max M ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun n => w_seq n 3 + κ₀ * w_seq n 0)))
    refine ⟨M3, le_max_left _ _, fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact le_trans (hN n hn) (le_trans (le_max_left _ _) (le_max_right _ _))
    · push_neg at hn
      have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.le_sup' (fun m => w_seq m 3 + κ₀ * w_seq m 0) hmem)
        (le_trans (le_max_right _ _) (le_max_right _ _))
  rcases h0_bdd with ⟨M0, hM0, h0_le⟩
  rcases h3_bdd with ⟨M3, hM3, h3_le⟩
  -- Pack (s n, c n, c n * z n ^ 4, u n) into a single compact product in R × R^4 × R^4 × R^4.
  let u : ℕ → Fin 4 → ℝ := fun n j => z n j / (1 + |z n j|)
  let cz4 : ℕ → Fin 4 → ℝ := fun n j => c n j * (z n j) ^ 4
  let tuple : ℕ → ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
    fun n => (s n, c n, cz4 n, u n)
  let Kbox : Set (ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
    Icc 0 M3 ×ˢ (Set.univ.pi fun _ : Fin 4 => Icc 0 M0) ×ˢ
      (Set.univ.pi fun _ : Fin 4 => Icc 0 M3) ×ˢ (Set.univ.pi fun _ : Fin 4 => Icc (-1 : ℝ) 1)
  have hKbox_compact : IsCompact Kbox :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)))
  have htuple_mem : ∀ n, tuple n ∈ Kbox := by
    intro n
    refine ⟨⟨hs n, ?_⟩, fun j _ => ⟨hc n j, ?_⟩, fun j _ => ⟨mul_nonneg (hc n j) (by positivity), ?_⟩,
      fun j _ => (compactify_real_inv (z n j)).1⟩
    · have hsum_nn : 0 ≤ ∑ j : Fin 4, c n j * (z n j) ^ 4 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hc n j) (by positivity)
      linarith [h3_eq n, h3_le n]
    · have hle : c n j ≤ ∑ i : Fin 4, c n i :=
        Finset.single_le_sum (fun i _ => hc n i) (Finset.mem_univ j)
      linarith [h0_eq n, h0_le n]
    · have hle : c n j * (z n j) ^ 4 ≤ ∑ i : Fin 4, c n i * (z n i) ^ 4 :=
        Finset.single_le_sum (f := fun i => c n i * (z n i) ^ 4)
          (fun i _ => mul_nonneg (hc n i) (by positivity)) (Finset.mem_univ j)
      linarith [h3_eq n, h3_le n, hs n]
  rcases hKbox_compact.tendsto_subseq htuple_mem with ⟨⟨s_lim, c_lim, st_lim, u_lim⟩, hlim_mem, φ, hφ_mono, hφ_lim⟩
  have hs_lim : Tendsto (fun k => s (φ k)) atTop (nhds s_lim) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hc_lim : ∀ j : Fin 4, Tendsto (fun k => c (φ k) j) atTop (nhds (c_lim j)) := fun j =>
    ((continuous_apply j).comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp hφ_lim
  have hst_lim : ∀ j : Fin 4, Tendsto (fun k => cz4 (φ k) j) atTop (nhds (st_lim j)) := fun j =>
    ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp hφ_lim
  have hu_lim : ∀ j : Fin 4, Tendsto (fun k => u (φ k) j) atTop (nhds (u_lim j)) := fun j =>
    ((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp hφ_lim
  -- Determine the limit of each summand c (φ k) j • phi4 κ₀ (z (φ k) j).
  have hterm_lim : ∀ j : Fin 4,
      ∃ (cj zj sj : ℝ), 0 ≤ cj ∧ 0 ≤ sj ∧
        Tendsto (fun k => c (φ k) j • phi4 κ₀ (z (φ k) j)) atTop
          (nhds (cj • phi4 κ₀ zj + sj • e4)) := by
    intro j
    have hu_le1 : |u_lim j| ≤ 1 := abs_le.mpr (hlim_mem.2.2.2 j (Set.mem_univ j))
    have hc_nn : 0 ≤ c_lim j := (hlim_mem.2.1 j (Set.mem_univ j)).1
    have hst_nn : 0 ≤ st_lim j := (hlim_mem.2.2.1 j (Set.mem_univ j)).1
    by_cases hlt : |u_lim j| < 1
    · -- Finite limit z_lim = u_lim j / (1 - |u_lim j|).
      let zj : ℝ := u_lim j / (1 - |u_lim j|)
      have hden_pos : 0 < 1 - |u_lim j| := by linarith
      have hz_lim : Tendsto (fun k => z (φ k) j) atTop (nhds zj) := by
        have heq : (fun k => z (φ k) j) = fun k => u (φ k) j / (1 - |u (φ k) j|) := by
          ext k; exact (compactify_real_inv (z (φ k) j)).2.2
        rw [heq]
        exact (hu_lim j).div (tendsto_const_nhds.sub (continuous_abs.continuousAt.tendsto.comp (hu_lim j)))
          hden_pos.ne'
      have hphi_cont : Continuous (phi4 κ₀) := by
        rw [continuous_pi_iff]
        intro i
        fin_cases i <;> simp [phi4] <;> fun_prop
      refine ⟨c_lim j, zj, 0, hc_nn, le_rfl, ?_⟩
      simpa using (hc_lim j).smul (hphi_cont.continuousAt.tendsto.comp hz_lim)
    · -- Divergent case |u_lim j| = 1, so |z (φ k) j| → ∞ and summand → st_lim j • e4.
      have heq1 : |u_lim j| = 1 := le_antisymm hu_le1 (not_lt.mp hlt)
      have h1mu_lim : Tendsto (fun k => 1 - |u (φ k) j|) atTop (nhds 0) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).sub
          (continuous_abs.continuousAt.tendsto.comp (hu_lim j))
        simpa [heq1] using this
      have hinv_abs_lim : Tendsto (fun k => (1 + |z (φ k) j|)⁻¹) atTop (nhds 0) := by
        have heq : (fun k => (1 + |z (φ k) j|)⁻¹) = fun k => 1 - |u (φ k) j| := by
          ext k; rw [(compactify_real_inv (z (φ k) j)).2.1, one_div]
        rwa [heq]
      have hz_inv_lim : Tendsto (fun k => (z (φ k) j)⁻¹) atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hev := (Metric.tendsto_atTop.mp hinv_abs_lim) (min (1 / 2) (ε / 2)) (by positivity)
        rcases hev with ⟨N, hN⟩
        refine ⟨N, fun k hk => ?_⟩
        have hsmall := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hsmall
        have hhalf : (1 + |z (φ k) j|)⁻¹ < 1 / 2 := lt_of_lt_of_le hsmall (min_le_left _ _)
        have hge1 : 1 < |z (φ k) j| := by
          have hden : 0 < 1 + |z (φ k) j| := by positivity
          have hhalf' : (1 + |z (φ k) j|)⁻¹ < (2 : ℝ)⁻¹ := by simpa [one_div] using hhalf
          have : (2 : ℝ) < 1 + |z (φ k) j| :=
            (inv_lt_inv₀ hden (by norm_num : (0 : ℝ) < 2)).mp hhalf'
          linarith
        have hz_ne : z (φ k) j ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hge1; linarith
        have hle_inv : |(z (φ k) j)⁻¹| ≤ 2 * (1 + |z (φ k) j|)⁻¹ := by
          rw [abs_inv]
          have hden : 0 < 1 + |z (φ k) j| := by positivity
          have habs_pos : 0 < |z (φ k) j| := by linarith
          rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ habs_pos hden]
          linarith
        rw [Real.dist_eq, sub_zero]
        have hsmall2 : (1 + |z (φ k) j|)⁻¹ < ε / 2 := lt_of_lt_of_le hsmall (min_le_right _ _)
        linarith
      -- Eventually z (φ k) j ≠ 0, so c = (c z^4) * z⁻¹^4, c z = (c z^4) * z⁻¹^3, etc.
      have hz_ne_ev : ∀ᶠ k in atTop, z (φ k) j ≠ 0 := by
        have hev := hinv_abs_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
        filter_upwards [hev] with k hk
        intro h0
        simp [h0] at hk
        linarith
      have hc0_lim : Tendsto (fun k => c (φ k) j) atTop (nhds 0) := by
        have hprod : Tendsto (fun k => cz4 (φ k) j * ((z (φ k) j)⁻¹) ^ 4) atTop (nhds 0) := by
          simpa using (hst_lim j).mul (hz_inv_lim.pow 4)
        refine hprod.congr' ?_
        filter_upwards [hz_ne_ev] with k hk
        simp only [cz4]
        field_simp [hk]
      have hcz_lim : Tendsto (fun k => c (φ k) j * z (φ k) j) atTop (nhds 0) := by
        have hprod : Tendsto (fun k => cz4 (φ k) j * ((z (φ k) j)⁻¹) ^ 3) atTop (nhds 0) := by
          simpa using (hst_lim j).mul (hz_inv_lim.pow 3)
        refine hprod.congr' ?_
        filter_upwards [hz_ne_ev] with k hk
        simp only [cz4]
        field_simp [hk]
      have hcz2_lim : Tendsto (fun k => c (φ k) j * ((z (φ k) j) ^ 2 - 1)) atTop (nhds 0) := by
        have hprod : Tendsto (fun k => cz4 (φ k) j * ((z (φ k) j)⁻¹) ^ 2 - c (φ k) j) atTop (nhds 0) := by
          simpa using ((hst_lim j).mul (hz_inv_lim.pow 2)).sub hc0_lim
        refine hprod.congr' ?_
        filter_upwards [hz_ne_ev] with k hk
        simp only [cz4]
        field_simp [hk]
      have hcz4_lim : Tendsto (fun k => c (φ k) j * ((z (φ k) j) ^ 4 - κ₀)) atTop (nhds (st_lim j)) := by
        have hprod : Tendsto (fun k => cz4 (φ k) j - κ₀ * c (φ k) j) atTop (nhds (st_lim j)) := by
          simpa using (hst_lim j).sub (tendsto_const_nhds.mul hc0_lim)
        refine hprod.congr' ?_
        filter_upwards with k
        simp only [cz4]
        ring
      refine ⟨0, 0, st_lim j, le_rfl, hst_nn, ?_⟩
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simpa [phi4, e4] using hc0_lim
      · simpa [phi4, e4] using hcz_lim
      · simpa [phi4, e4] using hcz2_lim
      · simpa [phi4, e4] using hcz4_lim
  choose cj zj sj hcj hsj hterm using hterm_lim
  have hsum_lim : Tendsto (fun k => w_seq (φ k)) atTop
      (nhds ((∑ j : Fin 4, (cj j • phi4 κ₀ (zj j) + sj j • e4)) + s_lim • e4)) := by
    have heq : (fun k => w_seq (φ k)) =
        fun k => (∑ j : Fin 4, c (φ k) j • phi4 κ₀ (z (φ k) j)) + s (φ k) • e4 :=
      funext fun k => hw_eq (φ k)
    rw [heq]
    exact (tendsto_finset_sum Finset.univ fun j _ => hterm j).add (hs_lim.smul tendsto_const_nhds)
  have hw_sub : Tendsto (fun k => w_seq (φ k)) atTop (nhds w) :=
    hw_lim.comp hφ_mono.tendsto_atTop
  have hw_eq_lim : w = (∑ j : Fin 4, cj j • phi4 κ₀ (zj j)) + (s_lim + ∑ j : Fin 4, sj j) • e4 := by
    have huniq := tendsto_nhds_unique hw_sub hsum_lim
    rw [huniq, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [add_smul]
    abel
  have hs_lim_nn : 0 ≤ s_lim := hlim_mem.1.1
  have hs_tot_nn : 0 ≤ s_lim + ∑ j : Fin 4, sj j :=
    add_nonneg hs_lim_nn (Finset.sum_nonneg fun j _ => hsj j)
  have _ := hκ
  exact mem_MomentCone_iff_four.mpr ⟨cj, zj, s_lim + ∑ j : Fin 4, sj j, hcj, hs_tot_nn, hw_eq_lim⟩

-- Strict Euclidean projection separation for closed convex cones in R^4.

lemma cone_strict_separation_fin4 {K : Set (Fin 4 → ℝ)}
    (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (hzero : (0 : Fin 4 → ℝ) ∈ K)
    (hcone : ∀ {t : ℝ}, 0 ≤ t → ∀ {w : Fin 4 → ℝ}, w ∈ K → t • w ∈ K)
    {v₀ : Fin 4 → ℝ} (hv₀ : v₀ ∉ K) :
    ∃ u : Fin 4 → ℝ, dot4 u v₀ < 0 ∧ ∀ w ∈ K, 0 ≤ dot4 u w := by
  let R : ℝ := Real.sqrt (dot4 v₀ v₀)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  let B : Set (Fin 4 → ℝ) := K ∩ Set.univ.pi (fun i : Fin 4 => Icc (v₀ i - R) (v₀ i + R))
  have hbox_compact : IsCompact (Set.univ.pi (fun i : Fin 4 => Icc (v₀ i - R) (v₀ i + R))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hB_compact : IsCompact B := hbox_compact.inter_left hclosed
  have h0_mem_B : (0 : Fin 4 → ℝ) ∈ B := by
    refine ⟨hzero, fun i _ => ?_⟩
    have hsq : (v₀ i) ^ 2 ≤ dot4 v₀ v₀ := by
      have hterm : v₀ i * v₀ i ≤ dot4 v₀ v₀ :=
        Finset.single_le_sum (f := fun j => v₀ j * v₀ j) (fun j _ => mul_self_nonneg (v₀ j))
          (Finset.mem_univ i)
      linarith [sq (v₀ i)]
    have habs : |v₀ i| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hle := abs_le.mp habs
    exact ⟨by simp; linarith, by simp; linarith⟩
  have hdist_cont : Continuous (fun w : Fin 4 → ℝ => dot4 (w - v₀) (w - v₀)) := by
    unfold dot4
    refine continuous_finset_sum Finset.univ fun i _ => ?_
    have hi : Continuous (fun w : Fin 4 → ℝ => w i - v₀ i) := (continuous_apply i).sub continuous_const
    exact hi.mul hi
  rcases hB_compact.exists_isMinOn ⟨0, h0_mem_B⟩ hdist_cont.continuousOn with ⟨w₀, hw₀_B, hw₀_min⟩
  have hw₀_K : w₀ ∈ K := hw₀_B.1
  -- Show w₀ minimizes dot4 (w - v₀) (w - v₀) over ALL w ∈ K.
  have hw₀_global : ∀ w ∈ K, dot4 (w₀ - v₀) (w₀ - v₀) ≤ dot4 (w - v₀) (w - v₀) := by
    intro w hw
    by_cases hB : w ∈ B
    · exact hw₀_min hB
    · have hle0 : dot4 (w₀ - v₀) (w₀ - v₀) ≤ dot4 (0 - v₀) (0 - v₀) := hw₀_min h0_mem_B
      have h0eq : dot4 (0 - v₀) (0 - v₀) = dot4 v₀ v₀ := by
        unfold dot4
        refine Finset.sum_congr rfl fun i _ => by simp
      have hex_gt : ∃ i : Fin 4, R < |w i - v₀ i| := by
        by_contra hall
        push_neg at hall
        apply hB
        refine ⟨hw, fun i _ => ?_⟩
        have hle := abs_le.mp (hall i)
        exact ⟨by linarith, by linarith⟩
      rcases hex_gt with ⟨i₀, hi₀⟩
      have hsq_gt : dot4 v₀ v₀ < (w i₀ - v₀ i₀) ^ 2 := by
        have h1 : R ^ 2 < |w i₀ - v₀ i₀| ^ 2 :=
          sq_lt_sq' (by linarith [abs_nonneg (w i₀ - v₀ i₀)]) hi₀
        rw [Real.sq_sqrt (dot4_self_nonneg v₀), sq_abs] at h1
        exact h1
      have hterm_le : (w i₀ - v₀ i₀) ^ 2 ≤ dot4 (w - v₀) (w - v₀) := by
        have hterm := Finset.single_le_sum (f := fun i => (w i - v₀ i) * (w i - v₀ i))
          (fun i _ => mul_self_nonneg _) (Finset.mem_univ i₀)
        simpa [dot4, sq] using hterm
      linarith
  let u : Fin 4 → ℝ := w₀ - v₀
  have hu_ne : u ≠ 0 := by
    intro h0
    have heq : w₀ = v₀ := sub_eq_zero.mp h0
    exact hv₀ (heq ▸ hw₀_K)
  have hu_pos : 0 < dot4 u u := dot4_self_pos_of_ne_zero hu_ne
  -- First-order optimality: for all w ∈ K, 0 ≤ dot4 u (w - w₀).
  have hfo : ∀ w ∈ K, 0 ≤ dot4 u (w - w₀) := by
    intro w hw
    by_contra hneg
    push_neg at hneg
    let d : Fin 4 → ℝ := w - w₀
    have hd_nn : 0 ≤ dot4 d d := dot4_self_nonneg d
    -- Choose t ∈ (0, 1] small enough that 2 * dot4 u d + t * dot4 d d < 0.
    let t : ℝ := min 1 (-dot4 u d / (dot4 d d + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have hcomb_mem : (1 - t) • w₀ + t • w ∈ K :=
      hconv hw₀_K hw (by linarith) ht_pos.le (by ring)
    have hcomb_eq : ((1 - t) • w₀ + t • w) - v₀ = u + t • d := by
      ext i
      simp only [u, d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hmin_t := hw₀_global _ hcomb_mem
    rw [hcomb_eq] at hmin_t
    have hexpand : dot4 (u + t • d) (u + t • d) =
        dot4 u u + 2 * t * dot4 u d + t ^ 2 * dot4 d d := by
      rw [dot4_add_left, dot4_add_right, dot4_add_right, dot4_smul_left, dot4_smul_right,
        dot4_smul_left, dot4_smul_right, dot4_symm d u]
      ring
    rw [hexpand] at hmin_t
    have ht_le : t ≤ -dot4 u d / (dot4 d d + 1) := min_le_right _ _
    have ht_mul : t * (dot4 d d + 1) ≤ -dot4 u d := (le_div_iff₀ (by linarith)).mp ht_le
    have hlt_zero : 2 * dot4 u d + t * dot4 d d < 0 := by nlinarith
    have hneg_prod : t * (2 * dot4 u d + t * dot4 d d) < 0 :=
      mul_neg_of_pos_of_neg ht_pos hlt_zero
    nlinarith
  -- Conicity gives dot4 u w₀ = 0.
  have huw₀_le : dot4 u w₀ ≤ 0 := by
    have h0 := hfo 0 hzero
    have heq : (0 : Fin 4 → ℝ) - w₀ = (-1 : ℝ) • w₀ := by ext i; simp
    rw [heq, dot4_smul_right] at h0
    linarith
  have huw₀_ge : 0 ≤ dot4 u w₀ := by
    have h2 := hfo ((2 : ℝ) • w₀) (hcone (by norm_num) hw₀_K)
    have heq : (2 : ℝ) • w₀ - w₀ = w₀ := by ext i; simp; ring
    rwa [heq] at h2
  have huw₀_eq : dot4 u w₀ = 0 := le_antisymm huw₀_le huw₀_ge
  refine ⟨u, ?_, fun w hw => ?_⟩
  · have hv₀_eq : v₀ = w₀ - u := by ext i; simp [u]
    rw [hv₀_eq, dot4_sub_right, huw₀_eq, zero_sub]
    linarith
  · have h := hfo w hw
    rw [dot4_sub_right, huw₀_eq, sub_zero] at h
    exact h

-- Theorem 3: Strong duality on fixed location-scale slices.

open Classical in
noncomputable def dualObj (κ₀ μ σ : ℝ) (ν : Measure ℝ) (θ : Fin 3 → ℝ) : EReal :=
  if (∀ᵐ x ∂ν, 0 < W_loc κ₀ μ σ x θ) ∧ Integrable (fun x => Real.log (W_loc κ₀ μ σ x θ)) ν
  then ((∫ x, Real.log (W_loc κ₀ μ σ x θ) ∂ν : ℝ) : EReal)
  else ⊥

noncomputable def U_bound (κ₀ z : ℝ) : ℝ :=
  Real.log (4 * κ₀ / (κ₀ - 1)) + Real.log (1 + z ^ 4)

noncomputable def negGap (κ₀ : ℝ) (θ : Fin 3 → ℝ) (z : ℝ) : ℝ≥0∞ :=
  if 0 < W κ₀ z θ then ENNReal.ofReal (U_bound κ₀ z - Real.log (W κ₀ z θ)) else ⊤

lemma W_loc_std (κ₀ z : ℝ) (θ : Fin 3 → ℝ) : W_loc κ₀ 0 1 z θ = W κ₀ z θ := by
  simp [W_loc]

lemma dualObj_standardize {κ₀ μ σ : ℝ} (hσ : 0 < σ) (ν : Measure ℝ) (θ : Fin 3 → ℝ) :
    dualObj κ₀ μ σ ν θ = dualObj κ₀ 0 1 (ν.map (affineMap μ σ)) θ := by
  have hm : Measurable (affineMap μ σ) := by unfold affineMap; fun_prop
  have hcomp : ∀ x, W_loc κ₀ 0 1 (affineMap μ σ x) θ = W_loc κ₀ μ σ x θ := by
    intro x; simp [W_loc, affineMap]
  have hae_iff : (∀ᵐ z ∂(ν.map (affineMap μ σ)), 0 < W_loc κ₀ 0 1 z θ) ↔
      (∀ᵐ x ∂ν, 0 < W_loc κ₀ μ σ x θ) := by
    rw [ae_map_iff hm.aemeasurable (measurableSet_lt measurable_const (by unfold W_loc W; fun_prop))]
    simp [hcomp]
  have hint_iff : Integrable (fun z => Real.log (W_loc κ₀ 0 1 z θ)) (ν.map (affineMap μ σ)) ↔
      Integrable (fun x => Real.log (W_loc κ₀ μ σ x θ)) ν := by
    have hmeas : Measurable (fun z => Real.log (W_loc κ₀ 0 1 z θ)) :=
      Real.measurable_log.comp (by unfold W_loc W; fun_prop)
    rw [integrable_map_measure hmeas.aestronglyMeasurable hm.aemeasurable]
    simp only [Function.comp_def, hcomp]
  have hint_eq : ∫ z, Real.log (W_loc κ₀ 0 1 z θ) ∂(ν.map (affineMap μ σ)) =
      ∫ x, Real.log (W_loc κ₀ μ σ x θ) ∂ν := by
    have hmeas : Measurable (fun z => Real.log (W_loc κ₀ 0 1 z θ)) :=
      Real.measurable_log.comp (by unfold W_loc W; fun_prop)
    rw [integral_map hm.aemeasurable hmeas.aestronglyMeasurable]
    simp [hcomp]
  have _ := hσ
  unfold dualObj
  rw [hae_iff, hint_iff, hint_eq]

lemma log_W_le_U_bound {κ₀ : ℝ} (hκ : 1 < κ₀) {θ : Fin 3 → ℝ} (hθ : θ ∈ Theta κ₀)
    {z : ℝ} (hpos : 0 < W κ₀ z θ) :
    Real.log (W κ₀ z θ) ≤ U_bound κ₀ z := by
  have hup := (W_upper_bound hκ hθ z).2
  have hc_pos : 0 < 4 * κ₀ / (κ₀ - 1) := div_pos (by linarith) (by linarith)
  have hz_pos : 0 < 1 + z ^ 4 := by positivity
  unfold U_bound
  rw [← Real.log_mul hc_pos.ne' hz_pos.ne']
  exact Real.log_le_log hpos hup

lemma measurable_negGap (κ₀ : ℝ) (θ : Fin 3 → ℝ) : Measurable (negGap κ₀ θ) := by
  unfold negGap U_bound
  refine Measurable.ite (measurableSet_lt measurable_const (by unfold W; fun_prop)) ?_ measurable_const
  exact ENNReal.measurable_ofReal.comp
    ((measurable_const.add (Real.measurable_log.comp (by fun_prop))).sub
      (Real.measurable_log.comp (by unfold W; fun_prop)))

lemma integrable_U_bound {κ₀ : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlog : Integrable (fun z : ℝ => Real.log (1 + z ^ 4)) ν) :
    Integrable (U_bound κ₀) ν :=
  (integrable_const _).add hlog

-- Step 1: Weak duality on the canonical slice (0, 1).

lemma integral_W_le_one_of_inSlice {κ₀ : ℝ} {lam : Measure ℝ}
    (hlam : InSlice κ₀ 0 1 lam) {θ : Fin 3 → ℝ} (hθ : θ ∈ Theta κ₀) :
    Integrable (fun z => W κ₀ z θ) lam ∧ ∫ z, W κ₀ z θ ∂lam ≤ 1 := by
  rcases hlam with ⟨hprob, h4, hmean, hvar, hkurt⟩
  haveI : IsProbabilityMeasure lam := hprob
  have h1 := integrable_id_of_pow_four h4
  have h2 := integrable_sq_of_pow_four h4
  have hW_int : Integrable (fun z => W κ₀ z θ) lam := by
    unfold W
    exact (((integrable_const (1 : ℝ)).add (h1.const_mul _)).add
      ((h2.sub (integrable_const _)).const_mul _)).add
      ((h4.sub (integrable_const _)).const_mul _)
  refine ⟨hW_int, ?_⟩
  have hz_mean : ∫ z, z ∂lam = 0 := hmean
  have hz2_mean : ∫ z, z ^ 2 ∂lam = 1 := by
    have hvar' : ∫ z, (z - 0) ^ 2 ∂lam = 1 ^ 2 := by rw [← hmean]; exact hvar
    simpa using hvar'
  have hz4_le : ∫ z, z ^ 4 ∂lam ≤ κ₀ := by
    unfold kurtosis at hkurt
    rw [hvar] at hkurt
    simp only [one_pow, div_one] at hkurt
    have hf4 : ∫ z, (z - 0) ^ 4 ∂lam ≤ κ₀ := by rw [← hmean]; exact hkurt
    simpa using hf4
  have ha : Integrable (fun z : ℝ => 1 + θ 0 * z) lam := (integrable_const _).add (h1.const_mul _)
  have hb : Integrable (fun z : ℝ => θ 1 * (z ^ 2 - 1)) lam :=
    (h2.sub (integrable_const _)).const_mul _
  have hc : Integrable (fun z : ℝ => θ 2 * (z ^ 4 - κ₀)) lam :=
    (h4.sub (integrable_const _)).const_mul _
  have hab : Integrable (fun z : ℝ => 1 + θ 0 * z + θ 1 * (z ^ 2 - 1)) lam := ha.add hb
  unfold W
  rw [integral_add hab hc, integral_add ha hb, integral_add (integrable_const _) (h1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub h2 (integrable_const _), integral_sub h4 (integrable_const _),
    integral_const, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hz_mean, hz2_mean]
  nlinarith [hθ.1]

lemma weak_duality_std {κ₀ : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {θ : Fin 3 → ℝ} (hθ : θ ∈ Theta κ₀) :
    dualObj κ₀ 0 1 ν θ ≤ (D_slice κ₀ ν 0 1 : EReal) := by
  unfold dualObj
  split_ifs with hcond
  · rcases hcond with ⟨hpos, hint⟩
    have hpos' : ∀ᵐ z ∂ν, 0 < W κ₀ z θ := by simpa [W_loc_std] using hpos
    have hint' : Integrable (fun z => Real.log (W κ₀ z θ)) ν := by simpa [W_loc_std] using hint
    have heq_int : ∫ z, Real.log (W_loc κ₀ 0 1 z θ) ∂ν = ∫ z, Real.log (W κ₀ z θ) ∂ν := by
      simp [W_loc_std]
    rw [heq_int]
    have hle_enn : ENNReal.ofReal (∫ z, Real.log (W κ₀ z θ) ∂ν) ≤ D_slice κ₀ ν 0 1 := by
      refine le_D_slice fun lam hlam => ?_
      haveI : IsProbabilityMeasure lam := hlam.1
      by_cases htop : InformationTheory.klDiv ν lam = ⊤
      · rw [htop]; exact le_top
      rw [← ne_eq, InformationTheory.klDiv_ne_top_iff] at htop
      rcases htop with ⟨hac, hllr_int⟩
      let f := ν.rnDeriv lam
      have hf_meas : Measurable f := Measure.measurable_rnDeriv ν lam
      have hwd : lam.withDensity f = ν := Measure.withDensity_rnDeriv_eq ν lam hac
      have hf_pos_ν : ∀ᵐ z ∂ν, 0 < f z := by
        have hm0 : MeasurableSet { z | f z = 0 } := hf_meas (measurableSet_singleton 0)
        have h0 : ν { z | f z = 0 } = 0 := by
          rw [← hwd, withDensity_apply _ hm0, setLIntegral_congr_fun hm0 fun _ hz => hz]
          simp
        have hne : ∀ᵐ z ∂ν, f z ≠ 0 := by rw [ae_iff]; simpa using h0
        filter_upwards [hne] with z hz; exact pos_iff_ne_zero.mpr hz
      have hf_lt_top_ν : ∀ᵐ z ∂ν, f z < ⊤ := hac.ae_le (Measure.rnDeriv_lt_top ν lam)
      let ratio : ℝ → ℝ := fun z => W κ₀ z θ / (f z).toReal
      have hratio_meas : Measurable ratio :=
        (by unfold W; fun_prop : Measurable (fun z => W κ₀ z θ)).div hf_meas.ennreal_toReal
      have hW_int_le := integral_W_le_one_of_inSlice hlam hθ
      have hratio_lint : ∫⁻ z, ENNReal.ofReal (ratio z) ∂ν ≤ 1 := by
        calc ∫⁻ z, ENNReal.ofReal (ratio z) ∂ν
            = ∫⁻ z, ENNReal.ofReal (ratio z) ∂(lam.withDensity f) := by rw [hwd]
          _ = ∫⁻ z, f z * ENNReal.ofReal (ratio z) ∂lam :=
              lintegral_withDensity_eq_lintegral_mul _ hf_meas
                (ENNReal.measurable_ofReal.comp hratio_meas)
          _ ≤ ∫⁻ z, ENNReal.ofReal (W κ₀ z θ) ∂lam := by
              refine lintegral_mono_ae ?_
              filter_upwards [Measure.rnDeriv_lt_top ν lam] with z hlt
              by_cases h0 : f z = 0
              · simp [h0]
              · have htoReal : 0 < (f z).toReal := ENNReal.toReal_pos h0 hlt.ne
                have hfx : f z = ENNReal.ofReal (f z).toReal := (ENNReal.ofReal_toReal hlt.ne).symm
                rw [hfx, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
                simp only [ratio, mul_div_cancel₀ _ htoReal.ne']
                exact le_rfl
          _ = ENNReal.ofReal (∫ z, W κ₀ z θ ∂lam) :=
              (ofReal_integral_eq_lintegral_ofReal hW_int_le.1 (ae_of_all _ fun z => hθ.2 z)).symm
          _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hW_int_le.2
          _ = 1 := ENNReal.ofReal_one
      have hratio_int : Integrable ratio ν :=
        (lintegral_ofReal_ne_top_iff_integrable hratio_meas.aestronglyMeasurable
          (ae_of_all _ fun z => div_nonneg (hθ.2 z) ENNReal.toReal_nonneg)).mp
          (lt_of_le_of_lt hratio_lint ENNReal.one_lt_top).ne
      have hratio_int_le : ∫ z, ratio z ∂ν ≤ 1 := by
        have h1 : ENNReal.ofReal (∫ z, ratio z ∂ν) ≤ ENNReal.ofReal 1 := by
          rw [ofReal_integral_eq_lintegral_ofReal hratio_int
            (ae_of_all _ fun z => div_nonneg (hθ.2 z) ENNReal.toReal_nonneg), ENNReal.ofReal_one]
          exact hratio_lint
        exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h1
      have hpt : ∀ᵐ z ∂ν, Real.log (W κ₀ z θ) - llr ν lam z ≤ ratio z - 1 := by
        filter_upwards [hpos', hf_pos_ν, hf_lt_top_ν] with z hWpos hfpos hflt
        have htoReal : 0 < (f z).toReal := ENNReal.toReal_pos hfpos.ne' hflt.ne
        have hr_pos : 0 < ratio z := div_pos hWpos htoReal
        have hlog := Real.log_le_sub_one_of_pos hr_pos
        simp only [ratio, llr_def] at hlog ⊢
        rwa [Real.log_div hWpos.ne' htoReal.ne'] at hlog
      have hle_int : ∫ z, (Real.log (W κ₀ z θ) - llr ν lam z) ∂ν ≤ ∫ z, (ratio z - 1) ∂ν :=
        integral_mono_ae (hint'.sub hllr_int) (hratio_int.sub (integrable_const 1)) hpt
      rw [integral_sub hint' hllr_int, integral_sub hratio_int (integrable_const 1),
        integral_const] at hle_int
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle_int
      rw [InformationTheory.klDiv_of_ac_of_integrable hac hllr_int]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc ((∫ z, Real.log (W κ₀ z θ) ∂ν : ℝ) : EReal)
        ≤ (ENNReal.ofReal (∫ z, Real.log (W κ₀ z θ) ∂ν) : EReal) := by
          by_cases h0 : 0 ≤ ∫ z, Real.log (W κ₀ z θ) ∂ν
          · rw [EReal.coe_ennreal_ofReal, max_eq_left h0]
          · push_neg at h0
            rw [ENNReal.ofReal_of_nonpos h0.le]
            exact EReal.coe_le_coe_iff.mpr h0.le
      _ ≤ (D_slice κ₀ ν 0 1 : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_enn
  · exact bot_le

-- Step 2: Existence of a dual maximizer θ* via Fatou's lemma on negGap.

lemma tendsto_negGap {κ₀ : ℝ} {θ_seq : ℕ → Fin 3 → ℝ} {θ : Fin 3 → ℝ}
    (hmem : ∀ n, θ_seq n ∈ Theta κ₀) (hlim : Tendsto θ_seq atTop (nhds θ)) (z : ℝ) :
    Tendsto (fun n => negGap κ₀ (θ_seq n) z) atTop (nhds (negGap κ₀ θ z)) := by
  have hW_lim : Tendsto (fun n => W κ₀ z (θ_seq n)) atTop (nhds (W κ₀ z θ)) :=
    (W_continuous_theta κ₀ z).continuousAt.tendsto.comp hlim
  by_cases hpos : 0 < W κ₀ z θ
  · have hev : ∀ᶠ n in atTop, 0 < W κ₀ z (θ_seq n) :=
      hW_lim.eventually (lt_mem_nhds hpos)
    have hlog_lim : Tendsto (fun n => ENNReal.ofReal (U_bound κ₀ z - Real.log (W κ₀ z (θ_seq n))))
        atTop (nhds (ENNReal.ofReal (U_bound κ₀ z - Real.log (W κ₀ z θ)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub ((Real.continuousAt_log hpos.ne').tendsto.comp hW_lim))
    rw [negGap, if_pos hpos]
    refine hlog_lim.congr' ?_
    filter_upwards [hev] with n hn
    simp [negGap, hn]
  · have hW_nn : 0 ≤ W κ₀ z θ := ge_of_tendsto' hW_lim fun n => (hmem n).2 z
    have hW0 : W κ₀ z θ = 0 := le_antisymm (not_lt.mp hpos) hW_nn
    rw [negGap, if_neg hpos]
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    let δ : ℝ := Real.exp (U_bound κ₀ z - ((M : ℝ) + 1))
    have hδ_pos : 0 < δ := Real.exp_pos _
    have hev : ∀ᶠ n in atTop, W κ₀ z (θ_seq n) < δ :=
      hW_lim.eventually (by rw [hW0]; exact gt_mem_nhds hδ_pos)
    filter_upwards [hev] with n hn
    unfold negGap
    split_ifs with hnp
    · have hlog_lt : Real.log (W κ₀ z (θ_seq n)) < U_bound κ₀ z - ((M : ℝ) + 1) := by
        calc Real.log (W κ₀ z (θ_seq n)) < Real.log δ := Real.log_lt_log hnp hn
          _ = U_bound κ₀ z - ((M : ℝ) + 1) := Real.log_exp _
      have hgt : (M : ℝ) < U_bound κ₀ z - Real.log (W κ₀ z (θ_seq n)) := by linarith
      calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
        _ < ENNReal.ofReal (U_bound κ₀ z - Real.log (W κ₀ z (θ_seq n))) :=
            ENNReal.ofReal_lt_ofReal_iff (by linarith [M.coe_nonneg]) |>.mpr hgt
    · exact ENNReal.coe_lt_top

lemma exists_dual_maximizer_std {κ₀ : ℝ} (hκ : 1 < κ₀)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlog : Integrable (fun z : ℝ => Real.log (1 + z ^ 4)) ν) :
    ∃ θ_star ∈ Theta κ₀,
      (∀ᵐ z ∂ν, 0 < W κ₀ z θ_star) ∧
      Integrable (fun z => Real.log (W κ₀ z θ_star)) ν ∧
      0 ≤ ∫ z, Real.log (W κ₀ z θ_star) ∂ν ∧
      ∀ θ ∈ Theta κ₀, dualObj κ₀ 0 1 ν θ ≤ ((∫ z, Real.log (W κ₀ z θ_star) ∂ν : ℝ) : EReal) := by
  let J : (Fin 3 → ℝ) → ℝ≥0∞ := fun θ => ∫⁻ z, negGap κ₀ θ z ∂ν
  have hU_int : Integrable (U_bound κ₀) ν := integrable_U_bound hlog
  have hU_nn : ∀ z, 0 ≤ U_bound κ₀ z := by
    intro z
    have h := log_W_le_U_bound hκ (zero_mem_Theta κ₀) (z := z) (by simp [W])
    simpa [W] using h
  have hJ0_eq : J 0 = ENNReal.ofReal (∫ z, U_bound κ₀ z ∂ν) := by
    have hfun : negGap κ₀ 0 = fun z => ENNReal.ofReal (U_bound κ₀ z) := by
      ext z; simp [negGap, W]
    simp only [J, hfun]
    exact (ofReal_integral_eq_lintegral_ofReal hU_int (ae_of_all _ hU_nn)).symm
  let m : ℝ≥0∞ := ⨅ θ ∈ Theta κ₀, J θ
  have hm_le : m ≤ J 0 := iInf₂_le 0 (zero_mem_Theta κ₀)
  have hm_lt_top : m < ⊤ := lt_of_le_of_lt hm_le (hJ0_eq ▸ ENNReal.ofReal_lt_top)
  -- Pick a minimizing sequence θ_n ∈ Theta κ₀ with J (θ_n) < m + 1/(n+1).
  have hseq_ex : ∀ n : ℕ, ∃ θ ∈ Theta κ₀, J θ < m + ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    intro n
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hlt : m < m + ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
      ENNReal.lt_add_right hm_lt_top.ne hpos.ne'
    simpa [m, iInf_lt_iff] using hlt
  choose θ_seq hθ_mem hθ_lt using hseq_ex
  rcases (isCompact_Theta hκ).tendsto_subseq hθ_mem with ⟨θ_star, hθ_star_mem, φ, hφ_mono, hφ_lim⟩
  -- Fatou's lemma gives J θ_star ≤ liminf J (θ_seq (φ n)) ≤ m.
  have hJ_lim_le : J θ_star ≤ m := by
    have hpt : ∀ z, negGap κ₀ θ_star z = liminf (fun k => negGap κ₀ (θ_seq (φ k)) z) atTop := by
      intro z
      exact (tendsto_negGap (fun k => hθ_mem (φ k)) hφ_lim z).liminf_eq.symm
    have hfatou : J θ_star ≤ liminf (fun k => J (θ_seq (φ k))) atTop := by
      calc J θ_star = ∫⁻ z, liminf (fun k => negGap κ₀ (θ_seq (φ k)) z) atTop ∂ν :=
            lintegral_congr hpt
        _ ≤ liminf (fun k => ∫⁻ z, negGap κ₀ (θ_seq (φ k)) z ∂ν) atTop :=
            lintegral_liminf_le fun k => measurable_negGap κ₀ (θ_seq (φ k))
    have hlim_rhs : Tendsto (fun k => m + ENNReal.ofReal (1 / (φ k + 1 : ℝ))) atTop (nhds m) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / (φ k + 1 : ℝ)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      have h0e : Tendsto (fun k => ENNReal.ofReal (1 / (φ k + 1 : ℝ))) atTop (nhds 0) := by
        simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
      simpa using tendsto_const_nhds.add h0e
    have hliminf_le : liminf (fun k => J (θ_seq (φ k))) atTop ≤ m := by
      calc liminf (fun k => J (θ_seq (φ k))) atTop
          ≤ liminf (fun k => m + ENNReal.ofReal (1 / (φ k + 1 : ℝ))) atTop :=
            liminf_le_liminf (Eventually.of_forall fun k => (hθ_lt (φ k)).le)
        _ = m := hlim_rhs.liminf_eq
    exact le_trans hfatou hliminf_le
  have hJ_star_lt : J θ_star < ⊤ := lt_of_le_of_lt hJ_lim_le hm_lt_top
  -- Deduce 0 < W z θ_star a.e. and Integrable (log W θ_star).
  have hstar_pos : ∀ᵐ z ∂ν, 0 < W κ₀ z θ_star := by
    have hfin : ∀ᵐ z ∂ν, negGap κ₀ θ_star z < ⊤ := ae_lt_top (measurable_negGap κ₀ θ_star) hJ_star_lt.ne
    filter_upwards [hfin] with z hz
    by_contra hnp
    simp [negGap, hnp] at hz
  have hstar_gap_int : Integrable (fun z => U_bound κ₀ z - Real.log (W κ₀ z θ_star)) ν := by
    have hmeas : Measurable (fun z => U_bound κ₀ z - Real.log (W κ₀ z θ_star)) :=
      (measurable_const.add (Real.measurable_log.comp (by fun_prop))).sub
        (Real.measurable_log.comp (by unfold W; fun_prop))
    have hnn : ∀ᵐ z ∂ν, 0 ≤ U_bound κ₀ z - Real.log (W κ₀ z θ_star) := by
      filter_upwards [hstar_pos] with z hz
      linarith [log_W_le_U_bound hκ hθ_star_mem hz]
    have hlint_eq : ∫⁻ z, ENNReal.ofReal (U_bound κ₀ z - Real.log (W κ₀ z θ_star)) ∂ν = J θ_star := by
      refine lintegral_congr_ae ?_
      filter_upwards [hstar_pos] with z hz
      simp [negGap, hz]
    exact (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnn).mp
      (hlint_eq ▸ hJ_star_lt.ne)
  have hstar_log_int : Integrable (fun z => Real.log (W κ₀ z θ_star)) ν := by
    have heq : (fun z => Real.log (W κ₀ z θ_star)) =
        fun z => U_bound κ₀ z - (U_bound κ₀ z - Real.log (W κ₀ z θ_star)) := by ext z; ring
    rw [heq]
    exact hU_int.sub hstar_gap_int
  have hJ_star_eq : J θ_star = ENNReal.ofReal (∫ z, (U_bound κ₀ z - Real.log (W κ₀ z θ_star)) ∂ν) := by
    have hcongr : negGap κ₀ θ_star =ᵐ[ν]
        fun z => ENNReal.ofReal (U_bound κ₀ z - Real.log (W κ₀ z θ_star)) := by
      filter_upwards [hstar_pos] with z hz; simp [negGap, hz]
    rw [show J θ_star = ∫⁻ z, negGap κ₀ θ_star z ∂ν from rfl, lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hstar_gap_int]
    filter_upwards [hstar_pos] with z hz
    show 0 ≤ U_bound κ₀ z - Real.log (W κ₀ z θ_star)
    linarith [log_W_le_U_bound hκ hθ_star_mem hz]
  have hstar_nn : 0 ≤ ∫ z, Real.log (W κ₀ z θ_star) ∂ν := by
    have hle0 : J θ_star ≤ J 0 := le_trans hJ_lim_le hm_le
    rw [hJ_star_eq, hJ0_eq, ENNReal.ofReal_le_ofReal_iff (integral_nonneg hU_nn),
      integral_sub hU_int hstar_log_int] at hle0
    linarith
  refine ⟨θ_star, hθ_star_mem, hstar_pos, hstar_log_int, hstar_nn, fun θ hθ => ?_⟩
  unfold dualObj
  split_ifs with hcond
  · rcases hcond with ⟨hpos, hint⟩
    have hpos' : ∀ᵐ z ∂ν, 0 < W κ₀ z θ := by simpa [W_loc_std] using hpos
    have hint' : Integrable (fun z => Real.log (W κ₀ z θ)) ν := by simpa [W_loc_std] using hint
    have heq_int : ∫ z, Real.log (W_loc κ₀ 0 1 z θ) ∂ν = ∫ z, Real.log (W κ₀ z θ) ∂ν := by
      simp [W_loc_std]
    rw [heq_int, EReal.coe_le_coe_iff]
    have hgap_int : Integrable (fun z => U_bound κ₀ z - Real.log (W κ₀ z θ)) ν := hU_int.sub hint'
    have hJ_θ : J θ = ENNReal.ofReal (∫ z, (U_bound κ₀ z - Real.log (W κ₀ z θ)) ∂ν) := by
      have hcongr : negGap κ₀ θ =ᵐ[ν] fun z => ENNReal.ofReal (U_bound κ₀ z - Real.log (W κ₀ z θ)) := by
        filter_upwards [hpos'] with z hz; simp [negGap, hz]
      rw [show J θ = ∫⁻ z, negGap κ₀ θ z ∂ν from rfl, lintegral_congr_ae hcongr,
        ← ofReal_integral_eq_lintegral_ofReal hgap_int]
      filter_upwards [hpos'] with z hz
      show 0 ≤ U_bound κ₀ z - Real.log (W κ₀ z θ)
      linarith [log_W_le_U_bound hκ hθ hz]
    have hle : J θ_star ≤ J θ := le_trans hJ_lim_le (iInf₂_le θ hθ)
    have hgap_nn : 0 ≤ ∫ z, (U_bound κ₀ z - Real.log (W κ₀ z θ)) ∂ν := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hpos'] with z hz
      show 0 ≤ U_bound κ₀ z - Real.log (W κ₀ z θ)
      linarith [log_W_le_U_bound hκ hθ hz]
    rw [hJ_star_eq, hJ_θ, ENNReal.ofReal_le_ofReal_iff hgap_nn,
      integral_sub hU_int hstar_log_int, integral_sub hU_int hint'] at hle
    linarith
  · exact bot_le

-- Step 3: First-order optimality via monotone convergence along convex segments.

lemma log_one_add_div_antitone {u t₁ t₂ : ℝ} (hu : -1 ≤ u) (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ 1 / 2) :
    Real.log (1 + t₂ * u) / t₂ ≤ Real.log (1 + t₁ * u) / t₁ := by
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁ h12
  have h12_pos : 0 < 1 + t₂ * u := by nlinarith
  let s : ℝ := t₁ / t₂
  have hs0 : 0 ≤ s := div_nonneg ht₁.le ht₂_pos.le
  have hs1 : s ≤ 1 := (div_le_one ht₂_pos).mpr h12
  let m : ℝ := 1 + t₁ * u
  have hm_eq : m = (1 - s) * 1 + s * (1 + t₂ * u) := by
    simp only [m, s]
    field_simp [ht₂_pos.ne']
    ring
  have hm_pos : 0 < m := by
    rw [hm_eq]
    have h1 : 0 ≤ (1 - s) * 1 := by linarith
    have h2 : 0 < s * (1 + t₂ * u) := mul_pos (div_pos ht₁ ht₂_pos) h12_pos
    linarith
  have hlog1 : -Real.log m ≤ 1 / m - 1 := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hm_pos)
    rw [one_div, Real.log_inv] at h
    rw [one_div]
    exact h
  have hlog2 : Real.log (1 + t₂ * u) - Real.log m ≤ (1 + t₂ * u) / m - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos h12_pos hm_pos)
    rwa [Real.log_div h12_pos.ne' hm_pos.ne'] at h
  have hcomb_le : (1 - s) * (-Real.log m) + s * (Real.log (1 + t₂ * u) - Real.log m) ≤
      (1 - s) * (1 / m - 1) + s * ((1 + t₂ * u) / m - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left hlog1 (by linarith))
      (mul_le_mul_of_nonneg_left hlog2 hs0)
  have hrhs : (1 - s) * (1 / m - 1) + s * ((1 + t₂ * u) / m - 1) = 0 := by
    have hnum : (1 - s) * 1 + s * (1 + t₂ * u) = m := hm_eq.symm
    have heq : (1 - s) * (1 / m - 1) + s * ((1 + t₂ * u) / m - 1) =
        ((1 - s) * 1 + s * (1 + t₂ * u)) / m - 1 := by ring
    rw [heq, hnum, div_self hm_pos.ne', sub_self]
  have hconc : s * Real.log (1 + t₂ * u) ≤ Real.log m := by linarith
  rw [div_le_div_iff₀ ht₂_pos ht₁]
  have hsimp : s * Real.log (1 + t₂ * u) * t₂ = Real.log (1 + t₂ * u) * t₁ := by
    simp only [s]; field_simp [ht₂_pos.ne']
  have hmul2 := mul_le_mul_of_nonneg_right hconc ht₂_pos.le
  linarith

lemma tendsto_log_one_add_div_zero_right (u : ℝ) :
    Tendsto (fun n : ℕ => Real.log (1 + (1 / (n + 2 : ℝ)) * u) / (1 / (n + 2 : ℝ)))
      atTop (nhds u) := by
  have hd : HasDerivAt (fun t : ℝ => Real.log (1 + t * u)) u 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t * u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add (1 : ℝ)
    have h2 : HasDerivAt Real.log (1 : ℝ)⁻¹ (1 + 0 * u) := by
      simpa using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
    have hcomp := h2.comp (0 : ℝ) h1
    simpa using hcomp
  have hslope := hd.tendsto_slope_zero_right
  have ht_pos : ∀ n : ℕ, 0 < (1 : ℝ) / (n + 2 : ℝ) := fun n => by positivity
  have ht_lim : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall ht_pos⟩
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hcomp := hslope.comp ht_lim
  refine hcomp.congr fun n => ?_
  simp only [Function.comp_apply, zero_add, zero_mul, add_zero, Real.log_one, sub_zero,
    smul_eq_mul, inv_eq_one_div]
  ring

lemma first_order_optimality_std {κ₀ : ℝ} (hκ : 1 < κ₀)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlog : Integrable (fun z : ℝ => Real.log (1 + z ^ 4)) ν)
    {θ_star : Fin 3 → ℝ} (hθ_star : θ_star ∈ Theta κ₀)
    (hstar_pos : ∀ᵐ z ∂ν, 0 < W κ₀ z θ_star)
    (hstar_log : Integrable (fun z => Real.log (W κ₀ z θ_star)) ν)
    (hmax : ∀ θ ∈ Theta κ₀, dualObj κ₀ 0 1 ν θ ≤ ((∫ z, Real.log (W κ₀ z θ_star) ∂ν : ℝ) : EReal)) :
    let lam0 := ν.withDensity (fun z => if 0 < W κ₀ z θ_star then ENNReal.ofReal (1 / W κ₀ z θ_star) else 0)
    (∀ θ ∈ Theta κ₀, ∫⁻ z, ENNReal.ofReal (W κ₀ z θ) ∂lam0 ≤ 1) ∧
    lam0 univ ≤ 1 ∧
    Integrable (fun z : ℝ => z ^ 4) lam0 ∧
    (∀ θ ∈ Theta κ₀, ∫ z, W κ₀ z θ ∂lam0 ≤ 1) := by
  intro lam0
  have hd_meas : Measurable (fun z => if 0 < W κ₀ z θ_star then ENNReal.ofReal (1 / W κ₀ z θ_star) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (by unfold W; fun_prop))
      (ENNReal.measurable_ofReal.comp (measurable_const.div (by unfold W; fun_prop)))
      measurable_const
  have hU_int : Integrable (U_bound κ₀) ν := integrable_U_bound hlog
  have hmain : ∀ θ ∈ Theta κ₀, ∫⁻ z, ENNReal.ofReal (W κ₀ z θ) ∂lam0 ≤ 1 := by
    intro θ hθ
    let t : ℕ → ℝ := fun n => 1 / (n + 2 : ℝ)
    let θ_t : ℕ → Fin 3 → ℝ := fun n => (1 - t n) • θ_star + t n • θ
    have ht_pos : ∀ n, 0 < t n := fun n => by simp only [t]; positivity
    have ht_le_half : ∀ n, t n ≤ 1 / 2 := fun n => by
      simp only [t]
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hθt_mem : ∀ n, θ_t n ∈ Theta κ₀ := fun n =>
      convex_Theta κ₀ hθ_star hθ (by linarith [ht_le_half n]) (ht_pos n).le (by ring)
    have hWt_eq : ∀ n z, W κ₀ z (θ_t n) = (1 - t n) * W κ₀ z θ_star + t n * W κ₀ z θ :=
      fun n z => W_affine_comb κ₀ z θ_star θ (1 - t n) (t n) (by ring)
    -- Integrability and non-positivity of F(θ_t n) - F(θ_star).
    have hFt_le : ∀ n, Integrable (fun z => Real.log (W κ₀ z (θ_t n))) ν ∧
        ∫ z, Real.log (W κ₀ z (θ_t n)) ∂ν ≤ ∫ z, Real.log (W κ₀ z θ_star) ∂ν := by
      intro n
      have hpos_t : ∀ᵐ z ∂ν, 0 < W κ₀ z (θ_t n) := by
        filter_upwards [hstar_pos] with z hz
        rw [hWt_eq]
        have h1 : (1 / 2 : ℝ) * W κ₀ z θ_star ≤ (1 - t n) * W κ₀ z θ_star :=
          mul_le_mul_of_nonneg_right (by linarith [ht_le_half n]) hz.le
        have h2 : 0 ≤ t n * W κ₀ z θ := mul_nonneg (ht_pos n).le (hθ.2 z)
        linarith
      have hint_t : Integrable (fun z => Real.log (W κ₀ z (θ_t n))) ν := by
        have hmeas : Measurable (fun z => Real.log (W κ₀ z (θ_t n))) :=
          Real.measurable_log.comp (by unfold W; fun_prop)
        refine ((hU_int.norm).add ((hstar_log.norm).add (integrable_const (Real.log 2)))).mono'
          hmeas.aestronglyMeasurable ?_
        filter_upwards [hstar_pos, hpos_t] with z hz hzt
        have hup := log_W_le_U_bound hκ (hθt_mem n) hzt
        have hlo : Real.log (W κ₀ z θ_star) - Real.log 2 ≤ Real.log (W κ₀ z (θ_t n)) := by
          have hge : W κ₀ z θ_star / 2 ≤ W κ₀ z (θ_t n) := by
            rw [hWt_eq]
            have h1 : (1 / 2 : ℝ) * W κ₀ z θ_star ≤ (1 - t n) * W κ₀ z θ_star :=
              mul_le_mul_of_nonneg_right (by linarith [ht_le_half n]) hz.le
            have h2 : 0 ≤ t n * W κ₀ z θ := mul_nonneg (ht_pos n).le (hθ.2 z)
            linarith
          have hlog2 := Real.log_le_log (half_pos hz) hge
          rwa [Real.log_div hz.ne' (by norm_num)] at hlog2
        rw [Real.norm_eq_abs]
        show |Real.log (W κ₀ z (θ_t n))| ≤
          |U_bound κ₀ z| + (|Real.log (W κ₀ z θ_star)| + Real.log 2)
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        rw [abs_le]
        constructor <;>
          linarith [le_abs_self (U_bound κ₀ z), abs_nonneg (U_bound κ₀ z),
            neg_abs_le (Real.log (W κ₀ z θ_star)), abs_nonneg (Real.log (W κ₀ z θ_star))]
      have hmax_n := hmax (θ_t n) (hθt_mem n)
      unfold dualObj at hmax_n
      have hcond : (∀ᵐ x ∂ν, 0 < W_loc κ₀ 0 1 x (θ_t n)) ∧
          Integrable (fun x => Real.log (W_loc κ₀ 0 1 x (θ_t n))) ν := by
        simpa [W_loc_std] using And.intro hpos_t hint_t
      rw [if_pos hcond, EReal.coe_le_coe_iff] at hmax_n
      exact ⟨hint_t, by simpa [W_loc_std] using hmax_n⟩
    -- Define the monotone sequence g_n z = ENNReal.ofReal (q_{t n}(z) + 2 log 2).
    let q : ℕ → ℝ → ℝ := fun n z =>
      if 0 < W κ₀ z θ_star then
        Real.log (1 + t n * (W κ₀ z θ / W κ₀ z θ_star - 1)) / t n + 2 * Real.log 2
      else 0
    have hq_meas : ∀ n, Measurable (fun z => ENNReal.ofReal (q n z)) := fun n => by
      refine ENNReal.measurable_ofReal.comp ?_
      refine Measurable.ite (measurableSet_lt measurable_const (by unfold W; fun_prop)) ?_
        measurable_const
      refine ((Real.measurable_log.comp ?_).div_const _).add measurable_const
      exact measurable_const.add (measurable_const.mul
        (((by unfold W; fun_prop : Measurable (fun z => W κ₀ z θ)).div
          (by unfold W; fun_prop : Measurable (fun z => W κ₀ z θ_star))).sub measurable_const))
    have hq_mono : Monotone (fun n z => ENNReal.ofReal (q n z)) := by
      intro m n hmn z
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [q]
      split_ifs with hpos
      · have hu : -1 ≤ W κ₀ z θ / W κ₀ z θ_star - 1 := by
          have : 0 ≤ W κ₀ z θ / W κ₀ z θ_star := div_nonneg (hθ.2 z) hpos.le
          linarith
        have ht_le : t n ≤ t m := by
          simp only [t]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
        linarith [log_one_add_div_antitone hu (ht_pos n) ht_le (ht_le_half m)]
      · exact le_rfl
    have hq_nn : ∀ n z, 0 ≤ q n z := by
      intro n z
      simp only [q]
      split_ifs with hpos
      · have hu : -1 ≤ W κ₀ z θ / W κ₀ z θ_star - 1 := by
          have : 0 ≤ W κ₀ z θ / W κ₀ z θ_star := div_nonneg (hθ.2 z) hpos.le
          linarith
        have hmono0 := log_one_add_div_antitone hu (ht_pos n) (ht_le_half n) le_rfl
        have hhalf_ge : -2 * Real.log 2 ≤ Real.log (1 + (1 / 2) * (W κ₀ z θ / W κ₀ z θ_star - 1)) / (1 / 2) := by
          have harg : (1 : ℝ) / 2 ≤ 1 + (1 / 2) * (W κ₀ z θ / W κ₀ z θ_star - 1) := by linarith
          have hlog_ge := Real.log_le_log (by norm_num) harg
          rw [one_div, Real.log_inv] at hlog_ge
          linarith
        linarith
      · exact le_rfl
    have hq_sup : ∀ z, 0 < W κ₀ z θ_star →
        (⨆ n, ENNReal.ofReal (q n z)) =
          ENNReal.ofReal (W κ₀ z θ / W κ₀ z θ_star - 1 + 2 * Real.log 2) := by
      intro z hpos
      have hlim : Tendsto (fun n => q n z) atTop (nhds (W κ₀ z θ / W κ₀ z θ_star - 1 + 2 * Real.log 2)) := by
        have h1 := tendsto_log_one_add_div_zero_right (W κ₀ z θ / W κ₀ z θ_star - 1)
        have h2 := h1.add (tendsto_const_nhds (x := 2 * Real.log 2))
        refine h2.congr fun n => ?_
        simp only [q, if_pos hpos, t]
      have hlim_enn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
      have hmono_z : Monotone (fun n => ENNReal.ofReal (q n z)) := fun m n hmn => hq_mono hmn z
      exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_z) hlim_enn
    have hq_int_le : ∀ n, ∫⁻ z, ENNReal.ofReal (q n z) ∂ν ≤ ENNReal.ofReal (2 * Real.log 2) := by
      intro n
      have hpt : q n =ᵐ[ν] fun z =>
          (Real.log (W κ₀ z (θ_t n)) - Real.log (W κ₀ z θ_star)) / t n + 2 * Real.log 2 := by
        filter_upwards [hstar_pos] with z hpos
        simp only [q, if_pos hpos]
        congr 2
        have harg : 1 + t n * (W κ₀ z θ / W κ₀ z θ_star - 1) = W κ₀ z (θ_t n) / W κ₀ z θ_star := by
          rw [hWt_eq]
          field_simp [hpos.ne']
          ring
        have hWt_pos : 0 < W κ₀ z (θ_t n) := by
          rw [hWt_eq]
          have h1 : (1 / 2 : ℝ) * W κ₀ z θ_star ≤ (1 - t n) * W κ₀ z θ_star :=
            mul_le_mul_of_nonneg_right (by linarith [ht_le_half n]) hpos.le
          have h2 : 0 ≤ t n * W κ₀ z θ := mul_nonneg (ht_pos n).le (hθ.2 z)
          linarith
        rw [harg, Real.log_div hWt_pos.ne' hpos.ne']
      have hdiv_int : Integrable (fun z =>
          (Real.log (W κ₀ z (θ_t n)) - Real.log (W κ₀ z θ_star)) / t n) ν :=
        ((hFt_le n).1.sub hstar_log).div_const _
      have hint_rhs : Integrable (fun z =>
          (Real.log (W κ₀ z (θ_t n)) - Real.log (W κ₀ z θ_star)) / t n + 2 * Real.log 2) ν :=
        hdiv_int.add (integrable_const _)
      have hint_qn : Integrable (q n) ν := hint_rhs.congr hpt.symm
      rw [← ofReal_integral_eq_lintegral_ofReal hint_qn (ae_of_all _ (hq_nn n)),
        integral_congr_ae hpt, integral_add hdiv_int (integrable_const _),
        integral_div, integral_sub (hFt_le n).1 hstar_log, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv_le : (∫ z, Real.log (W κ₀ z (θ_t n)) ∂ν - ∫ z, Real.log (W κ₀ z θ_star) ∂ν) / t n ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hFt_le n).2) (ht_pos n).le
      linarith
    -- Apply Monotone Convergence Theorem (lintegral_iSup).
    have hmct : ∫⁻ z, ENNReal.ofReal (W κ₀ z θ / W κ₀ z θ_star - 1 + 2 * Real.log 2) ∂ν ≤
        ENNReal.ofReal (2 * Real.log 2) := by
      have hcongr : (fun z => ENNReal.ofReal (W κ₀ z θ / W κ₀ z θ_star - 1 + 2 * Real.log 2)) =ᵐ[ν]
          fun z => ⨆ n, ENNReal.ofReal (q n z) := by
        filter_upwards [hstar_pos] with z hpos
        exact (hq_sup z hpos).symm
      rw [lintegral_congr_ae hcongr, lintegral_iSup hq_meas hq_mono]
      exact iSup_le hq_int_le
    -- Rewrite in terms of lam0 and cancel ENNReal.ofReal (2 * log 2 - 1).
    have h2log2 : 0 ≤ 2 * Real.log 2 - 1 := by
      have hlog_half : Real.log (1 / 2) ≤ 1 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      rw [one_div, Real.log_inv] at hlog_half
      linarith
    have hsplit_ae : (fun z => ENNReal.ofReal (W κ₀ z θ / W κ₀ z θ_star) +
        ENNReal.ofReal (2 * Real.log 2 - 1)) =ᵐ[ν]
        fun z => ENNReal.ofReal (W κ₀ z θ / W κ₀ z θ_star - 1 + 2 * Real.log 2) := by
      filter_upwards [hstar_pos] with z hpos
      rw [← ENNReal.ofReal_add (div_nonneg (hθ.2 z) hpos.le) h2log2]
      congr 1; ring
    have hadd_le : (∫⁻ z, ENNReal.ofReal (W κ₀ z θ / W κ₀ z θ_star) ∂ν) +
        ENNReal.ofReal (2 * Real.log 2 - 1) ≤ 1 + ENNReal.ofReal (2 * Real.log 2 - 1) := by
      have hconst : ∫⁻ _z, ENNReal.ofReal (2 * Real.log 2 - 1) ∂ν =
          ENNReal.ofReal (2 * Real.log 2 - 1) := by simp
      have hmeas_div : Measurable (fun z => ENNReal.ofReal (W κ₀ z θ / W κ₀ z θ_star)) :=
        ENNReal.measurable_ofReal.comp
          ((by unfold W; fun_prop : Measurable (fun z => W κ₀ z θ)).div (by unfold W; fun_prop))
      calc (∫⁻ z, ENNReal.ofReal (W κ₀ z θ / W κ₀ z θ_star) ∂ν) + ENNReal.ofReal (2 * Real.log 2 - 1)
          = ∫⁻ z, (ENNReal.ofReal (W κ₀ z θ / W κ₀ z θ_star) +
              ENNReal.ofReal (2 * Real.log 2 - 1)) ∂ν := by
            rw [lintegral_add_right _ measurable_const, hconst]
        _ = ∫⁻ z, ENNReal.ofReal (W κ₀ z θ / W κ₀ z θ_star - 1 + 2 * Real.log 2) ∂ν :=
            lintegral_congr_ae hsplit_ae
        _ ≤ ENNReal.ofReal (2 * Real.log 2) := hmct
        _ = 1 + ENNReal.ofReal (2 * Real.log 2 - 1) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h2log2]
            congr 1; ring
    have hdiv_le1 : ∫⁻ z, ENNReal.ofReal (W κ₀ z θ / W κ₀ z θ_star) ∂ν ≤ 1 :=
      (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd_le
    have hlam0_eq : ∫⁻ z, ENNReal.ofReal (W κ₀ z θ) ∂lam0 =
        ∫⁻ z, ENNReal.ofReal (W κ₀ z θ / W κ₀ z θ_star) ∂ν := by
      have hW_meas : Measurable (fun z => ENNReal.ofReal (W κ₀ z θ)) :=
        ENNReal.measurable_ofReal.comp (by unfold W; fun_prop)
      rw [lintegral_withDensity_eq_lintegral_mul _ hd_meas hW_meas]
      refine lintegral_congr_ae ?_
      filter_upwards [hstar_pos] with z hpos
      simp only [Pi.mul_apply, if_pos hpos]
      rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hpos.le)]
      congr 1; ring
    rw [hlam0_eq]
    exact hdiv_le1
  have hlam0_univ : lam0 univ ≤ 1 := by
    have h0 := hmain 0 (zero_mem_Theta κ₀)
    simpa [W] using h0
  haveI : IsFiniteMeasure lam0 := ⟨lt_of_le_of_lt hlam0_univ ENNReal.one_lt_top⟩
  have hlam0_pow4 : Integrable (fun z : ℝ => z ^ 4) lam0 := by
    have h0 := hmain (theta0 κ₀) (theta0_mem_Theta hκ)
    have hκ_pos : 0 < 2 * κ₀ := by linarith
    have hlint_lt : ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂lam0 < ⊤ := by
      have hle : ∫⁻ z, ENNReal.ofReal (z ^ 4 / (2 * κ₀)) ∂lam0 ≤ 1 := by
        refine le_trans (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_) h0
        rw [← W_theta0_ge_half hκ z]
        linarith
      have hmul : ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂lam0 =
          ENNReal.ofReal (2 * κ₀) * ∫⁻ z, ENNReal.ofReal (z ^ 4 / (2 * κ₀)) ∂lam0 := by
        have hzm : Measurable (fun z : ℝ => ENNReal.ofReal (z ^ 4 / (2 * κ₀))) :=
          ENNReal.measurable_ofReal.comp (by fun_prop)
        rw [← lintegral_const_mul _ hzm]
        refine lintegral_congr fun z => ?_
        rw [← ENNReal.ofReal_mul hκ_pos.le, mul_div_cancel₀ _ hκ_pos.ne']
      rw [hmul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hle ENNReal.one_lt_top)
    exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun z => by positivity)).mp hlint_lt.ne
  have hlam0_int_le : ∀ θ ∈ Theta κ₀, ∫ z, W κ₀ z θ ∂lam0 ≤ 1 := by
    intro θ hθ
    have hlint := hmain θ hθ
    have hint : Integrable (fun z => W κ₀ z θ) lam0 :=
      (lintegral_ofReal_ne_top_iff_integrable (by unfold W; fun_prop)
        (ae_of_all _ fun z => hθ.2 z)).mp (lt_of_le_of_lt hlint ENNReal.one_lt_top).ne
    have h1 : ENNReal.ofReal (∫ z, W κ₀ z θ ∂lam0) ≤ ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => hθ.2 z), ENNReal.ofReal_one]
      exact hlint
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h1
  exact ⟨hmain, hlam0_univ, hlam0_pow4, hlam0_int_le⟩

-- Steps 4 & 5: Singular completion and strong duality on the canonical slice (0, 1).

lemma strong_duality_std {κ₀ : ℝ} (hκ : 1 < κ₀)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlog : Integrable (fun z : ℝ => Real.log (1 + z ^ 4)) ν) :
    ∃ θ_star ∈ Theta κ₀,
      (∀ᵐ z ∂ν, 0 < W κ₀ z θ_star) ∧
      Integrable (fun z => Real.log (W κ₀ z θ_star)) ν ∧
      0 ≤ ∫ z, Real.log (W κ₀ z θ_star) ∂ν ∧
      D_slice κ₀ ν 0 1 = ENNReal.ofReal (∫ z, Real.log (W κ₀ z θ_star) ∂ν) ∧
      D_slice κ₀ ν 0 1 < ⊤ ∧
      ∀ θ ∈ Theta κ₀, dualObj κ₀ 0 1 ν θ ≤ (D_slice κ₀ ν 0 1 : EReal) := by
  rcases exists_dual_maximizer_std hκ hlog with
    ⟨θ_star, hθ_star, hstar_pos, hstar_log, hstar_nn, hmax⟩
  let lam0 := ν.withDensity (fun z => if 0 < W κ₀ z θ_star then ENNReal.ofReal (1 / W κ₀ z θ_star) else 0)
  have hfo := first_order_optimality_std hκ hlog hθ_star hstar_pos hstar_log hmax
  rcases hfo with ⟨_, hlam0_univ, hlam0_pow4, hlam0_W_le⟩
  haveI : IsFiniteMeasure lam0 := ⟨lt_of_le_of_lt hlam0_univ ENNReal.one_lt_top⟩
  have hlam0_id : Integrable (fun z : ℝ => z) lam0 := by
    refine ((integrable_const (1 : ℝ)).add hlam0_pow4).mono' (by fun_prop) ?_
    filter_upwards with z
    simpa [Real.norm_eq_abs] using abs_le_one_add_pow_four z
  have hlam0_sq : Integrable (fun z : ℝ => z ^ 2) lam0 := by
    refine ((integrable_const (1 : ℝ)).add hlam0_pow4).mono' (by fun_prop) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z)]
    exact sq_le_one_add_pow_four z
  -- Step 4: v₀ ∈ MomentCone κ₀ via Euclidean cone separation.
  let v₀ : Fin 4 → ℝ :=
    ![1 - lam0.real univ, -∫ z, z ∂lam0, -∫ z, (z ^ 2 - 1) ∂lam0, -∫ z, (z ^ 4 - κ₀) ∂lam0]
  have hv₀_mem : v₀ ∈ MomentCone κ₀ := by
    by_contra hnot
    rcases cone_strict_separation_fin4 (isClosed_MomentCone hκ) (convex_MomentCone κ₀)
      (zero_mem_MomentCone κ₀) (fun {_} ht {_} hw => smul_mem_MomentCone ht hw) hnot with
      ⟨u, hu_neg, hu_cone⟩
    have hu3 : 0 ≤ u 3 := by
      have h := hu_cone e4 (e4_mem_MomentCone κ₀)
      simp only [dot4, Fin.sum_univ_four, e4, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, zero_add, mul_one] at h
      exact h
    have hpoly : ∀ z : ℝ, 0 ≤ u 0 + u 1 * z + u 2 * (z ^ 2 - 1) + u 3 * (z ^ 4 - κ₀) := by
      intro z
      have h := hu_cone (phi4 κ₀ z) (phi4_mem_MomentCone κ₀ z)
      simp only [dot4, Fin.sum_univ_four, phi4, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_one] at h
      linarith
    have hu0_ge : u 3 * (κ₀ - 1) ≤ u 0 := by
      have h1 := hpoly 1
      have hm1 := hpoly (-1)
      linarith
    have hu0_nn : 0 ≤ u 0 := by nlinarith
    rcases eq_or_lt_of_le hu0_nn with hu0_eq | hu0_pos
    · have hu0_0 : u 0 = 0 := hu0_eq.symm
      have hu3_0 : u 3 = 0 := by nlinarith
      have hpoly' : ∀ z : ℝ, 0 ≤ u 1 * z + u 2 * (z ^ 2 - 1) := by
        intro z; have h := hpoly z; rw [hu0_0, hu3_0] at h; linarith
      have hu2_le : u 2 ≤ 0 := by have h := hpoly' 0; linarith
      have hu2_ge : 0 ≤ u 2 := by
        have h2 := hpoly' 2
        have hm2 := hpoly' (-2)
        linarith
      have hu2_0 : u 2 = 0 := le_antisymm hu2_le hu2_ge
      have hu1_0 : u 1 = 0 := by
        have h1 := hpoly' 1
        have hm1 := hpoly' (-1)
        rw [hu2_0] at h1 hm1
        linarith
      have hdot0 : dot4 u v₀ = 0 := by
        simp [dot4, Fin.sum_univ_four, hu0_0, hu1_0, hu2_0, hu3_0]
      linarith
    · let θ : Fin 3 → ℝ := ![u 1 / u 0, u 2 / u 0, u 3 / u 0]
      have hθ_mem : θ ∈ Theta κ₀ := by
        refine ⟨by simp only [θ, Matrix.cons_val]; exact div_nonneg hu3 hu0_pos.le, fun z => ?_⟩
        have hz := hpoly z
        have hdiv := div_nonneg hz hu0_pos.le
        have heq : (u 0 + u 1 * z + u 2 * (z ^ 2 - 1) + u 3 * (z ^ 4 - κ₀)) / u 0 = W κ₀ z θ := by
          simp only [W, θ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hu0_pos.ne']
        rwa [heq] at hdiv
      have hW_le := hlam0_W_le θ hθ_mem
      have hW_expand : ∫ z, W κ₀ z θ ∂lam0 =
          lam0.real univ + (u 1 / u 0) * ∫ z, z ∂lam0 +
            (u 2 / u 0) * ∫ z, (z ^ 2 - 1) ∂lam0 +
            (u 3 / u 0) * ∫ z, (z ^ 4 - κ₀) ∂lam0 := by
        have ha : Integrable (fun z : ℝ => (1 : ℝ) + θ 0 * z) lam0 :=
          (integrable_const _).add (hlam0_id.const_mul _)
        have hb : Integrable (fun z : ℝ => θ 1 * (z ^ 2 - 1)) lam0 :=
          (hlam0_sq.sub (integrable_const _)).const_mul _
        have hc : Integrable (fun z : ℝ => θ 2 * (z ^ 4 - κ₀)) lam0 :=
          (hlam0_pow4.sub (integrable_const _)).const_mul _
        have hab : Integrable (fun z : ℝ => (1 : ℝ) + θ 0 * z + θ 1 * (z ^ 2 - 1)) lam0 := ha.add hb
        unfold W
        rw [integral_add hab hc, integral_add ha hb,
          integral_add (integrable_const _) (hlam0_id.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
        simp only [θ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul,
          mul_one]
      have hdot_eq : dot4 u v₀ = u 0 * (1 - ∫ z, W κ₀ z θ ∂lam0) := by
        rw [hW_expand]
        simp only [dot4, Fin.sum_univ_four, v₀, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        field_simp [hu0_pos.ne']
        ring
      have hdot_nn : 0 ≤ dot4 u v₀ := by
        rw [hdot_eq]
        exact mul_nonneg hu0_pos.le (by linarith)
      linarith
  rcases mem_MomentCone_iff_four.mp hv₀_mem with ⟨c, z, s, hc, hs, hv₀_eq⟩
  -- Build lam* = lam0 + ∑ j : Fin 4, ENNReal.ofReal (c j) • dirac (z j).
  let lam_s : Measure ℝ := ∑ j : Fin 4, ENNReal.ofReal (c j) • Measure.dirac (z j)
  let lam_star : Measure ℝ := lam0 + lam_s
  have hv₀_0 : 1 - lam0.real univ = ∑ j : Fin 4, c j := by
    have h := congrFun hv₀_eq 0
    simp only [v₀, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phi4, e4,
      Matrix.cons_val_zero, mul_one, mul_zero, add_zero] at h
    exact h
  have hv₀_1 : -∫ x, x ∂lam0 = ∑ j : Fin 4, c j * z j := by
    have h := congrFun hv₀_eq 1
    simp only [v₀, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phi4, e4,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, add_zero] at h
    exact h
  have hv₀_2 : -∫ x, (x ^ 2 - 1) ∂lam0 = ∑ j : Fin 4, c j * (z j ^ 2 - 1) := by
    have h := congrFun hv₀_eq 2
    simp only [v₀, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phi4, e4,
      Matrix.cons_val, mul_zero, add_zero] at h
    exact h
  have hv₀_3 : -∫ x, (x ^ 4 - κ₀) ∂lam0 = (∑ j : Fin 4, c j * (z j ^ 4 - κ₀)) + s := by
    have h := congrFun hv₀_eq 3
    simp only [v₀, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phi4, e4,
      Matrix.cons_val, mul_one] at h
    exact h
  have hlam_s_univ : lam_s univ = ENNReal.ofReal (∑ j : Fin 4, c j) := by
    simp only [lam_s, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hc j]
  have hprob_star : IsProbabilityMeasure lam_star := by
    constructor
    simp only [lam_star, Measure.add_apply, hlam_s_univ, ← hv₀_0]
    have h0_le : lam0.real univ ≤ 1 := by
      have h1 : (lam0 univ).toReal ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hlam0_univ
      simpa [Measure.real] using h1
    have hlam0_of : lam0 univ = ENNReal.ofReal (lam0.real univ) :=
      (ENNReal.ofReal_toReal (measure_ne_top lam0 univ)).symm
    rw [hlam0_of, ← ENNReal.ofReal_add measureReal_nonneg (sub_nonneg.mpr h0_le)]
    simp
  haveI : IsProbabilityMeasure lam_star := hprob_star
  have hint_lams : ∀ f : ℝ → ℝ, Integrable f lam_s := fun f => by
    unfold lam_s
    refine integrable_finset_sum_measure.mpr fun j _ => ?_
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_lams_eq : ∀ f : ℝ → ℝ, ∫ x, f x ∂lam_s = ∑ j : Fin 4, c j * f (z j) := fun f => by
    unfold lam_s
    rw [integral_finset_sum_measure fun j _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc j), smul_eq_mul]
  have h4_star : Integrable (fun x : ℝ => x ^ 4) lam_star :=
    hlam0_pow4.add_measure (hint_lams _)
  have hmean_star : mean lam_star = 0 := by
    unfold mean lam_star
    rw [integral_add_measure hlam0_id (hint_lams _), hint_lams_eq]
    linarith
  have hvar_star : variance lam_star = 1 ^ 2 := by
    unfold variance
    rw [hmean_star]
    simp only [sub_zero, one_pow]
    have hsub : ∫ x, (x ^ 2 - 1) ∂lam_star = 0 := by
      have hlam0_sq1 : Integrable (fun x : ℝ => x ^ 2 - 1) lam0 := hlam0_sq.sub (integrable_const 1)
      unfold lam_star
      rw [integral_add_measure hlam0_sq1 (hint_lams _), hint_lams_eq]
      linarith
    rw [integral_sub (integrable_sq_of_pow_four h4_star) (integrable_const 1), integral_const] at hsub
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hsub
    linarith
  have hkurt_star : kurtosis lam_star ≤ κ₀ := by
    unfold kurtosis
    rw [hvar_star]
    simp only [one_pow, div_one]
    unfold fourthCentral
    rw [hmean_star]
    simp only [sub_zero]
    have hsub : ∫ x, (x ^ 4 - κ₀) ∂lam_star = -s := by
      have hlam0_4k : Integrable (fun x : ℝ => x ^ 4 - κ₀) lam0 := hlam0_pow4.sub (integrable_const κ₀)
      unfold lam_star
      rw [integral_add_measure hlam0_4k (hint_lams _), hint_lams_eq]
      linarith
    rw [integral_sub h4_star (integrable_const κ₀), integral_const] at hsub
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hsub
    linarith
  have hslice_star : InSlice κ₀ 0 1 lam_star :=
    ⟨hprob_star, h4_star, hmean_star, hvar_star, hkurt_star⟩
  -- Step 5: Match the dual value via klDiv_le_of_withDensity_le.
  have hwd_le : ν.withDensity (fun z => ENNReal.ofReal (1 / W κ₀ z θ_star)) ≤ lam_star := by
    have hwd_eq : ν.withDensity (fun z => ENNReal.ofReal (1 / W κ₀ z θ_star)) = lam0 := by
      refine withDensity_congr_ae ?_
      filter_upwards [hstar_pos] with z hpos
      rw [if_pos hpos]
    rw [hwd_eq]
    exact Measure.le_add_right le_rfl
  have hkl_le := (klDiv_le_of_withDensity_le (by unfold W; fun_prop) hstar_pos hstar_log hwd_le).2.2.2
  have hD_le : D_slice κ₀ ν 0 1 ≤ ENNReal.ofReal (∫ z, Real.log (W κ₀ z θ_star) ∂ν) :=
    le_trans (D_slice_le hslice_star) hkl_le
  have hD_ge : ENNReal.ofReal (∫ z, Real.log (W κ₀ z θ_star) ∂ν) ≤ D_slice κ₀ ν 0 1 := by
    have hw := weak_duality_std (κ₀ := κ₀) (ν := ν) hθ_star
    unfold dualObj at hw
    have hcond : (∀ᵐ x ∂ν, 0 < W_loc κ₀ 0 1 x θ_star) ∧
        Integrable (fun x => Real.log (W_loc κ₀ 0 1 x θ_star)) ν := by
      simpa [W_loc_std] using And.intro hstar_pos hstar_log
    rw [if_pos hcond] at hw
    have heq : ∫ x, Real.log (W_loc κ₀ 0 1 x θ_star) ∂ν = ∫ z, Real.log (W κ₀ z θ_star) ∂ν := by
      simp [W_loc_std]
    rw [heq] at hw
    have hcoe : ((∫ z, Real.log (W κ₀ z θ_star) ∂ν : ℝ) : EReal) =
        (ENNReal.ofReal (∫ z, Real.log (W κ₀ z θ_star) ∂ν) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hstar_nn]
    rw [hcoe, EReal.coe_ennreal_le_coe_ennreal_iff] at hw
    exact hw
  have hD_eq : D_slice κ₀ ν 0 1 = ENNReal.ofReal (∫ z, Real.log (W κ₀ z θ_star) ∂ν) :=
    le_antisymm hD_le hD_ge
  refine ⟨θ_star, hθ_star, hstar_pos, hstar_log, hstar_nn, hD_eq, hD_eq ▸ ENNReal.ofReal_lt_top,
    fun θ hθ => weak_duality_std hθ⟩

-- Theorem 3 for arbitrary location μ and scale σ > 0.

theorem theorem3_strong_duality {κ₀ μ σ : ℝ} (hκ : 1 < κ₀) (hσ : 0 < σ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlog : Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν) :
    ∃ θ_star ∈ Theta κ₀,
      (∀ᵐ x ∂ν, 0 < W_loc κ₀ μ σ x θ_star) ∧
      Integrable (fun x => Real.log (W_loc κ₀ μ σ x θ_star)) ν ∧
      0 ≤ ∫ x, Real.log (W_loc κ₀ μ σ x θ_star) ∂ν ∧
      D_slice κ₀ ν μ σ = ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ μ σ x θ_star) ∂ν) ∧
      D_slice κ₀ ν μ σ < ⊤ ∧
      (∀ θ ∈ Theta κ₀, dualObj κ₀ μ σ ν θ ≤ (D_slice κ₀ ν μ σ : EReal)) ∧
      dualObj κ₀ μ σ ν θ_star = (D_slice κ₀ ν μ σ : EReal) := by
  have hm : Measurable (affineMap μ σ) := by unfold affineMap; fun_prop
  haveI : IsProbabilityMeasure (ν.map (affineMap μ σ)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have hlog_std : Integrable (fun z : ℝ => Real.log (1 + z ^ 4)) (ν.map (affineMap μ σ)) :=
    integrable_log_one_add_pow_four_map_affine hlog μ σ hσ
  rcases strong_duality_std hκ hlog_std with
    ⟨θ_star, hθ_star, hpos_std, hlog_star_std, hnn_std, hD_eq_std, hD_lt_std, hweak_std⟩
  have hpos : ∀ᵐ x ∂ν, 0 < W_loc κ₀ μ σ x θ_star := by
    rw [ae_map_iff hm.aemeasurable (measurableSet_lt measurable_const (by unfold W; fun_prop))] at hpos_std
    exact hpos_std
  have hint : Integrable (fun x => Real.log (W_loc κ₀ μ σ x θ_star)) ν := by
    have hmeas : Measurable (fun z => Real.log (W κ₀ z θ_star)) :=
      Real.measurable_log.comp (by unfold W; fun_prop)
    rw [integrable_map_measure hmeas.aestronglyMeasurable hm.aemeasurable] at hlog_star_std
    exact hlog_star_std
  have hint_eq : ∫ z, Real.log (W κ₀ z θ_star) ∂(ν.map (affineMap μ σ)) =
      ∫ x, Real.log (W_loc κ₀ μ σ x θ_star) ∂ν := by
    have hmeas : Measurable (fun z => Real.log (W κ₀ z θ_star)) :=
      Real.measurable_log.comp (by unfold W; fun_prop)
    exact integral_map hm.aemeasurable hmeas.aestronglyMeasurable
  have hD_std : D_slice κ₀ ν μ σ = D_slice κ₀ (ν.map (affineMap μ σ)) 0 1 :=
    D_slice_standardize hσ ν
  have hD_eq : D_slice κ₀ ν μ σ = ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ μ σ x θ_star) ∂ν) := by
    rw [hD_std, hD_eq_std, hint_eq]
  have hnn : 0 ≤ ∫ x, Real.log (W_loc κ₀ μ σ x θ_star) ∂ν := hint_eq ▸ hnn_std
  refine ⟨θ_star, hθ_star, hpos, hint, hnn, hD_eq, hD_std ▸ hD_lt_std, fun θ hθ => ?_, ?_⟩
  · rw [dualObj_standardize hσ, hD_std]
    exact hweak_std θ hθ
  · unfold dualObj
    rw [if_pos ⟨hpos, hint⟩, hD_eq, EReal.coe_ennreal_ofReal, max_eq_left hnn]

-- Interior dual supremum formula (used for Lemma 4(1) LSC, Lemma 4(4) measurability, Theorem 7).

lemma W_interior_lower_bound {κ₀ : ℝ} (hκ : 1 < κ₀) {θ : Fin 3 → ℝ} (hθ : θ ∈ Theta κ₀)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (z : ℝ) :
    τ / 2 ≤ W κ₀ z ((1 - τ) • θ + τ • theta0 κ₀) := by
  rw [W_affine_comb κ₀ z θ (theta0 κ₀) (1 - τ) τ (by ring)]
  have h1 : 0 ≤ (1 - τ) * W κ₀ z θ := mul_nonneg (by linarith) (hθ.2 z)
  have h2 : 1 / 2 ≤ W κ₀ z (theta0 κ₀) := by
    rw [← W_theta0_ge_half hκ z]
    have : 0 ≤ z ^ 4 / (2 * κ₀) := by positivity
    linarith
  nlinarith

lemma integrable_log_W_loc_interior {κ₀ μ σ : ℝ} (hκ : 1 < κ₀) (hσ : 0 < σ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlog : Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν)
    {θ : Fin 3 → ℝ} (hθ : θ ∈ Theta κ₀) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Integrable (fun x => Real.log (W_loc κ₀ μ σ x ((1 - τ) • θ + τ • theta0 κ₀))) ν := by
  have hm : Measurable (affineMap μ σ) := by unfold affineMap; fun_prop
  haveI : IsProbabilityMeasure (ν.map (affineMap μ σ)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have hlog_std := integrable_log_one_add_pow_four_map_affine hlog μ σ hσ
  have hU_std := integrable_U_bound (κ₀ := κ₀) hlog_std
  let θ_int := (1 - τ) • θ + τ • theta0 κ₀
  have hθ_int : θ_int ∈ Theta κ₀ :=
    convex_Theta κ₀ hθ (theta0_mem_Theta hκ) (by linarith) hτ0.le (by ring)
  have hmeas_z : Measurable (fun z => Real.log (W κ₀ z θ_int)) :=
    Real.measurable_log.comp (by unfold W; fun_prop)
  have hint_std : Integrable (fun z => Real.log (W κ₀ z θ_int)) (ν.map (affineMap μ σ)) := by
    refine ((hU_std.norm).add (integrable_const |Real.log (τ / 2)|)).mono'
      hmeas_z.aestronglyMeasurable ?_
    filter_upwards with z
    have hlo_W : τ / 2 ≤ W κ₀ z θ_int := W_interior_lower_bound hκ hθ hτ0 hτ1 z
    have hpos_W : 0 < W κ₀ z θ_int := lt_of_lt_of_le (half_pos hτ0) hlo_W
    have hlo : Real.log (τ / 2) ≤ Real.log (W κ₀ z θ_int) := Real.log_le_log (half_pos hτ0) hlo_W
    have hhi : Real.log (W κ₀ z θ_int) ≤ U_bound κ₀ z := log_W_le_U_bound hκ hθ_int hpos_W
    rw [Real.norm_eq_abs]
    show |Real.log (W κ₀ z θ_int)| ≤ |U_bound κ₀ z| + |Real.log (τ / 2)|
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (τ / 2)), abs_nonneg (U_bound κ₀ z)]
    · linarith [le_abs_self (U_bound κ₀ z), abs_nonneg (Real.log (τ / 2))]
  rw [integrable_map_measure hmeas_z.aestronglyMeasurable hm.aemeasurable] at hint_std
  exact hint_std

lemma D_slice_eq_iSup_interior {κ₀ μ σ : ℝ} (hκ : 1 < κ₀) (hσ : 0 < σ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlog : Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν) :
    D_slice κ₀ ν μ σ =
      ⨆ (θ ∈ Theta κ₀) (τ ∈ Ioo (0 : ℝ) 1),
        ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ μ σ x ((1 - τ) • θ + τ • theta0 κ₀)) ∂ν) := by
  rcases theorem3_strong_duality hκ hσ hlog with
    ⟨θ_star, hθ_star, hpos, hint, hnn, hD_eq, _, hweak, _⟩
  apply le_antisymm
  · rw [hD_eq]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    by_cases hδ_top : δ = ⊤
    · subst hδ_top; simp
    have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ_top
    let τ : ℝ := (1 - Real.exp (-δ.toReal)) / 2
    have hexp_lt : Real.exp (-δ.toReal) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hτ0 : 0 < τ := by simp only [τ]; linarith
    have hτ1 : τ < 1 := by simp only [τ]; linarith [Real.exp_pos (-δ.toReal)]
    have h1τ_ge : Real.exp (-δ.toReal) ≤ 1 - τ := by simp only [τ]; linarith
    have hlog_ge : -δ.toReal ≤ Real.log (1 - τ) := by
      rw [← Real.log_exp (-δ.toReal)]
      exact Real.log_le_log (Real.exp_pos _) h1τ_ge
    let θ_τ := (1 - τ) • θ_star + τ • theta0 κ₀
    have hint_τ := integrable_log_W_loc_interior (μ := μ) hκ hσ hlog hθ_star hτ0 hτ1
    have hpt_le : ∀ᵐ x ∂ν, Real.log (1 - τ) + Real.log (W_loc κ₀ μ σ x θ_star) ≤
        Real.log (W_loc κ₀ μ σ x θ_τ) := by
      filter_upwards [hpos] with x hx
      have h1τ : 0 < 1 - τ := by linarith
      have hW_ge : (1 - τ) * W_loc κ₀ μ σ x θ_star ≤ W_loc κ₀ μ σ x θ_τ := by
        unfold W_loc
        rw [W_affine_comb κ₀ _ θ_star (theta0 κ₀) (1 - τ) τ (by ring)]
        have h2 : 0 ≤ τ * W κ₀ ((x - μ) / σ) (theta0 κ₀) :=
          mul_nonneg hτ0.le ((theta0_mem_Theta hκ).2 _)
        linarith
      calc Real.log (1 - τ) + Real.log (W_loc κ₀ μ σ x θ_star)
          = Real.log ((1 - τ) * W_loc κ₀ μ σ x θ_star) := (Real.log_mul h1τ.ne' hx.ne').symm
        _ ≤ Real.log (W_loc κ₀ μ σ x θ_τ) := Real.log_le_log (mul_pos h1τ hx) hW_ge
    have hint_le : Real.log (1 - τ) + ∫ x, Real.log (W_loc κ₀ μ σ x θ_star) ∂ν ≤
        ∫ x, Real.log (W_loc κ₀ μ σ x θ_τ) ∂ν := by
      have hadd_int : Integrable (fun x => Real.log (1 - τ) + Real.log (W_loc κ₀ μ σ x θ_star)) ν :=
        (integrable_const _).add hint
      have h := integral_mono_ae hadd_int hint_τ hpt_le
      rw [integral_add (integrable_const _) hint, integral_const] at h
      simpa [Measure.real] using h
    have hle_real : ∫ x, Real.log (W_loc κ₀ μ σ x θ_star) ∂ν ≤
        ∫ x, Real.log (W_loc κ₀ μ σ x θ_τ) ∂ν + δ.toReal := by linarith
    have hsup_ge : ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ μ σ x θ_τ) ∂ν) ≤
        ⨆ (θ ∈ Theta κ₀) (τ ∈ Ioo (0 : ℝ) 1),
          ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ μ σ x ((1 - τ) • θ + τ • theta0 κ₀)) ∂ν) :=
      le_iSup₂_of_le θ_star hθ_star (le_iSup₂_of_le τ ⟨hτ0, hτ1⟩ le_rfl)
    calc ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ μ σ x θ_star) ∂ν)
        ≤ ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ μ σ x θ_τ) ∂ν + δ.toReal) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ ≤ ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ μ σ x θ_τ) ∂ν) + ENNReal.ofReal δ.toReal :=
          ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ μ σ x θ_τ) ∂ν) + δ := by
          rw [ENNReal.ofReal_toReal hδ_top]
      _ ≤ (⨆ (θ ∈ Theta κ₀) (τ ∈ Ioo (0 : ℝ) 1),
            ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ μ σ x ((1 - τ) • θ + τ • theta0 κ₀)) ∂ν)) + δ :=
          add_le_add_right hsup_ge δ
  · refine iSup₂_le fun θ hθ => iSup₂_le fun τ hτ => ?_
    let θ_τ := (1 - τ) • θ + τ • theta0 κ₀
    have hθ_τ : θ_τ ∈ Theta κ₀ :=
      convex_Theta κ₀ hθ (theta0_mem_Theta hκ) (by linarith [hτ.2]) hτ.1.le (by ring)
    have hpos_τ : ∀ᵐ x ∂ν, 0 < W_loc κ₀ μ σ x θ_τ :=
      ae_of_all _ fun x => lt_of_lt_of_le (half_pos hτ.1) (W_interior_lower_bound hκ hθ hτ.1 hτ.2 _)
    have hint_τ := integrable_log_W_loc_interior (μ := μ) hκ hσ hlog hθ hτ.1 hτ.2
    have hw := hweak θ_τ hθ_τ
    unfold dualObj at hw
    rw [if_pos ⟨hpos_τ, hint_τ⟩] at hw
    by_cases h0 : 0 ≤ ∫ x, Real.log (W_loc κ₀ μ σ x θ_τ) ∂ν
    · have hcoe : ((∫ x, Real.log (W_loc κ₀ μ σ x θ_τ) ∂ν : ℝ) : EReal) =
          (ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ μ σ x θ_τ) ∂ν) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left h0]
      rw [hcoe, EReal.coe_ennreal_le_coe_ennreal_iff] at hw
      exact hw
    · push_neg at h0
      rw [ENNReal.ofReal_of_nonpos h0.le]
      exact zero_le _

-- Lemma 4(1): Continuity of (μ, σ) ↦ D_slice κ₀ ν μ σ on ℝ × (0, ∞).

lemma continuousOn_integral_log_W_loc_interior {κ₀ : ℝ} (hκ : 1 < κ₀)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlog : Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν)
    {θ : Fin 3 → ℝ} (hθ : θ ∈ Theta κ₀) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ContinuousOn (fun p : ℝ × ℝ =>
      ∫ x, Real.log (W_loc κ₀ p.1 p.2 x ((1 - τ) • θ + τ • theta0 κ₀)) ∂ν)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  let θ_int := (1 - τ) • θ + τ • theta0 κ₀
  have hθ_int : θ_int ∈ Theta κ₀ :=
    convex_Theta κ₀ hθ (theta0_mem_Theta hκ) (by linarith) hτ0.le (by ring)
  intro p₀ hp₀
  have hσ₀ : 0 < p₀.2 := hp₀.2
  -- Work on the compact neighborhood N = [p₀.1 - 1, p₀.1 + 1] × [p₀.2 / 2, p₀.2 + 1].
  let N : Set (ℝ × ℝ) := Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ Icc (p₀.2 / 2) (p₀.2 + 1)
  have hN_nhds : N ∈ 𝓝 p₀ := by
    refine IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_Ioo) ?_ |> fun h =>
      mem_of_superset h (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcont_N : Continuous (fun q : N =>
      ∫ x, Real.log (W_loc κ₀ q.1.1 q.1.2 x θ_int) ∂ν) := by
    let M : ℝ := |p₀.1| + 1
    let smin : ℝ := p₀.2 / 2
    have hsmin_pos : 0 < smin := half_pos hσ₀
    have hM_nn : 0 ≤ M := by positivity
    let C0 : ℝ := (1 + 8 * (M / smin) ^ 4) + 8 / smin ^ 4
    have hC0_pos : 0 < C0 := by positivity
    let C1 : ℝ := |Real.log (4 * κ₀ / (κ₀ - 1))| + Real.log C0 + |Real.log (τ / 2)|
    let bound : ℝ → ℝ := fun x => C1 + Real.log (1 + x ^ 4)
    have hbound_int : Integrable bound ν := (integrable_const C1).add hlog
    refine continuous_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro q
      have hmeas : Measurable (fun x => Real.log (W_loc κ₀ q.1.1 q.1.2 x θ_int)) :=
        Real.measurable_log.comp (by unfold W_loc W; fun_prop)
      exact hmeas.aestronglyMeasurable
    · intro q
      filter_upwards with x
      have hq1 : |q.1.1| ≤ M := by
        have h1 := q.2.1.1
        have h2 := q.2.1.2
        rw [abs_le]
        constructor <;> linarith [le_abs_self p₀.1, neg_abs_le p₀.1]
      have hq2 : smin ≤ q.1.2 := q.2.2.1
      have hq2_pos : 0 < q.1.2 := lt_of_lt_of_le hsmin_pos hq2
      let z : ℝ := (x - q.1.1) / q.1.2
      have hW_lo : τ / 2 ≤ W κ₀ z θ_int := W_interior_lower_bound hκ hθ hτ0 hτ1 z
      have hW_pos : 0 < W κ₀ z θ_int := lt_of_lt_of_le (half_pos hτ0) hW_lo
      have hlog_lo : Real.log (τ / 2) ≤ Real.log (W κ₀ z θ_int) :=
        Real.log_le_log (half_pos hτ0) hW_lo
      have hlog_hi : Real.log (W κ₀ z θ_int) ≤ U_bound κ₀ z :=
        log_W_le_U_bound hκ hθ_int hW_pos
      have hz4_le : 1 + z ^ 4 ≤ C0 * (1 + x ^ 4) := by
        have hpow : z ^ 4 ≤ 8 * (x / q.1.2) ^ 4 + 8 * (q.1.1 / q.1.2) ^ 4 := by
          have hsplit : z = x / q.1.2 + (-q.1.1 / q.1.2) := by simp only [z]; ring
          rw [hsplit]
          have h2 : ∀ u v : ℝ, (u + v) ^ 4 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
            intro u v
            have hsq : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
            have hsq2 : ((u + v) ^ 2) ^ 2 ≤ (2 * u ^ 2 + 2 * v ^ 2) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hsq 2
            have hsq3 : (2 * u ^ 2 + 2 * v ^ 2) ^ 2 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
              nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
            nlinarith
          have hneg : (-q.1.1 / q.1.2) ^ 4 = (q.1.1 / q.1.2) ^ 4 := by ring
          simpa [hneg] using h2 (x / q.1.2) (-q.1.1 / q.1.2)
        have hratio1 : (q.1.1 / q.1.2) ^ 4 ≤ (M / smin) ^ 4 := by
          have habs : |q.1.1 / q.1.2| ≤ M / smin := by
            rw [abs_div, abs_of_pos hq2_pos]
            exact div_le_div₀ hM_nn hq1 hsmin_pos hq2
          have h4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
          have heq : |q.1.1 / q.1.2| ^ 4 = (q.1.1 / q.1.2) ^ 4 := by
            calc |q.1.1 / q.1.2| ^ 4 = (|q.1.1 / q.1.2| ^ 2) ^ 2 := by ring
              _ = ((q.1.1 / q.1.2) ^ 2) ^ 2 := by rw [sq_abs]
              _ = (q.1.1 / q.1.2) ^ 4 := by ring
          rwa [heq] at h4
        have hratio2 : (x / q.1.2) ^ 4 ≤ (1 / smin ^ 4) * x ^ 4 := by
          have hinv : 1 / q.1.2 ^ 4 ≤ 1 / smin ^ 4 :=
            one_div_le_one_div_of_le (pow_pos hsmin_pos 4) (pow_le_pow_left₀ hsmin_pos.le hq2 4)
          have heq : (x / q.1.2) ^ 4 = (1 / q.1.2 ^ 4) * x ^ 4 := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right hinv (by positivity)
        have hpos1 : 0 ≤ (1 + 8 * (M / smin) ^ 4) * x ^ 4 := by positivity
        have hpos2 : 0 ≤ 8 / smin ^ 4 := by positivity
        have h8 : 8 * (1 / smin ^ 4 * x ^ 4) = (8 / smin ^ 4) * x ^ 4 := by ring
        simp only [C0]
        nlinarith
      have hlog_z4 : Real.log (1 + z ^ 4) ≤ Real.log C0 + Real.log (1 + x ^ 4) := by
        calc Real.log (1 + z ^ 4) ≤ Real.log (C0 * (1 + x ^ 4)) :=
              Real.log_le_log (by positivity) hz4_le
          _ = Real.log C0 + Real.log (1 + x ^ 4) := Real.log_mul hC0_pos.ne' (by positivity)
      have hC0_ge1 : 1 ≤ C0 := by
        simp only [C0]
        have h1 : 0 ≤ 8 * (M / smin) ^ 4 := by positivity
        have h2 : 0 ≤ 8 / smin ^ 4 := by positivity
        linarith
      have hlogC0_nn : 0 ≤ Real.log C0 := Real.log_nonneg hC0_ge1
      have hlogx4_nn : 0 ≤ Real.log (1 + x ^ 4) := Real.log_nonneg (by nlinarith [sq_nonneg (x ^ 2)])
      rw [Real.norm_eq_abs, abs_le]
      change -(C1 + Real.log (1 + x ^ 4)) ≤ Real.log (W κ₀ z θ_int) ∧
        Real.log (W κ₀ z θ_int) ≤ C1 + Real.log (1 + x ^ 4)
      simp only [C1, U_bound] at hlog_hi ⊢
      constructor
      · linarith [neg_abs_le (Real.log (τ / 2)), abs_nonneg (Real.log (4 * κ₀ / (κ₀ - 1)))]
      · linarith [le_abs_self (Real.log (4 * κ₀ / (κ₀ - 1))), abs_nonneg (Real.log (τ / 2))]
    · filter_upwards with x
      refine Continuous.log ?_ ?_
      · have hc1 : Continuous (fun q : N => q.1.1) := continuous_fst.comp continuous_subtype_val
        have hc2 : Continuous (fun q : N => q.1.2) := continuous_snd.comp continuous_subtype_val
        have hdiv : Continuous (fun q : N => (x - q.1.1) / q.1.2) :=
          (continuous_const.sub hc1).div hc2 fun q => (lt_of_lt_of_le hsmin_pos q.2.2.1).ne'
        exact (W_continuous_z κ₀ θ_int).comp hdiv
      · intro q
        exact (lt_of_lt_of_le (half_pos hτ0) (W_interior_lower_bound hκ hθ hτ0 hτ1 _)).ne'
  have hcont_on_N : ContinuousOn (fun p : ℝ × ℝ =>
      ∫ x, Real.log (W_loc κ₀ p.1 p.2 x θ_int) ∂ν) N :=
    continuousOn_iff_continuous_restrict.mpr hcont_N
  have hcont_at : ContinuousAt (fun p : ℝ × ℝ =>
      ∫ x, Real.log (W_loc κ₀ p.1 p.2 x θ_int) ∂ν) p₀ :=
    hcont_on_N.continuousAt hN_nhds
  exact hcont_at.continuousWithinAt

lemma continuousOn_D_slice {κ₀ : ℝ} (hκ : 1 < κ₀)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlog : Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν) :
    ContinuousOn (fun p : ℝ × ℝ => D_slice κ₀ ν p.1 p.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  intro p₀ hp₀
  have hσ₀ : 0 < p₀.2 := hp₀.2
  -- Show ContinuousAt at p₀ using tendsto_order on ℝ≥0∞.
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hnhds_dom : (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ∈ 𝓝 p₀ := hopen.mem_nhds hp₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_order]
  constructor
  · -- Lower semicontinuity: for every a < D_slice(p₀), eventually a < D_slice(p).
    intro a ha
    rw [D_slice_eq_iSup_interior hκ hσ₀ hlog] at ha
    simp only [lt_iSup_iff] at ha
    rcases ha with ⟨θ, hθ, τ, hτ, ha_lt⟩
    have hcont_int := continuousOn_integral_log_W_loc_interior hκ hlog hθ hτ.1 hτ.2 p₀ hp₀
    have hcont_at : ContinuousAt (fun p : ℝ × ℝ =>
        ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ p.1 p.2 x ((1 - τ) • θ + τ • theta0 κ₀)) ∂ν)) p₀ :=
      ENNReal.continuous_ofReal.continuousAt.comp (hcont_int.continuousAt hnhds_dom)
    have hev := hcont_at.eventually (lt_mem_nhds ha_lt)
    filter_upwards [hev, hnhds_dom] with p hp hdom
    have hle : ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ p.1 p.2 x ((1 - τ) • θ + τ • theta0 κ₀)) ∂ν) ≤
        D_slice κ₀ ν p.1 p.2 := by
      rw [D_slice_eq_iSup_interior hκ hdom.2 hlog]
      exact le_iSup₂_of_le θ hθ (le_iSup₂_of_le τ hτ le_rfl)
    exact lt_of_lt_of_le hp hle
  · -- Upper semicontinuity: for every b > D_slice(p₀), eventually D_slice(p) < b.
    intro b hb
    have hD_lt_top : D_slice κ₀ ν p₀.1 p₀.2 < ⊤ :=
      (theorem3_strong_duality hκ hσ₀ hlog).choose_spec.2.2.2.2.2.1
    -- Pick lam ∈ InSlice κ₀ p₀.1 p₀.2 with klDiv ν lam < b.
    have hex_lam : ∃ lam : Measure ℝ, InSlice κ₀ p₀.1 p₀.2 lam ∧ InformationTheory.klDiv ν lam < b := by
      have hb' : D_slice κ₀ ν p₀.1 p₀.2 < b := hb
      unfold D_slice at hb'
      rw [sInf_lt_iff] at hb'
      rcases hb' with ⟨d, ⟨lam, hlam, rfl⟩, hd⟩
      exact ⟨lam, hlam, hd⟩
    rcases hex_lam with ⟨lam, hlam, hkl_lt⟩
    have hkl_lt_top : InformationTheory.klDiv ν lam < ⊤ := lt_of_lt_of_le hkl_lt le_top
    -- Pick ε ∈ (0, 1) small enough that klDiv ν lam + ENNReal.ofReal (-log (1 - ε)) < b.
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        InformationTheory.klDiv ν lam + ENNReal.ofReal (-Real.log (1 - ε)) < b := by
      have hlim : Tendsto (fun ε : ℝ => InformationTheory.klDiv ν lam + ENNReal.ofReal (-Real.log (1 - ε)))
          (𝓝[>] (0 : ℝ)) (nhds (InformationTheory.klDiv ν lam)) := by
        have h1 : Tendsto (fun ε : ℝ => -Real.log (1 - ε)) (𝓝[>] (0 : ℝ)) (nhds 0) := by
          have hc : ContinuousAt (fun ε : ℝ => -Real.log (1 - ε)) 0 := by
            refine ContinuousAt.neg ?_
            have hsub : ContinuousAt (fun ε : ℝ => (1 : ℝ) - ε) 0 :=
              continuousAt_const.sub continuousAt_id
            exact (Real.continuousAt_log (by norm_num)).comp hsub
          simpa using hc.continuousWithinAt.tendsto
        have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal (-Real.log (1 - ε))) (𝓝[>] (0 : ℝ)) (nhds 0) := by
          simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
        simpa using (tendsto_const_nhds (x := InformationTheory.klDiv ν lam)).add h2
      have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          InformationTheory.klDiv ν lam + ENNReal.ofReal (-Real.log (1 - ε)) < b :=
        hlim.eventually (gt_mem_nhds hkl_lt)
      have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε ∧ ε < 1 :=
        eventually_nhdsWithin_of_forall (fun _ hx => hx) |>.and
          (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))
      rcases (hev1.and hev2).exists with ⟨ε, hlt, hε0, hε1⟩
      exact ⟨ε, hε0, hε1, hlt⟩
    rcases hex_eps with ⟨ε, hε0, hε1, hkl_eps_lt⟩
    rcases hlam with ⟨hprob, h4, hmean, hvar, hkurt⟩
    haveI : IsProbabilityMeasure lam := hprob
    have hkurt4 : fourthCentral lam ≤ κ₀ * p₀.2 ^ 4 := by
      unfold kurtosis at hkurt
      rw [hvar] at hkurt
      have := (div_le_iff₀ (by positivity : 0 < (p₀.2 ^ 2) ^ 2)).mp hkurt
      linarith
    -- Define m(p) and r²(p) continuously in p = (μ, σ) near p₀.
    let m_fn : ℝ × ℝ → ℝ := fun p => p₀.1 + (p.1 - p₀.1) / ε
    let r2_fn : ℝ × ℝ → ℝ := fun p =>
      (p.2 ^ 2 - (1 - ε) * p₀.2 ^ 2) / ε - (1 - ε) / ε * (p₀.1 - p.1) ^ 2 - (m_fn p - p.1) ^ 2
    have hm_cont : Continuous m_fn := by unfold m_fn; fun_prop
    have hr2_cont : Continuous r2_fn := by unfold r2_fn m_fn; fun_prop
    have hr2_p₀ : r2_fn p₀ = p₀.2 ^ 2 := by
      simp only [r2_fn, m_fn, sub_self, zero_div, add_zero, sq, mul_zero, sub_zero]
      field_simp [hε0.ne']
      ring
    have hr2_pos_ev : ∀ᶠ p in 𝓝 p₀, 0 < r2_fn p :=
      hr2_cont.continuousAt.eventually (by rw [hr2_p₀]; exact lt_mem_nhds (pow_pos hσ₀ 2))
    -- Express the fourth central moment of the mixture continuously in p.
    have h1_lam := integrable_id_of_pow_four h4
    have h2_lam := integrable_sq_of_pow_four h4
    have h3_lam := integrable_cube_of_pow_four h4
    have hpoly4 : ∀ μ : ℝ, ∫ x, (x - μ) ^ 4 ∂lam =
        fourthCentral lam + 4 * (p₀.1 - μ) * ∫ x, (x - p₀.1) ^ 3 ∂lam +
          6 * (p₀.1 - μ) ^ 2 * p₀.2 ^ 2 + (p₀.1 - μ) ^ 4 := by
      intro μ
      have hexp : (fun x : ℝ => (x - μ) ^ 4) =
          fun x => (x - p₀.1) ^ 4 + (4 * (p₀.1 - μ)) * (x - p₀.1) ^ 3 +
            (6 * (p₀.1 - μ) ^ 2) * (x - p₀.1) ^ 2 + (4 * (p₀.1 - μ) ^ 3) * (x - p₀.1) +
            (p₀.1 - μ) ^ 4 := by ext x; ring
      have ha := integrable_sub_pow_four_of_pow_four h4 p₀.1
      have hb : Integrable (fun x : ℝ => (x - p₀.1) ^ 3) lam := by
        have heq : (fun x : ℝ => (x - p₀.1) ^ 3) =
            fun x => x ^ 3 - (3 * p₀.1) * x ^ 2 + (3 * p₀.1 ^ 2) * x - p₀.1 ^ 3 := by ext x; ring
        rw [heq]
        exact ((h3_lam.sub (h2_lam.const_mul _)).add (h1_lam.const_mul _)).sub (integrable_const _)
      have hc := integrable_sub_sq_of_pow_four h4 p₀.1
      have hd : Integrable (fun x : ℝ => x - p₀.1) lam := h1_lam.sub (integrable_const _)
      have hab : Integrable (fun x : ℝ => (x - p₀.1) ^ 4 + (4 * (p₀.1 - μ)) * (x - p₀.1) ^ 3) lam :=
        ha.add (hb.const_mul _)
      have habc : Integrable (fun x : ℝ => (x - p₀.1) ^ 4 + (4 * (p₀.1 - μ)) * (x - p₀.1) ^ 3 +
          (6 * (p₀.1 - μ) ^ 2) * (x - p₀.1) ^ 2) lam := hab.add (hc.const_mul _)
      have habcd : Integrable (fun x : ℝ => (x - p₀.1) ^ 4 + (4 * (p₀.1 - μ)) * (x - p₀.1) ^ 3 +
          (6 * (p₀.1 - μ) ^ 2) * (x - p₀.1) ^ 2 + (4 * (p₀.1 - μ) ^ 3) * (x - p₀.1)) lam :=
        habc.add (hd.const_mul _)
      rw [hexp, integral_add habcd (integrable_const _), integral_add habc (hd.const_mul _),
        integral_add hab (hc.const_mul _), integral_add ha (hb.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
      have hmean0 : ∫ x, (x - p₀.1) ∂lam = 0 := by
        rw [integral_sub h1_lam (integrable_const _), integral_const]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        change mean lam - p₀.1 = 0; linarith
      have hvar0 : ∫ x, (x - p₀.1) ^ 2 ∂lam = p₀.2 ^ 2 := by rw [← hmean]; exact hvar
      have hfourth0 : ∫ x, (x - p₀.1) ^ 4 ∂lam = fourthCentral lam := by rw [← hmean]; rfl
      rw [hmean0, hvar0, hfourth0]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      ring
    let K_fn : ℝ × ℝ → ℝ := fun p =>
      ((1 - ε) * (fourthCentral lam + 4 * (p₀.1 - p.1) * ∫ x, (x - p₀.1) ^ 3 ∂lam +
          6 * (p₀.1 - p.1) ^ 2 * p₀.2 ^ 2 + (p₀.1 - p.1) ^ 4) +
        ε * (((m_fn p - Real.sqrt (r2_fn p) - p.1) ^ 4 +
          (m_fn p + Real.sqrt (r2_fn p) - p.1) ^ 4) / 2)) - κ₀ * p.2 ^ 4
    have hK_cont : Continuous K_fn := by
      unfold K_fn
      have hr : Continuous (fun p => Real.sqrt (r2_fn p)) := Real.continuous_sqrt.comp hr2_cont
      fun_prop
    have hK_p₀ : K_fn p₀ < 0 := by
      have hsqrt : Real.sqrt (r2_fn p₀) = p₀.2 := by rw [hr2_p₀, Real.sqrt_sq hσ₀.le]
      have hm0 : m_fn p₀ = p₀.1 := by simp [m_fn]
      have hval : K_fn p₀ = (1 - ε) * fourthCentral lam + ε * p₀.2 ^ 4 - κ₀ * p₀.2 ^ 4 := by
        simp only [K_fn, sub_self, hm0, hsqrt, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
          zero_pow (by norm_num : 4 ≠ 0), add_zero]
        ring
      rw [hval]
      have hσ4 : 0 < p₀.2 ^ 4 := pow_pos hσ₀ 4
      have h1 : (1 - ε) * fourthCentral lam ≤ (1 - ε) * (κ₀ * p₀.2 ^ 4) :=
        mul_le_mul_of_nonneg_left hkurt4 (by linarith)
      have h2 : ε * p₀.2 ^ 4 < ε * (κ₀ * p₀.2 ^ 4) := mul_lt_mul_of_pos_left (by nlinarith) hε0
      linarith
    have hK_neg_ev : ∀ᶠ p in 𝓝 p₀, K_fn p < 0 :=
      hK_cont.continuousAt.eventually (gt_mem_nhds hK_p₀)
    filter_upwards [hnhds_dom, hr2_pos_ev, hK_neg_ev] with p hdom hr2_pos hK_neg
    let r : ℝ := Real.sqrt (r2_fn p)
    let eta_p := symTwoPoint (m_fn p) r
    haveI : IsProbabilityMeasure eta_p := isProbabilityMeasure_symTwoPoint (m_fn p) r
    let lam_p := ENNReal.ofReal (1 - ε) • lam + ENNReal.ofReal ε • eta_p
    have hmom := symTwoPoint_mix_moments h4 hε0.le hε1.le (m_fn p) r
    rcases hmom with ⟨hprob_p, h4_p, hmean_p, hvar_p, hfourth_p⟩
    have hmean_eq : mean lam_p = p.1 := by
      rw [hmean_p, hmean]
      simp only [m_fn]
      field_simp [hε0.ne']
      ring
    have hvar_eq : variance lam_p = p.2 ^ 2 := by
      rw [hvar_p, hmean, hvar, hmean_eq]
      have hr_sq : r ^ 2 = r2_fn p := Real.sq_sqrt hr2_pos.le
      rw [hr_sq]
      simp only [r2_fn]
      field_simp [hε0.ne']
      ring
    have hkurt_le : kurtosis lam_p ≤ κ₀ := by
      unfold kurtosis
      rw [hvar_eq, div_le_iff₀ (pow_pos (pow_pos hdom.2 2) 2), hfourth_p, hmean_eq, hpoly4 p.1]
      have hK_eq : (1 - ε) * (fourthCentral lam + 4 * (p₀.1 - p.1) * ∫ x, (x - p₀.1) ^ 3 ∂lam +
          6 * (p₀.1 - p.1) ^ 2 * p₀.2 ^ 2 + (p₀.1 - p.1) ^ 4) +
        ε * ((m_fn p - r - p.1) ^ 4 + (m_fn p + r - p.1) ^ 4) / 2 - κ₀ * p.2 ^ 4 = K_fn p := by
        simp only [K_fn, r]; ring
      linarith
    have hslice_p : InSlice κ₀ p.1 p.2 lam_p := ⟨hprob_p, h4_p, hmean_eq, hvar_eq, hkurt_le⟩
    calc D_slice κ₀ ν p.1 p.2
        ≤ InformationTheory.klDiv ν lam_p := D_slice_le hslice_p
      _ ≤ InformationTheory.klDiv ν lam + ENNReal.ofReal (-Real.log (1 - ε)) :=
          klDiv_convex_mix_le ν lam eta_p hε0 hε1
      _ < b := hkl_eps_lt

-- Lemma 4(2): Exact closed form for D_slice(δ_{-u}; 0, 1) and universal ceiling D_infty(κ₀).

noncomputable def D_infty (κ₀ : ℝ) : ℝ :=
  Real.log (2 / (1 + Real.sqrt ((κ₀ - 1) / (κ₀ + 3))))

lemma klDiv_dirac (y : ℝ) (lam : Measure ℝ) [IsProbabilityMeasure lam] :
    InformationTheory.klDiv (Measure.dirac y) lam =
      if lam {y} = 0 then ⊤ else ENNReal.ofReal (-Real.log (lam {y}).toReal) := by
  split_ifs with h0
  · refine InformationTheory.klDiv_of_not_ac fun hac => ?_
    have h1 := hac h0
    simp at h1
  · have hpos : 0 < (lam {y}).toReal := ENNReal.toReal_pos h0 (measure_ne_top lam {y})
    have hsmul : ENNReal.ofReal (lam {y}).toReal • Measure.dirac y ≤ lam := by
      refine Measure.le_iff.mpr fun s _ => ?_
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply y, ENNReal.ofReal_toReal (measure_ne_top lam {y})]
      by_cases hy : y ∈ s
      · simp only [indicator_of_mem hy, Pi.one_apply, mul_one]
        exact measure_mono (Set.singleton_subset_iff.mpr hy)
      · simp [hy]
    have hle := klDiv_le_neg_log_of_smul_le hpos hsmul
    -- Reverse inequality from exact Radon-Nikodym derivative at y.
    have hac : Measure.dirac y ≪ lam := by
      refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
      rw [Measure.dirac_apply y]
      by_cases hy : y ∈ s
      · exfalso
        exact h0 (le_antisymm (le_trans (measure_mono (Set.singleton_subset_iff.mpr hy)) hs.le) (zero_le _))
      · simp [hy]
    have hge : ENNReal.ofReal (-Real.log (lam {y}).toReal) ≤
        InformationTheory.klDiv (Measure.dirac y) lam := by
      by_cases htop : InformationTheory.klDiv (Measure.dirac y) lam = ⊤
      · rw [htop]; exact le_top
      rw [← ne_eq, InformationTheory.klDiv_ne_top_iff] at htop
      have hwd := Measure.withDensity_rnDeriv_eq (Measure.dirac y) lam hac
      have hsing : (Measure.dirac y).rnDeriv lam y * lam {y} = 1 := by
        have h1 : (lam.withDensity ((Measure.dirac y).rnDeriv lam)) {y} = 1 := by
          rw [hwd]; simp
        rw [withDensity_apply _ (measurableSet_singleton y), lintegral_singleton] at h1
        exact h1
      have hrn_lt : (Measure.dirac y).rnDeriv lam y < ⊤ := by
        by_contra hinf
        rw [not_lt, top_le_iff] at hinf
        rw [hinf, ENNReal.top_mul h0] at hsing
        exact ENNReal.top_ne_one hsing
      have hrn_toReal : ((Measure.dirac y).rnDeriv lam y).toReal = ((lam {y}).toReal)⁻¹ := by
        have hmul : ((Measure.dirac y).rnDeriv lam y).toReal * (lam {y}).toReal = 1 := by
          have := congrArg ENNReal.toReal hsing
          rw [ENNReal.toReal_mul, ENNReal.toReal_one] at this
          exact this
        exact eq_inv_of_mul_eq_one_left hmul
      rw [InformationTheory.klDiv_of_ac_of_integrable hac htop.2]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, add_sub_cancel_right,
        integral_dirac, llr_def, hrn_toReal, Real.log_inv]
      exact le_rfl
    exact le_antisymm hle hge

-- Explicit feasible slice measure with atom p at -u (for constructing witnesses in Lemma 4(2) & 4(3)).

lemma exists_inSlice_with_atom {κ₀ u p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hvar_cond : p * (1 + u ^ 2) ≤ 1)
    (hkurt_cond : p * (κ₀ + u ^ 2 * (u ^ 2 - 2)) ≤ κ₀ - 1) :
    ∃ lam : Measure ℝ, InSlice κ₀ 0 1 lam ∧ ENNReal.ofReal p ≤ lam {-u} := by
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hnum_pos : 0 < 1 - p * u ^ 2 := by nlinarith
  let r : ℝ := Real.sqrt ((1 - p * u ^ 2) / (1 - p))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hnum_pos h1mp)
  have hr_sq : r ^ 2 = (1 - p * u ^ 2) / (1 - p) := Real.sq_sqrt (div_nonneg hnum_pos.le h1mp.le)
  let m_t : ℝ := p * u / (1 - p)
  have hm_sq_le : m_t ^ 2 ≤ r ^ 2 := by
    rw [hr_sq]
    simp only [m_t]
    rw [div_pow, div_le_div_iff₀ (pow_pos h1mp 2) h1mp]
    have : p ^ 2 * u ^ 2 ≤ (1 - p * u ^ 2) * (1 - p) := by nlinarith
    nlinarith
  have hm_abs_le : |m_t| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr_pos.le]
    exact Real.sqrt_le_sqrt hm_sq_le
  let wp : ℝ := (1 + m_t / r) / 2
  let wm : ℝ := (1 - m_t / r) / 2
  have hdiv_abs : |m_t / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
    exact hm_abs_le
  have hwp0 : 0 ≤ wp := by simp only [wp]; linarith [(abs_le.mp hdiv_abs).1]
  have hwm0 : 0 ≤ wm := by simp only [wm]; linarith [(abs_le.mp hdiv_abs).2]
  have hwp_wm : wp + wm = 1 := by simp only [wp, wm]; ring
  let lam_t : Measure ℝ := ENNReal.ofReal wp • Measure.dirac r + ENNReal.ofReal wm • Measure.dirac (-r)
  have hprob_t : IsProbabilityMeasure lam_t := by
    constructor
    simp only [lam_t, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hwp0 hwm0, hwp_wm, ENNReal.ofReal_one]
  haveI : IsProbabilityMeasure lam_t := hprob_t
  let lam : Measure ℝ := ENNReal.ofReal p • Measure.dirac (-u) + ENNReal.ofReal (1 - p) • lam_t
  have hprob_lam : IsProbabilityMeasure lam := by
    have h := isProbabilityMeasure_convex_mix (Measure.dirac (-u)) lam_t (ε := 1 - p)
      h1mp.le (by linarith)
    simpa [sub_sub_cancel] using h
  haveI : IsProbabilityMeasure lam := hprob_lam
  have hint_t : ∀ f : ℝ → ℝ, Integrable f lam_t := fun f =>
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hint_t_eq : ∀ f : ℝ → ℝ, ∫ x, f x ∂lam_t = wp * f r + wm * f (-r) := fun f => by
    unfold lam_t
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hwp0, ENNReal.toReal_ofReal hwm0]
    simp [smul_eq_mul]
  have hint_lam : ∀ f : ℝ → ℝ, Integrable f lam := fun f =>
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hint_t f).smul_measure ENNReal.ofReal_ne_top)
  have hint_lam_eq : ∀ f : ℝ → ℝ, ∫ x, f x ∂lam = p * f (-u) + (1 - p) * (wp * f r + wm * f (-r)) :=
    fun f => by
      unfold lam
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
          ((hint_t f).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, hint_t_eq,
        ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal h1mp.le]
      simp [smul_eq_mul]
  have hmean_lam : mean lam = 0 := by
    unfold mean
    rw [hint_lam_eq]
    have h1 : wp * r + wm * (-r) = m_t := by
      simp only [wp, wm]
      field_simp [hr_pos.ne']
      ring
    rw [h1]
    simp only [m_t]
    field_simp [h1mp.ne']
    ring
  have hvar_lam : variance lam = 1 ^ 2 := by
    unfold variance
    rw [hmean_lam]
    simp only [sub_zero, one_pow]
    rw [hint_lam_eq]
    have h1 : wp * r ^ 2 + wm * (-r) ^ 2 = r ^ 2 := by
      have : (-r) ^ 2 = r ^ 2 := by ring
      rw [this, ← add_mul, hwp_wm, one_mul]
    rw [h1, hr_sq]
    field_simp [h1mp.ne']
    ring
  have hkurt_lam : kurtosis lam ≤ κ₀ := by
    unfold kurtosis fourthCentral
    rw [hvar_lam, hmean_lam]
    simp only [one_pow, div_one, sub_zero]
    rw [hint_lam_eq]
    have h1 : wp * r ^ 4 + wm * (-r) ^ 4 = (r ^ 2) ^ 2 := by
      have hneg : (-r) ^ 4 = r ^ 4 := by ring
      rw [hneg, ← add_mul, hwp_wm, one_mul]; ring
    rw [h1, hr_sq]
    have hneg_u : (-u) ^ 4 = u ^ 4 := by ring
    rw [hneg_u]
    have heq : p * u ^ 4 + (1 - p) * ((1 - p * u ^ 2) / (1 - p)) ^ 2 =
        (1 + p * u ^ 2 * (u ^ 2 - 2)) / (1 - p) := by
      field_simp [h1mp.ne']
      ring
    rw [heq, div_le_iff₀ h1mp]
    linarith
  refine ⟨lam, ⟨hprob_lam, hint_lam _, hmean_lam, hvar_lam, hkurt_lam⟩, ?_⟩
  simp only [lam, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_mem (mem_singleton _),
    Pi.one_apply, mul_one]
  exact le_self_add

lemma slice_atom_bounds {κ₀ u : ℝ} {lam : Measure ℝ} (hlam : InSlice κ₀ 0 1 lam) :
    let p := (lam {-u}).toReal
    p < 1 ∧ p * (1 + u ^ 2) ≤ 1 ∧ p * (κ₀ + u ^ 2 * (u ^ 2 - 2)) ≤ κ₀ - 1 := by
  intro p
  rcases hlam with ⟨hprob, h4, hmean, hvar, hkurt⟩
  haveI : IsProbabilityMeasure lam := hprob
  have hp_nn : 0 ≤ p := ENNReal.toReal_nonneg
  have hp_le1 : p ≤ 1 := by
    have h1 : lam {-u} ≤ lam univ := measure_mono (subset_univ _)
    rw [measure_univ] at h1
    simpa [p] using ENNReal.toReal_mono ENNReal.one_ne_top h1
  have hz_mean : ∫ z, z ∂lam = 0 := hmean
  have hz2_mean : ∫ z, z ^ 2 ∂lam = 1 := by
    have h : ∫ z, (z - 0) ^ 2 ∂lam = 1 ^ 2 := by rw [← hmean]; exact hvar
    simpa using h
  have hz4_le : ∫ z, z ^ 4 ∂lam ≤ κ₀ := by
    unfold kurtosis fourthCentral at hkurt
    rw [hvar, hmean] at hkurt
    simpa using hkurt
  have hp_lt1 : p < 1 := by
    by_contra hge
    have hp1 : p = 1 := le_antisymm hp_le1 (not_lt.mp hge)
    have hsing1 : lam {-u} = 1 := by
      have := congrArg ENNReal.ofReal hp1
      rwa [ENNReal.ofReal_toReal (measure_ne_top lam _), ENNReal.ofReal_one] at this
    have hcompl0 : lam {-u}ᶜ = 0 := by
      have hadd := measure_add_measure_compl (μ := lam) (measurableSet_singleton (-u))
      rw [hsing1, measure_univ] at hadd
      have hle0 : lam {-u}ᶜ ≤ 0 := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (by simpa using hadd.le)
      exact le_antisymm hle0 (zero_le _)
    have hae_eq : ∀ᵐ z ∂lam, z = -u := by
      rw [ae_iff]
      convert hcompl0 using 2
    have hvar0 : variance lam = 0 := by
      unfold variance
      have hm_eq : mean lam = -u := by
        unfold mean
        rw [integral_congr_ae hae_eq, integral_const]
        simp [Measure.real]
      rw [hm_eq]
      have hz0 : (fun z => (z - -u) ^ 2) =ᵐ[lam] fun _ => 0 := by
        filter_upwards [hae_eq] with z hz; simp [hz]
      rw [integral_congr_ae hz0, integral_zero]
    rw [hvar] at hvar0
    norm_num at hvar0
  have h1mp : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hcompl_meas : (lam {-u}ᶜ).toReal = 1 - p := by
    have hadd := measure_add_measure_compl (μ := lam) (measurableSet_singleton (-u))
    rw [measure_univ] at hadd
    have hto := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top lam _) (measure_ne_top lam _), ENNReal.toReal_one] at hto
    linarith
  have hcompl_ne0 : lam {-u}ᶜ ≠ 0 := by
    intro h0; rw [h0, ENNReal.toReal_zero] at hcompl_meas; linarith
  -- Decompose integrals over {-u} and {-u}ᶜ.
  let lam_c : Measure ℝ := lam.restrict {-u}ᶜ
  haveI : IsFiniteMeasure lam_c := inferInstance
  have hdecomp : ∀ {f : ℝ → ℝ}, Integrable f lam →
      ∫ z, f z ∂lam = p * f (-u) + ∫ z, f z ∂lam_c := by
    intro f hf
    have hs := measurableSet_singleton (-u)
    rw [← integral_add_compl hs hf, Measure.restrict_singleton, integral_smul_measure,
      integral_dirac, smul_eq_mul]
  have h1_lam := integrable_id_of_pow_four h4
  have h2_lam := integrable_sq_of_pow_four h4
  have hc1 : ∫ z, z ∂lam_c = p * u := by
    have h := hdecomp h1_lam
    rw [hz_mean] at h
    linarith
  have hc2 : ∫ z, z ^ 2 ∂lam_c = 1 - p * u ^ 2 := by
    have h := hdecomp h2_lam
    rw [hz2_mean] at h
    have : (-u) ^ 2 = u ^ 2 := by ring
    rw [this] at h
    linarith
  have hc4 : ∫ z, z ^ 4 ∂lam_c ≤ κ₀ - p * u ^ 4 := by
    have h := hdecomp h4
    have : (-u) ^ 4 = u ^ 4 := by ring
    rw [this] at h
    linarith
  have hlamc_univ : lam_c.real univ = 1 - p := by
    simp [lam_c, Measure.real, hcompl_meas]
  -- Variance nonnegativity on lam_c gives p * (1 + u^2) ≤ 1.
  have hvar_c : p * (1 + u ^ 2) ≤ 1 := by
    let m_c := p * u / (1 - p)
    have hnn : 0 ≤ ∫ z, (z - m_c) ^ 2 ∂lam_c := integral_nonneg fun z => sq_nonneg _
    have hsq_exp : (fun z : ℝ => (z - m_c) ^ 2) = fun z => z ^ 2 - (2 * m_c) * z + m_c ^ 2 := by
      ext z; ring
    have h1c := h1_lam.restrict (s := {-u}ᶜ)
    have h2c := h2_lam.restrict (s := {-u}ᶜ)
    have hab : Integrable (fun z : ℝ => z ^ 2 - (2 * m_c) * z) lam_c := h2c.sub (h1c.const_mul _)
    rw [hsq_exp, integral_add hab (integrable_const _), integral_sub h2c (h1c.const_mul _),
      integral_const_mul, integral_const, hlamc_univ, hc1, hc2, smul_eq_mul] at hnn
    have hsimp : (1 - p * u ^ 2) - 2 * m_c * (p * u) + (1 - p) * m_c ^ 2 =
        (1 - p * (1 + u ^ 2)) / (1 - p) := by
      simp only [m_c]
      field_simp [h1mp.ne']
      ring
    rw [hsimp, div_nonneg_iff] at hnn
    rcases hnn with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  -- Cauchy-Schwarz on z^2 under lam_c gives p * (κ₀ + u^2 * (u^2 - 2)) ≤ κ₀ - 1.
  have hkurt_c : p * (κ₀ + u ^ 2 * (u ^ 2 - 2)) ≤ κ₀ - 1 := by
    let v_c := (1 - p * u ^ 2) / (1 - p)
    have hnn : 0 ≤ ∫ z, (z ^ 2 - v_c) ^ 2 ∂lam_c := integral_nonneg fun z => sq_nonneg _
    have hsq_exp : (fun z : ℝ => (z ^ 2 - v_c) ^ 2) = fun z => z ^ 4 - (2 * v_c) * z ^ 2 + v_c ^ 2 := by
      ext z; ring
    have h2c := h2_lam.restrict (s := {-u}ᶜ)
    have h4c := h4.restrict (s := {-u}ᶜ)
    have hab : Integrable (fun z : ℝ => z ^ 4 - (2 * v_c) * z ^ 2) lam_c := h4c.sub (h2c.const_mul _)
    rw [hsq_exp, integral_add hab (integrable_const _), integral_sub h4c (h2c.const_mul _),
      integral_const_mul, integral_const, hlamc_univ, hc2, smul_eq_mul] at hnn
    have hle4 : (1 - p * u ^ 2) ^ 2 / (1 - p) ≤ ∫ z, z ^ 4 ∂lam_c := by
      have hsimp : 2 * v_c * (1 - p * u ^ 2) - (1 - p) * v_c ^ 2 = (1 - p * u ^ 2) ^ 2 / (1 - p) := by
        simp only [v_c]; field_simp [h1mp.ne']; ring
      linarith
    have hbound : (1 - p * u ^ 2) ^ 2 / (1 - p) ≤ κ₀ - p * u ^ 4 := le_trans hle4 hc4
    rw [div_le_iff₀ h1mp] at hbound
    nlinarith
  exact ⟨hp_lt1, hvar_c, hkurt_c⟩

lemma D_slice_dirac_neg {κ₀ : ℝ} (hκ : 1 < κ₀) (u : ℝ) :
    D_slice κ₀ (Measure.dirac (-u)) 0 1 =
      if u ≠ 0 ∧ u ^ 2 + (u ^ 2)⁻¹ - 1 ≤ κ₀
      then ENNReal.ofReal (Real.log (1 + u ^ 2))
      else ENNReal.ofReal (Real.log ((κ₀ + u ^ 2 * (u ^ 2 - 2)) / (κ₀ - 1))) := by
  have hκ1 : 0 < κ₀ - 1 := by linarith
  have hden_pos : 0 < κ₀ + u ^ 2 * (u ^ 2 - 2) := by
    have : κ₀ + u ^ 2 * (u ^ 2 - 2) = (κ₀ - 1) + (u ^ 2 - 1) ^ 2 := by ring
    nlinarith [sq_nonneg (u ^ 2 - 1)]
  split_ifs with hcond
  · rcases hcond with ⟨hu_ne, hu_le⟩
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hu_ne
    let p_max : ℝ := 1 / (1 + u ^ 2)
    have hp0 : 0 < p_max := by positivity
    have hp1 : p_max < 1 := by
      simp only [p_max]
      rw [div_lt_one (by positivity)]
      linarith
    have hkurt_cond : p_max * (κ₀ + u ^ 2 * (u ^ 2 - 2)) ≤ κ₀ - 1 := by
      simp only [p_max]
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hu_le hu2_pos.le
      rw [sub_mul, add_mul, inv_mul_cancel₀ hu2_pos.ne', one_mul] at hmul
      nlinarith
    apply le_antisymm
    · rcases exists_inSlice_with_atom hp0 hp1 (by simp only [p_max]; field_simp; exact le_rfl)
        hkurt_cond with ⟨lam, hlam, hatom⟩
      haveI : IsProbabilityMeasure lam := hlam.1
      have hne0 : lam {-u} ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp0) hatom).ne'
      have hp_le : p_max ≤ (lam {-u}).toReal := by
        have := ENNReal.toReal_mono (measure_ne_top lam _) hatom
        rwa [ENNReal.toReal_ofReal hp0.le] at this
      calc D_slice κ₀ (Measure.dirac (-u)) 0 1
          ≤ InformationTheory.klDiv (Measure.dirac (-u)) lam := D_slice_le hlam
        _ = ENNReal.ofReal (-Real.log (lam {-u}).toReal) := by rw [klDiv_dirac, if_neg hne0]
        _ ≤ ENNReal.ofReal (-Real.log p_max) :=
            ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hp0 hp_le))
        _ = ENNReal.ofReal (Real.log (1 + u ^ 2)) := by
            simp only [p_max, one_div, Real.log_inv, neg_neg]
    · refine le_D_slice fun lam hlam => ?_
      haveI : IsProbabilityMeasure lam := hlam.1
      rw [klDiv_dirac]
      split_ifs with h0
      · exact le_top
      · have hpos : 0 < (lam {-u}).toReal := ENNReal.toReal_pos h0 (measure_ne_top lam _)
        have hbd := slice_atom_bounds (u := u) hlam
        have hle_p : (lam {-u}).toReal ≤ p_max := by
          simp only [p_max]
          rw [le_div_iff₀ (by positivity)]
          exact hbd.2.1
        have hlog : Real.log (1 + u ^ 2) ≤ -Real.log (lam {-u}).toReal := by
          have := Real.log_le_log hpos hle_p
          simp only [p_max, one_div, Real.log_inv] at this
          linarith
        exact ENNReal.ofReal_le_ofReal hlog
  · let p_max : ℝ := (κ₀ - 1) / (κ₀ + u ^ 2 * (u ^ 2 - 2))
    have hp0 : 0 < p_max := div_pos hκ1 hden_pos
    have hvar_cond : p_max * (1 + u ^ 2) ≤ 1 := by
      simp only [p_max]
      rw [div_mul_eq_mul_div, div_le_one hden_pos]
      by_cases hu0 : u = 0
      · subst hu0; norm_num
      · push_neg at hcond
        have hu_gt : κ₀ < u ^ 2 + (u ^ 2)⁻¹ - 1 := hcond hu0
        have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
        have hmul := mul_lt_mul_of_pos_right hu_gt hu2_pos
        rw [sub_mul, add_mul, inv_mul_cancel₀ hu2_pos.ne', one_mul] at hmul
        nlinarith
    have hp1 : p_max < 1 := by
      have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
      by_cases hu0 : u = 0
      · subst hu0
        simp only [p_max]
        rw [div_lt_one (by linarith)]
        linarith
      · have : 1 < 1 + u ^ 2 := by nlinarith [sq_pos_of_ne_zero hu0]
        nlinarith
    apply le_antisymm
    · rcases exists_inSlice_with_atom hp0 hp1 hvar_cond
        (by simp only [p_max]; field_simp [hden_pos.ne']; exact le_rfl) with ⟨lam, hlam, hatom⟩
      haveI : IsProbabilityMeasure lam := hlam.1
      have hne0 : lam {-u} ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp0) hatom).ne'
      have hp_le : p_max ≤ (lam {-u}).toReal := by
        have := ENNReal.toReal_mono (measure_ne_top lam _) hatom
        rwa [ENNReal.toReal_ofReal hp0.le] at this
      calc D_slice κ₀ (Measure.dirac (-u)) 0 1
          ≤ InformationTheory.klDiv (Measure.dirac (-u)) lam := D_slice_le hlam
        _ = ENNReal.ofReal (-Real.log (lam {-u}).toReal) := by rw [klDiv_dirac, if_neg hne0]
        _ ≤ ENNReal.ofReal (-Real.log p_max) :=
            ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hp0 hp_le))
        _ = ENNReal.ofReal (Real.log ((κ₀ + u ^ 2 * (u ^ 2 - 2)) / (κ₀ - 1))) := by
            simp only [p_max, Real.log_div hκ1.ne' hden_pos.ne', Real.log_div hden_pos.ne' hκ1.ne']
            congr 1; ring
    · refine le_D_slice fun lam hlam => ?_
      haveI : IsProbabilityMeasure lam := hlam.1
      rw [klDiv_dirac]
      split_ifs with h0
      · exact le_top
      · have hpos : 0 < (lam {-u}).toReal := ENNReal.toReal_pos h0 (measure_ne_top lam _)
        have hbd := slice_atom_bounds (u := u) hlam
        have hle_p : (lam {-u}).toReal ≤ p_max := by
          simp only [p_max]
          rw [le_div_iff₀ hden_pos]
          exact hbd.2.2
        have hlog : Real.log ((κ₀ + u ^ 2 * (u ^ 2 - 2)) / (κ₀ - 1)) ≤ -Real.log (lam {-u}).toReal := by
          have := Real.log_le_log hpos hle_p
          simp only [p_max, Real.log_div hκ1.ne' hden_pos.ne', Real.log_div hden_pos.ne' hκ1.ne'] at this ⊢
          linarith
        exact ENNReal.ofReal_le_ofReal hlog

-- Exact optimum (p*, u*) for D_infty(κ₀) and its bounds in (0, log 2).

lemma D_infty_bounds {κ₀ : ℝ} (hκ : 1 < κ₀) :
    0 < D_infty κ₀ ∧ D_infty κ₀ < Real.log 2 := by
  have hκ1 : 0 < κ₀ - 1 := by linarith
  have hκ3 : 0 < κ₀ + 3 := by linarith
  have hrat_pos : 0 < (κ₀ - 1) / (κ₀ + 3) := div_pos hκ1 hκ3
  have hrat_lt1 : (κ₀ - 1) / (κ₀ + 3) < 1 := (div_lt_one hκ3).mpr (by linarith)
  have hsqrt_pos : 0 < Real.sqrt ((κ₀ - 1) / (κ₀ + 3)) := Real.sqrt_pos.mpr hrat_pos
  have hsqrt_lt1 : Real.sqrt ((κ₀ - 1) / (κ₀ + 3)) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    simpa using hrat_lt1
  unfold D_infty
  constructor
  · exact Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  · exact Real.log_lt_log (div_pos two_pos (by linarith))
      ((div_lt_iff₀ (by linarith)).mpr (by linarith))

lemma D_infty_eq_iInf_dirac {κ₀ : ℝ} (hκ : 1 < κ₀) :
    (⨅ u ∈ Ici (0 : ℝ), D_slice κ₀ (Measure.dirac (-u)) 0 1) = ENNReal.ofReal (D_infty κ₀) := by
  have hκ1 : 0 < κ₀ - 1 := by linarith
  have hκ3 : 0 < κ₀ + 3 := by linarith
  let s_val : ℝ := Real.sqrt ((κ₀ - 1) / (κ₀ + 3))
  have hs_pos : 0 < s_val := Real.sqrt_pos.mpr (div_pos hκ1 hκ3)
  have hs_lt1 : s_val < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    simpa using (div_lt_one hκ3).mpr (by linarith)
  have hs_sq : s_val ^ 2 = (κ₀ - 1) / (κ₀ + 3) := Real.sq_sqrt (div_nonneg hκ1.le hκ3.le)
  let p_star : ℝ := (1 + s_val) / 2
  have hp_gt_half : 1 / 2 < p_star := by simp only [p_star]; linarith
  have hp_lt1 : p_star < 1 := by simp only [p_star]; linarith
  have hp_pos : 0 < p_star := by linarith
  have h1mp_pos : 0 < 1 - p_star := by linarith
  have hprod_star : p_star * (1 - p_star) = 1 / (κ₀ + 3) := by
    have h1 : p_star * (1 - p_star) = (1 - s_val ^ 2) / 4 := by simp only [p_star]; ring
    rw [h1, hs_sq]
    field_simp [hκ3.ne']
    ring
  let u_star : ℝ := Real.sqrt ((1 - p_star) / p_star)
  have hu_pos : 0 < u_star := Real.sqrt_pos.mpr (div_pos h1mp_pos hp_pos)
  have hu_sq : u_star ^ 2 = (1 - p_star) / p_star :=
    Real.sq_sqrt (div_nonneg h1mp_pos.le hp_pos.le)
  have hD_star_eq : -Real.log p_star = D_infty κ₀ := by
    unfold D_infty
    simp only [p_star, s_val]
    rw [Real.log_div (by linarith) two_pos.ne', Real.log_div two_pos.ne' (by linarith)]
    ring
  apply le_antisymm
  · -- Attainment at u = u_star ≥ 0.
    have hvar_star : p_star * (1 + u_star ^ 2) = 1 := by
      rw [hu_sq]; field_simp [hp_pos.ne']; ring
    have hkurt_star : p_star * (κ₀ + u_star ^ 2 * (u_star ^ 2 - 2)) = κ₀ - 1 := by
      rw [hu_sq]
      have h1 : p_star * (κ₀ + (1 - p_star) / p_star * ((1 - p_star) / p_star - 2)) - (κ₀ - 1) =
          (1 - p_star) * (1 / (p_star * (1 - p_star)) - 3 - κ₀) := by
        field_simp [hp_pos.ne', h1mp_pos.ne']
        ring
      have h2 : 1 / (p_star * (1 - p_star)) - 3 - κ₀ = 0 := by
        rw [hprod_star]
        field_simp [hκ3.ne']
        ring
      rw [h2, mul_zero] at h1
      linarith
    rcases exists_inSlice_with_atom hp_pos hp_lt1 hvar_star.le hkurt_star.le with
      ⟨lam, hlam, hatom⟩
    haveI : IsProbabilityMeasure lam := hlam.1
    have hne0 : lam {-u_star} ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp_pos) hatom).ne'
    have hp_le : p_star ≤ (lam {-u_star}).toReal := by
      have := ENNReal.toReal_mono (measure_ne_top lam _) hatom
      rwa [ENNReal.toReal_ofReal hp_pos.le] at this
    calc (⨅ u ∈ Ici (0 : ℝ), D_slice κ₀ (Measure.dirac (-u)) 0 1)
        ≤ D_slice κ₀ (Measure.dirac (-u_star)) 0 1 := iInf₂_le u_star hu_pos.le
      _ ≤ InformationTheory.klDiv (Measure.dirac (-u_star)) lam := D_slice_le hlam
      _ = ENNReal.ofReal (-Real.log (lam {-u_star}).toReal) := by rw [klDiv_dirac, if_neg hne0]
      _ ≤ ENNReal.ofReal (-Real.log p_star) :=
          ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hp_pos hp_le))
      _ = ENNReal.ofReal (D_infty κ₀) := by rw [hD_star_eq]
  · -- Lower bound: every feasible (u, lam) has lam {-u} ≤ p_star.
    refine le_iInf₂ fun u _ => le_D_slice fun lam hlam => ?_
    haveI : IsProbabilityMeasure lam := hlam.1
    rw [klDiv_dirac]
    split_ifs with h0
    · exact le_top
    · let p := (lam {-u}).toReal
      have hp0 : 0 < p := ENNReal.toReal_pos h0 (measure_ne_top lam _)
      have hbd := slice_atom_bounds (u := u) hlam
      have hp_le_star : p ≤ p_star := by
        by_cases hhalf : p ≤ 1 / 2
        · linarith
        · push_neg at hhalf
          have h1mp : 0 < 1 - p := sub_pos.mpr hbd.1
          have hu2_le : u ^ 2 ≤ (1 - p) / p := by
            rw [le_div_iff₀ hp0]
            nlinarith [hbd.2.1]
          have hu2_lt1 : (1 - p) / p < 1 := (div_lt_one hp0).mpr (by linarith)
          -- t ↦ t(t - 2) = (t - 1)^2 - 1 is decreasing on [0, 1].
          have hdec : (1 - p) / p * ((1 - p) / p - 2) ≤ u ^ 2 * (u ^ 2 - 2) := by
            have h1 : (1 - p) / p - 1 < 0 := by linarith
            have h2 : u ^ 2 - 1 ≤ (1 - p) / p - 1 := by linarith
            have h3 : ((1 - p) / p - 1) ^ 2 ≤ (u ^ 2 - 1) ^ 2 := by nlinarith
            nlinarith
          have hprod_ge : 1 / (κ₀ + 3) ≤ p * (1 - p) := by
            have hk_ge : 1 / (p * (1 - p)) - 3 ≤ κ₀ := by
              have hstep1 : p * (κ₀ + (1 - p) / p * ((1 - p) / p - 2)) ≤ κ₀ - 1 := by
                have := mul_le_mul_of_nonneg_left hdec hp0.le
                linarith [hbd.2.2]
              have halg : p * (κ₀ + (1 - p) / p * ((1 - p) / p - 2)) - (κ₀ - 1) =
                  (1 - p) * (1 / (p * (1 - p)) - 3 - κ₀) := by
                field_simp [hp0.ne', h1mp.ne']
                ring
              have hle0 : (1 - p) * (1 / (p * (1 - p)) - 3 - κ₀) ≤ 0 := by linarith
              have := nonpos_of_mul_nonpos_right hle0 h1mp
              linarith
            have hpos_prod : 0 < p * (1 - p) := mul_pos hp0 h1mp
            rw [div_le_iff₀ hκ3]
            have h1 : 1 / (p * (1 - p)) ≤ κ₀ + 3 := by linarith
            rw [div_le_iff₀ hpos_prod] at h1
            linarith
          -- Since p, p_star ∈ (1/2, 1) and p(1-p) ≥ p_star(1-p_star), p ≤ p_star.
          have hsq_le : (p - 1 / 2) ^ 2 ≤ (p_star - 1 / 2) ^ 2 := by
            have h1 : p * (1 - p) = 1 / 4 - (p - 1 / 2) ^ 2 := by ring
            have h2 : p_star * (1 - p_star) = 1 / 4 - (p_star - 1 / 2) ^ 2 := by ring
            linarith
          nlinarith
      rw [← hD_star_eq]
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hp0 hp_le_star))

-- Lemma 4(3): Universal ceiling D_inf κ₀ ν m ≤ D_infty κ₀ for all ν ∈ H_κ₀ and all m ∈ ℝ.

-- Helper for Lemma 4(3): asymptotic scaling mix with a standardized measure ν₀.

lemma D_inf_le_of_rho_atom {κ₀ u_star p_star m₀ ε : ℝ} (hκ : 1 < κ₀)
    (hu_pos : 0 < u_star) (hp_pos : 0 < p_star) (hε0 : 0 < ε) (hε1 : ε < 1)
    {ν₀ rho : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure rho]
    (h4_ν₀ : Integrable (fun x : ℝ => x ^ 4) ν₀)
    (hmean₀ : mean ν₀ = 0) (hvar₀ : variance ν₀ = 1)
    (hrho : InSlice κ₀ 0 1 rho) (hrho_atom : ENNReal.ofReal p_star ≤ rho {-u_star}) :
    D_inf κ₀ ν₀ m₀ ≤ ENNReal.ofReal (-Real.log p_star - Real.log (1 - ε)) := by
  haveI : IsProbabilityMeasure (symTwoPoint 0 1) := isProbabilityMeasure_symTwoPoint 0 1
  let rho_ε : Measure ℝ := ENNReal.ofReal (1 - ε) • rho + ENNReal.ofReal ε • symTwoPoint 0 1
  have hmom := symTwoPoint_mix_moments hrho.2.1 hε0.le hε1.le 0 1
  rcases hmom with ⟨hprob_ε, h4_ε, hmean_ε, hvar_ε, hfourth_ε⟩
  haveI : IsProbabilityMeasure rho_ε := hprob_ε
  have hmean_ε0 : mean rho_ε = 0 := by rw [hmean_ε, hrho.2.2.1]; ring
  have hvar_ε1 : variance rho_ε = 1 := by
    rw [hvar_ε, hrho.2.2.1, hrho.2.2.2.1, hmean_ε0]; ring
  have hfourth_ε_lt : fourthCentral rho_ε < κ₀ := by
    rw [hfourth_ε, hmean_ε0]
    have hrho4 : ∫ x, (x - 0) ^ 4 ∂rho ≤ κ₀ := by
      have h := hrho.2.2.2.2
      unfold kurtosis fourthCentral at h
      rw [hrho.2.2.1, hrho.2.2.2.1] at h
      simpa using h
    have h1 : (1 - ε) * ∫ x, (x - 0) ^ 4 ∂rho ≤ (1 - ε) * κ₀ :=
      mul_le_mul_of_nonneg_left hrho4 (by linarith)
    nlinarith
  let p_ε : ℝ := (rho_ε {-u_star}).toReal
  have hp_ε_ge : (1 - ε) * p_star ≤ p_ε := by
    have hge1 : ENNReal.ofReal ((1 - ε) * p_star) ≤ rho_ε {-u_star} := by
      rw [ENNReal.ofReal_mul (by linarith)]
      calc ENNReal.ofReal (1 - ε) * ENNReal.ofReal p_star
          ≤ ENNReal.ofReal (1 - ε) * rho {-u_star} := mul_le_mul_left' hrho_atom _
        _ ≤ rho_ε {-u_star} := by
            simp only [rho_ε, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
            exact le_self_add
    have := ENNReal.toReal_mono (measure_ne_top rho_ε _) hge1
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by linarith) hp_pos.le)] at this
  have hp_ε_pos : 0 < p_ε := lt_of_lt_of_le (mul_pos (by linarith) hp_pos) hp_ε_ge
  have hp_ε_lt1 : p_ε < 1 := by
    have hslice_ε : InSlice κ₀ 0 1 rho_ε := by
      refine ⟨hprob_ε, h4_ε, hmean_ε0, by simpa using hvar_ε1, ?_⟩
      unfold kurtosis; rw [hvar_ε1]; simpa using hfourth_ε_lt.le
    exact (slice_atom_bounds (u := u_star) hslice_ε).1
  have h1mp_ε : 0 < 1 - p_ε := sub_pos.mpr hp_ε_lt1
  let tilde_lam : Measure ℝ := ENNReal.ofReal (1 / (1 - p_ε)) • (rho_ε.restrict {-u_star}ᶜ)
  have hcompl_toReal : (rho_ε {-u_star}ᶜ).toReal = 1 - p_ε := by
    have hadd := measure_add_measure_compl (μ := rho_ε) (measurableSet_singleton (-u_star))
    rw [measure_univ] at hadd
    have hto := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hto
    linarith
  have hprob_tilde : IsProbabilityMeasure tilde_lam := by
    constructor
    simp only [tilde_lam, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    rw [← ENNReal.ofReal_toReal (measure_ne_top rho_ε _), hcompl_toReal,
      ← ENNReal.ofReal_mul (one_div_nonneg.mpr h1mp_ε.le), one_div_mul_cancel h1mp_ε.ne',
      ENNReal.ofReal_one]
  haveI : IsProbabilityMeasure tilde_lam := hprob_tilde
  have htilde_int : ∀ {f : ℝ → ℝ}, Integrable f rho_ε →
      Integrable f tilde_lam ∧
        (1 - p_ε) * ∫ z, f z ∂tilde_lam = ∫ z, f z ∂rho_ε - p_ε * f (-u_star) := by
    intro f hf
    have hint : Integrable f tilde_lam := (hf.restrict).smul_measure ENNReal.ofReal_ne_top
    refine ⟨hint, ?_⟩
    have hdecomp : ∫ z, f z ∂rho_ε = p_ε * f (-u_star) + ∫ z, f z ∂(rho_ε.restrict {-u_star}ᶜ) := by
      rw [← integral_add_compl (measurableSet_singleton (-u_star)) hf, Measure.restrict_singleton,
        integral_smul_measure, integral_dirac, smul_eq_mul]
    simp only [tilde_lam, integral_smul_measure, ENNReal.toReal_ofReal (one_div_nonneg.mpr h1mp_ε.le),
      smul_eq_mul]
    field_simp [h1mp_ε.ne']
    linarith
  have htilde_4 := (htilde_int h4_ε).1
  have htilde_1_eq : (1 - p_ε) * ∫ z, z ∂tilde_lam = p_ε * u_star := by
    have h := (htilde_int (integrable_id_of_pow_four h4_ε)).2
    have hm0 : ∫ z, z ∂rho_ε = 0 := hmean_ε0
    rw [hm0] at h; linarith
  have htilde_2_eq : (1 - p_ε) * ∫ z, z ^ 2 ∂tilde_lam = 1 - p_ε * u_star ^ 2 := by
    have h := (htilde_int (integrable_sq_of_pow_four h4_ε)).2
    have hv1 : ∫ z, z ^ 2 ∂rho_ε = 1 := by
      have hv := hvar_ε1; unfold variance at hv; rw [hmean_ε0] at hv; simpa using hv
    rw [hv1] at h
    have hsq : (-u_star) ^ 2 = u_star ^ 2 := by ring
    rw [hsq] at h; linarith
  have htilde_4_eq : (1 - p_ε) * ∫ z, z ^ 4 ∂tilde_lam = fourthCentral rho_ε - p_ε * u_star ^ 4 := by
    have h := (htilde_int h4_ε).2
    have hf4 : ∫ z, z ^ 4 ∂rho_ε = fourthCentral rho_ε := by
      unfold fourthCentral; rw [hmean_ε0]; simp
    rw [hf4] at h
    have h4 : (-u_star) ^ 4 = u_star ^ 4 := by ring
    rw [h4] at h; linarith
  let c4 : ℝ := ∫ x, x ^ 4 ∂ν₀
  let c3 : ℝ := ∫ x, x ^ 3 ∂ν₀
  let V_fn : ℝ → ℝ := fun M => p_ε * (1 / M ^ 2 + u_star ^ 2) + (1 - p_ε) * ∫ z, z ^ 2 ∂tilde_lam
  let M4_fn : ℝ → ℝ := fun M =>
    p_ε * (c4 / M ^ 4 - 4 * u_star * c3 / M ^ 3 + 6 * u_star ^ 2 / M ^ 2 + u_star ^ 4) +
      (1 - p_ε) * ∫ z, z ^ 4 ∂tilde_lam
  have hinv : Tendsto (fun M : ℝ => M⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hpow2 : Tendsto (fun M : ℝ => (1 : ℝ) / M ^ 2) atTop (nhds 0) := by
    simpa [one_div, inv_pow] using hinv.pow 2
  have hpow3 : Tendsto (fun M : ℝ => (1 : ℝ) / M ^ 3) atTop (nhds 0) := by
    simpa [one_div, inv_pow] using hinv.pow 3
  have hpow4 : Tendsto (fun M : ℝ => (1 : ℝ) / M ^ 4) atTop (nhds 0) := by
    simpa [one_div, inv_pow] using hinv.pow 4
  have hV_lim : Tendsto V_fn atTop (nhds 1) := by
    have hlim := ((tendsto_const_nhds (x := p_ε)).mul (hpow2.add (tendsto_const_nhds (x := u_star ^ 2)))).add
      (tendsto_const_nhds (x := (1 - p_ε) * ∫ z, z ^ 2 ∂tilde_lam))
    have heq_lim : p_ε * (0 + u_star ^ 2) + (1 - p_ε) * ∫ z, z ^ 2 ∂tilde_lam = 1 := by
      rw [htilde_2_eq]; ring
    rw [heq_lim] at hlim
    exact hlim
  have hM4_lim : Tendsto M4_fn atTop (nhds (fourthCentral rho_ε)) := by
    have hterm1 : Tendsto (fun M : ℝ => c4 / M ^ 4) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := c4)).mul hpow4
      simpa using h.congr fun M => by ring
    have hterm2 : Tendsto (fun M : ℝ => 4 * u_star * c3 / M ^ 3) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := 4 * u_star * c3)).mul hpow3
      simpa using h.congr fun M => by ring
    have hterm3 : Tendsto (fun M : ℝ => 6 * u_star ^ 2 / M ^ 2) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := 6 * u_star ^ 2)).mul hpow2
      simpa using h.congr fun M => by ring
    have hinner := ((hterm1.sub hterm2).add hterm3).add (tendsto_const_nhds (x := u_star ^ 4))
    have hlim := ((tendsto_const_nhds (x := p_ε)).mul hinner).add
      (tendsto_const_nhds (x := (1 - p_ε) * ∫ z, z ^ 4 ∂tilde_lam))
    have heq_lim : p_ε * (0 - 0 + 0 + u_star ^ 4) + (1 - p_ε) * ∫ z, z ^ 4 ∂tilde_lam =
        fourthCentral rho_ε := by rw [htilde_4_eq]; ring
    rw [heq_lim] at hlim
    exact hlim
  have hkurt_lim : Tendsto (fun M => M4_fn M / (V_fn M) ^ 2) atTop (nhds (fourthCentral rho_ε)) := by
    simpa using hM4_lim.div (hV_lim.pow 2) (by norm_num)
  have hev_M : ∀ᶠ M : ℝ in atTop,
      0 < M ∧ m₀ < u_star * M ∧ 0 < V_fn M ∧ M4_fn M / (V_fn M) ^ 2 < κ₀ := by
    have h1 : ∀ᶠ M : ℝ in atTop, (0 : ℝ) < M := eventually_gt_atTop 0
    have h2 : ∀ᶠ M : ℝ in atTop, m₀ < u_star * M := by
      filter_upwards [eventually_gt_atTop (m₀ / u_star)] with M hM
      exact (div_lt_iff₀ hu_pos).mp hM |> fun h => by linarith
    have h3 : ∀ᶠ M : ℝ in atTop, 0 < V_fn M := hV_lim.eventually (lt_mem_nhds zero_lt_one)
    have h4 : ∀ᶠ M : ℝ in atTop, M4_fn M / (V_fn M) ^ 2 < κ₀ :=
      hkurt_lim.eventually (gt_mem_nhds hfourth_ε_lt)
    exact h1.and (h2.and (h3.and h4))
  rcases hev_M.exists with ⟨M, hM_pos, hm_lt, hV_pos, hk_lt⟩
  let T_M : ℝ → ℝ := fun z => u_star * M + M * z
  have hTM_meas : Measurable T_M := by unfold T_M; fun_prop
  haveI : IsProbabilityMeasure (tilde_lam.map T_M) :=
    Measure.isProbabilityMeasure_map hTM_meas.aemeasurable
  let lam_M : Measure ℝ := ENNReal.ofReal p_ε • ν₀ + ENNReal.ofReal (1 - p_ε) • (tilde_lam.map T_M)
  have hprob_M : IsProbabilityMeasure lam_M := by
    have h := isProbabilityMeasure_convex_mix ν₀ (tilde_lam.map T_M) (ε := 1 - p_ε)
      h1mp_ε.le (by linarith)
    simpa [sub_sub_cancel] using h
  haveI : IsProbabilityMeasure lam_M := hprob_M
  have h4_TM : Integrable (fun x : ℝ => x ^ 4) (tilde_lam.map T_M) := by
    rw [integrable_map_measure (by fun_prop) hTM_meas.aemeasurable]
    have heq : (fun x : ℝ => x ^ 4) ∘ T_M = fun z => M ^ 4 * (z - (-u_star)) ^ 4 := by
      ext z; simp only [Function.comp_apply, T_M]; ring
    rw [heq]
    exact (integrable_sub_pow_four_of_pow_four htilde_4 (-u_star)).const_mul _
  have h4_M : Integrable (fun x : ℝ => x ^ 4) lam_M :=
    (h4_ν₀.smul_measure ENNReal.ofReal_ne_top).add_measure
      (h4_TM.smul_measure ENNReal.ofReal_ne_top)
  have hmean_M : mean lam_M = u_star * M := by
    unfold mean lam_M
    rw [integral_add_measure ((integrable_id_of_pow_four h4_ν₀).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_id_of_pow_four h4_TM).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hp_ε_pos.le, ENNReal.toReal_ofReal h1mp_ε.le,
      smul_eq_mul, smul_eq_mul, show ∫ x, x ∂ν₀ = 0 from hmean₀,
      integral_map hTM_meas.aemeasurable (by fun_prop)]
    simp only [T_M, mul_zero, zero_add]
    rw [integral_add (integrable_const _) ((integrable_id_of_pow_four htilde_4).const_mul M),
      integral_const, integral_const_mul]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have : (1 - p_ε) * (u_star * M + M * ∫ z, z ∂tilde_lam) =
        (1 - p_ε) * (u_star * M) + M * ((1 - p_ε) * ∫ z, z ∂tilde_lam) := by ring
    rw [this, htilde_1_eq]; ring
  have hvar_M : variance lam_M = M ^ 2 * V_fn M := by
    unfold variance
    rw [hmean_M]
    unfold lam_M
    rw [integral_add_measure
        ((integrable_sub_sq_of_pow_four h4_ν₀ _).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_sub_sq_of_pow_four h4_TM _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hp_ε_pos.le, ENNReal.toReal_ofReal h1mp_ε.le,
      smul_eq_mul, smul_eq_mul, integral_map hTM_meas.aemeasurable (by fun_prop)]
    have hTM_sq : (fun z : ℝ => (T_M z - u_star * M) ^ 2) = fun z => M ^ 2 * z ^ 2 := by
      ext z; simp only [T_M]; ring
    rw [hTM_sq, integral_const_mul]
    have hν_sq : ∫ x, (x - u_star * M) ^ 2 ∂ν₀ = 1 + (u_star * M) ^ 2 := by
      have h1 := integrable_id_of_pow_four h4_ν₀
      have h2 := integrable_sq_of_pow_four h4_ν₀
      have hexp : (fun x : ℝ => (x - u_star * M) ^ 2) =
          fun x => x ^ 2 - (2 * (u_star * M)) * x + (u_star * M) ^ 2 := by ext x; ring
      have hab : Integrable (fun x : ℝ => x ^ 2 - (2 * (u_star * M)) * x) ν₀ :=
        h2.sub (h1.const_mul _)
      rw [hexp, integral_add hab (integrable_const _), integral_sub h2 (h1.const_mul _),
        integral_const_mul, integral_const]
      have hx1 : ∫ x, x ∂ν₀ = 0 := hmean₀
      have hx2 : ∫ x, x ^ 2 ∂ν₀ = 1 := by
        have hv := hvar₀; unfold variance at hv; rw [hmean₀] at hv; simpa using hv
      rw [hx1, hx2]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]; ring
    rw [hν_sq]
    simp only [V_fn]
    field_simp [hM_pos.ne']
  have hfourth_M : fourthCentral lam_M = M ^ 4 * M4_fn M := by
    unfold fourthCentral
    rw [hmean_M]
    unfold lam_M
    rw [integral_add_measure
        ((integrable_sub_pow_four_of_pow_four h4_ν₀ _).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_sub_pow_four_of_pow_four h4_TM _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hp_ε_pos.le, ENNReal.toReal_ofReal h1mp_ε.le,
      smul_eq_mul, smul_eq_mul, integral_map hTM_meas.aemeasurable (by fun_prop)]
    have hTM_4 : (fun z : ℝ => (T_M z - u_star * M) ^ 4) = fun z => M ^ 4 * z ^ 4 := by
      ext z; simp only [T_M]; ring
    rw [hTM_4, integral_const_mul]
    have hν_4 : ∫ x, (x - u_star * M) ^ 4 ∂ν₀ =
        c4 - 4 * (u_star * M) * c3 + 6 * (u_star * M) ^ 2 + (u_star * M) ^ 4 := by
      have h1 := integrable_id_of_pow_four h4_ν₀
      have h2 := integrable_sq_of_pow_four h4_ν₀
      have h3 := integrable_cube_of_pow_four h4_ν₀
      let a := u_star * M
      have hexp : (fun x : ℝ => (x - a) ^ 4) =
          fun x => x ^ 4 - (4 * a) * x ^ 3 + (6 * a ^ 2) * x ^ 2 - (4 * a ^ 3) * x + a ^ 4 := by
        ext x; ring
      have hab : Integrable (fun x : ℝ => x ^ 4 - (4 * a) * x ^ 3) ν₀ := h4_ν₀.sub (h3.const_mul _)
      have habc : Integrable (fun x : ℝ => x ^ 4 - (4 * a) * x ^ 3 + (6 * a ^ 2) * x ^ 2) ν₀ :=
        hab.add (h2.const_mul _)
      have habcd : Integrable (fun x : ℝ => x ^ 4 - (4 * a) * x ^ 3 + (6 * a ^ 2) * x ^ 2 -
          (4 * a ^ 3) * x) ν₀ := habc.sub (h1.const_mul _)
      rw [hexp, integral_add habcd (integrable_const _), integral_sub habc (h1.const_mul _),
        integral_add hab (h2.const_mul _), integral_sub h4_ν₀ (h3.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
      have hx1 : ∫ x, x ∂ν₀ = 0 := hmean₀
      have hx2 : ∫ x, x ^ 2 ∂ν₀ = 1 := by
        have hv := hvar₀; unfold variance at hv; rw [hmean₀] at hv; simpa using hv
      rw [hx1, hx2]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, c4, c3]; ring
    rw [hν_4]
    simp only [M4_fn]
    field_simp [hM_pos.ne']
  have hclass_M : InKurtosisClass κ₀ lam_M := by
    refine ⟨hprob_M, h4_M, ?_, ?_⟩
    · rw [hvar_M]; exact mul_pos (pow_pos hM_pos 2) hV_pos
    · unfold kurtosis
      rw [hfourth_M, hvar_M]
      have heq : M ^ 4 * M4_fn M / (M ^ 2 * V_fn M) ^ 2 = M4_fn M / (V_fn M) ^ 2 := by
        field_simp [hM_pos.ne']
      rwa [heq]
  have hsmul_le : ENNReal.ofReal p_ε • ν₀ ≤ lam_M := fun s => by
    simp only [lam_M, Measure.add_apply]; exact le_self_add
  have hlog_le : -Real.log p_ε ≤ -Real.log p_star - Real.log (1 - ε) := by
    have h1 : Real.log ((1 - ε) * p_star) ≤ Real.log p_ε :=
      Real.log_le_log (mul_pos (by linarith) hp_pos) hp_ε_ge
    rw [Real.log_mul (by linarith) hp_pos.ne'] at h1
    linarith
  calc D_inf κ₀ ν₀ m₀
      ≤ InformationTheory.klDiv ν₀ lam_M := D_inf_le hclass_M (hmean_M ▸ hm_lt)
    _ ≤ ENNReal.ofReal (-Real.log p_ε) := klDiv_le_neg_log_of_smul_le hp_ε_pos hsmul_le
    _ ≤ ENNReal.ofReal (-Real.log p_star - Real.log (1 - ε)) := ENNReal.ofReal_le_ofReal hlog_le

lemma D_inf_le_D_infty {κ₀ : ℝ} (hκ : 1 < κ₀) {ν : Measure ℝ}
    (hν : InKurtosisClass κ₀ ν) (m : ℝ) :
    D_inf κ₀ ν m ≤ ENNReal.ofReal (D_infty κ₀) := by
  rcases hν with ⟨hprob_ν, h4_ν, hvar_ν, hkurt_ν⟩
  haveI : IsProbabilityMeasure ν := hprob_ν
  let σ_ν : ℝ := std ν
  have hσ_pos : 0 < σ_ν := Real.sqrt_pos.mpr hvar_ν
  let ν₀ : Measure ℝ := ν.map (affineMap (mean ν) σ_ν)
  have hν₀_class : InKurtosisClass κ₀ ν₀ :=
    inKurtosisClass_map_affine (mean ν) hσ_pos ⟨hprob_ν, h4_ν, hvar_ν, hkurt_ν⟩
  haveI : IsProbabilityMeasure ν₀ := hν₀_class.1
  have hmean₀ : mean ν₀ = 0 := by
    rw [mean_map_affine (integrable_id_of_pow_four h4_ν), sub_self, zero_div]
  have hvar₀ : variance ν₀ = 1 := by
    rw [variance_map_affine h4_ν (mean ν) σ_ν hσ_pos,
      show σ_ν ^ 2 = variance ν from Real.sq_sqrt hvar_ν.le, div_self hvar_ν.ne']
  rw [← D_inf_affine_inv (a := mean ν) (b := σ_ν) hσ_pos ν]
  let m₀ : ℝ := (m - mean ν) / σ_ν
  have hκ1 : 0 < κ₀ - 1 := by linarith
  have hκ3 : 0 < κ₀ + 3 := by linarith
  let s_val : ℝ := Real.sqrt ((κ₀ - 1) / (κ₀ + 3))
  have hs_pos : 0 < s_val := Real.sqrt_pos.mpr (div_pos hκ1 hκ3)
  have hs_lt1 : s_val < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    simpa using (div_lt_one hκ3).mpr (by linarith)
  have hs_sq : s_val ^ 2 = (κ₀ - 1) / (κ₀ + 3) := Real.sq_sqrt (div_nonneg hκ1.le hκ3.le)
  let p_star : ℝ := (1 + s_val) / 2
  have hp_pos : 0 < p_star := by simp only [p_star]; linarith
  have hp_lt1 : p_star < 1 := by simp only [p_star]; linarith
  have h1mp_pos : 0 < 1 - p_star := by linarith
  have hprod_star : p_star * (1 - p_star) = 1 / (κ₀ + 3) := by
    have h1 : p_star * (1 - p_star) = (1 - s_val ^ 2) / 4 := by simp only [p_star]; ring
    rw [h1, hs_sq]; field_simp [hκ3.ne']; ring
  let u_star : ℝ := Real.sqrt ((1 - p_star) / p_star)
  have hu_pos : 0 < u_star := Real.sqrt_pos.mpr (div_pos h1mp_pos hp_pos)
  have hu_sq : u_star ^ 2 = (1 - p_star) / p_star := Real.sq_sqrt (div_nonneg h1mp_pos.le hp_pos.le)
  have hvar_star : p_star * (1 + u_star ^ 2) = 1 := by
    rw [hu_sq]; field_simp [hp_pos.ne']; ring
  have hkurt_star : p_star * (κ₀ + u_star ^ 2 * (u_star ^ 2 - 2)) = κ₀ - 1 := by
    rw [hu_sq]
    have h1 : p_star * (κ₀ + (1 - p_star) / p_star * ((1 - p_star) / p_star - 2)) - (κ₀ - 1) =
        (1 - p_star) * (1 / (p_star * (1 - p_star)) - 3 - κ₀) := by
      field_simp [hp_pos.ne', h1mp_pos.ne']; ring
    have h2 : 1 / (p_star * (1 - p_star)) - 3 - κ₀ = 0 := by
      rw [hprod_star]; field_simp [hκ3.ne']; ring
    rw [h2, mul_zero] at h1
    linarith
  have hD_star_eq : -Real.log p_star = D_infty κ₀ := by
    unfold D_infty; simp only [p_star, s_val]
    rw [Real.log_div (by linarith) two_pos.ne', Real.log_div two_pos.ne' (by linarith)]; ring
  rcases exists_inSlice_with_atom hp_pos hp_lt1 hvar_star.le hkurt_star.le with
    ⟨rho, hrho, hrho_atom⟩
  haveI : IsProbabilityMeasure rho := hrho.1
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  by_cases hδ_top : δ = ⊤
  · subst hδ_top; simp
  have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ_top
  let ε : ℝ := (1 - Real.exp (-δ.toReal)) / 2
  have hexp_lt : Real.exp (-δ.toReal) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hε0 : 0 < ε := by simp only [ε]; linarith
  have hε1 : ε < 1 := by simp only [ε]; linarith [Real.exp_pos (-δ.toReal)]
  have hneglog_le : -Real.log (1 - ε) ≤ δ.toReal := by
    have h1 : Real.exp (-δ.toReal) ≤ 1 - ε := by simp only [ε]; linarith
    have h2 : -δ.toReal ≤ Real.log (1 - ε) := by
      rw [← Real.log_exp (-δ.toReal)]; exact Real.log_le_log (Real.exp_pos _) h1
    linarith
  calc D_inf κ₀ ν₀ m₀
      ≤ ENNReal.ofReal (-Real.log p_star - Real.log (1 - ε)) :=
        D_inf_le_of_rho_atom hκ hu_pos hp_pos hε0 hε1 hν₀_class.2.1 hmean₀ hvar₀ hrho hrho_atom
    _ = ENNReal.ofReal (D_infty κ₀ - Real.log (1 - ε)) := by rw [hD_star_eq]
    _ ≤ ENNReal.ofReal (D_infty κ₀ + δ.toReal) := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (D_infty κ₀) + ENNReal.ofReal δ.toReal := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (D_infty κ₀) + δ := by rw [ENNReal.ofReal_toReal hδ_top]

-- Lemma 4(4): Openness of ThetaInterior and Borel measurability of empirical D_inf.

def ThetaInterior (κ₀ : ℝ) : Set (Fin 3 → ℝ) :=
  { y | ∃ θ ∈ Theta κ₀, ∃ τ ∈ Ioo (0 : ℝ) 1, y = (1 - τ) • θ + τ • theta0 κ₀ }

lemma isOpen_ThetaInterior {κ₀ : ℝ} (hκ : 1 < κ₀) : IsOpen (ThetaInterior κ₀) := by
  rw [Metric.isOpen_iff]
  rintro y ⟨θ, hθ, τ, ⟨hτ0, hτ1⟩, rfl⟩
  have hr0_pos : 0 < r0 κ₀ := by unfold r0; positivity
  refine ⟨(τ / 2) * r0 κ₀, by positivity, fun z hz => ?_⟩
  let v : Fin 3 → ℝ := z - ((1 - τ) • θ + τ • theta0 κ₀)
  have hv_le : ∀ i : Fin 3, |v i| ≤ (τ / 2) * r0 κ₀ := by
    intro i
    have hd : dist z ((1 - τ) • θ + τ • theta0 κ₀) < (τ / 2) * r0 κ₀ := hz
    have hcoord := dist_le_pi_dist z ((1 - τ) • θ + τ • theta0 κ₀) i
    rw [Real.dist_eq] at hcoord
    exact le_trans hcoord hd.le
  let q_pt : Fin 3 → ℝ := theta0 κ₀ + (2 / τ) • v
  have hq_Q0 : q_pt ∈ Q0 κ₀ := by
    have hbound : ∀ i : Fin 3, |(2 / τ) * v i| ≤ r0 κ₀ := fun i => by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / τ)]
      have := mul_le_mul_of_nonneg_left (hv_le i) (by positivity : 0 ≤ 2 / τ)
      have hsimp : 2 / τ * (τ / 2 * r0 κ₀) = r0 κ₀ := by field_simp [hτ0.ne']
      linarith
    have h0 := abs_le.mp (hbound 0)
    have h1 := abs_le.mp (hbound 1)
    have h2 := abs_le.mp (hbound 2)
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [q_pt, theta0, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add, mem_Icc]
    · exact h0
    · exact h1
    · constructor <;> linarith
  have hq_Theta : q_pt ∈ Theta κ₀ := Q0_subset_Theta hκ hq_Q0
  have hden : 0 < 1 - τ / 2 := by linarith
  have h2mt : (2 : ℝ) - τ ≠ 0 := by linarith
  let θ' : Fin 3 → ℝ := ((1 - τ) / (1 - τ / 2)) • θ + ((τ / 2) / (1 - τ / 2)) • q_pt
  have hθ'_Theta : θ' ∈ Theta κ₀ :=
    convex_Theta κ₀ hθ hq_Theta (div_nonneg (by linarith) hden.le)
      (div_nonneg (by linarith) hden.le) (by field_simp [hden.ne', h2mt]; ring)
  refine ⟨θ', hθ'_Theta, τ / 2, ⟨half_pos hτ0, by linarith⟩, ?_⟩
  ext i
  simp only [θ', q_pt, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hden.ne', h2mt, hτ0.ne']
  ring

noncomputable def empiricalMeasure {s : ℕ} (x : Fin s → ℝ) : Measure ℝ :=
  ((s : ℝ≥0∞)⁻¹) • ∑ r : Fin s, Measure.dirac (x r)

lemma isProbabilityMeasure_empiricalMeasure {s : ℕ} (hs : 0 < s) (x : Fin s → ℝ) :
    IsProbabilityMeasure (empiricalMeasure x) := by
  constructor
  simp only [empiricalMeasure, Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hs.ne') (ENNReal.natCast_ne_top s)

lemma integrable_empiricalMeasure {s : ℕ} (x : Fin s → ℝ) (f : ℝ → ℝ) :
    Integrable f (empiricalMeasure x) := by
  unfold empiricalMeasure
  by_cases hs : s = 0
  · subst hs; simp
  · refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (by exact_mod_cast hs))
    refine integrable_finset_sum_measure.mpr fun r _ => integrable_dirac (by simp)

lemma integral_empiricalMeasure {s : ℕ} (x : Fin s → ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(empiricalMeasure x) = (1 / (s : ℝ)) * ∑ r : Fin s, f (x r) := by
  unfold empiricalMeasure
  rw [integral_smul_measure,
    integral_finset_sum_measure fun r _ => integrable_dirac (by simp)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, one_div]

lemma measurable_D_slice_empirical {κ₀ μ σ : ℝ} (hκ : 1 < κ₀) (hσ : 0 < σ)
    {s : ℕ} (hs : 0 < s) :
    Measurable (fun x : Fin s → ℝ => D_slice κ₀ (empiricalMeasure x) μ σ) := by
  -- Use countable dense subset of the open set ThetaInterior κ₀.
  have hopen := isOpen_ThetaInterior hκ
  haveI : TopologicalSpace.SeparableSpace (ThetaInterior κ₀) := inferInstance
  rcases TopologicalSpace.exists_countable_dense (ThetaInterior κ₀) with ⟨S₀, hS₀_count, hS₀_dense⟩
  let S : Set (Fin 3 → ℝ) := Subtype.val '' S₀
  have hS_count : S.Countable := hS₀_count.image Subtype.val
  have hS_sub : S ⊆ ThetaInterior κ₀ := fun _ ⟨a, _, ha⟩ => ha ▸ a.2
  -- Show D_slice (empiricalMeasure x) μ σ = ⨆ θ ∈ S, ENNReal.ofReal ((1/s) ∑ log W_loc (x r) θ).
  have hsup_eq : ∀ x : Fin s → ℝ,
      D_slice κ₀ (empiricalMeasure x) μ σ =
        ⨆ θ ∈ S, ENNReal.ofReal ((1 / (s : ℝ)) * ∑ r : Fin s, Real.log (W_loc κ₀ μ σ (x r) θ)) := by
    intro x
    haveI : IsProbabilityMeasure (empiricalMeasure x) := isProbabilityMeasure_empiricalMeasure hs x
    have hlog := integrable_empiricalMeasure x (fun y => Real.log (1 + y ^ 4))
    rw [D_slice_eq_iSup_interior hκ hσ hlog]
    apply le_antisymm
    · refine iSup₂_le fun θ hθ => iSup₂_le fun τ hτ => ?_
      let y : Fin 3 → ℝ := (1 - τ) • θ + τ • theta0 κ₀
      have hy_int : y ∈ ThetaInterior κ₀ := ⟨θ, hθ, τ, hτ, rfl⟩
      rw [integral_empiricalMeasure x]
      -- Approximate y by points in S using continuity on ThetaInterior κ₀.
      let g : ThetaInterior κ₀ → ℝ≥0∞ := fun p =>
        ENNReal.ofReal ((1 / (s : ℝ)) * ∑ r : Fin s, Real.log (W_loc κ₀ μ σ (x r) p.1))
      have hg_cont : Continuous g := by
        refine ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_finset_sum _ fun r _ => ?_))
        refine Continuous.log ?_ ?_
        · unfold W_loc W
          exact (continuous_const.add ((continuous_apply 0 |>.comp continuous_subtype_val).mul continuous_const)
            |>.add ((continuous_apply 1 |>.comp continuous_subtype_val).mul continuous_const)).add
            ((continuous_apply 2 |>.comp continuous_subtype_val).mul continuous_const)
        · intro p
          rcases p.2 with ⟨θp, hθp, τp, ⟨hτp0, hτp1⟩, hp_eq⟩
          rw [hp_eq]
          exact (lt_of_lt_of_le (half_pos hτp0) (W_interior_lower_bound hκ hθp hτp0 hτp1 _)).ne'
      have hy_mem_cl : (⟨y, hy_int⟩ : ThetaInterior κ₀) ∈ closure S₀ := hS₀_dense ⟨y, hy_int⟩
      rw [mem_closure_iff_seq_limit] at hy_mem_cl
      rcases hy_mem_cl with ⟨u, hu_mem, hu_lim⟩
      have hlim := hg_cont.continuousAt.tendsto.comp hu_lim
      refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
      exact le_iSup₂_of_le (u n).1 ⟨u n, hu_mem n, rfl⟩ le_rfl
    · refine iSup₂_le fun y hy => ?_
      rcases hS_sub hy with ⟨θ, hθ, τ, hτ, rfl⟩
      rw [← integral_empiricalMeasure x (fun z => Real.log (W_loc κ₀ μ σ z ((1 - τ) • θ + τ • theta0 κ₀)))]
      exact le_iSup₂_of_le θ hθ (le_iSup₂_of_le τ hτ le_rfl)
  have hfun_eq : (fun x : Fin s → ℝ => D_slice κ₀ (empiricalMeasure x) μ σ) =
      fun x => ⨆ θ ∈ S, ENNReal.ofReal ((1 / (s : ℝ)) * ∑ r : Fin s, Real.log (W_loc κ₀ μ σ (x r) θ)) :=
    funext hsup_eq
  rw [hfun_eq]
  refine Measurable.biSup S hS_count fun θ hθ => ?_
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_sum _ fun r _ => ?_))
  exact Real.measurable_log.comp (by unfold W_loc W; fun_prop)

lemma measurable_D_inf_empirical {κ₀ m : ℝ} (hκ : 1 < κ₀) {s : ℕ} (hs : 0 < s) :
    Measurable (fun x : Fin s → ℝ => D_inf κ₀ (empiricalMeasure x) m) := by
  let Q_dom : Set (ℝ × ℝ) :=
    (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) '' { p : ℚ × ℚ | m < (p.1 : ℝ) ∧ 0 < (p.2 : ℝ) }
  have hQ_count : Q_dom.Countable := (Set.to_countable _).image _
  have hinf_eq : ∀ x : Fin s → ℝ,
      D_inf κ₀ (empiricalMeasure x) m = ⨅ p ∈ Q_dom, D_slice κ₀ (empiricalMeasure x) p.1 p.2 := by
    intro x
    haveI : IsProbabilityMeasure (empiricalMeasure x) := isProbabilityMeasure_empiricalMeasure hs x
    have hlog := integrable_empiricalMeasure x (fun y => Real.log (1 + y ^ 4))
    rw [D_inf_eq_iInf_D_slice hκ (empiricalMeasure x) m]
    apply le_antisymm
    · refine le_iInf₂ fun p hp => ?_
      rcases hp with ⟨⟨q1, q2⟩, ⟨hq1, hq2⟩, rfl⟩
      exact iInf₂_le_of_le (q1 : ℝ) hq1.le (iInf₂_le (q2 : ℝ) hq2)
    · refine le_iInf₂ fun μ hμ => le_iInf₂ fun σ hσ => ?_
      -- Approximate (μ, σ) from Q_dom using continuity of D_slice.
      have hcont := continuousOn_D_slice hκ hlog (μ, σ) ⟨Set.mem_univ μ, hσ⟩
      have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
      have hcont_at : ContinuousAt (fun p : ℝ × ℝ => D_slice κ₀ (empiricalMeasure x) p.1 p.2) (μ, σ) :=
        hcont.continuousAt (hopen.mem_nhds ⟨Set.mem_univ μ, hσ⟩)
      have hseq : ∀ n : ℕ, ∃ q1 q2 : ℚ,
          m < (q1 : ℝ) ∧ μ < (q1 : ℝ) ∧ (q1 : ℝ) < μ + 1 / (n + 1 : ℝ) ∧
          0 < (q2 : ℝ) ∧ σ < (q2 : ℝ) ∧ (q2 : ℝ) < σ + 1 / (n + 1 : ℝ) := by
        intro n
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        rcases exists_rat_btwn (lt_add_of_pos_right μ hpos) with ⟨q1, hq1_lo, hq1_hi⟩
        rcases exists_rat_btwn (lt_add_of_pos_right σ hpos) with ⟨q2, hq2_lo, hq2_hi⟩
        exact ⟨q1, q2, lt_of_le_of_lt hμ hq1_lo, hq1_lo, hq1_hi, lt_trans hσ hq2_lo, hq2_lo, hq2_hi⟩
      choose q1 q2 hq1_m hq1_lo hq1_hi hq2_0 hq2_lo hq2_hi using hseq
      have hlim_p : Tendsto (fun n => ((q1 n : ℝ), (q2 n : ℝ))) atTop (nhds (μ, σ)) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : Tendsto (fun n => (q1 n : ℝ)) atTop (nhds μ) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using (tendsto_const_nhds (x := μ)).add h0)
            (fun n => (hq1_lo n).le) (fun n => (hq1_hi n).le)
        have h2 : Tendsto (fun n => (q2 n : ℝ)) atTop (nhds σ) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using (tendsto_const_nhds (x := σ)).add h0)
            (fun n => (hq2_lo n).le) (fun n => (hq2_hi n).le)
        exact h1.prodMk_nhds h2
      have hlim_D := hcont_at.tendsto.comp hlim_p
      refine ge_of_tendsto hlim_D (Eventually.of_forall fun n => ?_)
      exact iInf₂_le ((q1 n : ℝ), (q2 n : ℝ)) ⟨(q1 n, q2 n), ⟨hq1_m n, hq2_0 n⟩, rfl⟩
  have hfun_eq : (fun x : Fin s → ℝ => D_inf κ₀ (empiricalMeasure x) m) =
      fun x => ⨅ p ∈ Q_dom, D_slice κ₀ (empiricalMeasure x) p.1 p.2 := funext hinf_eq
  rw [hfun_eq]
  refine Measurable.biInf Q_dom hQ_count fun p hp => ?_
  rcases hp with ⟨⟨q1, q2⟩, ⟨_, hq2⟩, rfl⟩
  exact measurable_D_slice_empirical hκ hq2 hs

-- Bundled Lemma 4 statement.
theorem lemma4_continuity_ceiling_meas {κ₀ : ℝ} (hκ : 1 < κ₀) :
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν →
      ContinuousOn (fun p : ℝ × ℝ => D_slice κ₀ ν p.1 p.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ))) ∧
    (∀ u : ℝ, D_slice κ₀ (Measure.dirac (-u)) 0 1 =
      if u ≠ 0 ∧ u ^ 2 + (u ^ 2)⁻¹ - 1 ≤ κ₀
      then ENNReal.ofReal (Real.log (1 + u ^ 2))
      else ENNReal.ofReal (Real.log ((κ₀ + u ^ 2 * (u ^ 2 - 2)) / (κ₀ - 1)))) ∧
    ((⨅ u ∈ Ici (0 : ℝ), D_slice κ₀ (Measure.dirac (-u)) 0 1) = ENNReal.ofReal (D_infty κ₀) ∧
      0 < D_infty κ₀ ∧ D_infty κ₀ < Real.log 2) ∧
    (∀ (ν : Measure ℝ), InKurtosisClass κ₀ ν → ∀ m : ℝ,
      D_inf κ₀ ν m ≤ ENNReal.ofReal (D_infty κ₀)) ∧
    (∀ (s : ℕ), 0 < s → ∀ m : ℝ,
      Measurable (fun x : Fin s → ℝ => D_inf κ₀ (empiricalMeasure x) m)) :=
  ⟨fun _ _ hlog => continuousOn_D_slice hκ hlog,
   fun u => D_slice_dirac_neg hκ u,
   ⟨D_infty_eq_iInf_dirac hκ, D_infty_bounds hκ⟩,
   fun _ hν m => D_inf_le_D_infty hκ hν m,
   fun _ hs m => measurable_D_inf_empirical (m := m) hκ hs⟩

-- Lemma 5(1): Two-half-line dispersion bound for any ν ∈ H_κ₀.

lemma exists_two_half_lines {κ₀ : ℝ} {ν : Measure ℝ} (hν : InKurtosisClass κ₀ ν) :
    ∃ (c r η : ℝ), 0 < r ∧ 0 < η ∧ η ≤ 1 / 4 ∧
      ENNReal.ofReal (2 * η) ≤ ν (Iic (c - r)) ∧
      ENNReal.ofReal (2 * η) ≤ ν (Ici (c + r)) := by
  rcases hν with ⟨hprob, h4, hvar, _⟩
  haveI : IsProbabilityMeasure ν := hprob
  -- Define median q = sInf { x : ℝ | 1/2 ≤ ν (Iic x) }.
  let S : Set ℝ := { x : ℝ | ENNReal.ofReal (1 / 2) ≤ ν (Iic x) }
  have hS_ne : S.Nonempty := by
    have hunion : (⋃ n : ℕ, Iic (n : ℝ)) = Set.univ := by
      ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      exact exists_nat_ge x
    have hmono : Monotone (fun n : ℕ => Iic (n : ℝ)) := fun m n hmn =>
      Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)
    have hsup : (⨆ n : ℕ, ν (Iic (n : ℝ))) = 1 := by
      rw [← hmono.measure_iUnion, hunion, measure_univ]
    have hlt : ENNReal.ofReal (1 / 2) < ⨆ n : ℕ, ν (Iic (n : ℝ)) := by
      rw [hsup, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    rw [lt_iSup_iff] at hlt
    rcases hlt with ⟨n, hn⟩
    exact ⟨(n : ℝ), hn.le⟩
  have hS_bdd : BddBelow S := by
    have hinter : (⋂ n : ℕ, Iic (-(n : ℝ))) = ∅ := by
      ext x; simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
      rcases exists_nat_gt (-x) with ⟨n, hn⟩
      exact ⟨n, by linarith⟩
    have hanti : Antitone (fun n : ℕ => Iic (-(n : ℝ))) := fun m n hmn =>
      Iic_subset_Iic.mpr (neg_le_neg (Nat.cast_le.mpr hmn))
    have hinf : (⨅ n : ℕ, ν (Iic (-(n : ℝ)))) = 0 := by
      rw [← hanti.measure_iInter (fun _ => measurableSet_Iic.nullMeasurableSet) ⟨0, measure_ne_top ν _⟩,
        hinter, measure_empty]
    have hlt : (⨅ n : ℕ, ν (Iic (-(n : ℝ)))) < ENNReal.ofReal (1 / 2) := by
      rw [hinf]; exact ENNReal.ofReal_pos.mpr (by norm_num)
    rw [iInf_lt_iff] at hlt
    rcases hlt with ⟨N, hN⟩
    refine ⟨-(N : ℝ), fun x hx => ?_⟩
    by_contra hlt_x
    push_neg at hlt_x
    have hle : ν (Iic x) ≤ ν (Iic (-(N : ℝ))) := measure_mono (Iic_subset_Iic.mpr hlt_x.le)
    have : ENNReal.ofReal (1 / 2) ≤ ν (Iic (-(N : ℝ))) := le_trans hx hle
    exact not_lt_of_ge this hN
  let q : ℝ := sInf S
  have hIic_q : ENNReal.ofReal (1 / 2) ≤ ν (Iic q) := by
    have hinter : (⋂ n : ℕ, Iic (q + 1 / (n + 1 : ℝ))) = Iic q := by
      ext x
      simp only [mem_iInter, mem_Iic]
      constructor
      · intro hx
        by_contra hgt
        push_neg at hgt
        rcases exists_nat_one_div_lt (sub_pos.mpr hgt) with ⟨n, hn⟩
        have hxn := hx n
        linarith
      · intro hx n
        have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
    have hanti : Antitone (fun n : ℕ => Iic (q + 1 / (n + 1 : ℝ))) := fun m n hmn => by
      refine Iic_subset_Iic.mpr ?_
      have h1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    rw [← hinter, hanti.measure_iInter (fun _ => measurableSet_Iic.nullMeasurableSet) ⟨0, measure_ne_top ν _⟩]
    refine le_iInf fun n => ?_
    have hlt : q < q + 1 / (n + 1 : ℝ) := lt_add_of_pos_right q (by positivity)
    rcases (csInf_lt_iff hS_bdd hS_ne).mp hlt with ⟨x, hxS, hx_lt⟩
    exact le_trans hxS (measure_mono (Iic_subset_Iic.mpr hx_lt.le))
  have hIio_q : ν (Iio q) ≤ ENNReal.ofReal (1 / 2) := by
    have hunion : (⋃ n : ℕ, Iic (q - 1 / (n + 1 : ℝ))) = Iio q := by
      ext x
      simp only [mem_iUnion, mem_Iic, mem_Iio]
      constructor
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
      · intro hx
        rcases exists_nat_one_div_lt (sub_pos.mpr hx) with ⟨n, hn⟩
        exact ⟨n, by linarith⟩
    have hmono : Monotone (fun n : ℕ => Iic (q - 1 / (n + 1 : ℝ))) := fun m n hmn => by
      refine Iic_subset_Iic.mpr ?_
      have h1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    rw [← hunion, hmono.measure_iUnion]
    refine iSup_le fun n => ?_
    have hnot : q - 1 / (n + 1 : ℝ) ∉ S := fun hmem => by
      have hle : q ≤ q - 1 / (n + 1 : ℝ) := csInf_le hS_bdd hmem
      have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    exact (not_le.mp hnot).le
  have hIci_q : ENNReal.ofReal (1 / 2) ≤ ν (Ici q) := by
    have hcompl : (Iio q)ᶜ = Ici q := compl_Iio
    have hadd := measure_add_measure_compl (μ := ν) (s := Iio q) measurableSet_Iio
    rw [hcompl, measure_univ] at hadd
    have hto := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hto
    have hle_real : (ν (Iio q)).toReal ≤ 1 / 2 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hIio_q
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    have hge_real : 1 / 2 ≤ (ν (Ici q)).toReal := by linarith
    have := ENNReal.ofReal_le_ofReal hge_real
    rwa [ENNReal.ofReal_toReal (measure_ne_top ν _)] at this
  -- Since variance ν > 0, ν {q} < 1, so either ν (Iio q) > 0 or ν (Ioi q) > 0.
  have hsing_lt1 : ν {q} < 1 := by
    by_contra hge
    have hsing1 : ν {q} = 1 := le_antisymm (by rw [← measure_univ (μ := ν)]; exact measure_mono (subset_univ _))
      (not_lt.mp hge)
    have hcompl0 : ν {q}ᶜ = 0 := by
      have hadd := measure_add_measure_compl (μ := ν) (measurableSet_singleton q)
      rw [hsing1, measure_univ] at hadd
      have hle0 : ν {q}ᶜ ≤ 0 := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (by simpa using hadd.le)
      exact le_antisymm hle0 (zero_le _)
    have hae : ∀ᵐ x ∂ν, x = q := by rw [ae_iff]; convert hcompl0 using 2
    have hvar0 : variance ν = 0 := by
      unfold variance
      have hm : mean ν = q := by
        unfold mean; rw [integral_congr_ae hae, integral_const]; simp [Measure.real]
      rw [hm]
      have hz : (fun x => (x - q) ^ 2) =ᵐ[ν] fun _ => 0 := by filter_upwards [hae] with x hx; simp [hx]
      rw [integral_congr_ae hz, integral_zero]
    linarith
  have hcases : 0 < ν (Iio q) ∨ 0 < ν (Ioi q) := by
    by_contra hboth
    push_neg at hboth
    have h1 : ν (Iio q) = 0 := le_antisymm hboth.1 (zero_le _)
    have h2 : ν (Ioi q) = 0 := le_antisymm hboth.2 (zero_le _)
    have hcov : (Set.univ : Set ℝ) ⊆ Iio q ∪ {q} ∪ Ioi q := fun x _ => by
      rcases lt_trichotomy x q with hlt | rfl | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hgt
    have hle : (1 : ℝ≥0∞) ≤ ν (Iio q) + ν {q} + ν (Ioi q) := by
      calc (1 : ℝ≥0∞) = ν Set.univ := measure_univ.symm
        _ ≤ ν (Iio q ∪ {q} ∪ Ioi q) := measure_mono hcov
        _ ≤ ν (Iio q ∪ {q}) + ν (Ioi q) := measure_union_le _ _
        _ ≤ ν (Iio q) + ν {q} + ν (Ioi q) := add_le_add_right (measure_union_le _ _) _
    rw [h1, h2, zero_add, add_zero] at hle
    exact not_lt_of_ge hle hsing_lt1
  have hcr_pos : ∃ c r : ℝ, 0 < r ∧ 0 < ν (Iic (c - r)) ∧ 0 < ν (Ici (c + r)) := by
    rcases hcases with hleft | hright
    · have hunion : (⋃ n : ℕ, Iic (q - 2 / (n + 1 : ℝ))) = Iio q := by
        ext x; simp only [mem_iUnion, mem_Iic, mem_Iio]
        constructor
        · rintro ⟨n, hn⟩
          have hpos : (0 : ℝ) < 2 / (n + 1 : ℝ) := by positivity
          linarith
        · intro hx
          rcases exists_nat_one_div_lt (half_pos (sub_pos.mpr hx)) with ⟨n, hn⟩
          exact ⟨n, by linarith [show (2 : ℝ) / (n + 1 : ℝ) = 2 * (1 / (n + 1 : ℝ)) by ring]⟩
      have hmono : Monotone (fun n : ℕ => Iic (q - 2 / (n + 1 : ℝ))) := fun m n hmn => by
        refine Iic_subset_Iic.mpr ?_
        have h1 : (2 : ℝ) / (n + 1 : ℝ) ≤ 2 / (m + 1 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith
      rw [← hunion, hmono.measure_iUnion, lt_iSup_iff] at hleft
      rcases hleft with ⟨n, hn⟩
      let r : ℝ := 1 / (n + 1 : ℝ)
      refine ⟨q - r, r, by positivity, ?_, ?_⟩
      · have heq : q - r - r = q - 2 / (n + 1 : ℝ) := by simp only [r]; ring
        rwa [heq]
      · have heq : q - r + r = q := by ring
        rw [heq]
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hIci_q
    · have hunion : (⋃ n : ℕ, Ici (q + 2 / (n + 1 : ℝ))) = Ioi q := by
        ext x; simp only [mem_iUnion, mem_Ici, mem_Ioi]
        constructor
        · rintro ⟨n, hn⟩
          have hpos : (0 : ℝ) < 2 / (n + 1 : ℝ) := by positivity
          linarith
        · intro hx
          rcases exists_nat_one_div_lt (half_pos (sub_pos.mpr hx)) with ⟨n, hn⟩
          exact ⟨n, by linarith [show (2 : ℝ) / (n + 1 : ℝ) = 2 * (1 / (n + 1 : ℝ)) by ring]⟩
      have hmono : Monotone (fun n : ℕ => Ici (q + 2 / (n + 1 : ℝ))) := fun m n hmn => by
        refine Ici_subset_Ici.mpr ?_
        have h1 : (2 : ℝ) / (n + 1 : ℝ) ≤ 2 / (m + 1 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith
      rw [← hunion, hmono.measure_iUnion, lt_iSup_iff] at hright
      rcases hright with ⟨n, hn⟩
      let r : ℝ := 1 / (n + 1 : ℝ)
      refine ⟨q + r, r, by positivity, ?_, ?_⟩
      · have heq : q + r - r = q := by ring
        rw [heq]
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hIic_q
      · have heq : q + r + r = q + 2 / (n + 1 : ℝ) := by simp only [r]; ring
        rwa [heq]
  rcases hcr_pos with ⟨c, r, hr_pos, hL_pos, hR_pos⟩
  have hL_real : 0 < (ν (Iic (c - r))).toReal := ENNReal.toReal_pos hL_pos.ne' (measure_ne_top _ _)
  have hR_real : 0 < (ν (Ici (c + r))).toReal := ENNReal.toReal_pos hR_pos.ne' (measure_ne_top _ _)
  let η : ℝ := (1 / 2) * min (min (ν (Iic (c - r))).toReal (ν (Ici (c + r))).toReal) (1 / 2)
  have hη_pos : 0 < η := by simp only [η]; positivity
  have hη_le : η ≤ 1 / 4 := by
    simp only [η]
    have h1 : min (min (ν (Iic (c - r))).toReal (ν (Ici (c + r))).toReal) (1 / 2) ≤ 1 / 2 :=
      min_le_right _ _
    linarith
  have h2η_L : ENNReal.ofReal (2 * η) ≤ ν (Iic (c - r)) := by
    have hle : 2 * η ≤ (ν (Iic (c - r))).toReal := by
      simp only [η]
      have h1 := min_le_left (min (ν (Iic (c - r))).toReal (ν (Ici (c + r))).toReal) (1 / 2)
      have h2 := min_le_left (ν (Iic (c - r))).toReal (ν (Ici (c + r))).toReal
      linarith
    have := ENNReal.ofReal_le_ofReal hle
    rwa [ENNReal.ofReal_toReal (measure_ne_top _ _)] at this
  have h2η_R : ENNReal.ofReal (2 * η) ≤ ν (Ici (c + r)) := by
    have hle : 2 * η ≤ (ν (Ici (c + r))).toReal := by
      simp only [η]
      have h1 := min_le_left (min (ν (Iic (c - r))).toReal (ν (Ici (c + r))).toReal) (1 / 2)
      have h2 := min_le_right (ν (Iic (c - r))).toReal (ν (Ici (c + r))).toReal
      linarith
    have := ENNReal.ofReal_le_ofReal hle
    rwa [ENNReal.ofReal_toReal (measure_ne_top _ _)] at this
  exact ⟨c, r, η, hr_pos, hη_pos, hη_le, h2η_L, h2η_R⟩

lemma D_slice_dispersion_bound {κ₀ c r q μ' σ' : ℝ} (hκ : 1 < κ₀) (hr : 0 < r) (hσ' : 0 < σ')
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlog : Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν)
    (hq0 : 0 ≤ q) (hqL : ENNReal.ofReal q ≤ ν (Iic (c - r)))
    (hqR : ENNReal.ofReal q ≤ ν (Ici (c + r))) :
    ENNReal.ofReal (q * Real.log (1 / 2 + r ^ 4 / (2 * κ₀ * σ' ^ 4)) - (1 - q) * Real.log 2) ≤
      D_slice κ₀ ν μ' σ' := by
  let E : Set ℝ := { x | r ≤ |x - μ'| }
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (by fun_prop)
  have hE_ge : ENNReal.ofReal q ≤ ν E := by
    by_cases hμ : c ≤ μ'
    · refine le_trans hqL (measure_mono fun x hx => ?_)
      show r ≤ |x - μ'|
      rw [abs_of_nonpos (by linarith [mem_Iic.mp hx])]
      linarith [mem_Iic.mp hx]
    · refine le_trans hqR (measure_mono fun x hx => ?_)
      show r ≤ |x - μ'|
      rw [abs_of_nonneg (by linarith [mem_Ici.mp hx])]
      linarith [mem_Ici.mp hx]
  let p : ℝ := (ν E).toReal
  have hp_ge_q : q ≤ p := by
    have := ENNReal.toReal_mono (measure_ne_top ν E) hE_ge
    rwa [ENNReal.toReal_ofReal hq0] at this
  have hp_le1 : p ≤ 1 := by
    have h1 : ν E ≤ ν univ := measure_mono (subset_univ _)
    rw [measure_univ] at h1
    simpa [p] using ENNReal.toReal_mono ENNReal.one_ne_top h1
  let a : ℝ := Real.log (1 / 2 + r ^ 4 / (2 * κ₀ * σ' ^ 4))
  have hκ0 : 0 < κ₀ := by linarith
  have ha_gt : -Real.log 2 < a := by
    have h1 : (1 : ℝ) / 2 < 1 / 2 + r ^ 4 / (2 * κ₀ * σ' ^ 4) := by
      have : 0 < r ^ 4 / (2 * κ₀ * σ' ^ 4) := by positivity
      linarith
    have hlog_lt := Real.log_lt_log (by norm_num) h1
    have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hhalf] at hlog_lt
    exact hlog_lt
  -- Evaluate Theorem 3 weak duality at theta0 κ₀.
  have hθ0 := theta0_mem_Theta hκ
  have hW_pos : ∀ x, 0 < W_loc κ₀ μ' σ' x (theta0 κ₀) := fun x => by
    unfold W_loc
    rw [← W_theta0_ge_half hκ]
    have : 0 ≤ ((x - μ') / σ') ^ 4 / (2 * κ₀) := by positivity
    linarith
  have hW_int : Integrable (fun x => Real.log (W_loc κ₀ μ' σ' x (theta0 κ₀))) ν := by
    have h0 := integrable_log_W_loc_interior (μ := μ') hκ hσ' hlog (theta0_mem_Theta hκ)
      (τ := 1 / 2) (by norm_num) (by norm_num)
    have hcomb : (1 - (1 / 2 : ℝ)) • theta0 κ₀ + (1 / 2 : ℝ) • theta0 κ₀ = theta0 κ₀ := by
      ext i; simp; ring
    rwa [hcomb] at h0
  let step : ℝ → ℝ := fun x => E.indicator (fun _ => a) x + Eᶜ.indicator (fun _ => -Real.log 2) x
  have hstep_int : Integrable step ν :=
    ((integrable_const a).indicator hE_meas).add ((integrable_const (-Real.log 2)).indicator hE_meas.compl)
  have hstep_le : ∀ x, step x ≤ Real.log (W_loc κ₀ μ' σ' x (theta0 κ₀)) := by
    intro x
    have hW_eq : W_loc κ₀ μ' σ' x (theta0 κ₀) = 1 / 2 + ((x - μ') / σ') ^ 4 / (2 * κ₀) := by
      unfold W_loc; exact (W_theta0_ge_half hκ _).symm
    by_cases hx : x ∈ E
    · have hnot : x ∉ Eᶜ := fun h => h hx
      simp only [step, indicator_of_mem hx, indicator_of_notMem hnot, add_zero]
      rw [hW_eq]
      refine Real.log_le_log (by positivity) ?_
      have habs : r ≤ |x - μ'| := hx
      have hr4 : r ^ 4 ≤ (x - μ') ^ 4 := by
        have h := pow_le_pow_left₀ hr.le habs 4
        have heq : |x - μ'| ^ 4 = (x - μ') ^ 4 := by
          calc |x - μ'| ^ 4 = (|x - μ'| ^ 2) ^ 2 := by ring
            _ = ((x - μ') ^ 2) ^ 2 := by rw [sq_abs]
            _ = (x - μ') ^ 4 := by ring
        rwa [heq] at h
      have hdiv : r ^ 4 / (2 * κ₀ * σ' ^ 4) ≤ ((x - μ') / σ') ^ 4 / (2 * κ₀) := by
        have heq : ((x - μ') / σ') ^ 4 / (2 * κ₀) = (x - μ') ^ 4 / (2 * κ₀ * σ' ^ 4) := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right hr4 (by positivity)
      linarith
    · have hmem : x ∈ Eᶜ := hx
      simp only [step, indicator_of_notMem hx, indicator_of_mem hmem, zero_add]
      rw [hW_eq]
      have h1 : (1 : ℝ) / 2 ≤ 1 / 2 + ((x - μ') / σ') ^ 4 / (2 * κ₀) := by
        have : 0 ≤ ((x - μ') / σ') ^ 4 / (2 * κ₀) := by positivity
        linarith
      have hlog_le := Real.log_le_log (by norm_num) h1
      have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hhalf] at hlog_le
      exact hlog_le
  have hstep_val : ∫ x, step x ∂ν = p * a - (1 - p) * Real.log 2 := by
    simp only [step]
    rw [integral_add ((integrable_const a).indicator hE_meas)
        ((integrable_const (-Real.log 2)).indicator hE_meas.compl),
      integral_indicator_const _ hE_meas, integral_indicator_const _ hE_meas.compl,
      smul_eq_mul, smul_eq_mul]
    have hcompl_real : ν.real Eᶜ = 1 - p := by
      have hadd := measure_add_measure_compl (μ := ν) hE_meas
      rw [measure_univ] at hadd
      have hto := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hto
      simp only [Measure.real, p] at hto ⊢
      linarith
    rw [hcompl_real]
    simp only [Measure.real, p]
    ring
  have hmono_q : q * a - (1 - q) * Real.log 2 ≤ p * a - (1 - p) * Real.log 2 := by nlinarith
  have hint_ge : q * a - (1 - q) * Real.log 2 ≤ ∫ x, Real.log (W_loc κ₀ μ' σ' x (theta0 κ₀)) ∂ν := by
    have hle := integral_mono hstep_int hW_int hstep_le
    rw [hstep_val] at hle
    linarith
  have hweak := (theorem3_strong_duality (μ := μ') hκ hσ' hlog).choose_spec.2.2.2.2.2.2.1 (theta0 κ₀) hθ0
  unfold dualObj at hweak
  rw [if_pos ⟨ae_of_all _ hW_pos, hW_int⟩] at hweak
  by_cases h0 : 0 ≤ q * a - (1 - q) * Real.log 2
  · have hI0 : 0 ≤ ∫ x, Real.log (W_loc κ₀ μ' σ' x (theta0 κ₀)) ∂ν := le_trans h0 hint_ge
    have hcoe : ((∫ x, Real.log (W_loc κ₀ μ' σ' x (theta0 κ₀)) ∂ν : ℝ) : EReal) =
        (ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ μ' σ' x (theta0 κ₀)) ∂ν) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hI0]
    rw [hcoe, EReal.coe_ennreal_le_coe_ennreal_iff] at hweak
    exact le_trans (ENNReal.ofReal_le_ofReal hint_ge) hweak
  · push_neg at h0
    rw [ENNReal.ofReal_of_nonpos h0.le]
    exact zero_le _

-- Elementary Pinsker L1 bound via klFun(x) ≥ 3(x-1)^2 / (2(x+2)) and AM-GM.

lemma klFun_ge_pinsker {x : ℝ} (hx : 0 ≤ x) :
    3 * (x - 1) ^ 2 / (2 * (x + 2)) ≤ InformationTheory.klFun x := by
  by_cases hx0 : x = 0
  · subst hx0
    unfold InformationTheory.klFun
    norm_num
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  let h : ℝ → ℝ := fun t => InformationTheory.klFun t - 3 * (t - 1) ^ 2 / (2 * (t + 2))
  let h' : ℝ → ℝ := fun t => Real.log t - 3 * (t - 1) * (t + 5) / (2 * (t + 2) ^ 2)
  have hd_h : ∀ t > 0, HasDerivAt h (h' t) t := by
    intro t ht
    have ht2 : t + 2 ≠ 0 := by linarith
    have hkl : HasDerivAt InformationTheory.klFun (Real.log t) t := by
      unfold InformationTheory.klFun
      have h1 : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
      have h2 := (h1.add_const (1 : ℝ)).sub (hasDerivAt_id t)
      convert h2 using 1
      field_simp [ht.ne']
      ring
    have hnum : HasDerivAt (fun s : ℝ => 3 * (s - 1) ^ 2) (6 * (t - 1)) t := by
      have h1 : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have h2 := h1.pow 2
      have h3 := h2.const_mul (3 : ℝ)
      convert h3 using 1; ring
    have hden : HasDerivAt (fun s : ℝ => 2 * (s + 2)) 2 t := by
      have h1 := ((hasDerivAt_id t).add_const (2 : ℝ)).const_mul (2 : ℝ)
      convert h1 using 1; ring
    have hq := hnum.div hden (by positivity : 2 * (t + 2) ≠ 0)
    have hsub := hkl.sub hq
    convert hsub using 1
    simp only [h']
    field_simp [ht2]
    ring
  have hd_h' : ∀ t > 0, HasDerivAt h' ((t - 1) ^ 2 * (t + 8) / (t * (t + 2) ^ 3)) t := by
    intro t ht
    have ht2 : t + 2 ≠ 0 := by linarith
    have hlog := Real.hasDerivAt_log ht.ne'
    have hnum : HasDerivAt (fun s : ℝ => 3 * (s - 1) * (s + 5)) (6 * t + 12) t := by
      have h1 : HasDerivAt (fun s : ℝ => 3 * (s - 1)) 3 t := by
        simpa using ((hasDerivAt_id t).sub_const 1).const_mul (3 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => s + 5) 1 t := (hasDerivAt_id t).add_const 5
      convert h1.mul h2 using 1; ring
    have hden : HasDerivAt (fun s : ℝ => 2 * (s + 2) ^ 2) (4 * (t + 2)) t := by
      have h1 := (((hasDerivAt_id t).add_const (2 : ℝ)).pow 2).const_mul (2 : ℝ)
      convert h1 using 1; dsimp only [id]; ring
    have hq := hnum.div hden (by positivity : 2 * (t + 2) ^ 2 ≠ 0)
    have hsub := hlog.sub hq
    convert hsub using 1
    field_simp [ht.ne', ht2]
    ring
  have hh'_mono : MonotoneOn h' (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun t ht => (hd_h' t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hd_h' t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have ht_pos : 0 < t := ht
      rw [(hd_h' t ht_pos).deriv]
      positivity
  have hh'1 : h' 1 = 0 := by simp [h']
  have hh1 : h 1 = 0 := by simp [h, InformationTheory.klFun]
  have hh_nn : 0 ≤ h x := by
    rcases le_or_gt x 1 with hle1 | hgt1
    · have hanti : AntitoneOn h (Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
        · exact fun t ht => (hd_h t ht.1).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          exact (hd_h t ht.1).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          rw [(hd_h t ht.1).deriv, ← hh'1]
          exact hh'_mono ht.1 (mem_Ioi.mpr zero_lt_one) ht.2.le
      rw [← hh1]
      exact hanti ⟨hx_pos, hle1⟩ ⟨zero_lt_one, le_rfl⟩ hle1
    · have hmono : MonotoneOn h (Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · exact fun t ht => (hd_h t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          exact (hd_h t (lt_trans zero_lt_one ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht1 : (1 : ℝ) < t := ht
          rw [(hd_h t (lt_trans zero_lt_one ht1)).deriv, ← hh'1]
          exact hh'_mono (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (lt_trans zero_lt_one ht1)) ht1.le
      rw [← hh1]
      exact hmono (mem_Ici.mpr le_rfl) hgt1.le hgt1.le
  show 3 * (x - 1) ^ 2 / (2 * (x + 2)) ≤ InformationTheory.klFun x
  linarith [show h x = InformationTheory.klFun x - 3 * (x - 1) ^ 2 / (2 * (x + 2)) from rfl]

lemma pinsker_L1_rnDeriv {α : Type*} [MeasurableSpace α]
    {ν lam : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure lam]
    (hkl : InformationTheory.klDiv ν lam ≠ ⊤) :
    let f := fun x => (ν.rnDeriv lam x).toReal
    ν ≪ lam ∧
      Integrable (fun x => |f x - 1|) lam ∧
      ∫ x, |f x - 1| ∂lam ≤ Real.sqrt (2 * (InformationTheory.klDiv ν lam).toReal) := by
  intro f
  rw [InformationTheory.klDiv_ne_top_iff] at hkl
  rcases hkl with ⟨hac, hllr_int⟩
  have hf_int : Integrable f lam := Measure.integrable_toReal_rnDeriv
  have habs_int : Integrable (fun x => |f x - 1|) lam := (hf_int.sub (integrable_const 1)).abs
  refine ⟨hac, habs_int, ?_⟩
  by_cases hzero : InformationTheory.klDiv ν lam = 0
  · have heq : ν = lam := (InformationTheory.klDiv_eq_zero_iff).mp hzero
    subst heq
    have hrn1 : ν.rnDeriv ν =ᵐ[ν] 1 := Measure.rnDeriv_self ν
    have hz : (fun x => |f x - 1|) =ᵐ[ν] fun _ => 0 := by
      filter_upwards [hrn1] with x hx
      simp [f, hx]
    rw [integral_congr_ae hz, integral_zero]
    exact Real.sqrt_nonneg _
  · have hkl_ne_top : InformationTheory.klDiv ν lam ≠ ⊤ :=
      InformationTheory.klDiv_ne_top_iff.mpr ⟨hac, hllr_int⟩
    have hkl_pos : 0 < (InformationTheory.klDiv ν lam).toReal :=
      ENNReal.toReal_pos hzero hkl_ne_top
    let K : ℝ := (InformationTheory.klDiv ν lam).toReal
    have hkl_int : Integrable (fun x => InformationTheory.klFun (f x)) lam :=
      (InformationTheory.integrable_klFun_rnDeriv_iff hac).mpr hllr_int
    have hkl_eq : K = ∫ x, InformationTheory.klFun (f x) ∂lam :=
      InformationTheory.toReal_klDiv_eq_integral_klFun hac
    have hrat_int : Integrable (fun x => (f x - 1) ^ 2 / (f x + 2)) lam := by
      have hmeas : Measurable (fun x => (f x - 1) ^ 2 / (f x + 2)) :=
        (((Measure.measurable_rnDeriv ν lam).ennreal_toReal.sub measurable_const).pow_const 2).div
          ((Measure.measurable_rnDeriv ν lam).ennreal_toReal.add measurable_const)
      refine (hkl_int.const_mul (2 / 3)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards with x
      have hf_nn : 0 ≤ f x := ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hp := klFun_ge_pinsker hf_nn
      have hden : 0 < f x + 2 := by linarith
      have hsimp : 3 * (f x - 1) ^ 2 / (2 * (f x + 2)) = (3 / 2) * ((f x - 1) ^ 2 / (f x + 2)) := by
        field_simp [hden.ne']
      linarith
    have hrat_le : ∫ x, (f x - 1) ^ 2 / (f x + 2) ∂lam ≤ (2 / 3) * K := by
      have h1 : ∫ x, (3 / 2) * ((f x - 1) ^ 2 / (f x + 2)) ∂lam ≤
          ∫ x, InformationTheory.klFun (f x) ∂lam := by
        refine integral_mono (hrat_int.const_mul _) hkl_int fun x => ?_
        have hf_nn : 0 ≤ f x := ENNReal.toReal_nonneg
        have hden : 0 < f x + 2 := by linarith
        have hp := klFun_ge_pinsker hf_nn
        have : (3 / 2) * ((f x - 1) ^ 2 / (f x + 2)) = 3 * (f x - 1) ^ 2 / (2 * (f x + 2)) := by
          field_simp [hden.ne']
        linarith
      rw [integral_const_mul, ← hkl_eq] at h1
      linarith
    let t : ℝ := Real.sqrt (2 * K) / 3
    have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
    have hamgm : ∀ x, |f x - 1| ≤ (1 / (2 * t)) * ((f x - 1) ^ 2 / (f x + 2)) + (t / 2) * (f x + 2) := by
      intro x
      have hf_nn : 0 ≤ f x := ENNReal.toReal_nonneg
      have hden : 0 < f x + 2 := by linarith
      have hsq : 0 ≤ (|f x - 1| - t * (f x + 2)) ^ 2 := sq_nonneg _
      have habs_sq : |f x - 1| ^ 2 = (f x - 1) ^ 2 := sq_abs _
      have h1 : 2 * t * (f x + 2) * |f x - 1| ≤ (f x - 1) ^ 2 + t ^ 2 * (f x + 2) ^ 2 := by nlinarith
      have hmul_pos : 0 < 2 * t * (f x + 2) := by positivity
      have hdiv : |f x - 1| ≤ ((f x - 1) ^ 2 + t ^ 2 * (f x + 2) ^ 2) / (2 * t * (f x + 2)) :=
        (le_div_iff₀ hmul_pos).mpr (by linarith)
      have hsimp : ((f x - 1) ^ 2 + t ^ 2 * (f x + 2) ^ 2) / (2 * t * (f x + 2)) =
          (1 / (2 * t)) * ((f x - 1) ^ 2 / (f x + 2)) + (t / 2) * (f x + 2) := by
        field_simp [ht_pos.ne', hden.ne']
      linarith
    have hint_f2 : ∫ x, (f x + 2) ∂lam = 3 := by
      rw [integral_add hf_int (integrable_const 2), Measure.integral_toReal_rnDeriv hac, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      norm_num
    have h2_int : Integrable (fun x => (t / 2) * (f x + 2)) lam :=
      (hf_int.add (integrable_const 2)).const_mul (t / 2)
    have h1_int : Integrable (fun x => (1 / (2 * t)) * ((f x - 1) ^ 2 / (f x + 2))) lam :=
      hrat_int.const_mul (1 / (2 * t))
    have hsum_int : Integrable (fun x => (1 / (2 * t)) * ((f x - 1) ^ 2 / (f x + 2)) +
        (t / 2) * (f x + 2)) lam := h1_int.add h2_int
    have hbound := integral_mono habs_int hsum_int hamgm
    rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul, hint_f2] at hbound
    have hstep : (1 / (2 * t)) * ∫ x, (f x - 1) ^ 2 / (f x + 2) ∂lam + (t / 2) * 3 ≤
        (1 / (2 * t)) * ((2 / 3) * K) + (3 * t) / 2 := by
      have := mul_le_mul_of_nonneg_left hrat_le (by positivity : 0 ≤ 1 / (2 * t))
      linarith
    have hsimp : (1 / (2 * t)) * ((2 / 3) * K) + (3 * t) / 2 = Real.sqrt (2 * K) := by
      have hs_pos : 0 < Real.sqrt (2 * K) := Real.sqrt_pos.mpr (by linarith)
      have hs_sq : Real.sqrt (2 * K) ^ 2 = 2 * K := Real.sq_sqrt (by linarith)
      simp only [t]
      field_simp [hs_pos.ne']
      nlinarith
    linarith

-- Lemma 5(2): Strict positivity 0 < D_inf κ₀ ν m ≤ D_infty κ₀ for m > mean ν.

-- Helper for Lemma 5(2): contradiction on standardized ν₀ with mean 0, variance 1.

lemma lemma5_positivity_std_BR_bounds {R κ δ_kl : ℝ}
    (hR_pos : 0 < R) (hδ_kl_pos : 0 < δ_kl)
    (hδ_def : δ_kl = min (κ / R ^ 4) (1 / R ^ 2))
    {ν₀ lam : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure lam]
    (h4_ν₀ : Integrable (fun x : ℝ => x ^ 4) ν₀)
    (hmean₀ : mean ν₀ = 0) (hvar₀ : variance ν₀ = 1) (hκ_eq : κ = ∫ x, x ^ 4 ∂ν₀)
    (h4_lam : Integrable (fun x : ℝ => x ^ 4) lam)
    (hkl_small : InformationTheory.klDiv ν₀ lam < ENNReal.ofReal (δ_kl ^ 2 / 2)) :
    lam.real (Icc (-R) R)ᶜ ≤ 2 * κ / R ^ 4 ∧
      |∫ x in Icc (-R) R, x ∂lam| ≤ 2 / R := by
  have hkl_ne_top : InformationTheory.klDiv ν₀ lam ≠ ⊤ :=
    (lt_of_lt_of_le hkl_small ENNReal.ofReal_lt_top.le).ne
  have hpinsker := pinsker_L1_rnDeriv hkl_ne_top
  rcases hpinsker with ⟨hac, habs_int, hL1_le⟩
  let f : ℝ → ℝ := fun x => (ν₀.rnDeriv lam x).toReal
  have hd_le : ∫ x, |f x - 1| ∂lam ≤ δ_kl := by
    have h1 : (InformationTheory.klDiv ν₀ lam).toReal ≤ δ_kl ^ 2 / 2 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_small.le
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have h2 : 2 * (InformationTheory.klDiv ν₀ lam).toReal ≤ δ_kl ^ 2 := by linarith
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq hδ_kl_pos.le] at h3
    exact le_trans hL1_le h3
  let B_R : Set ℝ := Icc (-R) R
  have hBR_meas : MeasurableSet B_R := measurableSet_Icc
  let p_k : ℝ := lam.real B_Rᶜ
  have hν_tail : ν₀.real B_Rᶜ ≤ κ / R ^ 4 := by
    have hstep : ∫ x in B_Rᶜ, (R ^ 4 : ℝ) ∂ν₀ ≤ ∫ x, x ^ 4 ∂ν₀ := by
      calc ∫ x in B_Rᶜ, (R ^ 4 : ℝ) ∂ν₀
          ≤ ∫ x in B_Rᶜ, x ^ 4 ∂ν₀ := by
            refine setIntegral_mono_on (integrable_const _).integrableOn h4_ν₀.integrableOn
              hBR_meas.compl fun x hx => ?_
            have habs : R < |x| := by
              rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
              rcases hx with hlt | hgt
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            have h4 := pow_le_pow_left₀ hR_pos.le habs.le 4
            have heq : |x| ^ 4 = x ^ 4 := by
              calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
                _ = (x ^ 2) ^ 2 := by rw [sq_abs]
                _ = x ^ 4 := by ring
            rwa [heq] at h4
        _ ≤ ∫ x, x ^ 4 ∂ν₀ :=
            setIntegral_le_integral h4_ν₀ (ae_of_all _ fun x => by positivity)
    rw [setIntegral_const, smul_eq_mul, ← hκ_eq] at hstep
    rw [le_div_iff₀ (pow_pos hR_pos 4)]
    exact hstep
  have htail_diff : |ν₀.real B_Rᶜ - p_k| ≤ δ_kl := by
    have hν_eq : ν₀.real B_Rᶜ = ∫ x in B_Rᶜ, f x ∂lam := by
      have hwd := Measure.withDensity_rnDeriv_eq ν₀ lam hac
      have h1 : ν₀ B_Rᶜ = ∫⁻ x in B_Rᶜ, ν₀.rnDeriv lam x ∂lam := by
        rw [← withDensity_apply _ hBR_meas.compl, hwd]
      rw [Measure.real, h1]
      have hcongr : (fun x => ENNReal.ofReal (f x)) =ᵐ[lam.restrict B_Rᶜ] ν₀.rnDeriv lam := by
        filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top ν₀ lam)] with x hx
        exact ENNReal.ofReal_toReal hx.ne
      rw [← lintegral_congr_ae hcongr]
      exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
        (Measure.measurable_rnDeriv ν₀ lam).ennreal_toReal.aestronglyMeasurable).symm
    have hdiff : ν₀.real B_Rᶜ - p_k = ∫ x in B_Rᶜ, (f x - 1) ∂lam := by
      rw [hν_eq, integral_sub (Measure.integrable_toReal_rnDeriv.integrableOn)
        (integrable_const (1 : ℝ)).integrableOn, setIntegral_const, smul_eq_mul, mul_one]
    rw [hdiff]
    calc |∫ x in B_Rᶜ, (f x - 1) ∂lam|
        ≤ ∫ x in B_Rᶜ, |f x - 1| ∂lam := abs_integral_le_integral_abs
      _ ≤ ∫ x, |f x - 1| ∂lam := setIntegral_le_integral habs_int (ae_of_all _ fun _ => abs_nonneg _)
      _ ≤ δ_kl := hd_le
  have hpk_le : p_k ≤ 2 * κ / R ^ 4 := by
    have h1 : p_k - ν₀.real B_Rᶜ ≤ δ_kl := by linarith [(abs_le.mp htail_diff).1]
    have h2 : δ_kl ≤ κ / R ^ 4 := by rw [hδ_def]; exact min_le_left _ _
    have h3 : κ / R ^ 4 + κ / R ^ 4 = 2 * κ / R ^ 4 := by ring
    linarith
  have hν_BR : |∫ x in B_R, x ∂ν₀| ≤ 1 / R := by
    have h1_ν₀ := integrable_id_of_pow_four h4_ν₀
    have h2_ν₀ := integrable_sq_of_pow_four h4_ν₀
    have hsum0 : ∫ x in B_R, x ∂ν₀ + ∫ x in B_Rᶜ, x ∂ν₀ = 0 := by
      rw [integral_add_compl hBR_meas h1_ν₀]; exact hmean₀
    have heq_neg : ∫ x in B_R, x ∂ν₀ = -(∫ x in B_Rᶜ, x ∂ν₀) := by linarith
    rw [heq_neg, abs_neg]
    calc |∫ x in B_Rᶜ, x ∂ν₀|
        ≤ ∫ x in B_Rᶜ, |x| ∂ν₀ := abs_integral_le_integral_abs
      _ ≤ ∫ x in B_Rᶜ, x ^ 2 / R ∂ν₀ := by
          refine setIntegral_mono_on h1_ν₀.abs.integrableOn (h2_ν₀.div_const R).integrableOn
            hBR_meas.compl fun x hx => ?_
          have habs : R < |x| := by
            rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
            rcases hx with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [le_div_iff₀ hR_pos]
          have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
          nlinarith [abs_nonneg x]
      _ ≤ ∫ x, x ^ 2 / R ∂ν₀ :=
          setIntegral_le_integral (h2_ν₀.div_const R) (ae_of_all _ fun x => by positivity)
      _ = 1 / R := by
          rw [integral_div]
          have hx2 : ∫ x, x ^ 2 ∂ν₀ = 1 := by
            have hv := hvar₀; unfold variance at hv; rw [hmean₀] at hv; simpa using hv
          rw [hx2]
  have hlam_BR_diff : |∫ x in B_R, x ∂ν₀ - ∫ x in B_R, x ∂lam| ≤ 1 / R := by
    have h1_lam := integrable_id_of_pow_four h4_lam
    have h1_ν₀ := integrable_id_of_pow_four h4_ν₀
    have hf_meas : Measurable f := (Measure.measurable_rnDeriv ν₀ lam).ennreal_toReal
    have hf_int : Integrable f lam := Measure.integrable_toReal_rnDeriv
    have hfx_int : Integrable (fun x => f x * x) (lam.restrict B_R) := by
      refine (hf_int.integrableOn.const_mul R).mono'
        (hf_meas.mul measurable_id).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hBR_meas] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have habs : |x| ≤ R := abs_le.mpr hx
      have := mul_le_mul_of_nonneg_left habs (ENNReal.toReal_nonneg : 0 ≤ f x)
      linarith
    have hν_eq_lam : ∫ x in B_R, x ∂ν₀ = ∫ x in B_R, f x * x ∂lam := by
      have hwd := Measure.withDensity_rnDeriv_eq ν₀ lam hac
      have hnonneg_eq : ∫ x in B_R, (x + R) ∂ν₀ = ∫ x in B_R, f x * (x + R) ∂lam := by
        have h1 : ∫ x in B_R, (x + R) ∂ν₀ = (∫⁻ x in B_R, ENNReal.ofReal (x + R) ∂ν₀).toReal :=
          integral_eq_lintegral_of_nonneg_ae
            (ae_restrict_of_forall_mem hBR_meas fun x hx => by
              have hlo : -R ≤ x := hx.1
              show 0 ≤ x + R; linarith) (by fun_prop)
        have h2 : ∫ x in B_R, f x * (x + R) ∂lam =
            (∫⁻ x in B_R, ENNReal.ofReal (f x * (x + R)) ∂lam).toReal :=
          integral_eq_lintegral_of_nonneg_ae
            (ae_restrict_of_forall_mem hBR_meas fun x hx =>
              mul_nonneg ENNReal.toReal_nonneg (by have hlo : -R ≤ x := hx.1; linarith))
            (hf_meas.mul (by fun_prop)).aestronglyMeasurable
        rw [h1, h2]; congr 1
        have hmeas_xR : Measurable (fun x : ℝ => ENNReal.ofReal (x + R)) :=
          ENNReal.measurable_ofReal.comp (by fun_prop)
        calc ∫⁻ x in B_R, ENNReal.ofReal (x + R) ∂ν₀
            = ∫⁻ x in B_R, ENNReal.ofReal (x + R) ∂(lam.withDensity (ν₀.rnDeriv lam)) := by rw [hwd]
          _ = ∫⁻ x in B_R, ν₀.rnDeriv lam x * ENNReal.ofReal (x + R) ∂lam := by
              rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (Measure.measurable_rnDeriv ν₀ lam) hmeas_xR hBR_meas]
              rfl
          _ = ∫⁻ x in B_R, ENNReal.ofReal (f x * (x + R)) ∂lam := by
              refine lintegral_congr_ae ?_
              filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top ν₀ lam)] with x hx
              simp only [f]
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
      have hconst_eq : ∫ x in B_R, R ∂ν₀ = ∫ x in B_R, f x * R ∂lam := by
        have h1 : ∫ x in B_R, R ∂ν₀ = (∫⁻ _x in B_R, ENNReal.ofReal R ∂ν₀).toReal :=
          integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hR_pos.le) (by fun_prop)
        have h2 : ∫ x in B_R, f x * R ∂lam = (∫⁻ x in B_R, ENNReal.ofReal (f x * R) ∂lam).toReal :=
          integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun _ => mul_nonneg ENNReal.toReal_nonneg hR_pos.le)
            (hf_meas.mul measurable_const).aestronglyMeasurable
        rw [h1, h2]; congr 1
        calc ∫⁻ _x in B_R, ENNReal.ofReal R ∂ν₀
            = ∫⁻ _x in B_R, ENNReal.ofReal R ∂(lam.withDensity (ν₀.rnDeriv lam)) := by rw [hwd]
          _ = ∫⁻ x in B_R, ν₀.rnDeriv lam x * ENNReal.ofReal R ∂lam := by
              rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (Measure.measurable_rnDeriv ν₀ lam) measurable_const hBR_meas]
              rfl
          _ = ∫⁻ x in B_R, ENNReal.ofReal (f x * R) ∂lam := by
              refine lintegral_congr_ae ?_
              filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top ν₀ lam)] with x hx
              simp only [f]
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
      have hsplit1 : ∫ x in B_R, (x + R) ∂ν₀ = (∫ x in B_R, x ∂ν₀) + ∫ x in B_R, R ∂ν₀ :=
        integral_add h1_ν₀.integrableOn (integrable_const R).integrableOn
      have hsplit2 : ∫ x in B_R, f x * (x + R) ∂lam =
          (∫ x in B_R, f x * x ∂lam) + ∫ x in B_R, f x * R ∂lam := by
        have heq : (fun x => f x * (x + R)) = fun x => f x * x + f x * R := by ext x; ring
        rw [heq]
        exact integral_add hfx_int (hf_int.integrableOn.mul_const R)
      linarith
    rw [hν_eq_lam, ← integral_sub hfx_int h1_lam.integrableOn]
    have heq_sub : (fun x => f x * x - x) = fun x => (f x - 1) * x := by ext x; ring
    have hsub_int : Integrable (fun x => (f x - 1) * x) (lam.restrict B_R) := by
      rw [← heq_sub]; exact hfx_int.sub h1_lam.integrableOn
    rw [heq_sub]
    calc |∫ x in B_R, (f x - 1) * x ∂lam|
        ≤ ∫ x in B_R, |(f x - 1) * x| ∂lam := abs_integral_le_integral_abs
      _ ≤ ∫ x in B_R, R * |f x - 1| ∂lam := by
          refine setIntegral_mono_on hsub_int.abs
            (habs_int.const_mul R).integrableOn hBR_meas fun x hx => ?_
          rw [abs_mul]
          have habs : |x| ≤ R := abs_le.mpr hx
          have := mul_le_mul_of_nonneg_left habs (abs_nonneg (f x - 1))
          linarith
      _ ≤ ∫ x, R * |f x - 1| ∂lam :=
          setIntegral_le_integral (habs_int.const_mul R) (ae_of_all _ fun _ => mul_nonneg hR_pos.le (abs_nonneg _))
      _ = R * ∫ x, |f x - 1| ∂lam := integral_const_mul _ _
      _ ≤ R * δ_kl := mul_le_mul_of_nonneg_left hd_le hR_pos.le
      _ ≤ R * (1 / R ^ 2) := mul_le_mul_of_nonneg_left (by rw [hδ_def]; exact min_le_right _ _) hR_pos.le
      _ = 1 / R := by field_simp [hR_pos.ne']
  have hlam_BR_abs : |∫ x in B_R, x ∂lam| ≤ 2 / R := by
    have h1 := (abs_le.mp hν_BR).1
    have h2 := (abs_le.mp hν_BR).2
    have h3 := (abs_le.mp hlam_BR_diff).1
    have h4 := (abs_le.mp hlam_BR_diff).2
    have h5 : 1 / R + 1 / R = 2 / R := by ring
    rw [abs_le]; constructor <;> linarith
  exact ⟨hpk_le, hlam_BR_abs⟩

lemma lemma5_positivity_std_contra {κ₀ m₀ R κ c_k δ_kl : ℝ} (hκ : 1 < κ₀)
    (hm₀_pos : 0 < m₀) (hR_pos : 0 < R) (hκ_ge1 : 1 ≤ κ) (hδ_kl_pos : 0 < δ_kl)
    (hck_def : c_k = Real.sqrt (2 * Real.sqrt κ₀) * (2 * κ))
    (hδ_def : δ_kl = min (κ / R ^ 4) (1 / R ^ 2))
    (hR_tail : 2 * κ / R ^ 4 ≤ min (1 / 4) (1 / (4 * κ₀)))
    (hR_coeff1 : c_k / R ^ 3 ≤ 1 / 4)
    (hR_coeff2 : 2 / R + c_k / R ^ 2 ≤ m₀ / 4)
    {ν₀ lam : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure lam]
    (h4_ν₀ : Integrable (fun x : ℝ => x ^ 4) ν₀)
    (hmean₀ : mean ν₀ = 0) (hvar₀ : variance ν₀ = 1) (hκ_eq : κ = ∫ x, x ^ 4 ∂ν₀)
    (hlam : InKurtosisClass κ₀ lam) (hmean_gt : m₀ < mean lam)
    (hkl_small : InformationTheory.klDiv ν₀ lam < ENNReal.ofReal (δ_kl ^ 2 / 2)) : False := by
  rcases hlam with ⟨_, h4_lam, hvar_lam, hkurt_lam⟩
  rcases lemma5_positivity_std_BR_bounds hR_pos hδ_kl_pos hδ_def
    h4_ν₀ hmean₀ hvar₀ hκ_eq h4_lam hkl_small with ⟨hpk_le, hlam_BR_abs⟩
  let μ_k : ℝ := mean lam
  let σ_k : ℝ := std lam
  have hσk_pos : 0 < σ_k := Real.sqrt_pos.mpr hvar_lam
  have hμk_pos : 0 < μ_k := lt_trans hm₀_pos hmean_gt
  let B_R : Set ℝ := Icc (-R) R
  have hBR_meas : MeasurableSet B_R := measurableSet_Icc
  let p_k : ℝ := lam.real B_Rᶜ
  have hpk_nn : 0 ≤ p_k := measureReal_nonneg
  have hpk_le_q : p_k ≤ 1 / 4 := le_trans hpk_le (le_trans hR_tail (min_le_left _ _))
  have hpk_le_k : p_k ≤ 1 / (4 * κ₀) := le_trans hpk_le (le_trans hR_tail (min_le_right _ _))
  have hlam_f4 : ∫ x, (x - μ_k) ^ 4 ∂lam ≤ κ₀ * σ_k ^ 4 := by
    unfold kurtosis at hkurt_lam
    have hsq : σ_k ^ 2 = variance lam := Real.sq_sqrt hvar_lam.le
    have hpos : 0 < variance lam ^ 2 := pow_pos hvar_lam 2
    have hle := (div_lt_iff₀ hpos).mp hkurt_lam
    have hpow4 : σ_k ^ 4 = variance lam ^ 2 := by rw [← hsq]; ring
    rw [hpow4]
    exact hle.le
  have hσk_le : σ_k ≤ Real.sqrt 2 * (R + μ_k) := by
    have hcs_tail : ∫ x in B_Rᶜ, (x - μ_k) ^ 2 ∂lam ≤ Real.sqrt (κ₀ * p_k) * σ_k ^ 2 := by
      by_cases hpk0 : p_k = 0
      · have hzero : lam B_Rᶜ = 0 := by
          have := (ENNReal.toReal_eq_zero_iff _).mp hpk0
          exact this.resolve_right (measure_ne_top lam _)
        rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
        positivity
      · have hpk_pos : 0 < p_k := lt_of_le_of_ne hpk_nn (Ne.symm hpk0)
        have hκ0 : 0 < κ₀ := by linarith
        let t : ℝ := Real.sqrt (p_k / κ₀) / σ_k ^ 2
        have ht_pos : 0 < t := by positivity
        have hamgm : ∀ x, (x - μ_k) ^ 2 ≤ (1 / (2 * t)) * (1 : ℝ) + (t / 2) * (x - μ_k) ^ 4 := by
          intro x
          have hsq : 0 ≤ (1 - t * (x - μ_k) ^ 2) ^ 2 := sq_nonneg _
          have hexp : (1 - t * (x - μ_k) ^ 2) ^ 2 =
              1 - 2 * t * (x - μ_k) ^ 2 + t ^ 2 * (x - μ_k) ^ 4 := by ring
          have h1 : (x - μ_k) ^ 2 * (2 * t) ≤ 1 + t ^ 2 * (x - μ_k) ^ 4 := by linarith
          have hdiv : (x - μ_k) ^ 2 ≤ (1 + t ^ 2 * (x - μ_k) ^ 4) / (2 * t) :=
            (le_div_iff₀ (by positivity : 0 < 2 * t)).mpr h1
          have hsimp : (1 + t ^ 2 * (x - μ_k) ^ 4) / (2 * t) =
              (1 / (2 * t)) * 1 + (t / 2) * (x - μ_k) ^ 4 := by
            field_simp [ht_pos.ne']
          linarith
        have h4_sub := integrable_sub_pow_four_of_pow_four h4_lam μ_k
        have h2_sub := integrable_sub_sq_of_pow_four h4_lam μ_k
        have hsum_int : Integrable (fun x => (1 / (2 * t)) * (1 : ℝ) + (t / 2) * (x - μ_k) ^ 4)
            (lam.restrict B_Rᶜ) :=
          (integrable_const _).add (h4_sub.const_mul (t / 2)).integrableOn
        have hle1 := setIntegral_mono_on h2_sub.integrableOn hsum_int hBR_meas.compl fun x _ => hamgm x
        rw [integral_add (integrable_const _) (h4_sub.const_mul (t / 2)).integrableOn,
          setIntegral_const, integral_const_mul, smul_eq_mul] at hle1
        have htail4 : ∫ x in B_Rᶜ, (x - μ_k) ^ 4 ∂lam ≤ κ₀ * σ_k ^ 4 :=
          le_trans (setIntegral_le_integral h4_sub (ae_of_all _ fun _ => by positivity)) hlam_f4
        have hstep : p_k * (1 / (2 * t) * 1) + t / 2 * ∫ x in B_Rᶜ, (x - μ_k) ^ 4 ∂lam ≤
            p_k / (2 * t) + (t / 2) * (κ₀ * σ_k ^ 4) := by
          have hpk_div : p_k * (1 / (2 * t) * 1) = p_k / (2 * t) := by ring
          have := mul_le_mul_of_nonneg_left htail4 (by positivity : 0 ≤ t / 2)
          linarith
        have hsimp : p_k / (2 * t) + (t / 2) * (κ₀ * σ_k ^ 4) = Real.sqrt (κ₀ * p_k) * σ_k ^ 2 := by
          let u : ℝ := Real.sqrt (p_k / κ₀)
          have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hpk_pos hκ0)
          have hu_sq : u ^ 2 = p_k / κ₀ := Real.sq_sqrt (div_nonneg hpk_pos.le hκ0.le)
          have hpk_eq : p_k = κ₀ * u ^ 2 := by
            have := congrArg (fun z => κ₀ * z) hu_sq
            have hr : κ₀ * (p_k / κ₀) = p_k := mul_div_cancel₀ p_k hκ0.ne'
            linarith
          have hs_eq : Real.sqrt (κ₀ * p_k) = κ₀ * u := by
            rw [show κ₀ * p_k = κ₀ ^ 2 * (p_k / κ₀) by field_simp [hκ0.ne'],
              Real.sqrt_mul (sq_nonneg κ₀), Real.sqrt_sq hκ0.le]
          have ht_eq : t = u / σ_k ^ 2 := rfl
          have hterm1 : p_k / (2 * t) = κ₀ * u * σ_k ^ 2 / 2 := by
            rw [hpk_eq, ht_eq]
            field_simp [hu_pos.ne', hσk_pos.ne']
          have hterm2 : (t / 2) * (κ₀ * σ_k ^ 4) = κ₀ * u * σ_k ^ 2 / 2 := by
            rw [ht_eq]
            field_simp [hσk_pos.ne']
          rw [hs_eq, hterm1, hterm2]
          ring
        linarith
    have hsqrt_le : Real.sqrt (κ₀ * p_k) ≤ 1 / 2 := by
      have h1 : κ₀ * p_k ≤ (1 / 2) ^ 2 := by
        have hκ0 : 0 < κ₀ := by linarith
        have := mul_le_mul_of_nonneg_left hpk_le_k hκ0.le
        have hsimp : κ₀ * (1 / (4 * κ₀)) = (1 / 2) ^ 2 := by field_simp [hκ0.ne']; norm_num
        linarith
      calc Real.sqrt (κ₀ * p_k) ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
    have hvar_split : ∫ x in B_R, (x - μ_k) ^ 2 ∂lam + ∫ x in B_Rᶜ, (x - μ_k) ^ 2 ∂lam = σ_k ^ 2 := by
      rw [integral_add_compl hBR_meas (integrable_sub_sq_of_pow_four h4_lam μ_k)]
      exact (Real.sq_sqrt hvar_lam.le).symm
    have hBR_sq : ∫ x in B_R, (x - μ_k) ^ 2 ∂lam ≤ (R + μ_k) ^ 2 := by
      calc ∫ x in B_R, (x - μ_k) ^ 2 ∂lam
          ≤ ∫ _x in B_R, (R + μ_k) ^ 2 ∂lam := by
            refine setIntegral_mono_on (integrable_sub_sq_of_pow_four h4_lam μ_k).integrableOn
              (integrable_const _).integrableOn hBR_meas fun x hx => ?_
            have habs : |x - μ_k| ≤ R + μ_k := by
              rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
            have := pow_le_pow_left₀ (abs_nonneg _) habs 2
            rwa [sq_abs] at this
        _ = lam.real B_R * (R + μ_k) ^ 2 := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * (R + μ_k) ^ 2 := by
            have hle1 : lam.real B_R ≤ 1 := by
              have h := measure_mono (μ := lam) (subset_univ B_R)
              rw [measure_univ] at h
              simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top h
            exact mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
        _ = (R + μ_k) ^ 2 := one_mul _
    have hσk_sq_le : σ_k ^ 2 ≤ 2 * (R + μ_k) ^ 2 := by
      have hhalf : Real.sqrt (κ₀ * p_k) * σ_k ^ 2 ≤ (1 / 2) * σ_k ^ 2 :=
        mul_le_mul_of_nonneg_right hsqrt_le (sq_nonneg _)
      linarith
    have hsqrt2 := Real.sqrt_le_sqrt hσk_sq_le
    rw [Real.sqrt_sq hσk_pos.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)] at hsqrt2
    exact hsqrt2
  have hholder_tail : ∫ x in B_Rᶜ, |x - μ_k| ∂lam ≤
      Real.sqrt (Real.sqrt κ₀) * (2 * κ / R ^ 3) * σ_k := by
    by_cases hpk0 : p_k = 0
    · have hzero : lam B_Rᶜ = 0 := by
        have := (ENNReal.toReal_eq_zero_iff _).mp hpk0
        exact this.resolve_right (measure_ne_top lam _)
      rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
      have hκ_pos : 0 < κ := by linarith
      positivity
    · have hpk_pos : 0 < p_k := lt_of_le_of_ne hpk_nn (Ne.symm hpk0)
      have hκ0 : 0 < κ₀ := by linarith
      let s : ℝ := Real.sqrt (Real.sqrt (κ₀ / p_k)) * σ_k
      have hs_pos : 0 < s := by positivity
      have hs_pow4 : s ^ 4 = (κ₀ / p_k) * σ_k ^ 4 := by
        simp only [s, mul_pow]
        have h1 : Real.sqrt (Real.sqrt (κ₀ / p_k)) ^ 4 = κ₀ / p_k := by
          calc _ = (Real.sqrt (Real.sqrt (κ₀ / p_k)) ^ 2) ^ 2 := by ring
            _ = Real.sqrt (κ₀ / p_k) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
            _ = κ₀ / p_k := Real.sq_sqrt (div_nonneg hκ0.le hpk_pos.le)
        rw [h1]
      have hyoung : ∀ x, |x - μ_k| ≤ (3 / 4) * s + (1 / (4 * s ^ 3)) * (x - μ_k) ^ 4 := by
        intro x
        have hy_nn : 0 ≤ |x - μ_k| := abs_nonneg _
        have hpoly : 0 ≤ (|x - μ_k| - s) ^ 2 * (|x - μ_k| ^ 2 + 2 * s * |x - μ_k| + 3 * s ^ 2) := by
          positivity
        have h4eq : |x - μ_k| ^ 4 = (x - μ_k) ^ 4 := by
          calc _ = (|x - μ_k| ^ 2) ^ 2 := by ring
            _ = ((x - μ_k) ^ 2) ^ 2 := by rw [sq_abs]
            _ = (x - μ_k) ^ 4 := by ring
        have hexp : (|x - μ_k| - s) ^ 2 * (|x - μ_k| ^ 2 + 2 * s * |x - μ_k| + 3 * s ^ 2) =
            3 * s ^ 4 + |x - μ_k| ^ 4 - |x - μ_k| * (4 * s ^ 3) := by ring
        have hmul : |x - μ_k| * (4 * s ^ 3) ≤ 3 * s ^ 4 + (x - μ_k) ^ 4 := by linarith
        have hdiv : |x - μ_k| ≤ (3 * s ^ 4 + (x - μ_k) ^ 4) / (4 * s ^ 3) :=
          (le_div_iff₀ (by positivity : 0 < 4 * s ^ 3)).mpr hmul
        have hsimp : (3 * s ^ 4 + (x - μ_k) ^ 4) / (4 * s ^ 3) =
            (3 / 4) * s + (1 / (4 * s ^ 3)) * (x - μ_k) ^ 4 := by
          field_simp [hs_pos.ne']
        linarith
      have h1_sub : Integrable (fun x => |x - μ_k|) lam :=
        ((integrable_id_of_pow_four h4_lam).sub (integrable_const μ_k)).abs
      have h4_sub := integrable_sub_pow_four_of_pow_four h4_lam μ_k
      have hsum_int : Integrable (fun x => (3 / 4) * s + (1 / (4 * s ^ 3)) * (x - μ_k) ^ 4)
          (lam.restrict B_Rᶜ) :=
        (integrable_const _).add (h4_sub.const_mul (1 / (4 * s ^ 3))).integrableOn
      have hle1 := setIntegral_mono_on h1_sub.integrableOn hsum_int hBR_meas.compl fun x _ => hyoung x
      rw [integral_add (integrable_const _) (h4_sub.const_mul _).integrableOn,
        setIntegral_const, integral_const_mul, smul_eq_mul] at hle1
      have htail4 : ∫ x in B_Rᶜ, (x - μ_k) ^ 4 ∂lam ≤ κ₀ * σ_k ^ 4 :=
        le_trans (setIntegral_le_integral h4_sub (ae_of_all _ fun _ => by positivity)) hlam_f4
      have hstep : p_k * ((3 / 4) * s) + 1 / (4 * s ^ 3) * ∫ x in B_Rᶜ, (x - μ_k) ^ 4 ∂lam ≤
          p_k * s := by
        have h1 : 1 / (4 * s ^ 3) * ∫ x in B_Rᶜ, (x - μ_k) ^ 4 ∂lam ≤
            1 / (4 * s ^ 3) * (κ₀ * σ_k ^ 4) := mul_le_mul_of_nonneg_left htail4 (by positivity)
        have h2 : 1 / (4 * s ^ 3) * (κ₀ * σ_k ^ 4) = (1 / 4) * (p_k * s) := by
          have hk4 : κ₀ * σ_k ^ 4 = p_k * s ^ 4 := by rw [hs_pow4]; field_simp [hpk_pos.ne']
          rw [hk4]; field_simp [hs_pos.ne']
        linarith
      have hps_le : p_k * s ≤ Real.sqrt (Real.sqrt κ₀) * (2 * κ / R ^ 3) * σ_k := by
        have hps_eq : p_k * s = Real.sqrt (Real.sqrt κ₀) * Real.sqrt (Real.sqrt (p_k ^ 3)) * σ_k := by
          simp only [s]
          have heq : p_k * Real.sqrt (Real.sqrt (κ₀ / p_k)) =
              Real.sqrt (Real.sqrt κ₀) * Real.sqrt (Real.sqrt (p_k ^ 3)) := by
            have hl_nn : 0 ≤ p_k * Real.sqrt (Real.sqrt (κ₀ / p_k)) := by positivity
            have hr_nn : 0 ≤ Real.sqrt (Real.sqrt κ₀) * Real.sqrt (Real.sqrt (p_k ^ 3)) := by positivity
            have h4eq : (p_k * Real.sqrt (Real.sqrt (κ₀ / p_k))) ^ 4 =
                (Real.sqrt (Real.sqrt κ₀) * Real.sqrt (Real.sqrt (p_k ^ 3))) ^ 4 := by
              rw [mul_pow, mul_pow]
              have hA : Real.sqrt (Real.sqrt (κ₀ / p_k)) ^ 4 = κ₀ / p_k := by
                calc _ = (Real.sqrt (Real.sqrt (κ₀ / p_k)) ^ 2) ^ 2 := by ring
                  _ = Real.sqrt (κ₀ / p_k) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
                  _ = κ₀ / p_k := Real.sq_sqrt (div_nonneg hκ0.le hpk_pos.le)
              have hB : Real.sqrt (Real.sqrt κ₀) ^ 4 = κ₀ := by
                calc _ = (Real.sqrt (Real.sqrt κ₀) ^ 2) ^ 2 := by ring
                  _ = Real.sqrt κ₀ ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
                  _ = κ₀ := Real.sq_sqrt hκ0.le
              have hC : Real.sqrt (Real.sqrt (p_k ^ 3)) ^ 4 = p_k ^ 3 := by
                calc _ = (Real.sqrt (Real.sqrt (p_k ^ 3)) ^ 2) ^ 2 := by ring
                  _ = Real.sqrt (p_k ^ 3) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
                  _ = p_k ^ 3 := Real.sq_sqrt (by positivity)
              rw [hA, hB, hC]; field_simp [hpk_pos.ne']
            exact (pow_left_inj₀ hl_nn hr_nn (by norm_num : 4 ≠ 0)).mp h4eq
          rw [← mul_assoc, heq]
        rw [hps_eq]
        have hpk34_le : Real.sqrt (Real.sqrt (p_k ^ 3)) ≤ 2 * κ / R ^ 3 := by
          have h1 : p_k ^ 3 ≤ (2 * κ / R ^ 4) ^ 3 := pow_le_pow_left₀ hpk_nn hpk_le 3
          have h2 : (2 * κ / R ^ 4) ^ 3 ≤ (2 * κ / R ^ 3) ^ 4 := by
            have h2k_ge1 : 1 ≤ 2 * κ := by linarith
            have heq1 : (2 * κ / R ^ 4) ^ 3 = (2 * κ) ^ 3 / R ^ 12 := by ring
            have heq2 : (2 * κ / R ^ 3) ^ 4 = (2 * κ) ^ 4 / R ^ 12 := by ring
            rw [heq1, heq2, div_le_div_iff_of_pos_right (pow_pos hR_pos 12)]
            have h3nn : 0 ≤ (2 * κ) ^ 3 := by positivity
            calc (2 * κ) ^ 3 = (2 * κ) ^ 3 * 1 := (mul_one _).symm
              _ ≤ (2 * κ) ^ 3 * (2 * κ) := mul_le_mul_of_nonneg_left h2k_ge1 h3nn
              _ = (2 * κ) ^ 4 := by ring
          have h3 : p_k ^ 3 ≤ (2 * κ / R ^ 3) ^ 4 := le_trans h1 h2
          have h4 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h3)
          have hrhs : Real.sqrt (Real.sqrt ((2 * κ / R ^ 3) ^ 4)) = 2 * κ / R ^ 3 := by
            have heq : (2 * κ / R ^ 3) ^ 4 = ((2 * κ / R ^ 3) ^ 2) ^ 2 := by ring
            have hκ_pos : 0 < κ := by linarith only [hκ_ge1]
            have hnn : 0 ≤ 2 * κ / R ^ 3 := by positivity
            rw [heq, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hnn]
          rwa [hrhs] at h4
        have hmul1 := mul_le_mul_of_nonneg_left hpk34_le (Real.sqrt_nonneg (Real.sqrt κ₀))
        exact mul_le_mul_of_nonneg_right hmul1 hσk_pos.le
      linarith only [hle1, hstep, hps_le]
  have hmean_split : ∫ x in B_R, (x - μ_k) ∂lam + ∫ x in B_Rᶜ, (x - μ_k) ∂lam = 0 := by
    have hsub_int : Integrable (fun x : ℝ => x - μ_k) lam :=
      (integrable_id_of_pow_four h4_lam).sub (integrable_const μ_k)
    rw [integral_add_compl hBR_meas hsub_int,
      integral_sub (integrable_id_of_pow_four h4_lam) (integrable_const μ_k), integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    change mean lam - μ_k = 0
    simp [μ_k]
  have hBR_meas_eq : lam.real B_R = 1 - p_k := by
    have hadd := measure_add_measure_compl (μ := lam) hBR_meas
    rw [measure_univ] at hadd
    have hto := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hto
    simp only [Measure.real, p_k] at hto ⊢
    linarith only [hto]
  have hBR_centered : ∫ x in B_R, (x - μ_k) ∂lam = (∫ x in B_R, x ∂lam) - μ_k * (1 - p_k) := by
    rw [integral_sub (integrable_id_of_pow_four h4_lam).integrableOn (integrable_const μ_k).integrableOn,
      setIntegral_const, hBR_meas_eq, smul_eq_mul]
    ring
  have hleft_ge : μ_k * (1 - p_k) - 2 / R ≤ |∫ x in B_Rᶜ, (x - μ_k) ∂lam| := by
    have heq : -(∫ x in B_Rᶜ, (x - μ_k) ∂lam) = (∫ x in B_R, x ∂lam) - μ_k * (1 - p_k) := by
      linarith only [hmean_split, hBR_centered]
    have habs_eq : |∫ x in B_Rᶜ, (x - μ_k) ∂lam| = |μ_k * (1 - p_k) - ∫ x in B_R, x ∂lam| := by
      rw [← abs_neg, heq, ← abs_neg]; congr 1; ring
    rw [habs_eq]
    have h1 := (abs_le.mp hlam_BR_abs).2
    linarith only [h1, le_abs_self (μ_k * (1 - p_k) - ∫ x in B_R, x ∂lam)]
  have hright_le : |∫ x in B_Rᶜ, (x - μ_k) ∂lam| ≤ (c_k / R ^ 3) * (R + μ_k) := by
    have h1 : |∫ x in B_Rᶜ, (x - μ_k) ∂lam| ≤ ∫ x in B_Rᶜ, |x - μ_k| ∂lam :=
      abs_integral_le_integral_abs
    have hκ_pos : 0 < κ := by linarith only [hκ_ge1]
    have h2 : Real.sqrt (Real.sqrt κ₀) * (2 * κ / R ^ 3) * σ_k ≤
        Real.sqrt (Real.sqrt κ₀) * (2 * κ / R ^ 3) * (Real.sqrt 2 * (R + μ_k)) :=
      mul_le_mul_of_nonneg_left hσk_le (by positivity)
    have h3 : Real.sqrt (Real.sqrt κ₀) * (2 * κ / R ^ 3) * (Real.sqrt 2 * (R + μ_k)) =
        (c_k / R ^ 3) * (R + μ_k) := by
      rw [hck_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    linarith only [h1, hholder_tail, h2, h3]
  have hcomb : (3 / 4) * μ_k - 2 / R ≤ (c_k / R ^ 2) + (1 / 4) * μ_k := by
    have h1 : (3 / 4) * μ_k ≤ μ_k * (1 - p_k) := by
      have := mul_le_mul_of_nonneg_left (by linarith only [hpk_le_q] : 3 / 4 ≤ 1 - p_k) hμk_pos.le
      linarith only [this]
    have h2 : (c_k / R ^ 3) * (R + μ_k) = c_k / R ^ 2 + (c_k / R ^ 3) * μ_k := by
      rw [mul_add]; congr 1; field_simp [hR_pos.ne']
    have h3 : (c_k / R ^ 3) * μ_k ≤ (1 / 4) * μ_k := mul_le_mul_of_nonneg_right hR_coeff1 hμk_pos.le
    linarith only [hleft_ge, hright_le, h1, h2, h3]
  have hμ_le : μ_k ≤ m₀ / 2 := by linarith only [hcomb, hR_coeff2]
  linarith only [hμ_le, hmean_gt, hm₀_pos]

lemma lemma5_positivity {κ₀ : ℝ} (hκ : 1 < κ₀) {ν : Measure ℝ}
    (hν : InKurtosisClass κ₀ ν) {m : ℝ} (hm : mean ν < m) :
    0 < D_inf κ₀ ν m ∧ D_inf κ₀ ν m ≤ ENNReal.ofReal (D_infty κ₀) := by
  refine ⟨?_, D_inf_le_D_infty hκ hν m⟩
  rcases hν with ⟨hprob_ν, h4_ν, hvar_ν, hkurt_ν⟩
  haveI : IsProbabilityMeasure ν := hprob_ν
  let σ_ν : ℝ := std ν
  have hσ_pos : 0 < σ_ν := Real.sqrt_pos.mpr hvar_ν
  let ν₀ : Measure ℝ := ν.map (affineMap (mean ν) σ_ν)
  have hν₀_class : InKurtosisClass κ₀ ν₀ :=
    inKurtosisClass_map_affine (mean ν) hσ_pos ⟨hprob_ν, h4_ν, hvar_ν, hkurt_ν⟩
  haveI : IsProbabilityMeasure ν₀ := hν₀_class.1
  have hmean₀ : mean ν₀ = 0 := by
    rw [mean_map_affine (integrable_id_of_pow_four h4_ν), sub_self, zero_div]
  have hvar₀ : variance ν₀ = 1 := by
    rw [variance_map_affine h4_ν (mean ν) σ_ν hσ_pos,
      show σ_ν ^ 2 = variance ν from Real.sq_sqrt hvar_ν.le, div_self hvar_ν.ne']
  rw [← D_inf_affine_inv (a := mean ν) (b := σ_ν) hσ_pos ν]
  let m₀ : ℝ := (m - mean ν) / σ_ν
  have hm₀_pos : 0 < m₀ := div_pos (sub_pos.mpr hm) hσ_pos
  have h4_ν₀ : Integrable (fun x : ℝ => x ^ 4) ν₀ := hν₀_class.2.1
  let κ : ℝ := ∫ x, x ^ 4 ∂ν₀
  have hκ_ge1 : 1 ≤ κ := by
    have hnn : 0 ≤ ∫ x, (x ^ 2 - 1) ^ 2 ∂ν₀ := integral_nonneg fun x => sq_nonneg _
    have h2 := integrable_sq_of_pow_four h4_ν₀
    have hexp : (fun x : ℝ => (x ^ 2 - 1) ^ 2) = fun x => x ^ 4 - 2 * x ^ 2 + 1 := by ext x; ring
    have hab : Integrable (fun x : ℝ => x ^ 4 - 2 * x ^ 2) ν₀ := h4_ν₀.sub (h2.const_mul 2)
    rw [hexp, integral_add hab (integrable_const 1), integral_sub h4_ν₀ (h2.const_mul 2),
      integral_const_mul, integral_const] at hnn
    have hx2 : ∫ x, x ^ 2 ∂ν₀ = 1 := by
      have hv := hvar₀; unfold variance at hv; rw [hmean₀] at hv; simpa using hv
    rw [hx2] at hnn
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hnn
    linarith
  have hκ_pos : 0 < κ := by linarith
  let c_k : ℝ := Real.sqrt (2 * Real.sqrt κ₀) * (2 * κ)
  have hκ0 : 0 < κ₀ := by linarith
  have hck_pos : 0 < c_k := by positivity
  let R : ℝ := max (max 2 (8 * κ * κ₀)) (max (16 * c_k) (16 * (2 + c_k) / m₀))
  have hR_ge2 : 2 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR_pos : 0 < R := by linarith
  have hR_tail : 2 * κ / R ^ 4 ≤ min (1 / 4) (1 / (4 * κ₀)) := by
    have hR_ge_k : 8 * κ * κ₀ ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
    have hR4_ge : R ≤ R ^ 4 := by
      have h1 : 1 ≤ R := by linarith
      have h2 : 1 ≤ R ^ 3 := one_le_pow₀ h1
      nlinarith
    have hκ0 : 0 < κ₀ := by linarith
    refine le_min ?_ ?_
    · rw [div_le_iff₀ (pow_pos hR_pos 4)]
      have h8k : 8 * κ ≤ R := by nlinarith
      nlinarith
    · rw [div_le_div_iff₀ (pow_pos hR_pos 4) (by positivity)]
      nlinarith
  have hR_coeff1 : c_k / R ^ 3 ≤ 1 / 4 := by
    have h1 : 16 * c_k ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have hR3 : R ≤ R ^ 3 := by nlinarith [sq_nonneg R]
    rw [div_le_iff₀ (pow_pos hR_pos 3)]
    nlinarith
  have hR_coeff2 : 2 / R + c_k / R ^ 2 ≤ m₀ / 4 := by
    have h1 : 16 * (2 + c_k) / m₀ ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : 16 * (2 + c_k) ≤ R * m₀ := (div_le_iff₀ hm₀_pos).mp h1
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hle1 : c_k / R ^ 2 ≤ c_k / R := div_le_div_of_nonneg_left hck_pos.le hR_pos hR2
    have hle2 : 2 / R + c_k / R = (2 + c_k) / R := by ring
    have hle3 : (2 + c_k) / R ≤ m₀ / 4 := by rw [div_le_div_iff₀ hR_pos (by norm_num)]; linarith
    linarith
  by_contra hnot_pos
  have hD0 : D_inf κ₀ ν₀ m₀ = 0 := le_antisymm (not_lt.mp hnot_pos) (zero_le _)
  let δ_kl : ℝ := min (κ / R ^ 4) (1 / R ^ 2)
  have hδ_kl_pos : 0 < δ_kl := lt_min (by positivity) (by positivity)
  have hkl_lt : D_inf κ₀ ν₀ m₀ < ENNReal.ofReal (δ_kl ^ 2 / 2) := by
    rw [hD0]; exact ENNReal.ofReal_pos.mpr (by positivity)
  unfold D_inf at hkl_lt
  rw [sInf_lt_iff] at hkl_lt
  rcases hkl_lt with ⟨_, ⟨lam, hlam, hmean_gt, rfl⟩, hkl_small⟩
  haveI : IsProbabilityMeasure lam := hlam.1
  exact lemma5_positivity_std_contra hκ hm₀_pos hR_pos hκ_ge1 hδ_kl_pos rfl rfl
    hR_tail hR_coeff1 hR_coeff2 h4_ν₀ hmean₀ hvar₀ rfl hlam hmean_gt hkl_small

-- Helper for Lemma 5(3): kurtosis-preserving mean-push perturbation of a slice measure.

lemma lemma5_slice_mean_push {κ₀ μ_k σ_k σ_min ε δ C_k : ℝ} (hκ : 1 < κ₀)
    (hσmin_pos : 0 < σ_min) (hσk_ge : σ_min ≤ σ_k)
    (hδ_pos : 0 < δ) (hε_eq : ε = Real.sqrt δ) (hε_lt_half : ε < 1 / 2)
    (hCk_def : C_k = 4 * (1 + κ₀) * (2 / σ_min) + 6 * (2 / σ_min) ^ 2 + (2 / σ_min) ^ 4 +
      6 * (2 / σ_min) ^ 2 + (2 / σ_min) ^ 4)
    (hCε_lt : C_k * ε ^ 2 < ε * (κ₀ - 1))
    {ν lam : Measure ℝ} [IsProbabilityMeasure ν]
    (hlam : InSlice κ₀ μ_k σ_k lam) :
    ∃ tilde_lam : Measure ℝ, InKurtosisClass κ₀ tilde_lam ∧
      mean tilde_lam = μ_k + 2 * δ ∧
      InformationTheory.klDiv ν tilde_lam ≤
        InformationTheory.klDiv ν lam + ENNReal.ofReal (-Real.log (1 - ε)) := by
  have hσ_k : 0 < σ_k := lt_of_lt_of_le hσmin_pos hσk_ge
  have hε_pos : 0 < ε := hε_eq ▸ Real.sqrt_pos.mpr hδ_pos
  have hε_lt1 : ε < 1 := by linarith
  rcases hlam with ⟨hprob_lam, h4_lam, hmean_lam, hvar_lam, hkurt_lam⟩
  haveI : IsProbabilityMeasure lam := hprob_lam
  let a_shift : ℝ := 2 * ε
  let eta := symTwoPoint (μ_k + a_shift) σ_k
  haveI : IsProbabilityMeasure eta := isProbabilityMeasure_symTwoPoint (μ_k + a_shift) σ_k
  let tilde_lam := ENNReal.ofReal (1 - ε) • lam + ENNReal.ofReal ε • eta
  have hmom := symTwoPoint_mix_moments h4_lam hε_pos.le hε_lt1.le (μ_k + a_shift) σ_k
  rcases hmom with ⟨hprob_t, h4_t, hmean_t, hvar_t, hfourth_t⟩
  have hmean_val : mean tilde_lam = μ_k + 2 * δ := by
    rw [hmean_t, hmean_lam]
    have hε2 : ε * a_shift = 2 * δ := by
      calc ε * a_shift = 2 * Real.sqrt δ ^ 2 := by simp only [a_shift, hε_eq]; ring
        _ = 2 * δ := by rw [Real.sq_sqrt hδ_pos.le]
    linarith
  have hvar_ge : σ_k ^ 2 ≤ variance tilde_lam := by
    rw [hvar_t, hmean_lam, hvar_lam]
    have hnn : 0 ≤ (1 - ε) * (μ_k - mean tilde_lam) ^ 2 + ε * (μ_k + a_shift - mean tilde_lam) ^ 2 := by
      have : 0 ≤ 1 - ε := by linarith
      positivity
    have h1 : (1 - ε) * σ_k ^ 2 + ε * σ_k ^ 2 = σ_k ^ 2 := by ring
    linarith
  have hvar_pos : 0 < variance tilde_lam := lt_of_lt_of_le (pow_pos hσ_k 2) hvar_ge
  let h_k : ℝ := a_shift / σ_k
  have hhk_nn : 0 ≤ h_k := div_nonneg (by positivity) hσ_k.le
  have hhk_le : h_k ≤ (2 / σ_min) * ε := by
    simp only [h_k, a_shift]
    have h1 : 2 * ε / σ_k ≤ 2 * ε / σ_min := div_le_div_of_nonneg_left (by positivity) hσmin_pos hσk_ge
    linarith [show 2 * ε / σ_min = (2 / σ_min) * ε by ring]
  have hkurt4 : fourthCentral lam ≤ κ₀ * σ_k ^ 4 := by
    unfold kurtosis at hkurt_lam; rw [hvar_lam] at hkurt_lam
    have := (div_le_iff₀ (pow_pos (pow_pos hσ_k 2) 2)).mp hkurt_lam
    linarith
  have h1_lam := integrable_id_of_pow_four h4_lam
  have h2_lam := integrable_sq_of_pow_four h4_lam
  have h3_lam := integrable_cube_of_pow_four h4_lam
  have h3_sub : Integrable (fun x : ℝ => (x - μ_k) ^ 3) lam := by
    have heq : (fun x : ℝ => (x - μ_k) ^ 3) =
        fun x => x ^ 3 - (3 * μ_k) * x ^ 2 + (3 * μ_k ^ 2) * x - μ_k ^ 3 := by ext x; ring
    rw [heq]
    exact ((h3_lam.sub (h2_lam.const_mul _)).add (h1_lam.const_mul _)).sub (integrable_const _)
  have h3_abs : |∫ x, (x - μ_k) ^ 3 ∂lam| ≤ (1 + κ₀) * σ_k ^ 3 := by
    calc |∫ x, (x - μ_k) ^ 3 ∂lam|
        ≤ ∫ x, |(x - μ_k) ^ 3| ∂lam := abs_integral_le_integral_abs
      _ ≤ ∫ x, (σ_k ^ 3 + (x - μ_k) ^ 4 / σ_k) ∂lam := by
          refine integral_mono h3_sub.abs
            ((integrable_const _).add ((integrable_sub_pow_four_of_pow_four h4_lam μ_k).div_const _))
            fun x => ?_
          have hcube := cube_abs_le_one_add_pow_four ((x - μ_k) / σ_k)
          rw [abs_div, abs_of_pos hσ_k, div_pow, div_pow] at hcube
          have hmul := mul_le_mul_of_nonneg_right hcube (pow_pos hσ_k 3).le
          rw [abs_pow]
          have h1 : |x - μ_k| ^ 3 / σ_k ^ 3 * σ_k ^ 3 = |x - μ_k| ^ 3 := by field_simp [hσ_k.ne']
          have h2 : (1 + (x - μ_k) ^ 4 / σ_k ^ 4) * σ_k ^ 3 = σ_k ^ 3 + (x - μ_k) ^ 4 / σ_k := by
            field_simp [hσ_k.ne']
          linarith
      _ = σ_k ^ 3 + fourthCentral lam / σ_k := by
          rw [integral_add (integrable_const _) ((integrable_sub_pow_four_of_pow_four h4_lam μ_k).div_const _),
            integral_const, integral_div]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
          rw [← hmean_lam]; rfl
      _ ≤ σ_k ^ 3 + (κ₀ * σ_k ^ 4) / σ_k :=
          add_le_add_left (div_le_div_of_nonneg_right hkurt4 hσ_k.le) _
      _ = (1 + κ₀) * σ_k ^ 3 := by field_simp [hσ_k.ne']
  have hshift4 : ∫ x, (x - (μ_k + ε * a_shift)) ^ 4 ∂lam ≤
      σ_k ^ 4 * (κ₀ + 4 * (1 + κ₀) * (ε * h_k) + 6 * (ε * h_k) ^ 2 + (ε * h_k) ^ 4) := by
    let d := ε * a_shift
    have hd_eq : d = σ_k * (ε * h_k) := by simp only [d, h_k]; field_simp [hσ_k.ne']
    have hexp : (fun x : ℝ => (x - (μ_k + d)) ^ 4) =
        fun x => (x - μ_k) ^ 4 - (4 * d) * (x - μ_k) ^ 3 +
          (6 * d ^ 2) * (x - μ_k) ^ 2 - (4 * d ^ 3) * (x - μ_k) + d ^ 4 := by ext x; ring
    have ha := integrable_sub_pow_four_of_pow_four h4_lam μ_k
    have hc := integrable_sub_sq_of_pow_four h4_lam μ_k
    have hd_i : Integrable (fun x : ℝ => x - μ_k) lam := h1_lam.sub (integrable_const _)
    have hab : Integrable (fun x : ℝ => (x - μ_k) ^ 4 - (4 * d) * (x - μ_k) ^ 3) lam :=
      ha.sub (h3_sub.const_mul _)
    have habc : Integrable (fun x : ℝ => (x - μ_k) ^ 4 - (4 * d) * (x - μ_k) ^ 3 +
        (6 * d ^ 2) * (x - μ_k) ^ 2) lam := hab.add (hc.const_mul _)
    have habcd : Integrable (fun x : ℝ => (x - μ_k) ^ 4 - (4 * d) * (x - μ_k) ^ 3 +
        (6 * d ^ 2) * (x - μ_k) ^ 2 - (4 * d ^ 3) * (x - μ_k)) lam := habc.sub (hd_i.const_mul _)
    rw [hexp, integral_add habcd (integrable_const _), integral_sub habc (hd_i.const_mul _),
      integral_add hab (hc.const_mul _), integral_sub ha (h3_sub.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
    have hm0 : ∫ x, (x - μ_k) ∂lam = 0 := by
      rw [integral_sub h1_lam (integrable_const _), integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      change mean lam - μ_k = 0; linarith
    have hv0 : ∫ x, (x - μ_k) ^ 2 ∂lam = σ_k ^ 2 := by rw [← hmean_lam]; exact hvar_lam
    have hf0 : ∫ x, (x - μ_k) ^ 4 ∂lam = fourthCentral lam := by rw [← hmean_lam]; rfl
    rw [hm0, hv0, hf0]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hterm3 : -(4 * d * ∫ x, (x - μ_k) ^ 3 ∂lam) ≤ 4 * d * ((1 + κ₀) * σ_k ^ 3) := by
      have h1 := (abs_le.mp h3_abs).1
      have hd_nn : 0 ≤ d := by positivity
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * d)
      linarith
    have hlin : fourthCentral lam - 4 * d * ∫ x, (x - μ_k) ^ 3 ∂lam + 6 * d ^ 2 * σ_k ^ 2 -
        4 * d ^ 3 * 0 + d ^ 4 ≤
        κ₀ * σ_k ^ 4 + 4 * d * ((1 + κ₀) * σ_k ^ 3) + 6 * d ^ 2 * σ_k ^ 2 + d ^ 4 := by
      linarith
    have hrhs_eq : κ₀ * σ_k ^ 4 + 4 * d * ((1 + κ₀) * σ_k ^ 3) + 6 * d ^ 2 * σ_k ^ 2 + d ^ 4 =
        σ_k ^ 4 * (κ₀ + 4 * (1 + κ₀) * (ε * h_k) + 6 * (ε * h_k) ^ 2 + (ε * h_k) ^ 4) := by
      rw [hd_eq]; ring
    linarith
  have hfourth_rhs : fourthCentral tilde_lam ≤ σ_k ^ 4 * (κ₀ - ε * (κ₀ - 1) + C_k * ε ^ 2) := by
    rw [hfourth_t, hmean_val]
    have hδ_eq : 2 * δ = ε * a_shift := by
      calc 2 * δ = 2 * Real.sqrt δ ^ 2 := by rw [Real.sq_sqrt hδ_pos.le]
        _ = ε * a_shift := by simp only [a_shift, hε_eq]; ring
    rw [hδ_eq]
    have htwo : ((μ_k + a_shift - σ_k - (μ_k + ε * a_shift)) ^ 4 +
        (μ_k + a_shift + σ_k - (μ_k + ε * a_shift)) ^ 4) / 2 =
        σ_k ^ 4 * (1 + 6 * ((1 - ε) * h_k) ^ 2 + ((1 - ε) * h_k) ^ 4) := by
      have ha_eq : a_shift = σ_k * h_k := by
        simp only [h_k]
        exact (mul_div_cancel₀ a_shift hσ_k.ne').symm
      rw [ha_eq]; ring
    have htwo_le : ((μ_k + a_shift - σ_k - (μ_k + ε * a_shift)) ^ 4 +
        (μ_k + a_shift + σ_k - (μ_k + ε * a_shift)) ^ 4) / 2 ≤
        σ_k ^ 4 * (1 + 6 * h_k ^ 2 + h_k ^ 4) := by
      rw [htwo]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle_h : (1 - ε) * h_k ≤ h_k := by nlinarith only [hε_pos, hhk_nn]
      have hnn_h : 0 ≤ (1 - ε) * h_k := mul_nonneg (by linarith) hhk_nn
      have h2 := pow_le_pow_left₀ hnn_h hle_h 2
      have h4 := pow_le_pow_left₀ hnn_h hle_h 4
      linarith
    have hstep1 : (1 - ε) * ∫ x, (x - (μ_k + ε * a_shift)) ^ 4 ∂lam ≤
        (1 - ε) * (σ_k ^ 4 * (κ₀ + 4 * (1 + κ₀) * (ε * h_k) + 6 * (ε * h_k) ^ 2 + (ε * h_k) ^ 4)) :=
      mul_le_mul_of_nonneg_left hshift4 (by linarith)
    have hstep2 : ε * (((μ_k + a_shift - σ_k - (μ_k + ε * a_shift)) ^ 4 +
        (μ_k + a_shift + σ_k - (μ_k + ε * a_shift)) ^ 4) / 2) ≤
        ε * (σ_k ^ 4 * (1 + 6 * h_k ^ 2 + h_k ^ 4)) :=
      mul_le_mul_of_nonneg_left htwo_le hε_pos.le
    have h1m_le1 : 1 - ε ≤ 1 := by linarith
    have hε2_1 : (1 - ε) * (4 * (1 + κ₀) * (ε * h_k)) ≤ 4 * (1 + κ₀) * (2 / σ_min) * ε ^ 2 := by
      have h1 : ε * h_k ≤ (2 / σ_min) * ε ^ 2 := by
        have := mul_le_mul_of_nonneg_left hhk_le hε_pos.le
        linarith [show ε * ((2 / σ_min) * ε) = (2 / σ_min) * ε ^ 2 by ring]
      have h2 : 4 * (1 + κ₀) * (ε * h_k) ≤ 4 * (1 + κ₀) * (2 / σ_min) * ε ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 4 * (1 + κ₀))
        linarith [show 4 * (1 + κ₀) * ((2 / σ_min) * ε ^ 2) = 4 * (1 + κ₀) * (2 / σ_min) * ε ^ 2 by ring]
      have h3 : 0 ≤ 4 * (1 + κ₀) * (ε * h_k) := by positivity
      exact le_trans (mul_le_of_le_one_left h3 h1m_le1) h2
    have hε2_2 : (1 - ε) * (6 * (ε * h_k) ^ 2) ≤ 6 * (2 / σ_min) ^ 2 * ε ^ 2 := by
      have h1 : ε * h_k ≤ (2 / σ_min) * ε :=
        le_trans (mul_le_of_le_one_left hhk_nn hε_lt1.le) hhk_le
      have h2 : (ε * h_k) ^ 2 ≤ ((2 / σ_min) * ε) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : ((2 / σ_min) * ε) ^ 2 = (2 / σ_min) ^ 2 * ε ^ 2 := by ring
      have h4 : 0 ≤ 6 * (ε * h_k) ^ 2 := by positivity
      exact le_trans (mul_le_of_le_one_left h4 h1m_le1) (by linarith)
    have hε4_le_ε2 : ε ^ 4 ≤ ε ^ 2 := by
      have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith only [hε_pos, hε_lt1]
      have hmul := mul_le_mul_of_nonneg_left hε2_le1 (sq_nonneg ε)
      have heq : ε ^ 2 * ε ^ 2 = ε ^ 4 := by ring
      linarith only [hmul, heq]
    have hε2_3 : (1 - ε) * (ε * h_k) ^ 4 ≤ (2 / σ_min) ^ 4 * ε ^ 2 := by
      have h1 : ε * h_k ≤ (2 / σ_min) * ε :=
        le_trans (mul_le_of_le_one_left hhk_nn hε_lt1.le) hhk_le
      have h2 : (ε * h_k) ^ 4 ≤ ((2 / σ_min) * ε) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      have h3 : ((2 / σ_min) * ε) ^ 4 = (2 / σ_min) ^ 4 * ε ^ 4 := by ring
      have h5 : (2 / σ_min) ^ 4 * ε ^ 4 ≤ (2 / σ_min) ^ 4 * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hε4_le_ε2 (by positivity)
      have h6 : 0 ≤ (ε * h_k) ^ 4 := by positivity
      exact le_trans (mul_le_of_le_one_left h6 h1m_le1) (by linarith only [h2, h3, h5])
    have hε2_4 : ε * (6 * h_k ^ 2) ≤ 6 * (2 / σ_min) ^ 2 * ε ^ 2 := by
      have h1 : h_k ^ 2 ≤ ((2 / σ_min) * ε) ^ 2 := pow_le_pow_left₀ hhk_nn hhk_le 2
      have h2 : ((2 / σ_min) * ε) ^ 2 = (2 / σ_min) ^ 2 * ε ^ 2 := by ring
      have h3 : 0 ≤ 6 * h_k ^ 2 := by positivity
      exact le_trans (mul_le_of_le_one_left h3 hε_lt1.le) (by linarith only [h1, h2])
    have hε2_5 : ε * h_k ^ 4 ≤ (2 / σ_min) ^ 4 * ε ^ 2 := by
      have h1 : h_k ^ 4 ≤ ((2 / σ_min) * ε) ^ 4 := pow_le_pow_left₀ hhk_nn hhk_le 4
      have h2 : ((2 / σ_min) * ε) ^ 4 = (2 / σ_min) ^ 4 * ε ^ 4 := by ring
      have h4 : (2 / σ_min) ^ 4 * ε ^ 4 ≤ (2 / σ_min) ^ 4 * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hε4_le_ε2 (by positivity)
      have h5 : 0 ≤ h_k ^ 4 := by positivity
      exact le_trans (mul_le_of_le_one_left h5 hε_lt1.le) (by linarith only [h1, h2, h4])
    have hcoeff : (1 - ε) * (κ₀ + 4 * (1 + κ₀) * (ε * h_k) + 6 * (ε * h_k) ^ 2 + (ε * h_k) ^ 4) +
        ε * (1 + 6 * h_k ^ 2 + h_k ^ 4) ≤ κ₀ - ε * (κ₀ - 1) + C_k * ε ^ 2 := by
      have hexp : (1 - ε) * (κ₀ + 4 * (1 + κ₀) * (ε * h_k) + 6 * (ε * h_k) ^ 2 + (ε * h_k) ^ 4) +
          ε * (1 + 6 * h_k ^ 2 + h_k ^ 4) =
          (κ₀ - ε * (κ₀ - 1)) + (1 - ε) * (4 * (1 + κ₀) * (ε * h_k)) +
          (1 - ε) * (6 * (ε * h_k) ^ 2) + (1 - ε) * (ε * h_k) ^ 4 +
          ε * (6 * h_k ^ 2) + ε * h_k ^ 4 := by ring
      have hrhs : C_k * ε ^ 2 =
          4 * (1 + κ₀) * (2 / σ_min) * ε ^ 2 + 6 * (2 / σ_min) ^ 2 * ε ^ 2 +
          (2 / σ_min) ^ 4 * ε ^ 2 + 6 * (2 / σ_min) ^ 2 * ε ^ 2 + (2 / σ_min) ^ 4 * ε ^ 2 := by
        rw [hCk_def]; ring
      linarith only [hexp, hrhs, hε2_1, hε2_2, hε2_3, hε2_4, hε2_5]
    have hmul_σ4 := mul_le_mul_of_nonneg_left hcoeff (pow_pos hσ_k 4).le
    have hfact : σ_k ^ 4 * ((1 - ε) * (κ₀ + 4 * (1 + κ₀) * (ε * h_k) + 6 * (ε * h_k) ^ 2 + (ε * h_k) ^ 4) +
        ε * (1 + 6 * h_k ^ 2 + h_k ^ 4)) =
        (1 - ε) * (σ_k ^ 4 * (κ₀ + 4 * (1 + κ₀) * (ε * h_k) + 6 * (ε * h_k) ^ 2 + (ε * h_k) ^ 4)) +
        ε * (σ_k ^ 4 * (1 + 6 * h_k ^ 2 + h_k ^ 4)) := by ring
    have hdiv_eq : ε * ((μ_k + a_shift - σ_k - (μ_k + ε * a_shift)) ^ 4 +
        (μ_k + a_shift + σ_k - (μ_k + ε * a_shift)) ^ 4) / 2 =
        ε * (((μ_k + a_shift - σ_k - (μ_k + ε * a_shift)) ^ 4 +
        (μ_k + a_shift + σ_k - (μ_k + ε * a_shift)) ^ 4) / 2) := by ring
    linarith only [hstep1, hstep2, hmul_σ4, hfact, hdiv_eq]
  have hfourth_lt : fourthCentral tilde_lam < κ₀ * σ_k ^ 4 := by
    have hσ4_pos : 0 < σ_k ^ 4 := pow_pos hσ_k 4
    have h1 : κ₀ - ε * (κ₀ - 1) + C_k * ε ^ 2 < κ₀ := by linarith only [hCε_lt]
    have h2 := mul_lt_mul_of_pos_left h1 hσ4_pos
    linarith only [hfourth_rhs, h2]
  have hkurt_t : kurtosis tilde_lam < κ₀ := by
    unfold kurtosis
    rw [div_lt_iff₀ (pow_pos hvar_pos 2)]
    have hsq : σ_k ^ 4 ≤ variance tilde_lam ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hvar_ge 2
      have h2 : (σ_k ^ 2) ^ 2 = σ_k ^ 4 := by ring
      linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hsq (by linarith only [hκ] : 0 ≤ κ₀)
    linarith only [hfourth_lt, hmul]
  exact ⟨tilde_lam, ⟨hprob_t, h4_t, hvar_pos, hkurt_t⟩, hmean_val,
    klDiv_convex_mix_le ν lam eta hε_pos hε_lt1⟩

-- Lemma 5(3): Continuity of m ↦ D_inf κ₀ ν m on ℝ (for ν ∈ H_κ₀).

lemma lemma5_continuity {κ₀ : ℝ} (hκ : 1 < κ₀) {ν : Measure ℝ}
    (hν : InKurtosisClass κ₀ ν) :
    Monotone (D_inf κ₀ ν) ∧ Continuous (D_inf κ₀ ν) := by
  refine ⟨fun _ _ h => D_inf_mono_m h, ?_⟩
  rcases exists_two_half_lines hν with ⟨c_d, r_d, η_d, hr_pos, hη_pos, _, hL_d, hR_d⟩
  haveI : IsProbabilityMeasure ν := hν.1
  have hlog_ν : Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν :=
    integrable_log_one_add_pow_four_of_pow_four hν.2.1
  rw [continuous_iff_continuousAt]
  intro m
  rw [ContinuousAt, tendsto_order]
  constructor
  · -- Left-continuity: for every a < D_inf κ₀ ν m, eventually a < D_inf κ₀ ν m'.
    intro a ha
    have hD_le_top : D_inf κ₀ ν m ≤ ENNReal.ofReal (D_infty κ₀) := D_inf_le_D_infty hκ hν m
    have hD_lt_top : D_inf κ₀ ν m < ⊤ := lt_of_le_of_lt hD_le_top ENNReal.ofReal_lt_top
    have ha_lt_top : a < ⊤ := lt_trans ha hD_lt_top
    let gap : ℝ := (D_inf κ₀ ν m).toReal - a.toReal
    have hgap_pos : 0 < gap :=
      sub_pos.mpr ((ENNReal.toReal_lt_toReal ha_lt_top.ne hD_lt_top.ne).mpr ha)
    let σ_min : ℝ := r_d * Real.sqrt (Real.sqrt
      ((2 * κ₀ * Real.exp ((D_infty κ₀ + 1 + Real.log 2) / (2 * η_d)))⁻¹))
    have hκ0 : 0 < κ₀ := by linarith
    have hσmin_pos : 0 < σ_min := by positivity
    have hσmin_pow4 : σ_min ^ 4 =
        r_d ^ 4 / (2 * κ₀ * Real.exp ((D_infty κ₀ + 1 + Real.log 2) / (2 * η_d))) := by
      simp only [σ_min, mul_pow]
      have h1 : Real.sqrt (Real.sqrt ((2 * κ₀ * Real.exp ((D_infty κ₀ + 1 + Real.log 2) / (2 * η_d)))⁻¹)) ^ 4 =
          (2 * κ₀ * Real.exp ((D_infty κ₀ + 1 + Real.log 2) / (2 * η_d)))⁻¹ := by
        calc _ = (Real.sqrt (Real.sqrt _) ^ 2) ^ 2 := by ring
          _ = Real.sqrt _ ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
          _ = _ := Real.sq_sqrt (by positivity)
      rw [h1, ← div_eq_mul_inv]
    let C_k : ℝ := 4 * (1 + κ₀) * (2 / σ_min) + 6 * (2 / σ_min) ^ 2 + (2 / σ_min) ^ 4 +
      6 * (2 / σ_min) ^ 2 + (2 / σ_min) ^ 4
    have hCk_pos : 0 < C_k := by positivity
    let ε₀ : ℝ := min (min (1 / 2) ((1 - Real.exp (-gap / 4)) / 2)) ((κ₀ - 1) / (2 * C_k))
    have hε₀_pos : 0 < ε₀ := by
      have hexp : Real.exp (-gap / 4) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hκ1 : 0 < κ₀ - 1 := by linarith
      simp only [ε₀]
      exact lt_min (lt_min (by norm_num) (by linarith)) (div_pos hκ1 (by positivity))
    let δ₀ : ℝ := ε₀ ^ 2
    have hδ₀_pos : 0 < δ₀ := pow_pos hε₀_pos 2
    filter_upwards [lt_mem_nhds (sub_lt_self m hδ₀_pos)] with m' hm'
    by_cases hm'_ge : m ≤ m'
    · exact lt_of_lt_of_le ha (D_inf_mono_m hm'_ge)
    · push_neg at hm'_ge
      let δ : ℝ := m - m'
      have hδ_pos : 0 < δ := sub_pos.mpr hm'_ge
      have hδ_lt : δ < δ₀ := by linarith
      let ε : ℝ := Real.sqrt δ
      have hε_pos : 0 < ε := Real.sqrt_pos.mpr hδ_pos
      have hε_lt_ε₀ : ε < ε₀ := by
        rw [← Real.sqrt_sq hε₀_pos.le]
        exact Real.sqrt_lt_sqrt hδ_pos.le hδ_lt
      have hε_lt_half : ε < 1 / 2 := lt_of_lt_of_le hε_lt_ε₀ (le_trans (min_le_left _ _) (min_le_left _ _))
      have hneglog_lt : -Real.log (1 - ε) < gap / 2 := by
        have h1 : ε < (1 - Real.exp (-gap / 4)) / 2 :=
          lt_of_lt_of_le hε_lt_ε₀ (le_trans (min_le_left _ _) (min_le_right _ _))
        have h2 : Real.exp (-gap / 4) < 1 - ε := by linarith [Real.exp_pos (-gap / 4)]
        have h3 : -gap / 4 < Real.log (1 - ε) := by
          rw [← Real.log_exp (-gap / 4)]
          exact Real.log_lt_log (Real.exp_pos _) h2
        linarith
      by_contra hnot_lt
      push_neg at hnot_lt
      have hD'_lt : D_inf κ₀ ν m' < D_inf κ₀ ν m' + ENNReal.ofReal (min 1 (gap / 2)) := by
        have hD'_lt_top : D_inf κ₀ ν m' < ⊤ := lt_of_le_of_lt (D_inf_le_D_infty hκ hν m') ENNReal.ofReal_lt_top
        exact ENNReal.lt_add_right hD'_lt_top.ne (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one (half_pos hgap_pos))).ne'
      have hD'_iInf : (⨅ (μ : ℝ) (_ : m' ≤ μ) (σ : ℝ) (_ : 0 < σ), D_slice κ₀ ν μ σ) <
          D_inf κ₀ ν m' + ENNReal.ofReal (min 1 (gap / 2)) := by
        rwa [← D_inf_eq_iInf_D_slice hκ ν m']
      simp only [iInf_lt_iff] at hD'_iInf
      rcases hD'_iInf with ⟨μ_k, hμ_k, σ_k, hσ_k, hDslice_lt⟩
      unfold D_slice at hDslice_lt
      rw [sInf_lt_iff] at hDslice_lt
      rcases hDslice_lt with ⟨_, ⟨lam, hlam, rfl⟩, hkl_lt⟩
      have hkl_le_ceil : InformationTheory.klDiv ν lam ≤ ENNReal.ofReal (D_infty κ₀ + 1) := by
        have h1 : D_inf κ₀ ν m' ≤ ENNReal.ofReal (D_infty κ₀) := D_inf_le_D_infty hκ hν m'
        have h2 : ENNReal.ofReal (min 1 (gap / 2)) ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal (min_le_left _ _)
        calc InformationTheory.klDiv ν lam
            ≤ D_inf κ₀ ν m' + ENNReal.ofReal (min 1 (gap / 2)) := hkl_lt.le
          _ ≤ ENNReal.ofReal (D_infty κ₀) + ENNReal.ofReal 1 := add_le_add h1 h2
          _ = ENNReal.ofReal (D_infty κ₀ + 1) :=
              (ENNReal.ofReal_add (D_infty_bounds hκ).1.le zero_le_one).symm
      have hσk_ge : σ_min ≤ σ_k := by
        by_contra hlt_σ
        push_neg at hlt_σ
        have hdisp := D_slice_dispersion_bound (μ' := μ_k) hκ hr_pos hσ_k hlog_ν
          (by positivity : 0 ≤ 2 * η_d) hL_d hR_d
        have hle_kl : D_slice κ₀ ν μ_k σ_k ≤ ENNReal.ofReal (D_infty κ₀ + 1) :=
          le_trans (D_slice_le hlam) hkl_le_ceil
        have hbound_enn : ENNReal.ofReal (2 * η_d * Real.log (1 / 2 + r_d ^ 4 / (2 * κ₀ * σ_k ^ 4)) -
            (1 - 2 * η_d) * Real.log 2) ≤ ENNReal.ofReal (D_infty κ₀ + 1) :=
          le_trans hdisp hle_kl
        have hbound_real : 2 * η_d * Real.log (1 / 2 + r_d ^ 4 / (2 * κ₀ * σ_k ^ 4)) -
            (1 - 2 * η_d) * Real.log 2 ≤ D_infty κ₀ + 1 :=
          (ENNReal.ofReal_le_ofReal_iff (by linarith [(D_infty_bounds hκ).1])).mp hbound_enn
        have hpow_lt : σ_k ^ 4 < σ_min ^ 4 := pow_lt_pow_left₀ hlt_σ hσ_k.le (by norm_num)
        have hrat_gt : Real.exp ((D_infty κ₀ + 1 + Real.log 2) / (2 * η_d)) <
            1 / 2 + r_d ^ 4 / (2 * κ₀ * σ_k ^ 4) := by
          have h1 : r_d ^ 4 / (2 * κ₀ * σ_min ^ 4) < r_d ^ 4 / (2 * κ₀ * σ_k ^ 4) :=
            div_lt_div_of_pos_left (pow_pos hr_pos 4) (by positivity) (by nlinarith)
          have h2 : r_d ^ 4 / (2 * κ₀ * σ_min ^ 4) =
              Real.exp ((D_infty κ₀ + 1 + Real.log 2) / (2 * η_d)) := by
            rw [hσmin_pow4]; field_simp [hr_pos.ne', hκ0.ne']
          linarith
        have hlog_gt : (D_infty κ₀ + 1 + Real.log 2) / (2 * η_d) <
            Real.log (1 / 2 + r_d ^ 4 / (2 * κ₀ * σ_k ^ 4)) := by
          rw [← Real.log_exp ((D_infty κ₀ + 1 + Real.log 2) / (2 * η_d))]
          exact Real.log_lt_log (Real.exp_pos _) hrat_gt
        have hmul_gt : D_infty κ₀ + 1 + Real.log 2 <
            2 * η_d * Real.log (1 / 2 + r_d ^ 4 / (2 * κ₀ * σ_k ^ 4)) := by
          have := (div_lt_iff₀ (by positivity : 0 < 2 * η_d)).mp hlog_gt
          linarith
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      have hCε_lt : C_k * ε ^ 2 < ε * (κ₀ - 1) := by
        have h1 : ε < (κ₀ - 1) / (2 * C_k) := lt_of_lt_of_le hε_lt_ε₀ (min_le_right _ _)
        have h2 : C_k * ε < (κ₀ - 1) / 2 := by
          have := (lt_div_iff₀ (by positivity : 0 < 2 * C_k)).mp h1
          linarith
        have h3 : C_k * ε < κ₀ - 1 := by linarith
        nlinarith
      rcases lemma5_slice_mean_push (ν := ν) hκ hσmin_pos hσk_ge hδ_pos rfl hε_lt_half rfl hCε_lt hlam with
        ⟨tilde_lam, hclass_t, hmean_val, hkl_mix⟩
      have hmean_gt_m : m < mean tilde_lam := by rw [hmean_val]; linarith
      have hcontra : D_inf κ₀ ν m < D_inf κ₀ ν m := by
        calc D_inf κ₀ ν m
            ≤ InformationTheory.klDiv ν tilde_lam := D_inf_le hclass_t hmean_gt_m
          _ ≤ InformationTheory.klDiv ν lam + ENNReal.ofReal (-Real.log (1 - ε)) := hkl_mix
          _ < (D_inf κ₀ ν m' + ENNReal.ofReal (min 1 (gap / 2))) + ENNReal.ofReal (gap / 2) :=
              ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hkl_lt
                (ENNReal.ofReal_le_ofReal hneglog_lt.le)
          _ ≤ a + (ENNReal.ofReal (gap / 2) + ENNReal.ofReal (gap / 2)) := by
              rw [add_assoc]
              exact add_le_add hnot_lt (add_le_add_right (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _)
          _ = a + ENNReal.ofReal gap := by
              rw [← ENNReal.ofReal_add (half_pos hgap_pos).le (half_pos hgap_pos).le, add_halves]
          _ = D_inf κ₀ ν m := by
              rw [← ENNReal.ofReal_toReal ha_lt_top.ne, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hgap_pos.le]
              simp only [gap, add_sub_cancel, ENNReal.ofReal_toReal hD_lt_top.ne]
      exact lt_irrefl _ hcontra
  · -- Right-continuity: for every b > D_inf κ₀ ν m, eventually D_inf κ₀ ν m' < b.
    intro b hb
    have hb' : D_inf κ₀ ν m < b := hb
    unfold D_inf at hb'
    rw [sInf_lt_iff] at hb'
    rcases hb' with ⟨_, ⟨lam, hlam, hm_lt, rfl⟩, hkl_lt⟩
    filter_upwards [gt_mem_nhds hm_lt] with m' hm'
    exact lt_of_le_of_lt (D_inf_le hlam hm') hkl_lt

-- Bundled Lemma 5 statement.
theorem lemma5_dispersion_positivity_cont {κ₀ : ℝ} (hκ : 1 < κ₀) {ν : Measure ℝ}
    (hν : InKurtosisClass κ₀ ν) :
    (∃ (c r η : ℝ), 0 < r ∧ 0 < η ∧ η ≤ 1 / 4 ∧
      ENNReal.ofReal (2 * η) ≤ ν (Iic (c - r)) ∧
      ENNReal.ofReal (2 * η) ≤ ν (Ici (c + r)) ∧
      ∀ (μ' σ' : ℝ), 0 < σ' →
        ENNReal.ofReal (2 * η * Real.log (1 / 2 + r ^ 4 / (2 * κ₀ * σ' ^ 4)) -
          (1 - 2 * η) * Real.log 2) ≤ D_slice κ₀ ν μ' σ') ∧
    (∀ m : ℝ, mean ν < m → 0 < D_inf κ₀ ν m ∧ D_inf κ₀ ν m ≤ ENNReal.ofReal (D_infty κ₀)) ∧
    (Monotone (D_inf κ₀ ν) ∧ Continuous (D_inf κ₀ ν)) := by
  haveI : IsProbabilityMeasure ν := hν.1
  have hlog_ν : Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν :=
    integrable_log_one_add_pow_four_of_pow_four hν.2.1
  refine ⟨?_, fun m hm => lemma5_positivity hκ hν hm, lemma5_continuity hκ hν⟩
  rcases exists_two_half_lines hν with ⟨c, r, η, hr, hη0, hη1, hL, hR⟩
  exact ⟨c, r, η, hr, hη0, hη1, hL, hR, fun μ' σ' hσ' =>
    D_slice_dispersion_bound hκ hr hσ' hlog_ν (by positivity) hL hR⟩

end CoreAndDuality

section ConcentrationAndBandit
open scoped ENNReal NNReal BigOperators Topology Pointwise
open MeasureTheory Set Filter ProbabilityTheory

-- ============================================================
-- Section 6: Universal Anytime Upper-Tail Concentration (Theorem 6)
-- ============================================================

noncomputable def empiricalTape {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) : Measure ℝ :=
  empiricalMeasure (fun r : Fin s => X r.val ω)

lemma isProbabilityMeasure_empiricalTape {Ω : Type*} (X : ℕ → Ω → ℝ) {s : ℕ} (hs : 0 < s)
    (ω : Ω) : IsProbabilityMeasure (empiricalTape X s ω) :=
  isProbabilityMeasure_empiricalMeasure hs _

lemma measurable_D_inf_empiricalTape {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ r, Measurable (X r)) {κ₀ m : ℝ} (hκ : 1 < κ₀) {s : ℕ} (hs : 0 < s) :
    Measurable (fun ω => D_inf κ₀ (empiricalTape X s ω) m) := by
  have hvec : Measurable (fun ω : Ω => fun r : Fin s => X r.val ω) :=
    measurable_pi_lambda _ fun r => hX r.val
  exact (measurable_D_inf_empirical hκ hs).comp hvec

-- Scaling change of variables for Lebesgue lintegral on Fin 3 → ℝ.

lemma lintegral_comp_smul_fin3 {c : ℝ} (hc : 0 < c) {G : (Fin 3 → ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    ENNReal.ofReal (c ^ 3) * ∫⁻ θ, G (c • θ) ∂volume = ∫⁻ θ, G θ ∂volume := by
  have hmap : (volume : Measure (Fin 3 → ℝ)).map (fun θ => c • θ) =
      ENNReal.ofReal (c⁻¹ ^ 3) • volume := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul c) hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun θ : Fin 3 → ℝ => c • θ) ⁻¹' s = c⁻¹ • s := by
      ext θ
      simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), inv_inv]
    rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hc.le) s,
      Module.finrank_fin_fun]
  have hl : ∫⁻ θ, G (c • θ) ∂volume = ENNReal.ofReal (c⁻¹ ^ 3) * ∫⁻ θ, G θ ∂volume := by
    rw [← lintegral_map hG (measurable_const_smul c), hmap, lintegral_smul_measure, smul_eq_mul]
  rw [hl, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc.le 3)]
  have h1 : c ^ 3 * (c⁻¹) ^ 3 = 1 := by field_simp [hc.ne']
  rw [h1, ENNReal.ofReal_one, one_mul]

-- Elementary inequality (1 + 1 / s)^s ≤ exp 1 for s > 0.

lemma one_add_inv_pow_le_exp {s : ℕ} (hs : 0 < s) :
    (1 + 1 / (s : ℝ)) ^ s ≤ Real.exp 1 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h1 : 1 + 1 / (s : ℝ) ≤ Real.exp (1 / (s : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (s : ℝ))]
  calc (1 + 1 / (s : ℝ)) ^ s
      ≤ (Real.exp (1 / (s : ℝ))) ^ s := pow_le_pow_left₀ (by positivity) h1 s
    _ = Real.exp ((s : ℝ) * (1 / (s : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp 1 := by rw [mul_one_div_cancel hs_pos.ne']

-- Blum-Kalai shrinking-simplex pointwise lower bound on Fin 3 → ℝ.

lemma blum_kalai_lower_bound {κ₀ : ℝ} (hκ : 1 < κ₀) {s : ℕ} (hs : 0 < s)
    (z : Fin s → ℝ) (θstar : Fin 3 → ℝ) (hθstar : θstar ∈ Theta κ₀) :
    ∏ r : Fin s, ENNReal.ofReal (W κ₀ (z r) θstar) ≤
      ENNReal.ofReal (Real.exp 1 * ((s : ℝ) + 1) ^ 3) *
        ((volume (Theta κ₀))⁻¹ *
          ∫⁻ θ in Theta κ₀, ∏ r : Fin s, ENNReal.ofReal (W κ₀ (z r) θ) ∂volume) := by
  have hTheta_closed : IsClosed (Theta κ₀) := isClosed_Theta κ₀
  have hTheta_conv : Convex ℝ (Theta κ₀) := convex_Theta κ₀
  have hvol_pos : 0 < volume (Theta κ₀) :=
    lt_of_lt_of_le (volume_Theta_bounds hκ).1 (volume_Theta_bounds hκ).2.1
  have hvol_lt_top : volume (Theta κ₀) < ⊤ := (volume_Theta_bounds hκ).2.2
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  let c : ℝ := 1 / ((s : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  have h1mc_eq : 1 - c = (s : ℝ) / ((s : ℝ) + 1) := by
    simp only [c]; field_simp [(by positivity : (s : ℝ) + 1 ≠ 0)]; ring
  have h1mc_nn : 0 ≤ 1 - c := by rw [h1mc_eq]; positivity
  let F : (Fin 3 → ℝ) → ℝ≥0∞ := fun θ => ∏ r : Fin s, ENNReal.ofReal (W κ₀ (z r) θ)
  have hF_meas : Measurable F := by
    refine Finset.measurable_prod _ fun r _ => ENNReal.measurable_ofReal.comp ?_
    unfold W; fun_prop
  let G : (Fin 3 → ℝ) → ℝ≥0∞ := (Theta κ₀).indicator F
  have hG_meas : Measurable G := hF_meas.indicator hTheta_closed.measurableSet
  have hstep_int : ENNReal.ofReal (c ^ 3 * (1 - c) ^ s) * F θstar * volume (Theta κ₀) ≤
      ∫⁻ θ in Theta κ₀, F θ ∂volume := by
    have h1 : ∫⁻ θ in Theta κ₀, F θ ∂volume = ∫⁻ θ, G θ ∂volume :=
      (lintegral_indicator hTheta_closed.measurableSet F).symm
    have h2 : ∫⁻ θ, G θ ∂volume = ∫⁻ θ, G ((1 - c) • θstar + θ) ∂volume :=
      (lintegral_add_left_eq_self G ((1 - c) • θstar)).symm
    have h3 : ∫⁻ θ, G ((1 - c) • θstar + θ) ∂volume =
        ENNReal.ofReal (c ^ 3) * ∫⁻ θ', G ((1 - c) • θstar + c • θ') ∂volume :=
      (lintegral_comp_smul_fin3 hc_pos (hG_meas.comp (measurable_const_add _))).symm
    have h4 : ENNReal.ofReal (c ^ 3) * ∫⁻ θ' in Theta κ₀, G ((1 - c) • θstar + c • θ') ∂volume ≤
        ENNReal.ofReal (c ^ 3) * ∫⁻ θ', G ((1 - c) • θstar + c • θ') ∂volume :=
      mul_le_mul_left' (setLIntegral_le_lintegral _ _) _
    have h5 : ∀ θ' ∈ Theta κ₀,
        ENNReal.ofReal ((1 - c) ^ s) * F θstar ≤ G ((1 - c) • θstar + c • θ') := by
      intro θ' hθ'
      have hmem : (1 - c) • θstar + c • θ' ∈ Theta κ₀ :=
        hTheta_conv hθstar hθ' h1mc_nn hc_pos.le (by ring)
      simp only [G, indicator_of_mem hmem, F]
      have hprod : ENNReal.ofReal ((1 - c) ^ s) * ∏ r : Fin s, ENNReal.ofReal (W κ₀ (z r) θstar) =
          ∏ r : Fin s, ENNReal.ofReal ((1 - c) * W κ₀ (z r) θstar) := by
        have hpow : ENNReal.ofReal ((1 - c) ^ s) = ∏ _r : Fin s, ENNReal.ofReal (1 - c) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow h1mc_nn]
        rw [hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [ENNReal.ofReal_mul h1mc_nn]
      rw [hprod]
      refine Finset.prod_le_prod' fun r _ => ENNReal.ofReal_le_ofReal ?_
      have haff : W κ₀ (z r) ((1 - c) • θstar + c • θ') =
          (1 - c) * W κ₀ (z r) θstar + c * W κ₀ (z r) θ' := by
        unfold W; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hnn' : 0 ≤ W κ₀ (z r) θ' := hθ'.2 (z r)
      rw [haff]
      nlinarith only [hc_pos, hnn']
    have h6 : ENNReal.ofReal ((1 - c) ^ s) * F θstar * volume (Theta κ₀) ≤
        ∫⁻ θ' in Theta κ₀, G ((1 - c) • θstar + c • θ') ∂volume := by
      calc ENNReal.ofReal ((1 - c) ^ s) * F θstar * volume (Theta κ₀)
          = ∫⁻ _θ' in Theta κ₀, (ENNReal.ofReal ((1 - c) ^ s) * F θstar) ∂volume := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ θ' in Theta κ₀, G ((1 - c) • θstar + c • θ') ∂volume :=
            setLIntegral_mono' hTheta_closed.measurableSet h5
    calc ENNReal.ofReal (c ^ 3 * (1 - c) ^ s) * F θstar * volume (Theta κ₀)
        = ENNReal.ofReal (c ^ 3) * (ENNReal.ofReal ((1 - c) ^ s) * F θstar * volume (Theta κ₀)) := by
          rw [ENNReal.ofReal_mul (pow_nonneg hc_pos.le 3)]; ring
      _ ≤ ENNReal.ofReal (c ^ 3) * ∫⁻ θ' in Theta κ₀, G ((1 - c) • θstar + c • θ') ∂volume :=
          mul_le_mul_left' h6 _
      _ ≤ ∫⁻ θ in Theta κ₀, F θ ∂volume := by rw [h1, h2, h3]; exact h4
  have hdiv : ENNReal.ofReal (c ^ 3 * (1 - c) ^ s) * F θstar ≤
      (volume (Theta κ₀))⁻¹ * ∫⁻ θ in Theta κ₀, F θ ∂volume := by
    have hmul := mul_le_mul_left' hstep_int (volume (Theta κ₀))⁻¹
    have hcancel : (volume (Theta κ₀))⁻¹ *
        (ENNReal.ofReal (c ^ 3 * (1 - c) ^ s) * F θstar * volume (Theta κ₀)) =
        ENNReal.ofReal (c ^ 3 * (1 - c) ^ s) * F θstar := by
      rw [mul_comm (volume (Theta κ₀))⁻¹, mul_assoc, mul_assoc,
        ENNReal.mul_inv_cancel hvol_pos.ne' hvol_lt_top.ne, mul_one]
    rwa [hcancel] at hmul
  have hconst_ge1 : (1 : ℝ) ≤ (Real.exp 1 * ((s : ℝ) + 1) ^ 3) * (c ^ 3 * (1 - c) ^ s) := by
    have hc3 : ((s : ℝ) + 1) ^ 3 * c ^ 3 = 1 := by
      simp only [c]; field_simp [(by positivity : (s : ℝ) + 1 ≠ 0)]
    have hexp_ge : 1 ≤ Real.exp 1 * (1 - c) ^ s := by
      have h1 : (1 - c)⁻¹ = 1 + 1 / (s : ℝ) := by
        rw [h1mc_eq]; field_simp [hs_pos.ne', (by positivity : (s : ℝ) + 1 ≠ 0)]
      have h2 : ((1 - c) ^ s)⁻¹ = (1 + 1 / (s : ℝ)) ^ s := by
        rw [← inv_pow, h1]
      have hpos_pow : 0 < (1 - c) ^ s := by rw [h1mc_eq]; positivity
      have h3 : ((1 - c) ^ s)⁻¹ ≤ Real.exp 1 := by rw [h2]; exact one_add_inv_pow_le_exp hs
      have h4 := mul_le_mul_of_nonneg_right h3 hpos_pow.le
      rwa [inv_mul_cancel₀ hpos_pow.ne'] at h4
    have heq : (Real.exp 1 * ((s : ℝ) + 1) ^ 3) * (c ^ 3 * (1 - c) ^ s) =
        (Real.exp 1 * (1 - c) ^ s) * (((s : ℝ) + 1) ^ 3 * c ^ 3) := by ring
    rw [heq, hc3, mul_one]
    exact hexp_ge
  calc F θstar
      = 1 * F θstar := (one_mul _).symm
    _ ≤ ENNReal.ofReal ((Real.exp 1 * ((s : ℝ) + 1) ^ 3) * (c ^ 3 * (1 - c) ^ s)) * F θstar :=
        mul_le_mul_right' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hconst_ge1) _
    _ = ENNReal.ofReal (Real.exp 1 * ((s : ℝ) + 1) ^ 3) *
          (ENNReal.ofReal (c ^ 3 * (1 - c) ^ s) * F θstar) := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal (Real.exp 1 * ((s : ℝ) + 1) ^ 3) *
          ((volume (Theta κ₀))⁻¹ * ∫⁻ θ in Theta κ₀, F θ ∂volume) :=
        mul_le_mul_left' hdiv _

-- Uniform-prior mixture process Mbar.

noncomputable def Mbar {Ω : Type*} (κ₀ : ℝ) (Z : ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (volume (Theta κ₀))⁻¹ *
    ∫⁻ θ in Theta κ₀, ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val ω) θ) ∂volume

noncomputable def tapeFiltration {Ω : Type*} (Z : ℕ → Ω → ℝ) (s : ℕ) : MeasurableSpace Ω :=
  ⨆ r ∈ Set.Iio s, MeasurableSpace.comap (Z r) inferInstance

lemma tapeFiltration_mono {Ω : Type*} (Z : ℕ → Ω → ℝ) : Monotone (tapeFiltration Z) := by
  intro s t hst
  refine iSup₂_le fun r hr => ?_
  exact le_iSup₂_of_le r (lt_of_lt_of_le hr hst) le_rfl

lemma tapeFiltration_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ r, Measurable (Z r)) (s : ℕ) : tapeFiltration Z s ≤ mΩ :=
  iSup₂_le fun r _ => (hZ r).comap_le

lemma measurable_Mbar_filtration {Ω : Type*} {κ₀ : ℝ} (hκ : 1 < κ₀) (Z : ℕ → Ω → ℝ) (s : ℕ) :
    Measurable[tapeFiltration Z s] (Mbar κ₀ Z s) := by
  have hvol_fin : volume (Theta κ₀) < ⊤ := (volume_Theta_bounds hκ).2.2
  haveI : IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict (Theta κ₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_fin⟩
  let F_vec : (Fin s → ℝ) → ℝ≥0∞ := fun z =>
    (volume (Theta κ₀))⁻¹ *
      ∫⁻ θ in Theta κ₀, ∏ r : Fin s, ENNReal.ofReal (W κ₀ (z r) θ) ∂volume
  have hF_meas : Measurable F_vec := by
    refine measurable_const.mul ?_
    have hprod_meas : Measurable (fun p : (Fin s → ℝ) × (Fin 3 → ℝ) =>
        ∏ r : Fin s, ENNReal.ofReal (W κ₀ (p.1 r) p.2)) := by
      refine Finset.measurable_prod _ fun r _ => ENNReal.measurable_ofReal.comp ?_
      unfold W
      have hz : Measurable (fun p : (Fin s → ℝ) × (Fin 3 → ℝ) => p.1 r) :=
        (measurable_pi_apply r).comp measurable_fst
      have h0 : Measurable (fun p : (Fin s → ℝ) × (Fin 3 → ℝ) => p.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      have h1 : Measurable (fun p : (Fin s → ℝ) × (Fin 3 → ℝ) => p.2 1) :=
        (measurable_pi_apply 1).comp measurable_snd
      have h2 : Measurable (fun p : (Fin s → ℝ) × (Fin 3 → ℝ) => p.2 2) :=
        (measurable_pi_apply 2).comp measurable_snd
      fun_prop
    exact hprod_meas.lintegral_prod_right'
  have hZ_vec : Measurable[tapeFiltration Z s] (fun ω : Ω => fun r : Fin s => Z r.val ω) := by
    letI : MeasurableSpace Ω := tapeFiltration Z s
    refine measurable_pi_lambda _ fun r => ?_
    have hle : MeasurableSpace.comap (Z r.val) inferInstance ≤ tapeFiltration Z s :=
      le_iSup₂_of_le r.val r.isLt le_rfl
    exact (comap_measurable (Z r.val)).mono hle le_rfl
  exact hF_meas.comp hZ_vec

lemma Mbar_zero {Ω : Type*} {κ₀ : ℝ} (hκ : 1 < κ₀) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    Mbar κ₀ Z 0 ω = 1 := by
  have hvol_pos : 0 < volume (Theta κ₀) :=
    lt_of_lt_of_le (volume_Theta_bounds hκ).1 (volume_Theta_bounds hκ).2.1
  have hvol_lt_top : volume (Theta κ₀) < ⊤ := (volume_Theta_bounds hκ).2.2
  unfold Mbar
  simp only [Finset.univ_eq_empty, Finset.prod_empty, setLIntegral_const, one_mul]
  exact ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt_top.ne

-- Expected value of W(Z; θ) is ≤ 1 for standardized Z with kurtosis < κ₀.

lemma lintegral_W_std_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ₀ : ℝ} (_hκ : 1 < κ₀) {ν : Measure ℝ}
    (hν : InKurtosisClass κ₀ ν) {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_law : P.map X = ν) {θ : Fin 3 → ℝ} (hθ : θ ∈ Theta κ₀) :
    ∫⁻ ω, ENNReal.ofReal (W κ₀ ((X ω - mean ν) / std ν) θ) ∂P ≤ 1 := by
  rcases hν with ⟨hprob_ν, h4_ν, hvar_ν, hkurt_ν⟩
  haveI : IsProbabilityMeasure ν := hprob_ν
  have hσ_pos : 0 < std ν := Real.sqrt_pos.mpr hvar_ν
  let ν₀ := ν.map (affineMap (mean ν) (std ν))
  have haff_meas : Measurable (affineMap (mean ν) (std ν)) := by unfold affineMap; fun_prop
  haveI : IsProbabilityMeasure ν₀ := Measure.isProbabilityMeasure_map haff_meas.aemeasurable
  have hZ_map : P.map (fun ω => (X ω - mean ν) / std ν) = ν₀ := by
    have heq : (fun ω => (X ω - mean ν) / std ν) = affineMap (mean ν) (std ν) ∘ X := rfl
    rw [heq, ← Measure.map_map haff_meas hX_meas, hX_law]
  have hW_meas : Measurable (fun z : ℝ => ENNReal.ofReal (W κ₀ z θ)) :=
    ENNReal.measurable_ofReal.comp (by unfold W; fun_prop)
  have hZ_meas : Measurable (fun ω => (X ω - mean ν) / std ν) :=
    (hX_meas.sub measurable_const).div_const (std ν)
  have hlin_eq : ∫⁻ ω, ENNReal.ofReal (W κ₀ ((X ω - mean ν) / std ν) θ) ∂P =
      ∫⁻ z, ENNReal.ofReal (W κ₀ z θ) ∂ν₀ := by
    rw [← hZ_map, lintegral_map hW_meas hZ_meas]
  rw [hlin_eq]
  have h4_ν₀ : Integrable (fun z : ℝ => z ^ 4) ν₀ :=
    integrable_pow_four_map_affine h4_ν (mean ν) (std ν)
  have h1_ν₀ := integrable_id_of_pow_four h4_ν₀
  have h2_ν₀ := integrable_sq_of_pow_four h4_ν₀
  have hW_int : Integrable (fun z : ℝ => W κ₀ z θ) ν₀ := by
    unfold W
    exact (((integrable_const 1).add (h1_ν₀.const_mul _)).add
      ((h2_ν₀.sub (integrable_const 1)).const_mul _)).add
      ((h4_ν₀.sub (integrable_const κ₀)).const_mul _)
  have hW_nn : ∀ z, 0 ≤ W κ₀ z θ := hθ.2
  have hofReal_eq : ∫⁻ z, ENNReal.ofReal (W κ₀ z θ) ∂ν₀ = ENNReal.ofReal (∫ z, W κ₀ z θ ∂ν₀) :=
    (ofReal_integral_eq_lintegral_ofReal hW_int (ae_of_all _ hW_nn)).symm
  rw [hofReal_eq]
  have hmean0_eq : mean ν₀ = 0 := by
    rw [mean_map_affine (integrable_id_of_pow_four h4_ν) (mean ν) (std ν), sub_self, zero_div]
  have hmean0 : ∫ z, z ∂ν₀ = 0 := hmean0_eq
  have hvar1_eq : variance ν₀ = 1 := by
    rw [variance_map_affine h4_ν (mean ν) (std ν) hσ_pos]
    simp only [std, Real.sq_sqrt hvar_ν.le, div_self hvar_ν.ne']
  have hvar1 : ∫ z, z ^ 2 ∂ν₀ = 1 := by
    simpa only [variance, hmean0_eq, sub_zero] using hvar1_eq
  have hf4_lt : ∫ z, z ^ 4 ∂ν₀ < κ₀ := by
    have hk : kurtosis ν₀ = kurtosis ν := kurtosis_map_affine h4_ν (mean ν) (std ν) hσ_pos
    have h4eq : kurtosis ν₀ = ∫ z, z ^ 4 ∂ν₀ := by
      simp only [kurtosis, fourthCentral, hmean0_eq, sub_zero, hvar1_eq, one_pow, div_one]
    linarith [hk, h4eq, hkurt_ν]
  have hint_le1 : ∫ z, W κ₀ z θ ∂ν₀ ≤ 1 := by
    have hInSlice : InSlice κ₀ 0 1 ν₀ := by
      refine ⟨inferInstance, h4_ν₀, hmean0_eq, by simpa using hvar1_eq, ?_⟩
      rw [kurtosis_map_affine h4_ν (mean ν) (std ν) hσ_pos]
      exact hkurt_ν.le
    exact (integral_W_le_one_of_inSlice hInSlice hθ).2
  calc ENNReal.ofReal (∫ z, W κ₀ z θ ∂ν₀)
      ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hint_le1
    _ = 1 := ENNReal.ofReal_one

-- Step 1: Supermartingale property of Mbar in ℝ≥0∞.

lemma Mbar_supermartingale {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ₀ : ℝ} (hκ : 1 < κ₀) {ν : Measure ℝ}
    (hν : InKurtosisClass κ₀ ν) {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ r, Measurable (X r))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ r, P.map (X r) = ν)
    (s : ℕ) {A : Set Ω} (hA : MeasurableSet[tapeFiltration (fun r ω => (X r ω - mean ν) / std ν) s] A) :
    ∫⁻ ω in A, Mbar κ₀ (fun r ω => (X r ω - mean ν) / std ν) (s + 1) ω ∂P ≤
      ∫⁻ ω in A, Mbar κ₀ (fun r ω => (X r ω - mean ν) / std ν) s ω ∂P := by
  let Z : ℕ → Ω → ℝ := fun r ω => (X r ω - mean ν) / std ν
  have hZ_meas : ∀ r, Measurable (Z r) := fun r => (hX_meas r |>.sub measurable_const).div_const _
  have hZ_indep : iIndepFun Z P :=
    hX_indep.comp (fun _ x => (x - mean ν) / std ν)
      (fun _ => (measurable_id.sub measurable_const).div_const _)
  have hA_mΩ : MeasurableSet A := tapeFiltration_le hZ_meas s A hA
  have hTheta_meas : MeasurableSet (Theta κ₀) := (isClosed_Theta κ₀).measurableSet
  have hvol_fin : volume (Theta κ₀) < ⊤ := (volume_Theta_bounds hκ).2.2
  let μΘ : Measure (Fin 3 → ℝ) := (volume : Measure (Fin 3 → ℝ)).restrict (Theta κ₀)
  haveI : IsFiniteMeasure μΘ := ⟨by rw [Measure.restrict_apply_univ]; exact hvol_fin⟩
  have hindep_s : Indep (tapeFiltration Z s) (MeasurableSpace.comap (Z s) inferInstance) P := by
    have hdisj : Disjoint (Set.Iio s) ({s} : Set ℕ) := by
      rw [Set.disjoint_singleton_right]; exact lt_irrefl s
    have h := indep_iSup_of_disjoint (fun r => (hZ_meas r).comap_le) hZ_indep hdisj
    simpa only [iSup_singleton] using h
  -- Rewrite both sides via Tonelli's theorem (lintegral_lintegral_swap).
  have h1m : Measurable (fun p : Ω × (Fin 3 → ℝ) =>
      ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val p.1) p.2)) := by
    refine Finset.measurable_prod _ fun r _ => ENNReal.measurable_ofReal.comp ?_
    unfold W
    have hz : Measurable (fun p : Ω × (Fin 3 → ℝ) => Z r.val p.1) :=
      (hZ_meas r.val).comp measurable_fst
    have h0 : Measurable (fun p : Ω × (Fin 3 → ℝ) => p.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have h1 : Measurable (fun p : Ω × (Fin 3 → ℝ) => p.2 1) :=
      (measurable_pi_apply 1).comp measurable_snd
    have h2 : Measurable (fun p : Ω × (Fin 3 → ℝ) => p.2 2) :=
      (measurable_pi_apply 2).comp measurable_snd
    fun_prop
  have h2m : Measurable (fun p : Ω × (Fin 3 → ℝ) => ENNReal.ofReal (W κ₀ (Z s p.1) p.2)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold W
    have hz : Measurable (fun p : Ω × (Fin 3 → ℝ) => Z s p.1) :=
      (hZ_meas s).comp measurable_fst
    have h0 : Measurable (fun p : Ω × (Fin 3 → ℝ) => p.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have h1 : Measurable (fun p : Ω × (Fin 3 → ℝ) => p.2 1) :=
      (measurable_pi_apply 1).comp measurable_snd
    have h2 : Measurable (fun p : Ω × (Fin 3 → ℝ) => p.2 2) :=
      (measurable_pi_apply 2).comp measurable_snd
    fun_prop
  have hmeas_ind : Measurable (fun p : Ω × (Fin 3 → ℝ) =>
      A.indicator (fun ω => ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val ω) p.2)) p.1) := by
    have hind_eq : (fun p : Ω × (Fin 3 → ℝ) =>
        A.indicator (fun ω => ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val ω) p.2)) p.1) =
        (A ×ˢ Set.univ).indicator (fun p : Ω × (Fin 3 → ℝ) =>
          ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val p.1) p.2)) := by
      ext ⟨ω, θ⟩; by_cases hω : ω ∈ A <;> simp [hω]
    rw [hind_eq]; exact h1m.indicator (hA_mΩ.prod MeasurableSet.univ)
  have hmeas_prod : Measurable (fun p : Ω × (Fin 3 → ℝ) =>
      A.indicator (fun ω => ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val ω) p.2)) p.1 *
        ENNReal.ofReal (W κ₀ (Z s p.1) p.2)) := hmeas_ind.mul h2m
  have hswap_succ : ∫⁻ ω in A, Mbar κ₀ Z (s + 1) ω ∂P =
      (volume (Theta κ₀))⁻¹ *
        ∫⁻ θ, (∫⁻ ω, A.indicator (fun ω => ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val ω) θ)) ω *
          ENNReal.ofReal (W κ₀ (Z s ω) θ) ∂P) ∂μΘ := by
    have h1 : ∫⁻ ω in A, Mbar κ₀ Z (s + 1) ω ∂P =
        ∫⁻ ω, A.indicator (Mbar κ₀ Z (s + 1)) ω ∂P := (lintegral_indicator hA_mΩ _).symm
    rw [h1]
    have h2 : ∀ ω, A.indicator (Mbar κ₀ Z (s + 1)) ω =
        (volume (Theta κ₀))⁻¹ *
          ∫⁻ θ, A.indicator (fun ω => ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val ω) θ)) ω *
            ENNReal.ofReal (W κ₀ (Z s ω) θ) ∂μΘ := by
      intro ω
      by_cases hω : ω ∈ A
      · simp only [indicator_of_mem hω, Mbar, μΘ]
        congr 1; refine lintegral_congr fun θ => ?_
        rw [Fin.prod_univ_castSucc]; rfl
      · simp only [indicator_of_notMem hω, zero_mul, lintegral_zero, mul_zero]
    simp_rw [h2]
    rw [lintegral_const_mul _ hmeas_prod.lintegral_prod_right']
    congr 1
    exact lintegral_lintegral_swap hmeas_prod.aemeasurable
  have hswap_cur : ∫⁻ ω in A, Mbar κ₀ Z s ω ∂P =
      (volume (Theta κ₀))⁻¹ *
        ∫⁻ θ, (∫⁻ ω, A.indicator (fun ω => ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val ω) θ)) ω ∂P) ∂μΘ := by
    rw [← lintegral_indicator hA_mΩ]
    have h2 : ∀ ω, A.indicator (Mbar κ₀ Z s) ω =
        (volume (Theta κ₀))⁻¹ *
          ∫⁻ θ, A.indicator (fun ω => ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val ω) θ)) ω ∂μΘ := by
      intro ω
      by_cases hω : ω ∈ A
      · simp only [indicator_of_mem hω, Mbar, μΘ]
      · simp only [indicator_of_notMem hω, lintegral_zero, mul_zero]
    simp_rw [h2]
    rw [lintegral_const_mul _ hmeas_ind.lintegral_prod_right']
    congr 1
    exact lintegral_lintegral_swap hmeas_ind.aemeasurable
  rw [hswap_succ, hswap_cur]
  refine mul_le_mul_left' (setLIntegral_mono' hTheta_meas fun θ hθ => ?_) _
  have hf_meas : Measurable[tapeFiltration Z s]
      (A.indicator (fun ω => ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val ω) θ))) := by
    refine Measurable.indicator ?_ hA
    refine Finset.measurable_prod _ fun r _ => ?_
    have hZ_r : Measurable[tapeFiltration Z s] (Z r.val) :=
      (comap_measurable (Z r.val)).mono (le_iSup₂_of_le r.val r.isLt le_rfl) le_rfl
    have hW_r : Measurable (fun z : ℝ => ENNReal.ofReal (W κ₀ z θ)) :=
      ENNReal.measurable_ofReal.comp (by unfold W; fun_prop)
    exact hW_r.comp hZ_r
  have hg_meas : Measurable[MeasurableSpace.comap (Z s) inferInstance]
      (fun ω => ENNReal.ofReal (W κ₀ (Z s ω) θ)) := by
    have hW_r : Measurable (fun z : ℝ => ENNReal.ofReal (W κ₀ z θ)) :=
      ENNReal.measurable_ofReal.comp (by unfold W; fun_prop)
    exact hW_r.comp (comap_measurable (Z s))
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (tapeFiltration_le hZ_meas s) (hZ_meas s).comap_le hindep_s hf_meas hg_meas]
  have hle1 : ∫⁻ ω, ENNReal.ofReal (W κ₀ (Z s ω) θ) ∂P ≤ 1 :=
    lintegral_W_std_le_one hκ hν (hX_meas s) (hX_law s) hθ
  calc (∫⁻ ω, A.indicator (fun ω => ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val ω) θ)) ω ∂P) *
        ∫⁻ ω, ENNReal.ofReal (W κ₀ (Z s ω) θ) ∂P
      ≤ (∫⁻ ω, A.indicator (fun ω => ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val ω) θ)) ω ∂P) * 1 :=
        mul_le_mul_left' hle1 _
    _ = _ := mul_one _

-- Step 3: ENNReal Ville inequality for any nonnegative supermartingale with M_0 = 1.

lemma ville_ennreal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → MeasurableSpace Ω}
    (hG_mono : Monotone G) (hG_le : ∀ s, G s ≤ mΩ)
    {M : ℕ → Ω → ℝ≥0∞} (hM_meas : ∀ s, Measurable[G s] (M s))
    (hM0 : ∀ ω, M 0 ω = 1)
    (hsuper : ∀ s (A : Set Ω), MeasurableSet[G s] A →
      ∫⁻ ω in A, M (s + 1) ω ∂P ≤ ∫⁻ ω in A, M s ω ∂P)
    {c : ℝ≥0∞} (hc_pos : 0 < c) (hc_ne_top : c ≠ ⊤) :
    P { ω | ∃ s : ℕ, 0 < s ∧ c ≤ M s ω } ≤ c⁻¹ := by
  let E : ℕ → Set Ω := fun k => { ω | c ≤ M k ω }
  have hE_meas : ∀ k, MeasurableSet[G k] (E k) := fun k =>
    (hM_meas k) measurableSet_Ici
  let S : ℕ → Set Ω := fun N => ⋂ k ∈ Finset.Icc 1 N, (E k)ᶜ
  have hS_meas : ∀ N, MeasurableSet[G N] (S N) := by
    intro N
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun k hk => ?_
    exact hG_mono (Finset.mem_Icc.mp hk).2 _ (hE_meas k).compl
  let U : ℕ → Set Ω := fun N => ⋃ k ∈ Finset.Icc 1 N, E k
  have hU_meas : ∀ N, MeasurableSet (U N) := fun N =>
    MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ => hG_le k _ (hE_meas k)
  have hUS_compl : ∀ N, S N = (U N)ᶜ := by
    intro N; simp only [S, U, compl_iUnion]
  have hind : ∀ N, c * P (U N) + ∫⁻ ω in S N, M N ω ∂P ≤ 1 := by
    intro N
    induction N with
    | zero =>
      have hU0 : U 0 = ∅ := by ext ω; simp [U]
      have hS0 : S 0 = Set.univ := by ext ω; simp [S]; omega
      rw [hU0, measure_empty, mul_zero, zero_add, hS0, Measure.restrict_univ]
      simp_rw [hM0]
      rw [lintegral_const, measure_univ, one_mul]
    | succ N ih =>
      let H : Set Ω := S N ∩ E (N + 1)
      have hH_meas : MeasurableSet H :=
        (hG_le N _ (hS_meas N)).inter (hG_le (N + 1) _ (hE_meas (N + 1)))
      have hS_succ_eq : S (N + 1) = S N \ E (N + 1) := by
        ext ω
        simp only [S, mem_iInter, Finset.mem_Icc, mem_diff, mem_compl_iff]
        constructor
        · intro h
          exact ⟨fun k hk => h k ⟨hk.1, Nat.le_succ_of_le hk.2⟩, h (N + 1) ⟨Nat.succ_pos N, le_rfl⟩⟩
        · rintro ⟨h1, h2⟩ k ⟨hk1, hk2⟩
          rcases Nat.lt_or_eq_of_le hk2 with hlt | rfl
          · exact h1 k ⟨hk1, Nat.lt_succ_iff.mp hlt⟩
          · exact h2
      have hU_succ_eq : U (N + 1) = U N ∪ H := by
        ext ω
        simp only [U, H, hUS_compl N, mem_iUnion, Finset.mem_Icc, mem_union, mem_inter_iff,
          mem_compl_iff]
        constructor
        · rintro ⟨k, ⟨hk1, hk2⟩, hω⟩
          rcases Nat.lt_or_eq_of_le hk2 with hlt | rfl
          · exact Or.inl ⟨k, ⟨hk1, Nat.lt_succ_iff.mp hlt⟩, hω⟩
          · by_cases hmem : ∃ j, ∃ (_ : 1 ≤ j ∧ j ≤ N), ω ∈ E j
            · exact Or.inl hmem
            · exact Or.inr ⟨hmem, hω⟩
        · rintro (⟨k, ⟨hk1, hk2⟩, hω⟩ | ⟨_, hω⟩)
          · exact ⟨k, ⟨hk1, Nat.le_succ_of_le hk2⟩, hω⟩
          · exact ⟨N + 1, ⟨Nat.succ_pos N, le_rfl⟩, hω⟩
      have hUH_disj : Disjoint (U N) H := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        dsimp only [H] at h2
        rw [hUS_compl N] at h2
        exact h2.1 h1
      have hSN_split : S N = H ∪ S (N + 1) := by
        rw [hS_succ_eq]; exact (inter_union_diff (S N) (E (N + 1))).symm
      have hHS_disj : Disjoint H (S (N + 1)) := by
        rw [hS_succ_eq, Set.disjoint_left]
        intro ω h1 h2; exact h2.2 h1.2
      have hS_succ_mΩ : MeasurableSet (S (N + 1)) := hG_le (N + 1) _ (hS_meas (N + 1))
      have hsup_step : ∫⁻ ω in H, M (N + 1) ω ∂P + ∫⁻ ω in S (N + 1), M (N + 1) ω ∂P ≤
          ∫⁻ ω in S N, M N ω ∂P := by
        rw [← lintegral_union hS_succ_mΩ hHS_disj, ← hSN_split]
        exact hsuper N (S N) (hS_meas N)
      have hH_lb : c * P H ≤ ∫⁻ ω in H, M (N + 1) ω ∂P := by
        calc c * P H = ∫⁻ _ω in H, c ∂P := (setLIntegral_const H c).symm
          _ ≤ ∫⁻ ω in H, M (N + 1) ω ∂P := setLIntegral_mono' hH_meas fun _ hω => hω.2
      have hPU : P (U (N + 1)) = P (U N) + P H := by
        rw [hU_succ_eq, measure_union hUH_disj hH_meas]
      calc c * P (U (N + 1)) + ∫⁻ ω in S (N + 1), M (N + 1) ω ∂P
          = c * P (U N) + (c * P H + ∫⁻ ω in S (N + 1), M (N + 1) ω ∂P) := by
            rw [hPU, mul_add, add_assoc]
        _ ≤ c * P (U N) + (∫⁻ ω in H, M (N + 1) ω ∂P + ∫⁻ ω in S (N + 1), M (N + 1) ω ∂P) :=
            add_le_add_left (add_le_add_right hH_lb _) _
        _ ≤ c * P (U N) + ∫⁻ ω in S N, M N ω ∂P := add_le_add_left hsup_step _
        _ ≤ 1 := ih
  have hU_mono : Monotone U := by
    intro m n hmn ω hω
    simp only [U, mem_iUnion, Finset.mem_Icc] at hω ⊢
    rcases hω with ⟨k, ⟨hk1, hk2⟩, hE⟩
    exact ⟨k, ⟨hk1, le_trans hk2 hmn⟩, hE⟩
  have hUnion_eq : { ω | ∃ s : ℕ, 0 < s ∧ c ≤ M s ω } = ⋃ N : ℕ, U N := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, U, Finset.mem_Icc, E]
    constructor
    · rintro ⟨s, hs, hM⟩; exact ⟨s, s, ⟨hs, le_rfl⟩, hM⟩
    · rintro ⟨_, s, ⟨hs, _⟩, hM⟩; exact ⟨s, hs, hM⟩
  rw [hUnion_eq, hU_mono.measure_iUnion]
  refine iSup_le fun N => ?_
  have hle1 : c * P (U N) ≤ 1 := le_trans le_self_add (hind N)
  have hmul := mul_le_mul_left' hle1 c⁻¹
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' hc_ne_top, one_mul, mul_one] at hmul

-- Theorem 6: Universal anytime upper-tail concentration for D_inf(ν_hat_s, mean ν).

theorem theorem6_anytime_upper_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ₀ : ℝ} (hκ : 1 < κ₀) {ν : Measure ℝ}
    (hν : InKurtosisClass κ₀ ν) {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ r, Measurable (X r))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ r, P.map (X r) = ν)
    {x : ℝ} (hx : 0 < x) :
    P { ω | ∃ s : ℕ, 0 < s ∧
        ENNReal.ofReal (x + 3 * Real.log ((s : ℝ) + 1) + 1) ≤
          (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape X s ω) (mean ν) } ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  let Z : ℕ → Ω → ℝ := fun r ω => (X r ω - mean ν) / std ν
  have hZ_meas : ∀ r, Measurable (Z r) := fun r => (hX_meas r |>.sub measurable_const).div_const _
  have hσ_pos : 0 < std ν := Real.sqrt_pos.mpr hν.2.2.1
  -- Step 2 connection: event inclusion into { ∃ s > 0, exp x ≤ Mbar s }.
  have hsub : { ω | ∃ s : ℕ, 0 < s ∧
      ENNReal.ofReal (x + 3 * Real.log ((s : ℝ) + 1) + 1) ≤
        (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape X s ω) (mean ν) } ⊆
      { ω | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (Real.exp x) ≤ Mbar κ₀ Z s ω } := by
    intro ω ⟨s, hs, hge⟩
    refine ⟨s, hs, ?_⟩
    haveI : IsProbabilityMeasure (empiricalTape X s ω) :=
      isProbabilityMeasure_empiricalTape X hs ω
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hlog_emp : Integrable (fun y : ℝ => Real.log (1 + y ^ 4)) (empiricalTape X s ω) :=
      integrable_empiricalMeasure _ _
    have hD_le_slice : D_inf κ₀ (empiricalTape X s ω) (mean ν) ≤
        D_slice κ₀ (empiricalTape X s ω) (mean ν) (std ν) := by
      rw [D_inf_eq_iInf_D_slice hκ]
      exact iInf₂_le_of_le (mean ν) le_rfl (iInf₂_le (std ν) hσ_pos)
    have hs_slice : ENNReal.ofReal (x + 3 * Real.log ((s : ℝ) + 1) + 1) ≤
        (s : ℝ≥0∞) * D_slice κ₀ (empiricalTape X s ω) (mean ν) (std ν) :=
      le_trans hge (mul_le_mul_left' hD_le_slice _)
    rw [D_slice_eq_iSup_interior hκ hσ_pos hlog_emp] at hs_slice
    -- For every y < x, show ofReal (exp y) ≤ Mbar κ₀ Z s ω, then let y ↑ x.
    have hy_le : ∀ y : ℝ, y < x → ENNReal.ofReal (Real.exp y) ≤ Mbar κ₀ Z s ω := by
      intro y hy
      have hlt_lhs : ENNReal.ofReal (y + 3 * Real.log ((s : ℝ) + 1) + 1) <
          ENNReal.ofReal (x + 3 * Real.log ((s : ℝ) + 1) + 1) := by
        refine ENNReal.ofReal_lt_ofReal_iff ?_ |>.mpr (by linarith only [hy])
        have hlog_nn : 0 ≤ Real.log ((s : ℝ) + 1) := Real.log_nonneg (by linarith)
        linarith only [hx, hlog_nn]
      have hlt_sup : ENNReal.ofReal (y + 3 * Real.log ((s : ℝ) + 1) + 1) <
          ⨆ θ ∈ Theta κ₀, ⨆ τ ∈ Set.Ioo (0 : ℝ) 1,
            (s : ℝ≥0∞) * ENNReal.ofReal (∫ u, Real.log (W_loc κ₀ (mean ν) (std ν) u
              ((1 - τ) • θ + τ • theta0 κ₀)) ∂empiricalTape X s ω) := by
        calc ENNReal.ofReal (y + 3 * Real.log ((s : ℝ) + 1) + 1)
            < (s : ℝ≥0∞) * ⨆ θ ∈ Theta κ₀, ⨆ τ ∈ Set.Ioo (0 : ℝ) 1,
                ENNReal.ofReal (∫ u, Real.log (W_loc κ₀ (mean ν) (std ν) u
                  ((1 - τ) • θ + τ • theta0 κ₀)) ∂empiricalTape X s ω) := lt_of_lt_of_le hlt_lhs hs_slice
          _ = _ := by simp_rw [ENNReal.mul_iSup]
      rw [lt_iSup_iff] at hlt_sup; rcases hlt_sup with ⟨θ, hlt_sup⟩
      rw [lt_iSup_iff] at hlt_sup; rcases hlt_sup with ⟨hθ, hlt_sup⟩
      rw [lt_iSup_iff] at hlt_sup; rcases hlt_sup with ⟨τ, hlt_sup⟩
      rw [lt_iSup_iff] at hlt_sup; rcases hlt_sup with ⟨hτ, hlt_val⟩
      let θstar : Fin 3 → ℝ := (1 - τ) • θ + τ • theta0 κ₀
      have hθstar : θstar ∈ Theta κ₀ :=
        convex_Theta κ₀ hθ (theta0_mem_Theta hκ) (by linarith [hτ.2]) hτ.1.le (by ring)
      have hint_eq : ∫ u, Real.log (W_loc κ₀ (mean ν) (std ν) u θstar) ∂empiricalTape X s ω =
          (1 / (s : ℝ)) * ∑ r : Fin s, Real.log (W κ₀ (Z r.val ω) θstar) := by
        unfold empiricalTape
        rw [integral_empiricalMeasure]
        rfl
      have hs_mul_eq : (s : ℝ≥0∞) * ENNReal.ofReal
          (∫ u, Real.log (W_loc κ₀ (mean ν) (std ν) u θstar) ∂empiricalTape X s ω) =
          ENNReal.ofReal (∑ r : Fin s, Real.log (W κ₀ (Z r.val ω) θstar)) := by
        rw [hint_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg s)]
        congr 1; field_simp [hs_pos.ne']
      rw [hs_mul_eq] at hlt_val
      have hsum_gt : y + 3 * Real.log ((s : ℝ) + 1) + 1 <
          ∑ r : Fin s, Real.log (W κ₀ (Z r.val ω) θstar) := by
        by_contra hnot
        push_neg at hnot
        exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hnot) hlt_val
      have hW_pos : ∀ r : Fin s, 0 < W κ₀ (Z r.val ω) θstar := fun r =>
        lt_of_lt_of_le (half_pos hτ.1) (W_interior_lower_bound hκ hθ hτ.1 hτ.2 _)
      have hexp_sum : Real.exp (∑ r : Fin s, Real.log (W κ₀ (Z r.val ω) θstar)) =
          ∏ r : Fin s, W κ₀ (Z r.val ω) θstar := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun r _ => Real.exp_log (hW_pos r)
      have hexp_lhs : Real.exp (y + 3 * Real.log ((s : ℝ) + 1) + 1) =
          Real.exp y * (Real.exp 1 * ((s : ℝ) + 1) ^ 3) := by
        have h3 : Real.exp (3 * Real.log ((s : ℝ) + 1)) = ((s : ℝ) + 1) ^ 3 := by
          rw [show (3 : ℝ) * Real.log ((s : ℝ) + 1) = ((3 : ℕ) : ℝ) * Real.log ((s : ℝ) + 1) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by positivity)]
        rw [Real.exp_add, Real.exp_add, h3]; ring
      have hprod_ge : ENNReal.ofReal (Real.exp y) * ENNReal.ofReal (Real.exp 1 * ((s : ℝ) + 1) ^ 3) ≤
          ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val ω) θstar) := by
        have h1 : Real.exp y * (Real.exp 1 * ((s : ℝ) + 1) ^ 3) ≤
            ∏ r : Fin s, W κ₀ (Z r.val ω) θstar := by
          rw [← hexp_lhs, ← hexp_sum]; exact (Real.exp_lt_exp.mpr hsum_gt).le
        have h2 : ENNReal.ofReal (∏ r : Fin s, W κ₀ (Z r.val ω) θstar) =
            ∏ r : Fin s, ENNReal.ofReal (W κ₀ (Z r.val ω) θstar) :=
          ENNReal.ofReal_prod_of_nonneg fun r _ => (hW_pos r).le
        rw [← ENNReal.ofReal_mul (Real.exp_pos y).le, ← h2]
        exact ENNReal.ofReal_le_ofReal h1
      have hbk := blum_kalai_lower_bound hκ hs (fun r : Fin s => Z r.val ω) θstar hθstar
      have hcomb : ENNReal.ofReal (Real.exp 1 * ((s : ℝ) + 1) ^ 3) * ENNReal.ofReal (Real.exp y) ≤
          ENNReal.ofReal (Real.exp 1 * ((s : ℝ) + 1) ^ 3) * Mbar κ₀ Z s ω := by
        rw [mul_comm (ENNReal.ofReal (Real.exp 1 * ((s : ℝ) + 1) ^ 3))]
        exact le_trans hprod_ge hbk
      have hfac_pos : ENNReal.ofReal (Real.exp 1 * ((s : ℝ) + 1) ^ 3) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      exact (ENNReal.mul_le_mul_left hfac_pos ENNReal.ofReal_ne_top).mp hcomb
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (x - 1 / ((n : ℝ) + 1))))
        atTop (𝓝 (ENNReal.ofReal (Real.exp x))) := by
      have hsub_lim : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub h0
      exact (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp hsub_lim
    exact le_of_tendsto hlim (Eventually.of_forall fun n =>
      hy_le (x - 1 / ((n : ℝ) + 1)) (sub_lt_self x (by positivity)))
  calc P { ω | ∃ s : ℕ, 0 < s ∧
          ENNReal.ofReal (x + 3 * Real.log ((s : ℝ) + 1) + 1) ≤
            (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape X s ω) (mean ν) }
      ≤ P { ω | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (Real.exp x) ≤ Mbar κ₀ Z s ω } :=
        measure_mono hsub
    _ ≤ (ENNReal.ofReal (Real.exp x))⁻¹ :=
        ville_ennreal (tapeFiltration_mono Z) (tapeFiltration_le hZ_meas)
          (fun s => measurable_Mbar_filtration hκ Z s)
          (Mbar_zero hκ Z)
          (fun s A hA => Mbar_supermartingale hκ hν hX_meas hX_indep hX_law s hA)
          (ENNReal.ofReal_pos.mpr (Real.exp_pos x)) ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp (-x)) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos x), Real.exp_neg]

-- ============================================================
-- Section 7: Exponential Lower-Tail Concentration (Theorem 7)
-- ============================================================

-- Universal Hoeffding lower-tail bound for bounded i.i.d. functions.

lemma hoeffding_lower_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ r, Measurable (X r))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ r, P.map (X r) = ν)
    {h : ℝ → ℝ} (hh_meas : Measurable h) {a b : ℝ} (hab : a < b)
    (hh_bdd : ∀ x, h x ∈ Icc a b)
    {μ_lb δ : ℝ} (hμ : μ_lb ≤ ∫ x, h x ∂ν) (hδ : 0 < δ) {s : ℕ} (hs : 0 < s) :
    P { ω | (1 / (s : ℝ)) * ∑ r : Fin s, h (X r.val ω) ≤ μ_lb - δ } ≤
      ENNReal.ofReal (Real.exp (-2 * (s : ℝ) * δ ^ 2 / (b - a) ^ 2)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let m0 : ℝ := ∫ x, h x ∂ν
  let Y : ℕ → Ω → ℝ := fun r ω => -(h (X r ω) - m0)
  have hY_indep : iIndepFun Y P :=
    hX_indep.comp (fun _ x => -(h x - m0)) (fun _ => (hh_meas.sub measurable_const).neg)
  let c_sg : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have hY_sg : ∀ r ∈ Finset.range s, HasSubgaussianMGF (Y r) c_sg P := by
    intro r _
    have hint_eq : ∫ ω, h (X r ω) ∂P = m0 := by
      have h1 := integral_map (μ := P) (hX_meas r).aemeasurable hh_meas.aestronglyMeasurable
      rw [hX_law r] at h1
      exact h1.symm
    have hsg_pos : HasSubgaussianMGF (fun ω => h (X r ω) - ∫ ω', h (X r ω') ∂P) c_sg P :=
      hasSubgaussianMGF_of_mem_Icc (hh_meas.comp (hX_meas r)).aemeasurable
        (ae_of_all _ fun ω => hh_bdd (X r ω))
    have hsg_neg := hsg_pos.neg
    have hfun_eq : Y r = -(fun ω => h (X r ω) - ∫ ω', h (X r ω') ∂P) := by
      ext ω; simp only [Y, Pi.neg_apply, hint_eq]
    rwa [hfun_eq]
  have hsub : { ω | (1 / (s : ℝ)) * ∑ r : Fin s, h (X r.val ω) ≤ μ_lb - δ } ⊆
      { ω | (s : ℝ) * δ ≤ ∑ r ∈ Finset.range s, Y r ω } := by
    intro ω hω
    simp only [mem_setOf_eq] at hω ⊢
    have hsum_eq : ∑ r ∈ Finset.range s, Y r ω =
        (s : ℝ) * m0 - ∑ r : Fin s, h (X r.val ω) := by
      have hfin : ∑ r ∈ Finset.range s, h (X r ω) = ∑ r : Fin s, h (X r.val ω) :=
        (Fin.sum_univ_eq_sum_range (fun r => h (X r ω)) s).symm
      simp only [Y, neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, hfin]
    rw [hsum_eq]
    have hmul : ∑ r : Fin s, h (X r.val ω) ≤ (s : ℝ) * (μ_lb - δ) := by
      have h1 := mul_le_mul_of_nonneg_left hω hs_pos.le
      have h2 : (s : ℝ) * ((1 / (s : ℝ)) * ∑ r : Fin s, h (X r.val ω)) =
          ∑ r : Fin s, h (X r.val ω) := by field_simp [hs_pos.ne']
      rwa [h2] at h1
    nlinarith only [hmul, hμ, hs_pos]
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_sg
    (ε := (s : ℝ) * δ) (mul_nonneg hs_pos.le hδ.le)
  have hsum_c : ((∑ _r ∈ Finset.range s, c_sg : ℝ≥0) : ℝ) = (s : ℝ) * ((b - a) / 2) ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    simp only [c_sg, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm,
      Real.norm_eq_abs, abs_of_pos hba_pos]
  have hexp_eq : -((s : ℝ) * δ) ^ 2 / (2 * ((∑ _r ∈ Finset.range s, c_sg : ℝ≥0) : ℝ)) =
      -2 * (s : ℝ) * δ ^ 2 / (b - a) ^ 2 := by
    rw [hsum_c]
    field_simp [hs_pos.ne', hba_pos.ne']
  rw [hexp_eq] at hhoeff
  calc P { ω | (1 / (s : ℝ)) * ∑ r : Fin s, h (X r.val ω) ≤ μ_lb - δ }
      ≤ P { ω | (s : ℝ) * δ ≤ ∑ r ∈ Finset.range s, Y r ω } := measure_mono hsub
    _ = ENNReal.ofReal (P.real { ω | (s : ℝ) * δ ≤ ∑ r ∈ Finset.range s, Y r ω }) := by
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    _ ≤ ENNReal.ofReal (Real.exp (-2 * (s : ℝ) * δ ^ 2 / (b - a) ^ 2)) :=
        ENNReal.ofReal_le_ofReal hhoeff

-- Dual lower bounds on empirical measures for interior points and theta0.

lemma D_slice_empirical_ge_interior {κ₀ μ σ : ℝ} (hκ : 1 < κ₀) (hσ : 0 < σ)
    {s : ℕ} (hs : 0 < s) (x : Fin s → ℝ)
    {θ : Fin 3 → ℝ} (hθ : θ ∈ Theta κ₀) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ENNReal.ofReal ((1 / (s : ℝ)) * ∑ r : Fin s,
        Real.log (W_loc κ₀ μ σ (x r) ((1 - τ) • θ + τ • theta0 κ₀))) ≤
      D_slice κ₀ (empiricalMeasure x) μ σ := by
  haveI : IsProbabilityMeasure (empiricalMeasure x) := isProbabilityMeasure_empiricalMeasure hs x
  rw [D_slice_eq_iSup_interior hκ hσ (integrable_empiricalMeasure x _)]
  rw [← integral_empiricalMeasure x (fun y => Real.log (W_loc κ₀ μ σ y ((1 - τ) • θ + τ • theta0 κ₀)))]
  exact le_iSup₂_of_le θ hθ (le_iSup₂_of_le τ ⟨hτ0, hτ1⟩ le_rfl)

lemma D_slice_empirical_ge_theta0 {κ₀ μ σ : ℝ} (hκ : 1 < κ₀) (hσ : 0 < σ)
    {s : ℕ} (hs : 0 < s) (x : Fin s → ℝ) :
    ENNReal.ofReal ((1 / (s : ℝ)) * ∑ r : Fin s, Real.log (W_loc κ₀ μ σ (x r) (theta0 κ₀))) ≤
      D_slice κ₀ (empiricalMeasure x) μ σ := by
  have hcomb : (1 - (1 / 2 : ℝ)) • theta0 κ₀ + (1 / 2 : ℝ) • theta0 κ₀ = theta0 κ₀ := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h := D_slice_empirical_ge_interior (μ := μ) hκ hσ hs x (theta0_mem_Theta hκ)
    (τ := 1 / 2) (by norm_num) (by norm_num)
  rwa [hcomb] at h

-- Indicator-fraction lower bound for the empirical dual objective at theta0.

lemma avg_log_W_theta0_ge_of_set {κ₀ μ' σ' d q_lb : ℝ} (hκ : 1 < κ₀) (hd : 0 < d)
    {s : ℕ} (hs : 0 < s) (x : Fin s → ℝ) {S : Set ℝ}
    (h_frac : q_lb ≤ (1 / (s : ℝ)) * ∑ r : Fin s, S.indicator (fun _ => (1 : ℝ)) (x r))
    (h_far : ∀ y ∈ S, d ≤ |(y - μ') / σ'|) :
    q_lb * Real.log (1 / 2 + d ^ 4 / (2 * κ₀)) - (1 - q_lb) * Real.log 2 ≤
      (1 / (s : ℝ)) * ∑ r : Fin s, Real.log (W_loc κ₀ μ' σ' (x r) (theta0 κ₀)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hκ_pos : 0 < κ₀ := by linarith
  let a : ℝ := Real.log (1 / 2 + d ^ 4 / (2 * κ₀))
  have ha_gt : -Real.log 2 < a := by
    have h1 : (1 / 2 : ℝ) < 1 / 2 + d ^ 4 / (2 * κ₀) := by
      have : 0 < d ^ 4 / (2 * κ₀) := by positivity
      linarith
    have h2 := Real.log_lt_log (by norm_num) h1
    rwa [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h2
  have hpt : ∀ r : Fin s,
      (a + Real.log 2) * S.indicator (fun _ => (1 : ℝ)) (x r) - Real.log 2 ≤
        Real.log (W_loc κ₀ μ' σ' (x r) (theta0 κ₀)) := by
    intro r
    have hW_eq : W_loc κ₀ μ' σ' (x r) (theta0 κ₀) =
        1 / 2 + ((x r - μ') / σ') ^ 4 / (2 * κ₀) := by
      unfold W_loc
      exact (W_theta0_ge_half hκ ((x r - μ') / σ')).symm
    rw [hW_eq]
    by_cases hr : x r ∈ S
    · simp only [indicator_of_mem hr, mul_one, add_sub_cancel_right]
      have habs : d ≤ |(x r - μ') / σ'| := h_far (x r) hr
      have hpow4 : d ^ 4 ≤ ((x r - μ') / σ') ^ 4 := by
        have h1 : d ^ 4 ≤ |(x r - μ') / σ'| ^ 4 := pow_le_pow_left₀ hd.le habs 4
        have h2 : |(x r - μ') / σ'| ^ 4 = ((x r - μ') / σ') ^ 4 := by
          have hsq : |(x r - μ') / σ'| ^ 2 = ((x r - μ') / σ') ^ 2 := sq_abs _
          calc |(x r - μ') / σ'| ^ 4 = (|(x r - μ') / σ'| ^ 2) ^ 2 := by ring
            _ = (((x r - μ') / σ') ^ 2) ^ 2 := by rw [hsq]
            _ = ((x r - μ') / σ') ^ 4 := by ring
        rwa [h2] at h1
      refine Real.log_le_log (by positivity) ?_
      have : d ^ 4 / (2 * κ₀) ≤ ((x r - μ') / σ') ^ 4 / (2 * κ₀) :=
        div_le_div_of_nonneg_right hpow4 (by positivity)
      linarith
    · simp only [indicator_of_notMem hr, mul_zero, zero_sub]
      have hge_half : (1 / 2 : ℝ) ≤ 1 / 2 + ((x r - μ') / σ') ^ 4 / (2 * κ₀) := by
        have : 0 ≤ ((x r - μ') / σ') ^ 4 / (2 * κ₀) := by positivity
        linarith
      have hlog := Real.log_le_log (by norm_num) hge_half
      rwa [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hlog
  have hsum : (a + Real.log 2) * ((1 / (s : ℝ)) * ∑ r : Fin s, S.indicator (fun _ => (1 : ℝ)) (x r)) -
      Real.log 2 ≤ (1 / (s : ℝ)) * ∑ r : Fin s, Real.log (W_loc κ₀ μ' σ' (x r) (theta0 κ₀)) := by
    have h1 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))
    have h3 : (1 / (s : ℝ)) * ((a + Real.log 2) * ∑ r : Fin s, S.indicator (fun _ => (1 : ℝ)) (x r) -
        (s : ℝ) * Real.log 2) =
        (a + Real.log 2) * ((1 / (s : ℝ)) * ∑ r : Fin s, S.indicator (fun _ => (1 : ℝ)) (x r)) -
        Real.log 2 := by field_simp [hs_pos.ne']
    rwa [h3] at h2
  have hmono : q_lb * a - (1 - q_lb) * Real.log 2 ≤
      (a + Real.log 2) * ((1 / (s : ℝ)) * ∑ r : Fin s, S.indicator (fun _ => (1 : ℝ)) (x r)) -
      Real.log 2 := by
    have hpos : 0 < a + Real.log 2 := by linarith
    nlinarith only [hpos, h_frac]
  exact le_trans hmono hsum

-- Helper: fourth power of iterated square root.

lemma sqrt_sqrt_pow_four {A : ℝ} (hA : 0 ≤ A) :
    (Real.sqrt (Real.sqrt A)) ^ 4 = A := by
  have h1 : (Real.sqrt (Real.sqrt A)) ^ 2 = Real.sqrt A := Real.sq_sqrt (Real.sqrt_nonneg A)
  calc (Real.sqrt (Real.sqrt A)) ^ 4 = ((Real.sqrt (Real.sqrt A)) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt A) ^ 2 := by rw [h1]
    _ = A := Real.sq_sqrt hA

-- Helper: existence of R > 0 with ν.real (Icc (-R) R) ≥ 1 - δ / 2.

lemma exists_compact_mass_ge {ν : Measure ℝ} [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ 1 - δ / 2 ≤ ∫ x, (Icc (-R) R).indicator (fun _ => (1 : ℝ)) x ∂ν := by
  have hunion : (⋃ n : ℕ, Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
    rcases exists_nat_ge |x| with ⟨n, hn⟩
    refine ⟨n, ?_, ?_⟩
    · have h1 := neg_abs_le x
      have h2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      linarith
    · have h1 := le_abs_self x
      have h2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      linarith
  have hmono : Monotone (fun n : ℕ => Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) := by
    intro m n hmn
    refine Icc_subset_Icc ?_ ?_
    · exact neg_le_neg (by exact_mod_cast Nat.add_le_add_right hmn 1)
    · exact by exact_mod_cast Nat.add_le_add_right hmn 1
  have hsup : (⨆ n : ℕ, ν (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ))) = 1 := by
    rw [← hmono.measure_iUnion, hunion, measure_univ]
  have hlt : ENNReal.ofReal (1 - δ / 2) <
      ⨆ n : ℕ, ν (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) := by
    rw [hsup, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  rw [lt_iSup_iff] at hlt
  rcases hlt with ⟨n, hn⟩
  refine ⟨((n + 1 : ℕ) : ℝ), by positivity, ?_⟩
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have h1 := ENNReal.toReal_le_toReal (a := ENNReal.ofReal (1 - δ / 2))
    (b := ν (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)))
    ENNReal.ofReal_ne_top (measure_ne_top ν _) |>.mpr hn.le
  by_cases hnonneg : 0 ≤ 1 - δ / 2
  · rwa [ENNReal.toReal_ofReal hnonneg] at h1
  · linarith [ENNReal.toReal_nonneg (a := ν (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)))]

-- Helper: Regime I local bounded measurable lower envelope on a neighborhood U_k of (μ₀, σ₀).

lemma regimeI_local_envelope {κ₀ : ℝ} (hκ : 1 < κ₀) {ν : Measure ℝ} (hν : InKurtosisClass κ₀ ν)
    {m D ε' τ σ_min μ₀ σ₀ : ℝ} (hD_pos : 0 < D) (hε' : 0 < ε') (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    (hlogτ : -ε' / 8 ≤ Real.log (1 - τ)) (hσmin : 0 < σ_min)
    (hD_eq : D_inf κ₀ ν m = ENNReal.ofReal D)
    (hμ₀ : m ≤ μ₀) (hσ₀ : σ_min ≤ σ₀) :
    ∃ (θtilde : Fin 3 → ℝ) (B : ℝ) (U : Set (ℝ × ℝ)) (h : ℝ → ℝ),
      (∃ θ ∈ Theta κ₀, θtilde = (1 - τ) • θ + τ • theta0 κ₀) ∧
      IsOpen U ∧ (μ₀, σ₀) ∈ U ∧
      Real.log (τ / 2) < B ∧
      Measurable h ∧
      (∀ x, h x ∈ Icc (Real.log (τ / 2)) B) ∧
      D - ε' / 2 ≤ ∫ x, h x ∂ν ∧
      ∀ p ∈ U, ∀ x : ℝ, h x ≤ Real.log (W_loc κ₀ p.1 p.2 x θtilde) := by
  haveI : IsProbabilityMeasure ν := hν.1
  have hlog_ν : Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν :=
    integrable_log_one_add_pow_four_of_pow_four hν.2.1
  have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le hσmin hσ₀
  have hτ1' : τ < 1 := by linarith
  -- Step 1: pick dual maximizer θ* at (μ₀, σ₀) and mix with theta0.
  rcases theorem3_strong_duality hκ hσ₀_pos hlog_ν (μ := μ₀) with
    ⟨θstar, hθstar, hpos_ae, hint_star, _, hD_slice_eq, _, _, _⟩
  have hD_le_slice : ENNReal.ofReal D ≤ D_slice κ₀ ν μ₀ σ₀ := by
    rw [← hD_eq, D_inf_eq_iInf_D_slice hκ]
    exact iInf₂_le_of_le μ₀ hμ₀ (iInf₂_le σ₀ hσ₀_pos)
  rw [hD_slice_eq] at hD_le_slice
  have hD_le_int : D ≤ ∫ x, Real.log (W_loc κ₀ μ₀ σ₀ x θstar) ∂ν := by
    by_contra hlt
    push_neg at hlt
    exact not_lt_of_ge hD_le_slice ((ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr hlt)
  let θtilde : Fin 3 → ℝ := (1 - τ) • θstar + τ • theta0 κ₀
  have hint_tilde : Integrable (fun x => Real.log (W_loc κ₀ μ₀ σ₀ x θtilde)) ν :=
    integrable_log_W_loc_interior hκ hσ₀_pos hlog_ν hθstar hτ0 hτ1'
  have hW_lb : ∀ (μ' σ' x : ℝ), τ / 2 ≤ W_loc κ₀ μ' σ' x θtilde := fun μ' σ' x =>
    W_interior_lower_bound hκ hθstar hτ0 hτ1' ((x - μ') / σ')
  have hlogW_lb : ∀ (μ' σ' x : ℝ), Real.log (τ / 2) ≤ Real.log (W_loc κ₀ μ' σ' x θtilde) :=
    fun μ' σ' x => Real.log_le_log (half_pos hτ0) (hW_lb μ' σ' x)
  have hpt_mix : ∀ᵐ x ∂ν, Real.log (1 - τ) + Real.log (W_loc κ₀ μ₀ σ₀ x θstar) ≤
      Real.log (W_loc κ₀ μ₀ σ₀ x θtilde) := by
    filter_upwards [hpos_ae] with x hx
    have h1 : (1 - τ) * W_loc κ₀ μ₀ σ₀ x θstar ≤ W_loc κ₀ μ₀ σ₀ x θtilde := by
      unfold W_loc
      rw [W_affine_comb κ₀ ((x - μ₀) / σ₀) θstar (theta0 κ₀) (1 - τ) τ (by ring)]
      have h2 : 0 ≤ τ * W κ₀ ((x - μ₀) / σ₀) (theta0 κ₀) :=
        mul_nonneg hτ0.le ((theta0_mem_Theta hκ).2 _)
      linarith
    have h2 := Real.log_le_log (mul_pos (by linarith) hx) h1
    rwa [Real.log_mul (by linarith) hx.ne'] at h2
  have hint_mix_ge : D - ε' / 8 ≤ ∫ x, Real.log (W_loc κ₀ μ₀ σ₀ x θtilde) ∂ν := by
    have h_int_lhs : Integrable (fun x => Real.log (1 - τ) + Real.log (W_loc κ₀ μ₀ σ₀ x θstar)) ν :=
      (integrable_const _).add hint_star
    have h1 := integral_mono_ae h_int_lhs hint_tilde hpt_mix
    rw [integral_add (integrable_const _) hint_star, integral_const] at h1
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h1
    linarith
  -- Step 2: Truncate above at B > log(τ / 2) via Dominated Convergence.
  let Bseq : ℕ → ℝ := fun n => Real.log (τ / 2) + (n : ℝ) + 1
  have htrunc_lim : Tendsto (fun n : ℕ => ∫ x, min (Real.log (W_loc κ₀ μ₀ σ₀ x θtilde)) (Bseq n) ∂ν)
      atTop (nhds (∫ x, Real.log (W_loc κ₀ μ₀ σ₀ x θtilde) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => |Real.log (W_loc κ₀ μ₀ σ₀ x θtilde)| + |Real.log (τ / 2)|)
      (fun n => (hint_tilde.aestronglyMeasurable.inf aestronglyMeasurable_const))
      (hint_tilde.abs.add (integrable_const _))
      (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, abs_le]
      have hlo : Real.log (τ / 2) ≤ min (Real.log (W_loc κ₀ μ₀ σ₀ x θtilde)) (Bseq n) :=
        le_min (hlogW_lb μ₀ σ₀ x) (by simp only [Bseq]; linarith [Nat.cast_nonneg (α := ℝ) n])
      have hhi : min (Real.log (W_loc κ₀ μ₀ σ₀ x θtilde)) (Bseq n) ≤
          Real.log (W_loc κ₀ μ₀ σ₀ x θtilde) := min_le_left _ _
      constructor
      · linarith [neg_abs_le (Real.log (τ / 2)), abs_nonneg (Real.log (W_loc κ₀ μ₀ σ₀ x θtilde))]
      · linarith [le_abs_self (Real.log (W_loc κ₀ μ₀ σ₀ x θtilde)), abs_nonneg (Real.log (τ / 2))]
    · refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (Real.log (W_loc κ₀ μ₀ σ₀ x θtilde) - Real.log (τ / 2))) ?_
      intro n hn
      have hle : Real.log (W_loc κ₀ μ₀ σ₀ x θtilde) ≤ Bseq n := by
        have hc : Real.log (W_loc κ₀ μ₀ σ₀ x θtilde) - Real.log (τ / 2) ≤ (n : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
        simp only [Bseq]; linarith
      exact min_eq_left hle
  have hev_B : ∀ᶠ n : ℕ in atTop,
      D - ε' / 4 < ∫ x, min (Real.log (W_loc κ₀ μ₀ σ₀ x θtilde)) (Bseq n) ∂ν :=
    htrunc_lim.eventually (Ioi_mem_nhds (by linarith))
  rcases hev_B.exists with ⟨nB, hnB⟩
  let B : ℝ := Bseq nB
  have hB_gt : Real.log (τ / 2) < B := by
    simp only [B, Bseq]; linarith [Nat.cast_nonneg (α := ℝ) nB]
  -- Step 3: Local infimum h_k over rational points in U_k and Dominated Convergence as k → ∞.
  let U : ℕ → Set (ℝ × ℝ) := fun k =>
    Ioo (μ₀ - 1 / ((k : ℝ) + 1)) (μ₀ + 1 / ((k : ℝ) + 1)) ×ˢ
    Ioo (max (σ_min / 2) (σ₀ - 1 / ((k : ℝ) + 1))) (σ₀ + 1 / ((k : ℝ) + 1))
  have hU_open : ∀ k, IsOpen (U k) := fun k => isOpen_Ioo.prod isOpen_Ioo
  have hU_mem : ∀ k, (μ₀, σ₀) ∈ U k := fun k => by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    refine ⟨⟨by linarith, by linarith⟩, ⟨max_lt (by linarith) (by linarith), by linarith⟩⟩
  let Q : ℕ → Set (ℚ × ℚ) := fun k => { q : ℚ × ℚ | ((q.1 : ℝ), (q.2 : ℝ)) ∈ U k }
  have hQ_ne : ∀ k, (Q k).Nonempty := fun k => by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    rcases exists_rat_btwn (lt_add_of_pos_right μ₀ hpos) with ⟨q1, hq1a, hq1b⟩
    rcases exists_rat_btwn (lt_add_of_pos_right σ₀ hpos) with ⟨q2, hq2a, hq2b⟩
    exact ⟨(q1, q2), ⟨by linarith, hq1b⟩, ⟨lt_of_lt_of_le (max_lt (by linarith) (by linarith)) hq2a.le, hq2b⟩⟩
  let f : ℝ × ℝ → ℝ → ℝ := fun p x => min (Real.log (W_loc κ₀ p.1 p.2 x θtilde)) B
  have hf_cont : ∀ x : ℝ, ContinuousOn (fun p : ℝ × ℝ => f p x) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    intro x
    refine ContinuousOn.inf ?_ continuousOn_const
    refine ContinuousOn.log ?_ ?_
    · unfold W_loc W
      have hp1 : ContinuousOn (fun p : ℝ × ℝ => p.1) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
        continuous_fst.continuousOn
      have hp2 : ContinuousOn (fun p : ℝ × ℝ => p.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
        continuous_snd.continuousOn
      have hdiv : ContinuousOn (fun p : ℝ × ℝ => (x - p.1) / p.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
        (continuousOn_const.sub hp1).div hp2 fun p hp => hp.2.ne'
      exact ((continuousOn_const.add (continuousOn_const.mul hdiv)).add
        (continuousOn_const.mul ((hdiv.pow 2).sub continuousOn_const))).add
        (continuousOn_const.mul ((hdiv.pow 4).sub continuousOn_const))
    · intro p _
      exact (lt_of_lt_of_le (half_pos hτ0) (hW_lb p.1 p.2 x)).ne'
  have hf_bdd : ∀ p x, f p x ∈ Icc (Real.log (τ / 2)) B := fun p x =>
    ⟨le_min (hlogW_lb p.1 p.2 x) hB_gt.le, min_le_right _ _⟩
  let hseq : ℕ → ℝ → ℝ := fun k x => ⨅ q : Q k, f ((q.1.1 : ℝ), (q.1.2 : ℝ)) x
  have hh_bdd : ∀ k x, hseq k x ∈ Icc (Real.log (τ / 2)) B := by
    intro k x
    haveI : Nonempty (Q k) := (hQ_ne k).to_subtype
    have hbdd : BddBelow (range fun q : Q k => f ((q.1.1 : ℝ), (q.1.2 : ℝ)) x) :=
      ⟨Real.log (τ / 2), fun _ ⟨q, hq⟩ => hq ▸ (hf_bdd _ x).1⟩
    refine ⟨le_ciInf fun q => (hf_bdd _ x).1, ?_⟩
    exact le_trans (ciInf_le hbdd (Classical.arbitrary (Q k))) (hf_bdd _ x).2
  have hh_meas : ∀ k, Measurable (hseq k) := by
    intro k
    refine Measurable.iInf fun q => ?_
    refine (Real.measurable_log.comp ?_).min measurable_const
    unfold W_loc W; fun_prop
  have hh_le_U : ∀ k, ∀ p ∈ U k, ∀ x : ℝ, hseq k x ≤ f p x := by
    intro k p hp x
    haveI : Nonempty (Q k) := (hQ_ne k).to_subtype
    have hbdd : BddBelow (range fun q : Q k => f ((q.1.1 : ℝ), (q.1.2 : ℝ)) x) :=
      ⟨Real.log (τ / 2), fun _ ⟨q, hq⟩ => hq ▸ (hf_bdd _ x).1⟩
    have hp_pos : 0 < p.2 := lt_of_le_of_lt (le_max_left _ _) hp.2.1 |> lt_trans (half_pos hσmin)
    have hcont_at : ContinuousAt (fun q : ℝ × ℝ => f q x) p :=
      (hf_cont x p ⟨mem_univ _, hp_pos⟩).continuousAt
        ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, hp_pos⟩)
    -- Approximate p by a sequence of rational pairs inside U k.
    have hex_q : ∀ n : ℕ, ∃ q : Q k,
        |((q.1.1 : ℝ) - p.1)| < 1 / ((n : ℝ) + 1) ∧ |((q.1.2 : ℝ) - p.2)| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hopen_ball : IsOpen (U k ∩ (Ioo (p.1 - 1 / ((n : ℝ) + 1)) (p.1 + 1 / ((n : ℝ) + 1)) ×ˢ
          Ioo (p.2 - 1 / ((n : ℝ) + 1)) (p.2 + 1 / ((n : ℝ) + 1)))) :=
        (hU_open k).inter (isOpen_Ioo.prod isOpen_Ioo)
      have hmem_p : p ∈ U k ∩ (Ioo (p.1 - 1 / ((n : ℝ) + 1)) (p.1 + 1 / ((n : ℝ) + 1)) ×ˢ
          Ioo (p.2 - 1 / ((n : ℝ) + 1)) (p.2 + 1 / ((n : ℝ) + 1))) := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨hp, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rw [Metric.isOpen_iff] at hopen_ball
      rcases hopen_ball p hmem_p with ⟨r, hr, hball⟩
      rcases exists_rat_btwn (lt_add_of_pos_right p.1 (half_pos hr)) with ⟨q1, hq1a, hq1b⟩
      rcases exists_rat_btwn (lt_add_of_pos_right p.2 (half_pos hr)) with ⟨q2, hq2a, hq2b⟩
      have hdist : dist ((q1 : ℝ), (q2 : ℝ)) p < r := by
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have hq_in := hball hdist
      refine ⟨⟨(q1, q2), hq_in.1⟩, ?_, ?_⟩
      · rw [abs_lt]; exact ⟨by linarith [hq_in.2.1.1], by linarith [hq_in.2.1.2]⟩
      · rw [abs_lt]; exact ⟨by linarith [hq_in.2.2.1], by linarith [hq_in.2.2.2]⟩
    choose qn hqn1 hqn2 using hex_q
    have hlim_q : Tendsto (fun n => (((qn n).1.1 : ℝ), ((qn n).1.2 : ℝ))) atTop (nhds p) := by
      rw [Metric.tendsto_atTop]
      intro ε0 hε0
      rcases exists_nat_one_div_lt hε0 with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      have hinv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact ⟨lt_trans (lt_of_lt_of_le (hqn1 n) hinv) hN, lt_trans (lt_of_lt_of_le (hqn2 n) hinv) hN⟩
    have hlim_f := hcont_at.tendsto.comp hlim_q
    exact ge_of_tendsto hlim_f (Eventually.of_forall fun n => ciInf_le hbdd (qn n))
  have hh_tendsto : ∀ x : ℝ, Tendsto (fun k => hseq k x) atTop (nhds (f (μ₀, σ₀) x)) := by
    intro x
    have hcont_at : ContinuousAt (fun q : ℝ × ℝ => f q x) (μ₀, σ₀) :=
      (hf_cont x (μ₀, σ₀) ⟨mem_univ _, hσ₀_pos⟩).continuousAt
        ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, hσ₀_pos⟩)
    rw [Metric.tendsto_atTop]
    intro η hη
    rcases Metric.continuousAt_iff.mp hcont_at (η / 2) (half_pos hη) with ⟨r, hr, hball⟩
    rcases exists_nat_one_div_lt hr with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    haveI : Nonempty (Q k) := (hQ_ne k).to_subtype
    have hhi : hseq k x ≤ f (μ₀, σ₀) x := hh_le_U k (μ₀, σ₀) (hU_mem k) x
    have hlo : f (μ₀, σ₀) x - η < hseq k x := by
      have hinv : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      have hle_half : f (μ₀, σ₀) x - η / 2 ≤ hseq k x := by
        exact le_ciInf fun q => by
          have hqU : ((q.1.1 : ℝ), (q.1.2 : ℝ)) ∈ U k := q.2
          have hdist : dist ((q.1.1 : ℝ), (q.1.2 : ℝ)) (μ₀, σ₀) < r := by
            rw [Prod.dist_eq, max_lt_iff]
            constructor
            · rw [Real.dist_eq, abs_lt]
              have h1 : (q.1.1 : ℝ) - μ₀ < 1 / ((k : ℝ) + 1) := by linarith [hqU.1.2]
              have h2 : -(1 / ((k : ℝ) + 1)) < (q.1.1 : ℝ) - μ₀ := by linarith [hqU.1.1]
              exact ⟨by linarith, by linarith⟩
            · rw [Real.dist_eq, abs_lt]
              have h1 : (q.1.2 : ℝ) - σ₀ < 1 / ((k : ℝ) + 1) := by linarith [hqU.2.2]
              have h2 : -(1 / ((k : ℝ) + 1)) < (q.1.2 : ℝ) - σ₀ := by
                have := lt_of_le_of_lt (le_max_right _ _) hqU.2.1; linarith
              exact ⟨by linarith, by linarith⟩
          have hd := hball hdist
          rw [Real.dist_eq, abs_lt] at hd
          linarith
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hint_lim : Tendsto (fun k => ∫ x, hseq k x ∂ν) atTop (nhds (∫ x, f (μ₀, σ₀) x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => max |Real.log (τ / 2)| |B|)
      (fun k => (hh_meas k).aestronglyMeasurable)
      (integrable_const _)
      (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ hh_tendsto)
    rw [Real.norm_eq_abs, abs_le]
    have hb := hh_bdd k x
    constructor
    · linarith [neg_abs_le (Real.log (τ / 2)), le_max_left |Real.log (τ / 2)| |B|, hb.1]
    · linarith [le_abs_self B, le_max_right |Real.log (τ / 2)| |B|, hb.2]
  have hev_k : ∀ᶠ k : ℕ in atTop, D - ε' / 2 < ∫ x, hseq k x ∂ν :=
    hint_lim.eventually (Ioi_mem_nhds (by linarith))
  rcases hev_k.exists with ⟨k0, hk0⟩
  refine ⟨θtilde, B, U k0, hseq k0, ⟨θstar, hθstar, rfl⟩, hU_open k0, hU_mem k0, hB_gt,
    hh_meas k0, hh_bdd k0, hk0.le, fun p hp x => le_trans (hh_le_U k0 p hp x) (min_le_left _ _)⟩

-- Helper: Regime III compact cover of [0, U0].

lemma regimeIII_compact_cover {κ₀ D ε' τ U0 : ℝ} (hκ : 1 < κ₀) (hD_pos : 0 < D)
    (hD_le : D ≤ D_infty κ₀) (hε' : 0 < ε') (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hlogτ : -ε' / 8 ≤ Real.log (1 - τ)) (hU0 : 0 ≤ U0) :
    ∃ (ρ : ℝ), 0 < ρ ∧ ∀ u ∈ Icc (0 : ℝ) U0,
      ∃ (θ_u : Fin 3 → ℝ) (ρ_u : ℝ) (u0 : ℝ),
        θ_u ∈ Theta κ₀ ∧ ρ ≤ ρ_u ∧ |u - u0| < ρ_u ∧
        ∀ z : ℝ, |z - (-u0)| ≤ 2 * ρ_u →
          D - ε' / 2 ≤ Real.log (W κ₀ z ((1 - τ) • θ_u + τ • theta0 κ₀)) := by
  have hcover : ∀ u ∈ Icc (0 : ℝ) U0,
      ∃ (θ_u : Fin 3 → ℝ) (ρ_u : ℝ), θ_u ∈ Theta κ₀ ∧ 0 < ρ_u ∧
        ∀ z : ℝ, |z - (-u)| ≤ 2 * ρ_u →
          D - ε' / 2 ≤ Real.log (W κ₀ z ((1 - τ) • θ_u + τ • theta0 κ₀)) := by
    intro u hu
    have hlog_dir : Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) (Measure.dirac (-u)) :=
      integrable_dirac (by simp)
    rcases theorem3_strong_duality hκ zero_lt_one hlog_dir (μ := 0) with
      ⟨θ_u, hθ_u, hpos_ae, _, _, hD_dir_eq, _, _, _⟩
    have hpos_u : 0 < W κ₀ (-u) θ_u := by
      have h1 : ∀ᵐ x ∂(Measure.dirac (-u)), 0 < W_loc κ₀ 0 1 x θ_u := hpos_ae
      rw [ae_dirac_iff (measurableSet_lt measurable_const (by unfold W_loc W; fun_prop))] at h1
      simpa [W_loc] using h1
    have hD_le_u : ENNReal.ofReal D ≤ D_slice κ₀ (Measure.dirac (-u)) 0 1 := by
      calc ENNReal.ofReal D ≤ ENNReal.ofReal (D_infty κ₀) := ENNReal.ofReal_le_ofReal hD_le
        _ = ⨅ v ∈ Ici (0 : ℝ), D_slice κ₀ (Measure.dirac (-v)) 0 1 := (D_infty_eq_iInf_dirac hκ).symm
        _ ≤ D_slice κ₀ (Measure.dirac (-u)) 0 1 := iInf₂_le u hu.1
    rw [hD_dir_eq, integral_dirac] at hD_le_u
    simp only [W_loc, sub_zero, div_one] at hD_le_u
    have hD_le_log : D ≤ Real.log (W κ₀ (-u) θ_u) := by
      by_contra hlt; push_neg at hlt
      exact not_lt_of_ge hD_le_u ((ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr hlt)
    let θt : Fin 3 → ℝ := (1 - τ) • θ_u + τ • theta0 κ₀
    have hlog_at_u : D - ε' / 8 ≤ Real.log (W κ₀ (-u) θt) := by
      have h1 : (1 - τ) * W κ₀ (-u) θ_u ≤ W κ₀ (-u) θt := by
        rw [W_affine_comb κ₀ (-u) θ_u (theta0 κ₀) (1 - τ) τ (by ring)]
        have : 0 ≤ τ * W κ₀ (-u) (theta0 κ₀) := mul_nonneg hτ0.le ((theta0_mem_Theta hκ).2 _)
        linarith
      have h2 := Real.log_le_log (mul_pos (by linarith) hpos_u) h1
      rw [Real.log_mul (by linarith) hpos_u.ne'] at h2
      linarith
    have hcont_u : Continuous (fun z : ℝ => Real.log (W κ₀ z θt)) :=
      (W_continuous_z κ₀ θt).log fun z =>
        (lt_of_lt_of_le (half_pos hτ0) (W_interior_lower_bound hκ hθ_u hτ0 hτ1 z)).ne'
    have hball := Metric.continuousAt_iff.mp (hcont_u.continuousAt (x := -u)) (3 * ε' / 8) (by positivity)
    rcases hball with ⟨r_u, hr_u, hru_prop⟩
    refine ⟨θ_u, r_u / 3, hθ_u, by positivity, fun z hz => ?_⟩
    have hdist : dist z (-u) < r_u := by
      rw [Real.dist_eq]; linarith
    have hd := hru_prop hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  choose θ_u ρ_u hθ_u hρ_u hρ_prop using hcover
  have hsubcov : Icc (0 : ℝ) U0 ⊆ ⋃ u : Icc (0 : ℝ) U0, Ioo (u.1 - ρ_u u.1 u.2) (u.1 + ρ_u u.1 u.2) := by
    intro u hu
    exact mem_iUnion.mpr ⟨⟨u, hu⟩, by linarith [hρ_u u hu], by linarith [hρ_u u hu]⟩
  rcases isCompact_Icc.elim_finite_subcover
      (fun u : Icc (0 : ℝ) U0 => Ioo (u.1 - ρ_u u.1 u.2) (u.1 + ρ_u u.1 u.2))
      (fun _ => isOpen_Ioo) hsubcov with ⟨F, hF⟩
  have hF_ne : F.Nonempty := by
    rcases mem_iUnion₂.mp (hF ⟨le_rfl, hU0⟩) with ⟨u, hu, _⟩
    exact ⟨u, hu⟩
  refine ⟨F.inf' hF_ne (fun u => ρ_u u.1 u.2),
    (Finset.lt_inf'_iff hF_ne).mpr fun u _ => hρ_u u.1 u.2, fun u hu => ?_⟩
  rcases mem_iUnion₂.mp (hF hu) with ⟨u0, hu0F, hu_in⟩
  refine ⟨θ_u u0.1 u0.2, ρ_u u0.1 u0.2, u0.1, hθ_u u0.1 u0.2, Finset.inf'_le _ hu0F, ?_,
    hρ_prop u0.1 u0.2⟩
  rw [abs_lt]; exact ⟨by linarith [hu_in.1], by linarith [hu_in.2]⟩

-- Helper: deterministic Regime II lower bound for σ' < σ_min.

lemma regimeII_pointwise {κ₀ D ε' c0 r η μ' σ' : ℝ} (hκ : 1 < κ₀) (hr_pos : 0 < r)
    (hη_pos : 0 < η) (hε' : 0 < ε') (hσ' : 0 < σ')
    (hσ_lt : σ' < r / Real.sqrt (Real.sqrt (2 * κ₀ * Real.exp ((D + 1 + Real.log 2) / η))))
    {s : ℕ} (hs : 0 < s) (x : Fin s → ℝ)
    (hL : η ≤ (1 / (s : ℝ)) * ∑ i : Fin s, (Iic (c0 - r)).indicator (fun _ => (1 : ℝ)) (x i))
    (hR : η ≤ (1 / (s : ℝ)) * ∑ i : Fin s, (Ici (c0 + r)).indicator (fun _ => (1 : ℝ)) (x i)) :
    ENNReal.ofReal (D - ε') ≤ D_slice κ₀ (empiricalMeasure x) μ' σ' := by
  have hA_pos : 0 < 2 * κ₀ * Real.exp ((D + 1 + Real.log 2) / η) := by
    have : 0 < κ₀ := by linarith
    positivity
  have hslice_lb := D_slice_empirical_ge_theta0 (μ := μ') hκ hσ' hs x
  refine le_trans ?_ hslice_lb
  refine ENNReal.ofReal_le_ofReal ?_
  have h_est : D + 1 ≤ η * Real.log (1 / 2 + (r / σ') ^ 4 / (2 * κ₀)) - (1 - η) * Real.log 2 := by
    have hpow : 2 * κ₀ * Real.exp ((D + 1 + Real.log 2) / η) < (r / σ') ^ 4 := by
      have h1 : σ' ^ 4 < (r / Real.sqrt (Real.sqrt (2 * κ₀ * Real.exp ((D + 1 + Real.log 2) / η)))) ^ 4 :=
        pow_lt_pow_left₀ hσ_lt hσ'.le (by norm_num)
      have h2 : (r / Real.sqrt (Real.sqrt (2 * κ₀ * Real.exp ((D + 1 + Real.log 2) / η)))) ^ 4 =
          r ^ 4 / (2 * κ₀ * Real.exp ((D + 1 + Real.log 2) / η)) := by
        rw [div_pow, sqrt_sqrt_pow_four hA_pos.le]
      rw [h2] at h1
      rw [div_pow, lt_div_iff₀ (pow_pos hσ' 4)]
      have h3 := mul_lt_mul_of_pos_left h1 hA_pos
      rwa [mul_div_cancel₀ _ hA_pos.ne'] at h3
    have hdiv : Real.exp ((D + 1 + Real.log 2) / η) < (r / σ') ^ 4 / (2 * κ₀) := by
      rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * κ₀)]
      linarith only [hpow]
    have hlog : (D + 1 + Real.log 2) / η < Real.log (1 / 2 + (r / σ') ^ 4 / (2 * κ₀)) := by
      rw [← Real.log_exp ((D + 1 + Real.log 2) / η)]
      exact Real.log_lt_log (Real.exp_pos _) (by linarith)
    have hmul := mul_lt_mul_of_pos_left hlog hη_pos
    rw [mul_div_cancel₀ _ hη_pos.ne'] at hmul
    have : 0 ≤ η * Real.log 2 := mul_nonneg hη_pos.le (Real.log_nonneg (by norm_num))
    linarith
  by_cases hμc : c0 ≤ μ'
  · have havg := avg_log_W_theta0_ge_of_set (μ' := μ') (σ' := σ') hκ (div_pos hr_pos hσ')
      hs x hL (fun y hy => by
        have hy' : y ≤ c0 - r := mem_Iic.mp hy
        rw [abs_div, abs_of_pos hσ']
        exact div_le_div_of_nonneg_right (by rw [abs_of_nonpos (by linarith)]; linarith) hσ'.le)
    linarith
  · have havg := avg_log_W_theta0_ge_of_set (μ' := μ') (σ' := σ') hκ (div_pos hr_pos hσ')
      hs x hR (fun y hy => by
        have hy' : c0 + r ≤ y := mem_Ici.mp hy
        rw [abs_div, abs_of_pos hσ']
        exact div_le_div_of_nonneg_right (by rw [abs_of_nonneg (by linarith)]; linarith) hσ'.le)
    linarith

-- Helper: deterministic Regime III lower bound for (μ', σ') outside Kbox with μ' ≥ m, σ' ≥ σ_min.

lemma regimeIII_pointwise {κ₀ D ε' τ U0 ρ δ R σ_max M_max m μ' σ' : ℝ}
    (hκ : 1 < κ₀) (_hD_pos : 0 < D) (hε'_pos : 0 < ε') (hε'_le_D : ε' ≤ D / 2)
    (hτ0 : 0 < τ) (hτ_half : τ < 1 / 2) (hU0_ge2 : 2 ≤ U0)
    (hU0_bound : D + 1 ≤ (1 / 2) * Real.log (1 / 2 + (U0 - 1) ^ 4 / (2 * κ₀)) - (1 / 2) * Real.log 2)
    (hρ_pos : 0 < ρ) (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_bound : δ * (D + |Real.log (τ / 2)|) ≤ ε' / 2)
    (hσ_max_pos : 0 < σ_max) (hσ_max_R : R ≤ σ_max) (hσ_max_Rρ : R / ρ ≤ σ_max)
    (hM_max_U : (U0 + 1) * σ_max ≤ M_max)
    (hm : 0 < m) (hμ' : m ≤ μ') (hσ' : 0 < σ')
    (hout : M_max < μ' ∨ σ_max < σ')
    (hcover : ∀ u ∈ Icc (0 : ℝ) U0,
      ∃ (θ_u : Fin 3 → ℝ) (ρ_u : ℝ) (u0 : ℝ),
        θ_u ∈ Theta κ₀ ∧ ρ ≤ ρ_u ∧ |u - u0| < ρ_u ∧
        ∀ z : ℝ, |z - (-u0)| ≤ 2 * ρ_u →
          D - ε' / 2 ≤ Real.log (W κ₀ z ((1 - τ) • θ_u + τ • theta0 κ₀)))
    {s : ℕ} (hs : 0 < s) (x : Fin s → ℝ)
    (hIII : 1 - δ ≤ (1 / (s : ℝ)) * ∑ i : Fin s, (Icc (-R) R).indicator (fun _ => (1 : ℝ)) (x i)) :
    ENNReal.ofReal (D - ε') ≤ D_slice κ₀ (empiricalMeasure x) μ' σ' := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hτ1 : τ < 1 := by linarith
  have hU0_sub_pos : 0 < U0 - 1 := by linarith
  have hlogτ_half_neg : Real.log (τ / 2) < 0 := Real.log_neg (half_pos hτ0) (by linarith)
  by_cases hσ_le : σ' ≤ σ_max
  · -- Subcase IIIa: σ' ≤ σ_max and μ' > M_max ≥ (U0 + 1) * σ_max.
    have hμ_gt : M_max < μ' := hout.resolve_right (not_lt.mpr hσ_le)
    have hslice_lb := D_slice_empirical_ge_theta0 (μ := μ') hκ hσ' hs x
    refine le_trans ?_ hslice_lb
    refine ENNReal.ofReal_le_ofReal ?_
    have hhalf : (1 / 2 : ℝ) ≤ (1 / (s : ℝ)) * ∑ i : Fin s,
        (Icc (-R) R).indicator (fun _ => (1 : ℝ)) (x i) := by linarith
    have havg := avg_log_W_theta0_ge_of_set (μ' := μ') (σ' := σ') hκ hU0_sub_pos
      hs x hhalf (fun y hy => by
        have h1 : (U0 + 1) * σ_max < μ' := lt_of_le_of_lt hM_max_U hμ_gt
        have hyR : y ≤ σ_max := le_trans hy.2 hσ_max_R
        have hUσ : (U0 - 1) * σ' ≤ (U0 - 1) * σ_max :=
          mul_le_mul_of_nonneg_left hσ_le hU0_sub_pos.le
        have h2 : (U0 - 1) * σ' ≤ μ' - y := by nlinarith only [h1, hyR, hUσ, hσ_max_pos]
        rw [abs_div, abs_of_pos hσ', le_div_iff₀ hσ',
          abs_of_nonpos (by nlinarith only [h2, hσ', hU0_sub_pos])]
        linarith)
    linarith
  · push_neg at hσ_le
    let u : ℝ := μ' / σ'
    have hu_pos : 0 < u := div_pos (lt_of_lt_of_le hm hμ') hσ'
    by_cases hu_ge : U0 ≤ u
    · -- Subcase IIIb: σ' > σ_max and u = μ' / σ' ≥ U0.
      have hslice_lb := D_slice_empirical_ge_theta0 (μ := μ') hκ hσ' hs x
      refine le_trans ?_ hslice_lb
      refine ENNReal.ofReal_le_ofReal ?_
      have hhalf : (1 / 2 : ℝ) ≤ (1 / (s : ℝ)) * ∑ i : Fin s,
          (Icc (-R) R).indicator (fun _ => (1 : ℝ)) (x i) := by linarith
      have havg := avg_log_W_theta0_ge_of_set (μ' := μ') (σ' := σ') hκ hU0_sub_pos
        hs x hhalf (fun y hy => by
          have hy_div : y / σ' ≤ 1 := by
            rw [div_le_one hσ']; exact le_trans hy.2 (le_trans hσ_max_R hσ_le.le)
          have hsub_ge : U0 - 1 ≤ (μ' - y) / σ' := by rw [sub_div]; linarith
          have hneg : (y - μ') / σ' ≤ -(U0 - 1) := by
            rw [show (y - μ') / σ' = -((μ' - y) / σ') by ring]; linarith
          rw [abs_of_nonpos (by linarith)]; linarith)
      linarith
    · -- Subcase IIIc: σ' > σ_max and u ∈ (0, U0).
      push_neg at hu_ge
      rcases hcover u ⟨hu_pos.le, hu_ge.le⟩ with ⟨θ_u, ρ_u, u0, hθ_u, hρ_le, hu_dist, hρ_prop⟩
      have hslice_lb := D_slice_empirical_ge_interior (μ := μ') hκ hσ' hs x hθ_u hτ0 hτ1
      refine le_trans ?_ hslice_lb
      refine ENNReal.ofReal_le_ofReal ?_
      let θt : Fin 3 → ℝ := (1 - τ) • θ_u + τ • theta0 κ₀
      let a_c : ℝ := D - ε' / 2
      let b_c : ℝ := Real.log (τ / 2)
      have hab_c : 0 < a_c - b_c := by
        simp only [a_c, b_c]; linarith
      have hpt_c : ∀ i : Fin s,
          (a_c - b_c) * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) (x i) + b_c ≤
            Real.log (W_loc κ₀ μ' σ' (x i) θt) := by
        intro i
        by_cases hi : x i ∈ Icc (-R) R
        · simp only [indicator_of_mem hi, mul_one, sub_add_cancel]
          unfold W_loc
          refine hρ_prop ((x i - μ') / σ') ?_
          have hsplit : (x i - μ') / σ' - (-u0) = x i / σ' - (u - u0) := by
            simp only [u]; ring
          rw [hsplit]
          have h1 : |x i / σ'| ≤ ρ := by
            rw [abs_div, abs_of_pos hσ', div_le_iff₀ hσ']
            have hR_le : R ≤ ρ * σ_max := by
              have := (div_le_iff₀ hρ_pos).mp hσ_max_Rρ; linarith
            have hXabs : |x i| ≤ R := abs_le.mpr hi
            nlinarith only [hXabs, hR_le, hρ_pos, hσ_le]
          calc |x i / σ' - (u - u0)|
              ≤ |x i / σ'| + |u - u0| := abs_sub _ _
            _ ≤ ρ + ρ_u := add_le_add h1 hu_dist.le
            _ ≤ 2 * ρ_u := by linarith
        · simp only [indicator_of_notMem hi, mul_zero, zero_add]
          exact Real.log_le_log (half_pos hτ0) (W_interior_lower_bound hκ hθ_u hτ0 hτ1 _)
      have hsum_c : (a_c - b_c) * ((1 / (s : ℝ)) * ∑ i : Fin s,
            (Icc (-R) R).indicator (fun _ => (1 : ℝ)) (x i)) + b_c ≤
          (1 / (s : ℝ)) * ∑ i : Fin s, Real.log (W_loc κ₀ μ' σ' (x i) θt) := by
        have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt_c i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))
        have h3 : (1 / (s : ℝ)) * ((a_c - b_c) * ∑ i : Fin s,
              (Icc (-R) R).indicator (fun _ => (1 : ℝ)) (x i) + (s : ℝ) * b_c) =
            (a_c - b_c) * ((1 / (s : ℝ)) * ∑ i : Fin s,
              (Icc (-R) R).indicator (fun _ => (1 : ℝ)) (x i)) + b_c := by
          field_simp [hs_pos.ne']
        rwa [h3] at h2
      have hfin_c : D - ε' ≤ (a_c - b_c) * (1 - δ) + b_c := by
        have hle_abs : a_c - b_c ≤ D + |Real.log (τ / 2)| := by
          simp only [a_c, b_c]; linarith [neg_abs_le (Real.log (τ / 2))]
        have hmul_le : δ * (a_c - b_c) ≤ δ * (D + |Real.log (τ / 2)|) :=
          mul_le_mul_of_nonneg_left hle_abs hδ_pos.le
        have heq : (a_c - b_c) * (1 - δ) + b_c = a_c - δ * (a_c - b_c) := by ring
        rw [heq]
        have h1 : D - ε' ≤ a_c - ε' / 2 := by simp only [a_c]; linarith
        linarith only [h1, hmul_le, hδ_bound]
      have hmono_c : (a_c - b_c) * (1 - δ) + b_c ≤
          (a_c - b_c) * ((1 / (s : ℝ)) * ∑ i : Fin s,
            (Icc (-R) R).indicator (fun _ => (1 : ℝ)) (x i)) + b_c := by
        nlinarith only [hab_c, hIII]
      exact le_trans hfin_c (le_trans hmono_c hsum_c)

-- Standardized Theorem 7 (mean ν = 0, variance ν = 1, m > 0).

lemma theorem7_exp_lower_tail_std {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ₀ : ℝ} (hκ : 1 < κ₀) {ν : Measure ℝ}
    (hν : InKurtosisClass κ₀ ν) (hmean : mean ν = 0) (_hvar : variance ν = 1)
    {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ r, Measurable (X r))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ r, P.map (X r) = ν) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ (s : ℕ), 0 < s →
      P { ω | D_inf κ₀ (empiricalTape X s ω) m ≤
          ENNReal.ofReal ((D_inf κ₀ ν m).toReal - ε) } ≤
        ENNReal.ofReal (C * Real.exp (-c * (s : ℝ))) := by
  haveI : IsProbabilityMeasure ν := hν.1
  have hpos_D := lemma5_positivity hκ hν (by linarith : mean ν < m)
  let D : ℝ := (D_inf κ₀ ν m).toReal
  have hD_lt_top : D_inf κ₀ ν m < ⊤ := lt_of_le_of_lt hpos_D.2 ENNReal.ofReal_lt_top
  have hD_eq : D_inf κ₀ ν m = ENNReal.ofReal D := (ENNReal.ofReal_toReal hD_lt_top.ne).symm
  have hD_pos : 0 < D := ENNReal.toReal_pos hpos_D.1.ne' hD_lt_top.ne
  have hD_le_Dinfty : D ≤ D_infty κ₀ := by
    have h1 := hpos_D.2; rw [hD_eq] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (D_infty_bounds hκ).1.le).mp h1
  let ε' : ℝ := min ε D / 2
  have hε'_pos : 0 < ε' := half_pos (lt_min hε hD_pos)
  have hε'_le_ε : ε' ≤ ε / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hε'_le_D : ε' ≤ D / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hD_minus_pos : 0 < D - ε' := by linarith
  -- Regime II constants.
  rcases exists_two_half_lines hν with ⟨c0, r, η, hr_pos, hη_pos, _, hνL, hνR⟩
  have hAL_int : 2 * η ≤ ∫ x, (Iic (c0 - r)).indicator (fun _ => (1 : ℝ)) x ∂ν := by
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have h1 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top ν _)).mpr hνL
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hAR_int : 2 * η ≤ ∫ x, (Ici (c0 + r)).indicator (fun _ => (1 : ℝ)) x ∂ν := by
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have h1 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top ν _)).mpr hνR
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  let A_II : ℝ := 2 * κ₀ * Real.exp ((D + 1 + Real.log 2) / η)
  have hA_II_pos : 0 < A_II := by
    have : 0 < κ₀ := by linarith
    positivity
  let σ_min : ℝ := r / Real.sqrt (Real.sqrt A_II)
  have hσ_min_pos : 0 < σ_min := div_pos hr_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hA_II_pos))
  -- Regime III constants.
  let A_III : ℝ := 2 * κ₀ * Real.exp (2 * (D + 1) + Real.log 2)
  have hA_III_pos : 0 < A_III := by
    have : 0 < κ₀ := by linarith
    positivity
  let U0 : ℝ := max 2 (1 + Real.sqrt (Real.sqrt A_III))
  have hU0_ge2 : 2 ≤ U0 := le_max_left _ _
  have hU0_bound : D + 1 ≤ (1 / 2) * Real.log (1 / 2 + (U0 - 1) ^ 4 / (2 * κ₀)) - (1 / 2) * Real.log 2 := by
    have h1 : Real.sqrt (Real.sqrt A_III) ≤ U0 - 1 := by
      have : 1 + Real.sqrt (Real.sqrt A_III) ≤ U0 := le_max_right _ _; linarith
    have hpow : A_III ≤ (U0 - 1) ^ 4 := by
      rw [← sqrt_sqrt_pow_four hA_III_pos.le]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 4
    have hdiv : Real.exp (2 * (D + 1) + Real.log 2) ≤ (U0 - 1) ^ 4 / (2 * κ₀) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * κ₀)]; linarith only [hpow]
    have hlog : 2 * (D + 1) + Real.log 2 ≤ Real.log (1 / 2 + (U0 - 1) ^ 4 / (2 * κ₀)) := by
      rw [← Real.log_exp (2 * (D + 1) + Real.log 2)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    linarith
  let τ : ℝ := min (1 / 4) ((1 - Real.exp (-ε' / 8)) / 2)
  have hτ0 : 0 < τ := lt_min (by norm_num) (by
    have : Real.exp (-ε' / 8) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith)
  have hτ_lt_half : τ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hτ1 : τ < 1 := by linarith
  have hlogτ : -ε' / 8 ≤ Real.log (1 - τ) := by
    have h1 : Real.exp (-ε' / 8) ≤ 1 - τ := by
      have h2 : τ ≤ (1 - Real.exp (-ε' / 8)) / 2 := min_le_right _ _
      have h3 : Real.exp (-ε' / 8) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    rw [← Real.log_exp (-ε' / 8)]; exact Real.log_le_log (Real.exp_pos _) h1
  rcases regimeIII_compact_cover (U0 := U0) hκ hD_pos hD_le_Dinfty hε'_pos hτ0 hτ1 hlogτ (by linarith) with
    ⟨ρ, hρ_pos, hcover_III⟩
  let δ : ℝ := min (1 / 2) ((ε' / 2) / (D + |Real.log (τ / 2)|))
  have hD_abs_pos : 0 < D + |Real.log (τ / 2)| := by linarith [abs_nonneg (Real.log (τ / 2))]
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (half_pos hε'_pos) hD_abs_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_bound : δ * (D + |Real.log (τ / 2)|) ≤ ε' / 2 :=
    (le_div_iff₀ hD_abs_pos).mp (min_le_right _ _)
  rcases exists_compact_mass_ge (ν := ν) hδ_pos with ⟨R, _, hR_int⟩
  let σ_max : ℝ := max (max R (R / ρ)) σ_min
  have hσ_max_ge_R : R ≤ σ_max := le_trans (le_max_left _ _) (le_max_left _ _)
  have hσ_max_ge_Rρ : R / ρ ≤ σ_max := le_trans (le_max_right _ _) (le_max_left _ _)
  have hσ_max_pos : 0 < σ_max := lt_of_lt_of_le hσ_min_pos (le_max_right _ _)
  let M_max : ℝ := max m ((U0 + 1) * σ_max)
  have hM_max_ge_U : (U0 + 1) * σ_max ≤ M_max := le_max_right _ _
  -- Regime I compact cover of Kbox.
  let Kbox : Set (ℝ × ℝ) := Icc m M_max ×ˢ Icc σ_min σ_max
  have hcover_I : ∀ p : Kbox,
      ∃ (θtilde : Fin 3 → ℝ) (B : ℝ) (U : Set (ℝ × ℝ)) (h : ℝ → ℝ),
        (∃ θ ∈ Theta κ₀, θtilde = (1 - τ) • θ + τ • theta0 κ₀) ∧
        IsOpen U ∧ p.1 ∈ U ∧ Real.log (τ / 2) < B ∧ Measurable h ∧
        (∀ x, h x ∈ Icc (Real.log (τ / 2)) B) ∧ D - ε' / 2 ≤ ∫ x, h x ∂ν ∧
        ∀ q ∈ U, ∀ x : ℝ, h x ≤ Real.log (W_loc κ₀ q.1 q.2 x θtilde) := fun p =>
    regimeI_local_envelope hκ hν hD_pos hε'_pos hτ0 hτ_lt_half hlogτ hσ_min_pos hD_eq p.2.1.1 p.2.2.1
  choose θI BI UI hI hθI hUI_open hUI_mem hBI_gt hhI_meas hhI_bdd hhI_int hhI_le using hcover_I
  rcases (isCompact_Icc.prod isCompact_Icc : IsCompact Kbox).elim_finite_subcover
      UI hUI_open (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hUI_mem ⟨p, hp⟩⟩) with ⟨F_I, hF_I⟩
  -- Unified constants C, c.
  let c_I : Kbox → ℝ := fun p => (ε' ^ 2) / (2 * (BI p - Real.log (τ / 2)) ^ 2)
  have hc_I_pos : ∀ p : Kbox, 0 < c_I p := fun p => by
    have : 0 < BI p - Real.log (τ / 2) := sub_pos.mpr (hBI_gt p); positivity
  let c_min_I : ℝ := if hne : F_I.Nonempty then F_I.inf' hne c_I else 1
  have hc_min_I_pos : 0 < c_min_I := by
    by_cases hne : F_I.Nonempty
    · simp only [c_min_I, dif_pos hne]; exact (Finset.lt_inf'_iff hne).mpr fun p _ => hc_I_pos p
    · simp only [c_min_I, dif_neg hne]; norm_num
  have hc_min_I_le : ∀ p ∈ F_I, c_min_I ≤ c_I p := fun p hp => by
    have hne : F_I.Nonempty := ⟨p, hp⟩
    simp only [c_min_I, dif_pos hne]; exact Finset.inf'_le c_I hp
  let c : ℝ := min (2 * η ^ 2) (min (δ ^ 2 / 2) c_min_I)
  have hc_pos : 0 < c := lt_min (by positivity) (lt_min (by positivity) hc_min_I_pos)
  let C : ℝ := (F_I.card : ℝ) + 3
  refine ⟨C, c, by positivity, hc_pos, fun s hs => ?_⟩
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  let Bad_IIL : Set Ω := { ω | (1 / (s : ℝ)) * ∑ i : Fin s, (Iic (c0 - r)).indicator (fun _ => (1 : ℝ)) (X i.val ω) ≤ η }
  let Bad_IIR : Set Ω := { ω | (1 / (s : ℝ)) * ∑ i : Fin s, (Ici (c0 + r)).indicator (fun _ => (1 : ℝ)) (X i.val ω) ≤ η }
  let Bad_III : Set Ω := { ω | (1 / (s : ℝ)) * ∑ i : Fin s, (Icc (-R) R).indicator (fun _ => (1 : ℝ)) (X i.val ω) ≤ 1 - δ }
  let Bad_I : Kbox → Set Ω := fun p => { ω | (1 / (s : ℝ)) * ∑ i : Fin s, hI p (X i.val ω) ≤ D - ε' }
  have hsub : { ω | D_inf κ₀ (empiricalTape X s ω) m ≤ ENNReal.ofReal (D - ε) } ⊆
      Bad_IIL ∪ Bad_IIR ∪ Bad_III ∪ ⋃ p ∈ F_I, Bad_I p := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hnot
    rcases hnot with ⟨⟨⟨hIIL, hIIR⟩, hIII⟩, hI_good⟩
    simp only [Bad_IIL, Bad_IIR, Bad_III, Bad_I, mem_setOf_eq, not_le] at hIIL hIIR hIII hI_good
    have hD_ge : ENNReal.ofReal (D - ε') ≤ D_inf κ₀ (empiricalTape X s ω) m := by
      haveI : IsProbabilityMeasure (empiricalTape X s ω) := isProbabilityMeasure_empiricalTape X hs ω
      rw [D_inf_eq_iInf_D_slice hκ]
      refine le_iInf₂ fun μ' hμ' => le_iInf₂ fun σ' hσ' => ?_
      by_cases hRII : σ' < σ_min
      · exact regimeII_pointwise hκ hr_pos hη_pos hε'_pos hσ' hRII hs
          (fun i : Fin s => X i.val ω) hIIL.le hIIR.le
      · push_neg at hRII
        by_cases hInK : (μ', σ') ∈ Kbox
        · rcases mem_iUnion₂.mp (hF_I hInK) with ⟨p, hpF, hmemU⟩
          rcases hθI p with ⟨θp, hθp, hθp_eq⟩
          have hslice_lb := D_slice_empirical_ge_interior (μ := μ') hκ hσ' hs
            (fun i : Fin s => X i.val ω) hθp hτ0 hτ1
          rw [← hθp_eq] at hslice_lb
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) hslice_lb
          have hsum_le : (1 / (s : ℝ)) * ∑ i : Fin s, hI p (X i.val ω) ≤
              (1 / (s : ℝ)) * ∑ i : Fin s, Real.log (W_loc κ₀ μ' σ' (X i.val ω) (θI p)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ => hhI_le p (μ', σ') hmemU (X i.val ω)) (by positivity)
          linarith [hI_good p hpF]
        · have hout : M_max < μ' ∨ σ_max < σ' := by
            by_contra hnot_out
            push_neg at hnot_out
            exact hInK ⟨⟨hμ', hnot_out.1⟩, ⟨hRII, hnot_out.2⟩⟩
          exact regimeIII_pointwise hκ hD_pos hε'_pos hε'_le_D hτ0 hτ_lt_half hU0_ge2 hU0_bound
            hρ_pos hδ_pos hδ_le_half hδ_bound hσ_max_pos hσ_max_ge_R hσ_max_ge_Rρ hM_max_ge_U
            hm hμ' hσ' hout hcover_III hs (fun i : Fin s => X i.val ω) hIII.le
    exact not_lt_of_ge (le_trans hD_ge hω)
      ((ENNReal.ofReal_lt_ofReal_iff hD_minus_pos).mpr (by linarith))
  have hP_IIL : P Bad_IIL ≤ ENNReal.ofReal (Real.exp (-c * (s : ℝ))) := by
    have h1 := hoeffding_lower_tail hX_meas hX_indep hX_law
      (measurable_const.indicator measurableSet_Iic) zero_lt_one
      (fun x => by by_cases hx : x ∈ Iic (c0 - r) <;> simp [hx]) hAL_int hη_pos hs
    have h2 : 2 * η - η = η := by ring
    rw [h2] at h1
    refine le_trans h1 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hc1 : c ≤ 2 * η ^ 2 := min_le_left _ _
    have hsimp : -2 * (s : ℝ) * η ^ 2 / (1 - 0) ^ 2 = -(2 * η ^ 2) * (s : ℝ) := by ring
    rw [hsimp]; nlinarith only [hc1, hs_pos]
  have hP_IIR : P Bad_IIR ≤ ENNReal.ofReal (Real.exp (-c * (s : ℝ))) := by
    have h1 := hoeffding_lower_tail hX_meas hX_indep hX_law
      (measurable_const.indicator measurableSet_Ici) zero_lt_one
      (fun x => by by_cases hx : x ∈ Ici (c0 + r) <;> simp [hx]) hAR_int hη_pos hs
    have h2 : 2 * η - η = η := by ring
    rw [h2] at h1
    refine le_trans h1 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hc1 : c ≤ 2 * η ^ 2 := min_le_left _ _
    have hsimp : -2 * (s : ℝ) * η ^ 2 / (1 - 0) ^ 2 = -(2 * η ^ 2) * (s : ℝ) := by ring
    rw [hsimp]; nlinarith only [hc1, hs_pos]
  have hP_III : P Bad_III ≤ ENNReal.ofReal (Real.exp (-c * (s : ℝ))) := by
    have h1 := hoeffding_lower_tail hX_meas hX_indep hX_law
      (measurable_const.indicator measurableSet_Icc) zero_lt_one
      (fun x => by by_cases hx : x ∈ Icc (-R) R <;> simp [hx]) hR_int (half_pos hδ_pos) hs
    have h2 : 1 - δ / 2 - δ / 2 = 1 - δ := by ring
    rw [h2] at h1
    refine le_trans h1 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hc2 : c ≤ δ ^ 2 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hsimp : -2 * (s : ℝ) * (δ / 2) ^ 2 / (1 - 0) ^ 2 = -(δ ^ 2 / 2) * (s : ℝ) := by ring
    rw [hsimp]; nlinarith only [hc2, hs_pos]
  have hP_I : ∀ p ∈ F_I, P (Bad_I p) ≤ ENNReal.ofReal (Real.exp (-c * (s : ℝ))) := by
    intro p hp
    have h1 := hoeffding_lower_tail hX_meas hX_indep hX_law
      (hhI_meas p) (hBI_gt p) (hhI_bdd p) (hhI_int p) (half_pos hε'_pos) hs
    have h2 : D - ε' / 2 - ε' / 2 = D - ε' := by ring
    rw [h2] at h1
    refine le_trans h1 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hcp : c ≤ c_I p :=
      le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (hc_min_I_le p hp)
    have hdiff_ne : BI p - Real.log (τ / 2) ≠ 0 := (sub_pos.mpr (hBI_gt p)).ne'
    have hsimp : -2 * (s : ℝ) * (ε' / 2) ^ 2 / (BI p - Real.log (τ / 2)) ^ 2 = -(c_I p) * (s : ℝ) := by
      simp only [c_I]; field_simp [hdiff_ne]
    rw [hsimp]; nlinarith only [hcp, hs_pos]
  calc P { ω | D_inf κ₀ (empiricalTape X s ω) m ≤ ENNReal.ofReal (D - ε) }
      ≤ P (Bad_IIL ∪ Bad_IIR ∪ Bad_III ∪ ⋃ p ∈ F_I, Bad_I p) := measure_mono hsub
    _ ≤ P Bad_IIL + P Bad_IIR + P Bad_III + P (⋃ p ∈ F_I, Bad_I p) := by
        have h1 := measure_union_le (μ := P) (Bad_IIL ∪ Bad_IIR ∪ Bad_III) (⋃ p ∈ F_I, Bad_I p)
        have h2 := measure_union_le (μ := P) (Bad_IIL ∪ Bad_IIR) Bad_III
        have h3 := measure_union_le (μ := P) Bad_IIL Bad_IIR
        exact le_trans h1 (add_le_add_right (le_trans h2 (add_le_add_right h3 _)) _)
    _ ≤ ENNReal.ofReal (Real.exp (-c * (s : ℝ))) + ENNReal.ofReal (Real.exp (-c * (s : ℝ))) +
        ENNReal.ofReal (Real.exp (-c * (s : ℝ))) + ∑ p ∈ F_I, P (Bad_I p) :=
        add_le_add (add_le_add (add_le_add hP_IIL hP_IIR) hP_III) (measure_biUnion_finset_le F_I Bad_I)
    _ ≤ ENNReal.ofReal (Real.exp (-c * (s : ℝ))) + ENNReal.ofReal (Real.exp (-c * (s : ℝ))) +
        ENNReal.ofReal (Real.exp (-c * (s : ℝ))) + ∑ _p ∈ F_I, ENNReal.ofReal (Real.exp (-c * (s : ℝ))) :=
        add_le_add_left (Finset.sum_le_sum hP_I) _
    _ = ENNReal.ofReal (C * Real.exp (-c * (s : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have h3 : ENNReal.ofReal (Real.exp (-c * (s : ℝ))) +
            ENNReal.ofReal (Real.exp (-c * (s : ℝ))) +
            ENNReal.ofReal (Real.exp (-c * (s : ℝ))) =
            ENNReal.ofReal (3 * Real.exp (-c * (s : ℝ))) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
            ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
          congr 1; ring
        rw [h3, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg F_I.card),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; simp only [C]; ring

-- General Theorem 7: affine reduction from arbitrary ν ∈ H_κ₀, m > mean ν.

theorem theorem7_exp_lower_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ₀ : ℝ} (hκ : 1 < κ₀) {ν : Measure ℝ}
    (hν : InKurtosisClass κ₀ ν) {m ε : ℝ} (hm : mean ν < m) (hε : 0 < ε)
    {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ r, Measurable (X r))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ r, P.map (X r) = ν) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ (s : ℕ), 0 < s →
      P { ω | D_inf κ₀ (empiricalTape X s ω) m ≤
          ENNReal.ofReal ((D_inf κ₀ ν m).toReal - ε) } ≤
        ENNReal.ofReal (C * Real.exp (-c * (s : ℝ))) := by
  haveI : IsProbabilityMeasure ν := hν.1
  have hσ_pos : 0 < std ν := Real.sqrt_pos.mpr hν.2.2.1
  let f_aff : ℝ → ℝ := affineMap (mean ν) (std ν)
  have hf_meas : Measurable f_aff := by unfold f_aff affineMap; fun_prop
  let ν₀ : Measure ℝ := ν.map f_aff
  have hν₀ : InKurtosisClass κ₀ ν₀ := inKurtosisClass_map_affine (mean ν) hσ_pos hν
  have hmean₀ : mean ν₀ = 0 := by
    rw [mean_map_affine (integrable_id_of_pow_four hν.2.1) (mean ν) (std ν), sub_self, zero_div]
  have hvar₀ : variance ν₀ = 1 := by
    rw [variance_map_affine hν.2.1 (mean ν) (std ν) hσ_pos]
    simp only [std, Real.sq_sqrt hν.2.2.1.le, div_self hν.2.2.1.ne']
  let m₀ : ℝ := (m - mean ν) / std ν
  have hm₀ : 0 < m₀ := div_pos (sub_pos.mpr hm) hσ_pos
  let Z : ℕ → Ω → ℝ := fun r ω => f_aff (X r ω)
  have hZ_meas : ∀ r, Measurable (Z r) := fun r => hf_meas.comp (hX_meas r)
  have hZ_indep : iIndepFun Z P := hX_indep.comp (fun _ => f_aff) (fun _ => hf_meas)
  have hZ_law : ∀ r, P.map (Z r) = ν₀ := fun r => by
    have : Z r = f_aff ∘ X r := rfl
    rw [this, ← Measure.map_map hf_meas (hX_meas r), hX_law r]
  rcases theorem7_exp_lower_tail_std hκ hν₀ hmean₀ hvar₀ hm₀ hε hZ_meas hZ_indep hZ_law with
    ⟨C, c, hC, hc, hbound⟩
  refine ⟨C, c, hC, hc, fun s hs => ?_⟩
  have hD_ν : D_inf κ₀ ν m = D_inf κ₀ ν₀ m₀ := (D_inf_affine_inv (a := mean ν) (m := m) hσ_pos ν).symm
  have hD_emp : ∀ ω, D_inf κ₀ (empiricalTape X s ω) m = D_inf κ₀ (empiricalTape Z s ω) m₀ := by
    intro ω
    haveI : IsProbabilityMeasure (empiricalTape X s ω) := isProbabilityMeasure_empiricalTape X hs ω
    have hmap_emp : (empiricalTape X s ω).map f_aff = empiricalTape Z s ω := by
      ext A hA
      simp only [empiricalTape, empiricalMeasure, Measure.map_apply hf_meas hA,
        Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply,
        Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hf_meas hA)]
      rfl
    rw [← hmap_emp]
    exact (D_inf_affine_inv (a := mean ν) (m := m) hσ_pos (empiricalTape X s ω)).symm
  have heq_set : { ω | D_inf κ₀ (empiricalTape X s ω) m ≤ ENNReal.ofReal ((D_inf κ₀ ν m).toReal - ε) } =
      { ω | D_inf κ₀ (empiricalTape Z s ω) m₀ ≤ ENNReal.ofReal ((D_inf κ₀ ν₀ m₀).toReal - ε) } := by
    ext ω; simp only [mem_setOf_eq, hD_emp, hD_ν]
  rw [heq_set]
  exact hbound s hs

-- ============================================================
-- Section 8: Kurtosis-KL_inf-UCB Policy and Measurability
-- ============================================================

-- General Borel-measurable sequential bandit policy on K arms.

structure BanditPolicy (K : ℕ) where
  select : (t : ℕ) → (Fin t → Fin K × ℝ) → Fin K
  measurable_select : ∀ t, Measurable (select t)

-- History summary helpers.

def histCount {K t : ℕ} (h : Fin t → Fin K × ℝ) (i : Fin K) : ℕ :=
  (Finset.univ.filter fun u : Fin t => (h u).1 = i).card

noncomputable def histEmpirical {K t : ℕ} (h : Fin t → Fin K × ℝ) (i : Fin K) : Measure ℝ :=
  let I := Finset.univ.filter fun u : Fin t => (h u).1 = i
  ((I.card : ℝ≥0∞)⁻¹) • ∑ u ∈ I, Measure.dirac (h u).2

-- Sequential trajectory generated by policy π on reward tape array X.

def history {K : ℕ} {Ω : Type*} (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ) :
    (t : ℕ) → Ω → (Fin t → Fin K × ℝ)
  | 0, _ => Fin.elim0
  | t + 1, ω =>
    let h := history π X t ω
    let a := π.select t h
    let y := X a (histCount h a) ω
    Fin.snoc h (a, y)

def action {K : ℕ} {Ω : Type*} (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) : Fin K :=
  π.select t (history π X t ω)

def pullCount {K : ℕ} {Ω : Type*} (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ)
    (i : Fin K) (t : ℕ) (ω : Ω) : ℕ :=
  histCount (history π X t ω) i

def reward {K : ℕ} {Ω : Type*} (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  X (action π X t ω) (pullCount π X (action π X t ω) t ω) ω

def historyFiltration {K : ℕ} {Ω : Type*} (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ)
    (t : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (history π X t) inferInstance

-- Basic trajectory lemmas.

lemma history_castSucc {K : ℕ} {Ω : Type*} (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (u : Fin t) :
    history π X (t + 1) ω u.castSucc = history π X t ω u := by
  simp only [history, Fin.snoc_castSucc]

lemma history_last {K : ℕ} {Ω : Type*} (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) :
    history π X (t + 1) ω (Fin.last t) = (action π X t ω, reward π X t ω) := by
  simp only [history, action, reward, pullCount, Fin.snoc_last]

lemma pullCount_zero {K : ℕ} {Ω : Type*} (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ)
    (i : Fin K) (ω : Ω) :
    pullCount π X i 0 ω = 0 := by
  simp [pullCount, histCount]

lemma pullCount_succ {K : ℕ} {Ω : Type*} (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ)
    (i : Fin K) (t : ℕ) (ω : Ω) :
    pullCount π X i (t + 1) ω = pullCount π X i t ω + if action π X t ω = i then 1 else 0 := by
  simp only [pullCount, histCount]
  have hcard : ∀ (n : ℕ) (f : Fin n → Fin K × ℝ),
      (Finset.univ.filter fun u : Fin n => (f u).1 = i).card =
        ∑ u : Fin n, if (f u).1 = i then 1 else 0 := fun n f => by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hcard, hcard, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [history_castSucc]
  · rw [history_last]

lemma pullCount_mono {K : ℕ} {Ω : Type*} (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ)
    (i : Fin K) (ω : Ω) : Monotone (fun t => pullCount π X i t ω) := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [pullCount_succ]
  exact Nat.le_add_right _ _

lemma pullCount_le {K : ℕ} {Ω : Type*} (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ)
    (i : Fin K) (t : ℕ) (ω : Ω) : pullCount π X i t ω ≤ t := by
  simpa [pullCount, histCount] using
    Finset.card_le_univ (Finset.univ.filter fun u : Fin t => (history π X t ω u).1 = i)

lemma histEmpirical_history_eq_empiricalTape {K : ℕ} {Ω : Type*} (π : BanditPolicy K)
    (X : Fin K → ℕ → Ω → ℝ) (i : Fin K) (t : ℕ) (ω : Ω) :
    histEmpirical (history π X t ω) i = empiricalTape (X i) (pullCount π X i t ω) ω := by
  -- Prove by induction on t that ∑ u ∈ filter, dirac (h u).2 = ∑ r : Fin (pullCount i t), dirac (X i r).
  have hsum : ∀ n : ℕ,
      (∑ u ∈ Finset.univ.filter fun u : Fin n => (history π X n ω u).1 = i,
        Measure.dirac (history π X n ω u).2) =
      ∑ r : Fin (pullCount π X i n ω), Measure.dirac (X i r.val ω) := by
    intro n
    induction n with
    | zero =>
      rw [pullCount_zero]
      simp
    | succ n ih =>
      have hsplit : (∑ u ∈ Finset.univ.filter fun u : Fin (n + 1) => (history π X (n + 1) ω u).1 = i,
            Measure.dirac (history π X (n + 1) ω u).2) =
          (∑ u : Fin (n + 1), if (history π X (n + 1) ω u).1 = i then
            Measure.dirac (history π X (n + 1) ω u).2 else 0) :=
        Finset.sum_filter _ _
      have hsplit_n : (∑ u ∈ Finset.univ.filter fun u : Fin n => (history π X n ω u).1 = i,
            Measure.dirac (history π X n ω u).2) =
          (∑ u : Fin n, if (history π X n ω u).1 = i then
            Measure.dirac (history π X n ω u).2 else 0) :=
        Finset.sum_filter _ _
      rw [hsplit, Fin.sum_univ_castSucc]
      have hcast : (∑ u : Fin n, if (history π X (n + 1) ω u.castSucc).1 = i then
            Measure.dirac (history π X (n + 1) ω u.castSucc).2 else 0) =
          ∑ r : Fin (pullCount π X i n ω), Measure.dirac (X i r.val ω) := by
        simp_rw [history_castSucc]
        rw [← hsplit_n, ih]
      rw [hcast, history_last]
      by_cases hact : action π X n ω = i
      · simp only [hact, ite_true]
        have hpc : pullCount π X i (n + 1) ω = pullCount π X i n ω + 1 := by
          rw [pullCount_succ, if_pos hact]
        have hrew : reward π X n ω = X i (pullCount π X i n ω) ω := by
          simp only [reward, hact]
        rw [hrew]
        -- Rewrite the RHS sum over Fin (pullCount i (n + 1)) using hpc.
        have hfin_eq : (∑ r : Fin (pullCount π X i (n + 1) ω), Measure.dirac (X i r.val ω)) =
            ∑ r : Fin (pullCount π X i n ω + 1), Measure.dirac (X i r.val ω) := by
          rw [hpc]
        rw [hfin_eq, Fin.sum_univ_castSucc]
        rfl
      · simp only [hact, ite_false, add_zero]
        have hpc : pullCount π X i (n + 1) ω = pullCount π X i n ω := by
          rw [pullCount_succ, if_neg hact, add_zero]
        rw [hpc]
  unfold histEmpirical empiricalTape empiricalMeasure
  change ((pullCount π X i t ω : ℝ≥0∞)⁻¹) •
      (∑ u ∈ Finset.univ.filter fun u : Fin t => (history π X t ω u).1 = i,
        Measure.dirac (history π X t ω u).2) =
    ((pullCount π X i t ω : ℝ≥0∞)⁻¹) •
      ∑ r : Fin (pullCount π X i t ω), Measure.dirac (X i r.val ω)
  rw [hsum t]

-- Measurability of history, action, reward, and pullCount for any BanditPolicy.

lemma measurable_histCount {K t : ℕ} (i : Fin K) :
    Measurable (fun h : Fin t → Fin K × ℝ => histCount h i) := by
  have heq : (fun h : Fin t → Fin K × ℝ => histCount h i) =
      fun h => ∑ u : Fin t, if (h u).1 = i then 1 else 0 := by
    ext h; simp only [histCount, Finset.sum_boole, Nat.cast_id]
  rw [heq]
  refine Finset.measurable_sum _ fun u _ => ?_
  have hset : MeasurableSet { h : Fin t → Fin K × ℝ | (h u).1 = i } :=
    (measurable_fst.comp (measurable_pi_apply u)) (measurableSet_singleton i)
  exact Measurable.ite hset measurable_const measurable_const

lemma measurable_history {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : BanditPolicy K) {X : Fin K → ℕ → Ω → ℝ}
    (hX : ∀ i r, Measurable (X i r)) :
    ∀ t, Measurable (history π X t) := by
  intro t
  induction t with
  | zero =>
    refine measurable_pi_lambda _ fun u => Fin.elim0 u
  | succ t ih =>
    refine measurable_pi_lambda _ fun u => ?_
    refine Fin.lastCases ?_ (fun v => ?_) u
    · simp_rw [history_last]
      have hact : Measurable (action π X t) := (π.measurable_select t).comp ih
      have hrew : Measurable (reward π X t) := by
        have heq : reward π X t = fun ω =>
            ∑ j : Fin K, ∑ s ∈ Finset.range (t + 1),
              if action π X t ω = j ∧ pullCount π X j t ω = s then X j s ω else 0 := by
          ext ω
          have hle : pullCount π X (action π X t ω) t ω ∈ Finset.range (t + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (pullCount_le π X _ t ω))
          rw [Finset.sum_eq_single (action π X t ω)]
          · rw [Finset.sum_eq_single (pullCount π X (action π X t ω) t ω)]
            · simp [reward]
            · intro s _ hs; simp [hs.symm]
            · intro hnot; exact absurd hle hnot
          · intro j _ hj; refine Finset.sum_eq_zero fun s _ => by simp [hj.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [heq]
        refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun s _ => ?_
        have hset : MeasurableSet { ω | action π X t ω = j ∧ pullCount π X j t ω = s } :=
          (hact (measurableSet_singleton j)).inter
            (((measurable_histCount j).comp ih) (measurableSet_singleton s))
        exact Measurable.ite hset (hX j s) measurable_const
      exact hact.prodMk hrew
    · simp_rw [history_castSucc]
      exact (measurable_pi_apply v).comp ih

lemma measurable_action_historyFiltration {K : ℕ} {Ω : Type*}
    (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ) (t : ℕ) :
    Measurable[historyFiltration π X t] (action π X t) :=
  (π.measurable_select t).comp (comap_measurable (history π X t))

lemma measurable_pullCount {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : BanditPolicy K) {X : Fin K → ℕ → Ω → ℝ}
    (hX : ∀ i r, Measurable (X i r)) (i : Fin K) (t : ℕ) :
    Measurable (pullCount π X i t) :=
  (measurable_histCount i).comp (measurable_history π hX t)

-- Exploration threshold β(t, s) and UCB index U(t, s, νhat) in EReal.

noncomputable def betaThresh (t s : ℕ) : ℝ :=
  Real.log (t : ℝ) + 2 * Real.log (1 + Real.log (t : ℝ)) + 3 * Real.log ((s : ℝ) + 1) + 1

lemma betaThresh_mono_t {t₁ t₂ s : ℕ} (ht₁ : 1 ≤ t₁) (h : t₁ ≤ t₂) :
    betaThresh t₁ s ≤ betaThresh t₂ s := by
  have ht1_pos : (0 : ℝ) < t₁ := by exact_mod_cast ht₁
  have ht12 : (t₁ : ℝ) ≤ (t₂ : ℝ) := Nat.cast_le.mpr h
  have hlog : Real.log (t₁ : ℝ) ≤ Real.log (t₂ : ℝ) := Real.log_le_log ht1_pos ht12
  have h1log_pos : 0 < 1 + Real.log (t₁ : ℝ) := by
    have : 0 ≤ Real.log (t₁ : ℝ) := Real.log_nonneg (by exact_mod_cast ht₁)
    linarith
  have hlog2 : Real.log (1 + Real.log (t₁ : ℝ)) ≤ Real.log (1 + Real.log (t₂ : ℝ)) :=
    Real.log_le_log h1log_pos (by linarith)
  unfold betaThresh
  linarith

noncomputable def ucbIndex (κ₀ : ℝ) (t s : ℕ) (νhat : Measure ℝ) : EReal :=
  sSup ((fun m : ℝ => (m : EReal)) ''
    { m : ℝ | (s : ℝ≥0∞) * D_inf κ₀ νhat m ≤ ENNReal.ofReal (betaThresh t s) })

lemma coe_lt_ucbIndex_iff {κ₀ : ℝ} {t s : ℕ} {νhat : Measure ℝ} {a : ℝ} :
    (a : EReal) < ucbIndex κ₀ t s νhat ↔
      ∃ q : ℚ, a < (q : ℝ) ∧
        (s : ℝ≥0∞) * D_inf κ₀ νhat (q : ℝ) ≤ ENNReal.ofReal (betaThresh t s) := by
  unfold ucbIndex
  rw [lt_sSup_iff]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, ham⟩
    have ham' : a < m := EReal.coe_lt_coe_iff.mp ham
    rcases exists_rat_btwn ham' with ⟨q, haq, hqm⟩
    refine ⟨q, haq, le_trans (mul_le_mul_left' (D_inf_mono_m hqm.le) _) hm⟩
  · rintro ⟨q, haq, hq⟩
    exact ⟨((q : ℝ) : EReal), ⟨(q : ℝ), hq, rfl⟩, EReal.coe_lt_coe_iff.mpr haq⟩

lemma ucbIndex_lt_coe_imp {κ₀ : ℝ} {t s : ℕ} {νhat : Measure ℝ} {m : ℝ}
    (h : ucbIndex κ₀ t s νhat < (m : EReal)) :
    ENNReal.ofReal (betaThresh t s) ≤ (s : ℝ≥0∞) * D_inf κ₀ νhat m := by
  by_contra hnot
  push_neg at hnot
  have hle : (m : EReal) ≤ ucbIndex κ₀ t s νhat :=
    le_sSup ⟨m, hnot.le, rfl⟩
  exact not_lt_of_ge hle h

-- Tie-breaking smallest-index argmax on Fin K.

noncomputable def minArgmax {K : ℕ} (hK : 0 < K) (u : Fin K → EReal) : Fin K :=
  let hneU : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  let M : EReal := Finset.univ.sup' hneU u
  have hne : (Finset.univ.filter fun i : Fin K => u i = M).Nonempty := by
    rcases Finset.exists_mem_eq_sup' hneU u with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  (Finset.univ.filter fun i : Fin K => u i = M).min' hne

lemma minArgmax_eq_iff {K : ℕ} (hK : 0 < K) (u : Fin K → EReal) (i0 : Fin K) :
    minArgmax hK u = i0 ↔
      (∀ j : Fin K, u j ≤ u i0) ∧ (∀ j : Fin K, j < i0 → u j < u i0) := by
  let hneU : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  let M : EReal := Finset.univ.sup' hneU u
  let S := Finset.univ.filter fun i : Fin K => u i = M
  have hne : S.Nonempty := by
    rcases Finset.exists_mem_eq_sup' hneU u with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  have hdef : minArgmax hK u = S.min' hne := rfl
  rw [hdef]
  constructor
  · intro heq
    have hi0_mem : i0 ∈ S := heq ▸ Finset.min'_mem S hne
    have hui0 : u i0 = M := (Finset.mem_filter.mp hi0_mem).2
    refine ⟨fun j => hui0.symm ▸ Finset.le_sup' u (Finset.mem_univ j), fun j hj => ?_⟩
    have hle : u j ≤ u i0 := hui0.symm ▸ Finset.le_sup' u (Finset.mem_univ j)
    refine lt_of_le_of_ne hle fun hEq => ?_
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hEq.trans hui0⟩
    have hmin_le : i0 ≤ j := heq ▸ Finset.min'_le S j hj_mem
    exact not_lt_of_ge hmin_le hj
  · rintro ⟨hmax, hlt⟩
    have hui0 : u i0 = M := by
      apply le_antisymm
      · exact Finset.le_sup' u (Finset.mem_univ i0)
      · exact Finset.sup'_le hneU u fun j _ => hmax j
    have hi0_mem : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hui0⟩
    apply le_antisymm
    · exact Finset.min'_le S i0 hi0_mem
    · refine Finset.le_min' S _ _ fun j hj => ?_
      have huj : u j = u i0 := (Finset.mem_filter.mp hj).2.trans hui0.symm
      by_contra hnot
      push_neg at hnot
      exact (hlt j hnot).ne huj

lemma le_minArgmax {K : ℕ} (hK : 0 < K) (u : Fin K → EReal) (j : Fin K) :
    u j ≤ u (minArgmax hK u) :=
  ((minArgmax_eq_iff hK u (minArgmax hK u)).mp rfl).1 j

lemma measurable_minArgmax {K : ℕ} {α : Type*} [MeasurableSpace α] (hK : 0 < K)
    {U : Fin K → α → EReal} (hU : ∀ i, Measurable (U i)) :
    Measurable (fun x => minArgmax hK (fun i => U i x)) := by
  refine measurable_to_countable' fun i0 => ?_
  have heq : (fun x => minArgmax hK (fun i => U i x)) ⁻¹' {i0} =
      (⋂ j : Fin K, { x | U j x ≤ U i0 x }) ∩
      (⋂ j : Fin K, if j < i0 then { x | U j x < U i0 x } else Set.univ) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_setOf_eq,
      minArgmax_eq_iff hK]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j => by split_ifs with hj <;> [exact h2 j hj; exact trivial]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => ?_⟩
      have := h2 j; rwa [if_pos hj] at this
  rw [heq]
  refine (MeasurableSet.iInter fun j => measurableSet_le (hU j) (hU i0)).inter
    (MeasurableSet.iInter fun j => ?_)
  split_ifs
  · exact measurableSet_lt (hU j) (hU i0)
  · exact MeasurableSet.univ

-- Helper: EReal measurability from preimages of Ioi (a : EReal) for a : ℝ.

lemma measurable_ereal_of_Ioi_real {α : Type*} [MeasurableSpace α] {f : α → EReal}
    (hf : ∀ a : ℝ, MeasurableSet { x | (a : EReal) < f x }) :
    Measurable f := by
  refine measurable_of_Ioi fun c => ?_
  induction c using EReal.rec with
  | bot =>
    have heq : f ⁻¹' Ioi (⊥ : EReal) = ⋃ n : ℕ, { x | (-(n : ℝ) : EReal) < f x } := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_setOf_eq]
      constructor
      · intro hx
        induction hfx : f x using EReal.rec with
        | bot => rw [hfx] at hx; exact absurd hx (lt_irrefl _)
        | top => exact ⟨0, EReal.coe_lt_top _⟩
        | coe r =>
          rcases exists_nat_gt (-r) with ⟨n, hn⟩
          exact ⟨n, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      · rintro ⟨n, hn⟩
        exact lt_trans (EReal.bot_lt_coe _) hn
    rw [heq]
    exact MeasurableSet.iUnion fun n => hf (-(n : ℝ))
  | coe a => exact hf a
  | top =>
    have heq : f ⁻¹' Ioi (⊤ : EReal) = ∅ := by ext x; simp
    rw [heq]; exact MeasurableSet.empty

-- History-based UCB index of arm i at round t (for 1-indexed round t + 1).

noncomputable def histUCB {K t : ℕ} (κ₀ : ℝ) (i : Fin K) (h : Fin t → Fin K × ℝ) : EReal :=
  if histCount h i = 0 then ⊤ else ucbIndex κ₀ (t + 1) (histCount h i) (histEmpirical h i)

-- Lemma 8 (core): Borel measurability of histUCB on the history space Fin t → Fin K × ℝ.

lemma measurable_histUCB {K t : ℕ} {κ₀ : ℝ} (hκ : 1 < κ₀) (i : Fin K) :
    Measurable (fun h : Fin t → Fin K × ℝ => histUCB κ₀ i h) := by
  refine measurable_ereal_of_Ioi_real fun a => ?_
  let E : Finset (Fin t) → Set (Fin t → Fin K × ℝ) := fun I =>
    { h | Finset.univ.filter (fun u : Fin t => (h u).1 = i) = I }
  have hE_meas : ∀ I : Finset (Fin t), MeasurableSet (E I) := by
    intro I
    have heq : E I = (⋂ u ∈ I, { h | (h u).1 = i }) ∩ (⋂ u ∈ Iᶜ, { h | (h u).1 ≠ i }) := by
      ext h
      simp only [E, mem_setOf_eq, mem_inter_iff, mem_iInter, Finset.mem_compl, Finset.ext_iff,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hI
        exact ⟨fun u hu => (hI u).mpr hu, fun u hu hEq => hu ((hI u).mp hEq)⟩
      · rintro ⟨h1, h2⟩ u
        exact ⟨fun hEq => by_contra fun hu => h2 u hu hEq, h1 u⟩
    rw [heq]
    refine (MeasurableSet.biInter (Finset.countable_toSet _) fun u _ =>
      (measurable_fst.comp (measurable_pi_apply u)) (measurableSet_singleton i)).inter
      (MeasurableSet.biInter (Finset.countable_toSet _) fun u _ =>
        ((measurable_fst.comp (measurable_pi_apply u)) (measurableSet_singleton i)).compl)
  have hdecomp : { h : Fin t → Fin K × ℝ | (a : EReal) < histUCB κ₀ i h } =
      ⋃ I : Finset (Fin t),
        if hI : I.card = 0 then E I
        else E I ∩ ⋃ q : { q : ℚ // a < (q : ℝ) },
          { h | (I.card : ℝ≥0∞) *
              D_inf κ₀ (empiricalMeasure (fun r : Fin I.card => (h (I.orderEmbOfFin rfl r)).2)) (q.1 : ℝ) ≤
            ENNReal.ofReal (betaThresh (t + 1) I.card) } := by
    ext h
    simp only [mem_setOf_eq, mem_iUnion]
    let I0 : Finset (Fin t) := Finset.univ.filter fun u : Fin t => (h u).1 = i
    have hI0 : h ∈ E I0 := rfl
    have hemp_eq : ∀ I : Finset (Fin t), h ∈ E I →
        histEmpirical h i =
          empiricalMeasure (fun r : Fin I.card => (h (I.orderEmbOfFin rfl r)).2) := by
      intro I hEI
      have hfilt : Finset.univ.filter (fun u : Fin t => (h u).1 = i) = I := hEI
      unfold histEmpirical empiricalMeasure
      dsimp only
      rw [hfilt]
      congr 1
      have hbij := Finset.sum_nbij (fun r : Fin I.card => I.orderEmbOfFin rfl r)
        (fun r _ => Finset.orderEmbOfFin_mem I rfl r)
        (fun _ _ _ _ hEq => (I.orderEmbOfFin rfl).injective hEq)
        (fun u hu => by
          have hr : u ∈ Set.range (I.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact hu
          rcases hr with ⟨r, hr⟩
          exact ⟨r, Finset.mem_univ r, hr⟩)
        (fun r _ => rfl)
        (f := fun r : Fin I.card => Measure.dirac (h (I.orderEmbOfFin rfl r)).2)
        (g := fun u : Fin t => Measure.dirac (h u).2)
      exact hbij.symm
    constructor
    · intro hlt
      refine ⟨I0, ?_⟩
      by_cases hcard : I0.card = 0
      · rw [dif_pos hcard]; exact hI0
      · rw [dif_neg hcard]
        refine ⟨hI0, ?_⟩
        simp only [histUCB, histCount] at hlt
        change (a : EReal) < if I0.card = 0 then ⊤ else ucbIndex κ₀ (t + 1) I0.card (histEmpirical h i) at hlt
        rw [if_neg hcard, coe_lt_ucbIndex_iff] at hlt
        rcases hlt with ⟨q, haq, hq⟩
        rw [hemp_eq I0 hI0] at hq
        exact mem_iUnion.mpr ⟨⟨q, haq⟩, hq⟩
    · rintro ⟨I, hmem⟩
      by_cases hcard : I.card = 0
      · rw [dif_pos hcard] at hmem
        have hEqI : I0 = I := hmem
        simp only [histUCB, histCount]
        change (a : EReal) < if I0.card = 0 then ⊤ else ucbIndex κ₀ (t + 1) I0.card (histEmpirical h i)
        rw [hEqI, if_pos hcard]
        exact EReal.coe_lt_top a
      · rw [dif_neg hcard] at hmem
        rcases hmem with ⟨hEI, hq_mem⟩
        rcases mem_iUnion.mp hq_mem with ⟨⟨q, haq⟩, hq⟩
        have hEqI : I0 = I := hEI
        simp only [histUCB, histCount]
        change (a : EReal) < if I0.card = 0 then ⊤ else ucbIndex κ₀ (t + 1) I0.card (histEmpirical h i)
        rw [hEqI, if_neg hcard, coe_lt_ucbIndex_iff]
        rw [hemp_eq I hEI]
        exact ⟨q, haq, hq⟩
  rw [hdecomp]
  refine MeasurableSet.iUnion fun I => ?_
  by_cases hcard : I.card = 0
  · rw [dif_pos hcard]; exact hE_meas I
  · rw [dif_neg hcard]
    have hpos : 0 < I.card := Nat.pos_of_ne_zero hcard
    refine (hE_meas I).inter (MeasurableSet.iUnion fun q => ?_)
    have hvec : Measurable (fun h : Fin t → Fin K × ℝ =>
        fun r : Fin I.card => (h (I.orderEmbOfFin rfl r)).2) :=
      measurable_pi_lambda _ fun r => measurable_snd.comp (measurable_pi_apply _)
    have hD_meas : Measurable (fun h : Fin t → Fin K × ℝ =>
        (I.card : ℝ≥0∞) *
          D_inf κ₀ (empiricalMeasure (fun r : Fin I.card => (h (I.orderEmbOfFin rfl r)).2)) (q.1 : ℝ)) :=
      measurable_const.mul ((measurable_D_inf_empirical hκ hpos).comp hvec)
    exact measurableSet_le hD_meas measurable_const

-- The explicit Kurtosis-KL_inf-UCB policy.

noncomputable def kurtosisKLInfUCB {K : ℕ} (hK : 2 ≤ K) {κ₀ : ℝ} (hκ : 1 < κ₀) :
    BanditPolicy K where
  select t h :=
    if ht : t < K then ⟨t, ht⟩
    else minArgmax (by omega : 0 < K) (fun i => histUCB κ₀ i h)
  measurable_select t := by
    by_cases ht : t < K
    · simp only [dif_pos ht]; exact measurable_const
    · simp only [dif_neg ht]
      exact measurable_minArgmax (by omega : 0 < K) fun i => measurable_histUCB hκ i

-- Lemma 8 bundled: history measurability of action and indices for kurtosisKLInfUCB.

theorem lemma8_policy_measurability {K : ℕ} (hK : 2 ≤ K) {κ₀ : ℝ} (hκ : 1 < κ₀)
    {Ω : Type*} (X : Fin K → ℕ → Ω → ℝ) (t : ℕ) :
    Measurable[historyFiltration (kurtosisKLInfUCB hK hκ) X t]
      (action (kurtosisKLInfUCB hK hκ) X t) ∧
    (∀ i : Fin K, Measurable[historyFiltration (kurtosisKLInfUCB hK hκ) X t]
      (fun ω => histUCB κ₀ i (history (kurtosisKLInfUCB hK hκ) X t ω))) :=
  ⟨measurable_action_historyFiltration (kurtosisKLInfUCB hK hκ) X t,
   fun i => (measurable_histUCB hκ i).comp (comap_measurable _)⟩

-- Initialization property: at round t < K, kurtosisKLInfUCB pulls arm t; at t ≥ K, every arm has pullCount ≥ 1.

lemma kurtosisKLInfUCB_action_init {K : ℕ} (hK : 2 ≤ K) {κ₀ : ℝ} (hκ : 1 < κ₀)
    {Ω : Type*} (X : Fin K → ℕ → Ω → ℝ) {t : ℕ} (ht : t < K) (ω : Ω) :
    action (kurtosisKLInfUCB hK hκ) X t ω = ⟨t, ht⟩ := by
  simp only [action, kurtosisKLInfUCB, dif_pos ht]

lemma kurtosisKLInfUCB_action_select {K : ℕ} (hK : 2 ≤ K) {κ₀ : ℝ} (hκ : 1 < κ₀)
    {Ω : Type*} (X : Fin K → ℕ → Ω → ℝ) {t : ℕ} (ht : K ≤ t) (ω : Ω) :
    action (kurtosisKLInfUCB hK hκ) X t ω =
      minArgmax (by omega : 0 < K)
        (fun i => histUCB κ₀ i (history (kurtosisKLInfUCB hK hκ) X t ω)) := by
  simp only [action, kurtosisKLInfUCB, dif_neg (not_lt.mpr ht)]

lemma kurtosisKLInfUCB_pullCount_pos {K : ℕ} (hK : 2 ≤ K) {κ₀ : ℝ} (hκ : 1 < κ₀)
    {Ω : Type*} (X : Fin K → ℕ → Ω → ℝ) (i : Fin K) {t : ℕ} (ht : K ≤ t) (ω : Ω) :
    0 < pullCount (kurtosisKLInfUCB hK hκ) X i t ω := by
  have h1 : 1 ≤ pullCount (kurtosisKLInfUCB hK hκ) X i (i.val + 1) ω := by
    rw [pullCount_succ, kurtosisKLInfUCB_action_init hK hκ X i.isLt ω]
    simp
  have h2 : pullCount (kurtosisKLInfUCB hK hκ) X i (i.val + 1) ω ≤
      pullCount (kurtosisKLInfUCB hK hκ) X i t ω :=
    pullCount_mono _ X i ω (Nat.le_trans (Nat.succ_le_of_lt i.isLt) ht)
  omega

-- ============================================================
-- Section 9: Main Theorem — Asymptotic Optimality & Consistency
-- ============================================================

noncomputable def bestMean {K : ℕ} (hK : 0 < K) (ν : Fin K → Measure ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun i => mean (ν i))

noncomputable def gap {K : ℕ} (hK : 0 < K) (ν : Fin K → Measure ℝ) (i : Fin K) : ℝ :=
  bestMean hK ν - mean (ν i)

lemma gap_nonneg {K : ℕ} (hK : 0 < K) (ν : Fin K → Measure ℝ) (i : Fin K) :
    0 ≤ gap hK ν i :=
  sub_nonneg.mpr (Finset.le_sup' (fun j => mean (ν j)) (Finset.mem_univ i))

lemma exists_optimal_arm {K : ℕ} (hK : 0 < K) (ν : Fin K → Measure ℝ) :
    ∃ astar : Fin K, mean (ν astar) = bestMean hK ν := by
  rcases Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun i => mean (ν i))
    with ⟨astar, _, ha⟩
  exact ⟨astar, ha.symm⟩

noncomputable def expectedPulls {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ) (i : Fin K) (n : ℕ) : ℝ :=
  ∫ ω, (pullCount π X i n ω : ℝ) ∂P

noncomputable def expectedRegret {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (hK : 0 < K) (ν : Fin K → Measure ℝ) (π : BanditPolicy K) (X : Fin K → ℕ → Ω → ℝ)
    (n : ℕ) : ℝ :=
  ∑ i : Fin K, gap hK ν i * expectedPulls P π X i n

noncomputable def bkConstant {K : ℕ} (hK : 0 < K) (κ₀ : ℝ) (ν : Fin K → Measure ℝ) : ℝ :=
  ∑ i : Fin K, if 0 < gap hK ν i then gap hK ν i / (D_inf κ₀ (ν i) (bestMean hK ν)).toReal else 0

-- Step 2 elementary telescoping bound: ∑_{t=2}^n 1 / (t * (1 + log t)^2) ≤ 1.

lemma inv_t_one_add_log_sq_le_diff {t : ℕ} (ht : 2 ≤ t) :
    1 / ((t : ℝ) * (1 + Real.log (t : ℝ)) ^ 2) ≤
      1 / (1 + Real.log ((t - 1 : ℕ) : ℝ)) - 1 / (1 + Real.log (t : ℝ)) := by
  have ht1_ge1 : (1 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
    have : 1 ≤ t - 1 := by omega
    exact_mod_cast this
  have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have hab : ((t - 1 : ℕ) : ℝ) < (t : ℝ) := by rw [hcast]; linarith
  let g : ℝ → ℝ := fun x => 1 / (1 + Real.log x)
  have hderiv : ∀ x ∈ Ioo ((t - 1 : ℕ) : ℝ) (t : ℝ),
      HasDerivAt g (-(1 / (x * (1 + Real.log x) ^ 2))) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by linarith) hx.1.le
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (le_trans ht1_ge1 hx.1.le)
    have hden_pos : 0 < 1 + Real.log x := by linarith
    have h1 : HasDerivAt (fun y => 1 + Real.log y) (1 / x) x := by
      simpa only [zero_add, one_div] using (hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_log hx_pos.ne')
    have h2 : HasDerivAt g (-(1 / x) / (1 + Real.log x) ^ 2) x := by
      simpa [g, one_div] using h1.inv hden_pos.ne'
    convert h2 using 1
    field_simp [hx_pos.ne', hden_pos.ne']
  have hcont : ContinuousOn g (Icc ((t - 1 : ℕ) : ℝ) (t : ℝ)) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by linarith) hx.1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (le_trans ht1_ge1 hx.1)
    have hden_ne : 1 + Real.log x ≠ 0 := by linarith
    exact ((continuousAt_const.add (Real.continuousAt_log hx_pos.ne')).inv₀ hden_ne).continuousWithinAt
      |> fun h => by simpa [g, one_div] using h
  rcases exists_hasDerivAt_eq_slope g _ hab hcont (fun x hx => hderiv x hx) with ⟨c, hc, hslope⟩
  have hdiff_eq : g ((t - 1 : ℕ) : ℝ) - g (t : ℝ) = 1 / (c * (1 + Real.log c) ^ 2) := by
    have hsub1 : (t : ℝ) - ((t - 1 : ℕ) : ℝ) = 1 := by rw [hcast]; ring
    rw [hsub1, div_one] at hslope
    linarith
  rw [show 1 / (1 + Real.log ((t - 1 : ℕ) : ℝ)) - 1 / (1 + Real.log (t : ℝ)) =
      g ((t - 1 : ℕ) : ℝ) - g (t : ℝ) from rfl, hdiff_eq]
  have hc_pos : 0 < c := lt_of_lt_of_le (by linarith) hc.1.le
  have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg (le_trans ht1_ge1 hc.1.le)
  have hlogc_le : Real.log c ≤ Real.log (t : ℝ) := Real.log_le_log hc_pos hc.2.le
  have hden_le : c * (1 + Real.log c) ^ 2 ≤ (t : ℝ) * (1 + Real.log (t : ℝ)) ^ 2 := by
    refine mul_le_mul hc.2.le ?_ (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact one_div_le_one_div_of_le (by positivity) hden_le

lemma sum_inv_t_one_add_log_sq_le_one {K n : ℕ} (hK : 2 ≤ K) :
    ∑ t ∈ Finset.Ico K n, (1 : ℝ) / (((t + 1 : ℕ) : ℝ) * (1 + Real.log ((t + 1 : ℕ) : ℝ)) ^ 2) ≤ 1 := by
  by_cases hKn : K ≤ n
  · have hstep : ∀ t ∈ Finset.Ico K n,
        (1 : ℝ) / (((t + 1 : ℕ) : ℝ) * (1 + Real.log ((t + 1 : ℕ) : ℝ)) ^ 2) ≤
          1 / (1 + Real.log (t : ℝ)) - 1 / (1 + Real.log ((t + 1 : ℕ) : ℝ)) := by
      intro t ht
      have htK : K ≤ t := (Finset.mem_Ico.mp ht).1
      have h := inv_t_one_add_log_sq_le_diff (t := t + 1) (by omega)
      simpa only [Nat.add_sub_cancel] using h
    have hsum_le := Finset.sum_le_sum hstep
    have htele : ∀ m : ℕ, K ≤ m →
        ∑ t ∈ Finset.Ico K m,
          ((1 : ℝ) / (1 + Real.log (t : ℝ)) - 1 / (1 + Real.log ((t + 1 : ℕ) : ℝ))) =
        1 / (1 + Real.log (K : ℝ)) - 1 / (1 + Real.log (m : ℝ)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih]
        ring
    rw [htele n hKn] at hsum_le
    have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK_ge1
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have h1 : (1 : ℝ) / (1 + Real.log (K : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have h2 : (0 : ℝ) ≤ 1 / (1 + Real.log (n : ℝ)) := by positivity
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num

-- Step 3 finite geometric sum bound.

lemma sum_exp_neg_le {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (s0 n : ℕ) :
    ∑ s ∈ Finset.Ico s0 n, C * Real.exp (-c * (s : ℝ)) ≤
      C / (1 - Real.exp (-c)) := by
  have hr_pos : 0 < Real.exp (-c) := Real.exp_pos (-c)
  have hr_lt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mr_pos : 0 < 1 - Real.exp (-c) := sub_pos.mpr hr_lt1
  have hsub : Finset.Ico s0 n ⊆ Finset.range n := fun s hs =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2
  calc ∑ s ∈ Finset.Ico s0 n, C * Real.exp (-c * (s : ℝ))
      ≤ ∑ s ∈ Finset.range n, C * Real.exp (-c * (s : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => by positivity
    _ = C * ∑ s ∈ Finset.range n, (Real.exp (-c)) ^ s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Real.exp_nat_mul]; congr 2; ring
    _ = C * ((1 - (Real.exp (-c)) ^ n) / (1 - Real.exp (-c))) := by
        rw [geom_sum_eq hr_lt1.ne]
        congr 1
        have h1 : ((Real.exp (-c)) ^ n - 1) / (Real.exp (-c) - 1) =
            (1 - (Real.exp (-c)) ^ n) / (1 - Real.exp (-c)) := by
          field_simp [h1mr_pos.ne', (sub_ne_zero.mpr hr_lt1.ne)]
          ring
        exact h1
    _ ≤ C * (1 / (1 - Real.exp (-c))) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ h1mr_pos.le) hC.le
        linarith [pow_nonneg hr_pos.le n]
    _ = C / (1 - Real.exp (-c)) := by ring

-- Step 1 sample-path decomposition for a suboptimal arm i.

lemma sample_path_decomp {K : ℕ} (hK : 2 ≤ K) {κ₀ : ℝ} (hκ : 1 < κ₀)
    {Ω : Type*} (X : Fin K → ℕ → Ω → ℝ) (i astar : Fin K)
    {μstar δ : ℝ} (hδ : 0 < δ) {s0 n : ℕ} (hs0 : 1 ≤ s0) (ω : Ω) :
    (pullCount (kurtosisKLInfUCB hK hκ) X i n ω : ℝ≥0∞) ≤
      (s0 : ℝ≥0∞) +
      (∑ t ∈ Finset.Ico K n,
        ({ ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
            (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar }).indicator
          (fun _ => (1 : ℝ≥0∞)) ω) +
      (∑ s ∈ Finset.Ico s0 n,
        ({ ω' | (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω') (μstar - δ) ≤
            ENNReal.ofReal (betaThresh n s) }).indicator
          (fun _ => (1 : ℝ≥0∞)) ω) := by
  classical
  let π := kurtosisKLInfUCB hK hκ
  let R_all : Finset (Fin n) := Finset.univ.filter fun t : Fin n => action π X t.val ω = i
  have hpc_eq : pullCount π X i n ω = R_all.card := by
    have hact_eq : ∀ t : Fin n, (history π X n ω t).1 = action π X t.val ω := by
      intro t
      -- Prove by induction on n that for t < n, (history n ω t).1 = action t ω.
      have hgen : ∀ m : ℕ, ∀ u : Fin m, (history π X m ω u).1 = action π X u.val ω := by
        intro m
        induction m with
        | zero => intro u; exact Fin.elim0 u
        | succ m ih =>
          intro u
          refine Fin.lastCases ?_ (fun v => ?_) u
          · rw [history_last]; rfl
          · rw [history_castSucc]; exact ih v
      exact hgen n t
    simp only [pullCount, histCount, R_all]
    congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hact_eq]
  -- Partition R_all into early (pullCount < s0), under (t ≥ K, ucb astar < μstar), and over (rest).
  let R_early : Finset (Fin n) := R_all.filter fun t => pullCount π X i t.val ω < s0
  let R_under : Finset (Fin n) := R_all.filter fun t =>
    K ≤ t.val ∧ s0 ≤ pullCount π X i t.val ω ∧
      histUCB κ₀ astar (history π X t.val ω) < (μstar : EReal)
  let R_over : Finset (Fin n) := R_all.filter fun t =>
    K ≤ t.val ∧ s0 ≤ pullCount π X i t.val ω ∧
      (μstar : EReal) ≤ histUCB κ₀ astar (history π X t.val ω)
  have hR_sub : R_all ⊆ R_early ∪ R_under ∪ R_over := by
    intro t ht
    by_cases hlt : pullCount π X i t.val ω < s0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hlt⟩))
    · push_neg at hlt
      have htK : K ≤ t.val := by
        by_contra hltK
        push_neg at hltK
        -- For t < K, action π X t ω = t, so if t ∈ R_all then t = i, and before round i arm i was never pulled.
        have hact : action π X t.val ω = i := (Finset.mem_filter.mp ht).2
        have hti : t.val = i.val := by
          have := kurtosisKLInfUCB_action_init hK hκ X hltK ω
          rw [this] at hact
          exact congrArg Fin.val hact
        have hpc0 : pullCount π X i t.val ω = 0 := by
          have hgen0 : ∀ m : ℕ, m ≤ i.val → pullCount π X i m ω = 0 := by
            intro m hm
            induction m with
            | zero => exact pullCount_zero π X i ω
            | succ m ih =>
              rw [pullCount_succ, ih (Nat.le_of_succ_le hm)]
              have hmK : m < K := lt_of_lt_of_le (Nat.lt_of_succ_le hm) i.isLt.le
              rw [kurtosisKLInfUCB_action_init hK hκ X hmK ω]
              have hne : (⟨m, hmK⟩ : Fin K) ≠ i := fun hEq => by
                have := congrArg Fin.val hEq; dsimp only at this; omega
              simp [hne]
          exact hgen0 t.val (le_of_eq hti)
        omega
      by_cases hu : histUCB κ₀ astar (history π X t.val ω) < (μstar : EReal)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, htK, hlt, hu⟩))
      · push_neg at hu
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, htK, hlt, hu⟩)
  -- Injectivity of t ↦ pullCount π X i t.val ω on R_all.
  have hinj : Set.InjOn (fun t : Fin n => pullCount π X i t.val ω) (R_all : Set (Fin n)) := by
    intro t1 ht1 t2 ht2 hEq
    dsimp only at hEq
    by_contra hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    rcases hlt_or with hlt | hlt
    · have h1 : pullCount π X i t1.val ω + 1 = pullCount π X i (t1.val + 1) ω := by
        rw [pullCount_succ, if_pos (Finset.mem_filter.mp ht1).2]
      have h2 : pullCount π X i (t1.val + 1) ω ≤ pullCount π X i t2.val ω :=
        pullCount_mono π X i ω (Nat.succ_le_of_lt hlt)
      omega
    · have h1 : pullCount π X i t2.val ω + 1 = pullCount π X i (t2.val + 1) ω := by
        rw [pullCount_succ, if_pos (Finset.mem_filter.mp ht2).2]
      have h2 : pullCount π X i (t2.val + 1) ω ≤ pullCount π X i t1.val ω :=
        pullCount_mono π X i ω (Nat.succ_le_of_lt hlt)
      omega
  -- Bound 1: R_early.card ≤ s0.
  have hcard_early : R_early.card ≤ s0 := by
    have hmap : R_early.image (fun t : Fin n => pullCount π X i t.val ω) ⊆ Finset.range s0 := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    have hinj_e : Set.InjOn (fun t : Fin n => pullCount π X i t.val ω) (R_early : Set (Fin n)) :=
      hinj.mono (Finset.filter_subset _ _)
    calc R_early.card
        = (R_early.image (fun t : Fin n => pullCount π X i t.val ω)).card :=
          (Finset.card_image_of_injOn hinj_e).symm
      _ ≤ (Finset.range s0).card := Finset.card_le_card hmap
      _ = s0 := Finset.card_range s0
  -- Bound 2: R_under.card ≤ ∑ t ∈ Ico K n, indicator of UnderEvent t.
  have hcard_under : (R_under.card : ℝ≥0∞) ≤
      ∑ t ∈ Finset.Ico K n,
        ({ ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
            (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar }).indicator
          (fun _ => (1 : ℝ≥0∞)) ω := by
    let T_under : Finset ℕ := (Finset.Ico K n).filter fun t =>
      ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
        (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω) μstar
    have hsub_u : R_under.image Fin.val ⊆ T_under := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨tf, htf, rfl⟩
      rcases Finset.mem_filter.mp htf with ⟨_, htK, _, hucb_lt⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨htK, tf.isLt⟩, ?_⟩
      let s := pullCount π X astar tf.val ω
      have hs_pos : 0 < s := kurtosisKLInfUCB_pullCount_pos hK hκ X astar htK ω
      refine ⟨s, hs_pos, ?_⟩
      have hucb_eq : histUCB κ₀ astar (history π X tf.val ω) =
          ucbIndex κ₀ (tf.val + 1) s (empiricalTape (X astar) s ω) := by
        unfold histUCB
        change (if s = 0 then ⊤ else ucbIndex κ₀ (tf.val + 1) s (histEmpirical (history π X tf.val ω) astar)) = _
        rw [if_neg hs_pos.ne', histEmpirical_history_eq_empiricalTape]
      rw [hucb_eq] at hucb_lt
      exact ucbIndex_lt_coe_imp hucb_lt
    have hle_nat : R_under.card ≤ T_under.card := by
      calc R_under.card = (R_under.image Fin.val).card :=
            (Finset.card_image_of_injective R_under Fin.val_injective).symm
        _ ≤ T_under.card := Finset.card_le_card hsub_u
    calc (R_under.card : ℝ≥0∞) ≤ (T_under.card : ℝ≥0∞) := Nat.cast_le.mpr hle_nat
      _ = ∑ t ∈ Finset.Ico K n,
            ({ ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
                (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar }).indicator
              (fun _ => (1 : ℝ≥0∞)) ω := by
          simp only [T_under, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
            Nat.cast_zero]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases h : ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
              (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω) μstar <;>
            simp [h]
  -- Bound 3: R_over.card ≤ ∑ s ∈ Ico s0 n, indicator of OverEvent s.
  have hcard_over : (R_over.card : ℝ≥0∞) ≤
      ∑ s ∈ Finset.Ico s0 n,
        ({ ω' | (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω') (μstar - δ) ≤
            ENNReal.ofReal (betaThresh n s) }).indicator
          (fun _ => (1 : ℝ≥0∞)) ω := by
    let S_over : Finset ℕ := (Finset.Ico s0 n).filter fun s =>
      (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω) (μstar - δ) ≤
        ENNReal.ofReal (betaThresh n s)
    have hsub_o : R_over.image (fun t : Fin n => pullCount π X i t.val ω) ⊆ S_over := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨tf, htf, rfl⟩
      rcases Finset.mem_filter.mp htf with ⟨htR, htK, hs_ge, hucb_astar⟩
      have hact : action π X tf.val ω = i := (Finset.mem_filter.mp htR).2
      have hs_lt : pullCount π X i tf.val ω < n :=
        lt_of_le_of_lt (pullCount_le π X i tf.val ω) tf.isLt
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hs_ge, hs_lt⟩, ?_⟩
      have hucb_i_ge : (μstar : EReal) ≤ histUCB κ₀ i (history π X tf.val ω) := by
        have hmax := le_minArgmax (by omega : 0 < K)
          (fun j => histUCB κ₀ j (history π X tf.val ω)) astar
        rw [← kurtosisKLInfUCB_action_select hK hκ X htK ω, hact] at hmax
        exact le_trans hucb_astar hmax
      have hs_pos : 0 < pullCount π X i tf.val ω := lt_of_lt_of_le hs0 hs_ge
      have hucb_eq : histUCB κ₀ i (history π X tf.val ω) =
          ucbIndex κ₀ (tf.val + 1) (pullCount π X i tf.val ω)
            (empiricalTape (X i) (pullCount π X i tf.val ω) ω) := by
        unfold histUCB
        change (if pullCount π X i tf.val ω = 0 then ⊤
          else ucbIndex κ₀ (tf.val + 1) (pullCount π X i tf.val ω)
            (histEmpirical (history π X tf.val ω) i)) = _
        rw [if_neg hs_pos.ne', histEmpirical_history_eq_empiricalTape]
      rw [hucb_eq] at hucb_i_ge
      have hlt_md : ((μstar - δ : ℝ) : EReal) <
          ucbIndex κ₀ (tf.val + 1) (pullCount π X i tf.val ω)
            (empiricalTape (X i) (pullCount π X i tf.val ω) ω) :=
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hucb_i_ge
      rw [coe_lt_ucbIndex_iff] at hlt_md
      rcases hlt_md with ⟨q, hq_gt, hq_le⟩
      have hmono_m := mul_le_mul_left'
        (D_inf_mono_m (κ₀ := κ₀) (ν := empiricalTape (X i) (pullCount π X i tf.val ω) ω) hq_gt.le)
        (pullCount π X i tf.val ω : ℝ≥0∞)
      have hmono_t : ENNReal.ofReal (betaThresh (tf.val + 1) (pullCount π X i tf.val ω)) ≤
          ENNReal.ofReal (betaThresh n (pullCount π X i tf.val ω)) :=
        ENNReal.ofReal_le_ofReal (betaThresh_mono_t (Nat.succ_pos _) (Nat.succ_le_of_lt tf.isLt))
      exact le_trans hmono_m (le_trans hq_le hmono_t)
    have hinj_o : Set.InjOn (fun t : Fin n => pullCount π X i t.val ω) (R_over : Set (Fin n)) :=
      hinj.mono (Finset.filter_subset _ _)
    have hle_nat : R_over.card ≤ S_over.card := by
      calc R_over.card = (R_over.image (fun t : Fin n => pullCount π X i t.val ω)).card :=
            (Finset.card_image_of_injOn hinj_o).symm
        _ ≤ S_over.card := Finset.card_le_card hsub_o
    calc (R_over.card : ℝ≥0∞) ≤ (S_over.card : ℝ≥0∞) := Nat.cast_le.mpr hle_nat
      _ = ∑ s ∈ Finset.Ico s0 n,
            ({ ω' | (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω') (μstar - δ) ≤
                ENNReal.ofReal (betaThresh n s) }).indicator
              (fun _ => (1 : ℝ≥0∞)) ω := by
          simp only [S_over, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
            Nat.cast_zero]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases h : (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω) (μstar - δ) ≤
              ENNReal.ofReal (betaThresh n s) <;> simp [h]
  have hcard_total : R_all.card ≤ R_early.card + R_under.card + R_over.card := by
    calc R_all.card ≤ (R_early ∪ R_under ∪ R_over).card := Finset.card_le_card hR_sub
      _ ≤ (R_early ∪ R_under).card + R_over.card := Finset.card_union_le _ _
      _ ≤ R_early.card + R_under.card + R_over.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  rw [hpc_eq]
  calc (R_all.card : ℝ≥0∞)
      ≤ ((R_early.card + R_under.card + R_over.card : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hcard_total
    _ = (R_early.card : ℝ≥0∞) + (R_under.card : ℝ≥0∞) + (R_over.card : ℝ≥0∞) := by push_cast; rfl
    _ ≤ (s0 : ℝ≥0∞) + _ + _ :=
        add_le_add (add_le_add (Nat.cast_le.mpr hcard_early) hcard_under) hcard_over

-- Expected pull bound for a single suboptimal arm i (Steps 1–4 of Theorem 9).

lemma expectedPulls_suboptimal_bound {K : ℕ} (hK : 2 ≤ K) {κ₀ : ℝ} (hκ : 1 < κ₀)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin K → Measure ℝ} (hν : ∀ j, InKurtosisClass κ₀ (ν j))
    {X : Fin K → ℕ → Ω → ℝ}
    (hX_meas : ∀ j r, Measurable (X j r))
    (hX_indep : ∀ j, iIndepFun (X j) P)
    (hX_law : ∀ j r, P.map (X j r) = ν j)
    {i : Fin K} (_hi : 0 < gap (by omega : 0 < K) ν i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_lt : δ < gap (by omega : 0 < K) ν i)
    {ε : ℝ} (hε0 : 0 < ε)
    (hε_lt : ε < (D_inf κ₀ (ν i) (bestMean (by omega : 0 < K) ν - δ)).toReal / 4) :
    ∃ (S1 : ℕ) (Bconst : ℝ), 1 ≤ S1 ∧ 0 ≤ Bconst ∧
      ∀ n : ℕ, K + 1 ≤ n →
        expectedPulls P (kurtosisKLInfUCB hK hκ) X i n ≤
          ((max S1 (Nat.ceil ((Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) /
            ((D_inf κ₀ (ν i) (bestMean (by omega : 0 < K) ν - δ)).toReal - 2 * ε))) : ℕ) : ℝ) +
          1 + Bconst := by
  have hK0 : 0 < K := by omega
  rcases exists_optimal_arm hK0 ν with ⟨astar, hastar⟩
  let μstar : ℝ := bestMean hK0 ν
  let dδ : ℝ := (D_inf κ₀ (ν i) (μstar - δ)).toReal
  have hm_lt : mean (ν i) < μstar - δ := by
    have : gap hK0 ν i = μstar - mean (ν i) := rfl
    linarith
  have hdδ_pos_enn := lemma5_positivity hκ (hν i) hm_lt
  have hdδ_lt_top : D_inf κ₀ (ν i) (μstar - δ) < ⊤ :=
    lt_of_le_of_lt hdδ_pos_enn.2 ENNReal.ofReal_lt_top
  have hdδ_pos : 0 < dδ := ENNReal.toReal_pos hdδ_pos_enn.1.ne' hdδ_lt_top.ne
  have hdδ_sub_pos : 0 < dδ - 2 * ε := by linarith
  -- Choose S1 ≥ 1 such that 3 * log (s + 1) / s ≤ ε for all s ≥ S1.
  have hlim_log : Tendsto (fun s : ℕ => 3 * Real.log ((s : ℝ) + 1) / (s : ℝ)) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (-1) 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ => 3 * (Real.log x ^ 1 / (1 * x + -1))) atTop (nhds (3 * 0)) :=
      tendsto_const_nhds.mul h1
    rw [mul_zero] at h2
    have h3 : Tendsto (fun s : ℕ => ((s : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h4 := h2.comp h3
    refine h4.congr' (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, pow_one, one_mul]
    ring
  rcases (hlim_log.eventually (Iio_mem_nhds hε0)).exists_forall_of_atTop with ⟨S1_raw, hS1_raw⟩
  let S1 : ℕ := max 1 S1_raw
  have hS1_ge1 : 1 ≤ S1 := le_max_left _ _
  have hS1_bound : ∀ s : ℕ, S1 ≤ s → 3 * Real.log ((s : ℝ) + 1) / (s : ℝ) ≤ ε := fun s hs =>
    (hS1_raw s (le_trans (le_max_right _ _) hs)).le
  -- Theorem 7 constants for arm i at μstar - δ with slack ε.
  rcases theorem7_exp_lower_tail hκ (hν i) hm_lt hε0 (hX_meas i) (hX_indep i) (hX_law i) with
    ⟨Ci, ci, hCi_pos, hci_pos, hT7⟩
  let Bconst : ℝ := Ci / (1 - Real.exp (-ci))
  have hBconst_nn : 0 ≤ Bconst := by
    have : Real.exp (-ci) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact div_nonneg hCi_pos.le (by linarith)
  refine ⟨S1, Bconst, hS1_ge1, hBconst_nn, fun n hn => ?_⟩
  let s0 : ℕ := max S1 (Nat.ceil ((Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) /
    (dδ - 2 * ε)))
  have hs0_ge1 : 1 ≤ s0 := le_trans hS1_ge1 (le_max_left _ _)
  classical
  let π := kurtosisKLInfUCB hK hκ
  -- Integrate the sample-path bound in ℝ≥0∞ via lintegral.
  have hUnder_meas : ∀ t : ℕ, MeasurableSet
      { ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
          (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar } := by
    intro t
    have heq : { ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
          (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar } =
        ⋃ s : ℕ, { ω' | 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
          (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar } := by
      ext ω; simp
    rw [heq]
    refine MeasurableSet.iUnion fun s => ?_
    by_cases hs : 0 < s
    · have h1 : { ω' | 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
          (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar } =
          { ω' | ENNReal.ofReal (betaThresh (t + 1) s) ≤
            (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar } := by
        ext ω; simp [hs]
      rw [h1]
      exact measurableSet_le measurable_const
        (measurable_const.mul (measurable_D_inf_empiricalTape (hX_meas astar) hκ hs))
    · have h1 : { ω' | 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
          (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar } = ∅ := by
        ext ω; simp [hs]
      rw [h1]; exact MeasurableSet.empty
  have hOver_meas : ∀ s ∈ Finset.Ico s0 n, MeasurableSet
      { ω' | (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω') (μstar - δ) ≤
          ENNReal.ofReal (betaThresh n s) } := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs0_ge1 (Finset.mem_Ico.mp hs).1
    exact measurableSet_le
      (measurable_const.mul (measurable_D_inf_empiricalTape (hX_meas i) hκ hs_pos))
      measurable_const
  have hlin_bound : ∫⁻ ω, (pullCount π X i n ω : ℝ≥0∞) ∂P ≤
      (s0 : ℝ≥0∞) +
      (∑ t ∈ Finset.Ico K n,
        P { ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
            (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar }) +
      (∑ s ∈ Finset.Ico s0 n,
        P { ω' | (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω') (μstar - δ) ≤
            ENNReal.ofReal (betaThresh n s) }) := by
    have hpt := lintegral_mono (μ := P) fun ω =>
      sample_path_decomp (μstar := μstar) hK hκ X i astar hδ0 hs0_ge1 (n := n) ω
    refine le_trans hpt ?_
    have hm1 : Measurable (fun ω => ∑ t ∈ Finset.Ico K n,
        ({ ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
            (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar }).indicator
          (fun _ => (1 : ℝ≥0∞)) ω) :=
      Finset.measurable_sum _ fun t _ => measurable_const.indicator (hUnder_meas t)
    have hsum1 : ∫⁻ ω, (∑ t ∈ Finset.Ico K n,
        ({ ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
            (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar }).indicator
          (fun _ => (1 : ℝ≥0∞)) ω) ∂P =
        ∑ t ∈ Finset.Ico K n,
          P { ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
              (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar } := by
      rw [lintegral_finset_sum (Finset.Ico K n) fun t _ => measurable_const.indicator (hUnder_meas t)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [lintegral_indicator (hUnder_meas t), setLIntegral_const, one_mul]
    have hsum2 : ∫⁻ ω, (∑ s ∈ Finset.Ico s0 n,
        ({ ω' | (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω') (μstar - δ) ≤
            ENNReal.ofReal (betaThresh n s) }).indicator
          (fun _ => (1 : ℝ≥0∞)) ω) ∂P =
        ∑ s ∈ Finset.Ico s0 n,
          P { ω' | (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω') (μstar - δ) ≤
              ENNReal.ofReal (betaThresh n s) } := by
      rw [lintegral_finset_sum' (Finset.Ico s0 n) fun s hs =>
        (measurable_const.indicator (hOver_meas s hs)).aemeasurable]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [lintegral_indicator (hOver_meas s hs), setLIntegral_const, one_mul]
    rw [lintegral_add_left (measurable_const.add hm1), lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one, hsum1, hsum2]
  -- Bound each optimal-arm underestimation probability by Theorem 6.
  have hsum_under : ∑ t ∈ Finset.Ico K n,
      P { ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
          (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar } ≤ 1 := by
    have hterm : ∀ t ∈ Finset.Ico K n,
        P { ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
            (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar } ≤
          ENNReal.ofReal (1 / (((t + 1 : ℕ) : ℝ) * (1 + Real.log ((t + 1 : ℕ) : ℝ)) ^ 2)) := by
      intro t ht
      have htK : K ≤ t := (Finset.mem_Ico.mp ht).1
      have ht1_ge2 : (2 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ t + 1)
      have hlogt_pos : 0 < Real.log ((t + 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
      let x : ℝ := Real.log ((t + 1 : ℕ) : ℝ) + 2 * Real.log (1 + Real.log ((t + 1 : ℕ) : ℝ))
      have hx_pos : 0 < x := by
        have : 0 < Real.log (1 + Real.log ((t + 1 : ℕ) : ℝ)) := Real.log_pos (by linarith)
        simp only [x]; linarith
      have hT6 := theorem6_anytime_upper_tail hκ (hν astar) (hX_meas astar) (hX_indep astar)
        (hX_law astar) hx_pos
      have hset_eq : { ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
            (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar } =
          { ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (x + 3 * Real.log ((s : ℝ) + 1) + 1) ≤
            (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') (mean (ν astar)) } := by
        ext ω; simp only [mem_setOf_eq, hastar, μstar, betaThresh, x]
      rw [hset_eq]
      refine le_trans hT6 (ENNReal.ofReal_le_ofReal ?_)
      have hexp_eq : Real.exp (-x) =
          1 / (((t + 1 : ℕ) : ℝ) * (1 + Real.log ((t + 1 : ℕ) : ℝ)) ^ 2) := by
        have h2 : Real.exp (2 * Real.log (1 + Real.log ((t + 1 : ℕ) : ℝ))) =
            (1 + Real.log ((t + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [show (2 : ℝ) * Real.log (1 + Real.log ((t + 1 : ℕ) : ℝ)) =
            ((2 : ℕ) : ℝ) * Real.log (1 + Real.log ((t + 1 : ℕ) : ℝ)) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith)]
        simp only [x, neg_add, Real.exp_add, Real.exp_neg,
          Real.exp_log (by linarith : (0 : ℝ) < ((t + 1 : ℕ) : ℝ)), h2]
        field_simp [(by linarith : ((t + 1 : ℕ) : ℝ) ≠ 0), (by linarith : 1 + Real.log ((t + 1 : ℕ) : ℝ) ≠ 0)]
      exact le_of_eq hexp_eq
    calc ∑ t ∈ Finset.Ico K n,
            P { ω' | ∃ s : ℕ, 0 < s ∧ ENNReal.ofReal (betaThresh (t + 1) s) ≤
                (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X astar) s ω') μstar }
        ≤ ∑ t ∈ Finset.Ico K n,
            ENNReal.ofReal (1 / (((t + 1 : ℕ) : ℝ) * (1 + Real.log ((t + 1 : ℕ) : ℝ)) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (∑ t ∈ Finset.Ico K n,
            1 / (((t + 1 : ℕ) : ℝ) * (1 + Real.log ((t + 1 : ℕ) : ℝ)) ^ 2)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro t ht
          have : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t
          have : 0 ≤ Real.log ((t + 1 : ℕ) : ℝ) := Real.log_nonneg this
          positivity
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (sum_inv_t_one_add_log_sq_le_one hK)
      _ = 1 := ENNReal.ofReal_one
  -- Bound each suboptimal-arm overestimation probability by Theorem 7.
  have hsum_over : ∑ s ∈ Finset.Ico s0 n,
      P { ω' | (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω') (μstar - δ) ≤
          ENNReal.ofReal (betaThresh n s) } ≤ ENNReal.ofReal Bconst := by
    have hterm : ∀ s ∈ Finset.Ico s0 n,
        P { ω' | (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω') (μstar - δ) ≤
            ENNReal.ofReal (betaThresh n s) } ≤
          ENNReal.ofReal (Ci * Real.exp (-ci * (s : ℝ))) := by
      intro s hs
      have hs_ge : s0 ≤ s := (Finset.mem_Ico.mp hs).1
      have hs_pos : 0 < s := lt_of_lt_of_le hs0_ge1 hs_ge
      have hs_pos_r : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
      have hbeta_div : betaThresh n s / (s : ℝ) ≤ dδ - ε := by
        have h1 : 3 * Real.log ((s : ℝ) + 1) / (s : ℝ) ≤ ε :=
          hS1_bound s (le_trans (le_max_left _ _) hs_ge)
        have h2 : (Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / (s : ℝ) ≤ dδ - 2 * ε := by
          have hceil : (Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / (dδ - 2 * ε) ≤ (s : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hs_ge)
          rw [div_le_iff₀ hs_pos_r]
          have := (div_le_iff₀ hdδ_sub_pos).mp hceil
          linarith
        have hsplit : betaThresh n s / (s : ℝ) =
            (Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / (s : ℝ) +
            3 * Real.log ((s : ℝ) + 1) / (s : ℝ) := by
          unfold betaThresh; ring
        linarith
      have hsub_s : { ω' | (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω') (μstar - δ) ≤
            ENNReal.ofReal (betaThresh n s) } ⊆
          { ω' | D_inf κ₀ (empiricalTape (X i) s ω') (μstar - δ) ≤ ENNReal.ofReal (dδ - ε) } := by
        intro ω hω
        simp only [mem_setOf_eq] at hω ⊢
        have h1 : (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω) (μstar - δ) ≤
            (s : ℝ≥0∞) * ENNReal.ofReal (dδ - ε) := by
          refine le_trans hω ?_
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hs_pos_r.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have := (div_le_iff₀ hs_pos_r).mp hbeta_div
          linarith
        exact (ENNReal.mul_le_mul_left (by exact_mod_cast hs_pos.ne') (ENNReal.natCast_ne_top s)).mp h1
      exact le_trans (measure_mono hsub_s) (hT7 s hs_pos)
    calc ∑ s ∈ Finset.Ico s0 n,
            P { ω' | (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape (X i) s ω') (μstar - δ) ≤
                ENNReal.ofReal (betaThresh n s) }
        ≤ ∑ s ∈ Finset.Ico s0 n, ENNReal.ofReal (Ci * Real.exp (-ci * (s : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (∑ s ∈ Finset.Ico s0 n, Ci * Real.exp (-ci * (s : ℝ))) :=
          (ENNReal.ofReal_sum_of_nonneg fun s _ => by positivity).symm
      _ ≤ ENNReal.ofReal Bconst := ENNReal.ofReal_le_ofReal (sum_exp_neg_le hCi_pos hci_pos s0 n)
  -- Convert lintegral bound to Bochner integral expectedPulls.
  have htot_enn : ∫⁻ ω, (pullCount π X i n ω : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((s0 : ℝ) + 1 + Bconst) := by
    refine le_trans hlin_bound ?_
    have h1 := add_le_add (add_le_add_left hsum_under (s0 : ℝ≥0∞)) hsum_over
    refine le_trans h1 ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (Nat.cast_nonneg s0) zero_le_one,
      ← ENNReal.ofReal_add (by positivity) hBconst_nn]
  have hint_pc : Integrable (fun ω => (pullCount π X i n ω : ℝ)) P := by
    refine (integrable_const (n : ℝ)).mono'
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_pullCount π hX_meas i n)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (pullCount_le π X i n ω)
  have heq_toReal : expectedPulls P π X i n =
      (∫⁻ ω, (pullCount π X i n ω : ℝ≥0∞) ∂P).toReal := by
    unfold expectedPulls
    have hofReal := ofReal_integral_eq_lintegral_ofReal hint_pc (ae_of_all _ fun ω => Nat.cast_nonneg _)
    have hfun : (fun ω => ENNReal.ofReal (pullCount π X i n ω : ℝ)) =
        fun ω => (pullCount π X i n ω : ℝ≥0∞) := by
      ext ω; exact ENNReal.ofReal_natCast _
    rw [hfun] at hofReal
    rw [← hofReal, ENNReal.toReal_ofReal (integral_nonneg fun _ => Nat.cast_nonneg _)]
  rw [heq_toReal]
  have hle_toReal := (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htot_enn) ENNReal.ofReal_ne_top).mpr htot_enn
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle_toReal

-- Asymptotic limit: s0(n) / log n → 1 / (dδ - 2ε).

lemma tendsto_s0_div_log {S1 : ℕ} {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ =>
        ((max S1 (Nat.ceil ((Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / a)) : ℕ) : ℝ) /
        Real.log (n : ℝ))
      atTop (nhds (1 / a)) := by
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_div : Tendsto (fun n : ℕ => Real.log (1 + Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (-1) 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ => 1 + Real.log (n : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop hlog_atTop
    have h3 := h1.comp h2
    refine h3.congr' ?_
    filter_upwards [hlog_atTop.eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, pow_one, one_mul]
    congr 1; ring
  have hinv_log : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hS1_div : Tendsto (fun n : ℕ => (S1 : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hinner : Tendsto (fun n : ℕ =>
      ((Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / a) / Real.log (n : ℝ))
      atTop (nhds (1 / a)) := by
    have hlim : Tendsto (fun n : ℕ =>
        (1 + 2 * (Real.log (1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) + 1 / Real.log (n : ℝ)) / a)
        atTop (nhds ((1 + 2 * 0 + 0) / a)) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hloglog_div)).add hinv_log).div_const a
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hlog_atTop.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne', ha.ne']
  have hinner_add : Tendsto (fun n : ℕ =>
      ((Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / a) / Real.log (n : ℝ) +
      1 / Real.log (n : ℝ)) atTop (nhds (1 / a)) := by
    simpa only [add_zero] using hinner.add hinv_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinner hinner_add ?_ ?_
  · filter_upwards [hlog_atTop.eventually_gt_atTop 0] with n hn
    refine div_le_div_of_nonneg_right ?_ hn.le
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right S1 _)
  · filter_upwards [hlog_atTop.eventually_gt_atTop (max 1 ((S1 : ℝ) * a))] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hn.le)
    have hS1_le : (S1 : ℝ) ≤ (Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / a := by
      have h1 : (S1 : ℝ) * a ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hn.le
      have h2 : 0 ≤ Real.log (1 + Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
      rw [le_div_iff₀ ha]
      linarith
    have hmax_eq : ((max S1 (Nat.ceil ((Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / a)) : ℕ) : ℝ) =
        ((Nat.ceil ((Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / a) : ℕ) : ℝ) := by
      have hle : S1 ≤ Nat.ceil ((Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / a) :=
        Nat.cast_le (α := ℝ).mp (le_trans hS1_le (Nat.le_ceil _))
      rw [max_eq_right hle]
    rw [hmax_eq]
    have hceil_lt : ((Nat.ceil ((Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / a) : ℕ) : ℝ) ≤
        (Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / a + 1 := by
      have hnn : 0 ≤ (Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / a := by
        have : 0 ≤ Real.log (1 + Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
        positivity
      exact (Nat.ceil_lt_add_one hnn).le
    rw [← add_div]
    exact div_le_div_of_nonneg_right hceil_lt hlog_pos.le

-- Per-arm asymptotic optimality: limsup (expectedPulls / log n) ≤ 1 / D_inf(ν i, μstar).

lemma limsup_expectedPulls_div_log_le {K : ℕ} (hK : 2 ≤ K) {κ₀ : ℝ} (hκ : 1 < κ₀)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin K → Measure ℝ} (hν : ∀ j, InKurtosisClass κ₀ (ν j))
    {X : Fin K → ℕ → Ω → ℝ}
    (hX_meas : ∀ j r, Measurable (X j r))
    (hX_indep : ∀ j, iIndepFun (X j) P)
    (hX_law : ∀ j r, P.map (X j r) = ν j)
    {i : Fin K} (hi : 0 < gap (by omega : 0 < K) ν i) :
    limsup (fun n : ℕ => expectedPulls P (kurtosisKLInfUCB hK hκ) X i n / Real.log (n : ℝ)) atTop ≤
      1 / (D_inf κ₀ (ν i) (bestMean (by omega : 0 < K) ν)).toReal := by
  have hK0 : 0 < K := by omega
  let μstar : ℝ := bestMean hK0 ν
  have hm_lt : mean (ν i) < μstar := by
    have : gap hK0 ν i = μstar - mean (ν i) := rfl; linarith
  have hD_pos_enn := lemma5_positivity hκ (hν i) hm_lt
  have hD_lt_top : D_inf κ₀ (ν i) μstar < ⊤ := lt_of_le_of_lt hD_pos_enn.2 ENNReal.ofReal_lt_top
  have hD_pos : 0 < (D_inf κ₀ (ν i) μstar).toReal :=
    ENNReal.toReal_pos hD_pos_enn.1.ne' hD_lt_top.ne
  -- Show for every η > 0, eventually expectedPulls / log n ≤ 1 / D + η.
  have hbound_eps : ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        expectedPulls P (kurtosisKLInfUCB hK hκ) X i n / Real.log (n : ℝ) ≤
          1 / (D_inf κ₀ (ν i) μstar).toReal + η := by
    intro η hη
    -- By continuity of m ↦ (D_inf κ₀ (ν i) m).toReal at μstar, pick δ ∈ (0, gap i) so 1 / dδ < 1 / D + η / 3.
    have hcont_D : Continuous (D_inf κ₀ (ν i)) := (lemma5_continuity hκ (hν i)).2
    have hcont_toReal : ContinuousAt (fun m => (D_inf κ₀ (ν i) m).toReal) μstar :=
      (ENNReal.continuousAt_toReal hD_lt_top.ne).comp hcont_D.continuousAt
    have hcont_inv : ContinuousAt (fun m => 1 / (D_inf κ₀ (ν i) m).toReal) μstar :=
      continuousAt_const.div hcont_toReal hD_pos.ne'
    have hnhds : ∀ᶠ m in nhds μstar,
        1 / (D_inf κ₀ (ν i) m).toReal < 1 / (D_inf κ₀ (ν i) μstar).toReal + η / 3 :=
      hcont_inv.eventually (Iio_mem_nhds (by linarith))
    rw [Metric.eventually_nhds_iff] at hnhds
    rcases hnhds with ⟨r_m, hr_m, hrm_prop⟩
    let δ : ℝ := min (gap hK0 ν i / 2) (r_m / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hi) (half_pos hr_m)
    have hδ_lt : δ < gap hK0 ν i := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hi)
    have hinv_δ : 1 / (D_inf κ₀ (ν i) (μstar - δ)).toReal <
        1 / (D_inf κ₀ (ν i) μstar).toReal + η / 3 := by
      refine hrm_prop ?_
      rw [Real.dist_eq, show μstar - δ - μstar = -δ by ring, abs_neg, abs_of_pos hδ0]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_m)
    let dδ : ℝ := (D_inf κ₀ (ν i) (μstar - δ)).toReal
    have hm_lt_δ : mean (ν i) < μstar - δ := by
      have : gap hK0 ν i = μstar - mean (ν i) := rfl; linarith
    have hdδ_pos_enn := lemma5_positivity hκ (hν i) hm_lt_δ
    have hdδ_lt_top : D_inf κ₀ (ν i) (μstar - δ) < ⊤ :=
      lt_of_le_of_lt hdδ_pos_enn.2 ENNReal.ofReal_lt_top
    have hdδ_pos : 0 < dδ := ENNReal.toReal_pos hdδ_pos_enn.1.ne' hdδ_lt_top.ne
    -- Pick ε ∈ (0, dδ / 4) so 1 / (dδ - 2ε) < 1 / dδ + η / 3.
    have hcont_ε : ContinuousAt (fun e : ℝ => 1 / (dδ - 2 * e)) 0 :=
      continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (by simpa using hdδ_pos.ne')
    have hnhds_ε : ∀ᶠ e in nhds (0 : ℝ), 1 / (dδ - 2 * e) < 1 / dδ + η / 3 :=
      hcont_ε.eventually (Iio_mem_nhds (by simp; linarith))
    rw [Metric.eventually_nhds_iff] at hnhds_ε
    rcases hnhds_ε with ⟨r_e, hr_e, hre_prop⟩
    let ε : ℝ := min (dδ / 8) (r_e / 2)
    have hε0 : 0 < ε := lt_min (by positivity) (half_pos hr_e)
    have hε_lt : ε < dδ / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hinv_ε : 1 / (dδ - 2 * ε) < 1 / dδ + η / 3 := by
      refine hre_prop ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_e)
    -- Apply expectedPulls_suboptimal_bound.
    rcases expectedPulls_suboptimal_bound hK hκ hν hX_meas hX_indep hX_law hi hδ0 hδ_lt hε0 hε_lt with
      ⟨S1, Bconst, _, _, hbound⟩
    have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hs0_lim := tendsto_s0_div_log (S1 := S1) (a := dδ - 2 * ε) (by linarith)
    have hconst_lim : Tendsto (fun n : ℕ => (1 + Bconst) / Real.log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    have hrhs_lim : Tendsto (fun n : ℕ =>
        ((max S1 (Nat.ceil ((Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / (dδ - 2 * ε))) : ℕ) : ℝ) /
          Real.log (n : ℝ) + (1 + Bconst) / Real.log (n : ℝ))
        atTop (nhds (1 / (dδ - 2 * ε))) := by
      simpa only [add_zero] using hs0_lim.add hconst_lim
    filter_upwards [eventually_ge_atTop (K + 1), hlog_atTop.eventually_gt_atTop 0,
      hrhs_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ (by positivity : 0 < η / 3)))] with
      n hn hlog_pos hrhs_lt
    have h1 := hbound n hn
    have h2 : expectedPulls P (kurtosisKLInfUCB hK hκ) X i n / Real.log (n : ℝ) ≤
        ((max S1 (Nat.ceil ((Real.log (n : ℝ) + 2 * Real.log (1 + Real.log (n : ℝ)) + 1) / (dδ - 2 * ε))) : ℕ) : ℝ) /
          Real.log (n : ℝ) + (1 + Bconst) / Real.log (n : ℝ) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hlog_pos.le
      linarith
    linarith
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ => expectedPulls P (kurtosisKLInfUCB hK hκ) X i n / Real.log (n : ℝ)) := by
    refine ⟨0, fun a ha => ?_⟩
    rcases ((eventually_map.mp ha).and (eventually_ge_atTop 2)).exists with ⟨n, hn_le, hn2⟩
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hnn : 0 ≤ expectedPulls P (kurtosisKLInfUCB hK hκ) X i n :=
      integral_nonneg fun _ => Nat.cast_nonneg _
    exact le_trans (div_nonneg hnn hlog_pos.le) hn_le
  refine le_of_forall_pos_le_add fun η hη => ?_
  exact limsup_le_of_le hcobdd (hbound_eps η hη)

-- Theorem 9 (per-arm independence version): exact Burnetas–Katehakis upper bound + consistency.

theorem theorem9_per_arm_indep {K : ℕ} (hK : 2 ≤ K) {κ₀ : ℝ} (hκ : 1 < κ₀)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin K → Measure ℝ} (hν : ∀ j, InKurtosisClass κ₀ (ν j))
    {X : Fin K → ℕ → Ω → ℝ}
    (hX_meas : ∀ j r, Measurable (X j r))
    (hX_indep : ∀ j, iIndepFun (X j) P)
    (hX_law : ∀ j r, P.map (X j r) = ν j) :
    (limsup (fun n : ℕ => expectedRegret P (by omega : 0 < K) ν
        (kurtosisKLInfUCB hK hκ) X n / Real.log (n : ℝ)) atTop ≤
      bkConstant (by omega : 0 < K) κ₀ ν) ∧
    (∀ p : ℝ, p ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n : ℕ => expectedRegret P (by omega : 0 < K) ν
        (kurtosisKLInfUCB hK hκ) X n / (n : ℝ) ^ p) atTop (nhds 0)) := by
  have hK0 : 0 < K := by omega
  classical
  let π := kurtosisKLInfUCB hK hκ
  have hreg_nonneg : ∀ n, 0 ≤ expectedRegret P hK0 ν π X n := fun n =>
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (gap_nonneg hK0 ν i) (integral_nonneg fun _ => Nat.cast_nonneg _)
  -- Step A: show for every η > 0, eventually expectedRegret / log n ≤ bkConstant + η.
  have hev_reg : ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        expectedRegret P hK0 ν π X n / Real.log (n : ℝ) ≤ bkConstant hK0 κ₀ ν + η := by
    intro η hη
    have hK_pos_r : (0 : ℝ) < K := by exact_mod_cast hK0
    have hper_arm : ∀ i : Fin K, ∀ᶠ n : ℕ in atTop,
        gap hK0 ν i * (expectedPulls P π X i n / Real.log (n : ℝ)) ≤
          (if 0 < gap hK0 ν i then gap hK0 ν i / (D_inf κ₀ (ν i) (bestMean hK0 ν)).toReal else 0) +
          η / (K : ℝ) := by
      intro i
      by_cases hi : 0 < gap hK0 ν i
      · rw [if_pos hi]
        have hlim_i := limsup_expectedPulls_div_log_le hK hκ hν hX_meas hX_indep hX_law hi
        have hbdd_i : IsBoundedUnder (· ≤ ·) atTop
            (fun n : ℕ => expectedPulls P π X i n / Real.log (n : ℝ)) := by
          -- Follows from expectedPulls_suboptimal_bound or simpler: wait, we have limsup ≤ C,
          -- and we need ∀ᶠ n, f n < C + ε! Wait: IsBoundedUnder is needed for eventually_lt_of_limsup_lt!
          -- Even easier: get an explicit upper bound from expectedPulls_suboptimal_bound!
          let μstar : ℝ := bestMean hK0 ν
          let δ0 : ℝ := gap hK0 ν i / 2
          have hm0 : mean (ν i) < μstar - δ0 := by
            have : gap hK0 ν i = μstar - mean (ν i) := rfl
            dsimp only [δ0]; linarith
          have hd0_pos_enn := lemma5_positivity hκ (hν i) hm0
          have hd0_lt_top : D_inf κ₀ (ν i) (μstar - δ0) < ⊤ :=
            lt_of_le_of_lt hd0_pos_enn.2 ENNReal.ofReal_lt_top
          have hd0_pos : 0 < (D_inf κ₀ (ν i) (μstar - δ0)).toReal :=
            ENNReal.toReal_pos hd0_pos_enn.1.ne' hd0_lt_top.ne
          rcases expectedPulls_suboptimal_bound hK hκ hν hX_meas hX_indep hX_law hi
            (half_pos hi) (half_lt_self hi) (by positivity : 0 < (D_inf κ₀ (ν i) (μstar - δ0)).toReal / 8)
            (by linarith) with ⟨S1, Bconst, _, _, hbd⟩
          have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
            Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
          have hs0_lim := tendsto_s0_div_log (S1 := S1)
            (a := (D_inf κ₀ (ν i) (μstar - δ0)).toReal - 2 * ((D_inf κ₀ (ν i) (μstar - δ0)).toReal / 8))
            (by linarith)
          have hconst_lim : Tendsto (fun n : ℕ => (1 + Bconst) / Real.log (n : ℝ)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop hlog_atTop
          have hsum_lim := hs0_lim.add hconst_lim
          refine ⟨1 / ((D_inf κ₀ (ν i) (μstar - δ0)).toReal -
            2 * ((D_inf κ₀ (ν i) (μstar - δ0)).toReal / 8)) + 0 + 1, eventually_map.mpr ?_⟩
          filter_upwards [eventually_ge_atTop (K + 1), hlog_atTop.eventually_gt_atTop 0,
            hsum_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))] with
            n hn hlog_pos hlt
          have h1 := hbd n hn
          refine le_trans ?_ hlt.le
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ hlog_pos.le
          dsimp only [μstar, δ0] at *
          linarith
        have hlt_lim : limsup (fun n : ℕ => expectedPulls P π X i n / Real.log (n : ℝ)) atTop <
            1 / (D_inf κ₀ (ν i) (bestMean hK0 ν)).toReal + (η / (K : ℝ)) / gap hK0 ν i :=
          lt_of_le_of_lt hlim_i (lt_add_of_pos_right _ (by positivity))
        filter_upwards [eventually_lt_of_limsup_lt hlt_lim hbdd_i] with n hn
        have hmul := mul_le_mul_of_nonneg_left hn.le hi.le
        have hrhs : gap hK0 ν i * (1 / (D_inf κ₀ (ν i) (bestMean hK0 ν)).toReal + (η / (K : ℝ)) / gap hK0 ν i) =
            gap hK0 ν i / (D_inf κ₀ (ν i) (bestMean hK0 ν)).toReal + η / (K : ℝ) := by
          field_simp [hi.ne']
        rwa [hrhs] at hmul
      · have hgap0 : gap hK0 ν i = 0 := le_antisymm (not_lt.mp hi) (gap_nonneg hK0 ν i)
        rw [if_neg hi, hgap0]
        filter_upwards with n
        simp only [zero_mul, zero_add]
        positivity
    have hall : ∀ᶠ n : ℕ in atTop, ∀ i : Fin K,
        gap hK0 ν i * (expectedPulls P π X i n / Real.log (n : ℝ)) ≤
          (if 0 < gap hK0 ν i then gap hK0 ν i / (D_inf κ₀ (ν i) (bestMean hK0 ν)).toReal else 0) +
          η / (K : ℝ) :=
      Filter.eventually_all.mpr hper_arm
    filter_upwards [hall] with n hn
    have heq_lhs : expectedRegret P hK0 ν π X n / Real.log (n : ℝ) =
        ∑ i : Fin K, gap hK0 ν i * (expectedPulls P π X i n / Real.log (n : ℝ)) := by
      unfold expectedRegret
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq_lhs]
    calc ∑ i : Fin K, gap hK0 ν i * (expectedPulls P π X i n / Real.log (n : ℝ))
        ≤ ∑ i : Fin K,
            ((if 0 < gap hK0 ν i then gap hK0 ν i / (D_inf κ₀ (ν i) (bestMean hK0 ν)).toReal else 0) +
              η / (K : ℝ)) := Finset.sum_le_sum fun i _ => hn i
      _ = bkConstant hK0 κ₀ ν + ∑ _i : Fin K, η / (K : ℝ) := by
          rw [Finset.sum_add_distrib]; rfl
      _ = bkConstant hK0 κ₀ ν + η := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1; field_simp [hK_pos_r.ne']
  -- Part 1: limsup ≤ bkConstant.
  have hpart1 : limsup (fun n : ℕ => expectedRegret P hK0 ν π X n / Real.log (n : ℝ)) atTop ≤
      bkConstant hK0 κ₀ ν := by
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
        (fun n : ℕ => expectedRegret P hK0 ν π X n / Real.log (n : ℝ)) := by
      refine ⟨0, fun a ha => ?_⟩
      rcases ((eventually_map.mp ha).and (eventually_ge_atTop 2)).exists with ⟨n, hn_le, hn2⟩
      exact le_trans (div_nonneg (hreg_nonneg n) (Real.log_pos (by exact_mod_cast hn2)).le) hn_le
    refine le_of_forall_pos_le_add fun η hη => limsup_le_of_le hcobdd (hev_reg η hη)
  -- Part 2: consistency (R_n / n^p → 0 for every p ∈ (0, 1)).
  have hpart2 : ∀ p : ℝ, p ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n : ℕ => expectedRegret P hK0 ν π X n / (n : ℝ) ^ p) atTop (nhds 0) := by
    intro p hp
    have hlog_rpow : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ p) atTop (nhds 0) := by
      have h1 := (isLittleO_log_rpow_atTop hp.1).tendsto_div_nhds_zero
      exact h1.comp tendsto_natCast_atTop_atTop
    let M : ℝ := max 1 (bkConstant hK0 κ₀ ν + 1)
    have hM_lim : Tendsto (fun n : ℕ => M * (Real.log (n : ℝ) / (n : ℝ) ^ p)) atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hlog_rpow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      exact div_nonneg (hreg_nonneg n) (Real.rpow_pos_of_pos hn_pos p).le
    · filter_upwards [eventually_ge_atTop 2, hev_reg 1 zero_lt_one] with n hn hreg_le
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      have h1 : expectedRegret P hK0 ν π X n ≤ M * Real.log (n : ℝ) := by
        have hle := (div_le_iff₀ hlog_pos).mp hreg_le
        have hM_ge : bkConstant hK0 κ₀ ν + 1 ≤ M := le_max_right _ _
        nlinarith only [hle, hM_ge, hlog_pos]
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right h1 (Real.rpow_pos_of_pos hn_pos p).le
  exact ⟨hpart1, hpart2⟩

-- Theorem 9 (Main Resolution of FRL-430): single consistent policy for every κ₀ > 1, K ≥ 2.

theorem theorem9_main_resolution {K : ℕ} (hK : 2 ≤ K) {κ₀ : ℝ} (hκ : 1 < κ₀) :
    ∃ π : BanditPolicy K,
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ν : Fin K → Measure ℝ}, (∀ j, InKurtosisClass κ₀ (ν j)) →
        ∀ {X : Fin K → ℕ → Ω → ℝ},
          (∀ j r, Measurable (X j r)) →
          iIndepFun (Function.uncurry X) P →
          (∀ j r, P.map (X j r) = ν j) →
          (limsup (fun n : ℕ => expectedRegret P (by omega : 0 < K) ν π X n / Real.log (n : ℝ))
              atTop ≤ bkConstant (by omega : 0 < K) κ₀ ν) ∧
          (∀ p : ℝ, p ∈ Ioo (0 : ℝ) 1 →
            Tendsto (fun n : ℕ => expectedRegret P (by omega : 0 < K) ν π X n / (n : ℝ) ^ p)
              atTop (nhds 0)) := by
  refine ⟨kurtosisKLInfUCB hK hκ, fun {Ω} _ {P} _ {ν} hν {X} hX_meas hX_joint hX_law => ?_⟩
  have hX_indep : ∀ j : Fin K, iIndepFun (X j) P := fun j =>
    hX_joint.precomp (g := fun r : ℕ => (j, r)) (fun _ _ h => (Prod.mk.inj h).2)
  exact theorem9_per_arm_indep hK hκ hν hX_meas hX_indep hX_law

-- Public specification statements for all 9 main results (Lemmas 1, 2, 4, 5, 8 and Theorems 3, 6, 7, 9).

def Lemma1GeomSpec : Prop :=
  ∀ {κ₀ : ℝ}, 1 < κ₀ →
    IsClosed (Theta κ₀) ∧
    Convex ℝ (Theta κ₀) ∧
    IsCompact (Theta κ₀) ∧
    (Theta κ₀ ⊆ { θ : Fin 3 → ℝ |
      θ 0 ∈ Icc (-1) 1 ∧
      θ 1 ∈ Icc (-(κ₀ + 1) / (κ₀ - 1)) 1 ∧
      θ 2 ∈ Icc 0 (1 / (κ₀ - 1)) }) ∧
    (Q0 κ₀ ⊆ Theta κ₀) ∧
    (∀ θ ∈ Q0 κ₀, ∀ z : ℝ, (3 : ℝ) / 8 ≤ W κ₀ z θ) ∧
    (0 < ENNReal.ofReal ((1 / (4 * (κ₀ + 3))) ^ 3) ∧
      ENNReal.ofReal ((1 / (4 * (κ₀ + 3))) ^ 3) ≤ volume (Theta κ₀) ∧
      volume (Theta κ₀) < ⊤) ∧
    (∀ θ ∈ Theta κ₀, ∀ z : ℝ, 0 ≤ W κ₀ z θ ∧ W κ₀ z θ ≤ (4 * κ₀ / (κ₀ - 1)) * (1 + z ^ 4))

def Lemma2MixtureEquivSpec : Prop :=
  ∀ {κ₀ : ℝ}, 1 < κ₀ →
    (∀ (ν lam eta : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure lam]
        [IsProbabilityMeasure eta] (ε : ℝ), 0 < ε → ε < 1 →
      InformationTheory.klDiv ν (ENNReal.ofReal (1 - ε) • lam + ENNReal.ofReal ε • eta) ≤
        InformationTheory.klDiv ν lam + ENNReal.ofReal (-Real.log (1 - ε))) ∧
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℝ),
      D_inf κ₀ ν m = ⨅ (μ : ℝ) (_ : m ≤ μ) (σ : ℝ) (_ : 0 < σ), D_slice κ₀ ν μ σ)

def Theorem3StrongDualitySpec : Prop :=
  ∀ {κ₀ μ σ : ℝ}, 1 < κ₀ → 0 < σ →
    ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν →
      ∃ θ_star ∈ Theta κ₀,
        (∀ᵐ x ∂ν, 0 < W_loc κ₀ μ σ x θ_star) ∧
        Integrable (fun x => Real.log (W_loc κ₀ μ σ x θ_star)) ν ∧
        0 ≤ ∫ x, Real.log (W_loc κ₀ μ σ x θ_star) ∂ν ∧
        D_slice κ₀ ν μ σ = ENNReal.ofReal (∫ x, Real.log (W_loc κ₀ μ σ x θ_star) ∂ν) ∧
        D_slice κ₀ ν μ σ < ⊤ ∧
        (∀ θ ∈ Theta κ₀, dualObj κ₀ μ σ ν θ ≤ (D_slice κ₀ ν μ σ : EReal)) ∧
        dualObj κ₀ μ σ ν θ_star = (D_slice κ₀ ν μ σ : EReal)

def Lemma4ContinuityCeilingMeasSpec : Prop :=
  ∀ {κ₀ : ℝ}, 1 < κ₀ →
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ => Real.log (1 + x ^ 4)) ν →
      ContinuousOn (fun p : ℝ × ℝ => D_slice κ₀ ν p.1 p.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ))) ∧
    (∀ u : ℝ, D_slice κ₀ (Measure.dirac (-u)) 0 1 =
      if u ≠ 0 ∧ u ^ 2 + (u ^ 2)⁻¹ - 1 ≤ κ₀
      then ENNReal.ofReal (Real.log (1 + u ^ 2))
      else ENNReal.ofReal (Real.log ((κ₀ + u ^ 2 * (u ^ 2 - 2)) / (κ₀ - 1)))) ∧
    ((⨅ u ∈ Ici (0 : ℝ), D_slice κ₀ (Measure.dirac (-u)) 0 1) = ENNReal.ofReal (D_infty κ₀) ∧
      0 < D_infty κ₀ ∧ D_infty κ₀ < Real.log 2) ∧
    (∀ (ν : Measure ℝ), InKurtosisClass κ₀ ν → ∀ m : ℝ,
      D_inf κ₀ ν m ≤ ENNReal.ofReal (D_infty κ₀)) ∧
    (∀ (s : ℕ), 0 < s → ∀ m : ℝ,
      Measurable (fun x : Fin s → ℝ => D_inf κ₀ (empiricalMeasure x) m))

def Lemma5DispersionPositivityContSpec : Prop :=
  ∀ {κ₀ : ℝ}, 1 < κ₀ → ∀ {ν : Measure ℝ}, InKurtosisClass κ₀ ν →
    (∃ (c r η : ℝ), 0 < r ∧ 0 < η ∧ η ≤ 1 / 4 ∧
      ENNReal.ofReal (2 * η) ≤ ν (Iic (c - r)) ∧
      ENNReal.ofReal (2 * η) ≤ ν (Ici (c + r)) ∧
      ∀ (μ' σ' : ℝ), 0 < σ' →
        ENNReal.ofReal (2 * η * Real.log (1 / 2 + r ^ 4 / (2 * κ₀ * σ' ^ 4)) -
          (1 - 2 * η) * Real.log 2) ≤ D_slice κ₀ ν μ' σ') ∧
    (∀ m : ℝ, mean ν < m → 0 < D_inf κ₀ ν m ∧ D_inf κ₀ ν m ≤ ENNReal.ofReal (D_infty κ₀)) ∧
    (Monotone (D_inf κ₀ ν) ∧ Continuous (D_inf κ₀ ν))

def Theorem6AnytimeUpperTailSpec : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ₀ : ℝ}, 1 < κ₀ → ∀ {ν : Measure ℝ}, InKurtosisClass κ₀ ν →
    ∀ {X : ℕ → Ω → ℝ},
      (∀ r, Measurable (X r)) →
      iIndepFun X P →
      (∀ r, P.map (X r) = ν) →
      ∀ {x : ℝ}, 0 < x →
        P { ω | ∃ s : ℕ, 0 < s ∧
            ENNReal.ofReal (x + 3 * Real.log ((s : ℝ) + 1) + 1) ≤
              (s : ℝ≥0∞) * D_inf κ₀ (empiricalTape X s ω) (mean ν) } ≤
          ENNReal.ofReal (Real.exp (-x))

def Theorem7ExpLowerTailSpec : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ₀ : ℝ}, 1 < κ₀ → ∀ {ν : Measure ℝ}, InKurtosisClass κ₀ ν →
    ∀ {m ε : ℝ}, mean ν < m → 0 < ε →
    ∀ {X : ℕ → Ω → ℝ},
      (∀ r, Measurable (X r)) →
      iIndepFun X P →
      (∀ r, P.map (X r) = ν) →
      ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ (s : ℕ), 0 < s →
        P { ω | D_inf κ₀ (empiricalTape X s ω) m ≤
            ENNReal.ofReal ((D_inf κ₀ ν m).toReal - ε) } ≤
          ENNReal.ofReal (C * Real.exp (-c * (s : ℝ)))

def Lemma8PolicyMeasurabilitySpec : Prop :=
  ∀ {K : ℕ} (hK : 2 ≤ K) {κ₀ : ℝ} (hκ : 1 < κ₀)
    {Ω : Type} (X : Fin K → ℕ → Ω → ℝ) (t : ℕ),
    Measurable[historyFiltration (kurtosisKLInfUCB hK hκ) X t]
      (action (kurtosisKLInfUCB hK hκ) X t) ∧
    (∀ i : Fin K, Measurable[historyFiltration (kurtosisKLInfUCB hK hκ) X t]
      (fun ω => histUCB κ₀ i (history (kurtosisKLInfUCB hK hκ) X t ω)))

def Theorem9MainResolutionSpec : Prop :=
  ∀ {K : ℕ} (hK : 2 ≤ K) {κ₀ : ℝ} (_hκ : 1 < κ₀),
    ∃ π : BanditPolicy K,
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ν : Fin K → Measure ℝ}, (∀ j, InKurtosisClass κ₀ (ν j)) →
        ∀ {X : Fin K → ℕ → Ω → ℝ},
          (∀ j r, Measurable (X j r)) →
          iIndepFun (Function.uncurry X) P →
          (∀ j r, P.map (X j r) = ν j) →
          (limsup (fun n : ℕ => expectedRegret P (by omega : 0 < K) ν π X n / Real.log (n : ℝ))
              atTop ≤ bkConstant (by omega : 0 < K) κ₀ ν) ∧
          (∀ p : ℝ, p ∈ Ioo (0 : ℝ) 1 →
            Tendsto (fun n : ℕ => expectedRegret P (by omega : 0 < K) ν π X n / (n : ℝ) ^ p)
              atTop (nhds 0))

end ConcentrationAndBandit

end FrontierRL.KurtosisBandit430

-- Public target comparisons and axiom reports.
example : FrontierRL.KurtosisBandit430.Lemma1GeomSpec := FrontierRL.KurtosisBandit430.lemma1_geom
#print axioms FrontierRL.KurtosisBandit430.lemma1_geom
example : FrontierRL.KurtosisBandit430.Lemma2MixtureEquivSpec := FrontierRL.KurtosisBandit430.lemma2_mixture_equiv
#print axioms FrontierRL.KurtosisBandit430.lemma2_mixture_equiv
example : FrontierRL.KurtosisBandit430.Theorem3StrongDualitySpec := FrontierRL.KurtosisBandit430.theorem3_strong_duality
#print axioms FrontierRL.KurtosisBandit430.theorem3_strong_duality
example : FrontierRL.KurtosisBandit430.Lemma4ContinuityCeilingMeasSpec := FrontierRL.KurtosisBandit430.lemma4_continuity_ceiling_meas
#print axioms FrontierRL.KurtosisBandit430.lemma4_continuity_ceiling_meas
example : FrontierRL.KurtosisBandit430.Lemma5DispersionPositivityContSpec := FrontierRL.KurtosisBandit430.lemma5_dispersion_positivity_cont
#print axioms FrontierRL.KurtosisBandit430.lemma5_dispersion_positivity_cont
example : FrontierRL.KurtosisBandit430.Theorem6AnytimeUpperTailSpec := FrontierRL.KurtosisBandit430.theorem6_anytime_upper_tail
#print axioms FrontierRL.KurtosisBandit430.theorem6_anytime_upper_tail
example : FrontierRL.KurtosisBandit430.Theorem7ExpLowerTailSpec := FrontierRL.KurtosisBandit430.theorem7_exp_lower_tail
#print axioms FrontierRL.KurtosisBandit430.theorem7_exp_lower_tail
example : FrontierRL.KurtosisBandit430.Lemma8PolicyMeasurabilitySpec := FrontierRL.KurtosisBandit430.lemma8_policy_measurability
#print axioms FrontierRL.KurtosisBandit430.lemma8_policy_measurability
example : FrontierRL.KurtosisBandit430.Theorem9MainResolutionSpec := FrontierRL.KurtosisBandit430.theorem9_main_resolution
#print axioms FrontierRL.KurtosisBandit430.theorem9_main_resolution

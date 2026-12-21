import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support

set_option autoImplicit false

namespace FrontierRL.SphereRatio
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Decoder (d : ℕ) := (Fin d → ℝ) →ₗ[ℝ] Space d

variable {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

-- A probability measure concentrated on the sphere and unchanged under
-- every orthogonal transformation is the uniform probability law.
def Uniform (σ : Measure (Space d)) : Prop :=
  (∀ᵐ z ∂σ, ‖z‖ = 1) ∧ ∀ U : Space d ≃ₗᵢ[ℝ] Space d, σ.map U = σ

-- r is a version of the density relative to the product of the marginals.
-- Both marginal equations are stated as conditions on its sections.
structure Ratio (μ : Measure X) (ν : Measure Y) (r : X × Y → ℝ) : Prop where
  meas : Measurable r
  rows : ∀ᵐ x ∂μ, (∫ y, r (x, y) ∂ν) = 1
  cols : ∀ᵐ y ∂ν, (∫ x, r (x, y) ∂μ) = 1

structure Fits (μ : Measure X) (ν : Measure Y) (σ : Measure (Space d))
    (r : X × Y → ℝ) (C t : ℝ) (A : X → Space d) (B : Y → Space d) : Prop where
  pos : 0 < C
  temp : 0 < t
  left : Measurable A
  right : Measurable B
  units : ∀ x, ‖A x‖ = 1
  goals : ∀ y, ‖B y‖ = 1
  distribution : ν.map B = σ
  identity : ∀ᵐ p ∂μ.prod ν, r p = C * Real.exp (t * ⟪A p.1, B p.2⟫)

-- All quantities below are computed from r and the specified marginals.
-- No evaluation of r on the diagonal is needed.
variable (μ : Measure X) (ν : Measure Y) (r : X × Y → ℝ)

def offset : ℝ := ∫ x, ∫ y, Real.log (r (x, y)) ∂ν ∂μ

def scale (n : ℕ) : ℝ :=
  Real.sqrt (n * ∫ x, ∫ y, (Real.log (r (x, y)) - offset μ ν r) ^ 2 ∂ν ∂μ)

def feature (n : ℕ) (x : X) (y : Y) : ℝ :=
  (Real.log (r (x, y)) - offset μ ν r) / scale μ ν r n

def goal (a : Fin d → X) (W : Decoder d) (y : Y) : Space d :=
  W (fun i => feature μ ν r d (a i) y)

def present (a : Fin d → X) (W : Decoder d) (x : X) : Space d :=
  W (fun i => d * ∫ y, feature μ ν r d (a i) y * feature μ ν r d x y ∂ν)

-- The only unknowns in this test are d present observations and one
-- d-by-d real matrix. All comparisons below concern the input law.
def passes (σ : Measure (Space d)) : Prop :=
  0 < scale μ ν r d ∧ ∃ (a : Fin d → X) (W : Decoder d),
    (∀ᵐ x ∂μ, ‖present μ ν r a W x‖ = 1) ∧
    (∀ᵐ y ∂ν, ‖goal μ ν r a W y‖ = 1) ∧
    ν.map (goal μ ν r a W) = σ ∧
    (∀ᵐ p ∂μ.prod ν, r p = Real.exp (offset μ ν r) *
      Real.exp (scale μ ν r d * ⟪present μ ν r a W p.1, goal μ ν r a W p.2⟫))

def calibration : Prop :=
  ∀ {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {σ : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {r : X × Y → ℝ}, 2 ≤ d → Ratio μ ν r → Uniform σ →
    ∀ {C t : ℝ} {A : X → Space d} {B : Y → Space d}, Fits μ ν σ r C t A B →
    offset μ ν r = Real.log C ∧ scale μ ν r d = t ∧ C < 1

def reconstruction : Prop :=
  ∀ {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {σ : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {r : X × Y → ℝ}, 2 ≤ d → Ratio μ ν r → Uniform σ →
    ∀ {C t : ℝ} {A : X → Space d} {B : Y → Space d}, Fits μ ν σ r C t A B →
    ∃ (a : Fin d → X) (W : Decoder d),
      present μ ν r a W =ᵐ[μ] A ∧ goal μ ν r a W =ᵐ[ν] B

def criterion : Prop :=
  ∀ {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {σ : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {r : X × Y → ℝ}, 2 ≤ d → Ratio μ ν r → Uniform σ →
    ((∃ (C t : ℝ) (A : X → Space d) (B : Y → Space d), Fits μ ν σ r C t A B) ↔
      passes μ ν r σ)

def rigidity : Prop :=
  ∀ {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {σ : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {r : X × Y → ℝ}, 2 ≤ d → Ratio μ ν r → Uniform σ →
    ∀ {C t C' t' : ℝ} {A A' : X → Space d} {B B' : Y → Space d},
    Fits μ ν σ r C t A B → Fits μ ν σ r C' t' A' B' →
    C = C' ∧ t = t' ∧ ∃ U : Space d ≃ₗᵢ[ℝ] Space d,
      (∀ᵐ x ∂μ, U (A x) = A' x) ∧ (∀ᵐ y ∂ν, U (B y) = B' y)

end
end FrontierRL.SphereRatio
set_option autoImplicit false

namespace FrontierRL.SphereRatio
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {σ : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {r : X × Y → ℝ} {C t : ℝ} {A : X → Space d} {B : Y → Space d}

-- Orthogonal invariance moves a support point to any point of the sphere.
theorem Uniform.extend (h : Uniform σ) {f : Space d → ℝ} {c : ℝ}
    (hf : Continuous f) (hc : ∀ᵐ z ∂σ, f z = c) {v : Space d} (hv : ‖v‖ = 1) :
    f v = c := by
  obtain ⟨z, hz, hs⟩ := (h.1.and (show ∀ᵐ z ∂σ, z ∈ σ.support from
    Measure.support_mem_ae)).exists
  let U := (Submodule.span ℝ ({z - v} : Set (Space d)))ᗮ.reflection
  have huv : U z = v := Submodule.reflection_sub (hz.trans hv.symm)
  have hmap : ∀ᵐ w ∂σ.map U, f w = c := by rw [h.2 U]; exact hc
  have hp : ∀ᵐ w ∂σ, f (U w) = c :=
    (ae_map_iff U.continuous.measurable.aemeasurable
      (measurableSet_eq_fun hf.measurable measurable_const)).mp hmap
  by_contra hne
  have hopen : IsOpen {w | f (U w) ≠ c} :=
    isOpen_ne_fun (hf.comp U.continuous) continuous_const
  have hm : z ∈ {w | f (U w) ≠ c} := by simpa only [mem_setOf, huv]
  exact ((Measure.mem_support_iff_forall z).mp hs _ (hopen.mem_nhds hm)).ne'
    (ae_iff.mp hp)

omit [IsProbabilityMeasure σ] in
theorem Uniform.rotate (h : Uniform σ) {u v : Space d} (huv : ‖u‖ = ‖v‖)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z, f ⟪u, z⟫ ∂σ) = ∫ z, f ⟪v, z⟫ ∂σ := by
  let U := (Submodule.span ℝ ({u - v} : Set (Space d)))ᗮ.reflection
  have he : U u = v := Submodule.reflection_sub huv
  have hg : Continuous (fun z : Space d => f ⟪v, z⟫) :=
    hf.comp (continuous_const.inner continuous_id)
  have hm := integral_map (μ := σ) U.continuous.measurable.aemeasurable
    (f := fun z => f ⟪v, z⟫) hg.aestronglyMeasurable
  rw [h.2 U] at hm
  rw [hm]
  apply integral_congr_ae
  filter_upwards with z
  rw [← he, U.inner_map_map]

omit [IsProbabilityMeasure σ] in
theorem Uniform.center (h : Uniform σ) (u : Space d) :
    (∫ z, ⟪u, z⟫ ∂σ) = 0 := by
  have hm := h.rotate (norm_neg u) continuous_id
  change (∫ z, ⟪-u, z⟫ ∂σ) = ∫ z, ⟪u, z⟫ ∂σ at hm
  simp only [inner_neg_left, integral_neg] at hm
  linarith

theorem Uniform.crossInt (h : Uniform σ) (u v : Space d) :
    Integrable (fun z => ⟪u, z⟫ * ⟪v, z⟫) σ := by
  have hf : Continuous (fun z : Space d => ⟪u, z⟫ * ⟪v, z⟫) :=
    (continuous_const.inner continuous_id).mul (continuous_const.inner continuous_id)
  apply (integrable_const (‖u‖ * ‖v‖)).mono' hf.aestronglyMeasurable
  filter_upwards [h.1] with z hz
  rw [norm_mul]
  have h₁ := norm_inner_le_norm (𝕜 := ℝ) u z
  have h₂ := norm_inner_le_norm (𝕜 := ℝ) v z
  rw [hz, mul_one] at h₁ h₂
  exact mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _)

-- Apply the same second-moment calculation in d mutually orthogonal
-- directions and sum. This determines the factor d in the test.
theorem Uniform.diagonal (h : Uniform σ) (u : Space d) :
    (d : ℝ) * (∫ z, ⟪u, z⟫ * ⟪u, z⟫ ∂σ) = ‖u‖ ^ 2 := by
  let e : Fin d → Space d := fun i => EuclideanSpace.single i ‖u‖
  have he (i : Fin d) : ‖e i‖ = ‖u‖ := by
    rw [show e i = EuclideanSpace.single i ‖u‖ from rfl, EuclideanSpace.norm_single,
      norm_norm]
  have hsum : ∀ᵐ z ∂σ, (∑ i, ⟪e i, z⟫ * ⟪e i, z⟫) = ‖u‖ ^ 2 := by
    filter_upwards [h.1] with z hz
    have hz' := real_inner_self_eq_norm_sq z
    rw [hz, one_pow, PiLp.inner_apply] at hz'
    calc
      _ = ∑ i, ‖u‖ ^ 2 * ⟪z i, z i⟫ := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [e, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial,
          real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        ring
      _ = _ := by rw [← Finset.mul_sum, hz', mul_one]
  calc
    _ = ∑ _i : Fin d, (∫ z, ⟪u, z⟫ * ⟪u, z⟫ ∂σ) := by simp
    _ = ∑ i, (∫ z, ⟪e i, z⟫ * ⟪e i, z⟫ ∂σ) := by
      exact Finset.sum_congr rfl fun i _ =>
        h.rotate (he i).symm (f := fun a => a * a) (continuous_id.mul continuous_id)
    _ = ∫ z, ∑ i, ⟪e i, z⟫ * ⟪e i, z⟫ ∂σ :=
      (integral_finset_sum _ fun i _ => h.crossInt (e i) (e i)).symm
    _ = _ := by rw [integral_congr_ae hsum]; simp

theorem Uniform.polarized (h : Uniform σ) (u v : Space d) :
    (d : ℝ) * (∫ z, ⟪u, z⟫ * ⟪v, z⟫ ∂σ) = ⟪u, v⟫ := by
  have hsum := h.diagonal (u + v)
  have he : (fun z => ⟪u + v, z⟫ * ⟪u + v, z⟫) =
      (fun z => ⟪u, z⟫ * ⟪u, z⟫ + ⟪v, z⟫ * ⟪v, z⟫ + 2 * (⟪u, z⟫ * ⟪v, z⟫)) := by
    funext z
    rw [inner_add_left]
    ring
  have htwo : Integrable (fun z => ⟪u, z⟫ * ⟪u, z⟫ + ⟪v, z⟫ * ⟪v, z⟫) σ :=
    (h.crossInt u u).add (h.crossInt v v)
  rw [he, integral_add htwo
        ((h.crossInt u v).const_mul 2), integral_add (h.crossInt u u) (h.crossInt v v),
        integral_const_mul, ← real_inner_self_eq_norm_sq, inner_add_right,
        inner_add_left, inner_add_left, real_inner_comm u v,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsum
  linarith only [hsum, h.diagonal u, h.diagonal v]


end
end FrontierRL.SphereRatio
set_option autoImplicit false

namespace FrontierRL.SphereRatio
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {σ : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {r : X × Y → ℝ} {C t : ℝ} {A : X → Space d} {B : Y → Space d}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] in
theorem Fits.transfer (h : Fits μ ν σ r C t A B) {f : Space d → ℝ} (hf : Continuous f) :
    (∫ y, f (B y) ∂ν) = ∫ z, f z ∂σ := by
  rw [← h.distribution, integral_map h.right.aemeasurable hf.aestronglyMeasurable]

theorem Uniform.linearInt (h : Uniform σ) (u : Space d) :
    Integrable (fun z => ⟪u, z⟫) σ := by
  have hf : Continuous (fun z : Space d => ⟪u, z⟫) := continuous_const.inner continuous_id
  apply (integrable_const ‖u‖).mono' hf.aestronglyMeasurable
  filter_upwards [h.1] with z hz
  simpa only [hz, mul_one] using norm_inner_le_norm (𝕜 := ℝ) u z

-- The tangent line to exp gives a strict inequality. Equality would
-- force equality of the two continuous functions on the whole sphere.
theorem Uniform.exponential (h : Uniform σ) (ht : 0 < t) {u : Space d} (hu : ‖u‖ = 1) :
    1 < ∫ z, Real.exp (t * ⟪u, z⟫) ∂σ := by
  let f : Space d → ℝ := fun z => t * ⟪u, z⟫
  have hc : Continuous f := continuous_const.mul (continuous_const.inner continuous_id)
  have he : Integrable (fun z => Real.exp (f z)) σ := by
    apply (integrable_const (Real.exp t)).mono' hc.rexp.aestronglyMeasurable
    filter_upwards [h.1] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have h1 : ⟪u, z⟫ ≤ 1 := by
      simpa only [hu, hz, mul_one] using real_inner_le_norm u z
    exact mul_le_of_le_one_right ht.le h1
  have hi : Integrable f σ := (h.linearInt u).const_mul t
  let g := fun z => Real.exp (f z) - (f z + 1)
  have hn : 0 ≤ᶠ[ae σ] g := ae_of_all σ fun z => sub_nonneg.mpr (Real.add_one_le_exp _)
  have hg : Integrable g σ := he.sub (hi.add (integrable_const (1 : ℝ)))
  have hg0 : (∫ z, g z ∂σ) ≠ 0 := by
    intro heq
    have ha := (integral_eq_zero_iff_of_nonneg_ae hn hg).mp heq
    have hu0 : g u = 0 := h.extend (f := g) (hc.rexp.sub (hc.add continuous_const)) ha hu
    have hu1 : f u ≠ 0 := by simp [f, real_inner_self_eq_norm_sq, hu, ht.ne']
    exact (sub_pos.mpr (Real.add_one_lt_exp hu1)).ne' hu0
  have hp : 0 < ∫ z, g z ∂σ := lt_of_le_of_ne (integral_nonneg_of_ae hn) (Ne.symm hg0)
  have hi0 : (∫ z, f z ∂σ) = 0 := by
    dsimp only [f]
    rw [integral_const_mul, h.center u, mul_zero]
  dsimp only [g] at hp
  have hf1 : Integrable (fun z => f z + 1) σ := hi.add (integrable_const (1 : ℝ))
  rw [integral_sub he hf1, integral_add hi (integrable_const (1 : ℝ)), hi0] at hp
  simpa only [integral_const, measureReal_univ_eq_one, one_smul, zero_add, sub_pos] using hp

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] in
theorem Fits.logarithm (h : Fits μ ν σ r C t A B) :
    ∀ᵐ p ∂μ.prod ν, Real.log (r p) = Real.log C + t * ⟪A p.1, B p.2⟫ := by
  filter_upwards [h.identity] with p hp
  rw [hp, Real.log_mul h.pos.ne' (Real.exp_pos _).ne', Real.log_exp]

theorem Fits.mean (h : Fits μ ν σ r C t A B) (hs : Uniform σ) :
    offset μ ν r = Real.log C := by
  unfold offset
  suffices hmean : ∀ᵐ x ∂μ, (∫ y, Real.log (r (x, y)) ∂ν) = Real.log C by
    rw [integral_congr_ae hmean]
    simp
  filter_upwards [Measure.ae_ae_of_ae_prod h.logarithm] with x hx
  let f : Space d → ℝ := fun z => Real.log C + t * ⟪A x, z⟫
  have hf : Continuous f :=
    continuous_const.add (continuous_const.mul (continuous_const.inner continuous_id))
  have hy : (fun y => Real.log (r (x, y))) =ᵐ[ν] fun y => f (B y) := hx
  rw [integral_congr_ae hy, h.transfer hf]
  dsimp only [f]
  rw [integral_add (integrable_const _) ((hs.linearInt (A x)).const_mul t),
      integral_const_mul, hs.center]
  simp

theorem Fits.scaleEq (h : Fits μ ν σ r C t A B) (hs : Uniform σ) :
    scale μ ν r d = t := by
  unfold scale
  have hv : ∀ᵐ x ∂μ, (d : ℝ) * (∫ y, (Real.log (r (x, y)) - offset μ ν r)^2 ∂ν) =
      t ^ 2 := by
    filter_upwards [Measure.ae_ae_of_ae_prod h.logarithm] with x hx
    let f : Space d → ℝ := fun z => t ^ 2 * (⟪A x, z⟫ * ⟪A x, z⟫)
    have hi : Continuous (fun z : Space d => ⟪A x, z⟫) := continuous_const.inner continuous_id
    have hf : Continuous f := continuous_const.mul (hi.mul hi)
    have hy : (fun y => (Real.log (r (x, y)) - offset μ ν r)^2) =ᵐ[ν]
        fun y => f (B y) := by
      filter_upwards [hx] with y hy
      dsimp only [f]
      rw [hy, h.mean hs, add_sub_cancel_left, mul_pow, ← sq]
    rw [integral_congr_ae hy, h.transfer hf]
    dsimp only [f]
    rw [integral_const_mul, mul_left_comm, hs.diagonal (A x), h.units, one_pow, mul_one]
  rw [← integral_const_mul, integral_congr_ae hv]
  simp [Real.sqrt_sq h.temp.le]

theorem Fits.small (h : Fits μ ν σ r C t A B) (hr : Ratio μ ν r) (hs : Uniform σ) :
    C < 1 := by
  obtain ⟨x, hx, hrow⟩ := ((Measure.ae_ae_of_ae_prod h.identity).and hr.rows).exists
  let f : Space d → ℝ := fun z => Real.exp (t * ⟪A x, z⟫)
  have hf : Continuous f := (continuous_const.mul (continuous_const.inner continuous_id)).rexp
  have hy : (fun y => r (x, y)) =ᵐ[ν] fun y => C * f (B y) := hx
  rw [integral_congr_ae hy, integral_const_mul, h.transfer hf] at hrow
  calc
    C = C * 1 := (mul_one C).symm
    _ < C * (∫ z, f z ∂σ) :=
      mul_lt_mul_of_pos_left (hs.exponential h.temp (h.units x)) h.pos
    _ = 1 := hrow

theorem checkedCalibration : calibration := by
  intro d X Y _ _ μ ν σ _ _ _ r _ hr hs C t A B h
  exact ⟨h.mean hs, h.scaleEq hs, h.small hr hs⟩

theorem Fits.sections (h : Fits μ ν σ r C t A B) (hs : Uniform σ) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, feature μ ν r d x y = ⟪A x, B y⟫ := by
  filter_upwards [Measure.ae_ae_of_ae_prod h.logarithm] with x hx
  filter_upwards [hx] with y hy
  unfold feature
  rw [hy, h.mean hs, h.scaleEq hs, add_sub_cancel_left,
      mul_div_cancel_left₀ _ h.temp.ne']


end
end FrontierRL.SphereRatio
set_option autoImplicit false

namespace FrontierRL.SphereRatio
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {σ : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {r : X × Y → ℝ} {C t : ℝ} {A : X → Space d} {B : Y → Space d}

-- The column normalization holds at every unit vector, even though
-- the joint score is only specified almost everywhere.
theorem Fits.columns (h : Fits μ ν σ r C t A B) (hr : Ratio μ ν r) (hs : Uniform σ)
    {v : Space d} (hv : ‖v‖ = 1) :
    (∫ x, C * Real.exp (t * ⟪A x, v⟫) ∂μ) = 1 := by
  let F (z : Space d) (x : X) := C * Real.exp (t * ⟪A x, z⟫)
  let g (z : Space d) := ∫ x, F z x ∂μ
  have hc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    refine continuousAt_of_dominated (F := F) (bound := fun _ =>
      C * Real.exp (t * (‖w‖ + 1))) ?_ ?_ (integrable_const _) ?_
    · filter_upwards with z
      have hm : Continuous (fun u : Space d => C * Real.exp (t * ⟪u, z⟫)) :=
        continuous_const.mul (continuous_const.mul (continuous_id.inner continuous_const)).rexp
      exact (hm.measurable.comp h.left).aestronglyMeasurable
    · have hw : ∀ᶠ z in 𝓝 w, ‖z‖ < ‖w‖ + 1 :=
        continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hw] with z hz
      filter_upwards with x
      have hx : ⟪A x, z⟫ ≤ ‖w‖ + 1 := by
        apply (real_inner_le_norm _ _).trans
        rw [h.units, one_mul]
        exact hz.le
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos h.pos (Real.exp_pos _))]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx h.temp.le)) h.pos.le
    · filter_upwards with x
      exact (continuous_const.mul
        (continuous_const.mul (continuous_const.inner continuous_id)).rexp).continuousAt
  apply hs.extend (f := g) hc _ hv
  rw [← h.distribution, ae_map_iff h.right.aemeasurable
    (measurableSet_eq_fun hc.measurable measurable_const)]
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.identity
  filter_upwards [hr.cols, Measure.ae_ae_of_ae_prod hswap] with y hy heq
  exact (integral_congr_ae (show F (B y) =ᵐ[μ] fun x => r (x, y) from
    (EventuallyEq.symm heq))).trans hy

-- No full-measure subset of the present can have its image in a
-- proper subspace. A missing direction would force the constant to be one.
theorem Fits.span (h : Fits μ ν σ r C t A B) (hr : Ratio μ ν r) (hs : Uniform σ)
    {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    Submodule.span ℝ (range (fun x : Subtype P => A x)) = ⊤ := by
  let K := Submodule.span ℝ (range (fun x : Subtype P => A x))
  refine Submodule.orthogonal_eq_bot_iff.mp (eq_bot_iff.mpr ?_)
  intro v hv
  change v = 0
  by_contra hne
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have horth : u ∈ Kᗮ := Kᗮ.smul_mem _ hv
  have hz : (fun x => C * Real.exp (t * ⟪A x, u⟫)) =ᵐ[μ] fun _ => C := by
    filter_upwards [hP] with x hx
    have hxK : A x ∈ K := Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    rw [(K.mem_orthogonal u).mp horth _ hxK, mul_zero, Real.exp_zero, mul_one]
  have hc := h.columns hr hs hu
  rw [integral_congr_ae hz, integral_const, measureReal_univ_eq_one, one_smul] at hc
  exact (h.small hr hs).ne hc

def readings (v : Fin d → Space d) : Space d →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.pi fun i => innerₛₗ ℝ (v i)

theorem Fits.anchors (h : Fits μ ν σ r C t A B) (hr : Ratio μ ν r) (hs : Uniform σ)
    {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∃ (a : Fin d → X) (W : Decoder d), (∀ i, P (a i)) ∧
      ∀ v : Space d, W (readings (A ∘ a) v) = v := by
  classical
  let V : Subtype P → Space d := fun x => A x
  obtain ⟨κ, b, _, hsp, hlin⟩ := exists_linearIndependent' ℝ V
  have hfull : Submodule.span ℝ (range (V ∘ b)) = ⊤ := hsp.trans (h.span hr hs hP)
  let basis := Module.Basis.mk hlin hfull.ge
  letI : Finite κ := hlin.finite
  letI : Fintype κ := Fintype.ofFinite _
  have hk : Fintype.card κ = d := by
    rw [← Module.finrank_eq_card_basis basis, finrank_euclideanSpace, Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hk
  let a : Fin d → X := fun i => (b (e.symm i)).val
  let D := readings (A ∘ a)
  have hker : LinearMap.ker D = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro w hw
    change w = 0
    have hzero : D w = 0 := hw
    have hdot (u : Space d) (hu : u ∈ Submodule.span ℝ (range (V ∘ b))) :
        ⟪u, w⟫ = 0 := by
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨j, rfl⟩ := hu
        have hz : ⟪A (a (e j)), w⟫ = 0 := congrFun hzero (e j)
        simpa only [a, Equiv.symm_apply_apply] using hz
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    exact inner_self_eq_zero.mp (hdot w (hfull ▸ Submodule.mem_top))
  obtain ⟨W, hW⟩ := D.exists_leftInverse_of_injective hker
  refine ⟨a, W, fun i => (b (e.symm i)).property, ?_⟩
  intro v
  exact LinearMap.congr_fun hW v

theorem checkedReconstruction : reconstruction := by
  intro d X Y _ _ μ ν σ _ _ _ r _ hr hs C t A B h
  obtain ⟨a, W, ha, hinv⟩ := h.anchors hr hs (h.sections hs)
  refine ⟨a, W, ?_, ?_⟩
  · filter_upwards [h.sections hs] with x hx
    apply Eq.trans _ (hinv (A x))
    unfold present
    apply congrArg W
    funext i
    have he : (fun y => feature μ ν r d (a i) y * feature μ ν r d x y) =ᵐ[ν]
        (fun y => ⟪A (a i), B y⟫ * ⟪A x, B y⟫) := by
      filter_upwards [ha i, hx] with y hay hxy
      rw [hay, hxy]
    let f := fun z : Space d => ⟪A (a i), z⟫ * ⟪A x, z⟫
    have hf : Continuous f :=
      (continuous_const.inner continuous_id).mul (continuous_const.inner continuous_id)
    rw [integral_congr_ae he, h.transfer hf]
    exact hs.polarized _ _
  · have good : ∀ᵐ y ∂ν, ∀ i, feature μ ν r d (a i) y = ⟪A (a i), B y⟫ :=
      ae_all_iff.mpr ha
    filter_upwards [good] with y hy
    apply Eq.trans _ (hinv (B y))
    unfold goal
    exact congrArg W (funext hy)


end
end FrontierRL.SphereRatio
set_option autoImplicit false

namespace FrontierRL.SphereRatio
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {σ : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {r : X × Y → ℝ} {C t : ℝ} {A : X → Space d} {B : Y → Space d}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem featureMeas (hr : Measurable r) (n : ℕ) :
    Measurable (fun p : X × Y => feature μ ν r n p.1 p.2) :=
  (hr.log.sub measurable_const).div_const _

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem goalMeas (hr : Measurable r) (a : Fin d → X) (W : Decoder d) :
    Measurable (goal μ ν r a W) := by
  apply W.continuous_of_finiteDimensional.measurable.comp
  apply measurable_pi_lambda
  intro i
  exact (featureMeas (μ := μ) (ν := ν) hr d).comp (measurable_const.prodMk measurable_id)

omit [IsProbabilityMeasure μ] in
theorem presentMeas (hr : Measurable r) (a : Fin d → X) (W : Decoder d) :
    Measurable (present μ ν r a W) := by
  apply W.continuous_of_finiteDimensional.measurable.comp
  apply measurable_pi_lambda
  intro i
  have hm := featureMeas (μ := μ) (ν := ν) hr d
  have hl : Measurable (fun p : X × Y => feature μ ν r d (a i) p.2) :=
    hm.comp (measurable_const.prodMk measurable_snd)
  exact measurable_const.mul ((hl.mul hm).stronglyMeasurable.integral_prod_right'
    (ν := ν)).measurable

-- Replace exceptional values by an arbitrary fixed unit vector.
omit [IsProbabilityMeasure μ] in
theorem unitVersion (hd : 2 ≤ d) (hm : Measurable A) (ha : ∀ᵐ x ∂μ, ‖A x‖ = 1) :
    ∃ A' : X → Space d, Measurable A' ∧ (∀ x, ‖A' x‖ = 1) ∧ A' =ᵐ[μ] A := by
  classical
  let e : Space d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_single]
  refine ⟨fun x => if ‖A x‖ = 1 then A x else e, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_eq_fun hm.norm measurable_const) hm measurable_const
  · intro x
    dsimp only
    split_ifs with hx
    · exact hx
    · exact he
  · filter_upwards [ha] with x hx
    exact if_pos hx

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] in
theorem sufficient (hd : 2 ≤ d) (hr : Ratio μ ν r) (hp : passes μ ν r σ) :
    ∃ (C t : ℝ) (A : X → Space d) (B : Y → Space d), Fits μ ν σ r C t A B := by
  obtain ⟨ht, a, W, hx, hy, hm, hxy⟩ := hp
  obtain ⟨A, hA, hu, hAeq⟩ := unitVersion hd (presentMeas hr.meas a W) hx
  obtain ⟨B, hB, hv, hBeq⟩ := unitVersion hd (goalMeas hr.meas a W) hy
  refine ⟨_, _, A, B, Real.exp_pos (offset μ ν r), ht, hA, hB, hu, hv,
    (Measure.map_congr hBeq).trans hm, ?_⟩
  filter_upwards [hxy, Measure.quasiMeasurePreserving_fst.ae hAeq,
    Measure.quasiMeasurePreserving_snd.ae hBeq] with p he hx' hy'
  rw [he, hx', hy']

theorem checkedCriterion : criterion := by
  intro d X Y _ _ μ ν σ _ _ _ r hd hr hs
  constructor
  · rintro ⟨C, t, A, B, h⟩
    obtain ⟨a, W, hx, hy⟩ := checkedReconstruction hd hr hs h
    refine ⟨by rw [h.scaleEq hs]; exact h.temp, a, W, ?_, ?_,
      (Measure.map_congr hy).trans h.distribution, ?_⟩
    · filter_upwards [hx] with x he
      rw [he, h.units]
    · filter_upwards [hy] with y he
      rw [he, h.goals]
    · filter_upwards [h.identity, Measure.quasiMeasurePreserving_fst.ae hx,
        Measure.quasiMeasurePreserving_snd.ae hy] with p he hl hr'
      rw [hl, hr', h.scaleEq hs, h.mean hs, Real.exp_log h.pos]
      exact he
  · exact sufficient hd hr


end
end FrontierRL.SphereRatio
set_option autoImplicit false

namespace FrontierRL.SphereRatio
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {σ : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {r : X × Y → ℝ} {C t : ℝ} {A : X → Space d} {B : Y → Space d}

-- A linear map taking one uniform goal representation to the other
-- must preserve the norm first on the whole sphere and then everywhere.
omit [IsProbabilityMeasure ν] in
theorem Uniform.rigidMap (hs : Uniform σ) (hm : Measurable B) (hd : ν.map B = σ)
    {L : Space d →ₗ[ℝ] Space d} (hL : ∀ᵐ y ∂ν, ‖L (B y)‖ = 1) :
    ∃ U : Space d ≃ₗᵢ[ℝ] Space d, ∀ v, U v = L v := by
  have hc : Continuous (fun v => ‖L v‖) := L.continuous_of_finiteDimensional.norm
  have ha : ∀ᵐ v ∂σ, ‖L v‖ = 1 := by
    rw [← hd]
    exact (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun hc.measurable measurable_const)).mpr hL
  have hi (v : Space d) : ‖L v‖ = ‖v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have he := hs.extend hc ha hn
    rw [map_smul, norm_smul, norm_inv, norm_norm] at he
    exact ((inv_mul_eq_one₀ (norm_ne_zero_iff.mpr hv)).mp he).symm
  let T : Space d →ₗᵢ[ℝ] Space d := ⟨L, hi⟩
  have onto : Function.Surjective L := LinearMap.surjective_of_injective T.injective
  exact ⟨LinearIsometryEquiv.ofSurjective T onto, fun _ => rfl⟩

omit [IsProbabilityMeasure ν] in
theorem Uniform.separates (hs : Uniform σ) (hm : Measurable B) (hd : ν.map B = σ)
    {v : Space d} (h : ∀ᵐ y ∂ν, ⟪v, B y⟫ = 0) : v = 0 := by
  have hc : Continuous (fun z : Space d => ⟪v, z⟫) := continuous_const.inner continuous_id
  have ha : ∀ᵐ z ∂σ, ⟪v, z⟫ = 0 := by
    rw [← hd]
    exact (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun hc.measurable measurable_const)).mpr h
  have hi := hs.diagonal v
  have hz : (fun z => ⟪v, z⟫ * ⟪v, z⟫) =ᵐ[σ] fun _ => (0 : ℝ) := by
    filter_upwards [ha] with z hz
    rw [hz, mul_zero]
  rw [integral_congr_ae hz, integral_zero, mul_zero] at hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi.symm)

theorem checkedRigidity : rigidity := by
  intro d X Y _ _ μ ν σ _ _ _ r _ hr hs C t C' t' A A' B B' h h'
  have hc : C = C' := Real.log_injOn_pos h.pos h'.pos ((h.mean hs).symm.trans (h'.mean hs))
  have ht : t = t' := (h.scaleEq hs).symm.trans (h'.scaleEq hs)
  have he : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ⟪A x, B y⟫ = ⟪A' x, B' y⟫ := by
    filter_upwards [h.sections hs, h'.sections hs] with x hx hx'
    filter_upwards [hx, hx'] with y hy hy'
    exact hy.symm.trans hy'
  obtain ⟨a, W, ha, hW⟩ := h'.anchors hr hs he
  let L := W.comp (readings (A ∘ a))
  have hgoal : ∀ᵐ y ∂ν, L (B y) = B' y := by
    have hg : ∀ᵐ y ∂ν, ∀ i, ⟪A (a i), B y⟫ = ⟪A' (a i), B' y⟫ := ae_all_iff.mpr ha
    filter_upwards [hg] with y hy
    exact (congrArg W (funext hy)).trans (hW (B' y))
  have hnorm : ∀ᵐ y ∂ν, ‖L (B y)‖ = 1 := by
    filter_upwards [hgoal] with y hy
    rw [hy, h'.goals]
  obtain ⟨U, hU⟩ := hs.rigidMap h.right h.distribution hnorm
  have hB : ∀ᵐ y ∂ν, U (B y) = B' y := by
    filter_upwards [hgoal] with y hy
    exact (hU _).trans hy
  refine ⟨hc, ht, U, ?_, hB⟩
  filter_upwards [he] with x hx
  apply sub_eq_zero.mp
  apply hs.separates h'.right h'.distribution
  filter_upwards [hx, hB] with y hy hy'
  rw [inner_sub_left, ← hy, ← hy', U.inner_map_map, sub_self]


end
end FrontierRL.SphereRatio
set_option autoImplicit false

namespace FrontierRL.SphereRatio
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

-- Every row outside a single null set has the same smallest closed
-- support for its centered log density. This is independent of the
-- choice of a representative on a product-null set.
def supportBand (μ : Measure X) (ν : Measure Y) (r : X × Y → ℝ) (t : ℝ) : Prop :=
  ∀ᵐ x ∂μ,
    (∀ᵐ y ∂ν, Real.log (r (x, y)) - offset μ ν r ∈ Icc (-t) t) ∧
    ∀ s : Set ℝ, IsClosed s →
      (∀ᵐ y ∂ν, Real.log (r (x, y)) - offset μ ν r ∈ s) → Icc (-t) t ⊆ s

def rowSupport : Prop :=
  ∀ {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {σ : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {r : X × Y → ℝ}, 2 ≤ d → Ratio μ ν r → Uniform σ →
    ∀ {C t : ℝ} {A : X → Space d} {B : Y → Space d}, Fits μ ν σ r C t A B →
    supportBand μ ν r t

def uniqueDimension : Prop :=
  ∀ {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {σ : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {r : X × Y → ℝ}, 2 ≤ d → Ratio μ ν r → Uniform σ →
    ∀ {C t : ℝ} {A : X → Space d} {B : Y → Space d}, Fits μ ν σ r C t A B →
    ∀ {k : ℕ} {ρ : Measure (Space k)} [IsProbabilityMeasure ρ],
    2 ≤ k → Uniform ρ →
    ∀ {C' t' : ℝ} {A' : X → Space k} {B' : Y → Space k}, Fits μ ν ρ r C' t' A' B' →
    t = t' ∧ d = k

def finiteValuesExcluded : Prop :=
  ∀ {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {σ : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {r : X × Y → ℝ}, 2 ≤ d → Ratio μ ν r → Uniform σ →
    ∀ {C t : ℝ} {A : X → Space d} {B : Y → Space d}, Fits μ ν σ r C t A B →
    ∀ᵐ x ∂μ, ∀ s : Set ℝ, s.Finite → ¬ (∀ᵐ y ∂ν, r (x, y) ∈ s)

end
end FrontierRL.SphereRatio
set_option autoImplicit false

namespace FrontierRL.SphereRatio
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {σ : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {r : X × Y → ℝ} {C t : ℝ} {A : X → Space d} {B : Y → Space d}

theorem Uniform.closedRange (h : Uniform σ) {f : Space d → ℝ} (hf : Continuous f)
    {s : Set ℝ} (hs : IsClosed s) (ha : ∀ᵐ z ∂σ, f z ∈ s)
    {v : Space d} (hv : ‖v‖ = 1) : f v ∈ s := by
  obtain ⟨z, hz, hz'⟩ := (h.1.and (show ∀ᵐ z ∂σ, z ∈ σ.support from
    Measure.support_mem_ae)).exists
  let U := (Submodule.span ℝ ({z - v} : Set (Space d)))ᗮ.reflection
  have huv : U z = v := Submodule.reflection_sub (hz.trans hv.symm)
  have hmap : ∀ᵐ w ∂σ.map U, f w ∈ s := by rw [h.2 U]; exact ha
  have hp := ae_of_ae_map U.continuous.measurable.aemeasurable hmap
  by_contra hne
  have hopen : IsOpen {w | f (U w) ∉ s} := hs.isOpen_compl.preimage (hf.comp U.continuous)
  have hm : z ∈ {w | f (U w) ∉ s} := by simpa only [mem_setOf, huv]
  exact ((Measure.mem_support_iff_forall z).mp hz' _ (hopen.mem_nhds hm)).ne'
    (ae_iff.mp hp)

-- Two coordinates suffice to reach every projection between -1 and 1.
theorem projection (hd : 2 ≤ d) {u : Space d} (hu : ‖u‖ = 1)
    {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) : ∃ v : Space d, ‖v‖ = 1 ∧ ⟪u, v⟫ = c := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let e : Space d := EuclideanSpace.single i 1
  let f : Space d := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_single]
  have hf : ‖f‖ = 1 := by simp [f, EuclideanSpace.norm_single]
  have hef : ⟪e, f⟫ = 0 := by
    simp [e, f, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, hij]
  let b := Real.sqrt (1 - c ^ 2)
  have hb : b ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  let z := c • e + b • f
  have h₁ : ⟪e, z⟫ = c := by
    simp [z, inner_add_right, real_inner_smul_right, hef, real_inner_self_eq_norm_sq, he]
  have h₂ : ⟪f, z⟫ = b := by
    simp [z, inner_add_right, real_inner_smul_right, (real_inner_comm e f).trans hef,
      real_inner_self_eq_norm_sq, hf]
  have hz : ‖z‖ = 1 := by
    have hz2 : ‖z‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪c • e + b • f, z⟫ = 1
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h₁, h₂]
      nlinarith
    nlinarith [norm_nonneg z]
  let U := (Submodule.span ℝ ({e - u} : Set (Space d)))ᗮ.reflection
  have hU : U e = u := Submodule.reflection_sub (he.trans hu.symm)
  refine ⟨U z, (U.norm_map z).trans hz, ?_⟩
  rw [← hU, U.inner_map_map, h₁]

theorem checkedRowSupport : rowSupport := by
  intro d X Y _ _ μ ν σ _ _ _ r hd _ hs C t A B h
  filter_upwards [Measure.ae_ae_of_ae_prod h.logarithm] with x hx
  let f : Space d → ℝ := fun z => t * ⟪A x, z⟫
  have hf : Continuous f := continuous_const.mul (continuous_const.inner continuous_id)
  have he : ∀ᵐ y ∂ν, Real.log (r (x, y)) - offset μ ν r = f (B y) := by
    filter_upwards [hx] with y hy
    rw [hy, h.mean hs, add_sub_cancel_left]
  constructor
  · filter_upwards [he] with y hy
    rw [hy, mem_Icc, ← abs_le, show f (B y) = t * ⟪A x, B y⟫ from rfl,
      abs_mul, abs_of_pos h.temp]
    have hnorm := abs_real_inner_le_norm (A x) (B y)
    rw [h.units, h.goals, one_mul] at hnorm
    exact mul_le_of_le_one_right h.temp.le hnorm
  · intro s hclosed hmem c hc
    have hσ : ∀ᵐ z ∂σ, f z ∈ s := by
      rw [← h.distribution, ae_map_iff h.right.aemeasurable
        (hclosed.measurableSet.preimage hf.measurable)]
      filter_upwards [he, hmem] with y hy hys
      exact hy ▸ hys
    have hi : c / t ∈ Icc (-1 : ℝ) 1 := by
      exact ⟨(le_div_iff₀ h.temp).mpr (by simpa only [neg_one_mul] using hc.1),
        (div_le_iff₀ h.temp).mpr (by simpa only [one_mul] using hc.2)⟩
    obtain ⟨v, hv, hdot⟩ := projection hd (h.units x) hi
    have hfv := hs.closedRange hf hclosed hσ hv
    dsimp only [f] at hfv
    rwa [hdot, mul_div_cancel₀ _ h.temp.ne'] at hfv

theorem checkedExclusion : finiteValuesExcluded := by
  intro d X Y _ _ μ ν σ _ _ _ r hd hr hs C t A B h
  filter_upwards [checkedRowSupport hd hr hs h] with x hx
  intro s hfin hxmem
  let f := fun u => Real.log u - offset μ ν r
  have ht : -t < t := neg_lt_self h.temp
  have hsmall := hfin.image f
  have hsub : Icc (-t) t ⊆ f '' s := by
    apply hx.2 _ hsmall.isClosed
    filter_upwards [hxmem] with y hy
    exact mem_image_of_mem _ hy
  exact Icc_infinite ht (hsmall.subset hsub)

theorem checkedDimension : uniqueDimension := by
  intro d X Y _ _ μ ν σ _ _ _ r hd hr hs C t A B h k ρ _ hk hρ C' t' A' B' h'
  obtain ⟨x, hx, hx'⟩ :=
    ((checkedRowSupport hd hr hs h).and (checkedRowSupport hk hr hρ h')).exists
  have ht : t = t' := by
    have hsub := hx.2 _ isClosed_Icc hx'.1
    have hsub' := hx'.2 _ isClosed_Icc hx.1
    exact le_antisymm (hsub (right_mem_Icc.mpr (neg_le_self h.temp.le))).2
      (hsub' (right_mem_Icc.mpr (neg_le_self h'.temp.le))).2
  let V := ∫ x, ∫ y, (Real.log (r (x, y)) - offset μ ν r) ^ 2 ∂ν ∂μ
  have eq₁ : (d : ℝ) * V = t ^ 2 := by
    have heq : Real.sqrt ((d : ℝ) * V) = t := h.scaleEq hs
    exact (Real.sqrt_eq_iff_mul_self_eq_of_pos h.temp).mp heq |>.symm.trans (sq t).symm
  have eq₂ : (k : ℝ) * V = t' ^ 2 := by
    have heq : Real.sqrt ((k : ℝ) * V) = t' := h'.scaleEq hρ
    exact (Real.sqrt_eq_iff_mul_self_eq_of_pos h'.temp).mp heq |>.symm.trans (sq t').symm
  have hn : V ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at eq₁
    exact (pow_ne_zero 2 h.temp.ne') eq₁.symm
  rw [← ht] at eq₂
  have hc : (d : ℝ) = k := mul_right_cancel₀ hn (eq₁.trans eq₂.symm)
  exact ⟨ht, Nat.cast_injective hc⟩


end
end FrontierRL.SphereRatio

-- Public target comparisons and axiom reports.
example : FrontierRL.SphereRatio.calibration := FrontierRL.SphereRatio.checkedCalibration
#print axioms FrontierRL.SphereRatio.checkedCalibration
example : FrontierRL.SphereRatio.reconstruction := FrontierRL.SphereRatio.checkedReconstruction
#print axioms FrontierRL.SphereRatio.checkedReconstruction
example : FrontierRL.SphereRatio.criterion := FrontierRL.SphereRatio.checkedCriterion
#print axioms FrontierRL.SphereRatio.checkedCriterion
example : FrontierRL.SphereRatio.rigidity := FrontierRL.SphereRatio.checkedRigidity
#print axioms FrontierRL.SphereRatio.checkedRigidity
example : FrontierRL.SphereRatio.rowSupport := FrontierRL.SphereRatio.checkedRowSupport
#print axioms FrontierRL.SphereRatio.checkedRowSupport
example : FrontierRL.SphereRatio.finiteValuesExcluded := FrontierRL.SphereRatio.checkedExclusion
#print axioms FrontierRL.SphereRatio.checkedExclusion
example : FrontierRL.SphereRatio.uniqueDimension := FrontierRL.SphereRatio.checkedDimension
#print axioms FrontierRL.SphereRatio.checkedDimension

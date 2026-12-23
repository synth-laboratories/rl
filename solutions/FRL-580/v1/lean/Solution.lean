import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Convex.Function

set_option autoImplicit false
namespace FrontierRL.TDProfile

open Real
noncomputable section

open MeasureTheory
def halfNorm {X : Type} [MeasurableSpace X] (P : Measure X) (s : X → ℝ) :=
  (∫ x, |s x| ∂P) / 2

section
variable {X : Type} [MeasurableSpace X]

theorem reflection (P : Measure X) (s : X → ℝ) (hi : Integrable s P)
    (hz : ∫ x, s x ∂P = 0) (C : Set X) (hm : MeasurableSet C) :
    (∫ x, s x-2*C.indicator s x ∂P) = -(2*(∫ x in C, s x ∂P)) := by
  rw [integral_sub hi ((hi.indicator hm).const_mul _),integral_const_mul,
    integral_indicator hm,hz,zero_sub]

theorem envelope (P : Measure X) (s : X → ℝ) (hi : Integrable s P)
    (hz : ∫ x, s x ∂P = 0) (C : Set X) (hm : MeasurableSet C) :
    |∫ x in C, s x ∂P| ≤ halfNorm P s := by
  have h := abs_integral_le_integral_abs (μ := P) (f := fun x => s x-2*C.indicator s x)
  have hr (x : X) : |s x-2*C.indicator s x| = |s x| := by
    by_cases hc : x ∈ C
    · rw [Set.indicator_of_mem hc, show s x-2*s x = -s x by ring, abs_neg]
    simp [hc]
  simp_rw [hr] at h
  rw [reflection P s hi hz C hm,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  unfold halfNorm
  linarith

theorem negative_attains (P : Measure X) (s : X → ℝ) (hi : Integrable s P)
    (hz : ∫ x, s x ∂P = 0) (hm : Measurable s) :
    (∫ x in {y | s y ≤ 0}, s x ∂P) = -halfNorm P s := by
  have hr (x : X) : s x-2*{y | s y ≤ 0}.indicator s x = |s x| := by
    by_cases hc : s x ≤ 0
    · rw [Set.indicator_of_mem (show x ∈ {y | s y ≤ 0} from hc),abs_of_nonpos hc]
      ring
    simp [hc,abs_of_pos (lt_of_not_ge hc)]
  have h := reflection P s hi hz _ (measurableSet_le hm (measurable_const (a := 0)))
  simp_rw [hr] at h
  unfold halfNorm
  linarith
end

open MeasureTheory
section
variable {X : Type} [MeasurableSpace X] [AddCommMonoid X] [Module ℝ X]

def tests (X : Type) [MeasurableSpace X] [AddCommMonoid X] [Module ℝ X] :=
  {C : Set X | MeasurableSet C ∧ Convex ℝ C}

def convexSize (e : Set X → ℝ) := sSup ((fun C => |e C|) '' tests X)

theorem convex_squeeze (P : Measure X) (s : X → ℝ) (hi : Integrable s P)
    (hz : ∫ x, s x ∂P = 0) (hm : Measurable s) (hc : ConvexOn ℝ Set.univ s)
    (e : Set X → ℝ) {h δ : ℝ} (hh : 0 < h)
    (herr : ∀ C ∈ tests X, |e C-h*(∫ x in C, s x ∂P)| ≤ h*δ) :
    |convexSize e/h-halfNorm P s| ≤ δ := by
  let S := {x | s x ≤ 0}
  have hS : S ∈ tests X := by
    refine ⟨measurableSet_le hm measurable_const, ?_⟩
    simpa [S] using hc.convex_le 0
  let E := (fun C => |e C|) '' tests X
  have hu : ∀ a ∈ E, a ≤ h*halfNorm P s + h*δ := by
    rintro _ ⟨C,hC,rfl⟩
    have hb := mul_le_mul_of_nonneg_left (envelope P s hi hz C hC.1) hh.le
    have hr := abs_sub_abs_le_abs_sub (e C) (h*(∫ x in C, s x ∂P))
    rw [abs_mul, abs_of_pos hh] at hr
    linarith only [hr,hb,herr C hC]
  have hs' : |e S| ∈ E := ⟨S,hS,rfl⟩
  have hx : convexSize e ≤ h*halfNorm P s + h*δ := csSup_le ⟨_,hs'⟩ hu
  have hl : |e S| ≤ convexSize e := le_csSup ⟨_,hu⟩ hs'
  have hb : (∫ x in S, s x ∂P) = -halfNorm P s := negative_attains P s hi hz hm
  have hv := herr S hS
  rw [hb] at hv
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hh]
    linarith only [hl,neg_le_abs (e S), (abs_le.mp hv).2]
  rw [sub_le_iff_le_add,div_le_iff₀ hh]
  linarith only [hx]
end

open MeasureTheory Filter
open scoped Topology

theorem leading_limit {X : Type} [MeasurableSpace X] [AddCommMonoid X] [Module ℝ X]
    (P : Measure X) (s : X → ℝ) (hi : Integrable s P)
    (hz : ∫ x, s x ∂P = 0) (hm : Measurable s) (hc : ConvexOn ℝ Set.univ s)
    (e : ℕ → Set X → ℝ) (h δ : ℕ → ℝ)
    (hh : ∀ᶠ n in atTop, 0 < h n)
    (hδ : Tendsto δ atTop (𝓝 0))
    (herr : ∀ᶠ n in atTop, ∀ C ∈ tests X,
       |e n C-h n*(∫ x in C, s x ∂P)| ≤ h n*δ n) :
    Tendsto (fun n => convexSize (e n)/h n) atTop (𝓝 (halfNorm P s)) := by
  have hu : ∀ᶠ n in atTop, |convexSize (e n)/h n-halfNorm P s| ≤ δ n := by
    filter_upwards [hh, herr] with i h1 h2
    exact convex_squeeze _ _ hi hz hm hc _ h1 h2
  have hx : Tendsto (fun n => convexSize (e n)/h n) atTop (𝓝 (halfNorm P s-0)) := by
    have hh' := (tendsto_const_nhds (x := halfNorm P s)).sub hδ
    have hg := (tendsto_const_nhds (x := halfNorm P s)).add hδ
    rw [add_zero] at hg
    rw [sub_zero] at hh' ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh' hg ?_ ?_
    · filter_upwards [hu] with n hn
      linarith [(abs_le.mp hn).1]
    filter_upwards [hu] with n hn
    linarith [(abs_le.mp hn).2]
  simpa using hx

open MeasureTheory
section
variable {B : Type} [MeasurableSpace B]

theorem mirror (x y : ℝ) : |x+y| + |-x+y| = 2*max |x| |y| := by
  have hb : ∀ u : ℝ, u ≤ |u| := le_abs_self
  have hn : ∀ u : ℝ, -u ≤ |u| := neg_le_abs
  by_cases h : |x| ≤ |y|
  · rw [max_eq_right h]
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy] at h ⊢
      rw [abs_of_nonneg (by linarith [hn x] : 0 ≤ x+y),abs_of_nonneg (by linarith [hb x] : 0 ≤ -x+y)]
      ring
    rw [abs_of_nonpos hy] at h ⊢
    rw [abs_of_nonpos (by linarith [hb x] : x+y ≤ 0),abs_of_nonpos (by linarith [hn x] : -x+y ≤ 0)]
    ring
  rw [max_eq_left (le_of_not_ge h)]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h ⊢
    rw [abs_of_nonneg (by linarith [hn y] : 0 ≤ x+y),abs_of_nonpos (by linarith [hb y] : -x+y ≤ 0)]
    ring
  rw [abs_of_nonpos hx] at h ⊢
  rw [abs_of_nonpos (by linarith [hb y] : x+y ≤ 0),abs_of_nonneg (by linarith [hn y] : 0 ≤ -x+y)]
  ring

def criterion (P : Measure B) (U W : B → ℝ) (t : ℝ) :=
  ∫ x, max (t*U x) (W x/t) ∂P

theorem max_int {P : Measure B} {U W : B → ℝ} (hU : Integrable U P) (hW : Integrable W P) (t : ℝ) :
    Integrable (fun x => max (t*U x) (W x/t)) P :=
  (hU.const_mul t).sup (hW.div_const t)

theorem reflect_score {P : Measure B} {U W : B → ℝ} (hU : Integrable U P) (hW : Integrable W P)
    {R : B ≃ᵐ B} (hp : MeasurePreserving R P P) (ho : ∀ x, U (R x) = -U x) (he : ∀ x, W (R x) = W x)
    {t : ℝ} (ht : 0 < t) :
    halfNorm P (fun x => t*U x+W x/t) =
    criterion P (fun x => |U x|) (fun x => |W x|) t / 2 := by
  have h (x : B) : |t*U x+W x/t| + |t*U (R x)+W (R x)/t| = 2*max (t*|U x|) (|W x| / t) := by
    rw [ho,he,mul_neg, mirror,abs_mul,abs_div,abs_of_pos ht]
  have hj : Integrable (fun x => |t*U (R x)+W (R x)/t|) P := by
    simp_rw [ho,he]
    exact ((hU.neg.const_mul _).add (hW.div_const _)).abs
  have ha := integral_add ((hU.const_mul t).add (hW.div_const t)).abs hj
  change (∫ x, |t*U x+W x/t| + |t*U (R x)+W (R x)/t| ∂P) =
    (∫ x, |t*U x+W x/t| ∂P)+(∫ x, |t*U (R x)+W (R x)/t| ∂P) at ha
  rw [hp.integral_comp' (fun x => |t*U x+W x/t|)] at ha
  simp_rw [h, integral_const_mul] at ha
  unfold halfNorm criterion
  linarith only [ha]
end

open MeasureTheory
section
variable {B : Type} [MeasurableSpace B]

theorem cubic {x : ℝ} (hx : 0 ≤ x) : 2*x-x^3 ≤ 4*√6/9 := by
  have h := mul_nonneg (sq_nonneg (x-√6/3)) (show 0 ≤ x+2*√6/3 by positivity)
  have h6 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  linarith only [h, congrArg (fun z => z*x) h6, congrArg (fun z => z*√6) h6]

theorem balance_point (x y t : ℝ) (hy : 0 ≤ y) (ht : 1 ≤ t) :
    max x y ≤ (1/t)*max (t*x) (y/t)+(1-(1/t)^2)*y := by
  have h0 : 0 < t := by linarith
  have hu : 1/t ≤ 1 := (div_le_one h0).mpr ht
  have hm : 0 ≤ 1-(1/t)^2 := by nlinarith [show 0 ≤ 1/t by positivity]
  apply max_le
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hm hy)
    conv_lhs => rw [show x = (1/t)*(t*x) by field_simp]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (le_max_right (t*x) (y/t)) (by positivity : 0 ≤ 1/t)
  linarith only [h1, show (1/t)*(y/t)+(1-(1/t)^2)*y = y by field_simp;ring]

theorem large_scale {P : Measure B} {U W : B → ℝ} (hU : Integrable U P) (hW : Integrable W P)
    (hu : ∀ x, 0 ≤ U x) (hw : ∀ x, 0 ≤ W x)
    (hm : (∫ x, U x ∂P) = ∫ x, W x ∂P)
    {t : ℝ} (ht : 1 ≤ t) :
    criterion P U W 1 ≤ 4*√6/9 * criterion P U W t := by
  have h0 : 0 < t := by linarith
  have hi := max_int hU hW t
  have hx : 0 ≤ criterion P U W t :=
    integral_nonneg (fun x => le_trans (mul_nonneg h0.le (hu x)) (le_max_left _ _))
  have hb := integral_mono (hU.const_mul t) hi
    (show (fun x => t*U x) ≤ fun x => max (t*U x) (W x/t) from fun x => le_max_left _ _)
  rw [integral_const_mul, hm] at hb
  have h1 : (∫ x, W x ∂P) ≤ 1/t*criterion P U W t := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h0,mul_comm]
    exact hb
  have hv := integral_mono (max_int hU hW 1)
    ((hi.const_mul (1/t)).add (hW.const_mul (1-(1/t)^2)))
    (fun x => by simpa only [one_mul,div_one] using balance_point (U x) (W x) t (hw x) ht)
  simp only [Pi.add_apply] at hv
  rw [integral_add (hi.const_mul _) (hW.const_mul _),integral_const_mul,integral_const_mul] at hv
  refine le_trans hv ?_
  have hc : 0 ≤ 1-(1/t)^2 := by
    nlinarith [show 0 ≤ 1/t by positivity, (div_le_one h0).mpr ht]
  have hz := mul_le_mul_of_nonneg_left h1 hc
  have hh := mul_le_mul_of_nonneg_right (cubic (x := 1/t) (by positivity)) hx
  unfold criterion at hz hh ⊢
  linarith only [hz, hh]
end

open MeasureTheory
section
variable {B : Type} [MeasurableSpace B]

theorem exchange (P : Measure B) (U W : B → ℝ) (t : ℝ) :
    criterion P W U (1/t) = criterion P U W t := by
  have hx (x : B) : max (1/t*W x) (U x/(1/t)) = max (t*U x) (W x/t) := by
    rw [max_comm,one_div,div_inv_eq_mul,inv_mul_eq_div,mul_comm]
  unfold criterion
  simp_rw [hx]

theorem both_scales {P : Measure B} {U W : B → ℝ} (hU : Integrable U P) (hW : Integrable W P)
    (hu : ∀ x, 0 ≤ U x) (hw : ∀ x, 0 ≤ W x)
    (hm : (∫ x, U x ∂P) = ∫ x, W x ∂P)
    {t : ℝ} (ht : 0 < t) :
    criterion P U W 1 ≤ 4*√6/9 * criterion P U W t := by
  rcases le_total 1 t with h|h
  · exact large_scale hU hW hu hw hm h
  have hx := large_scale hW hU hw hu hm.symm ((one_le_div ht).mpr h)
  rw [exchange] at hx
  have hz := exchange P U W 1
  rw [div_one] at hz
  rwa [hz] at hx

def balanced (P : Measure B) (U W : B → ℝ) :=
  √((∫ x, W x ∂P) / (∫ x, U x ∂P))

theorem rescale (P : Measure B) (U W : B → ℝ) (b t : ℝ) :
    criterion P (fun x => b*U x) (fun x => W x/b) t = criterion P U W (t*b) := by
  unfold criterion
  simp_rw [← mul_assoc,div_div, mul_comm b t]

theorem balanced_rule {P : Measure B} {U W : B → ℝ} (hU : Integrable U P) (hW : Integrable W P)
    (hu : ∀ x, 0 ≤ U x) (hw : ∀ x, 0 ≤ W x)
    (hx : 0 < ∫ x, U x ∂P) (hy : 0 < ∫ x, W x ∂P)
    {t : ℝ} (ht : 0 < t) :
    criterion P U W (balanced P U W) ≤ 4*√6/9 * criterion P U W t := by
  let b := balanced P U W
  have hb : 0 < b := Real.sqrt_pos.mpr (div_pos hy hx)
  have hm : (∫ x, b*U x ∂P) = ∫ x, W x/b ∂P := by
    rw [integral_const_mul,integral_div,eq_div_iff hb.ne',mul_right_comm,← sq,
      show b^2 = (∫ x, W x ∂P)/(∫ x, U x ∂P) from Real.sq_sqrt (div_pos hy hx).le,
      div_mul_cancel₀ _ hx.ne']
  have hv := both_scales (hU.const_mul b) (hW.div_const b)
    (fun x => mul_nonneg hb.le (hu x)) (fun x => div_nonneg (hw x) hb.le) hm (div_pos ht hb)
  rw [rescale,rescale,one_mul,div_mul_cancel₀ _ hb.ne'] at hv
  exact hv
end

-- A normalized pair with masses 2/3 on (1,3/2) and 1/3 on (1,0).
def pairMass (t : ℝ) := (2*max t (3/2/t)+max t (0/t))/3

theorem pair_sharp :
    pairMass 1 = 4/3 ∧ pairMass (√6/2) = √6/2 ∧
    pairMass 1 = 4*√6/9 * pairMass (√6/2) ∧ 4*√6/9 < (1.089:ℝ) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have h : 0 < √6/2 := by positivity
  have he : (3:ℝ)/2/(√6/2) = √6/2 := (div_eq_iff h.ne').mpr (by linarith)
  have hi : pairMass 1 = 4/3 := by norm_num [pairMass]
  have hx : pairMass (√6/2) = √6/2 := by
    unfold pairMass
    rw [he,max_self,zero_div,max_eq_left h.le]
    ring
  exact ⟨hi,hx,by rw [hi,hx]; linarith,by nlinarith⟩

open MeasureTheory
section
variable {B : Type} [MeasurableSpace B] {X : Type} [NormedAddCommGroup X]

theorem transfer (P : Measure B) [IsFiniteMeasure P] (U V : B → X)
    (S T : Set X) {r : ℝ} (hr : 0 < r)
    (hu : MeasurableSet (U ⁻¹' S)) (hv : MeasurableSet (V ⁻¹' T))
    (hc : ∀ x ∈ S, ∀ y, ‖x-y‖ ≤ r → y ∈ T)
    (hi : Integrable (fun a => ‖U a-V a‖^4) P) :
    P.real (U ⁻¹' S) ≤ P.real (V ⁻¹' T) + (∫ a, ‖U a-V a‖^4 ∂P)/r^4 := by
  have hh := (integrable_const (μ := P) (1:ℝ)).indicator hv
  have hx (a : B) : (U ⁻¹' S).indicator 1 a ≤
      (V ⁻¹' T).indicator (fun _ => (1:ℝ)) a + ‖U a-V a‖^4/r^4 := by
    by_cases h : a ∈ V ⁻¹' T
    · rw [Set.indicator_of_mem h]
      by_cases k : a ∈ U ⁻¹' S
      · rw [Set.indicator_of_mem k, Pi.one_apply]
        exact le_add_of_nonneg_right (by positivity)
      rw [Set.indicator_of_notMem k]
      positivity
    rw [Set.indicator_of_notMem h, zero_add]
    by_cases k : a ∈ U ⁻¹' S
    · rw [Set.indicator_of_mem k, Pi.one_apply,le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hr.le (le_of_not_ge (fun h' => h (hc (U a) k (V a) h'))) 4
    rw [Set.indicator_of_notMem k]
    positivity
  rw [← integral_indicator_one hu]
  refine le_trans (integral_mono ((integrable_const (μ := P) (1:ℝ)).indicator hu)
    (hh.add (hi.div_const (r^4))) hx) ?_
  simp only [Pi.add_apply]
  rw [integral_add hh (hi.div_const _),integral_div]
  exact le_of_eq (congrArg (fun x => x + (∫ a, ‖U a-V a‖^4 ∂P)/r^4) (integral_indicator_one hv))

theorem fourth_slack {α : ℝ} (ha : 1/2 < α) (hb : α < 1) :
    let a := min (α-1/2) (1-α)
    0 < a ∧ a ≤ 1/4 ∧ 5*a+4*(1/32) < 2*α := by
  dsimp
  rcases le_total (α-1/2) (1-α) with h|h
  · rw [min_eq_left h]
    constructor
    · linarith
    constructor <;> linarith
  rw [min_eq_right h]
  constructor
  · linarith
  constructor <;> linarith
end

open MeasureTheory
section
variable {B : Type} [MeasurableSpace B]

-- One step of the lagged martingale estimate. The mixed second bound follows
-- by Cauchy-Schwarz and the cubic term integrates to zero by conditioning.
theorem fourth_step (P : Measure B) (X Y : B → ℝ)
    (hX : Integrable (fun a => X a^4) P) (hY : Integrable (fun a => Y a^4) P)
    (hm : Integrable (fun a => (X a)^2*(Y a)^2) P)
    (hc : Integrable (fun a => (X a)^3*Y a) P)
    (hz : (∫ a, (X a)^3*Y a ∂P) = 0)
    {s u : ℝ} (hs : (∫ a, X a^4 ∂P) ≤ s^4) (hu : (∫ a, Y a^4 ∂P) ≤ u^4)
    (hb : (∫ a, (X a)^2*(Y a)^2 ∂P) ≤ s^2*u^2) :
    (∫ a, (X a+Y a)^4 ∂P) ≤ (s^2+4*u^2)^2 := by
  have h (a : B) : (X a+Y a)^4 ≤
      (X a^4 + 4*((X a)^3*Y a)) + 8*((X a)^2*(Y a)^2) + 3*Y a^4 := by
    linarith only [sq_nonneg (X a*Y a-Y a^2)]
  have hx := integral_mono_of_nonneg (μ := P)
    (Filter.Eventually.of_forall (fun a => show 0 ≤ (X a+Y a)^4 by positivity))
    (((hX.add (hc.const_mul 4)).add (hm.const_mul 8)).add (hY.const_mul 3))
    (Filter.Eventually.of_forall h)
  simp only [Pi.add_apply] at hx
  erw [integral_add ((hX.add (hc.const_mul 4)).add (hm.const_mul 8)) (hY.const_mul 3),
    integral_add (hX.add (hc.const_mul 4)) (hm.const_mul 8),
    integral_add hX (hc.const_mul 4),integral_const_mul,integral_const_mul,integral_const_mul,hz] at hx
  linarith only [hx,hs,hu,hb,show 0 ≤ u^4 by positivity]
end

-- Two independent equiprobable states, using adjacent pairs in the update.
def feature (x : Bool) : ℝ := if x then 1 else 1/2
def pairA (x y : Bool) : ℝ := feature x*(feature x - feature y/2)
def theta : ℝ := 24/11
def xi (x y : Bool) : ℝ := feature x - pairA x y*theta
def fluct (x y : Bool) : ℝ := 11/32-pairA x y
def eachSign (f : Bool → ℝ) := (f true+f false)/2
def adjacent (f : Bool → Bool → ℝ) := eachSign (fun x => eachSign (f x))
def overlap (f g : Bool → Bool → ℝ) :=
  eachSign (fun x => eachSign fun y => eachSign fun z => f x y*g y z)
def gammaAdj := adjacent (fun x y => xi x y^2) + 2*overlap xi xi
def gammaSplit := adjacent (fun x y => xi x y^2)
def lag := overlap xi fluct

theorem feature_bounds (x : Bool) : 0 < feature x ∧ feature x ≤ 1 := by
  cases x <;> norm_num [feature]

theorem population :
    eachSign (fun x => feature x^2) = 5/8 ∧
    adjacent pairA = 11/32 ∧ eachSign feature = adjacent pairA*theta ∧
    adjacent xi = 0 ∧ adjacent fluct = 0 := by
  norm_num [adjacent,eachSign,theta,xi,fluct,pairA,feature]

theorem covariances :
    gammaAdj = 29/968 ∧ gammaSplit = 346/1936 ∧
    lag = -(81/1408) ∧ 0 < gammaAdj ∧ gammaAdj < gammaSplit ∧ lag < 0 := by
  norm_num [gammaAdj,gammaSplit,lag,adjacent,overlap,eachSign,xi,fluct,pairA,feature,theta]

def variance := gammaAdj/(adjacent pairA)^2
def shift (u : ℝ) := 4*u*lag/(adjacent pairA)
def correction (u : ℝ) := variance/(2*u*adjacent pairA)

theorem coefficients :
    0 < variance ∧ shift (1/4)/√variance = -81/(32*√58) ∧
    correction (1/4)/variance = 64/11 ∧
    correction 1/(2*variance) = 8/11 := by
  have hv : variance = 8^2*58/121^2 := by
    unfold variance
    rw [covariances.1,population.2.1]
    norm_num
  have hs : √variance = 8*√58/121 := by
    rw [hv,Real.sqrt_div (by norm_num),Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hs]
  unfold shift correction
  rw [population.2.1, covariances.2.2.1, hv]
  norm_num
  field_simp
  ring

def bell (z : ℝ) := Real.exp (-(z^2)/2)/√(2*Real.pi)

theorem bell_deriv (x : ℝ) : HasDerivAt bell (-x*bell x) x := by
  have h := (((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp).div_const (√(2*Real.pi))
  unfold bell
  convert h using 1
  norm_num
  ring

theorem bell_even (x : ℝ) : bell (-x) = bell x := by simp [bell]

theorem antiderivative (r x : ℝ) :
    HasDerivAt (fun z => (z+r)*bell z) ((1-x^2-r*x)*bell x) x := by
  convert ((hasDerivAt_id' x).add_const r).mul (bell_deriv x) using 1
  ring

theorem scalar_interval {t : ℝ} (ht : 0 < t) (z : ℝ) :
    z^2+(1/t-t)*z-1 ≤ 0 ↔ -1/t ≤ z ∧ z ≤ t := by
  have he : z^2+(1/t-t)*z-1 = (z+1/t)*(z-t) := by field_simp; ring
  rw [he, mul_nonpos_iff, neg_div]
  have hp : 0 < 1/t := by positivity
  constructor
  · rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> constructor <;> linarith
  rintro ⟨h1,h2⟩
  exact Or.inl ⟨by linarith,by linarith⟩

theorem scalar_integral {t : ℝ} (ht : 0 < t) :
    (∫ z in (-1/t)..t, (1-z^2-(1/t-t)*z)*bell z) = bell t/t+t*bell (1/t) := by
  have hf : Continuous (fun z => (1-z^2-(1/t-t)*z)*bell z) := by unfold bell; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => antiderivative (1/t-t) z) (hf.intervalIntegrable _ _)]
  rw [neg_div, bell_even]
  field_simp
  ring

def edgeMass (t : ℝ) := bell t/t+t*bell (1/t)

theorem edge_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt edgeMass ((1+1/t^2)*(bell (1/t)-bell t)) t := by
  have hx := hasDerivAt_id' t
  have hi : HasDerivAt (fun x : ℝ => 1/x) (-(1/t^2)) t := by
    simpa only [one_div,neg_div] using hx.inv ht.ne'
  have h := ((bell_deriv t).div hx ht.ne').add (hx.mul ((bell_deriv _).comp t hi))
  convert h using 1
  simp only [Function.comp_apply]
  field_simp
  ring

def varianceObjective (t : ℝ) := edgeMass t ^ 2 / (1/t-t)

theorem scalar_deriv {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    HasDerivAt varianceObjective
      ((1+1/t^2)*edgeMass t/(t*(1/t-t)^2) *
        ((2-t^2)*bell (1/t)-(1-2*t^2)*bell t)) t := by
  have hp : 0 < 1/t-t := sub_pos.mpr ((lt_div_iff₀ ht).mpr (by nlinarith))
  have hi : HasDerivAt (fun x : ℝ => 1/x) (-(1/t^2)) t := by
    simpa only [one_div,neg_div] using (hasDerivAt_id' t).inv ht.ne'
  have h := ((edge_deriv ht).pow 2).div (hi.sub (hasDerivAt_id' t)) hp.ne'
  convert h using 1
  simp only [Pi.sub_apply, Pi.pow_apply]
  rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
  have hE : (2-t^2)*bell (1/t)-(1-2*t^2)*bell t =
      t*(2*(bell (1/t)-bell t)*(1/t-t)+edgeMass t) := by
    unfold edgeMass
    field_simp
    ring
  rw [hE]
  ring

end
open MeasureTheory Filter
open scoped Topology

-- Target comparisons and dependency checks.
example : ∀ {X : Type} [MeasurableSpace X], ∀ (P : Measure X) (s : X → ℝ) (_hi : Integrable s P) (_hz : ∫ x, s x ∂P = 0) (C : Set X) (_hm : MeasurableSet C), (∫ x, s x-2*C.indicator s x ∂P) = -(2*(∫ x in C, s x ∂P)) := FrontierRL.TDProfile.reflection
#print axioms FrontierRL.TDProfile.reflection
example : ∀ {X : Type} [MeasurableSpace X], ∀ (P : Measure X) (s : X → ℝ) (_hi : Integrable s P) (_hz : ∫ x, s x ∂P = 0) (C : Set X) (_hm : MeasurableSet C), |∫ x in C, s x ∂P| ≤ halfNorm P s := FrontierRL.TDProfile.envelope
#print axioms FrontierRL.TDProfile.envelope
example : ∀ {X : Type} [MeasurableSpace X], ∀ (P : Measure X) (s : X → ℝ) (_hi : Integrable s P) (_hz : ∫ x, s x ∂P = 0) (_hm : Measurable s), (∫ x in {y | s y ≤ 0}, s x ∂P) = -halfNorm P s := FrontierRL.TDProfile.negative_attains
#print axioms FrontierRL.TDProfile.negative_attains
example : ∀ {X : Type} [MeasurableSpace X] [AddCommMonoid X] [Module ℝ X], ∀ (P : Measure X) (s : X → ℝ) (_hi : Integrable s P) (_hz : ∫ x, s x ∂P = 0) (_hm : Measurable s) (_hc : ConvexOn ℝ Set.univ s) (e : Set X → ℝ) {h δ : ℝ} (_hh : 0 < h) (_herr : ∀ C ∈ tests X, |e C-h*(∫ x in C, s x ∂P)| ≤ h*δ), |convexSize e/h-halfNorm P s| ≤ δ := FrontierRL.TDProfile.convex_squeeze
#print axioms FrontierRL.TDProfile.convex_squeeze
example : ∀ {X : Type} [MeasurableSpace X] [AddCommMonoid X] [Module ℝ X] (P : Measure X) (s : X → ℝ) (_hi : Integrable s P) (_hz : ∫ x, s x ∂P = 0) (_hm : Measurable s) (_hc : ConvexOn ℝ Set.univ s) (e : ℕ → Set X → ℝ) (h δ : ℕ → ℝ) (_hh : ∀ᶠ n in atTop, 0 < h n) (_hδ : Tendsto δ atTop (𝓝 0)) (_herr : ∀ᶠ n in atTop, ∀ C ∈ tests X, |e n C-h n*(∫ x in C, s x ∂P)| ≤ h n*δ n), Tendsto (fun n => convexSize (e n)/h n) atTop (𝓝 (halfNorm P s)) := FrontierRL.TDProfile.leading_limit
#print axioms FrontierRL.TDProfile.leading_limit
example : ∀ (x y : ℝ), |x+y| + |-x+y| = 2*max |x| |y| := FrontierRL.TDProfile.mirror
#print axioms FrontierRL.TDProfile.mirror
example : ∀ {B : Type} [MeasurableSpace B], ∀ {P : Measure B} {U W : B → ℝ} (_hU : Integrable U P) (_hW : Integrable W P) (t : ℝ), Integrable (fun x => max (t*U x) (W x/t)) P := FrontierRL.TDProfile.max_int
#print axioms FrontierRL.TDProfile.max_int
example : ∀ {B : Type} [MeasurableSpace B], ∀ {P : Measure B} {U W : B → ℝ} (_hU : Integrable U P) (_hW : Integrable W P) {R : B ≃ᵐ B} (_hp : MeasurePreserving R P P) (_ho : ∀ x, U (R x) = -U x) (_he : ∀ x, W (R x) = W x) {t : ℝ} (_ht : 0 < t), halfNorm P (fun x => t*U x+W x/t) = criterion P (fun x => |U x|) (fun x => |W x|) t / 2 := FrontierRL.TDProfile.reflect_score
#print axioms FrontierRL.TDProfile.reflect_score
example : ∀ {x : ℝ} (_hx : 0 ≤ x), 2*x-x^3 ≤ 4*√6/9 := FrontierRL.TDProfile.cubic
#print axioms FrontierRL.TDProfile.cubic
example : ∀ (x y t : ℝ) (_hy : 0 ≤ y) (_ht : 1 ≤ t), max x y ≤ (1/t)*max (t*x) (y/t)+(1-(1/t)^2)*y := FrontierRL.TDProfile.balance_point
#print axioms FrontierRL.TDProfile.balance_point
example : ∀ {B : Type} [MeasurableSpace B], ∀ {P : Measure B} {U W : B → ℝ} (_hU : Integrable U P) (_hW : Integrable W P) (_hu : ∀ x, 0 ≤ U x) (_hw : ∀ x, 0 ≤ W x) (_hm : (∫ x, U x ∂P) = ∫ x, W x ∂P) {t : ℝ} (_ht : 1 ≤ t), criterion P U W 1 ≤ 4*√6/9 * criterion P U W t := FrontierRL.TDProfile.large_scale
#print axioms FrontierRL.TDProfile.large_scale
example : ∀ {B : Type} [MeasurableSpace B], ∀ (P : Measure B) (U W : B → ℝ) (t : ℝ), criterion P W U (1/t) = criterion P U W t := FrontierRL.TDProfile.exchange
#print axioms FrontierRL.TDProfile.exchange
example : ∀ {B : Type} [MeasurableSpace B], ∀ {P : Measure B} {U W : B → ℝ} (_hU : Integrable U P) (_hW : Integrable W P) (_hu : ∀ x, 0 ≤ U x) (_hw : ∀ x, 0 ≤ W x) (_hm : (∫ x, U x ∂P) = ∫ x, W x ∂P) {t : ℝ} (_ht : 0 < t), criterion P U W 1 ≤ 4*√6/9 * criterion P U W t := FrontierRL.TDProfile.both_scales
#print axioms FrontierRL.TDProfile.both_scales
example : ∀ {B : Type} [MeasurableSpace B], ∀ (P : Measure B) (U W : B → ℝ) (b t : ℝ), criterion P (fun x => b*U x) (fun x => W x/b) t = criterion P U W (t*b) := FrontierRL.TDProfile.rescale
#print axioms FrontierRL.TDProfile.rescale
example : ∀ {B : Type} [MeasurableSpace B], ∀ {P : Measure B} {U W : B → ℝ} (_hU : Integrable U P) (_hW : Integrable W P) (_hu : ∀ x, 0 ≤ U x) (_hw : ∀ x, 0 ≤ W x) (_hx : 0 < ∫ x, U x ∂P) (_hy : 0 < ∫ x, W x ∂P) {t : ℝ} (_ht : 0 < t), criterion P U W (balanced P U W) ≤ 4*√6/9 * criterion P U W t := FrontierRL.TDProfile.balanced_rule
#print axioms FrontierRL.TDProfile.balanced_rule
example : pairMass 1 = 4/3 ∧ pairMass (√6/2) = √6/2 ∧ pairMass 1 = 4*√6/9 * pairMass (√6/2) ∧ 4*√6/9 < (1.089:ℝ) := FrontierRL.TDProfile.pair_sharp
#print axioms FrontierRL.TDProfile.pair_sharp
example : ∀ {B : Type} [MeasurableSpace B] {X : Type} [NormedAddCommGroup X], ∀ (P : Measure B) [IsFiniteMeasure P] (U V : B → X) (S T : Set X) {r : ℝ} (_hr : 0 < r) (_hu : MeasurableSet (U ⁻¹' S)) (_hv : MeasurableSet (V ⁻¹' T)) (_hc : ∀ x ∈ S, ∀ y, ‖x-y‖ ≤ r → y ∈ T) (_hi : Integrable (fun a => ‖U a-V a‖^4) P), P.real (U ⁻¹' S) ≤ P.real (V ⁻¹' T) + (∫ a, ‖U a-V a‖^4 ∂P)/r^4 := FrontierRL.TDProfile.transfer
#print axioms FrontierRL.TDProfile.transfer
example : ∀ {α : ℝ} (_ha : 1/2 < α) (_hb : α < 1), let a := min (α-1/2) (1-α); 0 < a ∧ a ≤ 1/4 ∧ 5*a+4*(1/32) < 2*α := FrontierRL.TDProfile.fourth_slack
#print axioms FrontierRL.TDProfile.fourth_slack
example : ∀ {B : Type} [MeasurableSpace B], ∀ (P : Measure B) (X Y : B → ℝ) (_hX : Integrable (fun a => X a^4) P) (_hY : Integrable (fun a => Y a^4) P) (_hm : Integrable (fun a => (X a)^2*(Y a)^2) P) (_hc : Integrable (fun a => (X a)^3*Y a) P) (_hz : (∫ a, (X a)^3*Y a ∂P) = 0) {s u : ℝ} (_hs : (∫ a, X a^4 ∂P) ≤ s^4) (_hu : (∫ a, Y a^4 ∂P) ≤ u^4) (_hb : (∫ a, (X a)^2*(Y a)^2 ∂P) ≤ s^2*u^2), (∫ a, (X a+Y a)^4 ∂P) ≤ (s^2+4*u^2)^2 := FrontierRL.TDProfile.fourth_step
#print axioms FrontierRL.TDProfile.fourth_step
example : ∀ (x : Bool), 0 < feature x ∧ feature x ≤ 1 := FrontierRL.TDProfile.feature_bounds
#print axioms FrontierRL.TDProfile.feature_bounds
example : eachSign (fun x => feature x^2) = 5/8 ∧ adjacent pairA = 11/32 ∧ eachSign feature = adjacent pairA*theta ∧ adjacent xi = 0 ∧ adjacent fluct = 0 := FrontierRL.TDProfile.population
#print axioms FrontierRL.TDProfile.population
example : gammaAdj = 29/968 ∧ gammaSplit = 346/1936 ∧ lag = -(81/1408) ∧ 0 < gammaAdj ∧ gammaAdj < gammaSplit ∧ lag < 0 := FrontierRL.TDProfile.covariances
#print axioms FrontierRL.TDProfile.covariances
example : 0 < variance ∧ shift (1/4)/√variance = -81/(32*√58) ∧ correction (1/4)/variance = 64/11 ∧ correction 1/(2*variance) = 8/11 := FrontierRL.TDProfile.coefficients
#print axioms FrontierRL.TDProfile.coefficients
example : ∀ (x : ℝ), HasDerivAt bell (-x*bell x) x := FrontierRL.TDProfile.bell_deriv
#print axioms FrontierRL.TDProfile.bell_deriv
example : ∀ (x : ℝ), bell (-x) = bell x := FrontierRL.TDProfile.bell_even
#print axioms FrontierRL.TDProfile.bell_even
example : ∀ (r x : ℝ), HasDerivAt (fun z => (z+r)*bell z) ((1-x^2-r*x)*bell x) x := FrontierRL.TDProfile.antiderivative
#print axioms FrontierRL.TDProfile.antiderivative
example : ∀ {t : ℝ} (_ht : 0 < t) (z : ℝ), z^2+(1/t-t)*z-1 ≤ 0 ↔ -1/t ≤ z ∧ z ≤ t := FrontierRL.TDProfile.scalar_interval
#print axioms FrontierRL.TDProfile.scalar_interval
example : ∀ {t : ℝ} (_ht : 0 < t), (∫ z in (-1/t)..t, (1-z^2-(1/t-t)*z)*bell z) = bell t/t+t*bell (1/t) := FrontierRL.TDProfile.scalar_integral
#print axioms FrontierRL.TDProfile.scalar_integral
example : ∀ {t : ℝ} (_ht : 0 < t), HasDerivAt edgeMass ((1+1/t^2)*(bell (1/t)-bell t)) t := FrontierRL.TDProfile.edge_deriv
#print axioms FrontierRL.TDProfile.edge_deriv
example : ∀ {t : ℝ} (_ht : 0 < t) (_ht' : t < 1), HasDerivAt varianceObjective ((1+1/t^2)*edgeMass t/(t*(1/t-t)^2) * ((2-t^2)*bell (1/t)-(1-2*t^2)*bell t)) t := FrontierRL.TDProfile.scalar_deriv
#print axioms FrontierRL.TDProfile.scalar_deriv

end FrontierRL.TDProfile

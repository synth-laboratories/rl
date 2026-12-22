import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
namespace FrontierRL.Neyman317.Allocation

noncomputable section

def clipVariance (c v : ℝ) : ℝ := max c (min (1/c) v)

def clippedFraction (c v₀ v₁ : ℝ) : ℝ :=
  Real.sqrt (clipVariance c v₀) /
    (Real.sqrt (clipVariance c v₀) + Real.sqrt (clipVariance c v₁))

def trueFraction (v₀ v₁ : ℝ) : ℝ :=
  Real.sqrt v₀ / (Real.sqrt v₀ + Real.sqrt v₁)

def lowerProbability (c : ℝ) : ℝ := c/(1+c)

def varianceTolerance (c ε : ℝ) : ℝ := c^2*ε/100

theorem varianceBounds (c v : ℝ) (hc : 0 < c) (h1 : c ≤ 1) :
    c ≤ clipVariance c v ∧ clipVariance c v ≤ 1/c := by
  have hcc : c ≤ 1/c := (le_div_iff₀ hc).2 (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h1)])
  exact ⟨le_max_left _ _, max_le hcc (min_le_left _ _)⟩

theorem clipClose (c estimate truth : ℝ) (ht : c ≤ truth ∧ truth ≤ 1/c) :
    |clipVariance c estimate - truth| ≤ |estimate - truth| := by
  have h₀ : truth - |estimate-truth| ≤ estimate := by linarith [neg_abs_le (estimate-truth)]
  have h₁ : estimate ≤ truth + |estimate-truth| := by linarith [le_abs_self (estimate-truth)]
  have habs := abs_nonneg (estimate-truth)
  have hl : truth - |estimate-truth| ≤ clipVariance c estimate := by
    exact (le_min (by linarith [ht.2]) h₀).trans (le_max_right _ _)
  have hu : clipVariance c estimate ≤ truth+|estimate-truth| :=
    max_le (by linarith [ht.1]) ((min_le_right _ _).trans h₁)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem fractionBounds (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ x/(x+y) ∧ x/(x+y) ≤ 1 := by
  exact ⟨div_nonneg hx.le (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩

theorem stdBounds (c v : ℝ) (hc : 0 < c) (h1 : c ≤ 1)
    (hv : c ≤ v ∧ v ≤ 1/c) : c ≤ Real.sqrt v ∧ Real.sqrt v ≤ Real.sqrt (1/c) := by
  have hs : c ≤ Real.sqrt c := (Real.le_sqrt hc.le hc.le).2
    (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h1)])
  exact ⟨hs.trans (Real.sqrt_le_sqrt hv.1), Real.sqrt_le_sqrt hv.2⟩

theorem crossStdBounds (c x y : ℝ) (hc : 0 < c)
    (hx : Real.sqrt c ≤ x) (hy : y ≤ Real.sqrt (1/c)) :
    c*y ≤ x := by
  have heq : c*Real.sqrt (1/c) = Real.sqrt c := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    field_simp [hs.ne']
    nlinarith [Real.sq_sqrt hc.le]
  exact (mul_le_mul_of_nonneg_left hy hc.le).trans (heq ▸ hx)

theorem clippedFractionBounds (c v₀ v₁ : ℝ) (hc : 0 < c) (h1 : c ≤ 1) :
    lowerProbability c ≤ clippedFraction c v₀ v₁ ∧
    lowerProbability c ≤ 1-clippedFraction c v₀ v₁ := by
  let x := Real.sqrt (clipVariance c v₀)
  let y := Real.sqrt (clipVariance c v₁)
  have hx := varianceBounds c v₀ hc h1
  have hy := varianceBounds c v₁ hc h1
  have hx0 : 0 < x := Real.sqrt_pos.2 (hc.trans_le hx.1)
  have hy0 : 0 < y := Real.sqrt_pos.2 (hc.trans_le hy.1)
  have hxy := crossStdBounds c x y hc (Real.sqrt_le_sqrt hx.1) (Real.sqrt_le_sqrt hy.2)
  have hyx := crossStdBounds c y x hc (Real.sqrt_le_sqrt hy.1) (Real.sqrt_le_sqrt hx.2)
  have hden : 0 < x+y := by positivity
  have hden' : 0 < 1+c := by linarith
  change c/(1+c) ≤ x/(x+y) ∧ c/(1+c) ≤ 1-x/(x+y)
  constructor
  · exact (div_le_div_iff₀ hden' hden).2 (by linarith)
  · have heq : 1-x/(x+y)=y/(x+y) := by field_simp [hden.ne']; ring
    rw [heq]
    exact (div_le_div_iff₀ hden' hden).2 (by linarith)

theorem sqrtClipClose (c estimate truth δ : ℝ) (hc : 0 < c) (h1 : c ≤ 1)
    (ht : c ≤ truth ∧ truth ≤ 1/c) (hδ : |estimate-truth| ≤ δ) :
    |Real.sqrt (clipVariance c estimate)-Real.sqrt truth| ≤ δ/c := by
  let x := Real.sqrt (clipVariance c estimate)
  let y := Real.sqrt truth
  have hx := (stdBounds c _ hc h1 (varianceBounds c estimate hc h1)).1
  have hy := (stdBounds c _ hc h1 ht).1
  have hs : c ≤ x+y := by dsimp [x,y]; linarith
  have hp : |x-y| * (x+y) = |clipVariance c estimate-truth| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ x+y), ← abs_mul]
    congr 1
    dsimp [x,y]
    nlinarith [Real.sq_sqrt (hc.le.trans (varianceBounds c estimate hc h1).1),
      Real.sq_sqrt (hc.le.trans ht.1)]
  apply (le_div_iff₀ hc).2
  calc
    _ ≤ |x-y| *(x+y) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = _ := hp
    _ ≤ _ := (clipClose c estimate truth ht).trans hδ

theorem ratioClose (x y u v e : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (h₀ : |x-u| ≤ e) (h₁ : |y-v| ≤ e) :
    |x/(x+y)-u/(u+v)| ≤ e/(x+y) := by
  have hd₀ : 0 < x+y := by positivity
  have hd₁ : 0 < u+v := by positivity
  have heq : x/(x+y)-u/(u+v) = (v*(x-u)-u*(y-v))/((x+y)*(u+v)) := by
    field_simp [hd₀.ne',hd₁.ne']
    ring
  have hnum : |v*(x-u)-u*(y-v)| ≤ e*(u+v) := by
    calc
      _ ≤ |v*(x-u)|+|u*(y-v)| := abs_sub _ _
      _ = v*|x-u|+u*|y-v| := by simp [abs_mul, abs_of_pos hv, abs_of_pos hu]
      _ ≤ v*e+u*e := add_le_add (mul_le_mul_of_nonneg_left h₀ hv.le) (mul_le_mul_of_nonneg_left h₁ hu.le)
      _ = _ := by ring
  rw [heq, abs_div, abs_of_pos (mul_pos hd₀ hd₁)]
  exact (div_le_div_iff₀ (mul_pos hd₀ hd₁) hd₀).2
    (by calc _ ≤ (e*(u+v))*(x+y) := mul_le_mul_of_nonneg_right hnum hd₀.le
            _ = _ := by ring)

theorem clippedFractionClose (c e v₀ v₁ truth₀ truth₁ : ℝ) (hc : 0 < c) (h1 : c ≤ 1)
    (he : 0 ≤ e) (ht₀ : c ≤ truth₀ ∧ truth₀ ≤ 1/c) (ht₁ : c ≤ truth₁ ∧ truth₁ ≤ 1/c)
    (h₀ : |v₀-truth₀| ≤ varianceTolerance c e) (h₁ : |v₁-truth₁| ≤ varianceTolerance c e) :
    |clippedFraction c v₀ v₁-trueFraction truth₀ truth₁| ≤ e/4 := by
  let x := Real.sqrt (clipVariance c v₀)
  let y := Real.sqrt (clipVariance c v₁)
  let u := Real.sqrt truth₀
  let v := Real.sqrt truth₁
  have hx : c ≤ x := (stdBounds c _ hc h1 (varianceBounds c v₀ hc h1)).1
  have hy : c ≤ y := (stdBounds c _ hc h1 (varianceBounds c v₁ hc h1)).1
  have hu : c ≤ u := (stdBounds c _ hc h1 ht₀).1
  have hv : c ≤ v := (stdBounds c _ hc h1 ht₁).1
  have hden : c ≤ x+y := by linarith
  have hpos : 0 < x+y := hc.trans_le hden
  have h := ratioClose x y u v (varianceTolerance c e/c)
    (hc.trans_le hx) (hc.trans_le hy) (hc.trans_le hu) (hc.trans_le hv)
    (sqrtClipClose c _ _ _ hc h1 ht₀ h₀) (sqrtClipClose c _ _ _ hc h1 ht₁ h₁)
  change |x/(x+y)-u/(u+v)| ≤ e/4
  apply h.trans
  have heq : varianceTolerance c e/c = c*e/100 := by
    unfold varianceTolerance
    field_simp [hc.ne']
  rw [heq]
  apply (div_le_iff₀ hpos).2
  have hmul := mul_le_mul_of_nonneg_left hden he
  nlinarith [mul_nonneg hc.le he]

end
end FrontierRL.Neyman317.Allocation

namespace FrontierRL.Neyman317.Allocation

open scoped BigOperators

noncomputable section

abbrev Counts := Fin 2 → ℕ → ℕ
abbrev Variances := Fin 2 → ℕ → ℝ

def burnLength (T : ℕ) (ε : ℝ) : ℕ := ⌈ε*(T : ℝ)/8⌉₊

def armProbability (c : ℝ) (N : Counts) (V : Variances) (i : Fin 2) (s : ℕ) : ℝ :=
  let p := clippedFraction c (V 0 (N 0 s)) (V 1 (N 1 s))
  if i = 0 then p else 1-p

def centeredCount (c : ℝ) (N : Counts) (V : Variances) (i : Fin 2) (s : ℕ) : ℝ :=
  (N i s : ℝ)-2-∑ u ∈ Finset.range s, armProbability c N V i u

def allocationGood (N : Counts) (truth : Fin 2 → ℝ) (T : ℕ) (ε : ℝ) : Prop :=
  let q := trueFraction (truth 0) (truth 1)
  |(N 0 (T-4) : ℝ)-q*T| ≤ ε*T ∧ |(N 1 (T-4) : ℝ)-(1-q)*T| ≤ ε*T

theorem burnBounds (T : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hT : 32 ≤ ε*(T : ℝ)) :
    ε*(T : ℝ)/8 ≤ (burnLength T ε : ℝ) ∧
      (burnLength T ε : ℝ) ≤ ε*(T : ℝ)/8+1 ∧ burnLength T ε ≤ T-4 := by
  have hT32 : (32 : ℝ) ≤ T := hT.trans (by simpa using mul_le_mul_of_nonneg_right hε1 (Nat.cast_nonneg T : (0:ℝ) ≤ T))
  have hTnat : 32 ≤ T := by exact_mod_cast hT32
  have hx : 0 ≤ ε*(T : ℝ)/8 := by positivity
  have hl := Nat.le_ceil (ε*(T : ℝ)/8)
  have hu := Nat.ceil_lt_add_one hx
  change ε*(T : ℝ)/8 ≤ (burnLength T ε : ℝ) at hl
  change (burnLength T ε : ℝ) < ε*(T : ℝ)/8+1 at hu
  refine ⟨hl,hu.le,?_⟩
  have hcast : (burnLength T ε : ℝ) ≤ ((T-4:ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    norm_num
    have hmul : ε*(T:ℝ) ≤ T := by simpa using mul_le_mul_of_nonneg_right hε1 (Nat.cast_nonneg T : (0:ℝ) ≤ T)
    linarith
  exact_mod_cast hcast

theorem armProbabilityBounds (c : ℝ) (N : Counts) (V : Variances) (i : Fin 2) (s : ℕ)
    (hc : 0 < c) (h1 : c ≤ 1) :
    lowerProbability c ≤ armProbability c N V i s ∧ armProbability c N V i s ≤ 1 := by
  have ha : 0 ≤ lowerProbability c := by unfold lowerProbability; positivity
  have h := clippedFractionBounds c (V 0 (N 0 s)) (V 1 (N 1 s)) hc h1
  unfold armProbability
  split
  · exact ⟨h.1, by linarith [h.2]⟩
  · exact ⟨h.2, by linarith [h.1]⟩

theorem burnCountsLarge (c : ℝ) (N : Counts) (V : Variances) (B : ℕ)
    (hc : 0 < c) (h1 : c ≤ 1)
    (hBurn : ∀ i, |centeredCount c N V i B| ≤ lowerProbability c*(B : ℝ)/2) :
    ∀ i, lowerProbability c*(B : ℝ)/2 ≤ (N i B : ℝ) := by
  intro i
  have hSum : lowerProbability c*(B : ℝ) ≤ ∑ s ∈ Finset.range B, armProbability c N V i s := by
    calc
      _ = ∑ _s ∈ Finset.range B, lowerProbability c := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun s _ => (armProbabilityBounds c N V i s hc h1).1)
  have h := (abs_le.mp (hBurn i)).1
  unfold centeredCount at h
  linarith

theorem trackingAfterBurn (c ε : ℝ) (N : Counts) (V : Variances) (truth : Fin 2 → ℝ)
    (T B : ℕ) (hc : 0 < c) (h1 : c ≤ 1) (hε : 0 ≤ ε)
    (htruth : ∀ i, c ≤ truth i ∧ truth i ≤ 1/c)
    (hMono : ∀ i s t, s ≤ t → N i s ≤ N i t)
    (hSize : ∀ i s, s ≤ T-4 → N i s ≤ T)
    (hBurn : ∀ i, |centeredCount c N V i B| ≤ lowerProbability c*(B : ℝ)/2)
    (hPrefix : ∀ i k, k ≤ T → lowerProbability c*(B : ℝ)/2 ≤ (k : ℝ) →
      |V i k - truth i| ≤ varianceTolerance c ε) :
    ∀ s, B ≤ s → s ≤ T-4 →
      |armProbability c N V 0 s - trueFraction (truth 0) (truth 1)| ≤ ε/4 := by
  intro s hs hst
  have hlarge := burnCountsLarge c N V B hc h1 hBurn
  have hvar (i : Fin 2) : |V i (N i s) - truth i| ≤ varianceTolerance c ε :=
    hPrefix i _ (hSize i s hst) ((hlarge i).trans (by exact_mod_cast hMono i B s hs))
  simpa [armProbability] using clippedFractionClose c ε (V 0 (N 0 s)) (V 1 (N 1 s)) _ _
    hc h1 hε (htruth 0) (htruth 1) (hvar 0) (hvar 1)

theorem trackingSum (c ε : ℝ) (N : Counts) (V : Variances) (truth : Fin 2 → ℝ)
    (T B : ℕ) (hc : 0 < c) (h1 : c ≤ 1) (hε : 0 ≤ ε) (hB : B ≤ T-4)
    (htruth : ∀ i, c ≤ truth i ∧ truth i ≤ 1/c)
    (hTrack : ∀ s, B ≤ s → s ≤ T-4 →
      |armProbability c N V 0 s - trueFraction (truth 0) (truth 1)| ≤ ε/4) :
    |∑ s ∈ Finset.range (T-4), (armProbability c N V 0 s - trueFraction (truth 0) (truth 1))| ≤
      (B : ℝ)+(T : ℝ)*ε/4 := by
  let m := T-4
  let q := trueFraction (truth 0) (truth 1)
  let f := fun s => armProbability c N V 0 s-q
  have hq := fractionBounds (Real.sqrt (truth 0)) (Real.sqrt (truth 1))
    (Real.sqrt_pos.2 (hc.trans_le (htruth 0).1)) (Real.sqrt_pos.2 (hc.trans_le (htruth 1).1))
  change 0 ≤ q ∧ q ≤ 1 at hq
  have hf (s : ℕ) : |f s| ≤ 1 := by
    have hb := armProbabilityBounds c N V 0 s hc h1
    have ha : 0 ≤ lowerProbability c := by unfold lowerProbability; positivity
    unfold f
    exact abs_le.mpr ⟨by linarith [hq.2,hb.1], by linarith [hq.1,hb.2]⟩
  have hsplit : (∑ s ∈ Finset.range m, f s) =
      (∑ s ∈ Finset.range B, f s) + ∑ s ∈ Finset.range (m-B), f (B+s) := by
    calc
      _ = ∑ s ∈ Finset.range (B+(m-B)), f s := by rw [Nat.add_sub_of_le hB]
      _ = _ := Finset.sum_range_add f B (m-B)
  have hfirst : |∑ s ∈ Finset.range B, f s| ≤ (B : ℝ) := by
    calc
      _ ≤ ∑ s ∈ Finset.range B, |f s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ Finset.range B, (1:ℝ) := Finset.sum_le_sum (fun s _ => hf s)
      _ = _ := by simp
  have hlater : |∑ s ∈ Finset.range (m-B), f (B+s)| ≤ (m-B:ℕ)* (ε/4) := by
    calc
      _ ≤ ∑ s ∈ Finset.range (m-B), |f (B+s)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ Finset.range (m-B), ε/4 := by
        apply Finset.sum_le_sum
        intro s hs
        have hs' := Finset.mem_range.mp hs
        exact hTrack (B+s) (by omega) (by dsimp [m] at hs'; omega)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  change |∑ s ∈ Finset.range m, f s| ≤ _
  rw [hsplit]
  calc
    _ ≤ |∑ s ∈ Finset.range B, f s| + |∑ s ∈ Finset.range (m-B), f (B+s)| := abs_add_le _ _
    _ ≤ (B:ℝ)+(m-B:ℕ)*(ε/4) := add_le_add hfirst hlater
    _ ≤ _ := by
      have hcast : ((m-B:ℕ):ℝ) ≤ T := by
        exact_mod_cast (show m-B ≤ T by dsimp [m]; omega)
      have hmul := mul_le_mul_of_nonneg_right hcast (by linarith : 0 ≤ ε/4)
      linarith

theorem checkedAllocationPath (c ε : ℝ) (N : Counts) (V : Variances) (truth : Fin 2 → ℝ)
    (T : ℕ) (hc : 0 < c) (h1 : c ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hT : 32 ≤ ε*(T : ℝ)) (htruth : ∀ i, c ≤ truth i ∧ truth i ≤ 1/c)
    (hMono : ∀ i s t, s ≤ t → N i s ≤ N i t)
    (hSize : ∀ i s, s ≤ T-4 → N i s ≤ T)
    (hTotal : N 0 (T-4)+N 1 (T-4) = T)
    (hBurn : ∀ i, |centeredCount c N V i (burnLength T ε)| ≤ lowerProbability c*((burnLength T ε : ℕ):ℝ)/2)
    (hPrefix : ∀ i k, k ≤ T → lowerProbability c*((burnLength T ε : ℕ):ℝ)/2 ≤ (k : ℝ) →
      |V i k - truth i| ≤ varianceTolerance c ε)
    (hFinal : |centeredCount c N V 0 (T-4)| ≤ ε*(T:ℝ)/4) :
    allocationGood N truth T ε := by
  let B := burnLength T ε
  let m := T-4
  let q := trueFraction (truth 0) (truth 1)
  have hb := burnBounds T ε hε hε1 hT
  have hTracking := trackingSum c ε N V truth T B hc h1 hε.le hb.2.2 htruth
    (trackingAfterBurn c ε N V truth T B hc h1 hε.le htruth hMono hSize hBurn hPrefix)
  have hq := fractionBounds (Real.sqrt (truth 0)) (Real.sqrt (truth 1))
    (Real.sqrt_pos.2 (hc.trans_le (htruth 0).1)) (Real.sqrt_pos.2 (hc.trans_le (htruth 1).1))
  change 0 ≤ q ∧ q ≤ 1 at hq
  have hT32 : (32 : ℝ) ≤ T := hT.trans (by simpa using mul_le_mul_of_nonneg_right hε1 (Nat.cast_nonneg T : (0:ℝ) ≤ T))
  have hTnat : 32 ≤ T := by exact_mod_cast hT32
  have hCast : (m:ℝ)+4 = T := by dsimp [m]; rw [Nat.cast_sub (by omega)]; norm_num
  have hsum : (N 0 m:ℝ)-q*T = centeredCount c N V 0 m +
      (∑ s ∈ Finset.range m, (armProbability c N V 0 s-q)) + (2-4*q) := by
    unfold centeredCount
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hMul := congrArg (fun z : ℝ => q*z) hCast
    dsimp only at hMul
    linarith only [hMul]
  have hinit : |(2:ℝ)-4*q| ≤ 2 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hOne : |(N 0 m:ℝ)-q*T| ≤ ε*T := by
    rw [hsum]
    calc
      _ ≤ |centeredCount c N V 0 m + ∑ s ∈ Finset.range m, (armProbability c N V 0 s-q)| + |2-4*q| :=
        abs_add_le _ _
      _ ≤ |centeredCount c N V 0 m| + |∑ s ∈ Finset.range m, (armProbability c N V 0 s-q)| + 2 :=
        add_le_add (abs_add_le _ _) hinit
      _ ≤ ε*(T:ℝ)/4 + ((B:ℝ)+(T:ℝ)*ε/4) + 2 := add_le_add (add_le_add hFinal hTracking) le_rfl
      _ ≤ _ := by linarith [hb.2.1]
  have hTotal' : (N 0 m : ℝ) + (N 1 m : ℝ) = T := by exact_mod_cast hTotal
  change |(N 0 m:ℝ)-q*T| ≤ ε*T ∧ |(N 1 m:ℝ)-(1-q)*T| ≤ ε*T
  refine ⟨hOne,?_⟩
  have heq : (N 1 m:ℝ)-(1-q)*T = -((N 0 m:ℝ)-q*T) := by nlinarith
  rw [heq,abs_neg]
  exact hOne

end
end FrontierRL.Neyman317.Allocation

namespace FrontierRL.Neyman317.Allocation

open Set MeasureTheory
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def burnFailure (c ε : ℝ) (T : ℕ) (N : Ω → Counts) (V : Ω → Variances) (i : Fin 2) : Set Ω :=
  {ω | lowerProbability c*(burnLength T ε : ℝ)/2 <
    |centeredCount c (N ω) (V ω) i (burnLength T ε)|}

def terminalFailure (c ε : ℝ) (T : ℕ) (N : Ω → Counts) (V : Ω → Variances) : Set Ω :=
  {ω | ε*(T : ℝ)/4 < |centeredCount c (N ω) (V ω) 0 (T-4)|}

def prefixFailure (c ε : ℝ) (truth : Fin 2 → ℝ) (V : Ω → Variances) (i : Fin 2) (k : ℕ) : Set Ω :=
  {ω | varianceTolerance c ε < |V ω i k - truth i|}

def allocationFailure (N : Ω → Counts) (truth : Fin 2 → ℝ) (T : ℕ) (ε : ℝ) : Set Ω :=
  {ω | ¬allocationGood (N ω) truth T ε}

theorem allocationFailureMeasurable (N : Ω → Counts) (truth : Fin 2 → ℝ) (T : ℕ) (ε : ℝ)
    (hN : ∀ i s, Measurable (fun ω => (N ω i s : ℝ))) :
    MeasurableSet (allocationFailure N truth T ε) := by
  let q := trueFraction (truth 0) (truth 1)
  have h₀ : MeasurableSet {ω | |(N ω 0 (T-4):ℝ)-q*T| ≤ ε*T} :=
    measurableSet_le (continuous_abs.measurable.comp ((hN 0 (T-4)).sub measurable_const)) measurable_const
  have h₁ : MeasurableSet {ω | |(N ω 1 (T-4):ℝ)-(1-q)*T| ≤ ε*T} :=
    measurableSet_le (continuous_abs.measurable.comp ((hN 1 (T-4)).sub measurable_const)) measurable_const
  exact (h₀.inter h₁).compl

-- Explicit external probability input: two-sided bounded-difference martingale
-- concentration for centered adaptive counts at the burn and terminal times.
structure CountTailBounds (μ : Measure Ω) (c ε : ℝ) (T : ℕ)
    (N : Ω → Counts) (V : Ω → Variances) : Prop where
  burn : ∀ i, μ.real (burnFailure c ε T N V i) ≤
    2*Real.exp (-(lowerProbability c)^2*(burnLength T ε : ℝ)/8)
  terminal : μ.real (terminalFailure c ε T N V) ≤ 2*Real.exp (-ε^2*(T:ℝ)/32)

-- Explicit external probability input: a fixed-prefix variance tail, with
-- rate κ uniform over the two arms for the given tolerance and fixed c.
structure PrefixVarianceTailBounds (μ : Measure Ω) (c ε κ : ℝ) (truth : Fin 2 → ℝ)
    (V : Ω → Variances) : Prop where
  prefixTail : ∀ i k, 1 ≤ k → μ.real (prefixFailure c ε truth V i k) ≤ 2*Real.exp (-κ*(k:ℝ))

def prefixIndices (c ε : ℝ) (T : ℕ) : Finset (Fin 2 × ℕ) :=
  Finset.univ.product ((Finset.range T).filter
    (fun j => lowerProbability c*(burnLength T ε : ℝ)/2 ≤ ((j+1:ℕ):ℝ)))

theorem prefixIndexCard (c ε : ℝ) (T : ℕ) : (prefixIndices c ε T).card ≤ 2*T := by
  unfold prefixIndices
  rw [Finset.product_eq_sprod,Finset.card_product]
  simp only [Finset.card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)

theorem prefixIndexGE (c ε : ℝ) (T : ℕ) {j : Fin 2 × ℕ}
    (hj : j ∈ prefixIndices c ε T) :
    lowerProbability c*(burnLength T ε : ℝ)/2 ≤ ((j.2+1:ℕ):ℝ) := by
  exact (Finset.mem_filter.mp (Finset.mem_product.mp hj).2).2

omit [MeasurableSpace Ω] in theorem failedPathCovered (c ε : ℝ) (T : ℕ) (N : Ω → Counts) (V : Ω → Variances)
    (truth : Fin 2 → ℝ)
    (hc : 0 < c) (h1 : c ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hT : 32 ≤ ε*(T : ℝ)) (htruth : ∀ i, c ≤ truth i ∧ truth i ≤ 1/c)
    (hMono : ∀ ω i s t, s ≤ t → N ω i s ≤ N ω i t)
    (hSize : ∀ ω i s, s ≤ T-4 → N ω i s ≤ T)
    (hTotal : ∀ ω, N ω 0 (T-4)+N ω 1 (T-4) = T) :
    allocationFailure N truth T ε ⊆
      (⋃ i : Fin 2, burnFailure c ε T N V i) ∪
      (⋃ j ∈ prefixIndices c ε T, prefixFailure c ε truth V j.1 (j.2+1)) ∪
      terminalFailure c ε T N V := by
  intro ω hbad
  by_contra hn
  have hB : 0 < (burnLength T ε : ℝ) := by
    have hb := (burnBounds T ε hε hε1 hT).1
    linarith
  have ha : 0 < lowerProbability c := by unfold lowerProbability; positivity
  have hCutoff : 0 < lowerProbability c*(burnLength T ε : ℝ)/2 := by positivity
  have hburn (i : Fin 2) : |centeredCount c (N ω) (V ω) i (burnLength T ε)| ≤
      lowerProbability c*(burnLength T ε : ℝ)/2 := by
    apply le_of_not_gt
    intro h
    exact hn (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨i,h⟩)))
  have hprefix (i : Fin 2) (k : ℕ) (hk : k ≤ T)
      (hcut : lowerProbability c*(burnLength T ε : ℝ)/2 ≤ (k : ℝ)) :
      |V ω i k - truth i| ≤ varianceTolerance c ε := by
    apply le_of_not_gt
    intro h
    have hk0 : 0 < k := by exact_mod_cast (hCutoff.trans_le hcut)
    let j : Fin 2 × ℕ := (i,k-1)
    have hEq : j.2+1 = k := by dsimp [j]; omega
    have hj : j ∈ prefixIndices c ε T := by
      apply Finset.mem_product.2
      refine ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩⟩
      · dsimp [j]; omega
      · simpa only [hEq] using hcut
    have hf : ω ∈ prefixFailure c ε truth V j.1 (j.2+1) := by
      change varianceTolerance c ε < |V ω i (j.2+1) - truth i|
      simpa only [hEq] using h
    exact hn (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j,Set.mem_iUnion.2 ⟨hj,hf⟩⟩)))
  have hterminal : |centeredCount c (N ω) (V ω) 0 (T-4)| ≤ ε*(T:ℝ)/4 := by
    apply le_of_not_gt
    exact fun h => hn (Or.inr h)
  exact hbad (checkedAllocationPath c ε (N ω) (V ω) truth T hc h1 hε hε1 hT htruth
    (hMono ω) (hSize ω) (hTotal ω) hburn hprefix hterminal)

def failureUpperBound (c ε κ : ℝ) (T : ℕ) : ℝ :=
  4*Real.exp (-(lowerProbability c)^2*(burnLength T ε : ℝ)/8) +
    4*(T:ℝ)*Real.exp (-κ*lowerProbability c*(burnLength T ε : ℝ)/2) +
    2*Real.exp (-ε^2*(T:ℝ)/32)

theorem checkedAllocationConcentration (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c ε κ : ℝ) (T : ℕ) (N : Ω → Counts) (V : Ω → Variances) (truth : Fin 2 → ℝ)
    (hc : 0 < c) (h1 : c ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 < κ)
    (hT : 32 ≤ ε*(T : ℝ)) (htruth : ∀ i, c ≤ truth i ∧ truth i ≤ 1/c)
    (hMono : ∀ ω i s t, s ≤ t → N ω i s ≤ N ω i t)
    (hSize : ∀ ω i s, s ≤ T-4 → N ω i s ≤ T)
    (hTotal : ∀ ω, N ω 0 (T-4)+N ω 1 (T-4) = T)
    (hCountTail : CountTailBounds μ c ε T N V) (hPrefixTail : PrefixVarianceTailBounds μ c ε κ truth V) :
    μ.real (allocationFailure N truth T ε) ≤ failureUpperBound c ε κ T := by
  let bu := ⋃ i : Fin 2, burnFailure c ε T N V i
  let pu := ⋃ j ∈ prefixIndices c ε T, prefixFailure c ε truth V j.1 (j.2+1)
  let a := lowerProbability c
  let B := burnLength T ε
  have hBu : μ.real bu ≤ 4*Real.exp (-a^2*(B:ℝ)/8) := by
    calc
      _ ≤ ∑ i : Fin 2, μ.real (burnFailure c ε T N V i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin 2, (2:ℝ)*Real.exp (-a^2*(B:ℝ)/8) := Finset.sum_le_sum (fun i _ => hCountTail.burn i)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  have hPu : μ.real pu ≤ 4*(T:ℝ)*Real.exp (-κ*a*(B:ℝ)/2) := by
    calc
      _ ≤ ∑ j ∈ prefixIndices c ε T, μ.real (prefixFailure c ε truth V j.1 (j.2+1)) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ prefixIndices c ε T, 2*Real.exp (-κ*a*(B:ℝ)/2) := by
        apply Finset.sum_le_sum
        intro j hj
        apply (hPrefixTail.prefixTail j.1 (j.2+1) (by omega)).trans
        have hge := prefixIndexGE c ε T hj
        have hExp : -κ*((j.2+1:ℕ):ℝ) ≤ -κ*a*(B:ℝ)/2 := by
          change a*(B:ℝ)/2 ≤ ((j.2+1:ℕ):ℝ) at hge
          have hm := mul_le_mul_of_nonneg_left hge hκ.le
          linarith
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by norm_num)
      _ = ((prefixIndices c ε T).card:ℝ)*(2*Real.exp (-κ*a*(B:ℝ)/2)) := by
        simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        have hcard : ((prefixIndices c ε T).card:ℝ) ≤ 2*(T:ℝ) := by
          exact_mod_cast prefixIndexCard c ε T
        calc
          _ ≤ (2*(T:ℝ))*(2*Real.exp (-κ*a*(B:ℝ)/2)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
  have hSub := failedPathCovered c ε T N V truth hc h1 hε hε1 hT htruth hMono hSize hTotal
  change allocationFailure N truth T ε ⊆ (bu ∪ pu) ∪ terminalFailure c ε T N V at hSub
  calc
    _ ≤ μ.real ((bu ∪ pu) ∪ terminalFailure c ε T N V) := measureReal_mono hSub
    _ ≤ μ.real (bu ∪ pu) + μ.real (terminalFailure c ε T N V) := measureReal_union_le _ _
    _ ≤ μ.real bu + μ.real pu + μ.real (terminalFailure c ε T N V) :=
      add_le_add_right (measureReal_union_le _ _) _
    _ ≤ _ := add_le_add (add_le_add hBu hPu) hCountTail.terminal

end
end FrontierRL.Neyman317.Allocation
namespace FrontierRL.Neyman317.Allocation

open Set MeasureTheory
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def allocationRate (c ε κ : ℝ) : ℝ :=
  min ((lowerProbability c)^2*ε/64) (min (κ*lowerProbability c*ε/16) (ε^2/32))

theorem allocationRatePositive (c ε κ : ℝ) (hc : 0 < c) (hε : 0 < ε) (hκ : 0 < κ) :
    0 < allocationRate c ε κ := by
  have ha : 0 < lowerProbability c := by unfold lowerProbability; positivity
  unfold allocationRate
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

theorem failureUpperBoundRate (c ε κ : ℝ) (T : ℕ) (hc : 0 < c) (hκ : 0 < κ) :
    failureUpperBound c ε κ T ≤ (6+4*(T:ℝ))*Real.exp (-allocationRate c ε κ*(T:ℝ)) := by
  let a := lowerProbability c
  let B := burnLength T ε
  let r := allocationRate c ε κ
  have hB : ε*(T:ℝ)/8 ≤ (B:ℝ) := Nat.le_ceil _
  have ha : 0 < a := by unfold a lowerProbability; positivity
  have hT : 0 ≤ (T:ℝ) := Nat.cast_nonneg _
  have hr₀ : r ≤ a^2*ε/64 := min_le_left _ _
  have hr₁ : r ≤ κ*a*ε/16 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂ : r ≤ ε^2/32 := (min_le_right _ _).trans (min_le_right _ _)
  have hEx₀ : -(a^2)*(B:ℝ)/8 ≤ -r*(T:ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hr₀ hT
    have hb := mul_le_mul_of_nonneg_left hB (sq_nonneg a)
    linarith
  have hEx₁ : -κ*a*(B:ℝ)/2 ≤ -r*(T:ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hr₁ hT
    have hb := mul_le_mul_of_nonneg_left hB (mul_pos hκ ha).le
    linarith
  have hEx₂ : -ε^2*(T:ℝ)/32 ≤ -r*(T:ℝ) := by linarith [mul_le_mul_of_nonneg_right hr₂ hT]
  have h₀ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEx₀) (show (0:ℝ) ≤ 4 by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEx₁) (show (0:ℝ) ≤ 4*T by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEx₂) (show (0:ℝ) ≤ 2 by norm_num)
  change 4*Real.exp (-a^2*(B:ℝ)/8) + 4*(T:ℝ)*Real.exp (-κ*a*(B:ℝ)/2) +
    2*Real.exp (-ε^2*(T:ℝ)/32) ≤ _
  calc
    _ ≤ 4*Real.exp (-r*(T:ℝ)) + 4*(T:ℝ)*Real.exp (-r*(T:ℝ)) + 2*Real.exp (-r*(T:ℝ)) :=
      add_le_add (add_le_add h₀ h₁) h₂
    _ = _ := by ring

omit [MeasurableSpace Ω] in theorem fractionFailureSubset (N : Ω → Counts) (truth : Fin 2 → ℝ) (T : ℕ) (ε : ℝ)
    (hT : 0 < T) :
    {ω | ε < |(N ω 0 (T-4):ℝ)/(T:ℝ)-trueFraction (truth 0) (truth 1)|} ⊆
      allocationFailure N truth T ε := by
  intro ω hω hg
  let q := trueFraction (truth 0) (truth 1)
  have hpos : 0 < (T:ℝ) := by exact_mod_cast hT
  have heq : (N ω 0 (T-4):ℝ)/(T:ℝ)-q =
      ((N ω 0 (T-4):ℝ)-q*T)/(T:ℝ) := by field_simp
  change ε < |(N ω 0 (T-4):ℝ)/(T:ℝ)-q| at hω
  rw [heq,abs_div,abs_of_pos hpos] at hω
  have hlt := (lt_div_iff₀ hpos).mp hω
  exact (not_le_of_gt hlt) hg.1

theorem trueFractionStd (σ : Fin 2 → ℝ) (hσ : ∀ i, 0 ≤ σ i) :
    trueFraction ((σ 0)^2) ((σ 1)^2) = σ 0/(σ 0+σ 1) := by
  simp [trueFraction,Real.sqrt_sq_eq_abs,abs_of_nonneg (hσ 0),abs_of_nonneg (hσ 1)]

theorem checkedAllocationFractionConcentration (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c ε κ : ℝ) (T : ℕ) (N : Ω → Counts) (V : Ω → Variances) (truth : Fin 2 → ℝ)
    (hc : 0 < c) (h1 : c ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 < κ)
    (hT : 32 ≤ ε*(T : ℝ)) (htruth : ∀ i, c ≤ truth i ∧ truth i ≤ 1/c)
    (hMono : ∀ ω i s t, s ≤ t → N ω i s ≤ N ω i t)
    (hSize : ∀ ω i s, s ≤ T-4 → N ω i s ≤ T)
    (hTotal : ∀ ω, N ω 0 (T-4)+N ω 1 (T-4) = T)
    (hCountTail : CountTailBounds μ c ε T N V) (hPrefixTail : PrefixVarianceTailBounds μ c ε κ truth V) :
    μ.real {ω | ε < |(N ω 0 (T-4):ℝ)/(T:ℝ)-trueFraction (truth 0) (truth 1)|} ≤
      (6+4*(T:ℝ))*Real.exp (-allocationRate c ε κ*(T:ℝ)) := by
  have hT0 : 0 < T := by
    by_contra h
    have hz : T = 0 := by omega
    norm_num [hz] at hT
  exact (measureReal_mono (fractionFailureSubset N truth T ε hT0)).trans
    ((checkedAllocationConcentration μ c ε κ T N V truth hc h1 hε hε1 hκ hT htruth
      hMono hSize hTotal hCountTail hPrefixTail).trans (failureUpperBoundRate c ε κ T hc hκ))

end
end FrontierRL.Neyman317.Allocation

namespace FrontierRL.Neyman.Gaussian

open MeasureTheory
open scoped BigOperators

noncomputable def target (σ₁ σ₂ : ℝ) : ℝ := σ₁ / (σ₁ + σ₂)

noncomputable def rate (σ₁ σ₂ q : ℝ) : ℝ :=
  1 / (2 * (σ₁^2 / q + σ₂^2 / (1-q)))

theorem target_pos {σ₁ σ₂ : ℝ} (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) :
    0 < target σ₁ σ₂ := div_pos h₁ (add_pos h₁ h₂)

theorem target_lt_one {σ₁ σ₂ : ℝ} (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) :
    target σ₁ σ₂ < 1 := by
  unfold target
  apply (div_lt_iff₀ (add_pos h₁ h₂)).mpr
  linarith

theorem rate_at_target {σ₁ σ₂ : ℝ} (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) :
    rate σ₁ σ₂ (target σ₁ σ₂) = 1 / (2 * (σ₁ + σ₂)^2) := by
  have hs := add_pos h₁ h₂
  have hq : 1 - target σ₁ σ₂ = σ₂ / (σ₁ + σ₂) := by
    unfold target
    field_simp
    linarith
  have hleft : σ₁^2 / target σ₁ σ₂ = σ₁ * (σ₁+σ₂) := by
    unfold target
    field_simp
  have hright : σ₂^2 / (1-target σ₁ σ₂) = σ₂ * (σ₁+σ₂) := by
    rw [hq]
    field_simp
  unfold rate
  rw [hleft, hright]
  congr 2
  ring

theorem rate_continuous_target {σ₁ σ₂ : ℝ} (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) :
    ContinuousAt (rate σ₁ σ₂) (target σ₁ σ₂) := by
  have hq₁ := target_pos h₁ h₂
  have hq₂ : 0 < 1 - target σ₁ σ₂ := sub_pos.mpr (target_lt_one h₁ h₂)
  have hl : ContinuousAt (fun q : ℝ => σ₁^2/q) (target σ₁ σ₂) :=
    continuousAt_const.div continuousAt_id hq₁.ne'
  have hr : ContinuousAt (fun q : ℝ => σ₂^2/(1-q)) (target σ₁ σ₂) :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) hq₂.ne'
  have hd : ContinuousAt (fun q : ℝ => 2 * (σ₁^2/q + σ₂^2/(1-q))) (target σ₁ σ₂) :=
    continuousAt_const.mul (hl.add hr)
  have hpos : 0 < 2 * (σ₁^2 / target σ₁ σ₂ + σ₂^2 / (1-target σ₁ σ₂)) := by positivity
  exact continuousAt_const.div hd hpos.ne'

def rateWindow : Prop := ∀ σ₁ σ₂ r : ℝ,
    0 < σ₁ → 0 < σ₂ → 0 < r → r < 1/(2*(σ₁+σ₂)^2) →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ q : ℝ, 0 < q → q < 1 →
      |q-target σ₁ σ₂| ≤ ε → r ≤ rate σ₁ σ₂ q

theorem checkedRateWindow : rateWindow := by
  intro σ₁ σ₂ r h₁ h₂ _hr hrmax
  have hcont := rate_continuous_target h₁ h₂
  have hvalue := rate_at_target h₁ h₂
  have hgap : 0 < rate σ₁ σ₂ (target σ₁ σ₂) - r := by rw [hvalue]; linarith
  obtain ⟨d, hd, hnear⟩ := Metric.continuousAt_iff.mp hcont _ hgap
  let ε := min 1 (d/2)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεd : ε < d := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨ε, hε, min_le_left _ _, ?_⟩
  intro q _hq₁ _hq₂ hq
  have hdist : dist q (target σ₁ σ₂) < d := by
    rw [Real.dist_eq]
    exact hq.trans_lt hεd
  have h := hnear hdist
  rw [Real.dist_eq] at h
  have h' := (abs_lt.mp h).1
  linarith

section Probability

variable {Ω : Type*} [MeasurableSpace Ω]

def finiteAggregation (μ : Measure Ω) : Prop := ∀ (S : Finset ℕ) (bad err : Set Ω)
    (fixed : ℕ → Set Ω) (a : ℝ),
    err ⊆ bad ∪ (⋃ n ∈ S, fixed n) →
    (∀ n ∈ S, μ.real (fixed n) ≤ a) →
    μ.real err ≤ μ.real bad + (S.card : ℝ) * a

theorem checkedFiniteAggregation (μ : Measure Ω) [IsProbabilityMeasure μ] : finiteAggregation μ := by
  intro S bad err fixed a hs hf
  calc
    μ.real err ≤ μ.real (bad ∪ (⋃ n ∈ S, fixed n)) := measureReal_mono hs
    _ ≤ μ.real bad + μ.real (⋃ n ∈ S, fixed n) := measureReal_union_le _ _
    _ ≤ μ.real bad + ∑ n ∈ S, μ.real (fixed n) := add_le_add_left (measureReal_biUnion_finset_le S fixed) _
    _ ≤ μ.real bad + ∑ _n ∈ S, a := add_le_add_left (Finset.sum_le_sum hf) _
    _ = μ.real bad + (S.card : ℝ) * a := by simp

end Probability

section Events

variable {Ω : Type*}

def fixedWrongOrder (best₁ : Bool) (X Y : ℕ → Ω → ℝ) (T n : ℕ) : Set Ω :=
  {ω | if best₁ then X n ω ≤ Y (T-n) ω else Y (T-n) ω ≤ X n ω}

def adaptiveWrongOrder (best₁ : Bool) (X Y : ℕ → Ω → ℝ) (T : ℕ) (N : Ω → ℕ) : Set Ω :=
  {ω | ω ∈ fixedWrongOrder best₁ X Y T (N ω)}

noncomputable def countOutside (N : Ω → ℕ) (T : ℕ) (σ₁ σ₂ ε : ℝ) : Set Ω :=
  {ω | ε < |(N ω : ℝ)/(T:ℝ)-target σ₁ σ₂|}

noncomputable def windowCounts (T : ℕ) (σ₁ σ₂ ε : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (T+1)).filter (fun n => 2 ≤ n ∧ n ≤ T-2 ∧
    |(n:ℝ)/(T:ℝ)-target σ₁ σ₂| ≤ ε)

theorem window_mem {T : ℕ} {σ₁ σ₂ ε : ℝ} {n : ℕ} :
    n ∈ windowCounts T σ₁ σ₂ ε ↔
      n < T+1 ∧ 2 ≤ n ∧ n ≤ T-2 ∧ |(n:ℝ)/(T:ℝ)-target σ₁ σ₂| ≤ ε := by
  classical
  simp [windowCounts]

theorem window_card (T : ℕ) (σ₁ σ₂ ε : ℝ) : (windowCounts T σ₁ σ₂ ε).card ≤ T+1 := by
  classical
  unfold windowCounts
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem wrongOrder_subset (best₁ : Bool) (X Y : ℕ → Ω → ℝ) (T : ℕ) (N : Ω → ℕ)
    (σ₁ σ₂ ε : ℝ) (hc : ∀ ω, 2 ≤ N ω ∧ N ω ≤ T-2) :
    adaptiveWrongOrder best₁ X Y T N ⊆ countOutside N T σ₁ σ₂ ε ∪
      (⋃ n ∈ windowCounts T σ₁ σ₂ ε, fixedWrongOrder best₁ X Y T n) := by
  intro ω hω
  by_cases ho : ω ∈ countOutside N T σ₁ σ₂ ε
  · exact Or.inl ho
  · right
    apply Set.mem_iUnion.mpr
    refine ⟨N ω, Set.mem_iUnion.mpr ⟨?_, hω⟩⟩
    apply window_mem.mpr
    have hN := hc ω
    have hlo : |(N ω : ℝ)/(T:ℝ)-target σ₁ σ₂| ≤ ε := le_of_not_gt ho
    exact ⟨by omega,hN.1,hN.2,hlo⟩

end Events

section Recommendation

variable {Ω : Type*} [MeasurableSpace Ω]

def recommendationBound (μ : Measure Ω) : Prop :=
    ∀ (best₁ : Bool) (X Y : ℕ → Ω → ℝ) (T : ℕ) (N : Ω → ℕ) (σ₁ σ₂ Δ ε r : ℝ),
    4 ≤ T → (∀ ω, 2 ≤ N ω ∧ N ω ≤ T-2) → 0 < σ₁ → 0 < σ₂ → 0 < Δ →
    0 < ε → ε ≤ 1 → 0 < r →
    (∀ q : ℝ, 0 < q → q < 1 → |q-target σ₁ σ₂| ≤ ε → r ≤ rate σ₁ σ₂ q) →
    (∀ n : ℕ, 2 ≤ n → n ≤ T-2 →
      μ.real (fixedWrongOrder best₁ X Y T n) ≤
        Real.exp (-(T:ℝ)*Δ^2*rate σ₁ σ₂ ((n:ℝ)/(T:ℝ)))) →
    μ.real (adaptiveWrongOrder best₁ X Y T N) ≤
      μ.real (countOutside N T σ₁ σ₂ ε) + ((T:ℝ)+1)*Real.exp (-(T:ℝ)*Δ^2*r)

theorem checkedRecommendationBound (μ : Measure Ω) [IsProbabilityMeasure μ] : recommendationBound μ := by
  intro best₁ X Y T N σ₁ σ₂ Δ ε r hT hc _h₁ _h₂ hΔ _he₁ _he₂ _hr hw ht
  let S := windowCounts T σ₁ σ₂ ε
  let a := Real.exp (-(T:ℝ)*Δ^2*r)
  have hTpos : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hfixed : ∀ n ∈ S, μ.real (fixedWrongOrder best₁ X Y T n) ≤ a := by
    intro n hn
    obtain ⟨_,hlo,hhi,hnε⟩ := window_mem.mp hn
    have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hqpos : 0 < (n:ℝ)/(T:ℝ) := div_pos hnpos hTpos
    have hqhi : (n:ℝ)/(T:ℝ) < 1 := by
      apply (div_lt_iff₀ hTpos).mpr
      simpa using (show (n:ℝ) < (T:ℝ) by exact_mod_cast (show n < T by omega))
    have hrate := hw _ hqpos hqhi hnε
    apply (ht n hlo hhi).trans
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hrate (show 0 ≤ (T:ℝ)*Δ^2 by positivity)
    linarith
  have hagg := checkedFiniteAggregation μ S (countOutside N T σ₁ σ₂ ε)
    (adaptiveWrongOrder best₁ X Y T N) (fixedWrongOrder best₁ X Y T) a
    (wrongOrder_subset best₁ X Y T N σ₁ σ₂ ε hc) hfixed
  have hsCard : (S.card : ℝ) ≤ (T:ℝ)+1 := by exact_mod_cast window_card T σ₁ σ₂ ε
  have ha : 0 ≤ a := (Real.exp_pos _).le
  exact hagg.trans (add_le_add_left (mul_le_mul_of_nonneg_right hsCard ha) _)

end Recommendation

end FrontierRL.Neyman.Gaussian

namespace FrontierRL.Neyman317.LocalRate

open Filter Real MeasureTheory Allocation
open FrontierRL.Neyman.Gaussian

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def varianceRate (c ε : ℝ) : ℝ := (c^3 * ε / 100)^2 / 32

def oracle (σ : Fin 2 → ℝ) : ℝ := 1 / (2 * (σ 0 + σ 1)^2)

-- This interface separates the three probability inputs from the numerical
-- and measure-theoretic reduction. It does not condition on the final counts.
structure Evidence (μ : Measure Ω) (c : ℝ) (σ : Fin 2 → ℝ) (Δ : ℝ)
    (T : ℕ) (N : Ω → Counts) (V : Ω → Variances) (best₁ : Bool)
    (X Y : ℕ → Ω → ℝ) : Prop where
  monotone : ∀ ω i s t, s ≤ t → N ω i s ≤ N ω i t
  size : ∀ ω i s, s ≤ T-4 → N ω i s ≤ T
  total : ∀ ω, N ω 0 (T-4) + N ω 1 (T-4) = T
  warmup : ∀ ω i, 2 ≤ N ω i 0
  counts : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 32 ≤ ε*(T:ℝ) → CountTailBounds μ c ε T N V
  variances : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    PrefixVarianceTailBounds μ c ε (varianceRate c ε) (fun i => (σ i)^2) V
  means : ∀ n : ℕ, 2 ≤ n → n ≤ T-2 →
    μ.real (fixedWrongOrder best₁ X Y T n) ≤
      exp (-(T:ℝ)*Δ^2*rate (σ 0) (σ 1) ((n:ℝ)/(T:ℝ)))

def boundAt (c : ℝ) (σ : Fin 2 → ℝ) (Δ r : ℝ) (T : ℕ) : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (N : S → Counts) (V : S → Variances) (best₁ : Bool) (X Y : ℕ → S → ℝ),
    Evidence μ c σ Δ T N V best₁ X Y →
      μ.real (adaptiveWrongOrder best₁ X Y T (fun ω => N ω 0 (T-4))) ≤ exp (-(T:ℝ)*Δ^2*r)

private theorem absorb {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℕ in atTop, 7 + 5*(t:ℝ) ≤ exp (t*d) := by
  have ht : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (48 / d^2)] with t h₁ h₂
  have h₃ : (48:ℝ) ≤ t * d^2 := (div_le_iff₀ (by positivity)).mp h₂
  have ht' : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
  have h₄ := mul_le_mul_of_nonneg_left h₃ ht'
  have he : (t:ℝ)*d/2 ≤ exp (t*d/2) := by
    linarith [Real.add_one_le_exp ((t:ℝ)*d/2)]
  calc
    _ ≤ ((t:ℝ)*d/2)^2 := by nlinarith
    _ ≤ exp (t*d/2)^2 := by gcongr
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring

private theorem sumBound (T : ℕ) (Δ r R a : ℝ)
    (ha : Δ^2*R ≤ a) (ht : 7 + 5*(T:ℝ) ≤ exp (T*(Δ^2*(R-r)))) :
    (6+4*(T:ℝ))*exp (-a*T) + ((T:ℝ)+1)*exp (-(T:ℝ)*Δ^2*R) ≤
      exp (-(T:ℝ)*Δ^2*r) := by
  calc
    _ ≤ (6+4*(T:ℝ))*exp (-(T:ℝ)*Δ^2*R) + ((T:ℝ)+1)*exp (-(T:ℝ)*Δ^2*R) := by
      apply add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)) le_rfl
      nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg T)]
    _ = (7 + 5*(T:ℝ))*exp (-(T:ℝ)*Δ^2*R) := by ring
    _ ≤ exp (T*(Δ^2*(R-r))) * exp (-(T:ℝ)*Δ^2*R) :=
      mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

-- Explicit epsilon–delta form of the iterated lower exponent. For every
-- suboptimal rate, one gap neighborhood works for both labels and all means.
def localExponent (c : ℝ) (σ : Fin 2 → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r < oracle σ → ∃ δ : ℝ, 0 < δ ∧
    ∀ Δ : ℝ, 0 < Δ → Δ < δ → ∀ᶠ T : ℕ in atTop, boundAt c σ Δ r T

theorem checkedLocalExponent (c : ℝ) (σ : Fin 2 → ℝ) (hc : 0 < c) (h₁ : c ≤ 1)
    (hσ : ∀ i, 0 < σ i) (hvar : ∀ i, c ≤ (σ i)^2 ∧ (σ i)^2 ≤ 1/c) :
    localExponent c σ := by
  intro r hr hr'
  let R := (r + oracle σ)/2
  have hrR : r < R := by unfold R; linarith
  have hR' : R < oracle σ := by unfold R; linarith
  have hR : 0 < R := hr.trans hrR
  obtain ⟨ε,hε,hε',hwindow⟩ :=
    checkedRateWindow (σ 0) (σ 1) R (hσ 0) (hσ 1) hR hR'
  have hκ : 0 < varianceRate c ε := by unfold varianceRate; positivity
  let a := allocationRate c ε (varianceRate c ε)
  have ha : 0 < a := allocationRatePositive c ε _ hc hε hκ
  refine ⟨Real.sqrt (a / R), by positivity, ?_⟩
  intro Δ hΔ hΔ'
  have ha' : Δ^2 * R ≤ a := by
    apply (le_div_iff₀ hR).mp
    calc
      _ ≤ Real.sqrt (a / R)^2 := by gcongr
      _ = _ := Real.sq_sqrt (by positivity)
  have hd : 0 < Δ^2 * (R-r) := mul_pos (by positivity) (sub_pos.mpr hrR)
  have ht : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, ht.eventually_ge_atTop (32/ε),
    absorb hd] with T hT hburn hsum
  have hb : 32 ≤ ε*(T:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hε).mp hburn
  intro S _ μ _ N V best₁ X Y E
  let count := fun ω => N ω 0 (T-4)
  have hcount : ∀ ω, 2 ≤ count ω ∧ count ω ≤ T-2 := by
    intro ω
    have h (i : Fin 2) : 2 ≤ N ω i (T-4) :=
      (E.warmup ω i).trans (E.monotone ω i 0 (T-4) (Nat.zero_le _))
    have htotal := E.total ω
    have hother := h 1
    exact ⟨h 0, by unfold count; omega⟩
  have hrare := checkedAllocationFractionConcentration μ c ε _ T N V
    (fun i => (σ i)^2) hc h₁ hε hε' hκ hb hvar E.monotone E.size E.total
    (E.counts ε hε hε' hb) (E.variances ε hε hε')
  simp only [trueFractionStd σ (fun i => (hσ i).le)] at hrare
  have hmain := checkedRecommendationBound μ best₁ X Y T count (σ 0) (σ 1) Δ ε R hT
    hcount (hσ 0) (hσ 1) hΔ hε hε' hR hwindow E.means
  exact hmain.trans ((add_le_add_right hrare _).trans (sumBound T Δ r R a ha' hsum))

end
end FrontierRL.Neyman317.LocalRate

namespace FrontierRL.Neyman317.Randomization

open MeasureTheory Real Set
open scoped BigOperators

noncomputable section

theorem sinh_le_mul_cosh (x : ℝ) (hx : 0 ≤ x) : Real.sinh x ≤ x*Real.cosh x := by
  let f := fun z : ℝ => z*Real.cosh z-Real.sinh z
  have hD (z : ℝ) : HasDerivAt f (z*Real.sinh z) z := by
    convert ((hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)).sub (Real.hasDerivAt_sinh z) using 1
    simp [id]
  have hMono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact (show Differentiable ℝ f from fun z => (hD z).differentiableAt).continuous.continuousOn
    · intro z _; exact (hD z).hasDerivWithinAt
    · intro z hz
      have hz' : 0 ≤ z := interior_subset hz
      exact mul_nonneg hz' (Real.sinh_nonneg_iff.mpr hz')
  have h := hMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simpa [f,sub_nonneg] using h

-- Derivative proof of the even hyperbolic-cosine bound, using the pinned
-- elementary real analysis modules rather than an uninstalled probability module.
theorem coshExponential (x : ℝ) : Real.cosh x ≤ Real.exp (x^2/2) := by
  have hpos (z : ℝ) (hz : 0 ≤ z) : Real.cosh z ≤ Real.exp (z^2/2) := by
    let g := fun y : ℝ => Real.cosh y*Real.exp (-(y^2/2))
    have hD (y : ℝ) : HasDerivAt g
        (Real.exp (-(y^2/2))*(Real.sinh y-y*Real.cosh y)) y := by
      have hbase : HasDerivAt (fun z : ℝ => -(z^2/2)) (-y) y := by
        convert (((hasDerivAt_id y).pow 2).div_const 2).neg using 1
        simp [id]
      convert (Real.hasDerivAt_cosh y).mul hbase.exp using 1
      ring
    have hAnti : AntitoneOn g (Set.Ici 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      · exact (show Differentiable ℝ g from fun y => (hD y).differentiableAt).continuous.continuousOn
      · intro y _; exact (hD y).hasDerivWithinAt
      · intro y hy
        have hy' : 0 ≤ y := interior_subset hy
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (sinh_le_mul_cosh y hy'))
    have hg := hAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
    have hge : Real.cosh z * Real.exp (-(z^2/2)) ≤ 1 := by simpa [g] using hg
    rw [Real.exp_neg,← div_eq_mul_inv] at hge
    exact (div_le_one (Real.exp_pos _)).mp hge
  by_cases hx : 0 ≤ x
  · exact hpos x hx
  · simpa [Real.cosh_neg] using hpos (-x) (by linarith)

theorem exponentialChord (t z : ℝ) (hz : |z| ≤ 1) :
    Real.exp (t*z) ≤ Real.cosh t + Real.sinh t*z := by
  have hz' := abs_le.mp hz
  have ha : 0 ≤ (1+z)/2 := by linarith
  have hb : 0 ≤ (1-z)/2 := by linarith
  have h := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t)) ha hb
      (show (1+z)/2+(1-z)/2=1 by ring)
  simp only [smul_eq_mul] at h
  have he : ((1+z)/2)*t+((1-z)/2)*(-t)=t*z := by ring
  rw [he] at h
  rw [Real.cosh_eq,Real.sinh_eq]
  convert h using 1
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]

def WeightedMeanZero (μ : Measure Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) : Prop :=
  ∀ W : Ω → ℝ, Measurable[m] W → (∃ C : ℝ, ∀ ω, |W ω| ≤ C) →
    (∫ ω, W ω*X ω ∂μ) = 0

theorem exponentialBound (S : Ω → ℝ) (t M : ℝ) (hSbound : ∀ ω, |S ω| ≤ M) (ω : Ω) :
    Real.exp (t*S ω) ≤ Real.exp (|t| *M) := by
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |t*S ω| := le_abs_self _
    _ = |t| *|S ω| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hSbound ω) (abs_nonneg _)

theorem exponentialIntegrable (S : Ω → ℝ) (t M : ℝ) (hS : Measurable S)
    (hSbound : ∀ ω, |S ω| ≤ M) :
    Integrable (fun ω => Real.exp (t*S ω)) μ :=
  Integrable.of_mem_Icc 0 (Real.exp (|t| *M))
    (Real.continuous_exp.measurable.comp (measurable_const.mul hS)).aemeasurable
    (ae_of_all _ (fun ω => ⟨Real.exp_nonneg _,exponentialBound S t M hSbound ω⟩))

theorem weightedIncrementIntegrable (S X : Ω → ℝ) (t M : ℝ)
    (hS : Measurable S) (hX : Measurable X)
    (hSbound : ∀ ω, |S ω| ≤ M) (hXbound : ∀ ω, |X ω| ≤ 1) :
    Integrable (fun ω => Real.exp (t*S ω)*X ω) μ := by
  let C := Real.exp (|t| *M)
  apply Integrable.of_mem_Icc (-C) C
  · exact ((Real.continuous_exp.measurable.comp (measurable_const.mul hS)).mul hX).aemeasurable
  · apply ae_of_all
    intro ω
    apply abs_le.mp
    change |Real.exp (t*S ω)*X ω| ≤ C
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (t*S ω)*1 := mul_le_mul_of_nonneg_left (hXbound ω) (Real.exp_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact exponentialBound S t M hSbound ω

-- The primitive conditional-mean identity is tested only on bounded
-- history-measurable weights, and contains no MGF or tail bound.
theorem oneStepMGF {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (S X : Ω → ℝ) (M t : ℝ) (hS : Measurable[m] S) (hX : Measurable[mΩ] X)
    (hSbound : ∀ ω, |S ω| ≤ M) (hXbound : ∀ ω, |X ω| ≤ 1)
    (hmean : WeightedMeanZero μ m X) :
    (∫ ω, Real.exp (t*(S ω+X ω)) ∂μ) ≤
      (∫ ω, Real.exp (t*S ω) ∂μ)*Real.exp (t^2/2) := by
  let W := fun ω => Real.exp (t*S ω)
  have hSfull := hS.mono hm le_rfl
  have hW : Measurable[m] W :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hS)
  have hWBound : ∃ C : ℝ, ∀ ω, |W ω| ≤ C := by
    refine ⟨Real.exp (|t| *M),?_⟩
    intro ω
    rw [show W ω = Real.exp (t*S ω) from rfl,abs_of_pos (Real.exp_pos _)]
    exact exponentialBound S t M hSbound ω
  have hZero : (∫ ω, W ω*X ω ∂μ) = 0 := hmean W hW hWBound
  have hWInt : Integrable W μ := exponentialIntegrable μ S t M hSfull hSbound
  have hWX : Integrable (fun ω => W ω*X ω) μ :=
    weightedIncrementIntegrable μ S X t M hSfull hX hSbound hXbound
  have hSumInt : Integrable (fun ω => Real.exp (t*(S ω+X ω))) μ :=
    exponentialIntegrable μ (fun ω => S ω+X ω) t (M+1) (hSfull.add hX)
      (fun ω => (abs_add_le _ _).trans (add_le_add (hSbound ω) (hXbound ω)))
  have hUpper (ω : Ω) : Real.exp (t*(S ω+X ω)) ≤
      W ω*Real.cosh t + W ω*X ω*Real.sinh t := by
    rw [mul_add,Real.exp_add]
    have h := mul_le_mul_of_nonneg_left (exponentialChord t (X ω) (hXbound ω))
      (Real.exp_nonneg (t*S ω))
    dsimp [W]
    convert h using 1
    ring
  calc
    _ ≤ ∫ ω, W ω*Real.cosh t + (W ω*X ω)*Real.sinh t ∂μ :=
      integral_mono hSumInt ((hWInt.mul_const _).add (hWX.mul_const _)) hUpper
    _ = (∫ ω, W ω ∂μ)*Real.cosh t := by
      rw [integral_add (hWInt.mul_const _) (hWX.mul_const _),integral_mul_const,integral_mul_const,hZero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (coshExponential t) (integral_nonneg fun _ => Real.exp_nonneg _)

end
end FrontierRL.Neyman317.Randomization
namespace FrontierRL.Neyman317.Randomization

open Set MeasureTheory
open scoped BigOperators

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]

def prefixSum (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, X j ω

theorem prefixBound (X : ℕ → Ω → ℝ) (n : ℕ) (hXbound : ∀ j < n, ∀ ω, |X j ω| ≤ 1) :
    ∀ ω, |prefixSum X n ω| ≤ (n:ℝ) := by
  intro ω
  unfold prefixSum
  calc
    _ ≤ ∑ j ∈ Finset.range n, |X j ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum (fun j hj => hXbound j (Finset.mem_range.mp hj) ω)
    _ = _ := by simp

theorem prefixMeasurable (H : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ) (n : ℕ)
    (hH : Monotone H) (hAdapt : ∀ j < n, Measurable[H (j+1)] (X j)) :
    Measurable[H n] (prefixSum X n) := by
  unfold prefixSum
  exact Finset.measurable_fun_sum _ (fun j hj =>
    (hAdapt j (Finset.mem_range.mp hj)).mono (hH (by have := Finset.mem_range.mp hj; omega)) le_rfl)

theorem prefixMGF (H : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ) (n : ℕ)
    (hH : Monotone H) (hSub : ∀ s, H s ≤ mΩ)
    (hAdapt : ∀ j < n, Measurable[H (j+1)] (X j))
    (hXbound : ∀ j < n, ∀ ω, |X j ω| ≤ 1)
    (hMean : ∀ j < n, WeightedMeanZero μ (H j) (X j)) :
    ∀ t : ℝ, (∫ ω, Real.exp (t*prefixSum X n ω) ∂μ) ≤ Real.exp ((n:ℝ)*t^2/2) := by
  induction n with
  | zero =>
    intro t
    simp [prefixSum]
  | succ n ih =>
    intro t
    have hAdapt' : ∀ j < n, Measurable[H (j+1)] (X j) := fun j hj => hAdapt j (by omega)
    have hBound' : ∀ j < n, ∀ ω, |X j ω| ≤ 1 := fun j hj => hXbound j (by omega)
    have hMean' : ∀ j < n, WeightedMeanZero μ (H j) (X j) := fun j hj => hMean j (by omega)
    have hp := ih hAdapt' hBound' hMean' t
    have hStep := oneStepMGF μ (hSub n) (prefixSum X n) (X n) (n:ℝ) t
      (prefixMeasurable H X n hH hAdapt')
      ((hAdapt n (by omega)).mono (hSub (n+1)) le_rfl)
      (prefixBound X n hBound') (hXbound n (by omega)) (hMean n (by omega))
    have hEq (ω : Ω) : prefixSum X (n+1) ω = prefixSum X n ω + X n ω := by
      simp [prefixSum,Finset.sum_range_succ]
    simp_rw [hEq]
    calc
      _ ≤ (∫ ω, Real.exp (t*prefixSum X n ω) ∂μ)*Real.exp (t^2/2) := hStep
      _ ≤ Real.exp ((n:ℝ)*t^2/2)*Real.exp (t^2/2) := mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

-- Chernoff's argument from exponential Markov, with no probability-specific
-- library module or asymptotic input.
omit [IsProbabilityMeasure μ] in theorem exponentialMarkov (S : Ω → ℝ) (t a b : ℝ) (ht : 0 < t)
    (hint : Integrable (fun ω => Real.exp (t*S ω)) μ)
    (hmgf : (∫ ω, Real.exp (t*S ω) ∂μ) ≤ Real.exp b) :
    μ.real {ω | a ≤ S ω} ≤ Real.exp (b-t*a) := by
  have hset : {ω | a ≤ S ω} = {ω | Real.exp (t*a) ≤ Real.exp (t*S ω)} := by
    ext ω
    change (a ≤ S ω) ↔ Real.exp (t*a) ≤ Real.exp (t*S ω)
    rw [Real.exp_le_exp,mul_le_mul_iff_right₀ ht]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun ω => Real.exp_nonneg (t*S ω))) hint (Real.exp (t*a))
  rw [← hset] at hmarkov
  calc
    _ ≤ Real.exp b / Real.exp (t*a) := by
      apply (le_div_iff₀ (Real.exp_pos _)).2
      rw [mul_comm]
      exact hmarkov.trans hmgf
    _ = _ := by rw [Real.exp_sub]

theorem absoluteTailFromMGF (S : Ω → ℝ) (v a : ℝ) (hv : 0 < v) (ha : 0 < a)
    (hMGF : ∀ t : ℝ, Integrable (fun ω => Real.exp (t*S ω)) μ ∧
      (∫ ω, Real.exp (t*S ω) ∂μ) ≤ Real.exp (v*t^2/2)) :
    μ.real {ω | a < |S ω|} ≤ 2*Real.exp (-a^2/(2*v)) := by
  let t := a/v
  have ht : 0 < t := div_pos ha hv
  have h₀ := exponentialMarkov μ S t a (v*t^2/2) ht (hMGF t).1 (hMGF t).2
  have hNeg : (fun ω => Real.exp (t*(-S ω))) = fun ω => Real.exp ((-t)*S ω) := by
    funext ω; congr 1; ring
  have hn := hMGF (-t)
  rw [← hNeg, neg_sq] at hn
  have h₁ := exponentialMarkov μ (fun ω => -S ω) t a (v*t^2/2) ht hn.1 hn.2
  have hExp : v*t^2/2-t*a = -a^2/(2*v) := by
    dsimp [t]
    field_simp [hv.ne']
    ring
  have hSubset : {ω | a < |S ω|} ⊆ ({ω | a ≤ S ω} ∪ {ω | a ≤ -S ω}) := by
    intro ω hω
    change a < |S ω| at hω
    by_cases h : 0 ≤ S ω
    · left; simpa [abs_of_nonneg h] using hω.le
    · right; simpa [abs_of_neg (lt_of_not_ge h)] using hω.le
  calc
    _ ≤ μ.real ({ω | a ≤ S ω} ∪ {ω | a ≤ -S ω}) := measureReal_mono hSubset
    _ ≤ μ.real {ω | a ≤ S ω}+μ.real {ω | a ≤ -S ω} := measureReal_union_le _ _
    _ ≤ _ := by rw [← hExp]; linarith

theorem prefixAbsoluteTail (H : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (a : ℝ)
    (hn : 0 < n) (ha : 0 < a) (hH : Monotone H) (hSub : ∀ s, H s ≤ mΩ)
    (hAdapt : ∀ j < n, Measurable[H (j+1)] (X j))
    (hXbound : ∀ j < n, ∀ ω, |X j ω| ≤ 1)
    (hMean : ∀ j < n, WeightedMeanZero μ (H j) (X j)) :
    μ.real {ω | a < |prefixSum X n ω|} ≤ 2*Real.exp (-a^2/(2*(n:ℝ))) := by
  apply absoluteTailFromMGF μ (prefixSum X n) (n:ℝ) a (by exact_mod_cast hn) ha
  intro t
  exact ⟨exponentialIntegrable μ (prefixSum X n) t n
      ((prefixMeasurable H X n hH hAdapt).mono (hSub n) le_rfl) (prefixBound X n hXbound),
    prefixMGF μ H X n hH hSub hAdapt hXbound hMean t⟩

end
end FrontierRL.Neyman317.Randomization
namespace FrontierRL.Neyman317.Randomization

open Set MeasureTheory
open scoped BigOperators
open FrontierRL.Neyman317.Allocation

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]

def drawIndicator (draw : ℕ → Ω → Fin 2) (i : Fin 2) (s : ℕ) (ω : Ω) : ℝ :=
  if draw s ω = i then 1 else 0

def drawProbability (c : ℝ) (N : Ω → Counts) (V : Ω → Variances) (i : Fin 2) (s : ℕ) (ω : Ω) : ℝ :=
  armProbability c (N ω) (V ω) i s

def drawCentered (c : ℝ) (N : Ω → Counts) (V : Ω → Variances) (draw : ℕ → Ω → Fin 2)
    (i : Fin 2) (s : ℕ) (ω : Ω) : ℝ :=
  drawIndicator draw i s ω - drawProbability c N V i s ω

-- Primitive conditional randomization. The last field says the next coin
-- has the clipped probability given all pre-draw information, expressed
-- by integration against an arbitrary bounded history-measurable weight.
-- There is no tail or MGF requirement.
structure RandomizedAllocation (μ : Measure Ω) (c : ℝ) (T : ℕ)
    (N : Ω → Counts) (V : Ω → Variances) (H : ℕ → MeasurableSpace Ω)
    (draw : ℕ → Ω → Fin 2) : Prop where
  historyMono : Monotone H
  historySub : ∀ s, H s ≤ mΩ
  initial : ∀ ω i, N ω i 0 = 2
  update : ∀ ω i s, s < T-4 → N ω i (s+1) = N ω i s + if draw s ω = i then 1 else 0
  choiceMeasurable : ∀ s < T-4, Measurable[H (s+1)] (draw s)
  probabilityMeasurable : ∀ i s, s < T-4 → Measurable[H s] (drawProbability c N V i s)
  conditionalCoin : ∀ i s, s < T-4 → ∀ W : Ω → ℝ,
    Measurable[H s] W → (∃ C : ℝ, ∀ ω, |W ω| ≤ C) →
      (∫ ω, W ω*drawIndicator draw i s ω ∂μ) =
        (∫ ω, W ω*drawProbability c N V i s ω ∂μ)

theorem drawIndicatorMeasurable {m : MeasurableSpace Ω}
    (draw : ℕ → Ω → Fin 2) (i : Fin 2) (s : ℕ)
    (hDraw : Measurable[m] (draw s)) : Measurable[m] (drawIndicator draw i s) := by
  unfold drawIndicator
  exact Measurable.ite ((measurableSet_singleton i).preimage hDraw) measurable_const measurable_const

theorem indicatorUnit (draw : ℕ → Ω → Fin 2) (i : Fin 2) (s : ℕ) (ω : Ω) :
    0 ≤ drawIndicator draw i s ω ∧ drawIndicator draw i s ω ≤ 1 := by
  unfold drawIndicator
  split <;> norm_num

theorem probabilityUnit (c : ℝ) (N : Ω → Counts) (V : Ω → Variances) (i : Fin 2) (s : ℕ) (ω : Ω)
    (hc : 0 < c) (h1 : c ≤ 1) :
    0 ≤ drawProbability c N V i s ω ∧ drawProbability c N V i s ω ≤ 1 := by
  have ha : 0 ≤ lowerProbability c := by unfold lowerProbability; positivity
  have h := armProbabilityBounds c (N ω) (V ω) i s hc h1
  exact ⟨ha.trans h.1,h.2⟩

theorem centeredUnit (c : ℝ) (N : Ω → Counts) (V : Ω → Variances) (draw : ℕ → Ω → Fin 2)
    (i : Fin 2) (s : ℕ) (ω : Ω) (hc : 0 < c) (h1 : c ≤ 1) :
    |drawCentered c N V draw i s ω| ≤ 1 := by
  have hi := indicatorUnit draw i s ω
  have hp := probabilityUnit c N V i s ω hc h1
  unfold drawCentered
  exact abs_le.mpr ⟨by linarith [hi.1,hp.2],by linarith [hi.2,hp.1]⟩

theorem boundedProductIntegrable (W Y : Ω → ℝ) (C : ℝ) (hW : Measurable W) (hY : Measurable Y)
    (hBound : ∀ ω, |W ω| ≤ C) (hYBound : ∀ ω, |Y ω| ≤ 1) :
    Integrable (fun ω => W ω*Y ω) μ := by
  apply Integrable.of_mem_Icc (-C) C (hW.mul hY).aemeasurable
  apply ae_of_all
  intro ω
  apply abs_le.mp
  rw [abs_mul]
  calc
    _ ≤ |W ω| *1 := mul_le_mul_of_nonneg_left (hYBound ω) (abs_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hBound ω

omit [IsProbabilityMeasure μ] in theorem centeredAdapted (c : ℝ) (T : ℕ) (N : Ω → Counts) (V : Ω → Variances)
    (H : ℕ → MeasurableSpace Ω) (draw : ℕ → Ω → Fin 2)
    (hLaw : RandomizedAllocation μ c T N V H draw) (i : Fin 2) (s : ℕ) (hs : s < T-4) :
    Measurable[H (s+1)] (drawCentered c N V draw i s) :=
  (drawIndicatorMeasurable draw i s (hLaw.choiceMeasurable s hs)).sub
    ((hLaw.probabilityMeasurable i s hs).mono (hLaw.historyMono (by omega)) le_rfl)

theorem centeredWeightedZero (c : ℝ) (T : ℕ) (N : Ω → Counts) (V : Ω → Variances)
    (H : ℕ → MeasurableSpace Ω) (draw : ℕ → Ω → Fin 2)
    (hLaw : RandomizedAllocation μ c T N V H draw) (i : Fin 2) (s : ℕ) (hs : s < T-4)
    (hc : 0 < c) (h1 : c ≤ 1) :
    WeightedMeanZero μ (H s) (drawCentered c N V draw i s) := by
  intro W hW hBound
  obtain ⟨C,hC⟩ := hBound
  have hWfull := hW.mono (hLaw.historySub s) le_rfl
  have hDraw := (drawIndicatorMeasurable draw i s (hLaw.choiceMeasurable s hs)).mono
    (hLaw.historySub (s+1)) le_rfl
  have hProb := (hLaw.probabilityMeasurable i s hs).mono (hLaw.historySub s) le_rfl
  have hDI (ω : Ω) : |drawIndicator draw i s ω| ≤ 1 := by
    have h := indicatorUnit draw i s ω
    rw [abs_of_nonneg h.1]; exact h.2
  have hPI (ω : Ω) : |drawProbability c N V i s ω| ≤ 1 := by
    have h := probabilityUnit c N V i s ω hc h1
    rw [abs_of_nonneg h.1]; exact h.2
  have hIntD := boundedProductIntegrable μ W (drawIndicator draw i s) C hWfull hDraw hC hDI
  have hIntP := boundedProductIntegrable μ W (drawProbability c N V i s) C hWfull hProb hC hPI
  simp only [drawCentered,mul_sub]
  rw [integral_sub hIntD hIntP,hLaw.conditionalCoin i s hs W hW ⟨C,hC⟩,sub_self]

omit [IsProbabilityMeasure μ] in theorem centeredCountPrefix (c : ℝ) (T : ℕ) (N : Ω → Counts) (V : Ω → Variances)
    (H : ℕ → MeasurableSpace Ω) (draw : ℕ → Ω → Fin 2)
    (hLaw : RandomizedAllocation μ c T N V H draw) (i : Fin 2) (s : ℕ) (hs : s ≤ T-4) (ω : Ω) :
    centeredCount c (N ω) (V ω) i s = prefixSum (drawCentered c N V draw i) s ω := by
  induction s with
  | zero => simp [centeredCount,prefixSum,hLaw.initial ω i]
  | succ s ih =>
    have hcast : (N ω i (s+1):ℝ) = (N ω i s:ℝ)+drawIndicator draw i s ω := by
      rw [hLaw.update ω i s (by omega),Nat.cast_add]
      unfold drawIndicator
      split <;> simp
    have hPrev := ih (by omega)
    simp only [centeredCount,prefixSum,Finset.sum_range_succ, drawCentered,drawProbability] at hPrev ⊢
    rw [hcast]
    linarith

theorem countTailAt (c : ℝ) (T : ℕ) (N : Ω → Counts) (V : Ω → Variances)
    (H : ℕ → MeasurableSpace Ω) (draw : ℕ → Ω → Fin 2)
    (hLaw : RandomizedAllocation μ c T N V H draw) (hc : 0 < c) (h1 : c ≤ 1)
    (i : Fin 2) (s : ℕ) (a : ℝ) (hs0 : 0 < s) (hs : s ≤ T-4) (ha : 0 < a) :
    μ.real {ω | a < |centeredCount c (N ω) (V ω) i s|} ≤ 2*Real.exp (-a^2/(2*(s:ℝ))) := by
  have h := prefixAbsoluteTail μ H (drawCentered c N V draw i) s a hs0 ha hLaw.historyMono hLaw.historySub
    (fun j hj => centeredAdapted μ c T N V H draw hLaw i j (by omega))
    (fun j _ ω => centeredUnit c N V draw i j ω hc h1)
    (fun j hj => centeredWeightedZero μ c T N V H draw hLaw i j (by omega) hc h1)
  simpa only [centeredCountPrefix μ c T N V H draw hLaw i s hs] using h

theorem checkedCountTailBounds (c ε : ℝ) (T : ℕ) (N : Ω → Counts) (V : Ω → Variances)
    (H : ℕ → MeasurableSpace Ω) (draw : ℕ → Ω → Fin 2)
    (hLaw : RandomizedAllocation μ c T N V H draw) (hc : 0 < c) (h1 : c ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hT : 32 ≤ ε*(T:ℝ)) :
    CountTailBounds μ c ε T N V := by
  let B := burnLength T ε
  let a := lowerProbability c
  have ha : 0 < a := by unfold a lowerProbability; positivity
  have hb := burnBounds T ε hε hε1 hT
  have hB : 0 < (B:ℝ) := by change 0 < (burnLength T ε : ℝ); linarith [hb.1]
  have hBn : 0 < B := by exact_mod_cast hB
  have hT32 : (32:ℝ) ≤ T := hT.trans (by simpa using mul_le_mul_of_nonneg_right hε1 (Nat.cast_nonneg T : (0:ℝ) ≤ T))
  have hTnat : 32 ≤ T := by exact_mod_cast hT32
  have hm : 0 < T-4 := by omega
  have hmR : 0 < ((T-4:ℕ):ℝ) := by exact_mod_cast hm
  have hTR : 0 < (T:ℝ) := by linarith
  constructor
  · intro i
    have h := countTailAt μ c T N V H draw hLaw hc h1 i B (a*(B:ℝ)/2) hBn hb.2.2 (by positivity)
    have hExp : -(a*(B:ℝ)/2)^2/(2*(B:ℝ)) = -a^2*(B:ℝ)/8 := by
      field_simp [hB.ne']
      ring
    change μ.real {ω | a*(B:ℝ)/2 < |centeredCount c (N ω) (V ω) i B|} ≤ _
    rw [hExp] at h
    exact h
  · have h := countTailAt μ c T N V H draw hLaw hc h1 0 (T-4) (ε*(T:ℝ)/4) hm le_rfl (by positivity)
    have hmLe : ((T-4:ℕ):ℝ) ≤ T := by exact_mod_cast Nat.sub_le T 4
    have hratio : (ε*(T:ℝ)/4)^2/(2*(T:ℝ)) ≤ (ε*(T:ℝ)/4)^2/(2*((T-4:ℕ):ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have heq : (ε*(T:ℝ)/4)^2/(2*(T:ℝ)) = ε^2*(T:ℝ)/32 := by
      field_simp [hTR.ne']
      ring
    rw [heq] at hratio
    change μ.real {ω | ε*(T:ℝ)/4 < |centeredCount c (N ω) (V ω) 0 (T-4)|} ≤ _
    have hExp : -(ε*(T:ℝ)/4)^2/(2*((T-4:ℕ):ℝ)) ≤ -ε^2*(T:ℝ)/32 := by
      calc
        _ = -((ε*(T:ℝ)/4)^2/(2*((T-4:ℕ):ℝ))) := by ring
        _ ≤ -(ε^2*(T:ℝ)/32) := neg_le_neg hratio
        _ = _ := by ring
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by norm_num))

end
end FrontierRL.Neyman317.Randomization

namespace FrontierRL.Neyman317.Randomization

open Set MeasureTheory
open scoped BigOperators ENNReal
open FrontierRL.Neyman317.Allocation

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]

-- Conditional coin means may equivalently be specified on history events.
-- Equal integrals on all history events imply equality of the two weighted
-- measures after trimming to that history, hence equality against all
-- history-measurable tests.
omit [IsProbabilityMeasure μ] in theorem conditionalWeightsFromEvents {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (f g W : Ω → ℝ) (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g)
    (hfInt : Integrable f μ) (hgInt : Integrable g μ)
    (hfNonneg : ∀ ω, 0 ≤ f ω) (hgNonneg : ∀ ω, 0 ≤ g ω)
    (hEvent : ∀ S : Set Ω, MeasurableSet[m] S → (∫ ω in S, f ω ∂μ) = ∫ ω in S, g ω ∂μ)
    (hW : Measurable[m] W) :
    (∫ ω, W ω*f ω ∂μ) = ∫ ω, W ω*g ω ∂μ := by
  let νf := μ.withDensity (fun ω => ENNReal.ofReal (f ω))
  let νg := μ.withDensity (fun ω => ENNReal.ofReal (g ω))
  have hEq : νf.trim hm = νg.trim hm := by
    apply Measure.ext
    intro S hS
    rw [trim_measurableSet_eq hm hS, trim_measurableSet_eq hm hS]
    unfold νf νg
    rw [withDensity_apply _ (hm S hS),withDensity_apply _ (hm S hS)]
    rw [← ofReal_integral_eq_lintegral_ofReal hfInt.integrableOn (ae_of_all _ hfNonneg),
      ← ofReal_integral_eq_lintegral_ofReal hgInt.integrableOn (ae_of_all _ hgNonneg),hEvent S hS]
  have hνf : (∫ ω, W ω ∂νf) = ∫ ω, W ω*f ω ∂μ := by
    letI : MeasurableSpace Ω := mΩ
    unfold νf
    rw [integral_withDensity_eq_integral_toReal_smul (μ := μ) hf.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) W]
    apply integral_congr_ae
    apply ae_of_all
    intro ω
    change (ENNReal.ofReal (f ω)).toReal • W ω = W ω*f ω
    rw [smul_eq_mul,ENNReal.toReal_ofReal (hfNonneg ω),mul_comm]
  have hνg : (∫ ω, W ω ∂νg) = ∫ ω, W ω*g ω ∂μ := by
    letI : MeasurableSpace Ω := mΩ
    unfold νg
    rw [integral_withDensity_eq_integral_toReal_smul (μ := μ) hg.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) W]
    apply integral_congr_ae
    apply ae_of_all
    intro ω
    change (ENNReal.ofReal (g ω)).toReal • W ω = W ω*g ω
    rw [smul_eq_mul,ENNReal.toReal_ofReal (hgNonneg ω),mul_comm]
  calc
    _ = ∫ ω, W ω ∂νf := hνf.symm
    _ = ∫ ω, W ω ∂νf.trim hm := integral_trim hm hW.stronglyMeasurable
    _ = ∫ ω, W ω ∂νg.trim hm := by rw [hEq]
    _ = ∫ ω, W ω ∂νg := (integral_trim hm hW.stronglyMeasurable).symm
    _ = _ := hνg

-- A constructor for the randomization law using just the primitive
-- conditional expectation identity on history events.
theorem randomizedAllocationFromEvents (c : ℝ) (T : ℕ) (N : Ω → Counts) (V : Ω → Variances)
    (H : ℕ → MeasurableSpace Ω) (draw : ℕ → Ω → Fin 2)
    (hc : 0 < c) (h1 : c ≤ 1) (hH : Monotone H) (hSub : ∀ s, H s ≤ mΩ)
    (hInitial : ∀ ω i, N ω i 0 = 2)
    (hUpdate : ∀ ω i s, s < T-4 → N ω i (s+1) = N ω i s + if draw s ω = i then 1 else 0)
    (hDraw : ∀ s < T-4, Measurable[H (s+1)] (draw s))
    (hProb : ∀ i s, s < T-4 → Measurable[H s] (drawProbability c N V i s))
    (hEvent : ∀ i s, s < T-4 → ∀ S : Set Ω, MeasurableSet[H s] S →
      (∫ ω in S, drawIndicator draw i s ω ∂μ) = ∫ ω in S, drawProbability c N V i s ω ∂μ) :
    RandomizedAllocation μ c T N V H draw := by
  refine ⟨hH,hSub,hInitial,hUpdate,hDraw,hProb,?_⟩
  intro i s hs W hW _
  have hf : Measurable[mΩ] (drawIndicator draw i s) :=
    (drawIndicatorMeasurable draw i s (hDraw s hs)).mono (hSub (s+1)) le_rfl
  have hg : Measurable[mΩ] (drawProbability c N V i s) :=
    (hProb i s hs).mono (hSub s) le_rfl
  have hfBounds (ω : Ω) := indicatorUnit draw i s ω
  have hgBounds (ω : Ω) := probabilityUnit c N V i s ω hc h1
  have hfInt := Integrable.of_mem_Icc 0 1 (μ := μ) hf.aemeasurable (ae_of_all _ hfBounds)
  have hgInt := Integrable.of_mem_Icc 0 1 (μ := μ) hg.aemeasurable (ae_of_all _ hgBounds)
  exact conditionalWeightsFromEvents μ (hSub s) _ _ W hf hg hfInt hgInt
    (fun ω => (hfBounds ω).1) (fun ω => (hgBounds ω).1) (hEvent i s hs) hW

end
end FrontierRL.Neyman317.Randomization

namespace FrontierRL.Neyman317.ChiSquare
open Set MeasureTheory
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def logMoment (k : ℕ) (s : ℝ) : ℝ := -((k : ℝ) - 1) / 2 * Real.log (1 - 2*s)

-- The usual chi-square (k-1)-degree MGF, expressed via exp and log.
-- For k=1 this says that the MGF is one, as for a point mass at zero.
def PrefixMGF (μ : Measure Ω) (Y : Ω → ℝ) (k : ℕ) : Prop :=
  ∀ s : ℝ, -(1 / 2 : ℝ) < s → s < 1 / 2 →
    Integrable (fun ω => Real.exp (s * Y ω)) μ ∧
      (∫ ω, Real.exp (s * Y ω) ∂μ) = Real.exp (logMoment k s)

private theorem logBound (s : ℝ) (hhi : s ≤ 1 / 4) :
    -Real.log (1 - 2*s) / 2 ≤ s + 4*s^2 := by
  have hp : 0 < 1 - 2*s := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hp
  have halgebra : ((1 - 2*s)⁻¹ - 1) / 2 - s = 2*s^2 / (1 - 2*s) := by
    field_simp [ne_of_gt hp]
    ring
  have hratio : 2*s^2 / (1 - 2*s) ≤ 4*s^2 := by
    apply (div_le_iff₀ hp).2
    have hprod := mul_nonneg (sq_nonneg s) (show 0 ≤ 1 - 4*s by linarith)
    nlinarith
  linarith

private theorem logMomentBound (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hhi : s ≤ 1 / 4) :
    logMoment k s ≤ ((k : ℝ) - 1) * (s + 4*s^2) := by
  unfold logMoment
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnonneg : 0 ≤ (k : ℝ)-1 := by linarith
  calc
    -((k : ℝ) - 1) / 2 * Real.log (1 - 2*s) =
        ((k : ℝ)-1) * (-Real.log (1 - 2*s) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (logBound s hhi) hnonneg

private theorem exponentialTail (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    (k : ℕ) (hmgf : PrefixMGF μ Y k) (s b : ℝ) (hs0 : -(1/2 : ℝ) < s) (hs1 : s < 1/2)
    (A : Set Ω) (hA : ∀ ω ∈ A, b ≤ s * Y ω) :
    μ.real A ≤ Real.exp (-b + logMoment k s) := by
  have hsub : A ⊆ {ω | Real.exp b ≤ Real.exp (s * Y ω)} :=
    fun ω hω => Real.exp_le_exp.mpr (hA ω hω)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun ω : Ω => (Real.exp_pos (s * Y ω)).le)) (hmgf s hs0 hs1).1 (Real.exp b)
  rw [(hmgf s hs0 hs1).2] at hmarkov
  have hmul : Real.exp b * μ.real A ≤ Real.exp (logMoment k s) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos b).le).trans hmarkov
  have hdiv : μ.real A ≤ Real.exp (logMoment k s) / Real.exp b := by
    apply (le_div_iff₀ (Real.exp_pos b)).2
    simpa [mul_comm] using hmul
  rw [← Real.exp_sub, sub_eq_add_neg, add_comm] at hdiv
  exact hdiv

-- A two-sided deviation around k, with the finite-sample degrees-of-freedom
-- correction absorbed without assuming an unbiased variance estimate.
theorem checkedChiSquareTail (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    (k : ℕ) (η : ℝ) (hk : 1 ≤ k) (hη : 0 < η) (hη1 : η ≤ 1)
    (hmgf : PrefixMGF μ Y k) :
    μ.real {ω | (k : ℝ)*η < |Y ω - (k : ℝ)|} ≤ 2*Real.exp (-(η^2/32)*(k : ℝ)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  by_cases hlarge : 4 ≤ (k : ℝ)*η
  · let s := η/16
    have hs : 0 < s := by dsimp [s]; positivity
    have hs1 : s ≤ 1/16 := by dsimp [s]; linarith
    have hsPosLo : -(1/2 : ℝ) < s := by linarith
    have hsPosHi : s < 1/2 := by linarith
    have hsNegLo : -(1/2 : ℝ) < -s := by linarith
    have hsNegHi : -s < 1/2 := by linarith
    have hcgfPos := logMomentBound k hk s (by linarith)
    have hcgfNeg := logMomentBound k hk (-s) (by linarith)
    have hposExp : -s*((k : ℝ)*(1+η)) + logMoment k s ≤ -(η^2/32)*(k : ℝ) := by
      calc
        _ ≤ -s*((k : ℝ)*(1+η)) + ((k : ℝ)-1)*(s+4*s^2) := add_le_add_left hcgfPos _
        _ ≤ _ := by
          dsimp [s]
          nlinarith [sq_nonneg η, mul_nonneg hk0 (sq_nonneg η)]
    have hnegExp : -(-s)*((k : ℝ)*(1-η)) + logMoment k (-s) ≤ -(η^2/32)*(k : ℝ) := by
      calc
        _ ≤ -(-s)*((k : ℝ)*(1-η)) + ((k : ℝ)-1)*(-s+4*(-s)^2) := add_le_add_left hcgfNeg _
        _ ≤ _ := by
          dsimp [s]
          have hlarge' := mul_le_mul_of_nonneg_left hlarge hη.le
          nlinarith [sq_nonneg η, hlarge']
    let hi := {ω : Ω | (k : ℝ)*(1+η) ≤ Y ω}
    let lo := {ω : Ω | Y ω ≤ (k : ℝ)*(1-η)}
    have hhi : μ.real hi ≤ Real.exp (-(η^2/32)*(k : ℝ)) := by
      apply (exponentialTail μ Y k hmgf s (s*((k : ℝ)*(1+η))) hsPosLo hsPosHi hi ?_).trans
      · apply Real.exp_le_exp.mpr
        simpa only [neg_mul] using hposExp
      · intro ω hω
        exact mul_le_mul_of_nonneg_left hω hs.le
    have hlo : μ.real lo ≤ Real.exp (-(η^2/32)*(k : ℝ)) := by
      apply (exponentialTail μ Y k hmgf (-s) ((-s)*((k : ℝ)*(1-η))) hsNegLo hsNegHi lo ?_).trans
      · apply Real.exp_le_exp.mpr
        simpa only [neg_mul] using hnegExp
      · intro ω hω
        exact mul_le_mul_of_nonpos_left hω (by linarith)
    have hsub : {ω : Ω | (k : ℝ)*η < |Y ω - (k : ℝ)|} ⊆ hi ∪ lo := by
      intro ω hw
      change (k : ℝ)*η < |Y ω - (k : ℝ)| at hw
      by_contra hnot
      have hu : ¬(k : ℝ)*(1+η) ≤ Y ω := fun h => hnot (Or.inl h)
      have hl : ¬Y ω ≤ (k : ℝ)*(1-η) := fun h => hnot (Or.inr h)
      have habs : |Y ω - (k : ℝ)| ≤ (k : ℝ)*η := abs_le.mpr ⟨by linarith [lt_of_not_ge hl], by linarith [lt_of_not_ge hu]⟩
      exact (not_lt_of_ge habs) hw
    calc
      _ ≤ μ.real (hi ∪ lo) := measureReal_mono hsub
      _ ≤ μ.real hi + μ.real lo := measureReal_union_le _ _
      _ ≤ _ := by linarith
  · have hsmall : (k : ℝ)*η ≤ 4 := le_of_lt (lt_of_not_ge hlarge)
    have hprod : η^2*(k : ℝ) ≤ 4 := by
      calc
        η^2*(k : ℝ) = η*((k : ℝ)*η) := by ring
        _ ≤ η*4 := mul_le_mul_of_nonneg_left hsmall hη.le
        _ ≤ 4 := by linarith
    have hexp := Real.add_one_le_exp (-(η^2/32)*(k : ℝ))
    have htrivial : μ.real {ω | (k : ℝ)*η < |Y ω - (k : ℝ)|} ≤ 1 := by
      calc
        _ ≤ μ.real Set.univ := measureReal_mono (subset_univ _)
        _ = 1 := measureReal_univ_eq_one
    linarith

end
end FrontierRL.Neyman317.ChiSquare
namespace FrontierRL.Neyman317.ChiSquare
open Set MeasureTheory
open Allocation
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

-- The pre-existing V denotes ordinary empirical variance at every deterministic
-- prefix of each pre-generated stream, with divisor k.
def VarianceMGFs (μ : Measure Ω) (truth : Fin 2 → ℝ) (V : Ω → Variances) : Prop :=
  ∀ i : Fin 2, ∀ k : ℕ, 1 ≤ k →
    PrefixMGF μ (fun ω => (k : ℝ) * V ω i k / truth i) k

def relativeTolerance (c ε : ℝ) : ℝ := c^3*ε/100

def prefixRate (c ε : ℝ) : ℝ := relativeTolerance c ε ^ 2 / 32

theorem checkedPrefixRatePos (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) : 0 < prefixRate c ε := by
  unfold prefixRate relativeTolerance
  positivity

private theorem relativeLeOne (c ε : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) : relativeTolerance c ε ≤ 1 := by
  unfold relativeTolerance
  have hpow : c^3 ≤ (1 : ℝ)^3 := by gcongr
  norm_num at hpow
  calc
    c^3*ε/100 ≤ 1*ε/100 := by gcongr
    _ ≤ 1 := by linarith

private theorem toleranceComparison (c ε truth : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (htruth : truth ≤ 1/c) : truth * relativeTolerance c ε ≤ varianceTolerance c ε := by
  have hnonneg : 0 ≤ relativeTolerance c ε := by unfold relativeTolerance; positivity
  calc
    truth * relativeTolerance c ε ≤ (1/c) * relativeTolerance c ε :=
      mul_le_mul_of_nonneg_right htruth hnonneg
    _ = varianceTolerance c ε := by
      unfold relativeTolerance varianceTolerance
      field_simp [ne_of_gt hc]

-- Discharge the exact input interface used by the allocation concentration
-- theorem, from the fixed-prefix MGF law only.
theorem checkedPrefixVarianceTailBounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c ε : ℝ) (truth : Fin 2 → ℝ) (V : Ω → Variances)
    (hc : 0 < c) (hc1 : c ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (htruth : ∀ i, c ≤ truth i ∧ truth i ≤ 1/c)
    (hMGF : VarianceMGFs μ truth V) : PrefixVarianceTailBounds μ c ε (prefixRate c ε) truth V := by
  constructor
  intro i k hk
  let η := relativeTolerance c ε
  have hη : 0 < η := by dsimp [η, relativeTolerance]; positivity
  have hη1 : η ≤ 1 := relativeLeOne c ε hc hc1 hε hε1
  have ht : 0 < truth i := hc.trans_le (htruth i).1
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let Y := fun ω : Ω => (k : ℝ) * V ω i k / truth i
  have hsub : prefixFailure c ε truth V i k ⊆ {ω : Ω | (k : ℝ)*η < |Y ω - (k : ℝ)|} := by
    intro ω hω
    change varianceTolerance c ε < |V ω i k - truth i| at hω
    have hcompare : truth i * η ≤ varianceTolerance c ε := toleranceComparison c ε (truth i) hc hε (htruth i).2
    have hrelative : η < |V ω i k - truth i| / truth i := by
      apply (lt_div_iff₀ ht).2
      rw [mul_comm]
      exact hcompare.trans_lt hω
    have hscaled : Y ω - (k : ℝ) = (k : ℝ) * (V ω i k - truth i)/truth i := by
      dsimp [Y]
      field_simp [ne_of_gt ht]
    change (k : ℝ)*η < |Y ω - (k : ℝ)|
    rw [hscaled, abs_div, abs_mul, abs_of_pos hkR, abs_of_pos ht, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hrelative hkR
  calc
    _ ≤ μ.real {ω : Ω | (k : ℝ)*η < |Y ω - (k : ℝ)|} := measureReal_mono hsub
    _ ≤ 2*Real.exp (-(η^2/32)*(k : ℝ)) := checkedChiSquareTail μ Y k η hk hη hη1 (hMGF i k hk)
    _ = _ := rfl

end
end FrontierRL.Neyman317.ChiSquare

namespace FrontierRL.Neyman.Gaussian

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

-- Characterize a centered Gaussian statistic by its everywhere finite exact MGF.
def centeredGaussianMGF (μ : Measure Ω) (v : ℝ) (Z : Ω → ℝ) : Prop :=
  ∀ t : ℝ, Integrable (fun ω => Real.exp (t*Z ω)) μ ∧
    (∫ ω, Real.exp (t*Z ω) ∂μ) = Real.exp (v*t^2/2)

-- A genuine joint product law permits factorization of unconditional fixed-prefix MGFs.
theorem productGaussianMGF (μ : Measure Ω) (ν₁ ν₂ : Measure ℝ)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (A B : Ω → ℝ) (v₁ v₂ a b : ℝ)
    (h₁ : centeredGaussianMGF ν₁ v₁ id) (h₂ : centeredGaussianMGF ν₂ v₂ id)
    (hj : μ.map (fun ω => (A ω,B ω)) = ν₁.prod ν₂) :
    centeredGaussianMGF μ (v₁*a^2+v₂*b^2) (fun ω => a*A ω+b*B ω) := by
  intro t
  let pair : Ω → ℝ × ℝ := fun ω => (A ω,B ω)
  have hp : AEMeasurable pair μ := by
    apply AEMeasurable.of_map_ne_zero
    change μ.map (fun ω => (A ω,B ω)) ≠ 0
    rw [hj]
    exact NeZero.ne _
  let f : ℝ → ℝ := fun x => Real.exp ((t*a)*x)
  let g : ℝ → ℝ := fun y => Real.exp ((t*b)*y)
  let F : ℝ × ℝ → ℝ := fun p => Real.exp (t*(a*p.1+b*p.2))
  have hFg : F = fun p => f p.1*g p.2 := by
    funext p
    dsimp [F,f,g]
    rw [← Real.exp_add]
    congr 1
    ring
  have hf : Integrable f ν₁ := (h₁ (t*a)).1
  have hg : Integrable g ν₂ := (h₂ (t*b)).1
  have hF : Integrable F (ν₁.prod ν₂) := by
    rw [hFg]
    exact hf.mul_prod hg
  have hmap : Integrable F (μ.map pair) := by
    change Integrable F (μ.map (fun ω => (A ω,B ω)))
    rw [hj]
    exact hF
  have hcomp : Integrable (fun ω => F (pair ω)) μ :=
    (integrable_map_measure hmap.aestronglyMeasurable hp).1 hmap
  refine ⟨hcomp, ?_⟩
  change (∫ ω, F (pair ω) ∂μ) = _
  calc
    _ = ∫ p, F p ∂(μ.map pair) := (integral_map hp hmap.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂(ν₁.prod ν₂) := by change (∫ p, F p ∂μ.map (fun ω => (A ω,B ω))) = _; rw [hj]
    _ = (∫ x, f x ∂ν₁) * (∫ y, g y ∂ν₂) := by rw [hFg, integral_prod_mul]
    _ = Real.exp (v₁*(t*a)^2/2) * Real.exp (v₂*(t*b)^2/2) := by
      dsimp [f,g]
      have hfi : (∫ x, Real.exp (t*a*x) ∂ν₁) = Real.exp (v₁*(t*a)^2/2) := (h₁ (t*a)).2
      have hgi : (∫ y, Real.exp (t*b*y) ∂ν₂) = Real.exp (v₂*(t*b)^2/2) := (h₂ (t*b)).2
      rw [hfi,hgi]
    _ = Real.exp ((v₁*a^2+v₂*b^2)*t^2/2) := by
      rw [← Real.exp_add]
      congr 1
      ring

-- Markov's inequality at the optimal positive exponential parameter.
theorem centeredGaussianChernoff (μ : Measure Ω) (v Δ : ℝ) (Z : Ω → ℝ)
    (hv : 0 < v) (hΔ : 0 < Δ) (hmgf : centeredGaussianMGF μ v Z) :
    μ.real {ω | Δ ≤ Z ω} ≤ Real.exp (-Δ^2/(2*v)) := by
  let t := Δ/v
  have ht : 0 < t := div_pos hΔ hv
  have hi := (hmgf t).1
  have hset : {ω | Δ ≤ Z ω} = {ω | Real.exp (t*Δ) ≤ Real.exp (t*Z ω)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Real.exp_le_exp]
    exact ⟨fun h => mul_le_mul_of_nonneg_left h ht.le, fun h => le_of_mul_le_mul_left h ht⟩
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (ae_of_all μ (fun ω => Real.exp_nonneg (t*Z ω))) hi (Real.exp (t*Δ))
  rw [← hset,(hmgf t).2] at hmark
  calc
    μ.real {ω | Δ ≤ Z ω} ≤ Real.exp (v*t^2/2) / Real.exp (t*Δ) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hmark)
    _ = Real.exp (-Δ^2/(2*v)) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [t]
      field_simp
      ring

-- Law and MGF premises refer to the two centered means for one fixed sample count.
def prefixNormalLaw (μ : Measure Ω) (X Y : ℕ → Ω → ℝ) (T : ℕ) (m₁ m₂ σ₁ σ₂ : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ T-2 → ∃ ν₁ ν₂ : Measure ℝ,
    IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
    centeredGaussianMGF ν₁ (σ₁^2/(n:ℝ)) id ∧
    centeredGaussianMGF ν₂ (σ₂^2/((T-n:ℕ):ℝ)) id ∧
    μ.map (fun ω => (X n ω-m₁,Y (T-n) ω-m₂)) = ν₁.prod ν₂

theorem fixedRateIdentity {σ₁ σ₂ Δ : ℝ} {T n : ℕ} (h₁ : 0 < σ₁) (h₂ : 0 < σ₂)
    (hT : 4 ≤ T) (hlo : 2 ≤ n) (hhi : n ≤ T-2) :
    -Δ^2 / (2*(σ₁^2/(n:ℝ)+σ₂^2/((T-n:ℕ):ℝ))) =
      -(T:ℝ)*Δ^2*rate σ₁ σ₂ ((n:ℝ)/(T:ℝ)) := by
  have hTpos : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn' : 0 < ((T-n : ℕ):ℝ) := by exact_mod_cast (show 0 < T-n by omega)
  have hsub : 1-(n:ℝ)/(T:ℝ) = ((T-n:ℕ):ℝ)/(T:ℝ) := by
    rw [Nat.cast_sub (show n ≤ T by omega)]
    field_simp
  have hleft : σ₁^2 / ((n:ℝ)/(T:ℝ)) = (T:ℝ)*(σ₁^2/(n:ℝ)) := by
    field_simp
  have hright : σ₂^2 / (1-(n:ℝ)/(T:ℝ)) = (T:ℝ)*(σ₂^2/((T-n:ℕ):ℝ)) := by
    rw [hsub]
    field_simp
  have hV : 0 < σ₁^2/(n:ℝ)+σ₂^2/((T-n:ℕ):ℝ) := by positivity
  rw [rate,hleft,hright]
  have hsum : (T:ℝ)*(σ₁^2/(n:ℝ))+(T:ℝ)*(σ₂^2/((T-n:ℕ):ℝ)) =
      (T:ℝ)*(σ₁^2/(n:ℝ)+σ₂^2/((T-n:ℕ):ℝ)) := by ring
  rw [hsum]
  field_simp

def fixedGaussianTail (μ : Measure Ω) : Prop :=
  ∀ (best₁ : Bool) (X Y : ℕ → Ω → ℝ) (T : ℕ) (m₁ m₂ σ₁ σ₂ Δ : ℝ),
    4 ≤ T → 0 < σ₁ → 0 < σ₂ → 0 < Δ →
    (if best₁ then m₁-m₂ = Δ else m₂-m₁ = Δ) →
    prefixNormalLaw μ X Y T m₁ m₂ σ₁ σ₂ →
    ∀ n : ℕ, 2 ≤ n → n ≤ T-2 →
      μ.real (fixedWrongOrder best₁ X Y T n) ≤
        Real.exp (-(T:ℝ)*Δ^2*rate σ₁ σ₂ ((n:ℝ)/(T:ℝ)))

theorem checkedFixedGaussianTail (μ : Measure Ω) : fixedGaussianTail μ := by
  intro best₁ X Y T m₁ m₂ σ₁ σ₂ Δ hT h₁ h₂ hΔ hgap hjoint n hlo hhi
  let v₁ := σ₁^2/(n:ℝ)
  let v₂ := σ₂^2/((T-n:ℕ):ℝ)
  let A : Ω → ℝ := fun ω => X n ω-m₁
  let B : Ω → ℝ := fun ω => Y (T-n) ω-m₂
  obtain ⟨ν₁,ν₂,hν₁,hν₂,hmgf₁,hmgf₂,hj⟩ := hjoint n hlo hhi
  haveI : IsProbabilityMeasure ν₁ := hν₁
  haveI : IsProbabilityMeasure ν₂ := hν₂
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn' : 0 < ((T-n:ℕ):ℝ) := by exact_mod_cast (show 0 < T-n by omega)
  have hv : 0 < v₁+v₂ := by dsimp [v₁,v₂]; positivity
  have hi : -Δ^2/(2*(v₁+v₂)) = -(T:ℝ)*Δ^2*rate σ₁ σ₂ ((n:ℝ)/(T:ℝ)) :=
    fixedRateIdentity h₁ h₂ hT hlo hhi
  cases best₁ with
  | false =>
    have hg : m₂-m₁ = Δ := hgap
    have hm₀ := productGaussianMGF μ ν₁ ν₂ A B v₁ v₂ 1 (-1) hmgf₁ hmgf₂ hj
    have hm : centeredGaussianMGF μ (v₁+v₂) (fun ω => A ω-B ω) := by
      convert hm₀ using 1 <;> norm_num [sub_eq_add_neg]
    have hset : fixedWrongOrder false X Y T n = {ω | Δ ≤ A ω-B ω} := by
      ext ω
      simp only [fixedWrongOrder,Set.mem_setOf_eq, Bool.false_eq_true, if_false]
      dsimp [A,B]
      constructor <;> intro h <;> linarith
    rw [hset,← hi]
    exact centeredGaussianChernoff μ (v₁+v₂) Δ _ hv hΔ hm
  | true =>
    have hg : m₁-m₂ = Δ := hgap
    have hm₀ := productGaussianMGF μ ν₁ ν₂ A B v₁ v₂ (-1) 1 hmgf₁ hmgf₂ hj
    have hm : centeredGaussianMGF μ (v₁+v₂) (fun ω => B ω-A ω) := by
      convert hm₀ using 1 <;> norm_num [sub_eq_add_neg,add_comm]
    have hset : fixedWrongOrder true X Y T n = {ω | Δ ≤ B ω-A ω} := by
      ext ω
      simp only [fixedWrongOrder,Set.mem_setOf_eq, if_true]
      dsimp [A,B]
      constructor <;> intro h <;> linarith
    rw [hset,← hi]
    exact centeredGaussianChernoff μ (v₁+v₂) Δ _ hv hΔ hm

end FrontierRL.Neyman.Gaussian
namespace FrontierRL.Neyman317.LocalRate

open Set Filter Real MeasureTheory Allocation Randomization ChiSquare
open FrontierRL.Neyman.Gaussian
open scoped BigOperators

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

-- A single pre-generated reward stream per arm supplies both ordinary statistics.
abbrev RewardStreams (Ω : Type*) := Fin 2 → ℕ → Ω → ℝ

def ordinaryMean (rewards : RewardStreams Ω) (i : Fin 2) (k : ℕ) (ω : Ω) : ℝ :=
  (∑ j ∈ Finset.range k, rewards i j ω)/(k:ℝ)

def ordinaryVariance (rewards : RewardStreams Ω) (ω : Ω) (i : Fin 2) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range k, (rewards i j ω)^2)/(k:ℝ) - (ordinaryMean rewards i k ω)^2

-- The initial two observations of each arm are included. All subsequent
-- counts come from the same realized sequence of assignment decisions.
def pullCounts (draw : ℕ → Ω → Fin 2) (ω : Ω) (i : Fin 2) (s : ℕ) : ℕ :=
  2 + ∑ j ∈ Finset.range s, if draw j ω = i then 1 else 0

theorem pullInitial (draw : ℕ → Ω → Fin 2) (ω : Ω) (i : Fin 2) :
    pullCounts draw ω i 0 = 2 := by simp [pullCounts]

theorem pullUpdate (draw : ℕ → Ω → Fin 2) (ω : Ω) (i : Fin 2) (s : ℕ) :
    pullCounts draw ω i (s+1) = pullCounts draw ω i s + if draw s ω = i then 1 else 0 := by
  simp only [pullCounts,Finset.sum_range_succ]
  omega

theorem pullMonotone (draw : ℕ → Ω → Fin 2) (ω : Ω) (i : Fin 2) :
    Monotone (pullCounts draw ω i) := by
  apply monotone_nat_of_le_succ
  intro s
  rw [pullUpdate]
  exact Nat.le_add_right _ _

theorem twoArmCases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have hi : i.val < 2 := i.isLt
  have h : i.val = 0 ∨ i.val = 1 := by omega
  rcases h with h | h
  · left; exact Fin.ext h
  · right; exact Fin.ext h

theorem pullTotal (draw : ℕ → Ω → Fin 2) (ω : Ω) (s : ℕ) :
    pullCounts draw ω 0 s + pullCounts draw ω 1 s = s+4 := by
  induction s with
  | zero => simp [pullInitial]
  | succ s ih =>
    rw [pullUpdate, pullUpdate]
    have hd := twoArmCases (draw s ω)
    rcases hd with hd | hd <;> simp [hd] <;> omega

theorem pullSize (draw : ℕ → Ω → Fin 2) (ω : Ω) (i : Fin 2) (T s : ℕ)
    (hT : 4 ≤ T) (hs : s ≤ T-4) : pullCounts draw ω i s ≤ T := by
  have h := pullTotal draw ω s
  rcases twoArmCases i with hi | hi
  · rw [hi]; omega
  · rw [hi]; omega

theorem terminalTotal (draw : ℕ → Ω → Fin 2) (ω : Ω) (T : ℕ) (hT : 4 ≤ T) :
    pullCounts draw ω 0 (T-4) + pullCounts draw ω 1 (T-4) = T := by
  rw [pullTotal]
  omega

-- The actual clipped randomized decision is specified at the level of the
-- conditional coin event identity, without assuming any concentration.
structure ConditionalDraws (μ : Measure Ω) (c : ℝ) (T : ℕ)
    (V : Ω → Variances) (H : ℕ → MeasurableSpace Ω) (draw : ℕ → Ω → Fin 2) : Prop where
  historyMono : Monotone H
  historySub : ∀ s, H s ≤ mΩ
  choiceMeasurable : ∀ s < T-4, Measurable[H (s+1)] (draw s)
  probabilityMeasurable : ∀ i s, s < T-4 → Measurable[H s] (drawProbability c (pullCounts draw) V i s)
  coinEvent : ∀ i s, s < T-4 → ∀ A : Set Ω, MeasurableSet[H s] A →
    (∫ ω in A, drawIndicator draw i s ω ∂μ) = ∫ ω in A, drawProbability c (pullCounts draw) V i s ω ∂μ

theorem conditionalDrawLaw (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) (T : ℕ)
    (V : Ω → Variances) (H : ℕ → MeasurableSpace Ω) (draw : ℕ → Ω → Fin 2)
    (hc : 0 < c) (hc1 : c ≤ 1) (h : ConditionalDraws μ c T V H draw) :
    RandomizedAllocation μ c T (pullCounts draw) V H draw :=
  randomizedAllocationFromEvents μ c T (pullCounts draw) V H draw hc hc1 h.historyMono h.historySub
    (pullInitial draw) (fun ω i s _ => pullUpdate draw ω i s) h.choiceMeasurable h.probabilityMeasurable h.coinEvent

-- All probability inputs are the primitive Gaussian prefix laws and the
-- actual conditional clipped draws, on the same underlying reward streams.
structure PrimitiveEvidence (μ : Measure Ω) (c : ℝ) (σ means : Fin 2 → ℝ) (Δ : ℝ)
    (T : ℕ) (rewards : RewardStreams Ω) (best₁ : Bool)
    (H : ℕ → MeasurableSpace Ω) (draw : ℕ → Ω → Fin 2) : Prop where
  assignment : ConditionalDraws μ c T (ordinaryVariance rewards) H draw
  varianceMGFs : VarianceMGFs μ (fun i => (σ i)^2) (ordinaryVariance rewards)
  normalLaw : prefixNormalLaw μ (ordinaryMean rewards 0) (ordinaryMean rewards 1) T
    (means 0) (means 1) (σ 0) (σ 1)
  gap : if best₁ then means 0-means 1 = Δ else means 1-means 0 = Δ

theorem primitiveCountTails (μ : Measure Ω) [IsProbabilityMeasure μ] (c ε : ℝ) (T : ℕ)
    (V : Ω → Variances) (H : ℕ → MeasurableSpace Ω) (draw : ℕ → Ω → Fin 2)
    (hc : 0 < c) (hc1 : c ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hT : 32 ≤ ε*(T:ℝ))
    (h : ConditionalDraws μ c T V H draw) :
    CountTailBounds μ c ε T (pullCounts draw) V :=
  checkedCountTailBounds μ c ε T (pullCounts draw) V H draw
    (conditionalDrawLaw μ c T V H draw hc hc1 h) hc hc1 hε hε1 hT

theorem primitiveEvidenceToEvidence (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℝ) (σ means : Fin 2 → ℝ) (Δ : ℝ) (T : ℕ) (rewards : RewardStreams Ω) (best₁ : Bool)
    (H : ℕ → MeasurableSpace Ω) (draw : ℕ → Ω → Fin 2)
    (hc : 0 < c) (hc1 : c ≤ 1) (hσ : ∀ i, 0 < σ i)
    (hvar : ∀ i, c ≤ (σ i)^2 ∧ (σ i)^2 ≤ 1/c) (hΔ : 0 < Δ) (hT : 4 ≤ T)
    (h : PrimitiveEvidence μ c σ means Δ T rewards best₁ H draw) :
    Evidence μ c σ Δ T (pullCounts draw) (ordinaryVariance rewards) best₁
      (ordinaryMean rewards 0) (ordinaryMean rewards 1) := by
  refine ⟨fun ω i s t hst => pullMonotone draw ω i hst,
    fun ω i s hs => pullSize draw ω i T s hT hs,
    fun ω => terminalTotal draw ω T hT,
    fun ω i => (pullInitial draw ω i).ge, ?_, ?_, ?_⟩
  · intro ε hε hε1 hb
    exact primitiveCountTails μ c ε T _ H draw hc hc1 hε hε1 hb h.assignment
  · intro ε hε hε1
    exact checkedPrefixVarianceTailBounds μ c ε _ _ hc hc1 hε hε1 hvar h.varianceMGFs
  · exact checkedFixedGaussianTail μ best₁ _ _ T (means 0) (means 1) (σ 0) (σ 1) Δ
      hT (hσ 0) (hσ 1) hΔ h.gap h.normalLaw

def primitiveBoundAt (c : ℝ) (σ : Fin 2 → ℝ) (Δ r : ℝ) (T : ℕ) : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (rewards : RewardStreams S) (means : Fin 2 → ℝ) (best₁ : Bool)
    (H : ℕ → MeasurableSpace S) (draw : ℕ → S → Fin 2),
    PrimitiveEvidence μ c σ means Δ T rewards best₁ H draw →
    μ.real (adaptiveWrongOrder best₁ (ordinaryMean rewards 0) (ordinaryMean rewards 1) T
      (fun ω => pullCounts draw ω 0 (T-4))) ≤ Real.exp (-(T:ℝ)*Δ^2*r)

def primitiveLocalExponent (c : ℝ) (σ : Fin 2 → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r < oracle σ → ∃ δ : ℝ, 0 < δ ∧
    ∀ Δ : ℝ, 0 < Δ → Δ < δ → ∀ᶠ T : ℕ in atTop, primitiveBoundAt c σ Δ r T

theorem checkedPrimitiveLocalExponent (c : ℝ) (σ : Fin 2 → ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hσ : ∀ i, 0 < σ i) (hvar : ∀ i, c ≤ (σ i)^2 ∧ (σ i)^2 ≤ 1/c) :
    primitiveLocalExponent c σ := by
  intro r hr hrmax
  obtain ⟨δ,hδ,h⟩ := checkedLocalExponent c σ hc hc1 hσ hvar r hr hrmax
  refine ⟨δ,hδ,?_⟩
  intro Δ hΔ hΔδ
  filter_upwards [h Δ hΔ hΔδ, eventually_ge_atTop 4] with T hOld hT
  intro S _ μ _ rewards means best₁ H draw model
  exact hOld S μ (pullCounts draw) (ordinaryVariance rewards) best₁ (ordinaryMean rewards 0)
    (ordinaryMean rewards 1)
    (primitiveEvidenceToEvidence μ c σ means Δ T rewards best₁ H draw hc hc1 hσ hvar hΔ hT model)

end
end FrontierRL.Neyman317.LocalRate
namespace FrontierRL.Neyman317.LocalRate

open Set Filter MeasureTheory
open FrontierRL.Neyman.Gaussian

noncomputable section

variable {Ω : Type*}

-- The two actual accumulated counts are used, and either label can be
-- specified as the deterministic recommendation when the ordinary means tie.
def empiricalRecommendation (rewards : RewardStreams Ω) (draw : ℕ → Ω → Fin 2)
    (T : ℕ) (tie : Bool) (ω : Ω) : Bool :=
  let x := ordinaryMean rewards 0 (pullCounts draw ω 0 (T-4)) ω
  let y := ordinaryMean rewards 1 (pullCounts draw ω 1 (T-4)) ω
  if y < x then true else if x < y then false else tie

def recommendationError (rewards : RewardStreams Ω) (draw : ℕ → Ω → Fin 2)
    (T : ℕ) (best₁ tie : Bool) : Set Ω :=
  {ω | empiricalRecommendation rewards draw T tie ω ≠ best₁}

theorem actualErrorSubset (rewards : RewardStreams Ω) (draw : ℕ → Ω → Fin 2)
    (T : ℕ) (best₁ tie : Bool) (hT : 4 ≤ T) :
    recommendationError rewards draw T best₁ tie ⊆
      adaptiveWrongOrder best₁ (ordinaryMean rewards 0) (ordinaryMean rewards 1) T
        (fun ω => pullCounts draw ω 0 (T-4)) := by
  intro ω hw
  have ht := terminalTotal draw ω T hT
  have heq : pullCounts draw ω 1 (T-4) = T-pullCounts draw ω 0 (T-4) := by omega
  have hw' : empiricalRecommendation rewards draw T tie ω ≠ best₁ := hw
  cases best₁ with
  | false =>
    change ordinaryMean rewards 1 (T-pullCounts draw ω 0 (T-4)) ω ≤ ordinaryMean rewards 0 (pullCounts draw ω 0 (T-4)) ω
    by_contra hn
    have hlt := lt_of_not_ge hn
    simp [empiricalRecommendation,heq,hlt,not_lt_of_ge hlt.le] at hw'
  | true =>
    change ordinaryMean rewards 0 (pullCounts draw ω 0 (T-4)) ω ≤ ordinaryMean rewards 1 (T-pullCounts draw ω 0 (T-4)) ω
    by_contra hn
    have hlt := lt_of_not_ge hn
    simp [empiricalRecommendation,heq,hlt] at hw'

def recommendationBoundAt (c : ℝ) (σ : Fin 2 → ℝ) (Δ r : ℝ) (T : ℕ) : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (rewards : RewardStreams S) (means : Fin 2 → ℝ) (best₁ tie : Bool)
    (H : ℕ → MeasurableSpace S) (draw : ℕ → S → Fin 2),
    PrimitiveEvidence μ c σ means Δ T rewards best₁ H draw →
    μ.real (recommendationError rewards draw T best₁ tie) ≤ Real.exp (-(T:ℝ)*Δ^2*r)

def recommendationLocalExponent (c : ℝ) (σ : Fin 2 → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r < oracle σ → ∃ δ : ℝ, 0 < δ ∧
    ∀ Δ : ℝ, 0 < Δ → Δ < δ → ∀ᶠ T : ℕ in atTop, recommendationBoundAt c σ Δ r T

theorem checkedRecommendationLocalExponent (c : ℝ) (σ : Fin 2 → ℝ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hσ : ∀ i, 0 < σ i)
    (hvar : ∀ i, c ≤ (σ i)^2 ∧ (σ i)^2 ≤ 1/c) :
    recommendationLocalExponent c σ := by
  intro r hr hrmax
  obtain ⟨δ,hδ,h⟩ := checkedPrimitiveLocalExponent c σ hc hc1 hσ hvar r hr hrmax
  refine ⟨δ,hδ,?_⟩
  intro Δ hΔ hΔδ
  filter_upwards [h Δ hΔ hΔδ, eventually_ge_atTop 4] with T hOld hT
  intro S _ μ _ rewards means best₁ tie H draw model
  exact (measureReal_mono (actualErrorSubset rewards draw T best₁ tie hT)).trans
    (hOld S μ rewards means best₁ H draw model)

end
end FrontierRL.Neyman317.LocalRate
namespace FrontierRL.Neyman317.Certificate

open MeasureTheory Filter LocalRate Allocation Randomization ChiSquare
open FrontierRL.Neyman.Gaussian

def actualCountPath : Prop :=
  ∀ (S : Type) (draw : ℕ → S → Fin 2),
    (∀ ω i, pullCounts draw ω i 0 = 2) ∧
    (∀ ω i s, pullCounts draw ω i (s+1) = pullCounts draw ω i s + if draw s ω = i then 1 else 0) ∧
    (∀ ω i, Monotone (pullCounts draw ω i)) ∧
    (∀ ω s, pullCounts draw ω 0 s + pullCounts draw ω 1 s = s+4)

theorem checkedActualCountPath : actualCountPath := by
  intro S draw
  exact ⟨pullInitial draw,pullUpdate draw,pullMonotone draw,pullTotal draw⟩

def countTails : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (c ε : ℝ) (T : ℕ) (V : S → Variances) (H : ℕ → MeasurableSpace S) (draw : ℕ → S → Fin 2),
    0 < c → c ≤ 1 → 0 < ε → ε ≤ 1 → 32 ≤ ε*(T:ℝ) →
    ConditionalDraws μ c T V H draw → CountTailBounds μ c ε T (pullCounts draw) V

theorem checkedCountTails : countTails := by
  intro S _ μ _ c ε T V H draw
  exact primitiveCountTails μ c ε T V H draw

def varianceTails : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (c ε : ℝ) (truth : Fin 2 → ℝ) (V : S → Variances),
    0 < c → c ≤ 1 → 0 < ε → ε ≤ 1 → (∀ i, c ≤ truth i ∧ truth i ≤ 1/c) →
    VarianceMGFs μ truth V → PrefixVarianceTailBounds μ c ε (prefixRate c ε) truth V

theorem checkedVarianceTails : varianceTails := by
  intro S _ μ _ c ε truth V
  exact checkedPrefixVarianceTailBounds μ c ε truth V

def gaussianTails : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure S), fixedGaussianTail μ

theorem checkedGaussianTails : gaussianTails := by
  intro S _ μ
  exact checkedFixedGaussianTail μ

def actualAllocationConcentration : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (c ε : ℝ) (T : ℕ) (σ : Fin 2 → ℝ) (rewards : RewardStreams S)
    (H : ℕ → MeasurableSpace S) (draw : ℕ → S → Fin 2),
    0 < c → c ≤ 1 → 0 < ε → ε ≤ 1 → 32 ≤ ε*(T:ℝ) →
    (∀ i, 0 < σ i) → (∀ i, c ≤ (σ i)^2 ∧ (σ i)^2 ≤ 1/c) →
    ConditionalDraws μ c T (ordinaryVariance rewards) H draw →
    VarianceMGFs μ (fun i => (σ i)^2) (ordinaryVariance rewards) →
    μ.real {ω | ε < |(pullCounts draw ω 0 (T-4):ℝ)/(T:ℝ)-target (σ 0) (σ 1)|} ≤
      (6+4*(T:ℝ))*Real.exp (-allocationRate c ε (prefixRate c ε)*(T:ℝ))

theorem checkedActualAllocationConcentration : actualAllocationConcentration := by
  intro S _ μ _ c ε T σ rewards H draw hc hc1 hε hε1 hb hσ hvar hDraw hMGF
  have hT32 : (32:ℝ) ≤ T := hb.trans (by simpa using mul_le_mul_of_nonneg_right hε1 (Nat.cast_nonneg T : (0:ℝ) ≤ T))
  have hTnat : 32 ≤ T := by exact_mod_cast hT32
  have hT : 4 ≤ T := by omega
  have h := checkedAllocationFractionConcentration μ c ε (prefixRate c ε) T (pullCounts draw)
    (ordinaryVariance rewards) (fun i => (σ i)^2) hc hc1 hε hε1
    (checkedPrefixRatePos c ε hc hε) hb hvar
    (fun ω i _ _ hst => pullMonotone draw ω i hst)
    (fun ω i s hs => pullSize draw ω i T s hT hs)
    (fun ω => terminalTotal draw ω T hT)
    (primitiveCountTails μ c ε T _ H draw hc hc1 hε hε1 hb hDraw)
    (checkedPrefixVarianceTailBounds μ c ε _ _ hc hc1 hε hε1 hvar hMGF)
  simpa only [trueFractionStd σ (fun i => (hσ i).le),target] using h

def primitiveReduction : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (c : ℝ) (σ means : Fin 2 → ℝ) (Δ : ℝ) (T : ℕ) (rewards : RewardStreams S) (best₁ : Bool)
    (H : ℕ → MeasurableSpace S) (draw : ℕ → S → Fin 2),
    0 < c → c ≤ 1 → (∀ i, 0 < σ i) → (∀ i, c ≤ (σ i)^2 ∧ (σ i)^2 ≤ 1/c) →
    0 < Δ → 4 ≤ T → PrimitiveEvidence μ c σ means Δ T rewards best₁ H draw →
    Evidence μ c σ Δ T (pullCounts draw) (ordinaryVariance rewards) best₁
      (ordinaryMean rewards 0) (ordinaryMean rewards 1)

theorem checkedPrimitiveReduction : primitiveReduction := by
  intro S _ μ _ c σ means Δ T rewards best₁ H draw
  exact primitiveEvidenceToEvidence μ c σ means Δ T rewards best₁ H draw

def localOptimalRate : Prop :=
  ∀ (c : ℝ) (σ : Fin 2 → ℝ), 0 < c → c ≤ 1 →
    (∀ i, 0 < σ i) → (∀ i, c ≤ (σ i)^2 ∧ (σ i)^2 ≤ 1/c) →
    primitiveLocalExponent c σ

theorem checkedLocalOptimalRate : localOptimalRate := by
  intro c σ
  exact checkedPrimitiveLocalExponent c σ

def localOptimalRecommendationRate : Prop :=
  ∀ (c : ℝ) (σ : Fin 2 → ℝ), 0 < c → c ≤ 1 →
    (∀ i, 0 < σ i) → (∀ i, c ≤ (σ i)^2 ∧ (σ i)^2 ≤ 1/c) →
    recommendationLocalExponent c σ

theorem checkedLocalOptimalRecommendationRate : localOptimalRecommendationRate := by
  intro c σ
  exact checkedRecommendationLocalExponent c σ

end FrontierRL.Neyman317.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Neyman317.Certificate.actualCountPath := FrontierRL.Neyman317.Certificate.checkedActualCountPath
#print axioms FrontierRL.Neyman317.Certificate.checkedActualCountPath
example : FrontierRL.Neyman317.Certificate.countTails := FrontierRL.Neyman317.Certificate.checkedCountTails
#print axioms FrontierRL.Neyman317.Certificate.checkedCountTails
example : FrontierRL.Neyman317.Certificate.varianceTails := FrontierRL.Neyman317.Certificate.checkedVarianceTails
#print axioms FrontierRL.Neyman317.Certificate.checkedVarianceTails
example : FrontierRL.Neyman317.Certificate.gaussianTails := FrontierRL.Neyman317.Certificate.checkedGaussianTails
#print axioms FrontierRL.Neyman317.Certificate.checkedGaussianTails
example : FrontierRL.Neyman317.Certificate.actualAllocationConcentration := FrontierRL.Neyman317.Certificate.checkedActualAllocationConcentration
#print axioms FrontierRL.Neyman317.Certificate.checkedActualAllocationConcentration
example : FrontierRL.Neyman317.Certificate.primitiveReduction := FrontierRL.Neyman317.Certificate.checkedPrimitiveReduction
#print axioms FrontierRL.Neyman317.Certificate.checkedPrimitiveReduction
example : FrontierRL.Neyman317.Certificate.localOptimalRate := FrontierRL.Neyman317.Certificate.checkedLocalOptimalRate
#print axioms FrontierRL.Neyman317.Certificate.checkedLocalOptimalRate
example : FrontierRL.Neyman317.Certificate.localOptimalRecommendationRate := FrontierRL.Neyman317.Certificate.checkedLocalOptimalRecommendationRate
#print axioms FrontierRL.Neyman317.Certificate.checkedLocalOptimalRecommendationRate

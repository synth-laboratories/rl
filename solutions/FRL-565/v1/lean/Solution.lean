import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false

namespace FrontierRL.EpisodeSlowLoss565
noncomputable section
-- ============================================================================
-- Stage 1: Elementary Analytic, Combinatorial, and Bernstein Inequalities
-- ============================================================================

-- Helper: square root subadditivity
lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  rw [← Real.sqrt_sq h1]
  apply Real.sqrt_le_sqrt
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

-- Helper: finite-sum Cauchy-Schwarz in square-root form
lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, f i * g i ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have h1 : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (f i)
  have h2 : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (g i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hrhs : 0 ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by positivity
  have hsq : (∑ i ∈ s, f i * g i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    exact hcs
  exact le_of_sq_le_sq hsq hrhs

-- Helper: weighted Jensen for sqrt on finite sums
lemma weighted_sum_sqrt_le {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hwsum : ∑ i ∈ s, w i = 1) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, w i * Real.sqrt (f i) ≤ Real.sqrt (∑ i ∈ s, w i * f i) := by
  have hrew : ∑ i ∈ s, w i * Real.sqrt (f i) =
      ∑ i ∈ s, Real.sqrt (w i) * Real.sqrt (w i * f i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.sqrt_mul (hw i hi), ← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  rw [hrew]
  calc
    ∑ i ∈ s, Real.sqrt (w i) * Real.sqrt (w i * f i)
        ≤ Real.sqrt (∑ i ∈ s, Real.sqrt (w i) ^ 2) *
          Real.sqrt (∑ i ∈ s, Real.sqrt (w i * f i) ^ 2) :=
      sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i * f i))
    _ = Real.sqrt (∑ i ∈ s, w i) * Real.sqrt (∑ i ∈ s, w i * f i) := by
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
      · congr 1
        exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (hw i hi) (hf i hi))
    _ = Real.sqrt (∑ i ∈ s, w i * f i) := by
      rw [hwsum, Real.sqrt_one, one_mul]

-- ============================================================================
-- Lemma 1(1): KL >= Triangular Discrimination and Jensen for phi(x) = x log x
-- ============================================================================

private def klTriFn (r : ℝ) : ℝ :=
  r * Real.log r - (r - 1) - (r - 1) ^ 2 / (2 * (r + 1))

private def klTriDeriv (r : ℝ) : ℝ :=
  Real.log r - (r - 1) * (r + 3) / (2 * (r + 1) ^ 2)

private lemma hasDerivAt_klTriFn {r : ℝ} (hr : 0 < r) :
    HasDerivAt klTriFn (klTriDeriv r) r := by
  unfold klTriFn klTriDeriv
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hr1 : r + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x => x * Real.log x) (1 * Real.log r + r * r⁻¹) r :=
    (hasDerivAt_id r).mul (Real.hasDerivAt_log hr0)
  have h2 : HasDerivAt (fun x => x - 1) 1 r := (hasDerivAt_id r).sub_const 1
  have hnum : HasDerivAt (fun x => (x - 1) ^ 2) (2 * (r - 1) ^ 1 * 1) r := by
    simpa using ((hasDerivAt_id r).sub_const 1).pow 2
  have hden : HasDerivAt (fun x => 2 * (x + 1)) (2 * 1) r := by
    simpa using ((hasDerivAt_id r).add_const 1).const_mul 2
  have h3 : HasDerivAt (fun x => (x - 1) ^ 2 / (2 * (x + 1)))
      ((2 * (r - 1) ^ 1 * 1 * (2 * (r + 1)) - (r - 1) ^ 2 * (2 * 1)) / (2 * (r + 1)) ^ 2) r :=
    hnum.div hden (by positivity)
  have htot := (h1.sub h2).sub h3
  convert htot using 1
  field_simp [hr0, hr1]
  ring

private lemma hasDerivAt_klTriDeriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt klTriDeriv (1 / r - 4 / (r + 1) ^ 3) r := by
  unfold klTriDeriv
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hr1 : r + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr0
  have hnum : HasDerivAt (fun x => (x - 1) * (x + 3)) (1 * (r + 3) + (r - 1) * 1) r :=
    ((hasDerivAt_id r).sub_const 1).mul ((hasDerivAt_id r).add_const 3)
  have hden : HasDerivAt (fun x => 2 * (x + 1) ^ 2) (2 * (2 * (r + 1) ^ 1 * 1)) r := by
    simpa using (((hasDerivAt_id r).add_const 1).pow 2).const_mul 2
  have h2 : HasDerivAt (fun x => (x - 1) * (x + 3) / (2 * (x + 1) ^ 2))
      (((1 * (r + 3) + (r - 1) * 1) * (2 * (r + 1) ^ 2) -
        (r - 1) * (r + 3) * (2 * (2 * (r + 1) ^ 1 * 1))) / (2 * (r + 1) ^ 2) ^ 2) r :=
    hnum.div hden (by positivity)
  have htot := h1.sub h2
  convert htot using 1
  field_simp [hr0, hr1]
  ring

private lemma klTriDeriv_second_nonneg {r : ℝ} (hr : 0 < r) :
    0 ≤ 1 / r - 4 / (r + 1) ^ 3 := by
  have hr1 : 0 < r + 1 := by linarith
  have hnum : 0 ≤ (r + 1) ^ 3 - 4 * r := by
    nlinarith [sq_nonneg (r - 1 / 2), sq_nonneg r]
  have hEq : 1 / r - 4 / (r + 1) ^ 3 = ((r + 1) ^ 3 - 4 * r) / (r * (r + 1) ^ 3) := by
    field_simp
  rw [hEq]
  positivity

private lemma klTriFn_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ klTriFn r := by
  have hmono_d : MonotoneOn klTriDeriv (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro x hx
      exact (hasDerivAt_klTriDeriv hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hasDerivAt_klTriDeriv hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hasDerivAt_klTriDeriv hx).deriv]
      exact klTriDeriv_second_nonneg hx
  have hd1 : klTriDeriv 1 = 0 := by
    unfold klTriDeriv
    simp
  have hg1 : klTriFn 1 = 0 := by
    unfold klTriFn
    simp
  rcases le_total r 1 with hr1 | hr1
  · have hanti : AntitoneOn klTriFn (Set.Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      · intro x hx
        exact (hasDerivAt_klTriFn hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hasDerivAt_klTriFn hx.1).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hasDerivAt_klTriFn hx.1).deriv]
        have hle := hmono_d hx.1 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (le_of_lt hx.2)
        linarith
    have hle := hanti ⟨hr, hr1⟩ ⟨by norm_num, le_rfl⟩ hr1
    linarith
  · have hmono : MonotoneOn klTriFn (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · intro x hx
        exact (hasDerivAt_klTriFn (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hasDerivAt_klTriFn (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hasDerivAt_klTriFn (lt_trans zero_lt_one hx)).deriv]
        have hx1 : 1 < x := hx
        have hle := hmono_d (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
          (lt_trans zero_lt_one hx1) (le_of_lt hx1)
        linarith
    have hle := hmono Set.left_mem_Ici hr1 hr1
    linarith

lemma kl_ge_tri_disc {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x - y) ^ 2 / (2 * (x + y)) ≤
      x * Real.log x - y * Real.log y - (1 + Real.log y) * (x - y) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp only [zero_mul, zero_sub, zero_add]
    have hEq : (-y) ^ 2 / (2 * y) = y / 2 := by
      field_simp [ne_of_gt hy]
    rw [hEq]
    linarith
  · have hr : 0 < x / y := div_pos hxpos hy
    have hkl := klTriFn_nonneg hr
    have hmul : 0 ≤ y * klTriFn (x / y) := mul_nonneg (le_of_lt hy) hkl
    have hEq : y * klTriFn (x / y) =
        (x * Real.log x - y * Real.log y - (1 + Real.log y) * (x - y)) -
        (x - y) ^ 2 / (2 * (x + y)) := by
      unfold klTriFn
      rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hy)]
      have hy0 : y ≠ 0 := ne_of_gt hy
      have hxy : x + y ≠ 0 := by linarith
      have hr1 : x / y + 1 ≠ 0 := by positivity
      field_simp [hy0, hxy, hr1]
      ring
    linarith

lemma phi_jensen {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hwsum : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, w i * x i) * Real.log (∑ i ∈ s, w i * x i) ≤
      ∑ i ∈ s, w i * (x i * Real.log (x i)) := by
  set μ := ∑ i ∈ s, w i * x i
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hx i hi)
  rcases eq_or_lt_of_le hμ with hμ0 | hμpos
  · have hzero : ∀ i ∈ s, w i * (x i * Real.log (x i)) = 0 := by
      intro i hi
      have hwi_xi : w i * x i = 0 := by
        have hsum0 : ∑ j ∈ s, w j * x j = 0 := hμ0.symm
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj => mul_nonneg (hw j hj) (hx j hj))).mp hsum0 i hi
      rcases mul_eq_zero.mp hwi_xi with hwi | hxi
      · simp [hwi]
      · simp [hxi]
    rw [← hμ0, zero_mul, Finset.sum_eq_zero hzero]
  · have hstep : ∀ i ∈ s,
        w i * (μ * Real.log μ + (1 + Real.log μ) * (x i - μ)) ≤
          w i * (x i * Real.log (x i)) := by
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      have htri := kl_ge_tri_disc (hx i hi) hμpos
      have hnonneg : 0 ≤ (x i - μ) ^ 2 / (2 * (x i + μ)) := by
        have : 0 < x i + μ := by linarith [hx i hi]
        positivity
      linarith
    calc
      μ * Real.log μ =
          ∑ i ∈ s, w i * (μ * Real.log μ + (1 + Real.log μ) * (x i - μ)) := by
        have h1 : ∑ i ∈ s, w i * (μ * Real.log μ + (1 + Real.log μ) * (x i - μ)) =
            (∑ i ∈ s, w i) * (μ * Real.log μ) +
            (1 + Real.log μ) * ((∑ i ∈ s, w i * x i) - (∑ i ∈ s, w i) * μ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
          have h2 : ∑ i ∈ s, w i * ((1 + Real.log μ) * (x i - μ)) =
              (1 + Real.log μ) * ∑ i ∈ s, (w i * x i - w i * μ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          rw [h2, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [h1, hwsum]
        simp [μ]
      _ ≤ ∑ i ∈ s, w i * (x i * Real.log (x i)) := Finset.sum_le_sum hstep

-- ============================================================================
-- Lemma 1(2): Log-barrier quadratic bound and coordinatewise OMD bound
-- ============================================================================

private def logQuadFn (z : ℝ) : ℝ := z ^ 2 - z + Real.log (1 + z)

private lemma hasDerivAt_logQuadFn {z : ℝ} (hz : -1 < z) :
    HasDerivAt logQuadFn (z * (2 * z + 1) / (1 + z)) z := by
  unfold logQuadFn
  have h1z : 1 + z ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t => t ^ 2 - t) (2 * z ^ 1 - 1) z := by
    simpa using ((hasDerivAt_id z).pow 2).sub (hasDerivAt_id z)
  have h2 : HasDerivAt (fun t => Real.log (1 + t)) ((1 + z)⁻¹ * 1) z := by
    simpa using ((hasDerivAt_id z).const_add 1).log h1z
  convert h1.add h2 using 1
  field_simp [h1z]
  ring

lemma sub_log_one_add_le_sq {z : ℝ} (hz : -(1 / 2 : ℝ) ≤ z) :
    z - Real.log (1 + z) ≤ z ^ 2 := by
  have h0 : logQuadFn 0 = 0 := by
    unfold logQuadFn
    simp
  suffices h : 0 ≤ logQuadFn z by
    unfold logQuadFn at h
    linarith
  rcases le_total z 0 with hz0 | hz0
  · have hanti : AntitoneOn logQuadFn (Set.Icc (-(1 / 2 : ℝ)) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro x hx
        exact (hasDerivAt_logQuadFn (by linarith [hx.1])).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hasDerivAt_logQuadFn (by linarith [hx.1])).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hasDerivAt_logQuadFn (by linarith [hx.1])).deriv]
        have hnum : x * (2 * x + 1) ≤ 0 := by nlinarith [hx.1, hx.2]
        have hden : 0 < 1 + x := by linarith [hx.1]
        exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)
    have hle := hanti ⟨hz, hz0⟩ ⟨by norm_num, le_rfl⟩ hz0
    linarith
  · have hmono : MonotoneOn logQuadFn (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro x hx
        exact (hasDerivAt_logQuadFn (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hasDerivAt_logQuadFn (by linarith [Set.mem_Ioi.mp hx])).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hxpos : 0 < x := hx
        rw [(hasDerivAt_logQuadFn (by linarith)).deriv]
        have hnum : 0 ≤ x * (2 * x + 1) := by nlinarith
        have hden : 0 < 1 + x := by linarith
        exact div_nonneg hnum (le_of_lt hden)
    have hle := hmono Set.left_mem_Ici hz0 hz0
    linarith

lemma log_barrier_max_bound {x y η g : ℝ} (hx : 0 < x) (hy : 0 < y) (hη : 0 < η)
    (hz : |η * x * g| ≤ 1 / 2) :
    g * (x - y) - (1 / η) * (y / x - 1 - Real.log (y / x)) ≤ η * x ^ 2 * g ^ 2 := by
  set z := η * x * g
  have hz_lo : -(1 / 2 : ℝ) ≤ z := (abs_le.mp hz).1
  have h1z : 0 < 1 + z := by linarith
  have ht : 0 < (1 + z) * (y / x) := by positivity
  have hlog := Real.log_le_sub_one_of_pos ht
  rw [Real.log_mul (ne_of_gt h1z) (ne_of_gt (div_pos hy hx))] at hlog
  have hquad := sub_log_one_add_le_sq hz_lo
  have hcore : z * (1 - y / x) - (y / x - 1 - Real.log (y / x)) ≤ z ^ 2 := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hcore (le_of_lt hη)
  have hL : (z * (1 - y / x) - (y / x - 1 - Real.log (y / x))) / η =
      g * (x - y) - (1 / η) * (y / x - 1 - Real.log (y / x)) := by
    simp only [z]
    field_simp [ne_of_gt hx, ne_of_gt hη]
  have hR : z ^ 2 / η = η * x ^ 2 * g ^ 2 := by
    simp only [z]
    field_simp [ne_of_gt hη]
  linarith

-- Strict midpoint convexity of -log on (0, infty)
lemma neg_log_strict_midpoint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    -Real.log ((a + b) / 2) < (-Real.log a + -Real.log b) / 2 := by
  have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  have hlt : a * b < ((a + b) / 2) ^ 2 := by nlinarith
  have hlog : Real.log (a * b) < Real.log (((a + b) / 2) ^ 2) :=
    Real.log_lt_log (mul_pos ha hb) hlt
  rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hb), Real.log_pow] at hlog
  push_cast at hlog
  linarith

-- ============================================================================
-- Lemma 1(3): Linearized quadratic ratio
-- ============================================================================

lemma sq_div_le_linearized {x u a b : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) (hu : 0 < u)
    (hb : 0 ≤ b) (hsum : x ≤ a + b) :
    x ^ 2 / u ≤ (4 / 3) * (a ^ 2 / u) + (4 / 3) * b := by
  have h1 : x ^ 2 ≤ a * x + b * x := by nlinarith
  have h2 : a * x ≤ a ^ 2 + x ^ 2 / 4 := by nlinarith [sq_nonneg (a - x / 2)]
  have h3 : b * x ≤ b * u := mul_le_mul_of_nonneg_left hxu hb
  have h4 : (3 / 4) * x ^ 2 ≤ a ^ 2 + b * u := by linarith
  have h5 : (3 / 4) * (x ^ 2 / u) ≤ a ^ 2 / u + b := by
    have hdiv := div_le_div_of_nonneg_right h4 (le_of_lt hu)
    have hEq1 : (3 / 4 * x ^ 2) / u = (3 / 4) * (x ^ 2 / u) := by ring
    have hEq2 : (a ^ 2 + b * u) / u = a ^ 2 / u + b := by
      field_simp [ne_of_gt hu]
    linarith
  linarith

-- ============================================================================
-- Lemma 1(4): Entropy-ratio bound
-- ============================================================================

private lemma hasDerivAt_neg_mul_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => -(t * Real.log t)) (-Real.log x - 1) x := by
  have h1 : HasDerivAt (fun t => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hx))
  convert h1.neg using 1
  field_simp [ne_of_gt hx]
  ring

lemma neg_mul_log_le {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (hxu : x ≤ u) :
    -(x * Real.log x) ≤ u * max 1 (Real.log (1 / u)) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp only [zero_mul, neg_zero]
    have hmax : (1 : ℝ) ≤ max 1 (Real.log (1 / u)) := le_max_left _ _
    nlinarith
  · rcases le_total u (Real.exp (-1)) with hue | hue
    · have hmono : MonotoneOn (fun t => -(t * Real.log t)) (Set.Ioc 0 (Real.exp (-1))) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.exp (-1)))
        · intro t ht
          exact (hasDerivAt_neg_mul_log ht.1).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          exact (hasDerivAt_neg_mul_log ht.1).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          rw [(hasDerivAt_neg_mul_log ht.1).deriv]
          have hlog : Real.log t ≤ -1 := by
            calc Real.log t ≤ Real.log (Real.exp (-1)) :=
                  Real.log_le_log ht.1 (le_of_lt ht.2)
              _ = -1 := Real.log_exp (-1)
          linarith
      have hle := hmono ⟨hxpos, le_trans hxu hue⟩ ⟨hu, hue⟩ hxu
      have huEq : -(u * Real.log u) = u * Real.log (1 / u) := by
        rw [one_div, Real.log_inv]
        ring
      have hmax : Real.log (1 / u) ≤ max 1 (Real.log (1 / u)) := le_max_right _ _
      nlinarith
    · have hpos : 0 < (x * Real.exp 1)⁻¹ := by positivity
      have hlog := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_inv, Real.log_mul (ne_of_gt hxpos) (ne_of_gt (Real.exp_pos 1)),
        Real.log_exp] at hlog
      have h1 : -Real.log x ≤ (x * Real.exp 1)⁻¹ := by linarith
      have h2 : -(x * Real.log x) ≤ Real.exp (-1) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hxpos)
        have hR : x * (x * Real.exp 1)⁻¹ = Real.exp (-1) := by
          rw [Real.exp_neg]
          field_simp [ne_of_gt hxpos, ne_of_gt (Real.exp_pos 1)]
        linarith
      have hmax : (1 : ℝ) ≤ max 1 (Real.log (1 / u)) := le_max_left _ _
      nlinarith

-- ============================================================================
-- Lemma 1(5): Adjacent-layer sums
-- ============================================================================

lemma sum_adj_mul_le {H : ℕ} (f : Fin H → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑ k : Fin H, if h : k.val + 1 < H then f k * f ⟨k.val + 1, h⟩ else 0) ≤
      (∑ k : Fin H, f k) ^ 2 / 4 := by
  set E := ∑ k ∈ Finset.univ.filter (fun k : Fin H => Even k.val), f k
  set O := ∑ k ∈ Finset.univ.filter (fun k : Fin H => ¬ Even k.val), f k
  have hEO : E + O = ∑ k : Fin H, f k := by
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin H => Even k.val) f
  have hsplit : (∑ k : Fin H, if h : k.val + 1 < H then f k * f ⟨k.val + 1, h⟩ else 0) ≤ E * O := by
    have hE_split :
        (∑ k ∈ Finset.univ.filter (fun k : Fin H => Even k.val),
          if h : k.val + 1 < H then f k * f ⟨k.val + 1, h⟩ else 0) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin H => ¬ Even k.val),
          if h : k.val + 1 < H then f k * f ⟨k.val + 1, h⟩ else 0) =
        ∑ k : Fin H, if h : k.val + 1 < H then f k * f ⟨k.val + 1, h⟩ else 0 :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin H => Even k.val) _
    rw [← hE_split]
    have hEO_expand : E * O =
        ∑ p ∈ (Finset.univ.filter (fun k : Fin H => Even k.val)) ×ˢ
              (Finset.univ.filter (fun k : Fin H => ¬ Even k.val)), f p.1 * f p.2 := by
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    rw [hEO_expand]
    set S_even := Finset.univ.filter (fun k : Fin H => Even k.val)
    set S_odd := Finset.univ.filter (fun k : Fin H => ¬ Even k.val)
    set A1 : Finset (Fin H × Fin H) :=
      (S_even.filter (fun k => k.val + 1 < H)).image
        (fun k => (k, if h : k.val + 1 < H then ⟨k.val + 1, h⟩ else k))
    set A2 : Finset (Fin H × Fin H) :=
      (S_odd.filter (fun k => k.val + 1 < H)).image
        (fun k => (if h : k.val + 1 < H then ⟨k.val + 1, h⟩ else k, k))
    have hA1_sub : A1 ⊆ S_even ×ˢ S_odd := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      rcases Finset.mem_filter.mp hk with ⟨hkE, hklt⟩
      simp only [dif_pos hklt, Finset.mem_product]
      refine ⟨hkE, ?_⟩
      simp only [S_odd, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hodd
      have := (Nat.even_add_one).mp hodd
      exact this (Finset.mem_filter.mp hkE).2
    have hA2_sub : A2 ⊆ S_even ×ˢ S_odd := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      rcases Finset.mem_filter.mp hk with ⟨hkO, hklt⟩
      simp only [dif_pos hklt, Finset.mem_product]
      refine ⟨?_, hkO⟩
      simp only [S_even, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Nat.even_add_one).mpr (Finset.mem_filter.mp hkO).2
    have hdisj : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨k1, hk1, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨k2, hk2, heq⟩
      have hlt1 : k1.val + 1 < H := (Finset.mem_filter.mp hk1).2
      have hlt2 : k2.val + 1 < H := (Finset.mem_filter.mp hk2).2
      simp only [dif_pos hlt1, dif_pos hlt2, Prod.mk.injEq] at heq
      have h1 : k2.val + 1 = k1.val := congrArg Fin.val heq.1
      have h2 : k2.val = k1.val + 1 := congrArg Fin.val heq.2
      omega
    have hsum1 :
        (∑ k ∈ S_even, if h : k.val + 1 < H then f k * f ⟨k.val + 1, h⟩ else 0) =
        ∑ p ∈ A1, f p.1 * f p.2 := by
      have hfilt : (∑ k ∈ S_even, if h : k.val + 1 < H then f k * f ⟨k.val + 1, h⟩ else 0) =
          ∑ k ∈ S_even.filter (fun k => k.val + 1 < H),
            if h : k.val + 1 < H then f k * f ⟨k.val + 1, h⟩ else 0 := by
        symm
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k.val + 1 < H <;> simp [h]
      rw [hfilt, Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro k hk
        have hlt : k.val + 1 < H := (Finset.mem_filter.mp hk).2
        simp [dif_pos hlt]
      · intro k1 _ k2 _ heq
        exact (Prod.mk.inj heq).1
    have hsum2 :
        (∑ k ∈ S_odd, if h : k.val + 1 < H then f k * f ⟨k.val + 1, h⟩ else 0) =
        ∑ p ∈ A2, f p.1 * f p.2 := by
      have hfilt : (∑ k ∈ S_odd, if h : k.val + 1 < H then f k * f ⟨k.val + 1, h⟩ else 0) =
          ∑ k ∈ S_odd.filter (fun k => k.val + 1 < H),
            if h : k.val + 1 < H then f k * f ⟨k.val + 1, h⟩ else 0 := by
        symm
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k.val + 1 < H <;> simp [h]
      rw [hfilt, Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro k hk
        have hlt : k.val + 1 < H := (Finset.mem_filter.mp hk).2
        simp [dif_pos hlt, mul_comm]
      · intro k1 _ k2 _ heq
        exact (Prod.mk.inj heq).2
    rw [hsum1, hsum2, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hA1_sub hA2_sub)
      (fun p _ _ => mul_nonneg (hf p.1) (hf p.2))
  have hEO2 : (E + O) ^ 2 = (∑ k : Fin H, f k) ^ 2 := by rw [hEO]
  nlinarith [sq_nonneg (E - O)]

lemma sum_adj_sqrt_le {H : ℕ} (f : Fin H → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑ k : Fin H, if h : k.val + 1 < H then Real.sqrt (f k * f ⟨k.val + 1, h⟩) else 0) ≤
      ∑ k : Fin H, f k := by
  let a : Fin H → ℝ := fun k => if k.val + 1 < H then Real.sqrt (f k) else 0
  let b : Fin H → ℝ := fun k => if h : k.val + 1 < H then Real.sqrt (f ⟨k.val + 1, h⟩) else 0
  have hrew : (∑ k : Fin H, if h : k.val + 1 < H then Real.sqrt (f k * f ⟨k.val + 1, h⟩) else 0) =
      ∑ k : Fin H, a k * b k := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k.val + 1 < H
    · simp only [a, b, if_pos h, dif_pos h, Real.sqrt_mul (hf k)]
    · simp only [a, b, if_neg h, dif_neg h, mul_zero]
  rw [hrew]
  have ha : ∑ k : Fin H, a k ^ 2 ≤ ∑ k : Fin H, f k := by
    apply Finset.sum_le_sum
    intro k _
    by_cases h : k.val + 1 < H
    · simp [a, if_pos h, Real.sq_sqrt (hf k)]
    · simp [a, if_neg h, hf k]
  have hb : ∑ k : Fin H, b k ^ 2 ≤ ∑ k : Fin H, f k := by
    have hrew_b : ∑ k : Fin H, b k ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin H => k.val + 1 < H),
          if h : k.val + 1 < H then f ⟨k.val + 1, h⟩ else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k.val + 1 < H
      · simp [b, dif_pos h, if_pos h, Real.sq_sqrt (hf ⟨k.val + 1, h⟩)]
      · simp [b, dif_neg h]
    rw [hrew_b]
    have hinj : ∑ k ∈ Finset.univ.filter (fun k : Fin H => k.val + 1 < H),
        (if h : k.val + 1 < H then f ⟨k.val + 1, h⟩ else 0) =
        ∑ m ∈ (Finset.univ.filter (fun k : Fin H => k.val + 1 < H)).image
          (fun k => if h : k.val + 1 < H then ⟨k.val + 1, h⟩ else k), f m := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro k hk
        have hlt : k.val + 1 < H := (Finset.mem_filter.mp hk).2
        simp [dif_pos hlt]
      · intro k1 hk1 k2 hk2 heq
        have hlt1 : k1.val + 1 < H := (Finset.mem_filter.mp hk1).2
        have hlt2 : k2.val + 1 < H := (Finset.mem_filter.mp hk2).2
        simp only [dif_pos hlt1, dif_pos hlt2, Fin.mk.injEq] at heq
        ext
        omega
    rw [hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hf k)
  have hS : 0 ≤ ∑ k : Fin H, f k := Finset.sum_nonneg fun k _ => hf k
  calc
    ∑ k : Fin H, a k * b k
        ≤ Real.sqrt (∑ k : Fin H, a k ^ 2) * Real.sqrt (∑ k : Fin H, b k ^ 2) :=
      sum_mul_le_sqrt_mul_sqrt Finset.univ a b
    _ ≤ Real.sqrt (∑ k : Fin H, f k) * Real.sqrt (∑ k : Fin H, f k) := by
      apply mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ∑ k : Fin H, f k := Real.mul_self_sqrt hS

lemma sum_adj_sqrt_pair_le {H : ℕ} (f : Fin H → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑ k : Fin H, ∑ j : Fin H,
      if h : k.val < j.val ∧ j.val + 1 < H then
        Real.sqrt (f k * f ⟨k.val + 1, lt_trans (Nat.add_lt_add_right h.1 1) h.2⟩) *
        Real.sqrt (f j * f ⟨j.val + 1, h.2⟩)
      else 0) ≤ (∑ k : Fin H, f k) ^ 2 / 2 := by
  let g : Fin H → ℝ := fun k => if h : k.val + 1 < H then Real.sqrt (f k * f ⟨k.val + 1, h⟩) else 0
  have hg : ∀ k, 0 ≤ g k := fun k => by
    dsimp [g]
    split_ifs <;> positivity
  have hsum_g : ∑ k : Fin H, g k ≤ ∑ k : Fin H, f k := sum_adj_sqrt_le f hf
  have hpair : 2 * (∑ k : Fin H, ∑ j : Fin H,
      if h : k.val < j.val ∧ j.val + 1 < H then
        Real.sqrt (f k * f ⟨k.val + 1, lt_trans (Nat.add_lt_add_right h.1 1) h.2⟩) *
        Real.sqrt (f j * f ⟨j.val + 1, h.2⟩)
      else 0) ≤ (∑ k : Fin H, g k) ^ 2 := by
    have hL : (∑ k : Fin H, ∑ j : Fin H,
        if h : k.val < j.val ∧ j.val + 1 < H then
          Real.sqrt (f k * f ⟨k.val + 1, lt_trans (Nat.add_lt_add_right h.1 1) h.2⟩) *
          Real.sqrt (f j * f ⟨j.val + 1, h.2⟩)
        else 0) =
        ∑ k : Fin H, ∑ j : Fin H, if k.val < j.val then g k * g j else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hkj : k.val < j.val
      · by_cases hj : j.val + 1 < H
        · have hk : k.val + 1 < H := lt_trans (Nat.add_lt_add_right hkj 1) hj
          simp [g, hkj, hj, hk]
        · simp [g, hkj, hj]
      · simp [hkj]
    rw [hL]
    have hswap : (∑ k : Fin H, ∑ j : Fin H, if k.val < j.val then g k * g j else 0) =
        ∑ k : Fin H, ∑ j : Fin H, if j.val < k.val then g k * g j else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j.val < k.val <;> simp [h, mul_comm]
    have hsq : (∑ k : Fin H, g k) ^ 2 = ∑ k : Fin H, ∑ j : Fin H, g k * g j := by
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
    rw [hsq]
    have h2 : 2 * (∑ k : Fin H, ∑ j : Fin H, if k.val < j.val then g k * g j else 0) =
        ∑ k : Fin H, ∑ j : Fin H,
          ((if k.val < j.val then g k * g j else 0) +
           (if j.val < k.val then g k * g j else 0)) := by
      rw [two_mul]
      conv_lhs => rhs; rw [hswap]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_add_distrib]
    rw [h2]
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro j _
    rcases lt_trichotomy k.val j.val with h | h | h
    · have hnot : ¬ j.val < k.val := not_lt.mpr (le_of_lt h)
      simp [h, hnot]
    · have hnot : ¬ k.val < j.val := by omega
      have hnot2 : ¬ j.val < k.val := by omega
      simp [hnot, hnot2, mul_nonneg (hg k) (hg j)]
    · have hnot : ¬ k.val < j.val := not_lt.mpr (le_of_lt h)
      simp [h, hnot]
  have hg_nonneg : 0 ≤ ∑ k : Fin H, g k := Finset.sum_nonneg fun k _ => hg k
  have hsq_le : (∑ k : Fin H, g k) ^ 2 ≤ (∑ k : Fin H, f k) ^ 2 := by nlinarith
  linarith

-- ============================================================================
-- Lemma 1(6): Capped linear-to-square-root
-- ============================================================================

lemma min_two_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 2 (a + b) ≤ a + Real.sqrt (2 * b) := by
  have h1 : min 2 (a + b) ≤ min 2 a + min 2 b := by
    rcases le_total 2 a with h2a | ha2
    · have h2ab : 2 ≤ a + b := by linarith
      rw [min_eq_left h2ab, min_eq_left h2a]
      have : 0 ≤ min 2 b := le_min (by norm_num) hb
      linarith
    · rcases le_total 2 b with h2b | hb2
      · have h2ab : 2 ≤ a + b := by linarith
        rw [min_eq_left h2ab, min_eq_left h2b, min_eq_right ha2]
        linarith
      · rw [min_eq_right ha2, min_eq_right hb2]
        exact min_le_right _ _
  have h2 : min 2 a ≤ a := min_le_right _ _
  have h3 : min 2 b ≤ Real.sqrt (2 * b) := by
    have hnn : 0 ≤ min 2 b := le_min (by norm_num) hb
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    have hm1 : min 2 b ≤ 2 := min_le_left _ _
    have hm2 : min 2 b ≤ b := min_le_right _ _
    nlinarith
  linarith

-- ============================================================================
-- Lemma 1(7): Logarithm constants for T >= max{2, S, A}
-- ============================================================================

lemma two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have hstep : (19 : ℝ) / 20 ≤ Real.exp (-(1 / 20 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
  have hexp_inv : Real.exp (1 / 20 : ℝ) ≤ 20 / 19 := by
    have hpos : 0 < Real.exp (1 / 20 : ℝ) := Real.exp_pos _
    rw [Real.exp_neg] at hstep
    have h1 : (19 / 20 : ℝ) * Real.exp (1 / 20 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hstep (le_of_lt hpos)
      rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at this
    linarith
  have hpow : Real.exp 2 ≤ (20 / 19 : ℝ) ^ 40 := by
    have hEq : Real.exp 2 = (Real.exp (1 / 20 : ℝ)) ^ 40 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hEq]
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_inv 40
  have hnum : ((20 : ℝ) / 19) ^ 40 < 8 := by norm_num
  have hexp2 : Real.exp 2 < 8 := lt_of_le_of_lt hpow hnum
  have hlog8 : (2 : ℝ) < Real.log 8 := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) hexp2
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  linarith

lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  linarith [two_thirds_lt_log_two]

lemma log_constants {T S A : ℕ} (hT2 : 2 ≤ T) (hS1 : 1 ≤ S) (hA1 : 1 ≤ A)
    (hST : S ≤ T) (hAT : A ≤ T) :
    (1 / 2 : ℝ) < Real.log T ∧
    8 < Real.log (2 * (S : ℝ) ^ 2 * (A : ℝ) * (T : ℝ) ^ 11) ∧
    Real.log (2 * (S : ℝ) ^ 2 * (A : ℝ) * (T : ℝ) ^ 11) ≤ 15 * Real.log T ∧
    (S : ℝ) * (A : ℝ) * Real.log (1 + 2 * (S : ℝ) * (A : ℝ) * (T : ℝ) ^ 2) ≤
      6 * (S : ℝ) * (A : ℝ) * Real.log T ∧
    2 + Real.log T ≤ 4 * Real.log T ∧
    max 1 (Real.log ((S : ℝ) * (T : ℝ))) ≤ 2 * Real.log T ∧
    2 + Real.log T / Real.log 2 ≤ 5 * Real.log T := by
  have hT2r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  have hTpos : (0 : ℝ) < T := by linarith
  have hSpos : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have hApos : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hSTr : (S : ℝ) ≤ T := by exact_mod_cast hST
  have hATr : (A : ℝ) ≤ T := by exact_mod_cast hAT
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT2r
  have hL23 : (2 : ℝ) / 3 < Real.log T := lt_of_lt_of_le two_thirds_lt_log_two hL2
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hge : (2 : ℝ) ^ 12 ≤ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (T : ℝ) ^ 11 := by
      have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
      have h1a : (1 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) := by nlinarith
      have h2 : (2 : ℝ) ^ 11 ≤ (T : ℝ) ^ 11 := pow_le_pow_left₀ (by norm_num) hT2r 11
      have h3 : (2 : ℝ) * (2 : ℝ) ^ 11 = (2 : ℝ) ^ 12 := by norm_num
      nlinarith [pow_nonneg (le_of_lt hTpos) 11]
    have hlog := Real.log_le_log (by positivity) hge
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith [two_thirds_lt_log_two]
  · have hle : 2 * (S : ℝ) ^ 2 * (A : ℝ) * (T : ℝ) ^ 11 ≤ (T : ℝ) ^ 15 := by
      have h1 : (S : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hSTr 2
      have h1a : (2 : ℝ) * (S : ℝ) ^ 2 ≤ (T : ℝ) * (T : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (T : ℝ)]
      have h2 : (2 : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) ≤ (T : ℝ) * (T : ℝ) ^ 2 * (T : ℝ) := by
        nlinarith [sq_nonneg (T : ℝ), sq_nonneg (S : ℝ)]
      have h3 : (T : ℝ) * (T : ℝ) ^ 2 * (T : ℝ) * (T : ℝ) ^ 11 = (T : ℝ) ^ 15 := by ring
      nlinarith [pow_nonneg (le_of_lt hTpos) 11]
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hlog
    push_cast at hlog
    exact hlog
  · have hle : 1 + 2 * (S : ℝ) * (A : ℝ) * (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 6 := by
      have h1 : (S : ℝ) * (A : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
      have h2 : (T : ℝ) ^ 4 ≤ (T : ℝ) ^ 6 / 4 := by
        have : (4 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
        nlinarith [pow_nonneg (le_of_lt hTpos) 4]
      have h3 : (1 : ℝ) ≤ (T : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ (T : ℝ) := by linarith
        exact one_le_pow₀ this
      nlinarith [pow_nonneg (le_of_lt hTpos) 2]
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have hSA : 0 ≤ (S : ℝ) * (A : ℝ) := by positivity
    nlinarith
  · linarith
  · apply max_le
    · linarith
    · have hle : (S : ℝ) * (T : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at hlog
      push_cast at hlog
      exact hlog
  · have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith [two_thirds_lt_log_two]
    have hdiv : Real.log T / Real.log 2 ≤ (3 / 2) * Real.log T := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith [two_thirds_lt_log_two]
    linarith

-- ============================================================================
-- Harmonic visitation bound (used in Lemma 5)
-- ============================================================================

lemma harmonic_sum_le_one_add_log : ∀ N : ℕ, 1 ≤ N →
    (∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) ≤ 1 + Real.log N
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := harmonic_sum_le_one_add_log (n + 1) (by omega)
    rw [Finset.sum_range_succ]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hstep : (1 : ℝ) / ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) := by
      have hpos : 0 < ((n : ℝ) + 1) / ((n : ℝ) + 2) := div_pos hn1 hn2
      have hlog := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div (ne_of_gt hn1) (ne_of_gt hn2)] at hlog
      have hEq : ((n : ℝ) + 1) / ((n : ℝ) + 2) - 1 = -(1 / ((n : ℝ) + 2)) := by
        field_simp [ne_of_gt hn2]
        ring
      linarith
    have hcast1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast1] at ih
    rw [hcast2]
    push_cast
    have h12 : ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 := by ring
    rw [h12]
    linarith

lemma binary_harmonic_prefix_sum (T : ℕ) (I : Fin T → ℕ) (hI : ∀ t, I t ≤ 1) :
    ∀ k, k ≤ T →
      (∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < k),
        (I t : ℝ) / max ((∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), I s : ℕ) : ℝ) 1) =
      let N := ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < k), I t
      if N = 0 then 0 else 1 + ∑ m ∈ Finset.range (N - 1), (1 : ℝ) / ((m : ℝ) + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ T := Nat.le_of_succ_le hk
    have ihk := ih hk'
    set tk : Fin T := ⟨k, hk⟩
    have hfilt : Finset.univ.filter (fun t : Fin T => t.val < k + 1) =
        insert tk (Finset.univ.filter (fun t : Fin T => t.val < k)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, tk]
      omega
    have hnotmem : tk ∉ Finset.univ.filter (fun t : Fin T => t.val < k) := by
      simp [tk]
    rw [hfilt, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    set Nk := ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < k), I t
    have htk_filt : Finset.univ.filter (fun s : Fin T => s.val < tk.val) =
        Finset.univ.filter (fun t : Fin T => t.val < k) := rfl
    rw [htk_filt]
    have hI01 : I tk = 0 ∨ I tk = 1 := by have := hI tk; omega
    rcases hI01 with h0 | h1
    · simp only [h0, Nat.cast_zero, zero_div, zero_add]
      exact ihk
    · rw [h1, ihk]
      rcases Nat.eq_zero_or_pos Nk with hNk0 | hNkpos
      · simp [hNk0]
      · have hNk1 : (1 : ℝ) ≤ (Nk : ℝ) := by exact_mod_cast hNkpos
        rw [max_eq_left hNk1]
        have hsum_ne : 1 + Nk ≠ 0 := by omega
        have hNk_ne : Nk ≠ 0 := by omega
        rw [if_neg hNk_ne, if_neg hsum_ne]
        have hsub : 1 + Nk - 1 = (Nk - 1) + 1 := by omega
        rw [hsub, Finset.sum_range_succ]
        have hcast : ((Nk - 1 : ℕ) : ℝ) + 1 = (Nk : ℝ) := by
          have : (Nk - 1 : ℕ) + 1 = Nk := by omega
          exact_mod_cast this
        rw [hcast]
        push_cast
        ring

lemma binary_harmonic_visit_bound {T : ℕ} (hT : 1 ≤ T) (I : Fin T → ℕ) (hI : ∀ t, I t ≤ 1) :
    (∑ t : Fin T,
      (I t : ℝ) / max ((∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), I s : ℕ) : ℝ) 1) ≤
      2 + Real.log T := by
  have hfull : Finset.univ.filter (fun t : Fin T => t.val < T) = Finset.univ := by
    ext t
    simp
  have hEq := binary_harmonic_prefix_sum T I hI T le_rfl
  rw [hfull] at hEq
  rw [hEq]
  set N := ∑ t : Fin T, I t
  have hNT : N ≤ T := by
    calc N = ∑ t : Fin T, I t := rfl
      _ ≤ ∑ _t : Fin T, 1 := Finset.sum_le_sum fun t _ => hI t
      _ = T := by simp
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT)
  by_cases hN0 : N = 0
  · rw [if_pos hN0]
    linarith
  · rw [if_neg hN0]
    by_cases hN1 : N = 1
    · rw [hN1]
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
      linarith
    · have hNm1 : 1 ≤ N - 1 := by omega
      have hharm := harmonic_sum_le_one_add_log (N - 1) hNm1
      have hlog_le : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log T := by
        apply Real.log_le_log (by exact_mod_cast hNm1)
        exact_mod_cast (by omega : N - 1 ≤ T)
      linarith

-- ============================================================================
-- Bernstein MGF and Algebraic Concentration Helpers (used in Lemma 2)
-- ============================================================================

private def bernF (l : ℝ) : ℝ := l ^ 2 / 2 - (1 - l / 3) * (Real.exp l - 1 - l)
private def bernF1 (l : ℝ) : ℝ := (2 / 3) * l - ((2 - l) / 3) * (Real.exp l - 1)
private def bernF2 (l : ℝ) : ℝ := 1 / 3 + ((l - 1) / 3) * Real.exp l

private lemma hasDerivAt_bernF (l : ℝ) : HasDerivAt bernF (bernF1 l) l := by
  unfold bernF bernF1
  have h1 : HasDerivAt (fun x => x ^ 2 / 2) ((2 * l ^ 1) / 2) l := by
    simpa using ((hasDerivAt_id l).pow 2).div_const 2
  have h2 : HasDerivAt (fun x => 1 - x / 3) (-(1 / 3)) l := by
    have := ((hasDerivAt_id l).div_const 3).const_sub 1
    simpa using this
  have h3 : HasDerivAt (fun x => Real.exp x - 1 - x) (Real.exp l - 1) l := by
    have := ((Real.hasDerivAt_exp l).sub_const 1).sub (hasDerivAt_id l)
    simpa using this
  convert h1.sub (h2.mul h3) using 1
  ring

private lemma hasDerivAt_bernF1 (l : ℝ) : HasDerivAt bernF1 (bernF2 l) l := by
  unfold bernF1 bernF2
  have h1 : HasDerivAt (fun x => (2 / 3) * x) (2 / 3) l := by
    simpa using (hasDerivAt_id l).const_mul (2 / 3 : ℝ)
  have h2 : HasDerivAt (fun x => (2 - x) / 3) (-(1 / 3)) l := by
    convert ((hasDerivAt_id l).const_sub 2).div_const 3 using 1
    ring
  have h3 : HasDerivAt (fun x => Real.exp x - 1) (Real.exp l) l := by
    simpa using (Real.hasDerivAt_exp l).sub_const 1
  convert h1.sub (h2.mul h3) using 1
  ring

private lemma hasDerivAt_bernF2 (l : ℝ) : HasDerivAt bernF2 ((l / 3) * Real.exp l) l := by
  unfold bernF2
  have h1 : HasDerivAt (fun x => (x - 1) / 3) (1 / 3) l := by
    simpa using ((hasDerivAt_id l).sub_const 1).div_const 3
  have h2 := (h1.mul (Real.hasDerivAt_exp l)).const_add (1 / 3 : ℝ)
  convert h2 using 1
  ring

lemma exp_sub_one_sub_le_bernstein {l : ℝ} (hl0 : 0 ≤ l) (hl3 : l < 3) :
    Real.exp l - 1 - l ≤ l ^ 2 / (2 * (1 - l / 3)) := by
  have hF2_mono : MonotoneOn bernF2 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x _; exact (hasDerivAt_bernF2 x).continuousAt.continuousWithinAt
    · intro x _; exact (hasDerivAt_bernF2 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_bernF2 x).deriv]
      have hx0 : 0 ≤ x := le_of_lt hx
      positivity
  have hF2_nonneg : ∀ x ≥ 0, 0 ≤ bernF2 x := by
    intro x hx
    have h0 : bernF2 0 = 0 := by unfold bernF2; norm_num
    have := hF2_mono Set.left_mem_Ici hx hx
    linarith
  have hF1_mono : MonotoneOn bernF1 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x _; exact (hasDerivAt_bernF1 x).continuousAt.continuousWithinAt
    · intro x _; exact (hasDerivAt_bernF1 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_bernF1 x).deriv]
      exact hF2_nonneg x (le_of_lt hx)
  have hF1_nonneg : ∀ x ≥ 0, 0 ≤ bernF1 x := by
    intro x hx
    have h0 : bernF1 0 = 0 := by unfold bernF1; norm_num
    have := hF1_mono Set.left_mem_Ici hx hx
    linarith
  have hF_mono : MonotoneOn bernF (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x _; exact (hasDerivAt_bernF x).continuousAt.continuousWithinAt
    · intro x _; exact (hasDerivAt_bernF x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_bernF x).deriv]
      exact hF1_nonneg x (le_of_lt hx)
  have hF0 : bernF 0 = 0 := by unfold bernF; norm_num
  have hFl : 0 ≤ bernF l := by
    have := hF_mono Set.left_mem_Ici hl0 hl0
    linarith
  unfold bernF at hFl
  have hden : 0 < 1 - l / 3 := by linarith
  rw [le_div_iff₀ (by positivity : 0 < 2 * (1 - l / 3))]
  linarith

lemma exp_neg_sub_one_add_le {l : ℝ} (hl : 0 ≤ l) :
    Real.exp (-l) - 1 + l ≤ Real.exp l - 1 - l := by
  let g : ℝ → ℝ := fun x => Real.exp x - Real.exp (-x) - 2 * x
  have hderiv : ∀ x, HasDerivAt g (Real.exp x + Real.exp (-x) - 2) x := by
    intro x
    have hneg : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
    have h1 := ((Real.hasDerivAt_exp x).sub hneg).sub ((hasDerivAt_id x).const_mul 2)
    convert h1 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x _; exact (hderiv x).continuousAt.continuousWithinAt
    · intro x _; exact (hderiv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hderiv x).deriv]
      have hprod : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hpos : 0 < Real.exp x := Real.exp_pos x
      nlinarith [sq_nonneg (Real.exp x - 1)]
  have hg0 : g 0 = 0 := by simp [g]
  have hgl : 0 ≤ g l := by
    have := hmono Set.left_mem_Ici hl hl
    linarith
  dsimp [g] at hgl
  linarith

lemma bernoulli_mgf_upper {p l : ℝ} (hp0 : 0 ≤ p) (hl0 : 0 ≤ l) (hl3 : l < 3) :
    p * Real.exp (l * (1 - p)) + (1 - p) * Real.exp (-l * p) ≤
      Real.exp (p * (l ^ 2 / (2 * (1 - l / 3)))) := by
  have hfact : p * Real.exp (l * (1 - p)) + (1 - p) * Real.exp (-l * p) =
      Real.exp (-l * p) * (p * (Real.exp l - 1) + 1) := by
    have hexp : Real.exp (l * (1 - p)) = Real.exp (-l * p) * Real.exp l := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [hfact]
  calc
    Real.exp (-l * p) * (p * (Real.exp l - 1) + 1)
        ≤ Real.exp (-l * p) * Real.exp (p * (Real.exp l - 1)) := by
      apply mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (p * (Real.exp l - 1 - l)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (p * (l ^ 2 / (2 * (1 - l / 3)))) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (exp_sub_one_sub_le_bernstein hl0 hl3) hp0

lemma bernoulli_mgf_lower {p l : ℝ} (hp0 : 0 ≤ p) (hl0 : 0 ≤ l) (hl3 : l < 3) :
    p * Real.exp (l * (p - 1)) + (1 - p) * Real.exp (l * p) ≤
      Real.exp (p * (l ^ 2 / (2 * (1 - l / 3)))) := by
  have hfact : p * Real.exp (l * (p - 1)) + (1 - p) * Real.exp (l * p) =
      Real.exp (l * p) * (p * (Real.exp (-l) - 1) + 1) := by
    have hexp : Real.exp (l * (p - 1)) = Real.exp (l * p) * Real.exp (-l) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [hfact]
  calc
    Real.exp (l * p) * (p * (Real.exp (-l) - 1) + 1)
        ≤ Real.exp (l * p) * Real.exp (p * (Real.exp (-l) - 1)) := by
      apply mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (p * (Real.exp (-l) - 1 + l)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (p * (Real.exp l - 1 - l)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (exp_neg_sub_one_add_le hl0) hp0
    _ ≤ Real.exp (p * (l ^ 2 / (2 * (1 - l / 3)))) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (exp_sub_one_sub_le_bernstein hl0 hl3) hp0

-- Algebraic Bernstein conversions for Lemma 2(1) and Lemma 2(3)
lemma bernstein_raw_to_true {p phat r : ℝ} (hp : 0 ≤ p) (hphat : 0 ≤ phat) (hr : 0 ≤ r)
    (h : |phat - p| ≤ Real.sqrt (2 * p * r) + (2 / 3) * r) :
    |p - phat| ≤ 2 * Real.sqrt (phat * r) + 4 * r := by
  rw [abs_sub_comm] at h
  have hamgm : Real.sqrt (2 * p * r) ≤ p / 2 + r := by
    have hnn : 0 ≤ p / 2 + r := by linarith
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (p / 2 - r)]
  have hp_le : p ≤ 2 * phat + (10 / 3) * r := by
    have hdiff := (abs_le.mp h).2
    linarith
  have hsqrt_p : Real.sqrt p ≤ Real.sqrt (2 * phat) + Real.sqrt ((10 / 3) * r) := by
    calc Real.sqrt p ≤ Real.sqrt (2 * phat + (10 / 3) * r) := Real.sqrt_le_sqrt hp_le
      _ ≤ Real.sqrt (2 * phat) + Real.sqrt ((10 / 3) * r) :=
        sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
  have h2pr : Real.sqrt (2 * p * r) = Real.sqrt (2 * r) * Real.sqrt p := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hmul : Real.sqrt (2 * r) * Real.sqrt p ≤
      2 * Real.sqrt (phat * r) + Real.sqrt (20 / 3) * r := by
    calc
      Real.sqrt (2 * r) * Real.sqrt p
          ≤ Real.sqrt (2 * r) * (Real.sqrt (2 * phat) + Real.sqrt ((10 / 3) * r)) :=
        mul_le_mul_of_nonneg_left hsqrt_p (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * r) * Real.sqrt (2 * phat) +
          Real.sqrt (2 * r) * Real.sqrt ((10 / 3) * r) := by ring
      _ = 2 * Real.sqrt (phat * r) + Real.sqrt (20 / 3) * r := by
        congr 1
        · rw [← Real.sqrt_mul (by positivity)]
          have hEq : 2 * r * (2 * phat) = 2 ^ 2 * (phat * r) := by ring
          rw [hEq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        · rw [← Real.sqrt_mul (by positivity)]
          have hEq : 2 * r * ((10 / 3) * r) = (20 / 3) * r ^ 2 := by ring
          rw [hEq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hr]
  have hconst : Real.sqrt (20 / 3) + 2 / 3 ≤ 4 := by
    have h1 : Real.sqrt (20 / 3) ≤ 10 / 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 3)]
      apply Real.sqrt_le_sqrt
      norm_num
    linarith
  nlinarith

lemma bernstein_conf_width {p phat ptilde r : ℝ} (hp : 0 ≤ p) (hphat : 0 ≤ phat) (hr : 0 ≤ r)
    (h1 : |phat - p| ≤ Real.sqrt (2 * p * r) + (2 / 3) * r)
    (h2 : |ptilde - phat| ≤ 2 * Real.sqrt (phat * r) + 4 * r) :
    |ptilde - p| ≤ 6 * Real.sqrt (p * r) + 13 * r := by
  have h3 : |p - phat| ≤ 2 * Real.sqrt (phat * r) + 4 * r :=
    bernstein_raw_to_true hp hphat hr h1
  have htri : |ptilde - p| ≤ 4 * Real.sqrt (phat * r) + 8 * r := by
    have : |ptilde - p| ≤ |ptilde - phat| + |phat - p| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_sub_le ptilde phat p
    rw [abs_sub_comm] at h3
    linarith
  have hamgm : Real.sqrt (2 * p * r) ≤ p + r / 2 := by
    have hnn : 0 ≤ p + r / 2 := by linarith
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (p - r / 2)]
  have hphat_le : phat ≤ 2 * p + (7 / 6) * r := by
    have hdiff := (abs_le.mp h1).2
    linarith
  have hsqrt_phat : Real.sqrt phat ≤ Real.sqrt (2 * p) + Real.sqrt ((7 / 6) * r) := by
    calc Real.sqrt phat ≤ Real.sqrt (2 * p + (7 / 6) * r) := Real.sqrt_le_sqrt hphat_le
      _ ≤ Real.sqrt (2 * p) + Real.sqrt ((7 / 6) * r) :=
        sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
  have hprod : Real.sqrt (phat * r) ≤ Real.sqrt 2 * Real.sqrt (p * r) + Real.sqrt (7 / 6) * r := by
    rw [Real.sqrt_mul hphat]
    calc
      Real.sqrt phat * Real.sqrt r
          ≤ (Real.sqrt (2 * p) + Real.sqrt ((7 / 6) * r)) * Real.sqrt r :=
        mul_le_mul_of_nonneg_right hsqrt_phat (Real.sqrt_nonneg r)
      _ = Real.sqrt (2 * p) * Real.sqrt r + Real.sqrt ((7 / 6) * r) * Real.sqrt r := by ring
      _ = Real.sqrt 2 * Real.sqrt (p * r) + Real.sqrt (7 / 6) * r := by
        congr 1
        · rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc, ← Real.sqrt_mul hp]
        · rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7 / 6), mul_assoc, Real.mul_self_sqrt hr]
  have hc1 : 4 * Real.sqrt 2 ≤ 6 := by
    have : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      apply Real.sqrt_le_sqrt; norm_num
    linarith
  have hc2 : 4 * Real.sqrt (7 / 6) + 8 ≤ 13 := by
    have : Real.sqrt (7 / 6) ≤ 5 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      apply Real.sqrt_le_sqrt; norm_num
    linarith
  have hsr : 0 ≤ Real.sqrt (p * r) := Real.sqrt_nonneg _
  nlinarith

-- ============================================================================
-- Stage 2: Layered Tabular MDP, Value Functions, VDL, PDL, LTV, Markov Identity
-- ============================================================================

structure LayeredSpec where
  H : ℕ
  hH : 1 ≤ H
  State : Fin H → Type
  instFintypeState : ∀ h, Fintype (State h)
  instDecidableEqState : ∀ h, DecidableEq (State h)
  instNonemptyState : ∀ h, Nonempty (State h)
  s0 : State ⟨0, hH⟩
  Act : Type
  instFintypeAct : Fintype Act
  instDecidableEqAct : DecidableEq Act
  instNonemptyAct : Nonempty Act

instance instFintypeLayerState (G : LayeredSpec) (h : Fin G.H) : Fintype (G.State h) :=
  G.instFintypeState h

instance instDecidableEqLayerState (G : LayeredSpec) (h : Fin G.H) : DecidableEq (G.State h) :=
  G.instDecidableEqState h

instance instNonemptyLayerState (G : LayeredSpec) (h : Fin G.H) : Nonempty (G.State h) :=
  G.instNonemptyState h

instance instFintypeSpecAct (G : LayeredSpec) : Fintype G.Act := G.instFintypeAct
instance instDecidableEqSpecAct (G : LayeredSpec) : DecidableEq G.Act := G.instDecidableEqAct
instance instNonemptySpecAct (G : LayeredSpec) : Nonempty G.Act := G.instNonemptyAct

abbrev FullState (G : LayeredSpec) : Type := Σ h : Fin G.H, G.State h
abbrev SA (G : LayeredSpec) : Type := FullState G × G.Act
abbrev Traj (G : LayeredSpec) : Type := ∀ h : Fin G.H, G.State h × G.Act
abbrev Loss (G : LayeredSpec) : Type := SA G → ℝ
abbrev TransMap (G : LayeredSpec) : Type :=
  ∀ (k : Fin G.H) (hk : k.val + 1 < G.H), G.State k → G.Act → G.State ⟨k.val + 1, hk⟩ → ℝ

def totalStates (G : LayeredSpec) : ℕ := Fintype.card (FullState G)
def numActions (G : LayeredSpec) : ℕ := Fintype.card G.Act
def layerCard (G : LayeredSpec) (h : Fin G.H) : ℕ := Fintype.card (G.State h)

lemma totalStates_eq_sum (G : LayeredSpec) :
    totalStates G = ∑ h : Fin G.H, layerCard G h := by
  simp [totalStates, layerCard, Fintype.card_sigma]

lemma one_le_layerCard (G : LayeredSpec) (h : Fin G.H) : 1 ≤ layerCard G h :=
  Fintype.card_pos_iff.mpr (G.instNonemptyState h)

lemma H_le_totalStates (G : LayeredSpec) : G.H ≤ totalStates G := by
  rw [totalStates_eq_sum]
  calc G.H = ∑ _h : Fin G.H, 1 := by simp
    _ ≤ ∑ h : Fin G.H, layerCard G h := Finset.sum_le_sum fun h _ => one_le_layerCard G h

lemma one_le_totalStates (G : LayeredSpec) : 1 ≤ totalStates G :=
  le_trans G.hH (H_le_totalStates G)

lemma one_le_numActions (G : LayeredSpec) : 1 ≤ numActions G :=
  Fintype.card_pos_iff.mpr G.instNonemptyAct

structure Policy (G : LayeredSpec) where
  prob : ∀ h : Fin G.H, G.State h → G.Act → ℝ
  nonneg : ∀ h s a, 0 ≤ prob h s a
  sum_one : ∀ h s, ∑ a : G.Act, prob h s a = 1

lemma Policy.le_one {G : LayeredSpec} (p : Policy G) (h : Fin G.H) (s : G.State h) (a : G.Act) :
    p.prob h s a ≤ 1 := by
  calc p.prob h s a ≤ ∑ a' : G.Act, p.prob h s a' :=
        Finset.single_le_sum (fun a' _ => p.nonneg h s a') (Finset.mem_univ a)
    _ = 1 := p.sum_one h s

structure Kernel (G : LayeredSpec) where
  p : TransMap G
  nonneg : ∀ k hk u a v, 0 ≤ p k hk u a v
  sum_one : ∀ k hk u a, ∑ v : G.State ⟨k.val + 1, hk⟩, p k hk u a v = 1

lemma Kernel.le_one {G : LayeredSpec} (P : Kernel G) (k : Fin G.H) (hk : k.val + 1 < G.H)
    (u : G.State k) (a : G.Act) (v : G.State ⟨k.val + 1, hk⟩) :
    P.p k hk u a v ≤ 1 := by
  calc P.p k hk u a v ≤ ∑ v' : G.State ⟨k.val + 1, hk⟩, P.p k hk u a v' :=
        Finset.single_le_sum (fun v' _ => P.nonneg k hk u a v') (Finset.mem_univ v)
    _ = 1 := P.sum_one k hk u a

def uniformPolicy (G : LayeredSpec) : Policy G where
  prob _ _ _ := 1 / (numActions G : ℝ)
  nonneg _ _ _ := by positivity
  sum_one _ _ := by
    simp [numActions]

def innerSA {G : LayeredSpec} (u v : SA G → ℝ) : ℝ := ∑ x : SA G, u x * v x

-- ============================================================================
-- Occupancies, Values, Q-Values, Advantages, and Reachability
-- ============================================================================

def stateOcc {G : LayeredSpec} (p : Policy G) (P : Kernel G) :
    ∀ (k : ℕ) (hk : k < G.H), G.State ⟨k, hk⟩ → ℝ
  | 0, _, s => if s = G.s0 then 1 else 0
  | k + 1, hk, v =>
    ∑ u : G.State ⟨k, Nat.lt_of_succ_lt hk⟩, ∑ a : G.Act,
      stateOcc p P k (Nat.lt_of_succ_lt hk) u *
      p.prob ⟨k, Nat.lt_of_succ_lt hk⟩ u a *
      P.p ⟨k, Nat.lt_of_succ_lt hk⟩ hk u a v

def stateOccFull {G : LayeredSpec} (p : Policy G) (P : Kernel G) (s : FullState G) : ℝ :=
  stateOcc p P s.1.val s.1.isLt s.2

def saOcc {G : LayeredSpec} (p : Policy G) (P : Kernel G) (x : SA G) : ℝ :=
  stateOcc p P x.1.1.val x.1.1.isLt x.1.2 * p.prob x.1.1 x.1.2 x.2

lemma stateOcc_nonneg {G : LayeredSpec} (p : Policy G) (P : Kernel G) :
    ∀ (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩), 0 ≤ stateOcc p P k hk s
  | 0, _, s => by
    dsimp [stateOcc]
    split_ifs <;> norm_num
  | k + 1, hk, v => by
    dsimp [stateOcc]
    apply Finset.sum_nonneg
    intro u _
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (mul_nonneg (stateOcc_nonneg p P k _ u) (p.nonneg _ u a)) (P.nonneg _ hk u a v)

lemma saOcc_nonneg {G : LayeredSpec} (p : Policy G) (P : Kernel G) (x : SA G) :
    0 ≤ saOcc p P x :=
  mul_nonneg (stateOcc_nonneg p P x.1.1.val x.1.1.isLt x.1.2) (p.nonneg x.1.1 x.1.2 x.2)

lemma sum_stateOcc_eq_one {G : LayeredSpec} (p : Policy G) (P : Kernel G) :
    ∀ (k : ℕ) (hk : k < G.H), ∑ s : G.State ⟨k, hk⟩, stateOcc p P k hk s = 1
  | 0, _ => by
    simp [stateOcc]
  | k + 1, hk => by
    dsimp [stateOcc]
    rw [Finset.sum_comm]
    have hstep : ∀ u : G.State ⟨k, Nat.lt_of_succ_lt hk⟩,
        ∑ v : G.State ⟨k + 1, hk⟩, ∑ a : G.Act,
          stateOcc p P k (Nat.lt_of_succ_lt hk) u * p.prob ⟨k, Nat.lt_of_succ_lt hk⟩ u a *
          P.p ⟨k, Nat.lt_of_succ_lt hk⟩ hk u a v = stateOcc p P k (Nat.lt_of_succ_lt hk) u := by
      intro u
      rw [Finset.sum_comm]
      have hinner : ∀ a : G.Act,
          ∑ v : G.State ⟨k + 1, hk⟩,
            stateOcc p P k (Nat.lt_of_succ_lt hk) u * p.prob ⟨k, Nat.lt_of_succ_lt hk⟩ u a *
            P.p ⟨k, Nat.lt_of_succ_lt hk⟩ hk u a v =
          stateOcc p P k (Nat.lt_of_succ_lt hk) u * p.prob ⟨k, Nat.lt_of_succ_lt hk⟩ u a := by
        intro a
        rw [← Finset.mul_sum, P.sum_one ⟨k, Nat.lt_of_succ_lt hk⟩ hk u a, mul_one]
      simp_rw [hinner, ← Finset.mul_sum, p.sum_one ⟨k, Nat.lt_of_succ_lt hk⟩ u, mul_one]
    simp_rw [hstep]
    exact sum_stateOcc_eq_one p P k (Nat.lt_of_succ_lt hk)

lemma stateOcc_le_one {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩) : stateOcc p P k hk s ≤ 1 := by
  calc stateOcc p P k hk s ≤ ∑ s' : G.State ⟨k, hk⟩, stateOcc p P k hk s' :=
        Finset.single_le_sum (fun s' _ => stateOcc_nonneg p P k hk s') (Finset.mem_univ s)
    _ = 1 := sum_stateOcc_eq_one p P k hk

lemma sum_saOcc_act {G : LayeredSpec} (p : Policy G) (P : Kernel G) (s : FullState G) :
    ∑ a : G.Act, saOcc p P (s, a) = stateOccFull p P s := by
  rcases s with ⟨h, sh⟩
  change ∑ a : G.Act, stateOcc p P h.val h.isLt sh * p.prob h sh a = stateOcc p P h.val h.isLt sh
  rw [← Finset.mul_sum, p.sum_one h sh, mul_one]

lemma saOcc_le_one {G : LayeredSpec} (p : Policy G) (P : Kernel G) (x : SA G) :
    saOcc p P x ≤ 1 := by
  calc saOcc p P x ≤ ∑ a : G.Act, saOcc p P (x.1, a) :=
        Finset.single_le_sum (fun a _ => saOcc_nonneg p P (x.1, a)) (Finset.mem_univ x.2)
    _ = stateOccFull p P x.1 := sum_saOcc_act p P x.1
    _ ≤ 1 := stateOcc_le_one p P x.1.1.val x.1.1.isLt x.1.2

lemma sum_all_stateOcc_eq_H {G : LayeredSpec} (p : Policy G) (P : Kernel G) :
    ∑ s : FullState G, stateOccFull p P s = G.H := by
  rw [Fintype.sum_sigma]
  have h1 : ∀ h : Fin G.H, ∑ s : G.State h, stateOccFull p P ⟨h, s⟩ = 1 := fun h =>
    sum_stateOcc_eq_one p P h.val h.isLt
  simp [h1]

lemma sum_all_saOcc_eq_H {G : LayeredSpec} (p : Policy G) (P : Kernel G) :
    ∑ x : SA G, saOcc p P x = G.H := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_saOcc_act]
  exact sum_all_stateOcc_eq_H p P

def valAt {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c : Loss G)
    (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩) : ℝ :=
  ∑ a : G.Act, p.prob ⟨k, hk⟩ s a *
    (c (⟨⟨k, hk⟩, s⟩, a) +
      if hnext : k + 1 < G.H then
        ∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v
      else 0)
termination_by G.H - k

def qVal {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c : Loss G)
    (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩) (a : G.Act) : ℝ :=
  c (⟨⟨k, hk⟩, s⟩, a) +
    if hnext : k + 1 < G.H then
      ∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v
    else 0

lemma valAt_eq_sum_qVal {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c : Loss G)
    (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩) :
    valAt p P c k hk s = ∑ a : G.Act, p.prob ⟨k, hk⟩ s a * qVal p P c k hk s a := by
  rw [valAt]
  rfl

def advAt {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c : Loss G) (x : SA G) : ℝ :=
  qVal p P c x.1.1.val x.1.1.isLt x.1.2 x.2 - valAt p P c x.1.1.val x.1.1.isLt x.1.2

def valS0 {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c : Loss G) : ℝ :=
  valAt p P c 0 G.hH G.s0

def transVar {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c : Loss G)
    (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act) : ℝ :=
  let μ := ∑ v : G.State ⟨k.val + 1, hk⟩, P.p k hk u a v * valAt p P c (k.val + 1) hk v
  ∑ v : G.State ⟨k.val + 1, hk⟩, P.p k hk u a v * (valAt p P c (k.val + 1) hk v - μ) ^ 2

lemma transVar_nonneg {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c : Loss G)
    (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act) :
    0 ≤ transVar p P c k hk u a := by
  apply Finset.sum_nonneg
  intro v _
  exact mul_nonneg (P.nonneg k hk u a v) (sq_nonneg _)

private lemma valAt_desc_ind {G : LayeredSpec}
    (Q : ∀ (k : ℕ), k < G.H → Prop)
    (hstep : ∀ (k : ℕ) (hk : k < G.H), (∀ (hnext : k + 1 < G.H), Q (k + 1) hnext) → Q k hk) :
    ∀ (k : ℕ) (hk : k < G.H), Q k hk := by
  have haux : ∀ d k (hk : k < G.H), G.H - k ≤ d → Q k hk := by
    intro d
    induction d with
    | zero => intro k hk h; omega
    | succ d ih =>
      intro k hk hd
      apply hstep k hk
      intro hnext
      exact ih (k + 1) hnext (by omega)
  intro k hk
  exact haux (G.H - k) k hk le_rfl

lemma valAt_add {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c1 c2 : Loss G) :
    ∀ (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩),
      valAt p P (fun x => c1 x + c2 x) k hk s = valAt p P c1 k hk s + valAt p P c2 k hk s := by
  intro k hk
  refine valAt_desc_ind
    (fun k hk => ∀ s, valAt p P (fun x => c1 x + c2 x) k hk s = valAt p P c1 k hk s + valAt p P c2 k hk s)
    ?_ k hk
  intro k hk ih s
  rw [valAt, valAt, valAt, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hnext : k + 1 < G.H
  · simp only [dif_pos hnext]
    have hsum : ∑ v : G.State ⟨k + 1, hnext⟩,
        P.p ⟨k, hk⟩ hnext s a v * valAt p P (fun x => c1 x + c2 x) (k + 1) hnext v =
        (∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c1 (k + 1) hnext v) +
        (∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c2 (k + 1) hnext v) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [ih hnext v, mul_add]
    rw [hsum]
    ring
  · simp only [dif_neg hnext, add_zero]
    ring

lemma valAt_zero {G : LayeredSpec} (p : Policy G) (P : Kernel G) :
    ∀ (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩), valAt p P (fun _ => 0) k hk s = 0 := by
  intro k hk
  refine valAt_desc_ind (fun k hk => ∀ s, valAt p P (fun _ => 0) k hk s = 0) ?_ k hk
  intro k hk ih s
  rw [valAt]
  apply Finset.sum_eq_zero
  intro a _
  by_cases hnext : k + 1 < G.H
  · simp [dif_pos hnext, ih hnext]
  · simp [dif_neg hnext]

lemma valAt_nonneg {G : LayeredSpec} (p : Policy G) (P : Kernel G) {c : Loss G}
    (hc : ∀ x, 0 ≤ c x) :
    ∀ (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩), 0 ≤ valAt p P c k hk s := by
  intro k hk
  refine valAt_desc_ind (fun k hk => ∀ s, 0 ≤ valAt p P c k hk s) ?_ k hk
  intro k hk ih s
  rw [valAt]
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg (p.nonneg ⟨k, hk⟩ s a)
  apply add_nonneg (hc _)
  by_cases hnext : k + 1 < G.H
  · rw [dif_pos hnext]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (P.nonneg ⟨k, hk⟩ hnext s a v) (ih hnext v)
  · rw [dif_neg hnext]

lemma abs_valAt_le {G : LayeredSpec} (p : Policy G) (P : Kernel G) {c : Loss G} {M : ℝ}
    (hc : ∀ x, |c x| ≤ M) :
    ∀ (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩),
      |valAt p P c k hk s| ≤ ((G.H - k : ℕ) : ℝ) * M := by
  intro k hk
  refine valAt_desc_ind (fun k hk => ∀ s, |valAt p P c k hk s| ≤ ((G.H - k : ℕ) : ℝ) * M) ?_ k hk
  intro k hk ih s
  rw [valAt]
  calc
    |∑ a : G.Act, p.prob ⟨k, hk⟩ s a * qVal p P c k hk s a|
        ≤ ∑ a : G.Act, |p.prob ⟨k, hk⟩ s a * qVal p P c k hk s a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : G.Act, p.prob ⟨k, hk⟩ s a * (((G.H - k : ℕ) : ℝ) * M) := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul, abs_of_nonneg (p.nonneg ⟨k, hk⟩ s a)]
      apply mul_le_mul_of_nonneg_left _ (p.nonneg ⟨k, hk⟩ s a)
      dsimp [qVal]
      by_cases hnext : k + 1 < G.H
      · rw [dif_pos hnext]
        have htail :
            |∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v| ≤
            ((G.H - (k + 1) : ℕ) : ℝ) * M := by
          calc
            |∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v|
                ≤ ∑ v : G.State ⟨k + 1, hnext⟩,
                    |P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ v : G.State ⟨k + 1, hnext⟩,
                    P.p ⟨k, hk⟩ hnext s a v * (((G.H - (k + 1) : ℕ) : ℝ) * M) := by
              apply Finset.sum_le_sum
              intro v _
              rw [abs_mul, abs_of_nonneg (P.nonneg ⟨k, hk⟩ hnext s a v)]
              exact mul_le_mul_of_nonneg_left (ih hnext v) (P.nonneg ⟨k, hk⟩ hnext s a v)
            _ = ((G.H - (k + 1) : ℕ) : ℝ) * M := by
              rw [← Finset.sum_mul, P.sum_one ⟨k, hk⟩ hnext s a, one_mul]
        have hsub : ((G.H - k : ℕ) : ℝ) = 1 + ((G.H - (k + 1) : ℕ) : ℝ) := by
          have : G.H - k = 1 + (G.H - (k + 1)) := by omega
          exact_mod_cast this
        calc
          |c (⟨⟨k, hk⟩, s⟩, a) +
              ∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v|
              ≤ |c (⟨⟨k, hk⟩, s⟩, a)| +
                |∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v| :=
            abs_add_le _ _
          _ ≤ M + ((G.H - (k + 1) : ℕ) : ℝ) * M := add_le_add (hc _) htail
          _ = ((G.H - k : ℕ) : ℝ) * M := by rw [hsub]; ring
      · rw [dif_neg hnext, add_zero]
        have hsub : G.H - k = 1 := by omega
        rw [hsub]
        simpa using hc (⟨⟨k, hk⟩, s⟩, a)
    _ = ((G.H - k : ℕ) : ℝ) * M := by
      rw [← Finset.sum_mul, p.sum_one ⟨k, hk⟩ s, one_mul]

lemma abs_valAt_le_H {G : LayeredSpec} (p : Policy G) (P : Kernel G) {c : Loss G}
    (hc : ∀ x, |c x| ≤ 1) (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩) :
    |valAt p P c k hk s| ≤ (G.H : ℝ) := by
  have h1 := abs_valAt_le p P hc k hk s
  have h2 : ((G.H - k : ℕ) : ℝ) ≤ (G.H : ℝ) := by exact_mod_cast Nat.sub_le G.H k
  linarith

lemma abs_qVal_le_H {G : LayeredSpec} (p : Policy G) (P : Kernel G) {c : Loss G}
    (hc : ∀ x, |c x| ≤ 1) (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩) (a : G.Act) :
    |qVal p P c k hk s a| ≤ (G.H : ℝ) := by
  dsimp [qVal]
  by_cases hnext : k + 1 < G.H
  · rw [dif_pos hnext]
    have htail :
        |∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v| ≤
        ((G.H - (k + 1) : ℕ) : ℝ) := by
      calc
        |∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v|
            ≤ ∑ v : G.State ⟨k + 1, hnext⟩,
                P.p ⟨k, hk⟩ hnext s a v * ((G.H - (k + 1) : ℕ) : ℝ) := by
          calc
            _ ≤ ∑ v, |P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ _ := by
              apply Finset.sum_le_sum
              intro v _
              rw [abs_mul, abs_of_nonneg (P.nonneg ⟨k, hk⟩ hnext s a v)]
              have hv := abs_valAt_le p P hc (k + 1) hnext v
              rw [mul_one] at hv
              exact mul_le_mul_of_nonneg_left hv (P.nonneg ⟨k, hk⟩ hnext s a v)
        _ = ((G.H - (k + 1) : ℕ) : ℝ) := by
          rw [← Finset.sum_mul, P.sum_one ⟨k, hk⟩ hnext s a, one_mul]
    have hsub : 1 + ((G.H - (k + 1) : ℕ) : ℝ) ≤ (G.H : ℝ) := by
      have : 1 + (G.H - (k + 1)) ≤ G.H := by omega
      exact_mod_cast this
    calc
      |c (⟨⟨k, hk⟩, s⟩, a) +
          ∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v|
          ≤ |c (⟨⟨k, hk⟩, s⟩, a)| +
            |∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v| :=
        abs_add_le _ _
      _ ≤ 1 + ((G.H - (k + 1) : ℕ) : ℝ) := add_le_add (hc _) htail
      _ ≤ (G.H : ℝ) := hsub
  · rw [dif_neg hnext, add_zero]
    have hH1 : (1 : ℝ) ≤ G.H := by exact_mod_cast G.hH
    linarith [hc (⟨⟨k, hk⟩, s⟩, a)]

-- ============================================================================
-- Occupancy-Value Duality, Performance Difference, and Forward VDL
-- ============================================================================

lemma sum_stateOcc_valAt {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c : Loss G) :
    ∀ (k : ℕ) (hk : k < G.H),
      ∑ s : G.State ⟨k, hk⟩, stateOcc p P k hk s * valAt p P c k hk s =
      ∑ j ∈ Finset.univ.filter (fun j : Fin G.H => k ≤ j.val),
        ∑ s : G.State j, ∑ a : G.Act, saOcc p P (⟨j, s⟩, a) * c (⟨j, s⟩, a) := by
  intro k hk
  refine valAt_desc_ind
    (fun k hk =>
      ∑ s : G.State ⟨k, hk⟩, stateOcc p P k hk s * valAt p P c k hk s =
      ∑ j ∈ Finset.univ.filter (fun j : Fin G.H => k ≤ j.val),
        ∑ s : G.State j, ∑ a : G.Act, saOcc p P (⟨j, s⟩, a) * c (⟨j, s⟩, a))
    ?_ k hk
  intro k hk ih
  have hcur :
      ∑ s : G.State ⟨k, hk⟩, stateOcc p P k hk s * valAt p P c k hk s =
      (∑ s : G.State ⟨k, hk⟩, ∑ a : G.Act, saOcc p P (⟨⟨k, hk⟩, s⟩, a) * c (⟨⟨k, hk⟩, s⟩, a)) +
      (if hnext : k + 1 < G.H then
        ∑ v : G.State ⟨k + 1, hnext⟩, stateOcc p P (k + 1) hnext v * valAt p P c (k + 1) hnext v
      else 0) := by
    have hsplit :
        (∑ s : G.State ⟨k, hk⟩, stateOcc p P k hk s * valAt p P c k hk s) =
        (∑ s : G.State ⟨k, hk⟩, ∑ a : G.Act, saOcc p P (⟨⟨k, hk⟩, s⟩, a) * c (⟨⟨k, hk⟩, s⟩, a)) +
        (∑ s : G.State ⟨k, hk⟩, ∑ a : G.Act, saOcc p P (⟨⟨k, hk⟩, s⟩, a) *
          (if hnext : k + 1 < G.H then
            ∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v
          else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      rw [valAt_eq_sum_qVal, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      simp only [qVal, saOcc]
      ring
    rw [hsplit]
    congr 1
    by_cases hnext : k + 1 < G.H
    · simp only [dif_pos hnext]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (G.State ⟨k, hk⟩)))]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      dsimp [stateOcc]
      rw [Finset.sum_mul, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [saOcc]
      ring
    · simp [dif_neg hnext]
  rw [hcur]
  have hfilt : Finset.univ.filter (fun j : Fin G.H => k ≤ j.val) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin G.H => k + 1 ≤ j.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin G.H) ∉ Finset.univ.filter (fun j : Fin G.H => k + 1 ≤ j.val) := by
    simp
  rw [hfilt, Finset.sum_insert hnotmem]
  congr 1
  by_cases hnext : k + 1 < G.H
  · rw [dif_pos hnext, ih hnext]
  · rw [dif_neg hnext]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hj1 : k + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
    omega

lemma valS0_eq_innerSA {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c : Loss G) :
    valS0 p P c = innerSA (saOcc p P) c := by
  have h0 := sum_stateOcc_valAt p P c 0 G.hH
  have hL : ∑ s : G.State ⟨0, G.hH⟩, stateOcc p P 0 G.hH s * valAt p P c 0 G.hH s = valS0 p P c := by
    simp [stateOcc, valS0]
  have hfilt : Finset.univ.filter (fun j : Fin G.H => 0 ≤ j.val) = Finset.univ := by
    ext j; simp
  rw [hL, hfilt] at h0
  rw [h0]
  simp only [innerSA, Fintype.sum_prod_type, Fintype.sum_sigma]

lemma perf_diff_lemma {G : LayeredSpec} (p1 p2 : Policy G) (P : Kernel G) (c : Loss G) :
    valS0 p1 P c - valS0 p2 P c = innerSA (saOcc p1 P) (advAt p2 P c) := by
  have hgen : ∀ (k : ℕ) (hk : k < G.H),
      ∑ s : G.State ⟨k, hk⟩, stateOcc p1 P k hk s * (valAt p1 P c k hk s - valAt p2 P c k hk s) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin G.H => k ≤ j.val),
        ∑ s : G.State j, ∑ a : G.Act, saOcc p1 P (⟨j, s⟩, a) * advAt p2 P c (⟨j, s⟩, a) := by
    intro k hk
    refine valAt_desc_ind
      (fun k hk =>
        ∑ s : G.State ⟨k, hk⟩, stateOcc p1 P k hk s * (valAt p1 P c k hk s - valAt p2 P c k hk s) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin G.H => k ≤ j.val),
          ∑ s : G.State j, ∑ a : G.Act, saOcc p1 P (⟨j, s⟩, a) * advAt p2 P c (⟨j, s⟩, a))
      ?_ k hk
    intro k hk ih
    have hstep :
        ∑ s : G.State ⟨k, hk⟩, stateOcc p1 P k hk s * (valAt p1 P c k hk s - valAt p2 P c k hk s) =
        (∑ s : G.State ⟨k, hk⟩, ∑ a : G.Act,
          saOcc p1 P (⟨⟨k, hk⟩, s⟩, a) * advAt p2 P c (⟨⟨k, hk⟩, s⟩, a)) +
        (if hnext : k + 1 < G.H then
          ∑ v : G.State ⟨k + 1, hnext⟩,
            stateOcc p1 P (k + 1) hnext v * (valAt p1 P c (k + 1) hnext v - valAt p2 P c (k + 1) hnext v)
        else 0) := by
      have h1 : ∀ s : G.State ⟨k, hk⟩,
          stateOcc p1 P k hk s * (valAt p1 P c k hk s - valAt p2 P c k hk s) =
          (∑ a : G.Act, saOcc p1 P (⟨⟨k, hk⟩, s⟩, a) * advAt p2 P c (⟨⟨k, hk⟩, s⟩, a)) +
          (∑ a : G.Act, saOcc p1 P (⟨⟨k, hk⟩, s⟩, a) *
            (qVal p1 P c k hk s a - qVal p2 P c k hk s a)) := by
        intro s
        rw [← Finset.sum_add_distrib]
        have hval1 : valAt p1 P c k hk s = ∑ a : G.Act, p1.prob ⟨k, hk⟩ s a * qVal p1 P c k hk s a :=
          valAt_eq_sum_qVal p1 P c k hk s
        have hval2 : valAt p2 P c k hk s = ∑ a : G.Act, p1.prob ⟨k, hk⟩ s a * valAt p2 P c k hk s := by
          rw [← Finset.sum_mul, p1.sum_one ⟨k, hk⟩ s, one_mul]
        rw [hval1, hval2, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp only [saOcc, advAt]
        ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      by_cases hnext : k + 1 < G.H
      · simp only [dif_pos hnext]
        have hqdiff : ∀ s a,
            qVal p1 P c k hk s a - qVal p2 P c k hk s a =
            ∑ v : G.State ⟨k + 1, hnext⟩,
              P.p ⟨k, hk⟩ hnext s a v * (valAt p1 P c (k + 1) hnext v - valAt p2 P c (k + 1) hnext v) := by
          intro s a
          simp only [qVal, dif_pos hnext]
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro v _
          ring
        simp_rw [hqdiff, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (G.State ⟨k, hk⟩)))]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        dsimp [stateOcc]
        rw [Finset.sum_mul, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        simp only [saOcc]
        ring
      · simp only [dif_neg hnext]
        apply Finset.sum_eq_zero
        intro s _
        apply Finset.sum_eq_zero
        intro a _
        simp [qVal, dif_neg hnext]
    rw [hstep]
    have hfilt : Finset.univ.filter (fun j : Fin G.H => k ≤ j.val) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin G.H => k + 1 ≤ j.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hk⟩ : Fin G.H) ∉ Finset.univ.filter (fun j : Fin G.H => k + 1 ≤ j.val) := by
      simp
    rw [hfilt, Finset.sum_insert hnotmem]
    congr 1
    by_cases hnext : k + 1 < G.H
    · rw [dif_pos hnext, ih hnext]
    · rw [dif_neg hnext]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hj1 : k + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
      omega
  have h0 := hgen 0 G.hH
  have hL : ∑ s : G.State ⟨0, G.hH⟩,
      stateOcc p1 P 0 G.hH s * (valAt p1 P c 0 G.hH s - valAt p2 P c 0 G.hH s) =
      valS0 p1 P c - valS0 p2 P c := by
    simp [stateOcc, valS0]
  have hfilt : Finset.univ.filter (fun j : Fin G.H => 0 ≤ j.val) = Finset.univ := by
    ext j; simp
  rw [hL, hfilt] at h0
  rw [h0]
  simp only [innerSA, Fintype.sum_prod_type, Fintype.sum_sigma]

-- Reachability indicators and properties
def stateInd {G : LayeredSpec} (h : Fin G.H) (s : G.State h) : Loss G :=
  fun x => if x.1 = ⟨h, s⟩ then 1 else 0

def saInd {G : LayeredSpec} (y : SA G) : Loss G :=
  fun x => if x = y then 1 else 0

def reachState {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : ℕ) (hk : k < G.H) (v : G.State ⟨k, hk⟩) (h : Fin G.H) (s : G.State h) : ℝ :=
  valAt p P (stateInd h s) k hk v

def reachSA {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : ℕ) (hk : k < G.H) (v : G.State ⟨k, hk⟩) (y : SA G) : ℝ :=
  valAt p P (saInd y) k hk v

lemma reachState_nonneg {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : ℕ) (hk : k < G.H) (v : G.State ⟨k, hk⟩) (h : Fin G.H) (s : G.State h) :
    0 ≤ reachState p P k hk v h s := by
  apply valAt_nonneg
  intro x
  dsimp [stateInd]
  split_ifs <;> norm_num

lemma reachSA_nonneg {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : ℕ) (hk : k < G.H) (v : G.State ⟨k, hk⟩) (y : SA G) :
    0 ≤ reachSA p P k hk v y := by
  apply valAt_nonneg
  intro x
  dsimp [saInd]
  split_ifs <;> norm_num

lemma valAt_eq_zero_of_lt {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c : Loss G) (m : ℕ)
    (hc : ∀ x : SA G, m ≤ x.1.1.val → c x = 0) :
    ∀ (k : ℕ) (hk : k < G.H), m ≤ k → ∀ (s : G.State ⟨k, hk⟩), valAt p P c k hk s = 0 := by
  intro k hk
  refine valAt_desc_ind (fun k hk => m ≤ k → ∀ s, valAt p P c k hk s = 0) ?_ k hk
  intro k hk ih hmk s
  rw [valAt]
  apply Finset.sum_eq_zero
  intro a _
  rw [hc (⟨⟨k, hk⟩, s⟩, a) hmk, zero_add]
  by_cases hnext : k + 1 < G.H
  · rw [dif_pos hnext]
    have hsum : ∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt p P c (k + 1) hnext v = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      rw [ih hnext (by omega) v, mul_zero]
    rw [hsum, mul_zero]
  · simp [dif_neg hnext]

lemma reachState_self {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (h : Fin G.H) (v s : G.State h) :
    reachState p P h.val h.isLt v h s = if v = s then 1 else 0 := by
  unfold reachState
  rw [valAt]
  have htail : ∀ (a : G.Act),
      (if hnext : h.val + 1 < G.H then
        ∑ w : G.State ⟨h.val + 1, hnext⟩,
          P.p h hnext v a w * valAt p P (stateInd h s) (h.val + 1) hnext w
      else 0) = 0 := by
    intro a
    by_cases hnext : h.val + 1 < G.H
    · rw [dif_pos hnext]
      apply Finset.sum_eq_zero
      intro w _
      have hz : valAt p P (stateInd h s) (h.val + 1) hnext w = 0 := by
        apply valAt_eq_zero_of_lt p P (stateInd h s) (h.val + 1)
        · intro x hx
          dsimp [stateInd]
          rw [if_neg]
          intro heq
          have : x.1.1.val = h.val := congrArg (fun z : FullState G => z.1.val) heq
          omega
        · exact le_rfl
      rw [hz, mul_zero]
    · rw [dif_neg hnext]
  simp_rw [htail, add_zero]
  have hind : ∀ a : G.Act, stateInd h s (⟨h, v⟩, a) = if v = s then 1 else 0 := by
    intro a
    dsimp [stateInd]
    by_cases hvs : v = s
    · subst hvs; simp
    · rw [if_neg hvs, if_neg]
      intro heq
      have := eq_of_heq (Sigma.mk.inj heq).2
      exact hvs this
  simp_rw [hind, ← Finset.sum_mul, p.sum_one h v, one_mul]

lemma reachState_step {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : ℕ) (hk : k < G.H) (h : Fin G.H) (hkh : k < h.val)
    (v : G.State ⟨k, hk⟩) (s : G.State h) :
    reachState p P k hk v h s =
    ∑ a : G.Act, p.prob ⟨k, hk⟩ v a *
      ∑ w : G.State ⟨k + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hkh) h.isLt⟩,
        P.p ⟨k, hk⟩ (lt_of_le_of_lt (Nat.succ_le_of_lt hkh) h.isLt) v a w *
        reachState p P (k + 1) (lt_of_le_of_lt (Nat.succ_le_of_lt hkh) h.isLt) w h s := by
  have hnext : k + 1 < G.H := lt_of_le_of_lt (Nat.succ_le_of_lt hkh) h.isLt
  unfold reachState
  rw [valAt]
  apply Finset.sum_congr rfl
  intro a _
  have hc0 : stateInd h s (⟨⟨k, hk⟩, v⟩, a) = 0 := by
    dsimp [stateInd]
    rw [if_neg]
    intro heq
    have : k = h.val := congrArg (fun z : FullState G => z.1.val) heq
    omega
  rw [hc0, zero_add, dif_pos hnext]

lemma reachSA_self {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (j : Fin G.H) (v u : G.State j) (b : G.Act) :
    reachSA p P j.val j.isLt v (⟨j, u⟩, b) = if v = u then p.prob j u b else 0 := by
  unfold reachSA
  rw [valAt]
  have htail : ∀ (a : G.Act),
      (if hnext : j.val + 1 < G.H then
        ∑ w : G.State ⟨j.val + 1, hnext⟩,
          P.p j hnext v a w * valAt p P (saInd (⟨j, u⟩, b)) (j.val + 1) hnext w
      else 0) = 0 := by
    intro a
    by_cases hnext : j.val + 1 < G.H
    · rw [dif_pos hnext]
      apply Finset.sum_eq_zero
      intro w _
      have hz : valAt p P (saInd (⟨j, u⟩, b)) (j.val + 1) hnext w = 0 := by
        apply valAt_eq_zero_of_lt p P (saInd (⟨j, u⟩, b)) (j.val + 1)
        · intro x hx
          dsimp [saInd]
          rw [if_neg]
          intro heq
          have : x.1.1.val = j.val := congrArg (fun z : SA G => z.1.1.val) heq
          omega
        · exact le_rfl
      rw [hz, mul_zero]
    · rw [dif_neg hnext]
  simp_rw [htail, add_zero]
  by_cases hvu : v = u
  · subst hvu
    rw [if_pos rfl]
    have hsum : ∑ a : G.Act, p.prob j v a * saInd (⟨j, v⟩, b) (⟨j, v⟩, a) =
        ∑ a : G.Act, if a = b then p.prob j v a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      dsimp [saInd]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab, if_neg, mul_zero]
        intro heq
        exact hab (Prod.mk.inj heq).2
    rw [hsum, Finset.sum_ite_eq']
    simp
  · rw [if_neg hvu]
    apply Finset.sum_eq_zero
    intro a _
    dsimp [saInd]
    rw [if_neg, mul_zero]
    intro heq
    have h1 := (Prod.mk.inj heq).1
    have h2 := eq_of_heq (Sigma.mk.inj h1).2
    exact hvu h2

lemma reachSA_step {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : ℕ) (hk : k < G.H) (y : SA G) (hky : k < y.1.1.val) (v : G.State ⟨k, hk⟩) :
    reachSA p P k hk v y =
    ∑ a : G.Act, p.prob ⟨k, hk⟩ v a *
      ∑ w : G.State ⟨k + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hky) y.1.1.isLt⟩,
        P.p ⟨k, hk⟩ (lt_of_le_of_lt (Nat.succ_le_of_lt hky) y.1.1.isLt) v a w *
        reachSA p P (k + 1) (lt_of_le_of_lt (Nat.succ_le_of_lt hky) y.1.1.isLt) w y := by
  have hnext : k + 1 < G.H := lt_of_le_of_lt (Nat.succ_le_of_lt hky) y.1.1.isLt
  unfold reachSA
  rw [valAt]
  apply Finset.sum_congr rfl
  intro a _
  have hc0 : saInd y (⟨⟨k, hk⟩, v⟩, a) = 0 := by
    dsimp [saInd]
    rw [if_neg]
    intro heq
    have : k = y.1.1.val := congrArg (fun z : SA G => z.1.1.val) heq
    omega
  rw [hc0, zero_add, dif_pos hnext]

lemma reachState_s0 {G : LayeredSpec} (p : Policy G) (P : Kernel G) (h : Fin G.H) (s : G.State h) :
    reachState p P 0 G.hH G.s0 h s = stateOcc p P h.val h.isLt s := by
  change valS0 p P (stateInd h s) = stateOcc p P h.val h.isLt s
  rw [valS0_eq_innerSA]
  simp only [innerSA, stateInd, Fintype.sum_prod_type]
  have hrew : ∑ x : FullState G, ∑ a : G.Act, saOcc p P (x, a) * (if x = ⟨h, s⟩ then 1 else 0) =
      ∑ x : FullState G, if x = ⟨h, s⟩ then stateOccFull p P x else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x = ⟨h, s⟩
    · simp [hx, sum_saOcc_act]
    · simp [hx]
  rw [hrew, Finset.sum_ite_eq']
  simp [stateOccFull]

lemma reachSA_s0 {G : LayeredSpec} (p : Policy G) (P : Kernel G) (y : SA G) :
    reachSA p P 0 G.hH G.s0 y = saOcc p P y := by
  change valS0 p P (saInd y) = saOcc p P y
  rw [valS0_eq_innerSA]
  simp only [innerSA, saInd]
  have hrew : ∑ x : SA G, saOcc p P x * (if x = y then 1 else 0) =
      ∑ x : SA G, if x = y then saOcc p P x else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x = y <;> simp [hx]
  rw [hrew, Finset.sum_ite_eq']
  simp

lemma sum_reachState_eq_one {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (h : Fin G.H) :
    ∀ (k : ℕ) (hk : k < G.H), k ≤ h.val →
      ∀ (v : G.State ⟨k, hk⟩), ∑ s : G.State h, reachState p P k hk v h s = 1 := by
  intro k hk
  refine valAt_desc_ind (fun k hk => k ≤ h.val → ∀ v, ∑ s : G.State h, reachState p P k hk v h s = 1)
    ?_ k hk
  intro k hk ih hkh v
  rcases eq_or_lt_of_le hkh with hEq | hLt
  · have hfin : (⟨k, hk⟩ : Fin G.H) = h := Fin.ext hEq
    subst hfin
    have hself : ∀ s : G.State ⟨k, hk⟩, reachState p P k hk v ⟨k, hk⟩ s = if v = s then 1 else 0 :=
      fun s => reachState_self p P ⟨k, hk⟩ v s
    simp_rw [hself]
    rw [Finset.sum_ite_eq]
    simp
  · have hnext : k + 1 < G.H := lt_of_le_of_lt (Nat.succ_le_of_lt hLt) h.isLt
    simp_rw [reachState_step p P k hk h hLt v]
    rw [Finset.sum_comm]
    have hinner : ∀ a : G.Act,
        ∑ s : G.State h, p.prob ⟨k, hk⟩ v a *
          ∑ w : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext v a w * reachState p P (k + 1) hnext w h s =
        p.prob ⟨k, hk⟩ v a := by
      intro a
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h2 : ∀ w : G.State ⟨k + 1, hnext⟩,
          ∑ s : G.State h, P.p ⟨k, hk⟩ hnext v a w * reachState p P (k + 1) hnext w h s =
          P.p ⟨k, hk⟩ hnext v a w := by
        intro w
        rw [← Finset.mul_sum, ih hnext (Nat.succ_le_of_lt hLt) w, mul_one]
      simp_rw [h2, P.sum_one ⟨k, hk⟩ hnext v a, mul_one]
    simp_rw [hinner, p.sum_one ⟨k, hk⟩ v]

lemma reachState_le_one {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : ℕ) (hk : k < G.H) (h : Fin G.H) (hkh : k ≤ h.val)
    (v : G.State ⟨k, hk⟩) (s : G.State h) :
    reachState p P k hk v h s ≤ 1 := by
  calc reachState p P k hk v h s ≤ ∑ s' : G.State h, reachState p P k hk v h s' :=
        Finset.single_le_sum (fun s' _ => reachState_nonneg p P k hk v h s') (Finset.mem_univ s)
    _ = 1 := sum_reachState_eq_one p P h k hk hkh v

lemma sum_reachSA_eq_one {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (j : Fin G.H) :
    ∀ (k : ℕ) (hk : k < G.H), k ≤ j.val →
      ∀ (v : G.State ⟨k, hk⟩),
        ∑ u : G.State j, ∑ b : G.Act, reachSA p P k hk v (⟨j, u⟩, b) = 1 := by
  intro k hk
  refine valAt_desc_ind
    (fun k hk => k ≤ j.val → ∀ v, ∑ u : G.State j, ∑ b : G.Act, reachSA p P k hk v (⟨j, u⟩, b) = 1)
    ?_ k hk
  intro k hk ih hkj v
  rcases eq_or_lt_of_le hkj with hEq | hLt
  · have hfin : (⟨k, hk⟩ : Fin G.H) = j := Fin.ext hEq
    subst hfin
    have h1 : ∀ u : G.State ⟨k, hk⟩,
        ∑ b : G.Act, reachSA p P k hk v (⟨⟨k, hk⟩, u⟩, b) = if v = u then 1 else 0 := by
      intro u
      have hself : ∀ b : G.Act, reachSA p P k hk v (⟨⟨k, hk⟩, u⟩, b) =
          if v = u then p.prob ⟨k, hk⟩ u b else 0 :=
        fun b => reachSA_self p P ⟨k, hk⟩ v u b
      simp_rw [hself]
      by_cases hvu : v = u
      · subst hvu; simp [p.sum_one]
      · simp [hvu]
    simp_rw [h1]
    rw [Finset.sum_ite_eq]
    simp
  · have hnext : k + 1 < G.H := lt_of_le_of_lt (Nat.succ_le_of_lt hLt) j.isLt
    have hexp :
        ∑ u : G.State j, ∑ b : G.Act, reachSA p P k hk v (⟨j, u⟩, b) =
        ∑ u : G.State j, ∑ b : G.Act, ∑ a : G.Act, p.prob ⟨k, hk⟩ v a *
          ∑ w : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext v a w *
            reachSA p P (k + 1) hnext w (⟨j, u⟩, b) := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro b _
      exact reachSA_step p P k hk (⟨j, u⟩, b) hLt v
    rw [hexp]
    have hswap :
        ∑ u : G.State j, ∑ b : G.Act, ∑ a : G.Act, p.prob ⟨k, hk⟩ v a *
          ∑ w : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext v a w *
            reachSA p P (k + 1) hnext w (⟨j, u⟩, b) =
        ∑ a : G.Act, p.prob ⟨k, hk⟩ v a *
          ∑ w : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext v a w *
            ∑ u : G.State j, ∑ b : G.Act, reachSA p P (k + 1) hnext w (⟨j, u⟩, b) := by
      conv_lhs =>
        arg 2; ext u
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [← Finset.mul_sum]
      congr 1
      conv_lhs =>
        arg 2; ext u
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      simp_rw [← Finset.mul_sum]
    rw [hswap]
    have h1 : ∀ w : G.State ⟨k + 1, hnext⟩,
        ∑ u : G.State j, ∑ b : G.Act, reachSA p P (k + 1) hnext w (⟨j, u⟩, b) = 1 :=
      ih hnext (Nat.succ_le_of_lt hLt)
    simp_rw [h1, mul_one, P.sum_one ⟨k, hk⟩ hnext v, mul_one, p.sum_one ⟨k, hk⟩ v]

lemma sum_occ_reachSA_eq_saOcc {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : Fin G.H) (hk1 : k.val + 1 < G.H) (y : SA G) (hky : k.val + 1 ≤ y.1.1.val) :
    ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
      saOcc p P (⟨k, u⟩, a) * P.p k hk1 u a v * reachSA p P (k.val + 1) hk1 v y = saOcc p P y := by
  rcases y with ⟨⟨jy, sy⟩, ay⟩
  have h1 :
      ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
        saOcc p P (⟨k, u⟩, a) * P.p k hk1 u a v * reachSA p P (k.val + 1) hk1 v (⟨jy, sy⟩, ay) =
      ∑ v : G.State ⟨k.val + 1, hk1⟩,
        stateOcc p P (k.val + 1) hk1 v * valAt p P (saInd (⟨jy, sy⟩, ay)) (k.val + 1) hk1 v := by
    conv_lhs =>
      arg 2; ext u
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    dsimp [stateOcc, reachSA]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    simp only [saOcc]
  rw [h1, sum_stateOcc_valAt p P (saInd (⟨jy, sy⟩, ay)) (k.val + 1) hk1]
  have hsum :
      ∑ j ∈ Finset.univ.filter (fun j : Fin G.H => k.val + 1 ≤ j.val),
        ∑ s : G.State j, ∑ a : G.Act, saOcc p P (⟨j, s⟩, a) * saInd (⟨jy, sy⟩, ay) (⟨j, s⟩, a) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin G.H => k.val + 1 ≤ j.val),
        if j = jy then saOcc p P (⟨jy, sy⟩, ay) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = jy
    · subst hj
      rw [if_pos rfl]
      have hinner :
          ∑ s : G.State j, ∑ a : G.Act, saOcc p P (⟨j, s⟩, a) * saInd (⟨j, sy⟩, ay) (⟨j, s⟩, a) =
          ∑ s : G.State j, if s = sy then saOcc p P (⟨j, sy⟩, ay) else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : s = sy
        · subst hs
          rw [if_pos rfl]
          have ha : ∑ a : G.Act, saOcc p P (⟨j, s⟩, a) * saInd (⟨j, s⟩, ay) (⟨j, s⟩, a) =
              ∑ a : G.Act, if a = ay then saOcc p P (⟨j, s⟩, a) else 0 := by
            apply Finset.sum_congr rfl
            intro a _
            dsimp [saInd]
            by_cases hab : a = ay
            · subst hab; simp
            · rw [if_neg hab, if_neg, mul_zero]
              intro heq
              exact hab (Prod.mk.inj heq).2
          rw [ha, Finset.sum_ite_eq']
          simp
        · rw [if_neg hs]
          apply Finset.sum_eq_zero
          intro a _
          dsimp [saInd]
          rw [if_neg, mul_zero]
          intro heq
          have h1 := (Prod.mk.inj heq).1
          have h2 := eq_of_heq (Sigma.mk.inj h1).2
          exact hs h2
      rw [hinner, Finset.sum_ite_eq']
      simp
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro s _
      apply Finset.sum_eq_zero
      intro a _
      dsimp [saInd]
      rw [if_neg, mul_zero]
      intro heq
      have h1 := congrArg (fun z : SA G => z.1.1) heq
      exact hj h1
  rw [hsum, Finset.sum_ite_eq']
  simp [hky]

-- Forward Value Difference Lemma
lemma forward_vdl_general {G : LayeredSpec} (p : Policy G) (P1 P2 : Kernel G) (c : Loss G) :
    ∀ (k : ℕ) (hk : k < G.H) (v : G.State ⟨k, hk⟩),
      valAt p P1 c k hk v - valAt p P2 c k hk v =
      ∑ j : Fin G.H,
        if hkj : k ≤ j.val ∧ j.val + 1 < G.H then
          ∑ u : G.State j, ∑ a : G.Act,
            reachSA p P1 k hk v (⟨j, u⟩, a) *
              ∑ w : G.State ⟨j.val + 1, hkj.2⟩,
                (P1.p j hkj.2 u a w - P2.p j hkj.2 u a w) * valAt p P2 c (j.val + 1) hkj.2 w
        else 0 := by
  intro k hk
  refine valAt_desc_ind
    (fun k hk => ∀ v : G.State ⟨k, hk⟩,
      valAt p P1 c k hk v - valAt p P2 c k hk v =
      ∑ j : Fin G.H,
        if hkj : k ≤ j.val ∧ j.val + 1 < G.H then
          ∑ u : G.State j, ∑ a : G.Act,
            reachSA p P1 k hk v (⟨j, u⟩, a) *
              ∑ w : G.State ⟨j.val + 1, hkj.2⟩,
                (P1.p j hkj.2 u a w - P2.p j hkj.2 u a w) * valAt p P2 c (j.val + 1) hkj.2 w
        else 0)
    ?_ k hk
  intro k hk ih v
  rw [valAt, valAt, ← Finset.sum_sub_distrib]
  by_cases hnext : k + 1 < G.H
  · have hstep :
        ∑ a : G.Act,
          (p.prob ⟨k, hk⟩ v a *
            (c (⟨⟨k, hk⟩, v⟩, a) + ∑ w : G.State ⟨k + 1, hnext⟩,
              P1.p ⟨k, hk⟩ hnext v a w * valAt p P1 c (k + 1) hnext w) -
           p.prob ⟨k, hk⟩ v a *
            (c (⟨⟨k, hk⟩, v⟩, a) + ∑ w : G.State ⟨k + 1, hnext⟩,
              P2.p ⟨k, hk⟩ hnext v a w * valAt p P2 c (k + 1) hnext w)) =
        (∑ a : G.Act, p.prob ⟨k, hk⟩ v a *
          ∑ w : G.State ⟨k + 1, hnext⟩,
            (P1.p ⟨k, hk⟩ hnext v a w - P2.p ⟨k, hk⟩ hnext v a w) *
              valAt p P2 c (k + 1) hnext w) +
        (∑ a : G.Act, p.prob ⟨k, hk⟩ v a *
          ∑ w : G.State ⟨k + 1, hnext⟩,
            P1.p ⟨k, hk⟩ hnext v a w *
              (valAt p P1 c (k + 1) hnext w - valAt p P2 c (k + 1) hnext w)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hsub :
          (c (⟨⟨k, hk⟩, v⟩, a) + ∑ w : G.State ⟨k + 1, hnext⟩,
            P1.p ⟨k, hk⟩ hnext v a w * valAt p P1 c (k + 1) hnext w) -
          (c (⟨⟨k, hk⟩, v⟩, a) + ∑ w : G.State ⟨k + 1, hnext⟩,
            P2.p ⟨k, hk⟩ hnext v a w * valAt p P2 c (k + 1) hnext w) =
          ∑ w : G.State ⟨k + 1, hnext⟩,
            ((P1.p ⟨k, hk⟩ hnext v a w - P2.p ⟨k, hk⟩ hnext v a w) * valAt p P2 c (k + 1) hnext w +
             P1.p ⟨k, hk⟩ hnext v a w * (valAt p P1 c (k + 1) hnext w - valAt p P2 c (k + 1) hnext w)) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro w _
        ring
      rw [← mul_sub, hsub]
    simp only [dif_pos hnext]
    rw [hstep]
    have htail :
        (∑ a : G.Act, p.prob ⟨k, hk⟩ v a *
          ∑ w : G.State ⟨k + 1, hnext⟩,
            P1.p ⟨k, hk⟩ hnext v a w *
              (valAt p P1 c (k + 1) hnext w - valAt p P2 c (k + 1) hnext w)) =
        ∑ j : Fin G.H,
          if hkj : k + 1 ≤ j.val ∧ j.val + 1 < G.H then
            ∑ u : G.State j, ∑ b : G.Act,
              reachSA p P1 k hk v (⟨j, u⟩, b) *
                ∑ z : G.State ⟨j.val + 1, hkj.2⟩,
                  (P1.p j hkj.2 u b z - P2.p j hkj.2 u b z) * valAt p P2 c (j.val + 1) hkj.2 z
          else 0 := by
      have hih :
          (∑ a : G.Act, p.prob ⟨k, hk⟩ v a *
            ∑ w : G.State ⟨k + 1, hnext⟩,
              P1.p ⟨k, hk⟩ hnext v a w *
                (valAt p P1 c (k + 1) hnext w - valAt p P2 c (k + 1) hnext w)) =
          ∑ a : G.Act, ∑ w : G.State ⟨k + 1, hnext⟩, ∑ j : Fin G.H,
            p.prob ⟨k, hk⟩ v a * (P1.p ⟨k, hk⟩ hnext v a w *
              if hkj : k + 1 ≤ j.val ∧ j.val + 1 < G.H then
                ∑ u : G.State j, ∑ b : G.Act,
                  reachSA p P1 (k + 1) hnext w (⟨j, u⟩, b) *
                    ∑ z : G.State ⟨j.val + 1, hkj.2⟩,
                      (P1.p j hkj.2 u b z - P2.p j hkj.2 u b z) * valAt p P2 c (j.val + 1) hkj.2 z
              else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [ih hnext w, Finset.mul_sum, Finset.mul_sum]
      rw [hih]
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hkj : k + 1 ≤ j.val ∧ j.val + 1 < G.H
      · simp only [dif_pos hkj]
        have hlt : k < j.val := Nat.lt_of_succ_le hkj.1
        have hstepR :
            (∑ u : G.State j, ∑ b : G.Act,
              reachSA p P1 k hk v (⟨j, u⟩, b) *
                ∑ z : G.State ⟨j.val + 1, hkj.2⟩,
                  (P1.p j hkj.2 u b z - P2.p j hkj.2 u b z) * valAt p P2 c (j.val + 1) hkj.2 z) =
            ∑ u : G.State j, ∑ b : G.Act,
              (∑ a : G.Act, p.prob ⟨k, hk⟩ v a *
                ∑ w : G.State ⟨k + 1, hnext⟩, P1.p ⟨k, hk⟩ hnext v a w *
                  reachSA p P1 (k + 1) hnext w (⟨j, u⟩, b)) *
                ∑ z : G.State ⟨j.val + 1, hkj.2⟩,
                  (P1.p j hkj.2 u b z - P2.p j hkj.2 u b z) * valAt p P2 c (j.val + 1) hkj.2 z := by
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro b _
          rw [reachSA_step p P1 k hk (⟨j, u⟩, b) hlt v]
        rw [hstepR]
        let Z : G.State j → G.Act → ℝ := fun u b =>
          ∑ z : G.State ⟨j.val + 1, hkj.2⟩,
            (P1.p j hkj.2 u b z - P2.p j hkj.2 u b z) * valAt p P2 c (j.val + 1) hkj.2 z
        change (∑ a : G.Act, ∑ w : G.State ⟨k + 1, hnext⟩,
            p.prob ⟨k, hk⟩ v a * (P1.p ⟨k, hk⟩ hnext v a w *
              ∑ u : G.State j, ∑ b : G.Act, reachSA p P1 (k + 1) hnext w (⟨j, u⟩, b) * Z u b)) =
          ∑ u : G.State j, ∑ b : G.Act,
            (∑ a : G.Act, p.prob ⟨k, hk⟩ v a *
              ∑ w : G.State ⟨k + 1, hnext⟩, P1.p ⟨k, hk⟩ hnext v a w *
                reachSA p P1 (k + 1) hnext w (⟨j, u⟩, b)) * Z u b
        have hL_exp :
            (∑ a : G.Act, ∑ w : G.State ⟨k + 1, hnext⟩,
              p.prob ⟨k, hk⟩ v a * (P1.p ⟨k, hk⟩ hnext v a w *
                ∑ u : G.State j, ∑ b : G.Act, reachSA p P1 (k + 1) hnext w (⟨j, u⟩, b) * Z u b)) =
            ∑ a : G.Act, ∑ w : G.State ⟨k + 1, hnext⟩, ∑ u : G.State j, ∑ b : G.Act,
              p.prob ⟨k, hk⟩ v a * P1.p ⟨k, hk⟩ hnext v a w *
                reachSA p P1 (k + 1) hnext w (⟨j, u⟩, b) * Z u b := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro w _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _; ring
        have hR_exp :
            (∑ u : G.State j, ∑ b : G.Act,
              (∑ a : G.Act, p.prob ⟨k, hk⟩ v a *
                ∑ w : G.State ⟨k + 1, hnext⟩, P1.p ⟨k, hk⟩ hnext v a w *
                  reachSA p P1 (k + 1) hnext w (⟨j, u⟩, b)) * Z u b) =
            ∑ u : G.State j, ∑ b : G.Act, ∑ a : G.Act, ∑ w : G.State ⟨k + 1, hnext⟩,
              p.prob ⟨k, hk⟩ v a * P1.p ⟨k, hk⟩ hnext v a w *
                reachSA p P1 (k + 1) hnext w (⟨j, u⟩, b) * Z u b := by
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _
          rw [← Finset.sum_mul]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w _; ring
        rw [hL_exp, hR_exp]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext w; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext u
          rw [Finset.sum_comm]
          arg 2; ext w
          rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext u
          rw [Finset.sum_comm]
      · simp [dif_neg hkj]
    rw [htail]
    have hhead :
        (∑ a : G.Act, p.prob ⟨k, hk⟩ v a *
          ∑ w : G.State ⟨k + 1, hnext⟩,
            (P1.p ⟨k, hk⟩ hnext v a w - P2.p ⟨k, hk⟩ hnext v a w) *
              valAt p P2 c (k + 1) hnext w) =
        ∑ u : G.State ⟨k, hk⟩, ∑ a : G.Act,
          reachSA p P1 k hk v (⟨⟨k, hk⟩, u⟩, a) *
            ∑ w : G.State ⟨k + 1, hnext⟩,
              (P1.p ⟨k, hk⟩ hnext u a w - P2.p ⟨k, hk⟩ hnext u a w) *
                valAt p P2 c (k + 1) hnext w := by
      have hrew : ∀ u : G.State ⟨k, hk⟩,
          (∑ a : G.Act, reachSA p P1 k hk v (⟨⟨k, hk⟩, u⟩, a) *
            ∑ w : G.State ⟨k + 1, hnext⟩,
              (P1.p ⟨k, hk⟩ hnext u a w - P2.p ⟨k, hk⟩ hnext u a w) *
                valAt p P2 c (k + 1) hnext w) =
          if v = u then
            ∑ a : G.Act, p.prob ⟨k, hk⟩ u a *
              ∑ w : G.State ⟨k + 1, hnext⟩,
                (P1.p ⟨k, hk⟩ hnext u a w - P2.p ⟨k, hk⟩ hnext u a w) *
                  valAt p P2 c (k + 1) hnext w
          else 0 := by
        intro u
        have hself : ∀ a : G.Act, reachSA p P1 k hk v (⟨⟨k, hk⟩, u⟩, a) =
            if v = u then p.prob ⟨k, hk⟩ u a else 0 :=
          fun a => reachSA_self p P1 ⟨k, hk⟩ v u a
        simp_rw [hself]
        by_cases hvu : v = u
        · subst hvu; simp
        · simp [hvu]
      simp_rw [hrew]
      rw [Finset.sum_ite_eq]
      simp
    rw [hhead]
    have hcomb :
        (∑ j : Fin G.H,
          if hkj : k ≤ j.val ∧ j.val + 1 < G.H then
            ∑ u : G.State j, ∑ a : G.Act,
              reachSA p P1 k hk v (⟨j, u⟩, a) *
                ∑ w : G.State ⟨j.val + 1, hkj.2⟩,
                  (P1.p j hkj.2 u a w - P2.p j hkj.2 u a w) * valAt p P2 c (j.val + 1) hkj.2 w
          else 0) =
        (∑ u : G.State ⟨k, hk⟩, ∑ a : G.Act,
          reachSA p P1 k hk v (⟨⟨k, hk⟩, u⟩, a) *
            ∑ w : G.State ⟨k + 1, hnext⟩,
              (P1.p ⟨k, hk⟩ hnext u a w - P2.p ⟨k, hk⟩ hnext u a w) *
                valAt p P2 c (k + 1) hnext w) +
        (∑ j : Fin G.H,
          if hkj : k + 1 ≤ j.val ∧ j.val + 1 < G.H then
            ∑ u : G.State j, ∑ a : G.Act,
              reachSA p P1 k hk v (⟨j, u⟩, a) *
                ∑ w : G.State ⟨j.val + 1, hkj.2⟩,
                  (P1.p j hkj.2 u a w - P2.p j hkj.2 u a w) * valAt p P2 c (j.val + 1) hkj.2 w
          else 0) := by
      have hsingle :
          (∑ u : G.State ⟨k, hk⟩, ∑ a : G.Act,
            reachSA p P1 k hk v (⟨⟨k, hk⟩, u⟩, a) *
              ∑ w : G.State ⟨k + 1, hnext⟩,
                (P1.p ⟨k, hk⟩ hnext u a w - P2.p ⟨k, hk⟩ hnext u a w) *
                  valAt p P2 c (k + 1) hnext w) =
          ∑ j : Fin G.H,
            if hj : j = ⟨k, hk⟩ then
              ∑ u : G.State j, ∑ a : G.Act,
                reachSA p P1 k hk v (⟨j, u⟩, a) *
                  ∑ w : G.State ⟨j.val + 1, by subst hj; exact hnext⟩,
                    (P1.p j (by subst hj; exact hnext) u a w -
                     P2.p j (by subst hj; exact hnext) u a w) *
                      valAt p P2 c (j.val + 1) (by subst hj; exact hnext) w
            else 0 := by
        simp
      rw [hsingle, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hjeq : j = ⟨k, hk⟩
      · subst hjeq
        have h1 : k ≤ k ∧ k + 1 < G.H := ⟨le_rfl, hnext⟩
        have h2 : ¬ (k + 1 ≤ k ∧ k + 1 < G.H) := by omega
        rw [dif_pos h1, dif_pos rfl, dif_neg h2, add_zero]
      · have hjne : j.val ≠ k := fun h => hjeq (Fin.ext h)
        by_cases hkj : k + 1 ≤ j.val ∧ j.val + 1 < G.H
        · have hkj' : k ≤ j.val ∧ j.val + 1 < G.H := ⟨by omega, hkj.2⟩
          rw [dif_pos hkj', dif_neg hjeq, dif_pos hkj, zero_add]
        · have hkj' : ¬ (k ≤ j.val ∧ j.val + 1 < G.H) := by omega
          rw [dif_neg hkj', dif_neg hjeq, dif_neg hkj, add_zero]
    exact hcomb.symm
  · simp only [dif_neg hnext, add_zero, sub_self, Finset.sum_const_zero]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hfalse : ¬ (k ≤ j.val ∧ j.val + 1 < G.H) := by omega
    rw [dif_neg hfalse]

lemma forward_vdl_s0 {G : LayeredSpec} (p : Policy G) (P1 P2 : Kernel G) (c : Loss G) :
    valS0 p P1 c - valS0 p P2 c =
    ∑ j : Fin G.H,
      if hj : j.val + 1 < G.H then
        ∑ u : G.State j, ∑ a : G.Act,
          saOcc p P1 (⟨j, u⟩, a) *
            ∑ w : G.State ⟨j.val + 1, hj⟩,
              (P1.p j hj u a w - P2.p j hj u a w) * valAt p P2 c (j.val + 1) hj w
      else 0 := by
  have h0 := forward_vdl_general p P1 P2 c 0 G.hH G.s0
  rw [valS0, valS0, h0]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val + 1 < G.H
  · have h0j : 0 ≤ j.val ∧ j.val + 1 < G.H := ⟨Nat.zero_le _, hj⟩
    rw [dif_pos h0j, dif_pos hj]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro a _
    rw [reachSA_s0]
  · have h0j : ¬ (0 ≤ j.val ∧ j.val + 1 < G.H) := fun h => hj h.2
    rw [dif_neg h0j, dif_neg hj]

-- ============================================================================
-- Trajectories, Exact Finite Trajectory Probability, Law of Total Variance,
-- and Markov Advantage Identity
-- ============================================================================

def trajIndicator {G : LayeredSpec} (τ : Traj G) (x : SA G) : ℝ :=
  if τ x.1.1 = (x.1.2, x.2) then 1 else 0

def trajStateInd {G : LayeredSpec} (τ : Traj G) (s : FullState G) : ℝ :=
  if (τ s.1).1 = s.2 then 1 else 0

def episodeLoss {G : LayeredSpec} (τ : Traj G) (c : Loss G) : ℝ :=
  ∑ h : Fin G.H, c (⟨h, (τ h).1⟩, (τ h).2)

lemma episodeLoss_eq_innerSA {G : LayeredSpec} (τ : Traj G) (c : Loss G) :
    episodeLoss τ c = innerSA (trajIndicator τ) c := by
  simp only [episodeLoss, innerSA, trajIndicator, Fintype.sum_prod_type, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  have hinner :
      ∑ s : G.State h, ∑ a : G.Act, (if τ h = (s, a) then (1 : ℝ) else 0) * c (⟨h, s⟩, a) =
      ∑ s : G.State h, if s = (τ h).1 then c (⟨h, s⟩, (τ h).2) else 0 := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s = (τ h).1
    · rw [if_pos hs]
      have ha : ∑ a : G.Act, (if τ h = (s, a) then (1 : ℝ) else 0) * c (⟨h, s⟩, a) =
          ∑ a : G.Act, if a = (τ h).2 then c (⟨h, s⟩, a) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a = (τ h).2
        · have hpair : τ h = (s, a) := Prod.ext hs.symm ha.symm
          rw [if_pos hpair, if_pos ha, one_mul]
        · have hpair : τ h ≠ (s, a) := fun h => ha (congrArg Prod.snd h).symm
          rw [if_neg hpair, if_neg ha, zero_mul]
      rw [ha, Finset.sum_ite_eq']
      simp
    · rw [if_neg hs]
      apply Finset.sum_eq_zero
      intro a _
      have hpair : τ h ≠ (s, a) := fun h => hs (congrArg Prod.fst h).symm
      rw [if_neg hpair, zero_mul]
  rw [hinner, Finset.sum_ite_eq']
  simp

lemma sum_trajIndicator_sq_eq_H {G : LayeredSpec} (τ : Traj G) :
    ∑ x : SA G, trajIndicator τ x ^ 2 = (G.H : ℝ) := by
  have h1 : ∑ x : SA G, trajIndicator τ x ^ 2 = episodeLoss τ (fun _ => 1) := by
    rw [episodeLoss_eq_innerSA]
    simp only [innerSA, trajIndicator]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> norm_num
  rw [h1]
  simp [episodeLoss]

lemma sum_trajStateInd_eq_H {G : LayeredSpec} (τ : Traj G) :
    ∑ s : FullState G, trajStateInd τ s = (G.H : ℝ) := by
  rw [Fintype.sum_sigma]
  have h1 : ∀ h : Fin G.H, ∑ s : G.State h, trajStateInd τ ⟨h, s⟩ = 1 := by
    intro h
    dsimp [trajStateInd]
    rw [Finset.sum_ite_eq]
    simp
  simp [h1]

lemma sum_trajIndicator_act_eq_stateInd {G : LayeredSpec} (τ : Traj G) (s : FullState G) :
    ∑ a : G.Act, trajIndicator τ (s, a) = trajStateInd τ s := by
  dsimp [trajIndicator, trajStateInd]
  by_cases hs : (τ s.1).1 = s.2
  · rw [if_pos hs]
    have hrew : ∑ a : G.Act, (if τ s.1 = (s.2, a) then (1 : ℝ) else 0) =
        ∑ a : G.Act, if a = (τ s.1).2 then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a = (τ s.1).2
      · have hp : τ s.1 = (s.2, a) := Prod.ext hs ha.symm
        rw [if_pos hp, if_pos ha]
      · have hp : τ s.1 ≠ (s.2, a) := fun h => ha (congrArg Prod.snd h).symm
        rw [if_neg hp, if_neg ha]
    rw [hrew, Finset.sum_ite_eq']
    simp
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro a _
    have hp : τ s.1 ≠ (s.2, a) := fun h => hs (congrArg Prod.fst h)
    rw [if_neg hp]

def trajProb {G : LayeredSpec} (p : Policy G) (P : Kernel G) (τ : Traj G) : ℝ :=
  (if (τ ⟨0, G.hH⟩).1 = G.s0 then 1 else 0) *
  (∏ h : Fin G.H, p.prob h (τ h).1 (τ h).2) *
  (∏ k : Fin G.H,
    if hk : k.val + 1 < G.H then P.p k hk (τ k).1 (τ k).2 (τ ⟨k.val + 1, hk⟩).1 else 1)

lemma trajProb_nonneg {G : LayeredSpec} (p : Policy G) (P : Kernel G) (τ : Traj G) :
    0 ≤ trajProb p P τ := by
  unfold trajProb
  apply mul_nonneg
  · apply mul_nonneg
    · split_ifs <;> norm_num
    · exact Finset.prod_nonneg fun h _ => p.nonneg h (τ h).1 (τ h).2
  · apply Finset.prod_nonneg
    intro k _
    by_cases hk : k.val + 1 < G.H
    · rw [dif_pos hk]; exact P.nonneg k hk _ _ _
    · rw [dif_neg hk]; norm_num

-- Clean prefix probability decomposition
abbrev TrajPrefix (G : LayeredSpec) (m : ℕ) (hm : m ≤ G.H) : Type :=
  ∀ j : Fin m, G.State ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ × G.Act

def stepTransProb {G : LayeredSpec} (P : Kernel G) :
    ∀ (m : ℕ) (hm : m + 1 ≤ G.H),
      TrajPrefix G m (Nat.le_of_succ_le hm) → G.State ⟨m, hm⟩ → ℝ
  | 0, _, _, s => if s = G.s0 then 1 else 0
  | k + 1, hm, pre, s =>
    P.p ⟨k, by omega⟩ hm (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2 s

lemma stepTransProb_nonneg {G : LayeredSpec} (P : Kernel G) :
    ∀ (m : ℕ) (hm : m + 1 ≤ G.H) (pre : TrajPrefix G m (Nat.le_of_succ_le hm))
      (s : G.State ⟨m, hm⟩), 0 ≤ stepTransProb P m hm pre s
  | 0, _, _, s => by dsimp [stepTransProb]; split_ifs <;> norm_num
  | k + 1, hm, pre, s => P.nonneg ⟨k, by omega⟩ hm _ _ s

lemma sum_stepTransProb_eq_one {G : LayeredSpec} (P : Kernel G) :
    ∀ (m : ℕ) (hm : m + 1 ≤ G.H) (pre : TrajPrefix G m (Nat.le_of_succ_le hm)),
      ∑ s : G.State ⟨m, hm⟩, stepTransProb P m hm pre s = 1
  | 0, _, _ => by simp [stepTransProb]
  | k + 1, hm, pre => P.sum_one ⟨k, by omega⟩ hm _ _

def trajPrefixProb {G : LayeredSpec} (p : Policy G) (P : Kernel G) :
    ∀ (m : ℕ) (hm : m ≤ G.H), TrajPrefix G m hm → ℝ
  | 0, _, _ => 1
  | m + 1, hm, τ =>
    trajPrefixProb p P m (Nat.le_of_succ_le hm) (fun j => τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) *
    stepTransProb P m hm (fun j => τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (τ ⟨m, Nat.lt_succ_self m⟩).1 *
    p.prob ⟨m, hm⟩ (τ ⟨m, Nat.lt_succ_self m⟩).1 (τ ⟨m, Nat.lt_succ_self m⟩).2

lemma trajPrefixProb_nonneg {G : LayeredSpec} (p : Policy G) (P : Kernel G) :
    ∀ (m : ℕ) (hm : m ≤ G.H) (τ : TrajPrefix G m hm), 0 ≤ trajPrefixProb p P m hm τ
  | 0, _, _ => by simp [trajPrefixProb]
  | m + 1, hm, τ =>
    mul_nonneg
      (mul_nonneg (trajPrefixProb_nonneg p P m (Nat.le_of_succ_le hm) _)
        (stepTransProb_nonneg P m hm _ _))
      (p.nonneg ⟨m, hm⟩ _ _)

def snocEquiv {G : LayeredSpec} (m : ℕ) (hm : m + 1 ≤ G.H) :
    TrajPrefix G (m + 1) hm ≃
      TrajPrefix G m (Nat.le_of_succ_le hm) × (G.State ⟨m, hm⟩ × G.Act) where
  toFun τ := (fun j => τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, τ ⟨m, Nat.lt_succ_self m⟩)
  invFun p j :=
    if h : j.val < m then p.1 ⟨j.val, h⟩
    else cast (congrArg (fun x : Fin G.H => G.State x × G.Act)
      (Fin.ext (by have := j.isLt; omega : m = j.val))) p.2
  left_inv τ := by
    funext j
    by_cases h : j.val < m
    · simp [dif_pos h]
    · simp only [dif_neg h]
      have hfin : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = j :=
        Fin.ext (by have hj := j.isLt; dsimp only; omega)
      subst hfin
      rfl
  right_inv := by
    rintro ⟨pre, last⟩
    apply Prod.ext
    · funext j
      simp [j.isLt]
    · simp

lemma snocEquiv_symm_init {G : LayeredSpec} (m : ℕ) (hm : m + 1 ≤ G.H)
    (pre : TrajPrefix G m (Nat.le_of_succ_le hm)) (sa : G.State ⟨m, hm⟩ × G.Act) :
    (fun j : Fin m => (snocEquiv m hm).symm (pre, sa) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = pre := by
  funext j
  simp [snocEquiv]

lemma snocEquiv_symm_last {G : LayeredSpec} (m : ℕ) (hm : m + 1 ≤ G.H)
    (pre : TrajPrefix G m (Nat.le_of_succ_le hm)) (sa : G.State ⟨m, hm⟩ × G.Act) :
    (snocEquiv m hm).symm (pre, sa) ⟨m, Nat.lt_succ_self m⟩ = sa := by
  simp [snocEquiv]

lemma trajPrefixProb_snoc {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (m : ℕ) (hm : m + 1 ≤ G.H) (pre : TrajPrefix G m (Nat.le_of_succ_le hm))
    (s : G.State ⟨m, hm⟩) (a : G.Act) :
    trajPrefixProb p P (m + 1) hm ((snocEquiv m hm).symm (pre, (s, a))) =
    trajPrefixProb p P m (Nat.le_of_succ_le hm) pre * stepTransProb P m hm pre s * p.prob ⟨m, hm⟩ s a := by
  rw [trajPrefixProb, snocEquiv_symm_init, snocEquiv_symm_last]

lemma trajPrefixProb_eq_trajProb {G : LayeredSpec} (p : Policy G) (P : Kernel G) (τ : Traj G) :
    trajPrefixProb p P G.H le_rfl τ = trajProb p P τ := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ G.H),
      trajPrefixProb p P m hm (fun j => τ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) =
      (if m = 0 then 1 else if (τ ⟨0, G.hH⟩).1 = G.s0 then 1 else 0) *
      (∏ h ∈ Finset.univ.filter (fun h : Fin G.H => h.val < m), p.prob h (τ h).1 (τ h).2) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin G.H => k.val + 1 < m),
        if hk : k.val + 1 < G.H then P.p k hk (τ k).1 (τ k).2 (τ ⟨k.val + 1, hk⟩).1 else 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [trajPrefixProb]
    | succ m ih =>
      intro hm
      have hm' : m ≤ G.H := Nat.le_of_succ_le hm
      have ihm := ih hm'
      have hfilt1 : Finset.univ.filter (fun h : Fin G.H => h.val < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun h : Fin G.H => h.val < m)) := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnm1 : (⟨m, hm⟩ : Fin G.H) ∉ Finset.univ.filter (fun h : Fin G.H => h.val < m) := by
        simp
      rw [trajPrefixProb, ihm, hfilt1, Finset.prod_insert hnm1]
      cases m with
      | zero =>
        have hfilt2 : Finset.univ.filter (fun k : Fin G.H => k.val + 1 < 1) = ∅ := by
          ext k; simp
        have hfilt0 : Finset.univ.filter (fun h : Fin G.H => h.val < 0) = ∅ := by
          ext h; simp
        rw [hfilt2, hfilt0]
        simp [stepTransProb]
      | succ k =>
        have hfilt2 : Finset.univ.filter (fun j : Fin G.H => j.val + 1 < k + 2) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin G.H => j.val + 1 < k + 1)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnm2 : (⟨k, by omega⟩ : Fin G.H) ∉
            Finset.univ.filter (fun j : Fin G.H => j.val + 1 < k + 1) := by
          simp
        rw [hfilt2, Finset.prod_insert hnm2]
        have hne1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        have hne2 : k + 2 ≠ 0 := Nat.succ_ne_zero (k + 1)
        rw [if_neg hne1, if_neg hne2]
        have hklt : (⟨k, by omega⟩ : Fin G.H).val + 1 < G.H := hm
        rw [dif_pos hklt]
        dsimp only [stepTransProb]
        ring
  have hH := hgen G.H le_rfl
  have h1 : Finset.univ.filter (fun h : Fin G.H => h.val < G.H) = Finset.univ := by
    ext h; simp
  have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin G.H => k.val + 1 < G.H),
      if hk : k.val + 1 < G.H then P.p k hk (τ k).1 (τ k).2 (τ ⟨k.val + 1, hk⟩).1 else 1) =
      ∏ k : Fin G.H,
        if hk : k.val + 1 < G.H then P.p k hk (τ k).1 (τ k).2 (τ ⟨k.val + 1, hk⟩).1 else 1 := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : k.val + 1 < G.H <;> simp [hk]
  have hne : G.H ≠ 0 := by have := G.hH; omega
  rw [h1, h2, if_neg hne] at hH
  exact hH

lemma sum_trajPrefixProb_peel {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (m : ℕ) (hm : m + 1 ≤ G.H) (f : TrajPrefix G m (Nat.le_of_succ_le hm) → ℝ) :
    (∑ τ : TrajPrefix G (m + 1) hm,
      trajPrefixProb p P (m + 1) hm τ * f (fun j => τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
    ∑ pre : TrajPrefix G m (Nat.le_of_succ_le hm), trajPrefixProb p P m (Nat.le_of_succ_le hm) pre * f pre := by
  rw [← (snocEquiv m hm).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro pre _
  rw [Fintype.sum_prod_type]
  have hrew : ∀ (s : G.State ⟨m, hm⟩) (a : G.Act),
      trajPrefixProb p P (m + 1) hm ((snocEquiv m hm).symm (pre, (s, a))) *
        f (fun j => (snocEquiv m hm).symm (pre, (s, a)) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
      trajPrefixProb p P m (Nat.le_of_succ_le hm) pre * f pre *
        (stepTransProb P m hm pre s * p.prob ⟨m, hm⟩ s a) := by
    intro s a
    rw [trajPrefixProb_snoc, snocEquiv_symm_init]
    ring
  simp_rw [hrew]
  have h1 : ∀ s : G.State ⟨m, hm⟩,
      ∑ a : G.Act, trajPrefixProb p P m (Nat.le_of_succ_le hm) pre * f pre *
        (stepTransProb P m hm pre s * p.prob ⟨m, hm⟩ s a) =
      trajPrefixProb p P m (Nat.le_of_succ_le hm) pre * f pre * stepTransProb P m hm pre s := by
    intro s
    have hmul : ∀ a : G.Act,
        trajPrefixProb p P m (Nat.le_of_succ_le hm) pre * f pre *
          (stepTransProb P m hm pre s * p.prob ⟨m, hm⟩ s a) =
        (trajPrefixProb p P m (Nat.le_of_succ_le hm) pre * f pre * stepTransProb P m hm pre s) *
          p.prob ⟨m, hm⟩ s a := fun a => by ring
    simp_rw [hmul, ← Finset.mul_sum, p.sum_one ⟨m, hm⟩ s, mul_one]
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_stepTransProb_eq_one P m hm pre, mul_one]

lemma sum_trajProb_depends_prefix {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (m : ℕ) (hm : m ≤ G.H) (f : TrajPrefix G m hm → ℝ) :
    (∑ τ : Traj G, trajProb p P τ * f (fun j => τ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)) =
    ∑ pre : TrajPrefix G m hm, trajPrefixProb p P m hm pre * f pre := by
  simp_rw [← trajPrefixProb_eq_trajProb]
  have hgen : ∀ (n : ℕ) (hn : n ≤ G.H) (hmn : m ≤ n),
      (∑ τ : TrajPrefix G n hn,
        trajPrefixProb p P n hn τ * f (fun j => τ ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩)) =
      ∑ pre : TrajPrefix G m hm, trajPrefixProb p P m hm pre * f pre := by
    intro n
    induction n with
    | zero =>
      intro hn hmn
      have hm0 : m = 0 := by omega
      subst hm0
      rfl
    | succ n ih =>
      intro hn hmn
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmn' : m ≤ n := Nat.le_of_lt_succ hlt
        rw [sum_trajPrefixProb_peel p P n hn
          (fun pre => f (fun j => pre ⟨j.val, lt_of_lt_of_le j.isLt hmn'⟩))]
        exact ih (Nat.le_of_succ_le hn) hmn'
  exact hgen G.H le_rfl hm

lemma sum_trajProb_eq_one {G : LayeredSpec} (p : Policy G) (P : Kernel G) :
    ∑ τ : Traj G, trajProb p P τ = 1 := by
  have h := sum_trajProb_depends_prefix p P 0 (Nat.zero_le G.H) (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  simp [trajPrefixProb]

lemma sum_trajPrefixProb_cond_action {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : ℕ) (hk : k < G.H)
    (fPre : TrajPrefix G k (Nat.le_of_succ_le hk) → G.State ⟨k, hk⟩ → ℝ)
    (fAct : G.State ⟨k, hk⟩ → G.Act → ℝ) :
    (∑ τ : TrajPrefix G (k + 1) hk,
      trajPrefixProb p P (k + 1) hk τ *
        fPre (fun j => τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (τ ⟨k, Nat.lt_succ_self k⟩).1 *
        fAct (τ ⟨k, Nat.lt_succ_self k⟩).1 (τ ⟨k, Nat.lt_succ_self k⟩).2) =
    ∑ τ : TrajPrefix G (k + 1) hk,
      trajPrefixProb p P (k + 1) hk τ *
        fPre (fun j => τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (τ ⟨k, Nat.lt_succ_self k⟩).1 *
        (∑ a : G.Act, p.prob ⟨k, hk⟩ (τ ⟨k, Nat.lt_succ_self k⟩).1 a *
          fAct (τ ⟨k, Nat.lt_succ_self k⟩).1 a) := by
  rw [← (snocEquiv k hk).symm.sum_comp, ← (snocEquiv k hk).symm.sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro pre0 _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  simp_rw [snocEquiv_symm_init, snocEquiv_symm_last, trajPrefixProb_snoc]
  set W := trajPrefixProb p P k (Nat.le_of_succ_le hk) pre0 * stepTransProb P k hk pre0 u
  have hL : (∑ a : G.Act, W * p.prob ⟨k, hk⟩ u a * fPre pre0 u * fAct u a) =
      W * fPre pre0 u * (∑ a : G.Act, p.prob ⟨k, hk⟩ u a * fAct u a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _; ring
  have hR : (∑ a : G.Act, W * p.prob ⟨k, hk⟩ u a * fPre pre0 u *
      (∑ b : G.Act, p.prob ⟨k, hk⟩ u b * fAct u b)) =
      W * fPre pre0 u * (∑ b : G.Act, p.prob ⟨k, hk⟩ u b * fAct u b) := by
    have : ∀ a : G.Act, W * p.prob ⟨k, hk⟩ u a * fPre pre0 u *
        (∑ b : G.Act, p.prob ⟨k, hk⟩ u b * fAct u b) =
        (W * fPre pre0 u * (∑ b : G.Act, p.prob ⟨k, hk⟩ u b * fAct u b)) * p.prob ⟨k, hk⟩ u a := by
      intro a; ring
    simp_rw [this, ← Finset.mul_sum, p.sum_one ⟨k, hk⟩ u, mul_one]
  rw [hL, hR]

lemma sum_trajPrefixProb_cond_trans {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : ℕ) (hk1 : k + 1 < G.H)
    (fPre : TrajPrefix G (k + 1) (Nat.le_of_succ_le hk1) → ℝ)
    (fNext : G.State ⟨k + 1, hk1⟩ → ℝ) :
    (∑ τ : TrajPrefix G (k + 2) hk1,
      trajPrefixProb p P (k + 2) hk1 τ *
        fPre (fun j => τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) *
        fNext (τ ⟨k + 1, Nat.lt_succ_self _⟩).1) =
    ∑ pre : TrajPrefix G (k + 1) (Nat.le_of_succ_le hk1),
      trajPrefixProb p P (k + 1) (Nat.le_of_succ_le hk1) pre * fPre pre *
        (∑ v : G.State ⟨k + 1, hk1⟩,
          P.p ⟨k, Nat.lt_of_succ_lt hk1⟩ hk1
            (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2 v * fNext v) := by
  rw [← (snocEquiv (k + 1) hk1).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro pre _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hrew : ∀ a : G.Act,
      trajPrefixProb p P (k + 2) hk1 ((snocEquiv (k + 1) hk1).symm (pre, (v, a))) *
        fPre (fun j => (snocEquiv (k + 1) hk1).symm (pre, (v, a)) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) *
        fNext (((snocEquiv (k + 1) hk1).symm (pre, (v, a))) ⟨k + 1, Nat.lt_succ_self _⟩).1 =
      (trajPrefixProb p P (k + 1) (Nat.le_of_succ_le hk1) pre * fPre pre *
        (P.p ⟨k, Nat.lt_of_succ_lt hk1⟩ hk1
          (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2 v * fNext v)) *
      p.prob ⟨k + 1, hk1⟩ v a := by
    intro a
    rw [trajPrefixProb_snoc, snocEquiv_symm_init, snocEquiv_symm_last]
    dsimp only [stepTransProb]
    ring
  simp_rw [hrew, ← Finset.mul_sum, p.sum_one ⟨k + 1, hk1⟩ v, mul_one]

lemma sum_trajPrefixProb_state {G : LayeredSpec} (p : Policy G) (P : Kernel G) :
    ∀ (k : ℕ) (hk : k < G.H) (f : G.State ⟨k, hk⟩ → ℝ),
      (∑ τ : TrajPrefix G (k + 1) hk,
        trajPrefixProb p P (k + 1) hk τ * f (τ ⟨k, Nat.lt_succ_self k⟩).1) =
      ∑ s : G.State ⟨k, hk⟩, stateOcc p P k hk s * f s := by
  intro k
  induction k with
  | zero =>
    intro hk f
    rw [← (snocEquiv 0 hk).symm.sum_comp, Fintype.sum_prod_type]
    have hpre : ∀ (pre : TrajPrefix G 0 (Nat.le_of_succ_le hk)),
        (∑ sa : G.State ⟨0, hk⟩ × G.Act,
          trajPrefixProb p P 1 hk ((snocEquiv 0 hk).symm (pre, sa)) *
            f (((snocEquiv 0 hk).symm (pre, sa)) ⟨0, Nat.lt_succ_self 0⟩).1) =
        ∑ s : G.State ⟨0, hk⟩, stateOcc p P 0 hk s * f s := by
      intro pre
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      have hact : ∀ a : G.Act,
          trajPrefixProb p P 1 hk ((snocEquiv 0 hk).symm (pre, (s, a))) *
            f (((snocEquiv 0 hk).symm (pre, (s, a))) ⟨0, Nat.lt_succ_self 0⟩).1 =
          (stateOcc p P 0 hk s * f s) * p.prob ⟨0, hk⟩ s a := by
        intro a
        rw [trajPrefixProb_snoc, snocEquiv_symm_last]
        simp only [trajPrefixProb, stepTransProb, stateOcc]
        ring
      simp_rw [hact, ← Finset.mul_sum, p.sum_one ⟨0, hk⟩ s, mul_one]
    simp_rw [hpre]
    have hunit : Fintype.card (TrajPrefix G 0 (Nat.le_of_succ_le hk)) = 1 := by simp
    rw [Finset.sum_const, Finset.card_univ, hunit, one_smul]
  | succ k ih =>
    intro hk f
    have hk' : k < G.H := Nat.lt_of_succ_lt hk
    have h1 := sum_trajPrefixProb_cond_trans p P k hk (fun _ => 1) f
    simp only [mul_one] at h1
    rw [h1]
    have h2 := sum_trajPrefixProb_cond_action p P k hk' (fun _ _ => 1)
      (fun u a => ∑ v : G.State ⟨k + 1, hk⟩, P.p ⟨k, hk'⟩ hk u a v * f v)
    simp only [mul_one] at h2
    rw [h2, ih hk' (fun u => ∑ a : G.Act, p.prob ⟨k, hk'⟩ u a *
      ∑ v : G.State ⟨k + 1, hk⟩, P.p ⟨k, hk'⟩ hk u a v * f v)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    dsimp [stateOcc]
    rw [Finset.sum_mul, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring

lemma sum_trajPrefixProb_sa {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : ℕ) (hk : k < G.H) (f : G.State ⟨k, hk⟩ → G.Act → ℝ) :
    (∑ τ : TrajPrefix G (k + 1) hk,
      trajPrefixProb p P (k + 1) hk τ *
        f (τ ⟨k, Nat.lt_succ_self k⟩).1 (τ ⟨k, Nat.lt_succ_self k⟩).2) =
    ∑ s : G.State ⟨k, hk⟩, ∑ a : G.Act, saOcc p P (⟨⟨k, hk⟩, s⟩, a) * f s a := by
  have h1 := sum_trajPrefixProb_cond_action p P k hk (fun _ _ => 1) f
  simp only [mul_one] at h1
  rw [h1, sum_trajPrefixProb_state p P k hk (fun s => ∑ a : G.Act, p.prob ⟨k, hk⟩ s a * f s a)]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [saOcc]
  ring

lemma sum_trajProb_stateInd {G : LayeredSpec} (p : Policy G) (P : Kernel G) (s : FullState G) :
    ∑ τ : Traj G, trajProb p P τ * trajStateInd τ s = stateOccFull p P s := by
  rcases s with ⟨h, sh⟩
  have h1 := sum_trajProb_depends_prefix p P (h.val + 1) h.isLt
    (fun pre => if (pre ⟨h.val, Nat.lt_succ_self _⟩).1 = sh then (1 : ℝ) else 0)
  have hL : ∑ τ : Traj G, trajProb p P τ * trajStateInd τ ⟨h, sh⟩ =
      ∑ τ : Traj G, trajProb p P τ *
        (if (τ ⟨h.val, h.isLt⟩).1 = sh then (1 : ℝ) else 0) := rfl
  rw [hL, h1, sum_trajPrefixProb_state p P h.val h.isLt (fun s' => if s' = sh then 1 else 0)]
  have hrew : ∑ s' : G.State h, stateOcc p P h.val h.isLt s' * (if s' = sh then 1 else 0) =
      ∑ s' : G.State h, if s' = sh then stateOcc p P h.val h.isLt s' else 0 := by
    apply Finset.sum_congr rfl
    intro s' _
    by_cases hs' : s' = sh <;> simp [hs']
  rw [hrew, Finset.sum_ite_eq']
  simp [stateOccFull]

lemma sum_trajProb_saInd {G : LayeredSpec} (p : Policy G) (P : Kernel G) (x : SA G) :
    ∑ τ : Traj G, trajProb p P τ * trajIndicator τ x = saOcc p P x := by
  rcases x with ⟨⟨h, sh⟩, ah⟩
  have h1 := sum_trajProb_depends_prefix p P (h.val + 1) h.isLt
    (fun pre => if pre ⟨h.val, Nat.lt_succ_self _⟩ = (sh, ah) then (1 : ℝ) else 0)
  have hL : ∑ τ : Traj G, trajProb p P τ * trajIndicator τ (⟨h, sh⟩, ah) =
      ∑ τ : Traj G, trajProb p P τ *
        (if τ ⟨h.val, h.isLt⟩ = (sh, ah) then (1 : ℝ) else 0) := rfl
  rw [hL, h1, sum_trajPrefixProb_sa p P h.val h.isLt (fun s' a' => if (s', a') = (sh, ah) then 1 else 0)]
  have hrew : ∑ s' : G.State h, ∑ a' : G.Act,
      saOcc p P (⟨h, s'⟩, a') * (if (s', a') = (sh, ah) then 1 else 0) =
      ∑ s' : G.State h, if s' = sh then saOcc p P (⟨h, sh⟩, ah) else 0 := by
    apply Finset.sum_congr rfl
    intro s' _
    by_cases hs' : s' = sh
    · subst hs'
      rw [if_pos rfl]
      have ha : ∑ a' : G.Act, saOcc p P (⟨h, s'⟩, a') * (if (s', a') = (s', ah) then 1 else 0) =
          ∑ a' : G.Act, if a' = ah then saOcc p P (⟨h, s'⟩, a') else 0 := by
        apply Finset.sum_congr rfl
        intro a' _
        by_cases ha' : a' = ah <;> simp [ha']
      rw [ha, Finset.sum_ite_eq']
      simp
    · rw [if_neg hs']
      apply Finset.sum_eq_zero
      intro a' _
      simp [hs']
  rw [hrew, Finset.sum_ite_eq']
  simp

def prefixLoss {G : LayeredSpec} (c : Loss G) (m : ℕ) (hm : m ≤ G.H)
    (pre : TrajPrefix G m hm) : ℝ :=
  ∑ j : Fin m, c (⟨⟨j.val, lt_of_lt_of_le j.isLt hm⟩, (pre j).1⟩, (pre j).2)

lemma sum_trajProb_prefix_mul_suffix {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c : Loss G) :
    ∀ (k : ℕ) (hk : k < G.H) (fPre : TrajPrefix G (k + 1) hk → ℝ),
      (∑ τ : Traj G, trajProb p P τ *
        fPre (fun j => τ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin G.H => k ≤ j.val),
          c (⟨j, (τ j).1⟩, (τ j).2))) =
      ∑ pre : TrajPrefix G (k + 1) hk,
        trajPrefixProb p P (k + 1) hk pre * fPre pre *
          qVal p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2 := by
  intro k hk
  refine valAt_desc_ind
    (fun k hk => ∀ fPre : TrajPrefix G (k + 1) hk → ℝ,
      (∑ τ : Traj G, trajProb p P τ *
        fPre (fun j => τ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin G.H => k ≤ j.val),
          c (⟨j, (τ j).1⟩, (τ j).2))) =
      ∑ pre : TrajPrefix G (k + 1) hk,
        trajPrefixProb p P (k + 1) hk pre * fPre pre *
          qVal p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2)
    ?_ k hk
  intro k hk ih fPre
  have hfilt : Finset.univ.filter (fun j : Fin G.H => k ≤ j.val) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin G.H => k + 1 ≤ j.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnm : (⟨k, hk⟩ : Fin G.H) ∉ Finset.univ.filter (fun j : Fin G.H => k + 1 ≤ j.val) := by
    simp
  simp_rw [hfilt, Finset.sum_insert hnm, mul_add, Finset.sum_add_distrib]
  have hcur :
      (∑ τ : Traj G, trajProb p P τ *
        fPre (fun j => τ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) *
        c (⟨⟨k, hk⟩, (τ ⟨k, hk⟩).1⟩, (τ ⟨k, hk⟩).2)) =
      ∑ pre : TrajPrefix G (k + 1) hk,
        trajPrefixProb p P (k + 1) hk pre * fPre pre *
          c (⟨⟨k, hk⟩, (pre ⟨k, Nat.lt_succ_self k⟩).1⟩, (pre ⟨k, Nat.lt_succ_self k⟩).2) := by
    have h := sum_trajProb_depends_prefix p P (k + 1) hk
      (fun pre => fPre pre * c (⟨⟨k, hk⟩, (pre ⟨k, Nat.lt_succ_self k⟩).1⟩, (pre ⟨k, Nat.lt_succ_self k⟩).2))
    simp_rw [← mul_assoc] at h
    exact h
  rw [hcur]
  by_cases hnext : k + 1 < G.H
  · have htail := ih hnext (fun pre2 => fPre (fun j => pre2 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
    rw [htail]
    have hact := sum_trajPrefixProb_cond_action p P (k + 1) hnext
      (fun pre _ => fPre pre) (fun v a => qVal p P c (k + 1) hnext v a)
    simp_rw [← valAt_eq_sum_qVal] at hact
    rw [hact]
    have htrans := sum_trajPrefixProb_cond_trans p P k hnext fPre (fun v => valAt p P c (k + 1) hnext v)
    rw [htrans, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro pre _
    simp only [qVal, dif_pos hnext]
    ring
  · have hemp : Finset.univ.filter (fun j : Fin G.H => k + 1 ≤ j.val) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    simp only [hemp, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro pre _
    simp [qVal, dif_neg hnext]

-- ============================================================================
-- Lemma 4: Law of Total Variance for Trajectory Residuals
-- ============================================================================

lemma law_of_total_variance {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c : Loss G) :
    (∑ k : Fin G.H,
      if hk : k.val + 1 < G.H then
        ∑ u : G.State k, ∑ a : G.Act, saOcc p P (⟨k, u⟩, a) * transVar p P c k hk u a
      else 0) ≤
    ∑ τ : Traj G, trajProb p P τ * (episodeLoss τ c) ^ 2 := by
  let S : ∀ (k : ℕ) (hk : k < G.H), ℝ := fun k hk =>
    ∑ pre : TrajPrefix G (k + 1) hk, trajPrefixProb p P (k + 1) hk pre *
      (prefixLoss c k (Nat.le_of_succ_le hk) (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
       valAt p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1) ^ 2
  let Shalf : ∀ (k : ℕ) (hk : k < G.H), ℝ := fun k hk =>
    ∑ pre : TrajPrefix G (k + 1) hk, trajPrefixProb p P (k + 1) hk pre *
      (prefixLoss c k (Nat.le_of_succ_le hk) (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
       qVal p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2) ^ 2
  have hact_le : ∀ (k : ℕ) (hk : k < G.H), S k hk ≤ Shalf k hk := by
    intro k hk
    have hdiff : Shalf k hk - S k hk =
        ∑ pre : TrajPrefix G (k + 1) hk, trajPrefixProb p P (k + 1) hk pre *
          (qVal p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2 -
           valAt p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1) ^ 2 := by
      dsimp only [S, Shalf]
      rw [← Finset.sum_sub_distrib]
      have hcross :
          (∑ pre : TrajPrefix G (k + 1) hk,
            trajPrefixProb p P (k + 1) hk pre *
              (2 * (prefixLoss c k (Nat.le_of_succ_le hk)
                (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
                valAt p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1)) *
              (qVal p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2 -
               valAt p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1)) = 0 := by
        rw [sum_trajPrefixProb_cond_action p P k hk
          (fun pre0 s => 2 * (prefixLoss c k (Nat.le_of_succ_le hk) pre0 + valAt p P c k hk s))
          (fun s a => qVal p P c k hk s a - valAt p P c k hk s)]
        apply Finset.sum_eq_zero
        intro pre _
        have hzero :
            ∑ a : G.Act, p.prob ⟨k, hk⟩ (pre ⟨k, Nat.lt_succ_self k⟩).1 a *
              (qVal p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1 a -
               valAt p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul,
            ← valAt_eq_sum_qVal, sub_self]
        rw [hzero, mul_zero]
      have halg : ∀ pre : TrajPrefix G (k + 1) hk,
          trajPrefixProb p P (k + 1) hk pre *
            (prefixLoss c k (Nat.le_of_succ_le hk) (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
             qVal p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2) ^ 2 -
          trajPrefixProb p P (k + 1) hk pre *
            (prefixLoss c k (Nat.le_of_succ_le hk) (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
             valAt p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1) ^ 2 =
          trajPrefixProb p P (k + 1) hk pre *
            (qVal p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2 -
             valAt p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1) ^ 2 +
          trajPrefixProb p P (k + 1) hk pre *
            (2 * (prefixLoss c k (Nat.le_of_succ_le hk)
              (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
              valAt p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1)) *
            (qVal p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2 -
             valAt p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1) := fun pre => by ring
      simp_rw [halg, Finset.sum_add_distrib, hcross, add_zero]
    have hnn : 0 ≤ Shalf k hk - S k hk := by
      rw [hdiff]
      apply Finset.sum_nonneg
      intro pre _
      exact mul_nonneg (trajPrefixProb_nonneg p P (k + 1) hk pre) (sq_nonneg _)
    linarith
  have htrans_eq : ∀ (k : ℕ) (hk1 : k + 1 < G.H),
      S (k + 1) hk1 - Shalf k (Nat.lt_of_succ_lt hk1) =
      ∑ u : G.State ⟨k, Nat.lt_of_succ_lt hk1⟩, ∑ a : G.Act,
        saOcc p P (⟨⟨k, Nat.lt_of_succ_lt hk1⟩, u⟩, a) *
        transVar p P c ⟨k, Nat.lt_of_succ_lt hk1⟩ hk1 u a := by
    intro k hk1
    have hk : k < G.H := Nat.lt_of_succ_lt hk1
    let μ : G.State ⟨k, hk⟩ → G.Act → ℝ := fun u a =>
      ∑ v : G.State ⟨k + 1, hk1⟩, P.p ⟨k, hk⟩ hk1 u a v * valAt p P c (k + 1) hk1 v
    have hpre_split : ∀ (pre : TrajPrefix G (k + 1) (Nat.le_of_succ_le hk1)),
        prefixLoss c (k + 1) (Nat.le_of_succ_le hk1) pre =
        prefixLoss c k (Nat.le_of_succ_le hk) (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
        c (⟨⟨k, hk⟩, (pre ⟨k, Nat.lt_succ_self k⟩).1⟩, (pre ⟨k, Nat.lt_succ_self k⟩).2) := by
      intro pre
      dsimp [prefixLoss]
      rw [Fin.sum_univ_castSucc]
      rfl
    have hq_eq : ∀ u a, qVal p P c k hk u a = c (⟨⟨k, hk⟩, u⟩, a) + μ u a := by
      intro u a
      simp [qVal, dif_pos hk1, μ]
    have hS1 : S (k + 1) hk1 =
        ∑ pre : TrajPrefix G (k + 1) hk, trajPrefixProb p P (k + 1) hk pre *
          ((prefixLoss c k (Nat.le_of_succ_le hk) (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
            qVal p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2) ^ 2 +
           transVar p P c ⟨k, hk⟩ hk1
             (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2) := by
      dsimp only [S]
      have hterm0 := sum_trajPrefixProb_cond_trans p P k hk1
        (fun pre => (prefixLoss c (k + 1) (Nat.le_of_succ_le hk1) pre) ^ 2) (fun _ => 1)
      have hterm1 := sum_trajPrefixProb_cond_trans p P k hk1
        (fun pre => 2 * prefixLoss c (k + 1) (Nat.le_of_succ_le hk1) pre)
        (fun v => valAt p P c (k + 1) hk1 v)
      have hterm2 := sum_trajPrefixProb_cond_trans p P k hk1
        (fun _ => 1) (fun v => (valAt p P c (k + 1) hk1 v) ^ 2)
      have hexp :
          (∑ pre : TrajPrefix G (k + 2) hk1, trajPrefixProb p P (k + 2) hk1 pre *
            (prefixLoss c (k + 1) (Nat.le_of_succ_le hk1)
              (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
             valAt p P c (k + 1) hk1 (pre ⟨k + 1, Nat.lt_succ_self _⟩).1) ^ 2) =
          (∑ pre : TrajPrefix G (k + 2) hk1, trajPrefixProb p P (k + 2) hk1 pre *
            (prefixLoss c (k + 1) (Nat.le_of_succ_le hk1)
              (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) ^ 2 * 1) +
          (∑ pre : TrajPrefix G (k + 2) hk1, trajPrefixProb p P (k + 2) hk1 pre *
            (2 * prefixLoss c (k + 1) (Nat.le_of_succ_le hk1)
              (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) *
            valAt p P c (k + 1) hk1 (pre ⟨k + 1, Nat.lt_succ_self _⟩).1) +
          (∑ pre : TrajPrefix G (k + 2) hk1, trajPrefixProb p P (k + 2) hk1 pre * 1 *
            (valAt p P c (k + 1) hk1 (pre ⟨k + 1, Nat.lt_succ_self _⟩).1) ^ 2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro pre _
        ring
      rw [hexp, hterm0, hterm1, hterm2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro pre _
      set u := (pre ⟨k, Nat.lt_succ_self k⟩).1
      set a := (pre ⟨k, Nat.lt_succ_self k⟩).2
      have hP1 : ∑ v : G.State ⟨k + 1, hk1⟩, P.p ⟨k, hk⟩ hk1 u a v * 1 = 1 := by
        simp_rw [mul_one]
        exact P.sum_one ⟨k, hk⟩ hk1 u a
      have hvar_exp :
          transVar p P c ⟨k, hk⟩ hk1 u a =
          (∑ v : G.State ⟨k + 1, hk1⟩, P.p ⟨k, hk⟩ hk1 u a v * (valAt p P c (k + 1) hk1 v) ^ 2) -
          (μ u a) ^ 2 := by
        set m := μ u a
        have h1 : ∑ v : G.State ⟨k + 1, hk1⟩,
            P.p ⟨k, hk⟩ hk1 u a v * (valAt p P c (k + 1) hk1 v - m) ^ 2 =
            (∑ v : G.State ⟨k + 1, hk1⟩, P.p ⟨k, hk⟩ hk1 u a v * (valAt p P c (k + 1) hk1 v) ^ 2) -
            (∑ v : G.State ⟨k + 1, hk1⟩, 2 * m * (P.p ⟨k, hk⟩ hk1 u a v * valAt p P c (k + 1) hk1 v)) +
            (∑ v : G.State ⟨k + 1, hk1⟩, m ^ 2 * P.p ⟨k, hk⟩ hk1 u a v) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro v _
          ring
        have h2 : ∑ v : G.State ⟨k + 1, hk1⟩,
            2 * m * (P.p ⟨k, hk⟩ hk1 u a v * valAt p P c (k + 1) hk1 v) = 2 * m * m := by
          rw [← Finset.mul_sum]
        have h3 : ∑ v : G.State ⟨k + 1, hk1⟩, m ^ 2 * P.p ⟨k, hk⟩ hk1 u a v = m ^ 2 := by
          rw [← Finset.mul_sum, P.sum_one ⟨k, hk⟩ hk1 u a, mul_one]
        change ∑ v : G.State ⟨k + 1, hk1⟩,
            P.p ⟨k, hk⟩ hk1 u a v * (valAt p P c (k + 1) hk1 v - m) ^ 2 = _
        rw [h1, h2, h3]
        ring
      rw [hP1, hvar_exp, hpre_split pre, hq_eq u a]
      dsimp only [μ]
      ring
    rw [hS1]
    dsimp only [Shalf]
    have hsub :
        (∑ pre : TrajPrefix G (k + 1) hk, trajPrefixProb p P (k + 1) hk pre *
          ((prefixLoss c k (Nat.le_of_succ_le hk) (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
            qVal p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2) ^ 2 +
           transVar p P c ⟨k, hk⟩ hk1
             (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2)) -
        (∑ pre : TrajPrefix G (k + 1) hk, trajPrefixProb p P (k + 1) hk pre *
          (prefixLoss c k (Nat.le_of_succ_le hk) (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
           qVal p P c k hk (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2) ^ 2) =
        ∑ pre : TrajPrefix G (k + 1) hk, trajPrefixProb p P (k + 1) hk pre *
          transVar p P c ⟨k, hk⟩ hk1
            (pre ⟨k, Nat.lt_succ_self k⟩).1 (pre ⟨k, Nat.lt_succ_self k⟩).2 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro pre _
      ring
    rw [hsub, sum_trajPrefixProb_sa p P k hk (fun u a => transVar p P c ⟨k, hk⟩ hk1 u a)]
  have htele : ∀ (m : ℕ) (hm : m < G.H),
      (∑ k ∈ Finset.univ.filter (fun k : Fin G.H => k.val < m),
        if hk : k.val + 1 < G.H then
          ∑ u : G.State k, ∑ a : G.Act, saOcc p P (⟨k, u⟩, a) * transVar p P c k hk u a
        else 0) ≤ Shalf m hm - S 0 G.hH := by
    intro m
    induction m with
    | zero =>
      intro _
      have hemp : Finset.univ.filter (fun k : Fin G.H => k.val < 0) = ∅ := by ext k; simp
      rw [hemp, Finset.sum_empty]
      linarith [hact_le 0 G.hH]
    | succ m ih =>
      intro hm
      have hm' : m < G.H := Nat.lt_of_succ_lt hm
      have hfilt : Finset.univ.filter (fun k : Fin G.H => k.val < m + 1) =
          insert ⟨m, hm'⟩ (Finset.univ.filter (fun k : Fin G.H => k.val < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnm : (⟨m, hm'⟩ : Fin G.H) ∉ Finset.univ.filter (fun k : Fin G.H => k.val < m) := by
        simp
      rw [hfilt, Finset.sum_insert hnm, dif_pos hm]
      have h1 := ih hm'
      have h2 := htrans_eq m hm
      have h3 := hact_le (m + 1) hm
      linarith
  have hlast : G.H - 1 < G.H := by have := G.hH; omega
  have hsum_eq :
      (∑ k : Fin G.H,
        if hk : k.val + 1 < G.H then
          ∑ u : G.State k, ∑ a : G.Act, saOcc p P (⟨k, u⟩, a) * transVar p P c k hk u a
        else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin G.H => k.val < G.H - 1),
        if hk : k.val + 1 < G.H then
          ∑ u : G.State k, ∑ a : G.Act, saOcc p P (⟨k, u⟩, a) * transVar p P c k hk u a
        else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.val + 1 < G.H
    · have hk' : k.val < G.H - 1 := by omega
      simp [hk, hk']
    · have hk' : ¬ k.val < G.H - 1 := by omega
      simp [hk, hk']
  have hS0_nn : 0 ≤ S 0 G.hH := by
    dsimp only [S]
    apply Finset.sum_nonneg
    intro pre _
    exact mul_nonneg (trajPrefixProb_nonneg p P 1 G.hH pre) (sq_nonneg _)
  have hShalf_last : Shalf (G.H - 1) hlast = ∑ τ : Traj G, trajProb p P τ * (episodeLoss τ c) ^ 2 := by
    have hH : G.H - 1 + 1 = G.H := by have := G.hH; omega
    have h1 := sum_trajProb_depends_prefix p P (G.H - 1 + 1) (by omega)
      (fun pre => (prefixLoss c (G.H - 1) (Nat.le_of_succ_le hlast)
          (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
        qVal p P c (G.H - 1) hlast (pre ⟨G.H - 1, Nat.lt_succ_self _⟩).1
          (pre ⟨G.H - 1, Nat.lt_succ_self _⟩).2) ^ 2)
    dsimp only [Shalf]
    rw [← h1]
    apply Finset.sum_congr rfl
    intro τ _
    congr 2
    have hnot : ¬ (G.H - 1 + 1 < G.H) := by omega
    simp only [qVal, dif_neg hnot, add_zero, prefixLoss, episodeLoss]
    have hsplit : ∑ h : Fin G.H, c (⟨h, (τ h).1⟩, (τ h).2) =
        (∑ j : Fin (G.H - 1),
          c (⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hlast)⟩,
              (τ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hlast)⟩).1⟩,
             (τ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hlast)⟩).2)) +
        c (⟨⟨G.H - 1, hlast⟩, (τ ⟨G.H - 1, hlast⟩).1⟩, (τ ⟨G.H - 1, hlast⟩).2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : Fin G.H => h.val < G.H - 1)]
      congr 1
      · symm
        refine Finset.sum_bij
          (fun j _ => ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hlast)⟩) ?_ ?_ ?_ ?_
        · intro j _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact j.isLt
        · intro j1 _ j2 _ heq
          dsimp only at heq
          exact Fin.ext (congrArg (Fin.val : Fin G.H → ℕ) heq)
        · intro h hh
          have hlt : h.val < G.H - 1 := (Finset.mem_filter.mp hh).2
          exact ⟨⟨h.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro j _; rfl
      · have hsing : Finset.univ.filter (fun h : Fin G.H => ¬ h.val < G.H - 1) =
            {⟨G.H - 1, hlast⟩} := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          have := h.isLt
          omega
        rw [hsing, Finset.sum_singleton]
    rw [hsplit]
  rw [hsum_eq]
  linarith [htele (G.H - 1) hlast]

-- ============================================================================
-- Lemma 8(1) Core: Markov Advantage Identity over Finite Trajectories
-- ============================================================================

lemma markov_advantage_identity {G : LayeredSpec} (p : Policy G) (P : Kernel G) (c : Loss G)
    (h : Fin G.H) (s : G.State h) (a : G.Act) (hpa : 0 < p.prob h s a) :
    (∑ τ : Traj G, trajProb p P τ *
      (trajIndicator τ (⟨h, s⟩, a) / p.prob h s a - trajStateInd τ ⟨h, s⟩) *
      episodeLoss τ c) =
    stateOcc p P h.val h.isLt s * advAt p P c (⟨h, s⟩, a) := by
  have hsplit_loss : ∀ τ : Traj G,
      episodeLoss τ c =
      (∑ j ∈ Finset.univ.filter (fun j : Fin G.H => j.val < h.val),
        c (⟨j, (τ j).1⟩, (τ j).2)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin G.H => h.val ≤ j.val),
        c (⟨j, (τ j).1⟩, (τ j).2)) := by
    intro τ
    dsimp [episodeLoss]
    have := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin G.H => j.val < h.val) (fun j => c (⟨j, (τ j).1⟩, (τ j).2))).symm
    rw [this]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  simp_rw [hsplit_loss, mul_add, Finset.sum_add_distrib]
  have hpre_zero :
      (∑ τ : Traj G, trajProb p P τ *
        (trajIndicator τ (⟨h, s⟩, a) / p.prob h s a - trajStateInd τ ⟨h, s⟩) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin G.H => j.val < h.val),
          c (⟨j, (τ j).1⟩, (τ j).2))) = 0 := by
    have hdep := sum_trajProb_depends_prefix p P (h.val + 1) h.isLt
      (fun pre =>
        ((if pre ⟨h.val, Nat.lt_succ_self _⟩ = (s, a) then (1 : ℝ) else 0) / p.prob h s a -
         (if (pre ⟨h.val, Nat.lt_succ_self _⟩).1 = s then (1 : ℝ) else 0)) *
        prefixLoss c h.val (Nat.le_of_succ_le h.isLt)
          (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
    have hL_eq :
        (∑ τ : Traj G, trajProb p P τ *
          (trajIndicator τ (⟨h, s⟩, a) / p.prob h s a - trajStateInd τ ⟨h, s⟩) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin G.H => j.val < h.val),
            c (⟨j, (τ j).1⟩, (τ j).2))) =
        ∑ τ : Traj G, trajProb p P τ *
          (((if τ ⟨h.val, h.isLt⟩ = (s, a) then (1 : ℝ) else 0) / p.prob h s a -
            (if (τ ⟨h.val, h.isLt⟩).1 = s then (1 : ℝ) else 0)) *
           prefixLoss c h.val (Nat.le_of_succ_le h.isLt)
            (fun j => τ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le h.isLt)⟩)) := by
      apply Finset.sum_congr rfl
      intro τ _
      rw [mul_assoc]
      congr 1
      dsimp only [trajIndicator, trajStateInd, prefixLoss]
      congr 1
      symm
      refine Finset.sum_bij (fun j _ => ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le h.isLt)⟩)
        ?_ ?_ ?_ ?_
      · intro j _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact j.isLt
      · intro j1 _ j2 _ heq
        dsimp only at heq
        exact Fin.ext (congrArg (Fin.val : Fin G.H → ℕ) heq)
      · intro j hj
        have hlt : j.val < h.val := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; rfl
    rw [hL_eq, hdep]
    have hreord :
        (∑ pre : TrajPrefix G (h.val + 1) h.isLt,
          trajPrefixProb p P (h.val + 1) h.isLt pre *
            (((if pre ⟨h.val, Nat.lt_succ_self _⟩ = (s, a) then (1 : ℝ) else 0) / p.prob h s a -
              (if (pre ⟨h.val, Nat.lt_succ_self _⟩).1 = s then (1 : ℝ) else 0)) *
             prefixLoss c h.val (Nat.le_of_succ_le h.isLt)
               (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))) =
        ∑ pre : TrajPrefix G (h.val + 1) h.isLt,
          trajPrefixProb p P (h.val + 1) h.isLt pre *
            prefixLoss c h.val (Nat.le_of_succ_le h.isLt)
              (fun j => pre ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) *
            ((if (pre ⟨h.val, Nat.lt_succ_self _⟩).1 = s ∧ (pre ⟨h.val, Nat.lt_succ_self _⟩).2 = a
              then (1 : ℝ) else 0) / p.prob h s a -
             (if (pre ⟨h.val, Nat.lt_succ_self _⟩).1 = s then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro pre _
      have hp : (pre ⟨h.val, Nat.lt_succ_self _⟩ = (s, a)) ↔
          ((pre ⟨h.val, Nat.lt_succ_self _⟩).1 = s ∧ (pre ⟨h.val, Nat.lt_succ_self _⟩).2 = a) :=
        Prod.ext_iff
      simp_rw [hp]
      ring
    rw [hreord, sum_trajPrefixProb_cond_action p P h.val h.isLt
      (fun pre0 _ => prefixLoss c h.val (Nat.le_of_succ_le h.isLt) pre0)
      (fun s' a' => (if s' = s ∧ a' = a then (1 : ℝ) else 0) / p.prob h s a -
        (if s' = s then (1 : ℝ) else 0))]
    apply Finset.sum_eq_zero
    intro pre _
    set s' := (pre ⟨h.val, Nat.lt_succ_self _⟩).1
    have hact0 :
        ∑ a' : G.Act, p.prob h s' a' *
          ((if s' = s ∧ a' = a then (1 : ℝ) else 0) / p.prob h s a -
           (if s' = s then (1 : ℝ) else 0)) = 0 := by
      by_cases hs' : s' = s
      · subst hs'
        simp only [true_and, ↓reduceIte, mul_sub, mul_one, Finset.sum_sub_distrib, p.sum_one]
        have h1 : ∑ a' : G.Act, p.prob h s' a' * ((if a' = a then (1 : ℝ) else 0) / p.prob h s' a) =
            ∑ a' : G.Act, if a' = a then p.prob h s' a' / p.prob h s' a else 0 := by
          apply Finset.sum_congr rfl
          intro a' _
          by_cases ha' : a' = a
          · rw [if_pos ha', if_pos ha', one_div, div_eq_mul_inv]
          · simp [ha']
        rw [h1, Finset.sum_ite_eq']
        simp [div_self (ne_of_gt hpa)]
      · simp [hs']
    rw [hact0, mul_zero]
  rw [hpre_zero, zero_add]
  have hsuf := sum_trajProb_prefix_mul_suffix p P c h.val h.isLt
    (fun pre => (if pre ⟨h.val, Nat.lt_succ_self _⟩ = (s, a) then (1 : ℝ) else 0) / p.prob h s a -
      (if (pre ⟨h.val, Nat.lt_succ_self _⟩).1 = s then (1 : ℝ) else 0))
  have hEq_suf :
      (∑ τ : Traj G, trajProb p P τ *
        (trajIndicator τ (⟨h, s⟩, a) / p.prob h s a - trajStateInd τ ⟨h, s⟩) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin G.H => h.val ≤ j.val),
          c (⟨j, (τ j).1⟩, (τ j).2))) =
      ∑ pre : TrajPrefix G (h.val + 1) h.isLt,
        trajPrefixProb p P (h.val + 1) h.isLt pre *
          (((if (pre ⟨h.val, Nat.lt_succ_self _⟩).1 = s ∧ (pre ⟨h.val, Nat.lt_succ_self _⟩).2 = a
            then (1 : ℝ) else 0) / p.prob h s a -
           (if (pre ⟨h.val, Nat.lt_succ_self _⟩).1 = s then (1 : ℝ) else 0)) *
          qVal p P c h.val h.isLt
            (pre ⟨h.val, Nat.lt_succ_self _⟩).1 (pre ⟨h.val, Nat.lt_succ_self _⟩).2) := by
    have hL :
        (∑ τ : Traj G, trajProb p P τ *
          (trajIndicator τ (⟨h, s⟩, a) / p.prob h s a - trajStateInd τ ⟨h, s⟩) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin G.H => h.val ≤ j.val),
            c (⟨j, (τ j).1⟩, (τ j).2))) =
        ∑ τ : Traj G, trajProb p P τ *
          ((if (fun j : Fin (h.val + 1) => τ ⟨j.val, lt_of_lt_of_le j.isLt h.isLt⟩)
              ⟨h.val, Nat.lt_succ_self _⟩ = (s, a) then (1 : ℝ) else 0) / p.prob h s a -
           (if ((fun j : Fin (h.val + 1) => τ ⟨j.val, lt_of_lt_of_le j.isLt h.isLt⟩)
              ⟨h.val, Nat.lt_succ_self _⟩).1 = s then (1 : ℝ) else 0)) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin G.H => h.val ≤ j.val),
            c (⟨j, (τ j).1⟩, (τ j).2)) := rfl
    rw [hL, hsuf]
    apply Finset.sum_congr rfl
    intro pre _
    have hp : (pre ⟨h.val, Nat.lt_succ_self _⟩ = (s, a)) ↔
        ((pre ⟨h.val, Nat.lt_succ_self _⟩).1 = s ∧ (pre ⟨h.val, Nat.lt_succ_self _⟩).2 = a) :=
      Prod.ext_iff
    simp_rw [hp]
    ring
  rw [hEq_suf]
  let gSA : G.State ⟨h.val, h.isLt⟩ → G.Act → ℝ := fun s' a' =>
    ((if s' = s ∧ a' = a then (1 : ℝ) else 0) / p.prob h s a - (if s' = s then (1 : ℝ) else 0)) *
    qVal p P c h.val h.isLt s' a'
  have hsa := sum_trajPrefixProb_sa p P h.val h.isLt gSA
  change ∑ pre : TrajPrefix G (h.val + 1) h.isLt,
      trajPrefixProb p P (h.val + 1) h.isLt pre *
        gSA (pre ⟨h.val, Nat.lt_succ_self _⟩).1 (pre ⟨h.val, Nat.lt_succ_self _⟩).2 = _
  rw [hsa]
  have hinner : ∀ s' : G.State h,
      (∑ a' : G.Act, saOcc p P (⟨h, s'⟩, a') * gSA s' a') =
      if s' = s then stateOcc p P h.val h.isLt s * advAt p P c (⟨h, s⟩, a) else 0 := by
    intro s'
    dsimp only [gSA]
    by_cases hs' : s' = s
    · subst hs'
      rw [if_pos rfl]
      simp only [true_and, ↓reduceIte, sub_mul, mul_sub, one_mul, Finset.sum_sub_distrib]
      have hQ :
          ∑ a' : G.Act, saOcc p P (⟨h, s'⟩, a') *
            ((if a' = a then (1 : ℝ) else 0) / p.prob h s' a * qVal p P c h.val h.isLt s' a') =
          stateOcc p P h.val h.isLt s' * qVal p P c h.val h.isLt s' a := by
        have h1 : ∀ a' : G.Act,
            saOcc p P (⟨h, s'⟩, a') *
              ((if a' = a then (1 : ℝ) else 0) / p.prob h s' a * qVal p P c h.val h.isLt s' a') =
            if a' = a then stateOcc p P h.val h.isLt s' * qVal p P c h.val h.isLt s' a' else 0 := by
          intro a'
          by_cases ha' : a' = a
          · subst ha'
            simp only [↓reduceIte, saOcc]
            field_simp [ne_of_gt hpa]
          · simp [ha']
        simp_rw [h1, Finset.sum_ite_eq']
        simp
      have hV :
          ∑ a' : G.Act, saOcc p P (⟨h, s'⟩, a') * qVal p P c h.val h.isLt s' a' =
          stateOcc p P h.val h.isLt s' * valAt p P c h.val h.isLt s' := by
        simp only [saOcc]
        have : ∀ a' : G.Act,
            stateOcc p P h.val h.isLt s' * p.prob h s' a' * qVal p P c h.val h.isLt s' a' =
            stateOcc p P h.val h.isLt s' * (p.prob h s' a' * qVal p P c h.val h.isLt s' a') :=
          fun a' => by ring
        simp_rw [this, ← Finset.mul_sum, ← valAt_eq_sum_qVal]
      rw [hQ, hV]
      simp only [advAt]
      ring
    · simp only [hs', false_and, ↓reduceIte, zero_div, sub_self, zero_mul, mul_zero,
        Finset.sum_const_zero]
  simp_rw [hinner, Finset.sum_ite_eq']
  simp

-- ============================================================================
-- Stage 3: Parameters, Confidence Polytopes, Shifted Log-Barrier Optimization,
--          Policy Realization (Section 4.0), and KO-OMD Algorithm
-- ============================================================================

-- Algorithm parameters (depending only on G and T)
def iotaParam (G : LayeredSpec) (T : ℕ) : ℝ :=
  Real.log (2 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (T : ℝ) ^ 11)

def epsParam (G : LayeredSpec) (T : ℕ) : ℝ :=
  1 / (2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2)

def dMaxParam (G : LayeredSpec) (T : ℕ) : ℝ :=
  (totalStates G : ℝ) * (numActions G : ℝ) * Real.log (1 + 1 / epsParam G T)

def etaEpoch (G : LayeredSpec) (T : ℕ) (r : ℕ) : ℝ :=
  min (1 / (8 * (G.H : ℝ)))
    (Real.sqrt (dMaxParam G T / (64 * (G.H : ℝ) ^ 3 * (2 : ℝ) ^ r)))

def psi (G : LayeredSpec) (T : ℕ) (r : SA G → ℝ) : ℝ :=
  - ∑ x : SA G, Real.log (r x + epsParam G T)

def bregman (G : LayeredSpec) (T : ℕ) (r r' : SA G → ℝ) : ℝ :=
  ∑ x : SA G,
    ((r x + epsParam G T) / (r' x + epsParam G T) - 1 -
      Real.log ((r x + epsParam G T) / (r' x + epsParam G T)))

lemma epsParam_pos (G : LayeredSpec) {T : ℕ} (hT : 1 ≤ T) : 0 < epsParam G T := by
  unfold epsParam
  have hS : (0 : ℝ) < totalStates G := by exact_mod_cast one_le_totalStates G
  have hA : (0 : ℝ) < numActions G := by exact_mod_cast one_le_numActions G
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  positivity

lemma epsParam_le_one_eighth (G : LayeredSpec) {T : ℕ} (hT2 : 2 ≤ T) :
    epsParam G T ≤ 1 / 8 := by
  unfold epsParam
  have hS : (1 : ℝ) ≤ totalStates G := by exact_mod_cast one_le_totalStates G
  have hA : (1 : ℝ) ≤ numActions G := by exact_mod_cast one_le_numActions G
  have hT : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hden : (8 : ℝ) ≤ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
    have hSA : (1 : ℝ) ≤ (totalStates G : ℝ) * (numActions G : ℝ) := by nlinarith
    have hT2' : (4 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    nlinarith
  rw [one_div, one_div]
  exact inv_anti₀ (by norm_num) hden

lemma inv_epsParam_eq (G : LayeredSpec) {T : ℕ} (hT : 1 ≤ T) :
    1 / epsParam G T = 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
  unfold epsParam
  have hS : (totalStates G : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_ne_zero (by have := one_le_totalStates G; omega)).ne'
  have hA : (numActions G : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_ne_zero (by have := one_le_numActions G; omega)).ne'
  have hTr : (T : ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  field_simp [hS, hA, hTr]

lemma dMaxParam_pos (G : LayeredSpec) {T : ℕ} (hT : 1 ≤ T) : 0 < dMaxParam G T := by
  unfold dMaxParam
  have hS : (0 : ℝ) < totalStates G := by exact_mod_cast one_le_totalStates G
  have hA : (0 : ℝ) < numActions G := by exact_mod_cast one_le_numActions G
  have heps : 0 < epsParam G T := epsParam_pos G hT
  have hlog : 0 < Real.log (1 + 1 / epsParam G T) :=
    Real.log_pos (by linarith [div_pos zero_lt_one heps])
  positivity

lemma etaEpoch_pos (G : LayeredSpec) {T : ℕ} (hT : 1 ≤ T) (r : ℕ) :
    0 < etaEpoch G T r := by
  unfold etaEpoch
  have hH : (0 : ℝ) < G.H := by exact_mod_cast G.hH
  have hd : 0 < dMaxParam G T := dMaxParam_pos G hT
  apply lt_min
  · positivity
  · apply Real.sqrt_pos.mpr
    positivity

lemma etaEpoch_le_inv_8H (G : LayeredSpec) (T r : ℕ) :
    etaEpoch G T r ≤ 1 / (8 * (G.H : ℝ)) := min_le_left _ _

lemma bregman_nonneg (G : LayeredSpec) {T : ℕ} (hT : 1 ≤ T) {r r' : SA G → ℝ}
    (hr : ∀ x, 0 ≤ r x) (hr' : ∀ x, 0 ≤ r' x) : 0 ≤ bregman G T r r' := by
  unfold bregman
  apply Finset.sum_nonneg
  intro x _
  have heps : 0 < epsParam G T := epsParam_pos G hT
  have hpos : 0 < (r x + epsParam G T) / (r' x + epsParam G T) :=
    div_pos (by linarith [hr x]) (by linarith [hr' x])
  linarith [Real.log_le_sub_one_of_pos hpos]

lemma bregman_three_point (G : LayeredSpec) {T : ℕ} (hT : 1 ≤ T) {a b c : SA G → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x) :
    ∑ x : SA G, (1 / (b x + epsParam G T) - 1 / (a x + epsParam G T)) * (c x - a x) =
      bregman G T c b - bregman G T c a - bregman G T a b := by
  unfold bregman
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have heps : 0 < epsParam G T := epsParam_pos G hT
  have ha' : 0 < a x + epsParam G T := by linarith [ha x]
  have hb' : 0 < b x + epsParam G T := by linarith [hb x]
  have hc' : 0 < c x + epsParam G T := by linarith [hc x]
  rw [Real.log_div (ne_of_gt hc') (ne_of_gt hb'),
      Real.log_div (ne_of_gt hc') (ne_of_gt ha'),
      Real.log_div (ne_of_gt ha') (ne_of_gt hb')]
  field_simp [ne_of_gt ha', ne_of_gt hb']
  ring

-- ============================================================================
-- Finite Transition Edge Space, Vector Representations, and Continuity
-- ============================================================================

abbrev TransEdge (G : LayeredSpec) : Type :=
  Σ (k : {k : Fin G.H // k.val + 1 < G.H}),
    G.State k.1 × G.Act × G.State ⟨k.1.val + 1, k.2⟩

def toEdgeVec {G : LayeredSpec} (P : TransMap G) : TransEdge G → ℝ :=
  fun e => P e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2

def ofEdgeVec {G : LayeredSpec} (q : TransEdge G → ℝ) : TransMap G :=
  fun k hk u a v => q ⟨⟨k, hk⟩, (u, a, v)⟩

def policyVec {G : LayeredSpec} (p : Policy G) : SA G → ℝ :=
  fun x => p.prob x.1.1 x.1.2 x.2

def stateOccVec {G : LayeredSpec} (p : SA G → ℝ) (q : TransEdge G → ℝ) :
    ∀ (k : ℕ) (hk : k < G.H), G.State ⟨k, hk⟩ → ℝ
  | 0, _, s => if s = G.s0 then 1 else 0
  | k + 1, hk, v =>
    ∑ u : G.State ⟨k, Nat.lt_of_succ_lt hk⟩, ∑ a : G.Act,
      stateOccVec p q k (Nat.lt_of_succ_lt hk) u *
      p (⟨⟨k, Nat.lt_of_succ_lt hk⟩, u⟩, a) *
      q ⟨⟨⟨k, Nat.lt_of_succ_lt hk⟩, hk⟩, (u, a, v)⟩

lemma stateOccVec_eq_stateOcc {G : LayeredSpec} (p : Policy G) (P : Kernel G) :
    ∀ (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩),
      stateOccVec (policyVec p) (toEdgeVec P.p) k hk s = stateOcc p P k hk s
  | 0, _, _ => rfl
  | k + 1, hk, v => by
    dsimp only [stateOccVec, stateOcc, policyVec, toEdgeVec]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro a _
    rw [stateOccVec_eq_stateOcc p P k (Nat.lt_of_succ_lt hk) u]

lemma continuous_stateOccVec {G : LayeredSpec} :
    ∀ (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩),
      Continuous (fun pq : (SA G → ℝ) × (TransEdge G → ℝ) => stateOccVec pq.1 pq.2 k hk s)
  | 0, _, _ => continuous_const
  | k + 1, hk, v => by
    dsimp only [stateOccVec]
    apply continuous_finset_sum; intro u _
    apply continuous_finset_sum; intro a _
    refine ((continuous_stateOccVec k (Nat.lt_of_succ_lt hk) u).mul ?_).mul ?_
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd

-- ============================================================================
-- Empirical Counts, Nested Confidence Boxes P_t, and Polytopes Q_t', R_t
-- ============================================================================

def visitCount {G : LayeredSpec} {t : ℕ} (τs : Fin t → Traj G) (x : SA G) : ℕ :=
  (Finset.univ.filter (fun s : Fin t => τs s x.1.1 = (x.1.2, x.2))).card

def visitCountPos {G : LayeredSpec} {t : ℕ} (τs : Fin t → Traj G) (x : SA G) : ℝ :=
  max (visitCount τs x : ℝ) 1

lemma visitCountPos_pos {G : LayeredSpec} {t : ℕ} (τs : Fin t → Traj G) (x : SA G) :
    0 < visitCountPos τs x := lt_of_lt_of_le zero_lt_one (le_max_right _ _)

def transCount {G : LayeredSpec} {t : ℕ} (τs : Fin t → Traj G)
    (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act)
    (v : G.State ⟨k.val + 1, hk⟩) : ℕ :=
  (Finset.univ.filter (fun s : Fin t =>
    τs s k = (u, a) ∧ (τs s ⟨k.val + 1, hk⟩).1 = v)).card

def empKernel {G : LayeredSpec} {t : ℕ} (τs : Fin t → Traj G) : TransMap G :=
  fun k hk u a v =>
    let n := visitCount τs (⟨k, u⟩, a)
    if n > 0 then (transCount τs k hk u a v : ℝ) / (n : ℝ)
    else 1 / (layerCard G ⟨k.val + 1, hk⟩ : ℝ)

lemma empKernel_nonneg {G : LayeredSpec} {t : ℕ} (τs : Fin t → Traj G)
    (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act)
    (v : G.State ⟨k.val + 1, hk⟩) : 0 ≤ empKernel τs k hk u a v := by
  dsimp only [empKernel]
  split_ifs <;> positivity

structure BoxBounds (G : LayeredSpec) where
  lo : TransEdge G → ℝ
  hi : TransEdge G → ℝ

def inBox {G : LayeredSpec} (B : BoxBounds G) (P' : Kernel G) : Prop :=
  ∀ e : TransEdge G, B.lo e ≤ toEdgeVec P'.p e ∧ toEdgeVec P'.p e ≤ B.hi e

def boxKernelSet (G : LayeredSpec) (B : BoxBounds G) : Set (TransEdge G → ℝ) :=
  {q | (∀ e, 0 ≤ q e ∧ q e ≤ 1) ∧
       (∀ (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act),
         ∑ v : G.State ⟨k.val + 1, hk⟩, q ⟨⟨k, hk⟩, (u, a, v)⟩ = 1) ∧
       (∀ e, B.lo e ≤ q e ∧ q e ≤ B.hi e)}

def boxKernelToKernel {G : LayeredSpec} {B : BoxBounds G}
    {q : TransEdge G → ℝ} (hq : q ∈ boxKernelSet G B) : Kernel G where
  p := ofEdgeVec q
  nonneg k hk u a v := (hq.1 ⟨⟨k, hk⟩, (u, a, v)⟩).1
  sum_one k hk u a := hq.2.1 k hk u a

lemma kernel_mem_boxKernelSet {G : LayeredSpec} {B : BoxBounds G}
    {P' : Kernel G} (hB : inBox B P') : toEdgeVec P'.p ∈ boxKernelSet G B :=
  ⟨fun e => ⟨P'.nonneg e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2, P'.le_one e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2⟩,
   fun k hk u a => P'.sum_one k hk u a, hB⟩

lemma boxKernelToKernel_inBox {G : LayeredSpec} {B : BoxBounds G}
    {q : TransEdge G → ℝ} (hq : q ∈ boxKernelSet G B) : inBox B (boxKernelToKernel hq) :=
  hq.2.2

lemma isCompact_boxKernelSet (G : LayeredSpec) (B : BoxBounds G) :
    IsCompact (boxKernelSet G B) := by
  have hsub : boxKernelSet G B ⊆ Set.univ.pi (fun _ : TransEdge G => Set.Icc (0 : ℝ) 1) := by
    intro q hq e _
    exact hq.1 e
  have hcomp : IsCompact (Set.univ.pi (fun _ : TransEdge G => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hcomp.of_isClosed_subset ?_ hsub
  have h1 : IsClosed {q : TransEdge G → ℝ | ∀ e, 0 ≤ q e ∧ q e ≤ 1} := by
    have : {q : TransEdge G → ℝ | ∀ e, 0 ≤ q e ∧ q e ≤ 1} =
        ⋂ e : TransEdge G, {q | 0 ≤ q e} ∩ {q | q e ≤ 1} := by
      ext q; simp
    rw [this]
    exact isClosed_iInter fun e =>
      (isClosed_le continuous_const (continuous_apply e)).inter
        (isClosed_le (continuous_apply e) continuous_const)
  have h2 : IsClosed {q : TransEdge G → ℝ |
      ∀ (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act),
        ∑ v : G.State ⟨k.val + 1, hk⟩, q ⟨⟨k, hk⟩, (u, a, v)⟩ = 1} := by
    have : {q : TransEdge G → ℝ |
        ∀ (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act),
          ∑ v : G.State ⟨k.val + 1, hk⟩, q ⟨⟨k, hk⟩, (u, a, v)⟩ = 1} =
        ⋂ (k : {k : Fin G.H // k.val + 1 < G.H}), ⋂ (u : G.State k.1), ⋂ (a : G.Act),
          {q | ∑ v : G.State ⟨k.1.val + 1, k.2⟩, q ⟨k, (u, a, v)⟩ = 1} := by
      ext q; simp
    rw [this]
    refine isClosed_iInter fun k => isClosed_iInter fun u => isClosed_iInter fun a => ?_
    exact isClosed_eq (continuous_finset_sum _ fun v _ => continuous_apply _) continuous_const
  have h3 : IsClosed {q : TransEdge G → ℝ | ∀ e, B.lo e ≤ q e ∧ q e ≤ B.hi e} := by
    have : {q : TransEdge G → ℝ | ∀ e, B.lo e ≤ q e ∧ q e ≤ B.hi e} =
        ⋂ e : TransEdge G, {q | B.lo e ≤ q e} ∩ {q | q e ≤ B.hi e} := by
      ext q; simp
    rw [this]
    exact isClosed_iInter fun e =>
      (isClosed_le continuous_const (continuous_apply e)).inter
        (isClosed_le (continuous_apply e) continuous_const)
  exact h1.inter (h2.inter h3)

def fullBox (G : LayeredSpec) : BoxBounds G where
  lo _ := 0
  hi _ := 1

def rawBox (G : LayeredSpec) (T : ℕ) {t : ℕ} (τs : Fin t → Traj G) : BoxBounds G where
  lo e :=
    let n := visitCount τs (⟨e.1.1, e.2.1⟩, e.2.2.1)
    if n > 0 then
      let phat := empKernel τs e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2
      max 0 (phat - (2 * Real.sqrt (phat * iotaParam G T / (n : ℝ)) + 4 * iotaParam G T / (n : ℝ)))
    else 0
  hi e :=
    let n := visitCount τs (⟨e.1.1, e.2.1⟩, e.2.2.1)
    if n > 0 then
      let phat := empKernel τs e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2
      min 1 (phat + (2 * Real.sqrt (phat * iotaParam G T / (n : ℝ)) + 4 * iotaParam G T / (n : ℝ)))
    else 1

def intersectBox {G : LayeredSpec} (B1 B2 : BoxBounds G) : BoxBounds G where
  lo e := max (B1.lo e) (B2.lo e)
  hi e := min (B1.hi e) (B2.hi e)

lemma inBox_intersectBox {G : LayeredSpec} {B1 B2 : BoxBounds G} {P' : Kernel G} :
    inBox (intersectBox B1 B2) P' ↔ inBox B1 P' ∧ inBox B2 P' := by
  constructor
  · intro h
    exact ⟨fun e => ⟨le_trans (le_max_left _ _) (h e).1, le_trans (h e).2 (min_le_left _ _)⟩,
           fun e => ⟨le_trans (le_max_right _ _) (h e).1, le_trans (h e).2 (min_le_right _ _)⟩⟩
  · rintro ⟨h1, h2⟩ e
    exact ⟨max_le (h1 e).1 (h2 e).1, le_min (h1 e).2 (h2 e).2⟩

def confBox (G : LayeredSpec) (T : ℕ) : ∀ {t : ℕ}, (Fin t → Traj G) → BoxBounds G
  | 0, _ => fullBox G
  | t + 1, τs =>
    let prev := confBox G T (fun i : Fin t => τs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let cand := intersectBox prev (rawBox G T τs)
    @ite _ (boxKernelSet G cand).Nonempty (Classical.propDecidable _) cand prev

lemma confBox_nonempty (G : LayeredSpec) (T : ℕ) :
    ∀ {t : ℕ} (τs : Fin t → Traj G), (boxKernelSet G (confBox G T τs)).Nonempty
  | 0, _ => by
    let P0 : Kernel G :=
      { p := fun k hk _ _ _ => 1 / (layerCard G ⟨k.val + 1, hk⟩ : ℝ)
        nonneg := fun _ _ _ _ _ => by positivity
        sum_one := fun k hk _ _ => by simp [layerCard] }
    exact ⟨toEdgeVec P0.p, kernel_mem_boxKernelSet
      (fun e => ⟨P0.nonneg e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2,
                 P0.le_one e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2⟩)⟩
  | t + 1, τs => by
    dsimp only [confBox]
    split_ifs with hne
    · exact hne
    · exact confBox_nonempty G T (fun i : Fin t => τs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

lemma confBox_step_tighter (G : LayeredSpec) (T : ℕ) {t : ℕ} (τs : Fin (t + 1) → Traj G) :
    let prev := confBox G T (fun i : Fin t => τs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let cur := confBox G T τs
    ∀ e, prev.lo e ≤ cur.lo e ∧ cur.hi e ≤ prev.hi e := by
  intro prev cur e
  dsimp only [cur, confBox]
  split_ifs
  · exact ⟨le_max_left _ _, min_le_left _ _⟩
  · exact ⟨le_rfl, le_rfl⟩

-- Extended occupancy polytope Q_t' and marginal occupancy polytope R_t
def extPoly (G : LayeredSpec) (T : ℕ) (B : BoxBounds G) :
    Set ((SA G → ℝ) × (TransEdge G → ℝ)) :=
  {rq | (∀ x, 0 ≤ rq.1 x ∧ rq.1 x ≤ 1) ∧
        (∀ e, 0 ≤ rq.2 e ∧ rq.2 e ≤ 1) ∧
        (∀ (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act),
          ∑ v : G.State ⟨k.val + 1, hk⟩, rq.2 ⟨⟨k, hk⟩, (u, a, v)⟩ = rq.1 (⟨k, u⟩, a)) ∧
        (∀ s : G.State ⟨0, G.hH⟩,
          ∑ a : G.Act, rq.1 (⟨⟨0, G.hH⟩, s⟩, a) = if s = G.s0 then 1 else 0) ∧
        (∀ (k : Fin G.H) (hk : k.val + 1 < G.H) (v : G.State ⟨k.val + 1, hk⟩),
          ∑ a : G.Act, rq.1 (⟨⟨k.val + 1, hk⟩, v⟩, a) =
          ∑ u : G.State k, ∑ a : G.Act, rq.2 ⟨⟨k, hk⟩, (u, a, v)⟩) ∧
        (∀ (s : FullState G) (a : G.Act),
          (1 / ((numActions G : ℝ) * (T : ℝ))) * (∑ a' : G.Act, rq.1 (s, a')) ≤ rq.1 (s, a)) ∧
        (∀ e : TransEdge G,
          B.lo e * rq.1 (⟨e.1.1, e.2.1⟩, e.2.2.1) ≤ rq.2 e ∧
          rq.2 e ≤ B.hi e * rq.1 (⟨e.1.1, e.2.1⟩, e.2.2.1))}

def margPoly (G : LayeredSpec) (T : ℕ) (B : BoxBounds G) : Set (SA G → ℝ) :=
  Prod.fst '' extPoly G T B

lemma isCompact_extPoly (G : LayeredSpec) (T : ℕ) (B : BoxBounds G) :
    IsCompact (extPoly G T B) := by
  let box1 : Set (SA G → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
  let box2 : Set (TransEdge G → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
  have hcomp : IsCompact (box1 ×ˢ box2) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : extPoly G T B ⊆ box1 ×ˢ box2 := by
    intro rq hrq
    exact ⟨fun x _ => hrq.1 x, fun e _ => hrq.2.1 e⟩
  refine hcomp.of_isClosed_subset ?_ hsub
  have hc1 : IsClosed {rq : (SA G → ℝ) × (TransEdge G → ℝ) | ∀ x, 0 ≤ rq.1 x ∧ rq.1 x ≤ 1} := by
    have : {rq : (SA G → ℝ) × (TransEdge G → ℝ) | ∀ x, 0 ≤ rq.1 x ∧ rq.1 x ≤ 1} =
        ⋂ x : SA G, {rq | 0 ≤ rq.1 x} ∩ {rq | rq.1 x ≤ 1} := by ext rq; simp
    rw [this]
    exact isClosed_iInter fun x =>
      (isClosed_le continuous_const ((continuous_apply x).comp continuous_fst)).inter
        (isClosed_le ((continuous_apply x).comp continuous_fst) continuous_const)
  have hc2 : IsClosed {rq : (SA G → ℝ) × (TransEdge G → ℝ) | ∀ e, 0 ≤ rq.2 e ∧ rq.2 e ≤ 1} := by
    have : {rq : (SA G → ℝ) × (TransEdge G → ℝ) | ∀ e, 0 ≤ rq.2 e ∧ rq.2 e ≤ 1} =
        ⋂ e : TransEdge G, {rq | 0 ≤ rq.2 e} ∩ {rq | rq.2 e ≤ 1} := by ext rq; simp
    rw [this]
    exact isClosed_iInter fun e =>
      (isClosed_le continuous_const ((continuous_apply e).comp continuous_snd)).inter
        (isClosed_le ((continuous_apply e).comp continuous_snd) continuous_const)
  have hc3 : IsClosed {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
      ∀ (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act),
        ∑ v : G.State ⟨k.val + 1, hk⟩, rq.2 ⟨⟨k, hk⟩, (u, a, v)⟩ = rq.1 (⟨k, u⟩, a)} := by
    have hEq : {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
        ∀ (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act),
          ∑ v : G.State ⟨k.val + 1, hk⟩, rq.2 ⟨⟨k, hk⟩, (u, a, v)⟩ = rq.1 (⟨k, u⟩, a)} =
        ⋂ (k : {k : Fin G.H // k.val + 1 < G.H}), ⋂ (u : G.State k.1), ⋂ (a : G.Act),
        {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
          ∑ v : G.State ⟨k.1.val + 1, k.2⟩, rq.2 ⟨k, (u, a, v)⟩ = rq.1 (⟨k.1, u⟩, a)} := by
      ext rq; simp
    rw [hEq]
    refine isClosed_iInter fun k => isClosed_iInter fun u => isClosed_iInter fun a => ?_
    exact isClosed_eq
      (continuous_finset_sum _ fun v _ => (continuous_apply _).comp continuous_snd)
      ((continuous_apply _).comp continuous_fst)
  have hc4 : IsClosed {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
      ∀ s : G.State ⟨0, G.hH⟩, ∑ a : G.Act, rq.1 (⟨⟨0, G.hH⟩, s⟩, a) = if s = G.s0 then 1 else 0} := by
    have hEq : {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
        ∀ s : G.State ⟨0, G.hH⟩, ∑ a : G.Act, rq.1 (⟨⟨0, G.hH⟩, s⟩, a) = if s = G.s0 then 1 else 0} =
        ⋂ s : G.State ⟨0, G.hH⟩,
        {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
          ∑ a : G.Act, rq.1 (⟨⟨0, G.hH⟩, s⟩, a) = if s = G.s0 then 1 else 0} := by ext rq; simp
    rw [hEq]
    exact isClosed_iInter fun s =>
      isClosed_eq (continuous_finset_sum _ fun a _ => (continuous_apply _).comp continuous_fst)
        continuous_const
  have hc5 : IsClosed {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
      ∀ (k : Fin G.H) (hk : k.val + 1 < G.H) (v : G.State ⟨k.val + 1, hk⟩),
        ∑ a : G.Act, rq.1 (⟨⟨k.val + 1, hk⟩, v⟩, a) =
        ∑ u : G.State k, ∑ a : G.Act, rq.2 ⟨⟨k, hk⟩, (u, a, v)⟩} := by
    have hEq : {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
        ∀ (k : Fin G.H) (hk : k.val + 1 < G.H) (v : G.State ⟨k.val + 1, hk⟩),
          ∑ a : G.Act, rq.1 (⟨⟨k.val + 1, hk⟩, v⟩, a) =
          ∑ u : G.State k, ∑ a : G.Act, rq.2 ⟨⟨k, hk⟩, (u, a, v)⟩} =
        ⋂ (k : {k : Fin G.H // k.val + 1 < G.H}), ⋂ (v : G.State ⟨k.1.val + 1, k.2⟩),
        {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
          ∑ a : G.Act, rq.1 (⟨⟨k.1.val + 1, k.2⟩, v⟩, a) =
          ∑ u : G.State k.1, ∑ a : G.Act, rq.2 ⟨k, (u, a, v)⟩} := by ext rq; simp
    rw [hEq]
    refine isClosed_iInter fun k => isClosed_iInter fun v => ?_
    exact isClosed_eq
      (continuous_finset_sum _ fun a _ => (continuous_apply _).comp continuous_fst)
      (continuous_finset_sum _ fun u _ =>
        continuous_finset_sum _ fun a _ => (continuous_apply _).comp continuous_snd)
  have hc6 : IsClosed {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
      ∀ (s : FullState G) (a : G.Act),
        (1 / ((numActions G : ℝ) * (T : ℝ))) * (∑ a' : G.Act, rq.1 (s, a')) ≤ rq.1 (s, a)} := by
    have hEq : {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
        ∀ (s : FullState G) (a : G.Act),
          (1 / ((numActions G : ℝ) * (T : ℝ))) * (∑ a' : G.Act, rq.1 (s, a')) ≤ rq.1 (s, a)} =
        ⋂ s : FullState G, ⋂ a : G.Act,
        {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
          (1 / ((numActions G : ℝ) * (T : ℝ))) * (∑ a' : G.Act, rq.1 (s, a')) ≤ rq.1 (s, a)} := by
      ext rq; simp
    rw [hEq]
    refine isClosed_iInter fun s => isClosed_iInter fun a => ?_
    exact isClosed_le
      (continuous_const.mul (continuous_finset_sum _ fun a' _ => (continuous_apply _).comp continuous_fst))
      ((continuous_apply _).comp continuous_fst)
  have hc7 : IsClosed {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
      ∀ e : TransEdge G,
        B.lo e * rq.1 (⟨e.1.1, e.2.1⟩, e.2.2.1) ≤ rq.2 e ∧
        rq.2 e ≤ B.hi e * rq.1 (⟨e.1.1, e.2.1⟩, e.2.2.1)} := by
    have hEq : {rq : (SA G → ℝ) × (TransEdge G → ℝ) |
        ∀ e : TransEdge G,
          B.lo e * rq.1 (⟨e.1.1, e.2.1⟩, e.2.2.1) ≤ rq.2 e ∧
          rq.2 e ≤ B.hi e * rq.1 (⟨e.1.1, e.2.1⟩, e.2.2.1)} =
        ⋂ e : TransEdge G,
        {rq : (SA G → ℝ) × (TransEdge G → ℝ) | B.lo e * rq.1 (⟨e.1.1, e.2.1⟩, e.2.2.1) ≤ rq.2 e} ∩
        {rq : (SA G → ℝ) × (TransEdge G → ℝ) | rq.2 e ≤ B.hi e * rq.1 (⟨e.1.1, e.2.1⟩, e.2.2.1)} := by
      ext rq; simp
    rw [hEq]
    refine isClosed_iInter fun e => ?_
    let x0 : SA G := (⟨e.1.1, e.2.1⟩, e.2.2.1)
    exact (isClosed_le (continuous_const.mul ((continuous_apply x0).comp continuous_fst))
        ((continuous_apply e).comp continuous_snd)).inter
      (isClosed_le ((continuous_apply e).comp continuous_snd)
        (continuous_const.mul ((continuous_apply x0).comp continuous_fst)))
  exact hc1.inter (hc2.inter (hc3.inter (hc4.inter (hc5.inter (hc6.inter hc7)))))

lemma isCompact_margPoly (G : LayeredSpec) (T : ℕ) (B : BoxBounds G) :
    IsCompact (margPoly G T B) :=
  (isCompact_extPoly G T B).image continuous_fst

lemma convex_extPoly (G : LayeredSpec) (T : ℕ) (B : BoxBounds G) :
    Convex ℝ (extPoly G T B) := by
  intro rq1 h1 rq2 h2 a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ a * rq1.1 x + b * rq2.1 x ∧ a * rq1.1 x + b * rq2.1 x ≤ 1
    exact ⟨by nlinarith [(h1.1 x).1, (h2.1 x).1], by nlinarith [(h1.1 x).2, (h2.1 x).2]⟩
  · intro e
    change 0 ≤ a * rq1.2 e + b * rq2.2 e ∧ a * rq1.2 e + b * rq2.2 e ≤ 1
    exact ⟨by nlinarith [(h1.2.1 e).1, (h2.2.1 e).1], by nlinarith [(h1.2.1 e).2, (h2.2.1 e).2]⟩
  · intro k hk u act
    change ∑ v, (a * rq1.2 ⟨⟨k, hk⟩, (u, act, v)⟩ + b * rq2.2 ⟨⟨k, hk⟩, (u, act, v)⟩) =
      a * rq1.1 (⟨k, u⟩, act) + b * rq2.1 (⟨k, u⟩, act)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      h1.2.2.1 k hk u act, h2.2.2.1 k hk u act]
  · intro s
    change ∑ act, (a * rq1.1 (⟨⟨0, G.hH⟩, s⟩, act) + b * rq2.1 (⟨⟨0, G.hH⟩, s⟩, act)) =
      if s = G.s0 then 1 else 0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      h1.2.2.2.1 s, h2.2.2.2.1 s]
    split_ifs <;> linarith
  · intro k hk v
    change ∑ act, (a * rq1.1 (⟨⟨k.val + 1, hk⟩, v⟩, act) + b * rq2.1 (⟨⟨k.val + 1, hk⟩, v⟩, act)) =
      ∑ u, ∑ act, (a * rq1.2 ⟨⟨k, hk⟩, (u, act, v)⟩ + b * rq2.2 ⟨⟨k, hk⟩, (u, act, v)⟩)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      h1.2.2.2.2.1 k hk v, h2.2.2.2.2.1 k hk v]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  · intro s act
    change (1 / ((numActions G : ℝ) * (T : ℝ))) *
      (∑ a', (a * rq1.1 (s, a') + b * rq2.1 (s, a'))) ≤ a * rq1.1 (s, act) + b * rq2.1 (s, act)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1' := h1.2.2.2.2.2.1 s act
    have h2' := h2.2.2.2.2.2.1 s act
    nlinarith
  · intro e
    change B.lo e * (a * rq1.1 (⟨e.1.1, e.2.1⟩, e.2.2.1) + b * rq2.1 (⟨e.1.1, e.2.1⟩, e.2.2.1)) ≤
      a * rq1.2 e + b * rq2.2 e ∧
      a * rq1.2 e + b * rq2.2 e ≤
      B.hi e * (a * rq1.1 (⟨e.1.1, e.2.1⟩, e.2.2.1) + b * rq2.1 (⟨e.1.1, e.2.1⟩, e.2.2.1))
    have h1' := h1.2.2.2.2.2.2 e
    have h2' := h2.2.2.2.2.2.2 e
    exact ⟨by nlinarith, by nlinarith⟩

lemma convex_margPoly (G : LayeredSpec) (T : ℕ) (B : BoxBounds G) :
    Convex ℝ (margPoly G T B) := by
  intro r1 hr1 r2 hr2 a b ha hb hab
  rcases hr1 with ⟨rq1, hq1, rfl⟩
  rcases hr2 with ⟨rq2, hq2, rfl⟩
  exact ⟨a • rq1 + b • rq2, convex_extPoly G T B hq1 hq2 ha hb hab, rfl⟩

lemma saOcc_mem_margPoly {G : LayeredSpec} {T : ℕ} {B : BoxBounds G}
    (p : Policy G) (P' : Kernel G) (hB : inBox B P')
    (hp : ∀ h s a, 1 / ((numActions G : ℝ) * (T : ℝ)) ≤ p.prob h s a) :
    saOcc p P' ∈ margPoly G T B := by
  let q : TransEdge G → ℝ := fun e =>
    saOcc p P' (⟨e.1.1, e.2.1⟩, e.2.2.1) * P'.p e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2
  refine ⟨(saOcc p P', q), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro x; exact ⟨saOcc_nonneg p P' x, saOcc_le_one p P' x⟩
  · intro e
    exact ⟨mul_nonneg (saOcc_nonneg p P' _) (P'.nonneg _ _ _ _ _),
      by nlinarith [saOcc_le_one p P' (⟨e.1.1, e.2.1⟩, e.2.2.1),
        P'.le_one e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2, saOcc_nonneg p P' (⟨e.1.1, e.2.1⟩, e.2.2.1)]⟩
  · intro k hk u a
    dsimp only [q]
    rw [← Finset.mul_sum, P'.sum_one k hk u a, mul_one]
  · intro s
    rw [sum_saOcc_act]
    rfl
  · intro k hk v
    rw [sum_saOcc_act]
    dsimp only [stateOccFull, stateOcc, q, saOcc]
  · intro s a
    rw [sum_saOcc_act]
    dsimp only [saOcc, stateOccFull]
    have hocc := stateOcc_nonneg p P' s.1.val s.1.isLt s.2
    have := hp s.1 s.2 a
    nlinarith
  · intro e
    dsimp only [q]
    have hocc := saOcc_nonneg p P' (⟨e.1.1, e.2.1⟩, e.2.2.1)
    have hbe := hB e
    dsimp only [toEdgeVec] at hbe
    exact ⟨by nlinarith, by nlinarith⟩

lemma nonempty_margPoly {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T) {B : BoxBounds G}
    (hB : (boxKernelSet G B).Nonempty) : (margPoly G T B).Nonempty := by
  rcases hB with ⟨q, hq⟩
  refine ⟨saOcc (uniformPolicy G) (boxKernelToKernel hq),
    saOcc_mem_margPoly (uniformPolicy G) (boxKernelToKernel hq) (boxKernelToKernel_inBox hq) ?_⟩
  intro _ _ _
  dsimp only [uniformPolicy]
  have hA : (0 : ℝ) < numActions G := by exact_mod_cast one_le_numActions G
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hden : (numActions G : ℝ) ≤ (numActions G : ℝ) * (T : ℝ) := by nlinarith
  rw [one_div, one_div]
  exact inv_anti₀ hA hden

lemma margPoly_mono {G : LayeredSpec} {T : ℕ} {B1 B2 : BoxBounds G}
    (h : ∀ e, B1.lo e ≤ B2.lo e ∧ B2.hi e ≤ B1.hi e) :
    margPoly G T B2 ⊆ margPoly G T B1 := by
  rintro r ⟨rq, hq, rfl⟩
  refine ⟨rq, ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, ?_⟩, rfl⟩
  intro e
  have hrnn := (hq.1 (⟨e.1.1, e.2.1⟩, e.2.2.1)).1
  have he := h e
  have hqe := hq.2.2.2.2.2.2 e
  exact ⟨by nlinarith, by nlinarith⟩

lemma margPoly_mem_bounds {G : LayeredSpec} {T : ℕ} {B : BoxBounds G} {r : SA G → ℝ}
    (hr : r ∈ margPoly G T B) :
    (∀ x, 0 ≤ r x ∧ r x ≤ 1) ∧
    (∀ h : Fin G.H, ∑ s : G.State h, ∑ a : G.Act, r (⟨h, s⟩, a) = 1) ∧
    ∑ x : SA G, r x = (G.H : ℝ) := by
  rcases hr with ⟨⟨r, q⟩, hq, rfl⟩
  have hlayer : ∀ (k : ℕ) (hk : k < G.H), ∑ s : G.State ⟨k, hk⟩, ∑ a : G.Act, r (⟨⟨k, hk⟩, s⟩, a) = 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin G.H) = ⟨0, G.hH⟩ := rfl
      simp_rw [hq.2.2.2.1]
      simp
    | succ k ih =>
      intro hk
      have hk' : k < G.H := Nat.lt_of_succ_lt hk
      simp_rw [hq.2.2.2.2.1 ⟨k, hk'⟩ hk]
      rw [Finset.sum_comm]
      have hinner : ∀ u : G.State ⟨k, hk'⟩,
          ∑ v : G.State ⟨k + 1, hk⟩, ∑ a : G.Act, q ⟨⟨⟨k, hk'⟩, hk⟩, (u, a, v)⟩ =
          ∑ a : G.Act, r (⟨⟨k, hk'⟩, u⟩, a) := by
        intro u
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        exact hq.2.2.1 ⟨k, hk'⟩ hk u a
      simp_rw [hinner]
      exact ih hk'
  refine ⟨hq.1, fun h => hlayer h.val h.isLt, ?_⟩
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  have h1 : ∀ h : Fin G.H, ∑ s : G.State h, ∑ a : G.Act, r (⟨h, s⟩, a) = 1 :=
    fun h => hlayer h.val h.isLt
  simp [h1]

-- ============================================================================
-- Section 4.0: Policy Extraction and Occupancy Realization
-- ============================================================================

def stateMarg {G : LayeredSpec} (r : SA G → ℝ) (s : FullState G) : ℝ :=
  ∑ a : G.Act, r (s, a)

def extractPolicyVec {G : LayeredSpec} (r : SA G → ℝ) : SA G → ℝ :=
  fun x =>
    let rs := stateMarg r x.1
    if 0 < rs then r x / rs else 1 / (numActions G : ℝ)

def extractPolicy {G : LayeredSpec} (r : SA G → ℝ) (hr_nn : ∀ x, 0 ≤ r x) : Policy G where
  prob h s a := extractPolicyVec r (⟨h, s⟩, a)
  nonneg h s a := by
    dsimp only [extractPolicyVec]
    split_ifs with hpos
    · exact div_nonneg (hr_nn _) (le_of_lt hpos)
    · positivity
  sum_one h s := by
    dsimp only [extractPolicyVec]
    by_cases hpos : 0 < stateMarg r ⟨h, s⟩
    · simp only [if_pos hpos, div_eq_mul_inv]
      rw [← Finset.sum_mul]
      exact mul_inv_cancel₀ (ne_of_gt hpos)
    · simp only [if_neg hpos]
      simp [numActions]

lemma extractPolicy_ge_min {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T) {B : BoxBounds G}
    {r : SA G → ℝ} (hr : r ∈ margPoly G T B) (hr_nn : ∀ x, 0 ≤ r x)
    (h : Fin G.H) (s : G.State h) (a : G.Act) :
    1 / ((numActions G : ℝ) * (T : ℝ)) ≤ (extractPolicy r hr_nn).prob h s a := by
  rcases hr with ⟨⟨r, q⟩, hq, rfl⟩
  dsimp only [extractPolicy, extractPolicyVec]
  by_cases hpos : 0 < stateMarg r ⟨h, s⟩
  · rw [if_pos hpos, le_div_iff₀ hpos]
    exact hq.2.2.2.2.2.1 ⟨h, s⟩ a
  · rw [if_neg hpos]
    have hA : (0 : ℝ) < numActions G := by exact_mod_cast one_le_numActions G
    have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hden : (numActions G : ℝ) ≤ (numActions G : ℝ) * (T : ℝ) := by nlinarith
    rw [one_div, one_div]
    exact inv_anti₀ hA hden

lemma policy_occupancy_realization {G : LayeredSpec} {T : ℕ} {B : BoxBounds G}
    (hBne : (boxKernelSet G B).Nonempty)
    {r : SA G → ℝ} (hr : r ∈ margPoly G T B) (hr_nn : ∀ x, 0 ≤ r x) :
    ∃ P' : Kernel G, inBox B P' ∧
      (∀ x : SA G, saOcc (extractPolicy r hr_nn) P' x = r x) ∧
      (∀ s : FullState G, stateOccFull (extractPolicy r hr_nn) P' s = stateMarg r s) := by
  rcases hr with ⟨⟨r, q⟩, hq, rfl⟩
  rcases hBne with ⟨q0, hq0⟩
  let P0 := boxKernelToKernel hq0
  let P' : Kernel G :=
    { p := fun k hk u a v =>
        if 0 < r (⟨k, u⟩, a) then q ⟨⟨k, hk⟩, (u, a, v)⟩ / r (⟨k, u⟩, a)
        else P0.p k hk u a v
      nonneg := fun k hk u a v => by
        split_ifs with hpos
        · exact div_nonneg (hq.2.1 _).1 (le_of_lt hpos)
        · exact P0.nonneg k hk u a v
      sum_one := fun k hk u a => by
        by_cases hpos : 0 < r (⟨k, u⟩, a)
        · simp only [if_pos hpos, div_eq_mul_inv]
          rw [← Finset.sum_mul, hq.2.2.1 k hk u a]
          exact mul_inv_cancel₀ (ne_of_gt hpos)
        · simp only [if_neg hpos]
          exact P0.sum_one k hk u a }
  have hP'box : inBox B P' := by
    intro e
    dsimp only [toEdgeVec, P']
    by_cases hpos : 0 < r (⟨e.1.1, e.2.1⟩, e.2.2.1)
    · rw [if_pos hpos]
      have hbe := hq.2.2.2.2.2.2 e
      exact ⟨(le_div_iff₀ hpos).mpr hbe.1, (div_le_iff₀ hpos).mpr hbe.2⟩
    · rw [if_neg hpos]
      exact boxKernelToKernel_inBox hq0 e
  have hocc : ∀ (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩),
      stateOcc (extractPolicy r hr_nn) P' k hk s = stateMarg r ⟨⟨k, hk⟩, s⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk s
      dsimp only [stateOcc, stateMarg]
      exact (hq.2.2.2.1 s).symm
    | succ k ih =>
      intro hk v
      have hk' : k < G.H := Nat.lt_of_succ_lt hk
      dsimp only [stateOcc, stateMarg]
      rw [hq.2.2.2.2.1 ⟨k, hk'⟩ hk v]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro a _
      rw [ih hk' u]
      have hsa : stateMarg r ⟨⟨k, hk'⟩, u⟩ * (extractPolicy r hr_nn).prob ⟨k, hk'⟩ u a =
          r (⟨⟨k, hk'⟩, u⟩, a) := by
        dsimp only [extractPolicy, extractPolicyVec]
        by_cases hpos : 0 < stateMarg r ⟨⟨k, hk'⟩, u⟩
        · rw [if_pos hpos, mul_div_cancel₀ _ (ne_of_gt hpos)]
        · rw [if_neg hpos]
          have hmarg0 : stateMarg r ⟨⟨k, hk'⟩, u⟩ = 0 := by
            have hnn : 0 ≤ stateMarg r ⟨⟨k, hk'⟩, u⟩ :=
              Finset.sum_nonneg fun a' _ => hr_nn _
            linarith
          have hra0 : r (⟨⟨k, hk'⟩, u⟩, a) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => hr_nn _)).mp hmarg0 a (Finset.mem_univ a)
          rw [hmarg0, hra0, zero_mul]
      rw [hsa]
      dsimp only [P']
      by_cases hpos : 0 < r (⟨⟨k, hk'⟩, u⟩, a)
      · rw [if_pos hpos, mul_div_cancel₀ _ (ne_of_gt hpos)]
      · rw [if_neg hpos]
        have hra0 : r (⟨⟨k, hk'⟩, u⟩, a) = 0 := by linarith [hr_nn (⟨⟨k, hk'⟩, u⟩, a)]
        have hq0' : q ⟨⟨⟨k, hk'⟩, hk⟩, (u, a, v)⟩ = 0 := by
          have hsum0 : ∑ v' : G.State ⟨k + 1, hk⟩, q ⟨⟨⟨k, hk'⟩, hk⟩, (u, a, v')⟩ = 0 := by
            rw [hq.2.2.1 ⟨k, hk'⟩ hk u a]
            exact hra0
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun v' _ => (hq.2.1 _).1)).mp
            hsum0 v (Finset.mem_univ v)
        rw [hra0, hq0', zero_mul]
  refine ⟨P', hP'box, ?_, fun s => hocc s.1.val s.1.isLt s.2⟩
  intro x
  rcases x with ⟨⟨h, s⟩, a⟩
  dsimp only [saOcc]
  rw [hocc h.val h.isLt s]
  dsimp only [extractPolicy, extractPolicyVec]
  by_cases hpos : 0 < stateMarg r ⟨h, s⟩
  · rw [if_pos hpos, mul_div_cancel₀ _ (ne_of_gt hpos)]
  · rw [if_neg hpos]
    have hmarg0 : stateMarg r ⟨h, s⟩ = 0 := by
      have hnn : 0 ≤ stateMarg r ⟨h, s⟩ := Finset.sum_nonneg fun a' _ => hr_nn _
      linarith
    have hra0 : r (⟨h, s⟩, a) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => hr_nn _)).mp hmarg0 a (Finset.mem_univ a)
    rw [hmarg0, hra0, zero_mul]

-- ============================================================================
-- Compact Optimization, Unique Argmin Continuity, and 1D First-Order Optimality
-- ============================================================================

lemma exists_unique_minimizer {α : Type*} [Fintype α] {K : Set (α → ℝ)}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    {F : (α → ℝ) → ℝ} (hF_cont : ContinuousOn F K)
    (hF_strict : ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      F ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < (F x + F y) / 2) :
    ∃! x : α → ℝ, x ∈ K ∧ IsMinOn F K x := by
  rcases hK_comp.exists_isMinOn hK_ne hF_cont with ⟨x0, hx0K, hx0min⟩
  refine ⟨x0, ⟨hx0K, hx0min⟩, ?_⟩
  rintro y ⟨hyK, hymin⟩
  by_contra hne
  have hlt := hF_strict y hyK x0 hx0K hne
  have hmid2 : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x0 ∈ K :=
    hK_conv hyK hx0K (by norm_num) (by norm_num) (by norm_num)
  have hle_x : F x0 ≤ F ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x0) := hx0min hmid2
  have hle_y : F y ≤ F x0 := hymin hx0K
  have hle_x2 : F x0 ≤ F y := hx0min hyK
  linarith

lemma continuous_unique_minimizer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {F : X → Y → ℝ}
    (hF : Continuous (Function.uncurry F))
    {g : X → Y} (hg_mem : ∀ x, g x ∈ K)
    (hg_min : ∀ x, IsMinOn (F x) K (g x))
    (hg_uniq : ∀ x y, y ∈ K → IsMinOn (F x) K y → y = g x) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_nhds]
  intro U hUopen hgxU
  have hKU_comp : IsCompact (K \ U) := hK.diff hUopen
  have hstrict : ∀ y ∈ K \ U, F x (g x) < F x y := by
    intro y ⟨hyK, hyU⟩
    have hle0 : F x (g x) ≤ F x y := hg_min x hyK
    rcases eq_or_lt_of_le hle0 with hEq | hlt
    · exfalso
      have hymin : IsMinOn (F x) K y := fun z hz => by rw [← hEq]; exact hg_min x hz
      have hyeq := hg_uniq x y hyK hymin
      rw [hyeq] at hyU
      exact hyU hgxU
    · exact hlt
  have hrect : ∀ y ∈ K \ U, ∃ W ∈ nhds x, ∃ V ∈ nhds y, IsOpen V ∧
      ∀ x' ∈ W, ∀ y' ∈ V, F x' (g x) < F x' y' := by
    intro y hy
    have hcont : Continuous (fun p : X × Y => F p.1 p.2 - F p.1 (g x)) :=
      hF.sub (hF.comp (continuous_fst.prodMk continuous_const))
    have hpos : (0 : ℝ) < F x y - F x (g x) := sub_pos.mpr (hstrict y hy)
    have hnhds : {p : X × Y | 0 < F p.1 p.2 - F p.1 (g x)} ∈ nhds (x, y) :=
      hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨W, hW, V, hV, hsub⟩
    rcases mem_nhds_iff.mp hV with ⟨V', hV'sub, hV'open, hyV'⟩
    exact ⟨W, hW, V', hV'open.mem_nhds hyV', hV'open,
      fun x' hx' y' hy' => sub_pos.mp (hsub (Set.mk_mem_prod hx' (hV'sub hy')))⟩
  choose W hW V hV hVopen hlt using hrect
  have hcov : K \ U ⊆ ⋃ (y : (K \ U : Set Y)), V y.1 y.2 := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_of_mem_nhds (hV y hy)⟩
  rcases hKU_comp.elim_finite_subcover (fun y : (K \ U : Set Y) => V y.1 y.2)
    (fun y => hVopen y.1 y.2) hcov with ⟨t, ht⟩
  have hW_mem : (⋂ y ∈ t, W y.1 y.2) ∈ nhds x :=
    (Filter.biInter_finset_mem t).mpr fun y _ => hW y.1 y.2
  filter_upwards [hW_mem] with x' hx'
  by_contra hnotU
  have hmem : g x' ∈ K \ U := ⟨hg_mem x', hnotU⟩
  have hcov' := ht hmem
  simp only [Set.mem_iUnion] at hcov'
  rcases hcov' with ⟨y, hyt, hyV⟩
  have hx'W : x' ∈ W y.1 y.2 := (Set.mem_iInter₂.mp hx') y hyt
  have hgt : F x' (g x) < F x' (g x') := hlt y.1 y.2 x' hx'W (g x') hyV
  have hle : F x' (g x') ≤ F x' (g x) := hg_min x' (hg_mem x)
  linarith

lemma continuous_sSup_on_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) (hKne : K.Nonempty)
    {F : X → Y → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x => sSup (F x '' K)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hmax : ∀ z : X, ∃ y ∈ K, IsMaxOn (F z) K y ∧ sSup (F z '' K) = F z y := by
    intro z
    have hcont : ContinuousOn (F z) K :=
      (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
    rcases hK.exists_isMaxOn hKne hcont with ⟨y, hyK, hymax⟩
    refine ⟨y, hyK, hymax, ?_⟩
    apply le_antisymm
    · exact csSup_le (hKne.image _) (by rintro _ ⟨w, hwK, rfl⟩; exact hymax hwK)
    · exact le_csSup (hK.image_of_continuousOn hcont).bddAbove ⟨y, hyK, rfl⟩
  rcases hmax x with ⟨y0, hy0K, hy0max, hsup0⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hlo : ∀ᶠ x' in nhds x, sSup (F x '' K) - ε < sSup (F x' '' K) := by
    have hc0 : ContinuousAt (fun z => F z y0) x :=
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hlt : F x y0 - ε < F x y0 := by linarith
    filter_upwards [hc0.preimage_mem_nhds (Ioi_mem_nhds hlt)] with x' hx'
    have hx'' : F x y0 - ε < F x' y0 := hx'
    rcases hmax x' with ⟨y', _, hy'max, hsup'⟩
    have h1 : F x' y0 ≤ F x' y' := hy'max hy0K
    linarith
  have hhi : ∀ᶠ x' in nhds x, sSup (F x' '' K) < sSup (F x '' K) + ε := by
    have hrect : ∀ y ∈ K, ∃ W ∈ nhds x, ∃ V ∈ nhds y, IsOpen V ∧
        ∀ x' ∈ W, ∀ y' ∈ V, F x' y' < sSup (F x '' K) + ε := by
      intro y hyK
      have hle : F x y ≤ F x y0 := hy0max hyK
      have hlt : F x y < sSup (F x '' K) + ε := by
        rw [hsup0]; linarith
      have hnhds : {p : X × Y | F p.1 p.2 < sSup (F x '' K) + ε} ∈ nhds (x, y) :=
        hF.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
      rcases hnhds with ⟨W, hW, V, hV, hsub⟩
      rcases mem_nhds_iff.mp hV with ⟨V', hV'sub, hV'open, hyV'⟩
      exact ⟨W, hW, V', hV'open.mem_nhds hyV', hV'open,
        fun x' hx' y' hy' => hsub (Set.mk_mem_prod hx' (hV'sub hy'))⟩
    choose W hW V hV hVopen hFlt using hrect
    have hcov : K ⊆ ⋃ (y : K), V y.1 y.2 := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_of_mem_nhds (hV y hy)⟩
    rcases hK.elim_finite_subcover (fun y : K => V y.1 y.2) (fun y => hVopen y.1 y.2) hcov
      with ⟨t, ht⟩
    have hW_mem : (⋂ y ∈ t, W y.1 y.2) ∈ nhds x :=
      (Filter.biInter_finset_mem t).mpr fun y _ => hW y.1 y.2
    filter_upwards [hW_mem] with x' hx'
    rcases hmax x' with ⟨y', hy'K, _, hsup'⟩
    rw [hsup']
    have hy'cov := ht hy'K
    simp only [Set.mem_iUnion] at hy'cov
    rcases hy'cov with ⟨y, hyt, hy'V⟩
    have hx'W : x' ∈ W y.1 y.2 := (Set.mem_iInter₂.mp hx') y hyt
    exact hFlt y.1 y.2 x' hx'W y' hy'V
  filter_upwards [hlo, hhi] with x' h1 h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma continuous_sInf_on_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) (hKne : K.Nonempty)
    {F : X → Y → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x => sInf (F x '' K)) := by
  have hneg : Continuous (fun x => -sSup ((fun y => -F x y) '' K)) := by
    exact (continuous_sSup_on_compact hK hKne hF.neg).neg
  convert hneg using 1
  ext x
  have hcont : ContinuousOn (F x) K :=
    (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hcont_neg : ContinuousOn (fun y => -F x y) K := hcont.neg
  have hbdd_lo : BddBelow (F x '' K) := (hK.image_of_continuousOn hcont).bddBelow
  have hbdd_hi : BddAbove ((fun y => -F x y) '' K) := (hK.image_of_continuousOn hcont_neg).bddAbove
  apply le_antisymm
  · rw [le_neg]
    apply csSup_le (hKne.image _)
    rintro _ ⟨y, hyK, rfl⟩
    exact neg_le_neg (csInf_le hbdd_lo ⟨y, hyK, rfl⟩)
  · apply le_csInf (hKne.image _)
    rintro _ ⟨y, hyK, rfl⟩
    have hle : -F x y ≤ sSup ((fun y => -F x y) '' K) := le_csSup hbdd_hi ⟨y, hyK, rfl⟩
    linarith

-- First-order optimality via 1D directional derivative at 0
lemma first_order_opt_1d {α : Type*} {K : Set (α → ℝ)} (hK : Convex ℝ K)
    {F : (α → ℝ) → ℝ} {x y : α → ℝ} (hx : x ∈ K) (hy : y ∈ K) (hmin : IsMinOn F K x)
    {d : ℝ} (hd : HasDerivAt (fun θ : ℝ => F (fun i => (1 - θ) * x i + θ * y i)) d 0) :
    0 ≤ d := by
  have htend : Filter.Tendsto
      (slope (fun θ : ℝ => F (fun i => (1 - θ) * x i + θ * y i)) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun θ hθ => ne_of_gt hθ)
  have hev : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 ≤ slope (fun θ : ℝ => F (fun i => (1 - θ) * x i + θ * y i)) 0 θ := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with θ hθ
    rw [slope_def_field]
    have hconv : (fun i => (1 - θ) * x i + θ * y i) ∈ K := by
      have := hK hx hy (by linarith [hθ.2] : 0 ≤ 1 - θ) (le_of_lt hθ.1) (by ring)
      exact this
    have hF0 : (fun i => (1 - (0 : ℝ)) * x i + (0 : ℝ) * y i) = x := by
      funext i; ring
    rw [hF0]
    exact div_nonneg (sub_nonneg.mpr (hmin hconv)) (by linarith [hθ.1])
  exact ge_of_tendsto htend hev

-- ============================================================================
-- Shifted Log-Barrier Objectives: Existence, Uniqueness, Optimality, Continuity
-- ============================================================================

lemma continuous_psi_on_nonneg (G : LayeredSpec) {T : ℕ} (hT : 1 ≤ T) :
    ContinuousOn (psi G T) {r : SA G → ℝ | ∀ x, 0 ≤ r x} := by
  unfold psi
  refine ContinuousOn.neg (continuousOn_finset_sum _ fun x _ => ?_)
  refine ContinuousOn.log (((continuous_apply x).continuousOn).add continuousOn_const) ?_
  intro r hr
  exact ne_of_gt (by linarith [hr x, epsParam_pos G hT])

lemma strict_midpoint_psi (G : LayeredSpec) {T : ℕ} (hT : 1 ≤ T) {r1 r2 : SA G → ℝ}
    (hr1 : ∀ x, 0 ≤ r1 x) (hr2 : ∀ x, 0 ≤ r2 x) (hne : r1 ≠ r2) :
    psi G T ((1 / 2 : ℝ) • r1 + (1 / 2 : ℝ) • r2) < (psi G T r1 + psi G T r2) / 2 := by
  have hex : ∃ x0 : SA G, r1 x0 ≠ r2 x0 := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  rcases hex with ⟨x0, hx0⟩
  unfold psi
  have hR : (- ∑ x : SA G, Real.log (r1 x + epsParam G T) +
      - ∑ x : SA G, Real.log (r2 x + epsParam G T)) / 2 =
      ∑ x : SA G, (-Real.log (r1 x + epsParam G T) + -Real.log (r2 x + epsParam G T)) / 2 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro x _; ring
  rw [hR, ← Finset.sum_neg_distrib]
  apply Finset.sum_lt_sum
  · intro x _
    have ha : 0 < r1 x + epsParam G T := by linarith [hr1 x, epsParam_pos G hT]
    have hb : 0 < r2 x + epsParam G T := by linarith [hr2 x, epsParam_pos G hT]
    have hmid : ((1 / 2 : ℝ) • r1 + (1 / 2 : ℝ) • r2) x + epsParam G T =
        ((r1 x + epsParam G T) + (r2 x + epsParam G T)) / 2 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hmid]
    by_cases hEq : r1 x = r2 x
    · rw [hEq]
      have : (r2 x + epsParam G T + (r2 x + epsParam G T)) / 2 = r2 x + epsParam G T := by ring
      rw [this]; linarith
    · exact le_of_lt (neg_log_strict_midpoint ha hb (by intro h; exact hEq (by linarith)))
  · refine ⟨x0, Finset.mem_univ x0, ?_⟩
    have ha : 0 < r1 x0 + epsParam G T := by linarith [hr1 x0, epsParam_pos G hT]
    have hb : 0 < r2 x0 + epsParam G T := by linarith [hr2 x0, epsParam_pos G hT]
    have hmid : ((1 / 2 : ℝ) • r1 + (1 / 2 : ℝ) • r2) x0 + epsParam G T =
        ((r1 x0 + epsParam G T) + (r2 x0 + epsParam G T)) / 2 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hmid]
    exact neg_log_strict_midpoint ha hb (by intro h; exact hx0 (by linarith))

-- General OMD objective: innerSA p c + (1 / η) * bregman G T p rTilde
def omdObj (G : LayeredSpec) (T : ℕ) (c rTilde : SA G → ℝ) (η : ℝ) (p : SA G → ℝ) : ℝ :=
  innerSA p c + (1 / η) * bregman G T p rTilde

lemma omdObj_eq_linear_add_psi (G : LayeredSpec) {T : ℕ} (hT : 1 ≤ T)
    (c rTilde : SA G → ℝ) (hr : ∀ x, 0 ≤ rTilde x) (η : ℝ) (p : SA G → ℝ) (hp : ∀ x, 0 ≤ p x) :
    omdObj G T c rTilde η p =
    (∑ x : SA G, p x * (c x + (1 / η) / (rTilde x + epsParam G T))) +
    (1 / η) * psi G T p +
    (1 / η) * ∑ x : SA G,
      (epsParam G T / (rTilde x + epsParam G T) - 1 + Real.log (rTilde x + epsParam G T)) := by
  unfold omdObj innerSA bregman psi
  have hsplit :
      ∑ x : SA G, ((p x + epsParam G T) / (rTilde x + epsParam G T) - 1 -
        Real.log ((p x + epsParam G T) / (rTilde x + epsParam G T))) =
      (∑ x : SA G, p x / (rTilde x + epsParam G T)) +
      (- ∑ x : SA G, Real.log (p x + epsParam G T)) +
      ∑ x : SA G, (epsParam G T / (rTilde x + epsParam G T) - 1 + Real.log (rTilde x + epsParam G T)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have hp' : 0 < p x + epsParam G T := by linarith [hp x, epsParam_pos G hT]
    have hr' : 0 < rTilde x + epsParam G T := by linarith [hr x, epsParam_pos G hT]
    rw [Real.log_div (ne_of_gt hp') (ne_of_gt hr')]
    field_simp [ne_of_gt hr']
    ring
  rw [hsplit]
  have h1 : ∑ x : SA G, p x * (c x + 1 / η / (rTilde x + epsParam G T)) =
      (∑ x : SA G, p x * c x) + (1 / η) * ∑ x : SA G, p x / (rTilde x + epsParam G T) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [h1]
  ring

lemma strict_midpoint_omdObj (G : LayeredSpec) {T : ℕ} (hT : 1 ≤ T)
    (c rTilde : SA G → ℝ) (hr : ∀ x, 0 ≤ rTilde x) {η : ℝ} (hη : 0 < η)
    {r1 r2 : SA G → ℝ} (hr1 : ∀ x, 0 ≤ r1 x) (hr2 : ∀ x, 0 ≤ r2 x) (hne : r1 ≠ r2) :
    omdObj G T c rTilde η ((1 / 2 : ℝ) • r1 + (1 / 2 : ℝ) • r2) <
      (omdObj G T c rTilde η r1 + omdObj G T c rTilde η r2) / 2 := by
  have hmid_nn : ∀ x, 0 ≤ ((1 / 2 : ℝ) • r1 + (1 / 2 : ℝ) • r2) x := fun x => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hr1 x, hr2 x]
  rw [omdObj_eq_linear_add_psi G hT c rTilde hr η _ hmid_nn,
      omdObj_eq_linear_add_psi G hT c rTilde hr η r1 hr1,
      omdObj_eq_linear_add_psi G hT c rTilde hr η r2 hr2]
  have hlin :
      (∑ x : SA G, ((1 / 2 : ℝ) • r1 + (1 / 2 : ℝ) • r2) x * (c x + (1 / η) / (rTilde x + epsParam G T))) =
      ((∑ x : SA G, r1 x * (c x + (1 / η) / (rTilde x + epsParam G T))) +
       (∑ x : SA G, r2 x * (c x + (1 / η) / (rTilde x + epsParam G T)))) / 2 := by
    rw [← Finset.sum_add_distrib]
    conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  have hpsi := strict_midpoint_psi G hT hr1 hr2 hne
  have hpos : 0 < 1 / η := div_pos zero_lt_one hη
  nlinarith

-- Analytic center, OMD argmin, and Bregman projection definitions
def analyticCenter (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) : SA G → ℝ :=
  Classical.choose
    (exists_unique_minimizer (isCompact_margPoly G T B) (nonempty_margPoly hT hB)
      (convex_margPoly G T B)
      ((continuous_psi_on_nonneg G hT).mono fun _ hr x => ((margPoly_mem_bounds hr).1 x).1)
      (fun _ h1 _ h2 hne => strict_midpoint_psi G hT
        (fun x => ((margPoly_mem_bounds h1).1 x).1)
        (fun x => ((margPoly_mem_bounds h2).1 x).1) hne))

lemma analyticCenter_spec (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) :
    analyticCenter G T hT B hB ∈ margPoly G T B ∧
    IsMinOn (psi G T) (margPoly G T B) (analyticCenter G T hT B hB) :=
  (Classical.choose_spec
    (exists_unique_minimizer (isCompact_margPoly G T B) (nonempty_margPoly hT hB)
      (convex_margPoly G T B)
      ((continuous_psi_on_nonneg G hT).mono fun _ hr x => ((margPoly_mem_bounds hr).1 x).1)
      (fun _ h1 _ h2 hne => strict_midpoint_psi G hT
        (fun x => ((margPoly_mem_bounds h1).1 x).1)
        (fun x => ((margPoly_mem_bounds h2).1 x).1) hne))).1

lemma analyticCenter_opt (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) {rStar : SA G → ℝ} (hrStar : rStar ∈ margPoly G T B) :
    0 ≤ ∑ x : SA G, -(rStar x - analyticCenter G T hT B hB x) /
      (analyticCenter G T hT B hB x + epsParam G T) := by
  have hspec := analyticCenter_spec G T hT B hB
  set pStar := analyticCenter G T hT B hB
  apply first_order_opt_1d (convex_margPoly G T B) hspec.1 hrStar hspec.2
  unfold psi
  have hsum : HasDerivAt
      (fun θ : ℝ => ∑ x : SA G, Real.log (((1 - θ) * pStar x + θ * rStar x) + epsParam G T))
      (∑ x : SA G, (rStar x - pStar x) / (pStar x + epsParam G T)) 0 := by
    have hcoord : ∀ x ∈ (Finset.univ : Finset (SA G)),
        HasDerivAt (fun θ : ℝ => Real.log (((1 - θ) * pStar x + θ * rStar x) + epsParam G T))
          ((rStar x - pStar x) / (pStar x + epsParam G T)) 0 := by
      intro x _
      have hp0 : 0 < pStar x + epsParam G T :=
        by linarith [((margPoly_mem_bounds hspec.1).1 x).1, epsParam_pos G hT]
      have hlin : HasDerivAt (fun θ : ℝ => ((1 - θ) * pStar x + θ * rStar x) + epsParam G T)
          (rStar x - pStar x) 0 := by
        have h1 : HasDerivAt (fun θ : ℝ => (1 - θ) * pStar x) (-pStar x) 0 := by
          convert ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const (pStar x) using 1; ring
        have h2 : HasDerivAt (fun θ : ℝ => θ * rStar x) (rStar x) 0 := by
          convert (hasDerivAt_id (0 : ℝ)).mul_const (rStar x) using 1; ring
        convert (h1.add h2).add_const (epsParam G T) using 1; ring
      have hval0 : ((1 - (0 : ℝ)) * pStar x + (0 : ℝ) * rStar x) + epsParam G T =
          pStar x + epsParam G T := by ring
      have hlog := hlin.log (by rw [hval0]; exact ne_of_gt hp0)
      rw [hval0] at hlog
      exact hlog
    exact HasDerivAt.fun_sum hcoord
  convert hsum.neg using 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro x _; ring

-- OMD argmin helper (for arbitrary c, rTilde >= 0, η > 0; clamp rTilde via max 0 to make total!)
def omdObjSafe (G : LayeredSpec) (T : ℕ) (c rTilde : SA G → ℝ) (η : ℝ) (p : SA G → ℝ) : ℝ :=
  omdObj G T c (fun x => max 0 (rTilde x)) η p

lemma continuous_omdObjSafe (G : LayeredSpec) {T : ℕ} (hT : 1 ≤ T) {η : ℝ} :
    ContinuousOn
      (Function.uncurry fun (cr : (SA G → ℝ) × (SA G → ℝ)) (p : SA G → ℝ) =>
        omdObjSafe G T cr.1 cr.2 η p)
      (Set.univ ×ˢ {p : SA G → ℝ | ∀ x, 0 ≤ p x}) := by
  unfold omdObjSafe omdObj innerSA bregman
  refine ContinuousOn.add ?_ (continuousOn_const.mul ?_)
  · exact continuousOn_finset_sum _ fun x _ =>
      (((continuous_apply x).comp continuous_snd).continuousOn).mul
        (((continuous_apply x).comp (continuous_fst.comp continuous_fst)).continuousOn)
  · refine continuousOn_finset_sum _ fun x _ => ?_
    have hnum : ContinuousOn (fun q : ((SA G → ℝ) × (SA G → ℝ)) × (SA G → ℝ) =>
        q.2 x + epsParam G T) (Set.univ ×ˢ {p : SA G → ℝ | ∀ x, 0 ≤ p x}) :=
      (((continuous_apply x).comp continuous_snd).add continuous_const).continuousOn
    have hden : ContinuousOn (fun q : ((SA G → ℝ) × (SA G → ℝ)) × (SA G → ℝ) =>
        max 0 (q.1.2 x) + epsParam G T) (Set.univ ×ˢ {p : SA G → ℝ | ∀ x, 0 ≤ p x}) :=
      ((continuous_const.max ((continuous_apply x).comp (continuous_snd.comp continuous_fst))).add
        continuous_const).continuousOn
    have hden_ne : ∀ (q : ((SA G → ℝ) × (SA G → ℝ)) × (SA G → ℝ)),
        q ∈ Set.univ ×ˢ {p : SA G → ℝ | ∀ x, 0 ≤ p x} →
        max 0 (q.1.2 x) + epsParam G T ≠ 0 := by
      rintro ⟨⟨c, rt⟩, p⟩ _
      exact ne_of_gt (by linarith [le_max_left (0 : ℝ) (rt x), epsParam_pos G hT])
    have hdiv : ContinuousOn (fun q : ((SA G → ℝ) × (SA G → ℝ)) × (SA G → ℝ) =>
        (q.2 x + epsParam G T) / (max 0 (q.1.2 x) + epsParam G T))
        (Set.univ ×ˢ {p : SA G → ℝ | ∀ x, 0 ≤ p x}) :=
      hnum.div hden hden_ne
    have hdiv_ne : ∀ (q : ((SA G → ℝ) × (SA G → ℝ)) × (SA G → ℝ)),
        q ∈ Set.univ ×ˢ {p : SA G → ℝ | ∀ x, 0 ≤ p x} →
        (q.2 x + epsParam G T) / (max 0 (q.1.2 x) + epsParam G T) ≠ 0 := by
      rintro ⟨⟨c, rt⟩, p⟩ ⟨_, hp⟩
      exact ne_of_gt (div_pos (by linarith [hp x, epsParam_pos G hT])
        (by linarith [le_max_left (0 : ℝ) (rt x), epsParam_pos G hT]))
    exact (hdiv.sub continuousOn_const).sub (hdiv.log hdiv_ne)

lemma omdArgmin_exists_unique (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) (c rTilde : SA G → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃! p : SA G → ℝ, p ∈ margPoly G T B ∧ IsMinOn (omdObjSafe G T c rTilde η) (margPoly G T B) p := by
  have hcont : ContinuousOn (omdObjSafe G T c rTilde η) (margPoly G T B) := by
    have hmap : Continuous (fun p : SA G → ℝ => ((c, rTilde), p)) :=
      continuous_const.prodMk continuous_id
    exact (continuous_omdObjSafe G hT (η := η)).comp hmap.continuousOn
      (fun p hp => ⟨Set.mem_univ _, fun x => ((margPoly_mem_bounds hp).1 x).1⟩)
  exact exists_unique_minimizer (isCompact_margPoly G T B) (nonempty_margPoly hT hB)
    (convex_margPoly G T B) hcont
    (fun _ h1 _ h2 hne => strict_midpoint_omdObj G hT c (fun x => max 0 (rTilde x))
      (fun x => le_max_left _ _) hη
      (fun x => ((margPoly_mem_bounds h1).1 x).1)
      (fun x => ((margPoly_mem_bounds h2).1 x).1) hne)

def omdArgmin (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) (c rTilde : SA G → ℝ) (η : ℝ) (hη : 0 < η) : SA G → ℝ :=
  Classical.choose (omdArgmin_exists_unique G T hT B hB c rTilde hη)

lemma omdArgmin_spec (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) (c rTilde : SA G → ℝ) {η : ℝ} (hη : 0 < η) :
    omdArgmin G T hT B hB c rTilde η hη ∈ margPoly G T B ∧
    IsMinOn (omdObjSafe G T c rTilde η) (margPoly G T B) (omdArgmin G T hT B hB c rTilde η hη) :=
  (Classical.choose_spec (omdArgmin_exists_unique G T hT B hB c rTilde hη)).1

lemma omdArgmin_unique (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) (c rTilde : SA G → ℝ) {η : ℝ} (hη : 0 < η)
    {y : SA G → ℝ} (hyK : y ∈ margPoly G T B)
    (hymin : IsMinOn (omdObjSafe G T c rTilde η) (margPoly G T B) y) :
    y = omdArgmin G T hT B hB c rTilde η hη :=
  (Classical.choose_spec (omdArgmin_exists_unique G T hT B hB c rTilde hη)).2 y ⟨hyK, hymin⟩

lemma continuous_omdArgmin (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) {η : ℝ} (hη : 0 < η) :
    Continuous (fun cr : (SA G → ℝ) × (SA G → ℝ) => omdArgmin G T hT B hB cr.1 cr.2 η hη) := by
  let F : ((SA G → ℝ) × (SA G → ℝ)) → (SA G → ℝ) → ℝ := fun cr p =>
    omdObjSafe G T cr.1 cr.2 η (fun x => max 0 (p x))
  have hF_cont : Continuous (Function.uncurry F) := by
    have hmap : Continuous (fun q : ((SA G → ℝ) × (SA G → ℝ)) × (SA G → ℝ) =>
        (q.1, fun x => max (0 : ℝ) (q.2 x))) :=
      continuous_fst.prodMk (continuous_pi fun x =>
        continuous_const.max ((continuous_apply x).comp continuous_snd))
    exact (continuous_omdObjSafe G hT (η := η)).comp_continuous hmap
      (fun q => ⟨Set.mem_univ _, fun x => le_max_left _ _⟩)
  have hFeq : ∀ cr p, p ∈ margPoly G T B → F cr p = omdObjSafe G T cr.1 cr.2 η p := by
    intro cr p hp
    dsimp only [F]
    congr 1
    funext x
    exact max_eq_right ((margPoly_mem_bounds hp).1 x).1
  apply continuous_unique_minimizer (isCompact_margPoly G T B) hF_cont
    (fun cr => (omdArgmin_spec G T hT B hB cr.1 cr.2 hη).1)
  · intro cr z hz
    change F cr (omdArgmin G T hT B hB cr.1 cr.2 η hη) ≤ F cr z
    rw [hFeq cr _ (omdArgmin_spec G T hT B hB cr.1 cr.2 hη).1, hFeq cr z hz]
    exact (omdArgmin_spec G T hT B hB cr.1 cr.2 hη).2 hz
  · intro cr y hyK hymin
    apply omdArgmin_unique G T hT B hB cr.1 cr.2 hη hyK
    intro z hz
    change omdObjSafe G T cr.1 cr.2 η y ≤ omdObjSafe G T cr.1 cr.2 η z
    have hle : F cr y ≤ F cr z := hymin hz
    rwa [hFeq cr y hyK, hFeq cr z hz] at hle

lemma omdArgmin_opt (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) (c rTilde : SA G → ℝ) (hrTilde : ∀ x, 0 ≤ rTilde x)
    {η : ℝ} (hη : 0 < η) {y : SA G → ℝ} (hy : y ∈ margPoly G T B) :
    let pStar := omdArgmin G T hT B hB c rTilde η hη
    innerSA (fun x => pStar x - y x) c ≤
      (1 / η) * (bregman G T y rTilde - bregman G T y pStar - bregman G T pStar rTilde) := by
  intro pStar
  have hspec := omdArgmin_spec G T hT B hB c rTilde hη
  have hrt_max : (fun x => max 0 (rTilde x)) = rTilde := funext fun x => max_eq_right (hrTilde x)
  have hmin : IsMinOn (omdObj G T c rTilde η) (margPoly G T B) pStar := by
    intro z hz
    have := hspec.2 hz
    unfold omdObjSafe at this
    rwa [hrt_max] at this
  have hd : 0 ≤ ∑ x : SA G,
      (c x + (1 / η) * (1 / (rTilde x + epsParam G T) - 1 / (pStar x + epsParam G T))) *
      (y x - pStar x) := by
    apply first_order_opt_1d (convex_margPoly G T B) hspec.1 hy hmin
    unfold omdObj innerSA bregman
    have h1 : HasDerivAt
        (fun θ : ℝ => ∑ x : SA G, ((1 - θ) * pStar x + θ * y x) * c x)
        (∑ x : SA G, (y x - pStar x) * c x) 0 := by
      refine HasDerivAt.fun_sum fun x _ => ?_
      have hlin : HasDerivAt (fun θ : ℝ => (1 - θ) * pStar x + θ * y x) (y x - pStar x) 0 := by
        have ha : HasDerivAt (fun θ : ℝ => (1 - θ) * pStar x) (-pStar x) 0 := by
          convert ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const (pStar x) using 1; ring
        have hb : HasDerivAt (fun θ : ℝ => θ * y x) (y x) 0 := by
          convert (hasDerivAt_id (0 : ℝ)).mul_const (y x) using 1; ring
        convert ha.add hb using 1; ring
      exact hlin.mul_const (c x)
    have h2 : HasDerivAt
        (fun θ : ℝ => ∑ x : SA G,
          ((((1 - θ) * pStar x + θ * y x) + epsParam G T) / (rTilde x + epsParam G T) - 1 -
            Real.log ((((1 - θ) * pStar x + θ * y x) + epsParam G T) / (rTilde x + epsParam G T))))
        (∑ x : SA G, (1 / (rTilde x + epsParam G T) - 1 / (pStar x + epsParam G T)) * (y x - pStar x)) 0 := by
      refine HasDerivAt.fun_sum fun x _ => ?_
      have hp0 : 0 < pStar x + epsParam G T :=
        by linarith [((margPoly_mem_bounds hspec.1).1 x).1, epsParam_pos G hT]
      have hr0 : 0 < rTilde x + epsParam G T := by linarith [hrTilde x, epsParam_pos G hT]
      have hlin : HasDerivAt (fun θ : ℝ => ((1 - θ) * pStar x + θ * y x) + epsParam G T)
          (y x - pStar x) 0 := by
        have ha : HasDerivAt (fun θ : ℝ => (1 - θ) * pStar x) (-pStar x) 0 := by
          convert ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const (pStar x) using 1; ring
        have hb : HasDerivAt (fun θ : ℝ => θ * y x) (y x) 0 := by
          convert (hasDerivAt_id (0 : ℝ)).mul_const (y x) using 1; ring
        convert (ha.add hb).add_const (epsParam G T) using 1; ring
      have hval0 : ((1 - (0 : ℝ)) * pStar x + (0 : ℝ) * y x) + epsParam G T =
          pStar x + epsParam G T := by ring
      have hdiv : HasDerivAt
          (fun θ : ℝ => (((1 - θ) * pStar x + θ * y x) + epsParam G T) / (rTilde x + epsParam G T))
          ((y x - pStar x) / (rTilde x + epsParam G T)) 0 :=
        hlin.div_const (rTilde x + epsParam G T)
      have hdiv_val : (((1 - (0 : ℝ)) * pStar x + (0 : ℝ) * y x) + epsParam G T) /
          (rTilde x + epsParam G T) = (pStar x + epsParam G T) / (rTilde x + epsParam G T) := by
        rw [hval0]
      have hlog := hdiv.log (by rw [hdiv_val]; exact ne_of_gt (div_pos hp0 hr0))
      rw [hdiv_val] at hlog
      convert (hdiv.sub_const 1).sub hlog using 1
      field_simp [ne_of_gt hp0, ne_of_gt hr0]
    convert h1.add (h2.const_mul (1 / η)) using 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  have hsplit :
      ∑ x : SA G, (c x + (1 / η) * (1 / (rTilde x + epsParam G T) - 1 / (pStar x + epsParam G T))) *
        (y x - pStar x) =
      - innerSA (fun x => pStar x - y x) c +
      (1 / η) * ∑ x : SA G, (1 / (rTilde x + epsParam G T) - 1 / (pStar x + epsParam G T)) *
        (y x - pStar x) := by
    unfold innerSA
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [hsplit, bregman_three_point G hT (fun x => ((margPoly_mem_bounds hspec.1).1 x).1)
    hrTilde (fun x => ((margPoly_mem_bounds hy).1 x).1)] at hd
  linarith

def bregmanProj (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) (rBar : SA G → ℝ) : SA G → ℝ :=
  omdArgmin G T hT B hB (fun _ => 0) rBar 1 zero_lt_one

lemma bregmanProj_pythagorean (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) (rBar : SA G → ℝ) (hrBar : ∀ x, 0 ≤ rBar x)
    {y : SA G → ℝ} (hy : y ∈ margPoly G T B) :
    bregman G T y (bregmanProj G T hT B hB rBar) +
      bregman G T (bregmanProj G T hT B hB rBar) rBar ≤ bregman G T y rBar := by
  have hopt := omdArgmin_opt G T hT B hB (fun _ => 0) rBar hrBar zero_lt_one hy
  simp only [innerSA, mul_zero, Finset.sum_const_zero, div_one, one_mul] at hopt
  change bregman G T y (omdArgmin G T hT B hB (fun _ => 0) rBar 1 zero_lt_one) +
    bregman G T (omdArgmin G T hT B hB (fun _ => 0) rBar 1 zero_lt_one) rBar ≤ bregman G T y rBar
  linarith

lemma bregmanProj_mem (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) (rBar : SA G → ℝ) :
    bregmanProj G T hT B hB rBar ∈ margPoly G T B :=
  (omdArgmin_spec G T hT B hB (fun _ => 0) rBar zero_lt_one).1

attribute [irreducible] omdArgmin analyticCenter

lemma continuous_bregmanProj (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) :
    Continuous (fun rBar : SA G → ℝ => bregmanProj G T hT B hB rBar) :=
  (continuous_omdArgmin G T hT B hB zero_lt_one).comp (continuous_const.prodMk continuous_id)

attribute [irreducible] bregmanProj

-- ============================================================================
-- Occupancy Confidence Bounds u_t(s), l_t(s) and Continuity
-- ============================================================================

def uBoundVec (G : LayeredSpec) (B : BoxBounds G) (p : SA G → ℝ) (s : FullState G) : ℝ :=
  sSup ((fun q : TransEdge G → ℝ => stateOccVec p q s.1.val s.1.isLt s.2) '' boxKernelSet G B)

def lBoundVec (G : LayeredSpec) (B : BoxBounds G) (p : SA G → ℝ) (s : FullState G) : ℝ :=
  sInf ((fun q : TransEdge G → ℝ => stateOccVec p q s.1.val s.1.isLt s.2) '' boxKernelSet G B)

def uBound (G : LayeredSpec) (B : BoxBounds G) (p : Policy G) (s : FullState G) : ℝ :=
  uBoundVec G B (policyVec p) s

def lBound (G : LayeredSpec) (B : BoxBounds G) (p : Policy G) (s : FullState G) : ℝ :=
  lBoundVec G B (policyVec p) s

lemma continuous_uBoundVec (G : LayeredSpec) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) (s : FullState G) :
    Continuous (fun p : SA G → ℝ => uBoundVec G B p s) :=
  continuous_sSup_on_compact (isCompact_boxKernelSet G B) hB
    (continuous_stateOccVec s.1.val s.1.isLt s.2)

lemma continuous_lBoundVec (G : LayeredSpec) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) (s : FullState G) :
    Continuous (fun p : SA G → ℝ => lBoundVec G B p s) :=
  continuous_sInf_on_compact (isCompact_boxKernelSet G B) hB
    (continuous_stateOccVec s.1.val s.1.isLt s.2)

lemma uBound_attained (G : LayeredSpec) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) (p : Policy G) (s : FullState G) :
    ∃ P' : Kernel G, inBox B P' ∧ stateOccFull p P' s = uBound G B p s := by
  have hcont : ContinuousOn (fun q : TransEdge G → ℝ =>
      stateOccVec (policyVec p) q s.1.val s.1.isLt s.2) (boxKernelSet G B) :=
    ((continuous_stateOccVec s.1.val s.1.isLt s.2).comp (continuous_const.prodMk continuous_id)).continuousOn
  rcases (isCompact_boxKernelSet G B).exists_isMaxOn hB hcont with ⟨q, hqK, hqmax⟩
  refine ⟨boxKernelToKernel hqK, boxKernelToKernel_inBox hqK, ?_⟩
  have hEq : stateOccFull p (boxKernelToKernel hqK) s =
      stateOccVec (policyVec p) q s.1.val s.1.isLt s.2 := by
    rw [stateOccFull, ← stateOccVec_eq_stateOcc]
    rfl
  rw [hEq]
  unfold uBound uBoundVec
  symm
  apply le_antisymm
  · exact csSup_le (hB.image _) (by rintro _ ⟨w, hwK, rfl⟩; exact hqmax hwK)
  · exact le_csSup ((isCompact_boxKernelSet G B).image_of_continuousOn hcont).bddAbove ⟨q, hqK, rfl⟩

lemma lBound_attained (G : LayeredSpec) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) (p : Policy G) (s : FullState G) :
    ∃ P' : Kernel G, inBox B P' ∧ stateOccFull p P' s = lBound G B p s := by
  have hcont : ContinuousOn (fun q : TransEdge G → ℝ =>
      stateOccVec (policyVec p) q s.1.val s.1.isLt s.2) (boxKernelSet G B) :=
    ((continuous_stateOccVec s.1.val s.1.isLt s.2).comp (continuous_const.prodMk continuous_id)).continuousOn
  rcases (isCompact_boxKernelSet G B).exists_isMinOn hB hcont with ⟨q, hqK, hqmin⟩
  refine ⟨boxKernelToKernel hqK, boxKernelToKernel_inBox hqK, ?_⟩
  have hEq : stateOccFull p (boxKernelToKernel hqK) s =
      stateOccVec (policyVec p) q s.1.val s.1.isLt s.2 := by
    rw [stateOccFull, ← stateOccVec_eq_stateOcc]
    rfl
  rw [hEq]
  unfold lBound lBoundVec
  symm
  apply le_antisymm
  · exact csInf_le ((isCompact_boxKernelSet G B).image_of_continuousOn hcont).bddBelow ⟨q, hqK, rfl⟩
  · exact le_csInf (hB.image _) (by rintro _ ⟨w, hwK, rfl⟩; exact hqmin hwK)

lemma stateOcc_le_uBound {G : LayeredSpec} {B : BoxBounds G}
    (p : Policy G) {P' : Kernel G} (hP' : inBox B P') (s : FullState G) :
    stateOccFull p P' s ≤ uBound G B p s := by
  have hcont : ContinuousOn (fun q : TransEdge G → ℝ =>
      stateOccVec (policyVec p) q s.1.val s.1.isLt s.2) (boxKernelSet G B) :=
    ((continuous_stateOccVec s.1.val s.1.isLt s.2).comp (continuous_const.prodMk continuous_id)).continuousOn
  unfold uBound uBoundVec
  rw [stateOccFull, ← stateOccVec_eq_stateOcc]
  exact le_csSup ((isCompact_boxKernelSet G B).image_of_continuousOn hcont).bddAbove
    ⟨toEdgeVec P'.p, kernel_mem_boxKernelSet hP', rfl⟩

lemma lBound_le_stateOcc {G : LayeredSpec} {B : BoxBounds G}
    (p : Policy G) {P' : Kernel G} (hP' : inBox B P') (s : FullState G) :
    lBound G B p s ≤ stateOccFull p P' s := by
  have hcont : ContinuousOn (fun q : TransEdge G → ℝ =>
      stateOccVec (policyVec p) q s.1.val s.1.isLt s.2) (boxKernelSet G B) :=
    ((continuous_stateOccVec s.1.val s.1.isLt s.2).comp (continuous_const.prodMk continuous_id)).continuousOn
  unfold lBound lBoundVec
  rw [stateOccFull, ← stateOccVec_eq_stateOcc]
  exact csInf_le ((isCompact_boxKernelSet G B).image_of_continuousOn hcont).bddBelow
    ⟨toEdgeVec P'.p, kernel_mem_boxKernelSet hP', rfl⟩

lemma lBound_nonneg {G : LayeredSpec} {B : BoxBounds G} (hB : (boxKernelSet G B).Nonempty)
    (p : Policy G) (s : FullState G) : 0 ≤ lBound G B p s := by
  rcases lBound_attained G B hB p s with ⟨P', _, hEq⟩
  rw [← hEq]
  exact stateOcc_nonneg p P' s.1.val s.1.isLt s.2

lemma uBound_le_one {G : LayeredSpec} {B : BoxBounds G} (hB : (boxKernelSet G B).Nonempty)
    (p : Policy G) (s : FullState G) : uBound G B p s ≤ 1 := by
  rcases uBound_attained G B hB p s with ⟨P', _, hEq⟩
  rw [← hEq]
  exact stateOcc_le_one p P' s.1.val s.1.isLt s.2

lemma lBound_le_uBound {G : LayeredSpec} {B : BoxBounds G} (hB : (boxKernelSet G B).Nonempty)
    (p : Policy G) (s : FullState G) : lBound G B p s ≤ uBound G B p s := by
  rcases hB with ⟨q, hq⟩
  exact le_trans (lBound_le_stateOcc p (boxKernelToKernel_inBox hq) s)
    (stateOcc_le_uBound p (boxKernelToKernel_inBox hq) s)

-- ============================================================================
-- Full KO-OMD Algorithm Definition and Measurability
-- ============================================================================

abbrev Learner (G : LayeredSpec) (T : ℕ) : Type :=
  ∀ t : Fin T, (Fin t → Traj G × ℝ) → Policy G

structure AlgState (G : LayeredSpec) where
  m : SA G → ℝ
  rTilde : SA G → ℝ
  epoch : ℕ
  W : ℝ

def isBadState (G : LayeredSpec) (T : ℕ) (B : BoxBounds G) (p : SA G → ℝ) (s : FullState G) : Prop :=
  lBoundVec G B p s < (1 / 2) * uBoundVec G B p s ∨
  uBoundVec G B p s < 1 / ((totalStates G : ℝ) * (T : ℝ))

def signSplitEst (G : LayeredSpec) (T : ℕ) (B : BoxBounds G) (p : SA G → ℝ)
    (τ : Traj G) (dL : ℝ) (x : SA G) : ℝ :=
  let s := x.1
  @ite _ (isBadState G T B p s) (Classical.propDecidable _) (-(2 * (G.H : ℝ)))
    (let u := uBoundVec G B p s
     let l := lBoundVec G B p s
     let dLp := max dL 0
     let dLm := max (-dL) 0
     let qUnder := (trajIndicator τ x / (u * p x)) * dLp - (trajIndicator τ x / (l * p x)) * dLm
     let vOver := (trajStateInd τ s / l) * dLp - (trajStateInd τ s / u) * dLm
     qUnder - vOver)

def kaczmarzUpdate (G : LayeredSpec) (m : SA G → ℝ) (τ : Traj G) (dL : ℝ) : SA G → ℝ :=
  fun x => max 0 (min 1 (m x + (dL / (G.H : ℝ)) * trajIndicator τ x))

lemma kaczmarzUpdate_mem_Icc (G : LayeredSpec) (m : SA G → ℝ) (τ : Traj G) (dL : ℝ) (x : SA G) :
    0 ≤ kaczmarzUpdate G m τ dL x ∧ kaczmarzUpdate G m τ dL x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

def koInitState (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) : AlgState G where
  m _ := 1 / 2
  rTilde := analyticCenter G T hT (fullBox G) (confBox_nonempty G T (fun i : Fin 0 => Fin.elim0 i))
  epoch := 0
  W := 0

def koStepState (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T)
    (t : ℕ) (B_t B_next : BoxBounds G)
    (hBt : (boxKernelSet G B_t).Nonempty) (hBnext : (boxKernelSet G B_next).Nonempty)
    (st : AlgState G) (τ : Traj G) (L_t : ℝ) : AlgState G :=
  let η := etaEpoch G T st.epoch
  let hη := etaEpoch_pos G hT st.epoch
  let rHat := omdArgmin G T hT B_t hBt st.m st.rTilde η hη
  let pVec := extractPolicyVec rHat
  let dL := L_t - innerSA (trajIndicator τ) st.m
  let gHat := signSplitEst G T B_t pVec τ dL
  let lHat := fun x => st.m x + gHat x
  let rBar := omdArgmin G T hT B_t hBt lHat st.rTilde η hη
  let W' := st.W + dL ^ 2
  let m' := kaczmarzUpdate G st.m τ dL
  if t + 1 < T ∧ (2 : ℝ) ^ st.epoch * (G.H : ℝ) ^ 2 ≤ W' then
    { m := m'
      rTilde := analyticCenter G T hT B_next hBnext
      epoch := st.epoch + 1
      W := 0 }
  else
    { m := m'
      rTilde := bregmanProj G T hT B_next hBnext rBar
      epoch := st.epoch
      W := W' }

def koBoxAt (G : LayeredSpec) (T : ℕ) (t : ℕ) (τs : Fin t → Traj G) : BoxBounds G :=
  if t < T then confBox G T τs
  else
    match t, τs with
    | 0, _ => fullBox G
    | k + 1, τs => koBoxAt G T k (fun i : Fin k => τs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

lemma koBoxAt_nonempty (G : LayeredSpec) (T : ℕ) :
    ∀ (t : ℕ) (τs : Fin t → Traj G), (boxKernelSet G (koBoxAt G T t τs)).Nonempty
  | 0, τs => by
    unfold koBoxAt
    split_ifs
    · exact confBox_nonempty G T τs
    · exact confBox_nonempty G T (fun i : Fin 0 => Fin.elim0 i)
  | k + 1, τs => by
    unfold koBoxAt
    split_ifs
    · exact confBox_nonempty G T τs
    · exact koBoxAt_nonempty G T k (fun i : Fin k => τs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

lemma koBoxAt_lt (G : LayeredSpec) (T : ℕ) {t : ℕ} (ht : t < T) (τs : Fin t → Traj G) :
    koBoxAt G T t τs = confBox G T τs := by
  unfold koBoxAt
  exact if_pos ht

lemma koBoxAt_eq_T (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (τs : Fin T → Traj G) :
    koBoxAt G T T τs = confBox G T (fun i : Fin (T - 1) => τs ⟨i.val, by omega⟩) := by
  cases T with
  | zero => omega
  | succ k =>
    unfold koBoxAt
    rw [if_neg (lt_irrefl _)]
    exact koBoxAt_lt G (k + 1) (Nat.lt_succ_self k) _

def koRunState (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) :
    ∀ (t : ℕ), (Fin t → Traj G × ℝ) → AlgState G
  | 0, _ => koInitState G T hT
  | t + 1, hist =>
    let histPrev : Fin t → Traj G × ℝ := fun i => hist ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let τsPrev : Fin t → Traj G := fun i => (histPrev i).1
    let τsCur : Fin (t + 1) → Traj G := fun i => (hist i).1
    let stPrev := koRunState G T hT t histPrev
    let cur := hist ⟨t, Nat.lt_succ_self t⟩
    koStepState G T hT t (koBoxAt G T t τsPrev) (koBoxAt G T (t + 1) τsCur)
      (koBoxAt_nonempty G T t τsPrev) (koBoxAt_nonempty G T (t + 1) τsCur)
      stPrev cur.1 cur.2

lemma koRunState_m_mem_Icc (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) :
    ∀ (t : ℕ) (hist : Fin t → Traj G × ℝ) (x : SA G),
      0 ≤ (koRunState G T hT t hist).m x ∧ (koRunState G T hT t hist).m x ≤ 1
  | 0, _, _ => by
    dsimp [koRunState, koInitState]
    constructor <;> norm_num
  | t + 1, hist, x => by
    dsimp only [koRunState, koStepState]
    split_ifs <;> exact kaczmarzUpdate_mem_Icc G _ _ _ x

lemma koRunState_rTilde_mem (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) :
    ∀ (t : ℕ) (hist : Fin t → Traj G × ℝ),
      (koRunState G T hT t hist).rTilde ∈ margPoly G T (koBoxAt G T t (fun i => (hist i).1))
  | 0, hist => by
    dsimp only [koRunState, koInitState]
    have hbox : koBoxAt G T 0 (fun i => (hist i).1) = fullBox G := by
      unfold koBoxAt
      split_ifs <;> rfl
    rw [hbox]
    exact (analyticCenter_spec G T hT (fullBox G) _).1
  | t + 1, hist => by
    dsimp only [koRunState, koStepState]
    split_ifs
    · exact (analyticCenter_spec G T hT (koBoxAt G T (t + 1) (fun i => (hist i).1))
        (koBoxAt_nonempty G T (t + 1) (fun i => (hist i).1))).1
    · exact bregmanProj_mem G T hT (koBoxAt G T (t + 1) (fun i => (hist i).1))
        (koBoxAt_nonempty G T (t + 1) (fun i => (hist i).1)) _

def koRHat (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (t : Fin T)
    (hist : Fin t.val → Traj G × ℝ) : SA G → ℝ :=
  let st := koRunState G T hT t.val hist
  let τs : Fin t.val → Traj G := fun i => (hist i).1
  omdArgmin G T hT (koBoxAt G T t.val τs) (koBoxAt_nonempty G T t.val τs)
    st.m st.rTilde (etaEpoch G T st.epoch) (etaEpoch_pos G hT st.epoch)

lemma koRHat_mem (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (t : Fin T)
    (hist : Fin t.val → Traj G × ℝ) :
    koRHat G T hT t hist ∈ margPoly G T (confBox G T (fun i => (hist i).1)) := by
  unfold koRHat
  rw [← koBoxAt_lt G T t.isLt]
  exact (omdArgmin_spec G T hT _ _ _ _ _).1

-- The KO-OMD Learner (visibly depends ONLY on G, T, and observed history (traj, total loss))
def koOMDLearner (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) : Learner G T :=
  fun t hist =>
    extractPolicy (koRHat G T hT t hist)
      (fun x => ((margPoly_mem_bounds (koRHat_mem G T hT t hist)).1 x).1)

-- ============================================================================
-- Measurability of KO-OMD State & Policy in Scalar Episode Totals
-- ============================================================================

private lemma measurable_extractPolicyVec {G : LayeredSpec} {α : Type*} [MeasurableSpace α]
    {f : α → SA G → ℝ} (hf : Measurable f) :
    Measurable (fun a => extractPolicyVec (f a)) := by
  rw [measurable_pi_iff]
  intro x
  dsimp only [extractPolicyVec, stateMarg]
  have hm_sum : Measurable (fun a => ∑ a' : G.Act, f a (x.1, a')) :=
    Finset.measurable_sum _ fun a' _ => (measurable_pi_apply (x.1, a')).comp hf
  have hm_x : Measurable (fun a => f a x) := (measurable_pi_apply x).comp hf
  exact Measurable.ite (measurableSet_lt measurable_const hm_sum)
    (hm_x.div hm_sum) measurable_const

private lemma measurable_signSplitEst {G : LayeredSpec} (T : ℕ) (B : BoxBounds G)
    (hB : (boxKernelSet G B).Nonempty) (τ : Traj G) {α : Type*} [MeasurableSpace α]
    {fp : α → SA G → ℝ} {fdL : α → ℝ} (hfp : Measurable fp) (hfdL : Measurable fdL) :
    Measurable (fun a => signSplitEst G T B (fp a) τ (fdL a)) := by
  rw [measurable_pi_iff]
  intro x
  dsimp only [signSplitEst, isBadState]
  have hu : Measurable (fun a => uBoundVec G B (fp a) x.1) :=
    (continuous_uBoundVec G B hB x.1).measurable.comp hfp
  have hl : Measurable (fun a => lBoundVec G B (fp a) x.1) :=
    (continuous_lBoundVec G B hB x.1).measurable.comp hfp
  have hbad : MeasurableSet {a | lBoundVec G B (fp a) x.1 < (1 / 2) * uBoundVec G B (fp a) x.1 ∨
      uBoundVec G B (fp a) x.1 < 1 / ((totalStates G : ℝ) * (T : ℝ))} :=
    (measurableSet_lt hl (measurable_const.mul hu)).union
      (measurableSet_lt hu measurable_const)
  have hdLp : Measurable (fun a => max (fdL a) 0) := hfdL.max measurable_const
  have hdLm : Measurable (fun a => max (-fdL a) 0) := hfdL.neg.max measurable_const
  have hpx : Measurable (fun a => fp a x) := (measurable_pi_apply x).comp hfp
  refine Measurable.ite hbad measurable_const ?_
  have hq : Measurable (fun a =>
      (trajIndicator τ x / (uBoundVec G B (fp a) x.1 * fp a x)) * max (fdL a) 0 -
      (trajIndicator τ x / (lBoundVec G B (fp a) x.1 * fp a x)) * max (-fdL a) 0) :=
    ((measurable_const.div (hu.mul hpx)).mul hdLp).sub
      ((measurable_const.div (hl.mul hpx)).mul hdLm)
  have hv : Measurable (fun a =>
      (trajStateInd τ x.1 / lBoundVec G B (fp a) x.1) * max (fdL a) 0 -
      (trajStateInd τ x.1 / uBoundVec G B (fp a) x.1) * max (-fdL a) 0) :=
    ((measurable_const.div hl).mul hdLp).sub ((measurable_const.div hu).mul hdLm)
  exact hq.sub hv

private lemma measurable_of_continuous_nat {X Y α : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace α]
    (f : ℕ → X → Y) (hf : ∀ n, Continuous (f n))
    {fx : α → X} {fn : α → ℕ} (hfx : Measurable fx) (hfn : Measurable fn) :
    Measurable (fun a => f (fn a) (fx a)) := by
  have hstep : Measurable (fun z : X × ℕ => f z.2 z.1) := by
    intro S hS
    have hpre : (fun z : X × ℕ => f z.2 z.1) ⁻¹' S = ⋃ n : ℕ, ((f n) ⁻¹' S) ×ˢ {n} := by
      ext ⟨x, n⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun n => ((hf n).measurable hS).prod (MeasurableSet.singleton n)
  exact hstep.comp (hfx.prodMk hfn)

private lemma measurable_omdArgmin_with_epoch {G : LayeredSpec} (T : ℕ) (hT : 1 ≤ T)
    (B : BoxBounds G) (hB : (boxKernelSet G B).Nonempty) {α : Type*} [MeasurableSpace α]
    {fc fr : α → SA G → ℝ} {fe : α → ℕ}
    (hfc : Measurable fc) (hfr : Measurable fr) (hfe : Measurable fe) :
    Measurable (fun a =>
      omdArgmin G T hT B hB (fc a) (fr a) (etaEpoch G T (fe a)) (etaEpoch_pos G hT (fe a))) :=
  measurable_of_continuous_nat
    (fun n (cr : (SA G → ℝ) × (SA G → ℝ)) =>
      omdArgmin G T hT B hB cr.1 cr.2 (etaEpoch G T n) (etaEpoch_pos G hT n))
    (fun n => continuous_omdArgmin G T hT B hB (etaEpoch_pos G hT n))
    (hfc.prodMk hfr) hfe

private lemma measurable_koStepState (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T)
    (t : ℕ) (B_t B_next : BoxBounds G)
    (hBt : (boxKernelSet G B_t).Nonempty) (hBnext : (boxKernelSet G B_next).Nonempty)
    (τ : Traj G) {α : Type*} [MeasurableSpace α]
    {fst : α → AlgState G} {fLt : α → ℝ}
    (hm : Measurable (fun a => (fst a).m))
    (hrt : Measurable (fun a => (fst a).rTilde))
    (he : Measurable (fun a => (fst a).epoch))
    (hW : Measurable (fun a => (fst a).W))
    (hLt : Measurable fLt) :
    let stNext : α → AlgState G := fun a =>
      koStepState G T hT t B_t B_next hBt hBnext (fst a) τ (fLt a)
    Measurable (fun a => (stNext a).m) ∧
    Measurable (fun a => (stNext a).rTilde) ∧
    Measurable (fun a => (stNext a).epoch) ∧
    Measurable (fun a => (stNext a).W) := by
  let frHat : α → SA G → ℝ := fun a =>
    omdArgmin G T hT B_t hBt (fst a).m (fst a).rTilde
      (etaEpoch G T (fst a).epoch) (etaEpoch_pos G hT (fst a).epoch)
  let fpVec : α → SA G → ℝ := fun a => extractPolicyVec (frHat a)
  let fdL : α → ℝ := fun a => fLt a - innerSA (trajIndicator τ) (fst a).m
  let fgHat : α → SA G → ℝ := fun a => signSplitEst G T B_t (fpVec a) τ (fdL a)
  let flHat : α → SA G → ℝ := fun a x => (fst a).m x + fgHat a x
  let frBar : α → SA G → ℝ := fun a =>
    omdArgmin G T hT B_t hBt (flHat a) (fst a).rTilde
      (etaEpoch G T (fst a).epoch) (etaEpoch_pos G hT (fst a).epoch)
  let fW' : α → ℝ := fun a => (fst a).W + (fdL a) ^ 2
  let fm' : α → SA G → ℝ := fun a => kaczmarzUpdate G (fst a).m τ (fdL a)
  let fproj : α → SA G → ℝ := fun a => bregmanProj G T hT B_next hBnext (frBar a)
  have hrHat : Measurable frHat := measurable_omdArgmin_with_epoch T hT B_t hBt hm hrt he
  have hpVec : Measurable fpVec := measurable_extractPolicyVec hrHat
  have hdL : Measurable fdL :=
    hLt.sub (Finset.measurable_sum _ fun x _ => measurable_const.mul ((measurable_pi_apply x).comp hm))
  have hgHat : Measurable fgHat := measurable_signSplitEst T B_t hBt τ hpVec hdL
  have hlHat : Measurable flHat :=
    measurable_pi_lambda _ fun x => ((measurable_pi_apply x).comp hm).add ((measurable_pi_apply x).comp hgHat)
  have hrBar : Measurable frBar := measurable_omdArgmin_with_epoch T hT B_t hBt hlHat hrt he
  have hW' : Measurable fW' := hW.add (hdL.pow_const 2)
  have hm' : Measurable fm' := by
    rw [measurable_pi_iff]
    intro x
    exact measurable_const.max (measurable_const.min
      (((measurable_pi_apply x).comp hm).add ((hdL.div_const _).mul measurable_const)))
  have hproj : Measurable fproj :=
    (continuous_bregmanProj G T hT B_next hBnext).measurable.comp hrBar
  have hcond : MeasurableSet {a : α | t + 1 < T ∧
      (2 : ℝ) ^ (fst a).epoch * (G.H : ℝ) ^ 2 ≤ fW' a} := by
    have hpow : Measurable (fun a => (2 : ℝ) ^ (fst a).epoch * (G.H : ℝ) ^ 2) :=
      (Measurable.of_discrete (f := fun n : ℕ => (2 : ℝ) ^ n * (G.H : ℝ) ^ 2)).comp he
    exact (MeasurableSet.const (t + 1 < T)).inter (measurableSet_le hpow hW')
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hEq : (fun a => (koStepState G T hT t B_t B_next hBt hBnext (fst a) τ (fLt a)).m) = fm' := by
      funext a; dsimp only [koStepState, fm', fdL]; split_ifs <;> rfl
    rw [hEq]; exact hm'
  · have hEq : (fun a => (koStepState G T hT t B_t B_next hBt hBnext (fst a) τ (fLt a)).rTilde) =
        fun a => if t + 1 < T ∧ (2 : ℝ) ^ (fst a).epoch * (G.H : ℝ) ^ 2 ≤ fW' a
          then analyticCenter G T hT B_next hBnext else fproj a := by
      funext a; dsimp only [koStepState, fproj, frBar, flHat, fgHat, fpVec, frHat, fW', fdL]
      split_ifs <;> rfl
    rw [hEq]; exact Measurable.ite hcond measurable_const hproj
  · have hEq : (fun a => (koStepState G T hT t B_t B_next hBt hBnext (fst a) τ (fLt a)).epoch) =
        fun a => if t + 1 < T ∧ (2 : ℝ) ^ (fst a).epoch * (G.H : ℝ) ^ 2 ≤ fW' a
          then (fst a).epoch + 1 else (fst a).epoch := by
      funext a; dsimp only [koStepState, fW', fdL]; split_ifs <;> rfl
    rw [hEq]; exact Measurable.ite hcond (he.add measurable_const) he
  · have hEq : (fun a => (koStepState G T hT t B_t B_next hBt hBnext (fst a) τ (fLt a)).W) =
        fun a => if t + 1 < T ∧ (2 : ℝ) ^ (fst a).epoch * (G.H : ℝ) ^ 2 ≤ fW' a
          then 0 else fW' a := by
      funext a; dsimp only [koStepState, fW', fdL]; split_ifs <;> rfl
    rw [hEq]; exact Measurable.ite hcond measurable_const hW'

lemma measurable_koRunState (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) :
    ∀ (t : ℕ) (τs : Fin t → Traj G) {α : Type*} [MeasurableSpace α]
      {fL : α → Fin t → ℝ}, Measurable fL →
      let st : α → AlgState G := fun a => koRunState G T hT t (fun i => (τs i, fL a i))
      Measurable (fun a => (st a).m) ∧
      Measurable (fun a => (st a).rTilde) ∧
      Measurable (fun a => (st a).epoch) ∧
      Measurable (fun a => (st a).W)
  | 0, _, _, _, _, _ => ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩
  | t + 1, τs, α, _, fL, hfL => by
    have hprev := measurable_koRunState G T hT t
      (fun i : Fin t => τs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fL := fun a i => fL a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp hfL)
    exact measurable_koStepState G T hT t
      (koBoxAt G T t (fun i : Fin t => τs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (koBoxAt G T (t + 1) τs)
      (koBoxAt_nonempty G T t (fun i : Fin t => τs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (koBoxAt_nonempty G T (t + 1) τs)
      (τs ⟨t, Nat.lt_succ_self t⟩)
      hprev.1 hprev.2.1 hprev.2.2.1 hprev.2.2.2
      ((measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))).comp hfL)

lemma measurable_koOMDLearner (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (t : Fin T)
    (τs : Fin t.val → Traj G) {α : Type*} [MeasurableSpace α]
    {fL : α → Fin t.val → ℝ} (hfL : Measurable fL) :
    Measurable (fun a => policyVec (koOMDLearner G T hT t (fun i => (τs i, fL a i)))) := by
  have hst := measurable_koRunState G T hT t.val τs hfL
  rcases hst with ⟨hm, hrt, he, _⟩
  have hrHat : Measurable (fun a => koRHat G T hT t (fun i => (τs i, fL a i))) :=
    measurable_omdArgmin_with_epoch T hT (koBoxAt G T t.val τs) (koBoxAt_nonempty G T t.val τs) hm hrt he
  exact measurable_extractPolicyVec hrHat

-- ============================================================================
-- Stage 4: Online Interaction, Adaptive Adversaries, Lemma 2 (Tape Coupling
--          & Bernstein), Lemma 3 (Kaczmarz), and Lemma 5 (Harmonic Sum)
-- ============================================================================

def indProp (P : Prop) : ℝ :=
  @ite ℝ P (Classical.propDecidable P) 1 0

lemma indProp_pos {P : Prop} (h : P) : indProp P = 1 := if_pos h
lemma indProp_neg {P : Prop} (h : ¬ P) : indProp P = 0 := if_neg h
lemma indProp_nonneg (P : Prop) : 0 ≤ indProp P := by
  by_cases h : P <;> simp [indProp, h]
lemma indProp_le_one (P : Prop) : indProp P ≤ 1 := by
  by_cases h : P <;> simp [indProp, h]
lemma indProp_mono {P Q : Prop} (h : P → Q) : indProp P ≤ indProp Q := by
  by_cases hP : P
  · rw [indProp_pos hP, indProp_pos (h hP)]
  · rw [indProp_neg hP]; exact indProp_nonneg Q
lemma indProp_mul_self (P : Prop) : indProp P * indProp P = indProp P := by
  by_cases h : P <;> simp [indProp, h]
lemma indProp_not (P : Prop) : indProp (¬ P) = 1 - indProp P := by
  by_cases h : P <;> simp [indProp, h]

structure DetAdversary (G : LayeredSpec) (T : ℕ) where
  loss : ∀ t : Fin T, (Fin t.val → Traj G × ℝ) → Loss G
  mem_Icc : ∀ t hist x, 0 ≤ loss t hist x ∧ loss t hist x ≤ 1

abbrev TrajSeq (G : LayeredSpec) (m : ℕ) : Type := Fin m → Traj G

def seqInit {G : LayeredSpec} {m : ℕ} (τs : TrajSeq G (m + 1)) : TrajSeq G m :=
  fun i => τs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def seqPrefix {G : LayeredSpec} {T m : ℕ} (hm : m ≤ T) (τs : TrajSeq G T) : TrajSeq G m :=
  fun i => τs ⟨i.val, lt_of_lt_of_le i.isLt hm⟩

def seqSnocEquiv (G : LayeredSpec) (m : ℕ) :
    TrajSeq G (m + 1) ≃ TrajSeq G m × Traj G where
  toFun τs := (seqInit τs, τs ⟨m, Nat.lt_succ_self m⟩)
  invFun p i := if h : i.val < m then p.1 ⟨i.val, h⟩ else p.2
  left_inv τs := by
    funext i
    by_cases h : i.val < m
    · simp [seqInit, dif_pos h]
    · simp only [dif_neg h]
      congr 1
      exact Fin.ext (show m = i.val by have := i.isLt; omega)
  right_inv := by
    rintro ⟨pre, last⟩
    apply Prod.ext
    · funext i
      simp [seqInit, i.isLt]
    · simp

def onlineHist {G : LayeredSpec} {T : ℕ} (adv : DetAdversary G T) :
    ∀ (m : ℕ) (_ : m ≤ T), TrajSeq G m → (Fin m → Traj G × ℝ)
  | 0, _, _ => Fin.elim0
  | m + 1, hm, τs =>
    let prev := onlineHist adv m (Nat.le_of_succ_le hm) (seqInit τs)
    let τ := τs ⟨m, Nat.lt_succ_self m⟩
    let L := episodeLoss τ (adv.loss ⟨m, hm⟩ prev)
    fun i => if h : i.val < m then prev ⟨i.val, h⟩ else (τ, L)

lemma onlineHist_fst {G : LayeredSpec} {T : ℕ} (adv : DetAdversary G T) :
    ∀ (m : ℕ) (hm : m ≤ T) (τs : TrajSeq G m) (i : Fin m),
      (onlineHist adv m hm τs i).1 = τs i
  | 0, _, _, i => Fin.elim0 i
  | m + 1, hm, τs, i => by
    dsimp only [onlineHist]
    by_cases h : i.val < m
    · rw [dif_pos h]
      exact onlineHist_fst adv m (Nat.le_of_succ_le hm) (seqInit τs) ⟨i.val, h⟩
    · rw [dif_neg h]
      dsimp only
      congr 1
      exact Fin.ext (show m = i.val by have := i.isLt; omega)

lemma onlineHist_init {G : LayeredSpec} {T : ℕ} (adv : DetAdversary G T)
    (m : ℕ) (hm : m + 1 ≤ T) (τs : TrajSeq G (m + 1)) (i : Fin m) :
    onlineHist adv (m + 1) hm τs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
      onlineHist adv m (Nat.le_of_succ_le hm) (seqInit τs) i := by
  dsimp only [onlineHist]
  rw [dif_pos i.isLt]

lemma onlineHist_last {G : LayeredSpec} {T : ℕ} (adv : DetAdversary G T)
    (m : ℕ) (hm : m + 1 ≤ T) (τs : TrajSeq G (m + 1)) :
    onlineHist adv (m + 1) hm τs ⟨m, Nat.lt_succ_self m⟩ =
      (τs ⟨m, Nat.lt_succ_self m⟩,
       episodeLoss (τs ⟨m, Nat.lt_succ_self m⟩)
         (adv.loss ⟨m, hm⟩ (onlineHist adv m (Nat.le_of_succ_le hm) (seqInit τs)))) := by
  dsimp only [onlineHist]
  rw [dif_neg (lt_irrefl m)]

def onlineLoss {G : LayeredSpec} {T : ℕ} (adv : DetAdversary G T) (t : Fin T)
    (τs : TrajSeq G T) : Loss G :=
  adv.loss t (onlineHist adv t.val (le_of_lt t.isLt) (seqPrefix (le_of_lt t.isLt) τs))

lemma onlineLoss_mem_Icc {G : LayeredSpec} {T : ℕ} (adv : DetAdversary G T) (t : Fin T)
    (τs : TrajSeq G T) (x : SA G) :
    0 ≤ onlineLoss adv t τs x ∧ onlineLoss adv t τs x ≤ 1 :=
  adv.mem_Icc t _ x

def onlineTotal {G : LayeredSpec} {T : ℕ} (adv : DetAdversary G T) (t : Fin T)
    (τs : TrajSeq G T) : ℝ :=
  episodeLoss (τs t) (onlineLoss adv t τs)

def onlinePolicy {G : LayeredSpec} {T : ℕ} (L : Learner G T) (adv : DetAdversary G T)
    (t : Fin T) (τs : TrajSeq G T) : Policy G :=
  L t (onlineHist adv t.val (le_of_lt t.isLt) (seqPrefix (le_of_lt t.isLt) τs))

def onlinePrefixProb {G : LayeredSpec} {T : ℕ} (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) : ∀ (m : ℕ) (_ : m ≤ T), TrajSeq G m → ℝ
  | 0, _, _ => 1
  | m + 1, hm, τs =>
    onlinePrefixProb L P adv m (Nat.le_of_succ_le hm) (seqInit τs) *
    trajProb (L ⟨m, hm⟩ (onlineHist adv m (Nat.le_of_succ_le hm) (seqInit τs)))
      P (τs ⟨m, Nat.lt_succ_self m⟩)

def onlineProb {G : LayeredSpec} {T : ℕ} (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) (τs : TrajSeq G T) : ℝ :=
  onlinePrefixProb L P adv T le_rfl τs

lemma onlinePrefixProb_nonneg {G : LayeredSpec} {T : ℕ} (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) :
    ∀ (m : ℕ) (hm : m ≤ T) (τs : TrajSeq G m), 0 ≤ onlinePrefixProb L P adv m hm τs
  | 0, _, _ => zero_le_one
  | m + 1, hm, τs =>
    mul_nonneg (onlinePrefixProb_nonneg L P adv m (Nat.le_of_succ_le hm) (seqInit τs))
      (trajProb_nonneg _ P _)

lemma onlineProb_nonneg {G : LayeredSpec} {T : ℕ} (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) (τs : TrajSeq G T) : 0 ≤ onlineProb L P adv τs :=
  onlinePrefixProb_nonneg L P adv T le_rfl τs

lemma onlinePrefixProb_eq_prod {G : LayeredSpec} {T : ℕ} (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) :
    ∀ (m : ℕ) (hm : m ≤ T) (τs : TrajSeq G T),
      onlinePrefixProb L P adv m hm (seqPrefix hm τs) =
      ∏ t ∈ Finset.univ.filter (fun t : Fin T => t.val < m),
        trajProb (onlinePolicy L adv t τs) P (τs t)
  | 0, _, _ => by
    have hemp : Finset.univ.filter (fun t : Fin T => t.val < 0) = ∅ := by ext t; simp
    rw [hemp, Finset.prod_empty]; rfl
  | m + 1, hm, τs => by
    have hfilt : Finset.univ.filter (fun t : Fin T => t.val < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun t : Fin T => t.val < m)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnm : (⟨m, hm⟩ : Fin T) ∉ Finset.univ.filter (fun t : Fin T => t.val < m) := by simp
    rw [hfilt, Finset.prod_insert hnm, mul_comm]
    dsimp only [onlinePrefixProb]
    have hinit : seqInit (seqPrefix hm τs) = seqPrefix (Nat.le_of_succ_le hm) τs := rfl
    rw [hinit, onlinePrefixProb_eq_prod L P adv m (Nat.le_of_succ_le hm) τs]
    rfl

lemma onlineProb_eq_prod {G : LayeredSpec} {T : ℕ} (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) (τs : TrajSeq G T) :
    onlineProb L P adv τs = ∏ t : Fin T, trajProb (onlinePolicy L adv t τs) P (τs t) := by
  have h := onlinePrefixProb_eq_prod L P adv T le_rfl τs
  have hfull : Finset.univ.filter (fun t : Fin T => t.val < T) = Finset.univ := by ext t; simp
  rw [hfull] at h
  exact h

lemma sum_onlinePrefixProb_peel {G : LayeredSpec} {T : ℕ} (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) (m : ℕ) (hm : m + 1 ≤ T) (f : TrajSeq G m → ℝ) :
    (∑ τs : TrajSeq G (m + 1), onlinePrefixProb L P adv (m + 1) hm τs * f (seqInit τs)) =
    ∑ pre : TrajSeq G m, onlinePrefixProb L P adv m (Nat.le_of_succ_le hm) pre * f pre := by
  rw [← (seqSnocEquiv G m).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro pre _
  have hinit : ∀ τ : Traj G, seqInit ((seqSnocEquiv G m).symm (pre, τ)) = pre := by
    intro τ; funext i; simp [seqSnocEquiv, seqInit, i.isLt]
  have hlast : ∀ τ : Traj G, (seqSnocEquiv G m).symm (pre, τ) ⟨m, Nat.lt_succ_self m⟩ = τ := by
    intro τ; simp [seqSnocEquiv]
  have hrew : ∀ τ : Traj G,
      onlinePrefixProb L P adv (m + 1) hm ((seqSnocEquiv G m).symm (pre, τ)) *
        f (seqInit ((seqSnocEquiv G m).symm (pre, τ))) =
      (onlinePrefixProb L P adv m (Nat.le_of_succ_le hm) pre * f pre) *
        trajProb (L ⟨m, hm⟩ (onlineHist adv m (Nat.le_of_succ_le hm) pre)) P τ := by
    intro τ
    dsimp only [onlinePrefixProb]
    rw [hinit τ, hlast τ]
    ring
  simp_rw [hrew, ← Finset.mul_sum, sum_trajProb_eq_one, mul_one]

lemma sum_onlineProb_depends_prefix {G : LayeredSpec} {T : ℕ} (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) (m : ℕ) (hm : m ≤ T) (f : TrajSeq G m → ℝ) :
    (∑ τs : TrajSeq G T, onlineProb L P adv τs * f (seqPrefix hm τs)) =
    ∑ pre : TrajSeq G m, onlinePrefixProb L P adv m hm pre * f pre := by
  have hgen : ∀ (n : ℕ) (hn : n ≤ T) (hmn : m ≤ n),
      (∑ τs : TrajSeq G n, onlinePrefixProb L P adv n hn τs * f (seqPrefix hmn τs)) =
      ∑ pre : TrajSeq G m, onlinePrefixProb L P adv m hm pre * f pre := by
    intro n
    induction n with
    | zero =>
      intro hn hmn
      have hm0 : m = 0 := by omega
      subst hm0
      rfl
    | succ n ih =>
      intro hn hmn
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmn' : m ≤ n := Nat.le_of_lt_succ hlt
        have hstep := sum_onlinePrefixProb_peel L P adv n hn (fun pre => f (seqPrefix hmn' pre))
        exact hstep.trans (ih (Nat.le_of_succ_le hn) hmn')
  exact hgen T le_rfl hm

lemma sum_onlineProb_eq_one {G : LayeredSpec} {T : ℕ} (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) : ∑ τs : TrajSeq G T, onlineProb L P adv τs = 1 := by
  have h := sum_onlineProb_depends_prefix L P adv 0 (Nat.zero_le T) (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  simp [onlinePrefixProb]

-- Episode-t tower property (fundamental conditional expectation identity)
lemma online_tower_episode {G : LayeredSpec} {T : ℕ} (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) (t : Fin T)
    (fPre : TrajSeq G t.val → ℝ) (fCur : TrajSeq G t.val → Traj G → ℝ) :
    (∑ τs : TrajSeq G T,
      onlineProb L P adv τs * fPre (seqPrefix (le_of_lt t.isLt) τs) *
        fCur (seqPrefix (le_of_lt t.isLt) τs) (τs t)) =
    ∑ τs : TrajSeq G T,
      onlineProb L P adv τs * fPre (seqPrefix (le_of_lt t.isLt) τs) *
        (∑ τ : Traj G, trajProb (onlinePolicy L adv t τs) P τ *
          fCur (seqPrefix (le_of_lt t.isLt) τs) τ) := by
  have hL := sum_onlineProb_depends_prefix L P adv (t.val + 1) t.isLt
    (fun pre1 => fPre (seqInit pre1) * fCur (seqInit pre1) (pre1 ⟨t.val, Nat.lt_succ_self _⟩))
  have hR := sum_onlineProb_depends_prefix L P adv t.val (le_of_lt t.isLt)
    (fun pre => fPre pre * ∑ τ : Traj G,
      trajProb (L t (onlineHist adv t.val (le_of_lt t.isLt) pre)) P τ * fCur pre τ)
  have hL_eq :
      (∑ τs : TrajSeq G T,
        onlineProb L P adv τs * fPre (seqPrefix (le_of_lt t.isLt) τs) *
          fCur (seqPrefix (le_of_lt t.isLt) τs) (τs t)) =
      ∑ τs : TrajSeq G T,
        onlineProb L P adv τs *
          (fPre (seqInit (seqPrefix t.isLt τs)) *
           fCur (seqInit (seqPrefix t.isLt τs)) (seqPrefix t.isLt τs ⟨t.val, Nat.lt_succ_self _⟩)) := by
    apply Finset.sum_congr rfl; intro τs _
    have h1 : seqInit (seqPrefix t.isLt τs) = seqPrefix (le_of_lt t.isLt) τs := rfl
    have h2 : seqPrefix t.isLt τs ⟨t.val, Nat.lt_succ_self _⟩ = τs t := rfl
    rw [h1, h2]; ring
  have hR_eq :
      (∑ τs : TrajSeq G T,
        onlineProb L P adv τs * fPre (seqPrefix (le_of_lt t.isLt) τs) *
          (∑ τ : Traj G, trajProb (onlinePolicy L adv t τs) P τ *
            fCur (seqPrefix (le_of_lt t.isLt) τs) τ)) =
      ∑ τs : TrajSeq G T,
        onlineProb L P adv τs *
          (fPre (seqPrefix (le_of_lt t.isLt) τs) *
           ∑ τ : Traj G, trajProb (L t (onlineHist adv t.val (le_of_lt t.isLt)
             (seqPrefix (le_of_lt t.isLt) τs))) P τ *
             fCur (seqPrefix (le_of_lt t.isLt) τs) τ) := by
    apply Finset.sum_congr rfl; intro τs _; dsimp only [onlinePolicy]; ring
  rw [hL_eq, hL, hR_eq, hR]
  rw [← (seqSnocEquiv G t.val).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro pre _
  have hinit : ∀ τ : Traj G, seqInit ((seqSnocEquiv G t.val).symm (pre, τ)) = pre := by
    intro τ; funext i; simp [seqSnocEquiv, seqInit, i.isLt]
  have hlast : ∀ τ : Traj G, (seqSnocEquiv G t.val).symm (pre, τ) ⟨t.val, Nat.lt_succ_self _⟩ = τ := by
    intro τ; simp [seqSnocEquiv]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  dsimp only [onlinePrefixProb]
  rw [hinit τ, hlast τ]
  ring

-- ============================================================================
-- Deterministic Regret, V_1, Q and Randomized Adaptive Adversary Expectations
-- ============================================================================

def detRegret (G : LayeredSpec) (T : ℕ) (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) (π : Policy G) : ℝ :=
  ∑ τs : TrajSeq G T, onlineProb L P adv τs *
    ∑ t : Fin T, (valS0 (onlinePolicy L adv t τs) P (onlineLoss adv t τs) -
                  valS0 π P (onlineLoss adv t τs))

def detV1 (G : LayeredSpec) (T : ℕ) (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) : ℝ :=
  ∑ τs : TrajSeq G T, onlineProb L P adv τs *
    ∑ t : Fin T, if h : t.val + 1 < T then
      ∑ x : SA G, |onlineLoss adv ⟨t.val + 1, h⟩ τs x - onlineLoss adv t τs x|
    else 0

def detQ (G : LayeredSpec) (T : ℕ) (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) : ℝ :=
  ∑ τs : TrajSeq G T, onlineProb L P adv τs *
    ∑ t : Fin T, ∑ k : Fin G.H,
      if hk : k.val + 1 < G.H then
        ∑ u : G.State k, ∑ a : G.Act,
          saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
          transVar (onlinePolicy L adv t τs) P (onlineLoss adv t τs) k hk u a
      else 0

lemma detV1_nonneg (G : LayeredSpec) (T : ℕ) (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) : 0 ≤ detV1 G T L P adv := by
  unfold detV1
  refine Finset.sum_nonneg fun τs _ => mul_nonneg (onlineProb_nonneg L P adv τs) ?_
  refine Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · exact Finset.sum_nonneg fun x _ => abs_nonneg _
  · exact le_rfl

lemma detQ_nonneg (G : LayeredSpec) (T : ℕ) (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) : 0 ≤ detQ G T L P adv := by
  unfold detQ
  refine Finset.sum_nonneg fun τs _ => mul_nonneg (onlineProb_nonneg L P adv τs) ?_
  refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun k _ => ?_
  split_ifs with hk
  · exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (saOcc_nonneg _ P _) (transVar_nonneg _ P _ k hk u a)
  · exact le_rfl

-- Randomized adaptive adversary over an arbitrary probability space (Ω, μ)
structure RandomizedAdversary (G : LayeredSpec) (T : ℕ) (Ω : Type) [MeasurableSpace Ω] where
  choose : ∀ t : Fin T, TrajSeq G t.val → (Fin t.val → ℝ) → Ω → Loss G
  mem_Icc : ∀ t τs Ls ω x, 0 ≤ choose t τs Ls ω x ∧ choose t τs Ls ω x ≤ 1
  measurable_choose : ∀ t τs x,
    Measurable (fun p : (Fin t.val → ℝ) × Ω => choose t τs p.1 p.2 x)

def RandomizedAdversary.at {G : LayeredSpec} {T : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (adv : RandomizedAdversary G T Ω) (ω : Ω) : DetAdversary G T where
  loss t hist := adv.choose t (fun i => (hist i).1) (fun i => (hist i).2) ω
  mem_Icc t hist x := adv.mem_Icc t (fun i => (hist i).1) (fun i => (hist i).2) ω x

def expectedRegret (G : LayeredSpec) (T : ℕ) (L : Learner G T) (P : Kernel G)
    {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (adv : RandomizedAdversary G T Ω) (π : Policy G) : ℝ :=
  ∫ ω, detRegret G T L P (adv.at ω) π ∂μ

def expectedV1 (G : LayeredSpec) (T : ℕ) (L : Learner G T) (P : Kernel G)
    {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (adv : RandomizedAdversary G T Ω) : ℝ :=
  ∫ ω, detV1 G T L P (adv.at ω) ∂μ

def expectedQ (G : LayeredSpec) (T : ℕ) (L : Learner G T) (P : Kernel G)
    {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (adv : RandomizedAdversary G T Ω) : ℝ :=
  ∫ ω, detQ G T L P (adv.at ω) ∂μ

-- ============================================================================
-- Lemma 2(1) & 2(3): Good Event E_t, Nesting, True Kernel Inclusion, Width
-- ============================================================================

def rawGoodAt (G : LayeredSpec) (T : ℕ) (P : Kernel G) {m : ℕ} (τs : TrajSeq G m) : Prop :=
  ∀ e : TransEdge G,
    let n := visitCount τs (⟨e.1.1, e.2.1⟩, e.2.2.1)
    0 < n →
      |empKernel τs e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 - toEdgeVec P.p e| ≤
        Real.sqrt (2 * toEdgeVec P.p e * iotaParam G T / (n : ℝ)) +
        (2 / 3) * iotaParam G T / (n : ℝ)

def goodEventPrefix (G : LayeredSpec) (T : ℕ) (P : Kernel G) :
    ∀ (m : ℕ), TrajSeq G m → Prop
  | 0, _ => True
  | m + 1, τs => goodEventPrefix G T P m (seqInit τs) ∧ rawGoodAt G T P τs

def goodEventAt (G : LayeredSpec) (T : ℕ) (P : Kernel G) (t : Fin T) (τs : TrajSeq G T) : Prop :=
  goodEventPrefix G T P t.val (seqPrefix (le_of_lt t.isLt) τs)

def goodEventAtNext (G : LayeredSpec) (T : ℕ) (P : Kernel G) (t : Fin T) (τs : TrajSeq G T) : Prop :=
  if h : t.val + 1 < T then goodEventPrefix G T P (t.val + 1) (seqPrefix (le_of_lt h) τs)
  else goodEventPrefix G T P t.val (seqPrefix (le_of_lt t.isLt) τs)

def goodEventAll (G : LayeredSpec) (T : ℕ) (P : Kernel G) (τs : TrajSeq G T) : Prop :=
  goodEventPrefix G T P (T - 1) (seqPrefix (Nat.sub_le T 1) τs)

lemma goodEventPrefix_mono {G : LayeredSpec} {T : ℕ} {P : Kernel G}
    {m : ℕ} {τs : TrajSeq G (m + 1)} (h : goodEventPrefix G T P (m + 1) τs) :
    goodEventPrefix G T P m (seqInit τs) := h.1

lemma goodEventPrefix_le {G : LayeredSpec} {T : ℕ} {P : Kernel G} :
    ∀ {m k : ℕ} (hkm : k ≤ m) {τs : TrajSeq G m},
      goodEventPrefix G T P m τs → goodEventPrefix G T P k (seqPrefix hkm τs)
  | 0, 0, _, _, h => h
  | m + 1, k, hkm, τs, h => by
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact h
    · exact goodEventPrefix_le (Nat.le_of_lt_succ hlt) h.1

lemma goodEventAtNext_imp_goodEventAt {G : LayeredSpec} {T : ℕ} {P : Kernel G}
    (t : Fin T) (τs : TrajSeq G T) (h : goodEventAtNext G T P t τs) :
    goodEventAt G T P t τs := by
  unfold goodEventAtNext at h
  split_ifs at h with hlt
  · exact h.1
  · exact h

lemma goodEventAll_imp_goodEventAt {G : LayeredSpec} {T : ℕ} {P : Kernel G}
    (t : Fin T) (τs : TrajSeq G T) (h : goodEventAll G T P τs) :
    goodEventAt G T P t τs := by
  have hle : t.val ≤ T - 1 := by have := t.isLt; omega
  exact goodEventPrefix_le hle h

lemma rawGoodAt_imp_inBox_rawBox {G : LayeredSpec} {T : ℕ} (hT2 : 2 ≤ T)
    {P : Kernel G} {m : ℕ} {τs : TrajSeq G m} (h : rawGoodAt G T P τs) :
    inBox (rawBox G T τs) P := by
  intro e
  dsimp only [rawBox]
  set n := visitCount τs (⟨e.1.1, e.2.1⟩, e.2.2.1)
  have hp0 : 0 ≤ toEdgeVec P.p e := P.nonneg e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2
  have hp1 : toEdgeVec P.p e ≤ 1 := P.le_one e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2
  by_cases hn : 0 < n
  · rw [if_pos hn, if_pos hn]
    have hraw := h e hn
    have hphat0 : 0 ≤ empKernel τs e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 :=
      empKernel_nonneg τs e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2
    have hiota0 : 0 ≤ iotaParam G T := by
      unfold iotaParam
      apply Real.log_nonneg
      have hS : (1 : ℝ) ≤ totalStates G := by exact_mod_cast one_le_totalStates G
      have hA : (1 : ℝ) ≤ numActions G := by exact_mod_cast one_le_numActions G
      have hT : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
      have h1 : (1 : ℝ) ≤ (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) := by nlinarith
      have h2 : (1 : ℝ) ≤ (T : ℝ) ^ 11 := one_le_pow₀ hT
      nlinarith
    have hr0 : 0 ≤ iotaParam G T / (n : ℝ) := by positivity
    have hconv := bernstein_raw_to_true hp0 hphat0 hr0 (by
      have hEq1 : 2 * toEdgeVec P.p e * (iotaParam G T / (n : ℝ)) =
          2 * toEdgeVec P.p e * iotaParam G T / (n : ℝ) := by ring
      have hEq2 : (2 / 3) * (iotaParam G T / (n : ℝ)) = (2 / 3) * iotaParam G T / (n : ℝ) := by ring
      rwa [hEq1, hEq2])
    have hEq3 : empKernel τs e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 * (iotaParam G T / (n : ℝ)) =
        empKernel τs e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 * iotaParam G T / (n : ℝ) := by ring
    have hEq4 : 4 * (iotaParam G T / (n : ℝ)) = 4 * iotaParam G T / (n : ℝ) := by ring
    rw [hEq3, hEq4] at hconv
    have habs := abs_le.mp hconv
    exact ⟨max_le hp0 (by linarith), le_min hp1 (by linarith)⟩
  · rw [if_neg hn, if_neg hn]
    exact ⟨hp0, hp1⟩

-- Lemma 2(1): on goodEventPrefix, P ∈ confBox AND confBox is the exact intersection
lemma goodEvent_inBox_confBox {G : LayeredSpec} {T : ℕ} (hT2 : 2 ≤ T) {P : Kernel G} :
    ∀ {m : ℕ} {τs : TrajSeq G m}, goodEventPrefix G T P m τs →
      inBox (confBox G T τs) P ∧
      (∀ P' : Kernel G, inBox (confBox G T τs) P' → inBox (rawBox G T τs) P')
  | 0, τs, _ => by
    refine ⟨fun e => ⟨P.nonneg _ _ _ _ _, P.le_one _ _ _ _ _⟩, fun P' _ e => ?_⟩
    dsimp only [rawBox]
    have hn0 : ¬ (0 < visitCount τs (⟨e.1.1, e.2.1⟩, e.2.2.1)) := by
      simp [visitCount]
    rw [if_neg hn0, if_neg hn0]
    exact ⟨P'.nonneg _ _ _ _ _, P'.le_one _ _ _ _ _⟩
  | m + 1, τs, h => by
    have ih := goodEvent_inBox_confBox hT2 h.1
    have hrawP : inBox (rawBox G T τs) P := rawGoodAt_imp_inBox_rawBox hT2 h.2
    have hcandP : inBox (intersectBox (confBox G T (seqInit τs)) (rawBox G T τs)) P :=
      inBox_intersectBox.mpr ⟨ih.1, hrawP⟩
    have hne : (boxKernelSet G (intersectBox (confBox G T (seqInit τs)) (rawBox G T τs))).Nonempty :=
      ⟨toEdgeVec P.p, kernel_mem_boxKernelSet hcandP⟩
    have hbox_eq : confBox G T τs = intersectBox (confBox G T (seqInit τs)) (rawBox G T τs) := by
      dsimp only [confBox]
      exact if_pos hne
    rw [hbox_eq]
    exact ⟨hcandP, fun P' hP' => (inBox_intersectBox.mp hP').2⟩

-- Lemma 2(3): Transition-kernel error bound on E_t
lemma goodEvent_kernel_diff {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    {P P' : Kernel G} {m : ℕ} {τs : TrajSeq G m}
    (hE : goodEventPrefix G T P m τs) (hP' : inBox (confBox G T τs) P') (e : TransEdge G) :
    |toEdgeVec P'.p e - toEdgeVec P.p e| ≤
      6 * Real.sqrt (toEdgeVec P.p e * iotaParam G T / visitCountPos τs (⟨e.1.1, e.2.1⟩, e.2.2.1)) +
      13 * iotaParam G T / visitCountPos τs (⟨e.1.1, e.2.1⟩, e.2.2.1) := by
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hiota8 : 8 < iotaParam G T := hlog.2.1
  set n := visitCount τs (⟨e.1.1, e.2.1⟩, e.2.2.1)
  by_cases hn : 0 < n
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : visitCountPos τs (⟨e.1.1, e.2.1⟩, e.2.2.1) = (n : ℝ) := max_eq_left hn1
    rw [hnpos]
    have hrawP' := (goodEvent_inBox_confBox hT2 hE).2 P' hP' e
    dsimp only [rawBox] at hrawP'
    rw [if_pos hn, if_pos hn] at hrawP'
    have hphat0 : 0 ≤ empKernel τs e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 :=
      empKernel_nonneg τs e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2
    have hrawE : rawGoodAt G T P τs := by
      cases m with
      | zero => simp [n, visitCount] at hn
      | succ k => exact hE.2
    have h1 := hrawE e hn
    have h2 : |toEdgeVec P'.p e - empKernel τs e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2| ≤
        2 * Real.sqrt (empKernel τs e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 * (iotaParam G T / (n : ℝ))) +
        4 * (iotaParam G T / (n : ℝ)) := by
      rw [abs_le]
      have hlo := le_trans (le_max_right _ _) hrawP'.1
      have hhi := le_trans hrawP'.2 (min_le_right _ _)
      have hEq1 : empKernel τs e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 * (iotaParam G T / (n : ℝ)) =
          empKernel τs e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 * iotaParam G T / (n : ℝ) := by ring
      have hEq2 : 4 * (iotaParam G T / (n : ℝ)) = 4 * iotaParam G T / (n : ℝ) := by ring
      rw [hEq1, hEq2]
      exact ⟨by linarith, by linarith⟩
    have hr0 : 0 ≤ iotaParam G T / (n : ℝ) := by positivity
    dsimp only [toEdgeVec] at h1 h2 ⊢
    have hconv := bernstein_conf_width (P.nonneg e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2) hphat0 hr0 (by
      have hEq1 : 2 * P.p e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 * (iotaParam G T / (n : ℝ)) =
          2 * P.p e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 * iotaParam G T / (n : ℝ) := by ring
      have hEq2 : (2 / 3) * (iotaParam G T / (n : ℝ)) = (2 / 3) * iotaParam G T / (n : ℝ) := by ring
      rwa [hEq1, hEq2]) h2
    have hEq1 : P.p e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 * (iotaParam G T / (n : ℝ)) =
        P.p e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 * iotaParam G T / (n : ℝ) := by ring
    have hEq2 : 13 * (iotaParam G T / (n : ℝ)) = 13 * iotaParam G T / (n : ℝ) := by ring
    rwa [hEq1, hEq2] at hconv
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    have hnpos : visitCountPos τs (⟨e.1.1, e.2.1⟩, e.2.2.1) = 1 := by
      unfold visitCountPos
      rw [show visitCount τs (⟨e.1.1, e.2.1⟩, e.2.2.1) = 0 from hn0]
      norm_num
    rw [hnpos, div_one, div_one]
    dsimp only [toEdgeVec]
    have habs : |P'.p e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 - P.p e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [P'.nonneg e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2,
                          P.le_one e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2],
             by linarith [P'.le_one e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2,
                          P.nonneg e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2]⟩
    have hsr : 0 ≤ Real.sqrt (P.p e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 * iotaParam G T) :=
      Real.sqrt_nonneg _
    linarith

-- ============================================================================
-- Lemma 2(2): Finite i.i.d. Transition-Tape Coupling & Bernstein Concentration
-- ============================================================================

abbrev TransSource (G : LayeredSpec) : Type :=
  Σ (k : {k : Fin G.H // k.val + 1 < G.H}), G.State k.1 × G.Act

abbrev Tape (G : LayeredSpec) (T : ℕ) : Type :=
  ∀ e : TransSource G, Fin T → G.State ⟨e.1.1.val + 1, e.1.2⟩

abbrev ActSeq (G : LayeredSpec) (T : ℕ) : Type :=
  Fin T → Fin G.H → G.Act

def tapeProb {G : LayeredSpec} {T : ℕ} (P : Kernel G) (tape : Tape G T) : ℝ :=
  ∏ e : TransSource G, ∏ m : Fin T, P.p e.1.1 e.1.2 e.2.1 e.2.2 (tape e m)

lemma tapeProb_nonneg {G : LayeredSpec} {T : ℕ} (P : Kernel G) (tape : Tape G T) :
    0 ≤ tapeProb P tape :=
  Finset.prod_nonneg fun e _ => Finset.prod_nonneg fun _ _ => P.nonneg e.1.1 e.1.2 e.2.1 e.2.2 _

-- Run one episode trajectory deterministically from visit counts, tape, and action vector
def runTapeOneTraj {G : LayeredSpec} {T : ℕ} (tape : Tape G T)
    (counts : SA G → ℕ) (hcnt : ∀ x, counts x < T) (acts : Fin G.H → G.Act) :
    ∀ (k : ℕ) (hk : k < G.H), G.State ⟨k, hk⟩
  | 0, _ => G.s0
  | k + 1, hk =>
    let hk' : k < G.H := Nat.lt_of_succ_lt hk
    let sPrev := runTapeOneTraj tape counts hcnt acts k hk'
    let aPrev := acts ⟨k, hk'⟩
    let idx : Fin T := ⟨counts (⟨⟨k, hk'⟩, sPrev⟩, aPrev), hcnt _⟩
    tape ⟨⟨⟨k, hk'⟩, hk⟩, (sPrev, aPrev)⟩ idx

def runTapeTrajAt {G : LayeredSpec} {T : ℕ} (tape : Tape G T)
    (counts : SA G → ℕ) (hcnt : ∀ x, counts x < T) (acts : Fin G.H → G.Act) : Traj G :=
  fun h => (runTapeOneTraj tape counts hcnt acts h.val h.isLt, acts h)

lemma visitCount_le_len {G : LayeredSpec} {m : ℕ} (τs : TrajSeq G m) (x : SA G) :
    visitCount τs x ≤ m := by
  unfold visitCount
  calc (Finset.univ.filter (fun s : Fin m => τs s x.1.1 = (x.1.2, x.2))).card
      ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := by simp

def runTapePrefix {G : LayeredSpec} {T : ℕ} (tape : Tape G T) (acts : ActSeq G T) :
    ∀ (m : ℕ) (_ : m ≤ T), TrajSeq G m
  | 0, _ => Fin.elim0
  | m + 1, hm =>
    let pre := runTapePrefix tape acts m (Nat.le_of_succ_le hm)
    let τ := runTapeTrajAt tape (visitCount pre)
      (fun x => lt_of_le_of_lt (visitCount_le_len pre x) hm) (acts ⟨m, hm⟩)
    (seqSnocEquiv G m).symm (pre, τ)

def runTape {G : LayeredSpec} {T : ℕ} (tape : Tape G T) (acts : ActSeq G T) : TrajSeq G T :=
  runTapePrefix tape acts T le_rfl

lemma runTapePrefix_init {G : LayeredSpec} {T : ℕ} (tape : Tape G T) (acts : ActSeq G T)
    (m : ℕ) (hm : m + 1 ≤ T) :
    seqInit (runTapePrefix tape acts (m + 1) hm) = runTapePrefix tape acts m (Nat.le_of_succ_le hm) := by
  funext i
  simp [runTapePrefix, seqSnocEquiv, seqInit, i.isLt]

lemma runTapePrefix_last {G : LayeredSpec} {T : ℕ} (tape : Tape G T) (acts : ActSeq G T)
    (m : ℕ) (hm : m + 1 ≤ T) :
    runTapePrefix tape acts (m + 1) hm ⟨m, Nat.lt_succ_self m⟩ =
      runTapeTrajAt tape (visitCount (runTapePrefix tape acts m (Nat.le_of_succ_le hm)))
        (fun x => lt_of_le_of_lt (visitCount_le_len _ x) hm) (acts ⟨m, hm⟩) := by
  simp [runTapePrefix, seqSnocEquiv]

lemma runTapePrefix_eq_prefix {G : LayeredSpec} {T : ℕ} (tape : Tape G T) (acts : ActSeq G T) :
    ∀ (m : ℕ) (hm : m ≤ T),
      seqPrefix hm (runTape tape acts) = runTapePrefix tape acts m hm := by
  have hgen : ∀ (n m : ℕ) (hn : n ≤ T) (hmn : m ≤ n),
      seqPrefix hmn (runTapePrefix tape acts n hn) = runTapePrefix tape acts m (le_trans hmn hn) := by
    intro n
    induction n with
    | zero =>
      intro m hn hmn
      have hm0 : m = 0 := by omega
      subst hm0
      funext i; exact Fin.elim0 i
    | succ n ih =>
      intro m hn hmn
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmn' : m ≤ n := Nat.le_of_lt_succ hlt
        have hstep : seqPrefix hmn (runTapePrefix tape acts (n + 1) hn) =
            seqPrefix hmn' (seqInit (runTapePrefix tape acts (n + 1) hn)) := rfl
        rw [hstep, runTapePrefix_init]
        exact ih m (Nat.le_of_succ_le hn) hmn'
  intro m hm
  exact hgen T m le_rfl hm

-- Action probability along the tape-generated run
def actPrefixProb {G : LayeredSpec} {T : ℕ} (L : Learner G T) (adv : DetAdversary G T)
    (tape : Tape G T) (acts : ActSeq G T) : ∀ (m : ℕ) (_ : m ≤ T), ℝ
  | 0, _ => 1
  | m + 1, hm =>
    let pre := runTapePrefix tape acts m (Nat.le_of_succ_le hm)
    let τ := runTapePrefix tape acts (m + 1) hm ⟨m, Nat.lt_succ_self m⟩
    actPrefixProb L adv tape acts m (Nat.le_of_succ_le hm) *
      ∏ h : Fin G.H, (L ⟨m, hm⟩ (onlineHist adv m (Nat.le_of_succ_le hm) pre)).prob h (τ h).1 (acts ⟨m, hm⟩ h)

def actProb {G : LayeredSpec} {T : ℕ} (L : Learner G T) (adv : DetAdversary G T)
    (tape : Tape G T) (acts : ActSeq G T) : ℝ :=
  actPrefixProb L adv tape acts T le_rfl

lemma actProb_nonneg {G : LayeredSpec} {T : ℕ} (L : Learner G T) (adv : DetAdversary G T)
    (tape : Tape G T) (acts : ActSeq G T) : 0 ≤ actProb L adv tape acts := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ T), 0 ≤ actPrefixProb L adv tape acts m hm := by
    intro m
    induction m with
    | zero => intro _; exact zero_le_one
    | succ m ih =>
      intro hm
      exact mul_nonneg (ih (Nat.le_of_succ_le hm))
        (Finset.prod_nonneg fun h _ => (L ⟨m, hm⟩ _).nonneg h _ _)
  exact hgen T le_rfl

-- Helper: within one episode, summing action probabilities over all a : Fin G.H → G.Act gives 1
private lemma sum_one_episode_actProb {G : LayeredSpec} {T : ℕ} (tape : Tape G T)
    (counts : SA G → ℕ) (hcnt : ∀ x, counts x < T) (p : Policy G) :
    (∑ acts : Fin G.H → G.Act,
      ∏ h : Fin G.H, p.prob h (runTapeOneTraj tape counts hcnt acts h.val h.isLt) (acts h)) = 1 := by
  -- Key property: runTapeOneTraj at layer k only depends on acts at layers < k
  have hdep : ∀ (k : ℕ) (hk : k < G.H) (a1 a2 : Fin G.H → G.Act),
      (∀ j : Fin G.H, j.val < k → a1 j = a2 j) →
      runTapeOneTraj tape counts hcnt a1 k hk = runTapeOneTraj tape counts hcnt a2 k hk := by
    intro k
    induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro hk a1 a2 heq
      dsimp only [runTapeOneTraj]
      have hk' : k < G.H := Nat.lt_of_succ_lt hk
      have hs := ih hk' a1 a2 (fun j hj => heq j (Nat.lt_succ_of_lt hj))
      have ha : a1 ⟨k, hk'⟩ = a2 ⟨k, hk'⟩ := heq ⟨k, hk'⟩ (Nat.lt_succ_self k)
      have hcong : ∀ (s1 s2 : G.State ⟨k, hk'⟩) (b1 b2 : G.Act),
          s1 = s2 → b1 = b2 →
          tape ⟨⟨⟨k, hk'⟩, hk⟩, (s1, b1)⟩ ⟨counts (⟨⟨k, hk'⟩, s1⟩, b1), hcnt _⟩ =
          tape ⟨⟨⟨k, hk'⟩, hk⟩, (s2, b2)⟩ ⟨counts (⟨⟨k, hk'⟩, s2⟩, b2), hcnt _⟩ := by
        rintro _ _ _ _ rfl rfl; rfl
      exact hcong _ _ _ _ hs ha
  -- Induction on m ≤ G.H using Equiv (Fin (m+1) → G.Act) ≃ (Fin m → G.Act) × G.Act
  let aDef : G.Act := Classical.arbitrary G.Act
  let extAct : ∀ (m : ℕ) (_ : m ≤ G.H), (Fin m → G.Act) → (Fin G.H → G.Act) :=
    fun m _ aPre h => if hh : h.val < m then aPre ⟨h.val, hh⟩ else aDef
  have hsum_m : ∀ (m : ℕ) (hm : m ≤ G.H),
      (∑ aPre : Fin m → G.Act,
        ∏ j : Fin m, p.prob ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
          (runTapeOneTraj tape counts hcnt (extAct m hm aPre) j.val (lt_of_lt_of_le j.isLt hm))
          (aPre j)) = 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      let eSnoc : (Fin (m + 1) → G.Act) ≃ (Fin m → G.Act) × G.Act :=
        { toFun := fun f => (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, f ⟨m, Nat.lt_succ_self m⟩)
          invFun := fun q i => if h : i.val < m then q.1 ⟨i.val, h⟩ else q.2
          left_inv := fun f => by
            funext i
            by_cases h : i.val < m
            · simp [dif_pos h]
            · simp only [dif_neg h]
              congr 1; exact Fin.ext (show m = i.val by have := i.isLt; omega)
          right_inv := by
            rintro ⟨q1, q2⟩
            apply Prod.ext
            · funext i; simp [i.isLt]
            · simp }
      rw [← eSnoc.symm.sum_comp, Fintype.sum_prod_type]
      have hinner : ∀ aPre : Fin m → G.Act,
          (∑ aLast : G.Act,
            ∏ j : Fin (m + 1), p.prob ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
              (runTapeOneTraj tape counts hcnt (extAct (m + 1) hm (eSnoc.symm (aPre, aLast)))
                j.val (lt_of_lt_of_le j.isLt hm))
              (eSnoc.symm (aPre, aLast) j)) =
          ∏ j : Fin m, p.prob ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩
            (runTapeOneTraj tape counts hcnt (extAct m (Nat.le_of_succ_le hm) aPre)
              j.val (lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)))
            (aPre j) := by
        intro aPre
        have hstep : ∀ aLast : G.Act,
            (∏ j : Fin (m + 1), p.prob ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
              (runTapeOneTraj tape counts hcnt (extAct (m + 1) hm (eSnoc.symm (aPre, aLast)))
                j.val (lt_of_lt_of_le j.isLt hm))
              (eSnoc.symm (aPre, aLast) j)) =
            (∏ j : Fin m, p.prob ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩
              (runTapeOneTraj tape counts hcnt (extAct m (Nat.le_of_succ_le hm) aPre)
                j.val (lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)))
              (aPre j)) *
            p.prob ⟨m, hm⟩
              (runTapeOneTraj tape counts hcnt (extAct m (Nat.le_of_succ_le hm) aPre) m hm)
              aLast := by
          intro aLast
          rw [Fin.prod_univ_castSucc]
          congr 1
          · apply Finset.prod_congr rfl
            intro j _
            change p.prob ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩
                (runTapeOneTraj tape counts hcnt (extAct (m + 1) hm (eSnoc.symm (aPre, aLast)))
                  j.val (lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)))
                (eSnoc.symm (aPre, aLast) j.castSucc) = _
            have hsame : runTapeOneTraj tape counts hcnt
                (extAct (m + 1) hm (eSnoc.symm (aPre, aLast))) j.val (lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)) =
                runTapeOneTraj tape counts hcnt (extAct m (Nat.le_of_succ_le hm) aPre)
                  j.val (lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)) := by
              apply hdep
              intro i hi
              have hi_m : i.val < m := lt_trans hi j.isLt
              simp [extAct, eSnoc, hi_m, Nat.lt_succ_of_lt hi_m]
            have ha_eq : eSnoc.symm (aPre, aLast) j.castSucc = aPre j := by
              simp [eSnoc, j.isLt]
            rw [hsame, ha_eq]
          · simp only [Fin.val_last]
            have hsame : runTapeOneTraj tape counts hcnt
                (extAct (m + 1) hm (eSnoc.symm (aPre, aLast))) m hm =
                runTapeOneTraj tape counts hcnt (extAct m (Nat.le_of_succ_le hm) aPre) m hm := by
              apply hdep
              intro i hi
              simp [extAct, eSnoc, hi, Nat.lt_succ_of_lt hi]
            have ha_eq : eSnoc.symm (aPre, aLast) (Fin.last m) = aLast := by
              simp [eSnoc]
            rw [hsame, ha_eq]
        simp_rw [hstep, ← Finset.mul_sum, p.sum_one ⟨m, hm⟩ _, mul_one]
      simp_rw [hinner]
      exact ih (Nat.le_of_succ_le hm)
  have hH := hsum_m G.H le_rfl
  convert hH using 1
  apply Finset.sum_congr rfl
  intro acts _
  apply Finset.prod_congr rfl
  intro h _
  have heq : extAct G.H le_rfl acts = acts := by
    funext j; simp [extAct, j.isLt]
  rw [heq]

-- Magical Identity 2: For every fixed tape, summing actProb over all ActSeq gives 1!
lemma sum_actProb_eq_one {G : LayeredSpec} {T : ℕ} (L : Learner G T) (adv : DetAdversary G T)
    (tape : Tape G T) : ∑ acts : ActSeq G T, actProb L adv tape acts = 1 := by
  -- First show runTapePrefix and actPrefixProb only depend on acts on episodes < m
  have hrun_dep : ∀ (m : ℕ) (hm : m ≤ T) (a1 a2 : ActSeq G T),
      (∀ t : Fin T, t.val < m → a1 t = a2 t) →
      runTapePrefix tape a1 m hm = runTapePrefix tape a2 m hm := by
    intro m
    induction m with
    | zero => intro _ _ _ _; funext i; exact Fin.elim0 i
    | succ m ih =>
      intro hm a1 a2 heq
      dsimp only [runTapePrefix]
      have hpre := ih (Nat.le_of_succ_le hm) a1 a2 (fun t ht => heq t (Nat.lt_succ_of_lt ht))
      have hact := heq ⟨m, hm⟩ (Nat.lt_succ_self m)
      have hcong : ∀ (p1 p2 : TrajSeq G m) (b1 b2 : Fin G.H → G.Act),
          p1 = p2 → b1 = b2 →
          (seqSnocEquiv G m).symm (p1, runTapeTrajAt tape (visitCount p1)
            (fun x => lt_of_le_of_lt (visitCount_le_len p1 x) hm) b1) =
          (seqSnocEquiv G m).symm (p2, runTapeTrajAt tape (visitCount p2)
            (fun x => lt_of_le_of_lt (visitCount_le_len p2 x) hm) b2) := by
        rintro _ _ _ _ rfl rfl; rfl
      exact hcong _ _ _ _ hpre hact
  have hact_dep : ∀ (m : ℕ) (hm : m ≤ T) (a1 a2 : ActSeq G T),
      (∀ t : Fin T, t.val < m → a1 t = a2 t) →
      actPrefixProb L adv tape a1 m hm = actPrefixProb L adv tape a2 m hm := by
    intro m
    induction m with
    | zero => intro _ _ _ _; rfl
    | succ m ih =>
      intro hm a1 a2 heq
      dsimp only [actPrefixProb]
      congr 1
      · exact ih (Nat.le_of_succ_le hm) a1 a2 (fun t ht => heq t (Nat.lt_succ_of_lt ht))
      · apply Finset.prod_congr rfl
        intro h _
        rw [hrun_dep m (Nat.le_of_succ_le hm) a1 a2 (fun t ht => heq t (Nat.lt_succ_of_lt ht)),
            hrun_dep (m + 1) hm a1 a2 heq,
            heq ⟨m, hm⟩ (Nat.lt_succ_self m)]
  let aDef : Fin G.H → G.Act := fun _ => Classical.arbitrary G.Act
  let extA : ∀ (m : ℕ) (_ : m ≤ T), (Fin m → Fin G.H → G.Act) → ActSeq G T :=
    fun m _ aPre t => if ht : t.val < m then aPre ⟨t.val, ht⟩ else aDef
  have hsum_m : ∀ (m : ℕ) (hm : m ≤ T),
      ∑ aPre : Fin m → Fin G.H → G.Act, actPrefixProb L adv tape (extA m hm aPre) m hm = 1 := by
    intro m
    induction m with
    | zero => intro _; simp [actPrefixProb]
    | succ m ih =>
      intro hm
      let eSnoc : (Fin (m + 1) → Fin G.H → G.Act) ≃
          (Fin m → Fin G.H → G.Act) × (Fin G.H → G.Act) :=
        { toFun := fun f => (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, f ⟨m, Nat.lt_succ_self m⟩)
          invFun := fun q i => if h : i.val < m then q.1 ⟨i.val, h⟩ else q.2
          left_inv := fun f => by
            funext i
            by_cases h : i.val < m
            · simp [dif_pos h]
            · simp only [dif_neg h]
              congr 1; exact Fin.ext (show m = i.val by have := i.isLt; omega)
          right_inv := by
            rintro ⟨q1, q2⟩
            apply Prod.ext
            · funext i; simp [i.isLt]
            · simp }
      rw [← eSnoc.symm.sum_comp, Fintype.sum_prod_type]
      have hinner : ∀ aPre : Fin m → Fin G.H → G.Act,
          (∑ aLast : Fin G.H → G.Act,
            actPrefixProb L adv tape (extA (m + 1) hm (eSnoc.symm (aPre, aLast))) (m + 1) hm) =
          actPrefixProb L adv tape (extA m (Nat.le_of_succ_le hm) aPre) m (Nat.le_of_succ_le hm) := by
        intro aPre
        have hstep : ∀ aLast : Fin G.H → G.Act,
            actPrefixProb L adv tape (extA (m + 1) hm (eSnoc.symm (aPre, aLast))) (m + 1) hm =
            actPrefixProb L adv tape (extA m (Nat.le_of_succ_le hm) aPre) m (Nat.le_of_succ_le hm) *
              ∏ h : Fin G.H,
                (L ⟨m, hm⟩ (onlineHist adv m (Nat.le_of_succ_le hm)
                  (runTapePrefix tape (extA m (Nat.le_of_succ_le hm) aPre) m (Nat.le_of_succ_le hm)))).prob
                  h
                  (runTapeOneTraj tape
                    (visitCount (runTapePrefix tape (extA m (Nat.le_of_succ_le hm) aPre) m (Nat.le_of_succ_le hm)))
                    (fun x => lt_of_le_of_lt (visitCount_le_len _ x) hm) aLast h.val h.isLt)
                  (aLast h) := by
          intro aLast
          dsimp only [actPrefixProb]
          have hpre_eq : ∀ t : Fin T, t.val < m →
              extA (m + 1) hm (eSnoc.symm (aPre, aLast)) t = extA m (Nat.le_of_succ_le hm) aPre t := by
            intro t ht
            simp [extA, eSnoc, ht, Nat.lt_succ_of_lt ht]
          have hcur_eq : extA (m + 1) hm (eSnoc.symm (aPre, aLast)) ⟨m, hm⟩ = aLast := by
            simp [extA, eSnoc]
          rw [hact_dep m (Nat.le_of_succ_le hm) _ _ hpre_eq,
              hrun_dep m (Nat.le_of_succ_le hm) _ _ hpre_eq,
              runTapePrefix_last,
              hrun_dep m (Nat.le_of_succ_le hm) _ _ hpre_eq,
              hcur_eq]
          rfl
        simp_rw [hstep, ← Finset.mul_sum, sum_one_episode_actProb, mul_one]
      simp_rw [hinner]
      exact ih (Nat.le_of_succ_le hm)
  have hT := hsum_m T le_rfl
  convert hT using 1
  apply Finset.sum_congr rfl
  intro acts _
  have heq : extA T le_rfl acts = acts := by
    funext t; simp [extA, t.isLt]
  rw [heq]
  rfl

-- Characterize when runTape tape acts = τs, and prove Magical Identity 1
lemma runTape_eq_iff {G : LayeredSpec} {T : ℕ} (tape : Tape G T) (acts : ActSeq G T)
    (τs : TrajSeq G T) :
    runTape tape acts = τs ↔
      (∀ t : Fin T, (τs t ⟨0, G.hH⟩).1 = G.s0) ∧
      (∀ t : Fin T, ∀ h : Fin G.H, acts t h = (τs t h).2) ∧
      (∀ t : Fin T, ∀ (k : Fin G.H) (hk : k.val + 1 < G.H),
        let n := visitCount (seqPrefix (le_of_lt t.isLt) τs) (⟨k, (τs t k).1⟩, (τs t k).2)
        tape ⟨⟨k, hk⟩, ((τs t k).1, (τs t k).2)⟩
          ⟨n, lt_of_le_of_lt (visitCount_le_len _ _) t.isLt⟩ =
          (τs t ⟨k.val + 1, hk⟩).1) := by
  constructor
  · intro hrun
    have hpre : ∀ (m : ℕ) (hm : m ≤ T), runTapePrefix tape acts m hm = seqPrefix hm τs := by
      intro m hm
      rw [← runTapePrefix_eq_prefix tape acts m hm, hrun]
    have htraj : ∀ t : Fin T,
        τs t = runTapeTrajAt tape (visitCount (seqPrefix (le_of_lt t.isLt) τs))
          (fun x => lt_of_le_of_lt (visitCount_le_len _ x) t.isLt) (acts t) := by
      intro t
      have hlast := runTapePrefix_last tape acts t.val t.isLt
      have hL : runTapePrefix tape acts (t.val + 1) t.isLt ⟨t.val, Nat.lt_succ_self _⟩ = τs t := by
        rw [hpre (t.val + 1) t.isLt]; rfl
      rw [hL, hpre t.val (le_of_lt t.isLt)] at hlast
      exact hlast
    refine ⟨?_, ?_, ?_⟩
    · intro t
      rw [htraj t]
      rfl
    · intro t h
      rw [htraj t]
      rfl
    · intro t k hk
      have h1 := congrArg (fun f : Traj G => (f ⟨k.val + 1, hk⟩).1) (htraj t)
      have h2 := congrArg (fun f : Traj G => (f k).1) (htraj t)
      have h3 := congrArg (fun f : Traj G => (f k).2) (htraj t)
      dsimp only [runTapeTrajAt, runTapeOneTraj] at h1 h2 h3
      rw [h1, h2, h3]
  · rintro ⟨hs0, hacts, htape⟩
    have hpre : ∀ (m : ℕ) (hm : m ≤ T), runTapePrefix tape acts m hm = seqPrefix hm τs := by
      intro m
      induction m with
      | zero => intro _; funext i; exact Fin.elim0 i
      | succ m ih =>
        intro hm
        funext i
        by_cases h : i.val < m
        · have hi : runTapePrefix tape acts (m + 1) hm i =
              seqInit (runTapePrefix tape acts (m + 1) hm) ⟨i.val, h⟩ := rfl
          rw [hi, runTapePrefix_init, ih (Nat.le_of_succ_le hm)]
          rfl
        · have hfin : i = ⟨m, Nat.lt_succ_self m⟩ :=
            Fin.ext (show i.val = m by have := i.isLt; omega)
          subst hfin
          rw [runTapePrefix_last, ih (Nat.le_of_succ_le hm)]
          funext l
          apply Prod.ext
          · change runTapeOneTraj tape (visitCount (seqPrefix (Nat.le_of_succ_le hm) τs)) _
              (acts ⟨m, hm⟩) l.val l.isLt = (τs ⟨m, hm⟩ l).1
            have hlayer : ∀ (k : ℕ) (hk : k < G.H),
                runTapeOneTraj tape (visitCount (seqPrefix (Nat.le_of_succ_le hm) τs))
                  (fun x => lt_of_le_of_lt (visitCount_le_len _ x) hm) (acts ⟨m, hm⟩) k hk =
                (τs ⟨m, hm⟩ ⟨k, hk⟩).1 := by
              intro k
              induction k with
              | zero => intro _; exact (hs0 ⟨m, hm⟩).symm
              | succ k ihk =>
                intro hk
                dsimp only [runTapeOneTraj]
                have hk' : k < G.H := Nat.lt_of_succ_lt hk
                have hcong : ∀ (s1 s2 : G.State ⟨k, hk'⟩) (b1 b2 : G.Act),
                    s1 = s2 → b1 = b2 →
                    tape ⟨⟨⟨k, hk'⟩, hk⟩, (s1, b1)⟩
                      ⟨visitCount (seqPrefix (Nat.le_of_succ_le hm) τs) (⟨⟨k, hk'⟩, s1⟩, b1),
                        lt_of_le_of_lt (visitCount_le_len _ _) hm⟩ =
                    tape ⟨⟨⟨k, hk'⟩, hk⟩, (s2, b2)⟩
                      ⟨visitCount (seqPrefix (Nat.le_of_succ_le hm) τs) (⟨⟨k, hk'⟩, s2⟩, b2),
                        lt_of_le_of_lt (visitCount_le_len _ _) hm⟩ := by
                  rintro _ _ _ _ rfl rfl; rfl
                rw [hcong _ _ _ _ (ihk hk') (hacts ⟨m, hm⟩ ⟨k, hk'⟩)]
                exact htape ⟨m, hm⟩ ⟨k, hk'⟩ hk
            exact hlayer l.val l.isLt
          · exact hacts ⟨m, hm⟩ l
    exact hpre T le_rfl

-- Magical Identity 1: Marginal distribution of runTape under (tapeProb * actProb) is onlineProb!
lemma sum_tape_act_eq_onlineProb {G : LayeredSpec} {T : ℕ} (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) (τs : TrajSeq G T) :
    (∑ tape : Tape G T, ∑ acts : ActSeq G T,
      if runTape tape acts = τs then tapeProb P tape * actProb L adv tape acts else 0) =
    onlineProb L P adv τs := by
  let acts0 : ActSeq G T := fun t h => (τs t h).2
  have hact_only : ∀ tape : Tape G T,
      (∑ acts : ActSeq G T,
        if runTape tape acts = τs then tapeProb P tape * actProb L adv tape acts else 0) =
      if runTape tape acts0 = τs then tapeProb P tape * actProb L adv tape acts0 else 0 := by
    intro tape
    have hrew : ∀ acts : ActSeq G T,
        (if runTape tape acts = τs then tapeProb P tape * actProb L adv tape acts else 0) =
        if acts = acts0 then
          (if runTape tape acts0 = τs then tapeProb P tape * actProb L adv tape acts0 else 0)
        else 0 := by
      intro acts
      by_cases ha : acts = acts0
      · subst ha; rw [if_pos rfl]
      · rw [if_neg ha, if_neg]
        intro hrun
        have h2 := ((runTape_eq_iff tape acts τs).mp hrun).2.1
        exact ha (funext fun t => funext fun h => h2 t h)
    rw [Finset.sum_congr rfl (fun acts _ => hrew acts), Finset.sum_ite_eq',
        if_pos (Finset.mem_univ acts0)]
  simp_rw [hact_only]
  by_cases hs0 : ∀ t : Fin T, (τs t ⟨0, G.hH⟩).1 = G.s0
  · -- When all episodes start at s0, actProb is constant on the fiber and tapeProb sums over free slots
    let Cact : ℝ := ∏ t : Fin T, ∏ h : Fin G.H, (onlinePolicy L adv t τs).prob h (τs t h).1 (τs t h).2
    have hact_const : ∀ tape : Tape G T, runTape tape acts0 = τs →
        actProb L adv tape acts0 = Cact := by
      intro tape hrun
      have hgen : ∀ (m : ℕ) (hm : m ≤ T),
          actPrefixProb L adv tape acts0 m hm =
          ∏ t ∈ Finset.univ.filter (fun t : Fin T => t.val < m),
            ∏ h : Fin G.H, (onlinePolicy L adv t τs).prob h (τs t h).1 (τs t h).2 := by
        intro m
        induction m with
        | zero =>
          intro _
          have hemp : Finset.univ.filter (fun t : Fin T => t.val < 0) = ∅ := by ext t; simp
          rw [hemp, Finset.prod_empty]; rfl
        | succ m ih =>
          intro hm
          have hfilt : Finset.univ.filter (fun t : Fin T => t.val < m + 1) =
              insert ⟨m, hm⟩ (Finset.univ.filter (fun t : Fin T => t.val < m)) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          have hnm : (⟨m, hm⟩ : Fin T) ∉ Finset.univ.filter (fun t : Fin T => t.val < m) := by simp
          rw [hfilt, Finset.prod_insert hnm, mul_comm]
          dsimp only [actPrefixProb]
          rw [ih (Nat.le_of_succ_le hm)]
          congr 1
          have hpre1 : runTapePrefix tape acts0 m (Nat.le_of_succ_le hm) =
              seqPrefix (Nat.le_of_succ_le hm) τs := by
            rw [← runTapePrefix_eq_prefix tape acts0 m (Nat.le_of_succ_le hm), hrun]
          have hpre2 : runTapePrefix tape acts0 (m + 1) hm = seqPrefix hm τs := by
            rw [← runTapePrefix_eq_prefix tape acts0 (m + 1) hm, hrun]
          rw [hpre1, hpre2]
          rfl
      have hT := hgen T le_rfl
      have hfull : Finset.univ.filter (fun t : Fin T => t.val < T) = Finset.univ := by ext t; simp
      rw [hfull] at hT
      exact hT
    -- Characterize the pinned slots (e, m) -> Option (next state)
    let pinPred (e : TransSource G) (m : Fin T) (v : G.State ⟨e.1.1.val + 1, e.1.2⟩) : Prop :=
      ∀ t : Fin T, τs t e.1.1 = e.2 →
        visitCount (seqPrefix (le_of_lt t.isLt) τs) (⟨e.1.1, e.2.1⟩, e.2.2) = m.val →
        v = (τs t ⟨e.1.1.val + 1, e.1.2⟩).1
    have hiff_pin : ∀ tape : Tape G T,
        runTape tape acts0 = τs ↔ ∀ e : TransSource G, ∀ m : Fin T, pinPred e m (tape e m) := by
      intro tape
      rw [runTape_eq_iff tape acts0 τs]
      constructor
      · rintro ⟨_, _, htape⟩ e m t hteq hcnt
        have := htape t e.1.1 e.1.2
        rcases e with ⟨⟨k, hk⟩, ⟨u, a⟩⟩
        have h1 : (τs t k).1 = u := congrArg Prod.fst hteq
        have h2 : (τs t k).2 = a := congrArg Prod.snd hteq
        dsimp only at hcnt this
        have hcong : ∀ (u1 u2 : G.State k) (a1 a2 : G.Act), u1 = u2 → a1 = a2 →
            tape ⟨⟨k, hk⟩, (u1, a1)⟩ ⟨visitCount (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u1⟩, a1),
              lt_of_le_of_lt (visitCount_le_len _ _) t.isLt⟩ =
            tape ⟨⟨k, hk⟩, (u2, a2)⟩ ⟨visitCount (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u2⟩, a2),
              lt_of_le_of_lt (visitCount_le_len _ _) t.isLt⟩ := by
          rintro _ _ _ _ rfl rfl; rfl
        have hEq2 := (hcong _ _ _ _ h1 h2).symm.trans this
        have hm_eq : (⟨visitCount (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a),
            lt_of_le_of_lt (visitCount_le_len _ _) t.isLt⟩ : Fin T) = m :=
          Fin.ext hcnt
        rw [← hm_eq]
        exact hEq2
      · intro hpin
        refine ⟨hs0, fun _ _ => rfl, fun t k hk => ?_⟩
        exact hpin ⟨⟨k, hk⟩, ((τs t k).1, (τs t k).2)⟩
          ⟨visitCount (seqPrefix (le_of_lt t.isLt) τs) (⟨k, (τs t k).1⟩, (τs t k).2),
            lt_of_le_of_lt (visitCount_le_len _ _) t.isLt⟩ t rfl rfl
    -- Factor sum over tape into product over (e, m)
    have hsum_tape :
        (∑ tape : Tape G T, if runTape tape acts0 = τs then tapeProb P tape else 0) =
        ∏ e : TransSource G, ∏ m : Fin T,
          ∑ v : G.State ⟨e.1.1.val + 1, e.1.2⟩,
            indProp (pinPred e m v) * P.p e.1.1 e.1.2 e.2.1 e.2.2 v := by
      let curEquiv : Tape G T ≃ ∀ p : TransSource G × Fin T, G.State ⟨p.1.1.1.val + 1, p.1.1.2⟩ :=
        { toFun := fun tape p => tape p.1 p.2
          invFun := fun f e m => f (e, m)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← curEquiv.symm.sum_comp]
      let F : (p : TransSource G × Fin T) → G.State ⟨p.1.1.1.val + 1, p.1.1.2⟩ → ℝ :=
        fun p v => indProp (pinPred p.1 p.2 v) * P.p p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 v
      have hrew_prod :
          (∑ f : ∀ p : TransSource G × Fin T, G.State ⟨p.1.1.1.val + 1, p.1.1.2⟩,
            if runTape (curEquiv.symm f) acts0 = τs then tapeProb P (curEquiv.symm f) else 0) =
          ∑ f : ∀ p : TransSource G × Fin T, G.State ⟨p.1.1.1.val + 1, p.1.1.2⟩,
            ∏ p : TransSource G × Fin T, F p (f p) := by
        apply Finset.sum_congr rfl
        intro f _
        by_cases hrun : runTape (curEquiv.symm f) acts0 = τs
        · rw [if_pos hrun]
          have hall := (hiff_pin (curEquiv.symm f)).mp hrun
          unfold tapeProb
          rw [← Fintype.prod_prod_type']
          apply Finset.prod_congr rfl
          intro p _
          dsimp only [F]
          have hp : pinPred p.1 p.2 (f p) := hall p.1 p.2
          rw [indProp_pos hp, one_mul]
          rfl
        · rw [if_neg hrun]
          have hnot : ¬ ∀ e m, pinPred e m (curEquiv.symm f e m) := fun h =>
            hrun ((hiff_pin (curEquiv.symm f)).mpr h)
          push_neg at hnot
          rcases hnot with ⟨e0, m0, hbad⟩
          symm
          apply Finset.prod_eq_zero (Finset.mem_univ (e0, m0))
          change indProp (pinPred e0 m0 (curEquiv.symm f e0 m0)) * _ = 0
          rw [indProp_neg hbad, zero_mul]
      rw [hrew_prod, ← Fintype.prod_sum F, Fintype.prod_prod_type]
    -- Evaluate each factor (e, m)
    have hfactor : ∀ (e : TransSource G) (m : Fin T),
        (∑ v : G.State ⟨e.1.1.val + 1, e.1.2⟩,
          indProp (pinPred e m v) * P.p e.1.1 e.1.2 e.2.1 e.2.2 v) =
        ∏ t : Fin T,
          if τs t e.1.1 = e.2 ∧
             visitCount (seqPrefix (le_of_lt t.isLt) τs) (⟨e.1.1, e.2.1⟩, e.2.2) = m.val
          then P.p e.1.1 e.1.2 e.2.1 e.2.2 (τs t ⟨e.1.1.val + 1, e.1.2⟩).1
          else 1 := by
      intro e m
      -- At most one episode t can visit e with prior visit count equal to m!
      have huniq : ∀ t1 t2 : Fin T,
          (τs t1 e.1.1 = e.2 ∧
            visitCount (seqPrefix (le_of_lt t1.isLt) τs) (⟨e.1.1, e.2.1⟩, e.2.2) = m.val) →
          (τs t2 e.1.1 = e.2 ∧
            visitCount (seqPrefix (le_of_lt t2.isLt) τs) (⟨e.1.1, e.2.1⟩, e.2.2) = m.val) →
          t1 = t2 := by
        intro t1 t2 ⟨h1e, h1c⟩ ⟨h2e, h2c⟩
        by_contra hne
        have hlt_imp : ∀ a b : Fin T, a.val < b.val → τs a e.1.1 = e.2 →
            visitCount (seqPrefix (le_of_lt a.isLt) τs) (⟨e.1.1, e.2.1⟩, e.2.2) <
            visitCount (seqPrefix (le_of_lt b.isLt) τs) (⟨e.1.1, e.2.1⟩, e.2.2) := by
          intro a b hab hae
          unfold visitCount
          let S1 := Finset.univ.filter (fun s : Fin a.val =>
            seqPrefix (le_of_lt a.isLt) τs s e.1.1 = (e.2.1, e.2.2))
          let S2 := Finset.univ.filter (fun s : Fin b.val =>
            seqPrefix (le_of_lt b.isLt) τs s e.1.1 = (e.2.1, e.2.2))
          let img := S1.image (fun s : Fin a.val => (⟨s.val, lt_trans s.isLt hab⟩ : Fin b.val))
          have hsub : insert (⟨a.val, hab⟩ : Fin b.val) img ⊆ S2 := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hximg
            · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, seqPrefix]
              exact hae
            · rcases Finset.mem_image.mp hximg with ⟨s, hs, rfl⟩
              simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, seqPrefix]
              exact (Finset.mem_filter.mp hs).2
          have hnm : (⟨a.val, hab⟩ : Fin b.val) ∉ img := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨s, _, heq⟩
            have hval : s.val = a.val := congrArg (Fin.val : Fin b.val → ℕ) heq
            omega
          have hcard_img : img.card = S1.card := by
            apply Finset.card_image_of_injective
            intro x y heq
            exact Fin.ext (congrArg (Fin.val : Fin b.val → ℕ) heq)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnm, hcard_img] at hle
          exact hle
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have := hlt_imp t1 t2 hlt h1e; omega
        · have := hlt_imp t2 t1 hgt h2e; omega
      by_cases hex : ∃ t : Fin T, τs t e.1.1 = e.2 ∧
          visitCount (seqPrefix (le_of_lt t.isLt) τs) (⟨e.1.1, e.2.1⟩, e.2.2) = m.val
      · rcases hex with ⟨t0, ht0e, ht0c⟩
        have hpin_iff : ∀ v : G.State ⟨e.1.1.val + 1, e.1.2⟩,
            pinPred e m v ↔ v = (τs t0 ⟨e.1.1.val + 1, e.1.2⟩).1 := by
          intro v
          constructor
          · intro hp; exact hp t0 ht0e ht0c
          · intro hv t hte htc
            have ht_eq := huniq t t0 ⟨hte, htc⟩ ⟨ht0e, ht0c⟩
            subst ht_eq; exact hv
        have hL : (∑ v : G.State ⟨e.1.1.val + 1, e.1.2⟩,
            indProp (pinPred e m v) * P.p e.1.1 e.1.2 e.2.1 e.2.2 v) =
            P.p e.1.1 e.1.2 e.2.1 e.2.2 (τs t0 ⟨e.1.1.val + 1, e.1.2⟩).1 := by
          have hrew : ∀ v, indProp (pinPred e m v) * P.p e.1.1 e.1.2 e.2.1 e.2.2 v =
              if v = (τs t0 ⟨e.1.1.val + 1, e.1.2⟩).1 then P.p e.1.1 e.1.2 e.2.1 e.2.2 v else 0 := by
            intro v; by_cases hv : v = (τs t0 ⟨e.1.1.val + 1, e.1.2⟩).1
            · rw [if_pos hv, indProp_pos ((hpin_iff v).mpr hv), one_mul]
            · rw [if_neg hv, indProp_neg (fun h => hv ((hpin_iff v).mp h)), zero_mul]
          simp_rw [hrew, Finset.sum_ite_eq']
          simp
        have hR : (∏ t : Fin T,
            if τs t e.1.1 = e.2 ∧
               visitCount (seqPrefix (le_of_lt t.isLt) τs) (⟨e.1.1, e.2.1⟩, e.2.2) = m.val
            then P.p e.1.1 e.1.2 e.2.1 e.2.2 (τs t ⟨e.1.1.val + 1, e.1.2⟩).1 else 1) =
            P.p e.1.1 e.1.2 e.2.1 e.2.2 (τs t0 ⟨e.1.1.val + 1, e.1.2⟩).1 := by
          rw [Finset.prod_eq_single t0]
          · rw [if_pos ⟨ht0e, ht0c⟩]
          · intro t _ htne
            rw [if_neg]
            intro hboth
            exact htne (huniq t t0 hboth ⟨ht0e, ht0c⟩)
          · intro h; exact (h (Finset.mem_univ t0)).elim
        rw [hL, hR]
      · have hL : (∑ v : G.State ⟨e.1.1.val + 1, e.1.2⟩,
            indProp (pinPred e m v) * P.p e.1.1 e.1.2 e.2.1 e.2.2 v) = 1 := by
          have hall : ∀ v, pinPred e m v := fun v t hte htc => (hex ⟨t, hte, htc⟩).elim
          have hrew : ∀ v, indProp (pinPred e m v) * P.p e.1.1 e.1.2 e.2.1 e.2.2 v =
              P.p e.1.1 e.1.2 e.2.1 e.2.2 v := by
            intro v; rw [indProp_pos (hall v), one_mul]
          simp_rw [hrew]
          exact P.sum_one e.1.1 e.1.2 e.2.1 e.2.2
        have hR : (∏ t : Fin T,
            if τs t e.1.1 = e.2 ∧
               visitCount (seqPrefix (le_of_lt t.isLt) τs) (⟨e.1.1, e.2.1⟩, e.2.2) = m.val
            then P.p e.1.1 e.1.2 e.2.1 e.2.2 (τs t ⟨e.1.1.val + 1, e.1.2⟩).1 else 1) = 1 := by
          apply Finset.prod_eq_one
          intro t _
          rw [if_neg]
          intro hboth
          exact hex ⟨t, hboth⟩
        rw [hL, hR]
    -- Combine hsum_tape and hfactor and multiply by Cact
    have hL_tot :
        (∑ tape : Tape G T,
          if runTape tape acts0 = τs then tapeProb P tape * actProb L adv tape acts0 else 0) =
        Cact * (∑ tape : Tape G T, if runTape tape acts0 = τs then tapeProb P tape else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro tape _
      by_cases hrun : runTape tape acts0 = τs
      · rw [if_pos hrun, if_pos hrun, hact_const tape hrun, mul_comm]
      · simp [hrun]
    rw [hL_tot, hsum_tape]
    simp_rw [hfactor]
    -- Collapse product over (e, m, t) into product over (t, k)
    have htrans_prod :
        (∏ e : TransSource G, ∏ m : Fin T, ∏ t : Fin T,
          if τs t e.1.1 = e.2 ∧
             visitCount (seqPrefix (le_of_lt t.isLt) τs) (⟨e.1.1, e.2.1⟩, e.2.2) = m.val
          then P.p e.1.1 e.1.2 e.2.1 e.2.2 (τs t ⟨e.1.1.val + 1, e.1.2⟩).1 else 1) =
        ∏ t : Fin T, ∏ k : Fin G.H,
          if hk : k.val + 1 < G.H then
            P.p k hk (τs t k).1 (τs t k).2 (τs t ⟨k.val + 1, hk⟩).1
          else 1 := by
      conv_lhs =>
        arg 2; ext e
        rw [Finset.prod_comm]
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro t _
      have hinner : ∀ e : TransSource G,
          (∏ m : Fin T,
            if τs t e.1.1 = e.2 ∧
               visitCount (seqPrefix (le_of_lt t.isLt) τs) (⟨e.1.1, e.2.1⟩, e.2.2) = m.val
            then P.p e.1.1 e.1.2 e.2.1 e.2.2 (τs t ⟨e.1.1.val + 1, e.1.2⟩).1 else 1) =
          if τs t e.1.1 = e.2 then P.p e.1.1 e.1.2 e.2.1 e.2.2 (τs t ⟨e.1.1.val + 1, e.1.2⟩).1 else 1 := by
        intro e
        by_cases he : τs t e.1.1 = e.2
        · rw [if_pos he]
          let m0 : Fin T := ⟨visitCount (seqPrefix (le_of_lt t.isLt) τs) (⟨e.1.1, e.2.1⟩, e.2.2),
            lt_of_le_of_lt (visitCount_le_len _ _) t.isLt⟩
          rw [Finset.prod_eq_single m0]
          · rw [if_pos ⟨he, rfl⟩]
          · intro m _ hmne
            rw [if_neg]
            intro hboth
            exact hmne (Fin.ext hboth.2.symm)
          · intro h; exact (h (Finset.mem_univ m0)).elim
        · rw [if_neg he]
          apply Finset.prod_eq_one
          intro m _
          rw [if_neg]; exact fun h => he h.1
      simp_rw [hinner, Fintype.prod_sigma]
      have hsig :
          (∏ k : {k : Fin G.H // k.val + 1 < G.H}, ∏ ua : G.State k.1 × G.Act,
            if τs t k.1 = ua then P.p k.1 k.2 ua.1 ua.2 (τs t ⟨k.1.val + 1, k.2⟩).1 else 1) =
          ∏ k : {k : Fin G.H // k.val + 1 < G.H},
            P.p k.1 k.2 (τs t k.1).1 (τs t k.1).2 (τs t ⟨k.1.val + 1, k.2⟩).1 := by
        apply Finset.prod_congr rfl
        intro k _
        rw [Finset.prod_eq_single (τs t k.1)]
        · rw [if_pos rfl]
        · intro ua _ hne; rw [if_neg (Ne.symm hne)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsig]
      symm
      trans (∏ k ∈ Finset.univ.filter (fun k : Fin G.H => k.val + 1 < G.H),
          if hk : k.val + 1 < G.H then
            P.p k hk (τs t k).1 (τs t k).2 (τs t ⟨k.val + 1, hk⟩).1 else 1)
      · rw [Finset.prod_filter]
        apply Finset.prod_congr rfl; intro k _
        by_cases hk : k.val + 1 < G.H <;> simp [hk]
      · rw [Finset.prod_subtype (Finset.univ.filter (fun k : Fin G.H => k.val + 1 < G.H))
          (p := fun k : Fin G.H => k.val + 1 < G.H) (fun k => by simp)]
        apply Finset.prod_congr rfl; intro k _
        rw [dif_pos k.2]
    rw [htrans_prod, onlineProb_eq_prod]
    dsimp only [Cact]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro t _
    unfold trajProb
    rw [if_pos (hs0 t), one_mul]
  · -- When some episode doesn't start at s0, both sides are 0
    have hL0 : (∑ tape : Tape G T,
        if runTape tape acts0 = τs then tapeProb P tape * actProb L adv tape acts0 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro tape _
      rw [if_neg]
      intro hrun
      exact hs0 ((runTape_eq_iff tape acts0 τs).mp hrun).1
    have hR0 : onlineProb L P adv τs = 0 := by
      rw [onlineProb_eq_prod]
      push_neg at hs0
      rcases hs0 with ⟨t0, ht0⟩
      apply Finset.prod_eq_zero (Finset.mem_univ t0)
      unfold trajProb
      rw [if_neg ht0, zero_mul, zero_mul]
    rw [hL0, hR0]

-- Tape empirical count matches trajectory transCount when runTape tape acts = τs
lemma runTape_transCount_eq {G : LayeredSpec} {T : ℕ} (tape : Tape G T) (acts : ActSeq G T)
    (τs : TrajSeq G T) (hrun : runTape tape acts = τs)
    (m : ℕ) (hm : m ≤ T) (e : TransEdge G) :
    let pre := seqPrefix hm τs
    let n := visitCount pre (⟨e.1.1, e.2.1⟩, e.2.2.1)
    (transCount pre e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
        if tape ⟨e.1, (e.2.1, e.2.2.1)⟩ j = e.2.2.2 then (1 : ℝ) else 0 := by
  intro pre n
  have hiff := (runTape_eq_iff tape acts τs).mp hrun
  -- Map each visit s : Fin m with pre s e.1.1 = (e.2.1, e.2.2.1) to its visit index in Fin T
  let Vset : Finset (Fin m) :=
    Finset.univ.filter (fun s : Fin m => pre s e.1.1 = (e.2.1, e.2.2.1))
  let idxOf : Fin m → Fin T := fun s =>
    ⟨visitCount (seqPrefix (lt_of_lt_of_le s.isLt hm).le τs) (⟨e.1.1, e.2.1⟩, e.2.2.1),
      lt_of_le_of_lt (visitCount_le_len _ _) (lt_of_lt_of_le s.isLt hm)⟩
  -- idxOf maps Vset bijectively onto {j : Fin T | j.val < n}
  have hlt_count : ∀ a b : Fin m, a.val < b.val → pre a e.1.1 = (e.2.1, e.2.2.1) →
      (idxOf a).val < (idxOf b).val := by
    intro a b hab hae
    dsimp only [idxOf, visitCount]
    let S1 := Finset.univ.filter (fun s : Fin a.val =>
      seqPrefix (lt_of_lt_of_le a.isLt hm).le τs s e.1.1 = (e.2.1, e.2.2.1))
    let S2 := Finset.univ.filter (fun s : Fin b.val =>
      seqPrefix (lt_of_lt_of_le b.isLt hm).le τs s e.1.1 = (e.2.1, e.2.2.1))
    let img := S1.image (fun s : Fin a.val => (⟨s.val, lt_trans s.isLt hab⟩ : Fin b.val))
    have hsub : insert (⟨a.val, hab⟩ : Fin b.val) img ⊆ S2 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hximg
      · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, seqPrefix]
        exact hae
      · rcases Finset.mem_image.mp hximg with ⟨s, hs, rfl⟩
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, seqPrefix]
        exact (Finset.mem_filter.mp hs).2
    have hnm : (⟨a.val, hab⟩ : Fin b.val) ∉ img := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨s, _, heq⟩
      have hval : s.val = a.val := congrArg (Fin.val : Fin b.val → ℕ) heq
      omega
    have hcard : img.card = S1.card := Finset.card_image_of_injective _ fun x y heq =>
      Fin.ext (congrArg (Fin.val : Fin b.val → ℕ) heq)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnm, hcard] at hle
    exact hle
  have hlt_n : ∀ s ∈ Vset, (idxOf s).val < n := by
    intro s hs
    have hse : pre s e.1.1 = (e.2.1, e.2.2.1) := (Finset.mem_filter.mp hs).2
    dsimp only [idxOf, n, visitCount]
    let S1 := Finset.univ.filter (fun r : Fin s.val =>
      seqPrefix (lt_of_lt_of_le s.isLt hm).le τs r e.1.1 = (e.2.1, e.2.2.1))
    let img := S1.image (fun r : Fin s.val => (⟨r.val, lt_trans r.isLt s.isLt⟩ : Fin m))
    have hsub : insert s img ⊆ Vset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hximg
      · exact hs
      · rcases Finset.mem_image.mp hximg with ⟨r, hr, rfl⟩
        simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and, seqPrefix, pre]
        exact (Finset.mem_filter.mp hr).2
    have hnm : s ∉ img := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨r, _, heq⟩
      have hval : r.val = s.val := congrArg (Fin.val : Fin m → ℕ) heq
      omega
    have hcard : img.card = S1.card := Finset.card_image_of_injective _ fun x y heq =>
      Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnm, hcard] at hle
    exact hle
  have hinj : Set.InjOn idxOf (Vset : Set (Fin m)) := by
    intro s1 hs1 s2 hs2 heq
    by_contra hne
    have h1 := (Finset.mem_filter.mp hs1).2
    have h2 := (Finset.mem_filter.mp hs2).2
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have := hlt_count s1 s2 hlt h1; rw [heq] at this; exact lt_irrefl _ this
    · have := hlt_count s2 s1 hgt h2; rw [heq] at this; exact lt_irrefl _ this
  have hbij_img : Vset.image idxOf = Finset.univ.filter (fun j : Fin T => j.val < n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      rcases Finset.mem_image.mp hj with ⟨s, hs, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt_n s hs
    · rw [Finset.card_image_of_injOn hinj]
      have hnT : n ≤ T := le_trans (visitCount_le_len pre _) hm
      have hcard_rhs : (Finset.univ.filter (fun j : Fin T => j.val < n)).card = n := by
        have hbi : (Finset.univ.filter (fun j : Fin T => j.val < n)) =
            Finset.univ.image (fun i : Fin n => (⟨i.val, lt_of_lt_of_le i.isLt hnT⟩ : Fin T)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hlt; exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
          · rintro ⟨i, rfl⟩; exact i.isLt
        have hinj_i : Function.Injective (fun i : Fin n => (⟨i.val, lt_of_lt_of_le i.isLt hnT⟩ : Fin T)) :=
          fun a b h => Fin.ext (congrArg (Fin.val : Fin T → ℕ) h)
        rw [hbi, Finset.card_image_of_injective _ hinj_i]
        simp
      rw [hcard_rhs]
      exact le_rfl
  rw [← hbij_img, Finset.sum_image hinj]
  have hLHS : (transCount pre e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 : ℝ) =
      ∑ s ∈ Vset, if (pre s ⟨e.1.1.val + 1, e.1.2⟩).1 = e.2.2.2 then (1 : ℝ) else 0 := by
    unfold transCount
    rw [Finset.sum_boole]
    congr 1; congr 1
    ext s
    simp [Vset, Finset.mem_filter]
  rw [hLHS]
  apply Finset.sum_congr rfl
  intro s hs
  have hse : pre s e.1.1 = (e.2.1, e.2.2.1) := (Finset.mem_filter.mp hs).2
  have htape_eq := hiff.2.2 ⟨s.val, lt_of_lt_of_le s.isLt hm⟩ e.1.1 e.1.2
  have h1 : (τs ⟨s.val, lt_of_lt_of_le s.isLt hm⟩ e.1.1).1 = e.2.1 := congrArg Prod.fst hse
  have h2 : (τs ⟨s.val, lt_of_lt_of_le s.isLt hm⟩ e.1.1).2 = e.2.2.1 := congrArg Prod.snd hse
  have hidx_eq : tape ⟨e.1, (e.2.1, e.2.2.1)⟩ (idxOf s) = (pre s ⟨e.1.1.val + 1, e.1.2⟩).1 := by
    dsimp only [idxOf, pre, seqPrefix]
    rcases e with ⟨⟨k, hk⟩, ⟨u, a, v⟩⟩
    dsimp only at h1 h2 htape_eq ⊢
    have hcong : ∀ (u1 u2 : G.State k) (a1 a2 : G.Act), u1 = u2 → a1 = a2 →
        tape ⟨⟨k, hk⟩, (u1, a1)⟩ ⟨visitCount (seqPrefix (lt_of_lt_of_le s.isLt hm).le τs) (⟨k, u1⟩, a1),
          lt_of_le_of_lt (visitCount_le_len _ _) (lt_of_lt_of_le s.isLt hm)⟩ =
        tape ⟨⟨k, hk⟩, (u2, a2)⟩ ⟨visitCount (seqPrefix (lt_of_lt_of_le s.isLt hm).le τs) (⟨k, u2⟩, a2),
          lt_of_le_of_lt (visitCount_le_len _ _) (lt_of_lt_of_le s.isLt hm)⟩ := by
      rintro _ _ _ _ rfl rfl; rfl
    exact (hcong _ _ _ _ h1 h2).symm.trans htape_eq
  rw [hidx_eq]

-- Helper MGF bound on the i.i.d. tape for a single (e, n, l, sgn)
private lemma tape_bernstein_mgf {G : LayeredSpec} {T : ℕ} (P : Kernel G) (e : TransEdge G)
    (n : ℕ) (hnT : n ≤ T) {l sgn : ℝ} (hl0 : 0 ≤ l) (hl3 : l < 3)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    let p := toEdgeVec P.p e
    let src0 : TransSource G := ⟨e.1, (e.2.1, e.2.2.1)⟩
    (∑ tape : Tape G T, tapeProb P tape *
      Real.exp (l * sgn * ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
        if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) - (n : ℝ) * p))) ≤
    Real.exp ((n : ℝ) * p * (l ^ 2 / (2 * (1 - l / 3)))) := by
  intro p src0
  have hp0 : 0 ≤ p := P.nonneg e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2
  have hcard_filt : (Finset.univ.filter (fun j : Fin T => j.val < n)).card = n := by
    have hbi : (Finset.univ.filter (fun j : Fin T => j.val < n)) =
        Finset.univ.image (fun i : Fin n => (⟨i.val, lt_of_lt_of_le i.isLt hnT⟩ : Fin T)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hlt; exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    have hinj_i : Function.Injective (fun i : Fin n => (⟨i.val, lt_of_lt_of_le i.isLt hnT⟩ : Fin T)) :=
      fun a b h => Fin.ext (congrArg (Fin.val : Fin T → ℕ) h)
    rw [hbi, Finset.card_image_of_injective _ hinj_i]
    simp
  let curEquiv : Tape G T ≃ ∀ q : TransSource G × Fin T, G.State ⟨q.1.1.1.val + 1, q.1.1.2⟩ :=
    { toFun := fun tape q => tape q.1 q.2
      invFun := fun f src m => f (src, m)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← curEquiv.symm.sum_comp]
  let Fexp : (q : TransSource G × Fin T) → G.State ⟨q.1.1.1.val + 1, q.1.1.2⟩ → ℝ :=
    fun q v =>
      P.p q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 v *
        if hq : q.1 = src0 ∧ q.2.val < n then
          Real.exp (l * sgn * ((if (cast (by rw [hq.1]) v : G.State ⟨e.1.1.val + 1, e.1.2⟩) = e.2.2.2 then 1 else 0) - p))
        else 1
  have hfactor_exp : ∀ f : ∀ q : TransSource G × Fin T, G.State ⟨q.1.1.1.val + 1, q.1.1.2⟩,
      tapeProb P (curEquiv.symm f) *
        Real.exp (l * sgn * ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
          if f (src0, j) = e.2.2.2 then (1 : ℝ) else 0) - (n : ℝ) * p)) =
      ∏ q : TransSource G × Fin T, Fexp q (f q) := by
    intro f
    unfold tapeProb
    dsimp only [Fexp]
    rw [← Fintype.prod_prod_type', Finset.prod_mul_distrib]
    congr 1
    have hsum_diff :
        l * sgn * ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
          if f (src0, j) = e.2.2.2 then (1 : ℝ) else 0) - (n : ℝ) * p) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
          l * sgn * ((if f (src0, j) = e.2.2.2 then (1 : ℝ) else 0) - p) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hcard_filt, nsmul_eq_mul]
    rw [hsum_diff, Real.exp_sum]
    symm
    rw [Fintype.prod_prod_type]
    rw [Finset.prod_eq_single src0]
    · rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hlt : j.val < n
      · rw [if_pos hlt, dif_pos ⟨rfl, hlt⟩]; rfl
      · rw [if_neg hlt, dif_neg (fun h => hlt h.2)]
    · intro src _ hne
      apply Finset.prod_eq_one
      intro j _
      rw [dif_neg (fun h => hne h.1)]
    · intro h; exact (h (Finset.mem_univ src0)).elim
  have hsum_eq :
      (∑ f : ∀ q : TransSource G × Fin T, G.State ⟨q.1.1.1.val + 1, q.1.1.2⟩,
        tapeProb P (curEquiv.symm f) *
          Real.exp (l * sgn * ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
            if (curEquiv.symm f) src0 j = e.2.2.2 then (1 : ℝ) else 0) - (n : ℝ) * p))) =
      ∑ f : ∀ q : TransSource G × Fin T, G.State ⟨q.1.1.1.val + 1, q.1.1.2⟩,
        ∏ q : TransSource G × Fin T, Fexp q (f q) :=
    Finset.sum_congr rfl fun f _ => hfactor_exp f
  rw [hsum_eq, ← Fintype.prod_sum Fexp, Fintype.prod_prod_type]
  rw [Finset.prod_eq_single src0]
  · have hprod_n :
        (∏ j : Fin T, ∑ v : G.State ⟨src0.1.1.val + 1, src0.1.2⟩, Fexp (src0, j) v) =
        ∏ _j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
          (p * Real.exp (l * sgn * (1 - p)) + (1 - p) * Real.exp (l * sgn * (-p))) := by
      symm
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hlt : j.val < n
      · rw [if_pos hlt]
        symm
        have hcast : ∀ v : G.State ⟨src0.1.1.val + 1, src0.1.2⟩,
            Fexp (src0, j) v =
            if v = e.2.2.2 then P.p e.1.1 e.1.2 e.2.1 e.2.2.1 v * Real.exp (l * sgn * (1 - p))
            else P.p e.1.1 e.1.2 e.2.1 e.2.2.1 v * Real.exp (l * sgn * (-p)) := by
          intro v
          dsimp only [Fexp]
          rw [dif_pos ⟨rfl, hlt⟩]
          change P.p e.1.1 e.1.2 e.2.1 e.2.2.1 v *
            Real.exp (l * sgn * ((if v = e.2.2.2 then 1 else 0) - p)) = _
          by_cases hv : v = e.2.2.2 <;> simp [hv]
        rw [Finset.sum_congr rfl fun v _ => hcast v]
        rw [Finset.sum_ite, Finset.sum_filter, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hcompl : (∑ v ∈ Finset.univ.filter (fun v : G.State ⟨e.1.1.val + 1, e.1.2⟩ => v ≠ e.2.2.2),
            P.p e.1.1 e.1.2 e.2.1 e.2.2.1 v * Real.exp (l * sgn * (-p))) =
            (1 - p) * Real.exp (l * sgn * (-p)) := by
          rw [← Finset.sum_mul]
          congr 1
          have htot := P.sum_one e.1.1 e.1.2 e.2.1 e.2.2.1
          have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun v : G.State ⟨e.1.1.val + 1, e.1.2⟩ => v = e.2.2.2)
            (fun v => P.p e.1.1 e.1.2 e.2.1 e.2.2.1 v)
          have hsing : (∑ v ∈ Finset.univ.filter (fun v : G.State ⟨e.1.1.val + 1, e.1.2⟩ => v = e.2.2.2),
              P.p e.1.1 e.1.2 e.2.1 e.2.2.1 v) = p := by
            rw [Finset.sum_filter, Finset.sum_ite_eq']; simp [p, toEdgeVec]
          linarith
        rw [hcompl]
        rfl
      · rw [if_neg hlt]
        symm
        have h1 : ∀ v : G.State ⟨src0.1.1.val + 1, src0.1.2⟩,
            Fexp (src0, j) v = P.p src0.1.1 src0.1.2 src0.2.1 src0.2.2 v := by
          intro v; dsimp only [Fexp]; rw [dif_neg (fun h => hlt h.2), mul_one]
        rw [Finset.sum_congr rfl fun v _ => h1 v]
        exact P.sum_one src0.1.1 src0.1.2 src0.2.1 src0.2.2
    rw [hprod_n]
    have hstep_le : p * Real.exp (l * sgn * (1 - p)) + (1 - p) * Real.exp (l * sgn * (-p)) ≤
        Real.exp (p * (l ^ 2 / (2 * (1 - l / 3)))) := by
      rcases hsgn with rfl | rfl
      · have h1 := bernoulli_mgf_upper hp0 hl0 hl3
        convert h1 using 2 <;> ring_nf
      · have h1 := bernoulli_mgf_lower hp0 hl0 hl3
        convert h1 using 2 <;> ring_nf
    have hnn : 0 ≤ p * Real.exp (l * sgn * (1 - p)) + (1 - p) * Real.exp (l * sgn * (-p)) := by
      have hp1 : p ≤ 1 := P.le_one e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2
      have : 0 ≤ 1 - p := by linarith
      positivity
    calc
      (∏ _j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
          (p * Real.exp (l * sgn * (1 - p)) + (1 - p) * Real.exp (l * sgn * (-p))))
          ≤ ∏ _j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
              Real.exp (p * (l ^ 2 / (2 * (1 - l / 3)))) :=
        Finset.prod_le_prod (fun _ _ => hnn) (fun _ _ => hstep_le)
      _ = (Real.exp (p * (l ^ 2 / (2 * (1 - l / 3))))) ^ n := by
        rw [Finset.prod_const, hcard_filt]
      _ = Real.exp ((n : ℝ) * p * (l ^ 2 / (2 * (1 - l / 3)))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
  · intro src _ hne
    apply Finset.prod_eq_one
    intro j _
    have h1 : ∀ v : G.State ⟨src.1.1.val + 1, src.1.2⟩,
        Fexp (src, j) v = P.p src.1.1 src.1.2 src.2.1 src.2.2 v := by
      intro v; dsimp only [Fexp]; rw [dif_neg (fun h => hne h.1), mul_one]
    rw [Finset.sum_congr rfl fun v _ => h1 v]
    exact P.sum_one src.1.1 src.1.2 src.2.1 src.2.2
  · intro h; exact (h (Finset.mem_univ src0)).elim

-- Finite Bernstein bound on the i.i.d. tape for a single (e, n)
lemma tape_bernstein_single {G : LayeredSpec} {T : ℕ} (P : Kernel G) (e : TransEdge G)
    (n : ℕ) (hn1 : 1 ≤ n) (hnT : n ≤ T) (ι : ℝ) (hι : 0 < ι) :
    let p := toEdgeVec P.p e
    let eps := Real.sqrt (2 * p * ι / (n : ℝ)) + (2 / 3) * ι / (n : ℝ)
    (∑ tape : Tape G T,
      if eps < |(∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
          if tape ⟨e.1, (e.2.1, e.2.2.1)⟩ j = e.2.2.2 then (1 : ℝ) else 0) / (n : ℝ) - p|
      then tapeProb P tape else 0) ≤ 2 * Real.exp (-ι) := by
  intro p eps
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hp0 : 0 ≤ p := P.nonneg e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2
  have heps_pos : 0 < eps := by
    dsimp only [eps]
    have : 0 < (2 / 3) * ι / (n : ℝ) := by positivity
    linarith [Real.sqrt_nonneg (2 * p * ι / (n : ℝ))]
  -- Case p = 0: any tape with tape(e, j) = v has tapeProb = 0!
  rcases eq_or_lt_of_le hp0 with hp_zero | hp_pos
  · have hsum0 :
        (∑ tape : Tape G T,
          if eps < |(∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
              if tape ⟨e.1, (e.2.1, e.2.2.1)⟩ j = e.2.2.2 then (1 : ℝ) else 0) / (n : ℝ) - p|
          then tapeProb P tape else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro tape _
      by_cases hgt : eps < |(∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
          if tape ⟨e.1, (e.2.1, e.2.2.1)⟩ j = e.2.2.2 then (1 : ℝ) else 0) / (n : ℝ) - p|
      · rw [if_pos hgt]
        -- Must exist some j < n with tape ⟨e.1, (e.2.1, e.2.2.1)⟩ j = e.2.2.2
        have hex : ∃ j : Fin T, tape ⟨e.1, (e.2.1, e.2.2.1)⟩ j = e.2.2.2 := by
          by_contra hall
          push_neg at hall
          have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
              if tape ⟨e.1, (e.2.1, e.2.2.1)⟩ j = e.2.2.2 then (1 : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j _; rw [if_neg (hall j)]
          rw [h0, zero_div, ← hp_zero, sub_self, abs_zero] at hgt
          linarith
        rcases hex with ⟨j0, hj0⟩
        unfold tapeProb
        apply Finset.prod_eq_zero (Finset.mem_univ (⟨e.1, (e.2.1, e.2.2.1)⟩ : TransSource G))
        apply Finset.prod_eq_zero (Finset.mem_univ j0)
        rw [hj0]
        exact hp_zero.symm
      · rw [if_neg hgt]
    rw [hsum0]
    positivity
  · -- Case p > 0: set l = eps / (p + eps / 3) ∈ (0, 3) and apply exponential Markov to both tails
    let l : ℝ := eps / (p + eps / 3)
    have hden_pos : 0 < p + eps / 3 := by linarith
    have hl0 : 0 ≤ l := div_nonneg (le_of_lt heps_pos) (le_of_lt hden_pos)
    have hl3 : l < 3 := by
      rw [div_lt_iff₀ hden_pos]
      linarith
    have h1l3 : 1 - l / 3 = p / (p + eps / 3) := by
      dsimp only [l]; field_simp [ne_of_gt hden_pos]; ring
    have hexp_bound : -(l * (n : ℝ) * eps) + (n : ℝ) * p * (l ^ 2 / (2 * (1 - l / 3))) ≤ -ι := by
      have hEq : -(l * (n : ℝ) * eps) + (n : ℝ) * p * (l ^ 2 / (2 * (1 - l / 3))) =
          -((n : ℝ) * eps ^ 2 / (2 * p + (2 / 3) * eps)) := by
        rw [h1l3]
        dsimp only [l]
        have h2p : 2 * p + 2 / 3 * eps ≠ 0 := by linarith
        field_simp [ne_of_gt hden_pos, ne_of_gt hp_pos, h2p]
        ring
      rw [hEq, neg_le_neg_iff, le_div_iff₀ (by linarith : 0 < 2 * p + (2 / 3) * eps)]
      have hsq : eps ^ 2 - (2 / 3) * (ι / (n : ℝ)) * eps ≥ 2 * p * ι / (n : ℝ) := by
        have hfact : eps - (2 / 3) * (ι / (n : ℝ)) = Real.sqrt (2 * p * ι / (n : ℝ)) := by
          dsimp only [eps]; ring
        have hge : Real.sqrt (2 * p * ι / (n : ℝ)) ≤ eps := by
          dsimp only [eps]
          have : 0 ≤ (2 / 3) * ι / (n : ℝ) := by positivity
          linarith
        have hmul : (Real.sqrt (2 * p * ι / (n : ℝ))) ^ 2 ≤
            eps * (eps - (2 / 3) * (ι / (n : ℝ))) := by
          rw [hfact, sq]
          exact mul_le_mul_of_nonneg_right hge (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (by positivity)] at hmul
        linarith
      have hmul_n := mul_le_mul_of_nonneg_left hsq (le_of_lt hnr)
      have hR : (n : ℝ) * (2 * p * ι / (n : ℝ)) = 2 * p * ι := by field_simp [ne_of_gt hnr]
      have hL : (n : ℝ) * (eps ^ 2 - (2 / 3) * (ι / (n : ℝ)) * eps) =
          (n : ℝ) * eps ^ 2 - (2 / 3) * ι * eps := by
        field_simp [ne_of_gt hnr]
      linarith
    -- Apply MGF bound + Markov inequality for each sign
    let src0 : TransSource G := ⟨e.1, (e.2.1, e.2.2.1)⟩
    have htail : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        (∑ tape : Tape G T,
          if eps < sgn * ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
              if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) / (n : ℝ) - p)
          then tapeProb P tape else 0) ≤ Real.exp (-ι) := by
      intro sgn hsgn
      calc
        (∑ tape : Tape G T,
          if eps < sgn * ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
              if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) / (n : ℝ) - p)
          then tapeProb P tape else 0)
            ≤ ∑ tape : Tape G T,
                tapeProb P tape *
                  Real.exp (-(l * (n : ℝ) * eps) + l * sgn *
                    ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
                      if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) - (n : ℝ) * p)) := by
          apply Finset.sum_le_sum
          intro tape _
          by_cases hgt : eps < sgn * ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
              if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) / (n : ℝ) - p)
          · rw [if_pos hgt]
            have harg : 0 ≤ -(l * (n : ℝ) * eps) + l * sgn *
                ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
                  if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) - (n : ℝ) * p) := by
              have hmul := mul_lt_mul_of_pos_left hgt hnr
              have hEq : (n : ℝ) * (sgn * ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
                  if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) / (n : ℝ) - p)) =
                  sgn * ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
                  if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) - (n : ℝ) * p) := by
                field_simp [ne_of_gt hnr]
              rw [hEq] at hmul
              have hmul2 := mul_le_mul_of_nonneg_left (le_of_lt hmul) hl0
              linarith
            have h1le : 1 ≤ Real.exp (-(l * (n : ℝ) * eps) + l * sgn *
                ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
                  if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) - (n : ℝ) * p)) :=
              Real.one_le_exp harg
            nlinarith [tapeProb_nonneg P tape]
          · rw [if_neg hgt]
            exact mul_nonneg (tapeProb_nonneg P tape) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-(l * (n : ℝ) * eps)) *
            (∑ tape : Tape G T, tapeProb P tape *
              Real.exp (l * sgn * ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
                if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) - (n : ℝ) * p))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro tape _
          rw [Real.exp_add]; ring
        _ ≤ Real.exp (-(l * (n : ℝ) * eps)) * Real.exp ((n : ℝ) * p * (l ^ 2 / (2 * (1 - l / 3)))) :=
          mul_le_mul_of_nonneg_left (tape_bernstein_mgf P e n hnT hl0 hl3 hsgn)
            (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-(l * (n : ℝ) * eps) + (n : ℝ) * p * (l ^ 2 / (2 * (1 - l / 3)))) :=
          (Real.exp_add _ _).symm
        _ ≤ Real.exp (-ι) := Real.exp_le_exp.mpr hexp_bound
    have htwo :
        (∑ tape : Tape G T,
          if eps < |(∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
              if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) / (n : ℝ) - p|
          then tapeProb P tape else 0) ≤
        (∑ tape : Tape G T,
          if eps < 1 * ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
              if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) / (n : ℝ) - p)
          then tapeProb P tape else 0) +
        (∑ tape : Tape G T,
          if eps < (-1) * ((∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
              if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) / (n : ℝ) - p)
          then tapeProb P tape else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro tape _
      have hnn := tapeProb_nonneg P tape
      by_cases hgt : eps < |(∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < n),
          if tape src0 j = e.2.2.2 then (1 : ℝ) else 0) / (n : ℝ) - p|
      · rw [if_pos hgt]
        rcases lt_abs.mp hgt with hpos | hneg
        · split_ifs <;> linarith
        · split_ifs <;> linarith
      · rw [if_neg hgt]
        split_ifs <;> linarith
    linarith [htail 1 (Or.inl rfl), htail (-1) (Or.inr rfl)]

-- Lemma 2(2): Probability of failure of E_T is at most 1 / T^10
lemma goodEvent_fail_prob {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T) :
    (∑ τs : TrajSeq G T,
      onlineProb L P adv τs * indProp (¬ goodEventAll G T P τs)) ≤ 1 / (T : ℝ) ^ 10 := by
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hiota8 : 8 < iotaParam G T := hlog.2.1
  have hiota_pos : 0 < iotaParam G T := by linarith
  -- Define tape-level bad event
  let tapeBadAt (e : TransEdge G) (n : Fin T) (tape : Tape G T) : Prop :=
    let p := toEdgeVec P.p e
    let nn : ℕ := n.val + 1
    let eps := Real.sqrt (2 * p * iotaParam G T / (nn : ℝ)) + (2 / 3) * iotaParam G T / (nn : ℝ)
    eps < |(∑ j ∈ Finset.univ.filter (fun j : Fin T => j.val < nn),
      if tape ⟨e.1, (e.2.1, e.2.2.1)⟩ j = e.2.2.2 then (1 : ℝ) else 0) / (nn : ℝ) - p|
  let tapeBad (tape : Tape G T) : Prop := ∃ e : TransEdge G, ∃ n : Fin T, tapeBadAt e n tape
  -- Show ¬ goodEventAll → tapeBad whenever runTape tape acts = τs
  have hbad_imp : ∀ tape acts τs, runTape tape acts = τs →
      ¬ goodEventAll G T P τs → tapeBad tape := by
    intro tape acts τs hrun hnot
    have hex_m : ∀ (m : ℕ) (hm : m ≤ T),
        ¬ goodEventPrefix G T P m (seqPrefix hm τs) →
        ∃ (r : ℕ) (hr : r ≤ T), ¬ rawGoodAt G T P (seqPrefix hr τs) := by
      intro m
      induction m with
      | zero => intro _ h; exact (h trivial).elim
      | succ m ih =>
        intro hm h
        unfold goodEventPrefix at h
        rw [not_and_or] at h
        rcases h with h1 | h2
        · exact ih (Nat.le_of_succ_le hm) h1
        · exact ⟨m + 1, hm, h2⟩
    rcases hex_m (T - 1) (Nat.sub_le T 1) hnot with ⟨r, hr, hnot_raw⟩
    unfold rawGoodAt at hnot_raw
    simp only [not_forall, not_le] at hnot_raw
    rcases hnot_raw with ⟨e, hn_pos, hgt⟩
    set n := visitCount (seqPrefix hr τs) (⟨e.1.1, e.2.1⟩, e.2.2.1)
    have hn_le : n ≤ T := le_trans (visitCount_le_len _ _) hr
    refine ⟨e, ⟨n - 1, by omega⟩, ?_⟩
    have hnn : (n - 1 : ℕ) + 1 = n := by omega
    dsimp only [tapeBadAt]
    rw [hnn]
    have hcnt := runTape_transCount_eq tape acts τs hrun r hr e
    have hemp : empKernel (seqPrefix hr τs) e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 =
        (transCount (seqPrefix hr τs) e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2 : ℝ) / (n : ℝ) := by
      dsimp only [empKernel]
      rw [if_pos hn_pos]
    rw [hemp, hcnt] at hgt
    exact hgt
  -- Rewrite LHS via Magical Identity 1, bound by tapeBad, eliminate actProb via Magical Identity 2
  have h1 :
      (∑ τs : TrajSeq G T,
        onlineProb L P adv τs * indProp (¬ goodEventAll G T P τs)) ≤
      ∑ tape : Tape G T,
        tapeProb P tape * indProp (tapeBad tape) := by
    have hrew : ∀ τs : TrajSeq G T,
        onlineProb L P adv τs * indProp (¬ goodEventAll G T P τs) =
        ∑ tape : Tape G T, ∑ acts : ActSeq G T,
          (if runTape tape acts = τs then tapeProb P tape * actProb L adv tape acts else 0) *
            indProp (¬ goodEventAll G T P τs) := by
      intro τs
      rw [← sum_tape_act_eq_onlineProb L P adv τs, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro tape _
      rw [Finset.sum_mul]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext tape; rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro tape _
    have hcollapse : ∀ acts : ActSeq G T,
        (∑ τs : TrajSeq G T,
          (if runTape tape acts = τs then tapeProb P tape * actProb L adv tape acts else 0) *
            indProp (¬ goodEventAll G T P τs)) =
        tapeProb P tape * actProb L adv tape acts *
          indProp (¬ goodEventAll G T P (runTape tape acts)) := by
      intro acts
      rw [Finset.sum_eq_single (runTape tape acts)]
      · rw [if_pos rfl]
      · intro τs _ hne; rw [if_neg (Ne.symm hne), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hcollapse]
    calc
      (∑ acts : ActSeq G T,
        tapeProb P tape * actProb L adv tape acts *
          indProp (¬ goodEventAll G T P (runTape tape acts)))
          ≤ ∑ acts : ActSeq G T,
              tapeProb P tape * actProb L adv tape acts * indProp (tapeBad tape) := by
        apply Finset.sum_le_sum; intro acts _
        apply mul_le_mul_of_nonneg_left
          (indProp_mono (hbad_imp tape acts (runTape tape acts) rfl))
          (mul_nonneg (tapeProb_nonneg P tape) (actProb_nonneg L adv tape acts))
      _ = tapeProb P tape * (∑ acts : ActSeq G T, actProb L adv tape acts) *
            indProp (tapeBad tape) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = tapeProb P tape * indProp (tapeBad tape) := by
        rw [sum_actProb_eq_one L adv tape, mul_one]
  -- Union bound over (e, n)
  have h2 :
      (∑ tape : Tape G T, tapeProb P tape * indProp (tapeBad tape)) ≤
      ∑ e : TransEdge G, ∑ n : Fin T,
        ∑ tape : Tape G T,
          if tapeBadAt e n tape then tapeProb P tape else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => arg 2; ext n; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro tape _
    by_cases htb : tapeBad tape
    · rw [indProp_pos htb, mul_one]
      rcases htb with ⟨e0, n0, hbad0⟩
      have hge1 :
          (if tapeBadAt e0 n0 tape then tapeProb P tape else 0) ≤
          ∑ e : TransEdge G, if tapeBadAt e n0 tape then tapeProb P tape else 0 :=
        Finset.single_le_sum
          (f := fun e : TransEdge G => if tapeBadAt e n0 tape then tapeProb P tape else 0)
          (fun e _ => by by_cases h : tapeBadAt e n0 tape <;> simp [h, tapeProb_nonneg P tape])
          (Finset.mem_univ e0)
      have hge2 :
          (∑ e : TransEdge G, if tapeBadAt e n0 tape then tapeProb P tape else 0) ≤
          ∑ n : Fin T, ∑ e : TransEdge G, if tapeBadAt e n tape then tapeProb P tape else 0 :=
        Finset.single_le_sum
          (f := fun n : Fin T => ∑ e : TransEdge G, if tapeBadAt e n tape then tapeProb P tape else 0)
          (fun n _ => Finset.sum_nonneg fun e _ => by
            by_cases h : tapeBadAt e n tape <;> simp [h, tapeProb_nonneg P tape])
          (Finset.mem_univ n0)
      rw [if_pos hbad0] at hge1
      linarith
    · rw [indProp_neg htb, mul_zero]
      exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun e _ => by
        by_cases h : tapeBadAt e n tape <;> simp [h, tapeProb_nonneg P tape]
  -- Count TransEdge G <= S^2 * A
  have hcard_edge : (Fintype.card (TransEdge G) : ℝ) ≤
      (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) := by
    have hEq : (Fintype.card (TransEdge G) : ℝ) =
        ∑ k : Fin G.H, if hk : k.val + 1 < G.H then
          (layerCard G k : ℝ) * (numActions G : ℝ) * (layerCard G ⟨k.val + 1, hk⟩ : ℝ)
        else 0 := by
      rw [Fintype.card_sigma, Nat.cast_sum]
      symm
      trans (∑ k ∈ Finset.univ.filter (fun k : Fin G.H => k.val + 1 < G.H),
          if hk : k.val + 1 < G.H then
            (layerCard G k : ℝ) * (numActions G : ℝ) * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) else 0)
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro k _
        by_cases hk : k.val + 1 < G.H <;> simp [hk]
      · rw [Finset.sum_subtype (Finset.univ.filter (fun k : Fin G.H => k.val + 1 < G.H))
          (p := fun k : Fin G.H => k.val + 1 < G.H) (fun k => by simp)]
        apply Finset.sum_congr rfl
        intro k _
        rw [dif_pos k.2, Fintype.card_prod, Fintype.card_prod]
        simp only [layerCard, numActions, Nat.cast_mul]
        ring
    rw [hEq]
    have hfactorA :
        (∑ k : Fin G.H, if hk : k.val + 1 < G.H then
          (layerCard G k : ℝ) * (numActions G : ℝ) * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) else 0) =
        (numActions G : ℝ) *
        (∑ k : Fin G.H, if hk : k.val + 1 < G.H then
          (layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      split_ifs <;> ring
    rw [hfactorA]
    have hadj := sum_adj_mul_le (fun k : Fin G.H => (layerCard G k : ℝ)) (fun k => by positivity)
    have hSsum : (∑ k : Fin G.H, (layerCard G k : ℝ)) = (totalStates G : ℝ) := by
      rw [totalStates_eq_sum, Nat.cast_sum]
    rw [hSsum] at hadj
    have hAnn : (0 : ℝ) ≤ numActions G := by positivity
    nlinarith [sq_nonneg (totalStates G : ℝ)]
  -- Finish union bound
  have h3 :
      (∑ e : TransEdge G, ∑ n : Fin T,
        ∑ tape : Tape G T, if tapeBadAt e n tape then tapeProb P tape else 0) ≤
      (Fintype.card (TransEdge G) : ℝ) * (T : ℝ) * (2 * Real.exp (-iotaParam G T)) := by
    calc
      (∑ e : TransEdge G, ∑ n : Fin T,
        ∑ tape : Tape G T, if tapeBadAt e n tape then tapeProb P tape else 0)
          ≤ ∑ _e : TransEdge G, ∑ _n : Fin T, (2 * Real.exp (-iotaParam G T)) := by
        apply Finset.sum_le_sum; intro e _
        apply Finset.sum_le_sum; intro n _
        exact tape_bernstein_single P e (n.val + 1) (Nat.succ_le_succ (Nat.zero_le _))
          n.isLt (iotaParam G T) hiota_pos
      _ = (Fintype.card (TransEdge G) : ℝ) * (T : ℝ) * (2 * Real.exp (-iotaParam G T)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hexp_eval : Real.exp (-iotaParam G T) =
      1 / (2 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (T : ℝ) ^ 11) := by
    unfold iotaParam
    have hpos : 0 < 2 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (T : ℝ) ^ 11 := by
      have hS : (0 : ℝ) < totalStates G := by exact_mod_cast one_le_totalStates G
      have hA : (0 : ℝ) < numActions G := by exact_mod_cast one_le_numActions G
      have hTr : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
      positivity
    rw [Real.exp_neg, Real.exp_log hpos, one_div]
  have h4 :
      (Fintype.card (TransEdge G) : ℝ) * (T : ℝ) * (2 * Real.exp (-iotaParam G T)) ≤
      1 / (T : ℝ) ^ 10 := by
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hSpos : (0 : ℝ) < totalStates G := by exact_mod_cast one_le_totalStates G
    have hApos : (0 : ℝ) < numActions G := by exact_mod_cast one_le_numActions G
    have hle1 : (Fintype.card (TransEdge G) : ℝ) * (T : ℝ) * (2 * Real.exp (-iotaParam G T)) ≤
        ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) * (T : ℝ) * (2 * Real.exp (-iotaParam G T)) := by
      have hnn : 0 ≤ (T : ℝ) * (2 * Real.exp (-iotaParam G T)) := by positivity
      nlinarith
    have hEq2 : ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) * (T : ℝ) *
        (2 * Real.exp (-iotaParam G T)) = 1 / (T : ℝ) ^ 10 := by
      rw [hexp_eval]
      field_simp [ne_of_gt hSpos, ne_of_gt hApos, ne_of_gt hTpos]
    linarith
  linarith

-- ============================================================================
-- Lemma 3: Pathwise Kaczmarz / Projected-OGD Bound
-- ============================================================================

private lemma clamp_nonexpansive {a b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (max 0 (min 1 a) - b) ^ 2 ≤ (a - b) ^ 2 := by
  have h1 : |max 0 (min 1 a) - b| ≤ |a - b| := by
    rcases le_total a 0 with ha0 | ha0
    · have hmin : min 1 a = a := min_eq_right (by linarith)
      rw [hmin, max_eq_left ha0, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rcases le_total a 1 with ha1 | ha1
      · rw [min_eq_right ha1, max_eq_right ha0]
      · rw [min_eq_left ha1, max_eq_right zero_le_one, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]
        linarith
  have hsq := sq_le_sq.mpr h1
  simpa [sq_abs] using hsq

lemma kaczmarz_pathwise_bound {G : LayeredSpec} {T : ℕ}
    (ℓ : Fin T → Loss G) (hℓ : ∀ t x, 0 ≤ ℓ t x ∧ ℓ t x ≤ 1)
    (τs : TrajSeq G T)
    (m : ∀ k : ℕ, k ≤ T → SA G → ℝ)
    (hm0 : ∀ x, m 0 (Nat.zero_le T) x = 1 / 2)
    (hm_step : ∀ (t : Fin T),
      let dL := episodeLoss (τs t) (ℓ t) - innerSA (trajIndicator (τs t)) (m t.val (le_of_lt t.isLt))
      m (t.val + 1) t.isLt = kaczmarzUpdate G (m t.val (le_of_lt t.isLt)) (τs t) dL) :
    (∑ t : Fin T, (episodeLoss (τs t) (ℓ t) - innerSA (trajIndicator (τs t)) (m t.val (le_of_lt t.isLt))) ^ 2) ≤
      (1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) +
      2 * (G.H : ℝ) * ∑ t : Fin T,
        if h : t.val + 1 < T then ∑ x : SA G, |ℓ ⟨t.val + 1, h⟩ x - ℓ t x| else 0 := by
  have hHpos : (0 : ℝ) < G.H := by exact_mod_cast G.hH
  -- One-step Kaczmarz contraction
  have hstep : ∀ t : Fin T,
      let mt := m t.val (le_of_lt t.isLt)
      let mt1 := m (t.val + 1) t.isLt
      let dL := episodeLoss (τs t) (ℓ t) - innerSA (trajIndicator (τs t)) mt
      (1 / (G.H : ℝ)) * dL ^ 2 ≤
        (∑ x : SA G, (mt x - ℓ t x) ^ 2) - (∑ x : SA G, (mt1 x - ℓ t x) ^ 2) := by
    intro t mt mt1 dL
    have hnonexp : (∑ x : SA G, (mt1 x - ℓ t x) ^ 2) ≤
        ∑ x : SA G, ((mt x - ℓ t x) + (dL / (G.H : ℝ)) * trajIndicator (τs t) x) ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      have hupd : mt1 x = max 0 (min 1 (mt x + (dL / (G.H : ℝ)) * trajIndicator (τs t) x)) := by
        dsimp only [mt1]
        rw [hm_step t]
        rfl
      rw [hupd]
      have hrew : mt x + (dL / (G.H : ℝ)) * trajIndicator (τs t) x - ℓ t x =
          (mt x - ℓ t x) + (dL / (G.H : ℝ)) * trajIndicator (τs t) x := by ring
      rw [← hrew]
      exact clamp_nonexpansive (hℓ t x).1 (hℓ t x).2
    have hexp :
        (∑ x : SA G, ((mt x - ℓ t x) + (dL / (G.H : ℝ)) * trajIndicator (τs t) x) ^ 2) =
        (∑ x : SA G, (mt x - ℓ t x) ^ 2) - (1 / (G.H : ℝ)) * dL ^ 2 := by
      have h1 :
          (∑ x : SA G, ((mt x - ℓ t x) + (dL / (G.H : ℝ)) * trajIndicator (τs t) x) ^ 2) =
          (∑ x : SA G, (mt x - ℓ t x) ^ 2) +
          (2 * (dL / (G.H : ℝ))) * (∑ x : SA G, trajIndicator (τs t) x * (mt x - ℓ t x)) +
          (dL / (G.H : ℝ)) ^ 2 * (∑ x : SA G, trajIndicator (τs t) x ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      have hinner : (∑ x : SA G, trajIndicator (τs t) x * (mt x - ℓ t x)) = -dL := by
        dsimp only [dL]
        rw [episodeLoss_eq_innerSA]
        unfold innerSA
        rw [← Finset.sum_sub_distrib]
        have : ∀ x : SA G, trajIndicator (τs t) x * (mt x - ℓ t x) =
            -(trajIndicator (τs t) x * ℓ t x - trajIndicator (τs t) x * mt x) := fun x => by ring
        simp_rw [this, Finset.sum_neg_distrib]
      rw [h1, hinner, sum_trajIndicator_sq_eq_H]
      field_simp [ne_of_gt hHpos]
      ring
    linarith
  -- Sum over t and telescope
  by_cases hT0 : T = 0
  · subst hT0; simp; positivity
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
    have htele :
        (∑ t : Fin T,
          ((∑ x : SA G, (m t.val (le_of_lt t.isLt) x - ℓ t x) ^ 2) -
           (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ t x) ^ 2))) =
        (∑ x : SA G, (m 0 (Nat.zero_le T) x - ℓ ⟨0, hTpos⟩ x) ^ 2) -
        (∑ x : SA G, (m T le_rfl x - ℓ ⟨T - 1, by omega⟩ x) ^ 2) +
        ∑ t : Fin T, if h : t.val + 1 < T then
          (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ ⟨t.val + 1, h⟩ x) ^ 2) -
          (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ t x) ^ 2)
        else 0 := by
      have hgen : ∀ (k : ℕ) (hk : 1 ≤ k) (hkT : k ≤ T),
          (∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < k),
            ((∑ x : SA G, (m t.val (le_of_lt t.isLt) x - ℓ t x) ^ 2) -
             (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ t x) ^ 2))) =
          (∑ x : SA G, (m 0 (Nat.zero_le T) x - ℓ ⟨0, hTpos⟩ x) ^ 2) -
          (∑ x : SA G, (m k hkT x - ℓ ⟨k - 1, by omega⟩ x) ^ 2) +
          ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val + 1 < k),
            if h : t.val + 1 < T then
              (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ ⟨t.val + 1, h⟩ x) ^ 2) -
              (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ t x) ^ 2)
            else 0 := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ k ih =>
          intro _ hkT
          cases k with
          | zero =>
            have hf1 : Finset.univ.filter (fun t : Fin T => t.val < 1) = {⟨0, hTpos⟩} := by
              ext t; simp [Fin.ext_iff]
            have hf2 : Finset.univ.filter (fun t : Fin T => t.val + 1 < 1) = ∅ := by
              ext t; simp
            rw [hf1, hf2, Finset.sum_singleton, Finset.sum_empty, add_zero]
          | succ r =>
            have hr1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
            have hrT : r + 1 ≤ T := Nat.le_of_succ_le hkT
            have hih := ih hr1 hrT
            have hf1 : Finset.univ.filter (fun t : Fin T => t.val < r + 2) =
                insert ⟨r + 1, hkT⟩ (Finset.univ.filter (fun t : Fin T => t.val < r + 1)) := by
              ext t; simp [Fin.ext_iff]; omega
            have hnm1 : (⟨r + 1, hkT⟩ : Fin T) ∉
                Finset.univ.filter (fun t : Fin T => t.val < r + 1) := by simp
            have hf2 : Finset.univ.filter (fun t : Fin T => t.val + 1 < r + 2) =
                insert ⟨r, by omega⟩ (Finset.univ.filter (fun t : Fin T => t.val + 1 < r + 1)) := by
              ext t; simp [Fin.ext_iff]; omega
            have hnm2 : (⟨r, by omega⟩ : Fin T) ∉
                Finset.univ.filter (fun t : Fin T => t.val + 1 < r + 1) := by simp
            rw [hf1, Finset.sum_insert hnm1, hih, hf2, Finset.sum_insert hnm2]
            simp only [Nat.add_sub_cancel]
            have hkT' : r + 1 < T := hkT
            rw [dif_pos hkT']
            ring
      have hT := hgen T hTpos le_rfl
      have hf1 : Finset.univ.filter (fun t : Fin T => t.val < T) = Finset.univ := by ext t; simp
      have hf2 :
          (∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val + 1 < T),
            if h : t.val + 1 < T then
              (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ ⟨t.val + 1, h⟩ x) ^ 2) -
              (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ t x) ^ 2) else 0) =
          ∑ t : Fin T,
            if h : t.val + 1 < T then
              (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ ⟨t.val + 1, h⟩ x) ^ 2) -
              (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ t x) ^ 2) else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro t _
        by_cases h : t.val + 1 < T <;> simp [h]
      rw [hf1, hf2] at hT
      exact hT
    -- Bound each piece of the telescoped sum
    have hinit_le : (∑ x : SA G, (m 0 (Nat.zero_le T) x - ℓ ⟨0, hTpos⟩ x) ^ 2) ≤
        (1 / 4) * (totalStates G : ℝ) * (numActions G : ℝ) := by
      calc
        (∑ x : SA G, (m 0 (Nat.zero_le T) x - ℓ ⟨0, hTpos⟩ x) ^ 2)
            ≤ ∑ _x : SA G, (1 / 4 : ℝ) := by
          apply Finset.sum_le_sum; intro x _
          rw [hm0 x]
          have h0 := (hℓ ⟨0, hTpos⟩ x).1
          have h1 := (hℓ ⟨0, hTpos⟩ x).2
          nlinarith
        _ = (1 / 4) * (totalStates G : ℝ) * (numActions G : ℝ) := by
          simp [Finset.sum_const, totalStates, numActions, Fintype.card_prod]
          ring
    have hend_nn : 0 ≤ ∑ x : SA G, (m T le_rfl x - ℓ ⟨T - 1, by omega⟩ x) ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg _
    have hdiff_le : ∀ t : Fin T, ∀ h : t.val + 1 < T,
        (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ ⟨t.val + 1, h⟩ x) ^ 2) -
        (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ t x) ^ 2) ≤
        2 * ∑ x : SA G, |ℓ ⟨t.val + 1, h⟩ x - ℓ t x| := by
      intro t h
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      have hm_mem : 0 ≤ m (t.val + 1) t.isLt x ∧ m (t.val + 1) t.isLt x ≤ 1 := by
        rw [hm_step t]
        exact kaczmarzUpdate_mem_Icc G _ _ _ x
      have hlt0 := (hℓ t x).1; have hlt1 := (hℓ t x).2
      have hln0 := (hℓ ⟨t.val + 1, h⟩ x).1; have hln1 := (hℓ ⟨t.val + 1, h⟩ x).2
      have hfac : (m (t.val + 1) t.isLt x - ℓ ⟨t.val + 1, h⟩ x) ^ 2 -
          (m (t.val + 1) t.isLt x - ℓ t x) ^ 2 =
          (ℓ t x - ℓ ⟨t.val + 1, h⟩ x) * (2 * m (t.val + 1) t.isLt x - ℓ t x - ℓ ⟨t.val + 1, h⟩ x) := by
        ring
      rw [hfac]
      have habs1 : |2 * m (t.val + 1) t.isLt x - ℓ t x - ℓ ⟨t.val + 1, h⟩ x| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      calc
        (ℓ t x - ℓ ⟨t.val + 1, h⟩ x) * (2 * m (t.val + 1) t.isLt x - ℓ t x - ℓ ⟨t.val + 1, h⟩ x)
            ≤ |(ℓ t x - ℓ ⟨t.val + 1, h⟩ x) * (2 * m (t.val + 1) t.isLt x - ℓ t x - ℓ ⟨t.val + 1, h⟩ x)| :=
          le_abs_self _
        _ = |ℓ t x - ℓ ⟨t.val + 1, h⟩ x| * |2 * m (t.val + 1) t.isLt x - ℓ t x - ℓ ⟨t.val + 1, h⟩ x| :=
          abs_mul _ _
        _ ≤ |ℓ ⟨t.val + 1, h⟩ x - ℓ t x| * 2 := by
          rw [abs_sub_comm]
          exact mul_le_mul_of_nonneg_left habs1 (abs_nonneg _)
        _ = 2 * |ℓ ⟨t.val + 1, h⟩ x - ℓ t x| := by ring
    have hsum_step :
        (1 / (G.H : ℝ)) *
          (∑ t : Fin T, (episodeLoss (τs t) (ℓ t) - innerSA (trajIndicator (τs t)) (m t.val (le_of_lt t.isLt))) ^ 2) ≤
        (1 / 4) * (totalStates G : ℝ) * (numActions G : ℝ) +
        2 * ∑ t : Fin T, if h : t.val + 1 < T then ∑ x : SA G, |ℓ ⟨t.val + 1, h⟩ x - ℓ t x| else 0 := by
      rw [Finset.mul_sum]
      calc
        (∑ t : Fin T, (1 / (G.H : ℝ)) *
            (episodeLoss (τs t) (ℓ t) - innerSA (trajIndicator (τs t)) (m t.val (le_of_lt t.isLt))) ^ 2)
            ≤ ∑ t : Fin T,
              ((∑ x : SA G, (m t.val (le_of_lt t.isLt) x - ℓ t x) ^ 2) -
               (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ t x) ^ 2)) :=
          Finset.sum_le_sum fun t _ => hstep t
        _ = (∑ x : SA G, (m 0 (Nat.zero_le T) x - ℓ ⟨0, hTpos⟩ x) ^ 2) -
            (∑ x : SA G, (m T le_rfl x - ℓ ⟨T - 1, by omega⟩ x) ^ 2) +
            ∑ t : Fin T, if h : t.val + 1 < T then
              (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ ⟨t.val + 1, h⟩ x) ^ 2) -
              (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ t x) ^ 2) else 0 := htele
        _ ≤ (1 / 4) * (totalStates G : ℝ) * (numActions G : ℝ) +
            2 * ∑ t : Fin T, if h : t.val + 1 < T then ∑ x : SA G, |ℓ ⟨t.val + 1, h⟩ x - ℓ t x| else 0 := by
          have hsum_d :
              (∑ t : Fin T, if h : t.val + 1 < T then
                (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ ⟨t.val + 1, h⟩ x) ^ 2) -
                (∑ x : SA G, (m (t.val + 1) t.isLt x - ℓ t x) ^ 2) else 0) ≤
              2 * ∑ t : Fin T, if h : t.val + 1 < T then ∑ x : SA G, |ℓ ⟨t.val + 1, h⟩ x - ℓ t x| else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro t _
            by_cases h : t.val + 1 < T
            · rw [dif_pos h, dif_pos h]; exact hdiff_le t h
            · simp [h]
          linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_step (le_of_lt hHpos)
    have hL : (G.H : ℝ) * ((1 / (G.H : ℝ)) *
        ∑ t : Fin T, (episodeLoss (τs t) (ℓ t) - innerSA (trajIndicator (τs t)) (m t.val (le_of_lt t.isLt))) ^ 2) =
        ∑ t : Fin T, (episodeLoss (τs t) (ℓ t) - innerSA (trajIndicator (τs t)) (m t.val (le_of_lt t.isLt))) ^ 2 := by
      field_simp [ne_of_gt hHpos]
    linarith

-- ============================================================================
-- Lemma 5: Expected Harmonic Visitation Sum and J Bound
-- ============================================================================

lemma expected_harmonic_sum {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T)
    (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T) (x : SA G) :
    (∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, saOcc (onlinePolicy L adv t τs) P x /
        visitCountPos (seqPrefix (le_of_lt t.isLt) τs) x) ≤ 2 + Real.log T := by
  have hswap :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, saOcc (onlinePolicy L adv t τs) P x /
          visitCountPos (seqPrefix (le_of_lt t.isLt) τs) x) =
      ∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, trajIndicator (τs t) x /
          visitCountPos (seqPrefix (le_of_lt t.isLt) τs) x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    have ht := online_tower_episode L P adv t
      (fun pre => 1 / visitCountPos pre x) (fun _ τ => trajIndicator τ x)
    have h1 :
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          (trajIndicator (τs t) x / visitCountPos (seqPrefix (le_of_lt t.isLt) τs) x)) =
        ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          (1 / visitCountPos (seqPrefix (le_of_lt t.isLt) τs) x) * trajIndicator (τs t) x := by
      apply Finset.sum_congr rfl; intro τs _; ring
    have h2 :
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          (saOcc (onlinePolicy L adv t τs) P x / visitCountPos (seqPrefix (le_of_lt t.isLt) τs) x)) =
        ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          (1 / visitCountPos (seqPrefix (le_of_lt t.isLt) τs) x) *
          (∑ τ : Traj G, trajProb (onlinePolicy L adv t τs) P τ * trajIndicator τ x) := by
      apply Finset.sum_congr rfl; intro τs _
      rw [sum_trajProb_saInd]; ring
    rw [h1, h2, ht]
  rw [hswap]
  calc
    (∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, trajIndicator (τs t) x / visitCountPos (seqPrefix (le_of_lt t.isLt) τs) x)
        ≤ ∑ τs : TrajSeq G T, onlineProb L P adv τs * (2 + Real.log T) := by
      apply Finset.sum_le_sum
      intro τs _
      apply mul_le_mul_of_nonneg_left _ (onlineProb_nonneg L P adv τs)
      let I : Fin T → ℕ := fun t => if τs t x.1.1 = (x.1.2, x.2) then 1 else 0
      have hI : ∀ t, I t ≤ 1 := fun t => by dsimp only [I]; split_ifs <;> omega
      have hbd := binary_harmonic_visit_bound hT I hI
      convert hbd using 1
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      · dsimp only [trajIndicator, I]; split_ifs <;> simp
      · unfold visitCountPos visitCount
        congr 1
        norm_cast
        have hsum_card :
            (∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), I s) =
            (Finset.univ.filter (fun s : Fin t.val =>
              seqPrefix (le_of_lt t.isLt) τs s x.1.1 = (x.1.2, x.2))).card := by
          have h1 : (∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), I s) =
              (Finset.univ.filter (fun s : Fin T => s.val < t.val ∧ τs s x.1.1 = (x.1.2, x.2))).card := by
            dsimp only [I]
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext s; simp [Finset.mem_filter]
          rw [h1]
          symm
          refine Finset.card_bij
            (fun (s : Fin t.val) _ => (⟨s.val, lt_trans s.isLt t.isLt⟩ : Fin T)) ?_ ?_ ?_
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, seqPrefix] at hs ⊢
            exact ⟨s.isLt, hs⟩
          · intro s1 _ s2 _ heq
            exact Fin.ext (congrArg (Fin.val : Fin T → ℕ) heq)
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            exact ⟨⟨s.val, hs.1⟩, by simp [seqPrefix, hs.2], Fin.ext rfl⟩
        exact hsum_card.symm
    _ = 2 + Real.log T := by
      rw [← Finset.sum_mul, sum_onlineProb_eq_one, one_mul]

def expectedJ (G : LayeredSpec) (T : ℕ) (L : Learner G T) (P : Kernel G)
    (adv : DetAdversary G T) : ℝ :=
  ∑ τs : TrajSeq G T, onlineProb L P adv τs *
    ∑ t : Fin T, ∑ k : Fin G.H,
      if hk : k.val + 1 < G.H then
        ∑ u : G.State k, ∑ a : G.Act,
          saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
          (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
          visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)
      else 0

lemma expectedJ_layer_bound {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T)
    (k : Fin G.H) (hk : k.val + 1 < G.H) :
    (∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, ∑ u : G.State k, ∑ a : G.Act,
        saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
        (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
        visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) ≤
      60 * (layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) *
        (numActions G : ℝ) * (Real.log T) ^ 2 := by
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hiota_le : iotaParam G T ≤ 15 * Real.log T := hlog.2.2.1
  have hiota8 : 8 < iotaParam G T := hlog.2.1
  have hiota_nn : 0 ≤ iotaParam G T := by linarith
  have h2L : 2 + Real.log T ≤ 4 * Real.log T := hlog.2.2.2.2.1
  have hLpos : 0 < Real.log T := by linarith [hlog.1]
  -- Rewrite cleanly by expanding both sides to ∑ τs, ∑ t, ∑ u, ∑ a
  have hrew2 :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ u : G.State k, ∑ a : G.Act,
          saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
          (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
          visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) =
      (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T *
      ∑ u : G.State k, ∑ a : G.Act,
        ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) /
            visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a) := by
    have hL :
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ u : G.State k, ∑ a : G.Act,
            saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
            (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
            visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) =
        ∑ τs : TrajSeq G T, ∑ t : Fin T, ∑ u : G.State k, ∑ a : G.Act,
          onlineProb L P adv τs *
          (saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
            (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
            visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) := by
      apply Finset.sum_congr rfl; intro τs _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]
    have hR :
        (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T *
        (∑ u : G.State k, ∑ a : G.Act,
          ∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ∑ t : Fin T, saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) /
              visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) =
        ∑ u : G.State k, ∑ a : G.Act, ∑ τs : TrajSeq G T, ∑ t : Fin T,
          onlineProb L P adv τs *
          (saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
            (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
            visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τs _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _; ring
    rw [hL, hR]
    conv_rhs => arg 2; ext u; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro τs _
    conv_rhs => arg 2; ext u; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
  rw [hrew2]
  have hsum_le :
      (∑ u : G.State k, ∑ a : G.Act,
        ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) /
            visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) ≤
      (layerCard G k : ℝ) * (numActions G : ℝ) * (4 * Real.log T) := by
    calc
      _ ≤ ∑ _u : G.State k, ∑ _a : G.Act, (4 * Real.log T) := by
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro a _
        exact le_trans (expected_harmonic_sum (by omega : 1 ≤ T) L P adv (⟨k, u⟩, a)) h2L
      _ = (layerCard G k : ℝ) * (numActions G : ℝ) * (4 * Real.log T) := by
        simp [Finset.sum_const, layerCard, numActions, nsmul_eq_mul, mul_assoc]
  have hSk1 : (0 : ℝ) ≤ layerCard G ⟨k.val + 1, hk⟩ := by positivity
  have hSk : (0 : ℝ) ≤ layerCard G k := by positivity
  have hA : (0 : ℝ) ≤ numActions G := by positivity
  calc
    (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T *
        (∑ u : G.State k, ∑ a : G.Act,
          ∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ∑ t : Fin T, saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) /
              visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a))
        ≤ (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * (15 * Real.log T) *
          ((layerCard G k : ℝ) * (numActions G : ℝ) * (4 * Real.log T)) := by
      have h1 : (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T ≤
          (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * (15 * Real.log T) :=
        mul_le_mul_of_nonneg_left hiota_le hSk1
      have hnn : 0 ≤ ∑ u : G.State k, ∑ a : G.Act,
          ∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ∑ t : Fin T, saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) /
              visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a) := by
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
          Finset.sum_nonneg fun τs _ => mul_nonneg (onlineProb_nonneg L P adv τs)
            (Finset.sum_nonneg fun t _ => div_nonneg (saOcc_nonneg _ P _)
              (le_of_lt (visitCountPos_pos _ _)))
      exact mul_le_mul h1 hsum_le hnn (by positivity)
    _ = 60 * (layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) *
        (numActions G : ℝ) * (Real.log T) ^ 2 := by ring

lemma expectedJ_bound {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T) :
    expectedJ G T L P adv ≤
      15 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 := by
  unfold expectedJ
  have hswap :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ k : Fin G.H,
          if hk : k.val + 1 < G.H then
            ∑ u : G.State k, ∑ a : G.Act,
              saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
              (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)
          else 0) =
      ∑ k : Fin G.H, if hk : k.val + 1 < G.H then
        ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ u : G.State k, ∑ a : G.Act,
            saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
            (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
            visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)
      else 0 := by
    have h1 : ∀ τs : TrajSeq G T,
        onlineProb L P adv τs *
          (∑ t : Fin T, ∑ k : Fin G.H,
            if hk : k.val + 1 < G.H then
              ∑ u : G.State k, ∑ a : G.Act,
                saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
                (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)
            else 0) =
        ∑ k : Fin G.H, if hk : k.val + 1 < G.H then
          onlineProb L P adv τs *
            ∑ t : Fin T, ∑ u : G.State k, ∑ a : G.Act,
              saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
              (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)
        else 0 := by
      intro τs
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : k.val + 1 < G.H
      · simp only [dif_pos hk]
      · simp [dif_neg hk]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : k.val + 1 < G.H
    · simp only [dif_pos hk]
    · simp [dif_neg hk]
  rw [hswap]
  calc
    _ ≤ ∑ k : Fin G.H, if hk : k.val + 1 < G.H then
          60 * (layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) *
            (numActions G : ℝ) * (Real.log T) ^ 2
        else 0 := by
      apply Finset.sum_le_sum; intro k _
      by_cases hk : k.val + 1 < G.H
      · rw [dif_pos hk, dif_pos hk]
        exact expectedJ_layer_bound hT2 hTS hTA L P adv k hk
      · rw [dif_neg hk, dif_neg hk]
    _ = 60 * (numActions G : ℝ) * (Real.log T) ^ 2 *
        (∑ k : Fin G.H, if hk : k.val + 1 < G.H then
          (layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      split_ifs <;> ring
    _ ≤ 60 * (numActions G : ℝ) * (Real.log T) ^ 2 * ((totalStates G : ℝ) ^ 2 / 4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hadj := sum_adj_mul_le (fun k : Fin G.H => (layerCard G k : ℝ)) (fun k => by positivity)
      have hSsum : (∑ k : Fin G.H, (layerCard G k : ℝ)) = (totalStates G : ℝ) := by
        rw [totalStates_eq_sum, Nat.cast_sum]
      rwa [hSsum] at hadj
    _ = 15 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 := by ring

-- ============================================================================
-- Measurability and Integrability of detRegret, detV1, detQ for KO-OMD
-- ============================================================================

lemma measurable_onlineHist_totals {G : LayeredSpec} {T : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (adv : RandomizedAdversary G T Ω) :
    ∀ (m : ℕ) (hm : m ≤ T) (τs : TrajSeq G m),
      Measurable (fun ω : Ω => fun i : Fin m => (onlineHist (adv.at ω) m hm τs i).2)
  | 0, _, _ => measurable_pi_lambda _ fun i => Fin.elim0 i
  | m + 1, hm, τs => by
    have hprev := measurable_onlineHist_totals adv m (Nat.le_of_succ_le hm) (seqInit τs)
    rw [measurable_pi_iff]
    intro i
    by_cases hi : i.val < m
    · have hEq : (fun ω : Ω => (onlineHist (adv.at ω) (m + 1) hm τs i).2) =
          (fun ω : Ω => (onlineHist (adv.at ω) m (Nat.le_of_succ_le hm) (seqInit τs) ⟨i.val, hi⟩).2) := by
        funext ω
        dsimp only [onlineHist]
        rw [dif_pos hi]
      rw [hEq]
      exact (measurable_pi_apply ⟨i.val, hi⟩).comp hprev
    · have hEq : (fun ω : Ω => (onlineHist (adv.at ω) (m + 1) hm τs i).2) =
          (fun ω : Ω => episodeLoss (τs ⟨m, Nat.lt_succ_self m⟩)
            (adv.choose ⟨m, hm⟩ (seqInit τs)
              (fun j : Fin m => (onlineHist (adv.at ω) m (Nat.le_of_succ_le hm) (seqInit τs) j).2) ω)) := by
        funext ω
        dsimp only [onlineHist]
        rw [dif_neg hi]
        dsimp only [RandomizedAdversary.at]
        congr 2
        funext j
        exact onlineHist_fst (adv.at ω) m (Nat.le_of_succ_le hm) (seqInit τs) j
      rw [hEq]
      unfold episodeLoss
      refine Finset.measurable_sum _ fun h _ => ?_
      exact (adv.measurable_choose ⟨m, hm⟩ (seqInit τs) _).comp (hprev.prodMk measurable_id)

lemma measurable_onlineLoss_omega {G : LayeredSpec} {T : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (adv : RandomizedAdversary G T Ω) (t : Fin T) (τs : TrajSeq G T) (x : SA G) :
    Measurable (fun ω : Ω => onlineLoss (adv.at ω) t τs x) := by
  have htot := measurable_onlineHist_totals adv t.val (le_of_lt t.isLt) (seqPrefix (le_of_lt t.isLt) τs)
  have hEq : (fun ω : Ω => onlineLoss (adv.at ω) t τs x) =
      (fun ω : Ω => adv.choose t (seqPrefix (le_of_lt t.isLt) τs)
        (fun i => (onlineHist (adv.at ω) t.val (le_of_lt t.isLt) (seqPrefix (le_of_lt t.isLt) τs) i).2) ω x) := by
    funext ω
    dsimp only [onlineLoss, RandomizedAdversary.at]
    congr 2
    funext i
    exact onlineHist_fst (adv.at ω) t.val (le_of_lt t.isLt) (seqPrefix (le_of_lt t.isLt) τs) i
  rw [hEq]
  exact (adv.measurable_choose t (seqPrefix (le_of_lt t.isLt) τs) x).comp (htot.prodMk measurable_id)

lemma measurable_koPolicy_omega {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T)
    {Ω : Type} [MeasurableSpace Ω] (adv : RandomizedAdversary G T Ω)
    (t : Fin T) (τs : TrajSeq G T) :
    Measurable (fun ω : Ω => policyVec (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs)) := by
  have htot := measurable_onlineHist_totals adv t.val (le_of_lt t.isLt) (seqPrefix (le_of_lt t.isLt) τs)
  have hEq : (fun ω : Ω => policyVec (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs)) =
      (fun ω : Ω => policyVec (koOMDLearner G T hT t
        (fun i => (seqPrefix (le_of_lt t.isLt) τs i,
          (onlineHist (adv.at ω) t.val (le_of_lt t.isLt) (seqPrefix (le_of_lt t.isLt) τs) i).2)))) := by
    funext ω
    dsimp only [onlinePolicy]
    congr 2
    funext i
    apply Prod.ext
    · exact onlineHist_fst (adv.at ω) t.val (le_of_lt t.isLt) (seqPrefix (le_of_lt t.isLt) τs) i
    · rfl
  rw [hEq]
  exact measurable_koOMDLearner G T hT t (seqPrefix (le_of_lt t.isLt) τs) htot

lemma measurable_valAt_omega {G : LayeredSpec} {Ω : Type} [MeasurableSpace Ω] (P : Kernel G)
    {fp : Ω → Policy G} {fc : Ω → Loss G}
    (hfp : Measurable (fun ω => policyVec (fp ω)))
    (hfc : ∀ x, Measurable (fun ω => fc ω x)) :
    ∀ (k : ℕ) (hk : k < G.H) (s : G.State ⟨k, hk⟩),
      Measurable (fun ω => valAt (fp ω) P (fc ω) k hk s) := by
  have hdesc : ∀ (d k : ℕ) (hk : k < G.H), G.H - 1 - k ≤ d →
      ∀ s : G.State ⟨k, hk⟩, Measurable (fun ω => valAt (fp ω) P (fc ω) k hk s) := by
    intro d
    induction d with
    | zero =>
      intro k hk hd s
      have hnot : ¬ (k + 1 < G.H) := by omega
      have hEq : (fun ω => valAt (fp ω) P (fc ω) k hk s) =
          fun ω => ∑ a : G.Act, policyVec (fp ω) (⟨⟨k, hk⟩, s⟩, a) *
            (fc ω (⟨⟨k, hk⟩, s⟩, a) + 0) := by
        funext ω; rw [valAt]; simp only [dif_neg hnot]; rfl
      rw [hEq]
      exact Finset.measurable_sum _ fun a _ =>
        ((measurable_pi_apply _).comp hfp).mul ((hfc _).add measurable_const)
    | succ d ih =>
      intro k hk hd s
      have hEq : (fun ω => valAt (fp ω) P (fc ω) k hk s) =
          fun ω => ∑ a : G.Act, policyVec (fp ω) (⟨⟨k, hk⟩, s⟩, a) *
            (fc ω (⟨⟨k, hk⟩, s⟩, a) +
              if hnext : k + 1 < G.H then
                ∑ v : G.State ⟨k + 1, hnext⟩, P.p ⟨k, hk⟩ hnext s a v * valAt (fp ω) P (fc ω) (k + 1) hnext v
              else 0) := by
        funext ω; rw [valAt]; rfl
      rw [hEq]
      refine Finset.measurable_sum _ fun a _ => ?_
      refine ((measurable_pi_apply _).comp hfp).mul ((hfc _).add ?_)
      by_cases hnext : k + 1 < G.H
      · simp only [dif_pos hnext]
        exact Finset.measurable_sum _ fun v _ =>
          measurable_const.mul (ih (k + 1) hnext (by omega) v)
      · simp only [dif_neg hnext]
        exact measurable_const
  intro k hk s
  exact hdesc (G.H - 1 - k) k hk le_rfl s

lemma measurable_onlineProb_koOMD {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T)
    (P : Kernel G) {Ω : Type} [MeasurableSpace Ω] (adv : RandomizedAdversary G T Ω)
    (τs : TrajSeq G T) :
    Measurable (fun ω : Ω => onlineProb (koOMDLearner G T hT) P (adv.at ω) τs) := by
  have hEq : (fun ω : Ω => onlineProb (koOMDLearner G T hT) P (adv.at ω) τs) =
      fun ω => ∏ t : Fin T, trajProb (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs) P (τs t) :=
    funext fun ω => onlineProb_eq_prod _ P _ τs
  rw [hEq]
  refine Finset.measurable_prod _ fun t _ => ?_
  unfold trajProb
  refine (measurable_const.mul ?_).mul measurable_const
  refine Finset.measurable_prod _ fun h _ => ?_
  exact (measurable_pi_apply (⟨h, (τs t h).1⟩, (τs t h).2)).comp
    (measurable_koPolicy_omega hT adv t τs)

lemma integrable_koOMD_observables {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T)
    (P : Kernel G) {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (adv : RandomizedAdversary G T Ω) (π : Policy G) :
    MeasureTheory.Integrable (fun ω => detRegret G T (koOMDLearner G T hT) P (adv.at ω) π) μ ∧
    MeasureTheory.Integrable (fun ω => detV1 G T (koOMDLearner G T hT) P (adv.at ω)) μ ∧
    MeasureTheory.Integrable (fun ω => detQ G T (koOMDLearner G T hT) P (adv.at ω)) μ := by
  have hm_reg : Measurable (fun ω => detRegret G T (koOMDLearner G T hT) P (adv.at ω) π) := by
    unfold detRegret
    refine Finset.measurable_sum _ fun τs _ => (measurable_onlineProb_koOMD hT P adv τs).mul ?_
    refine Finset.measurable_sum _ fun t _ => Measurable.sub ?_ ?_
    · exact measurable_valAt_omega P (measurable_koPolicy_omega hT adv t τs)
        (measurable_onlineLoss_omega adv t τs) 0 G.hH G.s0
    · exact measurable_valAt_omega P measurable_const
        (measurable_onlineLoss_omega adv t τs) 0 G.hH G.s0
  have hm_v1 : Measurable (fun ω => detV1 G T (koOMDLearner G T hT) P (adv.at ω)) := by
    unfold detV1
    refine Finset.measurable_sum _ fun τs _ => (measurable_onlineProb_koOMD hT P adv τs).mul ?_
    refine Finset.measurable_sum _ fun t _ => ?_
    by_cases h : t.val + 1 < T
    · simp only [dif_pos h]
      exact Finset.measurable_sum _ fun x _ =>
        continuous_abs.measurable.comp
          ((measurable_onlineLoss_omega adv ⟨t.val + 1, h⟩ τs x).sub
            (measurable_onlineLoss_omega adv t τs x))
    · simp only [dif_neg h]; exact measurable_const
  have hm_q : Measurable (fun ω => detQ G T (koOMDLearner G T hT) P (adv.at ω)) := by
    unfold detQ
    refine Finset.measurable_sum _ fun τs _ => (measurable_onlineProb_koOMD hT P adv τs).mul ?_
    refine Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun k _ => ?_
    by_cases hk : k.val + 1 < G.H
    · simp only [dif_pos hk]
      refine Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun a _ => ?_
      have hocc : Measurable (fun ω => saOcc (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs) P (⟨k, u⟩, a)) := by
        have hEq : (fun ω => saOcc (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs) P (⟨k, u⟩, a)) =
            fun ω => stateOccVec (policyVec (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs))
              (toEdgeVec P.p) k.val k.isLt u *
              policyVec (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs) (⟨k, u⟩, a) := by
          funext ω; dsimp only [saOcc]; rw [stateOccVec_eq_stateOcc]; rfl
        rw [hEq]
        refine (((continuous_stateOccVec k.val k.isLt u).comp
          (continuous_id.prodMk continuous_const)).measurable.comp
          (measurable_koPolicy_omega hT adv t τs)).mul
          ((measurable_pi_apply ((⟨k, u⟩, a) : SA G)).comp (measurable_koPolicy_omega hT adv t τs))
      have hvar : Measurable (fun ω => transVar (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs)
          P (onlineLoss (adv.at ω) t τs) k hk u a) := by
        unfold transVar
        have hval : ∀ v : G.State ⟨k.val + 1, hk⟩,
            Measurable (fun ω => valAt (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs)
              P (onlineLoss (adv.at ω) t τs) (k.val + 1) hk v) :=
          fun v => measurable_valAt_omega P (measurable_koPolicy_omega hT adv t τs)
            (measurable_onlineLoss_omega adv t τs) (k.val + 1) hk v
        have hμ : Measurable (fun ω => ∑ v : G.State ⟨k.val + 1, hk⟩,
            P.p k hk u a v * valAt (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs)
              P (onlineLoss (adv.at ω) t τs) (k.val + 1) hk v) :=
          Finset.measurable_sum _ fun v _ => measurable_const.mul (hval v)
        exact Finset.measurable_sum _ fun v _ =>
          measurable_const.mul (((hval v).sub hμ).pow_const 2)
      exact hocc.mul hvar
    · simp only [dif_neg hk]; exact measurable_const
  -- Boundedness on probability space implies Integrable
  have hb_reg : ∀ ω, ‖detRegret G T (koOMDLearner G T hT) P (adv.at ω) π‖ ≤ (T : ℝ) * (2 * (G.H : ℝ)) := by
    intro ω
    rw [Real.norm_eq_abs]
    unfold detRegret
    calc
      |∑ τs : TrajSeq G T, onlineProb (koOMDLearner G T hT) P (adv.at ω) τs *
          ∑ t : Fin T, (valS0 (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs) P (onlineLoss (adv.at ω) t τs) -
                        valS0 π P (onlineLoss (adv.at ω) t τs))|
          ≤ ∑ τs : TrajSeq G T, onlineProb (koOMDLearner G T hT) P (adv.at ω) τs *
              ((T : ℝ) * (2 * (G.H : ℝ))) := by
        calc
          _ ≤ ∑ τs, |onlineProb (koOMDLearner G T hT) P (adv.at ω) τs * _| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ _ := by
            apply Finset.sum_le_sum; intro τs _
            rw [abs_mul, abs_of_nonneg (onlineProb_nonneg _ P _ τs)]
            apply mul_le_mul_of_nonneg_left _ (onlineProb_nonneg _ P _ τs)
            calc
              |∑ t : Fin T, _| ≤ ∑ t : Fin T, |valS0 _ P _ - valS0 π P _| :=
                Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _t : Fin T, (2 * (G.H : ℝ)) := by
                apply Finset.sum_le_sum; intro t _
                have hc : ∀ x, |onlineLoss (adv.at ω) t τs x| ≤ 1 := fun x =>
                  abs_le.mpr ⟨by linarith [(onlineLoss_mem_Icc (adv.at ω) t τs x).1],
                              (onlineLoss_mem_Icc (adv.at ω) t τs x).2⟩
                have h1 := abs_valAt_le_H (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs) P hc 0 G.hH G.s0
                have h2 := abs_valAt_le_H π P hc 0 G.hH G.s0
                have htri := abs_sub_le (valS0 (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs) P (onlineLoss (adv.at ω) t τs)) 0
                  (valS0 π P (onlineLoss (adv.at ω) t τs))
                rw [sub_zero, zero_sub, abs_neg] at htri
                dsimp only [valS0] at htri ⊢
                linarith
              _ = (T : ℝ) * (2 * (G.H : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (T : ℝ) * (2 * (G.H : ℝ)) := by
        rw [← Finset.sum_mul, sum_onlineProb_eq_one, one_mul]
  have hb_v1 : ∀ ω, ‖detV1 G T (koOMDLearner G T hT) P (adv.at ω)‖ ≤
      (T : ℝ) * ((totalStates G : ℝ) * (numActions G : ℝ)) := by
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (detV1_nonneg G T _ P _)]
    unfold detV1
    calc
      _ ≤ ∑ τs : TrajSeq G T, onlineProb (koOMDLearner G T hT) P (adv.at ω) τs *
          ((T : ℝ) * ((totalStates G : ℝ) * (numActions G : ℝ))) := by
        apply Finset.sum_le_sum; intro τs _
        apply mul_le_mul_of_nonneg_left _ (onlineProb_nonneg _ P _ τs)
        calc
          _ ≤ ∑ _t : Fin T, ((totalStates G : ℝ) * (numActions G : ℝ)) := by
            apply Finset.sum_le_sum; intro t _
            by_cases h : t.val + 1 < T
            · rw [dif_pos h]
              calc
                ∑ x : SA G, |onlineLoss (adv.at ω) ⟨t.val + 1, h⟩ τs x - onlineLoss (adv.at ω) t τs x|
                    ≤ ∑ _x : SA G, (1 : ℝ) := by
                  apply Finset.sum_le_sum; intro x _
                  rw [abs_le]
                  exact ⟨by linarith [(onlineLoss_mem_Icc (adv.at ω) ⟨t.val + 1, h⟩ τs x).1,
                                      (onlineLoss_mem_Icc (adv.at ω) t τs x).2],
                         by linarith [(onlineLoss_mem_Icc (adv.at ω) ⟨t.val + 1, h⟩ τs x).2,
                                      (onlineLoss_mem_Icc (adv.at ω) t τs x).1]⟩
                _ = (totalStates G : ℝ) * (numActions G : ℝ) := by
                  simp [Finset.sum_const, totalStates, numActions, Fintype.card_prod]
            · rw [dif_neg h]; positivity
          _ = (T : ℝ) * ((totalStates G : ℝ) * (numActions G : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (T : ℝ) * ((totalStates G : ℝ) * (numActions G : ℝ)) := by
        rw [← Finset.sum_mul, sum_onlineProb_eq_one, one_mul]
  have hb_q : ∀ ω, ‖detQ G T (koOMDLearner G T hT) P (adv.at ω)‖ ≤
      (T : ℝ) * ((G.H : ℝ) * (4 * (G.H : ℝ) ^ 2)) := by
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (detQ_nonneg G T _ P _)]
    unfold detQ
    calc
      _ ≤ ∑ τs : TrajSeq G T, onlineProb (koOMDLearner G T hT) P (adv.at ω) τs *
          ((T : ℝ) * ((G.H : ℝ) * (4 * (G.H : ℝ) ^ 2))) := by
        apply Finset.sum_le_sum; intro τs _
        apply mul_le_mul_of_nonneg_left _ (onlineProb_nonneg _ P _ τs)
        calc
          _ ≤ ∑ _t : Fin T, ((G.H : ℝ) * (4 * (G.H : ℝ) ^ 2)) := by
            apply Finset.sum_le_sum; intro t _
            calc
              _ ≤ ∑ _k : Fin G.H, (4 * (G.H : ℝ) ^ 2) := by
                apply Finset.sum_le_sum; intro k _
                by_cases hk : k.val + 1 < G.H
                · rw [dif_pos hk]
                  have hvar_le : ∀ u a, transVar (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs)
                      P (onlineLoss (adv.at ω) t τs) k hk u a ≤ 4 * (G.H : ℝ) ^ 2 := by
                    intro u a
                    have hc : ∀ x, |onlineLoss (adv.at ω) t τs x| ≤ 1 := fun x =>
                      abs_le.mpr ⟨by linarith [(onlineLoss_mem_Icc (adv.at ω) t τs x).1],
                                  (onlineLoss_mem_Icc (adv.at ω) t τs x).2⟩
                    unfold transVar
                    set μv := ∑ v : G.State ⟨k.val + 1, hk⟩,
                      P.p k hk u a v * valAt (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs)
                        P (onlineLoss (adv.at ω) t τs) (k.val + 1) hk v
                    have hμ_abs : |μv| ≤ (G.H : ℝ) := by
                      calc |μv| ≤ ∑ v, P.p k hk u a v * (G.H : ℝ) := by
                            calc _ ≤ ∑ v, |P.p k hk u a v * _| := Finset.abs_sum_le_sum_abs _ _
                              _ ≤ _ := Finset.sum_le_sum fun v _ => by
                                rw [abs_mul, abs_of_nonneg (P.nonneg k hk u a v)]
                                exact mul_le_mul_of_nonneg_left (abs_valAt_le_H _ P hc _ hk v) (P.nonneg k hk u a v)
                        _ = (G.H : ℝ) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
                    calc
                      ∑ v, P.p k hk u a v * (valAt _ P _ (k.val + 1) hk v - μv) ^ 2
                          ≤ ∑ v, P.p k hk u a v * (4 * (G.H : ℝ) ^ 2) := by
                        apply Finset.sum_le_sum; intro v _
                        apply mul_le_mul_of_nonneg_left _ (P.nonneg k hk u a v)
                        have hv := abs_valAt_le_H (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs)
                          P hc (k.val + 1) hk v
                        have hdiff : |valAt (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs)
                            P (onlineLoss (adv.at ω) t τs) (k.val + 1) hk v - μv| ≤ 2 * (G.H : ℝ) := by
                          have := abs_sub (valAt (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs)
                            P (onlineLoss (adv.at ω) t τs) (k.val + 1) hk v) μv
                          linarith
                        have hsq : |valAt (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs)
                            P (onlineLoss (adv.at ω) t τs) (k.val + 1) hk v - μv| ^ 2 ≤ (2 * (G.H : ℝ)) ^ 2 :=
                          pow_le_pow_left₀ (abs_nonneg _) hdiff 2
                        rw [sq_abs] at hsq
                        linarith
                      _ = 4 * (G.H : ℝ) ^ 2 := by rw [← Finset.sum_mul, P.sum_one, one_mul]
                  calc
                    ∑ u : G.State k, ∑ a : G.Act, saOcc _ P (⟨k, u⟩, a) * transVar _ P _ k hk u a
                        ≤ ∑ u : G.State k, ∑ a : G.Act, saOcc _ P (⟨k, u⟩, a) * (4 * (G.H : ℝ) ^ 2) :=
                      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun a _ =>
                        mul_le_mul_of_nonneg_left (hvar_le u a) (saOcc_nonneg _ P _)
                    _ = 4 * (G.H : ℝ) ^ 2 := by
                      have h1 : ∀ u : G.State k, ∑ a : G.Act,
                          saOcc (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs) P (⟨k, u⟩, a) * (4 * (G.H : ℝ) ^ 2) =
                          stateOcc (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs) P k.val k.isLt u * (4 * (G.H : ℝ) ^ 2) := by
                        intro u
                        rw [← Finset.sum_mul, sum_saOcc_act]; rfl
                      rw [Finset.sum_congr rfl fun u _ => h1 u, ← Finset.sum_mul,
                        show (∑ u : G.State k, stateOcc (onlinePolicy (koOMDLearner G T hT) (adv.at ω) t τs)
                          P k.val k.isLt u) = 1 from sum_stateOcc_eq_one _ P k.val k.isLt, one_mul]
                · rw [dif_neg hk]; positivity
              _ = (G.H : ℝ) * (4 * (G.H : ℝ) ^ 2) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (T : ℝ) * ((G.H : ℝ) * (4 * (G.H : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (T : ℝ) * ((G.H : ℝ) * (4 * (G.H : ℝ) ^ 2)) := by
        rw [← Finset.sum_mul, sum_onlineProb_eq_one, one_mul]
  exact ⟨MeasureTheory.Integrable.of_bound hm_reg.aestronglyMeasurable _ (Filter.Eventually.of_forall hb_reg),
         MeasureTheory.Integrable.of_bound hm_v1.aestronglyMeasurable _ (Filter.Eventually.of_forall hb_v1),
         MeasureTheory.Integrable.of_bound hm_q.aestronglyMeasurable _ (Filter.Eventually.of_forall hb_q)⟩

-- ============================================================================
-- Stage 5: Lemma 6 (Pillar A: Width Decomposition & x log x Potential)
--          and Lemma 7 (Pillar B: Transition-Estimation Error on m_t)
-- ============================================================================

private lemma sum_lin4 {ι : Type*} (s : Finset ι) (c1 c2 c3 c4 : ℝ) (f1 f2 f3 f4 : ι → ℝ) :
    c1 * (∑ i ∈ s, f1 i) + c2 * (∑ i ∈ s, f2 i) + c3 * (∑ i ∈ s, f3 i) + c4 * (∑ i ∈ s, f4 i) =
    ∑ i ∈ s, (c1 * f1 i + c2 * f2 i + c3 * f3 i + c4 * f4 i) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

-- Helper: L1 transition-kernel error bound on E_t (shared by Lemmas 6 and 7)
lemma goodEvent_kernel_l1_diff {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    {P P' : Kernel G} {m : ℕ} {pre : TrajSeq G m}
    (hE : goodEventPrefix G T P m pre) (hP' : inBox (confBox G T pre) P')
    (j : Fin G.H) (hj : j.val + 1 < G.H) (w : G.State j) (b : G.Act) :
    (∑ z : G.State ⟨j.val + 1, hj⟩, |P'.p j hj w b z - P.p j hj w b z|) ≤
      12 * Real.sqrt ((layerCard G ⟨j.val + 1, hj⟩ : ℝ) * iotaParam G T /
        visitCountPos pre (⟨j, w⟩, b)) := by
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hiota8 : 8 < iotaParam G T := hlog.2.1
  have hiota_nn : 0 ≤ iotaParam G T := by linarith
  have hNpos : 0 < visitCountPos pre (⟨j, w⟩, b) := visitCountPos_pos pre (⟨j, w⟩, b)
  set X : ℝ := (layerCard G ⟨j.val + 1, hj⟩ : ℝ) * iotaParam G T / visitCountPos pre (⟨j, w⟩, b)
  have hX_nn : 0 ≤ X := by positivity
  -- Bound 1: L1 distance between two distributions is at most 2
  have hle2 : (∑ z : G.State ⟨j.val + 1, hj⟩, |P'.p j hj w b z - P.p j hj w b z|) ≤ 2 := by
    calc
      (∑ z : G.State ⟨j.val + 1, hj⟩, |P'.p j hj w b z - P.p j hj w b z|)
          ≤ ∑ z : G.State ⟨j.val + 1, hj⟩, (P'.p j hj w b z + P.p j hj w b z) := by
        apply Finset.sum_le_sum; intro z _
        rw [abs_le]
        exact ⟨by linarith [P'.nonneg j hj w b z, P.nonneg j hj w b z],
               by linarith [P'.nonneg j hj w b z, P.nonneg j hj w b z]⟩
      _ = (∑ z, P'.p j hj w b z) + (∑ z, P.p j hj w b z) := Finset.sum_add_distrib
      _ = 2 := by rw [P'.sum_one, P.sum_one]; norm_num
  -- Bound 2: pointwise Bernstein + Cauchy-Schwarz over z
  have hle_bern :
      (∑ z : G.State ⟨j.val + 1, hj⟩, |P'.p j hj w b z - P.p j hj w b z|) ≤
      6 * Real.sqrt X + 13 * X := by
    have hpt : ∀ z : G.State ⟨j.val + 1, hj⟩,
        |P'.p j hj w b z - P.p j hj w b z| ≤
          6 * Real.sqrt (P.p j hj w b z * iotaParam G T / visitCountPos pre (⟨j, w⟩, b)) +
          13 * iotaParam G T / visitCountPos pre (⟨j, w⟩, b) := fun z =>
      goodEvent_kernel_diff hT2 hTS hTA hE hP' ⟨⟨j, hj⟩, (w, b, z)⟩
    have hcs_z : (∑ z : G.State ⟨j.val + 1, hj⟩, Real.sqrt (P.p j hj w b z)) ≤
        Real.sqrt (layerCard G ⟨j.val + 1, hj⟩ : ℝ) := by
      have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun _ : G.State ⟨j.val + 1, hj⟩ => (1 : ℝ))
        (fun z => Real.sqrt (P.p j hj w b z))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
      have hsq : (∑ z : G.State ⟨j.val + 1, hj⟩, Real.sqrt (P.p j hj w b z) ^ 2) = 1 := by
        have h1 : ∀ z, Real.sqrt (P.p j hj w b z) ^ 2 = P.p j hj w b z :=
          fun z => Real.sq_sqrt (P.nonneg j hj w b z)
        rw [Finset.sum_congr rfl fun z _ => h1 z, P.sum_one]
      rw [hsq, Real.sqrt_one, mul_one] at hcs
      exact hcs
    have hsqrt_sum :
        (∑ z : G.State ⟨j.val + 1, hj⟩,
          Real.sqrt (P.p j hj w b z * iotaParam G T / visitCountPos pre (⟨j, w⟩, b))) ≤
        Real.sqrt X := by
      have hfac : ∀ z : G.State ⟨j.val + 1, hj⟩,
          Real.sqrt (P.p j hj w b z * iotaParam G T / visitCountPos pre (⟨j, w⟩, b)) =
          Real.sqrt (P.p j hj w b z) * Real.sqrt (iotaParam G T / visitCountPos pre (⟨j, w⟩, b)) := by
        intro z
        rw [mul_div_assoc, Real.sqrt_mul (P.nonneg j hj w b z)]
      rw [Finset.sum_congr rfl fun z _ => hfac z, ← Finset.sum_mul]
      calc
        (∑ z : G.State ⟨j.val + 1, hj⟩, Real.sqrt (P.p j hj w b z)) *
            Real.sqrt (iotaParam G T / visitCountPos pre (⟨j, w⟩, b))
            ≤ Real.sqrt (layerCard G ⟨j.val + 1, hj⟩ : ℝ) *
              Real.sqrt (iotaParam G T / visitCountPos pre (⟨j, w⟩, b)) :=
          mul_le_mul_of_nonneg_right hcs_z (Real.sqrt_nonneg _)
        _ = Real.sqrt X := by
          rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ layerCard G ⟨j.val + 1, hj⟩)]
          congr 1; dsimp only [X]; ring
    have hconst_sum :
        (∑ _z : G.State ⟨j.val + 1, hj⟩, 13 * iotaParam G T / visitCountPos pre (⟨j, w⟩, b)) =
        13 * X := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [layerCard, X]; ring
    calc
      (∑ z : G.State ⟨j.val + 1, hj⟩, |P'.p j hj w b z - P.p j hj w b z|)
          ≤ ∑ z : G.State ⟨j.val + 1, hj⟩,
              (6 * Real.sqrt (P.p j hj w b z * iotaParam G T / visitCountPos pre (⟨j, w⟩, b)) +
               13 * iotaParam G T / visitCountPos pre (⟨j, w⟩, b)) :=
        Finset.sum_le_sum fun z _ => hpt z
      _ = 6 * (∑ z : G.State ⟨j.val + 1, hj⟩,
              Real.sqrt (P.p j hj w b z * iotaParam G T / visitCountPos pre (⟨j, w⟩, b))) +
          (∑ _z : G.State ⟨j.val + 1, hj⟩, 13 * iotaParam G T / visitCountPos pre (⟨j, w⟩, b)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 6 * Real.sqrt X + 13 * X := by rw [hconst_sum]; linarith
  -- Combine via min(2, 6√X + 13 X) ≤ 6√X + √(26 X) ≤ 12 √X
  have hmin : (∑ z : G.State ⟨j.val + 1, hj⟩, |P'.p j hj w b z - P.p j hj w b z|) ≤
      min 2 (6 * Real.sqrt X + 13 * X) := le_min hle2 hle_bern
  have hcomb := min_two_add_le (by positivity : 0 ≤ 6 * Real.sqrt X) (by positivity : 0 ≤ 13 * X)
  have h26 : Real.sqrt (2 * (13 * X)) ≤ 6 * Real.sqrt X := by
    have hEq : 2 * (13 * X) = 26 * X := by ring
    rw [hEq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 26)]
    have hs26 : Real.sqrt 26 ≤ 6 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    exact mul_le_mul_of_nonneg_right hs26 (Real.sqrt_nonneg X)
  linarith

-- ============================================================================
-- Shared Per-Episode J_t and Second-Order Cross-Layer Pair Sum
-- ============================================================================

def perEpJ (G : LayeredSpec) (T : ℕ) (p : Policy G) (P : Kernel G)
    {m : ℕ} (pre : TrajSeq G m) : ℝ :=
  ∑ k : Fin G.H,
    if hk : k.val + 1 < G.H then
      ∑ u : G.State k, ∑ a : G.Act,
        saOcc p P (⟨k, u⟩, a) *
        (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
        visitCountPos pre (⟨k, u⟩, a)
    else 0

lemma perEpJ_nonneg {G : LayeredSpec} {T : ℕ} (hT2 : 2 ≤ T)
    (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (p : Policy G) (P : Kernel G) {m : ℕ} (pre : TrajSeq G m) :
    0 ≤ perEpJ G T p P pre := by
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hiota8 : 8 < iotaParam G T := hlog.2.1
  have hiota_nn : 0 ≤ iotaParam G T := by linarith
  unfold perEpJ
  refine Finset.sum_nonneg fun k _ => ?_
  by_cases hk : k.val + 1 < G.H
  · rw [dif_pos hk]
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
      div_nonneg (mul_nonneg (mul_nonneg (saOcc_nonneg p P _) (by positivity)) hiota_nn)
        (le_of_lt (visitCountPos_pos pre _))
  · rw [dif_neg hk]

lemma expectedJ_eq_sum_perEpJ {G : LayeredSpec} {T : ℕ}
    (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T) :
    expectedJ G T L P adv =
    ∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, perEpJ G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) := rfl

def secondOrderPairTerm (G : LayeredSpec) (T : ℕ) (p : Policy G) (P : Kernel G)
    {m : ℕ} (pre : TrajSeq G m) (k j : Fin G.H) (hkj : k.val < j.val ∧ j.val + 1 < G.H) : ℝ :=
  have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hkj.1 (lt_trans (Nat.lt_succ_self _) hkj.2)
  ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
    ∑ w : G.State j, ∑ b : G.Act,
      saOcc p P (⟨k, u⟩, a) *
      Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
      reachSA p P (k.val + 1) hk1 v (⟨j, w⟩, b) *
      Real.sqrt ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
        visitCountPos pre (⟨j, w⟩, b))

def secondOrderPairSum (G : LayeredSpec) (T : ℕ) (p : Policy G) (P : Kernel G)
    {m : ℕ} (pre : TrajSeq G m) : ℝ :=
  ∑ k : Fin G.H, ∑ j : Fin G.H,
    if hkj : k.val < j.val ∧ j.val + 1 < G.H then
      secondOrderPairTerm G T p P pre k j hkj
    else 0

lemma secondOrderPairTerm_nonneg {G : LayeredSpec} {T : ℕ} (p : Policy G) (P : Kernel G)
    {m : ℕ} (pre : TrajSeq G m) (k j : Fin G.H) (hkj : k.val < j.val ∧ j.val + 1 < G.H) :
    0 ≤ secondOrderPairTerm G T p P pre k j hkj := by
  unfold secondOrderPairTerm
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun b _ => ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (saOcc_nonneg p P _) (Real.sqrt_nonneg _))
    (reachSA_nonneg p P _ _ _ _)) (Real.sqrt_nonneg _)

-- Expected bound on a single pair (k < j) of secondOrderPairTerm
private lemma expected_secondOrderPairTerm_le {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T)
    (k j : Fin G.H) (hkj : k.val < j.val ∧ j.val + 1 < G.H) :
    have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hkj.1 (lt_trans (Nat.lt_succ_self _) hkj.2)
    (∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, secondOrderPairTerm G T (onlinePolicy L adv t τs) P
        (seqPrefix (le_of_lt t.isLt) τs) k j hkj) ≤
      60 * (numActions G : ℝ) * (Real.log T) ^ 2 *
        Real.sqrt ((layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ)) *
        Real.sqrt ((layerCard G j : ℝ) * (layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ)) := by
  intro hk1
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hiota8 : 8 < iotaParam G T := hlog.2.1
  have hiota_nn : 0 ≤ iotaParam G T := by linarith
  have hLpos : 0 < Real.log T := by linarith [hlog.1]
  -- Define product index type for a single flat Cauchy-Schwarz
  let Idx := (TrajSeq G T × Fin T) × ((G.State k × G.Act) × G.State ⟨k.val + 1, hk1⟩) ×
    (G.State j × G.Act)
  let F : Idx → ℝ := fun q =>
    let τs := q.1.1; let t := q.1.2
    let u := q.2.1.1.1; let a := q.2.1.1.2; let v := q.2.1.2
    let w := q.2.2.1; let b := q.2.2.2
    let pt := onlinePolicy L adv t τs
    let pre := seqPrefix (le_of_lt t.isLt) τs
    Real.sqrt (onlineProb L P adv τs *
      (saOcc pt P (⟨k, u⟩, a) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
      reachSA pt P (k.val + 1) hk1 v (⟨j, w⟩, b))
  let Hfun : Idx → ℝ := fun q =>
    let τs := q.1.1; let t := q.1.2
    let u := q.2.1.1.1; let a := q.2.1.1.2; let v := q.2.1.2
    let w := q.2.2.1; let b := q.2.2.2
    let pt := onlinePolicy L adv t τs
    let pre := seqPrefix (le_of_lt t.isLt) τs
    Real.sqrt (onlineProb L P adv τs *
      saOcc pt P (⟨k, u⟩, a) * P.p k hk1 u a v *
      reachSA pt P (k.val + 1) hk1 v (⟨j, w⟩, b) *
      ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T / visitCountPos pre (⟨j, w⟩, b)))
  -- Show LHS = ∑ q : Idx, F q * Hfun q
  have hLHS :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, secondOrderPairTerm G T (onlinePolicy L adv t τs) P
          (seqPrefix (le_of_lt t.isLt) τs) k j hkj) =
      ∑ q : Idx, F q * Hfun q := by
    simp only [Idx, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro τs _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _
    unfold secondOrderPairTerm
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
    dsimp only [F, Hfun]
    set prob := onlineProb L P adv τs
    set occ := saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a)
    set pv := P.p k hk1 u a v
    set rch := reachSA (onlinePolicy L adv t τs) P (k.val + 1) hk1 v (⟨j, w⟩, b)
    set nu := visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)
    set nw := visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨j, w⟩, b)
    have hprob : 0 ≤ prob := onlineProb_nonneg L P adv τs
    have hocc : 0 ≤ occ := saOcc_nonneg _ P _
    have hpv : 0 ≤ pv := P.nonneg k hk1 u a v
    have hrch : 0 ≤ rch := reachSA_nonneg _ P _ _ _ _
    have hnu : 0 < nu := visitCountPos_pos _ _
    have hnw : 0 < nw := visitCountPos_pos _ _
    have h1 : 0 ≤ prob * (occ * iotaParam G T / nu) * rch := by positivity
    have h2 : 0 ≤ prob * occ * pv * rch * ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T / nw) := by
      positivity
    rw [← Real.sqrt_mul h1]
    have hprod_eq :
        (prob * (occ * iotaParam G T / nu) * rch) *
          (prob * occ * pv * rch * ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T / nw)) =
        (prob * occ * rch) ^ 2 *
          ((pv * iotaParam G T / nu) * ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T / nw)) := by
      ring
    rw [hprod_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ prob * occ * rch),
        Real.sqrt_mul (by positivity : 0 ≤ pv * iotaParam G T / nu)]
    ring
  -- Bound ∑ F^2 via sum_reachSA_eq_one and expectedJ_layer_bound k
  have hF2 : (∑ q : Idx, (F q) ^ 2) ≤
      60 * (layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ) *
        (numActions G : ℝ) * (Real.log T) ^ 2 := by
    have hEq : (∑ q : Idx, (F q) ^ 2) =
        ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ u : G.State k, ∑ a : G.Act,
            saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
            (layerCard G ⟨k.val + 1, hk1⟩ : ℝ) * iotaParam G T /
            visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a) := by
      simp only [Idx, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro τs _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      have hv_sum : ∀ v : G.State ⟨k.val + 1, hk1⟩,
          (∑ w : G.State j, ∑ b : G.Act, (F ((τs, t), ((u, a), v), (w, b))) ^ 2) =
          onlineProb L P adv τs *
            (saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) * iotaParam G T /
              visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) := by
        intro v
        have hsq : ∀ w b, (F ((τs, t), ((u, a), v), (w, b))) ^ 2 =
            (onlineProb L P adv τs *
              (saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) * iotaParam G T /
                visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a))) *
            reachSA (onlinePolicy L adv t τs) P (k.val + 1) hk1 v (⟨j, w⟩, b) := by
          intro w b
          dsimp only [F]
          exact Real.sq_sqrt (mul_nonneg (mul_nonneg (onlineProb_nonneg L P adv τs)
            (div_nonneg (mul_nonneg (saOcc_nonneg _ P _) hiota_nn) (le_of_lt (visitCountPos_pos _ _))))
            (reachSA_nonneg _ P _ _ _ _))
        simp_rw [hsq, ← Finset.mul_sum]
        rw [sum_reachSA_eq_one _ P j (k.val + 1) hk1 hkj.1 v, mul_one]
      rw [Finset.sum_congr rfl fun v _ => hv_sum v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [layerCard]; ring
    rw [hEq]
    exact expectedJ_layer_bound hT2 hTS hTA L P adv k hk1
  -- Bound ∑ Hfun^2 via sum_occ_reachSA_eq_saOcc and expectedJ_layer_bound j
  have hH2 : (∑ q : Idx, (Hfun q) ^ 2) ≤
      60 * (layerCard G j : ℝ) * (layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) *
        (numActions G : ℝ) * (Real.log T) ^ 2 := by
    have hEq : (∑ q : Idx, (Hfun q) ^ 2) =
        ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ w : G.State j, ∑ b : G.Act,
            saOcc (onlinePolicy L adv t τs) P (⟨j, w⟩, b) *
            (layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
            visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨j, w⟩, b) := by
      simp only [Idx, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro τs _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      -- Swap sums so (w, b) are outer and (u, a, v) are inner
      have hswap :
          (∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
            ∑ w : G.State j, ∑ b : G.Act, (Hfun ((τs, t), ((u, a), v), (w, b))) ^ 2) =
          ∑ w : G.State j, ∑ b : G.Act,
            ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
              (Hfun ((τs, t), ((u, a), v), (w, b))) ^ 2 := by
        conv_lhs => arg 2; ext u; arg 2; ext a; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w _
        conv_lhs => arg 2; ext u; arg 2; ext a; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hswap, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      have hsq : ∀ u a v, (Hfun ((τs, t), ((u, a), v), (w, b))) ^ 2 =
          (saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) * P.p k hk1 u a v *
            reachSA (onlinePolicy L adv t τs) P (k.val + 1) hk1 v (⟨j, w⟩, b)) *
          (onlineProb L P adv τs *
            ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
              visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨j, w⟩, b))) := by
        intro u a v
        dsimp only [Hfun]
        rw [Real.sq_sqrt]
        · ring
        · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (onlineProb_nonneg L P adv τs)
            (saOcc_nonneg _ P _)) (P.nonneg k hk1 u a v)) (reachSA_nonneg _ P _ _ _ _))
            (div_nonneg (mul_nonneg (by positivity) hiota_nn) (le_of_lt (visitCountPos_pos _ _)))
      simp_rw [hsq, ← Finset.sum_mul]
      rw [sum_occ_reachSA_eq_saOcc _ P k hk1 (⟨j, w⟩, b) hkj.1]
      ring
    rw [hEq]
    exact expectedJ_layer_bound hT2 hTS hTA L P adv j hkj.2
  -- Combine via Cauchy-Schwarz
  rw [hLHS]
  calc
    (∑ q : Idx, F q * Hfun q)
        ≤ Real.sqrt (∑ q : Idx, (F q) ^ 2) * Real.sqrt (∑ q : Idx, (Hfun q) ^ 2) :=
      sum_mul_le_sqrt_mul_sqrt Finset.univ F Hfun
    _ ≤ Real.sqrt (60 * (layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ) *
            (numActions G : ℝ) * (Real.log T) ^ 2) *
        Real.sqrt (60 * (layerCard G j : ℝ) * (layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) *
            (numActions G : ℝ) * (Real.log T) ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hF2) (Real.sqrt_le_sqrt hH2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 60 * (numActions G : ℝ) * (Real.log T) ^ 2 *
          Real.sqrt ((layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ)) *
          Real.sqrt ((layerCard G j : ℝ) * (layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ)) := by
      have h1 : 60 * (layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ) *
          (numActions G : ℝ) * (Real.log T) ^ 2 =
          (60 * (numActions G : ℝ) * (Real.log T) ^ 2) *
          ((layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ)) := by ring
      have h2 : 60 * (layerCard G j : ℝ) * (layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) *
          (numActions G : ℝ) * (Real.log T) ^ 2 =
          (60 * (numActions G : ℝ) * (Real.log T) ^ 2) *
          ((layerCard G j : ℝ) * (layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ)) := by ring
      have hs1 : Real.sqrt (60 * (layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ) *
          (numActions G : ℝ) * (Real.log T) ^ 2) =
          Real.sqrt (60 * (numActions G : ℝ) * (Real.log T) ^ 2) *
          Real.sqrt ((layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ)) := by
        rw [h1, Real.sqrt_mul (by positivity)]
      have hs2 : Real.sqrt (60 * (layerCard G j : ℝ) * (layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) *
          (numActions G : ℝ) * (Real.log T) ^ 2) =
          Real.sqrt (60 * (numActions G : ℝ) * (Real.log T) ^ 2) *
          Real.sqrt ((layerCard G j : ℝ) * (layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ)) := by
        rw [h2, Real.sqrt_mul (by positivity)]
      rw [hs1, hs2]
      have hmul_sq :
          Real.sqrt (60 * (numActions G : ℝ) * (Real.log T) ^ 2) *
          Real.sqrt (60 * (numActions G : ℝ) * (Real.log T) ^ 2) =
          60 * (numActions G : ℝ) * (Real.log T) ^ 2 :=
        Real.mul_self_sqrt (by positivity)
      calc
        Real.sqrt (60 * (numActions G : ℝ) * (Real.log T) ^ 2) *
            Real.sqrt ((layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ)) *
            (Real.sqrt (60 * (numActions G : ℝ) * (Real.log T) ^ 2) *
              Real.sqrt ((layerCard G j : ℝ) * (layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ)))
            = (Real.sqrt (60 * (numActions G : ℝ) * (Real.log T) ^ 2) *
               Real.sqrt (60 * (numActions G : ℝ) * (Real.log T) ^ 2)) *
              Real.sqrt ((layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ)) *
              Real.sqrt ((layerCard G j : ℝ) * (layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ)) := by ring
        _ = _ := by rw [hmul_sq]

lemma expected_secondOrderPairSum_le {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T) :
    (∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, secondOrderPairSum G T (onlinePolicy L adv t τs) P
        (seqPrefix (le_of_lt t.isLt) τs)) ≤
      30 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 := by
  have hswap :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, secondOrderPairSum G T (onlinePolicy L adv t τs) P
          (seqPrefix (le_of_lt t.isLt) τs)) =
      ∑ k : Fin G.H, ∑ j : Fin G.H,
        if hkj : k.val < j.val ∧ j.val + 1 < G.H then
          ∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ∑ t : Fin T, secondOrderPairTerm G T (onlinePolicy L adv t τs) P
              (seqPrefix (le_of_lt t.isLt) τs) k j hkj
        else 0 := by
    have h1 : ∀ τs : TrajSeq G T,
        onlineProb L P adv τs *
          (∑ t : Fin T, secondOrderPairSum G T (onlinePolicy L adv t τs) P
            (seqPrefix (le_of_lt t.isLt) τs)) =
        ∑ k : Fin G.H, ∑ j : Fin G.H,
          if hkj : k.val < j.val ∧ j.val + 1 < G.H then
            onlineProb L P adv τs *
              ∑ t : Fin T, secondOrderPairTerm G T (onlinePolicy L adv t τs) P
                (seqPrefix (le_of_lt t.isLt) τs) k j hkj
          else 0 := by
      intro τs
      unfold secondOrderPairSum
      rw [Finset.sum_comm]
      conv_lhs => arg 2; arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      by_cases hkj : k.val < j.val ∧ j.val + 1 < G.H
      · simp only [dif_pos hkj]
      · simp only [dif_neg hkj, Finset.sum_const_zero, mul_zero]
    rw [Finset.sum_congr rfl fun τs _ => h1 τs]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    by_cases hkj : k.val < j.val ∧ j.val + 1 < G.H
    · simp only [dif_pos hkj]
    · simp only [dif_neg hkj, Finset.sum_const_zero]
  rw [hswap]
  calc
    _ ≤ ∑ k : Fin G.H, ∑ j : Fin G.H,
          if hkj : k.val < j.val ∧ j.val + 1 < G.H then
            60 * (numActions G : ℝ) * (Real.log T) ^ 2 *
              Real.sqrt ((layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, lt_of_le_of_lt hkj.1 (lt_trans (Nat.lt_succ_self _) hkj.2)⟩ : ℝ)) *
              Real.sqrt ((layerCard G j : ℝ) * (layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ))
          else 0 := by
      apply Finset.sum_le_sum; intro k _
      apply Finset.sum_le_sum; intro j _
      by_cases hkj : k.val < j.val ∧ j.val + 1 < G.H
      · rw [dif_pos hkj, dif_pos hkj]
        exact expected_secondOrderPairTerm_le hT2 hTS hTA L P adv k j hkj
      · rw [dif_neg hkj, dif_neg hkj]
    _ = 60 * (numActions G : ℝ) * (Real.log T) ^ 2 *
        (∑ k : Fin G.H, ∑ j : Fin G.H,
          if hkj : k.val < j.val ∧ j.val + 1 < G.H then
            Real.sqrt ((layerCard G k : ℝ) * (layerCard G ⟨k.val + 1, lt_of_le_of_lt hkj.1 (lt_trans (Nat.lt_succ_self _) hkj.2)⟩ : ℝ)) *
            Real.sqrt ((layerCard G j : ℝ) * (layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ))
          else 0) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    _ ≤ 60 * (numActions G : ℝ) * (Real.log T) ^ 2 * ((totalStates G : ℝ) ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hpair := sum_adj_sqrt_pair_le (fun k : Fin G.H => (layerCard G k : ℝ))
        (fun k => by positivity)
      have hSsum : (∑ k : Fin G.H, (layerCard G k : ℝ)) = (totalStates G : ℝ) := by
        rw [totalStates_eq_sum, Nat.cast_sum]
      rwa [hSsum] at hpair
    _ = 30 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 := by ring

-- ============================================================================
-- Lemma 6 (Pillar A): Definitions D1_centered, D2_width, T2_bar
-- ============================================================================

def muReach {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act) (s : FullState G) : ℝ :=
  ∑ v : G.State ⟨k.val + 1, hk⟩, P.p k hk u a v * reachState p P (k.val + 1) hk v s.1 s.2

lemma muReach_nonneg {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act) (s : FullState G) :
    0 ≤ muReach p P k hk u a s :=
  Finset.sum_nonneg fun v _ => mul_nonneg (P.nonneg k hk u a v) (reachState_nonneg p P _ hk v s.1 s.2)

lemma sum_muReach_eq_one {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act)
    (h : Fin G.H) (hkh : k.val < h.val) :
    (∑ s : G.State h, muReach p P k hk u a ⟨h, s⟩) = 1 := by
  unfold muReach
  rw [Finset.sum_comm]
  have h1 : ∀ v : G.State ⟨k.val + 1, hk⟩,
      (∑ s : G.State h, P.p k hk u a v * reachState p P (k.val + 1) hk v h s) = P.p k hk u a v := by
    intro v
    rw [← Finset.mul_sum, sum_reachState_eq_one p P h (k.val + 1) hk hkh v, mul_one]
  rw [Finset.sum_congr rfl fun v _ => h1 v, P.sum_one]

def D1_centered (G : LayeredSpec) (T : ℕ) (p : Policy G) (P : Kernel G)
    {m : ℕ} (pre : TrajSeq G m) (s : FullState G) : ℝ :=
  ∑ k : Fin G.H,
    if hk : k.val < s.1.val then
      have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk s.1.isLt
      ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
        saOcc p P (⟨k, u⟩, a) *
        Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
        |reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s|
    else 0

def D2_width (G : LayeredSpec) (T : ℕ) (p : Policy G) (P : Kernel G)
    {m : ℕ} (pre : TrajSeq G m) (s : FullState G) : ℝ :=
  ∑ k : Fin G.H,
    if hk : k.val < s.1.val then
      have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk s.1.isLt
      ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
        (saOcc p P (⟨k, u⟩, a) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
        (reachState p P (k.val + 1) hk1 v s.1 s.2 + muReach p P k hk1 u a s)
    else 0

def T2_bar (G : LayeredSpec) (T : ℕ) (p : Policy G) (P : Kernel G)
    {m : ℕ} (pre : TrajSeq G m) (s : FullState G) : ℝ :=
  (∑ k : Fin G.H,
    if hk : k.val < s.1.val then
      have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk s.1.isLt
      ∑ u : G.State k, ∑ a : G.Act,
        13 * saOcc p P (⟨k, u⟩, a) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ) * iotaParam G T /
          visitCountPos pre (⟨k, u⟩, a)
    else 0) +
  72 * ∑ k : Fin G.H, ∑ j : Fin G.H,
    if hkj : k.val < j.val ∧ j.val < s.1.val then
      have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hkj.1 (lt_trans hkj.2 s.1.isLt)
      have hj1 : j.val + 1 < G.H := lt_of_le_of_lt hkj.2 s.1.isLt
      ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
        ∑ w : G.State j, ∑ b : G.Act,
          saOcc p P (⟨k, u⟩, a) *
          Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
          reachSA p P (k.val + 1) hk1 v (⟨j, w⟩, b) *
          Real.sqrt ((layerCard G ⟨j.val + 1, hj1⟩ : ℝ) * iotaParam G T /
            visitCountPos pre (⟨j, w⟩, b))
    else 0

lemma D1_centered_nonneg {G : LayeredSpec} {T : ℕ} (p : Policy G) (P : Kernel G)
    {m : ℕ} (pre : TrajSeq G m) (s : FullState G) :
    0 ≤ D1_centered G T p P pre s := by
  unfold D1_centered
  refine Finset.sum_nonneg fun k _ => ?_
  by_cases hk : k.val < s.1.val
  · rw [dif_pos hk]
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (saOcc_nonneg p P _) (Real.sqrt_nonneg _)) (abs_nonneg _)
  · rw [dif_neg hk]

lemma D2_width_nonneg {G : LayeredSpec} {T : ℕ} (hT2 : 2 ≤ T)
    (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (p : Policy G) (P : Kernel G) {m : ℕ} (pre : TrajSeq G m) (s : FullState G) :
    0 ≤ D2_width G T p P pre s := by
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hiota8 : 8 < iotaParam G T := hlog.2.1
  have hiota_nn : 0 ≤ iotaParam G T := by linarith
  unfold D2_width
  refine Finset.sum_nonneg fun k _ => ?_
  by_cases hk : k.val < s.1.val
  · rw [dif_pos hk]
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun v _ =>
        mul_nonneg (div_nonneg (mul_nonneg (saOcc_nonneg p P _) hiota_nn)
          (le_of_lt (visitCountPos_pos pre _)))
          (add_nonneg (reachState_nonneg p P _ _ v s.1 s.2) (muReach_nonneg p P _ _ u a s))
  · rw [dif_neg hk]

lemma T2_bar_nonneg {G : LayeredSpec} {T : ℕ} (hT2 : 2 ≤ T)
    (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (p : Policy G) (P : Kernel G) {m : ℕ} (pre : TrajSeq G m) (s : FullState G) :
    0 ≤ T2_bar G T p P pre s := by
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hiota8 : 8 < iotaParam G T := hlog.2.1
  have hiota_nn : 0 ≤ iotaParam G T := by linarith
  unfold T2_bar
  apply add_nonneg
  · refine Finset.sum_nonneg fun k _ => ?_
    by_cases hk : k.val < s.1.val
    · rw [dif_pos hk]
      refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (saOcc_nonneg p P _))
          (by positivity)) hiota_nn) (le_of_lt (visitCountPos_pos pre _))
    · rw [dif_neg hk]
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => ?_)
    by_cases hkj : k.val < j.val ∧ j.val < s.1.val
    · rw [dif_pos hkj]
      refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (saOcc_nonneg p P _) (Real.sqrt_nonneg _))
            (reachSA_nonneg p P _ _ _ _)) (Real.sqrt_nonneg _)
    · rw [dif_neg hkj]

-- Lemma 6(1) core: state-occupancy difference bound for any P' ∈ P_t on E_t
lemma stateOcc_diff_decomp {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (p : Policy G) {P P' : Kernel G} {m : ℕ} {pre : TrajSeq G m}
    (hE : goodEventPrefix G T P m pre) (hP' : inBox (confBox G T pre) P') (s : FullState G) :
    |stateOccFull p P' s - stateOccFull p P s| ≤
      6 * D1_centered G T p P pre s + 13 * D2_width G T p P pre s + T2_bar G T p P pre s := by
  -- Express stateOccFull via valS0 on stateInd s.1 s.2 and apply forward_vdl_s0
  have hocc_P : stateOccFull p P s = valS0 p P (stateInd s.1 s.2) := by
    rw [stateOccFull, ← reachState_s0 p P s.1 s.2]; rfl
  have hocc_P' : stateOccFull p P' s = valS0 p P' (stateInd s.1 s.2) := by
    rw [stateOccFull, ← reachState_s0 p P' s.1 s.2]; rfl
  have hvdl := forward_vdl_s0 p P P' (stateInd s.1 s.2)
  rw [hocc_P', hocc_P, abs_sub_comm, hvdl]
  -- Drop layers k ≥ s.1.val where valAt (stateInd s.1 s.2) at k+1 vanishes
  have htrunc :
      (∑ k : Fin G.H,
        if hk : k.val + 1 < G.H then
          ∑ u : G.State k, ∑ a : G.Act, saOcc p P (⟨k, u⟩, a) *
            ∑ v : G.State ⟨k.val + 1, hk⟩,
              (P.p k hk u a v - P'.p k hk u a v) *
              valAt p P' (stateInd s.1 s.2) (k.val + 1) hk v
        else 0) =
      ∑ k : Fin G.H,
        if hk : k.val < s.1.val then
          have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk s.1.isLt
          ∑ u : G.State k, ∑ a : G.Act, saOcc p P (⟨k, u⟩, a) *
            ∑ v : G.State ⟨k.val + 1, hk1⟩,
              (P.p k hk1 u a v - P'.p k hk1 u a v) *
              ((reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s) +
               (reachState p P' (k.val + 1) hk1 v s.1 s.2 - reachState p P (k.val + 1) hk1 v s.1 s.2))
        else 0 := by
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : k.val < s.1.val
    · have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk s.1.isLt
      rw [dif_pos hk1, dif_pos hk]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro a _
      congr 1
      have hzero :
          (∑ v : G.State ⟨k.val + 1, hk1⟩,
            (P.p k hk1 u a v - P'.p k hk1 u a v) * muReach p P k hk1 u a s) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, P.sum_one, P'.sum_one, sub_self, zero_mul]
      have hsplit : ∀ v : G.State ⟨k.val + 1, hk1⟩,
          (P.p k hk1 u a v - P'.p k hk1 u a v) * valAt p P' (stateInd s.1 s.2) (k.val + 1) hk1 v =
          (P.p k hk1 u a v - P'.p k hk1 u a v) *
            ((reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s) +
             (reachState p P' (k.val + 1) hk1 v s.1 s.2 - reachState p P (k.val + 1) hk1 v s.1 s.2)) +
          (P.p k hk1 u a v - P'.p k hk1 u a v) * muReach p P k hk1 u a s := by
        intro v; dsimp only [reachState]; ring
      rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_add_distrib, hzero, add_zero]
    · rw [dif_neg hk]
      by_cases hk1 : k.val + 1 < G.H
      · rw [dif_pos hk1]
        apply Finset.sum_eq_zero; intro u _
        apply Finset.sum_eq_zero; intro a _
        rw [Finset.sum_eq_zero]
        · exact mul_zero _
        · intro v _
          have hval0 : valAt p P' (stateInd s.1 s.2) (k.val + 1) hk1 v = 0 := by
            apply valAt_eq_zero_of_lt p P' (stateInd s.1 s.2) (k.val + 1)
            · intro x hx
              dsimp only [stateInd]
              rw [if_neg]
              intro heq
              have hval : x.1.1.val = s.1.val := congrArg (fun z : Fin G.H => z.val) (congrArg Sigma.fst heq)
              omega
            · exact le_rfl
          rw [hval0, mul_zero]
      · rw [dif_neg hk1]
  rw [htrunc]
  -- Bound each layer k < s.1.val by the corresponding terms in 6 D1 + 13 D2 + T2_bar
  have hT2_split :
      6 * D1_centered G T p P pre s + 13 * D2_width G T p P pre s + T2_bar G T p P pre s =
      ∑ k : Fin G.H,
        if hk : k.val < s.1.val then
          have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk s.1.isLt
          (∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
            6 * saOcc p P (⟨k, u⟩, a) *
              Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
              |reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s|) +
          (∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
            13 * (saOcc p P (⟨k, u⟩, a) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
              (reachState p P (k.val + 1) hk1 v s.1 s.2 + muReach p P k hk1 u a s)) +
          (∑ u : G.State k, ∑ a : G.Act,
            13 * saOcc p P (⟨k, u⟩, a) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a)) +
          (∑ j : Fin G.H,
            if hkj : k.val < j.val ∧ j.val < s.1.val then
              have hj1 : j.val + 1 < G.H := lt_of_le_of_lt hkj.2 s.1.isLt
              ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
                ∑ w : G.State j, ∑ b : G.Act,
                  72 * saOcc p P (⟨k, u⟩, a) *
                  Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
                  reachSA p P (k.val + 1) hk1 v (⟨j, w⟩, b) *
                  Real.sqrt ((layerCard G ⟨j.val + 1, hj1⟩ : ℝ) * iotaParam G T /
                    visitCountPos pre (⟨j, w⟩, b))
            else 0)
        else 0 := by
    unfold D1_centered D2_width T2_bar
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : k.val < s.1.val
    · rw [dif_pos hk, dif_pos hk, dif_pos hk, dif_pos hk]
      have h1 : 6 * (∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, lt_of_le_of_lt hk s.1.isLt⟩,
          saOcc p P (⟨k, u⟩, a) *
          Real.sqrt (P.p k (lt_of_le_of_lt hk s.1.isLt) u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
          |reachState p P (k.val + 1) (lt_of_le_of_lt hk s.1.isLt) v s.1 s.2 -
            muReach p P k (lt_of_le_of_lt hk s.1.isLt) u a s|) =
          ∑ u, ∑ a, ∑ v,
            6 * saOcc p P (⟨k, u⟩, a) *
            Real.sqrt (P.p k (lt_of_le_of_lt hk s.1.isLt) u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
            |reachState p P (k.val + 1) (lt_of_le_of_lt hk s.1.isLt) v s.1 s.2 -
              muReach p P k (lt_of_le_of_lt hk s.1.isLt) u a s| := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
      have h2 : 13 * (∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, lt_of_le_of_lt hk s.1.isLt⟩,
          (saOcc p P (⟨k, u⟩, a) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
          (reachState p P (k.val + 1) (lt_of_le_of_lt hk s.1.isLt) v s.1 s.2 +
            muReach p P k (lt_of_le_of_lt hk s.1.isLt) u a s)) =
          ∑ u, ∑ a, ∑ v,
            13 * (saOcc p P (⟨k, u⟩, a) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
            (reachState p P (k.val + 1) (lt_of_le_of_lt hk s.1.isLt) v s.1 s.2 +
              muReach p P k (lt_of_le_of_lt hk s.1.isLt) u a s) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
      have h4 : 72 * (∑ j : Fin G.H,
          if hkj : k.val < j.val ∧ j.val < s.1.val then
            ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, lt_of_le_of_lt hkj.1 (lt_trans hkj.2 s.1.isLt)⟩,
              ∑ w : G.State j, ∑ b : G.Act,
                saOcc p P (⟨k, u⟩, a) *
                Real.sqrt (P.p k (lt_of_le_of_lt hkj.1 (lt_trans hkj.2 s.1.isLt)) u a v * iotaParam G T /
                  visitCountPos pre (⟨k, u⟩, a)) *
                reachSA p P (k.val + 1) (lt_of_le_of_lt hkj.1 (lt_trans hkj.2 s.1.isLt)) v (⟨j, w⟩, b) *
                Real.sqrt ((layerCard G ⟨j.val + 1, lt_of_le_of_lt hkj.2 s.1.isLt⟩ : ℝ) * iotaParam G T /
                  visitCountPos pre (⟨j, w⟩, b))
          else 0) =
          ∑ j : Fin G.H,
            if hkj : k.val < j.val ∧ j.val < s.1.val then
              ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, lt_of_le_of_lt hk s.1.isLt⟩,
                ∑ w : G.State j, ∑ b : G.Act,
                  72 * saOcc p P (⟨k, u⟩, a) *
                  Real.sqrt (P.p k (lt_of_le_of_lt hk s.1.isLt) u a v * iotaParam G T /
                    visitCountPos pre (⟨k, u⟩, a)) *
                  reachSA p P (k.val + 1) (lt_of_le_of_lt hk s.1.isLt) v (⟨j, w⟩, b) *
                  Real.sqrt ((layerCard G ⟨j.val + 1, lt_of_le_of_lt hkj.2 s.1.isLt⟩ : ℝ) * iotaParam G T /
                    visitCountPos pre (⟨j, w⟩, b))
            else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        by_cases hkj : k.val < j.val ∧ j.val < s.1.val
        · rw [dif_pos hkj, dif_pos hkj]
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
        · rw [dif_neg hkj, dif_neg hkj, mul_zero]
      rw [h1, h2, h4]; ring
    · rw [dif_neg hk, dif_neg hk, dif_neg hk, dif_neg hk]
      have h0 : (∑ j : Fin G.H,
          if hkj : k.val < j.val ∧ j.val < s.1.val then
            ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, lt_of_le_of_lt hkj.1 (lt_trans hkj.2 s.1.isLt)⟩,
              ∑ w : G.State j, ∑ b : G.Act,
                saOcc p P (⟨k, u⟩, a) *
                Real.sqrt (P.p k (lt_of_le_of_lt hkj.1 (lt_trans hkj.2 s.1.isLt)) u a v * iotaParam G T /
                  visitCountPos pre (⟨k, u⟩, a)) *
                reachSA p P (k.val + 1) (lt_of_le_of_lt hkj.1 (lt_trans hkj.2 s.1.isLt)) v (⟨j, w⟩, b) *
                Real.sqrt ((layerCard G ⟨j.val + 1, lt_of_le_of_lt hkj.2 s.1.isLt⟩ : ℝ) * iotaParam G T /
                  visitCountPos pre (⟨j, w⟩, b))
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        rw [dif_neg (fun hkj => hk (lt_trans hkj.1 hkj.2))]
      rw [h0]; ring
  rw [hT2_split]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
  by_cases hk : k.val < s.1.val
  · have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk s.1.isLt
    rw [dif_pos hk, dif_pos hk]
    -- Bound each (u, a, v) term and sum
    have hq_diff : ∀ v : G.State ⟨k.val + 1, hk1⟩,
        |reachState p P' (k.val + 1) hk1 v s.1 s.2 - reachState p P (k.val + 1) hk1 v s.1 s.2| ≤
        12 * ∑ j : Fin G.H,
          if hkj : k.val < j.val ∧ j.val < s.1.val then
            have hj1 : j.val + 1 < G.H := lt_of_le_of_lt hkj.2 s.1.isLt
            ∑ w : G.State j, ∑ b : G.Act,
              reachSA p P (k.val + 1) hk1 v (⟨j, w⟩, b) *
              Real.sqrt ((layerCard G ⟨j.val + 1, hj1⟩ : ℝ) * iotaParam G T /
                visitCountPos pre (⟨j, w⟩, b))
          else 0 := by
      intro v
      rw [abs_sub_comm]
      dsimp only [reachState]
      rw [forward_vdl_general p P P' (stateInd s.1 s.2) (k.val + 1) hk1 v, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      by_cases hkj : k.val < j.val ∧ j.val < s.1.val
      · have hj1 : j.val + 1 < G.H := lt_of_le_of_lt hkj.2 s.1.isLt
        have hcond : k.val + 1 ≤ j.val ∧ j.val + 1 < G.H := ⟨hkj.1, hj1⟩
        rw [dif_pos hcond, dif_pos hkj, Finset.mul_sum]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun w _ => ?_)
        rw [Finset.mul_sum]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
        rw [abs_mul, abs_of_nonneg (reachSA_nonneg p P (k.val + 1) hk1 v (⟨j, w⟩, b))]
        have hinner :
            |∑ z : G.State ⟨j.val + 1, hj1⟩,
              (P.p j hj1 w b z - P'.p j hj1 w b z) *
              valAt p P' (stateInd s.1 s.2) (j.val + 1) hj1 z| ≤
            12 * Real.sqrt ((layerCard G ⟨j.val + 1, hj1⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨j, w⟩, b)) := by
          calc
            _ ≤ ∑ z : G.State ⟨j.val + 1, hj1⟩,
                  |(P.p j hj1 w b z - P'.p j hj1 w b z) *
                    valAt p P' (stateInd s.1 s.2) (j.val + 1) hj1 z| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ z : G.State ⟨j.val + 1, hj1⟩, |P'.p j hj1 w b z - P.p j hj1 w b z| := by
              apply Finset.sum_le_sum; intro z _
              rw [abs_mul, abs_sub_comm]
              have hle1 : |valAt p P' (stateInd s.1 s.2) (j.val + 1) hj1 z| ≤ 1 := by
                change |reachState p P' (j.val + 1) hj1 z s.1 s.2| ≤ 1
                rw [abs_of_nonneg (reachState_nonneg p P' (j.val + 1) hj1 z s.1 s.2)]
                exact reachState_le_one p P' (j.val + 1) hj1 s.1 hkj.2 z s.2
              calc |P'.p j hj1 w b z - P.p j hj1 w b z| * |valAt p P' (stateInd s.1 s.2) (j.val + 1) hj1 z|
                  ≤ |P'.p j hj1 w b z - P.p j hj1 w b z| * 1 :=
                    mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
                _ = |P'.p j hj1 w b z - P.p j hj1 w b z| := mul_one _
            _ ≤ 12 * Real.sqrt ((layerCard G ⟨j.val + 1, hj1⟩ : ℝ) * iotaParam G T /
                  visitCountPos pre (⟨j, w⟩, b)) :=
              goodEvent_kernel_l1_diff hT2 hTS hTA hE hP' j hj1 w b
        have hmul := mul_le_mul_of_nonneg_left hinner
          (reachSA_nonneg p P (k.val + 1) hk1 v (⟨j, w⟩, b))
        linarith
      · rw [dif_neg hkj, mul_zero]
        by_cases hcond : k.val + 1 ≤ j.val ∧ j.val + 1 < G.H
        · rw [dif_pos hcond]
          have hge : s.1.val ≤ j.val := by omega
          have hzero :
              (∑ w : G.State j, ∑ b : G.Act,
                reachSA p P (k.val + 1) hk1 v (⟨j, w⟩, b) *
                  ∑ z : G.State ⟨j.val + 1, hcond.2⟩,
                    (P.p j hcond.2 w b z - P'.p j hcond.2 w b z) *
                    valAt p P' (stateInd s.1 s.2) (j.val + 1) hcond.2 z) = 0 := by
            apply Finset.sum_eq_zero; intro w _
            apply Finset.sum_eq_zero; intro b _
            rw [Finset.sum_eq_zero]
            · exact mul_zero _
            · intro z _
              have hval0 : valAt p P' (stateInd s.1 s.2) (j.val + 1) hcond.2 z = 0 := by
                apply valAt_eq_zero_of_lt p P' (stateInd s.1 s.2) (j.val + 1)
                · intro x hx
                  dsimp only [stateInd]
                  rw [if_neg]
                  intro heq
                  have hval : x.1.1.val = s.1.val :=
                    congrArg (fun z : Fin G.H => z.val) (congrArg Sigma.fst heq)
                  omega
                · exact le_rfl
              rw [hval0, mul_zero]
          rw [hzero, abs_zero]
        · rw [dif_neg hcond, abs_zero]
    -- Also |q_{P'} - q_P| ≤ 1
    have hq_le1 : ∀ v : G.State ⟨k.val + 1, hk1⟩,
        |reachState p P' (k.val + 1) hk1 v s.1 s.2 - reachState p P (k.val + 1) hk1 v s.1 s.2| ≤ 1 := by
      intro v
      have h10 := reachState_nonneg p P' (k.val + 1) hk1 v s.1 s.2
      have h11 := reachState_le_one p P' (k.val + 1) hk1 s.1 hk v s.2
      have h20 := reachState_nonneg p P (k.val + 1) hk1 v s.1 s.2
      have h21 := reachState_le_one p P (k.val + 1) hk1 s.1 hk v s.2
      rw [abs_le]; constructor <;> linarith
    -- Rewrite the 4 sums on RHS into a single ∑ u, ∑ a, ∑ v sum
    have hRHS_eq :
        (∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
          6 * saOcc p P (⟨k, u⟩, a) *
            Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
            |reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s|) +
        (∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
          13 * (saOcc p P (⟨k, u⟩, a) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
            (reachState p P (k.val + 1) hk1 v s.1 s.2 + muReach p P k hk1 u a s)) +
        (∑ u : G.State k, ∑ a : G.Act,
          13 * saOcc p P (⟨k, u⟩, a) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ) * iotaParam G T /
            visitCountPos pre (⟨k, u⟩, a)) +
        (∑ j : Fin G.H,
          if hkj : k.val < j.val ∧ j.val < s.1.val then
            have hj1 : j.val + 1 < G.H := lt_of_le_of_lt hkj.2 s.1.isLt
            ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
              ∑ w : G.State j, ∑ b : G.Act,
                72 * saOcc p P (⟨k, u⟩, a) *
                Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
                reachSA p P (k.val + 1) hk1 v (⟨j, w⟩, b) *
                Real.sqrt ((layerCard G ⟨j.val + 1, hj1⟩ : ℝ) * iotaParam G T /
                  visitCountPos pre (⟨j, w⟩, b))
          else 0) =
        ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
          saOcc p P (⟨k, u⟩, a) *
          ((6 * Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a))) *
            |reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s| +
           (13 * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
            (reachState p P (k.val + 1) hk1 v s.1 s.2 + muReach p P k hk1 u a s) +
           (13 * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) +
           (6 * Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a))) *
            (12 * ∑ j : Fin G.H,
              if hkj : k.val < j.val ∧ j.val < s.1.val then
                have hj1 : j.val + 1 < G.H := lt_of_le_of_lt hkj.2 s.1.isLt
                ∑ w : G.State j, ∑ b : G.Act,
                  reachSA p P (k.val + 1) hk1 v (⟨j, w⟩, b) *
                  Real.sqrt ((layerCard G ⟨j.val + 1, hj1⟩ : ℝ) * iotaParam G T /
                    visitCountPos pre (⟨j, w⟩, b))
              else 0)) := by
      have h3 :
          (∑ u : G.State k, ∑ a : G.Act,
            13 * saOcc p P (⟨k, u⟩, a) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a)) =
          ∑ u : G.State k, ∑ a : G.Act, ∑ _v : G.State ⟨k.val + 1, hk1⟩,
            saOcc p P (⟨k, u⟩, a) * (13 * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) := by
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [layerCard]; ring
      have h4 :
          (∑ j : Fin G.H,
            if hkj : k.val < j.val ∧ j.val < s.1.val then
              have hj1 : j.val + 1 < G.H := lt_of_le_of_lt hkj.2 s.1.isLt
              ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
                ∑ w : G.State j, ∑ b : G.Act,
                  72 * saOcc p P (⟨k, u⟩, a) *
                  Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
                  reachSA p P (k.val + 1) hk1 v (⟨j, w⟩, b) *
                  Real.sqrt ((layerCard G ⟨j.val + 1, hj1⟩ : ℝ) * iotaParam G T /
                    visitCountPos pre (⟨j, w⟩, b))
            else 0) =
          ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
            saOcc p P (⟨k, u⟩, a) *
            (6 * Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a))) *
            (12 * ∑ j : Fin G.H,
              if hkj : k.val < j.val ∧ j.val < s.1.val then
                have hj1 : j.val + 1 < G.H := lt_of_le_of_lt hkj.2 s.1.isLt
                ∑ w : G.State j, ∑ b : G.Act,
                  reachSA p P (k.val + 1) hk1 v (⟨j, w⟩, b) *
                  Real.sqrt ((layerCard G ⟨j.val + 1, hj1⟩ : ℝ) * iotaParam G T /
                    visitCountPos pre (⟨j, w⟩, b))
              else 0) := by
        symm
        have hpush : ∀ u a v,
            saOcc p P (⟨k, u⟩, a) *
              (6 * Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a))) *
              (12 * ∑ j : Fin G.H,
                if hkj : k.val < j.val ∧ j.val < s.1.val then
                  have hj1 : j.val + 1 < G.H := lt_of_le_of_lt hkj.2 s.1.isLt
                  ∑ w : G.State j, ∑ b : G.Act,
                    reachSA p P (k.val + 1) hk1 v (⟨j, w⟩, b) *
                    Real.sqrt ((layerCard G ⟨j.val + 1, hj1⟩ : ℝ) * iotaParam G T /
                      visitCountPos pre (⟨j, w⟩, b))
                else 0) =
            ∑ j : Fin G.H,
              if hkj : k.val < j.val ∧ j.val < s.1.val then
                have hj1 : j.val + 1 < G.H := lt_of_le_of_lt hkj.2 s.1.isLt
                ∑ w : G.State j, ∑ b : G.Act,
                  72 * saOcc p P (⟨k, u⟩, a) *
                  Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
                  reachSA p P (k.val + 1) hk1 v (⟨j, w⟩, b) *
                  Real.sqrt ((layerCard G ⟨j.val + 1, hj1⟩ : ℝ) * iotaParam G T /
                    visitCountPos pre (⟨j, w⟩, b))
              else 0 := by
          intro u a v
          rw [mul_left_comm, ← mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          by_cases hkj : k.val < j.val ∧ j.val < s.1.val
          · rw [dif_pos hkj, dif_pos hkj, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
          · rw [dif_neg hkj, dif_neg hkj, mul_zero]
        simp_rw [hpush]
        conv_lhs => arg 2; ext u; arg 2; ext a; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        by_cases hkj : k.val < j.val ∧ j.val < s.1.val
        · simp only [dif_pos hkj]
        · simp only [dif_neg hkj, Finset.sum_const_zero]
      rw [h3, h4]
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro v _
      ring
    rw [hRHS_eq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg (saOcc_nonneg p P _), ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (saOcc_nonneg p P _)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, abs_sub_comm]
    have hker := goodEvent_kernel_diff hT2 hTS hTA hE hP' ⟨⟨k, hk1⟩, (u, a, v)⟩
    dsimp only [toEdgeVec] at hker
    set A := 6 * Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a))
    set B := 13 * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)
    have hA_nn : 0 ≤ A := by positivity
    have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
    have hiota8 : 8 < iotaParam G T := hlog.2.1
    have hB_nn : 0 ≤ B := div_nonneg (by linarith) (le_of_lt (visitCountPos_pos pre _))
    set c1 := reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s
    set c2 := reachState p P' (k.val + 1) hk1 v s.1 s.2 - reachState p P (k.val + 1) hk1 v s.1 s.2
    have hc1_le : |c1| ≤ reachState p P (k.val + 1) hk1 v s.1 s.2 + muReach p P k hk1 u a s := by
      dsimp only [c1]; rw [abs_le]
      exact ⟨by linarith [reachState_nonneg p P (k.val + 1) hk1 v s.1 s.2, muReach_nonneg p P k hk1 u a s],
             by linarith [reachState_nonneg p P (k.val + 1) hk1 v s.1 s.2, muReach_nonneg p P k hk1 u a s]⟩
    calc
      |P'.p k hk1 u a v - P.p k hk1 u a v| * |c1 + c2|
          ≤ (A + B) * (|c1| + |c2|) :=
        mul_le_mul hker (abs_add_le c1 c2) (abs_nonneg _) (add_nonneg hA_nn hB_nn)
      _ = A * |c1| + B * |c1| + B * |c2| + A * |c2| := by ring
      _ ≤ A * |c1| + B * (reachState p P (k.val + 1) hk1 v s.1 s.2 + muReach p P k hk1 u a s) +
          B * 1 + A * (12 * ∑ j : Fin G.H,
            if hkj : k.val < j.val ∧ j.val < s.1.val then
              have hj1 : j.val + 1 < G.H := lt_of_le_of_lt hkj.2 s.1.isLt
              ∑ w : G.State j, ∑ b : G.Act,
                reachSA p P (k.val + 1) hk1 v (⟨j, w⟩, b) *
                Real.sqrt ((layerCard G ⟨j.val + 1, hj1⟩ : ℝ) * iotaParam G T /
                  visitCountPos pre (⟨j, w⟩, b))
            else 0) := by
        have h1 := mul_le_mul_of_nonneg_left hc1_le hB_nn
        have h2 := mul_le_mul_of_nonneg_left (hq_le1 v) hB_nn
        have h3 := mul_le_mul_of_nonneg_left (hq_diff v) hA_nn
        linarith
      _ = _ := by ring
  · rw [dif_neg hk, dif_neg hk, abs_zero]

-- Lemma 6(1): Pointwise width decomposition on E_t
lemma width_decomposition {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (p : Policy G) {P : Kernel G} {m : ℕ} {pre : TrajSeq G m}
    (hE : goodEventPrefix G T P m pre) (s : FullState G) :
    uBound G (confBox G T pre) p s - lBound G (confBox G T pre) p s ≤
      12 * D1_centered G T p P pre s + 26 * D2_width G T p P pre s + 2 * T2_bar G T p P pre s := by
  have hne := confBox_nonempty G T pre
  rcases uBound_attained G (confBox G T pre) hne p s with ⟨Pu, hPu, hEqU⟩
  rcases lBound_attained G (confBox G T pre) hne p s with ⟨Pl, hPl, hEqL⟩
  rw [← hEqU, ← hEqL]
  have h1 := stateOcc_diff_decomp hT2 hTS hTA p hE hPu s
  have h2 := stateOcc_diff_decomp hT2 hTS hTA p hE hPl s
  have htri : stateOccFull p Pu s - stateOccFull p Pl s ≤
      |stateOccFull p Pu s - stateOccFull p P s| + |stateOccFull p Pl s - stateOccFull p P s| := by
    have hA := le_abs_self (stateOccFull p Pu s - stateOccFull p P s)
    have hB := neg_le_abs (stateOccFull p Pl s - stateOccFull p P s)
    linarith
  linarith

-- ============================================================================
-- Lemma 6(2): Quadratic Centered Width via x log x Potential
-- ============================================================================

def phiPotential (G : LayeredSpec) (p : Policy G) (P : Kernel G) (s : FullState G) : ℝ :=
  ∑ k : Fin G.H,
    if hk : k.val < s.1.val then
      have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk s.1.isLt
      ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
        saOcc p P (⟨k, u⟩, a) * P.p k hk1 u a v *
        ((reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s) ^ 2 /
          (reachState p P (k.val + 1) hk1 v s.1 s.2 + muReach p P k hk1 u a s))
    else 0

lemma phiPotential_nonneg {G : LayeredSpec} (p : Policy G) (P : Kernel G) (s : FullState G) :
    0 ≤ phiPotential G p P s := by
  unfold phiPotential
  refine Finset.sum_nonneg fun k _ => ?_
  by_cases hk : k.val < s.1.val
  · rw [dif_pos hk]
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (saOcc_nonneg p P _) (P.nonneg _ _ u a v))
          (div_nonneg (sq_nonneg _)
            (add_nonneg (reachState_nonneg p P _ _ v s.1 s.2) (muReach_nonneg p P _ _ u a s)))
  · rw [dif_neg hk]

-- Key x log x telescoping bound: Phi(s) ≤ -2 * d(s) * log(d(s))
lemma phiPotential_le_neg_two_phi {G : LayeredSpec} (p : Policy G) (P : Kernel G)
    (s : FullState G) :
    phiPotential G p P s ≤ -2 * (stateOccFull p P s * Real.log (stateOccFull p P s)) := by
  let Lval : ∀ (k : ℕ) (hk : k < G.H), ℝ := fun k hk =>
    ∑ u : G.State ⟨k, hk⟩,
      stateOcc p P k hk u *
        (reachState p P k hk u s.1 s.2 * Real.log (reachState p P k hk u s.1 s.2))
  -- One-step inequality for k < s.1.val
  have hstep : ∀ (k : Fin G.H) (hk : k.val < s.1.val),
      have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk s.1.isLt
      (1 / 2) * (∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
        saOcc p P (⟨k, u⟩, a) * P.p k hk1 u a v *
        ((reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s) ^ 2 /
          (reachState p P (k.val + 1) hk1 v s.1 s.2 + muReach p P k hk1 u a s))) ≤
      Lval (k.val + 1) hk1 - Lval k.val k.isLt := by
    intro k hk hk1
    -- For each (u, a), apply kl_ge_tri_disc
    have h_ua : ∀ (u : G.State k) (a : G.Act),
        (1 / 2) * (∑ v : G.State ⟨k.val + 1, hk1⟩,
          P.p k hk1 u a v *
          ((reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s) ^ 2 /
            (reachState p P (k.val + 1) hk1 v s.1 s.2 + muReach p P k hk1 u a s))) ≤
        (∑ v : G.State ⟨k.val + 1, hk1⟩,
          P.p k hk1 u a v *
            (reachState p P (k.val + 1) hk1 v s.1 s.2 *
              Real.log (reachState p P (k.val + 1) hk1 v s.1 s.2))) -
        muReach p P k hk1 u a s * Real.log (muReach p P k hk1 u a s) := by
      intro u a
      set μ := muReach p P k hk1 u a s
      have hμ_nn : 0 ≤ μ := muReach_nonneg p P k hk1 u a s
      rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
      · have hq0 : ∀ v : G.State ⟨k.val + 1, hk1⟩,
            P.p k hk1 u a v * reachState p P (k.val + 1) hk1 v s.1 s.2 = 0 := by
          intro v
          exact (Finset.sum_eq_zero_iff_of_nonneg fun v' _ =>
            mul_nonneg (P.nonneg k hk1 u a v') (reachState_nonneg p P (k.val + 1) hk1 v' s.1 s.2)).mp
            hμ0.symm v (Finset.mem_univ v)
        have hL0 : (∑ v : G.State ⟨k.val + 1, hk1⟩,
            P.p k hk1 u a v *
            ((reachState p P (k.val + 1) hk1 v s.1 s.2 - μ) ^ 2 /
              (reachState p P (k.val + 1) hk1 v s.1 s.2 + μ))) = 0 := by
          apply Finset.sum_eq_zero; intro v _
          rcases mul_eq_zero.mp (hq0 v) with hp0 | hqv0
          · rw [hp0, zero_mul]
          · rw [hqv0, ← hμ0]; simp
        have hR0 : (∑ v : G.State ⟨k.val + 1, hk1⟩,
            P.p k hk1 u a v *
              (reachState p P (k.val + 1) hk1 v s.1 s.2 *
                Real.log (reachState p P (k.val + 1) hk1 v s.1 s.2))) = 0 := by
          apply Finset.sum_eq_zero; intro v _
          rcases mul_eq_zero.mp (hq0 v) with hp0 | hqv0
          · rw [hp0, zero_mul]
          · rw [hqv0, zero_mul, mul_zero]
        rw [hL0, hR0, ← hμ0]; simp
      · have hzero_lin :
            (∑ v : G.State ⟨k.val + 1, hk1⟩,
              P.p k hk1 u a v * ((1 + Real.log μ) * (reachState p P (k.val + 1) hk1 v s.1 s.2 - μ))) = 0 := by
          have h1 : ∀ v, P.p k hk1 u a v * ((1 + Real.log μ) * (reachState p P (k.val + 1) hk1 v s.1 s.2 - μ)) =
              (1 + Real.log μ) * (P.p k hk1 u a v * reachState p P (k.val + 1) hk1 v s.1 s.2 -
                P.p k hk1 u a v * μ) := fun v => by ring
          rw [Finset.sum_congr rfl fun v _ => h1 v, ← Finset.mul_sum, Finset.sum_sub_distrib,
              ← Finset.sum_mul, P.sum_one, one_mul]
          change (1 + Real.log μ) * (μ - μ) = 0
          ring
        have hsum_kl :
            (∑ v : G.State ⟨k.val + 1, hk1⟩,
              P.p k hk1 u a v *
                ((reachState p P (k.val + 1) hk1 v s.1 s.2 - μ) ^ 2 /
                  (2 * (reachState p P (k.val + 1) hk1 v s.1 s.2 + μ)))) ≤
            (∑ v : G.State ⟨k.val + 1, hk1⟩,
              P.p k hk1 u a v *
                (reachState p P (k.val + 1) hk1 v s.1 s.2 * Real.log (reachState p P (k.val + 1) hk1 v s.1 s.2) -
                 μ * Real.log μ - (1 + Real.log μ) * (reachState p P (k.val + 1) hk1 v s.1 s.2 - μ))) := by
          apply Finset.sum_le_sum; intro v _
          exact mul_le_mul_of_nonneg_left
            (kl_ge_tri_disc (reachState_nonneg p P (k.val + 1) hk1 v s.1 s.2) hμ_pos)
            (P.nonneg k hk1 u a v)
        have hLHS_eq :
            (1 / 2) * (∑ v : G.State ⟨k.val + 1, hk1⟩,
              P.p k hk1 u a v *
                ((reachState p P (k.val + 1) hk1 v s.1 s.2 - μ) ^ 2 /
                  (reachState p P (k.val + 1) hk1 v s.1 s.2 + μ))) =
            ∑ v : G.State ⟨k.val + 1, hk1⟩,
              P.p k hk1 u a v *
                ((reachState p P (k.val + 1) hk1 v s.1 s.2 - μ) ^ 2 /
                  (2 * (reachState p P (k.val + 1) hk1 v s.1 s.2 + μ))) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
          simp_rw [div_eq_mul_inv]; rw [mul_inv]; ring
        have hRHS_eq :
            (∑ v : G.State ⟨k.val + 1, hk1⟩,
              P.p k hk1 u a v *
                (reachState p P (k.val + 1) hk1 v s.1 s.2 * Real.log (reachState p P (k.val + 1) hk1 v s.1 s.2) -
                 μ * Real.log μ - (1 + Real.log μ) * (reachState p P (k.val + 1) hk1 v s.1 s.2 - μ))) =
            (∑ v : G.State ⟨k.val + 1, hk1⟩,
              P.p k hk1 u a v *
                (reachState p P (k.val + 1) hk1 v s.1 s.2 * Real.log (reachState p P (k.val + 1) hk1 v s.1 s.2))) -
            μ * Real.log μ := by
          have h1 : ∀ v,
              P.p k hk1 u a v *
                (reachState p P (k.val + 1) hk1 v s.1 s.2 * Real.log (reachState p P (k.val + 1) hk1 v s.1 s.2) -
                 μ * Real.log μ - (1 + Real.log μ) * (reachState p P (k.val + 1) hk1 v s.1 s.2 - μ)) =
              P.p k hk1 u a v *
                (reachState p P (k.val + 1) hk1 v s.1 s.2 * Real.log (reachState p P (k.val + 1) hk1 v s.1 s.2)) -
              P.p k hk1 u a v * (μ * Real.log μ) -
              P.p k hk1 u a v * ((1 + Real.log μ) * (reachState p P (k.val + 1) hk1 v s.1 s.2 - μ)) :=
            fun v => by ring
          rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
              hzero_lin, sub_zero, ← Finset.sum_mul, P.sum_one, one_mul]
        rw [hLHS_eq, ← hRHS_eq]
        exact hsum_kl
    -- Jensen over actions a for each u
    have h_jensen : ∀ u : G.State k,
        reachState p P k.val k.isLt u s.1 s.2 * Real.log (reachState p P k.val k.isLt u s.1 s.2) ≤
        ∑ a : G.Act, p.prob k u a * (muReach p P k hk1 u a s * Real.log (muReach p P k hk1 u a s)) := by
      intro u
      have hrec : reachState p P k.val k.isLt u s.1 s.2 =
          ∑ a : G.Act, p.prob k u a * muReach p P k hk1 u a s := by
        simpa only [muReach] using reachState_step p P k.val k.isLt s.1 hk u s.2
      rw [hrec]
      exact phi_jensen Finset.univ (fun a => p.prob k u a) (fun a => muReach p P k hk1 u a s)
        (fun a _ => p.nonneg k u a) (p.sum_one k u) (fun a _ => muReach_nonneg p P k hk1 u a s)
    -- Combine h_ua and h_jensen weighted by saOcc / stateOcc
    have hLval_next :
        (∑ u : G.State k, ∑ a : G.Act, saOcc p P (⟨k, u⟩, a) *
          ∑ v : G.State ⟨k.val + 1, hk1⟩,
            P.p k hk1 u a v *
              (reachState p P (k.val + 1) hk1 v s.1 s.2 *
                Real.log (reachState p P (k.val + 1) hk1 v s.1 s.2))) =
        Lval (k.val + 1) hk1 := by
      have hpush : ∀ u a,
          saOcc p P (⟨k, u⟩, a) *
            (∑ v : G.State ⟨k.val + 1, hk1⟩,
              P.p k hk1 u a v *
                (reachState p P (k.val + 1) hk1 v s.1 s.2 *
                  Real.log (reachState p P (k.val + 1) hk1 v s.1 s.2))) =
          ∑ v : G.State ⟨k.val + 1, hk1⟩,
            (stateOcc p P k.val k.isLt u * p.prob k u a * P.p k hk1 u a v) *
              (reachState p P (k.val + 1) hk1 v s.1 s.2 *
                Real.log (reachState p P (k.val + 1) hk1 v s.1 s.2)) := by
        intro u a; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; dsimp only [saOcc]; ring
      simp_rw [hpush]
      conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      simp_rw [← Finset.sum_mul]
      dsimp only [stateOcc]
    calc
      (1 / 2) * (∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
          saOcc p P (⟨k, u⟩, a) * P.p k hk1 u a v *
          ((reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s) ^ 2 /
            (reachState p P (k.val + 1) hk1 v s.1 s.2 + muReach p P k hk1 u a s)))
          = ∑ u : G.State k, ∑ a : G.Act, saOcc p P (⟨k, u⟩, a) *
              ((1 / 2) * (∑ v : G.State ⟨k.val + 1, hk1⟩,
                P.p k hk1 u a v *
                ((reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s) ^ 2 /
                  (reachState p P (k.val + 1) hk1 v s.1 s.2 + muReach p P k hk1 u a s)))) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _; ring
      _ ≤ ∑ u : G.State k, ∑ a : G.Act, saOcc p P (⟨k, u⟩, a) *
            ((∑ v : G.State ⟨k.val + 1, hk1⟩,
              P.p k hk1 u a v *
                (reachState p P (k.val + 1) hk1 v s.1 s.2 *
                  Real.log (reachState p P (k.val + 1) hk1 v s.1 s.2))) -
             muReach p P k hk1 u a s * Real.log (muReach p P k hk1 u a s)) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (h_ua u a) (saOcc_nonneg p P _)
      _ = Lval (k.val + 1) hk1 -
          ∑ u : G.State k, stateOcc p P k.val k.isLt u *
            ∑ a : G.Act, p.prob k u a * (muReach p P k hk1 u a s * Real.log (muReach p P k hk1 u a s)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hLval_next]
        congr 1
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; dsimp only [saOcc]; ring
      _ ≤ Lval (k.val + 1) hk1 - Lval k.val k.isLt := by
        have hle : Lval k.val k.isLt ≤
            ∑ u : G.State k, stateOcc p P k.val k.isLt u *
              ∑ a : G.Act, p.prob k u a *
                (muReach p P k hk1 u a s * Real.log (muReach p P k hk1 u a s)) := by
          dsimp only [Lval]
          apply Finset.sum_le_sum; intro u _
          exact mul_le_mul_of_nonneg_left (h_jensen u) (stateOcc_nonneg p P k.val k.isLt u)
        linarith
  -- Telescope over k < s.1.val
  have htele : ∀ (m : ℕ) (hm : m ≤ s.1.val),
      (∑ k : Fin G.H,
        if hk : k.val < m then
          Lval (k.val + 1) (lt_of_le_of_lt (lt_of_lt_of_le hk hm) s.1.isLt) - Lval k.val k.isLt
        else 0) =
      Lval m (lt_of_le_of_lt hm s.1.isLt) - Lval 0 G.hH := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (∑ k : Fin G.H, if hk : k.val < 0 then
          Lval (k.val + 1) (lt_of_le_of_lt (lt_of_lt_of_le hk (Nat.zero_le _)) s.1.isLt) - Lval k.val k.isLt
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _; rw [dif_neg (Nat.not_lt_zero _)]
      rw [h0, sub_self]
    | succ m ih =>
      intro hm
      have hm_lt : m < G.H := lt_of_lt_of_le (Nat.lt_succ_self m) (le_trans hm (le_of_lt s.1.isLt))
      have hsplit :
          (∑ k : Fin G.H,
            if hk : k.val < m + 1 then
              Lval (k.val + 1) (lt_of_le_of_lt (lt_of_lt_of_le hk hm) s.1.isLt) - Lval k.val k.isLt
            else 0) =
          (∑ k : Fin G.H,
            if hk : k.val < m then
              Lval (k.val + 1) (lt_of_le_of_lt (lt_of_lt_of_le hk (Nat.le_of_succ_le hm)) s.1.isLt) -
                Lval k.val k.isLt
            else 0) +
          (Lval (m + 1) (lt_of_le_of_lt hm s.1.isLt) - Lval m hm_lt) := by
        have hterm :
            (Lval (m + 1) (lt_of_le_of_lt hm s.1.isLt) - Lval m hm_lt) =
            ∑ k : Fin G.H,
              if k = ⟨m, hm_lt⟩ then
                Lval (m + 1) (lt_of_le_of_lt hm s.1.isLt) - Lval m hm_lt
              else 0 := by
          rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
        rw [hterm, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _
        by_cases hkm : k.val < m
        · have hne : k ≠ ⟨m, hm_lt⟩ := fun h => by have : k.val = m := congrArg Fin.val h; omega
          rw [dif_pos (Nat.lt_succ_of_lt hkm), dif_pos hkm, if_neg hne, add_zero]
        · by_cases heq : k.val = m
          · have hfin : k = ⟨m, hm_lt⟩ := Fin.ext heq
            subst hfin
            rw [dif_pos (Nat.lt_succ_self m), dif_neg (lt_irrefl m), if_pos rfl, zero_add]
          · have hnot : ¬ (k.val < m + 1) := by omega
            have hne : k ≠ ⟨m, hm_lt⟩ := fun h => heq (congrArg Fin.val h)
            rw [dif_neg hnot, dif_neg hkm, if_neg hne, add_zero]
      rw [hsplit, ih (Nat.le_of_succ_le hm)]
      ring
  -- Boundary values: Lval s.1.val = 0 and Lval 0 = d(s) * log(d(s))
  have hLs : Lval s.1.val s.1.isLt = 0 := by
    dsimp only [Lval]
    apply Finset.sum_eq_zero; intro u _
    have hself := reachState_self p P s.1 u s.2
    rw [hself]
    by_cases hus : u = s.2
    · rw [if_pos hus, Real.log_one, mul_zero, mul_zero]
    · rw [if_neg hus, zero_mul, mul_zero]
  have hL0 : Lval 0 G.hH = stateOccFull p P s * Real.log (stateOccFull p P s) := by
    dsimp only [Lval, stateOcc]
    have hrew : ∀ u : G.State ⟨0, G.hH⟩,
        (if u = G.s0 then (1 : ℝ) else 0) *
          (reachState p P 0 G.hH u s.1 s.2 * Real.log (reachState p P 0 G.hH u s.1 s.2)) =
        if u = G.s0 then
          reachState p P 0 G.hH u s.1 s.2 * Real.log (reachState p P 0 G.hH u s.1 s.2)
        else 0 := by
      intro u; by_cases hu : u = G.s0 <;> simp [hu]
    rw [Finset.sum_congr rfl fun u _ => hrew u, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
        reachState_s0]
    rfl
  have hhalf : (1 / 2) * phiPotential G p P s ≤
      Lval s.1.val s.1.isLt - Lval 0 G.hH := by
    rw [← htele s.1.val le_rfl]
    unfold phiPotential
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    by_cases hk : k.val < s.1.val
    · rw [dif_pos hk, dif_pos hk]
      exact hstep k hk
    · rw [dif_neg hk, dif_neg hk, mul_zero]
  rw [hLs, hL0] at hhalf
  linarith

-- Cauchy-Schwarz: D1_centered(s)^2 ≤ Phi(s) * D2_width(s)
lemma D1_centered_sq_le {G : LayeredSpec} {T : ℕ} (hT2 : 2 ≤ T)
    (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (p : Policy G) (P : Kernel G) {m : ℕ} (pre : TrajSeq G m) (s : FullState G) :
    (D1_centered G T p P pre s) ^ 2 ≤ phiPotential G p P s * D2_width G T p P pre s := by
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hiota8 : 8 < iotaParam G T := hlog.2.1
  have hiota_nn : 0 ≤ iotaParam G T := by linarith
  let EdgeIdx := Σ (k : {k : Fin G.H // k.val < s.1.val}),
    (G.State k.1 × G.Act) × G.State ⟨k.1.val + 1, lt_of_le_of_lt k.2 s.1.isLt⟩
  let A : EdgeIdx → ℝ := fun e =>
    let k := e.1.1; let hk1 : k.val + 1 < G.H := lt_of_le_of_lt e.1.2 s.1.isLt
    let u := e.2.1.1; let a := e.2.1.2; let v := e.2.2
    let q := reachState p P (k.val + 1) hk1 v s.1 s.2
    let μ := muReach p P k hk1 u a s
    Real.sqrt (saOcc p P (⟨k, u⟩, a) * P.p k hk1 u a v * ((q - μ) ^ 2 / (q + μ)))
  let B : EdgeIdx → ℝ := fun e =>
    let k := e.1.1; let hk1 : k.val + 1 < G.H := lt_of_le_of_lt e.1.2 s.1.isLt
    let u := e.2.1.1; let a := e.2.1.2; let v := e.2.2
    let q := reachState p P (k.val + 1) hk1 v s.1 s.2
    let μ := muReach p P k hk1 u a s
    Real.sqrt ((saOcc p P (⟨k, u⟩, a) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) * (q + μ))
  have hD1 : D1_centered G T p P pre s = ∑ e : EdgeIdx, A e * B e := by
    unfold D1_centered
    trans (∑ k ∈ Finset.univ.filter (fun k : Fin G.H => k.val < s.1.val),
        if hk : k.val < s.1.val then
          have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk s.1.isLt
          ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
            saOcc p P (⟨k, u⟩, a) *
            Real.sqrt (P.p k hk1 u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
            |reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s|
        else 0)
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : k.val < s.1.val <;> simp [hk]
    · rw [Finset.sum_subtype (Finset.univ.filter (fun k : Fin G.H => k.val < s.1.val))
        (p := fun k : Fin G.H => k.val < s.1.val) (fun k => by simp)]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro k _
      rw [dif_pos k.2]
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro v _
      dsimp only [A, B]
      let hk1 : k.1.val + 1 < G.H := lt_of_le_of_lt k.2 s.1.isLt
      let q := reachState p P (k.1.val + 1) hk1 v s.1 s.2
      let μ := muReach p P k.1 hk1 u a s
      have hq_nn : 0 ≤ q := reachState_nonneg p P _ hk1 v s.1 s.2
      have hμ_nn : 0 ≤ μ := muReach_nonneg p P k.1 hk1 u a s
      have hocc_nn : 0 ≤ saOcc p P (⟨k.1, u⟩, a) := saOcc_nonneg p P _
      have hp_nn : 0 ≤ P.p k.1 hk1 u a v := P.nonneg k.1 hk1 u a v
      have hNpos : 0 < visitCountPos pre (⟨k.1, u⟩, a) := visitCountPos_pos pre _
      change saOcc p P (⟨k.1, u⟩, a) *
          Real.sqrt (P.p k.1 hk1 u a v * iotaParam G T / visitCountPos pre (⟨k.1, u⟩, a)) * |q - μ| =
        Real.sqrt (saOcc p P (⟨k.1, u⟩, a) * P.p k.1 hk1 u a v * ((q - μ) ^ 2 / (q + μ))) *
          Real.sqrt (saOcc p P (⟨k.1, u⟩, a) * iotaParam G T / visitCountPos pre (⟨k.1, u⟩, a) * (q + μ))
      rcases eq_or_lt_of_le (add_nonneg hq_nn hμ_nn) with hsum0 | hsum_pos
      · have hq0 : q = 0 := by linarith
        have hμ0 : μ = 0 := by linarith
        rw [hq0, hμ0]; simp
      · rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg hocc_nn hp_nn) (div_nonneg (sq_nonneg _) (le_of_lt hsum_pos)))]
        have hEq :
            saOcc p P (⟨k.1, u⟩, a) * P.p k.1 hk1 u a v * ((q - μ) ^ 2 / (q + μ)) *
              (saOcc p P (⟨k.1, u⟩, a) * iotaParam G T / visitCountPos pre (⟨k.1, u⟩, a) * (q + μ)) =
            (saOcc p P (⟨k.1, u⟩, a) * |q - μ|) ^ 2 *
              (P.p k.1 hk1 u a v * iotaParam G T / visitCountPos pre (⟨k.1, u⟩, a)) := by
          have hne : q + μ ≠ 0 := ne_of_gt hsum_pos
          rw [mul_pow, sq_abs]
          field_simp [hne, ne_of_gt hNpos]
        rw [hEq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hocc_nn (abs_nonneg _))]
        ring
  have hPhi : phiPotential G p P s = ∑ e : EdgeIdx, (A e) ^ 2 := by
    unfold phiPotential
    trans (∑ k ∈ Finset.univ.filter (fun k : Fin G.H => k.val < s.1.val),
        if hk : k.val < s.1.val then
          have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk s.1.isLt
          ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
            saOcc p P (⟨k, u⟩, a) * P.p k hk1 u a v *
            ((reachState p P (k.val + 1) hk1 v s.1 s.2 - muReach p P k hk1 u a s) ^ 2 /
              (reachState p P (k.val + 1) hk1 v s.1 s.2 + muReach p P k hk1 u a s))
        else 0)
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : k.val < s.1.val <;> simp [hk]
    · rw [Finset.sum_subtype (Finset.univ.filter (fun k : Fin G.H => k.val < s.1.val))
        (p := fun k : Fin G.H => k.val < s.1.val) (fun k => by simp), Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro k _
      rw [dif_pos k.2]; simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro v _
      dsimp only [A]
      rw [Real.sq_sqrt]
      exact mul_nonneg (mul_nonneg (saOcc_nonneg p P _) (P.nonneg _ _ u a v))
        (div_nonneg (sq_nonneg _)
          (add_nonneg (reachState_nonneg p P _ _ v s.1 s.2) (muReach_nonneg p P _ _ u a s)))
  have hD2 : D2_width G T p P pre s = ∑ e : EdgeIdx, (B e) ^ 2 := by
    unfold D2_width
    trans (∑ k ∈ Finset.univ.filter (fun k : Fin G.H => k.val < s.1.val),
        if hk : k.val < s.1.val then
          have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk s.1.isLt
          ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, hk1⟩,
            (saOcc p P (⟨k, u⟩, a) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
            (reachState p P (k.val + 1) hk1 v s.1 s.2 + muReach p P k hk1 u a s)
        else 0)
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : k.val < s.1.val <;> simp [hk]
    · rw [Finset.sum_subtype (Finset.univ.filter (fun k : Fin G.H => k.val < s.1.val))
        (p := fun k : Fin G.H => k.val < s.1.val) (fun k => by simp), Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro k _
      rw [dif_pos k.2]; simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro v _
      dsimp only [B]
      rw [Real.sq_sqrt]
      exact mul_nonneg (div_nonneg (mul_nonneg (saOcc_nonneg p P _) hiota_nn)
        (le_of_lt (visitCountPos_pos pre _)))
        (add_nonneg (reachState_nonneg p P _ _ v s.1 s.2) (muReach_nonneg p P _ _ u a s))
  rw [hD1, hPhi, hD2]
  have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ A B
  have hA_nn : 0 ≤ ∑ e : EdgeIdx, (A e) ^ 2 := Finset.sum_nonneg fun e _ => sq_nonneg _
  have hB_nn : 0 ≤ ∑ e : EdgeIdx, (B e) ^ 2 := Finset.sum_nonneg fun e _ => sq_nonneg _
  have hsum_nn : 0 ≤ ∑ e : EdgeIdx, A e * B e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    (∑ e : EdgeIdx, A e * B e) ^ 2
        ≤ (Real.sqrt (∑ e : EdgeIdx, (A e) ^ 2) * Real.sqrt (∑ e : EdgeIdx, (B e) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hsum_nn hcs 2
    _ = (∑ e : EdgeIdx, (A e) ^ 2) * (∑ e : EdgeIdx, (B e) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]

-- Layer sum of D2_width equals 2 * partial J_t ≤ 2 * perEpJ
lemma sum_D2_width_layer_le {G : LayeredSpec} {T : ℕ} (hT2 : 2 ≤ T)
    (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (p : Policy G) (P : Kernel G) {m : ℕ} (pre : TrajSeq G m) (h : Fin G.H) :
    (∑ s : G.State h, D2_width G T p P pre ⟨h, s⟩) ≤ 2 * perEpJ G T p P pre := by
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hiota8 : 8 < iotaParam G T := hlog.2.1
  have hiota_nn : 0 ≤ iotaParam G T := by linarith
  unfold D2_width perEpJ
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  by_cases hk : k.val < h.val
  · have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk h.isLt
    rw [dif_pos hk1]
    have hEq :
        (∑ s : G.State h,
          if hk' : k.val < h.val then
            ∑ u : G.State k, ∑ a : G.Act, ∑ v : G.State ⟨k.val + 1, lt_of_le_of_lt hk' h.isLt⟩,
              (saOcc p P (⟨k, u⟩, a) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
              (reachState p P (k.val + 1) (lt_of_le_of_lt hk' h.isLt) v h s +
                muReach p P k (lt_of_le_of_lt hk' h.isLt) u a ⟨h, s⟩)
          else 0) =
        2 * ∑ u : G.State k, ∑ a : G.Act,
          saOcc p P (⟨k, u⟩, a) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ) * iotaParam G T /
            visitCountPos pre (⟨k, u⟩, a) := by
      simp_rw [dif_pos hk]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext u; arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      have hv : ∀ v : G.State ⟨k.val + 1, hk1⟩,
          (∑ s : G.State h,
            (saOcc p P (⟨k, u⟩, a) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
            (reachState p P (k.val + 1) hk1 v h s + muReach p P k hk1 u a ⟨h, s⟩)) =
          2 * (saOcc p P (⟨k, u⟩, a) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) := by
        intro v
        rw [← Finset.mul_sum, Finset.sum_add_distrib,
            sum_reachState_eq_one p P h (k.val + 1) hk1 hk v,
            sum_muReach_eq_one p P k hk1 u a h hk]
        ring
      rw [Finset.sum_congr rfl fun v _ => hv v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [layerCard]; ring
    rw [hEq]
  · simp_rw [dif_neg hk]
    rw [Finset.sum_const_zero]
    by_cases hk1 : k.val + 1 < G.H
    · rw [dif_pos hk1]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
        div_nonneg (mul_nonneg (mul_nonneg (saOcc_nonneg p P _) (by positivity)) hiota_nn)
          (le_of_lt (visitCountPos_pos pre _)))
    · rw [dif_neg hk1, mul_zero]

-- Lemma 6(2): Quadratic centered width expectation bound
lemma quad_centered_width_bound {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T) :
    (∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, ∑ s : FullState G,
        indProp (goodEventAt G T P t τs ∧
          1 / ((totalStates G : ℝ) * (T : ℝ)) ≤
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
        ((D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ^ 2 /
          uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) ≤
      120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3 := by
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hLpos : 0 < Real.log T := by linarith [hlog.1]
  have hmaxST : max 1 (Real.log ((totalStates G : ℝ) * (T : ℝ))) ≤ 2 * Real.log T :=
    hlog.2.2.2.2.2.1
  have hSpos : (0 : ℝ) < totalStates G := by exact_mod_cast one_le_totalStates G
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  -- Per-episode deterministic bound: ≤ 8 * H * L * perEpJ
  have hep : ∀ (τs : TrajSeq G T) (t : Fin T),
      (∑ s : FullState G,
        indProp (goodEventAt G T P t τs ∧
          1 / ((totalStates G : ℝ) * (T : ℝ)) ≤
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
        ((D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ^ 2 /
          uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) ≤
      8 * (G.H : ℝ) * Real.log T *
        perEpJ G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) := by
    intro τs t
    set pre := seqPrefix (le_of_lt t.isLt) τs
    set pt := onlinePolicy L adv t τs
    have hpt : ∀ s : FullState G,
        indProp (goodEventAt G T P t τs ∧
          1 / ((totalStates G : ℝ) * (T : ℝ)) ≤ uBound G (confBox G T pre) pt s) *
        ((D1_centered G T pt P pre s) ^ 2 / uBound G (confBox G T pre) pt s) ≤
        4 * Real.log T * D2_width G T pt P pre s := by
      intro s
      by_cases hcond : goodEventAt G T P t τs ∧
          1 / ((totalStates G : ℝ) * (T : ℝ)) ≤ uBound G (confBox G T pre) pt s
      · rw [indProp_pos hcond, one_mul]
        rcases hcond with ⟨hE, hu_ge⟩
        have hu_pos : 0 < uBound G (confBox G T pre) pt s :=
          lt_of_lt_of_le (by positivity) hu_ge
        have hPbox : inBox (confBox G T pre) P := (goodEvent_inBox_confBox hT2 hE).1
        have hd_le_u : stateOccFull pt P s ≤ uBound G (confBox G T pre) pt s :=
          stateOcc_le_uBound pt hPbox s
        have hd_nn : 0 ≤ stateOccFull pt P s := stateOcc_nonneg pt P s.1.val s.1.isLt s.2
        have hD1_sq := D1_centered_sq_le hT2 hTS hTA pt P pre s
        have hPhi := phiPotential_le_neg_two_phi pt P s
        have hlog_u : -(stateOccFull pt P s * Real.log (stateOccFull pt P s)) ≤
            uBound G (confBox G T pre) pt s *
              max 1 (Real.log (1 / uBound G (confBox G T pre) pt s)) :=
          neg_mul_log_le hu_pos hd_nn hd_le_u
        have hinv_le : 1 / uBound G (confBox G T pre) pt s ≤ (totalStates G : ℝ) * (T : ℝ) := by
          rw [div_le_iff₀ hu_pos]
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (totalStates G : ℝ) * (T : ℝ))).mp hu_ge
          linarith
        have hlog_mono : Real.log (1 / uBound G (confBox G T pre) pt s) ≤
            Real.log ((totalStates G : ℝ) * (T : ℝ)) :=
          Real.log_le_log (by positivity) hinv_le
        have hPhi_div : phiPotential G pt P s / uBound G (confBox G T pre) pt s ≤ 4 * Real.log T := by
          rw [div_le_iff₀ hu_pos]
          have hmax_le : max 1 (Real.log (1 / uBound G (confBox G T pre) pt s)) ≤ 2 * Real.log T :=
            le_trans (max_le_max le_rfl hlog_mono) hmaxST
          have h1 : phiPotential G pt P s ≤
              2 * (uBound G (confBox G T pre) pt s *
                max 1 (Real.log (1 / uBound G (confBox G T pre) pt s))) := by linarith
          have h2 : uBound G (confBox G T pre) pt s *
              max 1 (Real.log (1 / uBound G (confBox G T pre) pt s)) ≤
              uBound G (confBox G T pre) pt s * (2 * Real.log T) :=
            mul_le_mul_of_nonneg_left hmax_le (le_of_lt hu_pos)
          linarith
        calc
          (D1_centered G T pt P pre s) ^ 2 / uBound G (confBox G T pre) pt s
              ≤ (phiPotential G pt P s * D2_width G T pt P pre s) / uBound G (confBox G T pre) pt s :=
            div_le_div_of_nonneg_right hD1_sq (le_of_lt hu_pos)
          _ = (phiPotential G pt P s / uBound G (confBox G T pre) pt s) * D2_width G T pt P pre s := by
            ring
          _ ≤ (4 * Real.log T) * D2_width G T pt P pre s :=
            mul_le_mul_of_nonneg_right hPhi_div (D2_width_nonneg hT2 hTS hTA pt P pre s)
      · rw [indProp_neg hcond, zero_mul]
        exact mul_nonneg (by positivity) (D2_width_nonneg hT2 hTS hTA pt P pre s)
    calc
      (∑ s : FullState G, _)
          ≤ ∑ s : FullState G, 4 * Real.log T * D2_width G T pt P pre s :=
        Finset.sum_le_sum fun s _ => hpt s
      _ = 4 * Real.log T * ∑ h : Fin G.H, ∑ s : G.State h, D2_width G T pt P pre ⟨h, s⟩ := by
        rw [← Finset.mul_sum, Fintype.sum_sigma]
      _ ≤ 4 * Real.log T * ∑ _h : Fin G.H, (2 * perEpJ G T pt P pre) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun h _ => sum_D2_width_layer_le hT2 hTS hTA pt P pre h)
          (by positivity)
      _ = 8 * (G.H : ℝ) * Real.log T * perEpJ G T pt P pre := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc
    _ ≤ ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, 8 * (G.H : ℝ) * Real.log T *
            perEpJ G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) :=
      Finset.sum_le_sum fun τs _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun t _ => hep τs t) (onlineProb_nonneg L P adv τs)
    _ = 8 * (G.H : ℝ) * Real.log T * expectedJ G T L P adv := by
      rw [expectedJ_eq_sum_perEpJ, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro τs _
      rw [← Finset.mul_sum]; ring
    _ ≤ 8 * (G.H : ℝ) * Real.log T *
          (15 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2) :=
      mul_le_mul_of_nonneg_left (expectedJ_bound hT2 hTS hTA L P adv) (by positivity)
    _ = 120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3 := by
      ring

-- ============================================================================
-- Lemma 6(3): Linear Lower-Order Width Bounds (D2 and T2_bar)
-- ============================================================================

lemma linear_D2_bound {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T) :
    (∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, ∑ s : FullState G,
        indProp (goodEventAt G T P t τs) *
        D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ≤
      30 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 := by
  calc
    _ ≤ ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ s : FullState G,
            D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s := by
      apply Finset.sum_le_sum; intro τs _
      apply mul_le_mul_of_nonneg_left _ (onlineProb_nonneg L P adv τs)
      apply Finset.sum_le_sum; intro t _
      apply Finset.sum_le_sum; intro s _
      have hnn := D2_width_nonneg hT2 hTS hTA (onlinePolicy L adv t τs) P
        (seqPrefix (le_of_lt t.isLt) τs) s
      have hle := indProp_le_one (goodEventAt G T P t τs)
      nlinarith
    _ ≤ ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, 2 * (G.H : ℝ) *
            perEpJ G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) := by
      apply Finset.sum_le_sum; intro τs _
      apply mul_le_mul_of_nonneg_left _ (onlineProb_nonneg L P adv τs)
      apply Finset.sum_le_sum; intro t _
      rw [Fintype.sum_sigma]
      calc
        _ ≤ ∑ _h : Fin G.H, (2 * perEpJ G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs)) :=
          Finset.sum_le_sum fun h _ => sum_D2_width_layer_le hT2 hTS hTA _ P _ h
        _ = 2 * (G.H : ℝ) * perEpJ G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = 2 * (G.H : ℝ) * expectedJ G T L P adv := by
      rw [expectedJ_eq_sum_perEpJ, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro τs _
      rw [← Finset.mul_sum]; ring
    _ ≤ 2 * (G.H : ℝ) * (15 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2) :=
      mul_le_mul_of_nonneg_left (expectedJ_bound hT2 hTS hTA L P adv) (by positivity)
    _ = 30 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 := by ring

lemma T2_bar_le_global {G : LayeredSpec} {T : ℕ} (hT2 : 2 ≤ T)
    (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (p : Policy G) (P : Kernel G) {m : ℕ} (pre : TrajSeq G m) (s : FullState G) :
    T2_bar G T p P pre s ≤ 13 * perEpJ G T p P pre + 72 * secondOrderPairSum G T p P pre := by
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hiota8 : 8 < iotaParam G T := hlog.2.1
  have hiota_nn : 0 ≤ iotaParam G T := by linarith
  unfold T2_bar perEpJ secondOrderPairSum
  apply add_le_add
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    by_cases hk : k.val < s.1.val
    · have hk1 : k.val + 1 < G.H := lt_of_le_of_lt hk s.1.isLt
      rw [dif_pos hk, dif_pos hk1, Finset.mul_sum]
      apply Finset.sum_le_sum; intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro a _
      have hEq : 13 * saOcc p P (⟨k, u⟩, a) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ) * iotaParam G T /
          visitCountPos pre (⟨k, u⟩, a) =
          13 * (saOcc p P (⟨k, u⟩, a) * (layerCard G ⟨k.val + 1, hk1⟩ : ℝ) * iotaParam G T /
            visitCountPos pre (⟨k, u⟩, a)) := by ring
      rw [hEq]
    · rw [dif_neg hk]
      by_cases hk1 : k.val + 1 < G.H
      · rw [dif_pos hk1]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
          div_nonneg (mul_nonneg (mul_nonneg (saOcc_nonneg p P _) (by positivity)) hiota_nn)
            (le_of_lt (visitCountPos_pos pre _)))
      · rw [dif_neg hk1, mul_zero]
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro k _
    apply Finset.sum_le_sum; intro j _
    by_cases hkj : k.val < j.val ∧ j.val < s.1.val
    · have hkj' : k.val < j.val ∧ j.val + 1 < G.H := ⟨hkj.1, lt_of_le_of_lt hkj.2 s.1.isLt⟩
      rw [dif_pos hkj, dif_pos hkj']
      rfl
    · rw [dif_neg hkj]
      by_cases hkj' : k.val < j.val ∧ j.val + 1 < G.H
      · rw [dif_pos hkj']
        exact secondOrderPairTerm_nonneg p P pre k j hkj'
      · rw [dif_neg hkj']

lemma linear_T2_bar_bound {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T) :
    (∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, ∑ s : FullState G,
        indProp (goodEventAt G T P t τs) *
        T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ≤
      2355 * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) * (Real.log T) ^ 2 := by
  have h1 :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ s : FullState G,
          indProp (goodEventAt G T P t τs) *
          T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ≤
      13 * (totalStates G : ℝ) * expectedJ G T L P adv +
      72 * (totalStates G : ℝ) *
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, secondOrderPairSum G T (onlinePolicy L adv t τs) P
            (seqPrefix (le_of_lt t.isLt) τs)) := by
    have hRHS :
        13 * (totalStates G : ℝ) * expectedJ G T L P adv +
        72 * (totalStates G : ℝ) *
          (∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ∑ t : Fin T, secondOrderPairSum G T (onlinePolicy L adv t τs) P
              (seqPrefix (le_of_lt t.isLt) τs)) =
        ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ _s : FullState G,
            (13 * perEpJ G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) +
             72 * secondOrderPairSum G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs)) := by
      rw [expectedJ_eq_sum_perEpJ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro τs _
      have hcard : ∀ t : Fin T,
          (∑ _s : FullState G,
            (13 * perEpJ G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) +
             72 * secondOrderPairSum G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs))) =
          (totalStates G : ℝ) *
            (13 * perEpJ G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) +
             72 * secondOrderPairSum G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs)) := by
        intro t
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      rw [Finset.sum_congr rfl fun t _ => hcard t, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hRHS]
    apply Finset.sum_le_sum; intro τs _
    apply mul_le_mul_of_nonneg_left _ (onlineProb_nonneg L P adv τs)
    apply Finset.sum_le_sum; intro t _
    apply Finset.sum_le_sum; intro s _
    have hnn := T2_bar_nonneg hT2 hTS hTA (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s
    have hle1 := indProp_le_one (goodEventAt G T P t τs)
    have hle2 := T2_bar_le_global hT2 hTS hTA (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s
    nlinarith
  have hJ := expectedJ_bound hT2 hTS hTA L P adv
  have hP2 := expected_secondOrderPairSum_le hT2 hTS hTA L P adv
  have hSnn : (0 : ℝ) ≤ totalStates G := by positivity
  calc
    _ ≤ 13 * (totalStates G : ℝ) * (15 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2) +
        72 * (totalStates G : ℝ) * (30 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2) := by
      have ha := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ 13 * totalStates G)
      have hb := mul_le_mul_of_nonneg_left hP2 (by positivity : (0 : ℝ) ≤ 72 * totalStates G)
      linarith
    _ = 2355 * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) * (Real.log T) ^ 2 := by ring

-- ============================================================================
-- Lemma 6(4): Bad-State Occupancy Sum Bound
-- ============================================================================

lemma bad_state_occ_bound {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T) :
    (∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
        ∑ s : FullState G,
          indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
            (policyVec (onlinePolicy L adv t τs)) s) *
          uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) ≤
      1 + 92160 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3 +
      4160 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 +
      25120 * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) * (Real.log T) ^ 2 := by
  have hSpos : (0 : ℝ) < totalStates G := by exact_mod_cast one_le_totalStates G
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  -- Pointwise split for each (τs, t, s)
  have hpt : ∀ (τs : TrajSeq G T) (t : Fin T) (s : FullState G),
      let pre := seqPrefix (le_of_lt t.isLt) τs
      let B := confBox G T pre
      let pt := onlinePolicy L adv t τs
      let u := uBound G B pt s
      indProp (goodEventAt G T P t τs) *
        (indProp (isBadState G T B (policyVec pt) s) * u) ≤
      1 / ((totalStates G : ℝ) * (T : ℝ)) +
      768 * (indProp (goodEventAt G T P t τs ∧ 1 / ((totalStates G : ℝ) * (T : ℝ)) ≤ u) *
        ((D1_centered G T pt P pre s) ^ 2 / u)) +
      (416 / 3) * (indProp (goodEventAt G T P t τs) * D2_width G T pt P pre s) +
      (32 / 3) * (indProp (goodEventAt G T P t τs) * T2_bar G T pt P pre s) := by
    intro τs t s pre B pt u
    have hD1_nn := D1_centered_nonneg (T := T) pt P pre s
    have hD2_nn := D2_width_nonneg hT2 hTS hTA pt P pre s
    have hT2_nn := T2_bar_nonneg hT2 hTS hTA pt P pre s
    have hne := confBox_nonempty G T pre
    have hu_nn : 0 ≤ u := le_trans (lBound_nonneg hne pt s) (lBound_le_uBound hne pt s)
    by_cases hE : goodEventAt G T P t τs
    · rw [indProp_pos hE, one_mul]
      by_cases hbad : isBadState G T B (policyVec pt) s
      · rw [indProp_pos hbad, one_mul]
        by_cases hsmall : u < 1 / ((totalStates G : ℝ) * (T : ℝ))
        · have hterm1 : 0 ≤ indProp (goodEventAt G T P t τs ∧ 1 / ((totalStates G : ℝ) * (T : ℝ)) ≤ u) *
              ((D1_centered G T pt P pre s) ^ 2 / u) :=
            mul_nonneg (indProp_nonneg _) (div_nonneg (sq_nonneg _) hu_nn)
          linarith
        · push_neg at hsmall
          have hcond : goodEventAt G T P t τs ∧ 1 / ((totalStates G : ℝ) * (T : ℝ)) ≤ u :=
            ⟨hE, hsmall⟩
          rw [indProp_pos hcond, one_mul]
          have hlow : lBound G B pt s < (1 / 2) * u := by
            rcases hbad with h1 | h2
            · exact h1
            · exfalso; change u < 1 / ((totalStates G : ℝ) * (T : ℝ)) at h2; linarith
          have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hsmall
          set Δ := u - lBound G B pt s
          have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (lBound_le_uBound hne pt s)
          have hΔ_le_u : Δ ≤ u := by linarith [lBound_nonneg hne pt s]
          have hΔ_gt : (1 / 2) * u < Δ := by linarith
          have hu_le_4 : u ≤ 4 * (Δ ^ 2 / u) := by
            rw [mul_div_assoc', le_div_iff₀ hu_pos]
            nlinarith
          have hwd := width_decomposition hT2 hTS hTA pt hE s
          have hlin := sq_div_le_linearized hΔ_nn hΔ_le_u hu_pos
            (a := 12 * D1_centered G T pt P pre s)
            (b := 26 * D2_width G T pt P pre s + 2 * T2_bar G T pt P pre s)
            (by linarith) (by linarith)
          have hsq12 : (12 * D1_centered G T pt P pre s) ^ 2 / u =
              144 * ((D1_centered G T pt P pre s) ^ 2 / u) := by ring
          rw [hsq12] at hlin
          have hinv_pos : 0 ≤ 1 / ((totalStates G : ℝ) * (T : ℝ)) := by positivity
          linarith
      · rw [indProp_neg hbad, zero_mul]
        have h1 : 0 ≤ 1 / ((totalStates G : ℝ) * (T : ℝ)) := by positivity
        have h2 : 0 ≤ indProp (goodEventAt G T P t τs ∧ 1 / ((totalStates G : ℝ) * (T : ℝ)) ≤ u) *
            ((D1_centered G T pt P pre s) ^ 2 / u) :=
          mul_nonneg (indProp_nonneg _) (div_nonneg (sq_nonneg _) hu_nn)
        linarith
    · rw [indProp_neg hE, zero_mul]
      have hnot : ¬ (goodEventAt G T P t τs ∧ 1 / ((totalStates G : ℝ) * (T : ℝ)) ≤ u) :=
        fun h => hE h.1
      rw [indProp_neg hnot, zero_mul, zero_mul, zero_mul]
      positivity
  -- Sum hpt over (τs, t, s)
  have hsum_le :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          ∑ s : FullState G,
            indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy L adv t τs)) s) *
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) ≤
      1 +
      768 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ s : FullState G,
          indProp (goodEventAt G T P t τs ∧
            1 / ((totalStates G : ℝ) * (T : ℝ)) ≤
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
          ((D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ^ 2 /
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) +
      (416 / 3) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ s : FullState G,
          indProp (goodEventAt G T P t τs) *
          D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) +
      (32 / 3) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ s : FullState G,
          indProp (goodEventAt G T P t τs) *
          T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) := by
    have hconst1 :
        (1 : ℝ) = ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ _t : Fin T, ∑ _s : FullState G, (1 / ((totalStates G : ℝ) * (T : ℝ))) := by
      have hinner : (∑ _t : Fin T, ∑ _s : FullState G, (1 / ((totalStates G : ℝ) * (T : ℝ)))) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change (T : ℝ) * ((totalStates G : ℝ) * (1 / ((totalStates G : ℝ) * (T : ℝ)))) = 1
        field_simp [ne_of_gt hSpos, ne_of_gt hTpos]
      rw [hinner]
      simp_rw [mul_one]
      exact (sum_onlineProb_eq_one L P adv).symm
    conv_rhs =>
      arg 1; arg 1; arg 1
      rw [hconst1]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro τs _
    have hrew :
        onlineProb L P adv τs *
          (∑ t : Fin T, indProp (goodEventAt G T P t τs) *
            ∑ s : FullState G,
              indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                (policyVec (onlinePolicy L adv t τs)) s) *
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) =
        ∑ t : Fin T, ∑ s : FullState G,
          onlineProb L P adv τs *
            (indProp (goodEventAt G T P t τs) *
              (indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                (policyVec (onlinePolicy L adv t τs)) s) *
               uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
      rw [Finset.mul_sum, Finset.mul_sum]
    have hrewR :
        onlineProb L P adv τs * (∑ _t : Fin T, ∑ _s : FullState G, (1 / ((totalStates G : ℝ) * (T : ℝ)))) +
        768 * (onlineProb L P adv τs * ∑ t : Fin T, ∑ s : FullState G,
          indProp (goodEventAt G T P t τs ∧
            1 / ((totalStates G : ℝ) * (T : ℝ)) ≤
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
          ((D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ^ 2 /
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) +
        (416 / 3) * (onlineProb L P adv τs * ∑ t : Fin T, ∑ s : FullState G,
          indProp (goodEventAt G T P t τs) *
          D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) +
        (32 / 3) * (onlineProb L P adv τs * ∑ t : Fin T, ∑ s : FullState G,
          indProp (goodEventAt G T P t τs) *
          T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) =
        ∑ t : Fin T, ∑ s : FullState G,
          onlineProb L P adv τs *
            (1 / ((totalStates G : ℝ) * (T : ℝ)) +
             768 * (indProp (goodEventAt G T P t τs ∧
               1 / ((totalStates G : ℝ) * (T : ℝ)) ≤
                 uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
               ((D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ^ 2 /
                 uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) +
             (416 / 3) * (indProp (goodEventAt G T P t τs) *
               D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) +
             (32 / 3) * (indProp (goodEventAt G T P t τs) *
               T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s)) := by
      have hL :
          onlineProb L P adv τs * (∑ _t : Fin T, ∑ _s : FullState G, (1 / ((totalStates G : ℝ) * (T : ℝ)))) +
          768 * (onlineProb L P adv τs * ∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs ∧
              1 / ((totalStates G : ℝ) * (T : ℝ)) ≤
                uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
            ((D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ^ 2 /
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) +
          (416 / 3) * (onlineProb L P adv τs * ∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs) *
            D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) +
          (32 / 3) * (onlineProb L P adv τs * ∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs) *
            T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) =
          onlineProb L P adv τs * (∑ _t : Fin T, ∑ _s : FullState G, (1 / ((totalStates G : ℝ) * (T : ℝ)))) +
          (768 * onlineProb L P adv τs) * (∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs ∧
              1 / ((totalStates G : ℝ) * (T : ℝ)) ≤
                uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
            ((D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ^ 2 /
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) +
          ((416 / 3) * onlineProb L P adv τs) * (∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs) *
            D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) +
          ((32 / 3) * onlineProb L P adv τs) * (∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs) *
            T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) := by ring
      rw [hL, sum_lin4]
      apply Finset.sum_congr rfl; intro t _
      rw [sum_lin4]
      apply Finset.sum_congr rfl; intro s _; ring
    rw [hrew, hrewR]
    exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hpt τs t s) (onlineProb_nonneg L P adv τs)
  have hQ := quad_centered_width_bound hT2 hTS hTA L P adv
  have hD2 := linear_D2_bound hT2 hTS hTA L P adv
  have hT2 := linear_T2_bar_bound hT2 hTS hTA L P adv
  linarith

-- ============================================================================
-- KO-OMD Trajectory Observables and Pathwise Kaczmarz Corollary
-- ============================================================================

def koStateAt (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (adv : DetAdversary G T)
    (k : ℕ) (hk : k ≤ T) (τs : TrajSeq G T) : AlgState G :=
  koRunState G T hT k (onlineHist adv k hk (seqPrefix hk τs))

def koMAt (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (adv : DetAdversary G T)
    (t : Fin T) (τs : TrajSeq G T) : SA G → ℝ :=
  (koStateAt G T hT adv t.val (le_of_lt t.isLt) τs).m

def koRHatAt (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (adv : DetAdversary G T)
    (t : Fin T) (τs : TrajSeq G T) : SA G → ℝ :=
  koRHat G T hT t (onlineHist adv t.val (le_of_lt t.isLt) (seqPrefix (le_of_lt t.isLt) τs))

def koDeltaLoss (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (adv : DetAdversary G T)
    (t : Fin T) (τs : TrajSeq G T) : Loss G :=
  fun x => onlineLoss adv t τs x - koMAt G T hT adv t τs x

def koDeltaL (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (adv : DetAdversary G T)
    (t : Fin T) (τs : TrajSeq G T) : ℝ :=
  onlineTotal adv t τs - innerSA (trajIndicator (τs t)) (koMAt G T hT adv t τs)

def koGT (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (adv : DetAdversary G T)
    (τs : TrajSeq G T) : ℝ :=
  ∑ t : Fin T, (koDeltaL G T hT adv t τs) ^ 2

lemma koDeltaL_eq_episodeLoss {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T) (adv : DetAdversary G T)
    (t : Fin T) (τs : TrajSeq G T) :
    koDeltaL G T hT adv t τs = episodeLoss (τs t) (koDeltaLoss G T hT adv t τs) := by
  unfold koDeltaL onlineTotal koDeltaLoss
  rw [episodeLoss_eq_innerSA, episodeLoss_eq_innerSA]
  unfold innerSA
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro x _; ring

lemma koDeltaLoss_abs_le_one {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T) (adv : DetAdversary G T)
    (t : Fin T) (τs : TrajSeq G T) (x : SA G) :
    |koDeltaLoss G T hT adv t τs x| ≤ 1 := by
  unfold koDeltaLoss koMAt koStateAt
  have hl := onlineLoss_mem_Icc adv t τs x
  have hm := koRunState_m_mem_Icc G T hT t.val
    (onlineHist adv t.val (le_of_lt t.isLt) (seqPrefix (le_of_lt t.isLt) τs)) x
  rw [abs_le]; constructor <;> linarith

lemma ko_kaczmarz_pathwise {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T) (adv : DetAdversary G T)
    (τs : TrajSeq G T) :
    koGT G T hT adv τs ≤
      (1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) +
      2 * (G.H : ℝ) * ∑ t : Fin T,
        if h : t.val + 1 < T then
          ∑ x : SA G, |onlineLoss adv ⟨t.val + 1, h⟩ τs x - onlineLoss adv t τs x|
        else 0 := by
  refine kaczmarz_pathwise_bound (fun t => onlineLoss adv t τs)
    (fun t x => onlineLoss_mem_Icc adv t τs x) τs
    (fun k hk => (koStateAt G T hT adv k hk τs).m) (fun _ => rfl) ?_
  intro t
  unfold koStateAt
  dsimp only [koRunState]
  have hprev : (fun i : Fin t.val =>
      onlineHist adv (t.val + 1) t.isLt (seqPrefix t.isLt τs) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      onlineHist adv t.val (le_of_lt t.isLt) (seqPrefix (le_of_lt t.isLt) τs) := by
    funext i
    exact onlineHist_init adv t.val t.isLt (seqPrefix t.isLt τs) i
  have hlast : onlineHist adv (t.val + 1) t.isLt (seqPrefix t.isLt τs) ⟨t.val, Nat.lt_succ_self _⟩ =
      (τs t, episodeLoss (τs t) (onlineLoss adv t τs)) := by
    have hl := onlineHist_last adv t.val t.isLt (seqPrefix t.isLt τs)
    exact hl
  dsimp only [koStepState]
  split_ifs <;> (dsimp only; rw [hprev, hlast])

lemma expected_koGT_le {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T) (P : Kernel G)
    (adv : DetAdversary G T) :
    (∑ τs : TrajSeq G T, onlineProb (koOMDLearner G T hT) P adv τs * koGT G T hT adv τs) ≤
      (1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) +
      2 * (G.H : ℝ) * detV1 G T (koOMDLearner G T hT) P adv := by
  calc
    (∑ τs : TrajSeq G T, onlineProb (koOMDLearner G T hT) P adv τs * koGT G T hT adv τs)
        ≤ ∑ τs : TrajSeq G T, onlineProb (koOMDLearner G T hT) P adv τs *
            ((1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) +
             2 * (G.H : ℝ) * ∑ t : Fin T,
               if h : t.val + 1 < T then
                 ∑ x : SA G, |onlineLoss adv ⟨t.val + 1, h⟩ τs x - onlineLoss adv t τs x|
               else 0) :=
      Finset.sum_le_sum fun τs _ => mul_le_mul_of_nonneg_left
        (ko_kaczmarz_pathwise hT adv τs) (onlineProb_nonneg _ P adv τs)
    _ = (1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) +
        2 * (G.H : ℝ) * detV1 G T (koOMDLearner G T hT) P adv := by
      unfold detV1
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_onlineProb_eq_one, one_mul]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro τs _; ring

-- ============================================================================
-- Lemma 7 (Pillar B): Transition-Estimation Error on Predictor m_t
-- ============================================================================

-- Pointwise P'-independent bound on |valS0 p P c - valS0 p P' c| (Referee Tip #3!)
lemma pointwise_transition_error_bound {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (p : Policy G) {P P' : Kernel G} {m : ℕ} {pre : TrajSeq G m}
    (hE : goodEventPrefix G T P m pre) (hP' : inBox (confBox G T pre) P')
    {c : Loss G} (hc_abs : ∀ x, |c x| ≤ 1)
    {M_c : ℝ} (_hMc_nn : 0 ≤ M_c)
    (hMc : ∀ (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act)
      (v : G.State ⟨k.val + 1, hk⟩),
      |valAt p P c (k.val + 1) hk v -
        ∑ v' : G.State ⟨k.val + 1, hk⟩, P.p k hk u a v' * valAt p P c (k.val + 1) hk v'| ≤ M_c) :
    |valS0 p P c - valS0 p P' c| ≤
      6 * (∑ k : Fin G.H,
        if hk : k.val + 1 < G.H then
          ∑ u : G.State k, ∑ a : G.Act,
            saOcc p P (⟨k, u⟩, a) *
            Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a)) *
            Real.sqrt (transVar p P c k hk u a)
        else 0) +
      (13 * M_c + 26 * (G.H : ℝ)) * perEpJ G T p P pre +
      72 * (G.H : ℝ) * secondOrderPairSum G T p P pre := by
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hiota8 : 8 < iotaParam G T := hlog.2.1
  have hiota_nn : 0 ≤ iotaParam G T := by linarith
  have hH_nn : (0 : ℝ) ≤ G.H := by positivity
  rw [forward_vdl_s0 p P P' c]
  -- Expand RHS as a sum over k : Fin G.H
  have hRHS_eq :
      6 * (∑ k : Fin G.H,
        if hk : k.val + 1 < G.H then
          ∑ u : G.State k, ∑ a : G.Act,
            saOcc p P (⟨k, u⟩, a) *
            Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a)) *
            Real.sqrt (transVar p P c k hk u a)
        else 0) +
      (13 * M_c + 26 * (G.H : ℝ)) * perEpJ G T p P pre +
      72 * (G.H : ℝ) * secondOrderPairSum G T p P pre =
      ∑ k : Fin G.H,
        if hk : k.val + 1 < G.H then
          ∑ u : G.State k, ∑ a : G.Act,
            saOcc p P (⟨k, u⟩, a) *
            (6 * Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
               visitCountPos pre (⟨k, u⟩, a)) * Real.sqrt (transVar p P c k hk u a) +
             (13 * M_c + 26 * (G.H : ℝ)) * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
               visitCountPos pre (⟨k, u⟩, a) +
             ∑ v : G.State ⟨k.val + 1, hk⟩,
               6 * Real.sqrt (P.p k hk u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
               (12 * (G.H : ℝ) * ∑ j : Fin G.H,
                 if hkj : k.val < j.val ∧ j.val + 1 < G.H then
                   ∑ w : G.State j, ∑ b : G.Act,
                     reachSA p P (k.val + 1) hk v (⟨j, w⟩, b) *
                     Real.sqrt ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
                       visitCountPos pre (⟨j, w⟩, b))
                 else 0))
        else 0 := by
    unfold perEpJ secondOrderPairSum
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : k.val + 1 < G.H
    · rw [dif_pos hk, dif_pos hk, dif_pos hk]
      have hsec :
          72 * (G.H : ℝ) * (∑ j : Fin G.H,
            if hkj : k.val < j.val ∧ j.val + 1 < G.H then
              secondOrderPairTerm G T p P pre k j hkj
            else 0) =
          ∑ u : G.State k, ∑ a : G.Act, saOcc p P (⟨k, u⟩, a) *
            ∑ v : G.State ⟨k.val + 1, hk⟩,
              6 * Real.sqrt (P.p k hk u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
              (12 * (G.H : ℝ) * ∑ j : Fin G.H,
                if hkj : k.val < j.val ∧ j.val + 1 < G.H then
                  ∑ w : G.State j, ∑ b : G.Act,
                    reachSA p P (k.val + 1) hk v (⟨j, w⟩, b) *
                    Real.sqrt ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
                      visitCountPos pre (⟨j, w⟩, b))
                else 0) := by
        symm
        have hpush : ∀ u a,
            saOcc p P (⟨k, u⟩, a) *
              (∑ v : G.State ⟨k.val + 1, hk⟩,
                6 * Real.sqrt (P.p k hk u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
                (12 * (G.H : ℝ) * ∑ j : Fin G.H,
                  if hkj : k.val < j.val ∧ j.val + 1 < G.H then
                    ∑ w : G.State j, ∑ b : G.Act,
                      reachSA p P (k.val + 1) hk v (⟨j, w⟩, b) *
                      Real.sqrt ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
                        visitCountPos pre (⟨j, w⟩, b))
                  else 0)) =
            ∑ j : Fin G.H,
              if hkj : k.val < j.val ∧ j.val + 1 < G.H then
                72 * (G.H : ℝ) *
                  ∑ v : G.State ⟨k.val + 1, hk⟩, ∑ w : G.State j, ∑ b : G.Act,
                    saOcc p P (⟨k, u⟩, a) *
                    Real.sqrt (P.p k hk u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
                    reachSA p P (k.val + 1) hk v (⟨j, w⟩, b) *
                    Real.sqrt ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
                      visitCountPos pre (⟨j, w⟩, b))
              else 0 := by
          intro u a
          rw [Finset.mul_sum]
          have hv_push : ∀ v : G.State ⟨k.val + 1, hk⟩,
              saOcc p P (⟨k, u⟩, a) *
                (6 * Real.sqrt (P.p k hk u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
                  (12 * (G.H : ℝ) * ∑ j : Fin G.H,
                    if hkj : k.val < j.val ∧ j.val + 1 < G.H then
                      ∑ w : G.State j, ∑ b : G.Act,
                        reachSA p P (k.val + 1) hk v (⟨j, w⟩, b) *
                        Real.sqrt ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
                          visitCountPos pre (⟨j, w⟩, b))
                    else 0)) =
              ∑ j : Fin G.H,
                if hkj : k.val < j.val ∧ j.val + 1 < G.H then
                  72 * (G.H : ℝ) *
                    ∑ w : G.State j, ∑ b : G.Act,
                      saOcc p P (⟨k, u⟩, a) *
                      Real.sqrt (P.p k hk u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
                      reachSA p P (k.val + 1) hk v (⟨j, w⟩, b) *
                      Real.sqrt ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
                        visitCountPos pre (⟨j, w⟩, b))
                else 0 := by
            intro v
            rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            by_cases hkj : k.val < j.val ∧ j.val + 1 < G.H
            · rw [dif_pos hkj, dif_pos hkj, Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro w _
              rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
            · rw [dif_neg hkj, dif_neg hkj, mul_zero]
          rw [Finset.sum_congr rfl fun v _ => hv_push v]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          by_cases hkj : k.val < j.val ∧ j.val + 1 < G.H
          · simp only [dif_pos hkj, ← Finset.mul_sum]
          · simp only [dif_neg hkj, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => hpush u a]
        conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        by_cases hkj : k.val < j.val ∧ j.val + 1 < G.H
        · simp only [dif_pos hkj, ← Finset.mul_sum]
          unfold secondOrderPairTerm
          rfl
        · simp only [dif_neg hkj, Finset.sum_const_zero, mul_zero]
      rw [hsec, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      ring
    · rw [dif_neg hk, dif_neg hk, dif_neg hk]
      have h0 : (∑ j : Fin G.H,
          if hkj : k.val < j.val ∧ j.val + 1 < G.H then
            secondOrderPairTerm G T p P pre k j hkj
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        rw [dif_neg (fun hkj => hk (lt_of_le_of_lt hkj.1 (lt_trans (Nat.lt_succ_self _) hkj.2)))]
      rw [h0]; ring
  rw [hRHS_eq]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
  by_cases hk : k.val + 1 < G.H
  · rw [dif_pos hk, dif_pos hk]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg (saOcc_nonneg p P _)]
    apply mul_le_mul_of_nonneg_left _ (saOcc_nonneg p P _)
    set μ := ∑ v : G.State ⟨k.val + 1, hk⟩, P.p k hk u a v * valAt p P c (k.val + 1) hk v
    -- Split valAt P' = (valAt P - μ) + μ + (valAt P' - valAt P); μ cancels
    have hsplit_v :
        (∑ v : G.State ⟨k.val + 1, hk⟩,
          (P.p k hk u a v - P'.p k hk u a v) * valAt p P' c (k.val + 1) hk v) =
        (∑ v : G.State ⟨k.val + 1, hk⟩,
          (P.p k hk u a v - P'.p k hk u a v) * (valAt p P c (k.val + 1) hk v - μ)) +
        (∑ v : G.State ⟨k.val + 1, hk⟩,
          (P.p k hk u a v - P'.p k hk u a v) *
            (valAt p P' c (k.val + 1) hk v - valAt p P c (k.val + 1) hk v)) := by
      have hzero : (∑ v : G.State ⟨k.val + 1, hk⟩, (P.p k hk u a v - P'.p k hk u a v) * μ) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, P.sum_one, P'.sum_one, sub_self, zero_mul]
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ v, (P.p k hk u a v - P'.p k hk u a v) * valAt p P' c (k.val + 1) hk v =
          ((P.p k hk u a v - P'.p k hk u a v) * (valAt p P c (k.val + 1) hk v - μ) +
           (P.p k hk u a v - P'.p k hk u a v) *
             (valAt p P' c (k.val + 1) hk v - valAt p P c (k.val + 1) hk v)) +
          (P.p k hk u a v - P'.p k hk u a v) * μ := fun v => by ring
      rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_add_distrib, hzero, add_zero]
    rw [hsplit_v]
    -- Bound first-order term I1
    have hI1 :
        |∑ v : G.State ⟨k.val + 1, hk⟩,
          (P.p k hk u a v - P'.p k hk u a v) * (valAt p P c (k.val + 1) hk v - μ)| ≤
        6 * Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a)) * Real.sqrt (transVar p P c k hk u a) +
        13 * M_c * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
          visitCountPos pre (⟨k, u⟩, a) := by
      have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun _ : G.State ⟨k.val + 1, hk⟩ => (1 : ℝ))
        (fun v => Real.sqrt (P.p k hk u a v) * |valAt p P c (k.val + 1) hk v - μ|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
      have hvar_eq : (∑ v : G.State ⟨k.val + 1, hk⟩,
          (Real.sqrt (P.p k hk u a v) * |valAt p P c (k.val + 1) hk v - μ|) ^ 2) =
          transVar p P c k hk u a := by
        unfold transVar
        apply Finset.sum_congr rfl; intro v _
        rw [mul_pow, Real.sq_sqrt (P.nonneg k hk u a v), sq_abs]
      rw [hvar_eq] at hcs
      calc
        _ ≤ ∑ v : G.State ⟨k.val + 1, hk⟩,
              |P'.p k hk u a v - P.p k hk u a v| * |valAt p P c (k.val + 1) hk v - μ| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => ?_)
          rw [abs_mul, abs_sub_comm]
        _ ≤ ∑ v : G.State ⟨k.val + 1, hk⟩,
              (6 * Real.sqrt (iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
                (Real.sqrt (P.p k hk u a v) * |valAt p P c (k.val + 1) hk v - μ|) +
               13 * M_c * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) := by
          apply Finset.sum_le_sum; intro v _
          have hker := goodEvent_kernel_diff hT2 hTS hTA hE hP' ⟨⟨k, hk⟩, (u, a, v)⟩
          dsimp only [toEdgeVec] at hker
          have hsq : Real.sqrt (P.p k hk u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) =
              Real.sqrt (iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) * Real.sqrt (P.p k hk u a v) := by
            rw [mul_div_assoc, Real.sqrt_mul (P.nonneg k hk u a v), mul_comm]
          rw [hsq] at hker
          have h1 := mul_le_mul_of_nonneg_right hker (abs_nonneg (valAt p P c (k.val + 1) hk v - μ))
          have h2 : (13 * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
              |valAt p P c (k.val + 1) hk v - μ| ≤
              13 * M_c * iotaParam G T / visitCountPos pre (⟨k, u⟩, a) := by
            have h3 := mul_le_mul_of_nonneg_left (hMc k hk u a v)
              (div_nonneg (by linarith : (0 : ℝ) ≤ 13 * iotaParam G T)
                (le_of_lt (visitCountPos_pos pre (⟨k, u⟩, a))))
            have hMc_eq : (13 * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) * M_c =
                13 * M_c * iotaParam G T / visitCountPos pre (⟨k, u⟩, a) := by ring
            linarith
          linarith
        _ = 6 * Real.sqrt (iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
              (∑ v : G.State ⟨k.val + 1, hk⟩,
                Real.sqrt (P.p k hk u a v) * |valAt p P c (k.val + 1) hk v - μ|) +
            13 * M_c * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [layerCard]; ring
        _ ≤ 6 * Real.sqrt (iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
              (Real.sqrt (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * Real.sqrt (transVar p P c k hk u a)) +
            13 * M_c * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a) := by
          have h1 := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤
            6 * Real.sqrt (iotaParam G T / visitCountPos pre (⟨k, u⟩, a)))
          dsimp only [layerCard] at h1 ⊢
          linarith
        _ = 6 * Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a)) * Real.sqrt (transVar p P c k hk u a) +
            13 * M_c * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a) := by
          have hcomb :
              Real.sqrt (iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
                Real.sqrt (layerCard G ⟨k.val + 1, hk⟩ : ℝ) =
              Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                visitCountPos pre (⟨k, u⟩, a)) := by
            rw [mul_comm, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ layerCard G ⟨k.val + 1, hk⟩)]
            congr 1; ring
          calc
            6 * Real.sqrt (iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
                (Real.sqrt (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * Real.sqrt (transVar p P c k hk u a)) +
                13 * M_c * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                  visitCountPos pre (⟨k, u⟩, a)
                = 6 * (Real.sqrt (iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
                    Real.sqrt (layerCard G ⟨k.val + 1, hk⟩ : ℝ)) *
                    Real.sqrt (transVar p P c k hk u a) +
                  13 * M_c * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                    visitCountPos pre (⟨k, u⟩, a) := by ring
            _ = 6 * Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                    visitCountPos pre (⟨k, u⟩, a)) * Real.sqrt (transVar p P c k hk u a) +
                  13 * M_c * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                    visitCountPos pre (⟨k, u⟩, a) := by rw [hcomb]
    -- Bound second-order term I2
    have hI2 :
        |∑ v : G.State ⟨k.val + 1, hk⟩,
          (P.p k hk u a v - P'.p k hk u a v) *
            (valAt p P' c (k.val + 1) hk v - valAt p P c (k.val + 1) hk v)| ≤
        26 * (G.H : ℝ) * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
          visitCountPos pre (⟨k, u⟩, a) +
        ∑ v : G.State ⟨k.val + 1, hk⟩,
          6 * Real.sqrt (P.p k hk u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
          (12 * (G.H : ℝ) * ∑ j : Fin G.H,
            if hkj : k.val < j.val ∧ j.val + 1 < G.H then
              ∑ w : G.State j, ∑ b : G.Act,
                reachSA p P (k.val + 1) hk v (⟨j, w⟩, b) *
                Real.sqrt ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
                  visitCountPos pre (⟨j, w⟩, b))
            else 0) := by
      have hv_diff_2H : ∀ v : G.State ⟨k.val + 1, hk⟩,
          |valAt p P' c (k.val + 1) hk v - valAt p P c (k.val + 1) hk v| ≤ 2 * (G.H : ℝ) := by
        intro v
        have h1 := abs_valAt_le_H p P' hc_abs (k.val + 1) hk v
        have h2 := abs_valAt_le_H p P hc_abs (k.val + 1) hk v
        have htri := abs_sub_le (valAt p P' c (k.val + 1) hk v) 0 (valAt p P c (k.val + 1) hk v)
        rw [sub_zero, zero_sub, abs_neg] at htri
        linarith
      have hv_diff_vdl : ∀ v : G.State ⟨k.val + 1, hk⟩,
          |valAt p P' c (k.val + 1) hk v - valAt p P c (k.val + 1) hk v| ≤
          12 * (G.H : ℝ) * ∑ j : Fin G.H,
            if hkj : k.val < j.val ∧ j.val + 1 < G.H then
              ∑ w : G.State j, ∑ b : G.Act,
                reachSA p P (k.val + 1) hk v (⟨j, w⟩, b) *
                Real.sqrt ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
                  visitCountPos pre (⟨j, w⟩, b))
            else 0 := by
        intro v
        rw [abs_sub_comm, forward_vdl_general p P P' c (k.val + 1) hk v, Finset.mul_sum]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
        by_cases hkj : k.val < j.val ∧ j.val + 1 < G.H
        · have hcond : k.val + 1 ≤ j.val ∧ j.val + 1 < G.H := ⟨hkj.1, hkj.2⟩
          rw [dif_pos hcond, dif_pos hkj, Finset.mul_sum]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun w _ => ?_)
          rw [Finset.mul_sum]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
          rw [abs_mul, abs_of_nonneg (reachSA_nonneg p P (k.val + 1) hk v (⟨j, w⟩, b))]
          have hinner :
              |∑ z : G.State ⟨j.val + 1, hkj.2⟩,
                (P.p j hkj.2 w b z - P'.p j hkj.2 w b z) *
                valAt p P' c (j.val + 1) hkj.2 z| ≤
              12 * (G.H : ℝ) * Real.sqrt ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
                visitCountPos pre (⟨j, w⟩, b)) := by
            calc
              _ ≤ ∑ z : G.State ⟨j.val + 1, hkj.2⟩,
                    |P'.p j hkj.2 w b z - P.p j hkj.2 w b z| * (G.H : ℝ) := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun z _ => ?_)
                rw [abs_mul, abs_sub_comm]
                exact mul_le_mul_of_nonneg_left (abs_valAt_le_H p P' hc_abs (j.val + 1) hkj.2 z)
                  (abs_nonneg _)
              _ = (G.H : ℝ) * ∑ z : G.State ⟨j.val + 1, hkj.2⟩,
                    |P'.p j hkj.2 w b z - P.p j hkj.2 w b z| := by
                rw [← Finset.sum_mul, mul_comm]
              _ ≤ (G.H : ℝ) * (12 * Real.sqrt ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) *
                    iotaParam G T / visitCountPos pre (⟨j, w⟩, b))) :=
                mul_le_mul_of_nonneg_left
                  (goodEvent_kernel_l1_diff hT2 hTS hTA hE hP' j hkj.2 w b) hH_nn
              _ = _ := by ring
          have hmul := mul_le_mul_of_nonneg_left hinner
            (reachSA_nonneg p P (k.val + 1) hk v (⟨j, w⟩, b))
          linarith
        · have hcond : ¬ (k.val + 1 ≤ j.val ∧ j.val + 1 < G.H) := fun h => hkj ⟨h.1, h.2⟩
          rw [dif_neg hcond, dif_neg hkj, abs_zero, mul_zero]
      calc
        _ ≤ ∑ v : G.State ⟨k.val + 1, hk⟩,
              |P'.p k hk u a v - P.p k hk u a v| *
                |valAt p P' c (k.val + 1) hk v - valAt p P c (k.val + 1) hk v| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => ?_)
          rw [abs_mul, abs_sub_comm]
        _ ≤ ∑ v : G.State ⟨k.val + 1, hk⟩,
              (26 * (G.H : ℝ) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a) +
               6 * Real.sqrt (P.p k hk u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
                 (12 * (G.H : ℝ) * ∑ j : Fin G.H,
                   if hkj : k.val < j.val ∧ j.val + 1 < G.H then
                     ∑ w : G.State j, ∑ b : G.Act,
                       reachSA p P (k.val + 1) hk v (⟨j, w⟩, b) *
                       Real.sqrt ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
                         visitCountPos pre (⟨j, w⟩, b))
                   else 0)) := by
          apply Finset.sum_le_sum; intro v _
          have hker := goodEvent_kernel_diff hT2 hTS hTA hE hP' ⟨⟨k, hk⟩, (u, a, v)⟩
          dsimp only [toEdgeVec] at hker
          have h1 := mul_le_mul_of_nonneg_right hker
            (abs_nonneg (valAt p P' c (k.val + 1) hk v - valAt p P c (k.val + 1) hk v))
          have h2 := mul_le_mul_of_nonneg_left (hv_diff_vdl v)
            (by positivity : 0 ≤ 6 * Real.sqrt (P.p k hk u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)))
          have h3 := mul_le_mul_of_nonneg_left (hv_diff_2H v)
            (div_nonneg (by linarith : (0 : ℝ) ≤ 13 * iotaParam G T)
              (le_of_lt (visitCountPos_pos pre (⟨k, u⟩, a))))
          have h26 : (13 * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) * (2 * (G.H : ℝ)) =
              26 * (G.H : ℝ) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a) := by ring
          linarith
        _ = 26 * (G.H : ℝ) * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a) +
            ∑ v : G.State ⟨k.val + 1, hk⟩,
              6 * Real.sqrt (P.p k hk u a v * iotaParam G T / visitCountPos pre (⟨k, u⟩, a)) *
              (12 * (G.H : ℝ) * ∑ j : Fin G.H,
                if hkj : k.val < j.val ∧ j.val + 1 < G.H then
                  ∑ w : G.State j, ∑ b : G.Act,
                    reachSA p P (k.val + 1) hk v (⟨j, w⟩, b) *
                    Real.sqrt ((layerCard G ⟨j.val + 1, hkj.2⟩ : ℝ) * iotaParam G T /
                      visitCountPos pre (⟨j, w⟩, b))
                else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [layerCard]; ring
    have htri := abs_add_le
      (∑ v : G.State ⟨k.val + 1, hk⟩,
        (P.p k hk u a v - P'.p k hk u a v) * (valAt p P c (k.val + 1) hk v - μ))
      (∑ v : G.State ⟨k.val + 1, hk⟩,
        (P.p k hk u a v - P'.p k hk u a v) *
          (valAt p P' c (k.val + 1) hk v - valAt p P c (k.val + 1) hk v))
    have hcomb_lin :
        13 * M_c * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a) +
        26 * (G.H : ℝ) * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T / visitCountPos pre (⟨k, u⟩, a) =
        (13 * M_c + 26 * (G.H : ℝ)) * (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
          visitCountPos pre (⟨k, u⟩, a) := by ring
    linarith
  · rw [dif_neg hk, dif_neg hk, abs_zero]

-- Helper: Cauchy-Schwarz on the first-order variance sum
private lemma expected_first_order_var_le {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T)
    (cFun : Fin T → TrajSeq G T → Loss G) :
    (∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, ∑ k : Fin G.H,
        if hk : k.val + 1 < G.H then
          ∑ u : G.State k, ∑ a : G.Act,
            saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
            Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
            Real.sqrt (transVar (onlinePolicy L adv t τs) P (cFun t τs) k hk u a)
        else 0) ≤
      Real.sqrt (expectedJ G T L P adv) *
      Real.sqrt (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ k : Fin G.H,
          if hk : k.val + 1 < G.H then
            ∑ u : G.State k, ∑ a : G.Act,
              saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
              transVar (onlinePolicy L adv t τs) P (cFun t τs) k hk u a
          else 0) := by
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hiota8 : 8 < iotaParam G T := hlog.2.1
  have hiota_nn : 0 ≤ iotaParam G T := by linarith
  let KIdx := Σ (k : {k : Fin G.H // k.val + 1 < G.H}), G.State k.1 × G.Act
  let Idx := (TrajSeq G T × Fin T) × KIdx
  let A : Idx → ℝ := fun q =>
    let τs := q.1.1; let t := q.1.2
    let k := q.2.1.1; let hk := q.2.1.2
    let u := q.2.2.1; let a := q.2.2.2
    Real.sqrt (onlineProb L P adv τs *
      (saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
        (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
        visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)))
  let B : Idx → ℝ := fun q =>
    let τs := q.1.1; let t := q.1.2
    let k := q.2.1.1; let hk := q.2.1.2
    let u := q.2.2.1; let a := q.2.2.2
    Real.sqrt (onlineProb L P adv τs *
      saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
      transVar (onlinePolicy L adv t τs) P (cFun t τs) k hk u a)
  have hLHS :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ k : Fin G.H,
          if hk : k.val + 1 < G.H then
            ∑ u : G.State k, ∑ a : G.Act,
              saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
              Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
              Real.sqrt (transVar (onlinePolicy L adv t τs) P (cFun t τs) k hk u a)
          else 0) =
      ∑ q : Idx, A q * B q := by
    simp only [Idx, KIdx, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro τs _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _
    trans (∑ k ∈ Finset.univ.filter (fun k : Fin G.H => k.val + 1 < G.H),
        if hk : k.val + 1 < G.H then
          onlineProb L P adv τs *
            ∑ u : G.State k, ∑ a : G.Act,
              saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
              Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
              Real.sqrt (transVar (onlinePolicy L adv t τs) P (cFun t τs) k hk u a)
        else 0)
    · rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : k.val + 1 < G.H <;> simp [hk]
    · rw [Finset.sum_subtype (Finset.univ.filter (fun k : Fin G.H => k.val + 1 < G.H))
        (p := fun k : Fin G.H => k.val + 1 < G.H) (fun k => by simp), Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro k _
      rw [dif_pos k.2]; simp only [Fintype.sum_prod_type]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      dsimp only [A, B]
      have hprob := onlineProb_nonneg L P adv τs
      have hocc := saOcc_nonneg (onlinePolicy L adv t τs) P (⟨k.1, u⟩, a)
      have hvar := transVar_nonneg (onlinePolicy L adv t τs) P (cFun t τs) k.1 k.2 u a
      have hNpos := visitCountPos_pos (seqPrefix (le_of_lt t.isLt) τs) (⟨k.1, u⟩, a)
      have h1 : 0 ≤ onlineProb L P adv τs *
          (saOcc (onlinePolicy L adv t τs) P (⟨k.1, u⟩, a) *
            (layerCard G ⟨k.1.val + 1, k.2⟩ : ℝ) * iotaParam G T /
            visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k.1, u⟩, a)) := by positivity
      rw [← Real.sqrt_mul h1]
      have hEq :
          onlineProb L P adv τs *
            (saOcc (onlinePolicy L adv t τs) P (⟨k.1, u⟩, a) *
              (layerCard G ⟨k.1.val + 1, k.2⟩ : ℝ) * iotaParam G T /
              visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k.1, u⟩, a)) *
          (onlineProb L P adv τs * saOcc (onlinePolicy L adv t τs) P (⟨k.1, u⟩, a) *
            transVar (onlinePolicy L adv t τs) P (cFun t τs) k.1 k.2 u a) =
          (onlineProb L P adv τs * saOcc (onlinePolicy L adv t τs) P (⟨k.1, u⟩, a)) ^ 2 *
            (((layerCard G ⟨k.1.val + 1, k.2⟩ : ℝ) * iotaParam G T /
              visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k.1, u⟩, a)) *
             transVar (onlinePolicy L adv t τs) P (cFun t τs) k.1 k.2 u a) := by ring
      rw [hEq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hprob hocc),
          Real.sqrt_mul (by positivity)]
      ring
  have hA2 : (∑ q : Idx, (A q) ^ 2) = expectedJ G T L P adv := by
    unfold expectedJ
    simp only [Idx, KIdx, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro τs _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
    symm
    trans (∑ k ∈ Finset.univ.filter (fun k : Fin G.H => k.val + 1 < G.H),
        if hk : k.val + 1 < G.H then
          onlineProb L P adv τs *
            ∑ u : G.State k, ∑ a : G.Act,
              saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
              (layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)
        else 0)
    · rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : k.val + 1 < G.H <;> simp [hk]
    · rw [Finset.sum_subtype (Finset.univ.filter (fun k : Fin G.H => k.val + 1 < G.H))
        (p := fun k : Fin G.H => k.val + 1 < G.H) (fun k => by simp), Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro k _
      rw [dif_pos k.2]; simp only [Fintype.sum_prod_type]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      dsimp only [A]
      rw [Real.sq_sqrt]
      exact mul_nonneg (onlineProb_nonneg L P adv τs)
        (div_nonneg (mul_nonneg (mul_nonneg (saOcc_nonneg _ P _) (by positivity)) hiota_nn)
          (le_of_lt (visitCountPos_pos _ _)))
  have hB2 : (∑ q : Idx, (B q) ^ 2) =
      ∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ k : Fin G.H,
          if hk : k.val + 1 < G.H then
            ∑ u : G.State k, ∑ a : G.Act,
              saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
              transVar (onlinePolicy L adv t τs) P (cFun t τs) k hk u a
          else 0 := by
    simp only [Idx, KIdx, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro τs _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
    symm
    trans (∑ k ∈ Finset.univ.filter (fun k : Fin G.H => k.val + 1 < G.H),
        if hk : k.val + 1 < G.H then
          onlineProb L P adv τs *
            ∑ u : G.State k, ∑ a : G.Act,
              saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
              transVar (onlinePolicy L adv t τs) P (cFun t τs) k hk u a
        else 0)
    · rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : k.val + 1 < G.H <;> simp [hk]
    · rw [Finset.sum_subtype (Finset.univ.filter (fun k : Fin G.H => k.val + 1 < G.H))
        (p := fun k : Fin G.H => k.val + 1 < G.H) (fun k => by simp), Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro k _
      rw [dif_pos k.2]; simp only [Fintype.sum_prod_type]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      dsimp only [B]
      rw [Real.sq_sqrt]
      · ring
      · exact mul_nonneg (mul_nonneg (onlineProb_nonneg L P adv τs) (saOcc_nonneg _ P _))
          (transVar_nonneg _ P _ k.1 k.2 u a)
  rw [hLHS, ← hA2, ← hB2]
  exact sum_mul_le_sqrt_mul_sqrt Finset.univ A B

-- Lemma 7 (Pillar B): Full transition-estimation error bound on m_t
lemma transition_error_on_mt {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (P : Kernel G) (adv : DetAdversary G T) :
    have hT1 : 1 ≤ T := by omega
    (∑ τs : TrajSeq G T, onlineProb (koOMDLearner G T hT1) P adv τs *
      ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
        innerSA (fun x => saOcc (onlinePolicy (koOMDLearner G T hT1) adv t τs) P x -
          koRHatAt G T hT1 adv t τs x) (koMAt G T hT1 adv t τs)) ≤
      24 * Real.log T *
        Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
          detQ G T (koOMDLearner G T hT1) P adv) +
      34 * Real.log T *
        Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
          detV1 G T (koOMDLearner G T hT1) P adv) +
      12 * Real.sqrt (G.H : ℝ) * ((totalStates G : ℝ) * Real.sqrt (totalStates G : ℝ)) *
        (numActions G : ℝ) * Real.log T +
      5685 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 := by
  intro hT1
  set L := koOMDLearner G T hT1
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hLpos : 0 < Real.log T := by linarith [hlog.1]
  have hS_nn : (0 : ℝ) ≤ totalStates G := by positivity
  have hA_nn : (0 : ℝ) ≤ numActions G := by positivity
  have hH_nn : (0 : ℝ) ≤ G.H := by positivity
  -- Step 1: Pointwise bound on E_t using policy_occupancy_realization (eliminating P'_t)
  have hpt : ∀ (τs : TrajSeq G T) (t : Fin T),
      let pre := seqPrefix (le_of_lt t.isLt) τs
      let pt := onlinePolicy L adv t τs
      indProp (goodEventAt G T P t τs) *
        innerSA (fun x => saOcc pt P x - koRHatAt G T hT1 adv t τs x) (koMAt G T hT1 adv t τs) ≤
      6 * (∑ k : Fin G.H,
        if hk : k.val + 1 < G.H then
          ∑ u : G.State k, ∑ a : G.Act,
            saOcc pt P (⟨k, u⟩, a) *
            Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a)) *
            Real.sqrt (transVar pt P (onlineLoss adv t τs) k hk u a)
        else 0) +
      6 * (∑ k : Fin G.H,
        if hk : k.val + 1 < G.H then
          ∑ u : G.State k, ∑ a : G.Act,
            saOcc pt P (⟨k, u⟩, a) *
            Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a)) *
            Real.sqrt (transVar pt P (koDeltaLoss G T hT1 adv t τs) k hk u a)
        else 0) +
      91 * (G.H : ℝ) * perEpJ G T pt P pre +
      144 * (G.H : ℝ) * secondOrderPairSum G T pt P pre := by
    intro τs t pre pt
    have h1_nn : 0 ≤ ∑ k : Fin G.H,
        if hk : k.val + 1 < G.H then
          ∑ u : G.State k, ∑ a : G.Act,
            saOcc pt P (⟨k, u⟩, a) *
            Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a)) *
            Real.sqrt (transVar pt P (onlineLoss adv t τs) k hk u a)
        else 0 := Finset.sum_nonneg fun k _ => by
      by_cases hk : k.val + 1 < G.H
      · rw [dif_pos hk]
        exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
          mul_nonneg (mul_nonneg (saOcc_nonneg pt P _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      · rw [dif_neg hk]
    have h2_nn : 0 ≤ ∑ k : Fin G.H,
        if hk : k.val + 1 < G.H then
          ∑ u : G.State k, ∑ a : G.Act,
            saOcc pt P (⟨k, u⟩, a) *
            Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
              visitCountPos pre (⟨k, u⟩, a)) *
            Real.sqrt (transVar pt P (koDeltaLoss G T hT1 adv t τs) k hk u a)
        else 0 := Finset.sum_nonneg fun k _ => by
      by_cases hk : k.val + 1 < G.H
      · rw [dif_pos hk]
        exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
          mul_nonneg (mul_nonneg (saOcc_nonneg pt P _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      · rw [dif_neg hk]
    have hJ_nn := perEpJ_nonneg hT2 hTS hTA pt P pre
    have hP2_nn : 0 ≤ secondOrderPairSum G T pt P pre := by
      unfold secondOrderPairSum
      refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => ?_
      by_cases hkj : k.val < j.val ∧ j.val + 1 < G.H
      · rw [dif_pos hkj]; exact secondOrderPairTerm_nonneg pt P pre k j hkj
      · rw [dif_neg hkj]
    by_cases hE : goodEventAt G T P t τs
    · rw [indProp_pos hE, one_mul]
      -- Realize koRHatAt via some P' ∈ confBox G T pre
      have hmem : koRHatAt G T hT1 adv t τs ∈ margPoly G T (confBox G T pre) := by
        have hm := koRHat_mem G T hT1 t (onlineHist adv t.val (le_of_lt t.isLt) pre)
        have hpre_eq : (fun i : Fin t.val => (onlineHist adv t.val (le_of_lt t.isLt) pre i).1) = pre :=
          funext fun i => onlineHist_fst adv t.val (le_of_lt t.isLt) pre i
        rwa [hpre_eq] at hm
      have hr_nn : ∀ x, 0 ≤ koRHatAt G T hT1 adv t τs x :=
        fun x => ((margPoly_mem_bounds hmem).1 x).1
      rcases policy_occupancy_realization (confBox_nonempty G T pre) hmem hr_nn with
        ⟨P', hP'box, hP'sa, _⟩
      have hpt_eq : extractPolicy (koRHatAt G T hT1 adv t τs) hr_nn = pt := rfl
      rw [hpt_eq] at hP'sa
      -- Split m_t = ℓ_t - δ_t and convert innerSA to valS0 differences
      have hinner_eq :
          innerSA (fun x => saOcc pt P x - koRHatAt G T hT1 adv t τs x) (koMAt G T hT1 adv t τs) =
          (valS0 pt P (onlineLoss adv t τs) - valS0 pt P' (onlineLoss adv t τs)) -
          (valS0 pt P (koDeltaLoss G T hT1 adv t τs) - valS0 pt P' (koDeltaLoss G T hT1 adv t τs)) := by
        rw [valS0_eq_innerSA, valS0_eq_innerSA, valS0_eq_innerSA, valS0_eq_innerSA]
        unfold innerSA koDeltaLoss
        simp_rw [← hP'sa, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [hinner_eq]
      -- Bound |valS0 P ℓ_t - valS0 P' ℓ_t| with M_c = H (since ℓ_t ∈ [0, 1] ⇒ valAt ∈ [0, H])
      have hℓ_abs : ∀ x, |onlineLoss adv t τs x| ≤ 1 := fun x =>
        abs_le.mpr ⟨by linarith [(onlineLoss_mem_Icc adv t τs x).1], (onlineLoss_mem_Icc adv t τs x).2⟩
      have hMℓ : ∀ (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act)
          (v : G.State ⟨k.val + 1, hk⟩),
          |valAt pt P (onlineLoss adv t τs) (k.val + 1) hk v -
            ∑ v' : G.State ⟨k.val + 1, hk⟩,
              P.p k hk u a v' * valAt pt P (onlineLoss adv t τs) (k.val + 1) hk v'| ≤ (G.H : ℝ) := by
        intro k hk u a v
        have hv0 : 0 ≤ valAt pt P (onlineLoss adv t τs) (k.val + 1) hk v :=
          valAt_nonneg pt P (fun x => (onlineLoss_mem_Icc adv t τs x).1) (k.val + 1) hk v
        have hvH : valAt pt P (onlineLoss adv t τs) (k.val + 1) hk v ≤ (G.H : ℝ) :=
          le_trans (le_abs_self _) (abs_valAt_le_H pt P hℓ_abs (k.val + 1) hk v)
        have hμ0 : 0 ≤ ∑ v' : G.State ⟨k.val + 1, hk⟩,
            P.p k hk u a v' * valAt pt P (onlineLoss adv t τs) (k.val + 1) hk v' :=
          Finset.sum_nonneg fun v' _ => mul_nonneg (P.nonneg k hk u a v')
            (valAt_nonneg pt P (fun x => (onlineLoss_mem_Icc adv t τs x).1) (k.val + 1) hk v')
        have hμH : (∑ v' : G.State ⟨k.val + 1, hk⟩,
            P.p k hk u a v' * valAt pt P (onlineLoss adv t τs) (k.val + 1) hk v') ≤ (G.H : ℝ) := by
          calc
            _ ≤ ∑ v' : G.State ⟨k.val + 1, hk⟩, P.p k hk u a v' * (G.H : ℝ) :=
              Finset.sum_le_sum fun v' _ => mul_le_mul_of_nonneg_left
                (le_trans (le_abs_self _) (abs_valAt_le_H pt P hℓ_abs (k.val + 1) hk v'))
                (P.nonneg k hk u a v')
            _ = (G.H : ℝ) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
        rw [abs_le]; constructor <;> linarith
      have hBℓ := pointwise_transition_error_bound hT2 hTS hTA pt hE hP'box hℓ_abs hH_nn hMℓ
      -- Bound |valS0 P δ_t - valS0 P' δ_t| with M_c = 2 * H
      have hδ_abs := koDeltaLoss_abs_le_one hT1 adv t τs
      have hMδ : ∀ (k : Fin G.H) (hk : k.val + 1 < G.H) (u : G.State k) (a : G.Act)
          (v : G.State ⟨k.val + 1, hk⟩),
          |valAt pt P (koDeltaLoss G T hT1 adv t τs) (k.val + 1) hk v -
            ∑ v' : G.State ⟨k.val + 1, hk⟩,
              P.p k hk u a v' * valAt pt P (koDeltaLoss G T hT1 adv t τs) (k.val + 1) hk v'| ≤
            2 * (G.H : ℝ) := by
        intro k hk u a v
        have hv := abs_valAt_le_H pt P hδ_abs (k.val + 1) hk v
        have hμ : |∑ v' : G.State ⟨k.val + 1, hk⟩,
            P.p k hk u a v' * valAt pt P (koDeltaLoss G T hT1 adv t τs) (k.val + 1) hk v'| ≤ (G.H : ℝ) := by
          calc
            _ ≤ ∑ v' : G.State ⟨k.val + 1, hk⟩, P.p k hk u a v' * (G.H : ℝ) := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v' _ => ?_)
              rw [abs_mul, abs_of_nonneg (P.nonneg k hk u a v')]
              exact mul_le_mul_of_nonneg_left (abs_valAt_le_H pt P hδ_abs (k.val + 1) hk v')
                (P.nonneg k hk u a v')
            _ = (G.H : ℝ) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
        have htri := abs_sub_le (valAt pt P (koDeltaLoss G T hT1 adv t τs) (k.val + 1) hk v) 0
          (∑ v' : G.State ⟨k.val + 1, hk⟩,
            P.p k hk u a v' * valAt pt P (koDeltaLoss G T hT1 adv t τs) (k.val + 1) hk v')
        rw [sub_zero, zero_sub, abs_neg] at htri
        linarith
      have hBδ := pointwise_transition_error_bound hT2 hTS hTA pt hE hP'box hδ_abs (by positivity) hMδ
      have htri1 := le_abs_self (valS0 pt P (onlineLoss adv t τs) - valS0 pt P' (onlineLoss adv t τs))
      have htri2 := neg_le_abs (valS0 pt P (koDeltaLoss G T hT1 adv t τs) -
        valS0 pt P' (koDeltaLoss G T hT1 adv t τs))
      linarith
    · rw [indProp_neg hE, zero_mul]
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 91 * (G.H : ℝ)) hJ_nn,
                mul_nonneg (by positivity : (0 : ℝ) ≤ 144 * (G.H : ℝ)) hP2_nn]
  -- Step 2: Sum hpt over (τs, t) weighted by onlineProb
  have hsum_step :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - koRHatAt G T hT1 adv t τs x)
            (koMAt G T hT1 adv t τs)) ≤
      6 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ k : Fin G.H,
          if hk : k.val + 1 < G.H then
            ∑ u : G.State k, ∑ a : G.Act,
              saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
              Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
              Real.sqrt (transVar (onlinePolicy L adv t τs) P (onlineLoss adv t τs) k hk u a)
          else 0) +
      6 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ k : Fin G.H,
          if hk : k.val + 1 < G.H then
            ∑ u : G.State k, ∑ a : G.Act,
              saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
              Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
              Real.sqrt (transVar (onlinePolicy L adv t τs) P (koDeltaLoss G T hT1 adv t τs) k hk u a)
          else 0) +
      91 * (G.H : ℝ) * expectedJ G T L P adv +
      144 * (G.H : ℝ) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, secondOrderPairSum G T (onlinePolicy L adv t τs) P
          (seqPrefix (le_of_lt t.isLt) τs)) := by
    have hRHS_eq :
        6 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ k : Fin G.H,
            if hk : k.val + 1 < G.H then
              ∑ u : G.State k, ∑ a : G.Act,
                saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
                Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                  visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
                Real.sqrt (transVar (onlinePolicy L adv t τs) P (onlineLoss adv t τs) k hk u a)
            else 0) +
        6 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ k : Fin G.H,
            if hk : k.val + 1 < G.H then
              ∑ u : G.State k, ∑ a : G.Act,
                saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
                Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                  visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
                Real.sqrt (transVar (onlinePolicy L adv t τs) P (koDeltaLoss G T hT1 adv t τs) k hk u a)
            else 0) +
        91 * (G.H : ℝ) * expectedJ G T L P adv +
        144 * (G.H : ℝ) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, secondOrderPairSum G T (onlinePolicy L adv t τs) P
            (seqPrefix (le_of_lt t.isLt) τs)) =
        ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T,
            (6 * (∑ k : Fin G.H,
              if hk : k.val + 1 < G.H then
                ∑ u : G.State k, ∑ a : G.Act,
                  saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
                  Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                    visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
                  Real.sqrt (transVar (onlinePolicy L adv t τs) P (onlineLoss adv t τs) k hk u a)
              else 0) +
             6 * (∑ k : Fin G.H,
              if hk : k.val + 1 < G.H then
                ∑ u : G.State k, ∑ a : G.Act,
                  saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
                  Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                    visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
                  Real.sqrt (transVar (onlinePolicy L adv t τs) P (koDeltaLoss G T hT1 adv t τs) k hk u a)
              else 0) +
             91 * (G.H : ℝ) * perEpJ G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) +
             144 * (G.H : ℝ) * secondOrderPairSum G T (onlinePolicy L adv t τs) P
               (seqPrefix (le_of_lt t.isLt) τs)) := by
      rw [expectedJ_eq_sum_perEpJ, sum_lin4]
      apply Finset.sum_congr rfl; intro τs _
      have hL :
          6 * (onlineProb L P adv τs * ∑ t : Fin T, ∑ k : Fin G.H,
            if hk : k.val + 1 < G.H then
              ∑ u : G.State k, ∑ a : G.Act,
                saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
                Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                  visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
                Real.sqrt (transVar (onlinePolicy L adv t τs) P (onlineLoss adv t τs) k hk u a)
            else 0) +
          6 * (onlineProb L P adv τs * ∑ t : Fin T, ∑ k : Fin G.H,
            if hk : k.val + 1 < G.H then
              ∑ u : G.State k, ∑ a : G.Act,
                saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
                Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                  visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
                Real.sqrt (transVar (onlinePolicy L adv t τs) P (koDeltaLoss G T hT1 adv t τs) k hk u a)
            else 0) +
          91 * (G.H : ℝ) * (onlineProb L P adv τs * ∑ t : Fin T,
            perEpJ G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs)) +
          144 * (G.H : ℝ) * (onlineProb L P adv τs * ∑ t : Fin T,
            secondOrderPairSum G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs)) =
          onlineProb L P adv τs *
            (6 * (∑ t : Fin T, ∑ k : Fin G.H,
              if hk : k.val + 1 < G.H then
                ∑ u : G.State k, ∑ a : G.Act,
                  saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
                  Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                    visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
                  Real.sqrt (transVar (onlinePolicy L adv t τs) P (onlineLoss adv t τs) k hk u a)
              else 0) +
             6 * (∑ t : Fin T, ∑ k : Fin G.H,
              if hk : k.val + 1 < G.H then
                ∑ u : G.State k, ∑ a : G.Act,
                  saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
                  Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                    visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
                  Real.sqrt (transVar (onlinePolicy L adv t τs) P (koDeltaLoss G T hT1 adv t τs) k hk u a)
              else 0) +
             (91 * (G.H : ℝ)) * (∑ t : Fin T,
               perEpJ G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs)) +
             (144 * (G.H : ℝ)) * (∑ t : Fin T,
               secondOrderPairSum G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs))) := by ring
      rw [hL, sum_lin4]
    rw [hRHS_eq]
    exact Finset.sum_le_sum fun τs _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ => hpt τs t) (onlineProb_nonneg L P adv τs)
  -- Step 3: Bound the two Cauchy-Schwarz first-order terms
  have hJ_bd := expectedJ_bound hT2 hTS hTA L P adv
  have h6sqrtJ : 6 * Real.sqrt (expectedJ G T L P adv) ≤
      24 * Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) := by
    have h1 : Real.sqrt (expectedJ G T L P adv) ≤
        Real.sqrt (15 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2) :=
      Real.sqrt_le_sqrt hJ_bd
    have h2 : Real.sqrt (15 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2) =
        Real.sqrt 15 * Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) := by
      have hEq : 15 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 =
          (15 * (Real.log T) ^ 2) * ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) := by ring
      rw [hEq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (le_of_lt hLpos)]
    have h615 : 6 * Real.sqrt 15 ≤ 24 := by
      have : Real.sqrt 15 ≤ 4 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
      linarith
    have hnn : 0 ≤ Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) := by
      positivity
    calc
      6 * Real.sqrt (expectedJ G T L P adv)
          ≤ 6 * (Real.sqrt 15 * Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ))) := by
        rw [← h2]; linarith
      _ = (6 * Real.sqrt 15) * (Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ))) := by
        ring
      _ ≤ 24 * (Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ))) :=
        mul_le_mul_of_nonneg_right h615 hnn
      _ = _ := by ring
  -- First-order term for ℓ_t: variance sum is literally detQ
  have hQ_term :
      6 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ k : Fin G.H,
          if hk : k.val + 1 < G.H then
            ∑ u : G.State k, ∑ a : G.Act,
              saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
              Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
              Real.sqrt (transVar (onlinePolicy L adv t τs) P (onlineLoss adv t τs) k hk u a)
          else 0) ≤
      24 * Real.log T *
        Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detQ G T L P adv) := by
    have hcs := expected_first_order_var_le hT2 hTS hTA L P adv (fun t τs => onlineLoss adv t τs)
    calc
      _ ≤ 6 * (Real.sqrt (expectedJ G T L P adv) * Real.sqrt (detQ G T L P adv)) := by
        unfold detQ; linarith
      _ = (6 * Real.sqrt (expectedJ G T L P adv)) * Real.sqrt (detQ G T L P adv) := by ring
      _ ≤ (24 * Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ))) *
            Real.sqrt (detQ G T L P adv) :=
        mul_le_mul_of_nonneg_right h6sqrtJ (Real.sqrt_nonneg _)
      _ = 24 * Real.log T *
            Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detQ G T L P adv) := by
        rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
  -- First-order term for δ_t: variance sum ≤ E[G_T] ≤ 2 H V1 + (1/4) H S A
  have hvar_delta_le :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ k : Fin G.H,
          if hk : k.val + 1 < G.H then
            ∑ u : G.State k, ∑ a : G.Act,
              saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
              transVar (onlinePolicy L adv t τs) P (koDeltaLoss G T hT1 adv t τs) k hk u a
          else 0) ≤
      (1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) +
      2 * (G.H : ℝ) * detV1 G T L P adv := by
    have hltv :
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ k : Fin G.H,
            if hk : k.val + 1 < G.H then
              ∑ u : G.State k, ∑ a : G.Act,
                saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
                transVar (onlinePolicy L adv t τs) P (koDeltaLoss G T hT1 adv t τs) k hk u a
            else 0) ≤
        ∑ τs : TrajSeq G T, onlineProb L P adv τs * koGT G T hT1 adv τs := by
      -- Apply law_of_total_variance episode-by-episode, then online_tower_episode
      have h1 :
          (∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ∑ t : Fin T, ∑ k : Fin G.H,
              if hk : k.val + 1 < G.H then
                ∑ u : G.State k, ∑ a : G.Act,
                  saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
                  transVar (onlinePolicy L adv t τs) P (koDeltaLoss G T hT1 adv t τs) k hk u a
              else 0) ≤
          ∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ∑ t : Fin T, ∑ τ : Traj G,
              trajProb (onlinePolicy L adv t τs) P τ *
                (episodeLoss τ (koDeltaLoss G T hT1 adv t τs)) ^ 2 := by
        apply Finset.sum_le_sum; intro τs _
        apply mul_le_mul_of_nonneg_left _ (onlineProb_nonneg L P adv τs)
        exact Finset.sum_le_sum fun t _ =>
          law_of_total_variance (onlinePolicy L adv t τs) P (koDeltaLoss G T hT1 adv t τs)
      have h2 :
          (∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ∑ t : Fin T, ∑ τ : Traj G,
              trajProb (onlinePolicy L adv t τs) P τ *
                (episodeLoss τ (koDeltaLoss G T hT1 adv t τs)) ^ 2) =
          ∑ τs : TrajSeq G T, onlineProb L P adv τs * koGT G T hT1 adv τs := by
        unfold koGT
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        let δPre : TrajSeq G t.val → Loss G := fun pre x =>
          adv.loss t (onlineHist adv t.val (le_of_lt t.isLt) pre) x -
          (koRunState G T hT1 t.val (onlineHist adv t.val (le_of_lt t.isLt) pre)).m x
        have ht := (online_tower_episode L P adv t (fun _ => 1)
          (fun pre τ => (episodeLoss τ (δPre pre)) ^ 2)).symm
        simp only [mul_one] at ht
        trans (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          (∑ τ : Traj G, trajProb (onlinePolicy L adv t τs) P τ *
            (episodeLoss τ (δPre (seqPrefix (le_of_lt t.isLt) τs))) ^ 2))
        · apply Finset.sum_congr rfl; intro τs _; rw [← Finset.mul_sum]; rfl
        · rw [ht]
          apply Finset.sum_congr rfl; intro τs _
          rw [koDeltaL_eq_episodeLoss]; rfl
      rw [← h2]
      exact h1
    exact le_trans hltv (expected_koGT_le hT1 P adv)
  have hdelta_term :
      6 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ k : Fin G.H,
          if hk : k.val + 1 < G.H then
            ∑ u : G.State k, ∑ a : G.Act,
              saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
              Real.sqrt ((layerCard G ⟨k.val + 1, hk⟩ : ℝ) * iotaParam G T /
                visitCountPos (seqPrefix (le_of_lt t.isLt) τs) (⟨k, u⟩, a)) *
              Real.sqrt (transVar (onlinePolicy L adv t τs) P (koDeltaLoss G T hT1 adv t τs) k hk u a)
          else 0) ≤
      34 * Real.log T *
        Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detV1 G T L P adv) +
      12 * Real.sqrt (G.H : ℝ) * ((totalStates G : ℝ) * Real.sqrt (totalStates G : ℝ)) *
        (numActions G : ℝ) * Real.log T := by
    have hcs := expected_first_order_var_le hT2 hTS hTA L P adv (fun t τs => koDeltaLoss G T hT1 adv t τs)
    have hV1_nn := detV1_nonneg G T L P adv
    have hsq_split :
        Real.sqrt ((1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) +
          2 * (G.H : ℝ) * detV1 G T L P adv) ≤
        Real.sqrt ((1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ)) +
        Real.sqrt (2 * (G.H : ℝ) * detV1 G T L P adv) :=
      sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
    have hterm_a :
        24 * Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) *
          Real.sqrt ((1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ)) =
        12 * Real.sqrt (G.H : ℝ) * ((totalStates G : ℝ) * Real.sqrt (totalStates G : ℝ)) *
          (numActions G : ℝ) * Real.log T := by
      have h1 : Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) =
          (totalStates G : ℝ) * Real.sqrt (numActions G : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hS_nn]
      have h2 : Real.sqrt ((1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ)) =
          (1 / 2) * Real.sqrt (G.H : ℝ) * Real.sqrt (totalStates G : ℝ) * Real.sqrt (numActions G : ℝ) := by
        have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by norm_num), h14]
      rw [h1, h2]
      have hAA : Real.sqrt (numActions G : ℝ) * Real.sqrt (numActions G : ℝ) = (numActions G : ℝ) :=
        Real.mul_self_sqrt hA_nn
      calc
        24 * Real.log T * ((totalStates G : ℝ) * Real.sqrt (numActions G : ℝ)) *
            ((1 / 2) * Real.sqrt (G.H : ℝ) * Real.sqrt (totalStates G : ℝ) * Real.sqrt (numActions G : ℝ))
            = 12 * Real.sqrt (G.H : ℝ) * ((totalStates G : ℝ) * Real.sqrt (totalStates G : ℝ)) *
              (Real.sqrt (numActions G : ℝ) * Real.sqrt (numActions G : ℝ)) * Real.log T := by ring
        _ = _ := by rw [hAA]
    have hterm_b :
        24 * Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) *
          Real.sqrt (2 * (G.H : ℝ) * detV1 G T L P adv) ≤
        34 * Real.log T *
          Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detV1 G T L P adv) := by
      have h24 : 24 * Real.sqrt 2 ≤ 34 := by
        have : Real.sqrt 2 ≤ 34 / 24 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
        linarith
      have hrew :
          Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) *
            Real.sqrt (2 * (G.H : ℝ) * detV1 G T L P adv) =
          Real.sqrt 2 *
            Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detV1 G T L P adv) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      calc
        24 * Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) *
            Real.sqrt (2 * (G.H : ℝ) * detV1 G T L P adv)
            = (24 * Real.sqrt 2) * (Real.log T *
              Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detV1 G T L P adv)) := by
          rw [mul_assoc (24 * Real.log T), hrew]; ring
        _ ≤ 34 * (Real.log T *
              Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detV1 G T L P adv)) :=
          mul_le_mul_of_nonneg_right h24 (by positivity)
        _ = _ := by ring
    calc
      _ ≤ 6 * (Real.sqrt (expectedJ G T L P adv) *
            Real.sqrt (∑ τs : TrajSeq G T, onlineProb L P adv τs *
              ∑ t : Fin T, ∑ k : Fin G.H,
                if hk : k.val + 1 < G.H then
                  ∑ u : G.State k, ∑ a : G.Act,
                    saOcc (onlinePolicy L adv t τs) P (⟨k, u⟩, a) *
                    transVar (onlinePolicy L adv t τs) P (koDeltaLoss G T hT1 adv t τs) k hk u a
                else 0)) := mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ (6 * Real.sqrt (expectedJ G T L P adv)) *
            Real.sqrt ((1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) +
              2 * (G.H : ℝ) * detV1 G T L P adv) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar_delta_le) (by positivity)
      _ ≤ (24 * Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ))) *
            (Real.sqrt ((1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ)) +
             Real.sqrt (2 * (G.H : ℝ) * detV1 G T L P adv)) :=
        mul_le_mul h6sqrtJ hsq_split (Real.sqrt_nonneg _) (by positivity)
      _ = 24 * Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) *
            Real.sqrt ((1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ)) +
          24 * Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) *
            Real.sqrt (2 * (G.H : ℝ) * detV1 G T L P adv) := by ring
      _ ≤ _ := by rw [hterm_a]; linarith
  -- Step 4: Combine with J_bd and expected_secondOrderPairSum_le
  -- 91 * 15 + 144 * 30 = 1365 + 4320 = 5685!
  have hP2_bd := expected_secondOrderPairSum_le hT2 hTS hTA L P adv
  have hJ_mul := mul_le_mul_of_nonneg_left hJ_bd (by positivity : (0 : ℝ) ≤ 91 * (G.H : ℝ))
  have hP2_mul := mul_le_mul_of_nonneg_left hP2_bd (by positivity : (0 : ℝ) ≤ 144 * (G.H : ℝ))
  linarith

-- ============================================================================
-- Stage 6: Lemma 8 (Pointwise Optimism, Exact Inner Product, Local Norms,
--          Global Magnitude) and Lemma 9 (Pillar C: Shifted Log-Barrier
--          Optimistic OMD Across Doubling Epochs)
-- ============================================================================

-- Helper: rHat (s, a) = stateMarg rHat s * (extractPolicy rHat hr_nn).prob s.1 s.2 a
lemma rHat_eq_marg_mul_extractPolicy {G : LayeredSpec} {r : SA G → ℝ} (hr_nn : ∀ x, 0 ≤ r x)
    (s : FullState G) (a : G.Act) :
    r (s, a) = stateMarg r s * (extractPolicy r hr_nn).prob s.1 s.2 a := by
  dsimp only [extractPolicy, extractPolicyVec]
  by_cases hpos : 0 < stateMarg r s
  · rw [if_pos hpos, mul_div_cancel₀ _ (ne_of_gt hpos)]
  · rw [if_neg hpos]
    have hnn : 0 ≤ stateMarg r s := Finset.sum_nonneg fun a' _ => hr_nn (s, a')
    have h0 : stateMarg r s = 0 := by linarith
    have hra0 : r (s, a) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => hr_nn (s, a')).mp h0 a (Finset.mem_univ a)
    rw [h0, hra0, zero_mul]

lemma stateMarg_le_uBound {G : LayeredSpec} {T : ℕ} {B : BoxBounds G}
    (hBne : (boxKernelSet G B).Nonempty) {r : SA G → ℝ} (hr : r ∈ margPoly G T B)
    (hr_nn : ∀ x, 0 ≤ r x) (s : FullState G) :
    stateMarg r s ≤ uBound G B (extractPolicy r hr_nn) s := by
  rcases policy_occupancy_realization hBne hr hr_nn with ⟨P', hP'box, _, hP'st⟩
  rw [← hP'st s]
  exact stateOcc_le_uBound (extractPolicy r hr_nn) hP'box s

lemma lBound_le_stateMarg {G : LayeredSpec} {T : ℕ} {B : BoxBounds G}
    (hBne : (boxKernelSet G B).Nonempty) {r : SA G → ℝ} (hr : r ∈ margPoly G T B)
    (hr_nn : ∀ x, 0 ≤ r x) (s : FullState G) :
    lBound G B (extractPolicy r hr_nn) s ≤ stateMarg r s := by
  rcases policy_occupancy_realization hBne hr hr_nn with ⟨P', hP'box, _, hP'st⟩
  rw [← hP'st s]
  exact lBound_le_stateOcc (extractPolicy r hr_nn) hP'box s

-- ============================================================================
-- Lemma 8(1): Pointwise and Expected Optimism of signSplitEst
-- ============================================================================

lemma signSplitEst_optimism {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T) {B : BoxBounds G}
    (P : Kernel G) (hPbox : inBox B P)
    {rHat : SA G → ℝ} (hrHat : rHat ∈ margPoly G T B) (hr_nn : ∀ x, 0 ≤ rHat x)
    {δ : Loss G} (hδ : ∀ x, |δ x| ≤ 1) (x : SA G) :
    let p := extractPolicy rHat hr_nn
    (∑ τ : Traj G, trajProb p P τ *
      signSplitEst G T B (policyVec p) τ (episodeLoss τ δ) x) ≤ advAt p P δ x := by
  intro p
  rcases x with ⟨⟨h, s⟩, a⟩
  by_cases hbad : isBadState G T B (policyVec p) ⟨h, s⟩
  · have hconst : ∀ τ : Traj G,
        signSplitEst G T B (policyVec p) τ (episodeLoss τ δ) (⟨h, s⟩, a) = -(2 * (G.H : ℝ)) := by
      intro τ; unfold signSplitEst; exact if_pos hbad
    rw [Finset.sum_congr rfl fun τ _ => by rw [hconst τ], ← Finset.sum_mul,
        sum_trajProb_eq_one, one_mul]
    unfold advAt
    have hq := abs_qVal_le_H p P hδ h.val h.isLt s a
    have hv := abs_valAt_le_H p P hδ h.val h.isLt s
    have hq_lo := (abs_le.mp hq).1
    have hv_hi := (abs_le.mp hv).2
    linarith
  · -- Good state: 0 < 1/(2ST) ≤ l ≤ d^p(s; P) ≤ u
    have hnot_or : ¬ (lBound G B p ⟨h, s⟩ < (1 / 2) * uBound G B p ⟨h, s⟩) ∧
        ¬ (uBound G B p ⟨h, s⟩ < 1 / ((totalStates G : ℝ) * (T : ℝ))) := not_or.mp hbad
    have hu_ge : 1 / ((totalStates G : ℝ) * (T : ℝ)) ≤ uBound G B p ⟨h, s⟩ := le_of_not_gt hnot_or.2
    have hl_ge : (1 / 2) * uBound G B p ⟨h, s⟩ ≤ lBound G B p ⟨h, s⟩ := le_of_not_gt hnot_or.1
    have hSpos : (0 : ℝ) < totalStates G := by exact_mod_cast one_le_totalStates G
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    have hu_pos : 0 < uBound G B p ⟨h, s⟩ := lt_of_lt_of_le (by positivity) hu_ge
    have hl_pos : 0 < lBound G B p ⟨h, s⟩ := by linarith
    have hl_le_d : lBound G B p ⟨h, s⟩ ≤ stateOcc p P h.val h.isLt s :=
      lBound_le_stateOcc p hPbox ⟨h, s⟩
    have hd_le_u : stateOcc p P h.val h.isLt s ≤ uBound G B p ⟨h, s⟩ :=
      stateOcc_le_uBound p hPbox ⟨h, s⟩
    have hd_pos : 0 < stateOcc p P h.val h.isLt s := lt_of_lt_of_le hl_pos hl_le_d
    have hpa_pos : 0 < p.prob h s a := by
      have hge := extractPolicy_ge_min hT hrHat hr_nn h s a
      have hApos : (0 : ℝ) < numActions G := by exact_mod_cast one_le_numActions G
      exact lt_of_lt_of_le (by positivity) hge
    set u := uBound G B p ⟨h, s⟩
    set l := lBound G B p ⟨h, s⟩
    set d := stateOcc p P h.val h.isLt s
    -- Pointwise optimism for each trajectory τ
    have hpt : ∀ τ : Traj G,
        signSplitEst G T B (policyVec p) τ (episodeLoss τ δ) (⟨h, s⟩, a) ≤
        (1 / d) * (trajIndicator τ (⟨h, s⟩, a) / p.prob h s a - trajStateInd τ ⟨h, s⟩) *
          episodeLoss τ δ := by
      intro τ
      unfold signSplitEst
      rw [if_neg hbad]
      set dL := episodeLoss τ δ
      set dLp := max dL 0
      set dLm := max (-dL) 0
      have hdLp_nn : 0 ≤ dLp := le_max_right _ _
      have hdLm_nn : 0 ≤ dLm := le_max_right _ _
      have hdL_eq : dLp - dLm = dL := by
        dsimp only [dLp, dLm]
        rcases le_total dL 0 with hle | hge
        · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
        · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
      have hinv_ud : 1 / u ≤ 1 / d := one_div_le_one_div_of_le hd_pos hd_le_u
      have hinv_dl : 1 / d ≤ 1 / l := one_div_le_one_div_of_le hl_pos hl_le_d
      have hleft : dLp / u - dLm / l ≤ dL / d := by
        have h1 : dLp / u ≤ dLp / d := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hinv_ud) hdLp_nn
        have h2 : dLm / d ≤ dLm / l := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hinv_dl) hdLm_nn
        have h3 : dLp / d - dLm / d = dL / d := by rw [← sub_div, hdL_eq]
        linarith
      have hright : dL / d ≤ dLp / l - dLm / u := by
        have h1 : dLp / d ≤ dLp / l := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hinv_dl) hdLp_nn
        have h2 : dLm / u ≤ dLm / d := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hinv_ud) hdLm_nn
        have h3 : dLp / d - dLm / d = dL / d := by rw [← sub_div, hdL_eq]
        linarith
      have hind_nn : 0 ≤ trajIndicator τ (⟨h, s⟩, a) / p.prob h s a := by
        dsimp only [trajIndicator]; split_ifs <;> positivity
      have hst_nn : 0 ≤ trajStateInd τ ⟨h, s⟩ := by
        dsimp only [trajStateInd]; split_ifs <;> norm_num
      have hQ_le :
          (trajIndicator τ (⟨h, s⟩, a) / (u * p.prob h s a)) * dLp -
          (trajIndicator τ (⟨h, s⟩, a) / (l * p.prob h s a)) * dLm ≤
          (trajIndicator τ (⟨h, s⟩, a) / p.prob h s a) * (dL / d) := by
        have hEq :
            (trajIndicator τ (⟨h, s⟩, a) / (u * p.prob h s a)) * dLp -
            (trajIndicator τ (⟨h, s⟩, a) / (l * p.prob h s a)) * dLm =
            (trajIndicator τ (⟨h, s⟩, a) / p.prob h s a) * (dLp / u - dLm / l) := by
          field_simp [ne_of_gt hu_pos, ne_of_gt hl_pos, ne_of_gt hpa_pos]
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hleft hind_nn
      have hV_ge :
          trajStateInd τ ⟨h, s⟩ * (dL / d) ≤
          (trajStateInd τ ⟨h, s⟩ / l) * dLp - (trajStateInd τ ⟨h, s⟩ / u) * dLm := by
        have hEq :
            (trajStateInd τ ⟨h, s⟩ / l) * dLp - (trajStateInd τ ⟨h, s⟩ / u) * dLm =
            trajStateInd τ ⟨h, s⟩ * (dLp / l - dLm / u) := by
          field_simp [ne_of_gt hu_pos, ne_of_gt hl_pos]
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hright hst_nn
      change (trajIndicator τ (⟨h, s⟩, a) / (u * p.prob h s a)) * dLp -
          (trajIndicator τ (⟨h, s⟩, a) / (l * p.prob h s a)) * dLm -
          ((trajStateInd τ ⟨h, s⟩ / l) * dLp - (trajStateInd τ ⟨h, s⟩ / u) * dLm) ≤
        (1 / d) * (trajIndicator τ (⟨h, s⟩, a) / p.prob h s a - trajStateInd τ ⟨h, s⟩) * dL
      have hR : (1 / d) * (trajIndicator τ (⟨h, s⟩, a) / p.prob h s a - trajStateInd τ ⟨h, s⟩) * dL =
          (trajIndicator τ (⟨h, s⟩, a) / p.prob h s a) * (dL / d) - trajStateInd τ ⟨h, s⟩ * (dL / d) := by
        ring
      rw [hR]
      linarith
    -- Sum over τ and apply markov_advantage_identity
    calc
      (∑ τ : Traj G, trajProb p P τ *
          signSplitEst G T B (policyVec p) τ (episodeLoss τ δ) (⟨h, s⟩, a))
          ≤ ∑ τ : Traj G, trajProb p P τ *
              ((1 / d) * (trajIndicator τ (⟨h, s⟩, a) / p.prob h s a - trajStateInd τ ⟨h, s⟩) *
                episodeLoss τ δ) :=
        Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hpt τ) (trajProb_nonneg p P τ)
      _ = (1 / d) * ∑ τ : Traj G, trajProb p P τ *
            (trajIndicator τ (⟨h, s⟩, a) / p.prob h s a - trajStateInd τ ⟨h, s⟩) *
            episodeLoss τ δ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τ _; ring
      _ = (1 / d) * (d * advAt p P δ (⟨h, s⟩, a)) := by
        rw [markov_advantage_identity p P δ h s a hpa_pos]
      _ = advAt p P δ (⟨h, s⟩, a) := by
        field_simp [ne_of_gt hd_pos]

-- ============================================================================
-- Lemma 8(2): Exact Learner Inner Product and Upper Bound
-- ============================================================================

lemma signSplitEst_exact_inner {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T) {B : BoxBounds G}
    {rHat : SA G → ℝ} (hrHat : rHat ∈ margPoly G T B) (hr_nn : ∀ x, 0 ≤ rHat x)
    (τ : Traj G) (dL : ℝ) :
    let p := extractPolicy rHat hr_nn;
    -innerSA rHat (signSplitEst G T B (policyVec p) τ dL) =
      2 * (G.H : ℝ) * (∑ s : FullState G,
        indProp (isBadState G T B (policyVec p) s) * stateMarg rHat s) +
      ∑ s : FullState G,
        indProp (¬ isBadState G T B (policyVec p) s) * trajStateInd τ s * stateMarg rHat s *
          ((uBound G B p s - lBound G B p s) / (lBound G B p s * uBound G B p s)) * |dL| := by
  intro p
  have hSpos : (0 : ℝ) < totalStates G := by exact_mod_cast one_le_totalStates G
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hApos : (0 : ℝ) < numActions G := by exact_mod_cast one_le_numActions G
  unfold innerSA
  rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s _
  by_cases hbad : isBadState G T B (policyVec p) s
  · rw [indProp_pos hbad, indProp_neg (not_not.mpr hbad)]
    have hsum : (∑ a : G.Act, rHat (s, a) * signSplitEst G T B (policyVec p) τ dL (s, a)) =
        -(2 * (G.H : ℝ) * stateMarg rHat s) := by
      have hterm : ∀ a : G.Act,
          rHat (s, a) * signSplitEst G T B (policyVec p) τ dL (s, a) =
          -(2 * (G.H : ℝ)) * rHat (s, a) := by
        intro a; unfold signSplitEst; rw [if_pos hbad]; ring
      rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum]
      unfold stateMarg; ring
    rw [hsum]; ring
  · rw [indProp_neg hbad, indProp_pos hbad]
    have hnot_or : ¬ (lBound G B p s < (1 / 2) * uBound G B p s) ∧
        ¬ (uBound G B p s < 1 / ((totalStates G : ℝ) * (T : ℝ))) := not_or.mp hbad
    have hu_pos : 0 < uBound G B p s := lt_of_lt_of_le (by positivity) (le_of_not_gt hnot_or.2)
    have hl_pos : 0 < lBound G B p s := by linarith [le_of_not_gt hnot_or.1]
    set u := uBound G B p s
    set l := lBound G B p s
    set dLp := max dL 0
    set dLm := max (-dL) 0
    have habs_eq : dLp + dLm = |dL| := by
      dsimp only [dLp, dLm]
      rcases le_total dL 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (by linarith), abs_of_nonpos hle]; ring
      · rw [max_eq_left hge, max_eq_right (by linarith), abs_of_nonneg hge]; ring
    have hterm : ∀ a : G.Act,
        rHat (s, a) * signSplitEst G T B (policyVec p) τ dL (s, a) =
        stateMarg rHat s *
          ((trajIndicator τ (s, a) / u) * dLp - (trajIndicator τ (s, a) / l) * dLm -
           p.prob s.1 s.2 a * ((trajStateInd τ s / l) * dLp - (trajStateInd τ s / u) * dLm)) := by
      intro a
      have hpa_pos : 0 < p.prob s.1 s.2 a :=
        lt_of_lt_of_le (by positivity) (extractPolicy_ge_min hT hrHat hr_nn s.1 s.2 a)
      rw [rHat_eq_marg_mul_extractPolicy hr_nn s a]
      unfold signSplitEst
      rw [if_neg hbad]
      change stateMarg rHat s * p.prob s.1 s.2 a *
          (((trajIndicator τ (s, a) / (u * p.prob s.1 s.2 a)) * dLp -
            (trajIndicator τ (s, a) / (l * p.prob s.1 s.2 a)) * dLm) -
           ((trajStateInd τ s / l) * dLp - (trajStateInd τ s / u) * dLm)) = _
      field_simp [ne_of_gt hu_pos, ne_of_gt hl_pos, ne_of_gt hpa_pos]
    rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum]
    have hsum_a :
        (∑ a : G.Act,
          ((trajIndicator τ (s, a) / u) * dLp - (trajIndicator τ (s, a) / l) * dLm -
           p.prob s.1 s.2 a * ((trajStateInd τ s / l) * dLp - (trajStateInd τ s / u) * dLm))) =
        -(trajStateInd τ s * ((u - l) / (l * u)) * |dL|) := by
      have h1 : (∑ a : G.Act, (trajIndicator τ (s, a) / u) * dLp) =
          (trajStateInd τ s / u) * dLp := by
        have hrew : ∀ a, (trajIndicator τ (s, a) / u) * dLp = trajIndicator τ (s, a) * (dLp / u) :=
          fun a => by ring
        rw [Finset.sum_congr rfl fun a _ => hrew a, ← Finset.sum_mul,
            sum_trajIndicator_act_eq_stateInd]
        ring
      have h2 : (∑ a : G.Act, (trajIndicator τ (s, a) / l) * dLm) =
          (trajStateInd τ s / l) * dLm := by
        have hrew : ∀ a, (trajIndicator τ (s, a) / l) * dLm = trajIndicator τ (s, a) * (dLm / l) :=
          fun a => by ring
        rw [Finset.sum_congr rfl fun a _ => hrew a, ← Finset.sum_mul,
            sum_trajIndicator_act_eq_stateInd]
        ring
      have h3 : (∑ a : G.Act, p.prob s.1 s.2 a * ((trajStateInd τ s / l) * dLp - (trajStateInd τ s / u) * dLm)) =
          (trajStateInd τ s / l) * dLp - (trajStateInd τ s / u) * dLm := by
        rw [← Finset.sum_mul, p.sum_one, one_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, h3, ← habs_eq]
      field_simp [ne_of_gt hu_pos, ne_of_gt hl_pos]
      ring
    rw [hsum_a]
    ring

lemma signSplitEst_neg_inner_le {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T) {B : BoxBounds G}
    (hBne : (boxKernelSet G B).Nonempty)
    {rHat : SA G → ℝ} (hrHat : rHat ∈ margPoly G T B) (hr_nn : ∀ x, 0 ≤ rHat x)
    (τ : Traj G) (dL : ℝ) :
    let p := extractPolicy rHat hr_nn;
    -innerSA rHat (signSplitEst G T B (policyVec p) τ dL) ≤
      2 * (G.H : ℝ) * (∑ s : FullState G,
        indProp (isBadState G T B (policyVec p) s) * uBound G B p s) +
      2 * ∑ s : FullState G,
        indProp (¬ isBadState G T B (policyVec p) s) * trajStateInd τ s *
          ((uBound G B p s - lBound G B p s) / uBound G B p s) * |dL| := by
  intro p
  rw [signSplitEst_exact_inner hT hrHat hr_nn τ dL]
  have hSpos : (0 : ℝ) < totalStates G := by exact_mod_cast one_le_totalStates G
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro s _
    exact mul_le_mul_of_nonneg_left (stateMarg_le_uBound hBne hrHat hr_nn s) (indProp_nonneg _)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro s _
    by_cases hbad : isBadState G T B (policyVec p) s
    · rw [indProp_neg (not_not.mpr hbad)]; simp
    · rw [indProp_pos hbad, one_mul]
      have hnot_or : ¬ (lBound G B p s < (1 / 2) * uBound G B p s) ∧
          ¬ (uBound G B p s < 1 / ((totalStates G : ℝ) * (T : ℝ))) := not_or.mp hbad
      have hu_pos : 0 < uBound G B p s := lt_of_lt_of_le (by positivity) (le_of_not_gt hnot_or.2)
      have hl_ge : (1 / 2) * uBound G B p s ≤ lBound G B p s := le_of_not_gt hnot_or.1
      have hl_pos : 0 < lBound G B p s := by linarith
      have hΔ_nn : 0 ≤ uBound G B p s - lBound G B p s := sub_nonneg.mpr (lBound_le_uBound hBne p s)
      have hst_nn : 0 ≤ trajStateInd τ s := by dsimp only [trajStateInd]; split_ifs <;> norm_num
      have hmarg_le : stateMarg rHat s ≤ uBound G B p s := stateMarg_le_uBound hBne hrHat hr_nn s
      have hfrac : stateMarg rHat s * ((uBound G B p s - lBound G B p s) /
          (lBound G B p s * uBound G B p s)) ≤
          2 * ((uBound G B p s - lBound G B p s) / uBound G B p s) := by
        have h1 : stateMarg rHat s / (lBound G B p s * uBound G B p s) ≤ 2 / uBound G B p s := by
          rw [div_le_div_iff₀ (mul_pos hl_pos hu_pos) hu_pos]
          nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1 hΔ_nn
        have hL : stateMarg rHat s / (lBound G B p s * uBound G B p s) * (uBound G B p s - lBound G B p s) =
            stateMarg rHat s * ((uBound G B p s - lBound G B p s) / (lBound G B p s * uBound G B p s)) := by
          ring
        have hR : 2 / uBound G B p s * (uBound G B p s - lBound G B p s) =
            2 * ((uBound G B p s - lBound G B p s) / uBound G B p s) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfrac hst_nn) (abs_nonneg dL)
      linarith

-- ============================================================================
-- Lemma 8(3): Shifted Log-Barrier Local-Norm Bounds
-- ============================================================================

private lemma signSplitEst_local_norms_good {G : LayeredSpec} {T : ℕ} (hT1 : 1 ≤ T) {B : BoxBounds G}
    (hBne : (boxKernelSet G B).Nonempty)
    {rHat : SA G → ℝ} (hrHat : rHat ∈ margPoly G T B) (hr_nn : ∀ x, 0 ≤ rHat x)
    (τ : Traj G) {dL : ℝ} (hdL : |dL| ≤ (G.H : ℝ)) (s : FullState G)
    (hbad : ¬ isBadState G T B (policyVec (extractPolicy rHat hr_nn)) s) :
    let p := extractPolicy rHat hr_nn
    (∀ a : G.Act, (rHat (s, a) + epsParam G T) *
      |signSplitEst G T B (policyVec p) τ dL (s, a)| ≤ 4 * (G.H : ℝ)) ∧
    (∑ a : G.Act, (rHat (s, a) + epsParam G T) ^ 2 *
      (signSplitEst G T B (policyVec p) τ dL (s, a)) ^ 2) ≤
    32 * trajStateInd τ s * dL ^ 2 +
    8 * (G.H : ℝ) ^ 2 * (indProp (isBadState G T B (policyVec p) s) * uBound G B p s) +
    8 * (G.H : ℝ) ^ 2 * (numActions G : ℝ) * (epsParam G T) ^ 2 := by
  intro p
  have hSpos : (0 : ℝ) < totalStates G := by exact_mod_cast one_le_totalStates G
  have hApos : (0 : ℝ) < numActions G := by exact_mod_cast one_le_numActions G
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have heps_pos := epsParam_pos G hT1
  have hnot_or : ¬ (lBound G B p s < (1 / 2) * uBound G B p s) ∧
      ¬ (uBound G B p s < 1 / ((totalStates G : ℝ) * (T : ℝ))) := not_or.mp hbad
  have hu_ge : 1 / ((totalStates G : ℝ) * (T : ℝ)) ≤ uBound G B p s := le_of_not_gt hnot_or.2
  have hl_ge : (1 / 2) * uBound G B p s ≤ lBound G B p s := le_of_not_gt hnot_or.1
  have hu_pos : 0 < uBound G B p s := lt_of_lt_of_le (by positivity) hu_ge
  have hl_pos : 0 < lBound G B p s := by linarith
  set u := uBound G B p s
  set l := lBound G B p s
  set α := stateMarg rHat s / u
  set β := stateMarg rHat s / l
  have hmarg_le_u : stateMarg rHat s ≤ u := stateMarg_le_uBound hBne hrHat hr_nn s
  have hl_le_marg : l ≤ stateMarg rHat s := lBound_le_stateMarg hBne hrHat hr_nn s
  have hα0 : 0 ≤ α := div_nonneg (le_trans (le_of_lt hl_pos) hl_le_marg) (le_of_lt hu_pos)
  have hα1 : α ≤ 1 := (div_le_one hu_pos).mpr hmarg_le_u
  have hβ1 : 1 ≤ β := (one_le_div hl_pos).mpr hl_le_marg
  have hβ2 : β ≤ 2 := (div_le_iff₀ hl_pos).mpr (by linarith)
  have heps_le_r : ∀ a : G.Act, epsParam G T ≤ rHat (s, a) := by
    intro a
    rw [rHat_eq_marg_mul_extractPolicy hr_nn s a]
    have hpa := extractPolicy_ge_min hT1 hrHat hr_nn s.1 s.2 a
    have hm_ge : 1 / (2 * (totalStates G : ℝ) * (T : ℝ)) ≤ stateMarg rHat s := by
      have : 1 / (2 * (totalStates G : ℝ) * (T : ℝ)) = (1 / 2) * (1 / ((totalStates G : ℝ) * (T : ℝ))) := by
        ring
      linarith
    calc
      epsParam G T = (1 / (2 * (totalStates G : ℝ) * (T : ℝ))) * (1 / ((numActions G : ℝ) * (T : ℝ))) := by
        unfold epsParam; field_simp [ne_of_gt hSpos, ne_of_gt hApos, ne_of_gt hTpos]
      _ ≤ stateMarg rHat s * p.prob s.1 s.2 a :=
        mul_le_mul hm_ge hpa (by positivity) (le_trans (le_of_lt hl_pos) hl_le_marg)
  by_cases hvis : (τ s.1).1 = s.2
  · have hst1 : trajStateInd τ s = 1 := by dsimp only [trajStateInd]; exact if_pos hvis
    set aStar : G.Act := (τ s.1).2
    have hrg_eq : ∀ a : G.Act,
        rHat (s, a) * signSplitEst G T B (policyVec p) τ dL (s, a) =
        if 0 ≤ dL then
          ((if a = aStar then α else 0) - β * p.prob s.1 s.2 a) * dL
        else
          (-(if a = aStar then β else 0) + α * p.prob s.1 s.2 a) * (-dL) := by
      intro a
      have hpa_pos : 0 < p.prob s.1 s.2 a :=
        lt_of_lt_of_le (by positivity) (extractPolicy_ge_min hT1 hrHat hr_nn s.1 s.2 a)
      have hind_eq : trajIndicator τ (s, a) = if a = aStar then 1 else 0 := by
        dsimp only [trajIndicator, aStar]
        by_cases ha : a = (τ s.1).2
        · rw [if_pos ha, if_pos (Prod.ext hvis ha.symm)]
        · rw [if_neg ha, if_neg (fun heq => ha (congrArg Prod.snd heq).symm)]
      rw [rHat_eq_marg_mul_extractPolicy hr_nn s a]
      unfold signSplitEst
      rw [if_neg hbad, hind_eq, hst1]
      change stateMarg rHat s * p.prob s.1 s.2 a *
          ((((if a = aStar then (1 : ℝ) else 0) / (u * p.prob s.1 s.2 a)) * max dL 0 -
            ((if a = aStar then (1 : ℝ) else 0) / (l * p.prob s.1 s.2 a)) * max (-dL) 0) -
           ((1 / l) * max dL 0 - (1 / u) * max (-dL) 0)) = _
      by_cases hd0 : 0 ≤ dL
      · rw [if_pos hd0, max_eq_left hd0, max_eq_right (by linarith)]
        dsimp only [α, β]
        by_cases ha : a = aStar
        · rw [if_pos ha, if_pos ha]
          field_simp [ne_of_gt hu_pos, ne_of_gt hl_pos, ne_of_gt hpa_pos]; ring
        · rw [if_neg ha, if_neg ha]
          field_simp [ne_of_gt hu_pos, ne_of_gt hl_pos, ne_of_gt hpa_pos]; ring
      · rw [if_neg hd0, max_eq_right (le_of_lt (not_le.mp hd0)),
            max_eq_left (by linarith : (0 : ℝ) ≤ -dL)]
        dsimp only [α, β]
        by_cases ha : a = aStar
        · rw [if_pos ha, if_pos ha]
          field_simp [ne_of_gt hu_pos, ne_of_gt hl_pos, ne_of_gt hpa_pos]; ring
        · rw [if_neg ha, if_neg ha]
          field_simp [ne_of_gt hu_pos, ne_of_gt hl_pos, ne_of_gt hpa_pos]; ring
    have hrg_abs : ∀ a : G.Act,
        |rHat (s, a) * signSplitEst G T B (policyVec p) τ dL (s, a)| ≤
        (if a = aStar then 2 else 2 * p.prob s.1 s.2 a) * |dL| := by
      intro a
      rw [hrg_eq a]
      have hp0 := p.nonneg s.1 s.2 a
      have hp1 : p.prob s.1 s.2 a ≤ 1 := by
        calc p.prob s.1 s.2 a ≤ ∑ a' : G.Act, p.prob s.1 s.2 a' :=
              Finset.single_le_sum (fun a' _ => p.nonneg s.1 s.2 a') (Finset.mem_univ a)
          _ = 1 := p.sum_one s.1 s.2
      have hbp0 : 0 ≤ β * p.prob s.1 s.2 a := mul_nonneg (by linarith) hp0
      have hbp2 : β * p.prob s.1 s.2 a ≤ 2 := by
        calc β * p.prob s.1 s.2 a ≤ 2 * 1 := mul_le_mul hβ2 hp1 hp0 (by norm_num)
          _ = 2 := mul_one 2
      have hap0 : 0 ≤ α * p.prob s.1 s.2 a := mul_nonneg hα0 hp0
      have hap1 : α * p.prob s.1 s.2 a ≤ 1 := mul_le_one₀ hα1 hp0 hp1
      by_cases hd0 : 0 ≤ dL
      · rw [if_pos hd0, abs_mul, abs_of_nonneg hd0]
        apply mul_le_mul_of_nonneg_right _ hd0
        by_cases ha : a = aStar
        · rw [if_pos ha, if_pos ha, abs_le]; constructor <;> linarith
        · rw [if_neg ha, if_neg ha, zero_sub, abs_neg, abs_mul, abs_of_nonneg (by linarith),
              abs_of_nonneg hp0]
          exact mul_le_mul_of_nonneg_right hβ2 hp0
      · rw [if_neg hd0, abs_mul, abs_of_nonneg (by linarith : 0 ≤ -dL),
            abs_of_neg (not_le.mp hd0)]
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        by_cases ha : a = aStar
        · rw [if_pos ha, if_pos ha, abs_le]; constructor <;> linarith
        · rw [if_neg ha, if_neg ha, neg_zero, zero_add, abs_mul, abs_of_nonneg hα0,
              abs_of_nonneg hp0]
          exact mul_le_mul_of_nonneg_right (by linarith) hp0
    constructor
    · intro a
      have h2r : rHat (s, a) + epsParam G T ≤ 2 * rHat (s, a) := by linarith [heps_le_r a]
      have hcoeff : (if a = aStar then (2 : ℝ) else 2 * p.prob s.1 s.2 a) ≤ 2 := by
        have hp1 : p.prob s.1 s.2 a ≤ 1 := by
          calc p.prob s.1 s.2 a ≤ ∑ a' : G.Act, p.prob s.1 s.2 a' :=
                Finset.single_le_sum (fun a' _ => p.nonneg s.1 s.2 a') (Finset.mem_univ a)
            _ = 1 := p.sum_one s.1 s.2
        split_ifs <;> linarith
      have hrg_le : |rHat (s, a) * signSplitEst G T B (policyVec p) τ dL (s, a)| ≤ 2 * (G.H : ℝ) := by
        calc
          _ ≤ (if a = aStar then (2 : ℝ) else 2 * p.prob s.1 s.2 a) * |dL| := hrg_abs a
          _ ≤ 2 * (G.H : ℝ) := mul_le_mul hcoeff hdL (abs_nonneg dL) (by norm_num)
      rw [abs_mul, abs_of_nonneg (hr_nn (s, a))] at hrg_le
      have h1 := mul_le_mul_of_nonneg_right h2r (abs_nonneg (signSplitEst G T B (policyVec p) τ dL (s, a)))
      linarith
    · rw [indProp_neg hbad, zero_mul, mul_zero, add_zero, hst1, mul_one]
      have hterm_sq : ∀ a : G.Act,
          (rHat (s, a) + epsParam G T) ^ 2 *
            (signSplitEst G T B (policyVec p) τ dL (s, a)) ^ 2 ≤
          (if a = aStar then 16 else 16 * p.prob s.1 s.2 a) * dL ^ 2 := by
        intro a
        have h2r : rHat (s, a) + epsParam G T ≤ 2 * rHat (s, a) := by linarith [heps_le_r a]
        have h4r : (rHat (s, a) + epsParam G T) ^ 2 ≤ 4 * rHat (s, a) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by linarith [hr_nn (s, a), heps_pos]) h2r 2
          calc (rHat (s, a) + epsParam G T) ^ 2 ≤ (2 * rHat (s, a)) ^ 2 := hsq
            _ = 4 * rHat (s, a) ^ 2 := by ring
        have hsq1 : rHat (s, a) ^ 2 * (signSplitEst G T B (policyVec p) τ dL (s, a)) ^ 2 ≤
            (if a = aStar then (2 : ℝ) else 2 * p.prob s.1 s.2 a) ^ 2 * dL ^ 2 := by
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (hrg_abs a) 2
          simpa only [sq_abs, mul_pow] using hsq
        have hsq_coeff : (if a = aStar then (2 : ℝ) else 2 * p.prob s.1 s.2 a) ^ 2 ≤
            (if a = aStar then (4 : ℝ) else 4 * p.prob s.1 s.2 a) := by
          have hp0 := p.nonneg s.1 s.2 a
          have hp1 : p.prob s.1 s.2 a ≤ 1 := by
            calc p.prob s.1 s.2 a ≤ ∑ a' : G.Act, p.prob s.1 s.2 a' :=
                  Finset.single_le_sum (fun a' _ => p.nonneg s.1 s.2 a') (Finset.mem_univ a)
              _ = 1 := p.sum_one s.1 s.2
          by_cases ha : a = aStar
          · rw [if_pos ha, if_pos ha]; norm_num
          · rw [if_neg ha, if_neg ha]; nlinarith
        calc
          (rHat (s, a) + epsParam G T) ^ 2 * (signSplitEst G T B (policyVec p) τ dL (s, a)) ^ 2
              ≤ 4 * (rHat (s, a) ^ 2 * (signSplitEst G T B (policyVec p) τ dL (s, a)) ^ 2) := by
            have := mul_le_mul_of_nonneg_right h4r
              (sq_nonneg (signSplitEst G T B (policyVec p) τ dL (s, a)))
            linarith
          _ ≤ 4 * ((if a = aStar then (2 : ℝ) else 2 * p.prob s.1 s.2 a) ^ 2 * dL ^ 2) :=
            mul_le_mul_of_nonneg_left hsq1 (by norm_num)
          _ ≤ 4 * ((if a = aStar then (4 : ℝ) else 4 * p.prob s.1 s.2 a) * dL ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_coeff (sq_nonneg dL)) (by norm_num)
          _ = (if a = aStar then 16 else 16 * p.prob s.1 s.2 a) * dL ^ 2 := by
            by_cases ha : a = aStar
            · rw [if_pos ha, if_pos ha]; ring
            · rw [if_neg ha, if_neg ha]; ring
      calc
        (∑ a : G.Act, (rHat (s, a) + epsParam G T) ^ 2 *
            (signSplitEst G T B (policyVec p) τ dL (s, a)) ^ 2)
            ≤ ∑ a : G.Act, (if a = aStar then (16 : ℝ) else 16 * p.prob s.1 s.2 a) * dL ^ 2 :=
          Finset.sum_le_sum fun a _ => hterm_sq a
        _ ≤ ∑ a : G.Act, ((if a = aStar then (16 : ℝ) else 0) + 16 * p.prob s.1 s.2 a) * dL ^ 2 := by
          apply Finset.sum_le_sum; intro a _
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg dL)
          have hp0 := p.nonneg s.1 s.2 a
          by_cases ha : a = aStar
          · rw [if_pos ha, if_pos ha]; linarith
          · rw [if_neg ha, if_neg ha]; linarith
        _ = (16 + 16 * ∑ a : G.Act, p.prob s.1 s.2 a) * dL ^ 2 := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
              if_pos (Finset.mem_univ aStar), ← Finset.mul_sum]
        _ = 32 * dL ^ 2 := by rw [p.sum_one]; ring
        _ ≤ 32 * dL ^ 2 + 8 * (G.H : ℝ) ^ 2 * (numActions G : ℝ) * (epsParam G T) ^ 2 := by
          have : 0 ≤ 8 * (G.H : ℝ) ^ 2 * (numActions G : ℝ) * (epsParam G T) ^ 2 := by positivity
          linarith
  · have hg0 : ∀ a : G.Act, signSplitEst G T B (policyVec p) τ dL (s, a) = 0 := by
      intro a
      unfold signSplitEst
      rw [if_neg hbad]
      have hst0 : trajStateInd τ s = 0 := by dsimp only [trajStateInd]; exact if_neg hvis
      have hind0 : trajIndicator τ (s, a) = 0 := by
        dsimp only [trajIndicator]; exact if_neg (fun heq => hvis (congrArg Prod.fst heq))
      simp [hst0, hind0]
    constructor
    · intro a; rw [hg0 a, abs_zero, mul_zero]; positivity
    · have hzero : (∑ a : G.Act, (rHat (s, a) + epsParam G T) ^ 2 *
          (signSplitEst G T B (policyVec p) τ dL (s, a)) ^ 2) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [hg0 a]; ring
      rw [hzero]
      have hst_nn : 0 ≤ trajStateInd τ s := by dsimp only [trajStateInd]; rw [if_neg hvis]
      have h1 : 0 ≤ 32 * trajStateInd τ s * dL ^ 2 := by positivity
      have h2 : 0 ≤ 8 * (G.H : ℝ) ^ 2 * (indProp (isBadState G T B (policyVec p) s) * uBound G B p s) :=
        mul_nonneg (by positivity) (mul_nonneg (indProp_nonneg _) (le_of_lt hu_pos))
      have h3 : 0 ≤ 8 * (G.H : ℝ) ^ 2 * (numActions G : ℝ) * (epsParam G T) ^ 2 := by positivity
      linarith

lemma signSplitEst_local_norms {G : LayeredSpec} {T : ℕ} (hT2 : 2 ≤ T) {B : BoxBounds G}
    (hBne : (boxKernelSet G B).Nonempty)
    {rHat : SA G → ℝ} (hrHat : rHat ∈ margPoly G T B) (hr_nn : ∀ x, 0 ≤ rHat x)
    (τ : Traj G) {dL : ℝ} (hdL : |dL| ≤ (G.H : ℝ)) :
    let p := extractPolicy rHat hr_nn
    (∀ x : SA G, (rHat x + epsParam G T) * |signSplitEst G T B (policyVec p) τ dL x| ≤ 4 * (G.H : ℝ)) ∧
    (∑ x : SA G, (rHat x + epsParam G T) ^ 2 * (signSplitEst G T B (policyVec p) τ dL x) ^ 2) ≤
      32 * (G.H : ℝ) * dL ^ 2 +
      8 * (G.H : ℝ) ^ 2 * (∑ s : FullState G,
        indProp (isBadState G T B (policyVec p) s) * uBound G B p s) +
      8 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2 := by
  intro p
  have hT1 : 1 ≤ T := by omega
  have heps_le := epsParam_le_one_eighth G hT2
  have hstate : ∀ s : FullState G,
      (∀ a : G.Act, (rHat (s, a) + epsParam G T) *
        |signSplitEst G T B (policyVec p) τ dL (s, a)| ≤ 4 * (G.H : ℝ)) ∧
      (∑ a : G.Act, (rHat (s, a) + epsParam G T) ^ 2 *
        (signSplitEst G T B (policyVec p) τ dL (s, a)) ^ 2) ≤
      32 * trajStateInd τ s * dL ^ 2 +
      8 * (G.H : ℝ) ^ 2 * (indProp (isBadState G T B (policyVec p) s) * uBound G B p s) +
      8 * (G.H : ℝ) ^ 2 * (numActions G : ℝ) * (epsParam G T) ^ 2 := by
    intro s
    by_cases hbad : isBadState G T B (policyVec p) s
    · constructor
      · intro a
        unfold signSplitEst
        rw [if_pos hbad, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (G.H : ℝ))]
        have hr1 : rHat (s, a) ≤ 1 := ((margPoly_mem_bounds hrHat).1 (s, a)).2
        nlinarith
      · rw [indProp_pos hbad, one_mul]
        have hsq_sum : (∑ a : G.Act, rHat (s, a) ^ 2) ≤ uBound G B p s := by
          calc
            (∑ a : G.Act, rHat (s, a) ^ 2) ≤ ∑ a : G.Act, rHat (s, a) := by
              apply Finset.sum_le_sum; intro a _
              have h0 := hr_nn (s, a)
              have h1 := ((margPoly_mem_bounds hrHat).1 (s, a)).2
              nlinarith
            _ = stateMarg rHat s := rfl
            _ ≤ uBound G B p s := stateMarg_le_uBound hBne hrHat hr_nn s
        have hterm : ∀ a : G.Act,
            (rHat (s, a) + epsParam G T) ^ 2 * (signSplitEst G T B (policyVec p) τ dL (s, a)) ^ 2 ≤
            8 * (G.H : ℝ) ^ 2 * rHat (s, a) ^ 2 + 8 * (G.H : ℝ) ^ 2 * (epsParam G T) ^ 2 := by
          intro a
          unfold signSplitEst
          rw [if_pos hbad]
          nlinarith [sq_nonneg (rHat (s, a) - epsParam G T)]
        calc
          (∑ a : G.Act, (rHat (s, a) + epsParam G T) ^ 2 *
              (signSplitEst G T B (policyVec p) τ dL (s, a)) ^ 2)
              ≤ ∑ a : G.Act, (8 * (G.H : ℝ) ^ 2 * rHat (s, a) ^ 2 +
                  8 * (G.H : ℝ) ^ 2 * (epsParam G T) ^ 2) :=
            Finset.sum_le_sum fun a _ => hterm a
          _ = 8 * (G.H : ℝ) ^ 2 * (∑ a : G.Act, rHat (s, a) ^ 2) +
              8 * (G.H : ℝ) ^ 2 * (numActions G : ℝ) * (epsParam G T) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            dsimp only [numActions]; ring
          _ ≤ 8 * (G.H : ℝ) ^ 2 * uBound G B p s +
              8 * (G.H : ℝ) ^ 2 * (numActions G : ℝ) * (epsParam G T) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hsq_sum (by positivity : (0 : ℝ) ≤ 8 * (G.H : ℝ) ^ 2)
            linarith
          _ ≤ 32 * trajStateInd τ s * dL ^ 2 + 8 * (G.H : ℝ) ^ 2 * uBound G B p s +
              8 * (G.H : ℝ) ^ 2 * (numActions G : ℝ) * (epsParam G T) ^ 2 := by
            have hst_nn : 0 ≤ trajStateInd τ s := by dsimp only [trajStateInd]; split_ifs <;> norm_num
            have : 0 ≤ 32 * trajStateInd τ s * dL ^ 2 := by positivity
            linarith
    · exact signSplitEst_local_norms_good hT1 hBne hrHat hr_nn τ hdL s hbad
  -- Combine across all s : FullState G
  refine ⟨fun x => (hstate x.1).1 x.2, ?_⟩
  rw [Fintype.sum_prod_type]
  calc
    (∑ s : FullState G, ∑ a : G.Act,
        (rHat (s, a) + epsParam G T) ^ 2 * (signSplitEst G T B (policyVec p) τ dL (s, a)) ^ 2)
        ≤ ∑ s : FullState G,
            (32 * trajStateInd τ s * dL ^ 2 +
             8 * (G.H : ℝ) ^ 2 * (indProp (isBadState G T B (policyVec p) s) * uBound G B p s) +
             8 * (G.H : ℝ) ^ 2 * (numActions G : ℝ) * (epsParam G T) ^ 2) :=
      Finset.sum_le_sum fun s _ => (hstate s).2
    _ = 32 * (∑ s : FullState G, trajStateInd τ s) * dL ^ 2 +
        8 * (G.H : ℝ) ^ 2 * (∑ s : FullState G,
          indProp (isBadState G T B (policyVec p) s) * uBound G B p s) +
        8 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [totalStates]; ring
    _ = 32 * (G.H : ℝ) * dL ^ 2 +
        8 * (G.H : ℝ) ^ 2 * (∑ s : FullState G,
          indProp (isBadState G T B (policyVec p) s) * uBound G B p s) +
        8 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2 := by
      rw [sum_trajStateInd_eq_H]

-- ============================================================================
-- Lemma 8(4): Global Magnitude Bound on |⟨rHat - rStar, m + g⟩|
-- ============================================================================

lemma lHat_global_magnitude {G : LayeredSpec} {T : ℕ} (hT2 : 2 ≤ T) {B : BoxBounds G}
    {rHat rStar m : SA G → ℝ} (hrHat : rHat ∈ margPoly G T B) (hr_nn : ∀ x, 0 ≤ rHat x)
    (hrStar_nn : ∀ x, 0 ≤ rStar x) (hrStar_sum : (∑ x : SA G, rStar x) = (G.H : ℝ))
    (hm : ∀ x, |m x| ≤ 1) (τ : Traj G) {dL : ℝ} (hdL : |dL| ≤ (G.H : ℝ)) :
    let p := extractPolicy rHat hr_nn
    |innerSA (fun x => rHat x - rStar x) (fun x => m x + signSplitEst G T B (policyVec p) τ dL x)| ≤
      10 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
  intro p
  have hT1 : 1 ≤ T := by omega
  have hS1 : (1 : ℝ) ≤ totalStates G := by exact_mod_cast one_le_totalStates G
  have hA1 : (1 : ℝ) ≤ numActions G := by exact_mod_cast one_le_numActions G
  have hT1r : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hH1 : (1 : ℝ) ≤ G.H := by exact_mod_cast G.hH
  -- Bound |m x + g x| ≤ 5 H S A T^2 coordinatewise
  have hl_bound : ∀ x : SA G,
      |m x + signSplitEst G T B (policyVec p) τ dL x| ≤
      5 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
    intro x
    have hg_bound : |signSplitEst G T B (policyVec p) τ dL x| ≤
        4 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
      unfold signSplitEst
      by_cases hbad : isBadState G T B (policyVec p) x.1
      · rw [if_pos hbad, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (G.H : ℝ))]
        have hSAT : (1 : ℝ) ≤ (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
          have : 1 ≤ (totalStates G : ℝ) * (numActions G : ℝ) := by nlinarith
          have : 1 ≤ (T : ℝ) ^ 2 := by nlinarith
          nlinarith
        nlinarith
      · rw [if_neg hbad]
        have hnot_or : ¬ (lBound G B p x.1 < (1 / 2) * uBound G B p x.1) ∧
            ¬ (uBound G B p x.1 < 1 / ((totalStates G : ℝ) * (T : ℝ))) := not_or.mp hbad
        have hu_ge : 1 / ((totalStates G : ℝ) * (T : ℝ)) ≤ uBound G B p x.1 := le_of_not_gt hnot_or.2
        have hl_ge : 1 / (2 * (totalStates G : ℝ) * (T : ℝ)) ≤ lBound G B p x.1 := by
          have h1 := le_of_not_gt hnot_or.1
          have h2 : 1 / (2 * (totalStates G : ℝ) * (T : ℝ)) =
              (1 / 2) * (1 / ((totalStates G : ℝ) * (T : ℝ))) := by ring
          linarith
        have hpa_ge : 1 / ((numActions G : ℝ) * (T : ℝ)) ≤ p.prob x.1.1 x.1.2 x.2 :=
          extractPolicy_ge_min hT1 hrHat hr_nn x.1.1 x.1.2 x.2
        have hu_pos : 0 < uBound G B p x.1 := lt_of_lt_of_le (by positivity) hu_ge
        have hl_pos : 0 < lBound G B p x.1 := lt_of_lt_of_le (by positivity) hl_ge
        have hpa_pos : 0 < p.prob x.1.1 x.1.2 x.2 := lt_of_lt_of_le (by positivity) hpa_ge
        have hinv_u : 1 / uBound G B p x.1 ≤ (totalStates G : ℝ) * (T : ℝ) := by
          rw [div_le_iff₀ hu_pos]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < (totalStates G : ℝ) * (T : ℝ))).mp hu_ge
          linarith
        have hinv_l : 1 / lBound G B p x.1 ≤ 2 * (totalStates G : ℝ) * (T : ℝ) := by
          rw [div_le_iff₀ hl_pos]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (totalStates G : ℝ) * (T : ℝ))).mp hl_ge
          linarith
        have hinv_pa : 1 / p.prob x.1.1 x.1.2 x.2 ≤ (numActions G : ℝ) * (T : ℝ) := by
          rw [div_le_iff₀ hpa_pos]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < (numActions G : ℝ) * (T : ℝ))).mp hpa_ge
          linarith
        have hind_le1 : |trajIndicator τ x| ≤ 1 := by
          dsimp only [trajIndicator]; split_ifs <;> norm_num
        have hst_le1 : |trajStateInd τ x.1| ≤ 1 := by
          dsimp only [trajStateInd]; split_ifs <;> norm_num
        have hdLp_le : max dL 0 ≤ (G.H : ℝ) := max_le (le_trans (le_abs_self dL) hdL) (by positivity)
        have hdLm_le : max (-dL) 0 ≤ (G.H : ℝ) := max_le (le_trans (neg_le_abs dL) hdL) (by positivity)
        have hdLp_nn : 0 ≤ max dL 0 := le_max_right _ _
        have hdLm_nn : 0 ≤ max (-dL) 0 := le_max_right _ _
        have habs_sum : max dL 0 + max (-dL) 0 = |dL| := by
          rcases le_total dL 0 with hle | hge
          · rw [max_eq_right hle, max_eq_left (by linarith), abs_of_nonpos hle]; ring
          · rw [max_eq_left hge, max_eq_right (by linarith), abs_of_nonneg hge]; ring
        have hq_abs :
            |(trajIndicator τ x / (uBound G B p x.1 * p.prob x.1.1 x.1.2 x.2)) * max dL 0 -
             (trajIndicator τ x / (lBound G B p x.1 * p.prob x.1.1 x.1.2 x.2)) * max (-dL) 0| ≤
            2 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
          have hind_nn : 0 ≤ trajIndicator τ x := by dsimp only [trajIndicator]; split_ifs <;> norm_num
          have hle1 : trajIndicator τ x ≤ 1 := le_trans (le_abs_self _) hind_le1
          have htri := abs_sub_le
            ((trajIndicator τ x / (uBound G B p x.1 * p.prob x.1.1 x.1.2 x.2)) * max dL 0) 0
            ((trajIndicator τ x / (lBound G B p x.1 * p.prob x.1.1 x.1.2 x.2)) * max (-dL) 0)
          rw [sub_zero, zero_sub, abs_neg,
              abs_of_nonneg (mul_nonneg (div_nonneg hind_nn (mul_nonneg (le_of_lt hu_pos) (le_of_lt hpa_pos))) hdLp_nn),
              abs_of_nonneg (mul_nonneg (div_nonneg hind_nn (mul_nonneg (le_of_lt hl_pos) (le_of_lt hpa_pos))) hdLm_nn)] at htri
          have h1 : (trajIndicator τ x / (uBound G B p x.1 * p.prob x.1.1 x.1.2 x.2)) * max dL 0 ≤
              (2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2) * max dL 0 := by
            apply mul_le_mul_of_nonneg_right _ hdLp_nn
            have hu2 : 1 / uBound G B p x.1 ≤ 2 * (totalStates G : ℝ) * (T : ℝ) := by
              have : 0 ≤ (totalStates G : ℝ) * (T : ℝ) := by positivity
              linarith
            have hprod := mul_le_mul hu2 hinv_pa (by positivity) (by positivity)
            have hEq : 1 / (uBound G B p x.1 * p.prob x.1.1 x.1.2 x.2) =
                (1 / uBound G B p x.1) * (1 / p.prob x.1.1 x.1.2 x.2) := by ring
            have hEq2 : (2 * (totalStates G : ℝ) * (T : ℝ)) * ((numActions G : ℝ) * (T : ℝ)) =
                2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by ring
            calc
              trajIndicator τ x / (uBound G B p x.1 * p.prob x.1.1 x.1.2 x.2)
                  ≤ 1 / (uBound G B p x.1 * p.prob x.1.1 x.1.2 x.2) :=
                div_le_div_of_nonneg_right hle1 (le_of_lt (mul_pos hu_pos hpa_pos))
              _ ≤ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
                rw [hEq, ← hEq2]; exact hprod
          have h2 : (trajIndicator τ x / (lBound G B p x.1 * p.prob x.1.1 x.1.2 x.2)) * max (-dL) 0 ≤
              (2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2) * max (-dL) 0 := by
            apply mul_le_mul_of_nonneg_right _ hdLm_nn
            have hprod := mul_le_mul hinv_l hinv_pa (by positivity) (by positivity)
            have hEq : 1 / (lBound G B p x.1 * p.prob x.1.1 x.1.2 x.2) =
                (1 / lBound G B p x.1) * (1 / p.prob x.1.1 x.1.2 x.2) := by ring
            have hEq2 : (2 * (totalStates G : ℝ) * (T : ℝ)) * ((numActions G : ℝ) * (T : ℝ)) =
                2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by ring
            calc
              trajIndicator τ x / (lBound G B p x.1 * p.prob x.1.1 x.1.2 x.2)
                  ≤ 1 / (lBound G B p x.1 * p.prob x.1.1 x.1.2 x.2) :=
                div_le_div_of_nonneg_right hle1 (le_of_lt (mul_pos hl_pos hpa_pos))
              _ ≤ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
                rw [hEq, ← hEq2]; exact hprod
          have h12 :
              (2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2) * max dL 0 +
              (2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2) * max (-dL) 0 =
              (2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2) * |dL| := by
            rw [← mul_add, habs_sum]
          have hmulH := mul_le_mul_of_nonneg_left hdL
            (by positivity : (0 : ℝ) ≤ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2)
          have hRHS : (2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2) * (G.H : ℝ) =
              2 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by ring
          linarith
        have hv_abs :
            |(trajStateInd τ x.1 / lBound G B p x.1) * max dL 0 -
             (trajStateInd τ x.1 / uBound G B p x.1) * max (-dL) 0| ≤
            2 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
          have hst_nn : 0 ≤ trajStateInd τ x.1 := by dsimp only [trajStateInd]; split_ifs <;> norm_num
          have hle1 : trajStateInd τ x.1 ≤ 1 := le_trans (le_abs_self _) hst_le1
          have htri := abs_sub_le
            ((trajStateInd τ x.1 / lBound G B p x.1) * max dL 0) 0
            ((trajStateInd τ x.1 / uBound G B p x.1) * max (-dL) 0)
          rw [sub_zero, zero_sub, abs_neg,
              abs_of_nonneg (mul_nonneg (div_nonneg hst_nn (le_of_lt hl_pos)) hdLp_nn),
              abs_of_nonneg (mul_nonneg (div_nonneg hst_nn (le_of_lt hu_pos)) hdLm_nn)] at htri
          have h1 : (trajStateInd τ x.1 / lBound G B p x.1) * max dL 0 ≤
              (2 * (totalStates G : ℝ) * (T : ℝ)) * max dL 0 :=
            mul_le_mul_of_nonneg_right
              (le_trans (div_le_div_of_nonneg_right hle1 (le_of_lt hl_pos)) hinv_l) hdLp_nn
          have h2 : (trajStateInd τ x.1 / uBound G B p x.1) * max (-dL) 0 ≤
              (2 * (totalStates G : ℝ) * (T : ℝ)) * max (-dL) 0 := by
            have hu2 : 1 / uBound G B p x.1 ≤ 2 * (totalStates G : ℝ) * (T : ℝ) := by
              have : 0 ≤ (totalStates G : ℝ) * (T : ℝ) := by positivity
              linarith
            exact mul_le_mul_of_nonneg_right
              (le_trans (div_le_div_of_nonneg_right hle1 (le_of_lt hu_pos)) hu2) hdLm_nn
          have h12 :
              (2 * (totalStates G : ℝ) * (T : ℝ)) * max dL 0 +
              (2 * (totalStates G : ℝ) * (T : ℝ)) * max (-dL) 0 =
              (2 * (totalStates G : ℝ) * (T : ℝ)) * |dL| := by
            rw [← mul_add, habs_sum]
          have hmulH : (2 * (totalStates G : ℝ) * (T : ℝ)) * |dL| ≤
              2 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
            have hAT : (1 : ℝ) ≤ (numActions G : ℝ) * (T : ℝ) := by
              calc (1 : ℝ) = 1 * 1 := by ring
                _ ≤ (numActions G : ℝ) * (T : ℝ) := mul_le_mul hA1 hT1r (by norm_num) (by linarith)
            calc
              (2 * (totalStates G : ℝ) * (T : ℝ)) * |dL|
                  ≤ (2 * (totalStates G : ℝ) * (T : ℝ)) * (G.H : ℝ) :=
                mul_le_mul_of_nonneg_left hdL (by positivity)
              _ ≤ ((2 * (totalStates G : ℝ) * (T : ℝ)) * (G.H : ℝ)) * ((numActions G : ℝ) * (T : ℝ)) :=
                le_mul_of_one_le_right (by positivity) hAT
              _ = 2 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by ring
          linarith
        have htri_all := abs_sub_le
          ((trajIndicator τ x / (uBound G B p x.1 * p.prob x.1.1 x.1.2 x.2)) * max dL 0 -
           (trajIndicator τ x / (lBound G B p x.1 * p.prob x.1.1 x.1.2 x.2)) * max (-dL) 0) 0
          ((trajStateInd τ x.1 / lBound G B p x.1) * max dL 0 -
           (trajStateInd τ x.1 / uBound G B p x.1) * max (-dL) 0)
        rw [sub_zero, zero_sub, abs_neg] at htri_all
        exact le_trans htri_all (by linarith)
    have hHSAT : (1 : ℝ) ≤ (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (G.H : ℝ) * (totalStates G : ℝ) :=
        le_trans (by norm_num) (mul_le_mul hH1 hS1 (by norm_num) (by linarith))
      have hT2r : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ hT1r
      have h2 : (1 : ℝ) ≤ (numActions G : ℝ) * (T : ℝ) ^ 2 :=
        le_trans (by norm_num) (mul_le_mul hA1 hT2r (by norm_num) (by linarith))
      have h3 := mul_le_mul h1 h2 (by norm_num) (by linarith)
      linarith
    have htri := abs_add_le (m x) (signSplitEst G T B (policyVec p) τ dL x)
    linarith [hm x]
  -- Holder's inequality with ‖rHat - rStar‖_1 ≤ 2 H
  unfold innerSA
  calc
    |∑ x : SA G, (rHat x - rStar x) * (m x + signSplitEst G T B (policyVec p) τ dL x)|
        ≤ ∑ x : SA G, (rHat x + rStar x) *
            (5 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul]
      have hdiff : |rHat x - rStar x| ≤ rHat x + rStar x := by
        rw [abs_le]; constructor <;> linarith [hr_nn x, hrStar_nn x]
      exact mul_le_mul hdiff (hl_bound x) (abs_nonneg _) (add_nonneg (hr_nn x) (hrStar_nn x))
    _ = ((∑ x : SA G, rHat x) + (∑ x : SA G, rStar x)) *
          (5 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2) := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
    _ = 10 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
      rw [(margPoly_mem_bounds hrHat).2.2, hrStar_sum]; ring

-- ============================================================================
-- Lemma 9 (Pillar C): Shifted Log-Barrier Optimistic OMD Across Doubling Epochs
-- ============================================================================

-- Step 1: Analytic-center Bregman bound
lemma analyticCenter_bregman_le {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T)
    (B : BoxBounds G) (hB : (boxKernelSet G B).Nonempty)
    {rStar : SA G → ℝ} (hrStar : rStar ∈ margPoly G T B) :
    bregman G T rStar (analyticCenter G T hT B hB) ≤ dMaxParam G T := by
  set pStar := analyticCenter G T hT B hB
  have hpSpec := analyticCenter_spec G T hT B hB
  have hopt := analyticCenter_opt G T hT B hB hrStar
  have heps_pos := epsParam_pos G hT
  have hterm1 : (∑ x : SA G, ((rStar x + epsParam G T) / (pStar x + epsParam G T) - 1)) ≤ 0 := by
    have hEq : (∑ x : SA G, ((rStar x + epsParam G T) / (pStar x + epsParam G T) - 1)) =
        -(∑ x : SA G, -(rStar x - pStar x) / (pStar x + epsParam G T)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro x _
      have hp0 : 0 < pStar x + epsParam G T := by linarith [((margPoly_mem_bounds hpSpec.1).1 x).1]
      field_simp [ne_of_gt hp0]; ring
    linarith
  have hterm2 :
      (∑ x : SA G, -Real.log ((rStar x + epsParam G T) / (pStar x + epsParam G T))) ≤ dMaxParam G T := by
    have hlog_le : ∀ x : SA G,
        -Real.log ((rStar x + epsParam G T) / (pStar x + epsParam G T)) ≤
        Real.log (1 + 1 / epsParam G T) := by
      intro x
      have hp0 : 0 < pStar x + epsParam G T := by linarith [((margPoly_mem_bounds hpSpec.1).1 x).1]
      have hr0 : 0 < rStar x + epsParam G T := by linarith [((margPoly_mem_bounds hrStar).1 x).1]
      have hp1 : pStar x ≤ 1 := ((margPoly_mem_bounds hpSpec.1).1 x).2
      have hr_nn : 0 ≤ rStar x := ((margPoly_mem_bounds hrStar).1 x).1
      rw [← Real.log_inv, inv_div]
      apply Real.log_le_log (div_pos hp0 hr0)
      calc
        (pStar x + epsParam G T) / (rStar x + epsParam G T)
            ≤ (1 + epsParam G T) / epsParam G T :=
          div_le_div₀ (by linarith) (by linarith) heps_pos (by linarith)
        _ = 1 + 1 / epsParam G T := by field_simp [ne_of_gt heps_pos]; ring
    calc
      _ ≤ ∑ _x : SA G, Real.log (1 + 1 / epsParam G T) := Finset.sum_le_sum fun x _ => hlog_le x
      _ = dMaxParam G T := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
        unfold dMaxParam totalStates numActions
        simp [Nat.cast_mul, mul_assoc]
  unfold bregman
  have hsplit :
      (∑ x : SA G, ((rStar x + epsParam G T) / (pStar x + epsParam G T) - 1 -
        Real.log ((rStar x + epsParam G T) / (pStar x + epsParam G T)))) =
      (∑ x : SA G, ((rStar x + epsParam G T) / (pStar x + epsParam G T) - 1)) +
      (∑ x : SA G, -Real.log ((rStar x + epsParam G T) / (pStar x + epsParam G T))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  linarith

-- Step 2: One-step Optimistic OMD stability inequality
lemma omd_one_step_bound {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T)
    (B : BoxBounds G) (hB : (boxKernelSet G B).Nonempty)
    (m g rTilde : SA G → ℝ) (hrTilde : ∀ x, 0 ≤ rTilde x)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / (8 * (G.H : ℝ)))
    {rStar : SA G → ℝ} (hrStar : rStar ∈ margPoly G T B)
    (hloc : ∀ x : SA G, (omdArgmin G T hT B hB m rTilde η hη x + epsParam G T) * |g x| ≤ 4 * (G.H : ℝ)) :
    let rHat := omdArgmin G T hT B hB m rTilde η hη
    let lHat := fun x => m x + g x
    let rBar := omdArgmin G T hT B hB lHat rTilde η hη
    innerSA (fun x => rHat x - rStar x) lHat ≤
      (1 / η) * (bregman G T rStar rTilde - bregman G T rStar rBar) +
      η * ∑ x : SA G, (rHat x + epsParam G T) ^ 2 * (g x) ^ 2 := by
  intro rHat lHat rBar
  have hrHat_mem := (omdArgmin_spec G T hT B hB m rTilde hη).1
  have hrBar_mem := (omdArgmin_spec G T hT B hB lHat rTilde hη).1
  have hopt1 := omdArgmin_opt G T hT B hB lHat rTilde hrTilde hη hrStar
  have hopt2 := omdArgmin_opt G T hT B hB m rTilde hrTilde hη hrBar_mem
  have hbr_nn : 0 ≤ bregman G T rHat rTilde :=
    bregman_nonneg G hT (fun x => ((margPoly_mem_bounds hrHat_mem).1 x).1) hrTilde
  have hdecomp :
      innerSA (fun x => rHat x - rStar x) lHat =
      innerSA (fun x => rBar x - rStar x) lHat + innerSA (fun x => rHat x - rBar x) m +
      innerSA (fun x => rHat x - rBar x) g := by
    unfold innerSA lHat
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  have hstab :
      innerSA (fun x => rHat x - rBar x) g - (1 / η) * bregman G T rBar rHat ≤
      η * ∑ x : SA G, (rHat x + epsParam G T) ^ 2 * (g x) ^ 2 := by
    unfold innerSA bregman
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro x _
    have hx : 0 < rHat x + epsParam G T :=
      by linarith [((margPoly_mem_bounds hrHat_mem).1 x).1, epsParam_pos G hT]
    have hy : 0 < rBar x + epsParam G T :=
      by linarith [((margPoly_mem_bounds hrBar_mem).1 x).1, epsParam_pos G hT]
    have hz : |η * (rHat x + epsParam G T) * g x| ≤ 1 / 2 := by
      have hHpos : (0 : ℝ) < G.H := by exact_mod_cast G.hH
      rw [abs_mul, abs_mul, abs_of_pos hη, abs_of_pos hx, mul_assoc]
      calc
        η * ((rHat x + epsParam G T) * |g x|)
            ≤ (1 / (8 * (G.H : ℝ))) * (4 * (G.H : ℝ)) :=
          mul_le_mul hη_le (hloc x) (mul_nonneg (le_of_lt hx) (abs_nonneg _)) (by positivity)
        _ = 1 / 2 := by field_simp [ne_of_gt hHpos]; ring
    have hlb := log_barrier_max_bound hx hy hη hz
    have hsub : (rHat x + epsParam G T) - (rBar x + epsParam G T) = rHat x - rBar x := by ring
    rw [hsub] at hlb
    linarith
  have h1η_nn : 0 ≤ 1 / η := div_nonneg zero_le_one (le_of_lt hη)
  have hdrop : 0 ≤ (1 / η) * bregman G T rHat rTilde := mul_nonneg h1η_nn hbr_nn
  linarith

-- Definitions of realized KO-OMD estimator g_t and l_hat_t along τs
def koGHatAt (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (adv : DetAdversary G T)
    (t : Fin T) (τs : TrajSeq G T) : SA G → ℝ :=
  signSplitEst G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
    (policyVec (onlinePolicy (koOMDLearner G T hT) adv t τs)) (τs t) (koDeltaL G T hT adv t τs)

def koLHatAt (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (adv : DetAdversary G T)
    (t : Fin T) (τs : TrajSeq G T) : SA G → ℝ :=
  fun x => koMAt G T hT adv t τs x + koGHatAt G T hT adv t τs x

-- Epoch budget helper for Lemma 9
private def epochBudget (G : LayeredSpec) (T : ℕ) (r : ℕ) : ℝ :=
  8 * (G.H : ℝ) * dMaxParam G T +
  16 * (G.H : ℝ) * Real.sqrt (G.H : ℝ) * Real.sqrt (dMaxParam G T) * (Real.sqrt 2) ^ r

private lemma epoch_budget_bound (G : LayeredSpec) {T : ℕ} (hT : 1 ≤ T) (r : ℕ)
    {W : ℝ} (hW : W ≤ 2 * (2 : ℝ) ^ r * (G.H : ℝ) ^ 2) :
    dMaxParam G T / etaEpoch G T r + etaEpoch G T r * (32 * (G.H : ℝ) * W) ≤
      epochBudget G T r := by
  have hHpos : (0 : ℝ) < G.H := by exact_mod_cast G.hH
  have hDpos : 0 < dMaxParam G T := dMaxParam_pos G hT
  have hηpos : 0 < etaEpoch G T r := etaEpoch_pos G hT r
  set B : ℝ := 64 * (G.H : ℝ) ^ 3 * (2 : ℝ) ^ r
  have hBpos : 0 < B := by positivity
  have h32W : 32 * (G.H : ℝ) * W ≤ B := by
    dsimp only [B]
    have h1 := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ 32 * (G.H : ℝ))
    linarith
  have h2DB : 2 * Real.sqrt (dMaxParam G T * B) =
      16 * (G.H : ℝ) * Real.sqrt (G.H : ℝ) * Real.sqrt (dMaxParam G T) * (Real.sqrt 2) ^ r := by
    have hEq : dMaxParam G T * B =
        ((8 * (G.H : ℝ) * (Real.sqrt 2) ^ r) ^ 2) * ((G.H : ℝ) * dMaxParam G T) := by
      dsimp only [B]
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt (by norm_num)]
      ring
    rw [hEq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (le_of_lt hHpos)]
    ring
  have hcore : dMaxParam G T / etaEpoch G T r + etaEpoch G T r * B ≤ epochBudget G T r := by
    unfold epochBudget etaEpoch
    by_cases hle : 1 / (8 * (G.H : ℝ)) ≤ Real.sqrt (dMaxParam G T / (64 * (G.H : ℝ) ^ 3 * (2 : ℝ) ^ r))
    · rw [min_eq_left hle]
      have h1 : dMaxParam G T / (1 / (8 * (G.H : ℝ))) = 8 * (G.H : ℝ) * dMaxParam G T := by
        field_simp [ne_of_gt hHpos]
      have h2 : (1 / (8 * (G.H : ℝ))) * B ≤ Real.sqrt (dMaxParam G T * B) := by
        calc
          (1 / (8 * (G.H : ℝ))) * B ≤ Real.sqrt (dMaxParam G T / B) * B :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hBpos)
          _ = Real.sqrt (dMaxParam G T * B) := by
            have hBs_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
            rw [Real.sqrt_div (le_of_lt hDpos), Real.sqrt_mul (le_of_lt hDpos)]
            field_simp [ne_of_gt hBs_pos]
            rw [Real.sq_sqrt (le_of_lt hBpos)]
      rw [h1, ← h2DB]
      linarith [Real.sqrt_nonneg (dMaxParam G T * B)]
    · push_neg at hle
      rw [min_eq_right (le_of_lt hle)]
      have hBs_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
      have hDs_pos : 0 < Real.sqrt (dMaxParam G T) := Real.sqrt_pos.mpr hDpos
      have hsum_eq :
          dMaxParam G T / Real.sqrt (dMaxParam G T / B) +
          Real.sqrt (dMaxParam G T / B) * B = 2 * Real.sqrt (dMaxParam G T * B) := by
        rw [Real.sqrt_div (le_of_lt hDpos), Real.sqrt_mul (le_of_lt hDpos)]
        field_simp [ne_of_gt hDs_pos, ne_of_gt hBs_pos]
        have hD2 : Real.sqrt (dMaxParam G T) ^ 2 = dMaxParam G T := Real.sq_sqrt (le_of_lt hDpos)
        have hB2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt (le_of_lt hBpos)
        nlinarith [hD2, hB2]
      rw [hsum_eq, h2DB]
      have : 0 ≤ 8 * (G.H : ℝ) * dMaxParam G T := by positivity
      linarith
  have hmul := mul_le_mul_of_nonneg_left h32W (le_of_lt hηpos)
  linarith

-- Geometric sum bound: ∑_{r < R + 1} (√2)^r ≤ 5 * (√2)^(R - 1) for R ≥ 1
private lemma geom_sum_sqrt2_le (R : ℕ) (hR : 1 ≤ R) :
    (∑ r ∈ Finset.range (R + 1), (Real.sqrt 2) ^ r) ≤ 5 * (Real.sqrt 2) ^ (R - 1) := by
  have hs2 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsub_pos : 0 < Real.sqrt 2 - 1 := by linarith
  have htele : ∀ n : ℕ, (Real.sqrt 2 - 1) * (∑ r ∈ Finset.range n, (Real.sqrt 2) ^ r) =
      (Real.sqrt 2) ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have h1 := htele (R + 1)
  have hpow : (Real.sqrt 2) ^ (R + 1) = 2 * (Real.sqrt 2) ^ (R - 1) := by
    have hEq : R + 1 = (R - 1) + 2 := by omega
    rw [hEq, pow_add, Real.sq_sqrt (by norm_num)]; ring
  have hprod : (Real.sqrt 2 + 1) * ((Real.sqrt 2 - 1) *
      ∑ r ∈ Finset.range (R + 1), (Real.sqrt 2) ^ r) =
      ∑ r ∈ Finset.range (R + 1), (Real.sqrt 2) ^ r := by
    have hsq : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
      have : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = (Real.sqrt 2) ^ 2 - 1 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← mul_assoc, hsq, one_mul]
  have hbound : (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ (R + 1) - 1) ≤
      5 * (Real.sqrt 2) ^ (R - 1) := by
    rw [hpow]
    have hs2_le : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hpow_nn : 0 ≤ (Real.sqrt 2) ^ (R - 1) := by positivity
    nlinarith
  rw [← hprod, h1]
  exact hbound

-- Helper lemmas for prefix good-event casts and monotonicity
private lemma goodEventPrefix_seqPrefix_cast {G : LayeredSpec} {T : ℕ} {P : Kernel G}
    {τs : TrajSeq G T} {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ T) (hm₂ : m₂ ≤ T) (heq : m₁ = m₂) :
    goodEventPrefix G T P m₁ (seqPrefix hm₁ τs) ↔ goodEventPrefix G T P m₂ (seqPrefix hm₂ τs) := by
  subst heq; rfl

private lemma goodEventPrefix_seqPrefix_mono {G : LayeredSpec} {T : ℕ} {P : Kernel G}
    {τs : TrajSeq G T} {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ T) (hm₂ : m₂ ≤ T) (hle : m₁ ≤ m₂) :
    goodEventPrefix G T P m₂ (seqPrefix hm₂ τs) → goodEventPrefix G T P m₁ (seqPrefix hm₁ τs) := by
  intro h
  have h1 := goodEventPrefix_le (G := G) (T := T) (P := P) hle h
  have heq : seqPrefix hle (seqPrefix hm₂ τs) = seqPrefix hm₁ τs := by
    funext i; rfl
  rwa [heq] at h1

private def koEk (G : LayeredSpec) (T : ℕ) (P : Kernel G) (τs : TrajSeq G T) (k : ℕ) : Prop :=
  goodEventPrefix G T P (min k (T - 1)) (seqPrefix (le_trans (min_le_right _ _) (Nat.sub_le T 1)) τs)

private lemma koEk_mono {G : LayeredSpec} {T : ℕ} {P : Kernel G} {τs : TrajSeq G T}
    (k : ℕ) (hE : koEk G T P τs (k + 1)) : koEk G T P τs k :=
  goodEventPrefix_seqPrefix_mono _ _ (by omega) hE

private lemma koEk_next {G : LayeredSpec} {T : ℕ} {P : Kernel G} {τs : TrajSeq G T} (t : Fin T) :
    koEk G T P τs (t.val + 1) ↔ goodEventAtNext G T P t τs := by
  unfold koEk goodEventAtNext
  split_ifs with hlt
  · exact goodEventPrefix_seqPrefix_cast _ _ (by omega)
  · exact goodEventPrefix_seqPrefix_cast _ _ (by omega)

private lemma koDeltaL_abs_le_H {G : LayeredSpec} {T : ℕ} (hT1 : 1 ≤ T)
    (adv : DetAdversary G T) (t : Fin T) (τs : TrajSeq G T) :
    |koDeltaL G T hT1 adv t τs| ≤ (G.H : ℝ) := by
  rw [koDeltaL_eq_episodeLoss]
  unfold episodeLoss
  calc
    |∑ h : Fin G.H, koDeltaLoss G T hT1 adv t τs (⟨h, (τs t h).1⟩, (τs t h).2)|
        ≤ ∑ _h : Fin G.H, (1 : ℝ) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun h _ => koDeltaLoss_abs_le_one hT1 adv t τs _)
    _ = (G.H : ℝ) := by simp

-- Helper: one-step OMD inequality along trajectory τs at step k < T
private lemma omd_k_one_step {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hT1 : 1 ≤ T)
    (P : Kernel G) (adv : DetAdversary G T) (τs : TrajSeq G T)
    (rStar : SA G → ℝ)
    (hrStar_mem : ∀ (k : ℕ) (hk : k ≤ T),
      koEk G T P τs k → rStar ∈ margPoly G T (koBoxAt G T k (seqPrefix hk τs)))
    (k : ℕ) (hk : k + 1 ≤ T) :
    let hk_prev : k ≤ T := Nat.le_of_succ_le hk
    let t : Fin T := ⟨k, hk⟩
    let st := koStateAt G T hT1 adv k hk_prev τs
    let pre := seqPrefix hk_prev τs
    let Bt := koBoxAt G T k pre
    let η := etaEpoch G T st.epoch
    let hη_pos := etaEpoch_pos G hT1 st.epoch
    let rHat := koRHatAt G T hT1 adv t τs
    let gHat := koGHatAt G T hT1 adv t τs
    let lHat := koLHatAt G T hT1 adv t τs
    let dL := koDeltaL G T hT1 adv t τs
    let rBar := omdArgmin G T hT1 Bt (koBoxAt_nonempty G T k pre) (fun x => st.m x + gHat x) st.rTilde η hη_pos
    indProp (goodEventAtNext G T P t τs) * innerSA (fun x => rHat x - rStar x) lHat +
    (1 / η) * (indProp (koEk G T P τs (k + 1)) * bregman G T rStar rBar) ≤
    (1 / η) * (indProp (koEk G T P τs k) * bregman G T rStar st.rTilde) +
    η * (32 * (G.H : ℝ) * dL ^ 2) +
    (G.H : ℝ) * (indProp (goodEventAtNext G T P t τs) *
      ∑ s : FullState G,
        indProp (isBadState G T (confBox G T pre) (policyVec (onlinePolicy (koOMDLearner G T hT1) adv t τs)) s) *
        uBound G (confBox G T pre) (onlinePolicy (koOMDLearner G T hT1) adv t τs) s) +
    (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2 := by
  intro hk_prev t st pre Bt η hη_pos rHat gHat lHat dL rBar
  have hHpos : (0 : ℝ) < G.H := by exact_mod_cast G.hH
  have hBt_eq : Bt = confBox G T pre := koBoxAt_lt G T hk pre
  have hη_le : η ≤ 1 / (8 * (G.H : ℝ)) := etaEpoch_le_inv_8H G T st.epoch
  have hlHat_eq : lHat = fun x => st.m x + gHat x := rfl
  have hrHat_eq : rHat = omdArgmin G T hT1 Bt (koBoxAt_nonempty G T k pre) st.m st.rTilde η hη_pos := by
    change koRHat G T hT1 t (onlineHist adv k hk_prev pre) = _
    dsimp only [koRHat]
    have hf1 : (fun i : Fin k => (onlineHist adv k hk_prev pre i).1) = pre :=
      funext fun i => onlineHist_fst adv k hk_prev pre i
    have hcong : ∀ (t1 t2 : Fin k → Traj G), t1 = t2 →
        omdArgmin G T hT1 (koBoxAt G T k t1) (koBoxAt_nonempty G T k t1)
          st.m st.rTilde η hη_pos =
        omdArgmin G T hT1 (koBoxAt G T k t2) (koBoxAt_nonempty G T k t2)
          st.m st.rTilde η hη_pos := by
      rintro _ _ rfl; rfl
    exact hcong _ _ hf1
  have hgHat_eq : gHat = signSplitEst G T Bt (extractPolicyVec rHat) (τs t) dL := by
    rw [hBt_eq]; rfl
  have hrt_nn : ∀ x, 0 ≤ st.rTilde x := fun x =>
    ((margPoly_mem_bounds (koRunState_rTilde_mem G T hT1 k _)).1 x).1
  have hrHat_mem : rHat ∈ margPoly G T (confBox G T pre) := by
    rw [← hBt_eq, hrHat_eq]; exact (omdArgmin_spec G T hT1 Bt _ st.m st.rTilde hη_pos).1
  have hrHat_nn : ∀ x, 0 ≤ rHat x := fun x => ((margPoly_mem_bounds hrHat_mem).1 x).1
  by_cases hE1 : koEk G T P τs (k + 1)
  · have hE0 : koEk G T P τs k := koEk_mono k hE1
    have hEt : goodEventAtNext G T P t τs := (koEk_next t).mp hE1
    rw [indProp_pos hE1, indProp_pos hE0, indProp_pos hEt, one_mul, one_mul, one_mul]
    have hrStar_Bt : rStar ∈ margPoly G T Bt := hrStar_mem k hk_prev hE0
    have hloc_norms := signSplitEst_local_norms hT2 (confBox_nonempty G T pre) hrHat_mem hrHat_nn
      (τs t) (koDeltaL_abs_le_H hT1 adv t τs)
    have hstep1_raw := omd_one_step_bound hT1 Bt (koBoxAt_nonempty G T k pre) st.m gHat st.rTilde
      hrt_nn hη_pos hη_le hrStar_Bt (fun x => by
        rw [← hrHat_eq, hgHat_eq, hBt_eq]; exact hloc_norms.1 x)
    have hstep1 :
        innerSA (fun x => rHat x - rStar x) lHat ≤
        (1 / η) * (bregman G T rStar st.rTilde - bregman G T rStar rBar) +
        η * ∑ x : SA G, (rHat x + epsParam G T) ^ 2 * (gHat x) ^ 2 := by
      dsimp only at hstep1_raw
      rw [← hrHat_eq, ← hlHat_eq] at hstep1_raw
      exact hstep1_raw
    set badSum : ℝ := ∑ s : FullState G,
      indProp (isBadState G T (confBox G T pre) (policyVec (onlinePolicy (koOMDLearner G T hT1) adv t τs)) s) *
      uBound G (confBox G T pre) (onlinePolicy (koOMDLearner G T hT1) adv t τs) s
    have hloc2 : (∑ x : SA G, (rHat x + epsParam G T) ^ 2 * (gHat x) ^ 2) ≤
        32 * (G.H : ℝ) * dL ^ 2 + 8 * (G.H : ℝ) ^ 2 * badSum +
        8 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2 :=
      hloc_norms.2
    have hbad_nn : 0 ≤ badSum :=
      Finset.sum_nonneg fun s _ => mul_nonneg (indProp_nonneg _)
        (le_trans (lBound_nonneg (confBox_nonempty G T pre) _ s)
          (lBound_le_uBound (confBox_nonempty G T pre) _ s))
    have hη8 : η * (8 * (G.H : ℝ) ^ 2) ≤ (G.H : ℝ) := by
      have := mul_le_mul_of_nonneg_right hη_le (by positivity : (0 : ℝ) ≤ 8 * (G.H : ℝ) ^ 2)
      have hEq : (1 / (8 * (G.H : ℝ))) * (8 * (G.H : ℝ) ^ 2) = (G.H : ℝ) := by
        field_simp [ne_of_gt hHpos]
      linarith
    have h1 := mul_le_mul_of_nonneg_left hloc2 (le_of_lt hη_pos)
    have h2 : η * (8 * (G.H : ℝ) ^ 2 * badSum) ≤ (G.H : ℝ) * badSum := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hη8 hbad_nn
    have h3 : η * (8 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2) ≤
        (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2 := by
      have hEq : η * (8 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2) =
          (η * (8 * (G.H : ℝ) ^ 2)) * ((totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2) := by
        ring
      rw [hEq]
      have := mul_le_mul_of_nonneg_right hη8 (by positivity :
        0 ≤ (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2)
      linarith
    have hsub_mul : (1 / η) * (bregman G T rStar st.rTilde - bregman G T rStar rBar) =
        (1 / η) * bregman G T rStar st.rTilde - (1 / η) * bregman G T rStar rBar := by ring
    have hdist : η * (32 * (G.H : ℝ) * dL ^ 2 + 8 * (G.H : ℝ) ^ 2 * badSum +
        8 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2) =
        η * (32 * (G.H : ℝ) * dL ^ 2) + η * (8 * (G.H : ℝ) ^ 2 * badSum) +
        η * (8 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2) := by ring
    linarith
  · have hEt : ¬ goodEventAtNext G T P t τs := fun h => hE1 ((koEk_next t).mpr h)
    rw [indProp_neg hE1, indProp_neg hEt, zero_mul, zero_mul, zero_mul, mul_zero, mul_zero,
        add_zero, add_zero]
    have hbr_nn : 0 ≤ indProp (koEk G T P τs k) * bregman G T rStar st.rTilde := by
      by_cases hE0 : koEk G T P τs k
      · rw [indProp_pos hE0, one_mul]
        exact bregman_nonneg G hT1 (fun x => ((margPoly_mem_bounds (hrStar_mem k hk_prev hE0)).1 x).1) hrt_nn
      · rw [indProp_neg hE0, zero_mul]
    have h1 : 0 ≤ (1 / η) * (indProp (koEk G T P τs k) * bregman G T rStar st.rTilde) :=
      mul_nonneg (div_nonneg zero_le_one (le_of_lt hη_pos)) hbr_nn
    have h2 : 0 ≤ η * (32 * (G.H : ℝ) * dL ^ 2) := by positivity
    have h3 : 0 ≤ (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2 := by
      positivity
    linarith

-- Inductive invariant over k = 0 .. T for Lemma 9
private lemma omd_k_invariant {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hT1 : 1 ≤ T)
    (P : Kernel G) (adv : DetAdversary G T) (τs : TrajSeq G T)
    (rStar : SA G → ℝ)
    (hrStar_mem : ∀ (k : ℕ) (hk : k ≤ T),
      koEk G T P τs k → rStar ∈ margPoly G T (koBoxAt G T k (seqPrefix hk τs))) :
    ∀ (k : ℕ) (hk : k ≤ T),
      let st := koStateAt G T hT1 adv k hk τs
      0 ≤ st.W ∧
      (k < T → st.W < (2 : ℝ) ^ st.epoch * (G.H : ℝ) ^ 2) ∧
      st.W ≤ 2 * (2 : ℝ) ^ st.epoch * (G.H : ℝ) ^ 2 ∧
      (∑ r ∈ Finset.range st.epoch, (2 : ℝ) ^ r * (G.H : ℝ) ^ 2) + st.W ≤
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < k), (koDeltaL G T hT1 adv t τs) ^ 2 ∧
      (∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < k),
        indProp (goodEventAtNext G T P t τs) *
          innerSA (fun x => koRHatAt G T hT1 adv t τs x - rStar x) (koLHatAt G T hT1 adv t τs)) +
      (1 / etaEpoch G T st.epoch) * (indProp (koEk G T P τs k) * bregman G T rStar st.rTilde) ≤
      (∑ r ∈ Finset.range st.epoch, epochBudget G T r) +
      dMaxParam G T / etaEpoch G T st.epoch +
      etaEpoch G T st.epoch * (32 * (G.H : ℝ) * st.W) +
      (G.H : ℝ) * (∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < k),
        indProp (goodEventAtNext G T P t τs) *
        ∑ s : FullState G,
          indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
            (policyVec (onlinePolicy (koOMDLearner G T hT1) adv t τs)) s) *
          uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
            (onlinePolicy (koOMDLearner G T hT1) adv t τs) s) +
      (k : ℝ) * ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2) := by
  have hHpos : (0 : ℝ) < G.H := by exact_mod_cast G.hH
  intro k
  induction k with
  | zero =>
    intro hk
    dsimp only [koStateAt, koRunState, koInitState]
    have hemp : Finset.univ.filter (fun t : Fin T => t.val < 0) = ∅ := by ext t; simp
    rw [hemp, Finset.sum_empty, Finset.sum_empty, Finset.sum_empty, Finset.range_zero,
        Finset.sum_empty, Finset.sum_empty]
    refine ⟨le_rfl, fun _ => by positivity, by positivity, by norm_num, ?_⟩
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, add_zero]
    have hη_pos := etaEpoch_pos G hT1 0
    by_cases hE0 : koEk G T P τs 0
    · rw [indProp_pos hE0, one_mul]
      have hr0 : rStar ∈ margPoly G T (fullBox G) := by
        have h := hrStar_mem 0 hk hE0
        have hbox : koBoxAt G T 0 (seqPrefix hk τs) = fullBox G := by
          unfold koBoxAt; split_ifs <;> rfl
        rwa [hbox] at h
      have hbr := analyticCenter_bregman_le hT1 (fullBox G)
        (confBox_nonempty G T (fun i : Fin 0 => Fin.elim0 i)) hr0
      rw [one_div, div_eq_mul_inv, mul_comm (dMaxParam G T)]
      exact mul_le_mul_of_nonneg_left hbr (inv_nonneg.mpr (le_of_lt hη_pos))
    · rw [indProp_neg hE0, zero_mul, mul_zero]
      exact div_nonneg (le_of_lt (dMaxParam_pos G hT1)) (le_of_lt hη_pos)
  | succ k ih =>
    intro hk
    have hk_prev : k ≤ T := Nat.le_of_succ_le hk
    have hk_lt : k < T := hk
    rcases ih hk_prev with ⟨hW0, hWlt, _, hWsum, homd⟩
    set st := koStateAt G T hT1 adv k hk_prev τs
    have hWk_lt : st.W < (2 : ℝ) ^ st.epoch * (G.H : ℝ) ^ 2 := hWlt hk_lt
    let t : Fin T := ⟨k, hk_lt⟩
    set pre := seqPrefix hk_prev τs
    set preNext := seqPrefix hk τs
    set Bt := koBoxAt G T k pre
    set Bnext := koBoxAt G T (k + 1) preNext
    have hBt_eq : Bt = confBox G T pre := koBoxAt_lt G T hk_lt pre
    set η := etaEpoch G T st.epoch
    have hη_pos : 0 < η := etaEpoch_pos G hT1 st.epoch
    set rHat := koRHatAt G T hT1 adv t τs
    set gHat := koGHatAt G T hT1 adv t τs
    set dL := koDeltaL G T hT1 adv t τs
    set rBar := omdArgmin G T hT1 Bt (koBoxAt_nonempty G T k pre) (fun x => st.m x + gHat x) st.rTilde η hη_pos
    set W' := st.W + dL ^ 2
    have hstep_eq :
        koStateAt G T hT1 adv (k + 1) hk τs =
        koStepState G T hT1 k Bt Bnext (koBoxAt_nonempty G T k pre)
          (koBoxAt_nonempty G T (k + 1) preNext) st (τs t) (onlineTotal adv t τs) := by
      unfold koStateAt koRunState
      have hprev : (fun i : Fin k =>
          onlineHist adv (k + 1) hk preNext ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          onlineHist adv k hk_prev pre := funext fun i => onlineHist_init adv k hk preNext i
      have hlast : onlineHist adv (k + 1) hk preNext ⟨k, Nat.lt_succ_self k⟩ =
          (τs t, onlineTotal adv t τs) := onlineHist_last adv k hk preNext
      have hf1 : (fun i : Fin k => (onlineHist adv k hk_prev pre i).1) = pre :=
        funext fun i => onlineHist_fst adv k hk_prev pre i
      have hf2 : (fun i : Fin (k + 1) => (onlineHist adv (k + 1) hk preNext i).1) = preNext :=
        funext fun i => onlineHist_fst adv (k + 1) hk preNext i
      have hcong : ∀ (h1 h2 : Fin k → Traj G × ℝ) (t1 t2 : Fin k → Traj G)
          (n1 n2 : Fin (k + 1) → Traj G) (c1 c2 : Traj G × ℝ),
          h1 = h2 → t1 = t2 → n1 = n2 → c1 = c2 →
          koStepState G T hT1 k (koBoxAt G T k t1) (koBoxAt G T (k + 1) n1)
            (koBoxAt_nonempty G T k t1) (koBoxAt_nonempty G T (k + 1) n1)
            (koRunState G T hT1 k h1) c1.1 c1.2 =
          koStepState G T hT1 k (koBoxAt G T k t2) (koBoxAt G T (k + 1) n2)
            (koBoxAt_nonempty G T k t2) (koBoxAt_nonempty G T (k + 1) n2)
            (koRunState G T hT1 k h2) c2.1 c2.2 := by
        rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
      exact hcong _ _ _ _ _ _ _ _ hprev (by rw [hprev]; exact hf1) hf2 hlast
    have hrHat_eq : rHat = omdArgmin G T hT1 Bt (koBoxAt_nonempty G T k pre) st.m st.rTilde η hη_pos := by
      change koRHat G T hT1 t (onlineHist adv k hk_prev pre) = _
      dsimp only [koRHat]
      have hf1 : (fun i : Fin k => (onlineHist adv k hk_prev pre i).1) = pre :=
        funext fun i => onlineHist_fst adv k hk_prev pre i
      have hcong : ∀ (t1 t2 : Fin k → Traj G), t1 = t2 →
          omdArgmin G T hT1 (koBoxAt G T k t1) (koBoxAt_nonempty G T k t1)
            st.m st.rTilde η hη_pos =
          omdArgmin G T hT1 (koBoxAt G T k t2) (koBoxAt_nonempty G T k t2)
            st.m st.rTilde η hη_pos := by
        rintro _ _ rfl; rfl
      exact hcong _ _ hf1
    have hgHat_eq : gHat = signSplitEst G T Bt (extractPolicyVec rHat) (τs t) dL := by
      rw [hBt_eq]; rfl
    have hfilt : Finset.univ.filter (fun s : Fin T => s.val < k + 1) =
        insert t (Finset.univ.filter (fun s : Fin T => s.val < k)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, t]; omega
    have hnm : t ∉ Finset.univ.filter (fun s : Fin T => s.val < k) := by simp [t]
    have hdL_sq : dL ^ 2 ≤ (G.H : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg dL) (koDeltaL_abs_le_H hT1 adv t τs) 2
      rwa [sq_abs] at this
    have hW'_nn : 0 ≤ W' := add_nonneg hW0 (sq_nonneg dL)
    have hW'_le : W' ≤ 2 * (2 : ℝ) ^ st.epoch * (G.H : ℝ) ^ 2 := by
      have hH2_le : (G.H : ℝ) ^ 2 ≤ (2 : ℝ) ^ st.epoch * (G.H : ℝ) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))
      dsimp only [W']; linarith
    have hone_step := omd_k_one_step hT2 hT1 P adv τs rStar hrStar_mem k hk
    have hcomb :
        (∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < k + 1),
          indProp (goodEventAtNext G T P s τs) *
            innerSA (fun x => koRHatAt G T hT1 adv s τs x - rStar x) (koLHatAt G T hT1 adv s τs)) +
        (1 / η) * (indProp (koEk G T P τs (k + 1)) * bregman G T rStar rBar) ≤
        (∑ r ∈ Finset.range st.epoch, epochBudget G T r) +
        dMaxParam G T / η + η * (32 * (G.H : ℝ) * W') +
        (G.H : ℝ) * (∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < k + 1),
          indProp (goodEventAtNext G T P s τs) *
          ∑ u : FullState G,
            indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt s.isLt) τs))
              (policyVec (onlinePolicy (koOMDLearner G T hT1) adv s τs)) u) *
            uBound G (confBox G T (seqPrefix (le_of_lt s.isLt) τs))
              (onlinePolicy (koOMDLearner G T hT1) adv s τs) u) +
        ((k + 1 : ℕ) : ℝ) * ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2) := by
      rw [hfilt, Finset.sum_insert hnm, Finset.sum_insert hnm, Nat.cast_add, Nat.cast_one]
      have hW'_mul : η * (32 * (G.H : ℝ) * W') =
          η * (32 * (G.H : ℝ) * st.W) + η * (32 * (G.H : ℝ) * dL ^ 2) := by dsimp only [W']; ring
      rw [hW'_mul]
      dsimp only at hone_step
      linarith
    -- Branch on reset condition of koStepState
    have hcond_eq : (onlineTotal adv t τs - innerSA (trajIndicator (τs t)) st.m) = dL := rfl
    have hstep_g_eq :
        (fun x => st.m x + signSplitEst G T Bt (extractPolicyVec
          (omdArgmin G T hT1 Bt (koBoxAt_nonempty G T k pre) st.m st.rTilde η hη_pos))
          (τs t) dL x) = (fun x => st.m x + gHat x) := by
      funext x; rw [← hrHat_eq, ← hgHat_eq]
    have hW'_def : st.W + dL ^ 2 = W' := rfl
    by_cases hreset : k + 1 < T ∧ (2 : ℝ) ^ st.epoch * (G.H : ℝ) ^ 2 ≤ W'
    · have hstNext : koStateAt G T hT1 adv (k + 1) hk τs =
          { m := kaczmarzUpdate G st.m (τs t) dL
            rTilde := analyticCenter G T hT1 Bnext (koBoxAt_nonempty G T (k + 1) preNext)
            epoch := st.epoch + 1
            W := 0 } := by
        rw [hstep_eq]; dsimp only [koStepState]; rw [hcond_eq, hW'_def, if_pos hreset]
      rw [hstNext]; dsimp only
      refine ⟨le_rfl, fun _ => by positivity, by positivity, ?_, ?_⟩
      · rw [Finset.sum_range_succ, hfilt, Finset.sum_insert hnm, add_zero]
        dsimp only [W'] at hreset
        linarith
      · have hbr_bar_nn : 0 ≤ (1 / η) * (indProp (koEk G T P τs (k + 1)) * bregman G T rStar rBar) := by
          by_cases hE1 : koEk G T P τs (k + 1)
          · rw [indProp_pos hE1, one_mul]
            have hrBar_mem := (omdArgmin_spec G T hT1 Bt (koBoxAt_nonempty G T k pre)
              (fun x => st.m x + gHat x) st.rTilde hη_pos).1
            exact mul_nonneg (div_nonneg zero_le_one (le_of_lt hη_pos))
              (bregman_nonneg G hT1
                (fun x => ((margPoly_mem_bounds (hrStar_mem (k + 1) hk hE1)).1 x).1)
                (fun x => ((margPoly_mem_bounds hrBar_mem).1 x).1))
          · rw [indProp_neg hE1, zero_mul, mul_zero]
        have hbud : dMaxParam G T / η + η * (32 * (G.H : ℝ) * W') ≤ epochBudget G T st.epoch :=
          epoch_budget_bound G hT1 st.epoch hW'_le
        have hnew_ac :
            (1 / etaEpoch G T (st.epoch + 1)) *
              (indProp (koEk G T P τs (k + 1)) * bregman G T rStar
                (analyticCenter G T hT1 Bnext (koBoxAt_nonempty G T (k + 1) preNext))) ≤
            dMaxParam G T / etaEpoch G T (st.epoch + 1) := by
          have hη1_pos := etaEpoch_pos G hT1 (st.epoch + 1)
          by_cases hE1 : koEk G T P τs (k + 1)
          · rw [indProp_pos hE1, one_mul]
            have hbr := analyticCenter_bregman_le hT1 Bnext
              (koBoxAt_nonempty G T (k + 1) preNext) (hrStar_mem (k + 1) hk hE1)
            rw [one_div, div_eq_mul_inv, mul_comm (dMaxParam G T)]
            exact mul_le_mul_of_nonneg_left hbr (inv_nonneg.mpr (le_of_lt hη1_pos))
          · rw [indProp_neg hE1, zero_mul, mul_zero]
            exact div_nonneg (le_of_lt (dMaxParam_pos G hT1)) (le_of_lt hη1_pos)
        rw [Finset.sum_range_succ, mul_zero, mul_zero, add_zero]
        linarith
    · have hstNext : koStateAt G T hT1 adv (k + 1) hk τs =
          { m := kaczmarzUpdate G st.m (τs t) dL
            rTilde := bregmanProj G T hT1 Bnext (koBoxAt_nonempty G T (k + 1) preNext) rBar
            epoch := st.epoch
            W := W' } := by
        rw [hstep_eq]; dsimp only [koStepState]
        rw [hcond_eq, hW'_def, if_neg hreset]
        congr 1
        exact congrArg (bregmanProj G T hT1 Bnext (koBoxAt_nonempty G T (k + 1) preNext))
          (congrArg (fun f => omdArgmin G T hT1 Bt (koBoxAt_nonempty G T k pre) f st.rTilde η hη_pos)
            hstep_g_eq)
      rw [hstNext]; dsimp only
      refine ⟨hW'_nn, ?_, hW'_le, ?_, ?_⟩
      · intro hk1_lt
        exact lt_of_not_ge (fun h => hreset ⟨hk1_lt, h⟩)
      · rw [hfilt, Finset.sum_insert hnm]
        dsimp only [W']; linarith
      · have hproj_le :
            indProp (koEk G T P τs (k + 1)) * bregman G T rStar
              (bregmanProj G T hT1 Bnext (koBoxAt_nonempty G T (k + 1) preNext) rBar) ≤
            indProp (koEk G T P τs (k + 1)) * bregman G T rStar rBar := by
          by_cases hE1 : koEk G T P τs (k + 1)
          · rw [indProp_pos hE1, one_mul, one_mul]
            have hrBar_mem := (omdArgmin_spec G T hT1 Bt (koBoxAt_nonempty G T k pre)
              (fun x => st.m x + gHat x) st.rTilde hη_pos).1
            have hpyth := bregmanProj_pythagorean G T hT1 Bnext
              (koBoxAt_nonempty G T (k + 1) preNext) rBar
              (fun x => ((margPoly_mem_bounds hrBar_mem).1 x).1) (hrStar_mem (k + 1) hk hE1)
            have hbr2_nn : 0 ≤ bregman G T
                (bregmanProj G T hT1 Bnext (koBoxAt_nonempty G T (k + 1) preNext) rBar) rBar :=
              bregman_nonneg G hT1
                (fun x => ((margPoly_mem_bounds (bregmanProj_mem G T hT1 Bnext _ rBar)).1 x).1)
                (fun x => ((margPoly_mem_bounds hrBar_mem).1 x).1)
            linarith
          · rw [indProp_neg hE1, zero_mul, zero_mul]
        have hmul := mul_le_mul_of_nonneg_left hproj_le (div_nonneg zero_le_one (le_of_lt hη_pos))
        linarith

-- Consolidate total epoch budget sum into final Lemma 9 constants
private lemma omd_budget_total_bound {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (R : ℕ) (GT : ℝ) (hGT_nn : 0 ≤ GT) (hGT_le : GT ≤ (T : ℝ) * (G.H : ℝ) ^ 2)
    (hsum_le : (∑ r ∈ Finset.range R, (2 : ℝ) ^ r * (G.H : ℝ) ^ 2) ≤ GT) :
    (∑ r ∈ Finset.range (R + 1), epochBudget G T r) ≤
      240 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (Real.log T) ^ 2 +
      200 * Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * GT * Real.log T) +
      40 * (G.H : ℝ) * Real.sqrt (G.H : ℝ) *
        Real.sqrt ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T) := by
  have hT1 : 1 ≤ T := by omega
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hLpos : 0 < Real.log T := by linarith [hlog.1]
  have hHpos : (0 : ℝ) < G.H := by exact_mod_cast G.hH
  have hD_le : dMaxParam G T ≤ 6 * (totalStates G : ℝ) * (numActions G : ℝ) * Real.log T := by
    unfold dMaxParam; rw [inv_epsParam_eq G hT1]; exact hlog.2.2.2.1
  have hD_pos := dMaxParam_pos G hT1
  have hbud_sum :
      (∑ r ∈ Finset.range (R + 1), epochBudget G T r) ≤
      40 * (G.H : ℝ) * dMaxParam G T * Real.log T +
      80 * Real.sqrt ((G.H : ℝ) * dMaxParam G T * GT) +
      16 * (G.H : ℝ) * Real.sqrt (G.H : ℝ) * Real.sqrt (dMaxParam G T) := by
    unfold epochBudget
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    cases R with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, one_mul, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
      have h1_le_5L : (1 : ℝ) ≤ 5 * Real.log T := by linarith [hlog.1]
      have h1 : 8 * (G.H : ℝ) * dMaxParam G T ≤ 40 * (G.H : ℝ) * dMaxParam G T * Real.log T := by
        have := mul_le_mul_of_nonneg_left h1_le_5L (by positivity : 0 ≤ 8 * (G.H : ℝ) * dMaxParam G T)
        linarith
      have h2 : 0 ≤ 80 * Real.sqrt ((G.H : ℝ) * dMaxParam G T * GT) := by positivity
      linarith
    | succ R' =>
      have hR1 : 1 ≤ R' + 1 := Nat.succ_le_succ (Nat.zero_le R')
      have h2R_le_GT : (2 : ℝ) ^ R' * (G.H : ℝ) ^ 2 ≤ GT := by
        have hsingle : (2 : ℝ) ^ R' * (G.H : ℝ) ^ 2 ≤
            ∑ r ∈ Finset.range (R' + 1), (2 : ℝ) ^ r * (G.H : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun r => (2 : ℝ) ^ r * (G.H : ℝ) ^ 2)
            (fun r _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self R'))
        exact le_trans hsingle hsum_le
      have h2R_le_T : (2 : ℝ) ^ R' ≤ (T : ℝ) := by
        have hH2_pos : (0 : ℝ) < (G.H : ℝ) ^ 2 := by positivity
        exact le_of_mul_le_mul_right (le_trans h2R_le_GT hGT_le) hH2_pos
      have hR_le_5L : ((R' + 1 + 1 : ℕ) : ℝ) ≤ 5 * Real.log T := by
        have hlog2_pos : 0 < Real.log 2 := by linarith [half_lt_log_two]
        have hlog_pow : (R' : ℝ) * Real.log 2 ≤ Real.log T := by
          have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ R') h2R_le_T
          rwa [Real.log_pow] at this
        have hR'_le : (R' : ℝ) ≤ Real.log T / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hlog_pow
        have h5L := hlog.2.2.2.2.2.2
        push_cast
        linarith
      have hgeom := geom_sum_sqrt2_le (R' + 1) hR1
      simp only [Nat.add_sub_cancel] at hgeom
      have hsqrt_pow : (Real.sqrt 2) ^ R' * (G.H : ℝ) ≤ Real.sqrt GT := by
        have hsq := Real.sqrt_le_sqrt h2R_le_GT
        have hLHS : Real.sqrt ((2 : ℝ) ^ R' * (G.H : ℝ) ^ 2) = (Real.sqrt 2) ^ R' * (G.H : ℝ) := by
          have hEq : ((Real.sqrt 2) ^ R' * (G.H : ℝ)) ^ 2 = (2 : ℝ) ^ R' * (G.H : ℝ) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm R' 2, pow_mul, Real.sq_sqrt (by norm_num)]
          rw [← hEq, Real.sqrt_sq (by positivity)]
        rwa [hLHS] at hsq
      have hpart1 : ((R' + 1 + 1 : ℕ) : ℝ) * (8 * (G.H : ℝ) * dMaxParam G T) ≤
          40 * (G.H : ℝ) * dMaxParam G T * Real.log T := by
        have := mul_le_mul_of_nonneg_right hR_le_5L (by positivity : 0 ≤ 8 * (G.H : ℝ) * dMaxParam G T)
        linarith
      have hpart2 :
          16 * (G.H : ℝ) * Real.sqrt (G.H : ℝ) * Real.sqrt (dMaxParam G T) *
            (∑ r ∈ Finset.range (R' + 1 + 1), (Real.sqrt 2) ^ r) ≤
          80 * Real.sqrt ((G.H : ℝ) * dMaxParam G T * GT) := by
        calc
          _ ≤ 16 * (G.H : ℝ) * Real.sqrt (G.H : ℝ) * Real.sqrt (dMaxParam G T) *
                (5 * (Real.sqrt 2) ^ R') :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = 80 * Real.sqrt (G.H : ℝ) * Real.sqrt (dMaxParam G T) *
                ((Real.sqrt 2) ^ R' * (G.H : ℝ)) := by ring
          _ ≤ 80 * Real.sqrt (G.H : ℝ) * Real.sqrt (dMaxParam G T) * Real.sqrt GT :=
            mul_le_mul_of_nonneg_left hsqrt_pow (by positivity)
          _ = 80 * Real.sqrt ((G.H : ℝ) * dMaxParam G T * GT) := by
            rw [mul_assoc 80, ← Real.sqrt_mul (le_of_lt hHpos), mul_assoc 80,
                ← Real.sqrt_mul (by positivity)]
      have hpart3_nn : 0 ≤ 16 * (G.H : ℝ) * Real.sqrt (G.H : ℝ) * Real.sqrt (dMaxParam G T) := by
        positivity
      linarith
  have hsub1 : 40 * (G.H : ℝ) * dMaxParam G T * Real.log T ≤
      240 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (Real.log T) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ 40 * (G.H : ℝ))
    have := mul_le_mul_of_nonneg_right this (le_of_lt hLpos)
    linarith
  have h80_6 : 80 * Real.sqrt 6 ≤ 200 := by
    have : Real.sqrt 6 ≤ 5 / 2 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  have h16_6 : 16 * Real.sqrt 6 ≤ 40 := by
    have : Real.sqrt 6 ≤ 5 / 2 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  have hsub2 : 80 * Real.sqrt ((G.H : ℝ) * dMaxParam G T * GT) ≤
      200 * Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * GT * Real.log T) := by
    have h1 : (G.H : ℝ) * dMaxParam G T * GT ≤
        6 * ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * GT * Real.log T) := by
      have ha := mul_le_mul_of_nonneg_left hD_le (le_of_lt hHpos)
      have hb := mul_le_mul_of_nonneg_right ha hGT_nn
      linarith
    calc
      _ ≤ 80 * Real.sqrt (6 * ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * GT * Real.log T)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (by norm_num)
      _ = (80 * Real.sqrt 6) *
            Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * GT * Real.log T) := by
        rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h80_6 (Real.sqrt_nonneg _)
  have hsub3 : 16 * (G.H : ℝ) * Real.sqrt (G.H : ℝ) * Real.sqrt (dMaxParam G T) ≤
      40 * (G.H : ℝ) * Real.sqrt (G.H : ℝ) *
        Real.sqrt ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T) := by
    have h1 : dMaxParam G T ≤ 6 * ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T) := by
      linarith
    calc
      _ ≤ 16 * (G.H : ℝ) * Real.sqrt (G.H : ℝ) *
            Real.sqrt (6 * ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (by positivity)
      _ = (16 * Real.sqrt 6) * ((G.H : ℝ) * Real.sqrt (G.H : ℝ) *
            Real.sqrt ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T)) := by
        rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ 40 * ((G.H : ℝ) * Real.sqrt (G.H : ℝ) *
            Real.sqrt ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T)) :=
        mul_le_mul_of_nonneg_right h16_6 (by positivity)
      _ = _ := by ring
  linarith

-- Lemma 9 (Pillar C): Pathwise multi-epoch OMD regret bound
lemma omd_multi_epoch_bound {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (P : Kernel G) (adv : DetAdversary G T) (τs : TrajSeq G T)
    (rStar : SA G → ℝ)
    (hrStar_mem : ∀ (k : ℕ) (hk : k ≤ T),
      goodEventPrefix G T P (min k (T - 1)) (seqPrefix (le_trans (min_le_right _ _) (Nat.sub_le T 1)) τs) →
      rStar ∈ margPoly G T (koBoxAt G T k (seqPrefix hk τs))) :
    have hT1 : 1 ≤ T := by omega
    (∑ t : Fin T, indProp (goodEventAtNext G T P t τs) *
      innerSA (fun x => koRHatAt G T hT1 adv t τs x - rStar x) (koLHatAt G T hT1 adv t τs)) ≤
      240 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (Real.log T) ^ 2 +
      200 * Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) *
        koGT G T hT1 adv τs * Real.log T) +
      40 * (G.H : ℝ) * Real.sqrt (G.H : ℝ) *
        Real.sqrt ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T) +
      (G.H : ℝ) * (∑ t : Fin T, indProp (goodEventAtNext G T P t τs) *
        ∑ s : FullState G,
          indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
            (policyVec (onlinePolicy (koOMDLearner G T hT1) adv t τs)) s) *
          uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
            (onlinePolicy (koOMDLearner G T hT1) adv t τs) s) + 1 := by
  intro hT1
  have hSpos : (0 : ℝ) < totalStates G := by exact_mod_cast one_le_totalStates G
  have hApos : (0 : ℝ) < numActions G := by exact_mod_cast one_le_numActions G
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hinvT := omd_k_invariant hT2 hT1 P adv τs rStar hrStar_mem T le_rfl
  rcases hinvT with ⟨hWT_nn, _, hWT_le, hWT_sum, homd_T⟩
  set stT := koStateAt G T hT1 adv T le_rfl τs
  set R := stT.epoch
  have hfull : Finset.univ.filter (fun t : Fin T => t.val < T) = Finset.univ := by ext t; simp
  rw [hfull] at hWT_sum homd_T
  have hterm_nn : 0 ≤ (1 / etaEpoch G T R) * (indProp (koEk G T P τs T) * bregman G T rStar stT.rTilde) := by
    have hη_pos := etaEpoch_pos G hT1 R
    by_cases hET : koEk G T P τs T
    · rw [indProp_pos hET, one_mul]
      exact mul_nonneg (div_nonneg zero_le_one (le_of_lt hη_pos))
        (bregman_nonneg G hT1
          (fun x => ((margPoly_mem_bounds (hrStar_mem T le_rfl hET)).1 x).1)
          (fun x => ((margPoly_mem_bounds (koRunState_rTilde_mem G T hT1 T _)).1 x).1))
    · rw [indProp_neg hET, zero_mul, mul_zero]
  have hlast_bud := epoch_budget_bound G hT1 R hWT_le
  have heps_term : (T : ℝ) * ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2) ≤ 1 := by
    have hHS : (G.H : ℝ) ≤ (totalStates G : ℝ) := by exact_mod_cast H_le_totalStates G
    have hEq : (T : ℝ) * ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (epsParam G T) ^ 2) =
        (G.H : ℝ) / (4 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 3) := by
      unfold epsParam
      field_simp [ne_of_gt hSpos, ne_of_gt hApos, ne_of_gt hTpos]
      ring
    rw [hEq, div_le_one (by positivity)]
    have hA1 : (1 : ℝ) ≤ numActions G := by exact_mod_cast one_le_numActions G
    have hT1r : (1 : ℝ) ≤ T := by exact_mod_cast hT1
    have h4 : (1 : ℝ) ≤ 4 * (numActions G : ℝ) * (T : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (T : ℝ) ^ 3 := one_le_pow₀ hT1r
      nlinarith
    nlinarith
  have hGT_nn : 0 ≤ koGT G T hT1 adv τs := Finset.sum_nonneg fun t _ => sq_nonneg _
  have hGT_le : koGT G T hT1 adv τs ≤ (T : ℝ) * (G.H : ℝ) ^ 2 := by
    unfold koGT
    calc
      _ ≤ ∑ _t : Fin T, (G.H : ℝ) ^ 2 := Finset.sum_le_sum fun t _ => by
        have := pow_le_pow_left₀ (abs_nonneg _) (koDeltaL_abs_le_H hT1 adv t τs) 2
        rwa [sq_abs] at this
      _ = (T : ℝ) * (G.H : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_le : (∑ r ∈ Finset.range R, (2 : ℝ) ^ r * (G.H : ℝ) ^ 2) ≤ koGT G T hT1 adv τs := by
    unfold koGT; linarith
  have hbud_tot := omd_budget_total_bound hT2 hTS hTA R (koGT G T hT1 adv τs) hGT_nn hGT_le hsum_le
  rw [Finset.sum_range_succ] at hbud_tot
  linarith

-- ============================================================================
-- Stage 7: Main Theorem (Deterministic & Randomized Adaptive Adversaries),
--          Exact Target Regret Bound, Existential Learner, and Certificates
-- ============================================================================

-- Helper: rpow fractional-power identities for nonnegative reals
lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  have h1 : (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [h1, Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]

lemma rpow_five_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  have h1 : (5 / 2 : ℝ) = (2 : ℝ) + (1 / 2 : ℝ) := by norm_num
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [h1, Real.rpow_add hpos, Real.rpow_two, ← Real.sqrt_eq_rpow]

-- ============================================================================
-- Step 1: Comparator Smoothing
-- ============================================================================

def smoothPolicy (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (π : Policy G) : Policy G where
  prob h s a :=
    (1 - 1 / (T : ℝ)) * π.prob h s a + 1 / ((numActions G : ℝ) * (T : ℝ))
  nonneg h s a := by
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hApos : (0 : ℝ) < numActions G := by exact_mod_cast one_le_numActions G
    have h1 : 0 ≤ 1 - 1 / (T : ℝ) := by
      have : 1 / (T : ℝ) ≤ 1 := div_le_one_of_le₀ hT1 (by positivity)
      linarith
    exact add_nonneg (mul_nonneg h1 (π.nonneg h s a)) (by positivity)
  sum_one h s := by
    have hApos : (0 : ℝ) < numActions G := by exact_mod_cast one_le_numActions G
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, π.sum_one, mul_one,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [numActions]
    field_simp [ne_of_gt hApos, ne_of_gt hTpos]
    ring

lemma smoothPolicy_ge_min (G : LayeredSpec) {T : ℕ} (hT : 1 ≤ T) (π : Policy G)
    (h : Fin G.H) (s : G.State h) (a : G.Act) :
    1 / ((numActions G : ℝ) * (T : ℝ)) ≤ (smoothPolicy G T hT π).prob h s a := by
  dsimp only [smoothPolicy]
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h1 : 0 ≤ 1 - 1 / (T : ℝ) := by
    have : 1 / (T : ℝ) ≤ 1 := div_le_one_of_le₀ hT1 (by positivity)
    linarith
  have h2 : 0 ≤ (1 - 1 / (T : ℝ)) * π.prob h s a := mul_nonneg h1 (π.nonneg h s a)
  linarith

lemma smoothPolicy_saOcc_mem_margPoly {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T)
    {B : BoxBounds G} {P : Kernel G} (hP : inBox B P) (π : Policy G) :
    saOcc (smoothPolicy G T hT π) P ∈ margPoly G T B :=
  saOcc_mem_margPoly (smoothPolicy G T hT π) P hP (smoothPolicy_ge_min G hT π)

lemma smoothPolicy_val_diff {G : LayeredSpec} {T : ℕ} (hT : 1 ≤ T)
    (P : Kernel G) (π : Policy G) {ℓ : Loss G} (hℓ : ∀ x, 0 ≤ ℓ x ∧ ℓ x ≤ 1) :
    valS0 (smoothPolicy G T hT π) P ℓ - valS0 π P ℓ ≤ (G.H : ℝ) ^ 2 / (T : ℝ) := by
  have hApos : (0 : ℝ) < numActions G := by exact_mod_cast one_le_numActions G
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hℓ_abs : ∀ x, |ℓ x| ≤ 1 := fun x => abs_le.mpr ⟨by linarith [(hℓ x).1], (hℓ x).2⟩
  rw [perf_diff_lemma (smoothPolicy G T hT π) π P ℓ]
  unfold innerSA
  rw [Fintype.sum_prod_type]
  have hstate : ∀ s : FullState G,
      (∑ a : G.Act, saOcc (smoothPolicy G T hT π) P (s, a) * advAt π P ℓ (s, a)) ≤
      stateOccFull (smoothPolicy G T hT π) P s * ((G.H : ℝ) / (T : ℝ)) := by
    intro s
    have hfactor :
        (∑ a : G.Act, saOcc (smoothPolicy G T hT π) P (s, a) * advAt π P ℓ (s, a)) =
        stateOccFull (smoothPolicy G T hT π) P s *
          ∑ a : G.Act, (smoothPolicy G T hT π).prob s.1 s.2 a * advAt π P ℓ (s, a) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      dsimp only [saOcc, stateOccFull]; ring
    rw [hfactor]
    apply mul_le_mul_of_nonneg_left _ (stateOcc_nonneg _ P s.1.val s.1.isLt s.2)
    have hzero_π : (∑ a : G.Act, π.prob s.1 s.2 a * advAt π P ℓ (s, a)) = 0 := by
      have hterm : ∀ a : G.Act, π.prob s.1 s.2 a * advAt π P ℓ (s, a) =
          π.prob s.1 s.2 a * qVal π P ℓ s.1.val s.1.isLt s.2 a -
          π.prob s.1 s.2 a * valAt π P ℓ s.1.val s.1.isLt s.2 := fun a => mul_sub _ _ _
      rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_sub_distrib,
          ← Finset.sum_mul, π.sum_one, one_mul]
      have hval : (∑ a : G.Act, π.prob s.1 s.2 a * qVal π P ℓ s.1.val s.1.isLt s.2 a) =
          valAt π P ℓ s.1.val s.1.isLt s.2 := by
        rw [valAt]; rfl
      rw [hval, sub_self]
    have hsplit :
        (∑ a : G.Act, (smoothPolicy G T hT π).prob s.1 s.2 a * advAt π P ℓ (s, a)) =
        (1 / ((numActions G : ℝ) * (T : ℝ))) * ∑ a : G.Act, advAt π P ℓ (s, a) := by
      dsimp only [smoothPolicy]
      have h1 : ∀ a : G.Act,
          ((1 - 1 / (T : ℝ)) * π.prob s.1 s.2 a + 1 / ((numActions G : ℝ) * (T : ℝ))) *
            advAt π P ℓ (s, a) =
          (1 - 1 / (T : ℝ)) * (π.prob s.1 s.2 a * advAt π P ℓ (s, a)) +
          (1 / ((numActions G : ℝ) * (T : ℝ))) * advAt π P ℓ (s, a) := fun a => by ring
      rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hzero_π, mul_zero, zero_add]
    rw [hsplit]
    have hadv_le : ∀ a : G.Act, advAt π P ℓ (s, a) ≤ (G.H : ℝ) := by
      intro a
      unfold advAt
      have hq := (abs_le.mp (abs_qVal_le_H π P hℓ_abs s.1.val s.1.isLt s.2 a)).2
      have hv := valAt_nonneg π P (fun x => (hℓ x).1) s.1.val s.1.isLt s.2
      linarith
    calc
      (1 / ((numActions G : ℝ) * (T : ℝ))) * ∑ a : G.Act, advAt π P ℓ (s, a)
          ≤ (1 / ((numActions G : ℝ) * (T : ℝ))) * ∑ _a : G.Act, (G.H : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hadv_le a) (by positivity)
      _ = (G.H : ℝ) / (T : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [numActions]
        field_simp [ne_of_gt hApos, ne_of_gt hTpos]
  calc
    (∑ s : FullState G, ∑ a : G.Act, saOcc (smoothPolicy G T hT π) P (s, a) * advAt π P ℓ (s, a))
        ≤ ∑ s : FullState G, stateOccFull (smoothPolicy G T hT π) P s * ((G.H : ℝ) / (T : ℝ)) :=
      Finset.sum_le_sum fun s _ => hstate s
    _ = (∑ h : Fin G.H, ∑ s : G.State h, stateOcc (smoothPolicy G T hT π) P h.val h.isLt s) *
          ((G.H : ℝ) / (T : ℝ)) := by
      rw [← Finset.sum_mul, Fintype.sum_sigma]; rfl
    _ = (G.H : ℝ) ^ 2 / (T : ℝ) := by
      have hlayer : ∀ h : Fin G.H,
          (∑ s : G.State h, stateOcc (smoothPolicy G T hT π) P h.val h.isLt s) = 1 :=
        fun h => sum_stateOcc_eq_one _ P h.val h.isLt
      rw [Finset.sum_congr rfl fun h _ => hlayer h, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring

-- Helper: cast goodEventPrefix along equal prefix lengths
private lemma stage7_gep_cast {G : LayeredSpec} {T : ℕ} {P : Kernel G}
    {τs : TrajSeq G T} {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ T) (hm₂ : m₂ ≤ T) (heq : m₁ = m₂) :
    goodEventPrefix G T P m₁ (seqPrefix hm₁ τs) ↔ goodEventPrefix G T P m₂ (seqPrefix hm₂ τs) := by
  subst heq; rfl

-- ============================================================================
-- Step 5 Helper: Term (III) Bound for KO-OMD
-- ============================================================================

private lemma ko_term_III_bound {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (P : Kernel G) (adv : DetAdversary G T) :
    have hT1 : 1 ≤ T := by omega
    let L := koOMDLearner G T hT1
    (∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
        (-innerSA (koRHatAt G T hT1 adv t τs) (koGHatAt G T hT1 adv t τs))) ≤
      2 * (G.H : ℝ) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          ∑ s : FullState G,
            indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy L adv t τs)) s) *
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) +
      373 * (Real.log T * Real.sqrt (Real.log T)) *
        Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
          detV1 G T L P adv) +
      132 * ((G.H : ℝ) * Real.sqrt (G.H : ℝ)) *
        ((totalStates G : ℝ) * Real.sqrt (totalStates G : ℝ)) *
        (numActions G : ℝ) * (Real.log T * Real.sqrt (Real.log T)) +
      1560 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 +
      9420 * (G.H : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) * (Real.log T) ^ 2 := by
  intro hT1 L
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hLpos : 0 < Real.log T := by linarith [hlog.1]
  have hHnn : (0 : ℝ) ≤ G.H := by positivity
  have hSnn : (0 : ℝ) ≤ totalStates G := by positivity
  have hAnn : (0 : ℝ) ≤ numActions G := by positivity
  have hV1nn : 0 ≤ detV1 G T L P adv := detV1_nonneg G T L P adv
  -- Step 5a: Pointwise split via Lemma 8(2) + Lemma 6(1)
  have hpt : ∀ (τs : TrajSeq G T) (t : Fin T),
      let pre := seqPrefix (le_of_lt t.isLt) τs
      let B := confBox G T pre
      let pt := onlinePolicy L adv t τs
      let dL := koDeltaL G T hT1 adv t τs
      indProp (goodEventAt G T P t τs) * (-innerSA (koRHatAt G T hT1 adv t τs) (koGHatAt G T hT1 adv t τs)) ≤
      2 * (G.H : ℝ) * (indProp (goodEventAt G T P t τs) *
        ∑ s : FullState G, indProp (isBadState G T B (policyVec pt) s) * uBound G B pt s) +
      24 * (∑ s : FullState G,
        indProp (goodEventAt G T P t τs ∧ ¬ isBadState G T B (policyVec pt) s) *
        trajStateInd (τs t) s * (D1_centered G T pt P pre s / uBound G B pt s) * |dL|) +
      (2 * (G.H : ℝ)) * (∑ s : FullState G,
        indProp (goodEventAt G T P t τs ∧ ¬ isBadState G T B (policyVec pt) s) *
        trajStateInd (τs t) s *
          ((26 * D2_width G T pt P pre s + 2 * T2_bar G T pt P pre s) / uBound G B pt s)) := by
    intro τs t pre B pt dL
    have hD1_nn : ∀ s, 0 ≤ D1_centered G T pt P pre s := fun s => D1_centered_nonneg (T := T) pt P pre s
    have hD2_nn : ∀ s, 0 ≤ D2_width G T pt P pre s := fun s => D2_width_nonneg hT2 hTS hTA pt P pre s
    have hT2_nn : ∀ s, 0 ≤ T2_bar G T pt P pre s := fun s => T2_bar_nonneg hT2 hTS hTA pt P pre s
    have hu_nn : ∀ s, 0 ≤ uBound G B pt s := fun s =>
      le_trans (lBound_nonneg (confBox_nonempty G T pre) pt s)
        (lBound_le_uBound (confBox_nonempty G T pre) pt s)
    have hst_nn : ∀ s, 0 ≤ trajStateInd (τs t) s := fun s => by
      dsimp only [trajStateInd]; split_ifs <;> norm_num
    by_cases hE : goodEventAt G T P t τs
    · rw [indProp_pos hE, one_mul, one_mul]
      have hmem : koRHatAt G T hT1 adv t τs ∈ margPoly G T B := by
        have hm := koRHat_mem G T hT1 t (onlineHist adv t.val (le_of_lt t.isLt) pre)
        have hf : (fun i : Fin t.val => (onlineHist adv t.val (le_of_lt t.isLt) pre i).1) = pre :=
          funext fun i => onlineHist_fst adv t.val (le_of_lt t.isLt) pre i
        rwa [hf] at hm
      have hr_nn : ∀ x, 0 ≤ koRHatAt G T hT1 adv t τs x := fun x => ((margPoly_mem_bounds hmem).1 x).1
      have h82 := signSplitEst_neg_inner_le hT1 (confBox_nonempty G T pre) hmem hr_nn (τs t) dL
      have hdL_le : |dL| ≤ (G.H : ℝ) := by
        dsimp only [dL]; rw [koDeltaL_eq_episodeLoss]; unfold episodeLoss
        calc
          _ ≤ ∑ _h : Fin G.H, (1 : ℝ) := le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun h _ => koDeltaLoss_abs_le_one hT1 adv t τs _)
          _ = (G.H : ℝ) := by simp
      have hgood_sum :
          2 * (∑ s : FullState G,
            indProp (¬ isBadState G T B (policyVec pt) s) * trajStateInd (τs t) s *
              ((uBound G B pt s - lBound G B pt s) / uBound G B pt s) * |dL|) ≤
          24 * (∑ s : FullState G,
            indProp (goodEventAt G T P t τs ∧ ¬ isBadState G T B (policyVec pt) s) *
            trajStateInd (τs t) s * (D1_centered G T pt P pre s / uBound G B pt s) * |dL|) +
          (2 * (G.H : ℝ)) * (∑ s : FullState G,
            indProp (goodEventAt G T P t τs ∧ ¬ isBadState G T B (policyVec pt) s) *
            trajStateInd (τs t) s *
              ((26 * D2_width G T pt P pre s + 2 * T2_bar G T pt P pre s) / uBound G B pt s)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro s _
        by_cases hbad : isBadState G T B (policyVec pt) s
        · rw [indProp_neg (not_not.mpr hbad), indProp_neg (fun h => h.2 hbad)]; simp
        · rw [indProp_pos hbad, indProp_pos ⟨hE, hbad⟩, one_mul]
          have hwd := width_decomposition hT2 hTS hTA pt hE s
          have hdiv := div_le_div_of_nonneg_right hwd (hu_nn s)
          have hsplit_div :
              (12 * D1_centered G T pt P pre s + 26 * D2_width G T pt P pre s + 2 * T2_bar G T pt P pre s) /
                uBound G B pt s =
              12 * (D1_centered G T pt P pre s / uBound G B pt s) +
              (26 * D2_width G T pt P pre s + 2 * T2_bar G T pt P pre s) / uBound G B pt s := by ring
          rw [hsplit_div] at hdiv
          have hmul1 := mul_le_mul_of_nonneg_left hdiv (hst_nn s)
          have hmul2 := mul_le_mul_of_nonneg_right hmul1 (abs_nonneg dL)
          have h2nd_nn : 0 ≤ trajStateInd (τs t) s *
              ((26 * D2_width G T pt P pre s + 2 * T2_bar G T pt P pre s) / uBound G B pt s) :=
            mul_nonneg (hst_nn s) (div_nonneg (by linarith [hD2_nn s, hT2_nn s]) (hu_nn s))
          have hmulH := mul_le_mul_of_nonneg_left hdL_le h2nd_nn
          linarith
      have h82' : -innerSA (koRHatAt G T hT1 adv t τs) (koGHatAt G T hT1 adv t τs) ≤
          2 * (G.H : ℝ) * (∑ s : FullState G,
            indProp (isBadState G T B (policyVec pt) s) * uBound G B pt s) +
          2 * ∑ s : FullState G,
            indProp (¬ isBadState G T B (policyVec pt) s) * trajStateInd (τs t) s *
              ((uBound G B pt s - lBound G B pt s) / uBound G B pt s) * |dL| := h82
      linarith
    · rw [indProp_neg hE, zero_mul, zero_mul, mul_zero, zero_add]
      have h0 : ∀ s : FullState G,
          indProp (goodEventAt G T P t τs ∧ ¬ isBadState G T B (policyVec pt) s) = 0 :=
        fun s => indProp_neg (fun h => hE h.1)
      simp [h0]
  -- Step 5b: Bound the 24 * D1 Cauchy-Schwarz expectation term
  have hD1_exp :
      24 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ s : FullState G,
          indProp (goodEventAt G T P t τs ∧
            ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy L adv t τs)) s) *
          trajStateInd (τs t) s *
          (D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s /
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
          |koDeltaL G T hT1 adv t τs|) ≤
      373 * (Real.log T * Real.sqrt (Real.log T)) *
        Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detV1 G T L P adv) +
      132 * ((G.H : ℝ) * Real.sqrt (G.H : ℝ)) *
        ((totalStates G : ℝ) * Real.sqrt (totalStates G : ℝ)) *
        (numActions G : ℝ) * (Real.log T * Real.sqrt (Real.log T)) := by
    let Idx := (TrajSeq G T × Fin T) × FullState G
    let A : Idx → ℝ := fun q =>
      let τs := q.1.1; let t := q.1.2; let s := q.2
      let pre := seqPrefix (le_of_lt t.isLt) τs
      let B := confBox G T pre
      let pt := onlinePolicy L adv t τs
      Real.sqrt (onlineProb L P adv τs *
        indProp (goodEventAt G T P t τs ∧ ¬ isBadState G T B (policyVec pt) s) *
        trajStateInd (τs t) s *
        ((D1_centered G T pt P pre s) ^ 2 / (uBound G B pt s) ^ 2))
    let Bfun : Idx → ℝ := fun q =>
      let τs := q.1.1; let t := q.1.2; let s := q.2
      Real.sqrt (onlineProb L P adv τs * trajStateInd (τs t) s * (koDeltaL G T hT1 adv t τs) ^ 2)
    have hLHS :
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs ∧
              ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                (policyVec (onlinePolicy L adv t τs)) s) *
            trajStateInd (τs t) s *
            (D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s /
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
            |koDeltaL G T hT1 adv t τs|) =
        ∑ q : Idx, A q * Bfun q := by
      simp only [Idx, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro τs _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      dsimp only [A, Bfun]
      set pre := seqPrefix (le_of_lt t.isLt) τs
      set B := confBox G T pre
      set pt := onlinePolicy L adv t τs
      have hprob := onlineProb_nonneg L P adv τs
      have hst_nn : 0 ≤ trajStateInd (τs t) s := by dsimp only [trajStateInd]; split_ifs <;> norm_num
      have hind_sq : (indProp (goodEventAt G T P t τs ∧ ¬ isBadState G T B (policyVec pt) s)) ^ 2 =
          indProp (goodEventAt G T P t τs ∧ ¬ isBadState G T B (policyVec pt) s) := by
        rw [sq, indProp_mul_self]
      have hD1_nn := D1_centered_nonneg (T := T) pt P pre s
      have hu_nn : 0 ≤ uBound G B pt s :=
        le_trans (lBound_nonneg (confBox_nonempty G T pre) pt s)
          (lBound_le_uBound (confBox_nonempty G T pre) pt s)
      have hA_nn : 0 ≤ onlineProb L P adv τs *
          indProp (goodEventAt G T P t τs ∧ ¬ isBadState G T B (policyVec pt) s) *
          trajStateInd (τs t) s * ((D1_centered G T pt P pre s) ^ 2 / (uBound G B pt s) ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg hprob (indProp_nonneg _)) hst_nn)
          (div_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [← Real.sqrt_mul hA_nn]
      have hEq :
          (onlineProb L P adv τs *
            indProp (goodEventAt G T P t τs ∧ ¬ isBadState G T B (policyVec pt) s) *
            trajStateInd (τs t) s * ((D1_centered G T pt P pre s) ^ 2 / (uBound G B pt s) ^ 2)) *
          (onlineProb L P adv τs * trajStateInd (τs t) s * (koDeltaL G T hT1 adv t τs) ^ 2) =
          (onlineProb L P adv τs *
            (indProp (goodEventAt G T P t τs ∧ ¬ isBadState G T B (policyVec pt) s) *
              trajStateInd (τs t) s * (D1_centered G T pt P pre s / uBound G B pt s) *
              |koDeltaL G T hT1 adv t τs|)) ^ 2 := by
        simp only [mul_pow, div_pow, sq_abs, hind_sq]
        ring
      rw [hEq, Real.sqrt_sq]
      exact mul_nonneg hprob (mul_nonneg (mul_nonneg (mul_nonneg (indProp_nonneg _) hst_nn)
        (div_nonneg hD1_nn hu_nn)) (abs_nonneg _))
    -- Bound ∑ A^2 via online_tower_episode + sum_trajProb_stateInd + Lemma 6(2)
    have hA2 : (∑ q : Idx, (A q) ^ 2) ≤
        120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3 := by
      have hsq : (∑ q : Idx, (A q) ^ 2) =
          ∑ t : Fin T, ∑ s : FullState G, ∑ τs : TrajSeq G T,
            onlineProb L P adv τs *
              (indProp (goodEventAt G T P t τs ∧
                ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
               ((D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ^ 2 /
                 (uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) ^ 2)) *
              trajStateInd (τs t) s := by
        simp only [Idx, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro τs _
        dsimp only [A]
        rw [Real.sq_sqrt]
        · ring
        · exact mul_nonneg (mul_nonneg (mul_nonneg (onlineProb_nonneg L P adv τs) (indProp_nonneg _))
            (by dsimp only [trajStateInd]; split_ifs <;> norm_num))
            (div_nonneg (sq_nonneg _) (sq_nonneg _))
      have htower : ∀ (t : Fin T) (s : FullState G),
          (∑ τs : TrajSeq G T,
            onlineProb L P adv τs *
              (indProp (goodEventAt G T P t τs ∧
                ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
               ((D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ^ 2 /
                 (uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) ^ 2)) *
              trajStateInd (τs t) s) =
          ∑ τs : TrajSeq G T,
            onlineProb L P adv τs *
              (indProp (goodEventAt G T P t τs ∧
                ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
               ((D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ^ 2 /
                 (uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) ^ 2)) *
              stateOccFull (onlinePolicy L adv t τs) P s := by
        intro t s
        let fPre : TrajSeq G t.val → ℝ := fun pre =>
          let pt := L t (onlineHist adv t.val (le_of_lt t.isLt) pre)
          indProp (goodEventPrefix G T P t.val pre ∧
            ¬ isBadState G T (confBox G T pre) (policyVec pt) s) *
          ((D1_centered G T pt P pre s) ^ 2 / (uBound G (confBox G T pre) pt s) ^ 2)
        have ht := online_tower_episode L P adv t fPre (fun _ τ => trajStateInd τ s)
        simp_rw [sum_trajProb_stateInd] at ht
        exact ht
      rw [hsq, Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => htower t s]
      -- Swap back to ∑ τs, onlineProb * ∑ t, ∑ s and bound stateOcc / u^2 ≤ 1 / u on E_t
      have hswap :
          (∑ t : Fin T, ∑ s : FullState G, ∑ τs : TrajSeq G T,
            onlineProb L P adv τs *
              (indProp (goodEventAt G T P t τs ∧
                ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
               ((D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ^ 2 /
                 (uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) ^ 2)) *
              stateOccFull (onlinePolicy L adv t τs) P s) =
          ∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ∑ t : Fin T, ∑ s : FullState G,
              indProp (goodEventAt G T P t τs ∧
                ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
              ((D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) ^ 2 /
                (uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) ^ 2) *
              stateOccFull (onlinePolicy L adv t τs) P s := by
        conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro τs _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
      rw [hswap]
      refine le_trans ?_ (quad_centered_width_bound hT2 hTS hTA L P adv)
      apply Finset.sum_le_sum; intro τs _
      apply mul_le_mul_of_nonneg_left _ (onlineProb_nonneg L P adv τs)
      apply Finset.sum_le_sum; intro t _
      apply Finset.sum_le_sum; intro s _
      set pre := seqPrefix (le_of_lt t.isLt) τs
      set B := confBox G T pre
      set pt := onlinePolicy L adv t τs
      by_cases hcond : goodEventAt G T P t τs ∧ ¬ isBadState G T B (policyVec pt) s
      · rcases hcond with ⟨hE, hgood⟩
        have hu_ge : 1 / ((totalStates G : ℝ) * (T : ℝ)) ≤ uBound G B pt s :=
          le_of_not_gt (not_or.mp hgood).2
        have hSpos : (0 : ℝ) < totalStates G := by exact_mod_cast one_le_totalStates G
        have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
        have hu_pos : 0 < uBound G B pt s := lt_of_lt_of_le (by positivity) hu_ge
        have hd_le_u : stateOccFull pt P s ≤ uBound G B pt s :=
          stateOcc_le_uBound pt (goodEvent_inBox_confBox hT2 hE).1 s
        rw [indProp_pos ⟨hE, hgood⟩, indProp_pos ⟨hE, hu_ge⟩, one_mul, one_mul]
        calc
          ((D1_centered G T pt P pre s) ^ 2 / (uBound G B pt s) ^ 2) * stateOccFull pt P s
              ≤ ((D1_centered G T pt P pre s) ^ 2 / (uBound G B pt s) ^ 2) * uBound G B pt s :=
            mul_le_mul_of_nonneg_left hd_le_u (div_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = (D1_centered G T pt P pre s) ^ 2 / uBound G B pt s := by
            field_simp [ne_of_gt hu_pos]
      · rw [indProp_neg hcond, zero_mul, zero_mul]
        have hu_nn : 0 ≤ uBound G B pt s :=
          le_trans (lBound_nonneg (confBox_nonempty G T pre) pt s)
            (lBound_le_uBound (confBox_nonempty G T pre) pt s)
        exact mul_nonneg (indProp_nonneg _) (div_nonneg (sq_nonneg _) hu_nn)
    -- Bound ∑ Bfun^2 = H * E[G_T] ≤ H * ((1/4) H S A + 2 H V1)
    have hB2 : (∑ q : Idx, (Bfun q) ^ 2) ≤
        (G.H : ℝ) * ((1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) +
          2 * (G.H : ℝ) * detV1 G T L P adv) := by
      have hEq : (∑ q : Idx, (Bfun q) ^ 2) =
          (G.H : ℝ) * (∑ τs : TrajSeq G T, onlineProb L P adv τs * koGT G T hT1 adv τs) := by
        simp only [Idx, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro τs _
        unfold koGT
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t _
        have hsq : ∀ s : FullState G, (Bfun ((τs, t), s)) ^ 2 =
            trajStateInd (τs t) s * (onlineProb L P adv τs * (koDeltaL G T hT1 adv t τs) ^ 2) := by
          intro s; dsimp only [Bfun]
          rw [Real.sq_sqrt]
          · ring
          · exact mul_nonneg (mul_nonneg (onlineProb_nonneg L P adv τs)
              (by dsimp only [trajStateInd]; split_ifs <;> norm_num)) (sq_nonneg _)
        rw [Finset.sum_congr rfl fun s _ => hsq s, ← Finset.sum_mul, sum_trajStateInd_eq_H]
      rw [hEq]
      exact mul_le_mul_of_nonneg_left (expected_koGT_le hT1 P adv) hHnn
    -- Combine via Cauchy-Schwarz and simplify square roots
    have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ A Bfun
    rw [hLHS]
    have h24_240 : 24 * Real.sqrt 240 ≤ 373 := by
      have : Real.sqrt 240 ≤ 373 / 24 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
      linarith
    have h24_30 : 24 * Real.sqrt 30 ≤ 132 := by
      have : Real.sqrt 30 ≤ 132 / 24 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
      linarith
    have hsplit_B :
        Real.sqrt ((G.H : ℝ) * ((1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) +
          2 * (G.H : ℝ) * detV1 G T L P adv)) ≤
        Real.sqrt ((1 / 4) * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ)) +
        Real.sqrt (2 * (G.H : ℝ) ^ 2 * detV1 G T L P adv) := by
      have hEq : (G.H : ℝ) * ((1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) +
          2 * (G.H : ℝ) * detV1 G T L P adv) =
          (1 / 4) * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) +
          2 * (G.H : ℝ) ^ 2 * detV1 G T L P adv := by ring
      rw [hEq]
      exact sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
    have ht1 :
        24 * Real.sqrt (120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3) *
          Real.sqrt (2 * (G.H : ℝ) ^ 2 * detV1 G T L P adv) ≤
        373 * (Real.log T * Real.sqrt (Real.log T)) *
          Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detV1 G T L P adv) := by
      have hprod :
          Real.sqrt (120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3) *
            Real.sqrt (2 * (G.H : ℝ) ^ 2 * detV1 G T L P adv) =
          Real.sqrt 240 * (Real.log T * Real.sqrt (Real.log T)) *
            Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detV1 G T L P adv) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hEq :
            (120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3) *
              (2 * (G.H : ℝ) ^ 2 * detV1 G T L P adv) =
            (240 * ((Real.log T) ^ 2 * Real.log T)) *
              ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detV1 G T L P adv) := by
          ring
        rw [hEq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hLpos)]
      calc
        24 * Real.sqrt (120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3) *
            Real.sqrt (2 * (G.H : ℝ) ^ 2 * detV1 G T L P adv)
            = (24 * Real.sqrt 240) * ((Real.log T * Real.sqrt (Real.log T)) *
              Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detV1 G T L P adv)) := by
          rw [mul_assoc 24, hprod]; ring
        _ ≤ 373 * ((Real.log T * Real.sqrt (Real.log T)) *
              Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detV1 G T L P adv)) :=
          mul_le_mul_of_nonneg_right h24_240 (by positivity)
        _ = _ := by ring
    have ht2 :
        24 * Real.sqrt (120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3) *
          Real.sqrt ((1 / 4) * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ)) ≤
        132 * ((G.H : ℝ) * Real.sqrt (G.H : ℝ)) *
          ((totalStates G : ℝ) * Real.sqrt (totalStates G : ℝ)) *
          (numActions G : ℝ) * (Real.log T * Real.sqrt (Real.log T)) := by
      have hprod :
          Real.sqrt (120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3) *
            Real.sqrt ((1 / 4) * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ)) =
          Real.sqrt 30 * ((G.H : ℝ) * Real.sqrt (G.H : ℝ)) *
            ((totalStates G : ℝ) * Real.sqrt (totalStates G : ℝ)) *
            (numActions G : ℝ) * (Real.log T * Real.sqrt (Real.log T)) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hEq :
            (120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3) *
              ((1 / 4) * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ)) =
            30 * (((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * Real.log T) ^ 2 *
              ((G.H : ℝ) * (totalStates G : ℝ) * Real.log T)) := by ring
        rw [hEq, Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hHnn]
        ring
      calc
        _ = (24 * Real.sqrt 30) * (((G.H : ℝ) * Real.sqrt (G.H : ℝ)) *
              ((totalStates G : ℝ) * Real.sqrt (totalStates G : ℝ)) *
              (numActions G : ℝ) * (Real.log T * Real.sqrt (Real.log T))) := by
          rw [mul_assoc 24, hprod]; ring
        _ ≤ 132 * (((G.H : ℝ) * Real.sqrt (G.H : ℝ)) *
              ((totalStates G : ℝ) * Real.sqrt (totalStates G : ℝ)) *
              (numActions G : ℝ) * (Real.log T * Real.sqrt (Real.log T))) :=
          mul_le_mul_of_nonneg_right h24_30 (by positivity)
        _ = _ := by ring
    calc
      24 * (∑ q : Idx, A q * Bfun q)
          ≤ 24 * (Real.sqrt (∑ q : Idx, (A q) ^ 2) * Real.sqrt (∑ q : Idx, (Bfun q) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 24 * (Real.sqrt (120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3) *
            Real.sqrt ((G.H : ℝ) * ((1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) +
              2 * (G.H : ℝ) * detV1 G T L P adv))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_sqrt hA2) (Real.sqrt_le_sqrt hB2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
      _ ≤ 24 * (Real.sqrt (120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3) *
            (Real.sqrt ((1 / 4) * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ)) +
             Real.sqrt (2 * (G.H : ℝ) ^ 2 * detV1 G T L P adv))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsplit_B (Real.sqrt_nonneg _)) (by norm_num)
      _ = 24 * Real.sqrt (120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3) *
            Real.sqrt (2 * (G.H : ℝ) ^ 2 * detV1 G T L P adv) +
          24 * Real.sqrt (120 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3) *
            Real.sqrt ((1 / 4) * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ)) := by ring
      _ ≤ _ := by linarith
  -- Step 5c: Bound the 2 H * (26 D2 + 2 T2_bar) expectation term via tower + Lemma 6(3)
  have hlin_exp :
      2 * (G.H : ℝ) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ s : FullState G,
          indProp (goodEventAt G T P t τs ∧
            ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy L adv t τs)) s) *
          trajStateInd (τs t) s *
          ((26 * D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s +
            2 * T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) /
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) ≤
      1560 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 +
      9420 * (G.H : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) * (Real.log T) ^ 2 := by
    have htower_lin :
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs ∧
              ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                (policyVec (onlinePolicy L adv t τs)) s) *
            trajStateInd (τs t) s *
            ((26 * D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s +
              2 * T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) /
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) ≤
        26 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs) *
            D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) +
        2 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs) *
            T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) := by
      have hswap_in :
          (∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ∑ t : Fin T, ∑ s : FullState G,
              indProp (goodEventAt G T P t τs ∧
                ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
              trajStateInd (τs t) s *
              ((26 * D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s +
                2 * T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) /
                uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) =
          ∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ∑ t : Fin T, ∑ s : FullState G,
              indProp (goodEventAt G T P t τs ∧
                ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
              stateOccFull (onlinePolicy L adv t τs) P s *
              ((26 * D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s +
                2 * T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) /
                uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        let fPre : TrajSeq G t.val → ℝ := fun pre =>
          let pt := L t (onlineHist adv t.val (le_of_lt t.isLt) pre)
          indProp (goodEventPrefix G T P t.val pre ∧
            ¬ isBadState G T (confBox G T pre) (policyVec pt) s) *
          ((26 * D2_width G T pt P pre s + 2 * T2_bar G T pt P pre s) /
            uBound G (confBox G T pre) pt s)
        have ht := online_tower_episode L P adv t fPre (fun _ τ => trajStateInd τ s)
        simp_rw [sum_trajProb_stateInd] at ht
        trans (∑ τs : TrajSeq G T, onlineProb L P adv τs * fPre (seqPrefix (le_of_lt t.isLt) τs) *
          trajStateInd (τs t) s)
        · apply Finset.sum_congr rfl; intro τs _; dsimp only [fPre, onlinePolicy, goodEventAt]; ring
        · rw [ht]
          apply Finset.sum_congr rfl; intro τs _; dsimp only [fPre, onlinePolicy, goodEventAt]; ring
      rw [hswap_in, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro τs _
      have hR :
          26 * (onlineProb L P adv τs * ∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs) *
            D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) +
          2 * (onlineProb L P adv τs * ∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs) *
            T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) =
          onlineProb L P adv τs * ∑ t : Fin T, ∑ s : FullState G,
            (26 * (indProp (goodEventAt G T P t τs) *
              D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) +
             2 * (indProp (goodEventAt G T P t τs) *
              T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s)) := by
        have h1 :
            (∑ t : Fin T, ∑ s : FullState G,
              (26 * (indProp (goodEventAt G T P t τs) *
                D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) +
               2 * (indProp (goodEventAt G T P t τs) *
                T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s))) =
            26 * (∑ t : Fin T, ∑ s : FullState G, indProp (goodEventAt G T P t τs) *
              D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) +
            2 * (∑ t : Fin T, ∑ s : FullState G, indProp (goodEventAt G T P t τs) *
              T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h1]; ring
      rw [hR]
      apply mul_le_mul_of_nonneg_left _ (onlineProb_nonneg L P adv τs)
      apply Finset.sum_le_sum; intro t _
      apply Finset.sum_le_sum; intro s _
      set pre := seqPrefix (le_of_lt t.isLt) τs
      set B := confBox G T pre
      set pt := onlinePolicy L adv t τs
      by_cases hcond : goodEventAt G T P t τs ∧ ¬ isBadState G T B (policyVec pt) s
      · rcases hcond with ⟨hE, hgood⟩
        have hSpos : (0 : ℝ) < totalStates G := by exact_mod_cast one_le_totalStates G
        have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
        have hu_pos : 0 < uBound G B pt s :=
          lt_of_lt_of_le (by positivity) (le_of_not_gt (not_or.mp hgood).2)
        have hd_le_u : stateOccFull pt P s ≤ uBound G B pt s :=
          stateOcc_le_uBound pt (goodEvent_inBox_confBox hT2 hE).1 s
        have hnum_nn : 0 ≤ 26 * D2_width G T pt P pre s + 2 * T2_bar G T pt P pre s :=
          add_nonneg (mul_nonneg (by norm_num) (D2_width_nonneg hT2 hTS hTA pt P pre s))
            (mul_nonneg (by norm_num) (T2_bar_nonneg hT2 hTS hTA pt P pre s))
        rw [indProp_pos ⟨hE, hgood⟩, indProp_pos hE, one_mul, one_mul, one_mul]
        calc
          stateOccFull pt P s * ((26 * D2_width G T pt P pre s + 2 * T2_bar G T pt P pre s) /
              uBound G B pt s)
              ≤ uBound G B pt s * ((26 * D2_width G T pt P pre s + 2 * T2_bar G T pt P pre s) /
                  uBound G B pt s) :=
            mul_le_mul_of_nonneg_right hd_le_u (div_nonneg hnum_nn (le_of_lt hu_pos))
          _ = 26 * D2_width G T pt P pre s + 2 * T2_bar G T pt P pre s :=
            mul_div_cancel₀ _ (ne_of_gt hu_pos)
      · rw [indProp_neg hcond, zero_mul, zero_mul]
        have h1 : 0 ≤ indProp (goodEventAt G T P t τs) * D2_width G T pt P pre s :=
          mul_nonneg (indProp_nonneg _) (D2_width_nonneg hT2 hTS hTA pt P pre s)
        have h2 : 0 ≤ indProp (goodEventAt G T P t τs) * T2_bar G T pt P pre s :=
          mul_nonneg (indProp_nonneg _) (T2_bar_nonneg hT2 hTS hTA pt P pre s)
        linarith
    have hD2_bd := linear_D2_bound hT2 hTS hTA L P adv
    have hT2_bd := linear_T2_bar_bound hT2 hTS hTA L P adv
    have hsum_le :
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs ∧
              ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                (policyVec (onlinePolicy L adv t τs)) s) *
            trajStateInd (τs t) s *
            ((26 * D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s +
              2 * T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) /
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) ≤
        780 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 +
        4710 * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) * (Real.log T) ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * (G.H : ℝ))
    linarith
  -- Step 5d: Sum hpt over (τs, t) weighted by onlineProb and combine
  have hsum_III :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          (-innerSA (koRHatAt G T hT1 adv t τs) (koGHatAt G T hT1 adv t τs))) ≤
      2 * (G.H : ℝ) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          ∑ s : FullState G,
            indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy L adv t τs)) s) *
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) +
      24 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ s : FullState G,
          indProp (goodEventAt G T P t τs ∧
            ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy L adv t τs)) s) *
          trajStateInd (τs t) s *
          (D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s /
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
          |koDeltaL G T hT1 adv t τs|) +
      2 * (G.H : ℝ) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, ∑ s : FullState G,
          indProp (goodEventAt G T P t τs ∧
            ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy L adv t τs)) s) *
          trajStateInd (τs t) s *
          ((26 * D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s +
            2 * T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) /
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) := by
    have hR :
        2 * (G.H : ℝ) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
            ∑ s : FullState G,
              indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                (policyVec (onlinePolicy L adv t τs)) s) *
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) +
        24 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs ∧
              ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                (policyVec (onlinePolicy L adv t τs)) s) *
            trajStateInd (τs t) s *
            (D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s /
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
            |koDeltaL G T hT1 adv t τs|) +
        2 * (G.H : ℝ) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs ∧
              ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                (policyVec (onlinePolicy L adv t τs)) s) *
            trajStateInd (τs t) s *
            ((26 * D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s +
              2 * T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) /
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) =
        ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T,
            (2 * (G.H : ℝ) * (indProp (goodEventAt G T P t τs) *
              ∑ s : FullState G,
                indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
                uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) +
             24 * (∑ s : FullState G,
              indProp (goodEventAt G T P t τs ∧
                ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
              trajStateInd (τs t) s *
              (D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s /
                uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
              |koDeltaL G T hT1 adv t τs|) +
             2 * (G.H : ℝ) * (∑ s : FullState G,
              indProp (goodEventAt G T P t τs ∧
                ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
              trajStateInd (τs t) s *
              ((26 * D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s +
                2 * T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) /
                uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro τs _
      have h1 :
          (∑ t : Fin T,
            (2 * (G.H : ℝ) * (indProp (goodEventAt G T P t τs) *
              ∑ s : FullState G,
                indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
                uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) +
             24 * (∑ s : FullState G,
              indProp (goodEventAt G T P t τs ∧
                ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
              trajStateInd (τs t) s *
              (D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s /
                uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
              |koDeltaL G T hT1 adv t τs|) +
             2 * (G.H : ℝ) * (∑ s : FullState G,
              indProp (goodEventAt G T P t τs ∧
                ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
              trajStateInd (τs t) s *
              ((26 * D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s +
                2 * T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) /
                uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)))) =
          2 * (G.H : ℝ) * (∑ t : Fin T, indProp (goodEventAt G T P t τs) *
            ∑ s : FullState G,
              indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                (policyVec (onlinePolicy L adv t τs)) s) *
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) +
          24 * (∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs ∧
              ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                (policyVec (onlinePolicy L adv t τs)) s) *
            trajStateInd (τs t) s *
            (D1_centered G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s /
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) *
            |koDeltaL G T hT1 adv t τs|) +
          2 * (G.H : ℝ) * (∑ t : Fin T, ∑ s : FullState G,
            indProp (goodEventAt G T P t τs ∧
              ¬ isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                (policyVec (onlinePolicy L adv t τs)) s) *
            trajStateInd (τs t) s *
            ((26 * D2_width G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s +
              2 * T2_bar G T (onlinePolicy L adv t τs) P (seqPrefix (le_of_lt t.isLt) τs) s) /
              uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
      rw [h1]; ring
    rw [hR]
    exact Finset.sum_le_sum fun τs _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ => hpt τs t) (onlineProb_nonneg L P adv τs)
  linarith

-- ============================================================================
-- Step 4 Helper: Term (II) Bound for KO-OMD
-- ============================================================================

private lemma ko_term_II_off_diff {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (P : Kernel G) (adv : DetAdversary G T) (π : Policy G) :
    have hT1 : 1 ≤ T := by omega
    let L := koOMDLearner G T hT1
    let rStar := saOcc (smoothPolicy G T hT1 π) P
    (∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, (indProp (goodEventAt G T P t τs) - indProp (goodEventAtNext G T P t τs)) *
        innerSA (fun x => koRHatAt G T hT1 adv t τs x - rStar x) (koLHatAt G T hT1 adv t τs)) ≤ 1 := by
  intro hT1 L rStar
  have hrStar_nn : ∀ x, 0 ≤ rStar x := fun x => saOcc_nonneg _ P x
  have hrStar_sum : (∑ x : SA G, rStar x) = (G.H : ℝ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_sigma]
    have h1 : ∀ h : Fin G.H, (∑ s : G.State h, ∑ a : G.Act, saOcc (smoothPolicy G T hT1 π) P (⟨h, s⟩, a)) = 1 := by
      intro h
      have ha : ∀ s : G.State h, (∑ a : G.Act, saOcc (smoothPolicy G T hT1 π) P (⟨h, s⟩, a)) =
          stateOcc (smoothPolicy G T hT1 π) P h.val h.isLt s := fun s => sum_saOcc_act _ P ⟨h, s⟩
      rw [Finset.sum_congr rfl fun s _ => ha s]
      exact sum_stateOcc_eq_one _ P h.val h.isLt
    rw [Finset.sum_congr rfl fun h _ => h1 h, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
  have htele_ind : ∀ τs : TrajSeq G T,
      (∑ t : Fin T, (indProp (goodEventAt G T P t τs) - indProp (goodEventAtNext G T P t τs))) =
      indProp (¬ goodEventAll G T P τs) := by
    intro τs
    let Ek (k : ℕ) : Prop :=
      goodEventPrefix G T P (min k (T - 1))
        (seqPrefix (le_trans (min_le_right _ _) (Nat.sub_le T 1)) τs)
    have hgen : ∀ (k : ℕ) (hk : k ≤ T),
        (∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < k),
          (indProp (Ek t.val) - indProp (Ek (t.val + 1)))) =
        indProp (Ek 0) - indProp (Ek k) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hemp : Finset.univ.filter (fun t : Fin T => t.val < 0) = ∅ := by ext t; simp
        rw [hemp, Finset.sum_empty, sub_self]
      | succ k ih =>
        intro hk
        have hfilt : Finset.univ.filter (fun t : Fin T => t.val < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun t : Fin T => t.val < k)) := by
          ext t; simp [Fin.ext_iff]; omega
        have hnm : (⟨k, hk⟩ : Fin T) ∉ Finset.univ.filter (fun t : Fin T => t.val < k) := by simp
        rw [hfilt, Finset.sum_insert hnm, ih (Nat.le_of_succ_le hk)]
        ring
    have hT := hgen T le_rfl
    have hfull : Finset.univ.filter (fun t : Fin T => t.val < T) = Finset.univ := by ext t; simp
    rw [hfull] at hT
    have h0 : indProp (Ek 0) = 1 := indProp_pos (by
      dsimp only [Ek]
      exact (stage7_gep_cast _ (Nat.zero_le T) (by omega)).mpr trivial)
    have hEnd : Ek T ↔ goodEventAll G T P τs :=
      stage7_gep_cast _ (Nat.sub_le T 1) (min_eq_right (Nat.sub_le T 1))
    have hEnd_ind : indProp (Ek T) = indProp (goodEventAll G T P τs) := by
      by_cases h : goodEventAll G T P τs
      · rw [indProp_pos (hEnd.mpr h), indProp_pos h]
      · rw [indProp_neg (fun h' => h (hEnd.mp h')), indProp_neg h]
    have hterm_eq : ∀ t : Fin T,
        indProp (goodEventAt G T P t τs) - indProp (goodEventAtNext G T P t τs) =
        indProp (Ek t.val) - indProp (Ek (t.val + 1)) := by
      intro t
      have heq1 : goodEventAt G T P t τs ↔ Ek t.val :=
        stage7_gep_cast (le_of_lt t.isLt) _ (by omega)
      have heq2 : goodEventAtNext G T P t τs ↔ Ek (t.val + 1) := by
        unfold goodEventAtNext; dsimp only [Ek]
        split_ifs with hlt
        · exact stage7_gep_cast (le_of_lt hlt) _ (by omega)
        · exact stage7_gep_cast (le_of_lt t.isLt) _ (by omega)
      have h1 : indProp (goodEventAt G T P t τs) = indProp (Ek t.val) := by
        by_cases h : Ek t.val
        · rw [indProp_pos (heq1.mpr h), indProp_pos h]
        · rw [indProp_neg (fun h' => h (heq1.mp h')), indProp_neg h]
      have h2 : indProp (goodEventAtNext G T P t τs) = indProp (Ek (t.val + 1)) := by
        by_cases h : Ek (t.val + 1)
        · rw [indProp_pos (heq2.mpr h), indProp_pos h]
        · rw [indProp_neg (fun h' => h (heq2.mp h')), indProp_neg h]
      rw [h1, h2]
    rw [Finset.sum_congr rfl fun t _ => hterm_eq t, hT, h0, hEnd_ind, indProp_not]
  have hmag : ∀ (τs : TrajSeq G T) (t : Fin T),
      |innerSA (fun x => koRHatAt G T hT1 adv t τs x - rStar x) (koLHatAt G T hT1 adv t τs)| ≤
      10 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 := by
    intro τs t
    set pre := seqPrefix (le_of_lt t.isLt) τs
    have hmem : koRHatAt G T hT1 adv t τs ∈ margPoly G T (confBox G T pre) := by
      have hm := koRHat_mem G T hT1 t (onlineHist adv t.val (le_of_lt t.isLt) pre)
      have hf : (fun i : Fin t.val => (onlineHist adv t.val (le_of_lt t.isLt) pre i).1) = pre :=
        funext fun i => onlineHist_fst adv t.val (le_of_lt t.isLt) pre i
      rwa [hf] at hm
    have hr_nn : ∀ x, 0 ≤ koRHatAt G T hT1 adv t τs x := fun x => ((margPoly_mem_bounds hmem).1 x).1
    have hm_abs : ∀ x, |koMAt G T hT1 adv t τs x| ≤ 1 := fun x => by
      rcases koRunState_m_mem_Icc G T hT1 t.val
        (onlineHist adv t.val (le_of_lt t.isLt) pre) x with ⟨h0, h1⟩
      unfold koMAt koStateAt
      rw [abs_le]; constructor <;> linarith
    have hdL_le : |koDeltaL G T hT1 adv t τs| ≤ (G.H : ℝ) := by
      rw [koDeltaL_eq_episodeLoss]; unfold episodeLoss
      calc
        _ ≤ ∑ _h : Fin G.H, (1 : ℝ) := le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun h _ => koDeltaLoss_abs_le_one hT1 adv t τs _)
        _ = (G.H : ℝ) := by simp
    exact lHat_global_magnitude hT2 hmem hr_nn hrStar_nn hrStar_sum hm_abs (τs t) hdL_le
  have hpath : ∀ τs : TrajSeq G T,
      (∑ t : Fin T, (indProp (goodEventAt G T P t τs) - indProp (goodEventAtNext G T P t τs)) *
        innerSA (fun x => koRHatAt G T hT1 adv t τs x - rStar x) (koLHatAt G T hT1 adv t τs)) ≤
      indProp (¬ goodEventAll G T P τs) *
        (10 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2) := by
    intro τs
    rw [← htele_ind τs, Finset.sum_mul]
    apply Finset.sum_le_sum; intro t _
    have hdiff_nn : 0 ≤ indProp (goodEventAt G T P t τs) - indProp (goodEventAtNext G T P t τs) :=
      sub_nonneg.mpr (indProp_mono (goodEventAtNext_imp_goodEventAt t τs))
    exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hmag τs t)) hdiff_nn
  calc
    _ ≤ ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          (indProp (¬ goodEventAll G T P τs) *
            (10 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2)) :=
      Finset.sum_le_sum fun τs _ => mul_le_mul_of_nonneg_left (hpath τs) (onlineProb_nonneg L P adv τs)
    _ = (∑ τs : TrajSeq G T, onlineProb L P adv τs * indProp (¬ goodEventAll G T P τs)) *
          (10 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro τs _; ring
    _ ≤ (1 / (T : ℝ) ^ 10) *
          (10 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (goodEvent_fail_prob hT2 hTS hTA L P adv) (by positivity)
    _ ≤ 1 := by
      have hT2r : (2 : ℝ) ≤ T := by exact_mod_cast hT2
      have hHT : (G.H : ℝ) ≤ T := by
        have : G.H ≤ T := le_trans (H_le_totalStates G) hTS
        exact_mod_cast this
      have hST : (totalStates G : ℝ) ≤ T := by exact_mod_cast hTS
      have hAT : (numActions G : ℝ) ≤ T := by exact_mod_cast hTA
      have hnum : 10 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * (T : ℝ) ^ 2 ≤
          10 * (T : ℝ) ^ 6 := by
        have hH2 : (G.H : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by nlinarith
        have hSA : (totalStates G : ℝ) * (numActions G : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
        have h1 : (G.H : ℝ) ^ 2 * ((totalStates G : ℝ) * (numActions G : ℝ)) ≤ (T : ℝ) ^ 4 := by
          have : (0 : ℝ) ≤ (T : ℝ) ^ 2 := sq_nonneg _
          nlinarith
        have h2 : ((G.H : ℝ) ^ 2 * ((totalStates G : ℝ) * (numActions G : ℝ))) * (T : ℝ) ^ 2 ≤
            (T : ℝ) ^ 4 * (T : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        linarith
      have h10T6 : 10 * (T : ℝ) ^ 6 ≤ (T : ℝ) ^ 10 := by
        have h16 : (16 : ℝ) ≤ (T : ℝ) ^ 4 := by
          have h4 : (4 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
          nlinarith
        have h10 : (10 : ℝ) ≤ (T : ℝ) ^ 4 := by linarith
        have hmul := mul_le_mul_of_nonneg_right h10 (by positivity : (0 : ℝ) ≤ (T : ℝ) ^ 6)
        linarith
      rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) ^ 10)]
      linarith

private lemma ko_term_II_bound {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (P : Kernel G) (adv : DetAdversary G T) (π : Policy G) :
    have hT1 : 1 ≤ T := by omega
    let L := koOMDLearner G T hT1
    let rStar := saOcc (smoothPolicy G T hT1 π) P
    (∑ τs : TrajSeq G T, onlineProb L P adv τs *
      ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
        innerSA (fun x => koRHatAt G T hT1 adv t τs x - rStar x) (koLHatAt G T hT1 adv t τs)) ≤
      2 + 240 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (Real.log T) ^ 2 +
      283 * Real.sqrt ((G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) *
        detV1 G T L P adv * Real.log T) +
      100 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * Real.sqrt (Real.log T) +
      40 * ((G.H : ℝ) * Real.sqrt (G.H : ℝ)) *
        Real.sqrt ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T) +
      (G.H : ℝ) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          ∑ s : FullState G,
            indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy L adv t τs)) s) *
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) := by
  intro hT1 L rStar
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hLpos : 0 < Real.log T := by linarith [hlog.1]
  have hHnn : (0 : ℝ) ≤ G.H := by positivity
  have hSnn : (0 : ℝ) ≤ totalStates G := by positivity
  have hAnn : (0 : ℝ) ≤ numActions G := by positivity
  have hV1nn : 0 ≤ detV1 G T L P adv := detV1_nonneg G T L P adv
  -- Split indProp (goodEventAt) = indProp (goodEventAtNext) + (indProp (goodEventAt) - indProp (goodEventAtNext))
  have hsplit :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          innerSA (fun x => koRHatAt G T hT1 adv t τs x - rStar x) (koLHatAt G T hT1 adv t τs)) =
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAtNext G T P t τs) *
          innerSA (fun x => koRHatAt G T hT1 adv t τs x - rStar x) (koLHatAt G T hT1 adv t τs)) +
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, (indProp (goodEventAt G T P t τs) - indProp (goodEventAtNext G T P t τs)) *
          innerSA (fun x => koRHatAt G T hT1 adv t τs x - rStar x) (koLHatAt G T hT1 adv t τs)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro τs _
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro t _; ring
  have hdiff_le_1 := ko_term_II_off_diff hT2 hTS hTA P adv π
  dsimp only at hdiff_le_1
  -- Part B: On goodEventAtNext, apply Lemma 9 pathwise + weighted Jensen + Lemma 3
  have hrStar_mem : ∀ (τs : TrajSeq G T) (k : ℕ) (hk : k ≤ T),
      goodEventPrefix G T P (min k (T - 1))
        (seqPrefix (le_trans (min_le_right _ _) (Nat.sub_le T 1)) τs) →
      rStar ∈ margPoly G T (koBoxAt G T k (seqPrefix hk τs)) := by
    intro τs k hk hE
    apply smoothPolicy_saOcc_mem_margPoly hT1 _ π
    by_cases hlt : k < T
    · rw [koBoxAt_lt G T hlt]
      have hE' : goodEventPrefix G T P k (seqPrefix hk τs) :=
        (stage7_gep_cast _ hk (by omega)).mp hE
      exact (goodEvent_inBox_confBox hT2 hE').1
    · have hkT : k = T := by omega
      subst k
      rw [koBoxAt_eq_T G T hT1]
      have hE' : goodEventPrefix G T P (T - 1) (seqPrefix (Nat.sub_le T 1) τs) :=
        (stage7_gep_cast _ (Nat.sub_le T 1) (min_eq_right (Nat.sub_le T 1))).mp hE
      exact (goodEvent_inBox_confBox hT2 hE').1
  have hsqrt_jensen :
      200 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) *
          koGT G T hT1 adv τs * Real.log T)) ≤
      283 * Real.sqrt ((G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) *
        detV1 G T L P adv * Real.log T) +
      100 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * Real.sqrt (Real.log T) := by
    have hj := weighted_sum_sqrt_le Finset.univ
      (fun τs : TrajSeq G T => onlineProb L P adv τs)
      (fun τs : TrajSeq G T => (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) *
        koGT G T hT1 adv τs * Real.log T)
      (fun τs _ => onlineProb_nonneg L P adv τs)
      (sum_onlineProb_eq_one L P adv)
      (fun τs _ => mul_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun t _ => sq_nonneg _)) (le_of_lt hLpos))
    have hinside :
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) *
            koGT G T hT1 adv τs * Real.log T)) ≤
        (1 / 4) * ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ)) ^ 2 * Real.log T +
        2 * ((G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) *
          detV1 G T L P adv * Real.log T) := by
      have hpull :
          (∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) *
              koGT G T hT1 adv τs * Real.log T)) =
          ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * Real.log T) *
          (∑ τs : TrajSeq G T, onlineProb L P adv τs * koGT G T hT1 adv τs) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τs _; ring
      rw [hpull]
      have hmul := mul_le_mul_of_nonneg_left (expected_koGT_le hT1 P adv)
        (by positivity : 0 ≤ (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * Real.log T)
      linarith
    have h200_2 : 200 * Real.sqrt 2 ≤ 283 := by
      have : Real.sqrt 2 ≤ 283 / 200 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
      linarith
    have hsq_a :
        200 * Real.sqrt ((1 / 4) * ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ)) ^ 2 * Real.log T) =
        100 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * Real.sqrt (Real.log T) := by
      have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), h14, Real.sqrt_sq (by positivity)]
      ring
    have hsq_b :
        200 * Real.sqrt (2 * ((G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) *
          detV1 G T L P adv * Real.log T)) ≤
        283 * Real.sqrt ((G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) *
          detV1 G T L P adv * Real.log T) := by
      rw [Real.sqrt_mul (by norm_num), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h200_2 (Real.sqrt_nonneg _)
    calc
      _ ≤ 200 * Real.sqrt ((1 / 4) * ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ)) ^ 2 * Real.log T +
            2 * ((G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) * detV1 G T L P adv * Real.log T)) :=
        mul_le_mul_of_nonneg_left (le_trans hj (Real.sqrt_le_sqrt hinside)) (by norm_num)
      _ ≤ 200 * (Real.sqrt ((1 / 4) * ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ)) ^ 2 * Real.log T) +
            Real.sqrt (2 * ((G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) *
              detV1 G T L P adv * Real.log T))) :=
        mul_le_mul_of_nonneg_left (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)) (by norm_num)
      _ ≤ _ := by linarith
  have hnext_le :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAtNext G T P t τs) *
          innerSA (fun x => koRHatAt G T hT1 adv t τs x - rStar x) (koLHatAt G T hT1 adv t τs)) ≤
      1 + 240 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (Real.log T) ^ 2 +
      283 * Real.sqrt ((G.H : ℝ) ^ 2 * (totalStates G : ℝ) * (numActions G : ℝ) *
        detV1 G T L P adv * Real.log T) +
      100 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * Real.sqrt (Real.log T) +
      40 * ((G.H : ℝ) * Real.sqrt (G.H : ℝ)) *
        Real.sqrt ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T) +
      (G.H : ℝ) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          ∑ s : FullState G,
            indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy L adv t τs)) s) *
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) := by
    have hbad_mono : ∀ τs : TrajSeq G T,
        (∑ t : Fin T, indProp (goodEventAtNext G T P t τs) *
          ∑ s : FullState G,
            indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy L adv t τs)) s) *
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) ≤
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          ∑ s : FullState G,
            indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy L adv t τs)) s) *
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s := by
      intro τs
      apply Finset.sum_le_sum; intro t _
      apply mul_le_mul_of_nonneg_right (indProp_mono (goodEventAtNext_imp_goodEventAt t τs))
      exact Finset.sum_nonneg fun s _ => mul_nonneg (indProp_nonneg _)
        (le_trans (lBound_nonneg (confBox_nonempty G T _) _ s)
          (lBound_le_uBound (confBox_nonempty G T _) _ s))
    calc
      _ ≤ ∑ τs : TrajSeq G T, onlineProb L P adv τs *
            (240 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (Real.log T) ^ 2 +
             200 * Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) *
               koGT G T hT1 adv τs * Real.log T) +
             40 * ((G.H : ℝ) * Real.sqrt (G.H : ℝ)) *
               Real.sqrt ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T) +
             (G.H : ℝ) * (∑ t : Fin T, indProp (goodEventAt G T P t τs) *
               ∑ s : FullState G,
                 indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                   (policyVec (onlinePolicy L adv t τs)) s) *
                 uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) + 1) := by
        apply Finset.sum_le_sum; intro τs _
        apply mul_le_mul_of_nonneg_left _ (onlineProb_nonneg L P adv τs)
        have h9 := omd_multi_epoch_bound hT2 hTS hTA P adv τs rStar (hrStar_mem τs)
        have hbm := mul_le_mul_of_nonneg_left (hbad_mono τs) hHnn
        linarith
      _ = 240 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (Real.log T) ^ 2 +
          200 * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
            Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) *
              koGT G T hT1 adv τs * Real.log T)) +
          40 * ((G.H : ℝ) * Real.sqrt (G.H : ℝ)) *
            Real.sqrt ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T) +
          (G.H : ℝ) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
              ∑ s : FullState G,
                indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
                uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) + 1 := by
        have h1 : ∀ τs : TrajSeq G T,
            onlineProb L P adv τs *
              (240 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (Real.log T) ^ 2 +
               200 * Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) *
                 koGT G T hT1 adv τs * Real.log T) +
               40 * ((G.H : ℝ) * Real.sqrt (G.H : ℝ)) *
                 Real.sqrt ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T) +
               (G.H : ℝ) * (∑ t : Fin T, indProp (goodEventAt G T P t τs) *
                 ∑ s : FullState G,
                   indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                     (policyVec (onlinePolicy L adv t τs)) s) *
                   uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) + 1) =
            onlineProb L P adv τs * (240 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (Real.log T) ^ 2) +
            200 * (onlineProb L P adv τs * Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) *
              koGT G T hT1 adv τs * Real.log T)) +
            onlineProb L P adv τs * (40 * ((G.H : ℝ) * Real.sqrt (G.H : ℝ)) *
              Real.sqrt ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T)) +
            (G.H : ℝ) * (onlineProb L P adv τs * ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
              ∑ s : FullState G,
                indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
                  (policyVec (onlinePolicy L adv t τs)) s) *
                uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) +
            onlineProb L P adv τs := fun τs => by ring
        rw [Finset.sum_congr rfl fun τs _ => h1 τs, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            ← Finset.sum_mul, ← Finset.mul_sum, sum_onlineProb_eq_one, one_mul, one_mul]
      _ ≤ _ := by linarith
  linarith

-- Purely algebraic consolidation of Step 6 constants for Theorem 1
private lemma sharp_constants_consolidate
    {H S A logT V1 Q : ℝ}
    (hH1 : 1 ≤ H) (hS1 : 1 ≤ S) (hA1 : 1 ≤ A) (hL_half : (1 / 2 : ℝ) < logT)
    (hV1_nn : 0 ≤ V1) :
    H ^ 2 + 1 +
    (24 * logT * Real.sqrt (S ^ 2 * A * Q) +
      34 * logT * Real.sqrt (H * S ^ 2 * A * V1) +
      12 * Real.sqrt H * (S * Real.sqrt S) * A * logT +
      5685 * H * S ^ 2 * A * logT ^ 2) +
    (2 + 240 * H * S * A * logT ^ 2 +
      283 * Real.sqrt (H ^ 2 * S * A * V1 * logT) +
      100 * H * S * A * Real.sqrt logT +
      40 * (H * Real.sqrt H) * Real.sqrt (S * A * logT)) +
    (373 * (logT * Real.sqrt logT) * Real.sqrt (H ^ 3 * S ^ 2 * A * V1) +
      132 * (H * Real.sqrt H) * (S * Real.sqrt S) * A * (logT * Real.sqrt logT) +
      1560 * H ^ 2 * S ^ 2 * A * logT ^ 2 +
      9420 * H * S ^ 3 * A * logT ^ 2) +
    (3 * H + 276480 * H ^ 2 * S ^ 2 * A * logT ^ 3 +
      12480 * H ^ 2 * S ^ 2 * A * logT ^ 2 +
      75360 * H * S ^ 3 * A * logT ^ 2) ≤
    1000 * logT ^ (3 / 2 : ℝ) * Real.sqrt (H ^ 3 * S ^ 2 * A * V1) +
    24 * logT * Real.sqrt (S ^ 2 * A * Q) +
    320000 * logT ^ 3 * H ^ 2 * S ^ 2 * A +
    85000 * logT ^ 2 * H * S ^ 3 * A := by
  have hLpos : 0 < logT := by linarith
  have h1_le_2L : (1 : ℝ) ≤ 2 * logT := by linarith
  have hL2 : logT ≤ 2 * logT ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1_le_2L (le_of_lt hLpos); linarith
  have hL3 : logT ^ 2 ≤ 2 * logT ^ 3 := by
    have := mul_le_mul_of_nonneg_right h1_le_2L (sq_nonneg logT); linarith
  have hsqrtL_le_2L : Real.sqrt logT ≤ 2 * logT := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (2 * logT) ^ 2 = 4 * logT ^ 2 := by ring
    linarith
  have hsqrtL_le_8L3 : Real.sqrt logT ≤ 8 * logT ^ 3 := by linarith
  have hL_le_4L3 : logT ≤ 4 * logT ^ 3 := by linarith
  have hL2_le_2L3 : logT ^ 2 ≤ 2 * logT ^ 3 := hL3
  have hL32_le_4L3 : logT * Real.sqrt logT ≤ 4 * logT ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hsqrtL_le_2L (le_of_lt hLpos)
    linarith
  have h1_le_8L3 : (1 : ℝ) ≤ 8 * logT ^ 3 := by linarith
  have hH_le_H2 : H ≤ H ^ 2 := by
    have := mul_le_mul_of_nonneg_left hH1 (by linarith : 0 ≤ H); linarith
  have hH2_le_H3 : H ^ 2 ≤ H ^ 3 := by
    have := mul_le_mul_of_nonneg_left hH1 (sq_nonneg H); linarith
  have hS_le_S2 : S ≤ S ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS1 (by linarith : 0 ≤ S); linarith
  have hA_le_A2 : A ≤ A ^ 2 := by
    have := mul_le_mul_of_nonneg_left hA1 (by linarith : 0 ≤ A); linarith
  have hsqrtH_le_H : Real.sqrt H ≤ H := by
    rw [Real.sqrt_le_left (by positivity)]; exact hH_le_H2
  have hsqrtS_le_S : Real.sqrt S ≤ S := by
    rw [Real.sqrt_le_left (by positivity)]; exact hS_le_S2
  have hsqrtA_le_A : Real.sqrt A ≤ A := by
    rw [Real.sqrt_le_left (by positivity)]; exact hA_le_A2
  have hHsH_le_H2 : H * Real.sqrt H ≤ H ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsqrtH_le_H (by linarith : 0 ≤ H); linarith
  have hSsS_le_S2 : S * Real.sqrt S ≤ S ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsqrtS_le_S (by linarith : 0 ≤ S); linarith
  have hHS2A_nn : 0 ≤ H ^ 2 * S ^ 2 * A := by positivity
  have hV1_1 :
      34 * logT * Real.sqrt (H * S ^ 2 * A * V1) ≤
      49 * (logT * Real.sqrt logT) * Real.sqrt (H ^ 3 * S ^ 2 * A * V1) := by
    have hH_le : H * S ^ 2 * A * V1 ≤ H ^ 3 * S ^ 2 * A * V1 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans hH_le_H2 hH2_le_H3) (sq_nonneg S))
          (by positivity)) hV1_nn
    have h1_le_s2L : (1 : ℝ) ≤ Real.sqrt 2 * Real.sqrt logT := by
      rw [← Real.sqrt_mul (by norm_num), Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    have h34_s2 : 34 * Real.sqrt 2 ≤ 49 := by
      have : Real.sqrt 2 ≤ 49 / 34 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
      linarith
    calc
      34 * logT * Real.sqrt (H * S ^ 2 * A * V1)
          ≤ 34 * logT * (Real.sqrt 2 * Real.sqrt logT) * Real.sqrt (H ^ 3 * S ^ 2 * A * V1) := by
        have ha : 34 * logT ≤ 34 * logT * (Real.sqrt 2 * Real.sqrt logT) := by
          have := mul_le_mul_of_nonneg_left h1_le_s2L (by positivity : 0 ≤ 34 * logT)
          linarith
        exact mul_le_mul ha (Real.sqrt_le_sqrt hH_le) (Real.sqrt_nonneg _) (by positivity)
      _ = (34 * Real.sqrt 2) * ((logT * Real.sqrt logT) * Real.sqrt (H ^ 3 * S ^ 2 * A * V1)) := by ring
      _ ≤ 49 * ((logT * Real.sqrt logT) * Real.sqrt (H ^ 3 * S ^ 2 * A * V1)) :=
        mul_le_mul_of_nonneg_right h34_s2 (by positivity)
      _ = _ := by ring
  have hV1_2 :
      283 * Real.sqrt (H ^ 2 * S * A * V1 * logT) ≤
      566 * (logT * Real.sqrt logT) * Real.sqrt (H ^ 3 * S ^ 2 * A * V1) := by
    have hrew : Real.sqrt (H ^ 2 * S * A * V1 * logT) =
        Real.sqrt logT * Real.sqrt (H ^ 2 * S * A * V1) := by
      rw [mul_comm, Real.sqrt_mul (le_of_lt hLpos)]
    have hHS_le : H ^ 2 * S * A * V1 ≤ H ^ 3 * S ^ 2 * A * V1 := by
      have h3 : H ^ 2 * S ≤ H ^ 3 * S ^ 2 := mul_le_mul hH2_le_H3 hS_le_S2 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) hV1_nn
    rw [hrew]
    calc
      283 * (Real.sqrt logT * Real.sqrt (H ^ 2 * S * A * V1))
          ≤ 283 * ((2 * logT) * Real.sqrt logT * Real.sqrt (H ^ 3 * S ^ 2 * A * V1)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have ha : Real.sqrt logT ≤ (2 * logT) * Real.sqrt logT := by
          have := mul_le_mul_of_nonneg_right h1_le_2L (Real.sqrt_nonneg logT); linarith
        exact mul_le_mul ha (Real.sqrt_le_sqrt hHS_le) (Real.sqrt_nonneg _) (by positivity)
      _ = 566 * (logT * Real.sqrt logT) * Real.sqrt (H ^ 3 * S ^ 2 * A * V1) := by ring
  have hlo_1 : 12 * Real.sqrt H * (S * Real.sqrt S) * A * logT ≤ 48 * logT ^ 3 * H ^ 2 * S ^ 2 * A := by
    have h1 : Real.sqrt H * (S * Real.sqrt S) ≤ H ^ 2 * S ^ 2 :=
      mul_le_mul (le_trans hsqrtH_le_H hH_le_H2) hSsS_le_S2 (by positivity) (by positivity)
    have h2 : Real.sqrt H * (S * Real.sqrt S) * A * logT ≤ H ^ 2 * S ^ 2 * A * (4 * logT ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hL_le_4L3 (by positivity) (by positivity)
    linarith
  have hlo_2 : 5685 * H * S ^ 2 * A * logT ^ 2 ≤ 11370 * logT ^ 3 * H ^ 2 * S ^ 2 * A := by
    have h1 : H * S ^ 2 * A ≤ H ^ 2 * S ^ 2 * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH_le_H2 (sq_nonneg S)) (by positivity)
    have h2 := mul_le_mul h1 hL2_le_2L3 (by positivity) (by positivity)
    linarith
  have hHSA_le : H * S * A ≤ H ^ 2 * S ^ 2 * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul hH_le_H2 hS_le_S2 (by positivity) (by positivity)) (by positivity)
  have hlo_3 : 240 * H * S * A * logT ^ 2 ≤ 480 * logT ^ 3 * H ^ 2 * S ^ 2 * A := by
    have h2 := mul_le_mul hHSA_le hL2_le_2L3 (by positivity) (by positivity)
    linarith
  have hlo_4 : 100 * H * S * A * Real.sqrt logT ≤ 800 * logT ^ 3 * H ^ 2 * S ^ 2 * A := by
    have h2 := mul_le_mul hHSA_le hsqrtL_le_8L3 (by positivity) (by positivity)
    linarith
  have hlo_5 : 40 * (H * Real.sqrt H) * Real.sqrt (S * A * logT) ≤ 320 * logT ^ 3 * H ^ 2 * S ^ 2 * A := by
    have hrew : Real.sqrt (S * A * logT) = Real.sqrt S * Real.sqrt A * Real.sqrt logT := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [hrew]
    have h1 : (H * Real.sqrt H) * (Real.sqrt S * Real.sqrt A) ≤ H ^ 2 * (S ^ 2 * A) :=
      mul_le_mul hHsH_le_H2 (mul_le_mul (le_trans hsqrtS_le_S hS_le_S2) hsqrtA_le_A (by positivity) (by positivity))
        (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hsqrtL_le_8L3 (by positivity) (by positivity)
    linarith
  have hlo_6 : 132 * (H * Real.sqrt H) * (S * Real.sqrt S) * A * (logT * Real.sqrt logT) ≤
      528 * logT ^ 3 * H ^ 2 * S ^ 2 * A := by
    have h1 : (H * Real.sqrt H) * (S * Real.sqrt S) * A ≤ H ^ 2 * S ^ 2 * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul hHsH_le_H2 hSsS_le_S2 (by positivity) (by positivity)) (by positivity)
    have h2 := mul_le_mul h1 hL32_le_4L3 (by positivity) (by positivity)
    linarith
  have hlo_7 : (1560 + 12480) * H ^ 2 * S ^ 2 * A * logT ^ 2 ≤ 28080 * logT ^ 3 * H ^ 2 * S ^ 2 * A := by
    have := mul_le_mul_of_nonneg_left hL2_le_2L3 hHS2A_nn
    linarith
  have hlo_8 : H ^ 2 + 3 * H + 3 ≤ 56 * logT ^ 3 * H ^ 2 * S ^ 2 * A := by
    have hSA1 : (1 : ℝ) ≤ S ^ 2 * A := by
      have h1 : (1 : ℝ) ≤ S ^ 2 := le_trans hS1 hS_le_S2
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ S ^ 2 * A := mul_le_mul h1 hA1 (by norm_num) (sq_nonneg S)
    have h1 : H ^ 2 + 3 * H + 3 ≤ 7 * H ^ 2 := by linarith
    have h2 : H ^ 2 ≤ H ^ 2 * (S ^ 2 * A) := le_mul_of_one_le_right (sq_nonneg H) hSA1
    have h3 := mul_le_mul_of_nonneg_right h1_le_8L3 hHS2A_nn
    linarith
  rw [rpow_three_halves (le_of_lt hLpos)]
  have hV1_term_nn : 0 ≤ (logT * Real.sqrt logT) * Real.sqrt (H ^ 3 * S ^ 2 * A * V1) := by positivity
  have hmain_nn : 0 ≤ logT ^ 3 * H ^ 2 * S ^ 2 * A := by positivity
  have hS3_nn : 0 ≤ logT ^ 2 * H * S ^ 3 * A := by positivity
  linarith

-- ============================================================================
-- Theorem 1: Main Regret Bound for Every Deterministic Adaptive Adversary
-- ============================================================================

theorem main_regret_det_sharp {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (P : Kernel G) (adv : DetAdversary G T) (π : Policy G) :
    have hT1 : 1 ≤ T := by omega
    let L := koOMDLearner G T hT1
    detRegret G T L P adv π ≤
      1000 * (Real.log T) ^ (3 / 2 : ℝ) *
        Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detV1 G T L P adv) +
      24 * Real.log T *
        Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detQ G T L P adv) +
      320000 * (Real.log T) ^ 3 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) +
      85000 * (Real.log T) ^ 2 * (G.H : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) := by
  intro hT1 L
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hL_half : (1 / 2 : ℝ) < Real.log T := hlog.1
  have hLpos : 0 < Real.log T := by linarith
  have hH1 : (1 : ℝ) ≤ G.H := by exact_mod_cast G.hH
  have hS1 : (1 : ℝ) ≤ totalStates G := by exact_mod_cast one_le_totalStates G
  have hA1 : (1 : ℝ) ≤ numActions G := by exact_mod_cast one_le_numActions G
  have hV1_nn : 0 ≤ detV1 G T L P adv := detV1_nonneg G T L P adv
  let π' := smoothPolicy G T hT1 π
  let rStar := saOcc π' P
  -- Step 1: Comparator smoothing
  have hstep1 :
      detRegret G T L P adv π ≤
      (G.H : ℝ) ^ 2 +
      ∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x)
          (onlineLoss adv t τs) := by
    unfold detRegret
    have hpath : ∀ τs : TrajSeq G T,
        (∑ t : Fin T, (valS0 (onlinePolicy L adv t τs) P (onlineLoss adv t τs) -
          valS0 π P (onlineLoss adv t τs))) ≤
        (G.H : ℝ) ^ 2 +
        ∑ t : Fin T, innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x)
          (onlineLoss adv t τs) := by
      intro τs
      have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
      have hH2 : (G.H : ℝ) ^ 2 = ∑ _t : Fin T, ((G.H : ℝ) ^ 2 / (T : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hTpos]
      rw [hH2, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro t _
      have hsm := smoothPolicy_val_diff hT1 P π (onlineLoss_mem_Icc adv t τs)
      have hval_eq :
          valS0 (onlinePolicy L adv t τs) P (onlineLoss adv t τs) -
            valS0 π' P (onlineLoss adv t τs) =
          innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x) (onlineLoss adv t τs) := by
        rw [valS0_eq_innerSA, valS0_eq_innerSA]
        unfold innerSA rStar
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      linarith
    calc
      _ ≤ ∑ τs : TrajSeq G T, onlineProb L P adv τs *
            ((G.H : ℝ) ^ 2 + ∑ t : Fin T, innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x)
              (onlineLoss adv t τs)) :=
        Finset.sum_le_sum fun τs _ => mul_le_mul_of_nonneg_left (hpath τs) (onlineProb_nonneg L P adv τs)
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_onlineProb_eq_one, one_mul]
  -- Step 2a: Off-event ¬ E_t contributes at most 1
  have hoff_event :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (¬ goodEventAt G T P t τs) *
          innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x) (onlineLoss adv t τs)) ≤ 1 := by
    have hinner_le : ∀ (τs : TrajSeq G T) (t : Fin T),
        innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x) (onlineLoss adv t τs) ≤
        (G.H : ℝ) := by
      intro τs t
      have hval_eq :
          innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x) (onlineLoss adv t τs) =
          valS0 (onlinePolicy L adv t τs) P (onlineLoss adv t τs) - valS0 π' P (onlineLoss adv t τs) := by
        rw [valS0_eq_innerSA, valS0_eq_innerSA]
        unfold innerSA rStar
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [hval_eq]
      have hℓ_abs : ∀ x, |onlineLoss adv t τs x| ≤ 1 := fun x =>
        abs_le.mpr ⟨by linarith [(onlineLoss_mem_Icc adv t τs x).1], (onlineLoss_mem_Icc adv t τs x).2⟩
      have h1 := (abs_le.mp (abs_valAt_le_H (onlinePolicy L adv t τs) P hℓ_abs 0 G.hH G.s0)).2
      have h2 := valAt_nonneg π' P (fun x => (onlineLoss_mem_Icc adv t τs x).1) 0 G.hH G.s0
      dsimp only [valS0]; linarith
    calc
      _ ≤ ∑ τs : TrajSeq G T, onlineProb L P adv τs *
            (indProp (¬ goodEventAll G T P τs) * ((T : ℝ) * (G.H : ℝ))) := by
        apply Finset.sum_le_sum; intro τs _
        apply mul_le_mul_of_nonneg_left _ (onlineProb_nonneg L P adv τs)
        calc
          _ ≤ ∑ _t : Fin T, indProp (¬ goodEventAll G T P τs) * (G.H : ℝ) := by
            apply Finset.sum_le_sum; intro t _
            exact le_trans
              (mul_le_mul_of_nonneg_left (hinner_le τs t) (indProp_nonneg _))
              (mul_le_mul_of_nonneg_right
                (indProp_mono (fun hnot hAll => hnot (goodEventAll_imp_goodEventAt t τs hAll)))
                (by positivity))
          _ = indProp (¬ goodEventAll G T P τs) * ((T : ℝ) * (G.H : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = (∑ τs : TrajSeq G T, onlineProb L P adv τs * indProp (¬ goodEventAll G T P τs)) *
            ((T : ℝ) * (G.H : ℝ)) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro τs _; ring
      _ ≤ (1 / (T : ℝ) ^ 10) * ((T : ℝ) * (G.H : ℝ)) :=
        mul_le_mul_of_nonneg_right (goodEvent_fail_prob hT2 hTS hTA L P adv) (by positivity)
      _ ≤ 1 := by
        have hT2r : (2 : ℝ) ≤ T := by exact_mod_cast hT2
        have hHT : (G.H : ℝ) ≤ T := by
          have : G.H ≤ T := le_trans (H_le_totalStates G) hTS
          exact_mod_cast this
        rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) ^ 10)]
        have h1 : (T : ℝ) * (G.H : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
        have h2 : (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 10 := by
          have : (1 : ℝ) ≤ (T : ℝ) ^ 8 := one_le_pow₀ (by linarith)
          nlinarith [sq_nonneg (T : ℝ)]
        linarith
  -- Step 2b: On E_t, decompose into Terms (I) + (II) + (III) via PDL + Lemma 8(1)
  have hon_event :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x) (onlineLoss adv t τs)) ≤
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - koRHatAt G T hT1 adv t τs x)
            (koMAt G T hT1 adv t τs)) +
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          innerSA (fun x => koRHatAt G T hT1 adv t τs x - rStar x) (koLHatAt G T hT1 adv t τs)) +
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          (-innerSA (koRHatAt G T hT1 adv t τs) (koGHatAt G T hT1 adv t τs))) := by
    -- Suffices to show E[1{E_t} ⟨r_t - rStar, δ_t⟩] ≤ E[1{E_t} (⟨rHat_t - rStar, g_t⟩ - ⟨rHat_t, g_t⟩)]
    have hdelta_opt : ∀ t : Fin T,
        (∑ τs : TrajSeq G T, onlineProb L P adv τs * indProp (goodEventAt G T P t τs) *
          innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x)
            (koDeltaLoss G T hT1 adv t τs)) ≤
        ∑ τs : TrajSeq G T, onlineProb L P adv τs * indProp (goodEventAt G T P t τs) *
          (-innerSA rStar (koGHatAt G T hT1 adv t τs)) := by
      intro t
      -- Express RHS via online_tower_episode as conditional expectation of -⟨rStar, g_t⟩
      let δPre : TrajSeq G t.val → Loss G := fun pre x =>
        adv.loss t (onlineHist adv t.val (le_of_lt t.isLt) pre) x -
        (koRunState G T hT1 t.val (onlineHist adv t.val (le_of_lt t.isLt) pre)).m x
      let gPre : TrajSeq G t.val → Traj G → SA G → ℝ := fun pre τ =>
        let pt := L t (onlineHist adv t.val (le_of_lt t.isLt) pre)
        signSplitEst G T (confBox G T pre) (policyVec pt) τ (episodeLoss τ (δPre pre))
      have hR_tower :
          (∑ τs : TrajSeq G T, onlineProb L P adv τs * indProp (goodEventAt G T P t τs) *
            (-innerSA rStar (koGHatAt G T hT1 adv t τs))) =
          ∑ τs : TrajSeq G T, onlineProb L P adv τs * indProp (goodEventAt G T P t τs) *
            (∑ τ : Traj G, trajProb (onlinePolicy L adv t τs) P τ *
              (-innerSA rStar (gPre (seqPrefix (le_of_lt t.isLt) τs) τ))) := by
        have ht := online_tower_episode L P adv t
          (fun pre => indProp (goodEventPrefix G T P t.val pre))
          (fun pre τ => -innerSA rStar (gPre pre τ))
        trans (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          indProp (goodEventAt G T P t τs) * (-innerSA rStar (gPre (seqPrefix (le_of_lt t.isLt) τs) (τs t))))
        · apply Finset.sum_congr rfl; intro τs _
          congr 2; unfold koGHatAt; dsimp only [gPre]
          rw [koDeltaL_eq_episodeLoss]; rfl
        · exact ht
      rw [hR_tower]
      apply Finset.sum_le_sum; intro τs _
      set pre := seqPrefix (le_of_lt t.isLt) τs
      set pt := onlinePolicy L adv t τs
      by_cases hE : goodEventAt G T P t τs
      · rw [indProp_pos hE, mul_one]
        apply mul_le_mul_of_nonneg_left _ (onlineProb_nonneg L P adv τs)
        -- PDL: ⟨r_t - rStar, δ_t⟩ = -(valS0 π' δ_t - valS0 pt δ_t) = -⟨rStar, advAt pt P δ_t⟩
        have hpdl :
            innerSA (fun x => saOcc pt P x - rStar x) (koDeltaLoss G T hT1 adv t τs) =
            -innerSA rStar (advAt pt P (koDeltaLoss G T hT1 adv t τs)) := by
          have h1 : innerSA (fun x => saOcc pt P x - rStar x) (koDeltaLoss G T hT1 adv t τs) =
              -(valS0 π' P (koDeltaLoss G T hT1 adv t τs) - valS0 pt P (koDeltaLoss G T hT1 adv t τs)) := by
            rw [valS0_eq_innerSA, valS0_eq_innerSA]
            unfold innerSA rStar
            rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro x _; ring
          rw [h1, perf_diff_lemma π' pt P (koDeltaLoss G T hT1 adv t τs)]
        rw [hpdl]
        -- Swap ∑ τ inside -innerSA rStar and apply Lemma 8(1) coordinatewise
        have hswap :
            (∑ τ : Traj G, trajProb pt P τ * (-innerSA rStar (gPre pre τ))) =
            -∑ x : SA G, rStar x * (∑ τ : Traj G, trajProb pt P τ * gPre pre τ x) := by
          unfold innerSA
          rw [← Finset.sum_neg_distrib]
          have h1 : ∀ τ : Traj G,
              trajProb pt P τ * (-(∑ x : SA G, rStar x * gPre pre τ x)) =
              ∑ x : SA G, -(rStar x * (trajProb pt P τ * gPre pre τ x)) := by
            intro τ; rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro x _; ring
          rw [Finset.sum_congr rfl fun τ _ => h1 τ, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        rw [hswap]
        unfold innerSA
        apply neg_le_neg
        apply Finset.sum_le_sum; intro x _
        apply mul_le_mul_of_nonneg_left _ (saOcc_nonneg π' P x)
        have hmem : koRHatAt G T hT1 adv t τs ∈ margPoly G T (confBox G T pre) := by
          have hm := koRHat_mem G T hT1 t (onlineHist adv t.val (le_of_lt t.isLt) pre)
          have hf : (fun i : Fin t.val => (onlineHist adv t.val (le_of_lt t.isLt) pre i).1) = pre :=
            funext fun i => onlineHist_fst adv t.val (le_of_lt t.isLt) pre i
          rwa [hf] at hm
        have hr_nn : ∀ y, 0 ≤ koRHatAt G T hT1 adv t τs y := fun y => ((margPoly_mem_bounds hmem).1 y).1
        have hopt := signSplitEst_optimism hT1 P (goodEvent_inBox_confBox hT2 hE).1 hmem hr_nn
          (koDeltaLoss_abs_le_one hT1 adv t τs) x
        exact hopt
      · rw [indProp_neg hE, mul_zero, zero_mul, zero_mul]
    -- Combine hdelta_opt with algebraic identity on m_t + δ_t = ℓ_t and m_t + g_t = lHat_t
    have hsum_delta :
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
            innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x)
              (koDeltaLoss G T hT1 adv t τs)) ≤
        ∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
            (-innerSA rStar (koGHatAt G T hT1 adv t τs)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro t _
      have hL : (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          (indProp (goodEventAt G T P t τs) *
            innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x)
              (koDeltaLoss G T hT1 adv t τs))) =
          ∑ τs : TrajSeq G T, onlineProb L P adv τs * indProp (goodEventAt G T P t τs) *
            innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x)
              (koDeltaLoss G T hT1 adv t τs) :=
        Finset.sum_congr rfl fun τs _ => (mul_assoc _ _ _).symm
      have hR : (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          (indProp (goodEventAt G T P t τs) *
            (-innerSA rStar (koGHatAt G T hT1 adv t τs)))) =
          ∑ τs : TrajSeq G T, onlineProb L P adv τs * indProp (goodEventAt G T P t τs) *
            (-innerSA rStar (koGHatAt G T hT1 adv t τs)) :=
        Finset.sum_congr rfl fun τs _ => (mul_assoc _ _ _).symm
      rw [hL, hR]
      exact hdelta_opt t
    have hid : ∀ (τs : TrajSeq G T) (t : Fin T),
        innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x) (onlineLoss adv t τs) -
        innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x) (koDeltaLoss G T hT1 adv t τs) =
        innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - koRHatAt G T hT1 adv t τs x)
          (koMAt G T hT1 adv t τs) +
        innerSA (fun x => koRHatAt G T hT1 adv t τs x - rStar x) (koLHatAt G T hT1 adv t τs) +
        (-innerSA (koRHatAt G T hT1 adv t τs) (koGHatAt G T hT1 adv t τs)) -
        (-innerSA rStar (koGHatAt G T hT1 adv t τs)) := by
      intro τs t
      unfold innerSA koDeltaLoss koLHatAt
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _; ring
    have hdiff_eq :
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
            innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x) (onlineLoss adv t τs)) -
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
            innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x) (koDeltaLoss G T hT1 adv t τs)) =
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
            innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - koRHatAt G T hT1 adv t τs x)
              (koMAt G T hT1 adv t τs)) +
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
            innerSA (fun x => koRHatAt G T hT1 adv t τs x - rStar x) (koLHatAt G T hT1 adv t τs)) +
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
            (-innerSA (koRHatAt G T hT1 adv t τs) (koGHatAt G T hT1 adv t τs))) -
        (∑ τs : TrajSeq G T, onlineProb L P adv τs *
          ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
            (-innerSA rStar (koGHatAt G T hT1 adv t τs))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro τs _
      rw [← mul_add, ← mul_add, ← mul_sub, ← mul_sub,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1; apply Finset.sum_congr rfl; intro t _
      rw [← mul_add, ← mul_add, ← mul_sub, ← mul_sub, hid τs t]
    linarith
  -- Step 2c: Combine Step 1 + off_event + on_event
  have hsplit_E :
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x)
          (onlineLoss adv t τs)) =
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x) (onlineLoss adv t τs)) +
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (¬ goodEventAt G T P t τs) *
          innerSA (fun x => saOcc (onlinePolicy L adv t τs) P x - rStar x) (onlineLoss adv t τs)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro τs _
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro t _
    rw [indProp_not]; ring
  -- Steps 3, 4, 5, 6: Assemble Terms (I), (II), (III) + 3 H * Lemma 6(4)
  have hI := transition_error_on_mt hT2 hTS hTA P adv
  have hII := ko_term_II_bound hT2 hTS hTA P adv π
  have hIII := ko_term_III_bound hT2 hTS hTA P adv
  have hbad := bad_state_occ_bound hT2 hTS hTA L P adv
  have h3bad :
      3 * (G.H : ℝ) * (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          ∑ s : FullState G,
            indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy L adv t τs)) s) *
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) ≤
      3 * (G.H : ℝ) +
      276480 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3 +
      12480 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 +
      75360 * (G.H : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) * (Real.log T) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hbad (by positivity : 0 ≤ 3 * (G.H : ℝ))
    linarith
  -- Step 6: Consolidate all terms into exact sharp constants
  have hcon := sharp_constants_consolidate hH1 hS1 hA1 hL_half hV1_nn (Q := detQ G T L P adv)
  dsimp only at hI hII hIII hbad
  linarith

-- ============================================================================
-- Theorem 2: Randomized Adaptive Adversary on Any Probability Space (Ω, μ)
-- ============================================================================

-- 10-line Jensen inequality for Real.sqrt on any probability measure
lemma integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : MeasureTheory.Integrable f μ) :
    (∫ ω, Real.sqrt (f ω) ∂μ) ≤ Real.sqrt (∫ ω, f ω ∂μ) := by
  have hsqrt_int : MeasureTheory.Integrable (fun ω => Real.sqrt (f ω)) μ := by
    refine MeasureTheory.Integrable.mono' (hf_int.add (MeasureTheory.integrable_const (1 : ℝ)))
      (Real.continuous_sqrt.measurable.comp hf_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    dsimp only [Pi.add_apply]
    have hsq := sq_nonneg (Real.sqrt (f ω) - 1)
    rw [sub_sq, Real.sq_sqrt (hf_nn ω)] at hsq
    linarith [Real.sqrt_nonneg (f ω)]
  set I := ∫ ω, f ω ∂μ
  have hI_nn : 0 ≤ I := MeasureTheory.integral_nonneg hf_nn
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · have hae : f =ᵐ[μ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hI0.symm
    have hsqrt_ae : (fun ω => Real.sqrt (f ω)) =ᵐ[μ] (fun _ => (0 : ℝ)) :=
      hae.mono fun ω hω => by simp [hω]
    rw [MeasureTheory.integral_congr_ae hsqrt_ae, MeasureTheory.integral_zero, ← hI0, Real.sqrt_zero]
  · set c := Real.sqrt I
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hI_pos
    have hpt : ∀ ω, Real.sqrt (f ω) ≤ c / 2 + f ω / (2 * c) := by
      intro ω
      have hsq := sq_nonneg (Real.sqrt (f ω) - c)
      rw [sub_sq, Real.sq_sqrt (hf_nn ω)] at hsq
      have hdiv := div_le_div_of_nonneg_right (show 2 * c * Real.sqrt (f ω) ≤ f ω + c ^ 2 by linarith)
        (by positivity : 0 ≤ 2 * c)
      have hL : 2 * c * Real.sqrt (f ω) / (2 * c) = Real.sqrt (f ω) := by
        field_simp [ne_of_gt hc_pos]
      have hR : (f ω + c ^ 2) / (2 * c) = c / 2 + f ω / (2 * c) := by
        field_simp [ne_of_gt hc_pos]; ring
      linarith
    have hint_rhs : MeasureTheory.Integrable (fun ω => c / 2 + f ω / (2 * c)) μ :=
      (MeasureTheory.integrable_const (c / 2)).add (hf_int.div_const (2 * c))
    have hmono := MeasureTheory.integral_mono hsqrt_int hint_rhs hpt
    rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _) (hf_int.div_const _),
        MeasureTheory.integral_const, MeasureTheory.integral_div,
        MeasureTheory.measureReal_univ_eq_one, one_smul] at hmono
    have hEq : c / 2 + I / (2 * c) = c := by
      have hcsq : c ^ 2 = I := Real.sq_sqrt (le_of_lt hI_pos)
      rw [← hcsq]
      field_simp [ne_of_gt hc_pos]; ring
    linarith

theorem main_regret_rand_sharp {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (P : Kernel G) {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (adv : RandomizedAdversary G T Ω) (π : Policy G) :
    have hT1 : 1 ≤ T := by omega
    let L := koOMDLearner G T hT1
    expectedRegret G T L P μ adv π ≤
      1000 * (Real.log T) ^ (3 / 2 : ℝ) *
        Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * expectedV1 G T L P μ adv) +
      24 * Real.log T *
        Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * expectedQ G T L P μ adv) +
      320000 * (Real.log T) ^ 3 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) +
      85000 * (Real.log T) ^ 2 * (G.H : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) := by
  intro hT1 L
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hLpos : 0 < Real.log T := by linarith [hlog.1]
  rcases integrable_koOMD_observables hT1 P μ adv π with ⟨hint_reg, hint_v1, hint_q⟩
  set C1 : ℝ := 1000 * (Real.log T) ^ (3 / 2 : ℝ) *
    Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ))
  set C2 : ℝ := 24 * Real.log T * Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ))
  set C3 : ℝ := 320000 * (Real.log T) ^ 3 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) +
    85000 * (Real.log T) ^ 2 * (G.H : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ)
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC2_nn : 0 ≤ C2 := by positivity
  have hpt : ∀ ω : Ω,
      detRegret G T L P (adv.at ω) π ≤
      C1 * Real.sqrt (detV1 G T L P (adv.at ω)) + C2 * Real.sqrt (detQ G T L P (adv.at ω)) + C3 := by
    intro ω
    have hdet := main_regret_det_sharp hT2 hTS hTA P (adv.at ω) π
    dsimp only at hdet
    have h1 : Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
        detV1 G T L P (adv.at ω)) =
        Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) *
        Real.sqrt (detV1 G T L P (adv.at ω)) := Real.sqrt_mul (by positivity) _
    have h2 : Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * detQ G T L P (adv.at ω)) =
        Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) *
        Real.sqrt (detQ G T L P (adv.at ω)) := Real.sqrt_mul (by positivity) _
    rw [h1, h2] at hdet
    dsimp only [C1, C2, C3]
    linarith
  have hm_v1 : Measurable (fun ω => detV1 G T L P (adv.at ω)) := by
    unfold detV1
    refine Finset.measurable_sum _ fun τs _ => (measurable_onlineProb_koOMD hT1 P adv τs).mul ?_
    refine Finset.measurable_sum _ fun t _ => ?_
    by_cases h : t.val + 1 < T
    · simp only [dif_pos h]
      exact Finset.measurable_sum _ fun x _ =>
        continuous_abs.measurable.comp
          ((measurable_onlineLoss_omega adv ⟨t.val + 1, h⟩ τs x).sub
            (measurable_onlineLoss_omega adv t τs x))
    · simp only [dif_neg h]; exact measurable_const
  have hm_q : Measurable (fun ω => detQ G T L P (adv.at ω)) := by
    unfold detQ
    refine Finset.measurable_sum _ fun τs _ => (measurable_onlineProb_koOMD hT1 P adv τs).mul ?_
    refine Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun k _ => ?_
    by_cases hk : k.val + 1 < G.H
    · simp only [dif_pos hk]
      refine Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun a _ => ?_
      have hocc : Measurable (fun ω => saOcc (onlinePolicy L (adv.at ω) t τs) P (⟨k, u⟩, a)) := by
        have hEq : (fun ω => saOcc (onlinePolicy L (adv.at ω) t τs) P (⟨k, u⟩, a)) =
            fun ω => stateOccVec (policyVec (onlinePolicy L (adv.at ω) t τs))
              (toEdgeVec P.p) k.val k.isLt u *
              policyVec (onlinePolicy L (adv.at ω) t τs) (⟨k, u⟩, a) := by
          funext ω; dsimp only [saOcc]; rw [stateOccVec_eq_stateOcc]; rfl
        rw [hEq]
        refine (((continuous_stateOccVec k.val k.isLt u).comp
          (continuous_id.prodMk continuous_const)).measurable.comp
          (measurable_koPolicy_omega hT1 adv t τs)).mul
          ((measurable_pi_apply ((⟨k, u⟩, a) : SA G)).comp (measurable_koPolicy_omega hT1 adv t τs))
      have hvar : Measurable (fun ω => transVar (onlinePolicy L (adv.at ω) t τs)
          P (onlineLoss (adv.at ω) t τs) k hk u a) := by
        unfold transVar
        have hval : ∀ v : G.State ⟨k.val + 1, hk⟩,
            Measurable (fun ω => valAt (onlinePolicy L (adv.at ω) t τs)
              P (onlineLoss (adv.at ω) t τs) (k.val + 1) hk v) :=
          fun v => measurable_valAt_omega P (measurable_koPolicy_omega hT1 adv t τs)
            (measurable_onlineLoss_omega adv t τs) (k.val + 1) hk v
        have hμ : Measurable (fun ω => ∑ v : G.State ⟨k.val + 1, hk⟩,
            P.p k hk u a v * valAt (onlinePolicy L (adv.at ω) t τs)
              P (onlineLoss (adv.at ω) t τs) (k.val + 1) hk v) :=
          Finset.measurable_sum _ fun v _ => measurable_const.mul (hval v)
        exact Finset.measurable_sum _ fun v _ =>
          measurable_const.mul (((hval v).sub hμ).pow_const 2)
      exact hocc.mul hvar
    · simp only [dif_neg hk]; exact measurable_const
  have hint_sv1 : MeasureTheory.Integrable (fun ω => Real.sqrt (detV1 G T L P (adv.at ω))) μ := by
    refine MeasureTheory.Integrable.mono' (hint_v1.add (MeasureTheory.integrable_const (1 : ℝ)))
      (Real.continuous_sqrt.measurable.comp hm_v1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    dsimp only [Pi.add_apply]
    have hsq := sq_nonneg (Real.sqrt (detV1 G T L P (adv.at ω)) - 1)
    rw [sub_sq, Real.sq_sqrt (detV1_nonneg G T L P (adv.at ω))] at hsq
    linarith [Real.sqrt_nonneg (detV1 G T L P (adv.at ω))]
  have hint_sq : MeasureTheory.Integrable (fun ω => Real.sqrt (detQ G T L P (adv.at ω))) μ := by
    refine MeasureTheory.Integrable.mono' (hint_q.add (MeasureTheory.integrable_const (1 : ℝ)))
      (Real.continuous_sqrt.measurable.comp hm_q).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    dsimp only [Pi.add_apply]
    have hsq := sq_nonneg (Real.sqrt (detQ G T L P (adv.at ω)) - 1)
    rw [sub_sq, Real.sq_sqrt (detQ_nonneg G T L P (adv.at ω))] at hsq
    linarith [Real.sqrt_nonneg (detQ G T L P (adv.at ω))]
  have hint_12 : MeasureTheory.Integrable
      (fun ω => C1 * Real.sqrt (detV1 G T L P (adv.at ω)) +
        C2 * Real.sqrt (detQ G T L P (adv.at ω))) μ :=
    (hint_sv1.const_mul C1).add (hint_sq.const_mul C2)
  have hint_rhs : MeasureTheory.Integrable
      (fun ω => C1 * Real.sqrt (detV1 G T L P (adv.at ω)) +
        C2 * Real.sqrt (detQ G T L P (adv.at ω)) + C3) μ :=
    hint_12.add (MeasureTheory.integrable_const C3)
  have hmono := MeasureTheory.integral_mono hint_reg hint_rhs hpt
  rw [MeasureTheory.integral_add hint_12 (MeasureTheory.integrable_const C3),
      MeasureTheory.integral_add (hint_sv1.const_mul C1) (hint_sq.const_mul C2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, MeasureTheory.measureReal_univ_eq_one, one_smul] at hmono
  have hj1 := integral_sqrt_le_sqrt_integral μ hm_v1 (fun ω => detV1_nonneg G T L P (adv.at ω)) hint_v1
  have hj2 := integral_sqrt_le_sqrt_integral μ hm_q (fun ω => detQ_nonneg G T L P (adv.at ω)) hint_q
  have hmul1 := mul_le_mul_of_nonneg_left hj1 hC1_nn
  have hmul2 := mul_le_mul_of_nonneg_left hj2 hC2_nn
  have hcomb1 : C1 * Real.sqrt (expectedV1 G T L P μ adv) =
      1000 * (Real.log T) ^ (3 / 2 : ℝ) *
        Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * expectedV1 G T L P μ adv) := by
    dsimp only [C1]; rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
  have hcomb2 : C2 * Real.sqrt (expectedQ G T L P μ adv) =
      24 * Real.log T *
        Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * expectedQ G T L P μ adv) := by
    dsimp only [C2]; rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
  unfold expectedRegret
  dsimp only [expectedV1, expectedQ] at hcomb1 hcomb2 ⊢
  dsimp only [C3] at hmono
  linarith

-- ============================================================================
-- Exact FRL-565 Target Regret Bound & Existential Learner Theorem
-- ============================================================================

theorem main_regret_target {G : LayeredSpec} {T : ℕ}
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T)
    (P : Kernel G) {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (adv : RandomizedAdversary G T Ω) (π : Policy G) :
    have hT1 : 1 ≤ T := by omega
    let L := koOMDLearner G T hT1
    expectedRegret G T L P μ adv π ≤
      320000 * (Real.log T) ^ 3 *
        (Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * expectedV1 G T L P μ adv) +
         Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * expectedQ G T L P μ adv) +
         (G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) +
         (G.H : ℝ) ^ (3 / 2 : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) +
         (G.H : ℝ) ^ (3 / 2 : ℝ) * (totalStates G : ℝ) ^ (5 / 2 : ℝ) * (numActions G : ℝ) ^ (3 / 2 : ℝ)) := by
  intro hT1 L
  have hsharp := main_regret_rand_sharp hT2 hTS hTA P μ adv π
  dsimp only at hsharp
  have hlog := log_constants hT2 (one_le_totalStates G) (one_le_numActions G) hTS hTA
  have hL_half : (1 / 2 : ℝ) < Real.log T := hlog.1
  have hLpos : 0 < Real.log T := by linarith
  have hH1 : (1 : ℝ) ≤ G.H := by exact_mod_cast G.hH
  have h1_le_2L : (1 : ℝ) ≤ 2 * Real.log T := by linarith
  have hL_le_2L2 : Real.log T ≤ 2 * (Real.log T) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1_le_2L (le_of_lt hLpos); linarith
  have hL2_le_2L3 : (Real.log T) ^ 2 ≤ 2 * (Real.log T) ^ 3 := by
    have := mul_le_mul_of_nonneg_right h1_le_2L (sq_nonneg (Real.log T)); linarith
  have hsqrtL_le_2L : Real.sqrt (Real.log T) ≤ 2 * Real.log T := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (2 * Real.log T) ^ 2 = 4 * (Real.log T) ^ 2 := by ring
    linarith
  have hL_le_4L3 : Real.log T ≤ 4 * (Real.log T) ^ 3 := by linarith
  have hL32_le_4L3 : (Real.log T) ^ (3 / 2 : ℝ) ≤ 4 * (Real.log T) ^ 3 := by
    rw [rpow_three_halves (le_of_lt hLpos)]
    have := mul_le_mul_of_nonneg_left hsqrtL_le_2L (le_of_lt hLpos)
    linarith
  have hH_le_H32 : (G.H : ℝ) ≤ (G.H : ℝ) ^ (3 / 2 : ℝ) := by
    rw [rpow_three_halves (by positivity)]
    have h1 : (1 : ℝ) ≤ Real.sqrt (G.H : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    exact le_mul_of_one_le_right (by positivity) h1
  have h1 : 1000 * (Real.log T) ^ (3 / 2 : ℝ) *
      Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * expectedV1 G T L P μ adv) ≤
      320000 * (Real.log T) ^ 3 *
      Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * expectedV1 G T L P μ adv) := by
    have : 1000 * (Real.log T) ^ (3 / 2 : ℝ) ≤ 320000 * (Real.log T) ^ 3 := by
      have : (0 : ℝ) ≤ (Real.log T) ^ 3 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have h2 : 24 * Real.log T *
      Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * expectedQ G T L P μ adv) ≤
      320000 * (Real.log T) ^ 3 *
      Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * expectedQ G T L P μ adv) := by
    have : 24 * Real.log T ≤ 320000 * (Real.log T) ^ 3 := by
      have : (0 : ℝ) ≤ (Real.log T) ^ 3 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have h3 : 320000 * (Real.log T) ^ 3 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) ≤
      320000 * (Real.log T) ^ 3 * ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ)) := by
    have hH23 : (G.H : ℝ) ^ 2 ≤ (G.H : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hH1 (sq_nonneg (G.H : ℝ))
      linarith
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hH23 (sq_nonneg (totalStates G : ℝ)))
        (by positivity : (0 : ℝ) ≤ (numActions G : ℝ)))
      (by positivity : 0 ≤ 320000 * (Real.log T) ^ 3)
    linarith
  have h4 : 85000 * (Real.log T) ^ 2 * (G.H : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) ≤
      320000 * (Real.log T) ^ 3 * ((G.H : ℝ) ^ (3 / 2 : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ)) := by
    have h1' : 85000 * (Real.log T) ^ 2 ≤ 320000 * (Real.log T) ^ 3 := by
      have : (0 : ℝ) ≤ (Real.log T) ^ 3 := by positivity
      linarith
    have h2' : (G.H : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) ≤
        (G.H : ℝ) ^ (3 / 2 : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH_le_H32 (by positivity)) (by positivity)
    have hmul := mul_le_mul h1' h2' (by positivity) (by positivity)
    linarith
  have h5_nn : 0 ≤ 320000 * (Real.log T) ^ 3 *
      ((G.H : ℝ) ^ (3 / 2 : ℝ) * (totalStates G : ℝ) ^ (5 / 2 : ℝ) * (numActions G : ℝ) ^ (3 / 2 : ℝ)) := by
    have : 0 ≤ (G.H : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ (totalStates G : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ (numActions G : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    positivity
  linarith

theorem exists_learner_episode_slow_loss (G : LayeredSpec) (T : ℕ)
    (hT2 : 2 ≤ T) (hTS : totalStates G ≤ T) (hTA : numActions G ≤ T) :
    ∃ L : Learner G T,
      ∀ (P : Kernel G) (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] (adv : RandomizedAdversary G T Ω) (π : Policy G),
        expectedRegret G T L P μ adv π ≤
          320000 * (Real.log T) ^ 3 *
            (Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
              expectedV1 G T L P μ adv) +
             Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * expectedQ G T L P μ adv) +
             (G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) +
             (G.H : ℝ) ^ (3 / 2 : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) +
             (G.H : ℝ) ^ (3 / 2 : ℝ) * (totalStates G : ℝ) ^ (5 / 2 : ℝ) * (numActions G : ℝ) ^ (3 / 2 : ℝ)) := by
  exact ⟨koOMDLearner G T (by omega), fun P _ _ μ _ adv π =>
    main_regret_target hT2 hTS hTA P μ adv π⟩

-- ============================================================================
-- Certificate Namespace (Exact Targets for Publication Verification)
-- ============================================================================

namespace Certificate

def KaczmarzSpec : Prop :=
  ∀ (G : LayeredSpec) (T : ℕ) (hT : 1 ≤ T) (adv : DetAdversary G T) (τs : TrajSeq G T),
    koGT G T hT adv τs ≤
      (1 / 4) * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) +
      2 * (G.H : ℝ) * ∑ t : Fin T,
        if h : t.val + 1 < T then
          ∑ x : SA G, |onlineLoss adv ⟨t.val + 1, h⟩ τs x - onlineLoss adv t τs x|
        else 0

def ConcentrationSpec : Prop :=
  ∀ (G : LayeredSpec) (T : ℕ), 2 ≤ T → totalStates G ≤ T → numActions G ≤ T →
    ∀ (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T),
      (∑ τs : TrajSeq G T,
        onlineProb L P adv τs * indProp (¬ goodEventAll G T P τs)) ≤ 1 / (T : ℝ) ^ 10

def WidthBoundSpec : Prop :=
  ∀ (G : LayeredSpec) (T : ℕ), 2 ≤ T → totalStates G ≤ T → numActions G ≤ T →
    ∀ (L : Learner G T) (P : Kernel G) (adv : DetAdversary G T),
      (∑ τs : TrajSeq G T, onlineProb L P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          ∑ s : FullState G,
            indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy L adv t τs)) s) *
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs)) (onlinePolicy L adv t τs) s) ≤
        1 + 92160 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 3 +
        4160 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2 +
        25120 * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) * (Real.log T) ^ 2

def TransitionErrorSpec : Prop :=
  ∀ (G : LayeredSpec) (T : ℕ) (hT2 : 2 ≤ T), totalStates G ≤ T → numActions G ≤ T →
    ∀ (P : Kernel G) (adv : DetAdversary G T),
      (∑ τs : TrajSeq G T, onlineProb (koOMDLearner G T (by omega)) P adv τs *
        ∑ t : Fin T, indProp (goodEventAt G T P t τs) *
          innerSA (fun x => saOcc (onlinePolicy (koOMDLearner G T (by omega)) adv t τs) P x -
            koRHatAt G T (by omega) adv t τs x) (koMAt G T (by omega) adv t τs)) ≤
        24 * Real.log T *
          Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
            detQ G T (koOMDLearner G T (by omega)) P adv) +
        34 * Real.log T *
          Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
            detV1 G T (koOMDLearner G T (by omega)) P adv) +
        12 * Real.sqrt (G.H : ℝ) * ((totalStates G : ℝ) * Real.sqrt (totalStates G : ℝ)) *
          (numActions G : ℝ) * Real.log T +
        5685 * (G.H : ℝ) * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * (Real.log T) ^ 2

def OMDSpec : Prop :=
  ∀ (G : LayeredSpec) (T : ℕ) (hT2 : 2 ≤ T), totalStates G ≤ T → numActions G ≤ T →
    ∀ (P : Kernel G) (adv : DetAdversary G T) (τs : TrajSeq G T) (rStar : SA G → ℝ),
      (∀ (k : ℕ) (hk : k ≤ T),
        goodEventPrefix G T P (min k (T - 1))
          (seqPrefix (le_trans (min_le_right _ _) (Nat.sub_le T 1)) τs) →
        rStar ∈ margPoly G T (koBoxAt G T k (seqPrefix hk τs))) →
      (∑ t : Fin T, indProp (goodEventAtNext G T P t τs) *
        innerSA (fun x => koRHatAt G T (by omega) adv t τs x - rStar x)
          (koLHatAt G T (by omega) adv t τs)) ≤
        240 * (G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) * (Real.log T) ^ 2 +
        200 * Real.sqrt ((G.H : ℝ) * (totalStates G : ℝ) * (numActions G : ℝ) *
          koGT G T (by omega) adv τs * Real.log T) +
        40 * (G.H : ℝ) * Real.sqrt (G.H : ℝ) *
          Real.sqrt ((totalStates G : ℝ) * (numActions G : ℝ) * Real.log T) +
        (G.H : ℝ) * (∑ t : Fin T, indProp (goodEventAtNext G T P t τs) *
          ∑ s : FullState G,
            indProp (isBadState G T (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (policyVec (onlinePolicy (koOMDLearner G T (by omega)) adv t τs)) s) *
            uBound G (confBox G T (seqPrefix (le_of_lt t.isLt) τs))
              (onlinePolicy (koOMDLearner G T (by omega)) adv t τs) s) + 1

def MainDetSharpSpec : Prop :=
  ∀ (G : LayeredSpec) (T : ℕ) (hT2 : 2 ≤ T), totalStates G ≤ T → numActions G ≤ T →
    ∀ (P : Kernel G) (adv : DetAdversary G T) (π : Policy G),
      detRegret G T (koOMDLearner G T (by omega)) P adv π ≤
        1000 * (Real.log T) ^ (3 / 2 : ℝ) *
          Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
            detV1 G T (koOMDLearner G T (by omega)) P adv) +
        24 * Real.log T *
          Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
            detQ G T (koOMDLearner G T (by omega)) P adv) +
        320000 * (Real.log T) ^ 3 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) +
        85000 * (Real.log T) ^ 2 * (G.H : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ)

def MainRandSharpSpec : Prop :=
  ∀ (G : LayeredSpec) (T : ℕ) (hT2 : 2 ≤ T), totalStates G ≤ T → numActions G ≤ T →
    ∀ (P : Kernel G) (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] (adv : RandomizedAdversary G T Ω) (π : Policy G),
      expectedRegret G T (koOMDLearner G T (by omega)) P μ adv π ≤
        1000 * (Real.log T) ^ (3 / 2 : ℝ) *
          Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
            expectedV1 G T (koOMDLearner G T (by omega)) P μ adv) +
        24 * Real.log T *
          Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
            expectedQ G T (koOMDLearner G T (by omega)) P μ adv) +
        320000 * (Real.log T) ^ 3 * (G.H : ℝ) ^ 2 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) +
        85000 * (Real.log T) ^ 2 * (G.H : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ)

def MainTargetSpec : Prop :=
  ∀ (G : LayeredSpec) (T : ℕ) (hT2 : 2 ≤ T), totalStates G ≤ T → numActions G ≤ T →
    ∀ (P : Kernel G) (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] (adv : RandomizedAdversary G T Ω) (π : Policy G),
      expectedRegret G T (koOMDLearner G T (by omega)) P μ adv π ≤
        320000 * (Real.log T) ^ 3 *
          (Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
            expectedV1 G T (koOMDLearner G T (by omega)) P μ adv) +
           Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
            expectedQ G T (koOMDLearner G T (by omega)) P μ adv) +
           (G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) +
           (G.H : ℝ) ^ (3 / 2 : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) +
           (G.H : ℝ) ^ (3 / 2 : ℝ) * (totalStates G : ℝ) ^ (5 / 2 : ℝ) * (numActions G : ℝ) ^ (3 / 2 : ℝ))

def ExistsLearnerSpec : Prop :=
  ∀ (G : LayeredSpec) (T : ℕ), 2 ≤ T → totalStates G ≤ T → numActions G ≤ T →
    ∃ L : Learner G T,
      ∀ (P : Kernel G) (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] (adv : RandomizedAdversary G T Ω) (π : Policy G),
        expectedRegret G T L P μ adv π ≤
          320000 * (Real.log T) ^ 3 *
            (Real.sqrt ((G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) *
              expectedV1 G T L P μ adv) +
             Real.sqrt ((totalStates G : ℝ) ^ 2 * (numActions G : ℝ) * expectedQ G T L P μ adv) +
             (G.H : ℝ) ^ 3 * (totalStates G : ℝ) ^ 2 * (numActions G : ℝ) +
             (G.H : ℝ) ^ (3 / 2 : ℝ) * (totalStates G : ℝ) ^ 3 * (numActions G : ℝ) +
             (G.H : ℝ) ^ (3 / 2 : ℝ) * (totalStates G : ℝ) ^ (5 / 2 : ℝ) * (numActions G : ℝ) ^ (3 / 2 : ℝ))

theorem checkedKaczmarz : KaczmarzSpec :=
  fun _ _ hT adv τs => ko_kaczmarz_pathwise hT adv τs

theorem checkedConcentration : ConcentrationSpec :=
  fun _ _ hT2 hTS hTA L P adv => goodEvent_fail_prob hT2 hTS hTA L P adv

theorem checkedWidthBound : WidthBoundSpec :=
  fun _ _ hT2 hTS hTA L P adv => bad_state_occ_bound hT2 hTS hTA L P adv

theorem checkedTransitionError : TransitionErrorSpec :=
  fun _ _ hT2 hTS hTA P adv => transition_error_on_mt hT2 hTS hTA P adv

theorem checkedOMD : OMDSpec :=
  fun _ _ hT2 hTS hTA P adv τs rStar hrStar => omd_multi_epoch_bound hT2 hTS hTA P adv τs rStar hrStar

theorem checkedMainDetSharp : MainDetSharpSpec :=
  fun _ _ hT2 hTS hTA P adv π => main_regret_det_sharp hT2 hTS hTA P adv π

theorem checkedMainRandSharp : MainRandSharpSpec :=
  fun _ _ hT2 hTS hTA P _ _ μ _ adv π => main_regret_rand_sharp hT2 hTS hTA P μ adv π

theorem checkedMainTarget : MainTargetSpec :=
  fun _ _ hT2 hTS hTA P _ _ μ _ adv π => main_regret_target hT2 hTS hTA P μ adv π

theorem checkedExistsLearner : ExistsLearnerSpec :=
  fun G T hT2 hTS hTA => exists_learner_episode_slow_loss G T hT2 hTS hTA

end Certificate

end
end FrontierRL.EpisodeSlowLoss565

-- Public target comparisons and axiom reports.
example : FrontierRL.EpisodeSlowLoss565.Certificate.KaczmarzSpec := FrontierRL.EpisodeSlowLoss565.Certificate.checkedKaczmarz
#print axioms FrontierRL.EpisodeSlowLoss565.Certificate.checkedKaczmarz
example : FrontierRL.EpisodeSlowLoss565.Certificate.ConcentrationSpec := FrontierRL.EpisodeSlowLoss565.Certificate.checkedConcentration
#print axioms FrontierRL.EpisodeSlowLoss565.Certificate.checkedConcentration
example : FrontierRL.EpisodeSlowLoss565.Certificate.WidthBoundSpec := FrontierRL.EpisodeSlowLoss565.Certificate.checkedWidthBound
#print axioms FrontierRL.EpisodeSlowLoss565.Certificate.checkedWidthBound
example : FrontierRL.EpisodeSlowLoss565.Certificate.TransitionErrorSpec := FrontierRL.EpisodeSlowLoss565.Certificate.checkedTransitionError
#print axioms FrontierRL.EpisodeSlowLoss565.Certificate.checkedTransitionError
example : FrontierRL.EpisodeSlowLoss565.Certificate.OMDSpec := FrontierRL.EpisodeSlowLoss565.Certificate.checkedOMD
#print axioms FrontierRL.EpisodeSlowLoss565.Certificate.checkedOMD
example : FrontierRL.EpisodeSlowLoss565.Certificate.MainDetSharpSpec := FrontierRL.EpisodeSlowLoss565.Certificate.checkedMainDetSharp
#print axioms FrontierRL.EpisodeSlowLoss565.Certificate.checkedMainDetSharp
example : FrontierRL.EpisodeSlowLoss565.Certificate.MainRandSharpSpec := FrontierRL.EpisodeSlowLoss565.Certificate.checkedMainRandSharp
#print axioms FrontierRL.EpisodeSlowLoss565.Certificate.checkedMainRandSharp
example : FrontierRL.EpisodeSlowLoss565.Certificate.MainTargetSpec := FrontierRL.EpisodeSlowLoss565.Certificate.checkedMainTarget
#print axioms FrontierRL.EpisodeSlowLoss565.Certificate.checkedMainTarget
example : FrontierRL.EpisodeSlowLoss565.Certificate.ExistsLearnerSpec := FrontierRL.EpisodeSlowLoss565.Certificate.checkedExistsLearner
#print axioms FrontierRL.EpisodeSlowLoss565.Certificate.checkedExistsLearner

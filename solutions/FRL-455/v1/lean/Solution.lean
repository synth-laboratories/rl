import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Martingale.Convergence

set_option autoImplicit false

namespace FrontierRL.HarmonicSA455

noncomputable section

open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set

-- Module 1: Finite-dimensional norm equivalence and Moreau envelope of an arbitrary norm.

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsVecNorm {d : ℕ} (ν : Seminorm ℝ (Vec d)) : Prop :=
  ∀ x : Vec d, ν x = 0 → x = 0

lemma seminorm_sum_le {d : ℕ} {ι : Type*} (ν : Seminorm ℝ (Vec d)) (s : Finset ι)
    (f : ι → Vec d) : ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add ν _ _).trans (add_le_add_left ih _)

lemma euclideanSpace_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Vec d) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

lemma seminorm_upper_bound {d : ℕ} (ν : Seminorm ℝ (Vec d)) :
    ∃ u : ℝ, 0 < u ∧ ∀ x : Vec d, ν x ≤ u * ‖x‖ := by
  let u : ℝ := max 1 (∑ i : Fin d, ν (EuclideanSpace.single i (1 : ℝ)))
  refine ⟨u, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x => ?_⟩
  have hx_eq : x = ∑ i : Fin d, (x i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    rw [euclideanSpace_sum_apply]
    simp [EuclideanSpace.single_apply]
  have h1 : ν x ≤ ∑ i : Fin d, ν ((x i) • EuclideanSpace.single i (1 : ℝ)) := by
    conv_lhs => rw [hx_eq]
    exact seminorm_sum_le ν _ _
  have h2 : ∑ i : Fin d, ν ((x i) • EuclideanSpace.single i (1 : ℝ))
      ≤ ∑ i : Fin d, ‖x‖ * ν (EuclideanSpace.single i (1 : ℝ)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    have hxi : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact mul_le_mul_of_nonneg_right hxi (apply_nonneg ν _)
  have h3 : ∑ i : Fin d, ‖x‖ * ν (EuclideanSpace.single i (1 : ℝ))
      = (∑ i : Fin d, ν (EuclideanSpace.single i (1 : ℝ))) * ‖x‖ := by
    rw [← Finset.mul_sum, mul_comm]
  have h4 : (∑ i : Fin d, ν (EuclideanSpace.single i (1 : ℝ))) * ‖x‖ ≤ u * ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)
  linarith

lemma seminorm_continuous {d : ℕ} (ν : Seminorm ℝ (Vec d)) : Continuous ν := by
  obtain ⟨u, hu, hle⟩ := seminorm_upper_bound ν
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε / u, div_pos hε hu, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have habs : |ν y - ν x| ≤ ν (y - x) := by
    rw [abs_le]
    constructor
    · have h := map_add_le_add ν y (x - y)
      rw [add_sub_cancel] at h
      rw [map_sub_rev ν y x]
      linarith
    · have h := map_add_le_add ν x (y - x)
      rw [add_sub_cancel] at h
      linarith
  have hdist : ‖y - x‖ < ε / u := by simpa [dist_eq_norm] using hy
  have hmul : u * ‖y - x‖ < ε := by
    have := mul_lt_mul_of_pos_left hdist hu
    rwa [mul_div_cancel₀ _ hu.ne'] at this
  exact lt_of_le_of_lt (habs.trans (hle (y - x))) hmul

theorem exists_norm_equiv {d : ℕ} (ν : Seminorm ℝ (Vec d)) (hν : IsVecNorm ν) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ x : Vec d, l * ‖x‖ ≤ ν x ∧ ν x ≤ u * ‖x‖ := by
  obtain ⟨u, hu, hle⟩ := seminorm_upper_bound ν
  by_cases hd : 0 < d
  · have hS_compact : IsCompact (Metric.sphere (0 : Vec d) 1) := isCompact_sphere 0 1
    have hS_nonempty : (Metric.sphere (0 : Vec d) 1).Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), ?_⟩
      simp [EuclideanSpace.norm_single]
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      hS_compact.exists_isMinOn hS_nonempty (seminorm_continuous ν).continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere] using hx₀_mem
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx₀_norm
      norm_num at hx₀_norm
    have hl_pos : 0 < ν x₀ := lt_of_le_of_ne (apply_nonneg ν x₀) (fun h => hx₀_ne (hν x₀ h.symm))
    have hl_le_u : ν x₀ ≤ u := by
      have := hle x₀
      rwa [hx₀_norm, mul_one] at this
    refine ⟨ν x₀, u, hl_pos, hl_le_u, fun x => ⟨?_, hle x⟩⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Vec d) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hxn.ne']
      have hmin : ν x₀ ≤ ν (‖x‖⁻¹ • x) := hx₀_min hunit
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn)] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin hxn.le
      rw [← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul] at hmul
      linarith
  · refine ⟨1, max 1 u, zero_lt_one, le_max_left _ _, fun x => ?_⟩
    have hx0 : x = 0 := by
      ext i
      exact absurd i.isLt (by omega)
    simp [hx0]

def moreauObj {d : ℕ} (ν : Seminorm ℝ (Vec d)) (μ : ℝ) (z v : Vec d) : ℝ :=
  (1 / 2 : ℝ) * (ν v) ^ 2 + (1 / (2 * μ)) * ‖z - v‖ ^ 2

def moreauEnv {d : ℕ} (ν : Seminorm ℝ (Vec d)) (μ : ℝ) (z : Vec d) : ℝ :=
  sInf (Set.range (moreauObj ν μ z))

lemma moreauObj_nonneg {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) (z v : Vec d) :
    0 ≤ moreauObj ν μ z v := by
  unfold moreauObj
  positivity

lemma moreauObj_continuous {d : ℕ} (ν : Seminorm ℝ (Vec d)) (μ : ℝ) (z : Vec d) :
    Continuous (moreauObj ν μ z) := by
  unfold moreauObj
  have h1 : Continuous (fun v : Vec d => (1 / 2 : ℝ) * (ν v) ^ 2) :=
    continuous_const.mul ((seminorm_continuous ν).pow 2)
  have h2 : Continuous (fun v : Vec d => (1 / (2 * μ)) * ‖z - v‖ ^ 2) :=
    continuous_const.mul (((continuous_const.sub continuous_id).norm).pow 2)
  exact h1.add h2

lemma moreau_exists_minimizer {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) (z : Vec d) :
    ∃ p : Vec d, ∀ v : Vec d, moreauObj ν μ z p ≤ moreauObj ν μ z v := by
  let R : ℝ := Real.sqrt (μ * (ν z) ^ 2) + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ Real.sqrt (μ * (ν z) ^ 2) := Real.sqrt_nonneg _
    linarith
  have hB_compact : IsCompact (Metric.closedBall z R) := isCompact_closedBall z R
  have hB_nonempty : (Metric.closedBall z R).Nonempty := ⟨z, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨p, hp_mem, hp_min⟩ :=
    hB_compact.exists_isMinOn hB_nonempty (moreauObj_continuous ν μ z).continuousOn
  refine ⟨p, fun v => ?_⟩
  by_cases hv : v ∈ Metric.closedBall z R
  · exact hp_min hv
  · have hdist : R < ‖v - z‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    have hnorm : R < ‖z - v‖ := by rwa [norm_sub_rev] at hdist
    have hsq : μ * (ν z) ^ 2 ≤ ‖z - v‖ ^ 2 := by
      have h1 : Real.sqrt (μ * (ν z) ^ 2) ≤ ‖z - v‖ := by linarith
      have h2 : (Real.sqrt (μ * (ν z) ^ 2)) ^ 2 ≤ ‖z - v‖ ^ 2 :=
        sq_le_sq' (by linarith [Real.sqrt_nonneg (μ * (ν z) ^ 2)]) h1
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hcmp : moreauObj ν μ z z ≤ moreauObj ν μ z v := by
      unfold moreauObj
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      have hterm : (1 / 2 : ℝ) * (ν z) ^ 2 ≤ (1 / (2 * μ)) * ‖z - v‖ ^ 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        have : (ν z) ^ 2 / 2 * (2 * μ) = μ * (ν z) ^ 2 := by ring
        linarith
      have hv_nonneg : 0 ≤ (1 / 2 : ℝ) * (ν v) ^ 2 := by positivity
      linarith
    exact (hp_min (Metric.mem_closedBall_self hR_pos.le)).trans hcmp

lemma moreau_unique_minimizer {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) (z : Vec d)
    {p₁ p₂ : Vec d}
    (hp₁ : ∀ v, moreauObj ν μ z p₁ ≤ moreauObj ν μ z v)
    (hp₂ : ∀ v, moreauObj ν μ z p₂ ≤ moreauObj ν μ z v) :
    p₁ = p₂ := by
  let m : Vec d := (1 / 2 : ℝ) • (p₁ + p₂)
  have hm_norm : ν m ≤ (1 / 2 : ℝ) * ν p₁ + (1 / 2 : ℝ) * ν p₂ := by
    have h1 : ν m = (1 / 2 : ℝ) * ν (p₁ + p₂) := by
      rw [show m = (1 / 2 : ℝ) • (p₁ + p₂) from rfl, map_smul_eq_mul, Real.norm_eq_abs,
        abs_of_pos (by norm_num)]
    have h2 := map_add_le_add ν p₁ p₂
    linarith
  have hm_sq : (ν m) ^ 2 ≤ (1 / 2 : ℝ) * (ν p₁) ^ 2 + (1 / 2 : ℝ) * (ν p₂) ^ 2 := by
    have hsq : (ν m) ^ 2 ≤ ((1 / 2 : ℝ) * ν p₁ + (1 / 2 : ℝ) * ν p₂) ^ 2 :=
      sq_le_sq' (by linarith [apply_nonneg ν m, apply_nonneg ν p₁, apply_nonneg ν p₂]) hm_norm
    nlinarith [sq_nonneg (ν p₁ - ν p₂)]
  have hpara : ‖z - m‖ ^ 2 =
      (1 / 2 : ℝ) * ‖z - p₁‖ ^ 2 + (1 / 2 : ℝ) * ‖z - p₂‖ ^ 2 - (1 / 4 : ℝ) * ‖p₁ - p₂‖ ^ 2 := by
    have h1 : z - m = (1 / 2 : ℝ) • ((z - p₁) + (z - p₂)) := by
      simp only [m, smul_add]
      ext i
      simp
      ring
    have h2 : (z - p₁) - (z - p₂) = -(p₁ - p₂) := by abel
    have hpar := parallelogram_law_with_norm ℝ (z - p₁) (z - p₂)
    rw [h2, norm_neg] at hpar
    have hm2 : ‖z - m‖ ^ 2 = (1 / 4 : ℝ) * ‖(z - p₁) + (z - p₂)‖ ^ 2 := by
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mul_pow]
      norm_num
    linarith
  have hm_obj : moreauObj ν μ z m ≤
      (1 / 2 : ℝ) * moreauObj ν μ z p₁ + (1 / 2 : ℝ) * moreauObj ν μ z p₂
        - (1 / (8 * μ)) * ‖p₁ - p₂‖ ^ 2 := by
    unfold moreauObj
    rw [hpara]
    have hinv : 0 < (1 / (2 * μ)) := by positivity
    have hcoef : (1 / (2 * μ)) * (1 / 4 : ℝ) = 1 / (8 * μ) := by ring
    nlinarith
  have heq : moreauObj ν μ z p₁ = moreauObj ν μ z p₂ := le_antisymm (hp₁ p₂) (hp₂ p₁)
  have hle : moreauObj ν μ z p₁ ≤ moreauObj ν μ z m := hp₁ m
  have hzero : (1 / (8 * μ)) * ‖p₁ - p₂‖ ^ 2 ≤ 0 := by linarith
  have hpos : 0 < 1 / (8 * μ) := by positivity
  have hnorm_sq : ‖p₁ - p₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hzero hpos
  have hnorm0 : ‖p₁ - p₂‖ = 0 := by
    nlinarith [sq_nonneg ‖p₁ - p₂‖, norm_nonneg (p₁ - p₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

def moreauProx {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) (z : Vec d) : Vec d :=
  Classical.choose (moreau_exists_minimizer ν hμ z)

def moreauGrad {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) (z : Vec d) : Vec d :=
  (1 / μ) • (z - moreauProx ν hμ z)

lemma moreauProx_isMin {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) (z v : Vec d) :
    moreauObj ν μ z (moreauProx ν hμ z) ≤ moreauObj ν μ z v :=
  Classical.choose_spec (moreau_exists_minimizer ν hμ z) v

lemma moreauEnv_eq_obj_prox {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) (z : Vec d) :
    moreauEnv ν μ z = moreauObj ν μ z (moreauProx ν hμ z) := by
  unfold moreauEnv
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact moreauObj_nonneg ν hμ z v⟩ ⟨moreauProx ν hμ z, rfl⟩
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨v, rfl⟩; exact moreauProx_isMin ν hμ z v)

lemma moreauEnv_nonneg {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) (z : Vec d) :
    0 ≤ moreauEnv ν μ z := by
  rw [moreauEnv_eq_obj_prox ν hμ z]
  exact moreauObj_nonneg ν hμ z _

lemma moreauEnv_le_obj {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) (z v : Vec d) :
    moreauEnv ν μ z ≤ moreauObj ν μ z v := by
  rw [moreauEnv_eq_obj_prox ν hμ z]
  exact moreauProx_isMin ν hμ z v

lemma moreau_variational_ineq {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ)
    (z v : Vec d) :
    ⟪moreauGrad ν hμ z, v - moreauProx ν hμ z⟫ ≤
      (1 / 2 : ℝ) * (ν v) ^ 2 - (1 / 2 : ℝ) * (ν (moreauProx ν hμ z)) ^ 2 := by
  set p := moreauProx ν hμ z
  have hstep : ∀ t : ℝ, 0 < t → t < 1 →
      ⟪moreauGrad ν hμ z, v - p⟫ - ((1 / 2 : ℝ) * (ν v) ^ 2 - (1 / 2 : ℝ) * (ν p) ^ 2)
        ≤ (t / (2 * μ)) * ‖v - p‖ ^ 2 := by
    intro t ht0 ht1
    let vt : Vec d := (1 - t) • p + t • v
    have hvt_norm : ν vt ≤ (1 - t) * ν p + t * ν v := by
      have h1 := map_add_le_add ν ((1 - t) • p) (t • v)
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith), abs_of_pos ht0] at h1
      exact h1
    have hvt_sq : (ν vt) ^ 2 ≤ (1 - t) * (ν p) ^ 2 + t * (ν v) ^ 2 := by
      have hsq : (ν vt) ^ 2 ≤ ((1 - t) * ν p + t * ν v) ^ 2 :=
        sq_le_sq' (by nlinarith [apply_nonneg ν vt, apply_nonneg ν p, apply_nonneg ν v]) hvt_norm
      have hid : (1 - t) * (ν p) ^ 2 + t * (ν v) ^ 2 - ((1 - t) * ν p + t * ν v) ^ 2
          = t * (1 - t) * (ν p - ν v) ^ 2 := by ring
      have hnn : 0 ≤ t * (1 - t) * (ν p - ν v) ^ 2 :=
        mul_nonneg (mul_nonneg ht0.le (by linarith)) (sq_nonneg _)
      linarith
    have hsub : z - vt = (z - p) - t • (v - p) := by
      simp only [vt, sub_smul, smul_sub, one_smul]
      abel
    have hnorm_sq : ‖z - vt‖ ^ 2 =
        ‖z - p‖ ^ 2 - 2 * t * ⟪z - p, v - p⟫ + t ^ 2 * ‖v - p‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
        mul_pow]
      ring
    have hmin : moreauObj ν μ z p ≤ moreauObj ν μ z vt := moreauProx_isMin ν hμ z vt
    unfold moreauObj at hmin
    rw [hnorm_sq] at hmin
    have hinner : ⟪moreauGrad ν hμ z, v - p⟫ = (1 / μ) * ⟪z - p, v - p⟫ := by
      rw [moreauGrad, inner_smul_left]
      simp [p]
    have hdiv : 0 ≤ t * ((1 / 2 : ℝ) * (ν v) ^ 2 - (1 / 2 : ℝ) * (ν p) ^ 2
        - ⟪moreauGrad ν hμ z, v - p⟫ + (t / (2 * μ)) * ‖v - p‖ ^ 2) := by
      have hterm1 : (1 / (2 * μ)) * (2 * t * ⟪z - p, v - p⟫) = t * ⟪moreauGrad ν hμ z, v - p⟫ := by
        rw [hinner]
        field_simp
      have hterm2 : (1 / (2 * μ)) * (t ^ 2 * ‖v - p‖ ^ 2) = t * ((t / (2 * μ)) * ‖v - p‖ ^ 2) := by
        field_simp
      nlinarith
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (ν v) ^ 2 - (1 / 2 : ℝ) * (ν p) ^ 2
        - ⟪moreauGrad ν hμ z, v - p⟫ + (t / (2 * μ)) * ‖v - p‖ ^ 2 :=
      nonneg_of_mul_nonneg_right hdiv ht0
    linarith
  by_contra hlt
  push_neg at hlt
  set δ := ⟪moreauGrad ν hμ z, v - p⟫ - ((1 / 2 : ℝ) * (ν v) ^ 2 - (1 / 2 : ℝ) * (ν p) ^ 2)
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let t : ℝ := min (1 / 2 : ℝ) (μ * δ / (‖v - p‖ ^ 2 + 1))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (mul_pos hμ hδ) (by positivity))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_le : t ≤ μ * δ / (‖v - p‖ ^ 2 + 1) := min_le_right _ _
  have hcontra := hstep t ht0 ht1
  have hbound : (t / (2 * μ)) * ‖v - p‖ ^ 2 ≤ δ / 2 := by
    have h1 : t * ‖v - p‖ ^ 2 ≤ μ * δ := by
      calc t * ‖v - p‖ ^ 2
          ≤ (μ * δ / (‖v - p‖ ^ 2 + 1)) * ‖v - p‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ht_le (sq_nonneg _)
        _ ≤ (μ * δ / (‖v - p‖ ^ 2 + 1)) * (‖v - p‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (mul_pos hμ hδ).le (by positivity))
        _ = μ * δ := div_mul_cancel₀ _ (by positivity)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

theorem moreau_quad_bounds {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) (z w : Vec d) :
    0 ≤ moreauEnv ν μ w - moreauEnv ν μ z - ⟪moreauGrad ν hμ z, w - z⟫ ∧
    moreauEnv ν μ w - moreauEnv ν μ z - ⟪moreauGrad ν hμ z, w - z⟫
      ≤ (1 / (2 * μ)) * ‖w - z‖ ^ 2 := by
  set pz := moreauProx ν hμ z
  set pw := moreauProx ν hμ w
  constructor
  · rw [moreauEnv_eq_obj_prox ν hμ w, moreauEnv_eq_obj_prox ν hμ z]
    unfold moreauObj
    have hvi := moreau_variational_ineq ν hμ z pw
    have hnorm : ‖w - pw‖ ^ 2 - ‖z - pz‖ ^ 2
        ≥ 2 * ⟪z - pz, (w - pw) - (z - pz)⟫ := by
      have hid : w - pw = (z - pz) + ((w - pw) - (z - pz)) := by abel
      have hsq := norm_add_sq_real (z - pz) ((w - pw) - (z - pz))
      rw [← hid] at hsq
      nlinarith [sq_nonneg ‖(w - pw) - (z - pz)‖]
    have hscaled : (1 / (2 * μ)) * (‖w - pw‖ ^ 2 - ‖z - pz‖ ^ 2)
        ≥ ⟪moreauGrad ν hμ z, (w - pw) - (z - pz)⟫ := by
      have h1 : (1 / (2 * μ)) * (2 * ⟪z - pz, (w - pw) - (z - pz)⟫)
          = ⟪moreauGrad ν hμ z, (w - pw) - (z - pz)⟫ := by
        rw [moreauGrad, inner_smul_left]
        simp only [conj_trivial, pz]
        field_simp
      have h2 := mul_le_mul_of_nonneg_left hnorm (show (0 : ℝ) ≤ 1 / (2 * μ) by positivity)
      linarith
    have hadd : ⟪moreauGrad ν hμ z, pw - pz⟫ + ⟪moreauGrad ν hμ z, (w - pw) - (z - pz)⟫
        = ⟪moreauGrad ν hμ z, w - z⟫ := by
      rw [← inner_add_right]
      congr 1
      abel
    linarith
  · have hle : moreauEnv ν μ w ≤ moreauObj ν μ w pz := moreauEnv_le_obj ν hμ w pz
    rw [moreauEnv_eq_obj_prox ν hμ z]
    unfold moreauObj at hle ⊢
    have hnorm : ‖w - pz‖ ^ 2 = ‖z - pz‖ ^ 2 + 2 * ⟪z - pz, w - z⟫ + ‖w - z‖ ^ 2 := by
      have hid : w - pz = (z - pz) + (w - z) := by abel
      rw [hid, norm_add_sq_real]
    rw [hnorm] at hle
    have hgrad : (1 / (2 * μ)) * (2 * ⟪z - pz, w - z⟫) = ⟪moreauGrad ν hμ z, w - z⟫ := by
      rw [moreauGrad, inner_smul_left]
      simp only [conj_trivial, pz]
      field_simp
    linarith

theorem moreau_grad_lipschitz {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ)
    (z₁ z₂ : Vec d) :
    ‖moreauGrad ν hμ z₁ - moreauGrad ν hμ z₂‖ ≤ (1 / μ) * ‖z₁ - z₂‖ := by
  set p₁ := moreauProx ν hμ z₁
  set p₂ := moreauProx ν hμ z₂
  set g₁ := moreauGrad ν hμ z₁
  set g₂ := moreauGrad ν hμ z₂
  have h1 := moreau_variational_ineq ν hμ z₁ p₂
  have h2 := moreau_variational_ineq ν hμ z₂ p₁
  have hmono : 0 ≤ ⟪g₁ - g₂, p₁ - p₂⟫ := by
    have hid : ⟪g₁ - g₂, p₁ - p₂⟫ = -(⟪g₁, p₂ - p₁⟫ + ⟪g₂, p₁ - p₂⟫) := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    linarith
  have hdecomp : z₁ - z₂ = (p₁ - p₂) + μ • (g₁ - g₂) := by
    have hz₁ : z₁ = p₁ + μ • g₁ := by
      simp only [g₁, moreauGrad, smul_smul, mul_one_div_cancel hμ.ne', one_smul]
      abel
    have hz₂ : z₂ = p₂ + μ • g₂ := by
      simp only [g₂, moreauGrad, smul_smul, mul_one_div_cancel hμ.ne', one_smul]
      abel
    rw [hz₁, hz₂, smul_sub]
    abel
  have hsq : μ ^ 2 * ‖g₁ - g₂‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
    have hexp : ‖z₁ - z₂‖ ^ 2 =
        ‖p₁ - p₂‖ ^ 2 + 2 * μ * ⟪p₁ - p₂, g₁ - g₂⟫ + μ ^ 2 * ‖g₁ - g₂‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hμ, mul_pow]
      ring
    have hcomm : ⟪p₁ - p₂, g₁ - g₂⟫ = ⟪g₁ - g₂, p₁ - p₂⟫ := real_inner_comm _ _
    nlinarith [sq_nonneg ‖p₁ - p₂‖]
  have hmul : μ * ‖g₁ - g₂‖ ≤ ‖z₁ - z₂‖ := by
    have hle : (μ * ‖g₁ - g₂‖) ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by rwa [mul_pow]
    nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg (g₁ - g₂)]
  rw [one_div_mul_eq_div, le_div_iff₀ hμ]
  linarith

lemma moreauGrad_continuous {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) :
    Continuous (moreauGrad ν hμ) := by
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨μ * ε, mul_pos hμ hε, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hlip := moreau_grad_lipschitz ν hμ y x
  have hmul : (1 / μ) * ‖y - x‖ < ε := by
    have := mul_lt_mul_of_pos_left hy (show (0 : ℝ) < 1 / μ by positivity)
    rw [one_div, inv_mul_cancel_left₀ hμ.ne'] at this
    simpa only [one_div] using this
  exact lt_of_le_of_lt hlip hmul

lemma moreauEnv_continuous {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) :
    Continuous (moreauEnv ν μ) := by
  refine Metric.continuous_iff.mpr fun z ε hε => ?_
  let K : ℝ := ‖moreauGrad ν hμ z‖ + 1 / (2 * μ) + 1
  have hK : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun w hw => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hw
  have hw1 : ‖w - z‖ ≤ 1 := (lt_of_lt_of_le hw (min_le_left _ _)).le
  have hwK : ‖w - z‖ < ε / K := lt_of_lt_of_le hw (min_le_right _ _)
  obtain ⟨hlo, hhi⟩ := moreau_quad_bounds ν hμ z w
  have hcs : |⟪moreauGrad ν hμ z, w - z⟫| ≤ ‖moreauGrad ν hμ z‖ * ‖w - z‖ :=
    abs_real_inner_le_norm _ _
  have habs : |moreauEnv ν μ w - moreauEnv ν μ z|
      ≤ ‖moreauGrad ν hμ z‖ * ‖w - z‖ + (1 / (2 * μ)) * ‖w - z‖ ^ 2 := by
    rw [abs_le]
    have hcs1 := (abs_le.mp hcs).1
    have hcs2 := (abs_le.mp hcs).2
    constructor <;> nlinarith [sq_nonneg ‖w - z‖]
  have hsq : ‖w - z‖ ^ 2 ≤ ‖w - z‖ := by nlinarith [norm_nonneg (w - z)]
  have hbound : ‖moreauGrad ν hμ z‖ * ‖w - z‖ + (1 / (2 * μ)) * ‖w - z‖ ^ 2 ≤ K * ‖w - z‖ := by
    have hinv : 0 ≤ 1 / (2 * μ) := by positivity
    nlinarith [norm_nonneg (w - z)]
  have hlt : K * ‖w - z‖ < ε := by
    have := mul_lt_mul_of_pos_left hwK hK
    rwa [mul_div_cancel₀ _ hK.ne'] at this
  exact lt_of_le_of_lt (habs.trans hbound) hlt

lemma moreauEnv_zero {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) :
    moreauEnv ν μ 0 = 0 := by
  apply le_antisymm
  · have h := moreauEnv_le_obj ν hμ 0 0
    unfold moreauObj at h
    simpa using h
  · exact moreauEnv_nonneg ν hμ 0

theorem moreau_homog {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ)
    (t : ℝ) (z : Vec d) :
    moreauEnv ν μ (t • z) = t ^ 2 * moreauEnv ν μ z := by
  by_cases ht : t = 0
  · subst ht
    simp [moreauEnv_zero ν hμ]
  · have hscale : ∀ v : Vec d, moreauObj ν μ (t • z) (t • v) = t ^ 2 * moreauObj ν μ z v := by
      intro v
      unfold moreauObj
      rw [← smul_sub, map_smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      ring
    apply le_antisymm
    · calc moreauEnv ν μ (t • z)
          ≤ moreauObj ν μ (t • z) (t • moreauProx ν hμ z) := moreauEnv_le_obj ν hμ _ _
        _ = t ^ 2 * moreauObj ν μ z (moreauProx ν hμ z) := hscale _
        _ = t ^ 2 * moreauEnv ν μ z := by rw [moreauEnv_eq_obj_prox ν hμ z]
    · have hinv : moreauEnv ν μ z ≤ moreauObj ν μ z (t⁻¹ • moreauProx ν hμ (t • z)) :=
        moreauEnv_le_obj ν hμ z _
      have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg t)
      rw [← hscale (t⁻¹ • moreauProx ν hμ (t • z)), smul_inv_smul₀ ht,
        ← moreauEnv_eq_obj_prox ν hμ (t • z)] at hmul
      exact hmul

theorem moreau_euler {d : ℕ} (ν : Seminorm ℝ (Vec d)) {μ : ℝ} (hμ : 0 < μ) (z : Vec d) :
    ⟪moreauGrad ν hμ z, z⟫ = 2 * moreauEnv ν μ z := by
  have hineq : ∀ ε : ℝ, 0 ≤ ε * (2 * moreauEnv ν μ z - ⟪moreauGrad ν hμ z, z⟫)
      + ε ^ 2 * moreauEnv ν μ z := by
    intro ε
    have hlo := (moreau_quad_bounds ν hμ z ((1 + ε) • z)).1
    rw [moreau_homog ν hμ (1 + ε) z] at hlo
    have hsub : (1 + ε) • z - z = ε • z := by
      rw [add_smul, one_smul]
      abel
    rw [hsub, inner_smul_right] at hlo
    linarith
  set a := 2 * moreauEnv ν μ z - ⟪moreauGrad ν hμ z, z⟫
  by_contra hne
  have ha : a ≠ 0 := by
    intro h0
    apply hne
    linarith
  let ε : ℝ := -a / (2 * (moreauEnv ν μ z + 1))
  have hden : 0 < 2 * (moreauEnv ν μ z + 1) := by linarith [moreauEnv_nonneg ν hμ z]
  have h := hineq ε
  have hcalc : ε * a + ε ^ 2 * moreauEnv ν μ z
      = -(a ^ 2 * (moreauEnv ν μ z + 2)) / (2 * (moreauEnv ν μ z + 1)) ^ 2 := by
    dsimp only [ε]
    field_simp
    ring
  rw [hcalc] at h
  have hnum : 0 < a ^ 2 * (moreauEnv ν μ z + 2) :=
    mul_pos (sq_pos_of_ne_zero ha) (by linarith [moreauEnv_nonneg ν hμ z])
  have hneg : -(a ^ 2 * (moreauEnv ν μ z + 2)) / (2 * (moreauEnv ν μ z + 1)) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (sq_pos_of_pos hden)
  linarith

theorem moreau_norm_equiv {d : ℕ} (ν : Seminorm ℝ (Vec d)) {u μ : ℝ} (hu : 0 < u) (hμ : 0 < μ)
    (hνu : ∀ x : Vec d, ν x ≤ u * ‖x‖) (z : Vec d) :
    (1 / (2 * (1 + u ^ 2 * μ))) * (ν z) ^ 2 ≤ moreauEnv ν μ z ∧
      moreauEnv ν μ z ≤ (1 / 2 : ℝ) * (ν z) ^ 2 := by
  constructor
  · rw [moreauEnv_eq_obj_prox ν hμ z]
    unfold moreauObj
    set v := moreauProx ν hμ z
    have htri : ν z ≤ ν v + u * ‖z - v‖ := by
      have h1 := map_add_le_add ν v (z - v)
      rw [add_sub_cancel] at h1
      linarith [hνu (z - v)]
    have hsq : (ν z) ^ 2 ≤ (ν v + u * ‖z - v‖) ^ 2 :=
      sq_le_sq' (by nlinarith [apply_nonneg ν z, apply_nonneg ν v, norm_nonneg (z - v)]) htri
    have hcs : μ * (ν v + u * ‖z - v‖) ^ 2 ≤ (1 + u ^ 2 * μ) * (μ * (ν v) ^ 2 + ‖z - v‖ ^ 2) := by
      nlinarith [sq_nonneg (u * μ * ν v - ‖z - v‖)]
    have hden : 0 < 2 * (1 + u ^ 2 * μ) := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hden]
    have hrew : ((1 / 2 : ℝ) * (ν v) ^ 2 + (1 / (2 * μ)) * ‖z - v‖ ^ 2) * (2 * (1 + u ^ 2 * μ))
        = (1 + u ^ 2 * μ) * (μ * (ν v) ^ 2 + ‖z - v‖ ^ 2) / μ := by
      field_simp
    rw [hrew, le_div_iff₀ hμ]
    nlinarith
  · have h := moreauEnv_le_obj ν hμ z z
    unfold moreauObj at h
    simpa using h

theorem moreau_cauchy_schwarz {d : ℕ} (ν : Seminorm ℝ (Vec d)) {u μ : ℝ} (hu : 0 < u) (hμ : 0 < μ)
    (hνu : ∀ x : Vec d, ν x ≤ u * ‖x‖) (hν : IsVecNorm ν) (z w : Vec d) :
    |⟪moreauGrad ν hμ z, w⟫| ≤ 2 * Real.sqrt (moreauEnv ν μ z * moreauEnv ν μ w) ∧
      |⟪moreauGrad ν hμ z, w⟫| ≤ Real.sqrt (2 * moreauEnv ν μ z) * ν w := by
  have hquad : ∀ lam : ℝ, 0 ≤ moreauEnv ν μ w * lam ^ 2 - ⟪moreauGrad ν hμ z, w⟫ * lam
      + moreauEnv ν μ z := by
    intro lam
    have hlo := (moreau_quad_bounds ν hμ z (lam • w)).1
    rw [moreau_homog ν hμ lam w, inner_sub_right, inner_smul_right, moreau_euler ν hμ z] at hlo
    linarith
  have hsq : ⟪moreauGrad ν hμ z, w⟫ ^ 2 ≤ 4 * (moreauEnv ν μ z * moreauEnv ν μ w) := by
    by_cases hMw : moreauEnv ν μ w = 0
    · have hνw0 : ν w = 0 := by
        have hlo := (moreau_norm_equiv ν hu hμ hνu w).1
        rw [hMw] at hlo
        have hpos : 0 < 1 / (2 * (1 + u ^ 2 * μ)) := by positivity
        have hsq0 : (ν w) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hlo hpos
        nlinarith [sq_nonneg (ν w), apply_nonneg ν w]
      have hw0 : w = 0 := hν w hνw0
      simp [hw0, moreauEnv_zero ν hμ]
    · have hMw_pos : 0 < moreauEnv ν μ w :=
        lt_of_le_of_ne (moreauEnv_nonneg ν hμ w) (Ne.symm hMw)
      have h := hquad (⟪moreauGrad ν hμ z, w⟫ / (2 * moreauEnv ν μ w))
      have hcalc : moreauEnv ν μ w * (⟪moreauGrad ν hμ z, w⟫ / (2 * moreauEnv ν μ w)) ^ 2
          - ⟪moreauGrad ν hμ z, w⟫ * (⟪moreauGrad ν hμ z, w⟫ / (2 * moreauEnv ν μ w))
          + moreauEnv ν μ z
          = (4 * (moreauEnv ν μ z * moreauEnv ν μ w) - ⟪moreauGrad ν hμ z, w⟫ ^ 2)
            / (4 * moreauEnv ν μ w) := by
        field_simp
        ring
      rw [hcalc] at h
      have hnum : 0 ≤ 4 * (moreauEnv ν μ z * moreauEnv ν μ w) - ⟪moreauGrad ν hμ z, w⟫ ^ 2 := by
        have := mul_nonneg h (show (0 : ℝ) ≤ 4 * moreauEnv ν μ w by positivity)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      linarith
  have hcs1 : |⟪moreauGrad ν hμ z, w⟫| ≤ 2 * Real.sqrt (moreauEnv ν μ z * moreauEnv ν μ w) := by
    have hprod : 0 ≤ moreauEnv ν μ z * moreauEnv ν μ w :=
      mul_nonneg (moreauEnv_nonneg ν hμ z) (moreauEnv_nonneg ν hμ w)
    have h1 : |⟪moreauGrad ν hμ z, w⟫| ^ 2 ≤ (2 * Real.sqrt (moreauEnv ν μ z * moreauEnv ν μ w)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hprod]
      linarith
    nlinarith [abs_nonneg ⟪moreauGrad ν hμ z, w⟫, Real.sqrt_nonneg (moreauEnv ν μ z * moreauEnv ν μ w)]
  refine ⟨hcs1, hcs1.trans ?_⟩
  have hMw_le : moreauEnv ν μ w ≤ (1 / 2 : ℝ) * (ν w) ^ 2 := (moreau_norm_equiv ν hu hμ hνu w).2
  have hprod_le : 4 * (moreauEnv ν μ z * moreauEnv ν μ w) ≤ 2 * moreauEnv ν μ z * (ν w) ^ 2 := by
    nlinarith [moreauEnv_nonneg ν hμ z]
  have hrhs : 2 * Real.sqrt (moreauEnv ν μ z * moreauEnv ν μ w)
      = Real.sqrt (4 * (moreauEnv ν μ z * moreauEnv ν μ w)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
  rw [hrhs]
  calc Real.sqrt (4 * (moreauEnv ν μ z * moreauEnv ν μ w))
      ≤ Real.sqrt (2 * moreauEnv ν μ z * (ν w) ^ 2) := Real.sqrt_le_sqrt hprod_le
    _ = Real.sqrt (2 * moreauEnv ν μ z) * Real.sqrt ((ν w) ^ 2) :=
        Real.sqrt_mul (by linarith [moreauEnv_nonneg ν hμ z]) _
    _ = Real.sqrt (2 * moreauEnv ν μ z) * ν w := by
        rw [Real.sqrt_sq (apply_nonneg ν w)]

theorem moreau_contraction_drift {d : ℕ} (ν : Seminorm ℝ (Vec d)) {u μ κ : ℝ}
    (hu : 0 < u) (hμ : 0 < μ) (hκ : 0 ≤ κ)
    (hνu : ∀ x : Vec d, ν x ≤ u * ‖x‖) (hν : IsVecNorm ν)
    (T₀ : Vec d → Vec d) (hT : ∀ z, ν (T₀ z) ≤ κ * ν z) (z : Vec d) :
    ⟪moreauGrad ν hμ z, T₀ z - z⟫
      ≤ -2 * (1 - κ * Real.sqrt (1 + u ^ 2 * μ)) * moreauEnv ν μ z := by
  have hMz : 0 ≤ moreauEnv ν μ z := moreauEnv_nonneg ν hμ z
  have hq_pos : 0 < 1 + u ^ 2 * μ := by positivity
  have hMT : moreauEnv ν μ (T₀ z) ≤ (κ * Real.sqrt (1 + u ^ 2 * μ)) ^ 2 * moreauEnv ν μ z := by
    have h1 : moreauEnv ν μ (T₀ z) ≤ (1 / 2 : ℝ) * (ν (T₀ z)) ^ 2 :=
      (moreau_norm_equiv ν hu hμ hνu (T₀ z)).2
    have h2 : (ν (T₀ z)) ^ 2 ≤ (κ * ν z) ^ 2 :=
      sq_le_sq' (by nlinarith [apply_nonneg ν (T₀ z), apply_nonneg ν z]) (hT z)
    have h3 : (1 / (2 * (1 + u ^ 2 * μ))) * (ν z) ^ 2 ≤ moreauEnv ν μ z :=
      (moreau_norm_equiv ν hu hμ hνu z).1
    have h4 : (ν z) ^ 2 ≤ 2 * (1 + u ^ 2 * μ) * moreauEnv ν μ z := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h3
      linarith
    rw [mul_pow, Real.sq_sqrt hq_pos.le]
    nlinarith [sq_nonneg κ]
  have hcs := (moreau_cauchy_schwarz ν hu hμ hνu hν z (T₀ z)).1
  have hinner_le : ⟪moreauGrad ν hμ z, T₀ z⟫
      ≤ 2 * (κ * Real.sqrt (1 + u ^ 2 * μ)) * moreauEnv ν μ z := by
    have h1 : ⟪moreauGrad ν hμ z, T₀ z⟫
        ≤ 2 * Real.sqrt (moreauEnv ν μ z * moreauEnv ν μ (T₀ z)) :=
      (le_abs_self _).trans hcs
    have h2 : moreauEnv ν μ z * moreauEnv ν μ (T₀ z)
        ≤ (κ * Real.sqrt (1 + u ^ 2 * μ) * moreauEnv ν μ z) ^ 2 := by
      have : (κ * Real.sqrt (1 + u ^ 2 * μ) * moreauEnv ν μ z) ^ 2
          = moreauEnv ν μ z * ((κ * Real.sqrt (1 + u ^ 2 * μ)) ^ 2 * moreauEnv ν μ z) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hMT hMz
    have h3 : Real.sqrt (moreauEnv ν μ z * moreauEnv ν μ (T₀ z))
        ≤ κ * Real.sqrt (1 + u ^ 2 * μ) * moreauEnv ν μ z := by
      calc Real.sqrt (moreauEnv ν μ z * moreauEnv ν μ (T₀ z))
          ≤ Real.sqrt ((κ * Real.sqrt (1 + u ^ 2 * μ) * moreauEnv ν μ z) ^ 2) :=
            Real.sqrt_le_sqrt h2
        _ = κ * Real.sqrt (1 + u ^ 2 * μ) * moreauEnv ν μ z :=
            Real.sqrt_sq (by positivity)
    linarith
  rw [inner_sub_right, moreau_euler ν hμ z]
  linarith

-- Module 2: Bochner inequality in arbitrary norm, AdmissibleInstance, Markov joint conditional
-- expectation, perturbed-iterate Poisson decomposition, and one-step Moreau-Lyapunov drift.

lemma norm_integral_le_integral_norm_custom {d : ℕ} {β : Type*} [MeasurableSpace β]
    (ρ : Measure β) (ν : Seminorm ℝ (Vec d)) {g : β → Vec d} (hg : Integrable g ρ) :
    ν (∫ y, g y ∂ρ) ≤ ∫ y, ν (g y) ∂ρ := by
  obtain ⟨u, hu, hνu⟩ := seminorm_upper_bound ν
  have hν_int : Integrable (fun y => ν (g y)) ρ := by
    refine Integrable.mono' (hg.norm.const_mul u)
      ((seminorm_continuous ν).comp_aestronglyMeasurable hg.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg ν _)]
    exact hνu (g y)
  set v : Vec d := ∫ y, g y ∂ρ
  by_cases hv : v = 0
  · rw [hv, map_zero]
    exact integral_nonneg fun y => apply_nonneg ν (g y)
  · have hvn : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    let ψ : Vec d →ₗ[ℝ] ℝ := (ν v / ‖v‖ ^ 2) • (innerSL ℝ v).toLinearMap
    let S : Submodule ℝ (Vec d) := Submodule.span ℝ ({v} : Set (Vec d))
    have hψ_le : ∀ x : S, ψ x ≤ ν x := by
      rintro ⟨x, hx⟩
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨t, rfl⟩ := hx
      simp only [ψ, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply,
        smul_eq_mul, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcalc : ν v / ‖v‖ ^ 2 * (t * ‖v‖ ^ 2) = t * ν v := by
        field_simp [hvn.ne']
      rw [hcalc, map_smul_eq_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self t) (apply_nonneg ν v)
    obtain ⟨φ, hφ_ext, hφ_le⟩ := exists_extension_of_le_sublinear (ψ.toPMap S) ν
      (fun c hc x => by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc])
      (fun x y => map_add_le_add ν x y)
      hψ_le
    have hφ_abs : ∀ x : Vec d, ‖φ x‖ ≤ u * ‖x‖ := by
      intro x
      rw [Real.norm_eq_abs, abs_le]
      have h1 : φ x ≤ ν x := hφ_le x
      have h2 : -φ x ≤ ν x := by
        have := hφ_le (-x)
        rwa [map_neg, map_neg_eq_map] at this
      have h3 := hνu x
      constructor <;> linarith
    let φ_clm : Vec d →L[ℝ] ℝ := φ.mkContinuous u hφ_abs
    have hφ_v : φ_clm v = ν v := by
      have hv_mem : v ∈ S := Submodule.subset_span (Set.mem_singleton v)
      have heq : φ v = ψ v := hφ_ext ⟨v, hv_mem⟩
      change φ v = ν v
      rw [heq]
      simp only [ψ, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply,
        smul_eq_mul, real_inner_self_eq_norm_sq]
      exact div_mul_cancel₀ _ hvn.ne'
    have hcomm : φ_clm (∫ y, g y ∂ρ) = ∫ y, φ_clm (g y) ∂ρ :=
      (φ_clm.integral_comp_comm hg).symm
    have hφg_int : Integrable (fun y => φ_clm (g y)) ρ := φ_clm.integrable_comp hg
    calc ν v = φ_clm v := hφ_v.symm
      _ = ∫ y, φ_clm (g y) ∂ρ := hcomm
      _ ≤ ∫ y, ν (g y) ∂ρ := integral_mono hφg_int hν_int (fun y => hφ_le (g y))

def natFiltration {α Ω : Type*} [mα : MeasurableSpace α] [mΩ : MeasurableSpace Ω]
    (Y : ℕ → Ω → α) (hY : ∀ n, Measurable (Y n)) : Filtration ℕ mΩ where
  seq n := ⨆ (k : ℕ) (_ : k ≤ n), MeasurableSpace.comap (Y k) mα
  mono' _ _ hij := biSup_mono fun _ hk => hk.trans hij
  le' _ := iSup₂_le fun k _ => (hY k).comap_le

lemma natFiltration_measurable_Y {α Ω : Type*} [mα : MeasurableSpace α] [mΩ : MeasurableSpace Ω]
    (Y : ℕ → Ω → α) (hY : ∀ n, Measurable (Y n)) {k n : ℕ} (hkn : k ≤ n) :
    Measurable[natFiltration Y hY n] (Y k) := by
  have h1 : Measurable[MeasurableSpace.comap (Y k) mα] (Y k) := comap_measurable (Y k)
  have hle : MeasurableSpace.comap (Y k) mα ≤ natFiltration Y hY n :=
    le_biSup (fun j => MeasurableSpace.comap (Y j) mα) hkn
  exact h1.mono hle le_rfl

def stepSize (a : ℝ) (n : ℕ) : ℝ := a / ((n : ℝ) + 1)

lemma stepSize_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < stepSize a n := by
  unfold stepSize
  positivity

lemma stepSize_le_a {a : ℝ} (ha : 0 < a) (n : ℕ) : stepSize a n ≤ a := by
  unfold stepSize
  exact div_le_self ha.le (by linarith [Nat.cast_nonneg (α := ℝ) n])

lemma stepSize_antitone {a : ℝ} (ha : 0 < a) (n : ℕ) :
    stepSize a (n + 1) ≤ stepSize a n := by
  unfold stepSize
  exact div_le_div_of_nonneg_left ha.le (by positivity) (by push_cast; linarith)

lemma stepSize_sub_bound {a : ℝ} (ha : 0 < a) (n : ℕ) :
    |stepSize a (n + 1) - stepSize a n| ≤ (1 / a) * (stepSize a n) ^ 2 := by
  have hle : stepSize a (n + 1) ≤ stepSize a n := stepSize_antitone ha n
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  unfold stepSize
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
  have hdiff : -(a / ((n + 1 : ℕ) + 1 : ℝ) - a / ((n : ℝ) + 1))
      = a / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    push_cast
    field_simp
    ring
  rw [hdiff]
  have hrhs : (1 / a) * (a / ((n : ℝ) + 1)) ^ 2 = a / ((n : ℝ) + 1) ^ 2 := by
    field_simp
  rw [hrhs]
  exact div_le_div_of_nonneg_left ha.le (by positivity) (by nlinarith)

structure AdmissibleInstance where
  d : ℕ
  ν : Seminorm ℝ (Vec d)
  hν : IsVecNorm ν
  α : Type
  mα : MeasurableSpace α
  P : Kernel α α
  hP_markov : IsMarkovKernel P
  π : Measure α
  hπ_prob : IsProbabilityMeasure π
  Ω : Type
  mΩ : MeasurableSpace Ω
  prob : Measure Ω
  hprob : IsProbabilityMeasure prob
  Y : ℕ → Ω → α
  hY_meas : ∀ n, Measurable (Y n)
  hMarkov : ∀ n (B : Set α), MeasurableSet B →
    prob[(B.indicator (fun _ => (1 : ℝ))) ∘ Y (n + 1) | natFiltration Y hY_meas n]
      =ᵐ[prob] fun ω => (P (Y n ω) B).toReal
  F : Vec d → α → Vec d
  H : Vec d → α → Vec d
  hF_meas : Measurable (Function.uncurry F)
  hH_meas : Measurable (Function.uncurry H)
  κ : ℝ
  a : ℝ
  L_F : ℝ
  B_F : ℝ
  L_H : ℝ
  B_H : ℝ
  θ₀ : Vec d
  θ_star : Vec d
  hκ_pos : 0 < κ
  hκ_lt : κ < 1
  ha_pos : 0 < a
  hmargin : 1 < 2 * a * (1 - κ)
  hLF_nonneg : 0 ≤ L_F
  hBF_nonneg : 0 ≤ B_F
  hLH_nonneg : 0 ≤ L_H
  hBH_nonneg : 0 ≤ B_H
  hF_lip : ∀ θ θ' y, ν (F θ y - F θ' y) ≤ L_F * ν (θ - θ')
  hF_bdd : ∀ y, ν (F θ_star y) ≤ B_F
  hH_lip : ∀ θ θ' y, ν (H θ y - H θ' y) ≤ L_H * ν (θ - θ')
  hH_bdd : ∀ y, ν (H θ_star y) ≤ B_H
  hT_contr : ∀ θ θ', ν ((θ + ∫ y, F θ y ∂π) - (θ' + ∫ y, F θ' y ∂π)) ≤ κ * ν (θ - θ')
  hT_fix : θ_star + ∫ y, F θ_star y ∂π = θ_star
  hPoisson : ∀ θ y, H θ y - ∫ y', H θ y' ∂(P y) = F θ y - ∫ y', F θ y' ∂π

attribute [instance] AdmissibleInstance.mα AdmissibleInstance.hP_markov
  AdmissibleInstance.hπ_prob AdmissibleInstance.mΩ AdmissibleInstance.hprob

namespace AdmissibleInstance

def 𝒢 (I : AdmissibleInstance) : Filtration ℕ I.mΩ :=
  natFiltration I.Y I.hY_meas

def meanField (I : AdmissibleInstance) (θ : Vec I.d) : Vec I.d :=
  ∫ y, I.F θ y ∂I.π

def opT (I : AdmissibleInstance) (θ : Vec I.d) : Vec I.d :=
  θ + I.meanField θ

def iterate (I : AdmissibleInstance) : ℕ → I.Ω → Vec I.d
  | 0, _ => I.θ₀
  | n + 1, ω =>
      I.iterate n ω + stepSize I.a n • I.F (I.iterate n ω) (I.Y n ω)

def x (I : AdmissibleInstance) (n : ℕ) (ω : I.Ω) : Vec I.d :=
  I.iterate n ω - I.θ_star

def F₀ (I : AdmissibleInstance) (v : Vec I.d) (y : I.α) : Vec I.d :=
  I.F (I.θ_star + v) y

def f₀ (I : AdmissibleInstance) (v : Vec I.d) : Vec I.d :=
  I.meanField (I.θ_star + v)

def T₀ (I : AdmissibleInstance) (v : Vec I.d) : Vec I.d :=
  v + I.f₀ v

def H₀ (I : AdmissibleInstance) (v : Vec I.d) (y : I.α) : Vec I.d :=
  I.H (I.θ_star + v) y

def PH₀ (I : AdmissibleInstance) (v : Vec I.d) (y : I.α) : Vec I.d :=
  ∫ y', I.H₀ v y' ∂(I.P y)

lemma x_succ (I : AdmissibleInstance) (n : ℕ) (ω : I.Ω) :
    I.x (n + 1) ω = I.x n ω + stepSize I.a n • I.F₀ (I.x n ω) (I.Y n ω) := by
  simp only [x, iterate, F₀, add_sub_cancel]
  abel

lemma hF₀_meas (I : AdmissibleInstance) : Measurable (Function.uncurry I.F₀) := by
  have hcomp : Function.uncurry I.F₀ = Function.uncurry I.F ∘ fun p : Vec I.d × I.α =>
      (I.θ_star + p.1, p.2) := rfl
  rw [hcomp]
  exact I.hF_meas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)

lemma hH₀_meas (I : AdmissibleInstance) : Measurable (Function.uncurry I.H₀) := by
  have hcomp : Function.uncurry I.H₀ = Function.uncurry I.H ∘ fun p : Vec I.d × I.α =>
      (I.θ_star + p.1, p.2) := rfl
  rw [hcomp]
  exact I.hH_meas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)

lemma hT₀_zero (I : AdmissibleInstance) : I.T₀ 0 = 0 := by
  have hf : I.meanField I.θ_star = 0 := by
    have := I.hT_fix
    unfold meanField
    have h0 : I.θ_star + ∫ y, I.F I.θ_star y ∂I.π = I.θ_star + 0 := by rw [add_zero]; exact this
    exact add_left_cancel h0
  simp [T₀, f₀, hf]

lemma hT₀_contr (I : AdmissibleInstance) (v w : Vec I.d) :
    I.ν (I.T₀ v - I.T₀ w) ≤ I.κ * I.ν (v - w) := by
  have h1 : I.T₀ v - I.T₀ w =
      ((I.θ_star + v) + I.meanField (I.θ_star + v)) -
        ((I.θ_star + w) + I.meanField (I.θ_star + w)) := by
    simp only [T₀, f₀]
    abel
  have h2 : (I.θ_star + v) - (I.θ_star + w) = v - w := by abel
  rw [h1, ← h2]
  exact I.hT_contr (I.θ_star + v) (I.θ_star + w)

lemma hT₀_bound (I : AdmissibleInstance) (v : Vec I.d) :
    I.ν (I.T₀ v) ≤ I.κ * I.ν v := by
  simpa [I.hT₀_zero] using I.hT₀_contr v 0

lemma hf₀_lip (I : AdmissibleInstance) (v w : Vec I.d) :
    I.ν (I.f₀ v - I.f₀ w) ≤ (1 + I.κ) * I.ν (v - w) := by
  have h1 : I.f₀ v - I.f₀ w = (I.T₀ v - I.T₀ w) - (v - w) := by
    simp only [T₀]
    abel
  rw [h1]
  have htri : I.ν ((I.T₀ v - I.T₀ w) - (v - w)) ≤ I.ν (I.T₀ v - I.T₀ w) + I.ν (v - w) := by
    rw [sub_eq_add_neg]
    exact (map_add_le_add I.ν _ _).trans (by rw [map_neg_eq_map])
  linarith [I.hT₀_contr v w]

lemma hf₀_bound (I : AdmissibleInstance) (v : Vec I.d) :
    I.ν (I.f₀ v) ≤ (1 + I.κ) * I.ν v := by
  have hf0 : I.f₀ 0 = 0 := by
    have := I.hT₀_zero
    simp only [T₀, zero_add] at this
    exact this
  simpa [hf0] using I.hf₀_lip v 0

lemma hF₀_bound (I : AdmissibleInstance) (v : Vec I.d) (y : I.α) :
    I.ν (I.F₀ v y) ≤ I.B_F + I.L_F * I.ν v := by
  have h1 : I.F₀ v y = I.F I.θ_star y + (I.F (I.θ_star + v) y - I.F I.θ_star y) := by
    simp only [F₀]
    abel
  rw [h1]
  have htri := map_add_le_add I.ν (I.F I.θ_star y) (I.F (I.θ_star + v) y - I.F I.θ_star y)
  have hlip := I.hF_lip (I.θ_star + v) I.θ_star y
  rw [add_sub_cancel_left] at hlip
  linarith [I.hF_bdd y]

lemma hH₀_lip (I : AdmissibleInstance) (v w : Vec I.d) (y : I.α) :
    I.ν (I.H₀ v y - I.H₀ w y) ≤ I.L_H * I.ν (v - w) := by
  have := I.hH_lip (I.θ_star + v) (I.θ_star + w) y
  rwa [show (I.θ_star + v) - (I.θ_star + w) = v - w by abel] at this

lemma hH₀_bound (I : AdmissibleInstance) (v : Vec I.d) (y : I.α) :
    I.ν (I.H₀ v y) ≤ I.B_H + I.L_H * I.ν v := by
  have h1 : I.H₀ v y = I.H I.θ_star y + (I.H (I.θ_star + v) y - I.H I.θ_star y) := by
    simp only [H₀]
    abel
  rw [h1]
  have htri := map_add_le_add I.ν (I.H I.θ_star y) (I.H (I.θ_star + v) y - I.H I.θ_star y)
  have hlip := I.hH_lip (I.θ_star + v) I.θ_star y
  rw [add_sub_cancel_left] at hlip
  linarith [I.hH_bdd y]

lemma hPoisson₀ (I : AdmissibleInstance) (v : Vec I.d) (y : I.α) :
    I.H₀ v y - I.PH₀ v y = I.F₀ v y - I.f₀ v :=
  I.hPoisson (I.θ_star + v) y

-- Chosen finite-dimensional norm equivalence constants (l, u) and Moreau parameter μ.

def lParam (I : AdmissibleInstance) : ℝ :=
  Classical.choose (exists_norm_equiv I.ν I.hν)

def uParam (I : AdmissibleInstance) : ℝ :=
  Classical.choose (Classical.choose_spec (exists_norm_equiv I.ν I.hν))

lemma norm_equiv_spec (I : AdmissibleInstance) :
    0 < I.lParam ∧ I.lParam ≤ I.uParam ∧
      ∀ v : Vec I.d, I.lParam * ‖v‖ ≤ I.ν v ∧ I.ν v ≤ I.uParam * ‖v‖ :=
  Classical.choose_spec (Classical.choose_spec (exists_norm_equiv I.ν I.hν))

lemma lParam_pos (I : AdmissibleInstance) : 0 < I.lParam := I.norm_equiv_spec.1
lemma lParam_le_uParam (I : AdmissibleInstance) : I.lParam ≤ I.uParam := I.norm_equiv_spec.2.1
lemma uParam_pos (I : AdmissibleInstance) : 0 < I.uParam := lt_of_lt_of_le I.lParam_pos I.lParam_le_uParam

lemma norm_le_div_l (I : AdmissibleInstance) (v : Vec I.d) :
    ‖v‖ ≤ I.ν v / I.lParam := by
  rw [le_div_iff₀ I.lParam_pos, mul_comm]
  exact (I.norm_equiv_spec.2.2 v).1

lemma hH₀_integrable (I : AdmissibleInstance) (v : Vec I.d) (y : I.α) :
    Integrable (fun y' => I.H₀ v y') (I.P y) := by
  have hm : Measurable (fun y' => I.H₀ v y') :=
    I.hH₀_meas.comp ((measurable_const (a := v)).prodMk measurable_id)
  refine Integrable.of_bound hm.aestronglyMeasurable ((I.B_H + I.L_H * I.ν v) / I.lParam) ?_
  filter_upwards with y'
  calc ‖I.H₀ v y'‖ ≤ I.ν (I.H₀ v y') / I.lParam := I.norm_le_div_l _
    _ ≤ (I.B_H + I.L_H * I.ν v) / I.lParam :=
        div_le_div_of_nonneg_right (I.hH₀_bound v y') I.lParam_pos.le

lemma hPH₀_bound (I : AdmissibleInstance) (v : Vec I.d) (y : I.α) :
    I.ν (I.PH₀ v y) ≤ I.B_H + I.L_H * I.ν v := by
  calc I.ν (I.PH₀ v y)
      ≤ ∫ y', I.ν (I.H₀ v y') ∂(I.P y) :=
        norm_integral_le_integral_norm_custom (I.P y) I.ν (I.hH₀_integrable v y)
    _ ≤ ∫ _y', (I.B_H + I.L_H * I.ν v) ∂(I.P y) := by
        refine integral_mono ?_ (integrable_const _) (fun y' => I.hH₀_bound v y')
        refine Integrable.mono' ((I.hH₀_integrable v y).norm.const_mul I.uParam)
          ((seminorm_continuous I.ν).comp_aestronglyMeasurable
            (I.hH₀_integrable v y).aestronglyMeasurable) ?_
        filter_upwards with y'
        rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg I.ν _)]
        exact (I.norm_equiv_spec.2.2 _).2
    _ = I.B_H + I.L_H * I.ν v := by simp

-- Step 1: Deterministic finite-horizon bound sequence U n and adaptedness of x n.

def U (I : AdmissibleInstance) : ℕ → ℝ
  | 0 => I.ν (I.θ₀ - I.θ_star)
  | n + 1 => (1 + stepSize I.a n * I.L_F) * I.U n + stepSize I.a n * I.B_F

lemma U_nonneg (I : AdmissibleInstance) (n : ℕ) : 0 ≤ I.U n := by
  induction n with
  | zero => exact apply_nonneg I.ν _
  | succ n ih =>
    unfold U
    have ha := (stepSize_pos I.ha_pos n).le
    have hLF := I.hLF_nonneg
    have hBF := I.hBF_nonneg
    positivity

lemma x_bound (I : AdmissibleInstance) (n : ℕ) (ω : I.Ω) :
    I.ν (I.x n ω) ≤ I.U n := by
  induction n with
  | zero =>
    simp [x, iterate, U]
  | succ n ih =>
    rw [I.x_succ n ω, U]
    have htri := map_add_le_add I.ν (I.x n ω) (stepSize I.a n • I.F₀ (I.x n ω) (I.Y n ω))
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (stepSize_pos I.ha_pos n)] at htri
    have hF := I.hF₀_bound (I.x n ω) (I.Y n ω)
    have hstep := (stepSize_pos I.ha_pos n).le
    have hLF := I.hLF_nonneg
    have h1 : stepSize I.a n * I.ν (I.F₀ (I.x n ω) (I.Y n ω))
        ≤ stepSize I.a n * (I.B_F + I.L_F * I.ν (I.x n ω)) :=
      mul_le_mul_of_nonneg_left hF hstep
    have h2 : stepSize I.a n * I.L_F * I.ν (I.x n ω) ≤ stepSize I.a n * I.L_F * I.U n :=
      mul_le_mul_of_nonneg_left ih (mul_nonneg hstep hLF)
    linarith

lemma x_measurable (I : AdmissibleInstance) (n : ℕ) :
    Measurable[I.𝒢 n] (I.x n) := by
  induction n with
  | zero =>
    have hconst : I.x 0 = fun _ => I.θ₀ - I.θ_star := rfl
    rw [hconst]
    exact measurable_const
  | succ n ih =>
    have h1 : Measurable[I.𝒢 (n + 1)] (I.x n) := ih.mono (I.𝒢.mono (Nat.le_succ n)) le_rfl
    have hY : Measurable[I.𝒢 (n + 1)] (I.Y n) :=
      natFiltration_measurable_Y I.Y I.hY_meas (Nat.le_succ n)
    have hF : Measurable[I.𝒢 (n + 1)] (fun ω => I.F₀ (I.x n ω) (I.Y n ω)) :=
      I.hF₀_meas.comp (h1.prodMk hY)
    have hstep : I.x (n + 1) = fun ω => I.x n ω + stepSize I.a n • I.F₀ (I.x n ω) (I.Y n ω) := by
      funext ω
      exact I.x_succ n ω
    rw [hstep]
    exact h1.add (hF.const_smul (stepSize I.a n))

-- Functional monotone class proof of joint conditional expectation for the Markov chain.

lemma markov_set_measure (I : AdmissibleInstance) (n : ℕ)
    {A : Set I.Ω} (hA : MeasurableSet[I.𝒢 n] A) {B : Set I.α} (hB : MeasurableSet B) :
    I.prob (A ∩ I.Y (n + 1) ⁻¹' B) = ∫⁻ ω in A, I.P (I.Y n ω) B ∂I.prob := by
  have hA0 : MeasurableSet A := I.𝒢.le n A hA
  have hYB : MeasurableSet (I.Y (n + 1) ⁻¹' B) := I.hY_meas (n + 1) hB
  have h1_lt : I.prob (A ∩ I.Y (n + 1) ⁻¹' B) ≠ ⊤ := measure_ne_top I.prob _
  have h2_lt : (∫⁻ ω in A, I.P (I.Y n ω) B ∂I.prob) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top I.prob A) ?_
    calc ∫⁻ ω in A, I.P (I.Y n ω) B ∂I.prob
        ≤ ∫⁻ _ω in A, (1 : ℝ≥0∞) ∂I.prob := lintegral_mono fun ω => prob_le_one
      _ = I.prob A := by simp
  rw [← ENNReal.toReal_eq_toReal_iff' h1_lt h2_lt]
  have hind_eq : (B.indicator (fun _ => (1 : ℝ))) ∘ I.Y (n + 1) =
      (I.Y (n + 1) ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : I.Y (n + 1) ω ∈ B <;> simp [Set.indicator, h]
  have hint : Integrable ((B.indicator (fun _ => (1 : ℝ))) ∘ I.Y (n + 1)) I.prob := by
    rw [hind_eq]
    exact (integrable_const (1 : ℝ)).indicator hYB
  have hL : (I.prob (A ∩ I.Y (n + 1) ⁻¹' B)).toReal
      = ∫ ω in A, ((B.indicator (fun _ => (1 : ℝ))) ∘ I.Y (n + 1)) ω ∂I.prob := by
    rw [hind_eq, setIntegral_indicator hYB, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Set.inter_comm]
  have hce : ∫ ω in A, ((B.indicator (fun _ => (1 : ℝ))) ∘ I.Y (n + 1)) ω ∂I.prob
      = ∫ ω in A, (I.P (I.Y n ω) B).toReal ∂I.prob := by
    calc ∫ ω in A, ((B.indicator (fun _ => (1 : ℝ))) ∘ I.Y (n + 1)) ω ∂I.prob
        = ∫ ω in A, (I.prob[(B.indicator (fun _ => (1 : ℝ))) ∘ I.Y (n + 1) | I.𝒢 n]) ω ∂I.prob :=
          (setIntegral_condExp (I.𝒢.le n) hint hA).symm
      _ = ∫ ω in A, (I.P (I.Y n ω) B).toReal ∂I.prob :=
          setIntegral_congr_ae hA0 ((I.hMarkov n B hB).mono fun ω hω _ => hω)
  have hR : ∫ ω in A, (I.P (I.Y n ω) B).toReal ∂I.prob = (∫⁻ ω in A, I.P (I.Y n ω) B ∂I.prob).toReal := by
    have hm : AEMeasurable (fun ω => I.P (I.Y n ω) B) (I.prob.restrict A) :=
      ((Kernel.measurable_coe I.P hB).comp (I.hY_meas n)).aemeasurable
    have hfin : ∀ᵐ ω ∂(I.prob.restrict A), I.P (I.Y n ω) B < ⊤ :=
      ae_of_all _ fun ω => lt_of_le_of_lt prob_le_one ENNReal.one_lt_top
    exact integral_toReal hm hfin
  rw [hL, hce, hR]

lemma markov_prod_set_measure (I : AdmissibleInstance) (n : ℕ)
    (X : I.Ω → Vec I.d) (hX : Measurable[I.𝒢 n] X)
    {S : Set (Vec I.d × I.α)} (hS : MeasurableSet S) :
    ∀ {A : Set I.Ω}, MeasurableSet[I.𝒢 n] A →
      I.prob (A ∩ (fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' S)
        = ∫⁻ ω in A, I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' S) ∂I.prob := by
  have hX0 : Measurable X := hX.mono (I.𝒢.le n) le_rfl
  have hpair : Measurable (fun ω => (X ω, I.Y (n + 1) ω)) := hX0.prodMk (I.hY_meas (n + 1))
  have hYn : Measurable[I.𝒢 n] (I.Y n) := natFiltration_measurable_Y I.Y I.hY_meas le_rfl
  have hXYn : Measurable (fun ω => (X ω, I.Y n ω)) :=
    (hX.prodMk hYn).mono (I.𝒢.le n) le_rfl
  have hker_meas : ∀ T : Set (Vec I.d × I.α), MeasurableSet T →
      Measurable (fun ω => I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' T)) := by
    intro T hT
    have h1 : Measurable (fun p : Vec I.d × I.α =>
        ∫⁻ y', T.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, y') ∂((I.P.prodMkLeft (Vec I.d)) p)) := by
      have hf' : Measurable (fun q : (Vec I.d × I.α) × I.α =>
          T.indicator (fun _ => (1 : ℝ≥0∞)) (q.1.1, q.2)) :=
        (measurable_const.indicator hT).comp (measurable_fst.fst.prodMk measurable_snd)
      exact hf'.lintegral_kernel_prod_right'
    have hcomp := h1.comp hXYn
    convert hcomp using 1
    funext ω
    simp only [Function.comp_apply, Kernel.prodMkLeft_apply]
    have hsec : MeasurableSet (Prod.mk (X ω) ⁻¹' T) := measurable_prodMk_left hT
    have hind : (fun y' => T.indicator (fun _ => (1 : ℝ≥0∞)) (X ω, y'))
        = (Prod.mk (X ω) ⁻¹' T).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext y'; by_cases h : (X ω, y') ∈ T <;> simp [Set.indicator, h]
    rw [hind, lintegral_indicator_const hsec, one_mul]
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod
    ?_ ?_ ?_ ?_ S hS
  · intro A _
    simp
  · rintro _ ⟨U, hU, V, hV, rfl⟩ A hA
    have hXU : MeasurableSet[I.𝒢 n] (X ⁻¹' U) := hX hU
    have hAU : MeasurableSet[I.𝒢 n] (A ∩ X ⁻¹' U) := hA.inter hXU
    have hset : A ∩ (fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' (U ×ˢ V)
        = (A ∩ X ⁻¹' U) ∩ I.Y (n + 1) ⁻¹' V := by
      ext ω
      simp [and_assoc]
    rw [hset, I.markov_set_measure n hAU hV]
    have hXU0 : MeasurableSet (X ⁻¹' U) := I.𝒢.le n _ hXU
    rw [Set.inter_comm A (X ⁻¹' U), ← Measure.restrict_restrict hXU0, ← lintegral_indicator hXU0]
    congr 1
    funext ω
    by_cases h : X ω ∈ U
    · have hpre : Prod.mk (X ω) ⁻¹' (U ×ˢ V) = V := by
        ext y'
        simp [h]
      simp [Set.indicator, h, hpre]
    · have hpre : Prod.mk (X ω) ⁻¹' (U ×ˢ V) = ∅ := by
        ext y'
        simp [h]
      simp [Set.indicator, h, hpre]
  · intro T hT ih A hA
    have hA0 : MeasurableSet A := I.𝒢.le n A hA
    have hT_pre : MeasurableSet ((fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' T) := hpair hT
    have hL : I.prob (A ∩ (fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' Tᶜ)
        = I.prob A - I.prob (A ∩ (fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' T) := by
      have hdisj : Disjoint (A ∩ (fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' T)
          (A ∩ (fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' Tᶜ) :=
        disjoint_iff_inter_eq_empty.mpr (by ext ω; simp; tauto)
      have hunion : (A ∩ (fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' T) ∪
          (A ∩ (fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' Tᶜ) = A := by
        ext ω
        simp only [mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
        tauto
      have hsum : I.prob (A ∩ (fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' T)
          + I.prob (A ∩ (fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' Tᶜ) = I.prob A := by
        rw [← measure_union hdisj (hA0.inter hT_pre.compl), hunion]
      rw [← hsum, ENNReal.add_sub_cancel_left (measure_ne_top I.prob _)]
    have hR : ∫⁻ ω in A, I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' Tᶜ) ∂I.prob
        = I.prob A - ∫⁻ ω in A, I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' T) ∂I.prob := by
      have hpt : ∀ ω, I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' Tᶜ)
          = 1 - I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' T) := by
        intro ω
        have hsec : MeasurableSet (Prod.mk (X ω) ⁻¹' T) := measurable_prodMk_left hT
        have hcompl : Prod.mk (X ω) ⁻¹' Tᶜ = (Prod.mk (X ω) ⁻¹' T)ᶜ := rfl
        rw [hcompl, measure_compl hsec (measure_ne_top _ _), measure_univ]
      simp_rw [hpt]
      have hfin : (∫⁻ ω in A, I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' T) ∂I.prob) ≠ ⊤ := by
        refine ne_top_of_le_ne_top (measure_ne_top I.prob A) ?_
        calc ∫⁻ ω in A, I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' T) ∂I.prob
            ≤ ∫⁻ _ω in A, (1 : ℝ≥0∞) ∂I.prob := lintegral_mono fun ω => prob_le_one
          _ = I.prob A := by simp
      rw [lintegral_sub (hker_meas T hT) hfin (ae_of_all _ fun ω => prob_le_one)]
      simp
    rw [hL, hR, ih hA]
  · intro f hdisj hf ih A hA
    have hA0 : MeasurableSet A := I.𝒢.le n A hA
    have hL : I.prob (A ∩ (fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' (⋃ i, f i))
        = ∑' i, I.prob (A ∩ (fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' (f i)) := by
      rw [preimage_iUnion, inter_iUnion]
      refine measure_iUnion ?_ (fun i => hA0.inter (hpair (hf i)))
      intro i j hij
      exact (hdisj hij).preimage (fun ω => (X ω, I.Y (n + 1) ω)) |>.mono inter_subset_right inter_subset_right
    have hR : ∫⁻ ω in A, I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' (⋃ i, f i)) ∂I.prob
        = ∑' i, ∫⁻ ω in A, I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' (f i)) ∂I.prob := by
      have hpt : ∀ ω, I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' (⋃ i, f i))
          = ∑' i, I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' (f i)) := by
        intro ω
        rw [preimage_iUnion]
        exact measure_iUnion (fun i j hij => (hdisj hij).preimage (Prod.mk (X ω)))
          (fun i => measurable_prodMk_left (hf i))
      simp_rw [hpt]
      exact lintegral_tsum fun i => (hker_meas (f i) (hf i)).aemeasurable
    rw [hL, hR]
    congr 1
    funext i
    exact ih i hA

lemma markov_prod_lintegral (I : AdmissibleInstance) (n : ℕ)
    (X : I.Ω → Vec I.d) (hX : Measurable[I.𝒢 n] X)
    {A : Set I.Ω} (hA : MeasurableSet[I.𝒢 n] A)
    (g : Vec I.d × I.α → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω in A, g (X ω, I.Y (n + 1) ω) ∂I.prob
      = ∫⁻ ω in A, (∫⁻ y', g (X ω, y') ∂(I.P (I.Y n ω))) ∂I.prob := by
  have hX0 : Measurable X := hX.mono (I.𝒢.le n) le_rfl
  have hpair : Measurable (fun ω => (X ω, I.Y (n + 1) ω)) := hX0.prodMk (I.hY_meas (n + 1))
  have hYn : Measurable[I.𝒢 n] (I.Y n) := natFiltration_measurable_Y I.Y I.hY_meas le_rfl
  have hXYn : Measurable (fun ω => (X ω, I.Y n ω)) :=
    (hX.prodMk hYn).mono (I.𝒢.le n) le_rfl
  have hker_lint_meas : ∀ f : Vec I.d × I.α → ℝ≥0∞, Measurable f →
      Measurable (fun ω => ∫⁻ y', f (X ω, y') ∂(I.P (I.Y n ω))) := by
    intro f hf
    have h1 : Measurable (fun p : Vec I.d × I.α =>
        ∫⁻ y', f (p.1, y') ∂((I.P.prodMkLeft (Vec I.d)) p)) := by
      have hf' : Measurable (fun q : (Vec I.d × I.α) × I.α => f (q.1.1, q.2)) :=
        hf.comp (measurable_fst.fst.prodMk measurable_snd)
      exact hf'.lintegral_kernel_prod_right'
    simpa [Kernel.prodMkLeft_apply] using h1.comp hXYn
  have hsimple : ∀ s : SimpleFunc (Vec I.d × I.α) ℝ≥0∞,
      ∫⁻ ω in A, s (X ω, I.Y (n + 1) ω) ∂I.prob
        = ∫⁻ ω in A, (∫⁻ y', s (X ω, y') ∂(I.P (I.Y n ω))) ∂I.prob := by
    intro s
    refine SimpleFunc.induction ?_ ?_ s
    · intro c T hT
      have h1 : ∀ ω, SimpleFunc.piecewise T hT (SimpleFunc.const (Vec I.d × I.α) c)
            (SimpleFunc.const (Vec I.d × I.α) 0) (X ω, I.Y (n + 1) ω)
          = ((fun ω => (X ω, I.Y (n + 1) ω)) ⁻¹' T).indicator (fun _ => c) ω := by
        intro ω
        by_cases h : (X ω, I.Y (n + 1) ω) ∈ T <;> simp [SimpleFunc.piecewise_apply, Set.indicator, h]
      have h2 : ∀ ω, ∫⁻ y',
            SimpleFunc.piecewise T hT (SimpleFunc.const (Vec I.d × I.α) c)
              (SimpleFunc.const (Vec I.d × I.α) 0) (X ω, y') ∂(I.P (I.Y n ω))
          = c * I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' T) := by
        intro ω
        have hsec : MeasurableSet (Prod.mk (X ω) ⁻¹' T) := measurable_prodMk_left hT
        have hpt : (fun y' =>
            SimpleFunc.piecewise T hT (SimpleFunc.const (Vec I.d × I.α) c)
              (SimpleFunc.const (Vec I.d × I.α) 0) (X ω, y'))
            = (Prod.mk (X ω) ⁻¹' T).indicator (fun _ => c) := by
          funext y'
          by_cases h : (X ω, y') ∈ T <;> simp [SimpleFunc.piecewise_apply, Set.indicator, h]
        rw [hpt, lintegral_indicator_const hsec]
      simp_rw [h1, h2]
      rw [lintegral_indicator_const (hpair hT), Measure.restrict_apply (hpair hT), Set.inter_comm,
        I.markov_prod_set_measure n X hX hT hA, lintegral_const_mul c]
      have hker : Measurable (fun ω => I.P (I.Y n ω) (Prod.mk (X ω) ⁻¹' T)) := by
        have hm := hker_lint_meas (T.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hT)
        convert hm using 1
        funext ω
        have hsec : MeasurableSet (Prod.mk (X ω) ⁻¹' T) := measurable_prodMk_left hT
        have hind : (fun y' => T.indicator (fun _ => (1 : ℝ≥0∞)) (X ω, y'))
            = (Prod.mk (X ω) ⁻¹' T).indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext y'; by_cases h : (X ω, y') ∈ T <;> simp [Set.indicator, h]
        rw [hind, lintegral_indicator_const hsec, one_mul]
      exact hker
    · intro f₁ f₂ _ hf₁ hf₂
      have hL : ∫⁻ ω in A, (f₁ + f₂) (X ω, I.Y (n + 1) ω) ∂I.prob
          = ∫⁻ ω in A, f₁ (X ω, I.Y (n + 1) ω) ∂I.prob
            + ∫⁻ ω in A, f₂ (X ω, I.Y (n + 1) ω) ∂I.prob :=
        lintegral_add_left (f₁.measurable.comp hpair) _
      have hR : ∫⁻ ω in A, (∫⁻ y', (f₁ + f₂) (X ω, y') ∂(I.P (I.Y n ω))) ∂I.prob
          = ∫⁻ ω in A, (∫⁻ y', f₁ (X ω, y') ∂(I.P (I.Y n ω))) ∂I.prob
            + ∫⁻ ω in A, (∫⁻ y', f₂ (X ω, y') ∂(I.P (I.Y n ω))) ∂I.prob := by
        have hpt : ∀ ω, ∫⁻ y', (f₁ + f₂) (X ω, y') ∂(I.P (I.Y n ω))
            = (∫⁻ y', f₁ (X ω, y') ∂(I.P (I.Y n ω)))
              + (∫⁻ y', f₂ (X ω, y') ∂(I.P (I.Y n ω))) := fun ω =>
          lintegral_add_left (f₁.measurable.comp measurable_prodMk_left) _
        simp_rw [hpt]
        exact lintegral_add_left (hker_lint_meas f₁ f₁.measurable) _
      rw [hL, hR, hf₁, hf₂]
  have hsup : ∀ p, ⨆ k, (SimpleFunc.eapprox g k p) = g p := fun p =>
    SimpleFunc.iSup_eapprox_apply hg p
  have hmono : Monotone (SimpleFunc.eapprox g) := SimpleFunc.monotone_eapprox g
  calc ∫⁻ ω in A, g (X ω, I.Y (n + 1) ω) ∂I.prob
      = ∫⁻ ω in A, ⨆ k, SimpleFunc.eapprox g k (X ω, I.Y (n + 1) ω) ∂I.prob := by
        simp_rw [hsup]
    _ = ⨆ k, ∫⁻ ω in A, SimpleFunc.eapprox g k (X ω, I.Y (n + 1) ω) ∂I.prob :=
        lintegral_iSup (fun k => (SimpleFunc.eapprox g k).measurable.comp hpair)
          (fun k₁ k₂ hk ω => hmono hk _)
    _ = ⨆ k, ∫⁻ ω in A, (∫⁻ y', SimpleFunc.eapprox g k (X ω, y') ∂(I.P (I.Y n ω))) ∂I.prob := by
        congr 1; funext k; exact hsimple _
    _ = ∫⁻ ω in A, ⨆ k, (∫⁻ y', SimpleFunc.eapprox g k (X ω, y') ∂(I.P (I.Y n ω))) ∂I.prob :=
        (lintegral_iSup (fun k => hker_lint_meas _ (SimpleFunc.eapprox g k).measurable)
          (fun k₁ k₂ hk ω => lintegral_mono fun y' => hmono hk _)).symm
    _ = ∫⁻ ω in A, (∫⁻ y', g (X ω, y') ∂(I.P (I.Y n ω))) ∂I.prob := by
        congr 1; funext ω
        have hinner := lintegral_iSup (μ := I.P (I.Y n ω))
          (f := fun k y' => SimpleFunc.eapprox g k (X ω, y'))
          (fun k => (SimpleFunc.eapprox g k).measurable.comp measurable_prodMk_left)
          (fun k₁ k₂ hk y' => hmono hk _)
        rw [← hinner]
        simp_rw [hsup]

lemma markov_condExp_joint (I : AdmissibleInstance) (n : ℕ)
    (X : I.Ω → Vec I.d) (hX : Measurable[I.𝒢 n] X)
    (h : Vec I.d × I.α → ℝ) (hh_meas : Measurable h)
    (C : ℝ) (hh_bdd : ∀ p, |h p| ≤ C) :
    I.prob[fun ω => h (X ω, I.Y (n + 1) ω) | I.𝒢 n]
      =ᵐ[I.prob] fun ω => ∫ y', h (X ω, y') ∂(I.P (I.Y n ω)) := by
  have hX0 : Measurable X := hX.mono (I.𝒢.le n) le_rfl
  have hpair : Measurable (fun ω => (X ω, I.Y (n + 1) ω)) := hX0.prodMk (I.hY_meas (n + 1))
  have hYn : Measurable[I.𝒢 n] (I.Y n) := natFiltration_measurable_Y I.Y I.hY_meas le_rfl
  have hXYn_gn : Measurable[I.𝒢 n] (fun ω => (X ω, I.Y n ω)) := hX.prodMk hYn
  have hf_int : Integrable (fun ω => h (X ω, I.Y (n + 1) ω)) I.prob := by
    refine Integrable.of_bound (hh_meas.comp hpair).aestronglyMeasurable C ?_
    filter_upwards with ω
    simpa [Real.norm_eq_abs] using hh_bdd _
  have hr_sm : StronglyMeasurable[I.𝒢 n] (fun ω => ∫ y', h (X ω, y') ∂(I.P (I.Y n ω))) := by
    have h1 : StronglyMeasurable (fun p : Vec I.d × I.α =>
        ∫ y', h (p.1, y') ∂((I.P.prodMkLeft (Vec I.d)) p)) := by
      have hh' : StronglyMeasurable (fun q : (Vec I.d × I.α) × I.α => h (q.1.1, q.2)) :=
        (hh_meas.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
      exact hh'.integral_kernel_prod_right'
    simpa [Kernel.prodMkLeft_apply] using h1.comp_measurable hXYn_gn
  have hr_bdd : ∀ ω, |∫ y', h (X ω, y') ∂(I.P (I.Y n ω))| ≤ C := by
    intro ω
    have hsec : Integrable (fun y' => h (X ω, y')) (I.P (I.Y n ω)) := by
      refine Integrable.of_bound
        (hh_meas.comp measurable_prodMk_left).aestronglyMeasurable C ?_
      filter_upwards with y'
      simpa [Real.norm_eq_abs] using hh_bdd _
    calc |∫ y', h (X ω, y') ∂(I.P (I.Y n ω))|
        ≤ ∫ y', |h (X ω, y')| ∂(I.P (I.Y n ω)) := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun y' => h (X ω, y')) (μ := I.P (I.Y n ω))
      _ ≤ ∫ _y', C ∂(I.P (I.Y n ω)) := integral_mono hsec.abs (integrable_const C) (fun y' => hh_bdd _)
      _ = C := by simp
  have hr_int : Integrable (fun ω => ∫ y', h (X ω, y') ∂(I.P (I.Y n ω))) I.prob := by
    refine Integrable.of_bound (hr_sm.mono (I.𝒢.le n)).aestronglyMeasurable C ?_
    filter_upwards with ω
    simpa [Real.norm_eq_abs] using hr_bdd ω
  refine (ae_eq_condExp_of_forall_setIntegral_eq (I.𝒢.le n) hf_int
    (fun s _ _ => hr_int.integrableOn) ?_ hr_sm.aestronglyMeasurable).symm
  intro A hA _
  have hshift_nonneg : ∀ p, 0 ≤ h p + C := fun p => by linarith [(abs_le.mp (hh_bdd p)).1]
  have hshift_meas : Measurable (fun p => ENNReal.ofReal (h p + C)) :=
    ENNReal.measurable_ofReal.comp (hh_meas.add measurable_const)
  have hlint := I.markov_prod_lintegral n X hX hA (fun p => ENNReal.ofReal (h p + C)) hshift_meas
  have hL_int : IntegrableOn (fun ω => h (X ω, I.Y (n + 1) ω) + C) A I.prob :=
    (hf_int.add (integrable_const C)).integrableOn
  have hR_int : IntegrableOn (fun ω => (∫ y', h (X ω, y') ∂(I.P (I.Y n ω))) + C) A I.prob :=
    (hr_int.add (integrable_const C)).integrableOn
  have hL_eq : ENNReal.ofReal (∫ ω in A, (h (X ω, I.Y (n + 1) ω) + C) ∂I.prob)
      = ∫⁻ ω in A, ENNReal.ofReal (h (X ω, I.Y (n + 1) ω) + C) ∂I.prob :=
    ofReal_integral_eq_lintegral_ofReal hL_int (ae_of_all _ fun ω => hshift_nonneg _)
  have hR_inner : ∀ ω, ∫⁻ y', ENNReal.ofReal (h (X ω, y') + C) ∂(I.P (I.Y n ω))
      = ENNReal.ofReal ((∫ y', h (X ω, y') ∂(I.P (I.Y n ω))) + C) := by
    intro ω
    have hsec : Integrable (fun y' => h (X ω, y')) (I.P (I.Y n ω)) := by
      refine Integrable.of_bound
        (hh_meas.comp measurable_prodMk_left).aestronglyMeasurable C ?_
      filter_upwards with y'
      simpa [Real.norm_eq_abs] using hh_bdd _
    have hadd : (∫ y', h (X ω, y') ∂(I.P (I.Y n ω))) + C
        = ∫ y', (h (X ω, y') + C) ∂(I.P (I.Y n ω)) := by
      rw [integral_add hsec (integrable_const C), integral_const, measureReal_univ_eq_one,
        one_smul]
    rw [hadd]
    exact (ofReal_integral_eq_lintegral_ofReal (hsec.add (integrable_const C))
      (ae_of_all _ fun y' => hshift_nonneg _)).symm
  have hR_eq : ENNReal.ofReal (∫ ω in A, ((∫ y', h (X ω, y') ∂(I.P (I.Y n ω))) + C) ∂I.prob)
      = ∫⁻ ω in A, ENNReal.ofReal ((∫ y', h (X ω, y') ∂(I.P (I.Y n ω))) + C) ∂I.prob :=
    ofReal_integral_eq_lintegral_ofReal hR_int (ae_of_all _ fun ω => by
      change (0 : ℝ) ≤ (∫ y', h (X ω, y') ∂(I.P (I.Y n ω))) + C
      linarith [(abs_le.mp (hr_bdd ω)).1])
  have hofReal : ENNReal.ofReal (∫ ω in A, ((∫ y', h (X ω, y') ∂(I.P (I.Y n ω))) + C) ∂I.prob)
      = ENNReal.ofReal (∫ ω in A, (h (X ω, I.Y (n + 1) ω) + C) ∂I.prob) := by
    rw [hR_eq, hL_eq, hlint]
    congr 1; funext ω; exact (hR_inner ω).symm
  have hsum_eq : ∫ ω in A, ((∫ y', h (X ω, y') ∂(I.P (I.Y n ω))) + C) ∂I.prob
      = ∫ ω in A, (h (X ω, I.Y (n + 1) ω) + C) ∂I.prob := by
    have h1 : 0 ≤ ∫ ω in A, ((∫ y', h (X ω, y') ∂(I.P (I.Y n ω))) + C) ∂I.prob :=
      integral_nonneg fun ω => by
        change (0 : ℝ) ≤ (∫ y', h (X ω, y') ∂(I.P (I.Y n ω))) + C
        linarith [(abs_le.mp (hr_bdd ω)).1]
    have h2 : 0 ≤ ∫ ω in A, (h (X ω, I.Y (n + 1) ω) + C) ∂I.prob :=
      integral_nonneg fun ω => hshift_nonneg _
    exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).mp hofReal
  rw [integral_add hr_int.integrableOn (integrable_const C).integrableOn,
    integral_add hf_int.integrableOn (integrable_const C).integrableOn] at hsum_eq
  linarith

-- Explicit deterministic parameters for Moreau smoothing and Lemma 2.

def κStar (I : AdmissibleInstance) : ℝ :=
  (I.κ + (1 - 1 / (2 * I.a))) / 2

lemma κStar_bounds (I : AdmissibleInstance) :
    I.κ < I.κStar ∧ I.κStar < 1 - 1 / (2 * I.a) ∧ I.κStar < 1 := by
  have ha := I.ha_pos
  have h1 : I.κ < 1 - 1 / (2 * I.a) := by
    have hm := I.hmargin
    have hdiv : 1 / (2 * I.a) < 1 - I.κ := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have h2 : 0 < 1 / (2 * I.a) := by positivity
  unfold κStar
  refine ⟨by linarith, by linarith, by linarith⟩

def μParam (I : AdmissibleInstance) : ℝ :=
  ((I.κStar / I.κ) ^ 2 - 1) / (I.uParam ^ 2)

lemma μParam_pos (I : AdmissibleInstance) : 0 < I.μParam := by
  unfold μParam
  have hratio : 1 < I.κStar / I.κ := by
    rw [one_lt_div I.hκ_pos]
    exact I.κStar_bounds.1
  have hnum : 0 < (I.κStar / I.κ) ^ 2 - 1 := by nlinarith
  exact div_pos hnum (sq_pos_of_pos I.uParam_pos)

def qParam (I : AdmissibleInstance) : ℝ :=
  Real.sqrt (1 + I.uParam ^ 2 * I.μParam)

lemma qParam_eq (I : AdmissibleInstance) : I.qParam = I.κStar / I.κ := by
  unfold qParam μParam
  have hu : I.uParam ^ 2 ≠ 0 := (sq_pos_of_pos I.uParam_pos).ne'
  rw [mul_div_cancel₀ _ hu, add_sub_cancel]
  exact Real.sqrt_sq (div_pos (lt_trans I.hκ_pos I.κStar_bounds.1) I.hκ_pos).le

lemma qParam_gt_one (I : AdmissibleInstance) : 1 < I.qParam := by
  rw [I.qParam_eq, one_lt_div I.hκ_pos]
  exact I.κStar_bounds.1

def cParam (I : AdmissibleInstance) : ℝ :=
  2 * I.a * (1 - I.κ * I.qParam)

lemma cParam_gt_one (I : AdmissibleInstance) : 1 < I.cParam := by
  unfold cParam
  rw [I.qParam_eq, mul_div_cancel₀ _ I.hκ_pos.ne']
  have hlt := I.κStar_bounds.2.1
  have ha := I.ha_pos
  have hsub : 1 / (2 * I.a) < 1 - I.κStar := by linarith
  have hmul := mul_lt_mul_of_pos_left hsub (show (0 : ℝ) < 2 * I.a by positivity)
  rwa [mul_one_div_cancel (by positivity)] at hmul

def M (I : AdmissibleInstance) (v : Vec I.d) : ℝ :=
  moreauEnv I.ν I.μParam v

def gradM (I : AdmissibleInstance) (v : Vec I.d) : Vec I.d :=
  moreauGrad I.ν I.μParam_pos v

def z (I : AdmissibleInstance) (n : ℕ) (ω : I.Ω) : Vec I.d :=
  I.x n ω + stepSize I.a n • I.H₀ (I.x n ω) (I.Y n ω)

def V (I : AdmissibleInstance) (n : ℕ) (ω : I.Ω) : ℝ :=
  I.M (I.z n ω)

def martDiff (I : AdmissibleInstance) (n : ℕ) (ω : I.Ω) : Vec I.d :=
  I.H₀ (I.x n ω) (I.Y (n + 1) ω) - I.PH₀ (I.x n ω) (I.Y n ω)

def xiStep (I : AdmissibleInstance) (n : ℕ) (ω : I.Ω) : ℝ :=
  stepSize I.a n * ⟪I.gradM (I.z n ω), I.martDiff n ω⟫

def remStep (I : AdmissibleInstance) (n : ℕ) (ω : I.Ω) : Vec I.d :=
  stepSize I.a n • (I.f₀ (I.x n ω) - I.f₀ (I.z n ω))
    + (stepSize I.a (n + 1) - stepSize I.a n) • I.H₀ (I.x n ω) (I.Y (n + 1) ω)
    + stepSize I.a (n + 1) • (I.H₀ (I.x (n + 1) ω) (I.Y (n + 1) ω) - I.H₀ (I.x n ω) (I.Y (n + 1) ω))

def deltaStep (I : AdmissibleInstance) (n : ℕ) (ω : I.Ω) : Vec I.d :=
  stepSize I.a n • I.f₀ (I.z n ω) + stepSize I.a n • I.martDiff n ω + I.remStep n ω

lemma perturbed_iterate_eq (I : AdmissibleInstance) (n : ℕ) (ω : I.Ω) :
    I.z (n + 1) ω = I.z n ω + I.deltaStep n ω := by
  have hPois := I.hPoisson₀ (I.x n ω) (I.Y n ω)
  have hF_eq : I.F₀ (I.x n ω) (I.Y n ω)
      = I.f₀ (I.x n ω) + I.H₀ (I.x n ω) (I.Y n ω) - I.PH₀ (I.x n ω) (I.Y n ω) := by
    have h1 := eq_add_of_sub_eq hPois.symm
    rw [h1]
    abel
  simp only [z, deltaStep, martDiff, remStep, I.x_succ n ω, hF_eq]
  simp only [smul_add, smul_sub, sub_smul]
  abel

lemma z_measurable (I : AdmissibleInstance) (n : ℕ) :
    Measurable[I.𝒢 n] (I.z n) := by
  have hx := I.x_measurable n
  have hY : Measurable[I.𝒢 n] (I.Y n) := natFiltration_measurable_Y I.Y I.hY_meas le_rfl
  have hH : Measurable[I.𝒢 n] (fun ω => I.H₀ (I.x n ω) (I.Y n ω)) :=
    I.hH₀_meas.comp (hx.prodMk hY)
  exact hx.add (hH.const_smul (stepSize I.a n))

lemma V_measurable (I : AdmissibleInstance) (n : ℕ) :
    Measurable[I.𝒢 n] (I.V n) :=
  (moreauEnv_continuous I.ν I.μParam_pos).measurable.comp (I.z_measurable n)

lemma V_nonneg (I : AdmissibleInstance) (n : ℕ) (ω : I.Ω) :
    0 ≤ I.V n ω :=
  moreauEnv_nonneg I.ν I.μParam_pos _

lemma gradM_z_measurable (I : AdmissibleInstance) (n : ℕ) :
    Measurable[I.𝒢 n] (fun ω => I.gradM (I.z n ω)) :=
  (moreauGrad_continuous I.ν I.μParam_pos).measurable.comp (I.z_measurable n)

lemma z_bound (I : AdmissibleInstance) (n : ℕ) (ω : I.Ω) :
    I.ν (I.z n ω) ≤ I.U n + stepSize I.a n * (I.B_H + I.L_H * I.U n) := by
  unfold z
  have htri := map_add_le_add I.ν (I.x n ω) (stepSize I.a n • I.H₀ (I.x n ω) (I.Y n ω))
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (stepSize_pos I.ha_pos n)] at htri
  have hx := I.x_bound n ω
  have hH := I.hH₀_bound (I.x n ω) (I.Y n ω)
  have hstep := (stepSize_pos I.ha_pos n).le
  have hLH := I.hLH_nonneg
  have h1 : stepSize I.a n * I.ν (I.H₀ (I.x n ω) (I.Y n ω))
      ≤ stepSize I.a n * (I.B_H + I.L_H * I.ν (I.x n ω)) :=
    mul_le_mul_of_nonneg_left hH hstep
  have h2 : stepSize I.a n * I.L_H * I.ν (I.x n ω) ≤ stepSize I.a n * I.L_H * I.U n :=
    mul_le_mul_of_nonneg_left hx (mul_nonneg hstep hLH)
  linarith

lemma V_bound (I : AdmissibleInstance) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, I.V n ω ≤ C := by
  let Cz := I.U n + stepSize I.a n * (I.B_H + I.L_H * I.U n)
  have hCz : 0 ≤ Cz := by
    have := I.U_nonneg n
    have := (stepSize_pos I.ha_pos n).le
    have := I.hBH_nonneg
    have := I.hLH_nonneg
    positivity
  refine ⟨(1 / 2 : ℝ) * Cz ^ 2, by positivity, fun ω => ?_⟩
  have hle : I.V n ω ≤ (1 / 2 : ℝ) * (I.ν (I.z n ω)) ^ 2 :=
    (moreau_norm_equiv I.ν I.uParam_pos I.μParam_pos (fun v => (I.norm_equiv_spec.2.2 v).2) _).2
  have hz : I.ν (I.z n ω) ≤ Cz := I.z_bound n ω
  have hsq : (I.ν (I.z n ω)) ^ 2 ≤ Cz ^ 2 :=
    sq_le_sq' (by linarith [apply_nonneg I.ν (I.z n ω)]) hz
  linarith

lemma V_integrable (I : AdmissibleInstance) (n : ℕ) :
    Integrable (I.V n) I.prob := by
  obtain ⟨C, hC, hbdd⟩ := I.V_bound n
  refine Integrable.of_bound ((I.V_measurable n).mono (I.𝒢.le n) le_rfl).aestronglyMeasurable C ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (I.V_nonneg n ω)]
  exact hbdd ω

lemma gradM_z_bound (I : AdmissibleInstance) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖I.gradM (I.z n ω)‖ ≤ C := by
  let Cz := I.U n + stepSize I.a n * (I.B_H + I.L_H * I.U n)
  have hCz : 0 ≤ Cz := by
    have := I.U_nonneg n
    have := (stepSize_pos I.ha_pos n).le
    have := I.hBH_nonneg
    have := I.hLH_nonneg
    positivity
  refine ⟨‖I.gradM 0‖ + (1 / I.μParam) * (Cz / I.lParam), by
    have := I.μParam_pos
    have := I.lParam_pos
    positivity, fun ω => ?_⟩
  have hlip : ‖I.gradM (I.z n ω) - I.gradM 0‖ ≤ (1 / I.μParam) * ‖I.z n ω‖ := by
    simpa [gradM] using moreau_grad_lipschitz I.ν I.μParam_pos (I.z n ω) 0
  have htri : ‖I.gradM (I.z n ω)‖ ≤ ‖I.gradM 0‖ + ‖I.gradM (I.z n ω) - I.gradM 0‖ := by
    have := norm_add_le (I.gradM 0) (I.gradM (I.z n ω) - I.gradM 0)
    rwa [add_sub_cancel] at this
  have hzn : ‖I.z n ω‖ ≤ Cz / I.lParam :=
    (I.norm_le_div_l (I.z n ω)).trans (div_le_div_of_nonneg_right (I.z_bound n ω) I.lParam_pos.le)
  have hinv : 0 ≤ 1 / I.μParam := by have := I.μParam_pos; positivity
  nlinarith

lemma xiStep_integrable_and_bound (I : AdmissibleInstance) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ ω, |I.xiStep n ω| ≤ C) ∧ Integrable (I.xiStep n) I.prob := by
  obtain ⟨Cg, hCg, hg_bdd⟩ := I.gradM_z_bound n
  let Cm : ℝ := 2 * (I.B_H + I.L_H * I.U n) / I.lParam
  have hCm : 0 ≤ Cm := by
    have := I.hBH_nonneg; have := I.hLH_nonneg; have := I.U_nonneg n; have := I.lParam_pos
    positivity
  have hM_bdd : ∀ ω, ‖I.martDiff n ω‖ ≤ Cm := by
    intro ω
    have htri : I.ν (I.martDiff n ω) ≤ 2 * (I.B_H + I.L_H * I.U n) := by
      unfold martDiff
      have h1 : I.ν (I.H₀ (I.x n ω) (I.Y (n + 1) ω) - I.PH₀ (I.x n ω) (I.Y n ω))
          ≤ I.ν (I.H₀ (I.x n ω) (I.Y (n + 1) ω)) + I.ν (I.PH₀ (I.x n ω) (I.Y n ω)) := by
        simpa [sub_eq_add_neg, map_neg_eq_map] using
          map_add_le_add I.ν (I.H₀ (I.x n ω) (I.Y (n + 1) ω)) (-(I.PH₀ (I.x n ω) (I.Y n ω)))
      have h2 := I.hH₀_bound (I.x n ω) (I.Y (n + 1) ω)
      have h3 := I.hPH₀_bound (I.x n ω) (I.Y n ω)
      have hx := I.x_bound n ω
      have hLH := I.hLH_nonneg
      nlinarith
    exact (I.norm_le_div_l _).trans (div_le_div_of_nonneg_right htri I.lParam_pos.le)
  have hxi_bdd : ∀ ω, |I.xiStep n ω| ≤ stepSize I.a n * (Cg * Cm) := by
    intro ω
    unfold xiStep
    rw [abs_mul, abs_of_pos (stepSize_pos I.ha_pos n)]
    have hcs : |⟪I.gradM (I.z n ω), I.martDiff n ω⟫|
        ≤ ‖I.gradM (I.z n ω)‖ * ‖I.martDiff n ω‖ := abs_real_inner_le_norm _ _
    have hmul : ‖I.gradM (I.z n ω)‖ * ‖I.martDiff n ω‖ ≤ Cg * Cm :=
      mul_le_mul (hg_bdd ω) (hM_bdd ω) (norm_nonneg _) hCg
    exact mul_le_mul_of_nonneg_left (hcs.trans hmul) (stepSize_pos I.ha_pos n).le
  have hPH_meas : Measurable (fun ω => I.PH₀ (I.x n ω) (I.Y n ω)) := by
    have hsm : StronglyMeasurable (fun p : Vec I.d × I.α =>
        ∫ y', I.H₀ p.1 y' ∂((I.P.prodMkLeft (Vec I.d)) p)) := by
      have hh' : StronglyMeasurable (fun q : (Vec I.d × I.α) × I.α => I.H₀ q.1.1 q.2) :=
        (I.hH₀_meas.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
      exact hh'.integral_kernel_prod_right'
    have hXY : Measurable (fun ω => (I.x n ω, I.Y n ω)) :=
      ((I.x_measurable n).mono (I.𝒢.le n) le_rfl).prodMk (I.hY_meas n)
    simpa [PH₀, Kernel.prodMkLeft_apply] using hsm.measurable.comp hXY
  have hM_meas : Measurable (I.martDiff n) :=
    (I.hH₀_meas.comp (((I.x_measurable n).mono (I.𝒢.le n) le_rfl).prodMk (I.hY_meas (n + 1)))).sub
      hPH_meas
  have hxi_meas : Measurable (I.xiStep n) := by
    unfold xiStep
    exact measurable_const.mul
      (continuous_inner.measurable.comp
        (((I.gradM_z_measurable n).mono (I.𝒢.le n) le_rfl).prodMk hM_meas))
  refine ⟨stepSize I.a n * (Cg * Cm),
    mul_nonneg (stepSize_pos I.ha_pos n).le (mul_nonneg hCg hCm), hxi_bdd, ?_⟩
  refine Integrable.of_bound hxi_meas.aestronglyMeasurable (stepSize I.a n * (Cg * Cm)) ?_
  filter_upwards with ω
  simpa [Real.norm_eq_abs] using hxi_bdd ω

lemma xiStep_condExp_zero (I : AdmissibleInstance) (n : ℕ) :
    I.prob[I.xiStep n | I.𝒢 n] =ᵐ[I.prob] 0 := by
  obtain ⟨Cg, hCg, hg_bdd⟩ := I.gradM_z_bound n
  let Ccoord : ℝ := (I.B_H + I.L_H * I.U n) / I.lParam
  have hCcoord : 0 ≤ Ccoord := by
    have := I.hBH_nonneg; have := I.hLH_nonneg; have := I.U_nonneg n; have := I.lParam_pos
    positivity
  have hterm : ∀ i : Fin I.d,
      I.prob[fun ω => (stepSize I.a n * (I.gradM (I.z n ω)) i) * (I.martDiff n ω) i | I.𝒢 n]
        =ᵐ[I.prob] 0 := by
    intro i
    let proj_i : Vec I.d →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin I.d => ℝ) i
    let h_i : Vec I.d × I.α → ℝ := fun p => if I.ν p.1 ≤ I.U n then (I.H₀ p.1 p.2) i else 0
    have hh_meas : Measurable h_i := by
      have hset : MeasurableSet {p : Vec I.d × I.α | I.ν p.1 ≤ I.U n} :=
        measurableSet_le ((seminorm_continuous I.ν).measurable.comp measurable_fst) measurable_const
      exact Measurable.ite hset (proj_i.continuous.measurable.comp I.hH₀_meas) measurable_const
    have hh_bdd : ∀ p, |h_i p| ≤ Ccoord := by
      intro p
      dsimp only [h_i]
      split_ifs with hp
      · have h1 : |(I.H₀ p.1 p.2) i| ≤ ‖I.H₀ p.1 p.2‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (I.H₀ p.1 p.2) i
        have h2 : ‖I.H₀ p.1 p.2‖ ≤ I.ν (I.H₀ p.1 p.2) / I.lParam := I.norm_le_div_l _
        have h3 : I.ν (I.H₀ p.1 p.2) ≤ I.B_H + I.L_H * I.U n := by
          have := I.hH₀_bound p.1 p.2
          have := I.hLH_nonneg
          nlinarith
        exact h1.trans (h2.trans (div_le_div_of_nonneg_right h3 I.lParam_pos.le))
      · simpa using hCcoord
    have hce_h := I.markov_condExp_joint n (I.x n) (I.x_measurable n) h_i hh_meas Ccoord hh_bdd
    have hfun_eq : (fun ω => h_i (I.x n ω, I.Y (n + 1) ω))
        = fun ω => (I.H₀ (I.x n ω) (I.Y (n + 1) ω)) i := by
      funext ω
      simp [h_i, I.x_bound n ω]
    have hph_eq : (fun ω => ∫ y', h_i (I.x n ω, y') ∂(I.P (I.Y n ω)))
        = fun ω => (I.PH₀ (I.x n ω) (I.Y n ω)) i := by
      funext ω
      have h1 : (fun y' => h_i (I.x n ω, y')) = fun y' => proj_i (I.H₀ (I.x n ω) y') := by
        funext y'
        simp [h_i, I.x_bound n ω, proj_i]
      rw [h1, proj_i.integral_comp_comm (I.hH₀_integrable (I.x n ω) (I.Y n ω))]
      rfl
    rw [hfun_eq, hph_eq] at hce_h
    have hH_int : Integrable (fun ω => (I.H₀ (I.x n ω) (I.Y (n + 1) ω)) i) I.prob := by
      rw [← hfun_eq]
      refine Integrable.of_bound
        (hh_meas.comp (((I.x_measurable n).mono (I.𝒢.le n) le_rfl).prodMk (I.hY_meas (n + 1)))).aestronglyMeasurable
        Ccoord ?_
      filter_upwards with ω
      simpa [Real.norm_eq_abs] using hh_bdd _
    have hPH_sm : StronglyMeasurable[I.𝒢 n] (fun ω => (I.PH₀ (I.x n ω) (I.Y n ω)) i) := by
      rw [← hph_eq]
      have h1 : StronglyMeasurable (fun p : Vec I.d × I.α =>
          ∫ y', h_i (p.1, y') ∂((I.P.prodMkLeft (Vec I.d)) p)) := by
        have hh' : StronglyMeasurable (fun q : (Vec I.d × I.α) × I.α => h_i (q.1.1, q.2)) :=
          (hh_meas.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
        exact hh'.integral_kernel_prod_right'
      have hYn : Measurable[I.𝒢 n] (I.Y n) := natFiltration_measurable_Y I.Y I.hY_meas le_rfl
      simpa [Kernel.prodMkLeft_apply] using h1.comp_measurable ((I.x_measurable n).prodMk hYn)
    have hPH_int : Integrable (fun ω => (I.PH₀ (I.x n ω) (I.Y n ω)) i) I.prob := by
      refine Integrable.of_bound (hPH_sm.mono (I.𝒢.le n)).aestronglyMeasurable Ccoord ?_
      filter_upwards with ω
      have h1 : |(I.PH₀ (I.x n ω) (I.Y n ω)) i| ≤ ‖I.PH₀ (I.x n ω) (I.Y n ω)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (I.PH₀ (I.x n ω) (I.Y n ω)) i
      have h2 := I.norm_le_div_l (I.PH₀ (I.x n ω) (I.Y n ω))
      have h3 : I.ν (I.PH₀ (I.x n ω) (I.Y n ω)) ≤ I.B_H + I.L_H * I.U n := by
        have := I.hPH₀_bound (I.x n ω) (I.Y n ω)
        have := I.x_bound n ω
        have := I.hLH_nonneg
        nlinarith
      rw [Real.norm_eq_abs]
      exact h1.trans (h2.trans (div_le_div_of_nonneg_right h3 I.lParam_pos.le))
    have hdiff_ce : I.prob[fun ω => (I.martDiff n ω) i | I.𝒢 n] =ᵐ[I.prob] 0 := by
      have hsub_eq : (fun ω => (I.martDiff n ω) i) =
          (fun ω => (I.H₀ (I.x n ω) (I.Y (n + 1) ω)) i) -
            (fun ω => (I.PH₀ (I.x n ω) (I.Y n ω)) i) := by
        funext ω
        simp [martDiff]
      rw [hsub_eq]
      filter_upwards [condExp_sub hH_int hPH_int (I.𝒢 n), hce_h] with ω hsub hce
      rw [hsub, condExp_of_stronglyMeasurable (I.𝒢.le n) hPH_sm hPH_int]
      simp [hce]
    let g_i : I.Ω → ℝ := fun ω => stepSize I.a n * (I.gradM (I.z n ω)) i
    have hg_sm : StronglyMeasurable[I.𝒢 n] g_i :=
      (measurable_const.mul (proj_i.continuous.measurable.comp (I.gradM_z_measurable n))).stronglyMeasurable
    have hg_bdd' : ∀ ω, |g_i ω| ≤ stepSize I.a n * Cg := by
      intro ω
      dsimp only [g_i]
      rw [abs_mul, abs_of_pos (stepSize_pos I.ha_pos n)]
      have h1 : |(I.gradM (I.z n ω)) i| ≤ ‖I.gradM (I.z n ω)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (I.gradM (I.z n ω)) i
      exact mul_le_mul_of_nonneg_left (h1.trans (hg_bdd ω)) (stepSize_pos I.ha_pos n).le
    have hM_int : Integrable (fun ω => (I.martDiff n ω) i) I.prob := by
      have hsub_eq : (fun ω => (I.martDiff n ω) i) =
          (fun ω => (I.H₀ (I.x n ω) (I.Y (n + 1) ω)) i) -
            (fun ω => (I.PH₀ (I.x n ω) (I.Y n ω)) i) := by
        funext ω; simp [martDiff]
      rw [hsub_eq]
      exact hH_int.sub hPH_int
    have hprod_int : Integrable (fun ω => g_i ω * (I.martDiff n ω) i) I.prob := by
      refine Integrable.mono' (hM_int.norm.const_mul (stepSize I.a n * Cg))
        ((hg_sm.mono (I.𝒢.le n)).aestronglyMeasurable.mul hM_int.aestronglyMeasurable) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hg_bdd' ω) (abs_nonneg _)
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_sm hprod_int hM_int, hdiff_ce]
      with ω hmul h0
    change (I.prob[g_i * (fun ω => I.martDiff n ω i) | I.𝒢 n]) ω = 0
    rw [hmul, Pi.mul_apply, h0, Pi.zero_apply, mul_zero]
  have hxi_sum : I.xiStep n = ∑ i : Fin I.d,
      fun ω => (stepSize I.a n * (I.gradM (I.z n ω)) i) * (I.martDiff n ω) i := by
    funext ω
    simp only [xiStep, Finset.sum_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [star_trivial]
    change stepSize I.a n * ((I.martDiff n ω) i * (I.gradM (I.z n ω)) i)
        = stepSize I.a n * (I.gradM (I.z n ω)) i * (I.martDiff n ω) i
    ring
  rw [hxi_sum]
  have hterm_int : ∀ i ∈ (Finset.univ : Finset (Fin I.d)),
      Integrable (fun ω => (stepSize I.a n * (I.gradM (I.z n ω)) i) * (I.martDiff n ω) i) I.prob := by
    intro i _
    let proj_i : Vec I.d →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin I.d => ℝ) i
    have hsm1 : StronglyMeasurable (fun ω => stepSize I.a n * (I.gradM (I.z n ω)) i) :=
      (measurable_const.mul (proj_i.continuous.measurable.comp
        ((I.gradM_z_measurable n).mono (I.𝒢.le n) le_rfl))).stronglyMeasurable
    have hPH_meas : Measurable (fun ω => I.PH₀ (I.x n ω) (I.Y n ω)) := by
      have hsm : StronglyMeasurable (fun p : Vec I.d × I.α =>
          ∫ y', I.H₀ p.1 y' ∂((I.P.prodMkLeft (Vec I.d)) p)) := by
        have hh' : StronglyMeasurable (fun q : (Vec I.d × I.α) × I.α => I.H₀ q.1.1 q.2) :=
          (I.hH₀_meas.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
        exact hh'.integral_kernel_prod_right'
      have hXY : Measurable (fun ω => (I.x n ω, I.Y n ω)) :=
        ((I.x_measurable n).mono (I.𝒢.le n) le_rfl).prodMk (I.hY_meas n)
      simpa [PH₀, Kernel.prodMkLeft_apply] using hsm.measurable.comp hXY
    have hM_meas : Measurable (fun ω => (I.martDiff n ω) i) :=
      proj_i.continuous.measurable.comp
        ((I.hH₀_meas.comp (((I.x_measurable n).mono (I.𝒢.le n) le_rfl).prodMk (I.hY_meas (n + 1)))).sub
          hPH_meas)
    refine Integrable.of_bound
      (hsm1.aestronglyMeasurable.mul hM_meas.aestronglyMeasurable)
      (stepSize I.a n * Cg * (2 * Ccoord)) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stepSize_pos I.ha_pos n)]
    have h1 : |(I.gradM (I.z n ω)) i| ≤ Cg :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (I.gradM (I.z n ω)) i : _ ≤ _).trans
        (hg_bdd ω)
    have h2 : |(I.martDiff n ω) i| ≤ 2 * Ccoord := by
      have hm1 : |(I.martDiff n ω) i| ≤ ‖I.martDiff n ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (I.martDiff n ω) i
      have hm2 : I.ν (I.martDiff n ω) ≤ 2 * (I.B_H + I.L_H * I.U n) := by
        unfold martDiff
        have ha1 : I.ν (I.H₀ (I.x n ω) (I.Y (n + 1) ω) - I.PH₀ (I.x n ω) (I.Y n ω))
            ≤ I.ν (I.H₀ (I.x n ω) (I.Y (n + 1) ω)) + I.ν (I.PH₀ (I.x n ω) (I.Y n ω)) := by
          simpa [sub_eq_add_neg, map_neg_eq_map] using
            map_add_le_add I.ν (I.H₀ (I.x n ω) (I.Y (n + 1) ω)) (-(I.PH₀ (I.x n ω) (I.Y n ω)))
        have ha2 := I.hH₀_bound (I.x n ω) (I.Y (n + 1) ω)
        have ha3 := I.hPH₀_bound (I.x n ω) (I.Y n ω)
        have hx := I.x_bound n ω
        have hLH := I.hLH_nonneg
        nlinarith
      have hm3 := (I.norm_le_div_l (I.martDiff n ω)).trans
        (div_le_div_of_nonneg_right hm2 I.lParam_pos.le)
      have hrew : 2 * (I.B_H + I.L_H * I.U n) / I.lParam = 2 * Ccoord := by
        dsimp only [Ccoord]; ring
      linarith
    have hstep := (stepSize_pos I.ha_pos n).le
    have hleft : stepSize I.a n * |(I.gradM (I.z n ω)) i| ≤ stepSize I.a n * Cg :=
      mul_le_mul_of_nonneg_left h1 hstep
    exact mul_le_mul hleft h2 (abs_nonneg _) (mul_nonneg hstep hCg)
  have hsum_ce := condExp_finset_sum hterm_int (I.𝒢 n)
  have hall : ∀ᵐ ω ∂I.prob, ∀ i : Fin I.d,
      (I.prob[fun ω => (stepSize I.a n * (I.gradM (I.z n ω)) i) * (I.martDiff n ω) i | I.𝒢 n]) ω = 0 :=
    ae_all_iff.mpr hterm
  filter_upwards [hsum_ce, hall] with ω hs ha
  rw [hs, Finset.sum_apply]
  simp [ha]

-- Explicit Lemma 2 constants (using E₀, E₁ for increment constants to avoid colliding with U n).

def N₀ (I : AdmissibleInstance) : ℕ :=
  max 1 (Nat.ceil (2 * I.a * I.L_H))

def A₁ (I : AdmissibleInstance) : ℝ := 2 * Real.sqrt 2 * I.qParam
def M₀ (I : AdmissibleInstance) : ℝ := 2 * (I.B_H + 2 * I.a * I.B_H * I.L_H)
def M₁ (I : AdmissibleInstance) : ℝ := 2 * I.L_H * I.A₁
def R_const (I : AdmissibleInstance) : ℝ := (1 + I.κ + 1 / I.a) * I.B_H + I.L_H * I.B_F
def R_lin (I : AdmissibleInstance) : ℝ := (1 + I.κ + 1 / I.a) * I.L_H + I.L_H * I.L_F
def R₀ (I : AdmissibleInstance) : ℝ := I.R_const + 2 * I.a * I.B_H * I.R_lin
def R₁ (I : AdmissibleInstance) : ℝ := I.R_lin * I.A₁
def E₀ (I : AdmissibleInstance) : ℝ := I.M₀ + I.a * I.R₀
def E₁ (I : AdmissibleInstance) : ℝ := (1 + I.κ) * I.qParam * Real.sqrt 2 + I.M₁ + I.a * I.R₁
def C_const (I : AdmissibleInstance) : ℝ := I.a ^ 2 * (I.R₀ / 2 + I.E₀ ^ 2 / (I.μParam * I.lParam ^ 2))
def C_lin (I : AdmissibleInstance) : ℝ := I.a ^ 2 * (I.R₀ + Real.sqrt 2 * I.R₁ + I.E₁ ^ 2 / (I.μParam * I.lParam ^ 2))
def KParam (I : AdmissibleInstance) : ℝ := max I.C_const I.C_lin
def cPrime (I : AdmissibleInstance) : ℝ := (I.cParam + 1) / 2
def δParam (I : AdmissibleInstance) : ℝ := (I.cParam - 1) / 2
def N₁ (I : AdmissibleInstance) : ℕ := max (max I.N₀ (Nat.ceil (I.KParam / I.δParam))) (Nat.ceil I.cPrime + 1)
def BParam (I : AdmissibleInstance) : ℝ := max (I.a * Real.sqrt 2 * (I.M₀ + I.M₁)) 1

lemma cPrime_gt_one (I : AdmissibleInstance) : 1 < I.cPrime := by
  unfold cPrime; linarith [I.cParam_gt_one]

lemma δParam_pos (I : AdmissibleInstance) : 0 < I.δParam := by
  unfold δParam; linarith [I.cParam_gt_one]

lemma BParam_ge_one (I : AdmissibleInstance) : 1 ≤ I.BParam := le_max_right _ _
lemma BParam_pos (I : AdmissibleInstance) : 0 < I.BParam := lt_of_lt_of_le zero_lt_one I.BParam_ge_one

lemma KParam_nonneg (I : AdmissibleInstance) : 0 ≤ I.KParam := by
  have h1 : 0 ≤ I.R₀ := by
    unfold R₀ R_const R_lin
    have := I.hκ_pos; have := I.ha_pos; have := I.hBH_nonneg; have := I.hLH_nonneg
    have := I.hBF_nonneg; have := I.hLF_nonneg
    positivity
  have h2 : 0 ≤ I.C_const := by
    unfold C_const
    have := I.μParam_pos; have := I.lParam_pos
    positivity
  exact h2.trans (le_max_left _ _)

lemma N₀_le_N₁ (I : AdmissibleInstance) : I.N₀ ≤ I.N₁ :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma stepSize_mul_LH_le_half (I : AdmissibleInstance) {n : ℕ} (hn : I.N₀ ≤ n) :
    stepSize I.a n * I.L_H ≤ 1 / 2 := by
  have hceil : (Nat.ceil (2 * I.a * I.L_H) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right 1 _).trans hn
  have h2 : 2 * I.a * I.L_H ≤ (n : ℝ) + 1 := by
    have := Nat.le_ceil (2 * I.a * I.L_H)
    linarith
  unfold stepSize
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

lemma norm_z_le_sqrt_V (I : AdmissibleInstance) (n : ℕ) (ω : I.Ω) :
    I.ν (I.z n ω) ≤ I.qParam * Real.sqrt (2 * I.V n ω) := by
  have hlo := (moreau_norm_equiv I.ν I.uParam_pos I.μParam_pos
    (fun v => (I.norm_equiv_spec.2.2 v).2) (I.z n ω)).1
  have hq_sq : I.qParam ^ 2 = 1 + I.uParam ^ 2 * I.μParam := by
    unfold qParam
    exact Real.sq_sqrt (by have := I.uParam_pos; have := I.μParam_pos; positivity)
  have hsq : (I.ν (I.z n ω)) ^ 2 ≤ (I.qParam * Real.sqrt (2 * I.V n ω)) ^ 2 := by
    rw [mul_pow, hq_sq, Real.sq_sqrt (by linarith [I.V_nonneg n ω])]
    change (I.ν (I.z n ω)) ^ 2 ≤ (1 + I.uParam ^ 2 * I.μParam) * (2 * moreauEnv I.ν I.μParam (I.z n ω))
    have hden : 0 < 2 * (1 + I.uParam ^ 2 * I.μParam) := by
      have := I.uParam_pos; have := I.μParam_pos; positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hden] at hlo
    linarith
  have hprod_nn : 0 ≤ I.qParam * Real.sqrt (2 * I.V n ω) :=
    mul_nonneg (by linarith [I.qParam_gt_one]) (Real.sqrt_nonneg _)
  nlinarith [apply_nonneg I.ν (I.z n ω)]

lemma x_le_sqrt_V (I : AdmissibleInstance) {n : ℕ} (hn : I.N₀ ≤ n) (ω : I.Ω) :
    I.ν (I.x n ω) ≤ 2 * I.a * I.B_H + I.A₁ * Real.sqrt (I.V n ω) := by
  have hx_eq : I.x n ω = I.z n ω - stepSize I.a n • I.H₀ (I.x n ω) (I.Y n ω) := by
    simp only [z]; abel
  have htri : I.ν (I.x n ω) ≤ I.ν (I.z n ω) + stepSize I.a n * I.ν (I.H₀ (I.x n ω) (I.Y n ω)) := by
    conv_lhs => rw [hx_eq]
    have h1 := map_add_le_add I.ν (I.z n ω) (-(stepSize I.a n • I.H₀ (I.x n ω) (I.Y n ω)))
    rw [← sub_eq_add_neg, map_neg_eq_map, map_smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (stepSize_pos I.ha_pos n)] at h1
    exact h1
  have hH := I.hH₀_bound (I.x n ω) (I.Y n ω)
  have hstep := (stepSize_pos I.ha_pos n).le
  have hstep_a := stepSize_le_a I.ha_pos n
  have hLH := I.stepSize_mul_LH_le_half hn
  have h1 : I.ν (I.x n ω) ≤ I.ν (I.z n ω) + stepSize I.a n * I.B_H + (1 / 2 : ℝ) * I.ν (I.x n ω) := by
    have hmul : stepSize I.a n * I.ν (I.H₀ (I.x n ω) (I.Y n ω))
        ≤ stepSize I.a n * (I.B_H + I.L_H * I.ν (I.x n ω)) :=
      mul_le_mul_of_nonneg_left hH hstep
    have h2 : stepSize I.a n * (I.L_H * I.ν (I.x n ω)) ≤ (1 / 2 : ℝ) * I.ν (I.x n ω) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hLH (apply_nonneg I.ν _)
    linarith
  have h2 : I.ν (I.x n ω) ≤ 2 * I.ν (I.z n ω) + 2 * I.a * I.B_H := by
    have hBH := I.hBH_nonneg
    nlinarith
  have hz := I.norm_z_le_sqrt_V n ω
  have hsqrt : Real.sqrt (2 * I.V n ω) = Real.sqrt 2 * Real.sqrt (I.V n ω) :=
    Real.sqrt_mul (by norm_num) _
  unfold A₁
  rw [hsqrt] at hz
  linarith

lemma martDiff_bound (I : AdmissibleInstance) {n : ℕ} (hn : I.N₀ ≤ n) (ω : I.Ω) :
    I.ν (I.martDiff n ω) ≤ I.M₀ + I.M₁ * Real.sqrt (I.V n ω) := by
  have htri : I.ν (I.martDiff n ω) ≤ I.ν (I.H₀ (I.x n ω) (I.Y (n + 1) ω))
      + I.ν (I.PH₀ (I.x n ω) (I.Y n ω)) := by
    unfold martDiff
    simpa [sub_eq_add_neg, map_neg_eq_map] using
      map_add_le_add I.ν (I.H₀ (I.x n ω) (I.Y (n + 1) ω)) (-(I.PH₀ (I.x n ω) (I.Y n ω)))
  have h1 := I.hH₀_bound (I.x n ω) (I.Y (n + 1) ω)
  have h2 := I.hPH₀_bound (I.x n ω) (I.Y n ω)
  have hx := I.x_le_sqrt_V hn ω
  have hLH := I.hLH_nonneg
  unfold M₀ M₁
  nlinarith

lemma remStep_bound (I : AdmissibleInstance) {n : ℕ} (hn : I.N₀ ≤ n) (ω : I.Ω) :
    I.ν (I.remStep n ω) ≤ (stepSize I.a n) ^ 2 * (I.R₀ + I.R₁ * Real.sqrt (I.V n ω)) := by
  unfold remStep
  have hstep_pos := stepSize_pos I.ha_pos n
  have hstep1_pos := stepSize_pos I.ha_pos (n + 1)
  have hstep_anti := stepSize_antitone I.ha_pos n
  have htri1 := map_add_le_add I.ν
    (stepSize I.a n • (I.f₀ (I.x n ω) - I.f₀ (I.z n ω))
      + (stepSize I.a (n + 1) - stepSize I.a n) • I.H₀ (I.x n ω) (I.Y (n + 1) ω))
    (stepSize I.a (n + 1) • (I.H₀ (I.x (n + 1) ω) (I.Y (n + 1) ω) - I.H₀ (I.x n ω) (I.Y (n + 1) ω)))
  have htri2 := map_add_le_add I.ν
    (stepSize I.a n • (I.f₀ (I.x n ω) - I.f₀ (I.z n ω)))
    ((stepSize I.a (n + 1) - stepSize I.a n) • I.H₀ (I.x n ω) (I.Y (n + 1) ω))
  have ht1 : I.ν (stepSize I.a n • (I.f₀ (I.x n ω) - I.f₀ (I.z n ω)))
      ≤ (stepSize I.a n) ^ 2 * ((1 + I.κ) * (I.B_H + I.L_H * I.ν (I.x n ω))) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hstep_pos]
    have hlip := I.hf₀_lip (I.x n ω) (I.z n ω)
    have hxz : I.x n ω - I.z n ω = -(stepSize I.a n • I.H₀ (I.x n ω) (I.Y n ω)) := by
      simp only [z]; abel
    rw [hxz, map_neg_eq_map, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hstep_pos] at hlip
    have hH := I.hH₀_bound (I.x n ω) (I.Y n ω)
    have hκ := I.hκ_pos
    have h1 := mul_le_mul_of_nonneg_left hlip hstep_pos.le
    have h2 : stepSize I.a n * ((1 + I.κ) * (stepSize I.a n * I.ν (I.H₀ (I.x n ω) (I.Y n ω))))
        ≤ stepSize I.a n * ((1 + I.κ) * (stepSize I.a n * (I.B_H + I.L_H * I.ν (I.x n ω)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH hstep_pos.le) (by linarith))
        hstep_pos.le
    have h3 : stepSize I.a n * ((1 + I.κ) * (stepSize I.a n * (I.B_H + I.L_H * I.ν (I.x n ω))))
        = (stepSize I.a n) ^ 2 * ((1 + I.κ) * (I.B_H + I.L_H * I.ν (I.x n ω))) := by ring
    linarith
  have ht2 : I.ν ((stepSize I.a (n + 1) - stepSize I.a n) • I.H₀ (I.x n ω) (I.Y (n + 1) ω))
      ≤ (stepSize I.a n) ^ 2 * ((1 / I.a) * (I.B_H + I.L_H * I.ν (I.x n ω))) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    have hsub := stepSize_sub_bound I.ha_pos n
    have hH := I.hH₀_bound (I.x n ω) (I.Y (n + 1) ω)
    have hnn := apply_nonneg I.ν (I.H₀ (I.x n ω) (I.Y (n + 1) ω))
    have h1 := mul_le_mul hsub hH hnn (by have := I.ha_pos; positivity)
    linarith
  have ht3 : I.ν (stepSize I.a (n + 1) •
        (I.H₀ (I.x (n + 1) ω) (I.Y (n + 1) ω) - I.H₀ (I.x n ω) (I.Y (n + 1) ω)))
      ≤ (stepSize I.a n) ^ 2 * (I.L_H * (I.B_F + I.L_F * I.ν (I.x n ω))) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hstep1_pos]
    have hlip := I.hH₀_lip (I.x (n + 1) ω) (I.x n ω) (I.Y (n + 1) ω)
    have hdx : I.x (n + 1) ω - I.x n ω = stepSize I.a n • I.F₀ (I.x n ω) (I.Y n ω) := by
      rw [I.x_succ n ω]; abel
    rw [hdx, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hstep_pos] at hlip
    have hF := I.hF₀_bound (I.x n ω) (I.Y n ω)
    have hLH := I.hLH_nonneg
    have h1 : stepSize I.a (n + 1) * (I.L_H * (stepSize I.a n * I.ν (I.F₀ (I.x n ω) (I.Y n ω))))
        ≤ stepSize I.a n * (I.L_H * (stepSize I.a n * (I.B_F + I.L_F * I.ν (I.x n ω)))) := by
      have hm1 : I.L_H * (stepSize I.a n * I.ν (I.F₀ (I.x n ω) (I.Y n ω)))
          ≤ I.L_H * (stepSize I.a n * (I.B_F + I.L_F * I.ν (I.x n ω))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF hstep_pos.le) hLH
      have hnn1 : 0 ≤ I.L_H * (stepSize I.a n * I.ν (I.F₀ (I.x n ω) (I.Y n ω))) :=
        mul_nonneg hLH (mul_nonneg hstep_pos.le (apply_nonneg I.ν _))
      exact mul_le_mul hstep_anti hm1 hnn1 hstep_pos.le
    have h2 : stepSize I.a n * (I.L_H * (stepSize I.a n * (I.B_F + I.L_F * I.ν (I.x n ω))))
        = (stepSize I.a n) ^ 2 * (I.L_H * (I.B_F + I.L_F * I.ν (I.x n ω))) := by ring
    nlinarith
  have hx := I.x_le_sqrt_V hn ω
  have hRlin_nonneg : 0 ≤ I.R_lin := by
    unfold R_lin
    have := I.hκ_pos; have := I.ha_pos; have := I.hLH_nonneg; have := I.hLF_nonneg
    positivity
  have hlin : (1 + I.κ) * (I.B_H + I.L_H * I.ν (I.x n ω))
      + (1 / I.a) * (I.B_H + I.L_H * I.ν (I.x n ω))
      + I.L_H * (I.B_F + I.L_F * I.ν (I.x n ω))
      = I.R_const + I.R_lin * I.ν (I.x n ω) := by
    unfold R_const R_lin; ring
  have hR_le : I.R_const + I.R_lin * I.ν (I.x n ω) ≤ I.R₀ + I.R₁ * Real.sqrt (I.V n ω) := by
    unfold R₀ R₁
    nlinarith
  have hsq_nn : 0 ≤ (stepSize I.a n) ^ 2 := sq_nonneg _
  nlinarith

lemma deltaStep_bound (I : AdmissibleInstance) {n : ℕ} (hn : I.N₀ ≤ n) (ω : I.Ω) :
    I.ν (I.deltaStep n ω) ≤ stepSize I.a n * (I.E₀ + I.E₁ * Real.sqrt (I.V n ω)) := by
  unfold deltaStep
  have hstep := (stepSize_pos I.ha_pos n).le
  have hstep_a := stepSize_le_a I.ha_pos n
  have htri1 := map_add_le_add I.ν
    (stepSize I.a n • I.f₀ (I.z n ω) + stepSize I.a n • I.martDiff n ω) (I.remStep n ω)
  have htri2 := map_add_le_add I.ν
    (stepSize I.a n • I.f₀ (I.z n ω)) (stepSize I.a n • I.martDiff n ω)
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (stepSize_pos I.ha_pos n)] at htri2
  have hf := I.hf₀_bound (I.z n ω)
  have hz := I.norm_z_le_sqrt_V n ω
  have hsqrt : Real.sqrt (2 * I.V n ω) = Real.sqrt 2 * Real.sqrt (I.V n ω) :=
    Real.sqrt_mul (by norm_num) _
  rw [hsqrt] at hz
  have hM := I.martDiff_bound hn ω
  have hR := I.remStep_bound hn ω
  have hR_nn : 0 ≤ I.R₀ + I.R₁ * Real.sqrt (I.V n ω) := by
    unfold R₀ R₁ R_const R_lin A₁
    have := I.hκ_pos; have := I.ha_pos; have := I.hBH_nonneg; have := I.hLH_nonneg
    have := I.hBF_nonneg; have := I.hLF_nonneg; have := I.qParam_gt_one
    positivity
  have hR_le : (stepSize I.a n) ^ 2 * (I.R₀ + I.R₁ * Real.sqrt (I.V n ω))
      ≤ stepSize I.a n * (I.a * (I.R₀ + I.R₁ * Real.sqrt (I.V n ω))) := by
    have : (stepSize I.a n) ^ 2 * (I.R₀ + I.R₁ * Real.sqrt (I.V n ω))
        = stepSize I.a n * (stepSize I.a n * (I.R₀ + I.R₁ * Real.sqrt (I.V n ω))) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstep_a hR_nn) hstep
  have hκ := I.hκ_pos
  have hf1 : I.ν (I.f₀ (I.z n ω)) ≤ (1 + I.κ) * (I.qParam * (Real.sqrt 2 * Real.sqrt (I.V n ω))) :=
    hf.trans (mul_le_mul_of_nonneg_left hz (by linarith))
  have hf2 : stepSize I.a n * I.ν (I.f₀ (I.z n ω))
      ≤ stepSize I.a n * ((1 + I.κ) * (I.qParam * (Real.sqrt 2 * Real.sqrt (I.V n ω)))) :=
    mul_le_mul_of_nonneg_left hf1 hstep
  have hM2 : stepSize I.a n * I.ν (I.martDiff n ω)
      ≤ stepSize I.a n * (I.M₀ + I.M₁ * Real.sqrt (I.V n ω)) :=
    mul_le_mul_of_nonneg_left hM hstep
  unfold E₀ E₁
  linarith

theorem lyapunov_one_step (I : AdmissibleInstance) {n : ℕ} (hn : I.N₁ ≤ n) (ω : I.Ω) :
    I.V (n + 1) ω ≤ (1 - I.cPrime / ((n : ℝ) + 1)) * I.V n ω
        + I.KParam / ((n : ℝ) + 1) ^ 2 + I.xiStep n ω ∧
      (I.V n ω ≤ 1 → |I.xiStep n ω| ≤ (I.BParam / ((n : ℝ) + 1)) * Real.sqrt (I.V n ω)) := by
  have hn₀ : I.N₀ ≤ n := I.N₀_le_N₁.trans hn
  have hstep_pos := stepSize_pos I.ha_pos n
  have hV_nn := I.V_nonneg n ω
  have hsqrt_nn : 0 ≤ Real.sqrt (I.V n ω) := Real.sqrt_nonneg _
  constructor
  · have hquad := (moreau_quad_bounds I.ν I.μParam_pos (I.z n ω) (I.z (n + 1) ω)).2
    have hdiff : I.z (n + 1) ω - I.z n ω = I.deltaStep n ω := by
      rw [I.perturbed_iterate_eq n ω]; abel
    rw [hdiff] at hquad
    have hV1 : I.V (n + 1) ω ≤ I.V n ω + ⟪I.gradM (I.z n ω), I.deltaStep n ω⟫
        + (1 / (2 * I.μParam)) * ‖I.deltaStep n ω‖ ^ 2 := by
      change I.V (n + 1) ω - I.V n ω - ⟪I.gradM (I.z n ω), I.deltaStep n ω⟫ ≤ _ at hquad
      linarith
    have hlin_exp : ⟪I.gradM (I.z n ω), I.deltaStep n ω⟫
        = stepSize I.a n * ⟪I.gradM (I.z n ω), I.f₀ (I.z n ω)⟫
          + I.xiStep n ω + ⟪I.gradM (I.z n ω), I.remStep n ω⟫ := by
      unfold deltaStep xiStep
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    have hdrift : stepSize I.a n * ⟪I.gradM (I.z n ω), I.f₀ (I.z n ω)⟫
        ≤ -(I.cParam / ((n : ℝ) + 1)) * I.V n ω := by
      have hf_eq : I.f₀ (I.z n ω) = I.T₀ (I.z n ω) - I.z n ω := by
        simp only [T₀]; abel
      rw [hf_eq]
      have hd : ⟪I.gradM (I.z n ω), I.T₀ (I.z n ω) - I.z n ω⟫
          ≤ -2 * (1 - I.κ * Real.sqrt (1 + I.uParam ^ 2 * I.μParam)) * I.V n ω :=
        moreau_contraction_drift I.ν I.uParam_pos I.μParam_pos I.hκ_pos.le
          (fun v => (I.norm_equiv_spec.2.2 v).2) I.hν I.T₀ I.hT₀_bound (I.z n ω)
      have hmul := mul_le_mul_of_nonneg_left hd hstep_pos.le
      have hrew : stepSize I.a n * (-2 * (1 - I.κ * Real.sqrt (1 + I.uParam ^ 2 * I.μParam))
            * I.V n ω)
          = -(I.cParam / ((n : ℝ) + 1)) * I.V n ω := by
        unfold stepSize cParam qParam
        ring
      linarith
    have hrem_inner : ⟪I.gradM (I.z n ω), I.remStep n ω⟫
        ≤ (stepSize I.a n) ^ 2 * (I.R₀ / 2 + (I.R₀ + Real.sqrt 2 * I.R₁) * I.V n ω) := by
      have hcs := (le_abs_self _).trans
        (moreau_cauchy_schwarz I.ν I.uParam_pos I.μParam_pos
          (fun v => (I.norm_equiv_spec.2.2 v).2) I.hν (I.z n ω) (I.remStep n ω)).2
      have hR := I.remStep_bound hn₀ ω
      have hsqrt_le : Real.sqrt (2 * I.V n ω) ≤ 1 / 2 + I.V n ω := by
        have h1 : Real.sqrt (2 * I.V n ω) = Real.sqrt 2 * Real.sqrt (I.V n ω) :=
          Real.sqrt_mul (by norm_num) _
        rw [h1]
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsqV : (Real.sqrt (I.V n ω)) ^ 2 = I.V n ω := Real.sq_sqrt hV_nn
        nlinarith [sq_nonneg (Real.sqrt (I.V n ω) - Real.sqrt 2 / 2)]
      have hsqrt_mul : Real.sqrt (2 * I.V n ω) * Real.sqrt (I.V n ω) = Real.sqrt 2 * I.V n ω := by
        rw [Real.sqrt_mul (by norm_num), mul_assoc, Real.mul_self_sqrt hV_nn]
      have hR0_nn : 0 ≤ I.R₀ := by
        unfold R₀ R_const R_lin
        have := I.hκ_pos; have := I.ha_pos; have := I.hBH_nonneg; have := I.hLH_nonneg
        have := I.hBF_nonneg; have := I.hLF_nonneg
        positivity
      have hR1_nn : 0 ≤ I.R₁ := by
        unfold R₁ R_lin A₁
        have := I.hκ_pos; have := I.ha_pos; have := I.hLH_nonneg; have := I.hLF_nonneg
        have := I.qParam_gt_one
        positivity
      have h1 : Real.sqrt (2 * I.V n ω) * I.ν (I.remStep n ω)
          ≤ Real.sqrt (2 * I.V n ω) * ((stepSize I.a n) ^ 2 * (I.R₀ + I.R₁ * Real.sqrt (I.V n ω))) :=
        mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (2 * I.V n ω) * (I.R₀ + I.R₁ * Real.sqrt (I.V n ω))
          ≤ I.R₀ / 2 + (I.R₀ + Real.sqrt 2 * I.R₁) * I.V n ω := by
        have hexp : Real.sqrt (2 * I.V n ω) * (I.R₀ + I.R₁ * Real.sqrt (I.V n ω))
            = I.R₀ * Real.sqrt (2 * I.V n ω) + I.R₁ * (Real.sqrt (2 * I.V n ω) * Real.sqrt (I.V n ω)) := by
          ring
        rw [hexp, hsqrt_mul]
        nlinarith
      have hsq_nn : 0 ≤ (stepSize I.a n) ^ 2 := sq_nonneg _
      have h3 : Real.sqrt (2 * I.V n ω) * ((stepSize I.a n) ^ 2 * (I.R₀ + I.R₁ * Real.sqrt (I.V n ω)))
          = (stepSize I.a n) ^ 2 * (Real.sqrt (2 * I.V n ω) * (I.R₀ + I.R₁ * Real.sqrt (I.V n ω))) := by
        ring
      have h4 : (stepSize I.a n) ^ 2 * (Real.sqrt (2 * I.V n ω) * (I.R₀ + I.R₁ * Real.sqrt (I.V n ω)))
          ≤ (stepSize I.a n) ^ 2 * (I.R₀ / 2 + (I.R₀ + Real.sqrt 2 * I.R₁) * I.V n ω) :=
        mul_le_mul_of_nonneg_left h2 hsq_nn
      exact hcs.trans (h1.trans (by linarith))
    have hquad_term : (1 / (2 * I.μParam)) * ‖I.deltaStep n ω‖ ^ 2
        ≤ (stepSize I.a n) ^ 2 * (I.E₀ ^ 2 / (I.μParam * I.lParam ^ 2)
            + (I.E₁ ^ 2 / (I.μParam * I.lParam ^ 2)) * I.V n ω) := by
      have hn1 : ‖I.deltaStep n ω‖ ≤ I.ν (I.deltaStep n ω) / I.lParam := I.norm_le_div_l _
      have hd := I.deltaStep_bound hn₀ ω
      have hE_nn : 0 ≤ stepSize I.a n * (I.E₀ + I.E₁ * Real.sqrt (I.V n ω)) :=
        (apply_nonneg I.ν _).trans hd
      have hn2 : ‖I.deltaStep n ω‖ ≤ stepSize I.a n * (I.E₀ + I.E₁ * Real.sqrt (I.V n ω)) / I.lParam :=
        hn1.trans (div_le_div_of_nonneg_right hd I.lParam_pos.le)
      have hsq1 : ‖I.deltaStep n ω‖ ^ 2
          ≤ (stepSize I.a n * (I.E₀ + I.E₁ * Real.sqrt (I.V n ω)) / I.lParam) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (I.deltaStep n ω), div_nonneg hE_nn I.lParam_pos.le]) hn2
      have hsq2 : (I.E₀ + I.E₁ * Real.sqrt (I.V n ω)) ^ 2 ≤ 2 * (I.E₀ ^ 2 + I.E₁ ^ 2 * I.V n ω) := by
        have hsqV : (Real.sqrt (I.V n ω)) ^ 2 = I.V n ω := Real.sq_sqrt hV_nn
        nlinarith [sq_nonneg (I.E₀ - I.E₁ * Real.sqrt (I.V n ω))]
      have hden_pos : 0 < 2 * I.μParam * I.lParam ^ 2 := by
        have := I.μParam_pos; have := I.lParam_pos; positivity
      have h3 : (1 / (2 * I.μParam)) * (stepSize I.a n * (I.E₀ + I.E₁ * Real.sqrt (I.V n ω)) / I.lParam) ^ 2
          = (stepSize I.a n) ^ 2 * (I.E₀ + I.E₁ * Real.sqrt (I.V n ω)) ^ 2 / (2 * I.μParam * I.lParam ^ 2) := by
        field_simp
      have h4 : (stepSize I.a n) ^ 2 * (I.E₀ + I.E₁ * Real.sqrt (I.V n ω)) ^ 2 / (2 * I.μParam * I.lParam ^ 2)
          ≤ (stepSize I.a n) ^ 2 * (2 * (I.E₀ ^ 2 + I.E₁ ^ 2 * I.V n ω)) / (2 * I.μParam * I.lParam ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)) hden_pos.le
      have h5 : (stepSize I.a n) ^ 2 * (2 * (I.E₀ ^ 2 + I.E₁ ^ 2 * I.V n ω)) / (2 * I.μParam * I.lParam ^ 2)
          = (stepSize I.a n) ^ 2 * (I.E₀ ^ 2 / (I.μParam * I.lParam ^ 2)
              + (I.E₁ ^ 2 / (I.μParam * I.lParam ^ 2)) * I.V n ω) := by
        have := I.μParam_pos.ne'; have := I.lParam_pos.ne'
        field_simp
      have hinv : 0 ≤ 1 / (2 * I.μParam) := by have := I.μParam_pos; positivity
      have hmul := mul_le_mul_of_nonneg_left hsq1 hinv
      linarith
    have hstep_sq : (stepSize I.a n) ^ 2 = I.a ^ 2 / ((n : ℝ) + 1) ^ 2 := by
      unfold stepSize; rw [div_pow]
    have hCconst_le : I.C_const ≤ I.KParam := le_max_left _ _
    have hClin_le : I.C_lin ≤ I.KParam := le_max_right _ _
    have hglobal : I.V (n + 1) ω
        ≤ (1 - I.cParam / ((n : ℝ) + 1) + I.KParam / ((n : ℝ) + 1) ^ 2) * I.V n ω
          + I.KParam / ((n : ℝ) + 1) ^ 2 + I.xiStep n ω := by
      have hcomb : (stepSize I.a n) ^ 2 * (I.R₀ / 2 + (I.R₀ + Real.sqrt 2 * I.R₁) * I.V n ω)
          + (stepSize I.a n) ^ 2 * (I.E₀ ^ 2 / (I.μParam * I.lParam ^ 2)
              + (I.E₁ ^ 2 / (I.μParam * I.lParam ^ 2)) * I.V n ω)
          = I.C_const / ((n : ℝ) + 1) ^ 2 + (I.C_lin / ((n : ℝ) + 1) ^ 2) * I.V n ω := by
        rw [hstep_sq]
        unfold C_const C_lin
        ring
      have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
      have hc1 : I.C_const / ((n : ℝ) + 1) ^ 2 ≤ I.KParam / ((n : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_right hCconst_le hden_pos.le
      have hc2 : (I.C_lin / ((n : ℝ) + 1) ^ 2) * I.V n ω
          ≤ (I.KParam / ((n : ℝ) + 1) ^ 2) * I.V n ω :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hClin_le hden_pos.le) hV_nn
      linarith
    have hK_le_δ : I.KParam / ((n : ℝ) + 1) ≤ I.δParam := by
      have hceil : (Nat.ceil (I.KParam / I.δParam) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast ((le_max_right I.N₀ _).trans (le_max_left _ _)).trans hn
      have h1 : I.KParam / I.δParam ≤ (n : ℝ) + 1 := by
        have := Nat.le_ceil (I.KParam / I.δParam)
        linarith
      rw [div_le_iff₀ (by positivity)]
      have h2 := (div_le_iff₀ I.δParam_pos).mp h1
      linarith
    have hcoeff : 1 - I.cParam / ((n : ℝ) + 1) + I.KParam / ((n : ℝ) + 1) ^ 2
        ≤ 1 - I.cPrime / ((n : ℝ) + 1) := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : I.KParam / ((n : ℝ) + 1) ^ 2 ≤ I.δParam / ((n : ℝ) + 1) := by
        rw [sq, ← div_div]
        exact div_le_div_of_nonneg_right hK_le_δ hn1.le
      have hδ_eq : I.cParam - I.δParam = I.cPrime := by
        unfold cPrime δParam; ring
      have h2 : I.cParam / ((n : ℝ) + 1) - I.δParam / ((n : ℝ) + 1) = I.cPrime / ((n : ℝ) + 1) := by
        rw [← sub_div, hδ_eq]
      linarith
    have hmulV := mul_le_mul_of_nonneg_right hcoeff hV_nn
    linarith
  · intro hV_le
    unfold xiStep
    rw [abs_mul, abs_of_pos hstep_pos]
    have hcs : |⟪I.gradM (I.z n ω), I.martDiff n ω⟫|
        ≤ Real.sqrt (2 * I.V n ω) * I.ν (I.martDiff n ω) :=
      (moreau_cauchy_schwarz I.ν I.uParam_pos I.μParam_pos
        (fun v => (I.norm_equiv_spec.2.2 v).2) I.hν (I.z n ω) (I.martDiff n ω)).2
    have hM := I.martDiff_bound hn₀ ω
    have hsqrt_le_one : Real.sqrt (I.V n ω) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hV_le
    have hM1_nn : 0 ≤ I.M₁ := by
      unfold M₁ A₁
      have := I.hLH_nonneg; have := I.qParam_gt_one
      positivity
    have hM_le : I.ν (I.martDiff n ω) ≤ I.M₀ + I.M₁ := by nlinarith
    have hsqrt2 : Real.sqrt (2 * I.V n ω) = Real.sqrt 2 * Real.sqrt (I.V n ω) :=
      Real.sqrt_mul (by norm_num) _
    have h1 : |⟪I.gradM (I.z n ω), I.martDiff n ω⟫|
        ≤ Real.sqrt 2 * (I.M₀ + I.M₁) * Real.sqrt (I.V n ω) := by
      have h2 := hcs.trans (mul_le_mul_of_nonneg_left hM_le (Real.sqrt_nonneg _))
      rw [hsqrt2] at h2
      linarith
    have hB : I.a * Real.sqrt 2 * (I.M₀ + I.M₁) ≤ I.BParam := le_max_left _ _
    unfold stepSize
    calc I.a / ((n : ℝ) + 1) * |⟪I.gradM (I.z n ω), I.martDiff n ω⟫|
        ≤ I.a / ((n : ℝ) + 1) * (Real.sqrt 2 * (I.M₀ + I.M₁) * Real.sqrt (I.V n ω)) :=
          mul_le_mul_of_nonneg_left h1 (by have := I.ha_pos; positivity)
      _ = (I.a * Real.sqrt 2 * (I.M₀ + I.M₁) / ((n : ℝ) + 1)) * Real.sqrt (I.V n ω) := by ring
      _ ≤ (I.BParam / ((n : ℝ) + 1)) * Real.sqrt (I.V n ω) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hB (by positivity)) hsqrt_nn

-- Module 3: Almost-sure convergence V n → 0 a.s. via shifted nonnegative supermartingale.

def tailInvSq (n : ℕ) : ℝ :=
  ∑' j : ℕ, (1 : ℝ) / ((j + n : ℕ) + 1 : ℝ) ^ 2

lemma summable_tailInvSq (n : ℕ) :
    Summable (fun j : ℕ => (1 : ℝ) / ((j + n : ℕ) + 1 : ℝ) ^ 2) := by
  have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff (n + 1)).mpr hbase
  refine hshift.congr fun j => ?_
  push_cast
  ring_nf

lemma tailInvSq_nonneg (n : ℕ) : 0 ≤ tailInvSq n :=
  tsum_nonneg fun _ => by positivity

lemma tailInvSq_eq_add_succ (n : ℕ) :
    tailInvSq n = (1 : ℝ) / ((n : ℝ) + 1) ^ 2 + tailInvSq (n + 1) := by
  unfold tailInvSq
  rw [(summable_tailInvSq n).tsum_eq_zero_add]
  congr 1
  · simp
  · congr 1
    funext j
    have hidx : (j + 1 + n : ℕ) = (j + (n + 1) : ℕ) := by omega
    rw [hidx]

lemma tailInvSq_le_one_div (n : ℕ) (hn : 1 ≤ n) :
    tailInvSq n ≤ 1 / (n : ℝ) := by
  have hpart : ∀ M : ℕ,
      ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + n : ℕ) + 1 : ℝ) ^ 2
        ≤ 1 / (n : ℝ) - 1 / ((n + M : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hnM : (0 : ℝ) < (n + M : ℕ) := by
        have : 1 ≤ n + M := by omega
        exact_mod_cast (by omega : 0 < n + M)
      have hnM1 : (0 : ℝ) < (n + M + 1 : ℕ) := by positivity
      have hterm : (1 : ℝ) / ((M + n : ℕ) + 1 : ℝ) ^ 2
          ≤ 1 / ((n + M : ℕ) : ℝ) - 1 / ((n + (M + 1) : ℕ) : ℝ) := by
        have hrew : 1 / ((n + M : ℕ) : ℝ) - 1 / ((n + (M + 1) : ℕ) : ℝ)
            = 1 / (((n + M : ℕ) : ℝ) * ((n + M : ℕ) + 1 : ℝ)) := by
          push_cast
          have h1 : (0 : ℝ) < (n : ℝ) + (M : ℝ) := by exact_mod_cast (by omega : 0 < n + M)
          have h2 : (0 : ℝ) < (n : ℝ) + (M : ℝ) + 1 := by positivity
          field_simp
          ring
        rw [hrew]
        have heq_idx : ((M + n : ℕ) + 1 : ℝ) = ((n + M : ℕ) + 1 : ℝ) := by
          push_cast; ring
        rw [heq_idx]
        refine one_div_le_one_div_of_le (mul_pos hnM (by positivity)) ?_
        nlinarith
      linarith
  have hle : ∀ M : ℕ, ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + n : ℕ) + 1 : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
    intro M
    have h1 := hpart M
    have hnn : (0 : ℝ) ≤ 1 / ((n + M : ℕ) : ℝ) := by positivity
    linarith
  exact le_of_tendsto (summable_tailInvSq n).hasSum.tendsto_sum_nat (Eventually.of_forall hle)

lemma tendsto_tailInvSq_zero :
    Tendsto tailInvSq atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall tailInvSq_nonneg) ?_ tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact tailInvSq_le_one_div n hn

def shiftedFiltration (I : AdmissibleInstance) : Filtration ℕ I.mΩ where
  seq k := I.𝒢 (k + I.N₁)
  mono' _ _ hij := I.𝒢.mono (Nat.add_le_add_right hij I.N₁)
  le' k := I.𝒢.le (k + I.N₁)

def W (I : AdmissibleInstance) (k : ℕ) (ω : I.Ω) : ℝ :=
  I.V (k + I.N₁) ω + I.KParam * tailInvSq (k + I.N₁)

lemma W_nonneg (I : AdmissibleInstance) (k : ℕ) (ω : I.Ω) : 0 ≤ I.W k ω := by
  unfold W
  have := I.V_nonneg (k + I.N₁) ω
  have := I.KParam_nonneg
  have := tailInvSq_nonneg (k + I.N₁)
  positivity

lemma W_adapted (I : AdmissibleInstance) : Adapted I.shiftedFiltration I.W := by
  intro k
  unfold W
  exact ((I.V_measurable (k + I.N₁)).add measurable_const).stronglyMeasurable

lemma W_integrable (I : AdmissibleInstance) (k : ℕ) : Integrable (I.W k) I.prob :=
  (I.V_integrable (k + I.N₁)).add (integrable_const _)

lemma W_condExp_drift (I : AdmissibleInstance) (k : ℕ) :
    I.prob[I.W (k + 1) | I.shiftedFiltration k]
      ≤ᵐ[I.prob] fun ω => I.W k ω - (I.cPrime / (((k + I.N₁ : ℕ) : ℝ) + 1)) * I.V (k + I.N₁) ω := by
  set n := k + I.N₁
  have hn : I.N₁ ≤ n := Nat.le_add_left I.N₁ k
  have hstep : ∀ ω, I.W (k + 1) ω
      ≤ (I.W k ω - (I.cPrime / ((n : ℝ) + 1)) * I.V n ω) + I.xiStep n ω := by
    intro ω
    have h1 := (I.lyapunov_one_step hn ω).1
    have htail := tailInvSq_eq_add_succ n
    have hidx : k + 1 + I.N₁ = n + 1 := by omega
    unfold W
    rw [hidx]
    have hrew : I.KParam * tailInvSq n = I.KParam / ((n : ℝ) + 1) ^ 2 + I.KParam * tailInvSq (n + 1) := by
      rw [htail]; ring
    linarith
  have hrhs_meas : StronglyMeasurable[I.𝒢 n]
      (fun ω => I.W k ω - (I.cPrime / ((n : ℝ) + 1)) * I.V n ω) :=
    ((I.W_adapted k).sub (stronglyMeasurable_const.mul (I.V_measurable n).stronglyMeasurable))
  have hrhs_int : Integrable (fun ω => I.W k ω - (I.cPrime / ((n : ℝ) + 1)) * I.V n ω) I.prob :=
    (I.W_integrable k).sub ((I.V_integrable n).const_mul _)
  obtain ⟨_, _, _, hxi_int⟩ := I.xiStep_integrable_and_bound n
  have hmono : I.prob[I.W (k + 1) | I.𝒢 n]
      ≤ᵐ[I.prob] I.prob[(fun ω => I.W k ω - (I.cPrime / ((n : ℝ) + 1)) * I.V n ω) + I.xiStep n | I.𝒢 n] :=
    condExp_mono (I.W_integrable (k + 1)) (hrhs_int.add hxi_int) (ae_of_all _ hstep)
  have hadd := condExp_add hrhs_int hxi_int (I.𝒢 n)
  have hself := condExp_of_stronglyMeasurable (I.𝒢.le n) hrhs_meas hrhs_int
  have hxi0 := I.xiStep_condExp_zero n
  filter_upwards [hmono, hadd, hxi0] with ω hm ha h0
  change (I.prob[I.W (k + 1) | I.𝒢 n]) ω ≤ _
  rw [ha, Pi.add_apply, hself, h0, Pi.zero_apply, add_zero] at hm
  exact hm

theorem shifted_supermartingale (I : AdmissibleInstance) :
    Supermartingale I.W I.shiftedFiltration I.prob := by
  refine supermartingale_nat I.W_adapted I.W_integrable fun k => ?_
  filter_upwards [I.W_condExp_drift k] with ω hω
  have hnn : 0 ≤ (I.cPrime / (((k + I.N₁ : ℕ) : ℝ) + 1)) * I.V (k + I.N₁) ω := by
    have := I.cPrime_gt_one
    have := I.V_nonneg (k + I.N₁) ω
    positivity
  linarith

theorem lyapunov_tendsto_zero_ae (I : AdmissibleInstance) :
    ∀ᵐ ω ∂I.prob, Tendsto (fun n => I.V n ω) atTop (nhds 0) := by
  have hsup : Supermartingale I.W I.shiftedFiltration I.prob := I.shifted_supermartingale
  have hsub : Submartingale (-I.W) I.shiftedFiltration I.prob := hsup.neg
  have hW0_nn : 0 ≤ ∫ ω, I.W 0 ω ∂I.prob := integral_nonneg fun ω => I.W_nonneg 0 ω
  let R : ℝ≥0 := ⟨∫ ω, I.W 0 ω ∂I.prob, hW0_nn⟩
  have hbdd : ∀ k, eLpNorm ((-I.W) k) 1 I.prob ≤ (R : ℝ≥0∞) := by
    intro k
    rw [eLpNorm_one_eq_lintegral_enorm]
    have hen : (fun ω => ‖(-I.W) k ω‖ₑ) = fun ω => ENNReal.ofReal (I.W k ω) := by
      funext ω
      change ‖-I.W k ω‖ₑ = ENNReal.ofReal (I.W k ω)
      rw [enorm_neg, Real.enorm_eq_ofReal (I.W_nonneg k ω)]
    rw [hen, ← ofReal_integral_eq_lintegral_ofReal (I.W_integrable k) (ae_of_all _ (I.W_nonneg k))]
    have hle : ∫ ω, I.W k ω ∂I.prob ≤ ∫ ω, I.W 0 ω ∂I.prob := by
      simpa using hsup.setIntegral_le (Nat.zero_le k) MeasurableSet.univ
    rw [show (R : ℝ≥0∞) = ENNReal.ofReal (∫ ω, I.W 0 ω ∂I.prob) from
      (ENNReal.ofReal_eq_coe_nnreal hW0_nn).symm]
    exact ENNReal.ofReal_le_ofReal hle
  have hae_lim : ∀ᵐ ω ∂I.prob, ∃ L : ℝ, Tendsto (fun k => I.W k ω) atTop (nhds L) := by
    filter_upwards [hsub.exists_ae_tendsto_of_bdd hbdd] with ω ⟨L, hL⟩
    refine ⟨-L, ?_⟩
    simpa [neg_neg] using hL.neg
  have hstep_int : ∀ k : ℕ,
      I.cPrime * (∫ ω, I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1) ∂I.prob)
        ≤ (∫ ω, I.W k ω ∂I.prob) - (∫ ω, I.W (k + 1) ω ∂I.prob) := by
    intro k
    have h1 := integral_mono_ae integrable_condExp
      ((I.W_integrable k).sub ((I.V_integrable (k + I.N₁)).const_mul _)) (I.W_condExp_drift k)
    simp only [Pi.sub_apply] at h1
    rw [integral_condExp (I.shiftedFiltration.le k),
      integral_sub (I.W_integrable k) ((I.V_integrable (k + I.N₁)).const_mul _),
      integral_const_mul] at h1
    have hrew : ∫ ω, I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1) ∂I.prob
        = (1 / (((k + I.N₁ : ℕ) : ℝ) + 1)) * ∫ ω, I.V (k + I.N₁) ω ∂I.prob := by
      rw [← integral_const_mul]
      congr 1; funext ω; ring
    rw [hrew]
    have hmul : I.cPrime * (1 / (((k + I.N₁ : ℕ) : ℝ) + 1) * ∫ ω, I.V (k + I.N₁) ω ∂I.prob)
        = (I.cPrime / (((k + I.N₁ : ℕ) : ℝ) + 1)) * ∫ ω, I.V (k + I.N₁) ω ∂I.prob := by ring
    linarith
  have hpartial : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, ∫ ω, I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1) ∂I.prob
        ≤ (∫ ω, I.W 0 ω ∂I.prob) / I.cPrime := by
    intro M
    have hc_pos : 0 < I.cPrime := lt_trans zero_lt_one I.cPrime_gt_one
    rw [le_div_iff₀ hc_pos, mul_comm, Finset.mul_sum]
    have htele : ∑ k ∈ Finset.range M, ((∫ ω, I.W k ω ∂I.prob) - (∫ ω, I.W (k + 1) ω ∂I.prob))
        = (∫ ω, I.W 0 ω ∂I.prob) - (∫ ω, I.W M ω ∂I.prob) := by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum : ∑ k ∈ Finset.range M,
          I.cPrime * (∫ ω, I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1) ∂I.prob)
        ≤ ∑ k ∈ Finset.range M, ((∫ ω, I.W k ω ∂I.prob) - (∫ ω, I.W (k + 1) ω ∂I.prob)) :=
      Finset.sum_le_sum fun k _ => hstep_int k
    have hWM_nn : 0 ≤ ∫ ω, I.W M ω ∂I.prob := integral_nonneg fun ω => I.W_nonneg M ω
    linarith
  have hlint_fin : (∫⁻ ω, (∑' k : ℕ,
        ENNReal.ofReal (I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1))) ∂I.prob) ≠ ⊤ := by
    have hmeas_k : ∀ k : ℕ, Measurable (fun ω =>
        ENNReal.ofReal (I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1))) := fun k =>
      ENNReal.measurable_ofReal.comp
        (((I.V_measurable (k + I.N₁)).mono (I.𝒢.le _) le_rfl).div_const _)
    rw [lintegral_tsum fun k => (hmeas_k k).aemeasurable]
    refine ne_top_of_le_ne_top
      (ENNReal.ofReal_ne_top (r := (∫ ω, I.W 0 ω ∂I.prob) / I.cPrime)) ?_
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    obtain ⟨M, hM⟩ : ∃ M : ℕ, s ⊆ Finset.range M := by
      by_cases hs : s.Nonempty
      · exact ⟨s.max' hs + 1, fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (s.le_max' k hk))⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hs; exact ⟨0, by simp [hs]⟩
    calc ∑ k ∈ s, ∫⁻ ω, ENNReal.ofReal (I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1)) ∂I.prob
        ≤ ∑ k ∈ Finset.range M,
            ∫⁻ ω, ENNReal.ofReal (I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1)) ∂I.prob :=
          Finset.sum_le_sum_of_subset hM
      _ = ∑ k ∈ Finset.range M,
            ENNReal.ofReal (∫ ω, I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1) ∂I.prob) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact (ofReal_integral_eq_lintegral_ofReal
            ((I.V_integrable (k + I.N₁)).div_const _)
            (ae_of_all _ fun ω => div_nonneg (I.V_nonneg _ ω) (by positivity))).symm
      _ = ENNReal.ofReal (∑ k ∈ Finset.range M,
            ∫ ω, I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1) ∂I.prob) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ =>
            integral_nonneg fun ω => div_nonneg (I.V_nonneg _ ω) (by positivity)).symm
      _ ≤ ENNReal.ofReal ((∫ ω, I.W 0 ω ∂I.prob) / I.cPrime) :=
          ENNReal.ofReal_le_ofReal (hpartial M)
  have hsum_meas : Measurable (fun ω =>
      ∑' k : ℕ, ENNReal.ofReal (I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1))) :=
    Measurable.ennreal_tsum fun k =>
      ENNReal.measurable_ofReal.comp
        (((I.V_measurable (k + I.N₁)).mono (I.𝒢.le _) le_rfl).div_const _)
  have hae_sum_fin : ∀ᵐ ω ∂I.prob,
      (∑' k : ℕ, ENNReal.ofReal (I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1))) < ⊤ :=
    ae_lt_top hsum_meas hlint_fin
  filter_upwards [hae_lim, hae_sum_fin] with ω ⟨L, hWL⟩ hsum_lt
  have htail_lim : Tendsto (fun k => I.KParam * tailInvSq (k + I.N₁)) atTop (nhds 0) := by
    have h1 := (tendsto_tailInvSq_zero.comp (tendsto_add_atTop_nat I.N₁)).const_mul I.KParam
    simpa using h1
  have hVL : Tendsto (fun k => I.V (k + I.N₁) ω) atTop (nhds L) := by
    have hsub_lim := hWL.sub htail_lim
    simpa [W] using hsub_lim
  have hL_nn : 0 ≤ L := ge_of_tendsto' hVL fun k => I.V_nonneg (k + I.N₁) ω
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
    have hev : ∀ᶠ k in atTop, L / 2 ≤ I.V (k + I.N₁) ω :=
      hVL.eventually (Ici_mem_nhds (by linarith))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨k₀, hk₀⟩ := hev
    have hreal_sum : Summable (fun k : ℕ => I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1)) := by
      have hne_top : (∑' k : ℕ, ENNReal.ofReal (I.V (k + I.N₁) ω / (((k + I.N₁ : ℕ) : ℝ) + 1))) ≠ ⊤ :=
        hsum_lt.ne
      exact ENNReal.summable_toReal hne_top |>.congr fun k =>
        ENNReal.toReal_ofReal (div_nonneg (I.V_nonneg _ ω) (by positivity))
    have htail_sum : Summable (fun j : ℕ => I.V (j + k₀ + I.N₁) ω / (((j + k₀ + I.N₁ : ℕ) : ℝ) + 1)) :=
      (summable_nat_add_iff k₀).mpr hreal_sum
    have hcomp : Summable (fun j : ℕ => (L / 2) * (1 / (((j + k₀ + I.N₁ : ℕ) : ℝ) + 1))) := by
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) htail_sum
      have hle := hk₀ (j + k₀) (Nat.le_add_left k₀ j)
      have hrew : (L / 2) * (1 / (((j + k₀ + I.N₁ : ℕ) : ℝ) + 1))
          = (L / 2) / (((j + k₀ + I.N₁ : ℕ) : ℝ) + 1) := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hle (by positivity)
    have hharm : Summable (fun j : ℕ => (1 : ℝ) / (((j + k₀ + I.N₁ : ℕ) : ℝ) + 1)) := by
      have h1 := hcomp.mul_left (2 / L)
      refine h1.congr fun j => ?_
      field_simp [hL_pos.ne']
    have hharm0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
      have hshift : Summable (fun j : ℕ => (1 : ℝ) / ((j + (k₀ + I.N₁ + 1) : ℕ) : ℝ)) := by
        refine hharm.congr fun j => ?_
        push_cast; ring_nf
      exact (summable_nat_add_iff (k₀ + I.N₁ + 1)).mp hshift
    exact Real.not_summable_one_div_natCast hharm0
  rw [hL_zero] at hVL
  exact (tendsto_add_atTop_iff_nat I.N₁).mp hVL

-- Module 4: Zero-absorbing localization, elementary conditional Hoeffding, and uniform MGF bound.

lemma sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  let g : ℝ → ℝ := fun s => s * Real.cosh s - Real.sinh s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (s * Real.sinh s) s := by
    intro s
    have h1 : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh s + s * Real.sinh s) s :=
      (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
    have h2 : HasDerivAt Real.sinh (Real.cosh s) s := Real.hasDerivAt_sinh s
    have h3 := h1.sub h2
    convert h3 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hg_deriv s).deriv]
    have hs0 : 0 ≤ s := by
      rw [interior_Ici] at hs
      exact hs.le
    exact mul_nonneg hs0 (Real.sinh_nonneg_iff.mpr hs0)
  have h0 : g 0 ≤ g t := hmono (Set.left_mem_Ici) ht ht
  simp only [g, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have := hnonneg (-x) (neg_nonneg.mpr hx)
      simpa [Real.cosh_neg] using this
  intro t ht
  let f : ℝ → ℝ := fun s => Real.exp (-(s ^ 2) / 2) * Real.cosh s
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (Real.exp (-(s ^ 2) / 2) * (Real.sinh s - s * Real.cosh s)) s := by
    intro s
    have hpoly : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-s) s := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      convert (hsq.neg.div_const 2) using 1
      ring
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2) / 2))
        (Real.exp (-(s ^ 2) / 2) * (-s)) s := hpoly.exp
    have hprod := hexp.mul (Real.hasDerivAt_cosh s)
    convert hprod using 1
    ring
  have hanti : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hf_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hf_deriv s).deriv]
    have hs0 : 0 ≤ s := by
      rw [interior_Ici] at hs
      exact hs.le
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (sinh_le_mul_cosh hs0))
  have hle : f t ≤ f 0 := hanti (Set.left_mem_Ici) ht ht
  simp only [f, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, Real.cosh_zero, mul_one] at hle
  have hpos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hle hpos.le
  have hcancel : Real.exp (t ^ 2 / 2) * (Real.exp (-(t ^ 2) / 2) * Real.cosh t) = Real.cosh t := by
    rw [← mul_assoc, ← Real.exp_add]
    have : t ^ 2 / 2 + -(t ^ 2) / 2 = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  linarith

def hoeffdingSlope (r : ℝ) : ℝ :=
  if r = 0 then 0 else Real.sinh r / r

lemma hoeffdingSlope_bound {r rMax : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ rMax) :
    0 ≤ hoeffdingSlope r ∧ hoeffdingSlope r ≤ Real.exp rMax := by
  unfold hoeffdingSlope
  split_ifs with h0
  · exact ⟨le_rfl, (Real.exp_pos _).le⟩
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
    have hsinh_nn : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hr0
    have hsinh_le : Real.sinh r ≤ r * Real.exp r := by
      have hexp1 : -2 * r + 1 ≤ Real.exp (-2 * r) := Real.add_one_le_exp (-2 * r)
      have hid : Real.exp r * (1 - Real.exp (-2 * r)) = 2 * Real.sinh r := by
        rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]
        have : r + -2 * r = -r := by ring
        rw [this]; ring
      have h2 : Real.exp r * (1 - Real.exp (-2 * r)) ≤ Real.exp r * (2 * r) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      linarith
    refine ⟨div_nonneg hsinh_nn hr_pos.le, ?_⟩
    rw [div_le_iff₀ hr_pos]
    calc Real.sinh r ≤ r * Real.exp r := hsinh_le
      _ ≤ r * Real.exp rMax := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) hr0
      _ = Real.exp rMax * r := mul_comm _ _

lemma exp_le_cosh_add_slope_mul {x r : ℝ} (hxr : |x| ≤ r) :
    Real.exp x ≤ Real.cosh r + hoeffdingSlope r * x := by
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hxr
  by_cases h0 : r = 0
  · subst h0
    have hx0 : x = 0 := abs_nonpos_iff.mp hxr
    simp [hx0, hoeffdingSlope]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
    have habs := abs_le.mp hxr
    let t₁ : ℝ := (r + x) / (2 * r)
    let t₂ : ℝ := (r - x) / (2 * r)
    have ht₁ : 0 ≤ t₁ := div_nonneg (by linarith) (by positivity)
    have ht₂ : 0 ≤ t₂ := div_nonneg (by linarith) (by positivity)
    have hsum : t₁ + t₂ = 1 := by
      dsimp only [t₁, t₂]; field_simp; ring
    have hcomb : t₁ • r + t₂ • (-r) = x := by
      simp only [smul_eq_mul, t₁, t₂]; field_simp; ring
    have hconv := convexOn_exp.2 (Set.mem_univ r) (Set.mem_univ (-r)) ht₁ ht₂ hsum
    rw [hcomb] at hconv
    have hrhs : t₁ • Real.exp r + t₂ • Real.exp (-r) = Real.cosh r + hoeffdingSlope r * x := by
      simp only [smul_eq_mul, t₁, t₂, hoeffdingSlope, if_neg h0, Real.cosh_eq, Real.sinh_eq]
      field_simp
      ring
    linarith

lemma condExp_exp_le_of_abs_le {Ω : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {X b : Ω → ℝ} {bMax : ℝ}
    (hX_meas : Measurable X) (hb_meas : Measurable[m] b)
    (hb_nn : ∀ ω, 0 ≤ b ω) (hb_le : ∀ ω, b ω ≤ bMax)
    (habs : ∀ ω, |X ω| ≤ b ω) (hce0 : ρ[X | m] =ᵐ[ρ] 0) :
    ρ[fun ω => Real.exp (X ω) | m] ≤ᵐ[ρ] fun ω => Real.exp (b ω ^ 2 / 2) := by
  have hbMax_nn : 0 ≤ bMax := by
    by_cases hne : Nonempty Ω
    · obtain ⟨ω₀⟩ := hne
      exact (hb_nn ω₀).trans (hb_le ω₀)
    · have : bMax ≥ 0 ∨ bMax < 0 := le_or_gt 0 bMax
      rcases this with h | h
      · exact h
      · exfalso
        haveI : IsEmpty Ω := not_nonempty_iff.mp hne
        have hemp : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
        have h1 : ρ Set.univ = 1 := measure_univ
        rw [hemp, measure_empty] at h1
        exact zero_ne_one h1
  have hX_int : Integrable X ρ := by
    refine Integrable.of_bound hX_meas.aestronglyMeasurable bMax ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact (habs ω).trans (hb_le ω)
  have hexpX_int : Integrable (fun ω => Real.exp (X ω)) ρ := by
    refine Integrable.of_bound (Real.continuous_exp.measurable.comp hX_meas).aestronglyMeasurable
      (Real.exp bMax) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((habs ω).trans (hb_le ω)))
  have hcosh_sm : StronglyMeasurable[m] (fun ω => Real.cosh (b ω)) :=
    (Real.continuous_cosh.measurable.comp hb_meas).stronglyMeasurable
  have hcosh_int : Integrable (fun ω => Real.cosh (b ω)) ρ := by
    refine Integrable.of_bound (hcosh_sm.mono hm).aestronglyMeasurable (Real.exp bMax) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
    have h1 : Real.exp (b ω) ≤ Real.exp bMax := Real.exp_le_exp.mpr (hb_le ω)
    have h2 : Real.exp (-b ω) ≤ Real.exp bMax :=
      Real.exp_le_exp.mpr (by linarith [hb_nn ω, hb_le ω])
    linarith
  have hslope_meas : Measurable hoeffdingSlope := by
    unfold hoeffdingSlope
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Real.continuous_sinh.measurable.div measurable_id)
  have hslope_sm : StronglyMeasurable[m] (fun ω => hoeffdingSlope (b ω)) :=
    (hslope_meas.comp hb_meas).stronglyMeasurable
  have hprod_int : Integrable (fun ω => hoeffdingSlope (b ω) * X ω) ρ := by
    refine Integrable.of_bound
      ((hslope_sm.mono hm).aestronglyMeasurable.mul hX_meas.aestronglyMeasurable)
      (Real.exp bMax * bMax) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    have hs := hoeffdingSlope_bound (hb_nn ω) (hb_le ω)
    rw [abs_of_nonneg hs.1]
    exact mul_le_mul hs.2 ((habs ω).trans (hb_le ω)) (abs_nonneg _) (Real.exp_pos _).le
  have hmono : ρ[fun ω => Real.exp (X ω) | m]
      ≤ᵐ[ρ] ρ[(fun ω => Real.cosh (b ω)) + (fun ω => hoeffdingSlope (b ω) * X ω) | m] :=
    condExp_mono hexpX_int (hcosh_int.add hprod_int)
      (ae_of_all _ fun ω => exp_le_cosh_add_slope_mul (habs ω))
  have hadd := condExp_add hcosh_int hprod_int m
  have hself := condExp_of_stronglyMeasurable hm hcosh_sm hcosh_int
  have hmul := condExp_mul_of_stronglyMeasurable_left hslope_sm hprod_int hX_int
  filter_upwards [hmono, hadd, hmul, hce0] with ω hle ha hm' h0
  rw [ha, Pi.add_apply, hself] at hle
  have hmul_eq : (ρ[fun ω => hoeffdingSlope (b ω) * X ω | m]) ω = 0 := by
    change (ρ[(fun ω => hoeffdingSlope (b ω)) * X | m]) ω = 0
    rw [hm', Pi.mul_apply, h0, Pi.zero_apply, mul_zero]
  rw [hmul_eq, add_zero] at hle
  exact hle.trans (cosh_le_exp_half_sq (b ω))

def γParam (I : AdmissibleInstance) : ℝ := (I.cPrime - 1) / I.BParam ^ 2
def ηParam (I : AdmissibleInstance) : ℝ := (I.cPrime - 1) / 2
def m₀ (I : AdmissibleInstance) : ℕ := max I.N₁ (Nat.ceil I.ηParam + 2)

lemma γParam_pos (I : AdmissibleInstance) : 0 < I.γParam := by
  unfold γParam
  exact div_pos (by linarith [I.cPrime_gt_one]) (sq_pos_of_pos I.BParam_pos)

lemma ηParam_pos (I : AdmissibleInstance) : 0 < I.ηParam := by
  unfold ηParam
  linarith [I.cPrime_gt_one]

lemma N₁_le_m₀ (I : AdmissibleInstance) : I.N₁ ≤ I.m₀ := le_max_left _ _

lemma m₀_ge_two (I : AdmissibleInstance) : 2 ≤ I.m₀ :=
  (Nat.le_add_left 2 _).trans (le_max_right _ _)

lemma ηParam_div_bounds (I : AdmissibleInstance) {n : ℕ} (hn : I.m₀ ≤ n) :
    0 < I.ηParam / (n : ℝ) ∧ I.ηParam / (n : ℝ) < 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := I.m₀_ge_two.trans hn
    exact_mod_cast (by omega : 0 < n)
  have hceil : (Nat.ceil I.ηParam : ℝ) + 2 ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right I.N₁ _).trans hn
  have hlt : I.ηParam < (n : ℝ) := by
    have := Nat.le_ceil I.ηParam
    linarith
  exact ⟨div_pos I.ηParam_pos hn_pos, (div_lt_one hn_pos).mpr hlt⟩

def exitTime (I : AdmissibleInstance) (m : ℕ) (ω : I.Ω) : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ m ≤ n ∧ 1 < I.V n ω }

lemma lt_exitTime_iff (I : AdmissibleInstance) (m n : ℕ) (ω : I.Ω) :
    ((n : ℕ∞) < I.exitTime m ω) ↔ ∀ j : ℕ, m ≤ j → j ≤ n → I.V j ω ≤ 1 := by
  constructor
  · intro hlt j hmj hjn
    by_contra hgt
    push_neg at hgt
    have hmem : (j : ℕ∞) ∈ { k : ℕ∞ | ∃ r : ℕ, k = (r : ℕ∞) ∧ m ≤ r ∧ 1 < I.V r ω } :=
      ⟨j, rfl, hmj, hgt⟩
    have hle : I.exitTime m ω ≤ (j : ℕ∞) := sInf_le hmem
    have hjn' : (j : ℕ∞) ≤ (n : ℕ∞) := Nat.cast_le.mpr hjn
    exact not_le_of_gt hlt (hle.trans hjn')
  · intro hall
    have hle_succ : ((n + 1 : ℕ) : ℕ∞) ≤ I.exitTime m ω := by
      refine le_sInf ?_
      rintro k ⟨j, rfl, hmj, hgt⟩
      by_contra hnot
      have hjn : j ≤ n := by
        have hlt : (j : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := lt_of_not_ge hnot
        have hlt' : j < n + 1 := Nat.cast_lt.mp hlt
        omega
      linarith [hall j hmj hjn]
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hle_succ

lemma exitTime_eq_top_iff (I : AdmissibleInstance) (m : ℕ) (ω : I.Ω) :
    I.exitTime m ω = ⊤ ↔ ∀ j : ℕ, m ≤ j → I.V j ω ≤ 1 := by
  constructor
  · intro htop j hmj
    have hlt : (j : ℕ∞) < I.exitTime m ω := by
      rw [htop]
      exact WithTop.coe_lt_top j
    exact (I.lt_exitTime_iff m j ω).mp hlt j hmj le_rfl
  · intro hall
    unfold exitTime
    have hemp : { k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ m ≤ n ∧ 1 < I.V n ω } = ∅ := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro n rfl hmn hgt
      linarith [hall n hmn]
    rw [hemp, sInf_empty]

lemma measurableSet_lt_exitTime (I : AdmissibleInstance) (m n : ℕ) :
    MeasurableSet[I.𝒢 n] { ω : I.Ω | (n : ℕ∞) < I.exitTime m ω } := by
  have heq : { ω : I.Ω | (n : ℕ∞) < I.exitTime m ω }
      = ⋂ j ∈ Finset.Icc m n, { ω : I.Ω | I.V j ω ≤ 1 } := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_Icc, I.lt_exitTime_iff]
    exact ⟨fun h j ⟨h1, h2⟩ => h j h1 h2, fun h j h1 h2 => h j ⟨h1, h2⟩⟩
  rw [heq]
  refine Finset.measurableSet_biInter _ fun j hj => ?_
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hVj : Measurable[I.𝒢 n] (I.V j) := (I.V_measurable j).mono (I.𝒢.mono hjn) le_rfl
  exact measurableSet_le hVj measurable_const

def truncV (I : AdmissibleInstance) (m n : ℕ) (ω : I.Ω) : ℝ :=
  if (n : ℕ∞) < I.exitTime m ω then I.V n ω else 0

def truncXiStep (I : AdmissibleInstance) (m n : ℕ) (ω : I.Ω) : ℝ :=
  if (n : ℕ∞) < I.exitTime m ω then I.xiStep n ω else 0

lemma truncV_bounds (I : AdmissibleInstance) {m n : ℕ} (hmn : m ≤ n) (ω : I.Ω) :
    0 ≤ I.truncV m n ω ∧ I.truncV m n ω ≤ 1 := by
  unfold truncV
  split_ifs with h
  · exact ⟨I.V_nonneg n ω, (I.lt_exitTime_iff m n ω).mp h n hmn le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma truncV_measurable (I : AdmissibleInstance) (m n : ℕ) :
    Measurable[I.𝒢 n] (I.truncV m n) :=
  Measurable.ite (I.measurableSet_lt_exitTime m n) (I.V_measurable n) measurable_const

lemma truncXiStep_condExp_zero (I : AdmissibleInstance) (m n : ℕ) :
    I.prob[I.truncXiStep m n | I.𝒢 n] =ᵐ[I.prob] 0 := by
  have hind : I.truncXiStep m n
      = { ω : I.Ω | (n : ℕ∞) < I.exitTime m ω }.indicator (I.xiStep n) := by
    funext ω
    by_cases h : (n : ℕ∞) < I.exitTime m ω <;> simp [truncXiStep, Set.indicator, h]
  rw [hind]
  obtain ⟨_, _, _, hxi_int⟩ := I.xiStep_integrable_and_bound n
  have hs := I.measurableSet_lt_exitTime m n
  filter_upwards [condExp_indicator hxi_int hs, I.xiStep_condExp_zero n] with ω h1 h0
  rw [h1]
  by_cases h : (n : ℕ∞) < I.exitTime m ω <;> simp [Set.indicator, h, h0]

theorem truncV_one_step_and_bound (I : AdmissibleInstance) {m n : ℕ}
    (hm : I.m₀ ≤ m) (hmn : m ≤ n) (ω : I.Ω) :
    I.truncV m (n + 1) ω
      ≤ (1 - I.cPrime / ((n : ℝ) + 1)) * I.truncV m n ω
        + I.KParam / ((n : ℝ) + 1) ^ 2 + I.truncXiStep m n ω ∧
      |I.truncXiStep m n ω| ≤ (I.BParam / ((n : ℝ) + 1)) * Real.sqrt (I.truncV m n ω) := by
  have hn₁ : I.N₁ ≤ n := (I.N₁_le_m₀.trans hm).trans hmn
  by_cases h : (n : ℕ∞) < I.exitTime m ω
  · have hVn1 : I.V n ω ≤ 1 := (I.lt_exitTime_iff m n ω).mp h n hmn le_rfl
    have htVn : I.truncV m n ω = I.V n ω := by simp [truncV, h]
    have htXi : I.truncXiStep m n ω = I.xiStep n ω := by simp [truncXiStep, h]
    have htVn1 : I.truncV m (n + 1) ω ≤ I.V (n + 1) ω := by
      unfold truncV
      split_ifs
      · exact le_rfl
      · exact I.V_nonneg (n + 1) ω
    obtain ⟨hrec, hxi⟩ := I.lyapunov_one_step hn₁ ω
    rw [htVn, htXi]
    exact ⟨htVn1.trans hrec, hxi hVn1⟩
  · have hnot1 : ¬(((n + 1 : ℕ) : ℕ∞) < I.exitTime m ω) := by
      intro hlt
      exact h (lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hlt)
    have htVn : I.truncV m n ω = 0 := by unfold truncV; rw [if_neg h]
    have htVn1 : I.truncV m (n + 1) ω = 0 := by unfold truncV; rw [if_neg hnot1]
    have htXi : I.truncXiStep m n ω = 0 := by unfold truncXiStep; rw [if_neg h]
    rw [htVn, htVn1, htXi]
    refine ⟨?_, ?_⟩
    · have := I.KParam_nonneg
      have : (0 : ℝ) ≤ I.KParam / ((n : ℝ) + 1) ^ 2 := by positivity
      linarith
    · simp

theorem truncV_condExp_mgf (I : AdmissibleInstance) {m n : ℕ}
    (hm : I.m₀ ≤ m) (hmn : m ≤ n) :
    I.prob[fun ω => Real.exp (I.γParam * ((n + 1 : ℕ) : ℝ) * I.truncV m (n + 1) ω) | I.𝒢 n]
      ≤ᵐ[I.prob]
      fun ω => Real.exp ((1 - I.ηParam / (n : ℝ)) * (I.γParam * (n : ℝ) * I.truncV m n ω)
        + I.γParam * I.KParam / ((n : ℝ) + 1)) := by
  have hγ_pos := I.γParam_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := (I.m₀_ge_two.trans hm).trans hmn
    exact_mod_cast (by omega : 0 < n)
  let X : I.Ω → ℝ := fun ω => I.γParam * ((n : ℝ) + 1) * I.truncXiStep m n ω
  let b : I.Ω → ℝ := fun ω => I.γParam * I.BParam * Real.sqrt (I.truncV m n ω)
  let A : I.Ω → ℝ := fun ω =>
    Real.exp (I.γParam * ((n : ℝ) + 1 - I.cPrime) * I.truncV m n ω + I.γParam * I.KParam / ((n : ℝ) + 1))
  have hpt : ∀ ω, Real.exp (I.γParam * ((n + 1 : ℕ) : ℝ) * I.truncV m (n + 1) ω)
      ≤ A ω * Real.exp (X ω) := by
    intro ω
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hrec := (I.truncV_one_step_and_bound hm hmn ω).1
    have hmul := mul_le_mul_of_nonneg_left hrec (mul_nonneg hγ_pos.le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))
    have hlhs : I.γParam * ((n + 1 : ℕ) : ℝ) * I.truncV m (n + 1) ω
        = I.γParam * ((n : ℝ) + 1) * I.truncV m (n + 1) ω := by push_cast; ring
    have hrhs : I.γParam * ((n : ℝ) + 1) *
          ((1 - I.cPrime / ((n : ℝ) + 1)) * I.truncV m n ω
            + I.KParam / ((n : ℝ) + 1) ^ 2 + I.truncXiStep m n ω)
        = (I.γParam * ((n : ℝ) + 1 - I.cPrime) * I.truncV m n ω + I.γParam * I.KParam / ((n : ℝ) + 1))
          + X ω := by
      dsimp only [X]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    linarith
  have hX_meas : Measurable X := by
    have hxi_m : Measurable (I.truncXiStep m n) := by
      have hxi_base : Measurable (I.xiStep n) := by
        obtain ⟨_, _, _, hint⟩ := I.xiStep_integrable_and_bound n
        have hPH_meas : Measurable (fun ω => I.PH₀ (I.x n ω) (I.Y n ω)) := by
          have hsm : StronglyMeasurable (fun p : Vec I.d × I.α =>
              ∫ y', I.H₀ p.1 y' ∂((I.P.prodMkLeft (Vec I.d)) p)) := by
            have hh' : StronglyMeasurable (fun q : (Vec I.d × I.α) × I.α => I.H₀ q.1.1 q.2) :=
              (I.hH₀_meas.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
            exact hh'.integral_kernel_prod_right'
          have hXY : Measurable (fun ω => (I.x n ω, I.Y n ω)) :=
            ((I.x_measurable n).mono (I.𝒢.le n) le_rfl).prodMk (I.hY_meas n)
          simpa [PH₀, Kernel.prodMkLeft_apply] using hsm.measurable.comp hXY
        have hM_meas : Measurable (I.martDiff n) :=
          (I.hH₀_meas.comp (((I.x_measurable n).mono (I.𝒢.le n) le_rfl).prodMk (I.hY_meas (n + 1)))).sub
            hPH_meas
        unfold xiStep
        exact measurable_const.mul
          (continuous_inner.measurable.comp
            (((I.gradM_z_measurable n).mono (I.𝒢.le n) le_rfl).prodMk hM_meas))
      exact Measurable.ite (I.𝒢.le n _ (I.measurableSet_lt_exitTime m n)) hxi_base measurable_const
    exact measurable_const.mul hxi_m
  have hb_meas : Measurable[I.𝒢 n] b :=
    measurable_const.mul (Real.continuous_sqrt.measurable.comp (I.truncV_measurable m n))
  have hb_nn : ∀ ω, 0 ≤ b ω := fun ω =>
    mul_nonneg (mul_nonneg hγ_pos.le I.BParam_pos.le) (Real.sqrt_nonneg _)
  have hb_le : ∀ ω, b ω ≤ I.γParam * I.BParam := fun ω => by
    have hle1 : Real.sqrt (I.truncV m n ω) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (I.truncV_bounds hmn ω).2
    dsimp only [b]
    have hcoeff : 0 ≤ I.γParam * I.BParam := mul_nonneg hγ_pos.le I.BParam_pos.le
    nlinarith
  have habs : ∀ ω, |X ω| ≤ b ω := fun ω => by
    dsimp only [X, b]
    rw [abs_mul, abs_of_pos (mul_pos hγ_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1))]
    have hxi := (I.truncV_one_step_and_bound hm hmn ω).2
    have hmul := mul_le_mul_of_nonneg_left hxi (mul_pos hγ_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)).le
    have hrew : I.γParam * ((n : ℝ) + 1) * (I.BParam / ((n : ℝ) + 1) * Real.sqrt (I.truncV m n ω))
        = I.γParam * I.BParam * Real.sqrt (I.truncV m n ω) := by
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    linarith
  have hX_ce0 : I.prob[X | I.𝒢 n] =ᵐ[I.prob] 0 := by
    have hsmul : X = (I.γParam * ((n : ℝ) + 1)) • I.truncXiStep m n := by
      funext ω; simp [X]
    rw [hsmul]
    filter_upwards [condExp_smul (I.γParam * ((n : ℝ) + 1)) (I.truncXiStep m n) (I.𝒢 n),
      I.truncXiStep_condExp_zero m n] with ω hsm h0
    rw [hsm, Pi.smul_apply, h0, Pi.zero_apply, smul_zero]
  have hhoeff := condExp_exp_le_of_abs_le (I.𝒢.le n) hX_meas hb_meas hb_nn hb_le habs hX_ce0
  have hA_sm : StronglyMeasurable[I.𝒢 n] A :=
    (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (I.truncV_measurable m n)).add measurable_const)).stronglyMeasurable
  have hA_bdd : ∀ ω, |A ω| ≤ Real.exp (I.γParam * ((n : ℝ) + 1) + I.γParam * I.KParam / ((n : ℝ) + 1)) := by
    intro ω
    dsimp only [A]
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hV := I.truncV_bounds hmn ω
    have hc : 0 ≤ I.cPrime := by linarith [I.cPrime_gt_one]
    have h1 : ((n : ℝ) + 1 - I.cPrime) * I.truncV m n ω ≤ ((n : ℝ) + 1) * 1 := by
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hγ_pos.le
    linarith
  have hexpX_int : Integrable (fun ω => Real.exp (X ω)) I.prob := by
    refine Integrable.of_bound (Real.continuous_exp.measurable.comp hX_meas).aestronglyMeasurable
      (Real.exp (I.γParam * I.BParam)) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((habs ω).trans (hb_le ω)))
  have hAexpX_int : Integrable (fun ω => A ω * Real.exp (X ω)) I.prob := by
    refine Integrable.of_bound
      ((hA_sm.mono (I.𝒢.le n)).aestronglyMeasurable.mul
        (Real.continuous_exp.measurable.comp hX_meas).aestronglyMeasurable)
      (Real.exp (I.γParam * ((n : ℝ) + 1) + I.γParam * I.KParam / ((n : ℝ) + 1))
        * Real.exp (I.γParam * I.BParam)) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (X ω))]
    exact mul_le_mul (hA_bdd ω)
      (Real.exp_le_exp.mpr ((le_abs_self _).trans ((habs ω).trans (hb_le ω))))
      (Real.exp_pos _).le (Real.exp_pos _).le
  have hlhs_int : Integrable (fun ω => Real.exp (I.γParam * ((n + 1 : ℕ) : ℝ) * I.truncV m (n + 1) ω)) I.prob := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((I.truncV_measurable m (n + 1)).mono (I.𝒢.le _) le_rfl))).aestronglyMeasurable
      (Real.exp (I.γParam * ((n + 1 : ℕ) : ℝ))) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hV1 := I.truncV_bounds (hmn.trans (Nat.le_succ n)) ω
    have hcoeff : 0 ≤ I.γParam * ((n + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hmono := condExp_mono (m := I.𝒢 n) hlhs_int hAexpX_int (ae_of_all _ hpt)
  have hmul := condExp_mul_of_stronglyMeasurable_left hA_sm hAexpX_int hexpX_int
  filter_upwards [hmono, hmul, hhoeff] with ω h1 h2 h3
  have hA_pos : 0 < A ω := Real.exp_pos _
  have hstep1 : (I.prob[fun ω => Real.exp (I.γParam * ((n + 1 : ℕ) : ℝ) * I.truncV m (n + 1) ω) | I.𝒢 n]) ω
      ≤ A ω * Real.exp (b ω ^ 2 / 2) := by
    calc (I.prob[fun ω => Real.exp (I.γParam * ((n + 1 : ℕ) : ℝ) * I.truncV m (n + 1) ω) | I.𝒢 n]) ω
        ≤ (I.prob[A * (fun ω => Real.exp (X ω)) | I.𝒢 n]) ω := h1
      _ = A ω * (I.prob[fun ω => Real.exp (X ω) | I.𝒢 n]) ω := h2
      _ ≤ A ω * Real.exp (b ω ^ 2 / 2) := mul_le_mul_of_nonneg_left h3 hA_pos.le
  refine hstep1.trans_eq ?_
  dsimp only [A, b]
  rw [← Real.exp_add]
  congr 1
  have hV_nn := (I.truncV_bounds hmn ω).1
  rw [mul_pow, Real.sq_sqrt hV_nn]
  have hBne : I.BParam ≠ 0 := I.BParam_pos.ne'
  have hnne : (n : ℝ) ≠ 0 := hn_pos.ne'
  unfold γParam ηParam
  field_simp
  ring

lemma rpow_integral_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {Z : Ω → ℝ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hZ_int : Integrable Z ρ) (hZ_ge : ∀ ω, 1 ≤ Z ω) :
    ∫ ω, (Z ω) ^ r ∂ρ ≤ (∫ ω, Z ω ∂ρ) ^ r := by
  set a : ℝ := ∫ ω, Z ω ∂ρ
  have ha_ge : 1 ≤ a := by
    have h1 : ∫ _ω, (1 : ℝ) ∂ρ ≤ ∫ ω, Z ω ∂ρ :=
      integral_mono (integrable_const 1) hZ_int hZ_ge
    simpa [a] using h1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge
  have hpt : ∀ ω, (Z ω) ^ r ≤ r * a ^ (r - 1) * Z ω + (1 - r) * a ^ r := by
    intro ω
    have hZ_pos : 0 < Z ω := lt_of_lt_of_le zero_lt_one (hZ_ge ω)
    have hdiv_nn : 0 ≤ Z ω / a := div_nonneg hZ_pos.le ha_pos.le
    have hyoung := Real.geom_mean_le_arith_mean2_weighted hr0.le (by linarith : 0 ≤ 1 - r)
      hdiv_nn zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hZ_pos.le ha_pos.le] at hyoung
    have har_pos : 0 < a ^ r := Real.rpow_pos_of_pos ha_pos r
    have hmul := mul_le_mul_of_nonneg_left hyoung har_pos.le
    rw [mul_div_cancel₀ _ har_pos.ne'] at hmul
    have hrhs : a ^ r * (r * (Z ω / a) + (1 - r)) = r * a ^ (r - 1) * Z ω + (1 - r) * a ^ r := by
      have hpow : a ^ r / a = a ^ (r - 1) := by
        rw [Real.rpow_sub ha_pos, Real.rpow_one]
      calc a ^ r * (r * (Z ω / a) + (1 - r))
          = r * (a ^ r / a) * Z ω + (1 - r) * a ^ r := by ring
        _ = r * a ^ (r - 1) * Z ω + (1 - r) * a ^ r := by rw [hpow]
    linarith
  have hZr_int : Integrable (fun ω => (Z ω) ^ r) ρ := by
    refine Integrable.mono' ((hZ_int.const_mul (r * a ^ (r - 1))).add (integrable_const ((1 - r) * a ^ r)))
      ((continuous_id.rpow_const fun _ => Or.inr hr0.le).comp_aestronglyMeasurable
        hZ_int.aestronglyMeasurable) ?_
    filter_upwards with ω
    have hZ_pos : 0 < Z ω := lt_of_lt_of_le zero_lt_one (hZ_ge ω)
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hZ_pos r)]
    exact hpt ω
  calc ∫ ω, (Z ω) ^ r ∂ρ
      ≤ ∫ ω, (r * a ^ (r - 1) * Z ω + (1 - r) * a ^ r) ∂ρ :=
        integral_mono hZr_int
          ((hZ_int.const_mul (r * a ^ (r - 1))).add (integrable_const ((1 - r) * a ^ r))) hpt
    _ = r * a ^ (r - 1) * a + (1 - r) * a ^ r := by
        rw [integral_add (hZ_int.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, measureReal_univ_eq_one, one_smul]
    _ = a ^ r := by
        have hpow : a ^ (r - 1) * a = a ^ r := by
          rw [Real.rpow_sub ha_pos, Real.rpow_one, div_mul_cancel₀ _ ha_pos.ne']
        calc r * a ^ (r - 1) * a + (1 - r) * a ^ r
            = r * (a ^ (r - 1) * a) + (1 - r) * a ^ r := by ring
          _ = r * a ^ r + (1 - r) * a ^ r := by rw [hpow]
          _ = a ^ r := by ring

def truncMgf (I : AdmissibleInstance) (m n : ℕ) : ℝ :=
  ∫ ω, Real.exp (I.γParam * (n : ℝ) * I.truncV m n ω) ∂I.prob

def expMomentBound (I : AdmissibleInstance) (m : ℕ) : ℝ :=
  max (Real.log (I.truncMgf m m)) (I.γParam * I.KParam / I.ηParam)

lemma truncMgf_integrable (I : AdmissibleInstance) {m n : ℕ} (hmn : m ≤ n) :
    Integrable (fun ω => Real.exp (I.γParam * (n : ℝ) * I.truncV m n ω)) I.prob := by
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((I.truncV_measurable m n).mono (I.𝒢.le n) le_rfl))).aestronglyMeasurable
    (Real.exp (I.γParam * (n : ℝ))) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hV := I.truncV_bounds hmn ω
  have hcoeff : 0 ≤ I.γParam * (n : ℝ) := mul_nonneg I.γParam_pos.le (Nat.cast_nonneg n)
  nlinarith

lemma truncMgf_ge_one (I : AdmissibleInstance) {m n : ℕ} (hmn : m ≤ n) :
    1 ≤ I.truncMgf m n := by
  unfold truncMgf
  have hge : ∀ ω, (1 : ℝ) ≤ Real.exp (I.γParam * (n : ℝ) * I.truncV m n ω) := fun ω => by
    rw [← Real.exp_zero]
    refine Real.exp_le_exp.mpr ?_
    have := I.γParam_pos.le
    have := (I.truncV_bounds hmn ω).1
    positivity
  simpa using integral_mono (integrable_const (1 : ℝ)) (I.truncMgf_integrable hmn) hge

lemma log_truncMgf_step (I : AdmissibleInstance) {m n : ℕ} (hm : I.m₀ ≤ m) (hmn : m ≤ n) :
    Real.log (I.truncMgf m (n + 1))
      ≤ (1 - I.ηParam / (n : ℝ)) * Real.log (I.truncMgf m n)
        + I.γParam * I.KParam / (n : ℝ) := by
  have hn_m₀ : I.m₀ ≤ n := hm.trans hmn
  obtain ⟨hη0, hη1⟩ := I.ηParam_div_bounds hn_m₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := I.m₀_ge_two.trans hn_m₀
    exact_mod_cast (by omega : 0 < n)
  have hr0 : 0 < 1 - I.ηParam / (n : ℝ) := by linarith
  have hr1 : 1 - I.ηParam / (n : ℝ) < 1 := by linarith
  have hrhs_int : Integrable (fun ω =>
      Real.exp ((1 - I.ηParam / (n : ℝ)) * (I.γParam * (n : ℝ) * I.truncV m n ω)
        + I.γParam * I.KParam / ((n : ℝ) + 1))) I.prob := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul
          (measurable_const.mul ((I.truncV_measurable m n).mono (I.𝒢.le n) le_rfl))).add
          measurable_const)).aestronglyMeasurable
      (Real.exp ((1 - I.ηParam / (n : ℝ)) * (I.γParam * (n : ℝ))
        + I.γParam * I.KParam / ((n : ℝ) + 1))) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hV := I.truncV_bounds hmn ω
    have hcoeff : 0 ≤ (1 - I.ηParam / (n : ℝ)) * (I.γParam * (n : ℝ)) := by
      have := I.γParam_pos.le; positivity
    nlinarith
  have hE1 : I.truncMgf m (n + 1)
      ≤ ∫ ω, Real.exp ((1 - I.ηParam / (n : ℝ)) * (I.γParam * (n : ℝ) * I.truncV m n ω)
          + I.γParam * I.KParam / ((n : ℝ) + 1)) ∂I.prob := by
    have h1 := integral_mono_ae integrable_condExp hrhs_int (I.truncV_condExp_mgf hm hmn)
    rwa [integral_condExp (I.𝒢.le n)] at h1
  have hrhs_eq : (∫ ω, Real.exp ((1 - I.ηParam / (n : ℝ)) * (I.γParam * (n : ℝ) * I.truncV m n ω)
        + I.γParam * I.KParam / ((n : ℝ) + 1)) ∂I.prob)
      = Real.exp (I.γParam * I.KParam / ((n : ℝ) + 1))
        * ∫ ω, (Real.exp (I.γParam * (n : ℝ) * I.truncV m n ω)) ^ (1 - I.ηParam / (n : ℝ)) ∂I.prob := by
    rw [← integral_const_mul]
    congr 1; funext ω
    rw [Real.exp_add, mul_comm (Real.exp (I.γParam * I.KParam / ((n : ℝ) + 1))), ← Real.exp_mul]
    congr 1; congr 1; ring
  have hge_one : ∀ ω, (1 : ℝ) ≤ Real.exp (I.γParam * (n : ℝ) * I.truncV m n ω) := fun ω => by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg (mul_nonneg I.γParam_pos.le (Nat.cast_nonneg n))
      (I.truncV_bounds hmn ω).1)
  have hj := rpow_integral_le hr0 hr1 (I.truncMgf_integrable hmn) hge_one
  have hE_le : I.truncMgf m (n + 1)
      ≤ Real.exp (I.γParam * I.KParam / ((n : ℝ) + 1))
        * (I.truncMgf m n) ^ (1 - I.ηParam / (n : ℝ)) := by
    rw [hrhs_eq] at hE1
    exact hE1.trans (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le)
  have hE1_pos : 0 < I.truncMgf m (n + 1) :=
    lt_of_lt_of_le zero_lt_one (I.truncMgf_ge_one (hmn.trans (Nat.le_succ n)))
  have hEn_pos : 0 < I.truncMgf m n :=
    lt_of_lt_of_le zero_lt_one (I.truncMgf_ge_one hmn)
  have hlog := Real.log_le_log hE1_pos hE_le
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hEn_pos _).ne',
    Real.log_exp, Real.log_rpow hEn_pos] at hlog
  have hdiv_le : I.γParam * I.KParam / ((n : ℝ) + 1) ≤ I.γParam * I.KParam / (n : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg I.γParam_pos.le I.KParam_nonneg) hn_pos (by linarith)
  linarith

theorem truncV_mgf_uniform_bound (I : AdmissibleInstance) {m : ℕ} (hm : I.m₀ ≤ m) :
    ∀ n : ℕ, m ≤ n →
      I.truncMgf m n ≤ Real.exp (I.expMomentBound m) := by
  have hL_le : ∀ k : ℕ, Real.log (I.truncMgf m (m + k)) ≤ I.expMomentBound m := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, expMomentBound]
      exact le_max_left _ _
    | succ k ih =>
      have hmk : m ≤ m + k := Nat.le_add_right m k
      have hn_m₀ : I.m₀ ≤ m + k := hm.trans hmk
      obtain ⟨hη0, hη1⟩ := I.ηParam_div_bounds hn_m₀
      have hstep := I.log_truncMgf_step hm hmk
      have hM_ge : I.γParam * I.KParam / I.ηParam ≤ I.expMomentBound m := le_max_right _ _
      have hrew : (1 - I.ηParam / ((m + k : ℕ) : ℝ)) * I.expMomentBound m
          + I.γParam * I.KParam / ((m + k : ℕ) : ℝ)
          = I.expMomentBound m
            - (I.ηParam / ((m + k : ℕ) : ℝ)) * (I.expMomentBound m - I.γParam * I.KParam / I.ηParam) := by
        have hηne : I.ηParam ≠ 0 := I.ηParam_pos.ne'
        have hn_ne : ((m + k : ℕ) : ℝ) ≠ 0 := by
          have : 2 ≤ m + k := I.m₀_ge_two.trans hn_m₀
          exact_mod_cast (by omega : m + k ≠ 0)
        field_simp
        ring
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - I.ηParam / ((m + k : ℕ) : ℝ))
      have hnn : 0 ≤ (I.ηParam / ((m + k : ℕ) : ℝ)) * (I.expMomentBound m - I.γParam * I.KParam / I.ηParam) :=
        mul_nonneg hη0.le (by linarith)
      have hidx : m + (k + 1) = (m + k) + 1 := by omega
      rw [hidx]
      linarith
  intro n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hEn_pos : 0 < I.truncMgf m (m + k) := lt_of_lt_of_le zero_lt_one (I.truncMgf_ge_one hmn)
  calc I.truncMgf m (m + k)
      = Real.exp (Real.log (I.truncMgf m (m + k))) := (Real.exp_log hEn_pos).symm
    _ ≤ Real.exp (I.expMomentBound m) := Real.exp_le_exp.mpr (hL_le k)

-- Module 5: Finite-horizon Ville maximal inequality, dyadic Borel-Cantelli, delocalization,
-- and terminal LIL almost-sure convergence rate theorem.

lemma finite_supermartingale_ville {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    (ℱ : Filtration ℕ mΩ) (S : ℕ → Ω → ℝ) (N : ℕ)
    (hS_meas : ∀ j ≤ N, StronglyMeasurable[ℱ j] (S j))
    (hS_int : ∀ j ≤ N, Integrable (S j) ρ)
    (hS_nn : ∀ j ≤ N, ∀ ω, 0 ≤ S j ω)
    (hS_sup : ∀ j < N, ρ[S (j + 1) | ℱ j] ≤ᵐ[ρ] S j)
    (lam : ℝ) :
    lam * ρ.real { ω | ∃ j ≤ N, lam ≤ S j ω } ≤ ∫ ω, S 0 ω ∂ρ := by
  let A : ℕ → Set Ω := fun j => { ω | (∀ i < j, S i ω < lam) ∧ lam ≤ S j ω }
  let B : ℕ → Set Ω := fun k => { ω | ∀ i ≤ k, S i ω < lam }
  have hA_meas : ∀ j ≤ N, MeasurableSet[ℱ j] (A j) := by
    intro j hj
    have heq : A j = (⋂ i ∈ Finset.range j, { ω | S i ω < lam }) ∩ { ω | lam ≤ S j ω } := by
      ext ω
      simp [A, Finset.mem_range]
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · refine Finset.measurableSet_biInter _ fun i hi => ?_
      have hij : i ≤ j := (Finset.mem_range.mp hi).le
      have hSi : Measurable[ℱ j] (S i) := (hS_meas i (hij.trans hj)).measurable.mono (ℱ.mono hij) le_rfl
      exact measurableSet_lt hSi measurable_const
    · exact measurableSet_le measurable_const (hS_meas j hj).measurable
  have hB_meas : ∀ k ≤ N, MeasurableSet[ℱ k] (B k) := by
    intro k hk
    have heq : B k = ⋂ i ∈ Finset.range (k + 1), { ω | S i ω < lam } := by
      ext ω
      simp [B, Finset.mem_range, Nat.lt_succ_iff]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hSi : Measurable[ℱ k] (S i) := (hS_meas i (hik.trans hk)).measurable.mono (ℱ.mono hik) le_rfl
    exact measurableSet_lt hSi measurable_const
  have hAB_disj : ∀ k, Disjoint (A (k + 1)) (B (k + 1)) := by
    intro k
    rw [Set.disjoint_iff_inter_eq_empty]
    ext ω
    simp only [A, B, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨_, hge⟩ hlt
    linarith [hlt (k + 1) le_rfl]
  have hAB_union : ∀ k, A (k + 1) ∪ B (k + 1) = B k := by
    intro k
    ext ω
    simp only [A, B, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h1, _⟩ | h2) i hik
      · exact h1 i (Nat.lt_succ_of_le hik)
      · exact h2 i (hik.trans (Nat.le_succ k))
    · intro h
      by_cases hge : lam ≤ S (k + 1) ω
      · left
        exact ⟨fun i hi => h i (Nat.lt_succ_iff.mp hi), hge⟩
      · right
        push_neg at hge
        intro i hi
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact hge
        · exact h i (Nat.lt_succ_iff.mp hlt)
  have hinv : ∀ k ≤ N,
      (∑ j ∈ Finset.range (k + 1), ∫ ω in A j, S j ω ∂ρ) + ∫ ω in B k, S k ω ∂ρ
        ≤ ∫ ω, S 0 ω ∂ρ := by
    intro k
    induction k with
    | zero =>
      intro _
      have hA0 : A 0 = { ω | lam ≤ S 0 ω } := by
        ext ω; simp [A]
      have hB0 : B 0 = { ω | S 0 ω < lam } := by
        ext ω; simp [B]
      have hdisj : Disjoint (A 0) (B 0) := by
        rw [hA0, hB0, Set.disjoint_iff_inter_eq_empty]
        ext ω; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨h1, h2⟩; linarith
      have hunion : A 0 ∪ B 0 = Set.univ := by
        rw [hA0, hB0]
        ext ω; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        exact le_or_gt lam (S 0 ω)
      have hB0m : MeasurableSet (B 0) := ℱ.le 0 _ (hB_meas 0 (Nat.zero_le N))
      rw [Finset.sum_range_one, ← setIntegral_union hdisj hB0m
        (hS_int 0 (Nat.zero_le N)).integrableOn (hS_int 0 (Nat.zero_le N)).integrableOn,
        hunion, setIntegral_univ]
    | succ k ih =>
      intro hk1
      have hk : k ≤ N := (Nat.le_succ k).trans hk1
      have hk_lt : k < N := Nat.lt_of_succ_le hk1
      have hBk_m : MeasurableSet[ℱ k] (B k) := hB_meas k hk
      have hBk1_m : MeasurableSet (B (k + 1)) := ℱ.le (k + 1) _ (hB_meas (k + 1) hk1)
      have hstep : ∫ ω in B k, S (k + 1) ω ∂ρ ≤ ∫ ω in B k, S k ω ∂ρ := by
        rw [← setIntegral_condExp (ℱ.le k) (hS_int (k + 1) hk1) hBk_m]
        exact setIntegral_mono_ae integrable_condExp.integrableOn (hS_int k hk).integrableOn (hS_sup k hk_lt)
      have hsplit : ∫ ω in A (k + 1), S (k + 1) ω ∂ρ + ∫ ω in B (k + 1), S (k + 1) ω ∂ρ
          = ∫ ω in B k, S (k + 1) ω ∂ρ := by
        rw [← setIntegral_union (hAB_disj k) hBk1_m
          (hS_int (k + 1) hk1).integrableOn (hS_int (k + 1) hk1).integrableOn,
          hAB_union k]
      rw [Finset.sum_range_succ]
      have hih := ih hk
      linarith
  have hE_eq : { ω | ∃ j ≤ N, lam ≤ S j ω } = ⋃ j ∈ Finset.range (N + 1), A j := by
    classical
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · intro h
      have hex : ∃ j, lam ≤ S j ω := by obtain ⟨j, _, hj⟩ := h; exact ⟨j, hj⟩
      let j₀ := Nat.find hex
      have hj₀_spec : lam ≤ S j₀ ω := Nat.find_spec hex
      have hj₀_le : j₀ ≤ N := by
        obtain ⟨j, hjN, hj⟩ := h
        exact (Nat.find_min' hex hj).trans hjN
      refine ⟨j₀, hj₀_le, fun i hi => ?_, hj₀_spec⟩
      exact lt_of_not_ge (Nat.find_min hex hi)
    · rintro ⟨j, hjN, _, hge⟩
      exact ⟨j, hjN, hge⟩
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ) A := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    ext ω
    simp only [A, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [h2a j₁ hlt]
    · linarith [h1a j₂ hgt]
  have hmeas_E : ρ.real { ω | ∃ j ≤ N, lam ≤ S j ω }
      = ∑ j ∈ Finset.range (N + 1), ρ.real (A j) := by
    rw [hE_eq, measureReal_def, measure_biUnion_finset hA_disj
      (fun j hj => ℱ.le j _ (hA_meas j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))]
    rw [ENNReal.toReal_sum (fun j _ => measure_ne_top ρ _)]
    rfl
  have hterm : ∀ j ∈ Finset.range (N + 1), lam * ρ.real (A j) ≤ ∫ ω in A j, S j ω ∂ρ := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hconst : lam * ρ.real (A j) = ∫ _ω in A j, lam ∂ρ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact setIntegral_mono_on (integrable_const lam).integrableOn (hS_int j hjN).integrableOn
      (ℱ.le j _ (hA_meas j hjN)) (fun ω hω => hω.2)
  have hBN_nn : 0 ≤ ∫ ω in B N, S N ω ∂ρ :=
    setIntegral_nonneg (ℱ.le N _ (hB_meas N le_rfl)) (fun ω _ => hS_nn N le_rfl ω)
  calc lam * ρ.real { ω | ∃ j ≤ N, lam ≤ S j ω }
      = ∑ j ∈ Finset.range (N + 1), lam * ρ.real (A j) := by
        rw [hmeas_E, Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (N + 1), ∫ ω in A j, S j ω ∂ρ :=
        Finset.sum_le_sum hterm
    _ ≤ (∑ j ∈ Finset.range (N + 1), ∫ ω in A j, S j ω ∂ρ) + ∫ ω in B N, S N ω ∂ρ := by
        linarith
    _ ≤ ∫ ω, S 0 ω ∂ρ := hinv N le_rfl

lemma harmonic_dyadic_sum_lt_one (k : ℕ) :
    ∑ j ∈ Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)), (1 : ℝ) / ((j : ℝ) + 1) < 1 := by
  have hterm : ∀ j ∈ Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)),
      (1 : ℝ) / ((j : ℝ) + 1) ≤ (1 : ℝ) / (((2 : ℕ) ^ k : ℕ) + 1 : ℝ) := by
    intro j hj
    have hge : (2 : ℕ) ^ k ≤ j := (Finset.mem_Ico.mp hj).1
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (((2 : ℕ) ^ k : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hge
    linarith
  have hcard : (Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1))).card = 2 ^ k := by
    rw [Nat.card_Ico, pow_succ]
    omega
  calc ∑ j ∈ Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)), (1 : ℝ) / ((j : ℝ) + 1)
      ≤ ∑ _j ∈ Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)), (1 : ℝ) / (((2 : ℕ) ^ k : ℕ) + 1 : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (((2 : ℕ) ^ k : ℕ) : ℝ) / ((((2 : ℕ) ^ k : ℕ) : ℝ) + 1) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        ring
    _ < 1 := by
        rw [div_lt_one (by positivity)]
        linarith

lemma dyadic_block_bad_prob (I : AdmissibleInstance) {m k : ℕ}
    (hm : I.m₀ ≤ m) (hmk : m ≤ 2 ^ k) (hk : 1 ≤ k) :
    I.prob { ω | ∃ n ∈ Finset.Icc ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)),
        (2 / I.γParam) * Real.log (k : ℝ) ≤ (n : ℝ) * I.truncV m n ω }
      ≤ ENNReal.ofReal (Real.exp (I.expMomentBound m + I.γParam * I.KParam) / (k : ℝ) ^ 2) := by
  let ℱ : Filtration ℕ I.mΩ :=
    { seq := fun j => I.𝒢 (2 ^ k + j)
      mono' := fun _ _ hij => I.𝒢.mono (Nat.add_le_add_left hij (2 ^ k))
      le' := fun j => I.𝒢.le (2 ^ k + j) }
  let drift : ℕ → ℝ := fun j =>
    I.γParam * I.KParam * ∑ r ∈ Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ k + j), (1 : ℝ) / ((r : ℝ) + 1)
  let S : ℕ → I.Ω → ℝ := fun j ω =>
    Real.exp (I.γParam * ((2 ^ k + j : ℕ) : ℝ) * I.truncV m (2 ^ k + j) ω - drift j)
  have hS_meas : ∀ j ≤ 2 ^ k, StronglyMeasurable[ℱ j] (S j) := by
    intro j _
    exact (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (I.truncV_measurable m (2 ^ k + j))).sub measurable_const)).stronglyMeasurable
  have hS_int : ∀ j ≤ 2 ^ k, Integrable (S j) I.prob := by
    intro j _
    have hmj : m ≤ 2 ^ k + j := hmk.trans (Nat.le_add_right _ _)
    have hfactor : S j = fun ω => Real.exp (-drift j) *
        Real.exp (I.γParam * ((2 ^ k + j : ℕ) : ℝ) * I.truncV m (2 ^ k + j) ω) := by
      funext ω
      dsimp only [S]
      rw [sub_eq_add_neg, add_comm, Real.exp_add]
    rw [hfactor]
    exact (I.truncMgf_integrable hmj).const_mul _
  have hS_nn : ∀ j ≤ 2 ^ k, ∀ ω, 0 ≤ S j ω := fun _ _ _ => (Real.exp_pos _).le
  have hS_sup : ∀ j < 2 ^ k, I.prob[S (j + 1) | ℱ j] ≤ᵐ[I.prob] S j := by
    intro j _
    set n := 2 ^ k + j
    have hmn : m ≤ n := hmk.trans (Nat.le_add_right _ _)
    have hn_m₀ : I.m₀ ≤ n := hm.trans hmn
    have hdrift_succ : drift (j + 1) = drift j + I.γParam * I.KParam / ((n : ℝ) + 1) := by
      dsimp only [drift]
      have hidx : (2 : ℕ) ^ k + (j + 1) = n + 1 := by omega
      rw [hidx, Finset.sum_Ico_succ_top (Nat.le_add_right ((2 : ℕ) ^ k) j), mul_add]
      congr 1; ring
    have hS1_eq : S (j + 1) = (Real.exp (-drift (j + 1))) •
        fun ω => Real.exp (I.γParam * ((n + 1 : ℕ) : ℝ) * I.truncV m (n + 1) ω) := by
      funext ω
      dsimp only [S]
      have hidx : 2 ^ k + (j + 1) = n + 1 := by omega
      rw [hidx, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, add_comm, Real.exp_add]
    rw [hS1_eq]
    have hce_smul := condExp_smul (μ := I.prob) (Real.exp (-drift (j + 1)))
      (fun ω => Real.exp (I.γParam * ((n + 1 : ℕ) : ℝ) * I.truncV m (n + 1) ω)) (ℱ j)
    have hmgf := I.truncV_condExp_mgf hm hmn
    obtain ⟨hη0, _⟩ := I.ηParam_div_bounds hn_m₀
    filter_upwards [hce_smul, hmgf] with ω hsm hm'
    rw [hsm, Pi.smul_apply, smul_eq_mul]
    have hstep1 : Real.exp (-drift (j + 1)) *
          (I.prob[fun ω => Real.exp (I.γParam * ((n + 1 : ℕ) : ℝ) * I.truncV m (n + 1) ω) | I.𝒢 n]) ω
        ≤ Real.exp (-drift (j + 1)) *
          Real.exp ((1 - I.ηParam / (n : ℝ)) * (I.γParam * (n : ℝ) * I.truncV m n ω)
            + I.γParam * I.KParam / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hm' (Real.exp_pos _).le
    refine hstep1.trans ?_
    rw [← Real.exp_add]
    dsimp only [S]
    refine Real.exp_le_exp.mpr ?_
    rw [hdrift_succ]
    have hnn : 0 ≤ (I.ηParam / (n : ℝ)) * (I.γParam * (n : ℝ) * I.truncV m n ω) := by
      have := I.γParam_pos.le
      have := (I.truncV_bounds hmn ω).1
      positivity
    linarith
  let lam : ℝ := Real.exp (2 * Real.log (k : ℝ) - I.γParam * I.KParam)
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hville := finite_supermartingale_ville ℱ S (2 ^ k) hS_meas hS_int hS_nn hS_sup lam
  have hS0_le : ∫ ω, S 0 ω ∂I.prob ≤ Real.exp (I.expMomentBound m) := by
    have hS0 : S 0 = fun ω => Real.exp (I.γParam * ((2 ^ k : ℕ) : ℝ) * I.truncV m (2 ^ k) ω) := by
      funext ω
      simp [S, drift]
    rw [hS0]
    exact I.truncV_mgf_uniform_bound hm (2 ^ k) hmk
  have hsub : { ω | ∃ n ∈ Finset.Icc ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)),
        (2 / I.γParam) * Real.log (k : ℝ) ≤ (n : ℝ) * I.truncV m n ω }
      ⊆ { ω | ∃ j ≤ 2 ^ k, lam ≤ S j ω } := by
    rintro ω ⟨n, hn_mem, hn_ge⟩
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_mem
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn_lo
    have hj_le : j ≤ 2 ^ k := by rw [pow_succ] at hn_hi; omega
    refine ⟨j, hj_le, ?_⟩
    dsimp only [lam, S, drift]
    refine Real.exp_le_exp.mpr ?_
    have hγ_pos := I.γParam_pos
    have h1 : 2 * Real.log (k : ℝ) ≤ I.γParam * ((2 ^ k + j : ℕ) : ℝ) * I.truncV m (2 ^ k + j) ω := by
      have hmul := mul_le_mul_of_nonneg_left hn_ge hγ_pos.le
      have hrew : I.γParam * (2 / I.γParam * Real.log (k : ℝ)) = 2 * Real.log (k : ℝ) := by
        field_simp [hγ_pos.ne']
      linarith
    have h2 : ∑ r ∈ Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ k + j), (1 : ℝ) / ((r : ℝ) + 1) ≤ 1 := by
      have hsub_ico : Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ k + j)
          ⊆ Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)) :=
        Finset.Ico_subset_Ico le_rfl (by rw [pow_succ]; omega)
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub_ico
        (fun r _ _ => div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1))
      exact hsum_le.trans (harmonic_dyadic_sum_lt_one k).le
    have h3 : I.γParam * I.KParam * ∑ r ∈ Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ k + j), (1 : ℝ) / ((r : ℝ) + 1)
        ≤ I.γParam * I.KParam := by
      have hnn : 0 ≤ I.γParam * I.KParam := mul_nonneg hγ_pos.le I.KParam_nonneg
      nlinarith
    linarith
  have hreal_mono : I.prob.real { ω | ∃ n ∈ Finset.Icc ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)),
        (2 / I.γParam) * Real.log (k : ℝ) ≤ (n : ℝ) * I.truncV m n ω }
      ≤ I.prob.real { ω | ∃ j ≤ 2 ^ k, lam ≤ S j ω } :=
    measureReal_mono hsub
  have hprob_real : I.prob.real { ω | ∃ n ∈ Finset.Icc ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)),
        (2 / I.γParam) * Real.log (k : ℝ) ≤ (n : ℝ) * I.truncV m n ω }
      ≤ Real.exp (I.expMomentBound m + I.γParam * I.KParam) / (k : ℝ) ^ 2 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlam_eq : lam = (k : ℝ) ^ 2 * Real.exp (-(I.γParam * I.KParam)) := by
      dsimp only [lam]
      rw [sub_eq_add_neg, Real.exp_add]
      congr 1
      have h2log : 2 * Real.log (k : ℝ) = Real.log ((k : ℝ) ^ 2) := by
        rw [Real.log_pow]; norm_num
      rw [h2log, Real.exp_log (sq_pos_of_pos hk_pos)]
    have h1 : lam * I.prob.real { ω | ∃ n ∈ Finset.Icc ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)),
          (2 / I.γParam) * Real.log (k : ℝ) ≤ (n : ℝ) * I.truncV m n ω }
        ≤ Real.exp (I.expMomentBound m) :=
      (mul_le_mul_of_nonneg_left hreal_mono hlam_pos.le).trans (hville.trans hS0_le)
    rw [le_div_iff₀ (sq_pos_of_pos hk_pos)]
    rw [hlam_eq] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (I.γParam * I.KParam)).le
    have hlhs : (k : ℝ) ^ 2 * Real.exp (-(I.γParam * I.KParam))
          * I.prob.real { ω | ∃ n ∈ Finset.Icc ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)),
              (2 / I.γParam) * Real.log (k : ℝ) ≤ (n : ℝ) * I.truncV m n ω }
          * Real.exp (I.γParam * I.KParam)
        = I.prob.real { ω | ∃ n ∈ Finset.Icc ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)),
              (2 / I.γParam) * Real.log (k : ℝ) ≤ (n : ℝ) * I.truncV m n ω }
          * (k : ℝ) ^ 2 := by
      have hcancel : Real.exp (-(I.γParam * I.KParam)) * Real.exp (I.γParam * I.KParam) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc (k : ℝ) ^ 2 * Real.exp (-(I.γParam * I.KParam))
            * I.prob.real { ω | ∃ n ∈ Finset.Icc ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)),
                (2 / I.γParam) * Real.log (k : ℝ) ≤ (n : ℝ) * I.truncV m n ω }
            * Real.exp (I.γParam * I.KParam)
          = I.prob.real { ω | ∃ n ∈ Finset.Icc ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)),
                (2 / I.γParam) * Real.log (k : ℝ) ≤ (n : ℝ) * I.truncV m n ω }
            * (k : ℝ) ^ 2 * (Real.exp (-(I.γParam * I.KParam)) * Real.exp (I.γParam * I.KParam)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    rw [hlhs, ← Real.exp_add] at hmul
    exact hmul
  rw [← ENNReal.ofReal_toReal (measure_ne_top I.prob _)]
  exact ENNReal.ofReal_le_ofReal hprob_real

lemma tendsto_log_log_nat_atTop :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem truncV_lil_ae (I : AdmissibleInstance) {m : ℕ} (hm : I.m₀ ≤ m) :
    ∀ᵐ ω ∂I.prob, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) * I.truncV m n ω) / Real.log (Real.log (n : ℝ)) ≤ 2 / I.γParam + ε := by
  let bad : ℕ → Set I.Ω := fun k =>
    if 1 ≤ k ∧ m ≤ 2 ^ k then
      { ω | ∃ n ∈ Finset.Icc ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)),
          (2 / I.γParam) * Real.log (k : ℝ) ≤ (n : ℝ) * I.truncV m n ω }
    else ∅
  have hsum_ne_top : (∑' k : ℕ, I.prob (bad k)) ≠ ⊤ := by
    let C : ℝ := Real.exp (I.expMomentBound m + I.γParam * I.KParam)
    have hC_nn : 0 ≤ C := (Real.exp_pos _).le
    have hle : ∀ k : ℕ, I.prob (bad k) ≤ ENNReal.ofReal (C / (k : ℝ) ^ 2) := by
      intro k
      dsimp only [bad]
      split_ifs with h
      · exact I.dyadic_block_bad_prob hm h.2 h.1
      · simp
    have hreal_sum : Summable (fun k : ℕ => C / (k : ℝ) ^ 2) := by
      have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      refine (hbase.mul_left C).congr fun k => ?_; ring
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, ENNReal.ofReal (C / (k : ℝ) ^ 2)) ?_
      (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg hC_nn (sq_nonneg _)) hreal_sum]
    exact ENNReal.ofReal_ne_top
  have hbc : I.prob (Filter.limsup bad atTop) = 0 :=
    measure_limsup_atTop_eq_zero hsum_ne_top
  have hae_not_bad : ∀ᵐ ω ∂I.prob, ∀ᶠ k : ℕ in atTop, ω ∉ bad k := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hbc
    rw [Set.mem_setOf_eq, Filter.not_eventually] at hω
    have hfreq := Filter.frequently_atTop.mp hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    refine Set.mem_iInter.mpr fun i => ?_
    obtain ⟨j, hij, hj⟩ := hfreq i
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, not_not.mp hj⟩⟩
  filter_upwards [hae_not_bad] with ω hω
  rw [Filter.eventually_atTop] at hω
  obtain ⟨k₁, hk₁⟩ := hω
  let k₀ : ℕ := max (max k₁ 1) m
  have hk₀_ge1 : 1 ≤ k₀ := (le_max_right k₁ 1).trans (le_max_left _ _)
  have hk₀_pow : m ≤ 2 ^ k₀ := (le_max_right _ m).trans (Nat.lt_two_pow_self.le)
  intro ε hε
  have hll_top := tendsto_log_log_nat_atTop
  have hdiv_zero : Tendsto (fun n : ℕ =>
      (2 / I.γParam) * |Real.log (Real.log 2)| / Real.log (Real.log (n : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hll_top
  have hev_small : ∀ᶠ n : ℕ in atTop,
      (2 / I.γParam) * |Real.log (Real.log 2)| / Real.log (Real.log (n : ℝ)) ≤ ε :=
    hdiv_zero.eventually (Iic_mem_nhds hε)
  have hev_ll : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < Real.log (Real.log (n : ℝ)) :=
    hll_top.eventually (eventually_gt_atTop 1)
  have hev_n : ∀ᶠ n : ℕ in atTop, max (2 ^ k₀) 2 ≤ n := eventually_ge_atTop _
  filter_upwards [hev_small, hev_ll, hev_n] with n hsmall hll hn_ge
  have hn_pow : 2 ^ k₀ ≤ n := (le_max_left _ _).trans hn_ge
  have hn_two : 2 ≤ n := (le_max_right _ _).trans hn_ge
  let k : ℕ := Nat.log 2 n
  have hk_ge_k₀ : k₀ ≤ k := Nat.le_log_of_pow_le (by norm_num) hn_pow
  have hk_ge_k₁ : k₁ ≤ k := ((le_max_left k₁ 1).trans (le_max_left _ _)).trans hk_ge_k₀
  have hk_ge1 : 1 ≤ k := hk₀_ge1.trans hk_ge_k₀
  have hk_pow : m ≤ 2 ^ k := hk₀_pow.trans (Nat.pow_le_pow_right (by norm_num) hk_ge_k₀)
  have hn_mem : n ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1)) :=
    Finset.mem_Icc.mpr ⟨Nat.pow_log_le_self 2 (by omega), (Nat.lt_pow_succ_log_self (by norm_num) n).le⟩
  have hnot_bad : ω ∉ bad k := hk₁ k hk_ge_k₁
  have hn_lt : (n : ℝ) * I.truncV m n ω < (2 / I.γParam) * Real.log (k : ℝ) := by
    dsimp only [bad] at hnot_bad
    rw [if_pos ⟨hk_ge1, hk_pow⟩] at hnot_bad
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_le] at hnot_bad
    exact hnot_bad n hn_mem
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_le_div : (k : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have h2k_le : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_le := Real.log_le_log (by positivity) h2k_le
    rwa [Real.log_pow] at hlog_le
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (Real.log (n : ℝ)) + |Real.log (Real.log 2)| := by
    have h1 := Real.log_le_log hk_pos hk_le_div
    rw [Real.log_div hlogn_pos.ne' hlog2_pos.ne'] at h1
    have habs : -Real.log (Real.log 2) ≤ |Real.log (Real.log 2)| := neg_le_abs _
    linarith
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hγ_pos := I.γParam_pos
  have hnum : (n : ℝ) * I.truncV m n ω
      ≤ (2 / I.γParam) * (Real.log (Real.log (n : ℝ)) + |Real.log (Real.log 2)|) :=
    hn_lt.le.trans (mul_le_mul_of_nonneg_left hlogk_le (by positivity))
  calc ((n : ℝ) * I.truncV m n ω) / Real.log (Real.log (n : ℝ))
      ≤ ((2 / I.γParam) * (Real.log (Real.log (n : ℝ)) + |Real.log (Real.log 2)|))
          / Real.log (Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right hnum hll_pos.le
    _ = 2 / I.γParam + (2 / I.γParam) * |Real.log (Real.log 2)| / Real.log (Real.log (n : ℝ)) := by
        field_simp [hll_pos.ne']
    _ ≤ 2 / I.γParam + ε := by linarith

theorem lyapunov_lil_ae (I : AdmissibleInstance) :
    ∀ᵐ ω ∂I.prob, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) * I.V n ω) / Real.log (Real.log (n : ℝ)) ≤ 2 / I.γParam + ε := by
  have hall_m : ∀ᵐ ω ∂I.prob, ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) * I.truncV (I.m₀ + k) n ω) / Real.log (Real.log (n : ℝ)) ≤ 2 / I.γParam + ε :=
    ae_all_iff.mpr fun k => I.truncV_lil_ae (Nat.le_add_right I.m₀ k)
  filter_upwards [I.lyapunov_tendsto_zero_ae, hall_m] with ω hV0 htrunc
  have hev1 : ∀ᶠ n : ℕ in atTop, I.V n ω ≤ 1 :=
    hV0.eventually (Iic_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev1
  obtain ⟨m₁, hm₁⟩ := hev1
  let k : ℕ := m₁
  let m : ℕ := I.m₀ + k
  have htop : I.exitTime m ω = ⊤ := by
    rw [I.exitTime_eq_top_iff]
    intro j hmj
    exact hm₁ j ((Nat.le_add_left k I.m₀).trans hmj)
  intro ε hε
  filter_upwards [htrunc k ε hε, eventually_ge_atTop m] with n hn _
  have heq : I.truncV m n ω = I.V n ω := by
    unfold truncV
    rw [htop]
    exact if_pos (ENat.coe_lt_top n)
  rwa [heq] at hn

def lilConst (I : AdmissibleInstance) : ℝ :=
  8 * I.qParam ^ 2 / I.γParam

lemma lilConst_pos (I : AdmissibleInstance) : 0 < I.lilConst := by
  unfold lilConst
  have := I.qParam_gt_one
  have := I.γParam_pos
  positivity

theorem iterate_lil_eventually_ae (I : AdmissibleInstance) :
    ∀ᵐ ω ∂I.prob, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) * (I.ν (I.iterate n ω - I.θ_star)) ^ 2) / Real.log (Real.log (n : ℝ))
          ≤ I.lilConst + ε := by
  filter_upwards [I.lyapunov_lil_ae] with ω hV_lil
  intro ε hε
  let δ : ℝ := min (ε / (16 * I.qParam ^ 2)) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by have := I.qParam_gt_one; positivity)) (by norm_num)
  have hstep_lim : Tendsto (fun n : ℕ => stepSize I.a n * I.L_H) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => (I.a * I.L_H) * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (nhds 0) := by
      simpa using h1.const_mul (I.a * I.L_H)
    refine h2.congr fun n => ?_
    unfold stepSize
    ring
  have hdenom_lim : Tendsto (fun n : ℕ => (1 - stepSize I.a n * I.L_H) ^ 2) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - stepSize I.a n * I.L_H) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hstep_lim
    simpa using h1.pow 2
  have hshift_lim : Tendsto (fun n : ℕ =>
      (2 * (n : ℝ) * (stepSize I.a n) ^ 2 * I.B_H ^ 2) / Real.log (Real.log (n : ℝ)))
      atTop (nhds 0) := by
    have hbase : Tendsto (fun n : ℕ => (2 * I.a ^ 2 * I.B_H ^ 2) / ((n : ℝ) + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => (2 * I.a ^ 2 * I.B_H ^ 2) * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (nhds 0) := by
        simpa using h1.const_mul (2 * I.a ^ 2 * I.B_H ^ 2)
      refine h2.congr fun n => ?_
      ring
    refine squeeze_zero' ?_ ?_ hbase
    · filter_upwards [tendsto_log_log_nat_atTop.eventually (eventually_gt_atTop 1)] with n hll
      have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
      have := (stepSize_pos I.ha_pos n).le
      positivity
    · filter_upwards [tendsto_log_log_nat_atTop.eventually (eventually_gt_atTop 1)] with n hll
      have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
      have hnum_nn : 0 ≤ 2 * (n : ℝ) * (stepSize I.a n) ^ 2 * I.B_H ^ 2 := by positivity
      calc (2 * (n : ℝ) * (stepSize I.a n) ^ 2 * I.B_H ^ 2) / Real.log (Real.log (n : ℝ))
          ≤ 2 * (n : ℝ) * (stepSize I.a n) ^ 2 * I.B_H ^ 2 := div_le_self hnum_nn hll.le
        _ ≤ (2 * I.a ^ 2 * I.B_H ^ 2) / ((n : ℝ) + 1) := by
            unfold stepSize
            rw [div_pow, le_div_iff₀ (by positivity)]
            have hrew : 2 * (n : ℝ) * (I.a ^ 2 / ((n : ℝ) + 1) ^ 2) * I.B_H ^ 2 * ((n : ℝ) + 1)
                = (2 * I.a ^ 2 * I.B_H ^ 2) * ((n : ℝ) / ((n : ℝ) + 1)) := by
              have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
              field_simp
            rw [hrew]
            have hfrac : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            have hc_nn : 0 ≤ 2 * I.a ^ 2 * I.B_H ^ 2 := by positivity
            nlinarith
  let c₀ : ℝ := I.lilConst + ε / 2
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; linarith [I.lilConst_pos]
  let ρ : ℝ := (I.lilConst + ε / 2) / (I.lilConst + ε)
  have hρ_lt_one : ρ < 1 := by
    dsimp only [ρ]
    rw [div_lt_one (by linarith [I.lilConst_pos])]
    linarith
  have hev_denom : ∀ᶠ n : ℕ in atTop, ρ ≤ (1 - stepSize I.a n * I.L_H) ^ 2 :=
    hdenom_lim.eventually (Ici_mem_nhds hρ_lt_one)
  have hev_shift : ∀ᶠ n : ℕ in atTop,
      (2 * (n : ℝ) * (stepSize I.a n) ^ 2 * I.B_H ^ 2) / Real.log (Real.log (n : ℝ)) ≤ ε / 4 :=
    hshift_lim.eventually (Iic_mem_nhds (by linarith))
  have hev_ll : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < Real.log (Real.log (n : ℝ)) :=
    tendsto_log_log_nat_atTop.eventually (eventually_gt_atTop 1)
  filter_upwards [hV_lil δ hδ_pos, hev_denom, hev_shift, hev_ll, eventually_ge_atTop I.N₀]
    with n hVn hden hsh hll hn₀
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hLH := I.stepSize_mul_LH_le_half hn₀
  have h1m_pos : 0 < 1 - stepSize I.a n * I.L_H := by linarith
  have hx_eq : I.x n ω = I.z n ω - stepSize I.a n • I.H₀ (I.x n ω) (I.Y n ω) := by
    simp only [z]; abel
  have hx_tri : I.ν (I.x n ω) ≤ I.ν (I.z n ω) + stepSize I.a n * (I.B_H + I.L_H * I.ν (I.x n ω)) := by
    have h1 : I.ν (I.x n ω) ≤ I.ν (I.z n ω) + stepSize I.a n * I.ν (I.H₀ (I.x n ω) (I.Y n ω)) := by
      conv_lhs => rw [hx_eq]
      have ha := map_add_le_add I.ν (I.z n ω) (-(stepSize I.a n • I.H₀ (I.x n ω) (I.Y n ω)))
      rw [← sub_eq_add_neg, map_neg_eq_map, map_smul_eq_mul, Real.norm_eq_abs,
        abs_of_pos (stepSize_pos I.ha_pos n)] at ha
      exact ha
    have h2 := mul_le_mul_of_nonneg_left (I.hH₀_bound (I.x n ω) (I.Y n ω)) (stepSize_pos I.ha_pos n).le
    linarith
  have hrearr : (1 - stepSize I.a n * I.L_H) * I.ν (I.x n ω)
      ≤ I.ν (I.z n ω) + stepSize I.a n * I.B_H := by linarith
  have hsq : ((1 - stepSize I.a n * I.L_H) * I.ν (I.x n ω)) ^ 2
      ≤ (I.ν (I.z n ω) + stepSize I.a n * I.B_H) ^ 2 :=
    sq_le_sq' (by
      have := apply_nonneg I.ν (I.x n ω)
      have := apply_nonneg I.ν (I.z n ω)
      have := (stepSize_pos I.ha_pos n).le
      have := I.hBH_nonneg
      nlinarith) hrearr
  have htwo_sq : (I.ν (I.z n ω) + stepSize I.a n * I.B_H) ^ 2
      ≤ 2 * (I.ν (I.z n ω)) ^ 2 + 2 * (stepSize I.a n) ^ 2 * I.B_H ^ 2 := by
    nlinarith [sq_nonneg (I.ν (I.z n ω) - stepSize I.a n * I.B_H)]
  have hz_sq : (I.ν (I.z n ω)) ^ 2 ≤ 2 * I.qParam ^ 2 * I.V n ω := by
    have hz := I.norm_z_le_sqrt_V n ω
    have h1 : (I.ν (I.z n ω)) ^ 2 ≤ (I.qParam * Real.sqrt (2 * I.V n ω)) ^ 2 :=
      sq_le_sq' (by
        have h1a := apply_nonneg I.ν (I.z n ω)
        have h1b : 0 ≤ I.qParam * Real.sqrt (2 * I.V n ω) :=
          mul_nonneg (by linarith [I.qParam_gt_one]) (Real.sqrt_nonneg _)
        linarith) hz
    rw [mul_pow, Real.sq_sqrt (by linarith [I.V_nonneg n ω])] at h1
    linarith
  have hcomb : (1 - stepSize I.a n * I.L_H) ^ 2 * (I.ν (I.x n ω)) ^ 2
      ≤ 4 * I.qParam ^ 2 * I.V n ω + 2 * (stepSize I.a n) ^ 2 * I.B_H ^ 2 := by
    rw [mul_pow] at hsq
    linarith
  have hscaled : (1 - stepSize I.a n * I.L_H) ^ 2 *
        (((n : ℝ) * (I.ν (I.x n ω)) ^ 2) / Real.log (Real.log (n : ℝ)))
      ≤ 4 * I.qParam ^ 2 * (((n : ℝ) * I.V n ω) / Real.log (Real.log (n : ℝ)))
        + (2 * (n : ℝ) * (stepSize I.a n) ^ 2 * I.B_H ^ 2) / Real.log (Real.log (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (Nat.cast_nonneg n) hll_pos.le)
    have hL : (n : ℝ) / Real.log (Real.log (n : ℝ)) *
          ((1 - stepSize I.a n * I.L_H) ^ 2 * (I.ν (I.x n ω)) ^ 2)
        = (1 - stepSize I.a n * I.L_H) ^ 2 *
          (((n : ℝ) * (I.ν (I.x n ω)) ^ 2) / Real.log (Real.log (n : ℝ))) := by ring
    have hR : (n : ℝ) / Real.log (Real.log (n : ℝ)) *
          (4 * I.qParam ^ 2 * I.V n ω + 2 * (stepSize I.a n) ^ 2 * I.B_H ^ 2)
        = 4 * I.qParam ^ 2 * (((n : ℝ) * I.V n ω) / Real.log (Real.log (n : ℝ)))
          + (2 * (n : ℝ) * (stepSize I.a n) ^ 2 * I.B_H ^ 2) / Real.log (Real.log (n : ℝ)) := by ring
    linarith
  have h4q_le : 4 * I.qParam ^ 2 * (((n : ℝ) * I.V n ω) / Real.log (Real.log (n : ℝ)))
      ≤ I.lilConst + ε / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hVn (show (0 : ℝ) ≤ 4 * I.qParam ^ 2 by positivity)
    have hδ_le : δ ≤ ε / (16 * I.qParam ^ 2) := min_le_left _ _
    have h2 : 4 * I.qParam ^ 2 * δ ≤ ε / 4 := by
      have hqne : I.qParam ≠ 0 := by linarith [I.qParam_gt_one]
      have hm := mul_le_mul_of_nonneg_left hδ_le (show (0 : ℝ) ≤ 4 * I.qParam ^ 2 by positivity)
      have hrew : 4 * I.qParam ^ 2 * (ε / (16 * I.qParam ^ 2)) = ε / 4 := by
        field_simp [hqne]
        ring
      linarith
    have hlil : 4 * I.qParam ^ 2 * (2 / I.γParam) = I.lilConst := by
      unfold lilConst; ring
    linarith
  have hprod_le : ρ * (((n : ℝ) * (I.ν (I.x n ω)) ^ 2) / Real.log (Real.log (n : ℝ)))
      ≤ I.lilConst + ε / 2 := by
    have hx_nn : 0 ≤ ((n : ℝ) * (I.ν (I.x n ω)) ^ 2) / Real.log (Real.log (n : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hden hx_nn
    linarith
  have hρ_pos : 0 < ρ := div_pos hc₀_pos (by linarith [I.lilConst_pos])
  have hdiv := (le_div_iff₀' hρ_pos).mpr hprod_le
  have hrhs_eq : (I.lilConst + ε / 2) / ρ = I.lilConst + ε := by
    dsimp only [ρ]
    have hnum_ne : I.lilConst + ε / 2 ≠ 0 := by linarith [I.lilConst_pos]
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hnum_ne]
  rw [hrhs_eq] at hdiv
  exact hdiv

theorem harmonic_sa_lil_limsup_le (I : AdmissibleInstance) :
    ∀ᵐ ω ∂I.prob,
      Filter.limsup (fun n : ℕ =>
        ((((n : ℝ) * (I.ν (I.iterate n ω - I.θ_star)) ^ 2)
          / Real.log (Real.log (n : ℝ)) : ℝ) : EReal)) Filter.atTop ≤ (I.lilConst : EReal) := by
  filter_upwards [I.iterate_lil_eventually_ae] with ω hω
  set L : EReal := Filter.limsup (fun n : ℕ =>
    ((((n : ℝ) * (I.ν (I.iterate n ω - I.θ_star)) ^ 2)
      / Real.log (Real.log (n : ℝ)) : ℝ) : EReal)) Filter.atTop
  have hL_le : ∀ r : ℝ, I.lilConst < r → L ≤ (r : EReal) := by
    intro r hr
    have hε : 0 < r - I.lilConst := sub_pos.mpr hr
    have hev : ∀ᶠ n : ℕ in atTop,
        ((((n : ℝ) * (I.ν (I.iterate n ω - I.θ_star)) ^ 2)
          / Real.log (Real.log (n : ℝ)) : ℝ) : EReal) ≤ (r : EReal) := by
      filter_upwards [hω (r - I.lilConst) hε] with n hn
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    exact Filter.limsup_le_of_le (by isBoundedDefault) hev
  have haux : ∀ x : EReal, (∀ r : ℝ, I.lilConst < r → x ≤ (r : EReal)) → x ≤ (I.lilConst : EReal) := by
    intro x hx
    induction x using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      by_contra hgt
      push_neg at hgt
      have hmid := hx ((I.lilConst + r) / 2) (by linarith)
      rw [EReal.coe_le_coe_iff] at hmid
      linarith
    | top =>
      have h1 := hx (I.lilConst + 1) (by linarith)
      exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
  exact haux L hL_le

theorem harmonic_sa_lil_limsup_lt_top (I : AdmissibleInstance) :
    ∀ᵐ ω ∂I.prob,
      Filter.limsup (fun n : ℕ =>
        ((((n : ℝ) * (I.ν (I.iterate n ω - I.θ_star)) ^ 2)
          / Real.log (Real.log (n : ℝ)) : ℝ) : EReal)) Filter.atTop < ⊤ := by
  filter_upwards [I.harmonic_sa_lil_limsup_le] with ω hω
  exact lt_of_le_of_lt hω (EReal.coe_lt_top I.lilConst)

theorem harmonic_sa_lil_eventually_bound (I : AdmissibleInstance) :
    ∀ᵐ ω ∂I.prob, ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * (I.ν (I.iterate n ω - I.θ_star)) ^ 2
        ≤ (I.lilConst + 1) * Real.log (Real.log (n : ℝ)) := by
  filter_upwards [I.iterate_lil_eventually_ae] with ω hω
  filter_upwards [hω 1 zero_lt_one, tendsto_log_log_nat_atTop.eventually (eventually_gt_atTop 1)]
    with n hn hll
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  exact (div_le_iff₀ hll_pos).mp hn

end AdmissibleInstance

end

end FrontierRL.HarmonicSA455

namespace FrontierRL.HarmonicSA455.Certificate

open Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

def moreauProperties : Prop :=
  ∀ (d : ℕ) (ν : Seminorm ℝ (Vec d)), IsVecNorm ν →
    (∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ x : Vec d, l * ‖x‖ ≤ ν x ∧ ν x ≤ u * ‖x‖) ∧
    (∀ (u μ : ℝ), 0 < u → ∀ (hμ : 0 < μ), (∀ x : Vec d, ν x ≤ u * ‖x‖) →
      (∀ z : Vec d, ∃! p : Vec d, ∀ v : Vec d, moreauObj ν μ z p ≤ moreauObj ν μ z v) ∧
      (∀ z w : Vec d,
        0 ≤ moreauEnv ν μ w - moreauEnv ν μ z - ⟪moreauGrad ν hμ z, w - z⟫ ∧
        moreauEnv ν μ w - moreauEnv ν μ z - ⟪moreauGrad ν hμ z, w - z⟫ ≤ (1 / (2 * μ)) * ‖w - z‖ ^ 2) ∧
      (∀ z₁ z₂ : Vec d, ‖moreauGrad ν hμ z₁ - moreauGrad ν hμ z₂‖ ≤ (1 / μ) * ‖z₁ - z₂‖) ∧
      (∀ (t : ℝ) (z : Vec d), moreauEnv ν μ (t • z) = t ^ 2 * moreauEnv ν μ z) ∧
      (∀ z : Vec d, ⟪moreauGrad ν hμ z, z⟫ = 2 * moreauEnv ν μ z) ∧
      (∀ z : Vec d, (1 / (2 * (1 + u ^ 2 * μ))) * (ν z) ^ 2 ≤ moreauEnv ν μ z ∧
        moreauEnv ν μ z ≤ (1 / 2 : ℝ) * (ν z) ^ 2) ∧
      (∀ z w : Vec d, |⟪moreauGrad ν hμ z, w⟫| ≤ Real.sqrt (2 * moreauEnv ν μ z) * ν w) ∧
      (∀ (κ : ℝ), 0 ≤ κ → ∀ (T₀ : Vec d → Vec d), (∀ z, ν (T₀ z) ≤ κ * ν z) →
        ∀ z : Vec d, ⟪moreauGrad ν hμ z, T₀ z - z⟫
          ≤ -2 * (1 - κ * Real.sqrt (1 + u ^ 2 * μ)) * moreauEnv ν μ z))

theorem checkedMoreau : moreauProperties := by
  intro d ν hν
  refine ⟨exists_norm_equiv ν hν, fun u μ hu hμ hνu => ?_⟩
  refine ⟨fun z => ⟨moreauProx ν hμ z, moreauProx_isMin ν hμ z,
      fun p hp => moreau_unique_minimizer ν hμ z hp (moreauProx_isMin ν hμ z)⟩,
    moreau_quad_bounds ν hμ, moreau_grad_lipschitz ν hμ, moreau_homog ν hμ,
    moreau_euler ν hμ, moreau_norm_equiv ν hu hμ hνu,
    fun z w => (moreau_cauchy_schwarz ν hu hμ hνu hν z w).2,
    fun κ hκ T₀ hT z => moreau_contraction_drift ν hu hμ hκ hνu hν T₀ hT z⟩

def poissonDrift : Prop :=
  ∀ I : AdmissibleInstance,
    (∀ n ω, I.z (n + 1) ω = I.z n ω + I.deltaStep n ω) ∧
    (∀ n, I.prob[I.xiStep n | I.𝒢 n] =ᵐ[I.prob] 0) ∧
    (∀ n, I.N₁ ≤ n → ∀ ω,
      I.V (n + 1) ω ≤ (1 - I.cPrime / ((n : ℝ) + 1)) * I.V n ω
          + I.KParam / ((n : ℝ) + 1) ^ 2 + I.xiStep n ω ∧
        (I.V n ω ≤ 1 → |I.xiStep n ω| ≤ (I.BParam / ((n : ℝ) + 1)) * Real.sqrt (I.V n ω)))

theorem checkedPoissonDrift : poissonDrift :=
  fun I => ⟨I.perturbed_iterate_eq, I.xiStep_condExp_zero, fun _ hn ω => I.lyapunov_one_step hn ω⟩

def almostSureConvergence : Prop :=
  ∀ I : AdmissibleInstance,
    Supermartingale I.W I.shiftedFiltration I.prob ∧
    ∀ᵐ ω ∂I.prob, Tendsto (fun n => I.V n ω) atTop (nhds 0)

theorem checkedAlmostSureConvergence : almostSureConvergence :=
  fun I => ⟨I.shifted_supermartingale, I.lyapunov_tendsto_zero_ae⟩

def uniformExpMoments : Prop :=
  ∀ (I : AdmissibleInstance) (m : ℕ), I.m₀ ≤ m →
    (∀ n, m ≤ n →
      I.prob[fun ω => Real.exp (I.γParam * ((n + 1 : ℕ) : ℝ) * I.truncV m (n + 1) ω) | I.𝒢 n]
        ≤ᵐ[I.prob]
        fun ω => Real.exp ((1 - I.ηParam / (n : ℝ)) * (I.γParam * (n : ℝ) * I.truncV m n ω)
          + I.γParam * I.KParam / ((n : ℝ) + 1))) ∧
    (∀ n, m ≤ n →
      ∫ ω, Real.exp (I.γParam * (n : ℝ) * I.truncV m n ω) ∂I.prob
        ≤ Real.exp (I.expMomentBound m))

theorem checkedUniformExpMoments : uniformExpMoments :=
  fun I _ hm => ⟨fun _ hmn => I.truncV_condExp_mgf hm hmn, I.truncV_mgf_uniform_bound hm⟩

def harmonicSALIL : Prop :=
  ∀ I : AdmissibleInstance,
    (∃ C : ℝ, 0 < C ∧
      ∀ᵐ ω ∂I.prob,
        Filter.limsup (fun n : ℕ =>
          ((((n : ℝ) * (I.ν (I.iterate n ω - I.θ_star)) ^ 2)
            / Real.log (Real.log (n : ℝ)) : ℝ) : EReal)) Filter.atTop ≤ (C : EReal)) ∧
    (∀ᵐ ω ∂I.prob,
      Filter.limsup (fun n : ℕ =>
        ((((n : ℝ) * (I.ν (I.iterate n ω - I.θ_star)) ^ 2)
          / Real.log (Real.log (n : ℝ)) : ℝ) : EReal)) Filter.atTop < ⊤) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ᵐ ω ∂I.prob, ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) * (I.ν (I.iterate n ω - I.θ_star)) ^ 2 ≤ C * Real.log (Real.log (n : ℝ)))

theorem checkedHarmonicSALIL : harmonicSALIL :=
  fun I =>
    ⟨⟨I.lilConst, I.lilConst_pos, I.harmonic_sa_lil_limsup_le⟩,
     I.harmonic_sa_lil_limsup_lt_top,
     ⟨I.lilConst + 1, by linarith [I.lilConst_pos], I.harmonic_sa_lil_eventually_bound⟩⟩

end FrontierRL.HarmonicSA455.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.HarmonicSA455.Certificate.moreauProperties := FrontierRL.HarmonicSA455.Certificate.checkedMoreau
#print axioms FrontierRL.HarmonicSA455.Certificate.checkedMoreau
example : FrontierRL.HarmonicSA455.Certificate.poissonDrift := FrontierRL.HarmonicSA455.Certificate.checkedPoissonDrift
#print axioms FrontierRL.HarmonicSA455.Certificate.checkedPoissonDrift
example : FrontierRL.HarmonicSA455.Certificate.almostSureConvergence := FrontierRL.HarmonicSA455.Certificate.checkedAlmostSureConvergence
#print axioms FrontierRL.HarmonicSA455.Certificate.checkedAlmostSureConvergence
example : FrontierRL.HarmonicSA455.Certificate.uniformExpMoments := FrontierRL.HarmonicSA455.Certificate.checkedUniformExpMoments
#print axioms FrontierRL.HarmonicSA455.Certificate.checkedUniformExpMoments
example : FrontierRL.HarmonicSA455.Certificate.harmonicSALIL := FrontierRL.HarmonicSA455.Certificate.checkedHarmonicSALIL
#print axioms FrontierRL.HarmonicSA455.Certificate.checkedHarmonicSALIL

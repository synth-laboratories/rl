-- Standalone Lean 4.24.0 + Mathlib formalization for FRL-139:
-- Exact Episode-Total Feedback in Finite-Horizon Offline RL (Disproof + Sharp Characterization).

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
-- ============================================================================
-- Stage1_Core.lean
-- ============================================================================

namespace FrontierRL.EpisodeTotal139

open Finset
open scoped BigOperators

noncomputable section

-- Section 1: Elementary Real, Complex, and PMF Inequalities

lemma exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_one_lt_272 : Real.exp 1 < (272 : ℝ) / 100 := by
  have h := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_one_gt_2718 : (2718 : ℝ) / 1000 < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 7
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma one_sub_exp_neg_one_gt_0632 : (632 : ℝ) / 1000 < 1 - Real.exp (-1) := by
  have h1 : (2718 : ℝ) / 1000 < Real.exp 1 := exp_one_gt_2718
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : (Real.exp 1)⁻¹ < (368 : ℝ) / 1000 := by
    rw [inv_lt_comm₀ hpos (by norm_num)]
    linarith
  linarith

lemma exp_neg_half_le_five_eighths : Real.exp (-(1 / 2 : ℝ)) ≤ 5 / 8 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  rw [inv_le_comm₀ hpos (by norm_num)]
  linarith

lemma log_two_gt_069 : (69 : ℝ) / 100 < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_bound' (x := (69 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_two_lt_070 : Real.log 2 < (70 : ℝ) / 100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (70 / 100 : ℝ)) (by norm_num) 5
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

lemma one_sub_ge_exp_neg_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring : (1 - 2 * x) + 2 * x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith [exp_one_gt_two]
  have h3 : 1 - 2 * x + 2 * x * Real.exp (-1) ≤ 1 - x := by nlinarith
  have heq : -2 * x = -(2 * x) := by ring
  rw [heq]
  exact le_trans hconv h3

lemma one_sub_ge_exp_neg_11 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 14) :
    Real.exp (-(11 / 10) * x) ≤ 1 - x := by
  have hdenom : 0 < 1 - x := by linarith
  have h1 : 1 / (1 - x) ≤ Real.exp ((11 / 10) * x) := by
    have hb := Real.sum_le_exp_of_nonneg (x := (11 / 10) * x) (by linarith) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    rw [div_le_iff₀ hdenom]
    have hx2 : x ^ 2 ≤ x / 14 := by nlinarith
    have hx3 : x ^ 3 ≤ x / 196 := by nlinarith [sq_nonneg x]
    have hpoly : 1 ≤ (1 + (11 / 10) * x + ((11 / 10) * x) ^ 2 / 2) * (1 - x) := by
      have hexp : (1 + (11 / 10) * x + ((11 / 10) * x) ^ 2 / 2) * (1 - x) =
          1 + (1 / 10) * x - (495 / 1000) * x ^ 2 - (605 / 1000) * x ^ 3 := by ring
      rw [hexp]
      nlinarith
    nlinarith
  have hpos : 0 < Real.exp ((11 / 10) * x) := Real.exp_pos _
  have hneg : -(11 / 10 : ℝ) * x = -((11 / 10) * x) := by ring
  rw [hneg, Real.exp_neg, inv_le_comm₀ hpos hdenom]
  simpa [one_div] using h1

lemma one_sub_exp_neg_div_ge {lam : ℝ} (hlam : 1 ≤ lam) :
    (1 - Real.exp (-1)) / lam ≤ 1 - Real.exp (-1 / lam) := by
  have hlam_pos : 0 < lam := by linarith
  have h01 : 0 ≤ 1 / lam := by positivity
  have hle1 : 1 / lam ≤ 1 := by rw [div_le_one hlam_pos]; exact hlam
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith : 0 ≤ 1 - 1 / lam) h01 (by ring : (1 - 1 / lam) + 1 / lam = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
  have heq : -1 / lam = -(1 / lam) := by ring
  rw [heq]
  have hlin : (1 - 1 / lam) * 1 + 1 / lam * Real.exp (-1) = 1 - (1 - Real.exp (-1)) / lam := by
    field_simp
    ring
  linarith

lemma one_sub_exp_neg_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / 2 : ℝ) * x ≤ 1 - Real.exp (-x) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith : 0 ≤ 1 - x) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith [exp_one_gt_two]
  nlinarith

lemma exp_neg_half_mul_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp (-z / 2) ≤ 1 - (3 / 8 : ℝ) * z := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(1 / 2 : ℝ)))
    (by linarith : 0 ≤ 1 - z) hz0 (by ring : (1 - z) + z = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at hconv
  have heq : -z / 2 = z * -(1 / 2 : ℝ) := by ring
  rw [heq]
  have h58 := exp_neg_half_le_five_eighths
  nlinarith

lemma exp_three_div_256_le_exp_neg_two :
    Real.exp 3 / 256 ≤ Real.exp (-2) := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 256)]
  have h1 : Real.exp 5 < 256 := by
    have he : Real.exp 1 < 272 / 100 := exp_one_lt_272
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h5]
    have hpos : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    have hpow : (Real.exp 1) ^ 5 < (272 / 100 : ℝ) ^ 5 := by gcongr
    norm_num at hpow ⊢
    linarith
  have hmul : Real.exp 3 = Real.exp (-2) * Real.exp 5 := by
    rw [← Real.exp_add]
    norm_num
  rw [hmul]
  have hpos : 0 < Real.exp (-2) := Real.exp_pos _
  nlinarith

lemma cosh_le_exp_half_sq (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  -- Use power series comparison: for every k, (2k)! >= 2^k * k!
  -- Equivalently prove via Real.cosh_le_exp_half_sq? Prove cleanly for |x| <= 1 and |x| > 1,
  -- or directly using Real.cosh_eq and HasDerivAt!
  -- Actually: let f(t) = exp(t^2/2) * cosh(t) ... even easier:
  -- Prove for t >= 0: g(t) = exp(t^2/2) - (exp(t) + exp(-t))/2 >= 0?
  -- Better: h(t) = exp(-t^2/2) * ((exp(t) + exp(-t))/2) has derivative
  -- h'(t) = (1/2) * exp(-t^2/2) * ((1 - t) exp(t) - (1 + t) exp(-t)) <= 0 for t >= 0!
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have := hnonneg (-x) (by linarith)
      simpa [neg_neg, add_comm, neg_sq] using this
  intro t ht
  -- Show (1 - t) * exp(t) <= (1 + t) * exp(-t) for all t >= 0, i.e., (1 - t) * exp(2t) <= 1 + t
  have hderiv_nonpos : ∀ u : ℝ, 0 ≤ u →
      ((1 - u) * Real.exp u - (1 + u) * Real.exp (-u)) ≤ 0 := by
    intro u hu
    rcases le_or_gt 1 u with hu1 | hu1
    · have h1 : (1 - u) * Real.exp u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos u))
      have h2 : 0 ≤ (1 + u) * Real.exp (-u) := mul_nonneg (by linarith) (le_of_lt (Real.exp_pos (-u)))
      linarith
    · -- 0 <= u < 1: (1 - u) * exp(2u) <= 1 + u <-> exp(2u) <= (1 + u)/(1 - u)
      -- Wait: exp(-2u) >= 1 - 2u + 2u^2 - (4/3)u^3, even simpler:
      -- (1 - u) * exp(u) <= 1 / (1 + u)? No, check (1 - u) * exp(u) vs (1 + u) * exp(-u):
      -- Equivalent to exp(2u) <= (1 + u) / (1 - u) for u in [0, 1).
      -- Use log((1+u)/(1-u)) >= 2u, or check derivative of q(u) = (1+u) - (1-u)*exp(2u):
      -- q(0) = 0, q'(u) = 1 + exp(2u) - 2(1-u)exp(2u) = 1 + (2u - 1) exp(2u) >= 0!
      -- Wait: 1 + (2u - 1) exp(2u) >= 0 <-> (1 - 2u) exp(2u) <= 1 <-> 1 - 2u <= exp(-2u) (by add_one_le_exp!).
      have hq : ∀ s ∈ Set.Icc (0 : ℝ) u,
          HasDerivAt (fun y => (1 + y) - (1 - y) * Real.exp (2 * y))
            (1 + (2 * s - 1) * Real.exp (2 * s)) s := by
        intro s _
        have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 s := (hasDerivAt_id s).const_add 1
        have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) s := (hasDerivAt_id s).const_sub 1
        have h3 : HasDerivAt (fun y : ℝ => Real.exp (2 * y)) (Real.exp (2 * s) * 2) s := by
          simpa using (Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)
        have h4 := h2.mul h3
        convert h1.sub h4 using 1
        ring
      have hq_mono : MonotoneOn (fun y => (1 + y) - (1 - y) * Real.exp (2 * y)) (Set.Icc 0 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        · exact (Continuous.sub (continuous_const.add continuous_id)
            ((continuous_const.sub continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
        · intro s hs
          rw [interior_Icc] at hs
          exact (hq s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          rw [(hq s (Set.Ioo_subset_Icc_self hs)).deriv]
          have hadd := Real.add_one_le_exp (-2 * s)
          have hmul : (1 - 2 * s) * Real.exp (2 * s) ≤ 1 := by
            have hpos := Real.exp_pos (2 * s)
            calc (1 - 2 * s) * Real.exp (2 * s)
                ≤ Real.exp (-2 * s) * Real.exp (2 * s) := by nlinarith
              _ = 1 := by rw [← Real.exp_add]; norm_num
          linarith
      have hq0 : (1 + (0 : ℝ)) - (1 - 0) * Real.exp (2 * 0) ≤
          (1 + u) - (1 - u) * Real.exp (2 * u) :=
        hq_mono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
      simp only [add_zero, sub_zero, mul_zero, Real.exp_zero, mul_one, sub_self] at hq0
      have hpos := Real.exp_pos (-u)
      have h2u : Real.exp (2 * u) * Real.exp (-u) = Real.exp u := by
        rw [← Real.exp_add]; ring_nf
      nlinarith
  -- Now apply antitoneOn to h(y) = exp(-y^2/2) * ((exp(y) + exp(-y))/2) on [0, t]
  let h : ℝ → ℝ := fun y => Real.exp (-(y ^ 2 / 2)) * ((Real.exp y + Real.exp (-y)) / 2)
  have hh_deriv : ∀ y : ℝ, HasDerivAt h
      (Real.exp (-(y ^ 2 / 2)) * (((1 - y) * Real.exp y - (1 + y) * Real.exp (-y)) / 2)) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-y) y := by
      have := ((hasDerivAt_pow 2 y).div_const 2).neg
      convert this using 1
      ring
    have h2 : HasDerivAt (fun z : ℝ => Real.exp (-(z ^ 2 / 2)))
        (Real.exp (-(y ^ 2 / 2)) * (-y)) y := (Real.hasDerivAt_exp _).comp y h1
    have h3 : HasDerivAt (fun z : ℝ => (Real.exp z + Real.exp (-z)) / 2)
        ((Real.exp y - Real.exp (-y)) / 2) y := by
      have ha := Real.hasDerivAt_exp y
      have hb : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-y) * (-1)) y :=
        (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg
      convert (ha.add hb).div_const 2 using 1
      ring
    convert h2.mul h3 using 1
    ring
  have hanti : AntitoneOn h (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · exact ((Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg).mul
        ((Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)).div_const 2)).continuousOn
    · intro y _
      exact (hh_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hh_deriv y).deriv]
      have hpos := Real.exp_pos (-(y ^ 2 / 2))
      have hd := hderiv_nonpos y (le_of_lt hy.1)
      nlinarith
  have hle : h t ≤ h 0 := hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simp only [h, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, one_mul] at hle
  norm_num at hle
  have hpos := Real.exp_pos (t ^ 2 / 2)
  have hmul : Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  nlinarith

lemma two_point_mgf_le {a b B : ℝ} (ha0 : 0 ≤ a) (haB : a ≤ B)
    (hb0 : 0 ≤ b) (hbB : b ≤ B) (t : ℝ) :
    (Real.exp (t * a) + Real.exp (t * b)) / 2 ≤
      Real.exp (t * ((a + b) / 2) + t ^ 2 * B ^ 2 / 8) := by
  let m := (a + b) / 2
  let d := (a - b) / 2
  have ha : a = m + d := by ring
  have hb : b = m - d := by ring
  have hd_sq : d ^ 2 ≤ B ^ 2 / 4 := by
    have h1 : -B ≤ a - b := by linarith
    have h2 : a - b ≤ B := by linarith
    have h3 : (a - b) ^ 2 ≤ B ^ 2 := by nlinarith
    have h4 : d ^ 2 = (a - b) ^ 2 / 4 := by ring
    linarith
  calc (Real.exp (t * a) + Real.exp (t * b)) / 2
      = Real.exp (t * m) * ((Real.exp (t * d) + Real.exp (-(t * d))) / 2) := by
        rw [ha, hb]
        have e1 : Real.exp (t * (m + d)) = Real.exp (t * m) * Real.exp (t * d) := by
          rw [← Real.exp_add]; ring_nf
        have e2 : Real.exp (t * (m - d)) = Real.exp (t * m) * Real.exp (-(t * d)) := by
          rw [← Real.exp_add]; ring_nf
        rw [e1, e2]; ring
    _ ≤ Real.exp (t * m) * Real.exp ((t * d) ^ 2 / 2) := by
        gcongr
        exact cosh_le_exp_half_sq (t * d)
    _ = Real.exp (t * m + t ^ 2 * d ^ 2 / 2) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (t * m + t ^ 2 * B ^ 2 / 8) := by
        apply Real.exp_le_exp.mpr
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        nlinarith

lemma complex_norm_sq_sub_le (a b : ℂ) :
    ‖a‖ ^ 2 - ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ * ‖b‖ := by
  have h1 : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h2 : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h3 : ‖a - b‖ ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have hcs : a.re * b.re + a.im * b.im ≤ ‖a‖ * ‖b‖ := by
    have hsq : (a.re * b.re + a.im * b.im) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
      have : (‖a‖ * ‖b‖) ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by ring
      rw [this, h1, h2]
      nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
    have hnn : 0 ≤ ‖a‖ * ‖b‖ := mul_nonneg (norm_nonneg a) (norm_nonneg b)
    nlinarith [sq_nonneg (a.re * b.re + a.im * b.im - ‖a‖ * ‖b‖)]
  rw [h1, h3]
  nlinarith [sq_nonneg b.re, sq_nonneg b.im]

lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
  · have hsplit : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]

lemma rpow_five_quarters {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((5 : ℝ) / 4) = x * Real.sqrt (Real.sqrt x) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.zero_rpow (by norm_num : (5 : ℝ) / 4 ≠ 0)]
  · have hsplit : ((5 : ℝ) / 4) = 1 + (1 / 4 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (le_of_lt hpos)]
    norm_num

lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hnn : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  rw [Real.sqrt_le_left hnn]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

lemma sqrt_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg hft
    exact le_trans (sqrt_add_le hfa hsum_nn) (add_le_add_left (ih hft) _)

lemma finset_sq_sum_le_weighted {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * f i) ^ 2 ≤ ∑ i ∈ s, w i * (f i) ^ 2 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * f i)
  have h1 : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * f i) = ∑ i ∈ s, w i * f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, Real.mul_self_sqrt (hw0 i hi)]
  have h2 : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = 1 := by
    calc ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i :=
          Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hw0 i hi))
      _ = 1 := hw1
  have h3 : ∑ i ∈ s, (Real.sqrt (w i) * f i) ^ 2 = ∑ i ∈ s, w i * (f i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw0 i hi)]
  rw [h1, h2, h3, Real.sqrt_one, one_mul] at hcs
  have hcs_neg := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * (-f i))
  have h1' : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * (-f i)) = -(∑ i ∈ s, w i * f i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, Real.mul_self_sqrt (hw0 i hi)]
    ring
  have h3' : ∑ i ∈ s, (Real.sqrt (w i) * (-f i)) ^ 2 = ∑ i ∈ s, w i * (f i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, neg_sq, Real.sq_sqrt (hw0 i hi)]
  rw [h1', h2, h3', Real.sqrt_one, one_mul] at hcs_neg
  have hnn : 0 ≤ ∑ i ∈ s, w i * (f i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw0 i hi) (sq_nonneg _))
  have habs : |∑ i ∈ s, w i * f i| ≤ Real.sqrt (∑ i ∈ s, w i * (f i) ^ 2) :=
    abs_le.mpr ⟨by linarith, hcs⟩
  have hsq : |∑ i ∈ s, w i * f i| ^ 2 ≤ (Real.sqrt (∑ i ∈ s, w i * (f i) ^ 2)) ^ 2 := by
    nlinarith [abs_nonneg (∑ i ∈ s, w i * f i)]
  rwa [sq_abs, Real.sq_sqrt hnn] at hsq

-- PMF probability helper

def pmfProb {α : Type*} (p : PMF α) (E : α → Prop) : ℝ :=
  (p.toOuterMeasure {a | E a}).toReal

lemma pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc ∑' x, s.indicator p x ≤ ∑' x, p x :=
        ENNReal.tsum_le_tsum (fun x => Set.indicator_le_self' (fun _ _ => zero_le _) x)
    _ = 1 := p.tsum_coe

lemma pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one p s)

lemma pmfProb_nonneg {α : Type*} (p : PMF α) (E : α → Prop) : 0 ≤ pmfProb p E :=
  ENNReal.toReal_nonneg

lemma pmfProb_le_one {α : Type*} (p : PMF α) (E : α → Prop) : pmfProb p E ≤ 1 := by
  unfold pmfProb
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (pmf_toOuterMeasure_le_one p {a | E a})

lemma pmfProb_pure {α : Type*} (a : α) (E : α → Prop) [Decidable (E a)] :
    pmfProb (PMF.pure a) E = if E a then 1 else 0 := by
  unfold pmfProb
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases h : E a <;> simp [h]

lemma pmfProb_mono {α : Type*} (p : PMF α) {E1 E2 : α → Prop} (h : ∀ a, E1 a → E2 a) :
    pmfProb p E1 ≤ pmfProb p E2 := by
  unfold pmfProb
  exact ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top p _) (p.toOuterMeasure.mono h)

lemma pmfProb_union_ge_one {α : Type*} (p : PMF α) {E1 E2 : α → Prop}
    (h : ∀ a, E1 a ∨ E2 a) :
    1 ≤ pmfProb p E1 + pmfProb p E2 := by
  unfold pmfProb
  rw [← ENNReal.toReal_add (pmf_toOuterMeasure_ne_top p _) (pmf_toOuterMeasure_ne_top p _)]
  have hle : (1 : ENNReal) ≤ p.toOuterMeasure {a | E1 a} + p.toOuterMeasure {a | E2 a} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← p.tsum_coe]
    apply ENNReal.tsum_le_tsum
    intro a
    rcases h a with h1 | h2
    · have h1' : a ∈ {x | E1 x} := h1
      rw [Set.indicator_of_mem h1']
      exact le_self_add
    · have h2' : a ∈ {x | E2 x} := h2
      rw [Set.indicator_of_mem h2']
      exact le_add_self
  have hne : p.toOuterMeasure {a | E1 a} + p.toOuterMeasure {a | E2 a} ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨pmf_toOuterMeasure_ne_top p _, pmf_toOuterMeasure_ne_top p _⟩
  simpa using ENNReal.toReal_mono hne hle

lemma ennreal_sum_tsum {α ι : Type*} (s : Finset ι) (f : ι → α → ENNReal) :
    ∑ i ∈ s, ∑' a, f i a = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, ih, ← ENNReal.tsum_add]
    congr 1; funext a; rw [Finset.sum_insert hi]

lemma pmfProb_finset_sum_ge {α ι : Type*} (p : PMF α) (s : Finset ι)
    (E : ι → α → Prop) [∀ i a, Decidable (E i a)] (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ a, c ≤ ∑ i ∈ s, if E i a then (1 : ℝ) else 0) :
    c ≤ ∑ i ∈ s, pmfProb p (E i) := by
  have hne : ∀ i ∈ s, p.toOuterMeasure {a | E i a} ≠ ⊤ :=
    fun i _ => pmf_toOuterMeasure_ne_top p _
  have hsum_eq : ∑ i ∈ s, pmfProb p (E i) =
      (∑ i ∈ s, p.toOuterMeasure {a | E i a}).toReal := by
    unfold pmfProb
    rw [ENNReal.toReal_sum hne]
  rw [hsum_eq]
  have htsum : ∑ i ∈ s, p.toOuterMeasure {a | E i a} =
      ∑' a, p a * ∑ i ∈ s, if E i a then (1 : ENNReal) else 0 := by
    simp_rw [PMF.toOuterMeasure_apply]
    rw [ennreal_sum_tsum]
    congr 1
    funext a
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : E i a <;> simp [Set.indicator, hi]
  have hge : ENNReal.ofReal c ≤ ∑' a, p a * ∑ i ∈ s, if E i a then (1 : ENNReal) else 0 := by
    calc ENNReal.ofReal c = ENNReal.ofReal c * 1 := (mul_one _).symm
      _ = ENNReal.ofReal c * ∑' a, p a := by rw [p.tsum_coe]
      _ = ∑' a, p a * ENNReal.ofReal c := by
            rw [← ENNReal.tsum_mul_left]
            congr 1; funext a; ring
      _ ≤ ∑' a, p a * ∑ i ∈ s, if E i a then (1 : ENNReal) else 0 := by
            apply ENNReal.tsum_le_tsum
            intro a
            apply mul_le_mul_left'
            have ha := h a
            have hcast : ENNReal.ofReal (∑ i ∈ s, if E i a then (1 : ℝ) else 0) =
                ∑ i ∈ s, if E i a then (1 : ENNReal) else 0 := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by split_ifs <;> norm_num)]
              apply Finset.sum_congr rfl
              intro i _
              by_cases hi : E i a <;> simp [hi]
            rw [← hcast]
            exact ENNReal.ofReal_le_ofReal ha
  rw [htsum]
  have hfin : (∑' a, p a * ∑ i ∈ s, if E i a then (1 : ENNReal) else 0) ≠ ⊤ := by
    rw [← htsum]
    exact ENNReal.sum_ne_top.mpr hne
  simpa [ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono hfin hge

-- Section 2: Layered Finite-Horizon MDP Core Definitions

structure TransKernel (H : ℕ) (S A : Type*) [Fintype S] where
  P : Fin H → S → A → S → ℝ
  nonneg : ∀ h s a s', 0 ≤ P h s a s'
  sum_one : ∀ h s a, ∑ s', P h s a s' = 1

structure RewardFn (H : ℕ) (S A : Type*) where
  r : Fin H → S → A → ℝ
  nonneg : ∀ h s a, 0 ≤ r h s a
  le_one : ∀ h s a, r h s a ≤ 1

structure LayeredModel (H : ℕ) (S A : Type*) [Fintype S] where
  trans : TransKernel H S A
  rew : RewardFn H S A

abbrev Traj (H : ℕ) (S A : Type*) := Fin H → S × A

abbrev Hist (S A : Type*) (k : ℕ) := (Fin k → S × A) × S

def trajPrefix {H : ℕ} {S A : Type*} (k : ℕ) (hk : k ≤ H) (τ : Traj H S A) :
    Fin k → S × A :=
  fun t => τ ⟨t.val, lt_of_lt_of_le t.isLt hk⟩

def trajHist {H : ℕ} {S A : Type*} (τ : Traj H S A) (h : Fin H) : Hist S A h.val :=
  (trajPrefix h.val (le_of_lt h.isLt) τ, (τ h).1)

structure HistPolicy (H : ℕ) (S A : Type*) [Fintype A] where
  prob : ∀ h : Fin H, Hist S A h.val → A → ℝ
  nonneg : ∀ h hist a, 0 ≤ prob h hist a
  sum_one : ∀ h hist, ∑ a, prob h hist a = 1

structure MarkovPolicy (H : ℕ) (S A : Type*) [Fintype A] where
  prob : Fin H → S → A → ℝ
  nonneg : ∀ h s a, 0 ≤ prob h s a
  sum_one : ∀ h s, ∑ a, prob h s a = 1

def MarkovPolicy.toHist {H : ℕ} {S A : Type*} [Fintype A]
    (π : MarkovPolicy H S A) : HistPolicy H S A where
  prob h hist a := π.prob h hist.2 a
  nonneg h hist a := π.nonneg h hist.2 a
  sum_one h hist := π.sum_one h hist.2

def uniformMarkovPolicy {H : ℕ} {S A : Type*} [Fintype A] [Nonempty A] :
    MarkovPolicy H S A where
  prob _ _ _ := 1 / (Fintype.card A : ℝ)
  nonneg _ _ _ := by positivity
  sum_one _ _ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
    field_simp

def prefixProb {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) :
    (k : ℕ) → (k ≤ H) → (Fin k → S × A) → ℝ
  | 0, _, _ => 1
  | k + 1, hk, τ =>
    let init : Fin k → S × A := fun t => τ t.castSucc
    let last := τ (Fin.last k)
    let transW : ℝ :=
      match k with
      | 0 => if last.1 = s₀ then 1 else 0
      | m + 1 =>
        let prev := τ ⟨m, by omega⟩
        P.P ⟨m, by omega⟩ prev.1 prev.2 last.1
    prefixProb s₀ P π k (Nat.le_of_succ_le hk) init *
      transW *
      π.prob ⟨k, hk⟩ (init, last.1) last.2

def trajProb {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) (τ : Traj H S A) : ℝ :=
  prefixProb s₀ P π H (le_refl H) τ

def totalReward {H : ℕ} {S A : Type*} (r : RewardFn H S A) (τ : Traj H S A) : ℝ :=
  ∑ h : Fin H, r.r h (τ h).1 (τ h).2

def J {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (M : LayeredModel H S A) (π : HistPolicy H S A) : ℝ :=
  ∑ τ : Traj H S A, trajProb s₀ M.trans π τ * totalReward M.rew τ

abbrev Dataset (H : ℕ) (S A : Type*) (n : ℕ) := Fin n → Traj H S A

abbrev ObsDataset (H : ℕ) (S A : Type*) (n : ℕ) := Fin n → Traj H S A × ℝ

def observeDataset {H : ℕ} {S A : Type*} {n : ℕ}
    (r : RewardFn H S A) (D : Dataset H S A n) : ObsDataset H S A n :=
  fun i => (D i, totalReward r (D i))

def datasetProb {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (μ : MarkovPolicy H S A) {n : ℕ}
    (D : Dataset H S A n) : ℝ :=
  ∏ i : Fin n, trajProb s₀ P μ.toHist (D i)

def learnerEventProb {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (M : LayeredModel H S A) (μ : MarkovPolicy H S A) (n : ℕ)
    (alg : ObsDataset H S A n → PMF (HistPolicy H S A))
    (E : HistPolicy H S A → Prop) : ℝ :=
  ∑ D : Dataset H S A n, datasetProb s₀ M.trans μ D *
    pmfProb (alg (observeDataset M.rew D)) E

def detLearnerEventProb {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (M : LayeredModel H S A) (μ : MarkovPolicy H S A) (n : ℕ)
    (alg : ObsDataset H S A n → MarkovPolicy H S A)
    (E : MarkovPolicy H S A → Prop) [∀ π, Decidable (E π)] : ℝ :=
  ∑ D : Dataset H S A n,
    if E (alg (observeDataset M.rew D)) then datasetProb s₀ M.trans μ D else 0

lemma learnerEventProb_pure_markov {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (M : LayeredModel H S A) (μ : MarkovPolicy H S A) (n : ℕ)
    (alg : ObsDataset H S A n → MarkovPolicy H S A)
    (E : HistPolicy H S A → Prop) [∀ π, Decidable (E π)] :
    learnerEventProb s₀ M μ n (fun obs => PMF.pure (alg obs).toHist) E =
      ∑ D : Dataset H S A n,
        if E (alg (observeDataset M.rew D)).toHist then datasetProb s₀ M.trans μ D else 0 := by
  unfold learnerEventProb
  apply Finset.sum_congr rfl
  intro D _
  rw [pmfProb_pure]
  split_ifs <;> ring

def occState {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) (h : Fin H) (s : S) : ℝ :=
  ∑ τ : Traj H S A, if (τ h).1 = s then trajProb s₀ P π τ else 0

def occSA {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) (h : Fin H) (s : S) (a : A) : ℝ :=
  ∑ τ : Traj H S A, if (τ h).1 = s ∧ (τ h).2 = a then trajProb s₀ P π τ else 0

def HasCoverage {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (P : TransKernel H S A) (μ π : MarkovPolicy H S A) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (h : Fin H) (s : S) (a : A),
    occSA s₀ P π.toHist h s a ≤ C * occSA s₀ P μ.toHist h s a

def IsOptimalMarkov {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (M : LayeredModel H S A) (πstar : MarkovPolicy H S A) : Prop :=
  ∀ π : HistPolicy H S A, J s₀ M π ≤ J s₀ M πstar.toHist

-- Section 3: Prefix Peeling, Marginals, Chapman-Kolmogorov, and Value Functions

lemma prefixProb_nonneg {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) :
    ∀ (k : ℕ) (hk : k ≤ H) (τ : Fin k → S × A), 0 ≤ prefixProb s₀ P π k hk τ
  | 0, _, _ => by simp [prefixProb]
  | k + 1, hk, τ => by
    simp only [prefixProb]
    apply mul_nonneg
    · apply mul_nonneg
      · exact prefixProb_nonneg s₀ P π k (Nat.le_of_succ_le hk) _
      · cases k with
        | zero => split_ifs <;> norm_num
        | succ m => exact P.nonneg _ _ _ _
    · exact π.nonneg _ _ _

lemma trajProb_nonneg {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) (τ : Traj H S A) :
    0 ≤ trajProb s₀ P π τ :=
  prefixProb_nonneg s₀ P π H (le_refl H) τ

lemma datasetProb_nonneg {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (μ : MarkovPolicy H S A) {n : ℕ}
    (D : Dataset H S A n) :
    0 ≤ datasetProb s₀ P μ D :=
  Finset.prod_nonneg (fun i _ => trajProb_nonneg s₀ P μ.toHist (D i))

-- Equivalence splitting Fin (k+1) -> α into (Fin k -> α) × α
def finSnocEquiv (α : Type*) (k : ℕ) : (Fin (k + 1) → α) ≃ (Fin k → α) × α where
  toFun f := (fun t => f t.castSucc, f (Fin.last k))
  invFun p := Fin.snoc (α := fun _ => α) p.1 p.2
  left_inv f := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext t
    · simp
    · simp

lemma sum_prefixProb_succ {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A)
    (k : ℕ) (hk : k + 1 ≤ H) (f : (Fin (k + 1) → S × A) → ℝ) :
    ∑ τ : Fin (k + 1) → S × A, prefixProb s₀ P π (k + 1) hk τ * f τ =
      ∑ p : Fin k → S × A, prefixProb s₀ P π k (Nat.le_of_succ_le hk) p *
        ∑ s : S,
          (match k, p with
          | 0, _ => if s = s₀ then (1 : ℝ) else 0
          | m + 1, p' => P.P ⟨m, by omega⟩ (p' (Fin.last m)).1 (p' (Fin.last m)).2 s) *
          ∑ a : A, π.prob ⟨k, hk⟩ (p, s) a * f (Fin.snoc (α := fun _ => S × A) p (s, a)) := by
  rw [← Equiv.sum_comp (finSnocEquiv (S × A) k).symm]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hinit : (fun t : Fin k => Fin.snoc (α := fun _ => S × A) p (s, a) t.castSucc) = p := by
    funext t; simp
  have hlast : Fin.snoc (α := fun _ => S × A) p (s, a) (Fin.last k) = (s, a) := by simp
  dsimp only [finSnocEquiv, Equiv.coe_fn_symm_mk, prefixProb]
  cases k with
  | zero =>
    dsimp only
    rw [hinit, hlast]
    ring
  | succ m =>
    dsimp only
    have hprev : Fin.snoc (α := fun _ => S × A) p (s, a) ⟨m, by omega⟩ = p (Fin.last m) := by
      have : (⟨m, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc := rfl
      rw [this, Fin.snoc_castSucc]
    rw [hinit, hlast, hprev]
    ring

lemma sum_prefixProb_peel {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A)
    (k : ℕ) (hk : k + 1 ≤ H) (g : (Fin k → S × A) → ℝ) :
    ∑ τ : Fin (k + 1) → S × A,
        prefixProb s₀ P π (k + 1) hk τ * g (fun t => τ t.castSucc) =
      ∑ p : Fin k → S × A, prefixProb s₀ P π k (Nat.le_of_succ_le hk) p * g p := by
  rw [sum_prefixProb_succ]
  apply Finset.sum_congr rfl
  intro p _
  have hinner : ∀ s : S,
      ∑ a : A, π.prob ⟨k, hk⟩ (p, s) a * g (fun t => Fin.snoc (α := fun _ => S × A) p (s, a) t.castSucc) = g p := by
    intro s
    have : ∀ a : A, g (fun t => Fin.snoc (α := fun _ => S × A) p (s, a) t.castSucc) = g p := by
      intro a; congr 1; funext t; simp
    simp_rw [this, ← Finset.sum_mul, π.sum_one, one_mul]
  simp_rw [hinner, ← Finset.sum_mul]
  cases k with
  | zero => simp
  | succ m =>
    dsimp only
    rw [P.sum_one, one_mul]

lemma sum_prefixProb_marginal {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) :
    ∀ (m : ℕ) (hm : m ≤ H) (k : ℕ) (hkm : k ≤ m) (g : (Fin k → S × A) → ℝ),
      ∑ τ : Fin m → S × A,
          prefixProb s₀ P π m hm τ * g (fun t => τ ⟨t.val, lt_of_lt_of_le t.isLt hkm⟩) =
        ∑ p : Fin k → S × A, prefixProb s₀ P π k (le_trans hkm hm) p * g p
  | 0, _, k, hkm, g => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0
    rfl
  | m + 1, hm, k, hkm, g => by
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hkm' : k ≤ m := Nat.le_of_lt_succ hlt
      let g' : (Fin m → S × A) → ℝ := fun p => g (fun t => p ⟨t.val, lt_of_lt_of_le t.isLt hkm'⟩)
      calc ∑ τ : Fin (m + 1) → S × A,
              prefixProb s₀ P π (m + 1) hm τ * g (fun t => τ ⟨t.val, lt_of_lt_of_le t.isLt hkm⟩)
          = ∑ τ : Fin (m + 1) → S × A,
              prefixProb s₀ P π (m + 1) hm τ * g' (fun t => τ t.castSucc) := rfl
        _ = ∑ p : Fin m → S × A, prefixProb s₀ P π m (Nat.le_of_succ_le hm) p * g' p :=
            sum_prefixProb_peel s₀ P π m hm g'
        _ = ∑ p : Fin k → S × A, prefixProb s₀ P π k (le_trans hkm hm) p * g p :=
            sum_prefixProb_marginal s₀ P π m (Nat.le_of_succ_le hm) k hkm' g

lemma sum_trajProb_marginal {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A)
    (k : ℕ) (hk : k ≤ H) (g : (Fin k → S × A) → ℝ) :
    ∑ τ : Traj H S A, trajProb s₀ P π τ * g (trajPrefix k hk τ) =
      ∑ p : Fin k → S × A, prefixProb s₀ P π k hk p * g p :=
  sum_prefixProb_marginal s₀ P π H (le_refl H) k hk g

lemma sum_prefixProb_eq_one {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) (k : ℕ) (hk : k ≤ H) :
    ∑ p : Fin k → S × A, prefixProb s₀ P π k hk p = 1 := by
  have h := sum_prefixProb_marginal s₀ P π k hk 0 (Nat.zero_le k) (fun _ => 1)
  simp only [mul_one, prefixProb] at h
  rw [h, Finset.sum_const, Finset.card_univ]
  simp

lemma sum_trajProb_eq_one {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) :
    ∑ τ : Traj H S A, trajProb s₀ P π τ = 1 :=
  sum_prefixProb_eq_one s₀ P π H (le_refl H)

lemma sum_datasetProb_eq_one {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (μ : MarkovPolicy H S A) (n : ℕ) :
    ∑ D : Dataset H S A n, datasetProb s₀ P μ D = 1 := by
  unfold datasetProb
  rw [← Fintype.prod_sum]
  simp [sum_trajProb_eq_one]

-- Closed-form product expression for prefixProb and trajProb
lemma prefixProb_eq_prod {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) :
    ∀ (k : ℕ) (hk : k ≤ H) (τ : Fin k → S × A),
      prefixProb s₀ P π k hk τ =
        (if hk0 : 0 < k then (if (τ ⟨0, hk0⟩).1 = s₀ then 1 else 0) else 1) *
        (∏ t : Fin k, π.prob ⟨t.val, lt_of_lt_of_le t.isLt hk⟩
          (fun u => τ ⟨u.val, lt_trans u.isLt t.isLt⟩, (τ t).1) (τ t).2) *
        (∏ t : Fin (k - 1),
          P.P ⟨t.val, by omega⟩ (τ ⟨t.val, by omega⟩).1 (τ ⟨t.val, by omega⟩).2
            (τ ⟨t.val + 1, by omega⟩).1)
  | 0, _, _ => by simp [prefixProb]
  | k + 1, hk, τ => by
    simp only [prefixProb]
    rw [prefixProb_eq_prod s₀ P π k (Nat.le_of_succ_le hk) (fun t => τ t.castSucc)]
    cases k with
    | zero =>
      simp only [Nat.lt_irrefl, ↓reduceDIte, Nat.zero_lt_succ, Fin.prod_univ_zero, one_mul]
      rw [Fin.prod_univ_one]
      have h0 : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = Fin.last 0 := rfl
      have hpi : π.prob ⟨0, hk⟩ (fun t => τ t.castSucc, (τ (Fin.last 0)).1) (τ (Fin.last 0)).2 =
          π.prob ⟨(0 : Fin 1).val, lt_of_lt_of_le (0 : Fin 1).isLt hk⟩
            (fun u => τ ⟨u.val, lt_trans u.isLt (0 : Fin 1).isLt⟩, (τ (0 : Fin 1)).1) (τ (0 : Fin 1)).2 := by
        congr 1
      have hp1 : (∏ x : Fin (0 - 1), P.P ⟨x.val, by omega⟩ (τ (⟨x.val, by omega⟩ : Fin 0).castSucc).1
          (τ (⟨x.val, by omega⟩ : Fin 0).castSucc).2 (τ (⟨x.val + 1, by omega⟩ : Fin 0).castSucc).1) = 1 :=
        Finset.prod_eq_one (fun x _ => Fin.elim0 x)
      have hp2 : (∏ x : Fin (0 + 1 - 1), P.P ⟨x.val, by omega⟩ (τ ⟨x.val, by omega⟩).1
          (τ ⟨x.val, by omega⟩).2 (τ ⟨x.val + 1, by omega⟩).1) = 1 :=
        Finset.prod_eq_one (fun x _ => Fin.elim0 x)
      rw [h0, hpi, hp1, hp2]
      ring
    | succ m =>
      simp only [Nat.zero_lt_succ, ↓reduceDIte]
      have hprod_pi :
          (∏ t : Fin (m + 2), π.prob ⟨t.val, lt_of_lt_of_le t.isLt hk⟩
            (fun u => τ ⟨u.val, lt_trans u.isLt t.isLt⟩, (τ t).1) (τ t).2) =
          (∏ t : Fin (m + 1), π.prob ⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_of_succ_le hk)⟩
            (fun u => τ ⟨u.val, lt_trans u.isLt (Nat.lt_succ_of_lt t.isLt)⟩, (τ t.castSucc).1) (τ t.castSucc).2) *
          π.prob ⟨m + 1, hk⟩ (fun t => τ t.castSucc, (τ (Fin.last (m + 1))).1) (τ (Fin.last (m + 1))).2 :=
        Fin.prod_univ_castSucc (n := m + 1) _
      have hprod_P :
          (∏ t : Fin (m + 1), P.P ⟨t.val, by omega⟩ (τ ⟨t.val, by omega⟩).1 (τ ⟨t.val, by omega⟩).2
            (τ ⟨t.val + 1, by omega⟩).1) =
          (∏ t : Fin m, P.P ⟨t.val, by omega⟩ (τ ⟨t.val, by omega⟩).1 (τ ⟨t.val, by omega⟩).2
            (τ ⟨t.val + 1, by omega⟩).1) *
          P.P ⟨m, by omega⟩ (τ ⟨m, by omega⟩).1 (τ ⟨m, by omega⟩).2 (τ (Fin.last (m + 1))).1 :=
        Fin.prod_univ_castSucc (n := m) _
      change (((if (τ ⟨0, by omega⟩).1 = s₀ then 1 else 0) *
            ∏ t : Fin (m + 1), π.prob ⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_of_succ_le hk)⟩
              (fun u => τ ⟨u.val, lt_trans u.isLt (Nat.lt_succ_of_lt t.isLt)⟩, (τ t.castSucc).1) (τ t.castSucc).2) *
          ∏ t : Fin m, P.P ⟨t.val, by omega⟩ (τ ⟨t.val, by omega⟩).1 (τ ⟨t.val, by omega⟩).2
            (τ ⟨t.val + 1, by omega⟩).1) *
        P.P ⟨m, by omega⟩ (τ ⟨m, by omega⟩).1 (τ ⟨m, by omega⟩).2 (τ (Fin.last (m + 1))).1 *
        π.prob ⟨m + 1, hk⟩ (fun t => τ t.castSucc, (τ (Fin.last (m + 1))).1) (τ (Fin.last (m + 1))).2 =
        (if (τ ⟨0, by omega⟩).1 = s₀ then 1 else 0) *
        (∏ t : Fin (m + 2), π.prob ⟨t.val, lt_of_lt_of_le t.isLt hk⟩
          (fun u => τ ⟨u.val, lt_trans u.isLt t.isLt⟩, (τ t).1) (τ t).2) *
        (∏ t : Fin (m + 1), P.P ⟨t.val, by omega⟩ (τ ⟨t.val, by omega⟩).1 (τ ⟨t.val, by omega⟩).2
          (τ ⟨t.val + 1, by omega⟩).1)
      rw [hprod_pi, hprod_P]
      ring

lemma trajProb_eq_prod {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) (τ : Traj H S A) :
    trajProb s₀ P π τ =
      (if hH : 0 < H then (if (τ ⟨0, hH⟩).1 = s₀ then 1 else 0) else 1) *
      (∏ h : Fin H, π.prob h (trajHist τ h) (τ h).2) *
      (∏ h : Fin (H - 1),
        P.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
          (τ ⟨h.val + 1, by omega⟩).1) :=
  prefixProb_eq_prod s₀ P π H (le_refl H) τ

-- One-step conditioning lemmas along trajectories

lemma expect_step_action {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A)
    (h : Fin H) (g : Hist S A h.val → A → ℝ) :
    ∑ τ : Traj H S A, trajProb s₀ P π τ * g (trajHist τ h) (τ h).2 =
      ∑ τ : Traj H S A, trajProb s₀ P π τ *
        ∑ a : A, π.prob h (trajHist τ h) a * g (trajHist τ h) a := by
  rcases h with ⟨k, hk⟩
  let h : Fin H := ⟨k, hk⟩
  let f1 : (Fin (k + 1) → S × A) → ℝ :=
    fun p => g (fun t => p t.castSucc, (p (Fin.last k)).1) (p (Fin.last k)).2
  let f2 : (Fin (k + 1) → S × A) → ℝ :=
    fun p => ∑ a : A, π.prob h (fun t => p t.castSucc, (p (Fin.last k)).1) a *
      g (fun t => p t.castSucc, (p (Fin.last k)).1) a
  have hlhs : ∑ τ : Traj H S A, trajProb s₀ P π τ * g (trajHist τ h) (τ h).2 =
      ∑ p : Fin (k + 1) → S × A, prefixProb s₀ P π (k + 1) hk p * f1 p :=
    sum_trajProb_marginal s₀ P π (k + 1) hk f1
  have hrhs : ∑ τ : Traj H S A, trajProb s₀ P π τ *
        ∑ a : A, π.prob h (trajHist τ h) a * g (trajHist τ h) a =
      ∑ p : Fin (k + 1) → S × A, prefixProb s₀ P π (k + 1) hk p * f2 p :=
    sum_trajProb_marginal s₀ P π (k + 1) hk f2
  change ∑ τ : Traj H S A, trajProb s₀ P π τ * g (trajHist τ h) (τ h).2 =
      ∑ τ : Traj H S A, trajProb s₀ P π τ * ∑ a : A, π.prob h (trajHist τ h) a * g (trajHist τ h) a
  rw [hlhs, hrhs, sum_prefixProb_succ, sum_prefixProb_succ]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg₂ (· * ·)
  · cases k <;> rfl
  · have h1 : ∀ a : A, f1 (Fin.snoc (α := fun _ => S × A) p (s, a)) = g (p, s) a := by
      intro a
      dsimp only [f1]
      have hc : (fun t : Fin k => Fin.snoc (α := fun _ => S × A) p (s, a) t.castSucc) = p := by
        funext t; exact Fin.snoc_castSucc (α := fun _ => S × A) (s, a) p t
      rw [hc, Fin.snoc_last]
    have h2 : ∀ a : A, f2 (Fin.snoc (α := fun _ => S × A) p (s, a)) =
        ∑ a' : A, π.prob h (p, s) a' * g (p, s) a' := by
      intro a
      dsimp only [f2]
      have hc : (fun t : Fin k => Fin.snoc (α := fun _ => S × A) p (s, a) t.castSucc) = p := by
        funext t; exact Fin.snoc_castSucc (α := fun _ => S × A) (s, a) p t
      rw [hc, Fin.snoc_last]
    calc ∑ a : A, π.prob ⟨k, hk⟩ (p, s) a * f1 (Fin.snoc (α := fun _ => S × A) p (s, a))
        = ∑ a : A, π.prob h (p, s) a * g (p, s) a := by
          apply Finset.sum_congr rfl; intro a _; rw [h1 a]
      _ = (∑ a : A, π.prob ⟨k, hk⟩ (p, s) a) * (∑ a' : A, π.prob h (p, s) a' * g (p, s) a') := by
          rw [π.sum_one, one_mul]
      _ = ∑ a : A, π.prob ⟨k, hk⟩ (p, s) a * f2 (Fin.snoc (α := fun _ => S × A) p (s, a)) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; rw [h2 a]

lemma expect_step_trans {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A)
    (h : Fin H) (hh : h.val + 1 < H)
    (g : (Fin (h.val + 1) → S × A) → ℝ) (v : S → ℝ) :
    ∑ τ : Traj H S A,
        trajProb s₀ P π τ * (g (trajPrefix (h.val + 1) (le_of_lt hh) τ) * v (τ ⟨h.val + 1, hh⟩).1) =
      ∑ τ : Traj H S A,
        trajProb s₀ P π τ *
          (g (trajPrefix (h.val + 1) (le_of_lt hh) τ) *
            ∑ s' : S, P.P h (τ h).1 (τ h).2 s' * v s') := by
  let f1 : (Fin (h.val + 2) → S × A) → ℝ :=
    fun p => g (fun t => p t.castSucc) * v (p (Fin.last (h.val + 1))).1
  let f2 : (Fin (h.val + 1) → S × A) → ℝ :=
    fun p => g p * ∑ s' : S, P.P h (p (Fin.last h.val)).1 (p (Fin.last h.val)).2 s' * v s'
  have hlhs : ∑ τ : Traj H S A,
        trajProb s₀ P π τ * (g (trajPrefix (h.val + 1) (le_of_lt hh) τ) * v (τ ⟨h.val + 1, hh⟩).1) =
      ∑ p : Fin (h.val + 2) → S × A, prefixProb s₀ P π (h.val + 2) hh p * f1 p :=
    sum_trajProb_marginal s₀ P π (h.val + 2) hh f1
  have hrhs : ∑ τ : Traj H S A,
        trajProb s₀ P π τ *
          (g (trajPrefix (h.val + 1) (le_of_lt hh) τ) *
            ∑ s' : S, P.P h (τ h).1 (τ h).2 s' * v s') =
      ∑ p : Fin (h.val + 1) → S × A, prefixProb s₀ P π (h.val + 1) (le_of_lt hh) p * f2 p :=
    sum_trajProb_marginal s₀ P π (h.val + 1) (le_of_lt hh) f2
  rw [hlhs, hrhs, sum_prefixProb_succ]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  dsimp only [f1, f2]
  have hinner : ∀ s' : S,
      ∑ a : A, π.prob ⟨h.val + 1, hh⟩ (p, s') a *
        (g (fun t => Fin.snoc (α := fun _ => S × A) p (s', a) t.castSucc) *
          v (Fin.snoc (α := fun _ => S × A) p (s', a) (Fin.last (h.val + 1))).1) =
        g p * v s' := by
    intro s'
    have hsnoc : ∀ a : A,
        g (fun t => Fin.snoc (α := fun _ => S × A) p (s', a) t.castSucc) *
          v (Fin.snoc (α := fun _ => S × A) p (s', a) (Fin.last (h.val + 1))).1 =
        g p * v s' := by
      intro a
      have hc : (fun t : Fin (h.val + 1) => Fin.snoc (α := fun _ => S × A) p (s', a) t.castSucc) = p := by
        funext t; exact Fin.snoc_castSucc (α := fun _ => S × A) (s', a) p t
      rw [hc, Fin.snoc_last]
    simp_rw [hsnoc, ← Finset.sum_mul, π.sum_one, one_mul]
  simp_rw [hinner]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s' _
  ring

-- Complex versions of expect_step_action and expect_step_trans (via re/im splitting!)

lemma expect_step_action_complex {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A)
    (h : Fin H) (g : Hist S A h.val → A → ℂ) :
    ∑ τ : Traj H S A, (trajProb s₀ P π τ : ℂ) * g (trajHist τ h) (τ h).2 =
      ∑ τ : Traj H S A, (trajProb s₀ P π τ : ℂ) *
        ∑ a : A, (π.prob h (trajHist τ h) a : ℂ) * g (trajHist τ h) a := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact expect_step_action s₀ P π h (fun hist a => (g hist a).re)
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact expect_step_action s₀ P π h (fun hist a => (g hist a).im)

lemma expect_step_trans_complex {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A)
    (h : Fin H) (hh : h.val + 1 < H)
    (g : (Fin (h.val + 1) → S × A) → ℂ) (v : S → ℂ) :
    ∑ τ : Traj H S A,
        (trajProb s₀ P π τ : ℂ) * (g (trajPrefix (h.val + 1) (le_of_lt hh) τ) * v (τ ⟨h.val + 1, hh⟩).1) =
      ∑ τ : Traj H S A,
        (trajProb s₀ P π τ : ℂ) *
          (g (trajPrefix (h.val + 1) (le_of_lt hh) τ) *
            ∑ s' : S, (P.P h (τ h).1 (τ h).2 s' : ℂ) * v s') := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.im_sum, Complex.mul_im, add_zero]
    have hre := expect_step_trans s₀ P π h hh (fun p => (g p).re) (fun s => (v s).re)
    have him := expect_step_trans s₀ P π h hh (fun p => (g p).im) (fun s => (v s).im)
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hre, him]
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.re_sum, Complex.mul_re, sub_zero]
    have h1 := expect_step_trans s₀ P π h hh (fun p => (g p).re) (fun s => (v s).im)
    have h2 := expect_step_trans s₀ P π h hh (fun p => (g p).im) (fun s => (v s).re)
    simp only [mul_add, Finset.sum_add_distrib]
    rw [h1, h2]

-- Occupancy lemmas

lemma occState_nonneg {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) (h : Fin H) (s : S) :
    0 ≤ occState s₀ P π h s :=
  Finset.sum_nonneg (fun τ _ => by split_ifs; exact trajProb_nonneg s₀ P π τ; exact le_refl 0)

lemma occSA_nonneg {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) (h : Fin H) (s : S) (a : A) :
    0 ≤ occSA s₀ P π h s a :=
  Finset.sum_nonneg (fun τ _ => by split_ifs; exact trajProb_nonneg s₀ P π τ; exact le_refl 0)

lemma sum_occState_eq_one {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) (h : Fin H) :
    ∑ s : S, occState s₀ P π h s = 1 := by
  unfold occState
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact sum_trajProb_eq_one s₀ P π

lemma occState_le_one {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) (h : Fin H) (s : S) :
    occState s₀ P π h s ≤ 1 := by
  rw [← sum_occState_eq_one s₀ P π h]
  exact Finset.single_le_sum (fun s' _ => occState_nonneg s₀ P π h s') (Finset.mem_univ s)

lemma sum_occSA_eq_one {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) (h : Fin H) :
    ∑ s : S, ∑ a : A, occSA s₀ P π h s a = 1 := by
  unfold occSA
  have h1 : ∀ s : S, ∑ a : A, ∑ τ : Traj H S A,
      (if (τ h).1 = s ∧ (τ h).2 = a then trajProb s₀ P π τ else 0) = occState s₀ P π h s := by
    intro s
    rw [Finset.sum_comm]
    unfold occState
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hs : (τ h).1 = s
    · simp [hs]
    · simp [hs]
  simp_rw [h1]
  exact sum_occState_eq_one s₀ P π h

lemma HasCoverage.one_le {H : ℕ} (hH : 0 < H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {s₀ : S} {P : TransKernel H S A} {μ π : MarkovPolicy H S A} {C : ℝ}
    (hC : HasCoverage s₀ P μ π C) : 1 ≤ C := by
  have hsum : ∑ s : S, ∑ a : A, occSA s₀ P π.toHist ⟨0, hH⟩ s a ≤
      ∑ s : S, ∑ a : A, C * occSA s₀ P μ.toHist ⟨0, hH⟩ s a :=
    Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun a _ => hC.2 ⟨0, hH⟩ s a))
  simp_rw [← Finset.mul_sum, sum_occSA_eq_one] at hsum
  linarith

lemma occState_zero {H : ℕ} (hH : 0 < H) {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) (s : S) :
    occState s₀ P π ⟨0, hH⟩ s = if s = s₀ then 1 else 0 := by
  unfold occState
  let g : (Fin 1 → S × A) → ℝ := fun p => if (p ⟨0, Nat.zero_lt_one⟩).1 = s then 1 else 0
  have h1 : ∑ τ : Traj H S A, (if (τ ⟨0, hH⟩).1 = s then trajProb s₀ P π τ else 0) =
      ∑ τ : Traj H S A, trajProb s₀ P π τ * g (trajPrefix 1 hH τ) := by
    apply Finset.sum_congr rfl
    intro τ _
    dsimp only [g, trajPrefix]
    split_ifs <;> ring
  rw [h1, sum_trajProb_marginal s₀ P π 1 hH g, sum_prefixProb_succ]
  simp only [prefixProb, one_mul]
  have hcard : ∀ f : (Fin 0 → S × A) → ℝ, ∑ p : Fin 0 → S × A, f p = f Fin.elim0 := by
    intro f; exact Fintype.sum_unique f
  rw [hcard]
  have hinner : ∀ s' : S,
      ∑ a : A, π.prob ⟨0, hH⟩ (Fin.elim0, s') a *
        g (Fin.snoc (α := fun _ => S × A) Fin.elim0 (s', a)) =
      if s' = s then 1 else 0 := by
    intro s'
    have hsnoc : ∀ a : A,
        g (Fin.snoc (α := fun _ => S × A) Fin.elim0 (s', a)) = if s' = s then 1 else 0 := by
      intro a
      dsimp only [g]
      have : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = Fin.last 0 := rfl
      rw [this, Fin.snoc_last]
    simp_rw [hsnoc, ← Finset.sum_mul, π.sum_one, one_mul]
  simp_rw [hinner]
  by_cases hs : s = s₀
  · subst hs; simp
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro s' _
    by_cases h1' : s' = s₀
    · subst h1'; simp [Ne.symm hs]
    · simp [h1']

lemma occSA_markov_eq {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (P : TransKernel H S A) (π : MarkovPolicy H S A) (h : Fin H) (s : S) (a : A) :
    occSA s₀ P π.toHist h s a = occState s₀ P π.toHist h s * π.prob h s a := by
  unfold occSA occState
  have hlhs : ∑ τ : Traj H S A, (if (τ h).1 = s ∧ (τ h).2 = a then trajProb s₀ P π.toHist τ else 0) =
      ∑ τ : Traj H S A, trajProb s₀ P π.toHist τ *
        (if (trajHist τ h).2 = s ∧ (τ h).2 = a then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro τ _
    dsimp only [trajHist]
    split_ifs <;> ring
  rw [hlhs, expect_step_action s₀ P π.toHist h (fun hist a' => if hist.2 = s ∧ a' = a then 1 else 0)]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hs : (τ h).1 = s
  · simp only [trajHist, hs, true_and, ↓reduceIte, MarkovPolicy.toHist]
    simp [Finset.sum_ite_eq']
  · simp only [trajHist, hs, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]

lemma occState_succ {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A)
    (h : Fin H) (hh : h.val + 1 < H) (s' : S) :
    occState s₀ P π ⟨h.val + 1, hh⟩ s' =
      ∑ s : S, ∑ a : A, occSA s₀ P π h s a * P.P h s a s' := by
  unfold occState
  have h1 : ∑ τ : Traj H S A, (if (τ ⟨h.val + 1, hh⟩).1 = s' then trajProb s₀ P π τ else 0) =
      ∑ τ : Traj H S A, trajProb s₀ P π τ * (1 * (if (τ ⟨h.val + 1, hh⟩).1 = s' then (1 : ℝ) else 0)) := by
    apply Finset.sum_congr rfl; intro τ _; split_ifs <;> ring
  rw [h1, expect_step_trans s₀ P π h hh (fun _ => 1) (fun x => if x = s' then 1 else 0)]
  simp only [one_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold occSA
  simp_rw [Finset.sum_mul]
  have h2 : ∀ τ : Traj H S A,
      ∑ s : S, ∑ a : A, (if (τ h).1 = s ∧ (τ h).2 = a then trajProb s₀ P π τ else 0) * P.P h s a s' =
      trajProb s₀ P π τ * P.P h (τ h).1 (τ h).2 s' := by
    intro τ
    rw [Finset.sum_eq_single (τ h).1]
    · rw [Finset.sum_eq_single (τ h).2]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro s _ hs
      apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hs]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  calc ∑ τ : Traj H S A, trajProb s₀ P π τ * P.P h (τ h).1 (τ h).2 s'
      = ∑ τ : Traj H S A, ∑ s : S, ∑ a : A,
          (if (τ h).1 = s ∧ (τ h).2 = a then trajProb s₀ P π τ else 0) * P.P h s a s' := by
        apply Finset.sum_congr rfl; intro τ _; exact (h2 τ).symm
    _ = ∑ s : S, ∑ τ : Traj H S A, ∑ a : A,
          (if (τ h).1 = s ∧ (τ h).2 = a then trajProb s₀ P π τ else 0) * P.P h s a s' :=
        Finset.sum_comm
    _ = ∑ s : S, ∑ a : A, ∑ τ : Traj H S A,
          (if (τ h).1 = s ∧ (τ h).2 = a then trajProb s₀ P π τ else 0) * P.P h s a s' := by
        apply Finset.sum_congr rfl; intro s _; exact Finset.sum_comm

lemma occState_succ_markov {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (P : TransKernel H S A) (π : MarkovPolicy H S A)
    (h : Fin H) (hh : h.val + 1 < H) (s' : S) :
    occState s₀ P π.toHist ⟨h.val + 1, hh⟩ s' =
      ∑ s : S, occState s₀ P π.toHist h s * ∑ a : A, π.prob h s a * P.P h s a s' := by
  rw [occState_succ s₀ P π.toHist h hh s']
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [occSA_markov_eq, mul_assoc, ← Finset.mul_sum]

lemma expect_sa_eq_sum_occSA {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A) (h : Fin H) (f : S → A → ℝ) :
    ∑ τ : Traj H S A, trajProb s₀ P π τ * f (τ h).1 (τ h).2 =
      ∑ s : S, ∑ a : A, occSA s₀ P π h s a * f s a := by
  unfold occSA
  simp_rw [Finset.sum_mul]
  calc ∑ τ : Traj H S A, trajProb s₀ P π τ * f (τ h).1 (τ h).2
      = ∑ τ : Traj H S A, ∑ s : S, ∑ a : A,
          (if (τ h).1 = s ∧ (τ h).2 = a then trajProb s₀ P π τ else 0) * f s a := by
        apply Finset.sum_congr rfl
        intro τ _
        rw [Finset.sum_eq_single (τ h).1]
        · rw [Finset.sum_eq_single (τ h).2]
          · simp
          · intro a _ ha; simp [Ne.symm ha]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro s _ hs
          apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hs]
        · intro h'; exact absurd (Finset.mem_univ _) h'
    _ = ∑ s : S, ∑ τ : Traj H S A, ∑ a : A,
          (if (τ h).1 = s ∧ (τ h).2 = a then trajProb s₀ P π τ else 0) * f s a :=
        Finset.sum_comm
    _ = ∑ s : S, ∑ a : A, ∑ τ : Traj H S A,
          (if (τ h).1 = s ∧ (τ h).2 = a then trajProb s₀ P π τ else 0) * f s a := by
        apply Finset.sum_congr rfl; intro s _; exact Finset.sum_comm

-- Section 4: Backward Value Functions, Bellman Optimality, and Performance Difference

def valAt {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (g : Fin H → S → A → ℝ) (π : MarkovPolicy H S A) :
    (k : ℕ) → S → ℝ
  | k, s =>
    if hk : k < H then
      ∑ a : A, π.prob ⟨k, hk⟩ s a *
        (g ⟨k, hk⟩ s a +
          if k + 1 < H then ∑ s' : S, P.P ⟨k, hk⟩ s a s' * valAt P g π (k + 1) s' else 0)
    else 0
termination_by k => H - k

def qValAt {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (g : Fin H → S → A → ℝ) (π : MarkovPolicy H S A)
    (h : Fin H) (s : S) (a : A) : ℝ :=
  g h s a + if h.val + 1 < H then ∑ s' : S, P.P h s a s' * valAt P g π (h.val + 1) s' else 0

lemma valAt_eq {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (g : Fin H → S → A → ℝ) (π : MarkovPolicy H S A)
    (h : Fin H) (s : S) :
    valAt P g π h.val s = ∑ a : A, π.prob h s a * qValAt P g π h s a := by
  rw [valAt]
  simp only [h.isLt, ↓reduceDIte, qValAt]

lemma valAt_ge_H {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (g : Fin H → S → A → ℝ) (π : MarkovPolicy H S A)
    {k : ℕ} (hk : H ≤ k) (s : S) :
    valAt P g π k s = 0 := by
  rw [valAt]
  simp [Nat.not_lt.mpr hk]

lemma valAt_bounds {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (r : RewardFn H S A) (π : MarkovPolicy H S A) :
    ∀ (k : ℕ) (s : S), 0 ≤ valAt P r.r π k s ∧ valAt P r.r π k s ≤ (H - k : ℕ) := by
  intro k
  induction hm : H - k generalizing k with
  | zero =>
    intro s
    rw [valAt_ge_H P r.r π (by omega)]
    simp
  | succ m ih =>
    intro s
    have hk : k < H := by omega
    rw [valAt_eq P r.r π ⟨k, hk⟩ s]
    have hq : ∀ a : A, 0 ≤ qValAt P r.r π ⟨k, hk⟩ s a ∧ qValAt P r.r π ⟨k, hk⟩ s a ≤ (m + 1 : ℕ) := by
      intro a
      unfold qValAt
      split_ifs with hh
      · have ih1 := ih (k + 1) (by omega)
        constructor
        · apply add_nonneg (r.nonneg _ _ _)
          exact Finset.sum_nonneg (fun s' _ => mul_nonneg (P.nonneg _ _ _ _) (ih1 s').1)
        · have hsum : ∑ s' : S, P.P ⟨k, hk⟩ s a s' * valAt P r.r π (k + 1) s' ≤ (m : ℕ) := by
            calc ∑ s' : S, P.P ⟨k, hk⟩ s a s' * valAt P r.r π (k + 1) s'
                ≤ ∑ s' : S, P.P ⟨k, hk⟩ s a s' * (m : ℕ) :=
                  Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (ih1 s').2 (P.nonneg _ _ _ _))
              _ = (m : ℕ) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
          have hr1 := r.le_one ⟨k, hk⟩ s a
          push_cast
          linarith
      · constructor
        · linarith [r.nonneg ⟨k, hk⟩ s a]
        · have hr1 := r.le_one ⟨k, hk⟩ s a
          push_cast
          linarith
    constructor
    · exact Finset.sum_nonneg (fun a _ => mul_nonneg (π.nonneg _ _ _) (hq a).1)
    · calc ∑ a : A, π.prob ⟨k, hk⟩ s a * qValAt P r.r π ⟨k, hk⟩ s a
          ≤ ∑ a : A, π.prob ⟨k, hk⟩ s a * (m + 1 : ℕ) :=
            Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hq a).2 (π.nonneg _ _ _))
        _ = (m + 1 : ℕ) := by rw [← Finset.sum_mul, π.sum_one, one_mul]

lemma qValAt_bounds {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (r : RewardFn H S A) (π : MarkovPolicy H S A)
    (h : Fin H) (s : S) (a : A) :
    0 ≤ qValAt P r.r π h s a ∧ qValAt P r.r π h s a ≤ (H : ℝ) := by
  unfold qValAt
  split_ifs with hh
  · have hb := valAt_bounds P r π (h.val + 1)
    constructor
    · apply add_nonneg (r.nonneg _ _ _)
      exact Finset.sum_nonneg (fun s' _ => mul_nonneg (P.nonneg _ _ _ _) (hb s').1)
    · have hsum : ∑ s' : S, P.P h s a s' * valAt P r.r π (h.val + 1) s' ≤ ((H - (h.val + 1) : ℕ) : ℝ) := by
        calc ∑ s' : S, P.P h s a s' * valAt P r.r π (h.val + 1) s'
            ≤ ∑ s' : S, P.P h s a s' * ((H - (h.val + 1) : ℕ) : ℝ) :=
              Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (hb s').2 (P.nonneg _ _ _ _))
          _ = ((H - (h.val + 1) : ℕ) : ℝ) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
      have hcast : ((H - (h.val + 1) : ℕ) : ℝ) + 1 ≤ (H : ℝ) := by
        have : H - (h.val + 1) + 1 ≤ H := by omega
        exact_mod_cast this
      linarith [r.le_one h s a]
  · constructor
    · linarith [r.nonneg h s a]
    · have hH : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
      linarith [r.le_one h s a]

-- Fundamental telescoping identity for any function V : (k : ℕ) -> S -> ℝ with V H = 0
lemma telescoping_expect_general {H : ℕ} (hH : 0 < H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (π : HistPolicy H S A)
    (g : Fin H → S → A → ℝ) (V : ℕ → S → ℝ) :
    (∑ τ : Traj H S A, trajProb s₀ P π τ * ∑ h : Fin H, g h (τ h).1 (τ h).2) - V 0 s₀ =
      ∑ h : Fin H, ∑ τ : Traj H S A, trajProb s₀ P π τ *
        (g h (τ h).1 (τ h).2 +
          (if h.val + 1 < H then ∑ s' : S, P.P h (τ h).1 (τ h).2 s' * V (h.val + 1) s' else 0) -
          V h.val (τ h).1) := by
  have htel : ∀ τ : Traj H S A,
      (∑ h : Fin H, g h (τ h).1 (τ h).2) - V 0 (τ ⟨0, hH⟩).1 =
        ∑ h : Fin H,
          (g h (τ h).1 (τ h).2 +
            (if hh : h.val + 1 < H then V (h.val + 1) (τ ⟨h.val + 1, hh⟩).1 else 0) -
            V h.val (τ h).1) := by
    intro τ
    have hdiff : ∑ h : Fin H,
        ((if hh : h.val + 1 < H then V (h.val + 1) (τ ⟨h.val + 1, hh⟩).1 else 0) - V h.val (τ h).1) =
        -V 0 (τ ⟨0, hH⟩).1 := by
      let F : ℕ → ℝ := fun k => if hk : k < H then V k (τ ⟨k, hk⟩).1 else 0
      have hterm : ∀ h : Fin H,
          (if hh : h.val + 1 < H then V (h.val + 1) (τ ⟨h.val + 1, hh⟩).1 else 0) - V h.val (τ h).1 =
          F (h.val + 1) - F h.val := by
        intro h
        dsimp only [F]
        simp only [h.isLt, ↓reduceDIte]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun k => F (k + 1) - F k) H]
      rw [Finset.sum_range_sub F H]
      dsimp only [F]
      simp [hH]
    calc (∑ h : Fin H, g h (τ h).1 (τ h).2) - V 0 (τ ⟨0, hH⟩).1
        = (∑ h : Fin H, g h (τ h).1 (τ h).2) +
          ∑ h : Fin H, ((if hh : h.val + 1 < H then V (h.val + 1) (τ ⟨h.val + 1, hh⟩).1 else 0) -
            V h.val (τ h).1) := by rw [hdiff]; ring
      _ = ∑ h : Fin H, (g h (τ h).1 (τ h).2 +
            (if hh : h.val + 1 < H then V (h.val + 1) (τ ⟨h.val + 1, hh⟩).1 else 0) -
            V h.val (τ h).1) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro h _; ring
  have hV0 : ∑ τ : Traj H S A, trajProb s₀ P π τ * V 0 (τ ⟨0, hH⟩).1 = V 0 s₀ := by
    have : ∑ τ : Traj H S A, trajProb s₀ P π τ * V 0 (τ ⟨0, hH⟩).1 =
        ∑ s : S, occState s₀ P π ⟨0, hH⟩ s * V 0 s := by
      unfold occState
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ _
      rw [Finset.sum_eq_single (τ ⟨0, hH⟩).1]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [this]
    simp_rw [occState_zero hH s₀ P π]
    simp
  calc (∑ τ : Traj H S A, trajProb s₀ P π τ * ∑ h : Fin H, g h (τ h).1 (τ h).2) - V 0 s₀
      = ∑ τ : Traj H S A, trajProb s₀ P π τ * ((∑ h : Fin H, g h (τ h).1 (τ h).2) - V 0 (τ ⟨0, hH⟩).1) := by
        rw [← hV0, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro τ _; ring
    _ = ∑ τ : Traj H S A, trajProb s₀ P π τ *
          ∑ h : Fin H, (g h (τ h).1 (τ h).2 +
            (if hh : h.val + 1 < H then V (h.val + 1) (τ ⟨h.val + 1, hh⟩).1 else 0) -
            V h.val (τ h).1) := by
        apply Finset.sum_congr rfl; intro τ _; rw [htel τ]
    _ = ∑ h : Fin H, ∑ τ : Traj H S A, trajProb s₀ P π τ *
          (g h (τ h).1 (τ h).2 +
            (if hh : h.val + 1 < H then V (h.val + 1) (τ ⟨h.val + 1, hh⟩).1 else 0) -
            V h.val (τ h).1) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ h : Fin H, ∑ τ : Traj H S A, trajProb s₀ P π τ *
          (g h (τ h).1 (τ h).2 +
            (if h.val + 1 < H then ∑ s' : S, P.P h (τ h).1 (τ h).2 s' * V (h.val + 1) s' else 0) -
            V h.val (τ h).1) := by
        apply Finset.sum_congr rfl
        intro h _
        by_cases hh : h.val + 1 < H
        · simp only [hh, ↓reduceDIte, ↓reduceIte]
          have htrans := expect_step_trans s₀ P π h hh (fun _ => 1) (V (h.val + 1))
          simp only [one_mul] at htrans
          have hsplit : ∀ f1 : Traj H S A → ℝ,
              ∑ τ : Traj H S A, trajProb s₀ P π τ * (g h (τ h).1 (τ h).2 + f1 τ - V h.val (τ h).1) =
              (∑ τ, trajProb s₀ P π τ * (g h (τ h).1 (τ h).2 - V h.val (τ h).1)) +
              (∑ τ, trajProb s₀ P π τ * f1 τ) := by
            intro f1
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro τ _; ring
          rw [hsplit (fun τ => V (h.val + 1) (τ ⟨h.val + 1, hh⟩).1),
              hsplit (fun τ => ∑ s', P.P h (τ h).1 (τ h).2 s' * V (h.val + 1) s'),
              htrans]
        · simp only [hh, ↓reduceDIte, ↓reduceIte]

-- Performance Difference Lemma under shared transitions P
lemma pdl_shared_trans {H : ℕ} (hH : 0 < H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (P : TransKernel H S A) (g : Fin H → S → A → ℝ)
    (μ : MarkovPolicy H S A) (π : HistPolicy H S A) :
    (∑ τ : Traj H S A, trajProb s₀ P π τ * ∑ h : Fin H, g h (τ h).1 (τ h).2) -
        valAt P g μ 0 s₀ =
      ∑ h : Fin H, ∑ s : S, ∑ a : A,
        occSA s₀ P π h s a * (qValAt P g μ h s a - valAt P g μ h.val s) := by
  rw [telescoping_expect_general hH s₀ P π g (valAt P g μ)]
  apply Finset.sum_congr rfl
  intro h _
  exact expect_sa_eq_sum_occSA s₀ P π h (fun s a => qValAt P g μ h s a - valAt P g μ h.val s)

lemma J_markov_eq_valAt_zero {H : ℕ} (hH : 0 < H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (M : LayeredModel H S A) (π : MarkovPolicy H S A) :
    J s₀ M π.toHist = valAt M.trans M.rew.r π 0 s₀ := by
  have h := pdl_shared_trans hH s₀ M.trans M.rew.r π π.toHist
  have hzero : ∑ h : Fin H, ∑ s : S, ∑ a : A,
      occSA s₀ M.trans π.toHist h s a * (qValAt M.trans M.rew.r π h s a - valAt M.trans M.rew.r π h.val s) = 0 := by
    apply Finset.sum_eq_zero; intro h _
    apply Finset.sum_eq_zero; intro s _
    simp_rw [occSA_markov_eq, mul_assoc, ← Finset.mul_sum]
    have hsub : ∑ a : A, π.prob h s a * (qValAt M.trans M.rew.r π h s a - valAt M.trans M.rew.r π h.val s) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, π.sum_one, one_mul]
      rw [← valAt_eq M.trans M.rew.r π h s, sub_self]
    rw [hsub, mul_zero]
  rw [hzero] at h
  unfold J totalReward
  linarith

-- Bellman optimality of a Markov policy implies global optimality over ALL HistPolicy
lemma bellman_optimality_hist {H : ℕ} (hH : 0 < H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (M : LayeredModel H S A) (πstar : MarkovPolicy H S A)
    (hopt : ∀ (h : Fin H) (s : S) (a : A),
      qValAt M.trans M.rew.r πstar h s a ≤ valAt M.trans M.rew.r πstar h.val s) :
    IsOptimalMarkov s₀ M πstar := by
  intro π
  rw [J_markov_eq_valAt_zero hH s₀ M πstar]
  have hpdl := pdl_shared_trans hH s₀ M.trans M.rew.r πstar π
  have hle : ∑ h : Fin H, ∑ s : S, ∑ a : A,
      occSA s₀ M.trans π h s a *
        (qValAt M.trans M.rew.r πstar h s a - valAt M.trans M.rew.r πstar h.val s) ≤ 0 := by
    apply Finset.sum_nonpos; intro h _
    apply Finset.sum_nonpos; intro s _
    apply Finset.sum_nonpos; intro a _
    exact mul_nonpos_of_nonneg_of_nonpos (occSA_nonneg s₀ M.trans π h s a) (sub_nonpos.mpr (hopt h s a))
  unfold J totalReward
  linarith

lemma J_nonneg {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (M : LayeredModel H S A) (π : HistPolicy H S A) :
    0 ≤ J s₀ M π := by
  apply Finset.sum_nonneg
  intro τ _
  apply mul_nonneg (trajProb_nonneg s₀ M.trans π τ)
  exact Finset.sum_nonneg (fun h _ => M.rew.nonneg h (τ h).1 (τ h).2)

lemma J_le_H {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (M : LayeredModel H S A) (π : HistPolicy H S A) :
    J s₀ M π ≤ (H : ℝ) := by
  calc J s₀ M π ≤ ∑ τ : Traj H S A, trajProb s₀ M.trans π τ * (H : ℝ) := by
        apply Finset.sum_le_sum
        intro τ _
        apply mul_le_mul_of_nonneg_left _ (trajProb_nonneg s₀ M.trans π τ)
        calc totalReward M.rew τ ≤ ∑ _h : Fin H, (1 : ℝ) :=
              Finset.sum_le_sum (fun h _ => M.rew.le_one h _ _)
          _ = (H : ℝ) := by simp
    _ = (H : ℝ) := by rw [← Finset.sum_mul, sum_trajProb_eq_one, one_mul]

-- Complex multiplicative value function & multiplicative PDL (for Lemma 4.4)
def multValAt {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (z : Fin H → S → A → ℂ) (μ : MarkovPolicy H S A) :
    (k : ℕ) → S → ℂ
  | k, s =>
    if hk : k < H then
      ∑ a : A, (μ.prob ⟨k, hk⟩ s a : ℂ) * z ⟨k, hk⟩ s a *
        (if k + 1 < H then ∑ s' : S, (P.P ⟨k, hk⟩ s a s' : ℂ) * multValAt P z μ (k + 1) s' else 1)
    else 1
termination_by k => H - k

def multQValAt {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (z : Fin H → S → A → ℂ) (μ : MarkovPolicy H S A)
    (h : Fin H) (s : S) (a : A) : ℂ :=
  z h s a *
    (if h.val + 1 < H then ∑ s' : S, (P.P h s a s' : ℂ) * multValAt P z μ (h.val + 1) s' else 1)

lemma multValAt_eq {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (z : Fin H → S → A → ℂ) (μ : MarkovPolicy H S A)
    (h : Fin H) (s : S) :
    multValAt P z μ h.val s = ∑ a : A, (μ.prob h s a : ℂ) * multQValAt P z μ h s a := by
  rw [multValAt]
  simp only [h.isLt, ↓reduceDIte, multQValAt, mul_assoc]

lemma pdl_mult_shared_trans {H : ℕ} (hH : 0 < H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (z : Fin H → S → A → ℂ)
    (μ : MarkovPolicy H S A) (π : HistPolicy H S A) :
    (∑ τ : Traj H S A, (trajProb s₀ P π τ : ℂ) * ∏ h : Fin H, z h (τ h).1 (τ h).2) -
        multValAt P z μ 0 s₀ =
      ∑ h : Fin H, ∑ τ : Traj H S A, (trajProb s₀ P π τ : ℂ) *
        ((∏ t : Fin h.val, z ⟨t.val, lt_trans t.isLt h.isLt⟩
            (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).1 (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).2) *
          (multQValAt P z μ h (τ h).1 (τ h).2 - multValAt P z μ h.val (τ h).1)) := by
  let F : ℕ → Traj H S A → ℂ := fun k τ =>
    (∏ t : Fin H, if t.val < k then z t (τ t).1 (τ t).2 else 1) *
      (if hk : k < H then multValAt P z μ k (τ ⟨k, hk⟩).1 else 1)
  have hFH : ∀ τ, F H τ = ∏ h : Fin H, z h (τ h).1 (τ h).2 := by
    intro τ; dsimp only [F]; simp [Fin.is_lt]
  have hF0 : ∀ τ, F 0 τ = multValAt P z μ 0 (τ ⟨0, hH⟩).1 := by
    intro τ; dsimp only [F]; simp [hH]
  have hW0 : ∑ τ : Traj H S A, (trajProb s₀ P π τ : ℂ) * multValAt P z μ 0 (τ ⟨0, hH⟩).1 =
      multValAt P z μ 0 s₀ := by
    have hre : ∑ τ : Traj H S A, trajProb s₀ P π τ * (multValAt P z μ 0 (τ ⟨0, hH⟩).1).re =
        (multValAt P z μ 0 s₀).re := by
      have : ∑ τ : Traj H S A, trajProb s₀ P π τ * (multValAt P z μ 0 (τ ⟨0, hH⟩).1).re =
          ∑ s : S, occState s₀ P π ⟨0, hH⟩ s * (multValAt P z μ 0 s).re := by
        unfold occState; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro τ _
        rw [Finset.sum_eq_single (τ ⟨0, hH⟩).1]
        · simp
        · intro s _ hs; simp [Ne.symm hs]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [this]; simp_rw [occState_zero hH s₀ P π]; simp
    have him : ∑ τ : Traj H S A, trajProb s₀ P π τ * (multValAt P z μ 0 (τ ⟨0, hH⟩).1).im =
        (multValAt P z μ 0 s₀).im := by
      have : ∑ τ : Traj H S A, trajProb s₀ P π τ * (multValAt P z μ 0 (τ ⟨0, hH⟩).1).im =
          ∑ s : S, occState s₀ P π ⟨0, hH⟩ s * (multValAt P z μ 0 s).im := by
        unfold occState; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro τ _
        rw [Finset.sum_eq_single (τ ⟨0, hH⟩).1]
        · simp
        · intro s _ hs; simp [Ne.symm hs]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [this]; simp_rw [occState_zero hH s₀ P π]; simp
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact hre
    · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact him
  have hprod_lt : ∀ (h : Fin H) (τ : Traj H S A),
      (∏ t : Fin H, if t.val < h.val then z t (τ t).1 (τ t).2 else 1) =
        ∏ t : Fin h.val, z ⟨t.val, lt_trans t.isLt h.isLt⟩
          (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).1 (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).2 := by
    intro h τ
    rw [← Finset.prod_filter]
    refine Finset.prod_bij (fun (t : Fin H) (ht : t ∈ Finset.univ.filter (fun t : Fin H => t.val < h.val)) =>
        (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin h.val)) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_univ _
    · intro t₁ _ t₂ _ heq; dsimp only at heq; exact Fin.ext (Fin.mk.inj heq)
    · intro u _
      refine ⟨⟨u.val, lt_trans u.isLt h.isLt⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact u.isLt
    · intro t _; rfl
  have hprod_succ : ∀ (h : Fin H) (τ : Traj H S A),
      (∏ t : Fin H, if t.val < h.val + 1 then z t (τ t).1 (τ t).2 else 1) =
        (∏ t : Fin h.val, z ⟨t.val, lt_trans t.isLt h.isLt⟩
            (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).1 (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).2) *
          z h (τ h).1 (τ h).2 := by
    intro h τ
    rw [← hprod_lt h τ]
    have hsplit : ∀ t : Fin H,
        (if t.val < h.val + 1 then z t (τ t).1 (τ t).2 else 1) =
          (if t.val < h.val then z t (τ t).1 (τ t).2 else 1) *
            (if t = h then z t (τ t).1 (τ t).2 else 1) := by
      intro t
      by_cases hlt : t.val < h.val
      · have hne : t ≠ h := by intro heq; subst heq; omega
        have hlt1 : t.val < h.val + 1 := by omega
        simp [hlt, hlt1, hne]
      · by_cases heq : t = h
        · subst heq; simp
        · have hne : t.val ≠ h.val := fun hv => heq (Fin.ext hv)
          have hlt1 : ¬ t.val < h.val + 1 := by omega
          simp [hlt, hlt1, heq]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    simp
  calc (∑ τ : Traj H S A, (trajProb s₀ P π τ : ℂ) * ∏ h : Fin H, z h (τ h).1 (τ h).2) -
          multValAt P z μ 0 s₀
      = ∑ τ : Traj H S A, (trajProb s₀ P π τ : ℂ) * (F H τ - F 0 τ) := by
        rw [← hW0, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro τ _; rw [hFH, hF0]; ring
    _ = ∑ τ : Traj H S A, (trajProb s₀ P π τ : ℂ) *
          ∑ h : Fin H, (F (h.val + 1) τ - F h.val τ) := by
        apply Finset.sum_congr rfl; intro τ _
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun k => F (k + 1) τ - F k τ) H,
          Finset.sum_range_sub (fun k => F k τ) H]
    _ = ∑ h : Fin H, ∑ τ : Traj H S A, (trajProb s₀ P π τ : ℂ) * (F (h.val + 1) τ - F h.val τ) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ h : Fin H, ∑ τ : Traj H S A, (trajProb s₀ P π τ : ℂ) *
          ((∏ t : Fin h.val, z ⟨t.val, lt_trans t.isLt h.isLt⟩
              (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).1 (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).2) *
            (multQValAt P z μ h (τ h).1 (τ h).2 - multValAt P z μ h.val (τ h).1)) := by
        apply Finset.sum_congr rfl
        intro h _
        by_cases hh : h.val + 1 < H
        · let pref : (Fin (h.val + 1) → S × A) → ℂ := fun p =>
            (∏ t : Fin h.val, z ⟨t.val, lt_trans t.isLt h.isLt⟩
              (p t.castSucc).1 (p t.castSucc).2) * z h (p (Fin.last h.val)).1 (p (Fin.last h.val)).2
          have hstep := expect_step_trans_complex s₀ P π h hh pref (multValAt P z μ (h.val + 1))
          have hF1 : ∀ τ, F (h.val + 1) τ = pref (trajPrefix (h.val + 1) (le_of_lt hh) τ) *
              multValAt P z μ (h.val + 1) (τ ⟨h.val + 1, hh⟩).1 := by
            intro τ
            dsimp only [F, pref, trajPrefix]
            rw [hprod_succ h τ]
            simp [hh]
          have hF0' : ∀ τ, F h.val τ =
              (∏ t : Fin h.val, z ⟨t.val, lt_trans t.isLt h.isLt⟩
                (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).1 (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).2) *
              multValAt P z μ h.val (τ h).1 := by
            intro τ
            dsimp only [F]
            rw [hprod_lt h τ]
            simp [h.isLt]
          simp_rw [hF1, hF0', mul_sub, Finset.sum_sub_distrib]
          rw [hstep]
          congr 1
          apply Finset.sum_congr rfl
          intro τ _
          dsimp only [pref, trajPrefix, multQValAt]
          simp only [hh, ↓reduceIte, Fin.coe_castSucc, Fin.val_last, Fin.eta]
          ring
        · apply Finset.sum_congr rfl
          intro τ _
          dsimp only [F, multQValAt]
          rw [hprod_succ h τ, hprod_lt h τ]
          simp only [hh, h.isLt, ↓reduceDIte, ↓reduceIte]
          ring

end

end FrontierRL.EpisodeTotal139

-- ============================================================================
-- Stage2a_BridgeCore.lean
-- ============================================================================

namespace FrontierRL.EpisodeTotal139

open Finset
open scoped BigOperators

noncomputable section

-- Section 5: The Two-Highway Parity-Switching Bridge Construction

def bridgeHact (K : ℕ) : ℕ := 2 * K * K
def bridgeHbuf (K : ℕ) : ℕ := 2 * K + 4
def bridgeT (K : ℕ) : ℕ := bridgeHact K + bridgeHbuf K
def bridgeH (K : ℕ) : ℕ := 3 * bridgeT K

lemma bridgeT_even (K : ℕ) : bridgeT K % 2 = 0 := by
  have h : bridgeT K = 2 * (K * K + K + 2) := by
    unfold bridgeT bridgeHact bridgeHbuf; ring
  omega

lemma bridgeT_ge (K : ℕ) (hK : 4 ≤ K) : 44 ≤ bridgeT K := by
  unfold bridgeT bridgeHact bridgeHbuf; nlinarith

lemma bridgeH_pos (K : ℕ) : 0 < bridgeH K := by
  unfold bridgeH bridgeT bridgeHact bridgeHbuf; omega

lemma bridgeH_ge (K : ℕ) (hK : 4 ≤ K) : 132 ≤ bridgeH K := by
  have := bridgeT_ge K hK; unfold bridgeH; omega

def bridgeR (K : ℕ) (lam : ℝ) : ℝ := 1 / (2 * (K : ℝ) ^ 2 * lam)
def bridgeRtop (K : ℕ) (lam : ℝ) : ℝ := bridgeR K lam / (1 - (K : ℝ) * bridgeR K lam)
def bridgeRbot (K : ℕ) (lam : ℝ) : ℝ := bridgeR K lam / (1 - (K : ℝ) * bridgeR K lam + bridgeR K lam)
def bridgeGamma (K : ℕ) (lam : ℝ) : ℝ := 1 / (100 * (bridgeH K : ℝ) * lam)

lemma bridgeR_pos {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    0 < bridgeR K lam := by
  unfold bridgeR
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  positivity

lemma bridgeKR_eq {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    (K : ℝ) * bridgeR K lam = 1 / (2 * (K : ℝ) * lam) := by
  unfold bridgeR
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hlam' : lam ≠ 0 := by linarith
  field_simp

lemma bridgeKR_le_eighth {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    (K : ℝ) * bridgeR K lam ≤ 1 / 8 := by
  rw [bridgeKR_eq hK hlam]
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma bridgeR_le_32 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    bridgeR K lam ≤ 1 / 32 := by
  unfold bridgeR
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma bridge_one_sub_KR_ge {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    (7 / 8 : ℝ) ≤ 1 - (K : ℝ) * bridgeR K lam := by
  linarith [bridgeKR_le_eighth hK hlam]

lemma bridgeRtop_pos {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    0 < bridgeRtop K lam := by
  unfold bridgeRtop
  exact div_pos (bridgeR_pos hK hlam) (by linarith [bridge_one_sub_KR_ge hK hlam])

lemma bridgeRbot_pos {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    0 < bridgeRbot K lam := by
  unfold bridgeRbot
  exact div_pos (bridgeR_pos hK hlam)
    (by linarith [bridge_one_sub_KR_ge hK hlam, bridgeR_pos hK hlam])

lemma bridgeR_lt_Rbot {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    bridgeR K lam < bridgeRbot K lam := by
  unfold bridgeRbot
  have hr := bridgeR_pos hK hlam
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hdenom_pos : 0 < 1 - (K : ℝ) * bridgeR K lam + bridgeR K lam := by
    linarith [bridge_one_sub_KR_ge hK hlam]
  have hdenom_lt : 1 - (K : ℝ) * bridgeR K lam + bridgeR K lam < 1 := by nlinarith
  rw [lt_div_iff₀ hdenom_pos]
  nlinarith

lemma bridgeRbot_lt_Rtop {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    bridgeRbot K lam < bridgeRtop K lam := by
  unfold bridgeRbot bridgeRtop
  have hr := bridgeR_pos hK hlam
  have h1 : 0 < 1 - (K : ℝ) * bridgeR K lam := by linarith [bridge_one_sub_KR_ge hK hlam]
  have h2 : 0 < 1 - (K : ℝ) * bridgeR K lam + bridgeR K lam := by linarith
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith

lemma bridgeRtop_le {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    bridgeRtop K lam ≤ (8 / 7 : ℝ) * bridgeR K lam := by
  unfold bridgeRtop
  have hr := bridgeR_pos hK hlam
  have h78 := bridge_one_sub_KR_ge hK hlam
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma bridgeRtop_le_28 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    bridgeRtop K lam ≤ 1 / 28 := by
  have h1 := bridgeRtop_le hK hlam
  have h2 := bridgeR_le_32 hK hlam
  linarith

lemma bridgeGamma_pos {K : ℕ} {lam : ℝ} (hlam : 1 ≤ lam) :
    0 < bridgeGamma K lam := by
  unfold bridgeGamma
  have hH : (0 : ℝ) < bridgeH K := by exact_mod_cast bridgeH_pos K
  positivity

lemma bridgeT_mul_gamma {K : ℕ} {lam : ℝ} (hlam : 1 ≤ lam) :
    (bridgeT K : ℝ) * bridgeGamma K lam = 1 / (300 * lam) := by
  unfold bridgeGamma bridgeH
  have hT : (bridgeT K : ℝ) ≠ 0 := by
    have : 0 < bridgeT K := by unfold bridgeT bridgeHact bridgeHbuf; omega
    exact_mod_cast this.ne'
  have hlam' : lam ≠ 0 := by linarith
  push_cast
  field_simp
  ring

-- Base state space of the Bridge MDP

inductive BridgeState (K : ℕ) where
  | init
  | top
  | bot
  | walk (k : Fin (K - 1))
  | ka
  | kb
  | stuck
  | dummy
  deriving DecidableEq

def bridgeStateEquiv (K : ℕ) : BridgeState K ≃ Fin 7 ⊕ Fin (K - 1) where
  toFun
    | .init => Sum.inl 0
    | .top => Sum.inl 1
    | .bot => Sum.inl 2
    | .ka => Sum.inl 3
    | .kb => Sum.inl 4
    | .stuck => Sum.inl 5
    | .dummy => Sum.inl 6
    | .walk k => Sum.inr k
  invFun
    | Sum.inl ⟨0, _⟩ => .init
    | Sum.inl ⟨1, _⟩ => .top
    | Sum.inl ⟨2, _⟩ => .bot
    | Sum.inl ⟨3, _⟩ => .ka
    | Sum.inl ⟨4, _⟩ => .kb
    | Sum.inl ⟨5, _⟩ => .stuck
    | Sum.inl ⟨6, _⟩ => .dummy
    | Sum.inr k => .walk k
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with ⟨i, hi⟩ | k
    · interval_cases i <;> rfl
    · rfl

instance bridgeStateFintype (K : ℕ) : Fintype (BridgeState K) :=
  Fintype.ofEquiv (Fin 7 ⊕ Fin (K - 1)) (bridgeStateEquiv K).symm

lemma bridgeState_sum {K : ℕ} (f : BridgeState K → ℝ) :
    ∑ s : BridgeState K, f s =
      f .init + f .top + f .bot + f .ka + f .kb + f .stuck + f .dummy +
        ∑ k : Fin (K - 1), f (.walk k) := by
  rw [← Equiv.sum_comp (bridgeStateEquiv K).symm]
  rw [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change f .init + (f .top + (f .bot + (f .ka + (f .kb + (f .stuck + f .dummy))))) +
      ∑ k : Fin (K - 1), f (.walk k) =
    f .init + f .top + f .bot + f .ka + f .kb + f .stuck + f .dummy +
      ∑ k : Fin (K - 1), f (.walk k)
  ring

lemma fin3_sum (f : Fin 3 → ℝ) : ∑ a : Fin 3, f a = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three]

def walkCoord {K : ℕ} (k : Fin (K - 1)) : ℕ := k.val + 1

def walkLeft {K : ℕ} (st : ℕ) (k : Fin (K - 1)) : BridgeState K :=
  if hk : k.val = 0 then
    if (st + 1) % 2 = 1 then .top else .bot
  else .walk ⟨k.val - 1, by omega⟩

def walkRight {K : ℕ} (k : Fin (K - 1)) : BridgeState K :=
  if hk : k.val + 1 < K - 1 then .walk ⟨k.val + 1, hk⟩
  else .ka

def dirac {α : Type*} [DecidableEq α] (target x : α) : ℝ :=
  if x = target then 1 else 0

lemma sum_dirac {α : Type*} [Fintype α] [DecidableEq α] (target : α) :
    ∑ x : α, dirac target x = 1 := by
  unfold dirac; simp

lemma sum_dirac_mul {α : Type*} [Fintype α] [DecidableEq α] (target : α) (f : α → ℝ) :
    ∑ x : α, dirac target x * f x = f target := by
  unfold dirac; simp

lemma dirac_nonneg {α : Type*} [DecidableEq α] (target x : α) : 0 ≤ dirac target x := by
  unfold dirac; split_ifs <;> norm_num

-- Clean phase-factored transition probability
def bridgeP_phase1 (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (st : ℕ)
    (s : BridgeState K) (a : Fin 3) (s' : BridgeState K) : ℝ :=
  let T := bridgeT K
  let Hact := bridgeHact K
  let rtop := bridgeRtop K lam
  let rbot := bridgeRbot K lam
  match s with
  | .init => dirac .init s'
  | .stuck => dirac .stuck s'
  | .dummy => dirac .dummy s'
  | .ka => dirac .kb s'
  | .kb => dirac (.walk ⟨K - 2, by omega⟩) s'
  | .walk k =>
    if a = 1 then dirac (walkRight k) s' else dirac (walkLeft st k) s'
  | .top =>
    if st ≤ T + Hact then
      if st % 2 = 1 ∧ a = 1 then
        (if s' = .walk ⟨0, by omega⟩ then 2 * rtop else 0) +
        (if s' = .top then 1 - 2 * rtop else 0)
      else dirac .top s'
    else
      if st % 2 = 1 then
        (if s' = .walk ⟨0, by omega⟩ then rtop else 0) +
        (if s' = .top then 1 - rtop else 0)
      else dirac .top s'
  | .bot =>
    if st ≤ T + Hact then
      if st % 2 = 0 ∧ a = 1 then
        (if s' = .walk ⟨0, by omega⟩ then 2 * rbot else 0) +
        (if s' = .bot then 1 - 2 * rbot else 0)
      else dirac .bot s'
    else
      if st % 2 = 0 then
        (if s' = .walk ⟨0, by omega⟩ then rbot else 0) +
        (if s' = .bot then 1 - rbot else 0)
      else dirac .bot s'

def bridgeP (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (h : Fin (bridgeH K))
    (s : BridgeState K) (a : Fin 3) (s' : BridgeState K) : ℝ :=
  let st := h.val + 1
  let T := bridgeT K
  let r := bridgeR K lam
  if st = 1 then
    match s with
    | .init =>
      if a = 0 then dirac .top s'
      else if a = 1 then dirac .bot s'
      else dirac .dummy s'
    | _ => dirac s s'
  else if st < T then
    dirac s s'
  else if st = T then
    match s with
    | .top =>
      match s' with
      | .top => 1 - (K : ℝ) * r
      | .walk _ => r
      | .ka => r / 2
      | .kb => r / 2
      | _ => 0
    | .bot =>
      match s' with
      | .bot => 1 - (K : ℝ) * r
      | .walk _ => r
      | .ka => r / 2
      | .kb => r / 2
      | _ => 0
    | _ => dirac s s'
  else if st < 2 * T then
    bridgeP_phase1 K hK lam st s a s'
  else if st = 2 * T then
    match s with
    | .init => dirac .init s'
    | .top => dirac .top s'
    | .bot => dirac .bot s'
    | .dummy => dirac .dummy s'
    | _ => dirac .stuck s'
  else
    dirac s s'

-- Clean phase evaluation lemmas for bridgeP
lemma bridgeP_stage1 {K : ℕ} (hK : 4 ≤ K) (lam : ℝ) (h : Fin (bridgeH K)) (hh : h.val + 1 = 1)
    (s : BridgeState K) (a : Fin 3) (s' : BridgeState K) :
    bridgeP K hK lam h s a s' =
      match s with
      | .init => if a = 0 then dirac .top s' else if a = 1 then dirac .bot s' else dirac .dummy s'
      | _ => dirac s s' := by
  unfold bridgeP; dsimp only; rw [if_pos hh]

lemma bridgeP_phase0 {K : ℕ} (hK : 4 ≤ K) (lam : ℝ) (h : Fin (bridgeH K))
    (hh1 : 2 ≤ h.val + 1) (hh2 : h.val + 1 < bridgeT K)
    (s : BridgeState K) (a : Fin 3) (s' : BridgeState K) :
    bridgeP K hK lam h s a s' = dirac s s' := by
  unfold bridgeP; dsimp only
  rw [if_neg (by omega), if_pos hh2]

lemma bridgeP_stageT {K : ℕ} (hK : 4 ≤ K) (lam : ℝ) (h : Fin (bridgeH K)) (hh : h.val + 1 = bridgeT K)
    (s : BridgeState K) (a : Fin 3) (s' : BridgeState K) :
    bridgeP K hK lam h s a s' =
      match s with
      | .top =>
        match s' with
        | .top => 1 - (K : ℝ) * bridgeR K lam
        | .walk _ => bridgeR K lam
        | .ka => bridgeR K lam / 2
        | .kb => bridgeR K lam / 2
        | _ => 0
      | .bot =>
        match s' with
        | .bot => 1 - (K : ℝ) * bridgeR K lam
        | .walk _ => bridgeR K lam
        | .ka => bridgeR K lam / 2
        | .kb => bridgeR K lam / 2
        | _ => 0
      | _ => dirac s s' := by
  have hT := bridgeT_ge K hK
  unfold bridgeP; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos hh]

lemma bridgeP_phase1_eq {K : ℕ} (hK : 4 ≤ K) (lam : ℝ) (h : Fin (bridgeH K))
    (hh1 : bridgeT K + 1 ≤ h.val + 1) (hh2 : h.val + 1 < 2 * bridgeT K)
    (s : BridgeState K) (a : Fin 3) (s' : BridgeState K) :
    bridgeP K hK lam h s a s' = bridgeP_phase1 K hK lam (h.val + 1) s a s' := by
  have hT := bridgeT_ge K hK
  unfold bridgeP; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hh2]

lemma bridgeP_stage2T {K : ℕ} (hK : 4 ≤ K) (lam : ℝ) (h : Fin (bridgeH K))
    (hh : h.val + 1 = 2 * bridgeT K) (s : BridgeState K) (a : Fin 3) (s' : BridgeState K) :
    bridgeP K hK lam h s a s' =
      match s with
      | .init => dirac .init s'
      | .top => dirac .top s'
      | .bot => dirac .bot s'
      | .dummy => dirac .dummy s'
      | _ => dirac .stuck s' := by
  have hT := bridgeT_ge K hK
  unfold bridgeP; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hh]

lemma bridgeP_phase2 {K : ℕ} (hK : 4 ≤ K) (lam : ℝ) (h : Fin (bridgeH K))
    (hh : 2 * bridgeT K + 1 ≤ h.val + 1) (s : BridgeState K) (a : Fin 3) (s' : BridgeState K) :
    bridgeP K hK lam h s a s' = dirac s s' := by
  have hT := bridgeT_ge K hK
  unfold bridgeP; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

def bridgeTrans (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam) :
    TransKernel (bridgeH K) (BridgeState K) (Fin 3) where
  P := bridgeP K hK lam
  nonneg h s a s' := by
    have hr := bridgeR_pos hK hlam
    have h78 := bridge_one_sub_KR_ge hK hlam
    have hrt0 := bridgeRtop_pos hK hlam
    have hrt1 := bridgeRtop_le_28 hK hlam
    have hrb0 := bridgeRbot_pos hK hlam
    have hrb1 := bridgeRbot_lt_Rtop hK hlam
    by_cases h1 : h.val + 1 = 1
    · rw [bridgeP_stage1 hK lam h h1]
      cases s with
      | init =>
        by_cases ha0 : a = 0
        · rw [if_pos ha0]; exact dirac_nonneg _ _
        · rw [if_neg ha0]
          by_cases ha1 : a = 1
          · rw [if_pos ha1]; exact dirac_nonneg _ _
          · rw [if_neg ha1]; exact dirac_nonneg _ _
      | _ => exact dirac_nonneg _ _
    · by_cases hltT : h.val + 1 < bridgeT K
      · rw [bridgeP_phase0 hK lam h (by omega) hltT]; exact dirac_nonneg _ _
      · by_cases heqT : h.val + 1 = bridgeT K
        · rw [bridgeP_stageT hK lam h heqT]
          cases s with
          | top => cases s' <;> linarith
          | bot => cases s' <;> linarith
          | _ => exact dirac_nonneg _ _
        · by_cases hlt2T : h.val + 1 < 2 * bridgeT K
          · rw [bridgeP_phase1_eq hK lam h (by omega) hlt2T]
            unfold bridgeP_phase1; dsimp only
            cases s with
            | init | stuck | dummy | ka | kb => exact dirac_nonneg _ _
            | walk k =>
              dsimp only
              by_cases ha1 : a = 1
              · rw [if_pos ha1]; exact dirac_nonneg _ _
              · rw [if_neg ha1]; exact dirac_nonneg _ _
            | top =>
              dsimp only
              by_cases hact : h.val + 1 ≤ bridgeT K + bridgeHact K
              · rw [if_pos hact]
                by_cases hpa : (h.val + 1) % 2 = 1 ∧ a = 1
                · rw [if_pos hpa]
                  have h_a : 0 ≤ if s' = .walk ⟨0, by omega⟩ then 2 * bridgeRtop K lam else 0 := by
                    split_ifs <;> linarith
                  have h_b : 0 ≤ if s' = .top then 1 - 2 * bridgeRtop K lam else 0 := by
                    split_ifs <;> linarith
                  linarith
                · rw [if_neg hpa]; exact dirac_nonneg _ _
              · rw [if_neg hact]
                by_cases hp : (h.val + 1) % 2 = 1
                · rw [if_pos hp]
                  have h_a : 0 ≤ if s' = .walk ⟨0, by omega⟩ then bridgeRtop K lam else 0 := by
                    split_ifs <;> linarith
                  have h_b : 0 ≤ if s' = .top then 1 - bridgeRtop K lam else 0 := by
                    split_ifs <;> linarith
                  linarith
                · rw [if_neg hp]; exact dirac_nonneg _ _
            | bot =>
              dsimp only
              by_cases hact : h.val + 1 ≤ bridgeT K + bridgeHact K
              · rw [if_pos hact]
                by_cases hpa : (h.val + 1) % 2 = 0 ∧ a = 1
                · rw [if_pos hpa]
                  have h_a : 0 ≤ if s' = .walk ⟨0, by omega⟩ then 2 * bridgeRbot K lam else 0 := by
                    split_ifs <;> linarith
                  have h_b : 0 ≤ if s' = .bot then 1 - 2 * bridgeRbot K lam else 0 := by
                    split_ifs <;> linarith
                  linarith
                · rw [if_neg hpa]; exact dirac_nonneg _ _
              · rw [if_neg hact]
                by_cases hp : (h.val + 1) % 2 = 0
                · rw [if_pos hp]
                  have h_a : 0 ≤ if s' = .walk ⟨0, by omega⟩ then bridgeRbot K lam else 0 := by
                    split_ifs <;> linarith
                  have h_b : 0 ≤ if s' = .bot then 1 - bridgeRbot K lam else 0 := by
                    split_ifs <;> linarith
                  linarith
                · rw [if_neg hp]; exact dirac_nonneg _ _
          · by_cases heq2T : h.val + 1 = 2 * bridgeT K
            · rw [bridgeP_stage2T hK lam h heq2T]; cases s <;> exact dirac_nonneg _ _
            · rw [bridgeP_phase2 hK lam h (by omega)]; exact dirac_nonneg _ _
  sum_one h s a := by
    by_cases h1 : h.val + 1 = 1
    · simp_rw [bridgeP_stage1 hK lam h h1]
      cases s with
      | init =>
        by_cases ha0 : a = 0
        · simp_rw [if_pos ha0]; exact sum_dirac _
        · simp_rw [if_neg ha0]
          by_cases ha1 : a = 1
          · simp_rw [if_pos ha1]; exact sum_dirac _
          · simp_rw [if_neg ha1]; exact sum_dirac _
      | _ => exact sum_dirac _
    · by_cases hltT : h.val + 1 < bridgeT K
      · simp_rw [bridgeP_phase0 hK lam h (by omega) hltT]; exact sum_dirac _
      · by_cases heqT : h.val + 1 = bridgeT K
        · simp_rw [bridgeP_stageT hK lam h heqT]
          have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ K)]; simp
          cases s with
          | top =>
            rw [bridgeState_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK1]
            ring
          | bot =>
            rw [bridgeState_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK1]
            ring
          | _ => exact sum_dirac _
        · by_cases hlt2T : h.val + 1 < 2 * bridgeT K
          · simp_rw [bridgeP_phase1_eq hK lam h (by omega) hlt2T]
            unfold bridgeP_phase1; dsimp only
            cases s with
            | init | stuck | dummy | ka | kb => exact sum_dirac _
            | walk k =>
              by_cases ha1 : a = 1
              · simp_rw [if_pos ha1]; exact sum_dirac _
              · simp_rw [if_neg ha1]; exact sum_dirac _
            | top =>
              by_cases hact : h.val + 1 ≤ bridgeT K + bridgeHact K
              · simp_rw [if_pos hact]
                by_cases hpa : (h.val + 1) % 2 = 1 ∧ a = 1
                · simp_rw [if_pos hpa]
                  rw [Finset.sum_add_distrib]
                  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
                · simp_rw [if_neg hpa]; exact sum_dirac _
              · simp_rw [if_neg hact]
                by_cases hp : (h.val + 1) % 2 = 1
                · simp_rw [if_pos hp]
                  rw [Finset.sum_add_distrib]
                  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
                · simp_rw [if_neg hp]; exact sum_dirac _
            | bot =>
              by_cases hact : h.val + 1 ≤ bridgeT K + bridgeHact K
              · simp_rw [if_pos hact]
                by_cases hpa : (h.val + 1) % 2 = 0 ∧ a = 1
                · simp_rw [if_pos hpa]
                  rw [Finset.sum_add_distrib]
                  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
                · simp_rw [if_neg hpa]; exact sum_dirac _
              · simp_rw [if_neg hact]
                by_cases hp : (h.val + 1) % 2 = 0
                · simp_rw [if_pos hp]
                  rw [Finset.sum_add_distrib]
                  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
                · simp_rw [if_neg hp]; exact sum_dirac _
          · by_cases heq2T : h.val + 1 = 2 * bridgeT K
            · simp_rw [bridgeP_stage2T hK lam h heq2T]; cases s <;> exact sum_dirac _
            · simp_rw [bridgeP_phase2 hK lam h (by omega)]; exact sum_dirac _

-- Reward models M1 and M2

def bridgeRew1 (K : ℕ) (lam : ℝ) (hlam : 1 ≤ lam) :
    RewardFn (bridgeH K) (BridgeState K) (Fin 3) where
  r h s _ :=
    let st := h.val + 1
    let T := bridgeT K
    if st = 1 ∨ st = 3 * T then 0
    else if st ≤ T then
      if s = .top then 1 else 0
    else if st ≤ 2 * T then
      if s = .top ∨ s = .bot then bridgeGamma K lam else 0
    else
      if s = .bot then 1 else 0
  nonneg h s _ := by
    have hg := bridgeGamma_pos (K := K) hlam
    dsimp only; split_ifs <;> linarith
  le_one h s _ := by
    have hg : bridgeGamma K lam ≤ 1 := by
      unfold bridgeGamma
      have hH : (1 : ℝ) ≤ bridgeH K := by exact_mod_cast bridgeH_pos K
      rw [div_le_one (by positivity)]; nlinarith
    dsimp only; split_ifs <;> linarith

def bridgeRew2 (K : ℕ) (lam : ℝ) (hlam : 1 ≤ lam) :
    RewardFn (bridgeH K) (BridgeState K) (Fin 3) where
  r h s _ :=
    let st := h.val + 1
    let T := bridgeT K
    if st = 1 ∨ st = 3 * T then 0
    else if st ≤ T then
      if s = .bot then 1 else 0
    else if st ≤ 2 * T then
      if s = .top ∨ s = .bot then bridgeGamma K lam else 0
    else
      if s = .top then 1 else 0
  nonneg h s _ := by
    have hg := bridgeGamma_pos (K := K) hlam
    dsimp only; split_ifs <;> linarith
  le_one h s _ := by
    have hg : bridgeGamma K lam ≤ 1 := by
      unfold bridgeGamma
      have hH : (1 : ℝ) ≤ bridgeH K := by exact_mod_cast bridgeH_pos K
      rw [div_le_one (by positivity)]; nlinarith
    dsimp only; split_ifs <;> linarith

def bridgeModel1 (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam) :
    LayeredModel (bridgeH K) (BridgeState K) (Fin 3) :=
  ⟨bridgeTrans K hK lam hlam, bridgeRew1 K lam hlam⟩

def bridgeModel2 (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam) :
    LayeredModel (bridgeH K) (BridgeState K) (Fin 3) :=
  ⟨bridgeTrans K hK lam hlam, bridgeRew2 K lam hlam⟩

-- Behavior policy μ

def bridgeMu (K : ℕ) (Cscale : ℝ) (hC : 1 ≤ Cscale) :
    MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3) where
  prob h _ a :=
    if h.val = 0 then
      if a = 0 then 1 / (2 * Cscale)
      else if a = 1 then 1 / (2 * Cscale)
      else 1 - 1 / Cscale
    else
      if a = 0 then 1 / 2
      else if a = 1 then 1 / 2
      else 0
  nonneg h _ a := by
    have hCpos : 0 < Cscale := by linarith
    have hinv : 1 / Cscale ≤ 1 := by rw [div_le_one hCpos]; exact hC
    split_ifs <;> first | positivity | linarith
  sum_one h _ := by
    rw [fin3_sum]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    by_cases h0 : h.val = 0
    · simp only [h0, ↓reduceIte, h10, h20, h21]
      have : Cscale ≠ 0 := by linarith
      field_simp; ring
    · simp only [h0, ↓reduceIte, h10, h20, h21]
      norm_num

-- Clean action-distribution helpers for optimal policies
def detAct (target a : Fin 3) : ℝ := if a = target then 1 else 0
def half01 (a : Fin 3) : ℝ := if a = 0 ∨ a = 1 then 1 / 2 else 0

lemma detAct_nonneg (t a : Fin 3) : 0 ≤ detAct t a := by
  unfold detAct; split_ifs <;> norm_num

lemma detAct_sum (t : Fin 3) : ∑ a : Fin 3, detAct t a = 1 := by
  unfold detAct; simp

lemma half01_nonneg (a : Fin 3) : 0 ≤ half01 a := by
  unfold half01; split_ifs <;> norm_num

lemma half01_sum : ∑ a : Fin 3, half01 a = 1 := by
  rw [fin3_sum]; unfold half01
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [true_or, or_true, ↓reduceIte, h20, h21, or_self]
  norm_num

-- Optimal Markov policies π₁* and π₂* (using detAct / half01 so nonneg & sum_one are instant!)

def bridgePi1Prob (K : ℕ) (h : Fin (bridgeH K)) (s : BridgeState K) : Fin 3 → ℝ :=
  let st := h.val + 1
  let T := bridgeT K
  let Hact := bridgeHact K
  if st = 1 then detAct 0
  else if T + 1 ≤ st ∧ st ≤ 2 * T - 1 then
    match s with
    | .top => if st ≤ T + Hact ∧ st % 2 = 1 then detAct 1 else half01
    | .bot => if st ≤ T + Hact ∧ st % 2 = 0 then detAct 0 else half01
    | .walk k =>
      let kc := walkCoord k
      if (st + kc) % 2 = 0 ∧ st + kc ≤ 2 * T then detAct 0
      else if (st + kc) % 2 = 1 ∧ st + (2 * K - kc + 1) ≤ 2 * T then detAct 1
      else if (st + kc) % 2 = 1 ∧ st + kc ≤ 2 * T then detAct 0
      else half01
    | _ => half01
  else half01

def bridgePi1 (K : ℕ) : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3) where
  prob := bridgePi1Prob K
  nonneg h s a := by
    unfold bridgePi1Prob; dsimp only
    by_cases h1 : h.val + 1 = 1
    · rw [if_pos h1]; exact detAct_nonneg _ _
    · rw [if_neg h1]
      by_cases hp : bridgeT K + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 2 * bridgeT K - 1
      · rw [if_pos hp]
        cases s with
        | top =>
          dsimp only
          by_cases c : h.val + 1 ≤ bridgeT K + bridgeHact K ∧ (h.val + 1) % 2 = 1
          · rw [if_pos c]; exact detAct_nonneg _ _
          · rw [if_neg c]; exact half01_nonneg _
        | bot =>
          dsimp only
          by_cases c : h.val + 1 ≤ bridgeT K + bridgeHact K ∧ (h.val + 1) % 2 = 0
          · rw [if_pos c]; exact detAct_nonneg _ _
          · rw [if_neg c]; exact half01_nonneg _
        | walk k =>
          dsimp only
          by_cases c1 : (h.val + 1 + walkCoord k) % 2 = 0 ∧ h.val + 1 + walkCoord k ≤ 2 * bridgeT K
          · rw [if_pos c1]; exact detAct_nonneg _ _
          · rw [if_neg c1]
            by_cases c2 : (h.val + 1 + walkCoord k) % 2 = 1 ∧ h.val + 1 + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K
            · rw [if_pos c2]; exact detAct_nonneg _ _
            · rw [if_neg c2]
              by_cases c3 : (h.val + 1 + walkCoord k) % 2 = 1 ∧ h.val + 1 + walkCoord k ≤ 2 * bridgeT K
              · rw [if_pos c3]; exact detAct_nonneg _ _
              · rw [if_neg c3]; exact half01_nonneg _
        | _ => exact half01_nonneg _
      · rw [if_neg hp]; exact half01_nonneg _
  sum_one h s := by
    unfold bridgePi1Prob; dsimp only
    by_cases h1 : h.val + 1 = 1
    · rw [if_pos h1]; exact detAct_sum _
    · rw [if_neg h1]
      by_cases hp : bridgeT K + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 2 * bridgeT K - 1
      · rw [if_pos hp]
        cases s with
        | top =>
          dsimp only
          by_cases c : h.val + 1 ≤ bridgeT K + bridgeHact K ∧ (h.val + 1) % 2 = 1
          · rw [if_pos c]; exact detAct_sum _
          · rw [if_neg c]; exact half01_sum
        | bot =>
          dsimp only
          by_cases c : h.val + 1 ≤ bridgeT K + bridgeHact K ∧ (h.val + 1) % 2 = 0
          · rw [if_pos c]; exact detAct_sum _
          · rw [if_neg c]; exact half01_sum
        | walk k =>
          dsimp only
          by_cases c1 : (h.val + 1 + walkCoord k) % 2 = 0 ∧ h.val + 1 + walkCoord k ≤ 2 * bridgeT K
          · rw [if_pos c1]; exact detAct_sum _
          · rw [if_neg c1]
            by_cases c2 : (h.val + 1 + walkCoord k) % 2 = 1 ∧ h.val + 1 + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K
            · rw [if_pos c2]; exact detAct_sum _
            · rw [if_neg c2]
              by_cases c3 : (h.val + 1 + walkCoord k) % 2 = 1 ∧ h.val + 1 + walkCoord k ≤ 2 * bridgeT K
              · rw [if_pos c3]; exact detAct_sum _
              · rw [if_neg c3]; exact half01_sum
        | _ => exact half01_sum
      · rw [if_neg hp]; exact half01_sum

def bridgePi2Prob (K : ℕ) (h : Fin (bridgeH K)) (s : BridgeState K) : Fin 3 → ℝ :=
  let st := h.val + 1
  let T := bridgeT K
  let Hact := bridgeHact K
  if st = 1 then detAct 1
  else if T + 1 ≤ st ∧ st ≤ 2 * T - 1 then
    match s with
    | .bot => if st ≤ T + Hact ∧ st % 2 = 0 then detAct 1 else half01
    | .top => if st ≤ T + Hact ∧ st % 2 = 1 then detAct 0 else half01
    | .walk k =>
      let kc := walkCoord k
      if (st + kc) % 2 = 1 ∧ st + kc ≤ 2 * T - 1 then detAct 0
      else if (st + kc) % 2 = 0 ∧ st + (2 * K - kc + 1) ≤ 2 * T - 1 then detAct 1
      else if (st + kc) % 2 = 0 ∧ st + kc ≤ 2 * T then detAct 0
      else half01
    | _ => half01
  else half01

def bridgePi2 (K : ℕ) : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3) where
  prob := bridgePi2Prob K
  nonneg h s a := by
    unfold bridgePi2Prob; dsimp only
    by_cases h1 : h.val + 1 = 1
    · rw [if_pos h1]; exact detAct_nonneg _ _
    · rw [if_neg h1]
      by_cases hp : bridgeT K + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 2 * bridgeT K - 1
      · rw [if_pos hp]
        cases s with
        | bot =>
          dsimp only
          by_cases c : h.val + 1 ≤ bridgeT K + bridgeHact K ∧ (h.val + 1) % 2 = 0
          · rw [if_pos c]; exact detAct_nonneg _ _
          · rw [if_neg c]; exact half01_nonneg _
        | top =>
          dsimp only
          by_cases c : h.val + 1 ≤ bridgeT K + bridgeHact K ∧ (h.val + 1) % 2 = 1
          · rw [if_pos c]; exact detAct_nonneg _ _
          · rw [if_neg c]; exact half01_nonneg _
        | walk k =>
          dsimp only
          by_cases c1 : (h.val + 1 + walkCoord k) % 2 = 1 ∧ h.val + 1 + walkCoord k ≤ 2 * bridgeT K - 1
          · rw [if_pos c1]; exact detAct_nonneg _ _
          · rw [if_neg c1]
            by_cases c2 : (h.val + 1 + walkCoord k) % 2 = 0 ∧ h.val + 1 + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K - 1
            · rw [if_pos c2]; exact detAct_nonneg _ _
            · rw [if_neg c2]
              by_cases c3 : (h.val + 1 + walkCoord k) % 2 = 0 ∧ h.val + 1 + walkCoord k ≤ 2 * bridgeT K
              · rw [if_pos c3]; exact detAct_nonneg _ _
              · rw [if_neg c3]; exact half01_nonneg _
        | _ => exact half01_nonneg _
      · rw [if_neg hp]; exact half01_nonneg _
  sum_one h s := by
    unfold bridgePi2Prob; dsimp only
    by_cases h1 : h.val + 1 = 1
    · rw [if_pos h1]; exact detAct_sum _
    · rw [if_neg h1]
      by_cases hp : bridgeT K + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 2 * bridgeT K - 1
      · rw [if_pos hp]
        cases s with
        | bot =>
          dsimp only
          by_cases c : h.val + 1 ≤ bridgeT K + bridgeHact K ∧ (h.val + 1) % 2 = 0
          · rw [if_pos c]; exact detAct_sum _
          · rw [if_neg c]; exact half01_sum
        | top =>
          dsimp only
          by_cases c : h.val + 1 ≤ bridgeT K + bridgeHact K ∧ (h.val + 1) % 2 = 1
          · rw [if_pos c]; exact detAct_sum _
          · rw [if_neg c]; exact half01_sum
        | walk k =>
          dsimp only
          by_cases c1 : (h.val + 1 + walkCoord k) % 2 = 1 ∧ h.val + 1 + walkCoord k ≤ 2 * bridgeT K - 1
          · rw [if_pos c1]; exact detAct_sum _
          · rw [if_neg c1]
            by_cases c2 : (h.val + 1 + walkCoord k) % 2 = 0 ∧ h.val + 1 + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K - 1
            · rw [if_pos c2]; exact detAct_sum _
            · rw [if_neg c2]
              by_cases c3 : (h.val + 1 + walkCoord k) % 2 = 0 ∧ h.val + 1 + walkCoord k ≤ 2 * bridgeT K
              · rw [if_pos c3]; exact detAct_sum _
              · rw [if_neg c3]; exact half01_sum
        | _ => exact half01_sum
      · rw [if_neg hp]; exact half01_sum

-- Effective transition probability under μ at any stage st >= 2 (i.e. h.val >= 1)
lemma bridgeMu_step_sum {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {Cscale : ℝ} (hC : 1 ≤ Cscale) (h : Fin (bridgeH K)) (hpos : 0 < h.val)
    (s s' : BridgeState K) :
    ∑ a : Fin 3, (bridgeMu K Cscale hC).prob h s a *
      (bridgeTrans K hK lam hlam).P h s a s' =
    (1 / 2 : ℝ) * bridgeP K hK lam h s 0 s' + (1 / 2 : ℝ) * bridgeP K hK lam h s 1 s' := by
  rw [fin3_sum]
  dsimp only [bridgeMu, bridgeTrans]
  have hne : h.val ≠ 0 := by omega
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [hne, ↓reduceIte, h10, h20, h21, zero_mul, add_zero]

-- Exact closed-form state occupancy formula for μ across all stages 1 .. 3T
def bridgeMuTargetOcc (K : ℕ) (lam Cscale : ℝ) (st : ℕ) (s : BridgeState K) : ℝ :=
  let T := bridgeT K
  let r := bridgeR K lam
  let α := 1 / Cscale
  if st = 1 then
    if s = .init then 1 else 0
  else if st ≤ T then
    match s with
    | .top => α / 2
    | .bot => α / 2
    | .dummy => 1 - α
    | _ => 0
  else if st ≤ 2 * T then
    match s with
    | .top => if st % 2 = 1 then α * (1 - (K : ℝ) * r) / 2 else α * (1 - (K : ℝ) * r - r) / 2
    | .bot => if st % 2 = 1 then α * (1 - (K : ℝ) * r) / 2 else α * (1 - (K : ℝ) * r + r) / 2
    | .walk _ => α * r
    | .ka => α * r / 2
    | .kb => α * r / 2
    | .dummy => 1 - α
    | _ => 0
  else
    match s with
    | .top => α * (1 - (K : ℝ) * r - r) / 2
    | .bot => α * (1 - (K : ℝ) * r + r) / 2
    | .stuck => α * (K : ℝ) * r
    | .dummy => 1 - α
    | _ => 0

lemma bridgeMuTargetOcc_phase0 {K : ℕ} (lam Cscale : ℝ) {st : ℕ}
    (h1 : 2 ≤ st) (h2 : st ≤ bridgeT K) (s : BridgeState K) :
    bridgeMuTargetOcc K lam Cscale st s =
      match s with
      | .top => (1 / Cscale) / 2
      | .bot => (1 / Cscale) / 2
      | .dummy => 1 - 1 / Cscale
      | _ => 0 := by
  unfold bridgeMuTargetOcc; dsimp only; rw [if_neg (by omega), if_pos h2]

lemma bridgeMuTargetOcc_phase1 {K : ℕ} (lam Cscale : ℝ) {st : ℕ}
    (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K) (s : BridgeState K) :
    bridgeMuTargetOcc K lam Cscale st s =
      match s with
      | .top => if st % 2 = 1 then (1 / Cscale) * (1 - (K : ℝ) * bridgeR K lam) / 2
                else (1 / Cscale) * (1 - (K : ℝ) * bridgeR K lam - bridgeR K lam) / 2
      | .bot => if st % 2 = 1 then (1 / Cscale) * (1 - (K : ℝ) * bridgeR K lam) / 2
                else (1 / Cscale) * (1 - (K : ℝ) * bridgeR K lam + bridgeR K lam) / 2
      | .walk _ => (1 / Cscale) * bridgeR K lam
      | .ka => (1 / Cscale) * bridgeR K lam / 2
      | .kb => (1 / Cscale) * bridgeR K lam / 2
      | .dummy => 1 - 1 / Cscale
      | _ => 0 := by
  have hT0 : 1 ≤ bridgeT K := by unfold bridgeT bridgeHact bridgeHbuf; omega
  unfold bridgeMuTargetOcc; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos h2]

lemma bridgeMuTargetOcc_phase2 {K : ℕ} (lam Cscale : ℝ) {st : ℕ}
    (h1 : 2 * bridgeT K + 1 ≤ st) (s : BridgeState K) :
    bridgeMuTargetOcc K lam Cscale st s =
      match s with
      | .top => (1 / Cscale) * (1 - (K : ℝ) * bridgeR K lam - bridgeR K lam) / 2
      | .bot => (1 / Cscale) * (1 - (K : ℝ) * bridgeR K lam + bridgeR K lam) / 2
      | .stuck => (1 / Cscale) * (K : ℝ) * bridgeR K lam
      | .dummy => 1 - 1 / Cscale
      | _ => 0 := by
  have hT0 : 1 ≤ bridgeT K := by unfold bridgeT bridgeHact bridgeHbuf; omega
  unfold bridgeMuTargetOcc; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

-- Lemma 2.1: Exact 2-Periodic Stationary Occupancy of μ across ALL stages
lemma lemma2_1_mu_stationarity {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {Cscale : ℝ} (hC : 1 ≤ Cscale) :
    ∀ (h : Fin (bridgeH K)) (s : BridgeState K),
      occState .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist h s =
        bridgeMuTargetOcc K lam Cscale (h.val + 1) s := by
  intro ⟨idx, hidx⟩
  induction idx with
  | zero =>
    intro s
    rw [occState_zero (bridgeH_pos K)]
    unfold bridgeMuTargetOcc
    simp
  | succ m ih =>
    intro s'
    have hm : m < bridgeH K := by omega
    rw [occState_succ_markov .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC) ⟨m, hm⟩ hidx s']
    simp_rw [ih hm]
    have hTge := bridgeT_ge K hK
    have hTeven := bridgeT_even K
    have hCne : Cscale ≠ 0 := by linarith
    have hdenom_top : 1 - (K : ℝ) * bridgeR K lam ≠ 0 := by
      linarith [bridge_one_sub_KR_ge hK hlam]
    have hdenom_bot : 1 - (K : ℝ) * bridgeR K lam + bridgeR K lam ≠ 0 := by
      linarith [bridge_one_sub_KR_ge hK hlam, bridgeR_pos hK hlam]
    by_cases h1 : m = 0
    · subst h1
      rw [bridgeState_sum]
      simp only [bridgeMuTargetOcc, zero_add, ↓reduceIte]
      rw [fin3_sum]
      have hT2 : 2 ≤ bridgeT K := by omega
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      dsimp only [bridgeMu, bridgeTrans]
      simp_rw [bridgeP_stage1 hK lam ⟨0, hm⟩ rfl]
      simp only [↓reduceIte, h10, h20, h21, hT2]
      cases s' <;> simp [dirac, div_eq_mul_inv]
    · have hm_pos : 0 < m := by omega
      simp_rw [bridgeMu_step_sum hK hlam hC ⟨m, hm⟩ hm_pos]
      by_cases hltT : m + 1 < bridgeT K
      · simp_rw [bridgeP_phase0 hK lam ⟨m, hm⟩ (by dsimp; omega) (by dsimp; omega),
                 bridgeMuTargetOcc_phase0 (K := K) lam Cscale (st := m + 1) (by omega) (by omega),
                 bridgeMuTargetOcc_phase0 (K := K) lam Cscale (st := m + 2) (by omega) (by omega)]
        rw [bridgeState_sum]
        cases s' <;> simp [dirac] <;> ring
      · by_cases heqT : m + 1 = bridgeT K
        · simp_rw [bridgeP_stageT hK lam ⟨m, hm⟩ (by dsimp; omega),
                   bridgeMuTargetOcc_phase0 (K := K) lam Cscale (st := m + 1) (by omega) (by omega),
                   bridgeMuTargetOcc_phase1 (K := K) lam Cscale (st := m + 2) (by omega) (by omega)]
          have hodd' : (m + 2) % 2 = 1 := by omega
          rw [bridgeState_sum]
          cases s' <;> simp [dirac, hodd'] <;> ring
        · by_cases hlt2T : m + 1 < 2 * bridgeT K
          · simp_rw [bridgeP_phase1_eq hK lam ⟨m, hm⟩ (by dsimp; omega) (by dsimp; omega),
                     bridgeMuTargetOcc_phase1 (K := K) lam Cscale (st := m + 1) (by omega) (by omega),
                     bridgeMuTargetOcc_phase1 (K := K) lam Cscale (st := m + 2) (by omega) (by omega)]
            have hP_top : (1 / 2 : ℝ) * bridgeP_phase1 K hK lam (m + 1) .top 0 s' +
                (1 / 2 : ℝ) * bridgeP_phase1 K hK lam (m + 1) .top 1 s' =
                if (m + 1) % 2 = 1 then
                  (if s' = .walk ⟨0, by omega⟩ then bridgeRtop K lam else 0) +
                  (if s' = .top then 1 - bridgeRtop K lam else 0)
                else dirac .top s' := by
              unfold bridgeP_phase1; dsimp only
              by_cases hact : m + 1 ≤ bridgeT K + bridgeHact K
              · by_cases hpar : (m + 1) % 2 = 1
                · simp only [hact, hpar, ↓reduceIte, Fin.isValue, Fin.reduceEq,
                    and_false, and_true, dirac]
                  split_ifs <;> ring
                · simp only [hact, hpar, ↓reduceIte, false_and]; ring
              · by_cases hpar : (m + 1) % 2 = 1
                · simp only [hact, hpar, ↓reduceIte]; ring
                · simp only [hact, hpar, ↓reduceIte]; ring
            have hP_bot : (1 / 2 : ℝ) * bridgeP_phase1 K hK lam (m + 1) .bot 0 s' +
                (1 / 2 : ℝ) * bridgeP_phase1 K hK lam (m + 1) .bot 1 s' =
                if (m + 1) % 2 = 0 then
                  (if s' = .walk ⟨0, by omega⟩ then bridgeRbot K lam else 0) +
                  (if s' = .bot then 1 - bridgeRbot K lam else 0)
                else dirac .bot s' := by
              unfold bridgeP_phase1; dsimp only
              by_cases hact : m + 1 ≤ bridgeT K + bridgeHact K
              · by_cases hpar : (m + 1) % 2 = 0
                · simp only [hact, hpar, ↓reduceIte, Fin.isValue, Fin.reduceEq,
                    and_false, and_true, dirac]
                  split_ifs <;> ring
                · simp only [hact, hpar, ↓reduceIte, false_and]; ring
              · by_cases hpar : (m + 1) % 2 = 0
                · simp only [hact, hpar, ↓reduceIte]; ring
                · simp only [hact, hpar, ↓reduceIte]; ring
            have hP_walk : ∀ k : Fin (K - 1),
                (1 / 2 : ℝ) * bridgeP_phase1 K hK lam (m + 1) (.walk k) 0 s' +
                (1 / 2 : ℝ) * bridgeP_phase1 K hK lam (m + 1) (.walk k) 1 s' =
                (1 / 2 : ℝ) * dirac (walkLeft (m + 1) k) s' +
                (1 / 2 : ℝ) * dirac (walkRight k) s' := by
              intro k; unfold bridgeP_phase1; dsimp only
              have h01 : (0 : Fin 3) ≠ 1 := by decide
              rw [if_neg h01, if_pos rfl]
            have hwalk_combine : ∀ target : BridgeState K,
                ∑ k : Fin (K - 1), (1 / Cscale) * bridgeR K lam *
                  ((1 / 2 : ℝ) * dirac (walkLeft (m + 1) k) target +
                   (1 / 2 : ℝ) * dirac (walkRight k) target) =
                ((1 / Cscale) * bridgeR K lam / 2) *
                  ((∑ k : Fin (K - 1), dirac (walkLeft (m + 1) k) target) +
                   (∑ k : Fin (K - 1), dirac (walkRight k) target)) := by
              intro target
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro k _; ring
            -- Walk step sums
            have hsum_left_top : ∑ k : Fin (K - 1), dirac (walkLeft (m + 1) k) .top =
                if (m + 2) % 2 = 1 then 1 else 0 := by
              rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (K - 1))]
              · unfold walkLeft dirac
                rw [dif_pos rfl]
                by_cases hp : (m + 2) % 2 = 1
                · have hp' : (m + 1 + 1) % 2 = 1 := by omega
                  rw [if_pos hp, if_pos hp', if_pos rfl]
                · have hp' : ¬ (m + 1 + 1) % 2 = 1 := by omega
                  rw [if_neg hp, if_neg hp']; simp
              · intro k _ hk
                have hk0 : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
                unfold walkLeft dirac; simp [hk0]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            have hsum_left_bot : ∑ k : Fin (K - 1), dirac (walkLeft (m + 1) k) .bot =
                if (m + 2) % 2 = 0 then 1 else 0 := by
              rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (K - 1))]
              · unfold walkLeft dirac
                rw [dif_pos rfl]
                by_cases hp : (m + 2) % 2 = 0
                · have hp1 : ¬ (m + 1 + 1) % 2 = 1 := by omega
                  rw [if_pos hp, if_neg hp1, if_pos rfl]
                · have hp1 : (m + 1 + 1) % 2 = 1 := by omega
                  rw [if_neg hp, if_pos hp1]; simp
              · intro k _ hk
                have hk0 : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
                unfold walkLeft dirac; simp [hk0]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            have hsum_right_ka : ∑ k : Fin (K - 1), dirac (walkRight k) .ka = 1 := by
              rw [Finset.sum_eq_single (⟨K - 2, by omega⟩ : Fin (K - 1))]
              · unfold walkRight dirac
                have hnot : ¬ (K - 2 + 1 < K - 1) := by omega
                simp [hnot]
              · intro k _ hk
                have hlt : k.val + 1 < K - 1 := by
                  have := k.isLt; have : k.val ≠ K - 2 := fun hv => hk (Fin.ext hv); omega
                unfold walkRight dirac; simp [hlt]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            have hsum_left_walk : ∀ j : Fin (K - 1),
                ∑ k : Fin (K - 1), dirac (walkLeft (m + 1) k) (.walk j) =
                if j.val + 1 < K - 1 then 1 else 0 := by
              intro j
              by_cases hj : j.val + 1 < K - 1
              · rw [if_pos hj, Finset.sum_eq_single (⟨j.val + 1, hj⟩ : Fin (K - 1))]
                · unfold walkLeft dirac; simp
                · intro k _ hk
                  unfold walkLeft dirac
                  by_cases hk0 : k.val = 0
                  · rw [dif_pos hk0]
                    by_cases hp : (m + 1 + 1) % 2 = 1
                    · rw [if_pos hp]; simp
                    · rw [if_neg hp]; simp
                  · rw [dif_neg hk0]
                    have hk_lt := k.isLt
                    have hne : (⟨k.val - 1, by omega⟩ : Fin (K - 1)) ≠ j := by
                      intro heq; apply hk; apply Fin.ext
                      have := congrArg Fin.val heq; dsimp at this ⊢; omega
                    have hne' : BridgeState.walk j ≠ .walk ⟨k.val - 1, by omega⟩ := fun hc =>
                      hne (BridgeState.walk.inj hc).symm
                    rw [if_neg hne']
                · intro h'; exact absurd (Finset.mem_univ _) h'
              · rw [if_neg hj]
                apply Finset.sum_eq_zero; intro k _
                unfold walkLeft dirac
                by_cases hk0 : k.val = 0
                · rw [dif_pos hk0]
                  by_cases hp : (m + 1 + 1) % 2 = 1
                  · rw [if_pos hp]; simp
                  · rw [if_neg hp]; simp
                · rw [dif_neg hk0]
                  have hk_lt := k.isLt
                  have hne' : BridgeState.walk j ≠ .walk ⟨k.val - 1, by omega⟩ := fun hc => by
                    have := congrArg Fin.val (BridgeState.walk.inj hc); dsimp at this; omega
                  rw [if_neg hne']
            have hsum_right_walk : ∀ j : Fin (K - 1),
                ∑ k : Fin (K - 1), dirac (walkRight k) (.walk j) =
                if 0 < j.val then 1 else 0 := by
              intro j
              have hj_lt := j.isLt
              by_cases hj : 0 < j.val
              · rw [if_pos hj, Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin (K - 1))]
                · unfold walkRight dirac
                  have hlt : j.val - 1 + 1 < K - 1 := by omega
                  rw [dif_pos hlt]
                  have heq : j = ⟨j.val - 1 + 1, hlt⟩ := by ext; dsimp; omega
                  rw [if_pos (congrArg BridgeState.walk heq)]
                · intro k _ hk
                  unfold walkRight dirac
                  by_cases hlt : k.val + 1 < K - 1
                  · rw [dif_pos hlt]
                    have hne : (⟨k.val + 1, hlt⟩ : Fin (K - 1)) ≠ j := by
                      intro heq; apply hk; apply Fin.ext
                      have := congrArg Fin.val heq; dsimp at this ⊢; omega
                    have hne' : BridgeState.walk j ≠ .walk ⟨k.val + 1, hlt⟩ := fun hc =>
                      hne (BridgeState.walk.inj hc).symm
                    rw [if_neg hne']
                  · rw [dif_neg hlt]; simp
                · intro h'; exact absurd (Finset.mem_univ _) h'
              · rw [if_neg hj]
                apply Finset.sum_eq_zero; intro k _
                unfold walkRight dirac
                by_cases hlt : k.val + 1 < K - 1
                · rw [dif_pos hlt]
                  have hne' : BridgeState.walk j ≠ .walk ⟨k.val + 1, hlt⟩ := fun hc => by
                    have := congrArg Fin.val (BridgeState.walk.inj hc); dsimp at this; omega
                  rw [if_neg hne']
                · rw [dif_neg hlt]; simp
            have hsum_right_nonwalk : ∀ s0 ∈ ({.init, .top, .bot, .kb, .stuck, .dummy} : Finset (BridgeState K)),
                ∑ k : Fin (K - 1), dirac (walkRight k) s0 = 0 := by
              intro s0 hs0
              apply Finset.sum_eq_zero; intro k _
              unfold walkRight dirac
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs0
              by_cases hlt : k.val + 1 < K - 1
              · rw [dif_pos hlt]
                rcases hs0 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
              · rw [dif_neg hlt]
                rcases hs0 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
            have hsum_left_nonhy : ∀ s0 ∈ ({.init, .ka, .kb, .stuck, .dummy} : Finset (BridgeState K)),
                ∑ k : Fin (K - 1), dirac (walkLeft (m + 1) k) s0 = 0 := by
              intro s0 hs0
              apply Finset.sum_eq_zero; intro k _
              unfold walkLeft dirac
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs0
              by_cases hk0 : k.val = 0
              · rw [dif_pos hk0]
                by_cases hp : (m + 1 + 1) % 2 = 1
                · rw [if_pos hp]; rcases hs0 with rfl | rfl | rfl | rfl | rfl <;> simp
                · rw [if_neg hp]; rcases hs0 with rfl | rfl | rfl | rfl | rfl <;> simp
              · rw [dif_neg hk0]
                rcases hs0 with rfl | rfl | rfl | rfl | rfl <;> simp
            rw [bridgeState_sum]
            rw [hP_top, hP_bot]
            simp_rw [hP_walk]
            rw [hwalk_combine]
            have hP_ka : (1 / 2 : ℝ) * bridgeP_phase1 K hK lam (m + 1) .ka 0 s' +
                (1 / 2 : ℝ) * bridgeP_phase1 K hK lam (m + 1) .ka 1 s' = dirac .kb s' := by
              unfold bridgeP_phase1; ring
            have hP_kb : (1 / 2 : ℝ) * bridgeP_phase1 K hK lam (m + 1) .kb 0 s' +
                (1 / 2 : ℝ) * bridgeP_phase1 K hK lam (m + 1) .kb 1 s' =
                dirac (.walk ⟨K - 2, by omega⟩) s' := by
              unfold bridgeP_phase1; ring
            have hP_dummy : (1 / 2 : ℝ) * bridgeP_phase1 K hK lam (m + 1) .dummy 0 s' +
                (1 / 2 : ℝ) * bridgeP_phase1 K hK lam (m + 1) .dummy 1 s' = dirac .dummy s' := by
              unfold bridgeP_phase1; ring
            rw [hP_ka, hP_kb, hP_dummy]
            cases s' with
            | init =>
              rw [hsum_left_nonhy .init (by simp), hsum_right_nonwalk .init (by simp)]
              simp [dirac]
            | stuck =>
              rw [hsum_left_nonhy .stuck (by simp), hsum_right_nonwalk .stuck (by simp)]
              simp [dirac]
            | dummy =>
              rw [hsum_left_nonhy .dummy (by simp), hsum_right_nonwalk .dummy (by simp)]
              simp [dirac]
            | ka =>
              rw [hsum_left_nonhy .ka (by simp), hsum_right_ka]
              simp [dirac]
            | kb =>
              rw [hsum_left_nonhy .kb (by simp), hsum_right_nonwalk .kb (by simp)]
              simp [dirac]
            | top =>
              rw [hsum_left_top, hsum_right_nonwalk .top (by simp)]
              unfold bridgeRtop
              by_cases hpar : (m + 1) % 2 = 1
              · have hpar0 : ¬ (m + 1) % 2 = 0 := by omega
                have hpar' : ¬ (m + 2) % 2 = 1 := by omega
                rw [if_pos hpar, if_pos hpar, if_neg hpar0, if_neg hpar', if_neg hpar']
                simp only [dirac, ↓reduceIte, reduceCtorEq]; field_simp; ring
              · have hpar0 : (m + 1) % 2 = 0 := by omega
                have hpar' : (m + 2) % 2 = 1 := by omega
                rw [if_neg hpar, if_neg hpar, if_pos hpar0, if_pos hpar', if_pos hpar']
                simp only [dirac, ↓reduceIte, reduceCtorEq]; field_simp; ring
            | bot =>
              rw [hsum_left_bot, hsum_right_nonwalk .bot (by simp)]
              unfold bridgeRbot
              by_cases hpar : (m + 1) % 2 = 1
              · have hpar' : (m + 2) % 2 = 0 := by omega
                have hne0 : (1 : ℕ) ≠ 0 := by decide
                have hne1 : (0 : ℕ) ≠ 1 := by decide
                simp only [hpar, hne0, hpar', hne1, dirac, ↓reduceIte, reduceCtorEq]
                field_simp; ring
              · have hpar0 : (m + 1) % 2 = 0 := by omega
                have hpar1' : (m + 2) % 2 = 1 := by omega
                have hne0 : (1 : ℕ) ≠ 0 := by decide
                have hne1 : (0 : ℕ) ≠ 1 := by decide
                simp only [hpar0, hne1, hpar1', hne0, dirac, ↓reduceIte, reduceCtorEq]
                field_simp; ring
            | walk j =>
              rw [hsum_left_walk j, hsum_right_walk j]
              unfold bridgeRtop bridgeRbot
              have hj_lt := j.isLt
              by_cases hj0 : j.val = 0
              · have hj_eq : (BridgeState.walk j : BridgeState K) = .walk ⟨0, by omega⟩ := by
                  congr 1; exact Fin.ext hj0
                have hj_lt1 : j.val + 1 < K - 1 := by omega
                have hj_notpos : ¬ (0 < j.val) := by omega
                have h0_ne_last : (BridgeState.walk (K := K) ⟨0, by omega⟩) ≠ .walk ⟨K - 2, by omega⟩ := by
                  intro heq; have := congrArg Fin.val (BridgeState.walk.inj heq); dsimp at this; omega
                by_cases hpar : (m + 1) % 2 = 1
                · have hne0 : (1 : ℕ) ≠ 0 := by decide
                  simp only [hpar, hne0, hj_lt1, hj_notpos, dirac, hj_eq, h0_ne_last,
                    ↓reduceIte, reduceCtorEq]
                  field_simp; ring
                · have hpar0 : (m + 1) % 2 = 0 := by omega
                  have hne1 : (0 : ℕ) ≠ 1 := by decide
                  simp only [hpar0, hne1, hj_lt1, hj_notpos, dirac, hj_eq, h0_ne_last,
                    ↓reduceIte, reduceCtorEq]
                  field_simp; ring
              · have hj_pos : 0 < j.val := by omega
                have hj_ne0 : (BridgeState.walk j : BridgeState K) ≠ .walk ⟨0, by omega⟩ := by
                  intro heq; exact hj0 (congrArg Fin.val (BridgeState.walk.inj heq))
                by_cases hj_last : j.val + 1 < K - 1
                · have hj_ne_last : (BridgeState.walk j : BridgeState K) ≠ .walk ⟨K - 2, by omega⟩ := by
                    intro heq; have := congrArg Fin.val (BridgeState.walk.inj heq); dsimp at this; omega
                  by_cases hpar : (m + 1) % 2 = 1
                  · have hne0 : (1 : ℕ) ≠ 0 := by decide
                    simp only [hpar, hne0, hj_last, hj_pos, dirac, hj_ne0, hj_ne_last,
                      ↓reduceIte, reduceCtorEq]; ring
                  · have hpar0 : (m + 1) % 2 = 0 := by omega
                    have hne1 : (0 : ℕ) ≠ 1 := by decide
                    simp only [hpar0, hne1, hj_last, hj_pos, dirac, hj_ne0, hj_ne_last,
                      ↓reduceIte, reduceCtorEq]; ring
                · have hj_eq_last : (BridgeState.walk j : BridgeState K) = .walk ⟨K - 2, by omega⟩ := by
                    congr 1; ext; dsimp; omega
                  have hlast_ne0 : (BridgeState.walk (K := K) ⟨K - 2, by omega⟩) ≠ .walk ⟨0, by omega⟩ := by
                    intro heq; have := congrArg Fin.val (BridgeState.walk.inj heq); dsimp at this; omega
                  by_cases hpar : (m + 1) % 2 = 1
                  · have hne0 : (1 : ℕ) ≠ 0 := by decide
                    simp only [hpar, hne0, hj_last, hj_pos, dirac, hj_eq_last, hlast_ne0,
                      ↓reduceIte, reduceCtorEq]; ring
                  · have hpar0 : (m + 1) % 2 = 0 := by omega
                    have hne1 : (0 : ℕ) ≠ 1 := by decide
                    simp only [hpar0, hne1, hj_last, hj_pos, dirac, hj_eq_last, hlast_ne0,
                      ↓reduceIte, reduceCtorEq]; ring
          · by_cases heq2T : m + 1 = 2 * bridgeT K
            · simp_rw [bridgeP_stage2T hK lam ⟨m, hm⟩ heq2T,
                       bridgeMuTargetOcc_phase1 lam Cscale (by omega) (by omega : m + 1 ≤ 2 * bridgeT K),
                       bridgeMuTargetOcc_phase2 lam Cscale (by omega : 2 * bridgeT K + 1 ≤ m + 2)]
              have heven : ¬ (m + 1) % 2 = 1 := by omega
              have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ K)]; simp
              rw [bridgeState_sum]; dsimp only
              have hsum_w : (∑ _ : Fin (K - 1), (1 / Cscale) * bridgeR K lam *
                  ((1 / 2 : ℝ) * dirac .stuck s' + (1 / 2 : ℝ) * dirac .stuck s')) =
                  ((K : ℝ) - 1) * ((1 / Cscale) * bridgeR K lam * dirac .stuck s') := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK1]; ring
              rw [hsum_w]
              cases s' <;> simp only [dirac, heven, ↓reduceIte, reduceCtorEq] <;> ring
            · simp_rw [bridgeP_phase2 hK lam ⟨m, hm⟩ (by dsimp; omega),
                       bridgeMuTargetOcc_phase2 (K := K) lam Cscale (st := m + 1) (by omega),
                       bridgeMuTargetOcc_phase2 (K := K) lam Cscale (st := m + 2) (by omega)]
              rw [bridgeState_sum]; dsimp only
              rw [Finset.sum_eq_zero (fun _ _ => by ring)]
              cases s' <;> simp only [dirac, ↓reduceIte, reduceCtorEq] <;> ring

-- Section 6: Lemma 2.2 (Disagreement Probability via Parity Invariant & Gambler's Ruin)

def hitKaProb (K : ℕ) (hK : 4 ≤ K) : (st : ℕ) → BridgeState K → ℝ
  | st, s =>
    if st < 2 * bridgeT K then
      match s with
      | .ka => 1
      | .walk k => (1 / 2 : ℝ) * hitKaProb K hK (st + 1) (walkLeft st k) +
                   (1 / 2 : ℝ) * hitKaProb K hK (st + 1) (walkRight k)
      | _ => 0
    else
      if s = .ka then 1 else 0
termination_by st => 2 * bridgeT K - st

def walkHarmonic {K : ℕ} (s : BridgeState K) : ℝ :=
  match s with
  | .ka => 1
  | .walk k => (walkCoord k : ℝ) / (K : ℝ)
  | _ => 0

lemma hitKaProb_le_harmonic {K : ℕ} (hK : 4 ≤ K) :
    ∀ (st : ℕ) (s : BridgeState K), hitKaProb K hK st s ≤ walkHarmonic s := by
  intro st
  induction hd : 2 * bridgeT K - st generalizing st with
  | zero =>
    intro s
    unfold hitKaProb
    have hnot : ¬ st < 2 * bridgeT K := by omega
    rw [if_neg hnot]
    cases s with
    | ka => simp [walkHarmonic]
    | walk k =>
      have hne : BridgeState.walk k ≠ .ka := by intro h; cases h
      rw [if_neg hne]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    | _ => simp [walkHarmonic]
  | succ d ih =>
    intro s
    have hlt : st < 2 * bridgeT K := by omega
    unfold hitKaProb
    rw [if_pos hlt]
    cases s with
    | ka => simp [walkHarmonic]
    | init | top | bot | kb | stuck | dummy => simp [walkHarmonic]
    | walk k =>
      have ih1 := ih (st + 1) (by omega)
      have hleft : walkHarmonic (walkLeft st k) = ((walkCoord k : ℝ) - 1) / (K : ℝ) := by
        unfold walkLeft walkCoord
        by_cases hk0 : k.val = 0
        · rw [dif_pos hk0]
          split_ifs <;> simp [walkHarmonic, hk0]
        · rw [dif_neg hk0]
          simp only [walkHarmonic, walkCoord]
          have hsub : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k.val)]; simp
          push_cast; rw [hsub]; ring
      have hright : walkHarmonic (walkRight k) = ((walkCoord k : ℝ) + 1) / (K : ℝ) := by
        unfold walkRight walkCoord
        by_cases hk : k.val + 1 < K - 1
        · rw [dif_pos hk]
          simp only [walkHarmonic, walkCoord]; push_cast; ring
        · rw [dif_neg hk]
          simp only [walkHarmonic]
          have hval : k.val + 1 + 1 = K := by have := k.isLt; omega
          have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
          have hcast : ((k.val + 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hval
          rw [hcast, div_self hKne]
      have hL := ih1 (walkLeft st k)
      have hR := ih1 (walkRight k)
      rw [hleft] at hL
      rw [hright] at hR
      have havg : (1 / 2 : ℝ) * (((walkCoord k : ℝ) - 1) / (K : ℝ)) +
          (1 / 2 : ℝ) * (((walkCoord k : ℝ) + 1) / (K : ℝ)) = (walkCoord k : ℝ) / (K : ℝ) := by
        ring
      simp only [walkHarmonic]
      linarith

def hitsKaFrom {K : ℕ} (τ : Traj (bridgeH K) (BridgeState K) (Fin 3)) :
    (st : ℕ) → Bool
  | st =>
    if hst : st < 2 * bridgeT K then
      match (τ ⟨st - 1, by unfold bridgeH; omega⟩).1 with
      | .ka => true
      | .walk _ => hitsKaFrom τ (st + 1)
      | _ => false
    else
      if h2T : st = 2 * bridgeT K then
        decide ((τ ⟨st - 1, by have := bridgeH_pos K; unfold bridgeH at this ⊢; omega⟩).1 = .ka)
      else false
termination_by st => 2 * bridgeT K - st

lemma expect_hitsKaFrom_eq {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {Cscale : ℝ} (hC : 1 ≤ Cscale) :
    ∀ (st : ℕ) (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K)
      (g : Hist (BridgeState K) (Fin 3) (st - 1) → ℝ),
      ∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
          trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ *
            (g (trajHist τ ⟨st - 1, by unfold bridgeH; omega⟩) *
              if hitsKaFrom τ st = true then (1 : ℝ) else 0) =
        ∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
          trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ *
            (g (trajHist τ ⟨st - 1, by unfold bridgeH; omega⟩) *
              hitKaProb K hK st (τ ⟨st - 1, by unfold bridgeH; omega⟩).1) := by
  intro st
  induction hd : 2 * bridgeT K - st generalizing st with
  | zero =>
    intro hst1 hst2 g
    have heq : st = 2 * bridgeT K := by omega
    apply Finset.sum_congr rfl
    intro τ _
    congr 2
    unfold hitsKaFrom hitKaProb
    have hnot : ¬ st < 2 * bridgeT K := by omega
    rw [dif_neg hnot, dif_pos heq, if_neg hnot]
    simp only [decide_eq_true_eq]
  | succ d ih =>
    intro hst1 hst2 g
    have hlt : st < 2 * bridgeT K := by omega
    have hTge := bridgeT_ge K hK
    let hfin : Fin (bridgeH K) := ⟨st - 1, by unfold bridgeH; omega⟩
    have hh : hfin.val + 1 < bridgeH K := by dsimp [hfin]; unfold bridgeH; omega
    have hpos : 0 < hfin.val := by dsimp [hfin]; omega
    have hst_eq : hfin.val + 1 = st := by dsimp [hfin]; omega
    have hunf : ∀ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
        (if hitsKaFrom τ st = true then (1 : ℝ) else 0) =
          (if (τ hfin).1 = .ka then 1 else 0) +
          (if ∃ k, (τ hfin).1 = .walk k then 1 else 0) *
            (if hitsKaFrom τ (st + 1) = true then 1 else 0) := by
      intro τ
      rw [hitsKaFrom, dif_pos hlt]
      cases (τ hfin).1 <;> simp
    let g_next : Hist (BridgeState K) (Fin 3) st → ℝ :=
      fun hist =>
        let prev : Fin (st - 1) → BridgeState K × Fin 3 := fun t => hist.1 ⟨t.val, by omega⟩
        let s_st := (hist.1 ⟨st - 1, by omega⟩).1
        g (prev, s_st) * if ∃ k, s_st = .walk k then 1 else 0
    have hstep := ih (st + 1) (by omega) (by omega) (by omega) g_next
    have hstep' : ∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
          trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ *
            (g_next (trajHist τ ⟨st, by unfold bridgeH; omega⟩) *
              if hitsKaFrom τ (st + 1) = true then (1 : ℝ) else 0) =
        ∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
          trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ *
            (g_next (trajHist τ ⟨st, by unfold bridgeH; omega⟩) *
              hitKaProb K hK (st + 1) (τ ⟨st, by unfold bridgeH; omega⟩).1) := hstep
    have hsplit : ∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
          trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ *
            (g (trajHist τ hfin) * if hitsKaFrom τ st = true then 1 else 0) =
        (∑ τ, trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ *
          (g (trajHist τ hfin) * if (τ hfin).1 = .ka then 1 else 0)) +
        (∑ τ, trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ *
          (g_next (trajHist τ ⟨st, by unfold bridgeH; omega⟩) *
            if hitsKaFrom τ (st + 1) = true then 1 else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro τ _
      rw [hunf τ]
      have hgn : g_next (trajHist τ ⟨st, by unfold bridgeH; omega⟩) =
          g (trajHist τ hfin) * if ∃ k, (τ hfin).1 = .walk k then 1 else 0 := rfl
      rw [hgn]; ring
    rw [hsplit, hstep']
    let g_pre : (Fin (hfin.val + 1) → BridgeState K × Fin 3) → ℝ :=
      fun p =>
        let prev : Fin (st - 1) → BridgeState K × Fin 3 := fun t => p ⟨t.val, by omega⟩
        let s_st := (p (Fin.last hfin.val)).1
        g (prev, s_st) * if ∃ k, s_st = .walk k then 1 else 0
    have htrans := expect_step_trans .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist
      hfin hh g_pre (hitKaProb K hK (st + 1))
    have hterm_eq : ∑ τ, trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ *
          (g_next (trajHist τ ⟨st, by unfold bridgeH; omega⟩) *
            hitKaProb K hK (st + 1) (τ ⟨st, by unfold bridgeH; omega⟩).1) =
        ∑ τ, trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ *
          (g_pre (trajPrefix (hfin.val + 1) (le_of_lt hh) τ) *
            hitKaProb K hK (st + 1) (τ ⟨hfin.val + 1, hh⟩).1) := by
      apply Finset.sum_congr rfl; intro τ _
      have hidx : (⟨hfin.val + 1, hh⟩ : Fin (bridgeH K)) = ⟨st, by unfold bridgeH; omega⟩ := by
        ext; exact hst_eq
      rw [hidx]; rfl
    rw [hterm_eq, htrans]
    let q_act : Hist (BridgeState K) (Fin 3) hfin.val → Fin 3 → ℝ :=
      fun hist a =>
        g hist * (if ∃ k, hist.2 = .walk k then 1 else 0) *
          ∑ s' : BridgeState K, (bridgeTrans K hK lam hlam).P hfin hist.2 a s' *
            hitKaProb K hK (st + 1) s'
    have hact := expect_step_action .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist
      hfin q_act
    have hact_lhs : ∑ τ, trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ *
          (g_pre (trajPrefix (hfin.val + 1) (le_of_lt hh) τ) *
            ∑ s' : BridgeState K, (bridgeTrans K hK lam hlam).P hfin (τ hfin).1 (τ hfin).2 s' *
              hitKaProb K hK (st + 1) s') =
        ∑ τ, trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ *
          q_act (trajHist τ hfin) (τ hfin).2 := by
      apply Finset.sum_congr rfl; intro τ _; rfl
    rw [hact_lhs, hact, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    have hstep_walk : ∀ k : Fin (K - 1),
        ∑ a : Fin 3, (bridgeMu K Cscale hC).prob hfin (.walk k) a *
          ∑ s' : BridgeState K, (bridgeTrans K hK lam hlam).P hfin (.walk k) a s' *
            hitKaProb K hK (st + 1) s' =
        (1 / 2 : ℝ) * hitKaProb K hK (st + 1) (walkLeft st k) +
        (1 / 2 : ℝ) * hitKaProb K hK (st + 1) (walkRight k) := by
      intro k
      rw [fin3_sum]
      have hne0 : hfin.val ≠ 0 := by omega
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have hP0 : ∀ s', (bridgeTrans K hK lam hlam).P hfin (.walk k) 0 s' = dirac (walkLeft st k) s' := by
        intro s'; dsimp only [bridgeTrans]
        rw [bridgeP_phase1_eq hK lam hfin (by omega) (by omega)]
        unfold bridgeP_phase1; dsimp only; rw [if_neg h01, hst_eq]
      have hP1 : ∀ s', (bridgeTrans K hK lam hlam).P hfin (.walk k) 1 s' = dirac (walkRight k) s' := by
        intro s'; dsimp only [bridgeTrans]
        rw [bridgeP_phase1_eq hK lam hfin (by omega) (by omega)]
        unfold bridgeP_phase1; dsimp only; rw [if_pos rfl]
      simp_rw [hP0, hP1, sum_dirac_mul]
      dsimp only [bridgeMu]
      simp only [hne0, ↓reduceIte, h10, h20, h21, zero_mul, add_zero]
    rw [← mul_add]
    congr 1
    unfold hitKaProb
    rw [if_pos hlt]
    dsimp only [q_act, MarkovPolicy.toHist, trajHist, hfin]
    generalize hgen : (τ ⟨st - 1, by unfold bridgeH; omega⟩).1 = s_cur
    cases s_cur with
    | walk k =>
      dsimp only
      have hka_false : ¬ (BridgeState.walk k = .ka) := by intro hc; cases hc
      rw [if_neg hka_false, mul_zero, zero_add]
      have hex : ∃ k', BridgeState.walk k = .walk k' := ⟨k, rfl⟩
      simp_rw [if_pos hex, mul_one]
      have hpull : ∑ a : Fin 3, (bridgeMu K Cscale hC).prob hfin (.walk k) a *
            (g (trajPrefix hfin.val (le_of_lt hfin.isLt) τ, .walk k) *
              ∑ s', (bridgeTrans K hK lam hlam).P hfin (.walk k) a s' * hitKaProb K hK (st + 1) s') =
          g (trajPrefix hfin.val (le_of_lt hfin.isLt) τ, .walk k) *
            ∑ a : Fin 3, (bridgeMu K Cscale hC).prob hfin (.walk k) a *
              ∑ s', (bridgeTrans K hK lam hlam).P hfin (.walk k) a s' * hitKaProb K hK (st + 1) s' := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      exact hpull.trans (congrArg _ (hstep_walk k))
    | ka => simp
    | init | top | bot | kb | stuck | dummy => simp

-- Positive-probability trajectory step characterization
lemma trajProb_pos_step {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {s₀ : S} {P : TransKernel H S A} {π : HistPolicy H S A} {τ : Traj H S A}
    (hpos : 0 < trajProb s₀ P π τ) :
    (∀ hH : 0 < H, (τ ⟨0, hH⟩).1 = s₀) ∧
    (∀ (h : Fin H) (hh : h.val + 1 < H), 0 < P.P h (τ h).1 (τ h).2 (τ ⟨h.val + 1, hh⟩).1) ∧
    (∀ h : Fin H, 0 < π.prob h (trajHist τ h) (τ h).2) := by
  rw [trajProb_eq_prod] at hpos
  have hne : (if hH : 0 < H then if (τ ⟨0, hH⟩).1 = s₀ then (1 : ℝ) else 0 else 1) ≠ 0 ∧
      (∏ h : Fin H, π.prob h (trajHist τ h) (τ h).2) ≠ 0 ∧
      (∏ h : Fin (H - 1), P.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1
        (τ ⟨h.val, by omega⟩).2 (τ ⟨h.val + 1, by omega⟩).1) ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro hz; rw [hz, zero_mul, zero_mul] at hpos; exact lt_irrefl 0 hpos
    · intro hz; rw [hz, mul_zero, zero_mul] at hpos; exact lt_irrefl 0 hpos
    · intro hz; rw [hz, mul_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨?_, ?_, ?_⟩
  · intro hH; by_contra hne0; apply hne.1; simp [hH, hne0]
  · intro h hh
    have hne_p := Finset.prod_ne_zero_iff.mp hne.2.2 ⟨h.val, by omega⟩ (Finset.mem_univ _)
    exact lt_of_le_of_ne (P.nonneg _ _ _ _) (Ne.symm hne_p)
  · intro h
    have hne_pi := Finset.prod_ne_zero_iff.mp hne.2.1 h (Finset.mem_univ h)
    exact lt_of_le_of_ne (π.nonneg _ _ _) (Ne.symm hne_pi)

def eventEh {K : ℕ} (hK : 4 ≤ K) (h : Fin (bridgeH K))
    (τ : Traj (bridgeH K) (BridgeState K) (Fin 3)) : Bool :=
  if hh : h.val + 1 < bridgeH K then
    decide (((τ h).1 = .top ∨ (τ h).1 = .bot) ∧
      (τ ⟨h.val + 1, hh⟩).1 = .walk ⟨0, by omega⟩) &&
    hitsKaFrom τ (h.val + 2)
  else false

-- Parity-preservation invariant inclusion
lemma bridge_disagreement_inclusion {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {Cscale : ℝ} (hC : 1 ≤ Cscale) {τ : Traj (bridgeH K) (BridgeState K) (Fin 3)}
    (hpos : 0 < trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ)
    (hdiff : totalReward (bridgeRew1 K lam hlam) τ ≠ totalReward (bridgeRew2 K lam hlam) τ) :
    let sT1 := (τ ⟨bridgeT K, by have := bridgeT_ge K hK; unfold bridgeH; omega⟩).1
    let s2T := (τ ⟨2 * bridgeT K - 1, by have := bridgeT_ge K hK; unfold bridgeH; omega⟩).1
    (sT1 ≠ .top ∧ sT1 ≠ .bot ∧ sT1 ≠ .dummy) ∨
    (s2T ≠ .top ∧ s2T ≠ .bot ∧ s2T ≠ .dummy) ∨
    ∃ h : Fin (bridgeH K), bridgeT K + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 2 * bridgeT K - 1 ∧
      eventEh hK h τ = true := by
  have hTge := bridgeT_ge K hK
  have hsteps := trajProb_pos_step hpos
  have hs0 : (τ ⟨0, bridgeH_pos K⟩).1 = .init := hsteps.1 (bridgeH_pos K)
  have hphase0 : ∀ (st : ℕ), 2 ≤ st → (hst2 : st ≤ bridgeT K) →
      (τ ⟨st - 1, by unfold bridgeH; omega⟩).1 = (τ ⟨1, by unfold bridgeH; omega⟩).1 := by
    intro st
    induction st with
    | zero => intro h1; omega
    | succ m ih =>
      intro hst1 hst2
      by_cases hm : m = 1
      · subst hm; rfl
      · have hstep := hsteps.2.1 ⟨m - 1, by unfold bridgeH; omega⟩ (by dsimp; unfold bridgeH; omega)
        dsimp only [bridgeTrans] at hstep
        rw [bridgeP_phase0 hK lam _ (by dsimp; omega) (by dsimp; omega)] at hstep
        have hidx : (⟨m - 1 + 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
            ⟨m, by unfold bridgeH; omega⟩ := by ext; dsimp; omega
        rw [hidx] at hstep
        have heq : (τ ⟨m, by unfold bridgeH; omega⟩).1 = (τ ⟨m - 1, by unfold bridgeH; omega⟩).1 := by
          unfold dirac at hstep; by_contra hne; simp [hne] at hstep
        have hm1 : (⟨m + 1 - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
            ⟨m, by unfold bridgeH; omega⟩ := by ext; dsimp
        rw [hm1, heq]
        exact ih (by omega) (by omega)
  have hphase2 : ∀ (st : ℕ), 2 * bridgeT K + 1 ≤ st → (hst2 : st ≤ 3 * bridgeT K) →
      (τ ⟨st - 1, by unfold bridgeH; omega⟩).1 = (τ ⟨2 * bridgeT K, by unfold bridgeH; omega⟩).1 := by
    intro st
    induction st with
    | zero => intro h1; omega
    | succ m ih =>
      intro hst1 hst2
      by_cases hm : m = 2 * bridgeT K
      · subst hm; rfl
      · have hstep := hsteps.2.1 ⟨m - 1, by unfold bridgeH; omega⟩ (by dsimp; unfold bridgeH; omega)
        dsimp only [bridgeTrans] at hstep
        rw [bridgeP_phase2 hK lam _ (by dsimp; omega)] at hstep
        have hidx : (⟨m - 1 + 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
            ⟨m, by unfold bridgeH; omega⟩ := by ext; dsimp; omega
        rw [hidx] at hstep
        have heq : (τ ⟨m, by unfold bridgeH; omega⟩).1 = (τ ⟨m - 1, by unfold bridgeH; omega⟩).1 := by
          unfold dirac at hstep; by_contra hne; simp [hne] at hstep
        have hm1 : (⟨m + 1 - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
            ⟨m, by unfold bridgeH; omega⟩ := by ext; dsimp
        rw [hm1, heq]
        exact ih (by omega) (by omega)
  have hs2 : (τ ⟨1, by unfold bridgeH; omega⟩).1 = .top ∨
      (τ ⟨1, by unfold bridgeH; omega⟩).1 = .bot ∨
      (τ ⟨1, by unfold bridgeH; omega⟩).1 = .dummy := by
    have hstep := hsteps.2.1 ⟨0, bridgeH_pos K⟩ (by dsimp; unfold bridgeH; omega)
    dsimp only [bridgeTrans] at hstep
    rw [bridgeP_stage1 hK lam _ rfl, hs0] at hstep
    have hidx1 : (⟨0 + 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
        ⟨1, by unfold bridgeH; omega⟩ := by ext; dsimp
    rw [hidx1] at hstep
    by_cases ha0 : (τ ⟨0, bridgeH_pos K⟩).2 = 0
    · rw [if_pos ha0] at hstep; left; unfold dirac at hstep; by_contra hne; rw [if_neg hne] at hstep; linarith
    · rw [if_neg ha0] at hstep
      by_cases ha1 : (τ ⟨0, bridgeH_pos K⟩).2 = 1
      · rw [if_pos ha1] at hstep; right; left; unfold dirac at hstep; by_contra hne; rw [if_neg hne] at hstep; linarith
      · rw [if_neg ha1] at hstep; right; right; unfold dirac at hstep; by_contra hne; rw [if_neg hne] at hstep; linarith
  by_contra hnot
  dsimp only at hnot
  push_neg at hnot
  rcases hnot with ⟨hA1, hA2, hA3⟩
  have hsame_eq : (τ ⟨1, by unfold bridgeH; omega⟩).1 = (τ ⟨2 * bridgeT K, by unfold bridgeH; omega⟩).1 →
      False := by
    intro hsame
    apply hdiff
    unfold totalReward
    let f1 := fun h : Fin (bridgeH K) => (bridgeRew1 K lam hlam).r h (τ h).1 (τ h).2
    let f2 := fun h : Fin (bridgeH K) => (bridgeRew2 K lam hlam).r h (τ h).1 (τ h).2
    have hdiff_zero : ∑ h : Fin (bridgeH K), (f1 h - f2 h) = 0 := by
      let T := bridgeT K
      have hpart : ∀ h : Fin (bridgeH K), f1 h - f2 h =
          (if 2 ≤ h.val + 1 ∧ h.val + 1 ≤ T then f1 h - f2 h else 0) +
          (if 2 * T + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 3 * T - 1 then f1 h - f2 h else 0) := by
        intro h
        dsimp only [f1, f2, bridgeRew1, bridgeRew2, T]
        have hlt := h.isLt; unfold bridgeH at hlt
        by_cases h1 : h.val + 1 = 1 ∨ h.val + 1 = 3 * bridgeT K
        · have c1 : ¬ (2 ≤ h.val + 1 ∧ h.val + 1 ≤ bridgeT K) := by rcases h1 with h1 | h1 <;> omega
          have c2 : ¬ (2 * bridgeT K + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 3 * bridgeT K - 1) := by rcases h1 with h1 | h1 <;> omega
          rw [if_pos h1, if_pos h1, if_neg c1, if_neg c2]; ring
        · rw [if_neg h1, if_neg h1]
          by_cases hleT : h.val + 1 ≤ bridgeT K
          · have c1 : 2 ≤ h.val + 1 ∧ h.val + 1 ≤ bridgeT K := by push_neg at h1; omega
            have c2 : ¬ (2 * bridgeT K + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 3 * bridgeT K - 1) := by omega
            rw [if_pos hleT, if_pos hleT, if_pos c1, if_neg c2]; ring
          · rw [if_neg hleT, if_neg hleT]
            by_cases hle2T : h.val + 1 ≤ 2 * bridgeT K
            · have c1 : ¬ (2 ≤ h.val + 1 ∧ h.val + 1 ≤ bridgeT K) := by omega
              have c2 : ¬ (2 * bridgeT K + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 3 * bridgeT K - 1) := by omega
              rw [if_pos hle2T, if_pos hle2T, if_neg c1, if_neg c2]; ring
            · have c1 : ¬ (2 ≤ h.val + 1 ∧ h.val + 1 ≤ bridgeT K) := by omega
              have c2 : 2 * bridgeT K + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 3 * bridgeT K - 1 := by push_neg at h1; omega
              rw [if_neg hle2T, if_neg hle2T, if_neg c1, if_pos c2]; ring
      rw [Finset.sum_congr rfl (fun h _ => hpart h), Finset.sum_add_distrib]
      have hcard_Ico : ∀ a b : ℕ, b ≤ bridgeH K →
          (Finset.univ.filter (fun h : Fin (bridgeH K) => a + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ b)).card = b - a := by
        intro a b hb
        rw [← Nat.card_Ico a b]
        apply Finset.card_bij (fun (h : Fin (bridgeH K)) _ => h.val)
        · intro h hh
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro h1 _ h2 _ heq; exact Fin.ext heq
        · intro x hx
          rw [Finset.mem_Ico] at hx
          refine ⟨⟨x, lt_of_lt_of_le hx.2 hb⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hsum1 : ∑ h : Fin (bridgeH K), (if 2 ≤ h.val + 1 ∧ h.val + 1 ≤ T then f1 h - f2 h else 0) =
          ((T - 1 : ℕ) : ℝ) *
            ((if (τ ⟨1, by unfold bridgeH; omega⟩).1 = .top then (1 : ℝ) else 0) -
             (if (τ ⟨1, by unfold bridgeH; omega⟩).1 = .bot then (1 : ℝ) else 0)) := by
        have hval : ∀ h : Fin (bridgeH K),
            (if 2 ≤ h.val + 1 ∧ h.val + 1 ≤ T then f1 h - f2 h else 0) =
            if 2 ≤ h.val + 1 ∧ h.val + 1 ≤ T then
              ((if (τ ⟨1, by unfold bridgeH; omega⟩).1 = .top then (1 : ℝ) else 0) -
               (if (τ ⟨1, by unfold bridgeH; omega⟩).1 = .bot then (1 : ℝ) else 0)) else 0 := by
          intro h
          by_cases hc : 2 ≤ h.val + 1 ∧ h.val + 1 ≤ T
          · rw [if_pos hc, if_pos hc]
            have hst := hphase0 (h.val + 1) hc.1 hc.2
            have hfin : (⟨h.val + 1 - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) = h := by
              ext; dsimp
            rw [hfin] at hst
            dsimp only [f1, f2, bridgeRew1, bridgeRew2]
            have hne : ¬ (h.val + 1 = 1 ∨ h.val + 1 = 3 * bridgeT K) := by omega
            rw [if_neg hne, if_neg hne, if_pos hc.2, if_pos hc.2, hst]
          · rw [if_neg hc, if_neg hc]
        simp_rw [hval, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1; exact_mod_cast hcard_Ico 1 T (by unfold bridgeH T; omega)
      have hsum2 : ∑ h : Fin (bridgeH K),
            (if 2 * T + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 3 * T - 1 then f1 h - f2 h else 0) =
          ((T - 1 : ℕ) : ℝ) *
            ((if (τ ⟨2 * T, by unfold bridgeH; omega⟩).1 = .bot then (1 : ℝ) else 0) -
             (if (τ ⟨2 * T, by unfold bridgeH; omega⟩).1 = .top then (1 : ℝ) else 0)) := by
        have hval : ∀ h : Fin (bridgeH K),
            (if 2 * T + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 3 * T - 1 then f1 h - f2 h else 0) =
            if 2 * T + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 3 * T - 1 then
              ((if (τ ⟨2 * T, by unfold bridgeH; omega⟩).1 = .bot then (1 : ℝ) else 0) -
               (if (τ ⟨2 * T, by unfold bridgeH; omega⟩).1 = .top then (1 : ℝ) else 0)) else 0 := by
          intro h
          by_cases hc : 2 * T + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 3 * T - 1
          · rw [if_pos hc, if_pos hc]
            have hst := hphase2 (h.val + 1) hc.1 (by omega)
            have hfin : (⟨h.val + 1 - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) = h := by
              ext; dsimp
            rw [hfin] at hst
            dsimp only [f1, f2, bridgeRew1, bridgeRew2]
            have hne : ¬ (h.val + 1 = 1 ∨ h.val + 1 = 3 * bridgeT K) := by omega
            have hgtT : ¬ h.val + 1 ≤ bridgeT K := by omega
            have hgt2T : ¬ h.val + 1 ≤ 2 * bridgeT K := by omega
            rw [if_neg hne, if_neg hne, if_neg hgtT, if_neg hgtT, if_neg hgt2T, if_neg hgt2T, hst]
          · rw [if_neg hc, if_neg hc]
        simp_rw [hval, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hc := hcard_Ico (2 * T) (3 * T - 1) (by unfold bridgeH T; omega)
        have : 3 * T - 1 - 2 * T = T - 1 := by omega
        rw [this] at hc
        exact_mod_cast hc
      rw [hsum1, hsum2, hsame]; ring
    rw [Finset.sum_sub_distrib] at hdiff_zero
    linarith
  -- Unified highway parity invariant for top (par = 1) and bot (par = 0)
  have hhighway : ∀ (target : BridgeState K) (par : ℕ),
      ((target = .top ∧ par = 1) ∨ (target = .bot ∧ par = 0)) →
      (τ ⟨1, by unfold bridgeH; omega⟩).1 = target → False := by
    intro target par htp hs2_eq
    have hsT : (τ ⟨bridgeT K - 1, by unfold bridgeH; omega⟩).1 = target := by
      rw [hphase0 (bridgeT K) (by omega) (le_refl _), hs2_eq]
    have hsT1 : (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 = target := by
      have hstep := hsteps.2.1 ⟨bridgeT K - 1, by unfold bridgeH; omega⟩ (by dsimp; unfold bridgeH; omega)
      dsimp only [bridgeTrans] at hstep
      rw [bridgeP_stageT hK lam _ (by dsimp; omega), hsT] at hstep
      have hidx : (⟨bridgeT K - 1 + 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
          ⟨bridgeT K, by unfold bridgeH; omega⟩ := by ext; dsimp; omega
      rw [hidx] at hstep
      have hmem : (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 = .top ∨
          (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 = .bot ∨
          (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 = .dummy := by
        by_contra hc; push_neg at hc; exact hc.2.2 (hA1 hc.1 hc.2.1)
      rcases htp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        rcases hmem with h | h | h <;> (try exact h) <;> (rw [h] at hstep; linarith)
    have hmk_hits : ∀ (a b : ℕ), a ≤ b + 1 → (hb2T : b + 1 ≤ 2 * bridgeT K) →
        (∀ v, a ≤ v → (hv2 : v ≤ b) → ∃ j, (τ ⟨v - 1, by unfold bridgeH; omega⟩).1 = .walk j) →
        (τ ⟨b, by unfold bridgeH; omega⟩).1 = .ka →
        hitsKaFrom τ a = true := by
      intro a b
      induction hd : b + 1 - a generalizing a with
      | zero =>
        intro hab hb2T _ hka
        have haeq : a = b + 1 := by omega
        subst haeq
        unfold hitsKaFrom
        by_cases hlt : b + 1 < 2 * bridgeT K
        · rw [dif_pos hlt]
          have hidx : (⟨b + 1 - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
              ⟨b, by unfold bridgeH; omega⟩ := by ext; dsimp
          rw [hidx, hka]
        · rw [dif_neg hlt, dif_pos (by omega)]
          have hidx : (⟨b + 1 - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
              ⟨b, by unfold bridgeH; omega⟩ := by ext; dsimp
          rw [hidx, hka]; rfl
      | succ d ih =>
        intro hab hb2T hwalks hka
        have halt : a ≤ b := by omega
        have hlt2T : a < 2 * bridgeT K := by omega
        unfold hitsKaFrom
        rw [dif_pos hlt2T]
        rcases hwalks a (le_refl a) halt with ⟨j, hj⟩
        rw [hj]
        exact ih (a + 1) (by omega) (by omega) hb2T (fun v hv1 hv2 => hwalks v (by omega) hv2) hka
    have hinv : ∀ st : ℕ, bridgeT K + 1 ≤ st → (hst2 : st ≤ 2 * bridgeT K) →
        (τ ⟨st - 1, by unfold bridgeH; omega⟩).1 = target ∨
        ∃ k : Fin (K - 1), (τ ⟨st - 1, by unfold bridgeH; omega⟩).1 = .walk k ∧
          (st + walkCoord k) % 2 = par := by
      intro st
      induction st using Nat.strong_induction_on with
      | _ st ih =>
        intro hst1 hst2
        by_cases hbase : st = bridgeT K + 1
        · subst hbase; left
          have hidx : (⟨bridgeT K + 1 - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
              ⟨bridgeT K, by unfold bridgeH; omega⟩ := by ext; dsimp
          rw [hidx]; exact hsT1
        · have hm_ge : bridgeT K + 1 ≤ st - 1 := by omega
          have hm_lt : st - 1 < st := by omega
          have ih_m := ih (st - 1) hm_lt hm_ge (by omega)
          let m := st - 1
          have hst_eq : m + 1 = st := by omega
          have hstep := hsteps.2.1 ⟨m - 1, by unfold bridgeH; omega⟩ (by dsimp; unfold bridgeH; omega)
          have hidx : (⟨m - 1 + 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
              ⟨st - 1, by unfold bridgeH; omega⟩ := by ext; dsimp; omega
          have hmeq' : m - 1 + 1 = m := by omega
          dsimp only [bridgeTrans] at hstep
          rw [bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega), hidx, hmeq'] at hstep
          rcases ih_m with ht_m | ⟨k, hwalk_m, hpar_m⟩
          · have ht_m' : (τ ⟨m - 1, by unfold bridgeH; omega⟩).1 = target := ht_m
            rw [ht_m'] at hstep
            rcases htp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · unfold bridgeP_phase1 at hstep; dsimp only at hstep
              by_cases hpm : m % 2 = 1
              · cases hnext : (τ ⟨st - 1, by unfold bridgeH; omega⟩).1 with
                | top => left; rfl
                | walk j =>
                  by_cases hj : j = ⟨0, by omega⟩
                  · right; refine ⟨j, rfl, ?_⟩; subst hj; unfold walkCoord; dsimp only; omega
                  · exfalso; rw [hnext] at hstep
                    by_cases hact : m ≤ bridgeT K + bridgeHact K
                    · rw [if_pos hact] at hstep
                      by_cases hc : m % 2 = 1 ∧ (τ ⟨m - 1, by unfold bridgeH; omega⟩).2 = 1
                      · rw [if_pos hc] at hstep; simp [hj] at hstep
                      · rw [if_neg hc] at hstep; simp [dirac] at hstep
                    · rw [if_neg hact, if_pos hpm] at hstep; simp [hj] at hstep
                | init | bot | ka | kb | stuck | dummy =>
                  exfalso; rw [hnext] at hstep
                  by_cases hact : m ≤ bridgeT K + bridgeHact K
                  · rw [if_pos hact] at hstep
                    by_cases hc : m % 2 = 1 ∧ (τ ⟨m - 1, by unfold bridgeH; omega⟩).2 = 1
                    · rw [if_pos hc] at hstep; simp at hstep
                    · rw [if_neg hc] at hstep; simp [dirac] at hstep
                  · rw [if_neg hact, if_pos hpm] at hstep; simp at hstep
              · left
                by_cases hact : m ≤ bridgeT K + bridgeHact K
                · rw [if_pos hact, if_neg (fun hc => hpm hc.1)] at hstep
                  unfold dirac at hstep; by_contra hne; simp [hne] at hstep
                · rw [if_neg hact, if_neg hpm] at hstep
                  unfold dirac at hstep; by_contra hne; simp [hne] at hstep
            · unfold bridgeP_phase1 at hstep; dsimp only at hstep
              by_cases hpm : m % 2 = 0
              · cases hnext : (τ ⟨st - 1, by unfold bridgeH; omega⟩).1 with
                | bot => left; rfl
                | walk j =>
                  by_cases hj : j = ⟨0, by omega⟩
                  · right; refine ⟨j, rfl, ?_⟩; subst hj; unfold walkCoord; dsimp only; omega
                  · exfalso; rw [hnext] at hstep
                    by_cases hact : m ≤ bridgeT K + bridgeHact K
                    · rw [if_pos hact] at hstep
                      by_cases hc : m % 2 = 0 ∧ (τ ⟨m - 1, by unfold bridgeH; omega⟩).2 = 1
                      · rw [if_pos hc] at hstep; simp [hj] at hstep
                      · rw [if_neg hc] at hstep; simp [dirac] at hstep
                    · rw [if_neg hact, if_pos hpm] at hstep; simp [hj] at hstep
                | init | top | ka | kb | stuck | dummy =>
                  exfalso; rw [hnext] at hstep
                  by_cases hact : m ≤ bridgeT K + bridgeHact K
                  · rw [if_pos hact] at hstep
                    by_cases hc : m % 2 = 0 ∧ (τ ⟨m - 1, by unfold bridgeH; omega⟩).2 = 1
                    · rw [if_pos hc] at hstep; simp at hstep
                    · rw [if_neg hc] at hstep; simp [dirac] at hstep
                  · rw [if_neg hact, if_pos hpm] at hstep; simp at hstep
              · left
                by_cases hact : m ≤ bridgeT K + bridgeHact K
                · rw [if_pos hact, if_neg (fun hc => hpm hc.1)] at hstep
                  unfold dirac at hstep; by_contra hne; simp [hne] at hstep
                · rw [if_neg hact, if_neg hpm] at hstep
                  unfold dirac at hstep; by_contra hne; simp [hne] at hstep
          · have hwalk_m' : (τ ⟨m - 1, by unfold bridgeH; omega⟩).1 = .walk k := hwalk_m
            rw [hwalk_m'] at hstep
            unfold bridgeP_phase1 at hstep; dsimp only at hstep
            have hmove : (τ ⟨st - 1, by unfold bridgeH; omega⟩).1 = walkRight k ∨
                (τ ⟨st - 1, by unfold bridgeH; omega⟩).1 = walkLeft m k := by
              by_cases ha1 : (τ ⟨m - 1, by unfold bridgeH; omega⟩).2 = 1
              · rw [if_pos ha1] at hstep
                left; unfold dirac at hstep; by_contra hne; simp [hne] at hstep
              · rw [if_neg ha1] at hstep
                right; unfold dirac at hstep; by_contra hne; simp [hne] at hstep
            rcases hmove with hR | hL
            · unfold walkRight at hR
              by_cases hk : k.val + 1 < K - 1
              · rw [dif_pos hk] at hR
                right; refine ⟨⟨k.val + 1, hk⟩, hR, ?_⟩
                unfold walkCoord at hpar_m ⊢; dsimp only; omega
              · rw [dif_neg hk] at hR
                exfalso
                let S_t := (Finset.Icc (bridgeT K + 1) m).filter
                  (fun u => if hu : u - 1 < bridgeH K then (τ ⟨u - 1, hu⟩).1 = target else False)
                have hne_t : S_t.Nonempty := by
                  refine ⟨bridgeT K + 1, ?_⟩
                  simp only [S_t, Finset.mem_filter, Finset.mem_Icc]
                  refine ⟨⟨le_refl _, hm_ge⟩, ?_⟩
                  rw [dif_pos (by unfold bridgeH; omega)]
                  have hidx0 : (⟨bridgeT K + 1 - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
                      ⟨bridgeT K, by unfold bridgeH; omega⟩ := by ext; dsimp
                  rw [hidx0]; exact hsT1
                let u := S_t.max' hne_t
                have hu_mem : u ∈ S_t := Finset.max'_mem S_t hne_t
                have hu_ge : bridgeT K + 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu_mem).1).1
                have hu_le : u ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu_mem).1).2
                have hu_eq : (τ ⟨u - 1, by unfold bridgeH; omega⟩).1 = target := by
                  have h := (Finset.mem_filter.mp hu_mem).2
                  rwa [dif_pos (by unfold bridgeH; omega)] at h
                have hu_lt : u < m := by
                  by_contra hge
                  have hidx_um : (⟨u - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
                      ⟨m - 1, by unfold bridgeH; omega⟩ := by ext; dsimp; omega
                  rw [hidx_um] at hu_eq; rw [hu_eq] at hwalk_m'
                  rcases htp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact BridgeState.noConfusion hwalk_m'
                have hall_walk : ∀ v, u + 1 ≤ v → (hv2 : v ≤ m) →
                    ∃ j, (τ ⟨v - 1, by unfold bridgeH; omega⟩).1 = .walk j := by
                  intro v hv1 hv2
                  have hnot_t : (τ ⟨v - 1, by unfold bridgeH; omega⟩).1 ≠ target := by
                    intro htv
                    have hv_mem : v ∈ S_t := by
                      simp only [S_t, Finset.mem_filter, Finset.mem_Icc]
                      refine ⟨⟨by omega, hv2⟩, ?_⟩
                      rwa [dif_pos (by unfold bridgeH; omega)]
                    have hle_u := Finset.le_max' S_t v hv_mem; omega
                  rcases ih v (by omega) (by omega) (by omega) with htv | ⟨j, hj, _⟩
                  · exact absurd htv hnot_t
                  · exact ⟨j, hj⟩
                have hstep_u := hsteps.2.1 ⟨u - 1, by unfold bridgeH; omega⟩ (by dsimp; unfold bridgeH; omega)
                have hidx_u : (⟨u - 1 + 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
                    ⟨u, by unfold bridgeH; omega⟩ := by ext; dsimp; omega
                have hueq' : u - 1 + 1 = u := by omega
                dsimp only [bridgeTrans] at hstep_u
                rw [bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega), hidx_u, hueq', hu_eq] at hstep_u
                have hu_next_walk : (τ ⟨u, by unfold bridgeH; omega⟩).1 = .walk ⟨0, by omega⟩ := by
                  rcases hall_walk (u + 1) (le_refl _) (by omega) with ⟨j, hj⟩
                  have hj' : (τ ⟨u, by unfold bridgeH; omega⟩).1 = .walk j := by
                    have : (⟨u + 1 - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
                        ⟨u, by unfold bridgeH; omega⟩ := by ext; dsimp
                    rwa [this] at hj
                  rw [hj'] at hstep_u ⊢
                  rcases htp with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · unfold bridgeP_phase1 at hstep_u; dsimp only at hstep_u
                    by_contra hne
                    have hne' : j ≠ ⟨0, by omega⟩ := fun heq => hne (by rw [heq])
                    by_cases hact : u ≤ bridgeT K + bridgeHact K
                    · rw [if_pos hact] at hstep_u
                      by_cases hc : u % 2 = 1 ∧ (τ ⟨u - 1, by unfold bridgeH; omega⟩).2 = 1
                      · rw [if_pos hc] at hstep_u; simp [hne'] at hstep_u
                      · rw [if_neg hc] at hstep_u; simp [dirac] at hstep_u
                    · rw [if_neg hact] at hstep_u
                      by_cases hp : u % 2 = 1
                      · rw [if_pos hp] at hstep_u; simp [hne'] at hstep_u
                      · rw [if_neg hp] at hstep_u; simp [dirac] at hstep_u
                  · unfold bridgeP_phase1 at hstep_u; dsimp only at hstep_u
                    by_contra hne
                    have hne' : j ≠ ⟨0, by omega⟩ := fun heq => hne (by rw [heq])
                    by_cases hact : u ≤ bridgeT K + bridgeHact K
                    · rw [if_pos hact] at hstep_u
                      by_cases hc : u % 2 = 0 ∧ (τ ⟨u - 1, by unfold bridgeH; omega⟩).2 = 1
                      · rw [if_pos hc] at hstep_u; simp [hne'] at hstep_u
                      · rw [if_neg hc] at hstep_u; simp [dirac] at hstep_u
                    · rw [if_neg hact] at hstep_u
                      by_cases hp : u % 2 = 0
                      · rw [if_pos hp] at hstep_u; simp [hne'] at hstep_u
                      · rw [if_neg hp] at hstep_u; simp [dirac] at hstep_u
                have hhit : hitsKaFrom τ (u + 1) = true := by
                  apply hmk_hits (u + 1) m (by omega) (by omega) hall_walk
                  have hidx_m : (⟨m, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
                      ⟨st - 1, by unfold bridgeH; omega⟩ := by ext; dsimp
                  rw [hidx_m]; exact hR
                let h_u : Fin (bridgeH K) := ⟨u - 1, by unfold bridgeH; omega⟩
                have hA3_u := hA3 h_u (by dsimp [h_u]; omega) (by dsimp [h_u]; omega)
                apply hA3_u
                unfold eventEh
                have hhu : h_u.val + 1 < bridgeH K := by dsimp [h_u]; unfold bridgeH; omega
                rw [dif_pos hhu, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · rcases htp with ⟨rfl, _⟩ | ⟨rfl, _⟩; left; exact hu_eq; right; exact hu_eq
                · have : (⟨h_u.val + 1, hhu⟩ : Fin (bridgeH K)) =
                      ⟨u, by unfold bridgeH; omega⟩ := by ext; dsimp [h_u]; omega
                  rw [this]; exact hu_next_walk
                · have hval_u : h_u.val + 2 = u + 1 := by dsimp [h_u]; omega
                  rw [hval_u]; exact hhit
            · unfold walkLeft at hL
              by_cases hk0 : k.val = 0
              · rw [dif_pos hk0] at hL
                rcases htp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have hpar1 : (m + 1) % 2 = 1 := by unfold walkCoord at hpar_m; omega
                  rw [if_pos hpar1] at hL; left; exact hL
                · have hpar0 : ¬ (m + 1) % 2 = 1 := by unfold walkCoord at hpar_m; omega
                  rw [if_neg hpar0] at hL; left; exact hL
              · rw [dif_neg hk0] at hL
                right; refine ⟨⟨k.val - 1, by omega⟩, hL, ?_⟩
                unfold walkCoord at hpar_m ⊢; dsimp only; omega
    have hs2T : (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 = target := by
      have hmem : (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 = .top ∨
          (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 = .bot ∨
          (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 = .dummy := by
        by_contra hc; push_neg at hc; exact hc.2.2 (hA2 hc.1 hc.2.1)
      rcases hinv (2 * bridgeT K) (by omega) (le_refl _) with ht | ⟨k, hwk, _⟩
      · exact ht
      · rcases hmem with h | h | h <;> (rw [h] at hwk; exact BridgeState.noConfusion hwk)
    have hs2T1 : (τ ⟨2 * bridgeT K, by unfold bridgeH; omega⟩).1 = target := by
      have hstep := hsteps.2.1 ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩ (by dsimp; unfold bridgeH; omega)
      have hidx : (⟨2 * bridgeT K - 1 + 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
          ⟨2 * bridgeT K, by unfold bridgeH; omega⟩ := by ext; dsimp; omega
      dsimp only [bridgeTrans] at hstep
      rw [bridgeP_stage2T hK lam _ (by dsimp; omega), hidx, hs2T] at hstep
      rcases htp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        (unfold dirac at hstep; by_contra hne; simp [hne] at hstep)
    exact hsame_eq (hs2_eq.trans hs2T1.symm)
  rcases hs2 with htop2 | hbot2 | hdummy2
  · exact hhighway .top 1 (Or.inl ⟨rfl, rfl⟩) htop2
  · exact hhighway .bot 0 (Or.inr ⟨rfl, rfl⟩) hbot2
  · have hdummy_all : ∀ (st : ℕ), 2 ≤ st → (hst2 : st ≤ 2 * bridgeT K + 1) →
        (τ ⟨st - 1, by unfold bridgeH; omega⟩).1 = .dummy := by
      intro st
      induction st with
      | zero => intro h1; omega
      | succ m ih =>
        intro hst1 hst2
        by_cases hm : m = 1
        · subst hm; exact hdummy2
        · have ihm := ih (by omega) (by omega)
          have hstep := hsteps.2.1 ⟨m - 1, by unfold bridgeH; omega⟩ (by dsimp; unfold bridgeH; omega)
          have hidx : (⟨m - 1 + 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
              ⟨m, by unfold bridgeH; omega⟩ := by ext; dsimp; omega
          dsimp only [bridgeTrans] at hstep
          rw [hidx, ihm] at hstep
          have hP_dummy : ∀ h' : Fin (bridgeH K), 2 ≤ h'.val + 1 →
              bridgeP K hK lam h' .dummy (τ h').2 (τ ⟨m, by unfold bridgeH; omega⟩).1 =
              dirac .dummy (τ ⟨m, by unfold bridgeH; omega⟩).1 := by
            intro h' hh'
            by_cases hltT : h'.val + 1 < bridgeT K
            · rw [bridgeP_phase0 hK lam h' hh' hltT]
            · by_cases heqT : h'.val + 1 = bridgeT K
              · rw [bridgeP_stageT hK lam h' heqT]
              · by_cases hlt2T : h'.val + 1 < 2 * bridgeT K
                · rw [bridgeP_phase1_eq hK lam h' (by omega) hlt2T]; rfl
                · by_cases heq2T : h'.val + 1 = 2 * bridgeT K
                  · rw [bridgeP_stage2T hK lam h' heq2T]
                  · rw [bridgeP_phase2 hK lam h' (by omega)]
          rw [hP_dummy ⟨m - 1, by unfold bridgeH; omega⟩ (by dsimp; omega)] at hstep
          have hm1 : (⟨m + 1 - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
              ⟨m, by unfold bridgeH; omega⟩ := by ext; dsimp
          rw [hm1]
          unfold dirac at hstep; by_contra hne; simp [hne] at hstep
    have hs2T1 := hdummy_all (2 * bridgeT K + 1) (by omega) (le_refl _)
    have hidx : (⟨2 * bridgeT K + 1 - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) =
        ⟨2 * bridgeT K, by unfold bridgeH; omega⟩ := by ext; dsimp
    rw [hidx] at hs2T1
    exact hsame_eq (hdummy2.trans hs2T1.symm)

-- Lemma 2.2: Exact Disagreement Probability Under μ
lemma lemma2_2_disagreement_prob {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {Cscale : ℝ} (hC : 1 ≤ Cscale) :
    (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
        if totalReward (bridgeRew1 K lam hlam) τ ≠ totalReward (bridgeRew2 K lam hlam) τ
        then trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ else 0) ≤
      2 / ((K : ℝ) * lam * Cscale) := by
  have hTge := bridgeT_ge K hK
  have hCpos : 0 < Cscale := by linarith
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hlam_pos : 0 < lam := by linarith
  let P := bridgeTrans K hK lam hlam
  let μ := bridgeMu K Cscale hC
  let phase1Idx : Finset (Fin (bridgeH K)) :=
    Finset.univ.filter (fun h => bridgeT K + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 2 * bridgeT K - 1)
  have hpoint : ∀ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
      (if totalReward (bridgeRew1 K lam hlam) τ ≠ totalReward (bridgeRew2 K lam hlam) τ
        then trajProb .init P μ.toHist τ else 0) ≤
      (if (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 ≠ .top ∧
          (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 ≠ .bot ∧
          (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 ≠ .dummy then trajProb .init P μ.toHist τ else 0) +
      (if (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 ≠ .top ∧
          (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 ≠ .bot ∧
          (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 ≠ .dummy then trajProb .init P μ.toHist τ else 0) +
      ∑ h ∈ phase1Idx,
        if eventEh hK h τ = true then trajProb .init P μ.toHist τ else 0 := by
    intro τ
    have hnn := trajProb_nonneg .init P μ.toHist τ
    have h1nn : 0 ≤ (if (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 ≠ .top ∧
        (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 ≠ .bot ∧
        (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 ≠ .dummy then trajProb .init P μ.toHist τ else 0) := by
      split_ifs <;> linarith
    have h2nn : 0 ≤ (if (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 ≠ .top ∧
        (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 ≠ .bot ∧
        (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 ≠ .dummy then trajProb .init P μ.toHist τ else 0) := by
      split_ifs <;> linarith
    have h3nn : 0 ≤ ∑ h ∈ phase1Idx,
        if eventEh hK h τ = true then trajProb .init P μ.toHist τ else 0 :=
      Finset.sum_nonneg (fun h _ => by split_ifs <;> linarith)
    by_cases hdiff : totalReward (bridgeRew1 K lam hlam) τ ≠ totalReward (bridgeRew2 K lam hlam) τ
    · rw [if_pos hdiff]
      rcases eq_or_lt_of_le hnn with hzero | hpos
      · have hzero' : trajProb .init P μ.toHist τ = 0 := hzero.symm
        linarith
      · have hinc := bridge_disagreement_inclusion hK hlam hC hpos hdiff
        dsimp only at hinc
        rcases hinc with hA1 | hA2 | ⟨h, hh1, hh2, hev⟩
        · rw [if_pos hA1]; linarith
        · rw [if_pos hA2]; linarith
        · have hmem : h ∈ phase1Idx := by
            simp only [phase1Idx, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hh1, hh2⟩
          have hle := Finset.single_le_sum
            (f := fun h : Fin (bridgeH K) =>
              if eventEh hK h τ = true then trajProb .init P μ.toHist τ else 0)
            (fun h' _ => by dsimp only; split_ifs <;> linarith) hmem
          dsimp only at hle
          rw [if_pos hev] at hle
          linarith
    · rw [if_neg hdiff]; linarith
  have hA12 : ∀ (h : Fin (bridgeH K)), bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K →
      (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
        if (τ h).1 ≠ .top ∧ (τ h).1 ≠ .bot ∧ (τ h).1 ≠ .dummy then trajProb .init P μ.toHist τ else 0) =
      (K : ℝ) * bridgeR K lam / Cscale := by
    intro h hh1 hh2
    have hcomp : (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
          if (τ h).1 ≠ .top ∧ (τ h).1 ≠ .bot ∧ (τ h).1 ≠ .dummy then trajProb .init P μ.toHist τ else 0) =
        1 - occState .init P μ.toHist h .top - occState .init P μ.toHist h .bot -
            occState .init P μ.toHist h .dummy := by
      have htot : (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
            if (τ h).1 ≠ .top ∧ (τ h).1 ≠ .bot ∧ (τ h).1 ≠ .dummy then trajProb .init P μ.toHist τ else 0) +
          occState .init P μ.toHist h .top + occState .init P μ.toHist h .bot +
          occState .init P μ.toHist h .dummy = 1 := by
        unfold occState
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← sum_trajProb_eq_one .init P μ.toHist]
        apply Finset.sum_congr rfl; intro τ _
        cases (τ h).1 <;> simp
      linarith
    rw [hcomp, lemma2_1_mu_stationarity hK hlam hC h .top,
        lemma2_1_mu_stationarity hK hlam hC h .bot,
        lemma2_1_mu_stationarity hK hlam hC h .dummy]
    rw [bridgeMuTargetOcc_phase1 lam Cscale hh1 hh2 .top,
        bridgeMuTargetOcc_phase1 lam Cscale hh1 hh2 .bot,
        bridgeMuTargetOcc_phase1 lam Cscale hh1 hh2 .dummy]
    have hCne : Cscale ≠ 0 := by linarith
    by_cases hpar : (h.val + 1) % 2 = 1
    · rw [if_pos hpar, if_pos hpar]; field_simp; ring
    · rw [if_neg hpar, if_neg hpar]; field_simp; ring
  have hEh : ∀ h ∈ phase1Idx,
      (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
        if eventEh hK h τ = true then trajProb .init P μ.toHist τ else 0) ≤
      bridgeR K lam / (2 * (K : ℝ) * Cscale) := by
    intro h hh_mem
    simp only [phase1Idx, Finset.mem_filter, Finset.mem_univ, true_and] at hh_mem
    rcases hh_mem with ⟨hh1, hh2⟩
    have hh_lt : h.val + 1 < bridgeH K := by unfold bridgeH; omega
    let st := h.val + 2
    have hst1 : bridgeT K + 1 ≤ st := by omega
    have hst2 : st ≤ 2 * bridgeT K := by omega
    let g : Hist (BridgeState K) (Fin 3) (st - 1) → ℝ :=
      fun hist =>
        if ((hist.1 ⟨h.val, by omega⟩).1 = .top ∨ (hist.1 ⟨h.val, by omega⟩).1 = .bot) ∧
           hist.2 = .walk ⟨0, by omega⟩
        then 1 else 0
    have hrew : (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
          if eventEh hK h τ = true then trajProb .init P μ.toHist τ else 0) =
        ∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
          trajProb .init P μ.toHist τ *
            (g (trajHist τ ⟨st - 1, by unfold bridgeH; omega⟩) *
              if hitsKaFrom τ st = true then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl; intro τ _
      unfold eventEh
      simp only [dif_pos hh_lt, Bool.and_eq_true, decide_eq_true_eq]
      dsimp only [g, trajHist, trajPrefix]
      have hs_eq : (τ ⟨st - 1, by unfold bridgeH; omega⟩).1 =
          (τ ⟨h.val + 1, hh_lt⟩).1 := by
        have : (⟨st - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) = ⟨h.val + 1, hh_lt⟩ := by
          ext; dsimp [st]
        rw [this]
      rw [hs_eq]
      by_cases hcond : ((τ h).1 = .top ∨ (τ h).1 = .bot) ∧
          (τ ⟨h.val + 1, hh_lt⟩).1 = .walk ⟨0, by omega⟩
      · have hcond' : ((τ ⟨h.val, by omega⟩).1 = .top ∨ (τ ⟨h.val, by omega⟩).1 = .bot) ∧
            (τ ⟨h.val + 1, hh_lt⟩).1 = .walk ⟨0, by omega⟩ := hcond
        by_cases hhit : hitsKaFrom τ st = true
        · rw [if_pos ⟨hcond, hhit⟩, if_pos hcond', if_pos hhit]; ring
        · rw [if_neg (fun hc => hhit hc.2), if_pos hcond', if_neg hhit]; ring
      · have hcond' : ¬ (((τ ⟨h.val, by omega⟩).1 = .top ∨ (τ ⟨h.val, by omega⟩).1 = .bot) ∧
            (τ ⟨h.val + 1, hh_lt⟩).1 = .walk ⟨0, by omega⟩) := hcond
        rw [if_neg (fun hc => hcond hc.1), if_neg hcond']; ring
    rw [hrew, expect_hitsKaFrom_eq hK hlam hC st hst1 hst2 g]
    have hhar : hitKaProb K hK st (.walk ⟨0, by omega⟩) ≤ 1 / (K : ℝ) := by
      have h1 := hitKaProb_le_harmonic hK st (.walk ⟨0, by omega⟩)
      simpa [walkHarmonic, walkCoord] using h1
    have hle1 : (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
          trajProb .init P μ.toHist τ *
            (g (trajHist τ ⟨st - 1, by unfold bridgeH; omega⟩) *
              hitKaProb K hK st (τ ⟨st - 1, by unfold bridgeH; omega⟩).1)) ≤
        (1 / (K : ℝ)) * ∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
          trajProb .init P μ.toHist τ *
            ((if (τ h).1 = .top ∨ (τ h).1 = .bot then (1 : ℝ) else 0) *
             (if (τ ⟨h.val + 1, hh_lt⟩).1 = .walk ⟨0, by omega⟩ then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro τ _
      have hnn := trajProb_nonneg .init P μ.toHist τ
      dsimp only [g, trajHist, trajPrefix]
      have hs_eq : (τ ⟨st - 1, by unfold bridgeH; omega⟩).1 =
          (τ ⟨h.val + 1, hh_lt⟩).1 := by
        have : (⟨st - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)) = ⟨h.val + 1, hh_lt⟩ := by
          ext; dsimp [st]
        rw [this]
      rw [hs_eq]
      by_cases h1 : (τ h).1 = .top ∨ (τ h).1 = .bot
      · by_cases h2 : (τ ⟨h.val + 1, hh_lt⟩).1 = .walk ⟨0, by omega⟩
        · have h1' : (τ ⟨h.val, by omega⟩).1 = .top ∨ (τ ⟨h.val, by omega⟩).1 = .bot := h1
          rw [if_pos ⟨h1', h2⟩, if_pos h1, if_pos h2, h2]
          nlinarith
        · have hnot : ¬ (((τ ⟨h.val, by omega⟩).1 = .top ∨ (τ ⟨h.val, by omega⟩).1 = .bot) ∧
              (τ ⟨h.val + 1, hh_lt⟩).1 = .walk ⟨0, by omega⟩) := fun hc => h2 hc.2
          rw [if_neg hnot, if_neg h2]; simp
      · have hnot : ¬ (((τ ⟨h.val, by omega⟩).1 = .top ∨ (τ ⟨h.val, by omega⟩).1 = .bot) ∧
            (τ ⟨h.val + 1, hh_lt⟩).1 = .walk ⟨0, by omega⟩) := fun hc => h1 hc.1
        rw [if_neg hnot, if_neg h1]; simp
    let g_hy : (Fin (h.val + 1) → BridgeState K × Fin 3) → ℝ :=
      fun p => if (p (Fin.last h.val)).1 = .top ∨ (p (Fin.last h.val)).1 = .bot then 1 else 0
    have htrans := expect_step_trans .init P μ.toHist h hh_lt g_hy
      (fun s' => if s' = .walk ⟨0, by omega⟩ then 1 else 0)
    have hprob_eq : (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
          trajProb .init P μ.toHist τ *
            ((if (τ h).1 = .top ∨ (τ h).1 = .bot then (1 : ℝ) else 0) *
             (if (τ ⟨h.val + 1, hh_lt⟩).1 = .walk ⟨0, by omega⟩ then (1 : ℝ) else 0))) =
        bridgeR K lam / (2 * Cscale) := by
      have hrewrite : (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
            trajProb .init P μ.toHist τ *
              ((if (τ h).1 = .top ∨ (τ h).1 = .bot then (1 : ℝ) else 0) *
               (if (τ ⟨h.val + 1, hh_lt⟩).1 = .walk ⟨0, by omega⟩ then (1 : ℝ) else 0))) =
          ∑ τ, trajProb .init P μ.toHist τ *
            (g_hy (trajPrefix (h.val + 1) (le_of_lt hh_lt) τ) *
              (if (τ ⟨h.val + 1, hh_lt⟩).1 = .walk ⟨0, by omega⟩ then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl; intro τ _; rfl
      rw [hrewrite, htrans]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsa := expect_sa_eq_sum_occSA .init P μ.toHist h
        (fun s a => (if s = .top ∨ s = .bot then (1 : ℝ) else 0) * P.P h s a (.walk ⟨0, by omega⟩))
      have hlhs_sa : (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
            trajProb .init P μ.toHist τ *
              (g_hy (trajPrefix (h.val + 1) (le_of_lt hh_lt) τ) * P.P h (τ h).1 (τ h).2 (.walk ⟨0, by omega⟩))) =
          ∑ τ, trajProb .init P μ.toHist τ *
            ((if (τ h).1 = .top ∨ (τ h).1 = .bot then (1 : ℝ) else 0) *
              P.P h (τ h).1 (τ h).2 (.walk ⟨0, by omega⟩)) := by
        apply Finset.sum_congr rfl; intro τ _; rfl
      rw [hlhs_sa, hsa, bridgeState_sum]
      have hzero_s : ∀ s : BridgeState K, s ≠ .top → s ≠ .bot →
          ∑ a : Fin 3, occSA .init P μ.toHist h s a *
            ((if s = .top ∨ s = .bot then (1 : ℝ) else 0) * P.P h s a (.walk ⟨0, by omega⟩)) = 0 := by
        intro s ht hb; simp [ht, hb]
      rw [hzero_s .init (by intro hc; cases hc) (by intro hc; cases hc),
          hzero_s .ka (by intro hc; cases hc) (by intro hc; cases hc),
          hzero_s .kb (by intro hc; cases hc) (by intro hc; cases hc),
          hzero_s .stuck (by intro hc; cases hc) (by intro hc; cases hc),
          hzero_s .dummy (by intro hc; cases hc) (by intro hc; cases hc)]
      have hzero_w : ∑ k : Fin (K - 1), ∑ a : Fin 3, occSA .init P μ.toHist h (.walk k) a *
          ((if BridgeState.walk k = .top ∨ BridgeState.walk k = .bot then (1 : ℝ) else 0) *
            P.P h (.walk k) a (.walk ⟨0, by omega⟩)) = 0 :=
        Finset.sum_eq_zero (fun k _ => hzero_s (.walk k) (by intro hc; cases hc) (by intro hc; cases hc))
      rw [hzero_w]
      simp only [true_or, or_true, ↓reduceIte, one_mul, add_zero, zero_add]
      have hpull : ∀ s : BridgeState K,
          ∑ a : Fin 3, occSA .init P μ.toHist h s a * P.P h s a (.walk ⟨0, by omega⟩) =
          occState .init P μ.toHist h s *
            ∑ a : Fin 3, μ.prob h s a * P.P h s a (.walk ⟨0, by omega⟩) := by
        intro s; simp_rw [occSA_markov_eq, mul_assoc, ← Finset.mul_sum]
      rw [hpull .top, hpull .bot]
      have hpos_h : 0 < h.val := by omega
      rw [bridgeMu_step_sum hK hlam hC h hpos_h .top,
          bridgeMu_step_sum hK hlam hC h hpos_h .bot]
      rw [lemma2_1_mu_stationarity hK hlam hC h .top,
          lemma2_1_mu_stationarity hK hlam hC h .bot]
      rw [bridgeMuTargetOcc_phase1 lam Cscale hh1 (by omega) .top,
          bridgeMuTargetOcc_phase1 lam Cscale hh1 (by omega) .bot]
      rw [bridgeP_phase1_eq hK lam h hh1 (by omega),
          bridgeP_phase1_eq hK lam h hh1 (by omega),
          bridgeP_phase1_eq hK lam h hh1 (by omega),
          bridgeP_phase1_eq hK lam h hh1 (by omega)]
      have hdenom_top : 1 - (K : ℝ) * bridgeR K lam ≠ 0 := by
        linarith [bridge_one_sub_KR_ge hK hlam]
      have hdenom_bot : 1 - (K : ℝ) * bridgeR K lam + bridgeR K lam ≠ 0 := by
        linarith [bridge_one_sub_KR_ge hK hlam, bridgeR_pos hK hlam]
      have hCne : Cscale ≠ 0 := by linarith
      have hwt : (BridgeState.walk (K := K) ⟨0, by omega⟩) ≠ .top := by intro hc; cases hc
      have hwb : (BridgeState.walk (K := K) ⟨0, by omega⟩) ≠ .bot := by intro hc; cases hc
      unfold bridgeP_phase1 bridgeRtop bridgeRbot dirac; dsimp only
      by_cases hpar : (h.val + 1) % 2 = 1
      · have hne0 : (1 : ℕ) ≠ 0 := by decide
        by_cases hact : h.val + 1 ≤ bridgeT K + bridgeHact K
        · simp only [hpar, hne0, hact, hwt, hwb, ↓reduceIte, Fin.isValue,
            Fin.reduceEq, and_false, and_true]
          field_simp; ring
        · simp only [hpar, hne0, hact, hwt, hwb, ↓reduceIte]
          field_simp; ring
      · have hpar0 : (h.val + 1) % 2 = 0 := by omega
        have hne1 : (0 : ℕ) ≠ 1 := by decide
        by_cases hact : h.val + 1 ≤ bridgeT K + bridgeHact K
        · simp only [hpar0, hne1, hact, hwt, hwb, ↓reduceIte, Fin.isValue,
            Fin.reduceEq, and_false, and_true]
          field_simp; ring
        · simp only [hpar0, hne1, hact, hwt, hwb, ↓reduceIte]
          field_simp; ring
    calc (∑ τ, trajProb .init P μ.toHist τ *
            (g (trajHist τ ⟨st - 1, by unfold bridgeH; omega⟩) *
              hitKaProb K hK st (τ ⟨st - 1, by unfold bridgeH; omega⟩).1))
        ≤ (1 / (K : ℝ)) * (bridgeR K lam / (2 * Cscale)) := by rw [← hprob_eq]; exact hle1
      _ = bridgeR K lam / (2 * (K : ℝ) * Cscale) := by ring
  have hcard_p1 : (phase1Idx.card : ℝ) ≤ (bridgeT K : ℝ) := by
    have hc : phase1Idx.card ≤ bridgeT K := by
      have hsub : phase1Idx ⊆ (Finset.Ico (bridgeT K) (2 * bridgeT K)).attach.image
          (fun x => ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; unfold bridgeH; omega⟩) := by
        intro h hh
        simp only [phase1Idx, Finset.mem_filter, Finset.mem_univ, true_and] at hh
        simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
        exact ⟨h.val, ⟨by omega, by omega⟩, trivial, by ext; rfl⟩
      calc phase1Idx.card ≤ ((Finset.Ico (bridgeT K) (2 * bridgeT K)).attach.image _).card := Finset.card_le_card hsub
        _ ≤ (Finset.Ico (bridgeT K) (2 * bridgeT K)).attach.card := Finset.card_image_le
        _ = bridgeT K := by rw [Finset.card_attach, Nat.card_Ico]; omega
    exact_mod_cast hc
  have htot : (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
        if totalReward (bridgeRew1 K lam hlam) τ ≠ totalReward (bridgeRew2 K lam hlam) τ
        then trajProb .init P μ.toHist τ else 0) ≤
      (K : ℝ) * bridgeR K lam / Cscale +
      (K : ℝ) * bridgeR K lam / Cscale +
      (bridgeT K : ℝ) * (bridgeR K lam / (2 * (K : ℝ) * Cscale)) := by
    calc (∑ τ, if totalReward (bridgeRew1 K lam hlam) τ ≠ totalReward (bridgeRew2 K lam hlam) τ
            then trajProb .init P μ.toHist τ else 0)
        ≤ ∑ τ, ((if (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 ≠ .top ∧
              (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 ≠ .bot ∧
              (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 ≠ .dummy then trajProb .init P μ.toHist τ else 0) +
            (if (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 ≠ .top ∧
              (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 ≠ .bot ∧
              (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 ≠ .dummy then trajProb .init P μ.toHist τ else 0) +
            ∑ h ∈ phase1Idx,
              if eventEh hK h τ = true then trajProb .init P μ.toHist τ else 0) :=
          Finset.sum_le_sum (fun τ _ => hpoint τ)
      _ = (∑ τ, if (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 ≠ .top ∧
              (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 ≠ .bot ∧
              (τ ⟨bridgeT K, by unfold bridgeH; omega⟩).1 ≠ .dummy then trajProb .init P μ.toHist τ else 0) +
          (∑ τ, if (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 ≠ .top ∧
              (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 ≠ .bot ∧
              (τ ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩).1 ≠ .dummy then trajProb .init P μ.toHist τ else 0) +
          ∑ h ∈ phase1Idx, ∑ τ,
              if eventEh hK h τ = true then trajProb .init P μ.toHist τ else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ (K : ℝ) * bridgeR K lam / Cscale +
          (K : ℝ) * bridgeR K lam / Cscale +
          ∑ _h ∈ phase1Idx, (bridgeR K lam / (2 * (K : ℝ) * Cscale)) := by
          rw [hA12 ⟨bridgeT K, by unfold bridgeH; omega⟩ (by dsimp; omega) (by dsimp; omega),
              hA12 ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩ (by dsimp; omega) (by dsimp; omega)]
          gcongr with h hh
          exact hEh h hh
      _ ≤ (K : ℝ) * bridgeR K lam / Cscale +
          (K : ℝ) * bridgeR K lam / Cscale +
          (bridgeT K : ℝ) * (bridgeR K lam / (2 * (K : ℝ) * Cscale)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hr_nn : 0 ≤ bridgeR K lam / (2 * (K : ℝ) * Cscale) := by
            have := bridgeR_pos hK hlam; positivity
          nlinarith
  have halg : (K : ℝ) * bridgeR K lam / Cscale +
      (K : ℝ) * bridgeR K lam / Cscale +
      (bridgeT K : ℝ) * (bridgeR K lam / (2 * (K : ℝ) * Cscale)) ≤
      2 / ((K : ℝ) * lam * Cscale) := by
    have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
    have hT_eq : (bridgeT K : ℝ) = 2 * (K : ℝ) ^ 2 + 2 * (K : ℝ) + 4 := by
      unfold bridgeT bridgeHact bridgeHbuf; push_cast; ring
    rw [hT_eq]
    unfold bridgeR
    have hdenom : 0 < 4 * (K : ℝ) ^ 3 * lam * Cscale := by positivity
    have hlhs : (K : ℝ) * (1 / (2 * (K : ℝ) ^ 2 * lam)) / Cscale +
        (K : ℝ) * (1 / (2 * (K : ℝ) ^ 2 * lam)) / Cscale +
        (2 * (K : ℝ) ^ 2 + 2 * (K : ℝ) + 4) *
          (1 / (2 * (K : ℝ) ^ 2 * lam) / (2 * (K : ℝ) * Cscale)) =
        (6 * (K : ℝ) ^ 2 + 2 * (K : ℝ) + 4) / (4 * (K : ℝ) ^ 3 * lam * Cscale) := by
      field_simp; ring
    have hrhs : 2 / ((K : ℝ) * lam * Cscale) =
        (8 * (K : ℝ) ^ 2) / (4 * (K : ℝ) ^ 3 * lam * Cscale) := by
      field_simp; ring
    rw [hlhs, hrhs, div_le_div_iff_of_pos_right hdenom]
    nlinarith
  exact le_trans htot halg

-- Lemma 2.5 (Pointwise Sum Identity)
lemma lemma2_5_pointwise_sum {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (τ : Traj (bridgeH K) (BridgeState K) (Fin 3)) :
    totalReward (bridgeRew1 K lam hlam) τ + totalReward (bridgeRew2 K lam hlam) τ ≤
      2 * ((bridgeT K : ℝ) - 1) + 2 * (bridgeT K : ℝ) * bridgeGamma K lam := by
  have hTge := bridgeT_ge K hK
  have hg := bridgeGamma_pos (K := K) hlam
  unfold totalReward
  rw [← Finset.sum_add_distrib]
  let T := bridgeT K
  let bound : Fin (bridgeH K) → ℝ := fun h =>
    let st := h.val + 1
    if st = 1 ∨ st = 3 * T then 0
    else if st ≤ T then 1
    else if st ≤ 2 * T then 2 * bridgeGamma K lam
    else 1
  have hterm : ∀ h : Fin (bridgeH K),
      (bridgeRew1 K lam hlam).r h (τ h).1 (τ h).2 +
        (bridgeRew2 K lam hlam).r h (τ h).1 (τ h).2 ≤ bound h := by
    intro h
    dsimp only [bridgeRew1, bridgeRew2, bound, T]
    by_cases h1 : h.val + 1 = 1 ∨ h.val + 1 = 3 * bridgeT K
    · rw [if_pos h1, if_pos h1, if_pos h1]; linarith
    · rw [if_neg h1, if_neg h1, if_neg h1]
      by_cases hleT : h.val + 1 ≤ bridgeT K
      · rw [if_pos hleT, if_pos hleT, if_pos hleT]; cases (τ h).1 <;> simp
      · rw [if_neg hleT, if_neg hleT, if_neg hleT]
        by_cases hle2T : h.val + 1 ≤ 2 * bridgeT K
        · rw [if_pos hle2T, if_pos hle2T, if_pos hle2T]; split_ifs <;> linarith
        · rw [if_neg hle2T, if_neg hle2T, if_neg hle2T]; cases (τ h).1 <;> simp
  calc ∑ h : Fin (bridgeH K),
          ((bridgeRew1 K lam hlam).r h (τ h).1 (τ h).2 +
            (bridgeRew2 K lam hlam).r h (τ h).1 (τ h).2)
      ≤ ∑ h : Fin (bridgeH K), bound h := Finset.sum_le_sum (fun h _ => hterm h)
    _ = 2 * ((bridgeT K : ℝ) - 1) + 2 * (bridgeT K : ℝ) * bridgeGamma K lam := by
        have hsplit : ∀ h : Fin (bridgeH K), bound h =
            (if 2 ≤ h.val + 1 ∧ h.val + 1 ≤ T then (1 : ℝ) else 0) +
            (if T + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 2 * T then 2 * bridgeGamma K lam else 0) +
            (if 2 * T + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 3 * T - 1 then (1 : ℝ) else 0) := by
          intro h
          dsimp only [bound, T]
          have hlt := h.isLt; unfold bridgeH at hlt
          by_cases h1 : h.val + 1 = 1 ∨ h.val + 1 = 3 * bridgeT K
          · rw [if_pos h1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
          · rw [if_neg h1]
            by_cases hleT : h.val + 1 ≤ bridgeT K
            · rw [if_pos hleT, if_pos (by omega), if_neg (by omega), if_neg (by omega)]; ring
            · rw [if_neg hleT]
              by_cases hle2T : h.val + 1 ≤ 2 * bridgeT K
              · rw [if_pos hle2T, if_neg (by omega), if_pos (by omega), if_neg (by omega)]; ring
              · rw [if_neg hle2T, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard_Ico : ∀ a b : ℕ, b ≤ bridgeH K →
            (Finset.univ.filter (fun h : Fin (bridgeH K) => a + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ b)).card = b - a := by
          intro a b hb
          have hbij : Finset.univ.filter (fun h : Fin (bridgeH K) => a + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ b) =
              (Finset.Ico a b).attach.image
                (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hb⟩) := by
            ext h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
            constructor
            · intro hc; exact ⟨h.val, ⟨by omega, by omega⟩, by ext; rfl⟩
            · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; dsimp; omega
          rw [hbij, Finset.card_image_of_injective]
          · rw [Finset.card_attach, Nat.card_Ico]
          · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
        have hc1 := hcard_Ico 1 T (by unfold bridgeH T; omega)
        have hc2 := hcard_Ico T (2 * T) (by unfold bridgeH T; omega)
        have hc3 := hcard_Ico (2 * T) (3 * T - 1) (by unfold bridgeH T; omega)
        rw [hc1, hc2, hc3]
        have hsub1 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ T)]; simp
        have hsub2 : ((2 * T - T : ℕ) : ℝ) = (T : ℝ) := by
          have : 2 * T - T = T := by omega
          rw [this]
        have hsub3 : ((3 * T - 1 - 2 * T : ℕ) : ℝ) = (T : ℝ) - 1 := by
          have : 3 * T - 1 - 2 * T = T - 1 := by omega
          rw [this, hsub1]
        rw [hsub1, hsub2, hsub3]
        dsimp only [T]
        ring

end

end FrontierRL.EpisodeTotal139

-- ============================================================================
-- Stage2b_BridgeOptCov.lean
-- ============================================================================

namespace FrontierRL.EpisodeTotal139

open Finset
open scoped BigOperators

noncomputable section

-- Section 7: Lemma 2.3 (Exact Bellman Optimality of π₁*, π₂* and Value Lower Bound)

lemma sum_dirac_mul_right {K : ℕ} (t : BridgeState K) (f : BridgeState K → ℝ) :
    ∑ s : BridgeState K, dirac t s * f s = f t := by
  unfold dirac
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma bridgeTrans_P {K : ℕ} (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam) :
    (bridgeTrans K hK lam hlam).P = bridgeP K hK lam := rfl

lemma valAt_detAct {H : ℕ} {S : Type*} [Fintype S]
    {P : TransKernel H S (Fin 3)} {r : Fin H → S → Fin 3 → ℝ}
    {π : MarkovPolicy H S (Fin 3)} {h : Fin H} {s : S} {a0 : Fin 3}
    (hprob : π.prob h s = detAct a0) :
    valAt P r π h.val s = qValAt P r π h s a0 := by
  rw [valAt_eq, hprob]
  unfold detAct
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma valAt_half01 {H : ℕ} {S : Type*} [Fintype S]
    {P : TransKernel H S (Fin 3)} {r : Fin H → S → Fin 3 → ℝ}
    {π : MarkovPolicy H S (Fin 3)} {h : Fin H} {s : S}
    (hprob : π.prob h s = half01) :
    valAt P r π h.val s = (1 / 2 : ℝ) * qValAt P r π h s 0 + (1 / 2 : ℝ) * qValAt P r π h s 1 := by
  rw [valAt_eq, hprob, fin3_sum]
  unfold half01
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [true_or, or_true, ↓reduceIte, h20, h21, or_self, zero_mul, add_zero]

lemma qValAt_indep {H : ℕ} {S : Type*} [Fintype S]
    (P : TransKernel H S (Fin 3)) (r : Fin H → S → Fin 3 → ℝ)
    (π : MarkovPolicy H S (Fin 3)) (h : Fin H) (s : S)
    (hr : ∀ a, r h s a = r h s 0) (hP : ∀ a s', P.P h s a s' = P.P h s 0 s') :
    (∀ a, qValAt P r π h s a = qValAt P r π h s 0) ∧
    valAt P r π h.val s = qValAt P r π h s 0 := by
  have hq : ∀ a, qValAt P r π h s a = qValAt P r π h s 0 := by
    intro a; unfold qValAt; rw [hr a]
    congr 1; split_ifs
    · apply Finset.sum_congr rfl; intro s' _; rw [hP a s']
    · rfl
  refine ⟨hq, ?_⟩
  rw [valAt_eq]; simp_rw [hq, ← Finset.sum_mul, π.sum_one, one_mul]

lemma exp_neg_two_gt_011 : (11 / 100 : ℝ) < Real.exp (-2) := by
  have hlt : Real.exp 1 < 272 / 100 := exp_one_lt_272
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hinv : (100 / 272 : ℝ) < (Real.exp 1)⁻¹ := by
    rw [show (100 / 272 : ℝ) = (272 / 100 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ hpos hlt
  have hsq : (100 / 272 : ℝ) ^ 2 < ((Real.exp 1)⁻¹) ^ 2 := by nlinarith
  have heq : Real.exp (-2 : ℝ) = ((Real.exp 1)⁻¹) ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
  rw [heq]; linarith [show (11 / 100 : ℝ) < (100 / 272 : ℝ) ^ 2 by norm_num]

lemma bridge_stay_pow_gt_011 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    (11 / 100 : ℝ) < (1 - 2 * bridgeRtop K lam) ^ (K * K + K + 2) := by
  have hrp := bridgeRtop_pos hK hlam
  have h2r : 2 * bridgeRtop K lam ≤ 1 / 14 := by linarith [bridgeRtop_le_28 hK hlam]
  have h1 := one_sub_ge_exp_neg_11 (x := 2 * bridgeRtop K lam) (by linarith) h2r
  have hpow : Real.exp (-(11 / 10 : ℝ) * (2 * bridgeRtop K lam)) ^ (K * K + K + 2) ≤
      (1 - 2 * bridgeRtop K lam) ^ (K * K + K + 2) :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 _
  rw [← Real.exp_nat_mul] at hpow
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hquad : ((K * K + K + 2 : ℕ) : ℝ) ≤ (11 / 8 : ℝ) * (K : ℝ) ^ 2 := by
    push_cast; nlinarith
  have hrtop_le : bridgeRtop K lam ≤ 4 / (7 * (K : ℝ) ^ 2) := by
    have hle := bridgeRtop_le hK hlam
    unfold bridgeR at hle
    have hdiv : 1 / (2 * (K : ℝ) ^ 2 * lam) ≤ 1 / (2 * (K : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hKpos]
    calc bridgeRtop K lam ≤ (8 / 7 : ℝ) * (1 / (2 * (K : ℝ) ^ 2)) := by linarith
      _ = 4 / (7 * (K : ℝ) ^ 2) := by field_simp; ring
  have hexp_le : ((K * K + K + 2 : ℕ) : ℝ) * ((11 / 10 : ℝ) * (2 * bridgeRtop K lam)) ≤ 2 := by
    have h1' : ((K * K + K + 2 : ℕ) : ℝ) * ((11 / 10 : ℝ) * (2 * bridgeRtop K lam)) ≤
        ((11 / 8 : ℝ) * (K : ℝ) ^ 2) * ((11 / 10 : ℝ) * (2 * (4 / (7 * (K : ℝ) ^ 2)))) :=
      mul_le_mul hquad (by linarith) (by positivity) (by positivity)
    have hsimp : ((11 / 8 : ℝ) * (K : ℝ) ^ 2) * ((11 / 10 : ℝ) * (2 * (4 / (7 * (K : ℝ) ^ 2)))) =
        121 / 70 := by field_simp; ring
    linarith
  have h2 : Real.exp (-2) ≤
      Real.exp (((K * K + K + 2 : ℕ) : ℝ) * (-(11 / 10 : ℝ) * (2 * bridgeRtop K lam))) := by
    apply Real.exp_le_exp.mpr; linarith
  linarith [exp_neg_two_gt_011]

-- Exact Phase 2 values under any Markov policy
lemma bridge_val_phase2_exact {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (st : ℕ) (hst1 : 2 * bridgeT K + 1 ≤ st) (hst2 : st ≤ 3 * bridgeT K) (s : BridgeState K) :
    valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π (st - 1) s =
      (if s = .bot then ((3 * bridgeT K - st : ℕ) : ℝ) else 0) ∧
    valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π (st - 1) s =
      (if s = .top then ((3 * bridgeT K - st : ℕ) : ℝ) else 0) := by
  have hTge := bridgeT_ge K hK
  induction hd : 3 * bridgeT K - st generalizing st s with
  | zero =>
    have hst_eq : st = 3 * bridgeT K := by omega
    subst hst_eq
    have hlt : 3 * bridgeT K - 1 < bridgeH K := by unfold bridgeH; omega
    constructor
    · rw [valAt_eq (h := ⟨3 * bridgeT K - 1, hlt⟩)]
      have hq0 : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π
          ⟨3 * bridgeT K - 1, hlt⟩ s a = 0 := by
        intro a; unfold qValAt; rw [if_neg (by dsimp; unfold bridgeH; omega), add_zero]
        unfold bridgeRew1; dsimp only; rw [if_pos (Or.inr (by omega))]
      simp_rw [hq0, mul_zero, Finset.sum_const_zero]; simp
    · rw [valAt_eq (h := ⟨3 * bridgeT K - 1, hlt⟩)]
      have hq0 : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π
          ⟨3 * bridgeT K - 1, hlt⟩ s a = 0 := by
        intro a; unfold qValAt; rw [if_neg (by dsimp; unfold bridgeH; omega), add_zero]
        unfold bridgeRew2; dsimp only; rw [if_pos (Or.inr (by omega))]
      simp_rw [hq0, mul_zero, Finset.sum_const_zero]; simp
  | succ d ih =>
    have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
    have hlt1 : st - 1 + 1 < bridgeH K := by unfold bridgeH; omega
    have hnext := ih (st + 1) (by omega) (by omega) s (by omega)
    have hidx : st - 1 + 1 = st + 1 - 1 := by omega
    constructor
    · rw [valAt_eq (h := ⟨st - 1, hlt⟩)]
      have hq : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π ⟨st - 1, hlt⟩ s a =
          if s = .bot then ((d + 1 : ℕ) : ℝ) else 0 := by
        intro a; unfold qValAt; rw [if_pos hlt1, hidx, bridgeTrans_P]
        simp_rw [bridgeP_phase2 hK lam ⟨st - 1, hlt⟩ (by dsimp; omega)]
        rw [sum_dirac_mul_right, hnext.1]
        unfold bridgeRew1; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        split_ifs <;> (push_cast; ring)
      simp_rw [hq, ← Finset.sum_mul, π.sum_one, one_mul]
    · rw [valAt_eq (h := ⟨st - 1, hlt⟩)]
      have hq : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π ⟨st - 1, hlt⟩ s a =
          if s = .top then ((d + 1 : ℕ) : ℝ) else 0 := by
        intro a; unfold qValAt; rw [if_pos hlt1, hidx, bridgeTrans_P]
        simp_rw [bridgeP_phase2 hK lam ⟨st - 1, hlt⟩ (by dsimp; omega)]
        rw [sum_dirac_mul_right, hnext.2]
        unfold bridgeRew2; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        split_ifs <;> (push_cast; ring)
      simp_rw [hq, ← Finset.sum_mul, π.sum_one, one_mul]

lemma bridge_val_phase1_upper {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (rew : RewardFn (bridgeH K) (BridgeState K) (Fin 3))
    (h2 : ∀ (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3)) s,
      valAt (bridgeTrans K hK lam hlam) rew.r π (2 * bridgeT K) s ≤ (bridgeT K : ℝ) - 1)
    (hp1 : ∀ (h : Fin (bridgeH K)) s a, bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K →
      rew.r h s a ≤ bridgeGamma K lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (st : ℕ) (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K) (s : BridgeState K) :
    valAt (bridgeTrans K hK lam hlam) rew.r π (st - 1) s ≤
      ((bridgeT K : ℝ) - 1) + ((2 * bridgeT K - st + 1 : ℕ) : ℝ) * bridgeGamma K lam := by
  have hTge := bridgeT_ge K hK
  induction hd : 2 * bridgeT K - st generalizing st s with
  | zero =>
    have hst_eq : st = 2 * bridgeT K := by omega
    subst hst_eq
    have hlt : 2 * bridgeT K - 1 < bridgeH K := by unfold bridgeH; omega
    have hlt1 : 2 * bridgeT K - 1 + 1 < bridgeH K := by unfold bridgeH; omega
    rw [valAt_eq (h := ⟨2 * bridgeT K - 1, hlt⟩)]
    calc ∑ a : Fin 3, π.prob ⟨2 * bridgeT K - 1, hlt⟩ s a *
            qValAt (bridgeTrans K hK lam hlam) rew.r π ⟨2 * bridgeT K - 1, hlt⟩ s a
        ≤ ∑ a : Fin 3, π.prob ⟨2 * bridgeT K - 1, hlt⟩ s a *
            (((bridgeT K : ℝ) - 1) + bridgeGamma K lam) := by
          apply Finset.sum_le_sum; intro a _
          apply mul_le_mul_of_nonneg_left _ (π.nonneg _ _ _)
          unfold qValAt; rw [if_pos hlt1, show 2 * bridgeT K - 1 + 1 = 2 * bridgeT K by omega]
          have hr := hp1 ⟨2 * bridgeT K - 1, hlt⟩ s a (by dsimp; omega) (by dsimp; omega)
          have hsum : ∑ s' : BridgeState K, (bridgeTrans K hK lam hlam).P ⟨2 * bridgeT K - 1, hlt⟩ s a s' *
              valAt (bridgeTrans K hK lam hlam) rew.r π (2 * bridgeT K) s' ≤ (bridgeT K : ℝ) - 1 := by
            calc _ ≤ ∑ s' : BridgeState K, (bridgeTrans K hK lam hlam).P ⟨2 * bridgeT K - 1, hlt⟩ s a s' *
                    ((bridgeT K : ℝ) - 1) :=
                  Finset.sum_le_sum (fun s' _ =>
                    mul_le_mul_of_nonneg_left (h2 π s') ((bridgeTrans K hK lam hlam).nonneg _ _ _ _))
              _ = (bridgeT K : ℝ) - 1 := by
                rw [← Finset.sum_mul, (bridgeTrans K hK lam hlam).sum_one, one_mul]
          linarith
      _ = ((bridgeT K : ℝ) - 1) + bridgeGamma K lam := by rw [← Finset.sum_mul, π.sum_one, one_mul]
      _ = ((bridgeT K : ℝ) - 1) + ((0 + 1 : ℕ) : ℝ) * bridgeGamma K lam := by push_cast; ring
  | succ d ih =>
    have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
    have hlt1 : st - 1 + 1 < bridgeH K := by unfold bridgeH; omega
    rw [valAt_eq (h := ⟨st - 1, hlt⟩)]
    calc ∑ a : Fin 3, π.prob ⟨st - 1, hlt⟩ s a *
            qValAt (bridgeTrans K hK lam hlam) rew.r π ⟨st - 1, hlt⟩ s a
        ≤ ∑ a : Fin 3, π.prob ⟨st - 1, hlt⟩ s a *
            (((bridgeT K : ℝ) - 1) + ((d + 1 + 1 : ℕ) : ℝ) * bridgeGamma K lam) := by
          apply Finset.sum_le_sum; intro a _
          apply mul_le_mul_of_nonneg_left _ (π.nonneg _ _ _)
          unfold qValAt; rw [if_pos hlt1]
          have hr := hp1 ⟨st - 1, hlt⟩ s a (by dsimp; omega) (by dsimp; omega)
          have hsum : ∑ s' : BridgeState K, (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ s a s' *
              valAt (bridgeTrans K hK lam hlam) rew.r π (st - 1 + 1) s' ≤
              ((bridgeT K : ℝ) - 1) + ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam := by
            calc _ ≤ ∑ s' : BridgeState K, (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ s a s' *
                    (((bridgeT K : ℝ) - 1) + ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam) := by
                  apply Finset.sum_le_sum; intro s' _
                  apply mul_le_mul_of_nonneg_left _ ((bridgeTrans K hK lam hlam).nonneg _ _ _ _)
                  have hstep := ih (st + 1) (by omega) (by omega) s' (by omega)
                  have heq : st - 1 + 1 = st + 1 - 1 := by omega
                  rw [heq]; simpa [show 2 * bridgeT K - (st + 1) = d by omega] using hstep
              _ = ((bridgeT K : ℝ) - 1) + ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam := by
                rw [← Finset.sum_mul, (bridgeTrans K hK lam hlam).sum_one, one_mul]
          push_cast at hsum ⊢; linarith
      _ = ((bridgeT K : ℝ) - 1) + ((d + 1 + 1 : ℕ) : ℝ) * bridgeGamma K lam := by
        rw [← Finset.sum_mul, π.sum_one, one_mul]

-- Shared Phase-1 Q-value evaluation helpers (for both M1 and M2)

lemma bridgeRew_phase1_eq {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (h : Fin (bridgeH K)) (hh1 : bridgeT K + 1 ≤ h.val + 1) (hh2 : h.val + 1 ≤ 2 * bridgeT K)
    (s : BridgeState K) (a : Fin 3) :
    (bridgeRew1 K lam hlam).r h s a = (if s = .top ∨ s = .bot then bridgeGamma K lam else 0) ∧
    (bridgeRew2 K lam hlam).r h s a = (if s = .top ∨ s = .bot then bridgeGamma K lam else 0) := by
  have hTge := bridgeT_ge K hK
  constructor
  · unfold bridgeRew1; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos hh2]
  · unfold bridgeRew2; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos hh2]

lemma qVal_p1_walk {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (rew : RewardFn (bridgeH K) (BridgeState K) (Fin 3))
    (hrew : ∀ (h : Fin (bridgeH K)) (k : Fin (K - 1)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 → rew.r h (.walk k) a = 0)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (st : ℕ) (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1)
    (k : Fin (K - 1)) (a : Fin 3) :
    qValAt (bridgeTrans K hK lam hlam) rew.r π ⟨st - 1, by unfold bridgeH; omega⟩ (.walk k) a =
      if a = 1 then valAt (bridgeTrans K hK lam hlam) rew.r π st (walkRight k)
      else valAt (bridgeTrans K hK lam hlam) rew.r π st (walkLeft st k) := by
  have hTge := bridgeT_ge K hK
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
  unfold qValAt
  rw [if_pos (by dsimp; unfold bridgeH; omega), hrew ⟨st - 1, hlt⟩ k a (by dsimp; omega) (by dsimp; omega),
      zero_add, bridgeTrans_P, show (⟨st - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = st by dsimp; omega]
  simp_rw [bridgeP_phase1_eq hK lam ⟨st - 1, hlt⟩ (by dsimp; omega) (by dsimp; omega)]
  rw [show (⟨st - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = st by dsimp; omega]
  unfold bridgeP_phase1; dsimp only
  by_cases ha : a = 1
  · simp_rw [if_pos ha]; rw [sum_dirac_mul_right]
  · simp_rw [if_neg ha]; rw [sum_dirac_mul_right]

lemma qVal_p1_top {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (rew : RewardFn (bridgeH K) (BridgeState K) (Fin 3))
    (hrew : ∀ (h : Fin (bridgeH K)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 → rew.r h .top a = bridgeGamma K lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (st : ℕ) (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1) (a : Fin 3) :
    qValAt (bridgeTrans K hK lam hlam) rew.r π ⟨st - 1, by unfold bridgeH; omega⟩ .top a =
      bridgeGamma K lam +
        if st ≤ bridgeT K + bridgeHact K then
          if st % 2 = 1 ∧ a = 1 then
            (2 * bridgeRtop K lam) * valAt (bridgeTrans K hK lam hlam) rew.r π st (.walk ⟨0, by omega⟩) +
            (1 - 2 * bridgeRtop K lam) * valAt (bridgeTrans K hK lam hlam) rew.r π st .top
          else valAt (bridgeTrans K hK lam hlam) rew.r π st .top
        else
          if st % 2 = 1 then
            bridgeRtop K lam * valAt (bridgeTrans K hK lam hlam) rew.r π st (.walk ⟨0, by omega⟩) +
            (1 - bridgeRtop K lam) * valAt (bridgeTrans K hK lam hlam) rew.r π st .top
          else valAt (bridgeTrans K hK lam hlam) rew.r π st .top := by
  have hTge := bridgeT_ge K hK
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
  unfold qValAt
  rw [if_pos (by dsimp; unfold bridgeH; omega), hrew ⟨st - 1, hlt⟩ a (by dsimp; omega) (by dsimp; omega),
      bridgeTrans_P, show (⟨st - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = st by dsimp; omega]
  congr 1
  simp_rw [bridgeP_phase1_eq hK lam ⟨st - 1, hlt⟩ (by dsimp; omega) (by dsimp; omega)]
  rw [show (⟨st - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = st by dsimp; omega]
  unfold bridgeP_phase1; dsimp only
  have hsp : ∀ p : ℝ,
      ∑ s' : BridgeState K,
        ((if s' = .walk ⟨0, by omega⟩ then p else 0) + (if s' = .top then 1 - p else 0)) *
          valAt (bridgeTrans K hK lam hlam) rew.r π st s' =
      p * valAt (bridgeTrans K hK lam hlam) rew.r π st (.walk ⟨0, by omega⟩) +
      (1 - p) * valAt (bridgeTrans K hK lam hlam) rew.r π st .top := by
    intro p; simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  by_cases hact : st ≤ bridgeT K + bridgeHact K
  · simp_rw [if_pos hact]
    by_cases hc : st % 2 = 1 ∧ a = 1
    · simp_rw [if_pos hc]; exact hsp _
    · simp_rw [if_neg hc]; exact sum_dirac_mul_right _ _
  · simp_rw [if_neg hact]
    by_cases hp : st % 2 = 1
    · simp_rw [if_pos hp]; exact hsp _
    · simp_rw [if_neg hp]; exact sum_dirac_mul_right _ _

lemma qVal_p1_bot {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (rew : RewardFn (bridgeH K) (BridgeState K) (Fin 3))
    (hrew : ∀ (h : Fin (bridgeH K)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 → rew.r h .bot a = bridgeGamma K lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (st : ℕ) (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1) (a : Fin 3) :
    qValAt (bridgeTrans K hK lam hlam) rew.r π ⟨st - 1, by unfold bridgeH; omega⟩ .bot a =
      bridgeGamma K lam +
        if st ≤ bridgeT K + bridgeHact K then
          if st % 2 = 0 ∧ a = 1 then
            (2 * bridgeRbot K lam) * valAt (bridgeTrans K hK lam hlam) rew.r π st (.walk ⟨0, by omega⟩) +
            (1 - 2 * bridgeRbot K lam) * valAt (bridgeTrans K hK lam hlam) rew.r π st .bot
          else valAt (bridgeTrans K hK lam hlam) rew.r π st .bot
        else
          if st % 2 = 0 then
            bridgeRbot K lam * valAt (bridgeTrans K hK lam hlam) rew.r π st (.walk ⟨0, by omega⟩) +
            (1 - bridgeRbot K lam) * valAt (bridgeTrans K hK lam hlam) rew.r π st .bot
          else valAt (bridgeTrans K hK lam hlam) rew.r π st .bot := by
  have hTge := bridgeT_ge K hK
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
  unfold qValAt
  rw [if_pos (by dsimp; unfold bridgeH; omega), hrew ⟨st - 1, hlt⟩ a (by dsimp; omega) (by dsimp; omega),
      bridgeTrans_P, show (⟨st - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = st by dsimp; omega]
  congr 1
  simp_rw [bridgeP_phase1_eq hK lam ⟨st - 1, hlt⟩ (by dsimp; omega) (by dsimp; omega)]
  rw [show (⟨st - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = st by dsimp; omega]
  unfold bridgeP_phase1; dsimp only
  have hsp : ∀ p : ℝ,
      ∑ s' : BridgeState K,
        ((if s' = .walk ⟨0, by omega⟩ then p else 0) + (if s' = .bot then 1 - p else 0)) *
          valAt (bridgeTrans K hK lam hlam) rew.r π st s' =
      p * valAt (bridgeTrans K hK lam hlam) rew.r π st (.walk ⟨0, by omega⟩) +
      (1 - p) * valAt (bridgeTrans K hK lam hlam) rew.r π st .bot := by
    intro p; simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  by_cases hact : st ≤ bridgeT K + bridgeHact K
  · simp_rw [if_pos hact]
    by_cases hc : st % 2 = 0 ∧ a = 1
    · simp_rw [if_pos hc]; exact hsp _
    · simp_rw [if_neg hc]; exact sum_dirac_mul_right _ _
  · simp_rw [if_neg hact]
    by_cases hp : st % 2 = 0
    · simp_rw [if_pos hp]; exact hsp _
    · simp_rw [if_neg hp]; exact sum_dirac_mul_right _ _

lemma qVal_p1_other {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (rew : RewardFn (bridgeH K) (BridgeState K) (Fin 3))
    (hrew : ∀ (h : Fin (bridgeH K)) s a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      s ≠ .top → s ≠ .bot → rew.r h s a = 0)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (st : ℕ) (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1) (a : Fin 3) :
    qValAt (bridgeTrans K hK lam hlam) rew.r π ⟨st - 1, by unfold bridgeH; omega⟩ .ka a =
      valAt (bridgeTrans K hK lam hlam) rew.r π st .kb ∧
    qValAt (bridgeTrans K hK lam hlam) rew.r π ⟨st - 1, by unfold bridgeH; omega⟩ .kb a =
      valAt (bridgeTrans K hK lam hlam) rew.r π st (.walk ⟨K - 2, by omega⟩) ∧
    qValAt (bridgeTrans K hK lam hlam) rew.r π ⟨st - 1, by unfold bridgeH; omega⟩ .init a =
      valAt (bridgeTrans K hK lam hlam) rew.r π st .init ∧
    qValAt (bridgeTrans K hK lam hlam) rew.r π ⟨st - 1, by unfold bridgeH; omega⟩ .stuck a =
      valAt (bridgeTrans K hK lam hlam) rew.r π st .stuck ∧
    qValAt (bridgeTrans K hK lam hlam) rew.r π ⟨st - 1, by unfold bridgeH; omega⟩ .dummy a =
      valAt (bridgeTrans K hK lam hlam) rew.r π st .dummy := by
  have hTge := bridgeT_ge K hK
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold qValAt
    rw [if_pos (by dsimp; unfold bridgeH; omega),
        hrew ⟨st - 1, hlt⟩ _ a (by dsimp; omega) (by dsimp; omega) (by intro hc; cases hc) (by intro hc; cases hc),
        zero_add, bridgeTrans_P, show (⟨st - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = st by dsimp; omega]
    simp_rw [bridgeP_phase1_eq hK lam ⟨st - 1, hlt⟩ (by dsimp; omega) (by dsimp; omega)]
    unfold bridgeP_phase1; dsimp only
    exact sum_dirac_mul_right _ _

-- Uniform upper bounds on non-target highways (top in M1, bot in M2)
lemma bridge_val_top_upper_M1 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (st : ℕ) (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K) :
    valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π (st - 1) .top ≤
      (89 / 100 : ℝ) * ((bridgeT K : ℝ) - 1) + (bridgeT K : ℝ) * bridgeGamma K lam := by
  have hTge := bridgeT_ge K hK
  have hTe := bridgeT_even K
  have hrp := bridgeRtop_pos hK hlam
  have h2r : 2 * bridgeRtop K lam ≤ 1 / 14 := by linarith [bridgeRtop_le_28 hK hlam]
  have hgp := bridgeGamma_pos (K := K) hlam
  have hT1_nn : (0 : ℝ) ≤ (bridgeT K : ℝ) - 1 := by
    have : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast hTge
    linarith
  have h2 : ∀ π' s, valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π' (2 * bridgeT K) s ≤
      (bridgeT K : ℝ) - 1 := by
    intro π' s
    have h := (bridge_val_phase2_exact hK hlam π' (2 * bridgeT K + 1) (le_refl _) (by omega) s).1
    rw [show 2 * bridgeT K + 1 - 1 = 2 * bridgeT K by omega,
        show 3 * bridgeT K - (2 * bridgeT K + 1) = bridgeT K - 1 by omega] at h
    rw [h]; split_ifs
    · rw [Nat.cast_sub (by omega : 1 ≤ bridgeT K)]; simp
    · exact hT1_nn
  have hp1 : ∀ (h : Fin (bridgeH K)) s a, bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K →
      (bridgeRew1 K lam hlam).r h s a ≤ bridgeGamma K lam := by
    intro h s a h1 h2'; rw [(bridgeRew_phase1_eq hK hlam h h1 h2' s a).1]; split_ifs <;> linarith
  have hrw_t : ∀ (h : Fin (bridgeH K)) a, bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew1 K lam hlam).r h .top a = bridgeGamma K lam := by
    intro h a h1 h2'; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) .top a).1]; simp
  have hphase2_top : valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π (2 * bridgeT K) .top = 0 := by
    simpa using (bridge_val_phase2_exact hK hlam π (2 * bridgeT K + 1) (le_refl _) (by omega) .top).1
  have hind : ∀ d : ℕ, d ≤ bridgeT K - 1 →
      valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π (2 * bridgeT K - d - 1) .top ≤
        (1 - (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2)) * ((bridgeT K : ℝ) - 1) +
        ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam := by
    intro d; induction d with
    | zero =>
      intro _
      have hlt : 2 * bridgeT K - 1 < bridgeH K := by unfold bridgeH; omega
      rw [Nat.sub_zero, valAt_eq (h := ⟨2 * bridgeT K - 1, hlt⟩)]
      have hq : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π
          ⟨2 * bridgeT K - 1, hlt⟩ .top a = bridgeGamma K lam := by
        intro a; unfold qValAt
        rw [if_pos (by dsimp; unfold bridgeH; omega), bridgeTrans_P,
            (bridgeRew_phase1_eq hK hlam ⟨2 * bridgeT K - 1, hlt⟩ (by dsimp; omega) (by dsimp; omega) .top a).1]
        simp_rw [bridgeP_stage2T hK lam ⟨2 * bridgeT K - 1, hlt⟩ (by dsimp; omega)]
        rw [sum_dirac_mul_right, show (⟨2 * bridgeT K - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = 2 * bridgeT K by dsimp; omega,
            hphase2_top]; simp
      simp_rw [hq, ← Finset.sum_mul, π.sum_one, one_mul]; simp
    | succ d ih =>
      intro hd
      let u := 2 * bridgeT K - (d + 1)
      have hlt : u - 1 < bridgeH K := by unfold bridgeH; omega
      have hih := ih (by omega)
      have hwalk_ub := bridge_val_phase1_upper hK hlam (bridgeRew1 K lam hlam) h2 hp1 π
        (u + 1) (by omega) (by omega) (.walk ⟨0, by omega⟩)
      rw [show u + 1 - 1 = u by omega, show 2 * bridgeT K - (u + 1) = d by omega] at hwalk_ub
      rw [show 2 * bridgeT K - d - 1 = u by omega] at hih
      change valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π (u - 1) .top ≤ _
      rw [valAt_eq (h := ⟨u - 1, hlt⟩)]
      have hstep_comb : ∀ p : ℝ, 0 ≤ p → p ≤ 2 * bridgeRtop K lam → u % 2 = 1 →
          bridgeGamma K lam + (p * valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π u (.walk ⟨0, by omega⟩) +
            (1 - p) * valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π u .top) ≤
          (1 - (1 - 2 * bridgeRtop K lam) ^ ((d + 1 + 1) / 2)) * ((bridgeT K : ℝ) - 1) +
          ((d + 1 + 1 : ℕ) : ℝ) * bridgeGamma K lam := by
        intro p hp0 hp2 hpar
        rw [show (d + 1 + 1) / 2 = (d + 1) / 2 + 1 by omega, pow_succ]
        have hq_nn : 0 ≤ (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2) := pow_nonneg (by linarith) _
        have h1' : p * valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π u (.walk ⟨0, by omega⟩) +
            (1 - p) * valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π u .top ≤
            (1 - (1 - p) * (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2)) * ((bridgeT K : ℝ) - 1) +
            ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam := by
          have : p * (((bridgeT K : ℝ) - 1) + ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam) +
              (1 - p) * ((1 - (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2)) * ((bridgeT K : ℝ) - 1) +
                ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam) =
              (1 - (1 - p) * (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2)) * ((bridgeT K : ℝ) - 1) +
              ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam := by ring
          have hmul : p * valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π u (.walk ⟨0, by omega⟩) +
              (1 - p) * valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π u .top ≤
              p * (((bridgeT K : ℝ) - 1) + ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam) +
              (1 - p) * ((1 - (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2)) * ((bridgeT K : ℝ) - 1) +
                ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam) := by
            gcongr; linarith
          linarith
        have hmono : (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2) * (1 - 2 * bridgeRtop K lam) ≤
            (1 - p) * (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2) := by nlinarith
        push_cast at h1' ⊢; nlinarith
      have hq_le : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π ⟨u - 1, hlt⟩ .top a ≤
          (1 - (1 - 2 * bridgeRtop K lam) ^ ((d + 1 + 1) / 2)) * ((bridgeT K : ℝ) - 1) +
          ((d + 1 + 1 : ℕ) : ℝ) * bridgeGamma K lam := by
        intro a
        rw [qVal_p1_top hK hlam (bridgeRew1 K lam hlam) hrw_t π u (by omega) (by omega) a]
        have hpow_le : (1 - 2 * bridgeRtop K lam) ^ ((d + 1 + 1) / 2) ≤
            (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2) :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
        split_ifs with hact hc hp
        · exact hstep_comb (2 * bridgeRtop K lam) (by linarith) (le_refl _) hc.1
        · push_cast at hih ⊢; nlinarith
        · exact hstep_comb (bridgeRtop K lam) (by linarith) (by linarith) hp
        · push_cast at hih ⊢; nlinarith
      calc ∑ a : Fin 3, π.prob ⟨u - 1, hlt⟩ .top a *
              qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π ⟨u - 1, hlt⟩ .top a
          ≤ ∑ a : Fin 3, π.prob ⟨u - 1, hlt⟩ .top a *
              ((1 - (1 - 2 * bridgeRtop K lam) ^ ((d + 1 + 1) / 2)) * ((bridgeT K : ℝ) - 1) +
               ((d + 1 + 1 : ℕ) : ℝ) * bridgeGamma K lam) :=
            Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hq_le a) (π.nonneg _ _ _))
        _ = _ := by rw [← Finset.sum_mul, π.sum_one, one_mul]
  have hbase := hind (2 * bridgeT K - st) (by omega)
  rw [show 2 * bridgeT K - (2 * bridgeT K - st) - 1 = st - 1 by omega] at hbase
  have hdiv_le : (2 * bridgeT K - st + 1) / 2 ≤ K * K + K + 2 := by
    have : bridgeT K = 2 * (K * K + K + 2) := by unfold bridgeT bridgeHact bridgeHbuf; ring
    omega
  have hpow_ge : (11 / 100 : ℝ) ≤ (1 - 2 * bridgeRtop K lam) ^ ((2 * bridgeT K - st + 1) / 2) :=
    le_trans (bridge_stay_pow_gt_011 hK hlam).le
      (pow_le_pow_of_le_one (by linarith) (by linarith) hdiv_le)
  have hgle : ((2 * bridgeT K - st + 1 : ℕ) : ℝ) ≤ (bridgeT K : ℝ) := by
    exact_mod_cast (show 2 * bridgeT K - st + 1 ≤ bridgeT K by omega)
  nlinarith

lemma bridge_val_bot_upper_M2 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (st : ℕ) (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K) :
    valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π (st - 1) .bot ≤
      (89 / 100 : ℝ) * ((bridgeT K : ℝ) - 1) + (bridgeT K : ℝ) * bridgeGamma K lam := by
  have hTge := bridgeT_ge K hK
  have hTe := bridgeT_even K
  have hrp := bridgeRtop_pos hK hlam
  have hrb_p := bridgeRbot_pos hK hlam
  have hrb_lt := bridgeRbot_lt_Rtop hK hlam
  have h2r : 2 * bridgeRtop K lam ≤ 1 / 14 := by linarith [bridgeRtop_le_28 hK hlam]
  have hgp := bridgeGamma_pos (K := K) hlam
  have hT1_nn : (0 : ℝ) ≤ (bridgeT K : ℝ) - 1 := by
    have : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast hTge
    linarith
  have h2 : ∀ π' s, valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π' (2 * bridgeT K) s ≤
      (bridgeT K : ℝ) - 1 := by
    intro π' s
    have h := (bridge_val_phase2_exact hK hlam π' (2 * bridgeT K + 1) (le_refl _) (by omega) s).2
    rw [show 2 * bridgeT K + 1 - 1 = 2 * bridgeT K by omega,
        show 3 * bridgeT K - (2 * bridgeT K + 1) = bridgeT K - 1 by omega] at h
    rw [h]; split_ifs
    · rw [Nat.cast_sub (by omega : 1 ≤ bridgeT K)]; simp
    · exact hT1_nn
  have hp1 : ∀ (h : Fin (bridgeH K)) s a, bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K →
      (bridgeRew2 K lam hlam).r h s a ≤ bridgeGamma K lam := by
    intro h s a h1 h2'; rw [(bridgeRew_phase1_eq hK hlam h h1 h2' s a).2]; split_ifs <;> linarith
  have hrw_b : ∀ (h : Fin (bridgeH K)) a, bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew2 K lam hlam).r h .bot a = bridgeGamma K lam := by
    intro h a h1 h2'; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) .bot a).2]; simp
  have hphase2_bot : valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π (2 * bridgeT K) .bot = 0 := by
    simpa using (bridge_val_phase2_exact hK hlam π (2 * bridgeT K + 1) (le_refl _) (by omega) .bot).2
  have hind : ∀ d : ℕ, d ≤ bridgeT K - 1 →
      valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π (2 * bridgeT K - d - 1) .bot ≤
        (1 - (1 - 2 * bridgeRtop K lam) ^ (d / 2)) * ((bridgeT K : ℝ) - 1) +
        ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam := by
    intro d; induction d with
    | zero =>
      intro _
      have hlt : 2 * bridgeT K - 1 < bridgeH K := by unfold bridgeH; omega
      rw [Nat.sub_zero, valAt_eq (h := ⟨2 * bridgeT K - 1, hlt⟩)]
      have hq : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π
          ⟨2 * bridgeT K - 1, hlt⟩ .bot a = bridgeGamma K lam := by
        intro a; unfold qValAt
        rw [if_pos (by dsimp; unfold bridgeH; omega), bridgeTrans_P,
            (bridgeRew_phase1_eq hK hlam ⟨2 * bridgeT K - 1, hlt⟩ (by dsimp; omega) (by dsimp; omega) .bot a).2]
        simp_rw [bridgeP_stage2T hK lam ⟨2 * bridgeT K - 1, hlt⟩ (by dsimp; omega)]
        rw [sum_dirac_mul_right, show (⟨2 * bridgeT K - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = 2 * bridgeT K by dsimp; omega,
            hphase2_bot]; simp
      simp_rw [hq, ← Finset.sum_mul, π.sum_one, one_mul]; simp
    | succ d ih =>
      intro hd
      let u := 2 * bridgeT K - (d + 1)
      have hlt : u - 1 < bridgeH K := by unfold bridgeH; omega
      have hih := ih (by omega)
      have hwalk_ub := bridge_val_phase1_upper hK hlam (bridgeRew2 K lam hlam) h2 hp1 π
        (u + 1) (by omega) (by omega) (.walk ⟨0, by omega⟩)
      rw [show u + 1 - 1 = u by omega, show 2 * bridgeT K - (u + 1) = d by omega] at hwalk_ub
      rw [show 2 * bridgeT K - d - 1 = u by omega] at hih
      change valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π (u - 1) .bot ≤ _
      rw [valAt_eq (h := ⟨u - 1, hlt⟩)]
      have hstep_comb : ∀ p : ℝ, 0 ≤ p → p ≤ 2 * bridgeRtop K lam → u % 2 = 0 →
          bridgeGamma K lam + (p * valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π u (.walk ⟨0, by omega⟩) +
            (1 - p) * valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π u .bot) ≤
          (1 - (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2)) * ((bridgeT K : ℝ) - 1) +
          ((d + 1 + 1 : ℕ) : ℝ) * bridgeGamma K lam := by
        intro p hp0 hp2 hpar
        rw [show (d + 1) / 2 = d / 2 + 1 by omega, pow_succ]
        have hq_nn : 0 ≤ (1 - 2 * bridgeRtop K lam) ^ (d / 2) := pow_nonneg (by linarith) _
        have h1' : p * valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π u (.walk ⟨0, by omega⟩) +
            (1 - p) * valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π u .bot ≤
            (1 - (1 - p) * (1 - 2 * bridgeRtop K lam) ^ (d / 2)) * ((bridgeT K : ℝ) - 1) +
            ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam := by
          have : p * (((bridgeT K : ℝ) - 1) + ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam) +
              (1 - p) * ((1 - (1 - 2 * bridgeRtop K lam) ^ (d / 2)) * ((bridgeT K : ℝ) - 1) +
                ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam) =
              (1 - (1 - p) * (1 - 2 * bridgeRtop K lam) ^ (d / 2)) * ((bridgeT K : ℝ) - 1) +
              ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam := by ring
          have hmul : p * valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π u (.walk ⟨0, by omega⟩) +
              (1 - p) * valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π u .bot ≤
              p * (((bridgeT K : ℝ) - 1) + ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam) +
              (1 - p) * ((1 - (1 - 2 * bridgeRtop K lam) ^ (d / 2)) * ((bridgeT K : ℝ) - 1) +
                ((d + 1 : ℕ) : ℝ) * bridgeGamma K lam) := by
            gcongr; linarith
          linarith
        have hmono : (1 - 2 * bridgeRtop K lam) ^ (d / 2) * (1 - 2 * bridgeRtop K lam) ≤
            (1 - p) * (1 - 2 * bridgeRtop K lam) ^ (d / 2) := by
          have : (1 - 2 * bridgeRtop K lam) * (1 - 2 * bridgeRtop K lam) ^ (d / 2) ≤
              (1 - p) * (1 - 2 * bridgeRtop K lam) ^ (d / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) hq_nn
          linarith
        have h2' : (1 - (1 - p) * (1 - 2 * bridgeRtop K lam) ^ (d / 2)) * ((bridgeT K : ℝ) - 1) ≤
            (1 - (1 - 2 * bridgeRtop K lam) ^ (d / 2) * (1 - 2 * bridgeRtop K lam)) *
              ((bridgeT K : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hT1_nn
        push_cast at h1' ⊢; linarith
      have hq_le : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π ⟨u - 1, hlt⟩ .bot a ≤
          (1 - (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2)) * ((bridgeT K : ℝ) - 1) +
          ((d + 1 + 1 : ℕ) : ℝ) * bridgeGamma K lam := by
        intro a
        rw [qVal_p1_bot hK hlam (bridgeRew2 K lam hlam) hrw_b π u (by omega) (by omega) a]
        have hpow_le : (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2) ≤
            (1 - 2 * bridgeRtop K lam) ^ (d / 2) :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
        have hstay : bridgeGamma K lam + valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π u .bot ≤
            (1 - (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2)) * ((bridgeT K : ℝ) - 1) +
            ((d + 1 + 1 : ℕ) : ℝ) * bridgeGamma K lam := by
          have h1'' : (1 - (1 - 2 * bridgeRtop K lam) ^ (d / 2)) * ((bridgeT K : ℝ) - 1) ≤
              (1 - (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2)) * ((bridgeT K : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right (by linarith) hT1_nn
          push_cast at hih ⊢; linarith
        split_ifs with hact hc hp
        · exact hstep_comb (2 * bridgeRbot K lam) (by linarith) (by linarith) hc.1
        · exact hstay
        · exact hstep_comb (bridgeRbot K lam) (by linarith) (by linarith) hp
        · exact hstay
      calc ∑ a : Fin 3, π.prob ⟨u - 1, hlt⟩ .bot a *
              qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π ⟨u - 1, hlt⟩ .bot a
          ≤ ∑ a : Fin 3, π.prob ⟨u - 1, hlt⟩ .bot a *
              ((1 - (1 - 2 * bridgeRtop K lam) ^ ((d + 1) / 2)) * ((bridgeT K : ℝ) - 1) +
               ((d + 1 + 1 : ℕ) : ℝ) * bridgeGamma K lam) :=
            Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hq_le a) (π.nonneg _ _ _))
        _ = _ := by rw [← Finset.sum_mul, π.sum_one, one_mul]
  have hbase := hind (2 * bridgeT K - st) (by omega)
  rw [show 2 * bridgeT K - (2 * bridgeT K - st) - 1 = st - 1 by omega] at hbase
  have hdiv_le : (2 * bridgeT K - st) / 2 ≤ K * K + K + 2 := by
    have : bridgeT K = 2 * (K * K + K + 2) := by unfold bridgeT bridgeHact bridgeHbuf; ring
    omega
  have hpow_ge : (11 / 100 : ℝ) ≤ (1 - 2 * bridgeRtop K lam) ^ ((2 * bridgeT K - st) / 2) :=
    le_trans (bridge_stay_pow_gt_011 hK hlam).le
      (pow_le_pow_of_le_one (by linarith) (by linarith) hdiv_le)
  have hgle : ((2 * bridgeT K - st + 1 : ℕ) : ℝ) ≤ (bridgeT K : ℝ) := by
    exact_mod_cast (show 2 * bridgeT K - st + 1 ≤ bridgeT K by omega)
  nlinarith

-- Shorthand value functions for M1/π₁* and M2/π₂*
def bridgeV1 (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam) (st : ℕ) (s : BridgeState K) : ℝ :=
  valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) (st - 1) s

def bridgeV2 (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam) (st : ℕ) (s : BridgeState K) : ℝ :=
  valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) (st - 1) s

lemma bridgeV1_stage2T {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) (s : BridgeState K) :
    bridgeV1 K hK lam hlam (2 * bridgeT K) s =
      match s with
      | .bot => ((bridgeT K : ℝ) - 1) + bridgeGamma K lam
      | .top => bridgeGamma K lam
      | _ => 0 := by
  have hTge := bridgeT_ge K hK
  have hlt : 2 * bridgeT K - 1 < bridgeH K := by unfold bridgeH; omega
  unfold bridgeV1
  rw [valAt_eq (h := ⟨2 * bridgeT K - 1, hlt⟩)]
  have hq : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K)
      ⟨2 * bridgeT K - 1, hlt⟩ s a =
      match s with
      | .bot => ((bridgeT K : ℝ) - 1) + bridgeGamma K lam
      | .top => bridgeGamma K lam
      | _ => 0 := by
    intro a; unfold qValAt
    rw [if_pos (by dsimp; unfold bridgeH; omega), bridgeTrans_P]
    rw [(bridgeRew_phase1_eq hK hlam _ (by dsimp; omega) (by dsimp; omega) s a).1]
    simp_rw [bridgeP_stage2T hK lam ⟨2 * bridgeT K - 1, hlt⟩ (by dsimp; omega)]
    have hnext := fun s' => (bridge_val_phase2_exact hK hlam (bridgePi1 K)
      (2 * bridgeT K + 1) (le_refl _) (by omega) s').1
    have hidx : (⟨2 * bridgeT K - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = 2 * bridgeT K + 1 - 1 := by
      dsimp; omega
    have hTsub : ((3 * bridgeT K - (2 * bridgeT K + 1) : ℕ) : ℝ) = (bridgeT K : ℝ) - 1 := by
      rw [show 3 * bridgeT K - (2 * bridgeT K + 1) = bridgeT K - 1 by omega,
          Nat.cast_sub (by omega : 1 ≤ bridgeT K)]; simp
    rw [hidx]
    cases s <;> (rw [sum_dirac_mul_right, hnext]; simp [hTsub]; try ring)
  simp_rw [hq, ← Finset.sum_mul, (bridgePi1 K).sum_one, one_mul]

lemma bridgeV2_stage2T {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) (s : BridgeState K) :
    bridgeV2 K hK lam hlam (2 * bridgeT K) s =
      match s with
      | .top => ((bridgeT K : ℝ) - 1) + bridgeGamma K lam
      | .bot => bridgeGamma K lam
      | _ => 0 := by
  have hTge := bridgeT_ge K hK
  have hlt : 2 * bridgeT K - 1 < bridgeH K := by unfold bridgeH; omega
  unfold bridgeV2
  rw [valAt_eq (h := ⟨2 * bridgeT K - 1, hlt⟩)]
  have hq : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K)
      ⟨2 * bridgeT K - 1, hlt⟩ s a =
      match s with
      | .top => ((bridgeT K : ℝ) - 1) + bridgeGamma K lam
      | .bot => bridgeGamma K lam
      | _ => 0 := by
    intro a; unfold qValAt
    rw [if_pos (by dsimp; unfold bridgeH; omega), bridgeTrans_P]
    rw [(bridgeRew_phase1_eq hK hlam _ (by dsimp; omega) (by dsimp; omega) s a).2]
    simp_rw [bridgeP_stage2T hK lam ⟨2 * bridgeT K - 1, hlt⟩ (by dsimp; omega)]
    have hnext := fun s' => (bridge_val_phase2_exact hK hlam (bridgePi2 K)
      (2 * bridgeT K + 1) (le_refl _) (by omega) s').2
    have hidx : (⟨2 * bridgeT K - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = 2 * bridgeT K + 1 - 1 := by
      dsimp; omega
    have hTsub : ((3 * bridgeT K - (2 * bridgeT K + 1) : ℕ) : ℝ) = (bridgeT K : ℝ) - 1 := by
      rw [show 3 * bridgeT K - (2 * bridgeT K + 1) = bridgeT K - 1 by omega,
          Nat.cast_sub (by omega : 1 ≤ bridgeT K)]; simp
    rw [hidx]
    cases s <;> (rw [sum_dirac_mul_right, hnext]; simp [hTsub]; try ring)
  simp_rw [hq, ← Finset.sum_mul, (bridgePi2 K).sum_one, one_mul]

lemma bridgePi1_prob_p1_top {K : ℕ} (hK : 4 ≤ K) {st : ℕ}
    (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1) (hlt : st - 1 < bridgeH K) :
    (bridgePi1 K).prob ⟨st - 1, hlt⟩ .top =
      if st ≤ bridgeT K + bridgeHact K ∧ st % 2 = 1 then detAct 1 else half01 := by
  have hTge := bridgeT_ge K hK
  change bridgePi1Prob K ⟨st - 1, hlt⟩ .top = _
  unfold bridgePi1Prob; dsimp only
  have hst' : st - 1 + 1 = st := by omega
  rw [hst', if_neg (by omega), if_pos ⟨h1, h2⟩]

lemma bridgePi1_prob_p1_bot {K : ℕ} (hK : 4 ≤ K) {st : ℕ}
    (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1) (hlt : st - 1 < bridgeH K) :
    (bridgePi1 K).prob ⟨st - 1, hlt⟩ .bot =
      if st ≤ bridgeT K + bridgeHact K ∧ st % 2 = 0 then detAct 0 else half01 := by
  have hTge := bridgeT_ge K hK
  change bridgePi1Prob K ⟨st - 1, hlt⟩ .bot = _
  unfold bridgePi1Prob; dsimp only
  have hst' : st - 1 + 1 = st := by omega
  rw [hst', if_neg (by omega), if_pos ⟨h1, h2⟩]

lemma bridgePi1_prob_p1_walk {K : ℕ} (hK : 4 ≤ K) {st : ℕ}
    (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1) (hlt : st - 1 < bridgeH K)
    (k : Fin (K - 1)) :
    (bridgePi1 K).prob ⟨st - 1, hlt⟩ (.walk k) =
      if (st + walkCoord k) % 2 = 0 ∧ st + walkCoord k ≤ 2 * bridgeT K then detAct 0
      else if (st + walkCoord k) % 2 = 1 ∧ st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K then detAct 1
      else if (st + walkCoord k) % 2 = 1 ∧ st + walkCoord k ≤ 2 * bridgeT K then detAct 0
      else half01 := by
  have hTge := bridgeT_ge K hK
  change bridgePi1Prob K ⟨st - 1, hlt⟩ (.walk k) = _
  unfold bridgePi1Prob; dsimp only
  have hst' : st - 1 + 1 = st := by omega
  rw [hst', if_neg (by omega), if_pos ⟨h1, h2⟩]

lemma bridgeV1_p1_bot {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1) :
    bridgeV1 K hK lam hlam st .bot =
      if st ≤ bridgeT K + bridgeHact K ∨ st % 2 = 1 then
        bridgeGamma K lam + bridgeV1 K hK lam hlam (st + 1) .bot
      else
        bridgeGamma K lam + bridgeRbot K lam * bridgeV1 K hK lam hlam (st + 1) (.walk ⟨0, by omega⟩) +
        (1 - bridgeRbot K lam) * bridgeV1 K hK lam hlam (st + 1) .bot := by
  have hTge := bridgeT_ge K hK
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
  have hrw_b : ∀ (h : Fin (bridgeH K)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew1 K lam hlam).r h .bot a = bridgeGamma K lam := by
    intro h a h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) .bot a).1]; simp
  unfold bridgeV1
  have hqb := fun a => qVal_p1_bot hK hlam (bridgeRew1 K lam hlam) hrw_b (bridgePi1 K) st hst1 hst2 a
  have hpb := bridgePi1_prob_p1_bot hK hst1 hst2 hlt
  by_cases hact : st ≤ bridgeT K + bridgeHact K
  · rw [if_pos (Or.inl hact)]
    by_cases hp : st % 2 = 0
    · rw [if_pos ⟨hact, hp⟩] at hpb
      rw [valAt_detAct hpb, hqb 0, if_pos hact,
          if_neg (by intro hc; exact absurd hc.2 (by decide)), show st + 1 - 1 = st by omega]
    · rw [if_neg (fun hc => hp hc.2)] at hpb
      rw [valAt_half01 hpb, hqb 0, hqb 1]
      simp only [hact, hp, false_and, ↓reduceIte, show st + 1 - 1 = st by omega]; ring
  · rw [if_neg (fun hc => hact hc.1)] at hpb
    rw [valAt_half01 hpb, hqb 0, hqb 1]
    by_cases hp : st % 2 = 0
    · have h01 : (0 : ℕ) ≠ 1 := by decide
      simp only [hact, hp, h01, false_or, ↓reduceIte, show st + 1 - 1 = st by omega]; ring
    · have hp1 : st % 2 = 1 := by omega
      have h10 : (1 : ℕ) ≠ 0 := by decide
      simp only [hact, hp1, h10, false_or, ↓reduceIte, show st + 1 - 1 = st by omega]; ring

lemma bridgeV1_p1_top_buf {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1)
    (hnot_act : ¬ st ≤ bridgeT K + bridgeHact K) :
    bridgeV1 K hK lam hlam st .top =
      if st % 2 = 1 then
        bridgeGamma K lam +
          bridgeRtop K lam * bridgeV1 K hK lam hlam (st + 1) (.walk ⟨0, by omega⟩) +
          (1 - bridgeRtop K lam) * bridgeV1 K hK lam hlam (st + 1) .top
      else bridgeGamma K lam + bridgeV1 K hK lam hlam (st + 1) .top := by
  have hTge := bridgeT_ge K hK
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
  have hrw_t : ∀ (h : Fin (bridgeH K)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew1 K lam hlam).r h .top a = bridgeGamma K lam := by
    intro h a h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) .top a).1]; simp
  have hprob : (bridgePi1 K).prob ⟨st - 1, hlt⟩ .top = half01 := by
    rw [bridgePi1_prob_p1_top hK hst1 hst2 hlt, if_neg (fun hc => hnot_act hc.1)]
  have hqt := fun a => qVal_p1_top hK hlam (bridgeRew1 K lam hlam) hrw_t (bridgePi1 K) st hst1 hst2 a
  unfold bridgeV1
  rw [valAt_half01 hprob, hqt 0, hqt 1]
  by_cases hp : st % 2 = 1
  · simp only [hnot_act, hp, ↓reduceIte, show st + 1 - 1 = st by omega]; ring
  · simp only [hnot_act, hp, ↓reduceIte, show st + 1 - 1 = st by omega]; ring

-- Walk step helper for M1 Phase-1 specification
private def bridgeV1WalkTarget (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam)
    (st : ℕ) (k : Fin (K - 1)) : ℝ :=
  if (st + walkCoord k) % 2 = 0 ∧ st + walkCoord k ≤ 2 * bridgeT K then
    bridgeV1 K hK lam hlam (st + walkCoord k) .bot
  else if (st + walkCoord k) % 2 = 1 ∧ st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K then
    bridgeV1 K hK lam hlam (st + (2 * K - walkCoord k + 1)) .bot
  else if (st + walkCoord k) % 2 = 1 ∧ st + walkCoord k ≤ 2 * bridgeT K then
    bridgeV1 K hK lam hlam (st + walkCoord k) .top
  else 0

lemma bridgeV1_p1_walk_step {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1)
    (hih_w : ∀ k : Fin (K - 1), bridgeV1 K hK lam hlam (st + 1) (.walk k) =
      bridgeV1WalkTarget K hK lam hlam (st + 1) k)
    (hka1 : bridgeV1 K hK lam hlam (st + 1) .ka =
      if st + 2 ≤ 2 * bridgeT K then bridgeV1 K hK lam hlam (st + 2) .kb else 0)
    (hkb2 : st + 2 ≤ 2 * bridgeT K → bridgeV1 K hK lam hlam (st + 2) .kb =
      if st + 3 ≤ 2 * bridgeT K then bridgeV1 K hK lam hlam (st + 3) (.walk ⟨K - 2, by omega⟩) else 0)
    (hw3 : st + 3 ≤ 2 * bridgeT K → bridgeV1 K hK lam hlam (st + 3) (.walk ⟨K - 2, by omega⟩) =
      bridgeV1WalkTarget K hK lam hlam (st + 3) ⟨K - 2, by omega⟩)
    (k : Fin (K - 1)) :
    bridgeV1 K hK lam hlam st (.walk k) = bridgeV1WalkTarget K hK lam hlam st k := by
  have hTge := bridgeT_ge K hK
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
  have hk_lt := k.isLt
  have hrw_w : ∀ (h : Fin (bridgeH K)) (j : Fin (K - 1)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew1 K lam hlam).r h (.walk j) a = 0 := by
    intro h j a h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) (.walk j) a).1]; simp
  have hqw := fun a => qVal_p1_walk hK hlam (bridgeRew1 K lam hlam) hrw_w (bridgePi1 K) st hst1 hst2 k a
  have hpw := bridgePi1_prob_p1_walk hK hst1 hst2 hlt k
  unfold bridgeV1WalkTarget
  by_cases c1 : (st + walkCoord k) % 2 = 0 ∧ st + walkCoord k ≤ 2 * bridgeT K
  · rw [if_pos c1] at hpw ⊢
    unfold bridgeV1
    rw [valAt_detAct hpw, hqw 0, if_neg (by decide : (0 : Fin 3) ≠ 1)]
    change bridgeV1 K hK lam hlam (st + 1) (walkLeft st k) = _
    unfold walkLeft
    by_cases hk0 : k.val = 0
    · rw [dif_pos hk0, if_neg (by unfold walkCoord at c1; omega)]
      congr 1; unfold walkCoord; omega
    · rw [dif_neg hk0, hih_w ⟨k.val - 1, by omega⟩]; unfold bridgeV1WalkTarget
      have hc1' : (st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 0 ∧
          st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ ≤ 2 * bridgeT K := by
        unfold walkCoord at c1 ⊢; dsimp only; omega
      rw [if_pos hc1']; congr 1; unfold walkCoord; dsimp only; omega
  · rw [if_neg c1] at hpw ⊢
    by_cases c2 : (st + walkCoord k) % 2 = 1 ∧ st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K
    · rw [if_pos c2] at hpw ⊢
      unfold bridgeV1
      rw [valAt_detAct hpw, hqw 1, if_pos rfl]
      change bridgeV1 K hK lam hlam (st + 1) (walkRight k) = _
      unfold walkRight
      by_cases hkr : k.val + 1 < K - 1
      · rw [dif_pos hkr, hih_w ⟨k.val + 1, hkr⟩]; unfold bridgeV1WalkTarget
        have hc1' : ¬ ((st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩) % 2 = 0 ∧
            st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩ ≤ 2 * bridgeT K) := by
          unfold walkCoord at c2 ⊢; dsimp only; omega
        have hc2' : (st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩) % 2 = 1 ∧
            st + 1 + (2 * K - walkCoord (K := K) ⟨k.val + 1, hkr⟩ + 1) ≤ 2 * bridgeT K := by
          unfold walkCoord at c2 ⊢; dsimp only; omega
        rw [if_neg hc1', if_pos hc2']; congr 1; unfold walkCoord; dsimp only; omega
      · rw [dif_neg hkr]
        have hkc : walkCoord k = K - 1 := by unfold walkCoord; omega
        rw [hka1, if_pos (by omega), hkb2 (by omega), if_pos (by omega), hw3 (by omega)]
        unfold bridgeV1WalkTarget
        have hc1' : (st + 3 + walkCoord (K := K) ⟨K - 2, by omega⟩) % 2 = 0 ∧
            st + 3 + walkCoord (K := K) ⟨K - 2, by omega⟩ ≤ 2 * bridgeT K := by
          unfold walkCoord at c2 hkc ⊢; dsimp only; omega
        rw [if_pos hc1']; congr 1; unfold walkCoord at hkc ⊢; dsimp only; omega
    · rw [if_neg c2] at hpw ⊢
      by_cases c3 : (st + walkCoord k) % 2 = 1 ∧ st + walkCoord k ≤ 2 * bridgeT K
      · rw [if_pos c3] at hpw ⊢
        unfold bridgeV1
        rw [valAt_detAct hpw, hqw 0, if_neg (by decide : (0 : Fin 3) ≠ 1)]
        change bridgeV1 K hK lam hlam (st + 1) (walkLeft st k) = _
        unfold walkLeft
        by_cases hk0 : k.val = 0
        · rw [dif_pos hk0, if_pos (by unfold walkCoord at c3; omega)]
          congr 1; unfold walkCoord; omega
        · rw [dif_neg hk0, hih_w ⟨k.val - 1, by omega⟩]; unfold bridgeV1WalkTarget
          have hc1' : ¬ ((st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 0 ∧
              st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ ≤ 2 * bridgeT K) := by
            unfold walkCoord at c3 ⊢; dsimp only; omega
          have hc2' : ¬ ((st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 1 ∧
              st + 1 + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K) := by
            unfold walkCoord at c2 c3 ⊢; dsimp only; omega
          have hc3' : (st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 1 ∧
              st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ ≤ 2 * bridgeT K := by
            unfold walkCoord at c3 ⊢; dsimp only; omega
          rw [if_neg hc1', if_neg hc2', if_pos hc3']; congr 1; unfold walkCoord; dsimp only; omega
      · rw [if_neg c3] at hpw ⊢
        have hgt : st + walkCoord k > 2 * bridgeT K := by omega
        unfold bridgeV1
        rw [valAt_half01 hpw, hqw 0, hqw 1, if_neg (by decide : (0 : Fin 3) ≠ 1), if_pos rfl]
        have hL0 : bridgeV1 K hK lam hlam (st + 1) (walkLeft st k) = 0 := by
          have hk_pos : k.val ≠ 0 := by unfold walkCoord at hgt; omega
          unfold walkLeft; rw [dif_neg hk_pos, hih_w ⟨k.val - 1, by omega⟩]; unfold bridgeV1WalkTarget
          have hgt' : st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ > 2 * bridgeT K := by
            unfold walkCoord at hgt ⊢; dsimp only; omega
          have hgt2' : st + 1 + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) > 2 * bridgeT K := by
            unfold walkCoord at hgt ⊢; dsimp only; omega
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hR0 : bridgeV1 K hK lam hlam (st + 1) (walkRight k) = 0 := by
          unfold walkRight
          by_cases hkr : k.val + 1 < K - 1
          · rw [dif_pos hkr, hih_w ⟨k.val + 1, hkr⟩]; unfold bridgeV1WalkTarget
            have hgt' : st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩ > 2 * bridgeT K := by
              unfold walkCoord at hgt ⊢; dsimp only; omega
            have hgt2' : st + 1 + (2 * K - walkCoord (K := K) ⟨k.val + 1, hkr⟩ + 1) > 2 * bridgeT K := by
              unfold walkCoord at hgt ⊢; dsimp only; omega
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          · rw [dif_neg hkr, hka1]
            by_cases h2 : st + 2 ≤ 2 * bridgeT K
            · rw [if_pos h2, hkb2 h2]
              by_cases h3 : st + 3 ≤ 2 * bridgeT K
              · rw [if_pos h3, hw3 h3]; unfold bridgeV1WalkTarget
                have hgt' : st + 3 + walkCoord (K := K) ⟨K - 2, by omega⟩ > 2 * bridgeT K := by
                  unfold walkCoord at hgt ⊢; dsimp only; omega
                have hgt2' : st + 3 + (2 * K - walkCoord (K := K) ⟨K - 2, by omega⟩ + 1) > 2 * bridgeT K := by
                  unfold walkCoord at hgt ⊢; dsimp only; omega
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              · rw [if_neg h3]
            · rw [if_neg h2]
        rw [show valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) st (walkLeft st k) =
            bridgeV1 K hK lam hlam (st + 1) (walkLeft st k) by unfold bridgeV1; simp,
            show valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) st (walkRight k) =
            bridgeV1 K hK lam hlam (st + 1) (walkRight k) by unfold bridgeV1; simp,
            hL0, hR0]
        ring

lemma bridgeV1_p1_top_tail_step {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1)
    (htail : 2 * bridgeT K - 2 * K + 1 ≤ st)
    (hih_top1 : bridgeV1 K hK lam hlam (st + 1) .top ≥ bridgeGamma K lam)
    (hih_top_even : st + 1 < 2 * bridgeT K → (st + 1) % 2 = 0 →
      bridgeV1 K hK lam hlam (st + 1) .top = bridgeGamma K lam + bridgeV1 K hK lam hlam (st + 2) .top)
    (hwalk1 : bridgeV1 K hK lam hlam (st + 1) (.walk ⟨0, by omega⟩) =
      bridgeV1WalkTarget K hK lam hlam (st + 1) ⟨0, by omega⟩) :
    bridgeV1 K hK lam hlam st .top ≥ bridgeGamma K lam ∧
    bridgeV1 K hK lam hlam st .top ≥
      bridgeV1 K hK lam hlam (st + 1) .top + (1 - bridgeRtop K lam) * bridgeGamma K lam ∧
    (st % 2 = 0 →
      bridgeV1 K hK lam hlam st .top = bridgeGamma K lam + bridgeV1 K hK lam hlam (st + 1) .top) := by
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrt0 := (bridgeRtop_pos hK hlam).le
  have hrt_le := bridgeRtop_le_28 hK hlam
  have hnot_act : ¬ st ≤ bridgeT K + bridgeHact K := by
    have hT_eq : bridgeT K = bridgeHact K + bridgeHbuf K := rfl
    unfold bridgeHbuf at hT_eq; omega
  have hVt := bridgeV1_p1_top_buf hK hlam hst1 hst2 hnot_act
  have h1m : 0 ≤ (1 - bridgeRtop K lam) * bridgeGamma K lam :=
    mul_nonneg (by linarith only [hrt_le]) hgp.le
  have hrtg : 0 ≤ bridgeRtop K lam * bridgeGamma K lam := mul_nonneg hrt0 hgp.le
  by_cases hp : st % 2 = 1
  · rw [hVt, if_pos hp]
    by_cases hlast : st = 2 * bridgeT K - 1
    · have hst1_eq : st + 1 = 2 * bridgeT K := by omega
      have hwalk0 : bridgeV1 K hK lam hlam (st + 1) (.walk ⟨0, by omega⟩) = 0 := by
        rw [hst1_eq, bridgeV1_stage2T hK hlam]
      have htop2T : bridgeV1 K hK lam hlam (st + 1) .top = bridgeGamma K lam := by
        rw [hst1_eq, bridgeV1_stage2T hK hlam]
      rw [hwalk0, htop2T]
      refine ⟨by linarith only [h1m], by linarith only [h1m], fun h0 => by omega⟩
    · unfold bridgeV1WalkTarget at hwalk1
      have hwc : walkCoord (K := K) ⟨0, by omega⟩ = 1 := rfl
      rw [hwc] at hwalk1
      have hc1 : ¬ ((st + 1 + 1) % 2 = 0 ∧ st + 1 + 1 ≤ 2 * bridgeT K) := by omega
      have hc2 : ¬ ((st + 1 + 1) % 2 = 1 ∧ st + 1 + (2 * K - 1 + 1) ≤ 2 * bridgeT K) := by omega
      have hc3 : (st + 1 + 1) % 2 = 1 ∧ st + 1 + 1 ≤ 2 * bridgeT K := by omega
      rw [if_neg hc1, if_neg hc2, if_pos hc3] at hwalk1
      have htop_even := hih_top_even (by omega) (by omega)
      rw [hwalk1, show st + 1 + 1 = st + 2 by omega]
      have hstep_eq : bridgeGamma K lam +
          bridgeRtop K lam * bridgeV1 K hK lam hlam (st + 2) .top +
          (1 - bridgeRtop K lam) * bridgeV1 K hK lam hlam (st + 1) .top =
          bridgeV1 K hK lam hlam (st + 1) .top + (1 - bridgeRtop K lam) * bridgeGamma K lam := by
        rw [htop_even]; ring
      rw [hstep_eq]
      refine ⟨by linarith only [hih_top1, h1m], le_refl _, fun h0 => by omega⟩
  · rw [hVt, if_neg hp]
    refine ⟨by linarith only [hih_top1, hgp], by linarith only [hrtg], fun _ => rfl⟩

-- Exact Phase-1 specification for M1 / π₁*
lemma bridgeV1_phase1_spec {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    ∀ (st : ℕ), bridgeT K + 1 ≤ st → st ≤ 2 * bridgeT K →
      (bridgeV1 K hK lam hlam st .bot ≥ ((bridgeT K : ℝ) - 1) + bridgeGamma K lam ∧
       (st < 2 * bridgeT K →
         bridgeV1 K hK lam hlam st .bot ≥
           bridgeV1 K hK lam hlam (st + 1) .bot + (1 - bridgeRbot K lam) * bridgeGamma K lam) ∧
       (st < 2 * bridgeT K → st % 2 = 1 →
         bridgeV1 K hK lam hlam st .bot = bridgeGamma K lam + bridgeV1 K hK lam hlam (st + 1) .bot)) ∧
      (2 * bridgeT K - 2 * K + 1 ≤ st →
        bridgeV1 K hK lam hlam st .top ≥ bridgeGamma K lam ∧
        (st < 2 * bridgeT K →
          bridgeV1 K hK lam hlam st .top ≥
            bridgeV1 K hK lam hlam (st + 1) .top + (1 - bridgeRtop K lam) * bridgeGamma K lam) ∧
        (st < 2 * bridgeT K → st % 2 = 0 →
          bridgeV1 K hK lam hlam st .top = bridgeGamma K lam + bridgeV1 K hK lam hlam (st + 1) .top)) ∧
      (∀ k : Fin (K - 1),
        bridgeV1 K hK lam hlam st (.walk k) = bridgeV1WalkTarget K hK lam hlam st k) ∧
      (bridgeV1 K hK lam hlam st .ka =
          (if st + 1 ≤ 2 * bridgeT K then bridgeV1 K hK lam hlam (st + 1) .kb else 0) ∧
       bridgeV1 K hK lam hlam st .kb =
          (if st + 1 ≤ 2 * bridgeT K then bridgeV1 K hK lam hlam (st + 1) (.walk ⟨K - 2, by omega⟩) else 0) ∧
       bridgeV1 K hK lam hlam st .init = 0 ∧
       bridgeV1 K hK lam hlam st .stuck = 0 ∧
       bridgeV1 K hK lam hlam st .dummy = 0) := by
  have hTge := bridgeT_ge K hK
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrt_le := bridgeRtop_le_28 hK hlam
  have hrb_lt := bridgeRbot_lt_Rtop hK hlam
  have hrw_o : ∀ (h : Fin (bridgeH K)) s a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      s ≠ .top → s ≠ .bot → (bridgeRew1 K lam hlam).r h s a = 0 := by
    intro h s a h1 h2 ht hb; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) s a).1]; simp [ht, hb]
  intro st hst1 hst2
  induction hd : 2 * bridgeT K - st using Nat.strong_induction_on generalizing st with
  | _ d ih =>
    by_cases h2T : st = 2 * bridgeT K
    · subst h2T
      refine ⟨⟨?_, fun h => by omega, fun h => by omega⟩,
              fun _ => ⟨?_, fun h => by omega, fun h => by omega⟩, ?_, ?_⟩
      · rw [bridgeV1_stage2T hK hlam .bot]
      · rw [bridgeV1_stage2T hK hlam .top]
      · intro k; rw [bridgeV1_stage2T hK hlam (.walk k)]; unfold bridgeV1WalkTarget
        have hc1 : 1 ≤ walkCoord k := by unfold walkCoord; omega
        have hc2 : walkCoord k ≤ K - 1 := by unfold walkCoord; have := k.isLt; omega
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [bridgeV1_stage2T hK hlam .ka, if_neg (by omega)]
        · rw [bridgeV1_stage2T hK hlam .kb, if_neg (by omega)]
        · rw [bridgeV1_stage2T hK hlam .init]
        · rw [bridgeV1_stage2T hK hlam .stuck]
        · rw [bridgeV1_stage2T hK hlam .dummy]
    · have hst2' : st ≤ 2 * bridgeT K - 1 := by omega
      have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
      have hih1 := ih (2 * bridgeT K - (st + 1)) (by omega) (st + 1) (by omega) (by omega) rfl
      have hother := fun a => qVal_p1_other hK hlam (bridgeRew1 K lam hlam) hrw_o (bridgePi1 K) st hst1 hst2' a
      have hV_other : ∀ s ∈ ({.ka, .kb, .init, .stuck, .dummy} : Finset (BridgeState K)),
          bridgeV1 K hK lam hlam st s =
            qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) ⟨st - 1, hlt⟩ s 0 := by
        intro s hs; unfold bridgeV1; rw [valAt_eq (h := ⟨st - 1, hlt⟩)]
        have heq : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) ⟨st - 1, hlt⟩ s a =
            qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) ⟨st - 1, hlt⟩ s 0 := by
          intro a; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl
          · rw [(hother a).1, (hother 0).1]
          · rw [(hother a).2.1, (hother 0).2.1]
          · rw [(hother a).2.2.1, (hother 0).2.2.1]
          · rw [(hother a).2.2.2.1, (hother 0).2.2.2.1]
          · rw [(hother a).2.2.2.2, (hother 0).2.2.2.2]
        simp_rw [heq, ← Finset.sum_mul, (bridgePi1 K).sum_one, one_mul]
      have hbot_spec :
          bridgeV1 K hK lam hlam st .bot ≥ ((bridgeT K : ℝ) - 1) + bridgeGamma K lam ∧
          bridgeV1 K hK lam hlam st .bot ≥
            bridgeV1 K hK lam hlam (st + 1) .bot + (1 - bridgeRbot K lam) * bridgeGamma K lam ∧
          (st % 2 = 1 →
            bridgeV1 K hK lam hlam st .bot = bridgeGamma K lam + bridgeV1 K hK lam hlam (st + 1) .bot) := by
        have hV_bot := bridgeV1_p1_bot hK hlam hst1 hst2'
        have hrb0 := (bridgeRbot_pos hK hlam).le
        by_cases hc : st ≤ bridgeT K + bridgeHact K ∨ st % 2 = 1
        · rw [hV_bot, if_pos hc]
          have h1 : 0 ≤ bridgeRbot K lam * bridgeGamma K lam := mul_nonneg hrb0 hgp.le
          refine ⟨by linarith only [hih1.1.1, hgp], by linarith only [h1], fun _ => rfl⟩
        · rw [hV_bot, if_neg hc]
          have hwalk1 := hih1.2.2.1 ⟨0, by omega⟩
          unfold bridgeV1WalkTarget at hwalk1
          have hwc : walkCoord (K := K) ⟨0, by omega⟩ = 1 := rfl
          rw [hwc] at hwalk1
          have hc0 : (st + 1 + 1) % 2 = 0 ∧ st + 1 + 1 ≤ 2 * bridgeT K := by omega
          rw [if_pos hc0] at hwalk1
          have hbot_next_odd := hih1.1.2.2 (by omega) (by omega)
          rw [hwalk1, show st + 1 + 1 = st + 2 by omega]
          have hstep_eq : bridgeGamma K lam +
              bridgeRbot K lam * bridgeV1 K hK lam hlam (st + 2) .bot +
              (1 - bridgeRbot K lam) * bridgeV1 K hK lam hlam (st + 1) .bot =
              bridgeV1 K hK lam hlam (st + 1) .bot + (1 - bridgeRbot K lam) * bridgeGamma K lam := by
            rw [hbot_next_odd]; ring
          rw [hstep_eq]
          have h1 : 0 ≤ (1 - bridgeRbot K lam) * bridgeGamma K lam :=
            mul_nonneg (by linarith only [hrb_lt, hrt_le]) hgp.le
          refine ⟨by linarith only [hih1.1.1, h1], le_refl _, fun h1' => by omega⟩
      have htop_spec : 2 * bridgeT K - 2 * K + 1 ≤ st →
          bridgeV1 K hK lam hlam st .top ≥ bridgeGamma K lam ∧
          bridgeV1 K hK lam hlam st .top ≥
            bridgeV1 K hK lam hlam (st + 1) .top + (1 - bridgeRtop K lam) * bridgeGamma K lam ∧
          (st % 2 = 0 →
            bridgeV1 K hK lam hlam st .top = bridgeGamma K lam + bridgeV1 K hK lam hlam (st + 1) .top) := by
        intro htail
        have hih_t := hih1.2.1 (by omega)
        exact bridgeV1_p1_top_tail_step hK hlam hst1 hst2' htail hih_t.1 hih_t.2.2 (hih1.2.2.1 ⟨0, by omega⟩)
      have hwalk_spec : ∀ k : Fin (K - 1),
          bridgeV1 K hK lam hlam st (.walk k) = bridgeV1WalkTarget K hK lam hlam st k := by
        refine bridgeV1_p1_walk_step hK hlam hst1 hst2' hih1.2.2.1 hih1.2.2.2.1 ?_ ?_
        · intro h2
          exact (ih (2 * bridgeT K - (st + 2)) (by omega) (st + 2) (by omega) h2 rfl).2.2.2.2.1
        · intro h3
          exact (ih (2 * bridgeT K - (st + 3)) (by omega) (st + 3) (by omega) h3 rfl).2.2.1 ⟨K - 2, by omega⟩
      have hV1_succ : ∀ s, valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) st s =
          bridgeV1 K hK lam hlam (st + 1) s := fun s => by unfold bridgeV1; rw [Nat.add_sub_cancel]
      refine ⟨⟨hbot_spec.1, fun _ => hbot_spec.2.1, fun _ => hbot_spec.2.2⟩,
              fun htail => ⟨(htop_spec htail).1, fun _ => (htop_spec htail).2.1, fun _ => (htop_spec htail).2.2⟩,
              hwalk_spec, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hV_other .ka (by simp), (hother 0).1, if_pos (by omega), hV1_succ]
      · rw [hV_other .kb (by simp), (hother 0).2.1, if_pos (by omega), hV1_succ]
      · rw [hV_other .init (by simp), (hother 0).2.2.1, hV1_succ]; exact hih1.2.2.2.2.2.1
      · rw [hV_other .stuck (by simp), (hother 0).2.2.2.1, hV1_succ]; exact hih1.2.2.2.2.2.2.1
      · rw [hV_other .dummy (by simp), (hother 0).2.2.2.2, hV1_succ]; exact hih1.2.2.2.2.2.2.2

-- Strict monotonicity corollaries from bridgeV1_phase1_spec
lemma bridgeV1_bot_strictAnti {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {s1 s2 : ℕ} (h1 : bridgeT K + 1 ≤ s1) (hlt : s1 < s2) (h2 : s2 ≤ 2 * bridgeT K) :
    bridgeV1 K hK lam hlam s2 .bot < bridgeV1 K hK lam hlam s1 .bot := by
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrb_lt : bridgeRbot K lam < 1 := by linarith [bridgeRbot_lt_Rtop hK hlam, bridgeRtop_le_28 hK hlam]
  induction hd : s2 - s1 generalizing s1 with
  | zero => omega
  | succ m ih =>
    have hstep : bridgeV1 K hK lam hlam (s1 + 1) .bot < bridgeV1 K hK lam hlam s1 .bot := by
      have := (bridgeV1_phase1_spec hK hlam s1 h1 (by omega)).1.2.1 (by omega)
      nlinarith only [this, hgp, hrb_lt]
    by_cases hm : m = 0
    · have : s2 = s1 + 1 := by omega
      rwa [this]
    · exact lt_trans (ih (s1 := s1 + 1) (by omega) (by omega) (by omega)) hstep

lemma bridgeV1_top_tail_strictAnti {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {s1 s2 : ℕ} (h1 : 2 * bridgeT K - 2 * K + 1 ≤ s1) (hlt : s1 < s2) (h2 : s2 ≤ 2 * bridgeT K) :
    bridgeV1 K hK lam hlam s2 .top < bridgeV1 K hK lam hlam s1 .top := by
  have hTge := bridgeT_ge K hK
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrt_lt : bridgeRtop K lam < 1 := by linarith [bridgeRtop_le_28 hK hlam]
  have hlo : bridgeT K + 1 ≤ 2 * bridgeT K - 2 * K + 1 := by
    unfold bridgeT bridgeHact bridgeHbuf; omega
  induction hd : s2 - s1 generalizing s1 with
  | zero => omega
  | succ m ih =>
    have hstep : bridgeV1 K hK lam hlam (s1 + 1) .top < bridgeV1 K hK lam hlam s1 .top := by
      have := ((bridgeV1_phase1_spec hK hlam s1 (by omega) (by omega)).2.1 h1).2.1 (by omega)
      nlinarith only [this, hgp, hrt_lt]
    by_cases hm : m = 0
    · have : s2 = s1 + 1 := by omega
      rwa [this]
    · exact lt_trans (ih (s1 := s1 + 1) (by omega) (by omega) (by omega)) hstep

-- M1 Value Lower Bound and Exact Bellman Optimality (Lemma 2.3 Part A & C)

lemma bridge_non_target_lt_target_M1 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    (89 / 100 : ℝ) * ((bridgeT K : ℝ) - 1) + (bridgeT K : ℝ) * bridgeGamma K lam <
      ((bridgeT K : ℝ) - 1) := by
  have hTge : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast bridgeT_ge K hK
  have hTg : (bridgeT K : ℝ) * bridgeGamma K lam ≤ 1 / 300 := by
    rw [bridgeT_mul_gamma hlam]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

lemma bridgeV1_top_act_lower {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    bridgeV1 K hK lam hlam (bridgeT K + 1) .top ≥
      (1 - (1 - 2 * bridgeRtop K lam) ^ (K * K)) * ((bridgeT K : ℝ) - 1) := by
  have hTge := bridgeT_ge K hK
  have hTe := bridgeT_even K
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrp := bridgeRtop_pos hK hlam
  have h2r : 2 * bridgeRtop K lam ≤ 1 / 14 := by linarith [bridgeRtop_le_28 hK hlam]
  have hT1_nn : (0 : ℝ) ≤ (bridgeT K : ℝ) - 1 := by
    have : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast hTge
    linarith
  have hrw_t : ∀ (h : Fin (bridgeH K)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew1 K lam hlam).r h .top a = bridgeGamma K lam := by
    intro h a h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) .top a).1]; simp
  have hind : ∀ d : ℕ, d ≤ bridgeHact K →
      bridgeV1 K hK lam hlam (bridgeT K + bridgeHact K + 1 - d) .top ≥
        (1 - (1 - 2 * bridgeRtop K lam) ^ (d / 2)) * ((bridgeT K : ℝ) - 1) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.zero_div, pow_zero, sub_self, zero_mul]
      unfold bridgeV1
      exact (valAt_bounds (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam) (bridgePi1 K) _ .top).1
    | succ d ih =>
      intro hd
      generalize hu_def : bridgeT K + bridgeHact K + 1 - (d + 1) = u
      have hHact_eq : bridgeHact K = 2 * (K * K) := by unfold bridgeHact; ring
      have hT_eq : bridgeT K = bridgeHact K + (2 * K + 4) := rfl
      have hu1 : bridgeT K + 1 ≤ u := by omega
      have hu2 : u ≤ bridgeT K + bridgeHact K := by omega
      have hu2' : u ≤ 2 * bridgeT K - 1 := by omega
      have hlt : u - 1 < bridgeH K := by unfold bridgeH; omega
      have hih := ih (by omega)
      rw [show bridgeT K + bridgeHact K + 1 - d = u + 1 by omega] at hih
      have hpt := bridgePi1_prob_p1_top hK hu1 hu2' hlt
      have hqt := fun a => qVal_p1_top hK hlam (bridgeRew1 K lam hlam) hrw_t (bridgePi1 K) u hu1 hu2' a
      have hV1_succ : ∀ s, valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) u s =
          bridgeV1 K hK lam hlam (u + 1) s := fun s => by unfold bridgeV1; rw [Nat.add_sub_cancel]
      by_cases hp : u % 2 = 1
      · rw [if_pos ⟨hu2, hp⟩] at hpt
        have hVt : bridgeV1 K hK lam hlam u .top =
            bridgeGamma K lam +
              (2 * bridgeRtop K lam) * bridgeV1 K hK lam hlam (u + 1) (.walk ⟨0, by omega⟩) +
              (1 - 2 * bridgeRtop K lam) * bridgeV1 K hK lam hlam (u + 1) .top := by
          rw [show bridgeV1 K hK lam hlam u .top =
                valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) (u - 1) .top from rfl,
              valAt_detAct hpt, hqt 1, if_pos hu2, if_pos ⟨hp, rfl⟩, hV1_succ, hV1_succ]; ring
        have hw_ge : bridgeV1 K hK lam hlam (u + 1) (.walk ⟨0, by omega⟩) ≥ (bridgeT K : ℝ) - 1 := by
          have hw := (bridgeV1_phase1_spec hK hlam (u + 1) (by omega) (by omega)).2.2.1 ⟨0, by omega⟩
          unfold bridgeV1WalkTarget at hw
          have hwc : walkCoord (K := K) ⟨0, by omega⟩ = 1 := rfl
          rw [hwc] at hw
          have hc1 : ¬ ((u + 1 + 1) % 2 = 0 ∧ u + 1 + 1 ≤ 2 * bridgeT K) := by omega
          have hc2 : (u + 1 + 1) % 2 = 1 ∧ u + 1 + (2 * K - 1 + 1) ≤ 2 * bridgeT K := by omega
          rw [if_neg hc1, if_pos hc2] at hw
          rw [hw]
          have hbot := (bridgeV1_phase1_spec hK hlam (u + 1 + (2 * K - 1 + 1)) (by omega) (by omega)).1.1
          linarith only [hbot, hgp]
        have hdiv : (d + 1) / 2 = d / 2 + 1 := by omega
        rw [hVt, hdiv, pow_succ]
        have hcomb : (2 * bridgeRtop K lam) * ((bridgeT K : ℝ) - 1) +
            (1 - 2 * bridgeRtop K lam) * ((1 - (1 - 2 * bridgeRtop K lam) ^ (d / 2)) * ((bridgeT K : ℝ) - 1)) =
            (1 - (1 - 2 * bridgeRtop K lam) ^ (d / 2) * (1 - 2 * bridgeRtop K lam)) * ((bridgeT K : ℝ) - 1) := by
          ring
        have h1' : (2 * bridgeRtop K lam) * ((bridgeT K : ℝ) - 1) ≤
            (2 * bridgeRtop K lam) * bridgeV1 K hK lam hlam (u + 1) (.walk ⟨0, by omega⟩) :=
          mul_le_mul_of_nonneg_left hw_ge (by linarith only [hrp])
        have h2' : (1 - 2 * bridgeRtop K lam) * ((1 - (1 - 2 * bridgeRtop K lam) ^ (d / 2)) * ((bridgeT K : ℝ) - 1)) ≤
            (1 - 2 * bridgeRtop K lam) * bridgeV1 K hK lam hlam (u + 1) .top :=
          mul_le_mul_of_nonneg_left hih (by linarith only [h2r])
        linarith only [hgp, hcomb, h1', h2']
      · rw [if_neg (fun hc => hp hc.2)] at hpt
        have hVt : bridgeV1 K hK lam hlam u .top =
            bridgeGamma K lam + bridgeV1 K hK lam hlam (u + 1) .top := by
          rw [show bridgeV1 K hK lam hlam u .top =
                valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) (u - 1) .top from rfl,
              valAt_half01 hpt, hqt 0, hqt 1]
          simp only [hu2, hp, false_and, ↓reduceIte, hV1_succ]; ring
        have hdiv : (d + 1) / 2 = d / 2 := by omega
        rw [hVt, hdiv]; linarith only [hgp, hih]
  have h := hind (bridgeHact K) (le_refl _)
  have hHdiv : bridgeHact K / 2 = K * K := by
    rw [show bridgeHact K = 2 * (K * K) by unfold bridgeHact; ring]
    exact Nat.mul_div_right _ (by omega)
  rw [show bridgeT K + bridgeHact K + 1 - bridgeHact K = bridgeT K + 1 by omega, hHdiv] at h
  exact h

lemma bridgeV1_phase0_exact {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (st : ℕ) (hst1 : 2 ≤ st) (hst2 : st ≤ bridgeT K) (s : BridgeState K) :
    bridgeV1 K hK lam hlam st s =
      (if s = .top then ((bridgeT K - st : ℕ) : ℝ) else 0) + bridgeV1 K hK lam hlam (bridgeT K) s := by
  have hTge := bridgeT_ge K hK
  induction hd : bridgeT K - st generalizing st with
  | zero =>
    have : st = bridgeT K := by omega
    subst this; simp
  | succ m ih =>
    have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
    have hih := ih (st + 1) (by omega) (by omega) (by omega)
    have hV1_succ : valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) st s =
        bridgeV1 K hK lam hlam (st + 1) s := by unfold bridgeV1; rw [Nat.add_sub_cancel]
    have hq : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K)
        ⟨st - 1, hlt⟩ s a = (if s = .top then (1 : ℝ) else 0) + bridgeV1 K hK lam hlam (st + 1) s := by
      intro a; unfold qValAt
      rw [if_pos (by dsimp; unfold bridgeH; omega), bridgeTrans_P,
          show (⟨st - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = st by dsimp; omega]
      simp_rw [bridgeP_phase0 hK lam ⟨st - 1, hlt⟩ (by dsimp; omega) (by dsimp; omega)]
      rw [sum_dirac_mul_right, hV1_succ]
      unfold bridgeRew1; dsimp only
      have hst' : st - 1 + 1 = st := by omega
      rw [hst', if_neg (by omega), if_pos (by omega)]
    have hV : bridgeV1 K hK lam hlam st s =
        (if s = .top then (1 : ℝ) else 0) + bridgeV1 K hK lam hlam (st + 1) s := by
      unfold bridgeV1; rw [valAt_eq (h := ⟨st - 1, hlt⟩)]
      simp_rw [hq, ← Finset.sum_mul, (bridgePi1 K).sum_one, one_mul]; rfl
    rw [hV, hih]
    split_ifs <;> (push_cast; ring)

lemma bridgeV1_stage2_bounds {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    bridgeV1 K hK lam hlam 2 .top ≥
      ((bridgeT K : ℝ) - 1) * (1 + (1 - Real.exp (-1)) / lam) ∧
    bridgeV1 K hK lam hlam 2 .bot ≤
      ((bridgeT K : ℝ) - 1) + (bridgeT K : ℝ) * bridgeGamma K lam ∧
    bridgeV1 K hK lam hlam 2 .dummy = 0 := by
  have hTge := bridgeT_ge K hK
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrp := bridgeR_pos hK hlam
  have hrt_gt : bridgeR K lam < bridgeRtop K lam :=
    lt_trans (bridgeR_lt_Rbot hK hlam) (bridgeRbot_lt_Rtop hK hlam)
  have hT1_nn : (0 : ℝ) ≤ (bridgeT K : ℝ) - 1 := by
    have : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast hTge
    linarith
  have hltT : bridgeT K - 1 < bridgeH K := by unfold bridgeH; omega
  have hV1_T1 : ∀ s, valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) (bridgeT K) s =
      bridgeV1 K hK lam hlam (bridgeT K + 1) s := fun s => by unfold bridgeV1; rw [Nat.add_sub_cancel]
  have hVT_eq : ∀ s, bridgeV1 K hK lam hlam (bridgeT K) s =
      (if s = .top then (1 : ℝ) else 0) +
        ∑ s' : BridgeState K, bridgeP K hK lam ⟨bridgeT K - 1, hltT⟩ s 0 s' *
          bridgeV1 K hK lam hlam (bridgeT K + 1) s' := by
    intro s
    rw [show bridgeV1 K hK lam hlam (bridgeT K) s =
          valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) (bridgeT K - 1) s from rfl,
        valAt_eq (h := ⟨bridgeT K - 1, hltT⟩)]
    have hq : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K)
        ⟨bridgeT K - 1, hltT⟩ s a =
        (if s = .top then (1 : ℝ) else 0) +
          ∑ s' : BridgeState K, bridgeP K hK lam ⟨bridgeT K - 1, hltT⟩ s 0 s' *
            bridgeV1 K hK lam hlam (bridgeT K + 1) s' := by
      intro a; unfold qValAt
      rw [if_pos (by dsimp; unfold bridgeH; omega), bridgeTrans_P,
          show (⟨bridgeT K - 1, hltT⟩ : Fin (bridgeH K)).val + 1 = bridgeT K by dsimp; omega]
      simp_rw [hV1_T1, bridgeP_stageT hK lam ⟨bridgeT K - 1, hltT⟩ (by dsimp; omega)]
      unfold bridgeRew1; dsimp only
      have hT' : bridgeT K - 1 + 1 = bridgeT K := by omega
      rw [hT', if_neg (by omega), if_pos (le_refl _)]
    simp_rw [hq, ← Finset.sum_mul, (bridgePi1 K).sum_one, one_mul]
  have hseed_ge : ∀ s ∈ ({.ka, .kb} : Finset (BridgeState K)),
      bridgeV1 K hK lam hlam (bridgeT K + 1) s ≥ (bridgeT K : ℝ) - 1 := by
    intro s hs
    have hT_eq : bridgeT K = 2 * K * K + (2 * K + 4) := rfl
    have h1 := bridgeV1_phase1_spec hK hlam (bridgeT K + 1) (le_refl _) (by omega)
    have h2 := bridgeV1_phase1_spec hK hlam (bridgeT K + 2) (by omega) (by omega)
    have h3 := bridgeV1_phase1_spec hK hlam (bridgeT K + 3) (by omega) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [h1.2.2.2.1, if_pos (by omega), h2.2.2.2.2.1, if_pos (by omega), h3.2.2.1 ⟨K - 2, by omega⟩]
      unfold bridgeV1WalkTarget
      have hwc : walkCoord (K := K) ⟨K - 2, by omega⟩ = K - 1 := by unfold walkCoord; dsimp only; omega
      rw [hwc]
      by_cases hp : (bridgeT K + 3 + (K - 1)) % 2 = 0
      · rw [if_pos ⟨hp, by omega⟩]
        have hb := (bridgeV1_phase1_spec hK hlam (bridgeT K + 3 + (K - 1)) (by omega) (by omega)).1.1
        linarith only [hb, hgp]
      · have hp1 : (bridgeT K + 3 + (K - 1)) % 2 = 1 := by omega
        rw [if_neg (fun hc => hp hc.1), if_pos ⟨hp1, by omega⟩]
        have hb := (bridgeV1_phase1_spec hK hlam (bridgeT K + 3 + (2 * K - (K - 1) + 1)) (by omega) (by omega)).1.1
        linarith only [hb, hgp]
    · rw [h1.2.2.2.2.1, if_pos (by omega), h2.2.2.1 ⟨K - 2, by omega⟩]
      unfold bridgeV1WalkTarget
      have hwc : walkCoord (K := K) ⟨K - 2, by omega⟩ = K - 1 := by unfold walkCoord; dsimp only; omega
      rw [hwc]
      by_cases hp : (bridgeT K + 2 + (K - 1)) % 2 = 0
      · rw [if_pos ⟨hp, by omega⟩]
        have hb := (bridgeV1_phase1_spec hK hlam (bridgeT K + 2 + (K - 1)) (by omega) (by omega)).1.1
        linarith only [hb, hgp]
      · have hp1 : (bridgeT K + 2 + (K - 1)) % 2 = 1 := by omega
        rw [if_neg (fun hc => hp hc.1), if_pos ⟨hp1, by omega⟩]
        have hb := (bridgeV1_phase1_spec hK hlam (bridgeT K + 2 + (2 * K - (K - 1) + 1)) (by omega) (by omega)).1.1
        linarith only [hb, hgp]
  have hseed_walk : ∀ k : Fin (K - 1),
      bridgeV1 K hK lam hlam (bridgeT K + 1) (.walk k) ≥ (bridgeT K : ℝ) - 1 := by
    intro k
    have hT_eq : bridgeT K = 2 * K * K + (2 * K + 4) := rfl
    have hk_lt := k.isLt
    have hc1 : 1 ≤ walkCoord k := by unfold walkCoord; omega
    have hc2 : walkCoord k ≤ K - 1 := by unfold walkCoord; omega
    rw [(bridgeV1_phase1_spec hK hlam (bridgeT K + 1) (le_refl _) (by omega)).2.2.1 k]
    unfold bridgeV1WalkTarget
    by_cases hp : (bridgeT K + 1 + walkCoord k) % 2 = 0
    · rw [if_pos ⟨hp, by omega⟩]
      have hb := (bridgeV1_phase1_spec hK hlam (bridgeT K + 1 + walkCoord k) (by omega) (by omega)).1.1
      linarith only [hb, hgp]
    · have hp1 : (bridgeT K + 1 + walkCoord k) % 2 = 1 := by omega
      rw [if_neg (fun hc => hp hc.1), if_pos ⟨hp1, by omega⟩]
      have hb := (bridgeV1_phase1_spec hK hlam (bridgeT K + 1 + (2 * K - walkCoord k + 1)) (by omega) (by omega)).1.1
      linarith only [hb, hgp]
  refine ⟨?_, ?_, ?_⟩
  · rw [bridgeV1_phase0_exact hK hlam 2 (le_refl _) (by omega) .top, if_pos rfl, hVT_eq .top, if_pos rfl]
    simp_rw [bridgeP_stageT hK lam ⟨bridgeT K - 1, hltT⟩ (by dsimp; omega)]
    rw [bridgeState_sum]
    dsimp only
    have htop_low := bridgeV1_top_act_lower hK hlam
    have hka_low := hseed_ge .ka (by simp)
    have hkb_low := hseed_ge .kb (by simp)
    have hwalk_sum : (∑ k : Fin (K - 1), bridgeR K lam * bridgeV1 K hK lam hlam (bridgeT K + 1) (.walk k)) ≥
        ((K : ℝ) - 1) * (bridgeR K lam * ((bridgeT K : ℝ) - 1)) := by
      have h1 : (∑ k : Fin (K - 1), bridgeR K lam * ((bridgeT K : ℝ) - 1)) ≤
          ∑ k : Fin (K - 1), bridgeR K lam * bridgeV1 K hK lam hlam (bridgeT K + 1) (.walk k) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hseed_walk k) hrp.le)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at h1
      exact h1
    have h1KR : 0 ≤ 1 - (K : ℝ) * bridgeR K lam := by linarith [bridge_one_sub_KR_ge hK hlam]
    have htop_mul : (1 - (K : ℝ) * bridgeR K lam) *
          ((1 - (1 - 2 * bridgeRtop K lam) ^ (K * K)) * ((bridgeT K : ℝ) - 1)) ≤
        (1 - (K : ℝ) * bridgeR K lam) * bridgeV1 K hK lam hlam (bridgeT K + 1) .top :=
      mul_le_mul_of_nonneg_left htop_low h1KR
    have hka_mul : (bridgeR K lam / 2) * ((bridgeT K : ℝ) - 1) ≤
        (bridgeR K lam / 2) * bridgeV1 K hK lam hlam (bridgeT K + 1) .ka :=
      mul_le_mul_of_nonneg_left hka_low (by linarith only [hrp])
    have hkb_mul : (bridgeR K lam / 2) * ((bridgeT K : ℝ) - 1) ≤
        (bridgeR K lam / 2) * bridgeV1 K hK lam hlam (bridgeT K + 1) .kb :=
      mul_le_mul_of_nonneg_left hkb_low (by linarith only [hrp])
    have hpow_le : (1 - 2 * bridgeRtop K lam) ^ (K * K) ≤ Real.exp (-(1 / lam)) := by
      have hrt_nn : 0 ≤ 1 - 2 * bridgeRtop K lam := by linarith [bridgeRtop_le_28 hK hlam]
      have hle1 : (1 - 2 * bridgeRtop K lam) ^ (K * K) ≤ (1 - 2 * bridgeR K lam) ^ (K * K) :=
        pow_le_pow_left₀ hrt_nn (by linarith only [hrt_gt]) _
      have hle2 : (1 - 2 * bridgeR K lam) ^ (K * K) ≤ Real.exp (-(2 * bridgeR K lam)) ^ (K * K) :=
        pow_le_pow_left₀ (by linarith [bridgeR_le_32 hK hlam]) (one_sub_le_exp_neg _) _
      rw [← Real.exp_nat_mul] at hle2
      have hexp_eq : ((K * K : ℕ) : ℝ) * -(2 * bridgeR K lam) = -(1 / lam) := by
        unfold bridgeR
        have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
        have hl0 : lam ≠ 0 := by linarith
        push_cast; field_simp
      rw [hexp_eq] at hle2
      exact le_trans hle1 hle2
    have hpcross : (1 - Real.exp (-1)) / lam ≤
        1 - (1 - (K : ℝ) * bridgeR K lam) * (1 - 2 * bridgeRtop K lam) ^ (K * K) := by
      have h1 := one_sub_exp_neg_div_ge hlam
      rw [← neg_div] at hpow_le
      have hKR_nn : 0 ≤ (K : ℝ) * bridgeR K lam := mul_nonneg (Nat.cast_nonneg K) hrp.le
      have hp_nn : 0 ≤ (1 - 2 * bridgeRtop K lam) ^ (K * K) :=
        pow_nonneg (by linarith [bridgeRtop_le_28 hK hlam]) _
      nlinarith only [h1, hpow_le, hKR_nn, hp_nn]
    have hT2 : ((bridgeT K - 2 : ℕ) : ℝ) + 1 = (bridgeT K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 2 ≤ bridgeT K)]; push_cast; ring
    have hcomb : (1 - (K : ℝ) * bridgeR K lam) *
          ((1 - (1 - 2 * bridgeRtop K lam) ^ (K * K)) * ((bridgeT K : ℝ) - 1)) +
        (bridgeR K lam / 2) * ((bridgeT K : ℝ) - 1) +
        (bridgeR K lam / 2) * ((bridgeT K : ℝ) - 1) +
        ((K : ℝ) - 1) * (bridgeR K lam * ((bridgeT K : ℝ) - 1)) =
        (1 - (1 - (K : ℝ) * bridgeR K lam) * (1 - 2 * bridgeRtop K lam) ^ (K * K)) * ((bridgeT K : ℝ) - 1) := by
      ring
    have hfinal : ((bridgeT K : ℝ) - 1) * ((1 - Real.exp (-1)) / lam) ≤
        (1 - (1 - (K : ℝ) * bridgeR K lam) * (1 - 2 * bridgeRtop K lam) ^ (K * K)) * ((bridgeT K : ℝ) - 1) := by
      nlinarith only [hpcross, hT1_nn]
    simp only [zero_mul, zero_add, add_zero]
    have hmul_rhs : ((bridgeT K : ℝ) - 1) * (1 + (1 - Real.exp (-1)) / lam) =
        ((bridgeT K : ℝ) - 1) + ((bridgeT K : ℝ) - 1) * ((1 - Real.exp (-1)) / lam) := by ring
    rw [hmul_rhs]
    linarith only [htop_mul, hka_mul, hkb_mul, hwalk_sum, hT2, hcomb, hfinal]
  · rw [bridgeV1_phase0_exact hK hlam 2 (le_refl _) (by omega) .bot,
        if_neg (by intro hc; cases hc), zero_add, hVT_eq .bot, if_neg (by intro hc; cases hc), zero_add]
    have h2 : ∀ π' s, valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r π' (2 * bridgeT K) s ≤
        (bridgeT K : ℝ) - 1 := by
      intro π' s
      have h := (bridge_val_phase2_exact hK hlam π' (2 * bridgeT K + 1) (le_refl _) (by omega) s).1
      rw [show 2 * bridgeT K + 1 - 1 = 2 * bridgeT K by omega,
          show 3 * bridgeT K - (2 * bridgeT K + 1) = bridgeT K - 1 by omega] at h
      rw [h]; split_ifs
      · rw [Nat.cast_sub (by omega : 1 ≤ bridgeT K)]; simp
      · exact hT1_nn
    have hp1 : ∀ (h : Fin (bridgeH K)) s a, bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K →
        (bridgeRew1 K lam hlam).r h s a ≤ bridgeGamma K lam := by
      intro h s a h1 h2'; rw [(bridgeRew_phase1_eq hK hlam h h1 h2' s a).1]; split_ifs <;> linarith
    rw [← bridgeTrans_P hK lam hlam]
    calc ∑ s' : BridgeState K, (bridgeTrans K hK lam hlam).P ⟨bridgeT K - 1, hltT⟩ .bot 0 s' *
            bridgeV1 K hK lam hlam (bridgeT K + 1) s'
        ≤ ∑ s' : BridgeState K, (bridgeTrans K hK lam hlam).P ⟨bridgeT K - 1, hltT⟩ .bot 0 s' *
            (((bridgeT K : ℝ) - 1) + (bridgeT K : ℝ) * bridgeGamma K lam) := by
          apply Finset.sum_le_sum; intro s' _
          apply mul_le_mul_of_nonneg_left _ ((bridgeTrans K hK lam hlam).nonneg _ _ _ _)
          have hub := bridge_val_phase1_upper hK hlam (bridgeRew1 K lam hlam) h2 hp1 (bridgePi1 K)
            (bridgeT K + 1) (le_refl _) (by omega) s'
          rw [show 2 * bridgeT K - (bridgeT K + 1) + 1 = bridgeT K by omega] at hub
          exact hub
      _ = ((bridgeT K : ℝ) - 1) + (bridgeT K : ℝ) * bridgeGamma K lam := by
          rw [← Finset.sum_mul, (bridgeTrans K hK lam hlam).sum_one, one_mul]
  · rw [bridgeV1_phase0_exact hK hlam 2 (le_refl _) (by omega) .dummy,
        if_neg (by intro hc; cases hc), zero_add, hVT_eq .dummy, if_neg (by intro hc; cases hc), zero_add]
    simp_rw [bridgeP_stageT hK lam ⟨bridgeT K - 1, hltT⟩ (by dsimp; omega)]
    rw [sum_dirac_mul_right]
    exact (bridgeV1_phase1_spec hK hlam (bridgeT K + 1) (le_refl _) (by omega)).2.2.2.2.2.2.2

lemma bridgeV1_walk_zero_of_gt {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K)
    {k : Fin (K - 1)} (hgt : st + walkCoord k > 2 * bridgeT K) :
    bridgeV1 K hK lam hlam st (.walk k) = 0 := by
  have hk_lt := k.isLt
  rw [(bridgeV1_phase1_spec hK hlam st hst1 hst2).2.2.1 k]
  unfold bridgeV1WalkTarget
  have hgt2 : st + (2 * K - walkCoord k + 1) > 2 * bridgeT K := by unfold walkCoord at hgt ⊢; omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma lemma2_3_opt_pi1_walk_gt {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1)
    {k : Fin (K - 1)} (hgt : st + walkCoord k > 2 * bridgeT K) (a : Fin 3) :
    (if a = 1 then bridgeV1 K hK lam hlam (st + 1) (walkRight k)
     else bridgeV1 K hK lam hlam (st + 1) (walkLeft st k)) ≤ 0 := by
  have hk_lt := k.isLt
  have hw_next := bridgeV1_phase1_spec hK hlam (st + 1) (by omega) (by omega)
  by_cases ha1 : a = 1
  · rw [if_pos ha1]; unfold walkRight
    by_cases hkr : k.val + 1 < K - 1
    · rw [dif_pos hkr, bridgeV1_walk_zero_of_gt hK hlam (by omega) (by omega)
        (by unfold walkCoord at hgt ⊢; dsimp only; omega)]
    · rw [dif_neg hkr, hw_next.2.2.2.1]
      by_cases h2 : st + 2 ≤ 2 * bridgeT K
      · rw [if_pos h2, (bridgeV1_phase1_spec hK hlam (st + 2) (by omega) h2).2.2.2.2.1]
        by_cases h3 : st + 3 ≤ 2 * bridgeT K
        · rw [if_pos h3, bridgeV1_walk_zero_of_gt hK hlam (by omega) h3
            (by unfold walkCoord at hgt ⊢; dsimp only; omega)]
        · rw [if_neg h3]
      · rw [if_neg h2]
  · rw [if_neg ha1]
    have hk_pos : k.val ≠ 0 := by unfold walkCoord at hgt; omega
    unfold walkLeft
    rw [dif_neg hk_pos, bridgeV1_walk_zero_of_gt hK hlam (by omega) (by omega)
      (by unfold walkCoord at hgt ⊢; dsimp only; omega)]

-- Walk Bellman optimality helper for M1 / π₁*
lemma lemma2_3_opt_pi1_walk {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1)
    (hlt : st - 1 < bridgeH K) (k : Fin (K - 1)) (a : Fin 3) :
    qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) ⟨st - 1, hlt⟩ (.walk k) a ≤
      bridgeV1 K hK lam hlam st (.walk k) := by
  have hTge := bridgeT_ge K hK
  have hgp := bridgeGamma_pos (K := K) hlam
  have hnt := bridge_non_target_lt_target_M1 hK hlam
  have hk_lt := k.isLt
  have hrw_w : ∀ (h : Fin (bridgeH K)) (j : Fin (K - 1)) a',
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew1 K lam hlam).r h (.walk j) a' = 0 := by
    intro h j a' h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) (.walk j) a').1]; simp
  have hV1_succ : ∀ s', valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) st s' =
      bridgeV1 K hK lam hlam (st + 1) s' := fun s' => by unfold bridgeV1; rw [Nat.add_sub_cancel]
  rw [qVal_p1_walk hK hlam (bridgeRew1 K lam hlam) hrw_w (bridgePi1 K) st hst1 hst2 k a,
      hV1_succ, hV1_succ]
  have hw_st := (bridgeV1_phase1_spec hK hlam st hst1 (by omega)).2.2.1 k
  have hw_next := bridgeV1_phase1_spec hK hlam (st + 1) (by omega) (by omega)
  have hbot_ge0 : ∀ u, bridgeT K + 1 ≤ u → u ≤ 2 * bridgeT K →
      (bridgeT K : ℝ) - 1 + bridgeGamma K lam ≤ bridgeV1 K hK lam hlam u .bot :=
    fun u h1 h2 => (bridgeV1_phase1_spec hK hlam u h1 h2).1.1
  have htop_lt_bot : ∀ u v, bridgeT K + 1 ≤ u → u ≤ 2 * bridgeT K →
      bridgeT K + 1 ≤ v → v ≤ 2 * bridgeT K →
      bridgeV1 K hK lam hlam u .top ≤ bridgeV1 K hK lam hlam v .bot := by
    intro u v hu1 hu2 hv1 hv2
    have hub := bridge_val_top_upper_M1 hK hlam (bridgePi1 K) u hu1 hu2
    have hb := hbot_ge0 v hv1 hv2
    change bridgeV1 K hK lam hlam u .top ≤ _ at hub
    linarith only [hub, hnt, hb, hgp]
  have h0_le_bot : ∀ v, bridgeT K + 1 ≤ v → v ≤ 2 * bridgeT K →
      0 ≤ bridgeV1 K hK lam hlam v .bot := by
    intro v hv1 hv2
    have hb := hbot_ge0 v hv1 hv2
    have hTge' : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast hTge
    linarith only [hb, hTge', hgp]
  rw [hw_st]; unfold bridgeV1WalkTarget
  by_cases c1 : (st + walkCoord k) % 2 = 0 ∧ st + walkCoord k ≤ 2 * bridgeT K
  · rw [if_pos c1]
    by_cases ha1 : a = 1
    · rw [if_pos ha1]; unfold walkRight
      by_cases hkr : k.val + 1 < K - 1
      · rw [dif_pos hkr, hw_next.2.2.1 ⟨k.val + 1, hkr⟩]; unfold bridgeV1WalkTarget
        have hp0 : (st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩) % 2 = 0 := by
          unfold walkCoord at c1 ⊢; dsimp only; omega
        by_cases hle2 : st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩ ≤ 2 * bridgeT K
        · rw [if_pos ⟨hp0, hle2⟩]
          exact (bridgeV1_bot_strictAnti hK hlam (by omega)
            (by unfold walkCoord; dsimp only; omega) hle2).le
        · rw [if_neg (fun hc => hle2 hc.2), if_neg (by omega), if_neg (by omega)]
          exact h0_le_bot _ (by omega) c1.2
      · rw [dif_neg hkr, hw_next.2.2.2.1]
        by_cases h2 : st + 2 ≤ 2 * bridgeT K
        · rw [if_pos h2, (bridgeV1_phase1_spec hK hlam (st + 2) (by omega) h2).2.2.2.2.1]
          by_cases h3 : st + 3 ≤ 2 * bridgeT K
          · rw [if_pos h3, (bridgeV1_phase1_spec hK hlam (st + 3) (by omega) h3).2.2.1 ⟨K - 2, by omega⟩]
            unfold bridgeV1WalkTarget
            have hkc : walkCoord k = K - 1 := by unfold walkCoord; omega
            have hwc : walkCoord (K := K) ⟨K - 2, by omega⟩ = K - 1 := by unfold walkCoord; dsimp only; omega
            rw [hwc]
            have hp1 : (st + 3 + (K - 1)) % 2 = 1 := by omega
            rw [if_neg (by omega)]
            split_ifs with h1' h2'
            · exact (bridgeV1_bot_strictAnti hK hlam (by omega) (by omega) h1'.2).le
            · exact htop_lt_bot _ _ (by omega) h2'.2 (by omega) c1.2
            · exact h0_le_bot _ (by omega) c1.2
          · rw [if_neg h3]; exact h0_le_bot _ (by omega) c1.2
        · rw [if_neg h2]; exact h0_le_bot _ (by omega) c1.2
    · rw [if_neg ha1]; unfold walkLeft
      by_cases hk0 : k.val = 0
      · rw [dif_pos hk0, if_neg (by unfold walkCoord at c1; omega)]
        exact le_of_eq (by congr 1; unfold walkCoord; omega)
      · rw [dif_neg hk0, hw_next.2.2.1 ⟨k.val - 1, by omega⟩]; unfold bridgeV1WalkTarget
        have hc1' : (st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 0 ∧
            st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ ≤ 2 * bridgeT K := by
          unfold walkCoord at c1 ⊢; dsimp only; omega
        rw [if_pos hc1']; exact le_of_eq (by congr 1; unfold walkCoord; dsimp only; omega)
  · rw [if_neg c1]
    by_cases c2 : (st + walkCoord k) % 2 = 1 ∧ st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K
    · rw [if_pos c2]
      by_cases ha1 : a = 1
      · rw [if_pos ha1]
        have hpw := bridgePi1_prob_p1_walk hK hst1 hst2 hlt k
        rw [if_neg c1, if_pos c2] at hpw
        have heq : bridgeV1 K hK lam hlam st (.walk k) =
            bridgeV1 K hK lam hlam (st + 1) (walkRight k) := by
          rw [show bridgeV1 K hK lam hlam st (.walk k) =
                valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) (st - 1) (.walk k) from rfl,
              valAt_detAct hpw, qVal_p1_walk hK hlam (bridgeRew1 K lam hlam) hrw_w (bridgePi1 K) st hst1 hst2 k 1,
              if_pos rfl, hV1_succ]
        rw [← heq, hw_st]; unfold bridgeV1WalkTarget; rw [if_neg c1, if_pos c2]
      · rw [if_neg ha1]; unfold walkLeft
        by_cases hk0 : k.val = 0
        · rw [dif_pos hk0, if_pos (by unfold walkCoord at c2; omega)]
          exact htop_lt_bot _ _ (by omega) (by omega) (by omega) c2.2
        · rw [dif_neg hk0, hw_next.2.2.1 ⟨k.val - 1, by omega⟩]; unfold bridgeV1WalkTarget
          have hp1 : (st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 1 := by
            unfold walkCoord at c2 ⊢; dsimp only; omega
          rw [if_neg (by omega)]
          split_ifs with h1' h2'
          · exact (bridgeV1_bot_strictAnti hK hlam (by omega)
              (by unfold walkCoord; dsimp only; omega) h1'.2).le
          · exact htop_lt_bot _ _ (by omega) h2'.2 (by omega) c2.2
          · exact h0_le_bot _ (by omega) c2.2
    · rw [if_neg c2]
      by_cases c3 : (st + walkCoord k) % 2 = 1 ∧ st + walkCoord k ≤ 2 * bridgeT K
      · rw [if_pos c3]
        have htail_ge : 2 * bridgeT K - 2 * K + 1 ≤ st + walkCoord k := by
          have hkc1 : 1 ≤ walkCoord k := by unfold walkCoord; omega
          have hkc2 : walkCoord k ≤ K - 1 := by unfold walkCoord; omega
          omega
        have htop_pos : 0 ≤ bridgeV1 K hK lam hlam (st + walkCoord k) .top := by
          have := ((bridgeV1_phase1_spec hK hlam (st + walkCoord k) (by omega) c3.2).2.1 htail_ge).1
          linarith only [this, hgp]
        by_cases ha1 : a = 1
        · rw [if_pos ha1]; unfold walkRight
          by_cases hkr : k.val + 1 < K - 1
          · rw [dif_pos hkr, hw_next.2.2.1 ⟨k.val + 1, hkr⟩]; unfold bridgeV1WalkTarget
            have hp1 : (st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩) % 2 = 1 := by
              unfold walkCoord at c3 ⊢; dsimp only; omega
            have hgt2 : ¬ st + 1 + (2 * K - walkCoord (K := K) ⟨k.val + 1, hkr⟩ + 1) ≤ 2 * bridgeT K := by
              unfold walkCoord at c2 c3 ⊢; dsimp only; omega
            rw [if_neg (by omega), if_neg (fun hc => hgt2 hc.2)]
            by_cases hle2 : st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩ ≤ 2 * bridgeT K
            · rw [if_pos ⟨hp1, hle2⟩]
              exact (bridgeV1_top_tail_strictAnti hK hlam htail_ge
                (by unfold walkCoord; dsimp only; omega) hle2).le
            · rw [if_neg (fun hc => hle2 hc.2)]; exact htop_pos
          · rw [dif_neg hkr, hw_next.2.2.2.1]
            by_cases h2 : st + 2 ≤ 2 * bridgeT K
            · rw [if_pos h2, (bridgeV1_phase1_spec hK hlam (st + 2) (by omega) h2).2.2.2.2.1]
              by_cases h3 : st + 3 ≤ 2 * bridgeT K
              · rw [if_pos h3, (bridgeV1_phase1_spec hK hlam (st + 3) (by omega) h3).2.2.1 ⟨K - 2, by omega⟩]
                unfold bridgeV1WalkTarget
                have hkc : walkCoord k = K - 1 := by unfold walkCoord; omega
                have hwc : walkCoord (K := K) ⟨K - 2, by omega⟩ = K - 1 := by unfold walkCoord; dsimp only; omega
                rw [hwc]
                have hgt3 : st + 3 + (K - 1) > 2 * bridgeT K := by omega
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact htop_pos
              · rw [if_neg h3]; exact htop_pos
            · rw [if_neg h2]; exact htop_pos
        · rw [if_neg ha1]; unfold walkLeft
          by_cases hk0 : k.val = 0
          · rw [dif_pos hk0, if_pos (by unfold walkCoord at c3; omega)]
            exact le_of_eq (by congr 1; unfold walkCoord; omega)
          · rw [dif_neg hk0, hw_next.2.2.1 ⟨k.val - 1, by omega⟩]; unfold bridgeV1WalkTarget
            have hc1' : ¬ ((st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 0 ∧
                st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ ≤ 2 * bridgeT K) := by
              unfold walkCoord at c3 ⊢; dsimp only; omega
            have hc2' : ¬ ((st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 1 ∧
                st + 1 + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K) := by
              unfold walkCoord at c2 c3 ⊢; dsimp only; omega
            have hc3' : (st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 1 ∧
                st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ ≤ 2 * bridgeT K := by
              unfold walkCoord at c3 ⊢; dsimp only; omega
            rw [if_neg hc1', if_neg hc2', if_pos hc3']
            exact le_of_eq (by congr 1; unfold walkCoord; dsimp only; omega)
      · rw [if_neg c3]
        exact lemma2_3_opt_pi1_walk_gt hK hlam hst1 hst2 (by omega) a

-- Lemma 2.3 (Part A): Global Optimality of π₁* in M1 over ALL HistPolicy
lemma lemma2_3_opt_pi1 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    IsOptimalMarkov .init (bridgeModel1 K hK lam hlam) (bridgePi1 K) := by
  have hTge := bridgeT_ge K hK
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrp := bridgeRtop_pos hK hlam
  have hrb_p := bridgeRbot_pos hK hlam
  have hnt := bridge_non_target_lt_target_M1 hK hlam
  have hrw_t : ∀ (h : Fin (bridgeH K)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew1 K lam hlam).r h .top a = bridgeGamma K lam := by
    intro h a h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) .top a).1]; simp
  have hrw_b : ∀ (h : Fin (bridgeH K)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew1 K lam hlam).r h .bot a = bridgeGamma K lam := by
    intro h a h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) .bot a).1]; simp
  apply bellman_optimality_hist (bridgeH_pos K)
  intro h s a
  dsimp only [bridgeModel1]
  have hrew_indep : ∀ a', (bridgeRew1 K lam hlam).r h s a' = (bridgeRew1 K lam hlam).r h s 0 := fun _ => rfl
  by_cases h1 : h.val + 1 = 1
  · have hh0 : h = ⟨0, bridgeH_pos K⟩ := by ext; dsimp; omega
    subst hh0
    have hprob : (bridgePi1 K).prob ⟨0, bridgeH_pos K⟩ s = detAct 0 := by
      change bridgePi1Prob K ⟨0, bridgeH_pos K⟩ s = detAct 0
      unfold bridgePi1Prob; dsimp only; rw [if_pos rfl]
    rw [valAt_detAct hprob]
    by_cases hs : s = .init
    · subst hs
      have hq_init : ∀ a', qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K)
          ⟨0, bridgeH_pos K⟩ .init a' =
          if a' = 0 then bridgeV1 K hK lam hlam 2 .top
          else if a' = 1 then bridgeV1 K hK lam hlam 2 .bot
          else bridgeV1 K hK lam hlam 2 .dummy := by
        intro a'; unfold qValAt
        rw [if_pos (by dsimp; unfold bridgeH; omega), bridgeTrans_P]
        have hr0 : (bridgeRew1 K lam hlam).r ⟨0, bridgeH_pos K⟩ .init a' = 0 := by
          unfold bridgeRew1; dsimp only; rw [if_pos (Or.inl rfl)]
        rw [hr0, zero_add]
        simp_rw [bridgeP_stage1 hK lam ⟨0, bridgeH_pos K⟩ rfl]
        by_cases ha0 : a' = 0
        · simp_rw [if_pos ha0]; rw [sum_dirac_mul_right]; rfl
        · simp_rw [if_neg ha0]
          by_cases ha1 : a' = 1
          · simp_rw [if_pos ha1]; rw [sum_dirac_mul_right]; rfl
          · simp_rw [if_neg ha1]; rw [sum_dirac_mul_right]; rfl
      rw [hq_init a, hq_init 0, if_pos rfl]
      have h2b := bridgeV1_stage2_bounds hK hlam
      have hTge' : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast hTge
      have hTg : (bridgeT K : ℝ) * bridgeGamma K lam = 1 / (300 * lam) := bridgeT_mul_gamma hlam
      have hexp := one_sub_exp_neg_one_gt_0632
      have hlam_pos : (0 : ℝ) < lam := by linarith
      have hgap : (bridgeT K : ℝ) * bridgeGamma K lam <
          ((bridgeT K : ℝ) - 1) * ((1 - Real.exp (-1)) / lam) := by
        have hrew : ((bridgeT K : ℝ) - 1) * ((1 - Real.exp (-1)) / lam) =
            (300 * (((bridgeT K : ℝ) - 1) * (1 - Real.exp (-1)))) / (300 * lam) := by field_simp
        rw [hTg, hrew]
        exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by nlinarith only [hTge', hexp])
      split_ifs
      · exact le_refl _
      · linarith only [h2b.1, h2b.2.1, hgap]
      · rw [h2b.2.2]
        have : (0 : ℝ) < ((bridgeT K : ℝ) - 1) * (1 + (1 - Real.exp (-1)) / lam) := by
          have : 0 < (1 - Real.exp (-1)) / lam := div_pos (by linarith only [hexp]) hlam_pos
          nlinarith only [hTge', this]
        linarith only [h2b.1, this]
    · have hPind : ∀ a' s', (bridgeTrans K hK lam hlam).P ⟨0, bridgeH_pos K⟩ s a' s' =
          (bridgeTrans K hK lam hlam).P ⟨0, bridgeH_pos K⟩ s 0 s' := by
        intro a' s'; rw [bridgeTrans_P, bridgeP_stage1 hK lam _ rfl, bridgeP_stage1 hK lam _ rfl]
        cases s with
        | init => exact absurd rfl hs
        | _ => rfl
      exact le_of_eq ((qValAt_indep _ (bridgeRew1 K lam hlam).r (bridgePi1 K) _ s hrew_indep hPind).1 a)
  · by_cases hleT : h.val + 1 ≤ bridgeT K
    · have hPind : ∀ a' s', (bridgeTrans K hK lam hlam).P h s a' s' =
          (bridgeTrans K hK lam hlam).P h s 0 s' := by
        intro a' s'; rw [bridgeTrans_P]
        by_cases hltT : h.val + 1 < bridgeT K
        · rw [bridgeP_phase0 hK lam h (by omega) hltT, bridgeP_phase0 hK lam h (by omega) hltT]
        · rw [bridgeP_stageT hK lam h (by omega), bridgeP_stageT hK lam h (by omega)]
      have hind := qValAt_indep _ _ (bridgePi1 K) h s hrew_indep hPind
      rw [hind.1 a, hind.2]
    · by_cases hle2T1 : h.val + 1 ≤ 2 * bridgeT K - 1
      · let st := h.val + 1
        have hst1 : bridgeT K + 1 ≤ st := by omega
        have hst2 : st ≤ 2 * bridgeT K - 1 := by omega
        have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
        have hfin : h = ⟨st - 1, hlt⟩ := by ext; dsimp [st]
        rw [hfin]
        have hV1_succ : ∀ s', valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) st s' =
            bridgeV1 K hK lam hlam (st + 1) s' := fun s' => by unfold bridgeV1; rw [Nat.add_sub_cancel]
        change qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) ⟨st - 1, hlt⟩ s a ≤
            bridgeV1 K hK lam hlam st s
        have hother_eq : ∀ s0 ∈ ({.init, .ka, .kb, .stuck, .dummy} : Finset (BridgeState K)),
            qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) ⟨st - 1, hlt⟩ s0 a ≤
            bridgeV1 K hK lam hlam st s0 := by
          intro s0 hs0
          have hPind : ∀ a' s', (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ s0 a' s' =
              (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ s0 0 s' := by
            intro a' s'; rw [bridgeTrans_P,
              bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega),
              bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega)]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs0
            rcases hs0 with rfl | rfl | rfl | rfl | rfl <;> rfl
          have hind := qValAt_indep (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K)
            ⟨st - 1, hlt⟩ s0 (fun _ => rfl) hPind
          exact le_of_eq (hind.1 a |>.trans hind.2.symm)
        cases s with
        | init => exact hother_eq .init (by simp)
        | ka => exact hother_eq .ka (by simp)
        | kb => exact hother_eq .kb (by simp)
        | stuck => exact hother_eq .stuck (by simp)
        | dummy => exact hother_eq .dummy (by simp)
        | bot =>
          rw [qVal_p1_bot hK hlam (bridgeRew1 K lam hlam) hrw_b (bridgePi1 K) st hst1 hst2 a,
              bridgeV1_p1_bot hK hlam hst1 hst2]
          simp_rw [hV1_succ]
          by_cases hact : st ≤ bridgeT K + bridgeHact K
          · rw [if_pos hact, if_pos (Or.inl hact)]
            by_cases hc : st % 2 = 0 ∧ a = 1
            · rw [if_pos hc]
              have hw1 := (bridgeV1_phase1_spec hK hlam (st + 1) (by omega) (by omega)).2.2.1 ⟨0, by omega⟩
              unfold bridgeV1WalkTarget at hw1
              have hwc : walkCoord (K := K) ⟨0, by omega⟩ = 1 := rfl
              rw [hwc, if_pos (by omega)] at hw1
              rw [hw1, show st + 1 + 1 = st + 2 by omega]
              have hanti := bridgeV1_bot_strictAnti hK hlam (by omega : bridgeT K + 1 ≤ st + 1) (by omega : st + 1 < st + 2) (by omega)
              nlinarith only [hanti, hrb_p]
            · rw [if_neg hc]
          · rw [if_neg hact]
            by_cases hp : st % 2 = 0
            · rw [if_pos hp, if_neg (by omega)]; linarith
            · rw [if_neg hp, if_pos (Or.inr (by omega))]
        | top =>
          by_cases hact : st ≤ bridgeT K + bridgeHact K
          · by_cases hp : st % 2 = 1
            · have hpt := bridgePi1_prob_p1_top hK hst1 hst2 hlt
              rw [if_pos ⟨hact, hp⟩] at hpt
              have hVt : bridgeV1 K hK lam hlam st .top =
                  qValAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K) ⟨st - 1, hlt⟩ .top 1 :=
                valAt_detAct hpt
              rw [hVt, qVal_p1_top hK hlam (bridgeRew1 K lam hlam) hrw_t (bridgePi1 K) st hst1 hst2 a,
                  qVal_p1_top hK hlam (bridgeRew1 K lam hlam) hrw_t (bridgePi1 K) st hst1 hst2 1]
              simp only [hact, hp, true_and, ↓reduceIte]
              by_cases ha1 : a = 1
              · rw [if_pos ha1]
              · rw [if_neg ha1, hV1_succ, hV1_succ]
                have hT_eq : bridgeT K = bridgeHact K + (2 * K + 4) := rfl
                have hw1 := (bridgeV1_phase1_spec hK hlam (st + 1) (by omega) (by omega)).2.2.1 ⟨0, by omega⟩
                unfold bridgeV1WalkTarget at hw1
                have hwc : walkCoord (K := K) ⟨0, by omega⟩ = 1 := rfl
                rw [hwc, if_neg (by omega), if_pos (by omega)] at hw1
                have hbot_ge := (bridgeV1_phase1_spec hK hlam (st + 1 + (2 * K - 1 + 1)) (by omega) (by omega)).1.1
                have htop_ub := bridge_val_top_upper_M1 hK hlam (bridgePi1 K) (st + 1) (by omega) (by omega)
                rw [show st + 1 - 1 = st by omega, hV1_succ] at htop_ub
                rw [hw1]
                have hlt_w : bridgeV1 K hK lam hlam (st + 1) .top <
                    bridgeV1 K hK lam hlam (st + 1 + (2 * K - 1 + 1)) .bot :=
                  by linarith only [htop_ub, hnt, hbot_ge, hgp]
                nlinarith only [hlt_w, hrp]
            · have hPind : ∀ a' s', (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ .top a' s' =
                  (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ .top 0 s' := by
                intro a' s'; rw [bridgeTrans_P,
                  bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega),
                  bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega)]
                rw [show (⟨st - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = st by dsimp; omega]
                unfold bridgeP_phase1; dsimp only
                simp only [hact, hp, false_and, ↓reduceIte]
              have hind := qValAt_indep (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K)
                ⟨st - 1, hlt⟩ .top (fun _ => rfl) hPind
              exact le_of_eq (hind.1 a |>.trans hind.2.symm)
          · have hPind : ∀ a' s', (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ .top a' s' =
                (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ .top 0 s' := by
              intro a' s'; rw [bridgeTrans_P,
                bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega),
                bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega)]
              rw [show (⟨st - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = st by dsimp; omega]
              unfold bridgeP_phase1; dsimp only; simp only [hact, ↓reduceIte]
            have hind := qValAt_indep (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K)
              ⟨st - 1, hlt⟩ .top (fun _ => rfl) hPind
            exact le_of_eq (hind.1 a |>.trans hind.2.symm)
        | walk k => exact lemma2_3_opt_pi1_walk hK hlam hst1 hst2 hlt k a
      · have hPind : ∀ a' s', (bridgeTrans K hK lam hlam).P h s a' s' =
            (bridgeTrans K hK lam hlam).P h s 0 s' := by
          intro a' s'; rw [bridgeTrans_P]
          by_cases h2T : h.val + 1 = 2 * bridgeT K
          · rw [bridgeP_stage2T hK lam h h2T, bridgeP_stage2T hK lam h h2T]
          · rw [bridgeP_phase2 hK lam h (by omega), bridgeP_phase2 hK lam h (by omega)]
        have hind := qValAt_indep _ _ (bridgePi1 K) h s hrew_indep hPind
        rw [hind.1 a, hind.2]

end
end FrontierRL.EpisodeTotal139

-- ============================================================================
-- Stage2c_BridgeOpt2.lean
-- ============================================================================

namespace FrontierRL.EpisodeTotal139

open Finset
open scoped BigOperators

noncomputable section

-- Section 7 (continued): Lemma 2.3 Part B (M2 / π₂* Exact Optimality) & Lemma 2.5

lemma bridgePi2_prob_p1_top {K : ℕ} (hK : 4 ≤ K) {st : ℕ}
    (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1) (hlt : st - 1 < bridgeH K) :
    (bridgePi2 K).prob ⟨st - 1, hlt⟩ .top =
      if st ≤ bridgeT K + bridgeHact K ∧ st % 2 = 1 then detAct 0 else half01 := by
  have hTge := bridgeT_ge K hK
  change bridgePi2Prob K ⟨st - 1, hlt⟩ .top = _
  unfold bridgePi2Prob; dsimp only
  have hst' : st - 1 + 1 = st := by omega
  rw [hst', if_neg (by omega), if_pos ⟨h1, h2⟩]

lemma bridgePi2_prob_p1_bot {K : ℕ} (hK : 4 ≤ K) {st : ℕ}
    (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1) (hlt : st - 1 < bridgeH K) :
    (bridgePi2 K).prob ⟨st - 1, hlt⟩ .bot =
      if st ≤ bridgeT K + bridgeHact K ∧ st % 2 = 0 then detAct 1 else half01 := by
  have hTge := bridgeT_ge K hK
  change bridgePi2Prob K ⟨st - 1, hlt⟩ .bot = _
  unfold bridgePi2Prob; dsimp only
  have hst' : st - 1 + 1 = st := by omega
  rw [hst', if_neg (by omega), if_pos ⟨h1, h2⟩]

lemma bridgePi2_prob_p1_walk {K : ℕ} (hK : 4 ≤ K) {st : ℕ}
    (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1) (hlt : st - 1 < bridgeH K)
    (k : Fin (K - 1)) :
    (bridgePi2 K).prob ⟨st - 1, hlt⟩ (.walk k) =
      if (st + walkCoord k) % 2 = 1 ∧ st + walkCoord k ≤ 2 * bridgeT K - 1 then detAct 0
      else if (st + walkCoord k) % 2 = 0 ∧ st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K - 1 then detAct 1
      else if (st + walkCoord k) % 2 = 0 ∧ st + walkCoord k ≤ 2 * bridgeT K then detAct 0
      else half01 := by
  have hTge := bridgeT_ge K hK
  change bridgePi2Prob K ⟨st - 1, hlt⟩ (.walk k) = _
  unfold bridgePi2Prob; dsimp only
  have hst' : st - 1 + 1 = st := by omega
  rw [hst', if_neg (by omega), if_pos ⟨h1, h2⟩]

lemma bridgeV2_p1_top {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1) :
    bridgeV2 K hK lam hlam st .top =
      if st ≤ bridgeT K + bridgeHact K ∨ st % 2 = 0 then
        bridgeGamma K lam + bridgeV2 K hK lam hlam (st + 1) .top
      else
        bridgeGamma K lam + bridgeRtop K lam * bridgeV2 K hK lam hlam (st + 1) (.walk ⟨0, by omega⟩) +
        (1 - bridgeRtop K lam) * bridgeV2 K hK lam hlam (st + 1) .top := by
  have hTge := bridgeT_ge K hK
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
  have hrw_t : ∀ (h : Fin (bridgeH K)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew2 K lam hlam).r h .top a = bridgeGamma K lam := by
    intro h a h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) .top a).2]; simp
  unfold bridgeV2
  have hqt := fun a => qVal_p1_top hK hlam (bridgeRew2 K lam hlam) hrw_t (bridgePi2 K) st hst1 hst2 a
  have hpt := bridgePi2_prob_p1_top hK hst1 hst2 hlt
  by_cases hact : st ≤ bridgeT K + bridgeHact K
  · rw [if_pos (Or.inl hact)]
    by_cases hp : st % 2 = 1
    · rw [if_pos ⟨hact, hp⟩] at hpt
      rw [valAt_detAct hpt, hqt 0, if_pos hact,
          if_neg (by intro hc; exact absurd hc.2 (by decide)), show st + 1 - 1 = st by omega]
    · rw [if_neg (fun hc => hp hc.2)] at hpt
      rw [valAt_half01 hpt, hqt 0, hqt 1]
      simp only [hact, hp, false_and, ↓reduceIte, show st + 1 - 1 = st by omega]; ring
  · rw [if_neg (fun hc => hact hc.1)] at hpt
    rw [valAt_half01 hpt, hqt 0, hqt 1]
    by_cases hp : st % 2 = 1
    · have h10 : (1 : ℕ) ≠ 0 := by decide
      simp only [hact, hp, h10, false_or, ↓reduceIte, show st + 1 - 1 = st by omega]; ring
    · have hp0 : st % 2 = 0 := by omega
      have h01 : (0 : ℕ) ≠ 1 := by decide
      simp only [hact, hp0, h01, false_or, ↓reduceIte, show st + 1 - 1 = st by omega]; ring

lemma bridgeV2_p1_bot_buf {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1)
    (hnot_act : ¬ st ≤ bridgeT K + bridgeHact K) :
    bridgeV2 K hK lam hlam st .bot =
      if st % 2 = 0 then
        bridgeGamma K lam +
          bridgeRbot K lam * bridgeV2 K hK lam hlam (st + 1) (.walk ⟨0, by omega⟩) +
          (1 - bridgeRbot K lam) * bridgeV2 K hK lam hlam (st + 1) .bot
      else bridgeGamma K lam + bridgeV2 K hK lam hlam (st + 1) .bot := by
  have hTge := bridgeT_ge K hK
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
  have hrw_b : ∀ (h : Fin (bridgeH K)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew2 K lam hlam).r h .bot a = bridgeGamma K lam := by
    intro h a h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) .bot a).2]; simp
  have hprob : (bridgePi2 K).prob ⟨st - 1, hlt⟩ .bot = half01 := by
    rw [bridgePi2_prob_p1_bot hK hst1 hst2 hlt, if_neg (fun hc => hnot_act hc.1)]
  have hqb := fun a => qVal_p1_bot hK hlam (bridgeRew2 K lam hlam) hrw_b (bridgePi2 K) st hst1 hst2 a
  unfold bridgeV2
  rw [valAt_half01 hprob, hqb 0, hqb 1]
  by_cases hp : st % 2 = 0
  · simp only [hnot_act, hp, ↓reduceIte, show st + 1 - 1 = st by omega]; ring
  · simp only [hnot_act, hp, ↓reduceIte, show st + 1 - 1 = st by omega]; ring

private def bridgeV2WalkTarget (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam)
    (st : ℕ) (k : Fin (K - 1)) : ℝ :=
  if (st + walkCoord k) % 2 = 1 ∧ st + walkCoord k ≤ 2 * bridgeT K - 1 then
    bridgeV2 K hK lam hlam (st + walkCoord k) .top
  else if (st + walkCoord k) % 2 = 0 ∧ st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K - 1 then
    bridgeV2 K hK lam hlam (st + (2 * K - walkCoord k + 1)) .top
  else if (st + walkCoord k) % 2 = 0 ∧ st + walkCoord k ≤ 2 * bridgeT K then
    bridgeV2 K hK lam hlam (st + walkCoord k) .bot
  else 0

lemma bridgeV2_p1_walk_step {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1)
    (hih_w : ∀ k : Fin (K - 1), bridgeV2 K hK lam hlam (st + 1) (.walk k) =
      bridgeV2WalkTarget K hK lam hlam (st + 1) k)
    (hka1 : bridgeV2 K hK lam hlam (st + 1) .ka =
      if st + 2 ≤ 2 * bridgeT K then bridgeV2 K hK lam hlam (st + 2) .kb else 0)
    (hkb2 : st + 2 ≤ 2 * bridgeT K → bridgeV2 K hK lam hlam (st + 2) .kb =
      if st + 3 ≤ 2 * bridgeT K then bridgeV2 K hK lam hlam (st + 3) (.walk ⟨K - 2, by omega⟩) else 0)
    (hw3 : st + 3 ≤ 2 * bridgeT K → bridgeV2 K hK lam hlam (st + 3) (.walk ⟨K - 2, by omega⟩) =
      bridgeV2WalkTarget K hK lam hlam (st + 3) ⟨K - 2, by omega⟩)
    (k : Fin (K - 1)) :
    bridgeV2 K hK lam hlam st (.walk k) = bridgeV2WalkTarget K hK lam hlam st k := by
  have hTge := bridgeT_ge K hK
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
  have hk_lt := k.isLt
  have hrw_w : ∀ (h : Fin (bridgeH K)) (j : Fin (K - 1)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew2 K lam hlam).r h (.walk j) a = 0 := by
    intro h j a h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) (.walk j) a).2]; simp
  have hqw := fun a => qVal_p1_walk hK hlam (bridgeRew2 K lam hlam) hrw_w (bridgePi2 K) st hst1 hst2 k a
  have hpw := bridgePi2_prob_p1_walk hK hst1 hst2 hlt k
  have hV2_succ : ∀ s', valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) st s' =
      bridgeV2 K hK lam hlam (st + 1) s' := fun s' => by unfold bridgeV2; rw [Nat.add_sub_cancel]
  unfold bridgeV2WalkTarget
  by_cases c1 : (st + walkCoord k) % 2 = 1 ∧ st + walkCoord k ≤ 2 * bridgeT K - 1
  · rw [if_pos c1] at hpw ⊢
    rw [show bridgeV2 K hK lam hlam st (.walk k) =
          valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) (st - 1) (.walk k) from rfl,
        valAt_detAct hpw, hqw 0, if_neg (by decide : (0 : Fin 3) ≠ 1), hV2_succ]
    unfold walkLeft
    by_cases hk0 : k.val = 0
    · rw [dif_pos hk0, if_pos (by unfold walkCoord at c1; omega)]
      congr 1; unfold walkCoord; omega
    · rw [dif_neg hk0, hih_w ⟨k.val - 1, by omega⟩]; unfold bridgeV2WalkTarget
      have hc1' : (st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 1 ∧
          st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ ≤ 2 * bridgeT K - 1 := by
        unfold walkCoord at c1 ⊢; dsimp only; omega
      rw [if_pos hc1']; congr 1; unfold walkCoord; dsimp only; omega
  · rw [if_neg c1] at hpw ⊢
    by_cases c2 : (st + walkCoord k) % 2 = 0 ∧ st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K - 1
    · rw [if_pos c2] at hpw ⊢
      rw [show bridgeV2 K hK lam hlam st (.walk k) =
            valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) (st - 1) (.walk k) from rfl,
          valAt_detAct hpw, hqw 1, if_pos rfl, hV2_succ]
      unfold walkRight
      by_cases hkr : k.val + 1 < K - 1
      · rw [dif_pos hkr, hih_w ⟨k.val + 1, hkr⟩]; unfold bridgeV2WalkTarget
        have hc1' : ¬ ((st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩) % 2 = 1 ∧
            st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩ ≤ 2 * bridgeT K - 1) := by
          unfold walkCoord at c2 ⊢; dsimp only; omega
        have hc2' : (st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩) % 2 = 0 ∧
            st + 1 + (2 * K - walkCoord (K := K) ⟨k.val + 1, hkr⟩ + 1) ≤ 2 * bridgeT K - 1 := by
          unfold walkCoord at c2 ⊢; dsimp only; omega
        rw [if_neg hc1', if_pos hc2']; congr 1; unfold walkCoord; dsimp only; omega
      · rw [dif_neg hkr]
        have hkc : walkCoord k = K - 1 := by unfold walkCoord; omega
        rw [hka1, if_pos (by omega), hkb2 (by omega), if_pos (by omega), hw3 (by omega)]
        unfold bridgeV2WalkTarget
        have hc1' : (st + 3 + walkCoord (K := K) ⟨K - 2, by omega⟩) % 2 = 1 ∧
            st + 3 + walkCoord (K := K) ⟨K - 2, by omega⟩ ≤ 2 * bridgeT K - 1 := by
          unfold walkCoord at c2 hkc ⊢; dsimp only; omega
        rw [if_pos hc1']; congr 1; unfold walkCoord at hkc ⊢; dsimp only; omega
    · rw [if_neg c2] at hpw ⊢
      by_cases c3 : (st + walkCoord k) % 2 = 0 ∧ st + walkCoord k ≤ 2 * bridgeT K
      · rw [if_pos c3] at hpw ⊢
        rw [show bridgeV2 K hK lam hlam st (.walk k) =
              valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) (st - 1) (.walk k) from rfl,
            valAt_detAct hpw, hqw 0, if_neg (by decide : (0 : Fin 3) ≠ 1), hV2_succ]
        unfold walkLeft
        by_cases hk0 : k.val = 0
        · rw [dif_pos hk0, if_neg (by unfold walkCoord at c3; omega)]
          congr 1; unfold walkCoord; omega
        · rw [dif_neg hk0, hih_w ⟨k.val - 1, by omega⟩]; unfold bridgeV2WalkTarget
          have hc1' : ¬ ((st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 1 ∧
              st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ ≤ 2 * bridgeT K - 1) := by
            unfold walkCoord at c3 ⊢; dsimp only; omega
          have hc2' : ¬ ((st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 0 ∧
              st + 1 + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K - 1) := by
            unfold walkCoord at c2 c3 ⊢; dsimp only; omega
          have hc3' : (st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 0 ∧
              st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ ≤ 2 * bridgeT K := by
            unfold walkCoord at c3 ⊢; dsimp only; omega
          rw [if_neg hc1', if_neg hc2', if_pos hc3']; congr 1; unfold walkCoord; dsimp only; omega
      · rw [if_neg c3] at hpw ⊢
        have hgt : st + walkCoord k > 2 * bridgeT K := by omega
        rw [show bridgeV2 K hK lam hlam st (.walk k) =
              valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) (st - 1) (.walk k) from rfl,
            valAt_half01 hpw, hqw 0, hqw 1, if_neg (by decide : (0 : Fin 3) ≠ 1), if_pos rfl,
            hV2_succ, hV2_succ]
        have hL0 : bridgeV2 K hK lam hlam (st + 1) (walkLeft st k) = 0 := by
          have hk_pos : k.val ≠ 0 := by unfold walkCoord at hgt; omega
          unfold walkLeft; rw [dif_neg hk_pos, hih_w ⟨k.val - 1, by omega⟩]; unfold bridgeV2WalkTarget
          have hgt' : st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ > 2 * bridgeT K := by
            unfold walkCoord at hgt ⊢; dsimp only; omega
          have hgt2' : st + 1 + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) > 2 * bridgeT K := by
            unfold walkCoord at hgt ⊢; dsimp only; omega
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hR0 : bridgeV2 K hK lam hlam (st + 1) (walkRight k) = 0 := by
          unfold walkRight
          by_cases hkr : k.val + 1 < K - 1
          · rw [dif_pos hkr, hih_w ⟨k.val + 1, hkr⟩]; unfold bridgeV2WalkTarget
            have hgt' : st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩ > 2 * bridgeT K := by
              unfold walkCoord at hgt ⊢; dsimp only; omega
            have hgt2' : st + 1 + (2 * K - walkCoord (K := K) ⟨k.val + 1, hkr⟩ + 1) > 2 * bridgeT K := by
              unfold walkCoord at hgt ⊢; dsimp only; omega
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          · rw [dif_neg hkr, hka1]
            by_cases h2 : st + 2 ≤ 2 * bridgeT K
            · rw [if_pos h2, hkb2 h2]
              by_cases h3 : st + 3 ≤ 2 * bridgeT K
              · rw [if_pos h3, hw3 h3]; unfold bridgeV2WalkTarget
                have hgt' : st + 3 + walkCoord (K := K) ⟨K - 2, by omega⟩ > 2 * bridgeT K := by
                  unfold walkCoord at hgt ⊢; dsimp only; omega
                have hgt2' : st + 3 + (2 * K - walkCoord (K := K) ⟨K - 2, by omega⟩ + 1) > 2 * bridgeT K := by
                  unfold walkCoord at hgt ⊢; dsimp only; omega
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              · rw [if_neg h3]
            · rw [if_neg h2]
        rw [hL0, hR0]; ring

lemma bridgeV2_p1_bot_tail_step {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1)
    (htail : 2 * bridgeT K - 2 * K ≤ st)
    (hih_bot1 : bridgeV2 K hK lam hlam (st + 1) .bot ≥ bridgeGamma K lam)
    (hih_bot_odd : st + 1 < 2 * bridgeT K → (st + 1) % 2 = 1 →
      bridgeV2 K hK lam hlam (st + 1) .bot = bridgeGamma K lam + bridgeV2 K hK lam hlam (st + 2) .bot)
    (hwalk1 : bridgeV2 K hK lam hlam (st + 1) (.walk ⟨0, by omega⟩) =
      bridgeV2WalkTarget K hK lam hlam (st + 1) ⟨0, by omega⟩) :
    bridgeV2 K hK lam hlam st .bot ≥ bridgeGamma K lam ∧
    bridgeV2 K hK lam hlam st .bot ≥
      bridgeV2 K hK lam hlam (st + 1) .bot + (1 - bridgeRbot K lam) * bridgeGamma K lam ∧
    (st % 2 = 1 →
      bridgeV2 K hK lam hlam st .bot = bridgeGamma K lam + bridgeV2 K hK lam hlam (st + 1) .bot) := by
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrb0 := (bridgeRbot_pos hK hlam).le
  have hrb_le : bridgeRbot K lam ≤ 1 / 28 :=
    le_trans (bridgeRbot_lt_Rtop hK hlam).le (bridgeRtop_le_28 hK hlam)
  have hnot_act : ¬ st ≤ bridgeT K + bridgeHact K := by
    have hT_eq : bridgeT K = bridgeHact K + bridgeHbuf K := rfl
    unfold bridgeHbuf at hT_eq; omega
  have hVb := bridgeV2_p1_bot_buf hK hlam hst1 hst2 hnot_act
  have h1m : 0 ≤ (1 - bridgeRbot K lam) * bridgeGamma K lam :=
    mul_nonneg (by linarith only [hrb_le]) hgp.le
  have hrbg : 0 ≤ bridgeRbot K lam * bridgeGamma K lam := mul_nonneg hrb0 hgp.le
  by_cases hp : st % 2 = 0
  · rw [hVb, if_pos hp]
    unfold bridgeV2WalkTarget at hwalk1
    have hwc : walkCoord (K := K) ⟨0, by omega⟩ = 1 := rfl
    rw [hwc] at hwalk1
    have hc1 : ¬ ((st + 1 + 1) % 2 = 1 ∧ st + 1 + 1 ≤ 2 * bridgeT K - 1) := by omega
    have hc2 : ¬ ((st + 1 + 1) % 2 = 0 ∧ st + 1 + (2 * K - 1 + 1) ≤ 2 * bridgeT K - 1) := by omega
    have hc3 : (st + 1 + 1) % 2 = 0 ∧ st + 1 + 1 ≤ 2 * bridgeT K := by omega
    rw [if_neg hc1, if_neg hc2, if_pos hc3] at hwalk1
    have hbot_odd := hih_bot_odd (by omega) (by omega)
    rw [hwalk1, show st + 1 + 1 = st + 2 by omega]
    have hstep_eq : bridgeGamma K lam +
        bridgeRbot K lam * bridgeV2 K hK lam hlam (st + 2) .bot +
        (1 - bridgeRbot K lam) * bridgeV2 K hK lam hlam (st + 1) .bot =
        bridgeV2 K hK lam hlam (st + 1) .bot + (1 - bridgeRbot K lam) * bridgeGamma K lam := by
      rw [hbot_odd]; ring
    rw [hstep_eq]
    refine ⟨by linarith only [hih_bot1, h1m], le_refl _, fun h1 => by omega⟩
  · rw [hVb, if_neg hp]
    refine ⟨by linarith only [hih_bot1, hgp], by linarith only [hrbg], fun _ => rfl⟩

-- Exact Phase-1 specification for M2 / π₂* (with exact h = 2T - 1 boundary)
lemma bridgeV2_p1_top_step {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2' : st ≤ 2 * bridgeT K - 1)
    (hih_top : st < 2 * bridgeT K - 1 →
      bridgeV2 K hK lam hlam (st + 1) .top ≥
        (1 - bridgeRtop K lam) * ((bridgeT K : ℝ) - 1) + bridgeGamma K lam ∧
      (st + 1 < 2 * bridgeT K - 1 →
        bridgeV2 K hK lam hlam (st + 1) .top ≥
          bridgeV2 K hK lam hlam (st + 2) .top + (1 - bridgeRtop K lam) * bridgeGamma K lam) ∧
      (st + 1 < 2 * bridgeT K - 1 → (st + 1) % 2 = 0 →
        bridgeV2 K hK lam hlam (st + 1) .top = bridgeGamma K lam + bridgeV2 K hK lam hlam (st + 2) .top))
    (hih_walk0 : bridgeV2 K hK lam hlam (st + 1) (.walk ⟨0, by omega⟩) =
      bridgeV2WalkTarget K hK lam hlam (st + 1) ⟨0, by omega⟩) :
    bridgeV2 K hK lam hlam st .top ≥
      (1 - bridgeRtop K lam) * ((bridgeT K : ℝ) - 1) + bridgeGamma K lam ∧
    (st < 2 * bridgeT K - 1 →
      bridgeV2 K hK lam hlam st .top ≥
        bridgeV2 K hK lam hlam (st + 1) .top + (1 - bridgeRtop K lam) * bridgeGamma K lam) ∧
    (st < 2 * bridgeT K - 1 → st % 2 = 0 →
      bridgeV2 K hK lam hlam st .top = bridgeGamma K lam + bridgeV2 K hK lam hlam (st + 1) .top) := by
  have hTge := bridgeT_ge K hK
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrt0 : 0 ≤ bridgeRtop K lam := (bridgeRtop_pos hK hlam).le
  have hrt_le : bridgeRtop K lam ≤ 1 / 28 := bridgeRtop_le_28 hK hlam
  have hV_top := bridgeV2_p1_top hK hlam hst1 hst2'
  have h1m : 0 ≤ (1 - bridgeRtop K lam) * bridgeGamma K lam :=
    mul_nonneg (by linarith only [hrt_le]) hgp.le
  have hrtg : 0 ≤ bridgeRtop K lam * bridgeGamma K lam := mul_nonneg hrt0 hgp.le
  by_cases hlast : st = 2 * bridgeT K - 1
  · have hnot_c : ¬ (st ≤ bridgeT K + bridgeHact K ∨ st % 2 = 0) := by
      have hT_eq : bridgeT K = bridgeHact K + bridgeHbuf K := rfl
      unfold bridgeHbuf at hT_eq; omega
    rw [hV_top, if_neg hnot_c]
    have hst1_eq : st + 1 = 2 * bridgeT K := by omega
    rw [hst1_eq, bridgeV2_stage2T hK hlam (.walk ⟨0, by omega⟩), bridgeV2_stage2T hK hlam .top]
    refine ⟨by linarith only [h1m], fun h => by omega, fun h => by omega⟩
  · have hih_t := hih_top (by omega)
    by_cases hc : st ≤ bridgeT K + bridgeHact K ∨ st % 2 = 0
    · rw [hV_top, if_pos hc]
      refine ⟨by linarith only [hih_t.1, hgp], fun _ => by linarith only [hrtg], fun _ _ => rfl⟩
    · rw [hV_top, if_neg hc]
      have hwalk1 := hih_walk0
      unfold bridgeV2WalkTarget at hwalk1
      have hwc : walkCoord (K := K) ⟨0, by omega⟩ = 1 := rfl
      rw [hwc] at hwalk1
      have hc0 : (st + 1 + 1) % 2 = 1 ∧ st + 1 + 1 ≤ 2 * bridgeT K - 1 := by omega
      rw [if_pos hc0] at hwalk1
      have htop_next_even := hih_t.2.2 (by omega) (by omega)
      rw [hwalk1, show st + 1 + 1 = st + 2 by omega]
      have hstep_eq : bridgeGamma K lam +
          bridgeRtop K lam * bridgeV2 K hK lam hlam (st + 2) .top +
          (1 - bridgeRtop K lam) * bridgeV2 K hK lam hlam (st + 1) .top =
          bridgeV2 K hK lam hlam (st + 1) .top + (1 - bridgeRtop K lam) * bridgeGamma K lam := by
        rw [htop_next_even]; ring
      rw [hstep_eq]
      refine ⟨by linarith only [hih_t.1, h1m], fun _ => le_refl _, fun _ h0 => by omega⟩

lemma bridgeV2_phase1_spec {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    ∀ (st : ℕ), bridgeT K + 1 ≤ st → st ≤ 2 * bridgeT K →
      (st ≤ 2 * bridgeT K - 1 →
        bridgeV2 K hK lam hlam st .top ≥
          (1 - bridgeRtop K lam) * ((bridgeT K : ℝ) - 1) + bridgeGamma K lam ∧
        (st < 2 * bridgeT K - 1 →
          bridgeV2 K hK lam hlam st .top ≥
            bridgeV2 K hK lam hlam (st + 1) .top + (1 - bridgeRtop K lam) * bridgeGamma K lam) ∧
        (st < 2 * bridgeT K - 1 → st % 2 = 0 →
          bridgeV2 K hK lam hlam st .top = bridgeGamma K lam + bridgeV2 K hK lam hlam (st + 1) .top)) ∧
      (2 * bridgeT K - 2 * K ≤ st →
        bridgeV2 K hK lam hlam st .bot ≥ bridgeGamma K lam ∧
        (st < 2 * bridgeT K →
          bridgeV2 K hK lam hlam st .bot ≥
            bridgeV2 K hK lam hlam (st + 1) .bot + (1 - bridgeRbot K lam) * bridgeGamma K lam) ∧
        (st < 2 * bridgeT K → st % 2 = 1 →
          bridgeV2 K hK lam hlam st .bot = bridgeGamma K lam + bridgeV2 K hK lam hlam (st + 1) .bot)) ∧
      (∀ k : Fin (K - 1),
        bridgeV2 K hK lam hlam st (.walk k) = bridgeV2WalkTarget K hK lam hlam st k) ∧
      (bridgeV2 K hK lam hlam st .ka =
          (if st + 1 ≤ 2 * bridgeT K then bridgeV2 K hK lam hlam (st + 1) .kb else 0) ∧
       bridgeV2 K hK lam hlam st .kb =
          (if st + 1 ≤ 2 * bridgeT K then bridgeV2 K hK lam hlam (st + 1) (.walk ⟨K - 2, by omega⟩) else 0) ∧
       bridgeV2 K hK lam hlam st .init = 0 ∧
       bridgeV2 K hK lam hlam st .stuck = 0 ∧
       bridgeV2 K hK lam hlam st .dummy = 0) := by
  have hTge := bridgeT_ge K hK
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrt0 := (bridgeRtop_pos hK hlam).le
  have hrt_le := bridgeRtop_le_28 hK hlam
  have hrw_o : ∀ (h : Fin (bridgeH K)) s a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      s ≠ .top → s ≠ .bot → (bridgeRew2 K lam hlam).r h s a = 0 := by
    intro h s a h1 h2 ht hb; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) s a).2]; simp [ht, hb]
  intro st hst1 hst2
  induction hd : 2 * bridgeT K - st using Nat.strong_induction_on generalizing st with
  | _ d ih =>
    by_cases h2T : st = 2 * bridgeT K
    · subst h2T
      refine ⟨fun h => by omega,
              fun _ => ⟨?_, fun h => by omega, fun h => by omega⟩, ?_, ?_⟩
      · rw [bridgeV2_stage2T hK hlam .bot]
      · intro k; rw [bridgeV2_stage2T hK hlam (.walk k)]; unfold bridgeV2WalkTarget
        have hc1 : 1 ≤ walkCoord k := by unfold walkCoord; omega
        have hc2 : walkCoord k ≤ K - 1 := by unfold walkCoord; have := k.isLt; omega
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [bridgeV2_stage2T hK hlam .ka, if_neg (by omega)]
        · rw [bridgeV2_stage2T hK hlam .kb, if_neg (by omega)]
        · rw [bridgeV2_stage2T hK hlam .init]
        · rw [bridgeV2_stage2T hK hlam .stuck]
        · rw [bridgeV2_stage2T hK hlam .dummy]
    · have hst2' : st ≤ 2 * bridgeT K - 1 := by omega
      have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
      have hd1 : 2 * bridgeT K - (st + 1) < d := by omega
      have hst1_ge : bridgeT K + 1 ≤ st + 1 := by omega
      have hst1_le : st + 1 ≤ 2 * bridgeT K := by omega
      have hih2 : ∀ h2 : st + 2 ≤ 2 * bridgeT K,
          bridgeV2 K hK lam hlam (st + 2) .kb =
            if st + 3 ≤ 2 * bridgeT K then bridgeV2 K hK lam hlam (st + 3) (.walk ⟨K - 2, by omega⟩) else 0 :=
        fun h2 => (ih (2 * bridgeT K - (st + 2)) (by omega) (st + 2) (by omega) h2 rfl).2.2.2.2.1
      have hih3 : ∀ h3 : st + 3 ≤ 2 * bridgeT K,
          bridgeV2 K hK lam hlam (st + 3) (.walk ⟨K - 2, by omega⟩) =
            bridgeV2WalkTarget K hK lam hlam (st + 3) ⟨K - 2, by omega⟩ :=
        fun h3 => (ih (2 * bridgeT K - (st + 3)) (by omega) (st + 3) (by omega) h3 rfl).2.2.1 ⟨K - 2, by omega⟩
      have hih1 := ih (2 * bridgeT K - (st + 1)) hd1 (st + 1) hst1_ge hst1_le rfl
      have hother := fun a => qVal_p1_other hK hlam (bridgeRew2 K lam hlam) hrw_o (bridgePi2 K) st hst1 hst2' a
      have hV_other : ∀ s ∈ ({.ka, .kb, .init, .stuck, .dummy} : Finset (BridgeState K)),
          bridgeV2 K hK lam hlam st s =
            qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) ⟨st - 1, hlt⟩ s 0 := by
        intro s hs; unfold bridgeV2; rw [valAt_eq (h := ⟨st - 1, hlt⟩)]
        have heq : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) ⟨st - 1, hlt⟩ s a =
            qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) ⟨st - 1, hlt⟩ s 0 := by
          intro a; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl
          · rw [(hother a).1, (hother 0).1]
          · rw [(hother a).2.1, (hother 0).2.1]
          · rw [(hother a).2.2.1, (hother 0).2.2.1]
          · rw [(hother a).2.2.2.1, (hother 0).2.2.2.1]
          · rw [(hother a).2.2.2.2, (hother 0).2.2.2.2]
        simp_rw [heq, ← Finset.sum_mul, (bridgePi2 K).sum_one, one_mul]
      have htop_spec := bridgeV2_p1_top_step hK hlam hst1 hst2' hih1.1 (hih1.2.2.1 ⟨0, by omega⟩)
      have hbot_spec : 2 * bridgeT K - 2 * K ≤ st →
          bridgeV2 K hK lam hlam st .bot ≥ bridgeGamma K lam ∧
          bridgeV2 K hK lam hlam st .bot ≥
            bridgeV2 K hK lam hlam (st + 1) .bot + (1 - bridgeRbot K lam) * bridgeGamma K lam ∧
          (st % 2 = 1 →
            bridgeV2 K hK lam hlam st .bot = bridgeGamma K lam + bridgeV2 K hK lam hlam (st + 1) .bot) := by
        intro htail
        have hih_b := hih1.2.1 (by omega)
        exact bridgeV2_p1_bot_tail_step hK hlam hst1 hst2' htail hih_b.1 hih_b.2.2 (hih1.2.2.1 ⟨0, by omega⟩)
      have hwalk_spec : ∀ k : Fin (K - 1),
          bridgeV2 K hK lam hlam st (.walk k) = bridgeV2WalkTarget K hK lam hlam st k :=
        bridgeV2_p1_walk_step hK hlam hst1 hst2' hih1.2.2.1 hih1.2.2.2.1 hih2 hih3
      have hV2_succ : ∀ s, valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) st s =
          bridgeV2 K hK lam hlam (st + 1) s := fun s => by unfold bridgeV2; rw [Nat.add_sub_cancel]
      refine ⟨fun _ => htop_spec,
              fun htail => ⟨(hbot_spec htail).1, fun _ => (hbot_spec htail).2.1, fun _ => (hbot_spec htail).2.2⟩,
              hwalk_spec, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hV_other .ka (Finset.mem_insert_self _ _), (hother 0).1, if_pos hst1_le, hV2_succ]
      · rw [hV_other .kb (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
            (hother 0).2.1, if_pos hst1_le, hV2_succ]
      · rw [hV_other .init (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
            (hother 0).2.2.1, hV2_succ]; exact hih1.2.2.2.2.2.1
      · rw [hV_other .stuck (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))),
            (hother 0).2.2.2.1, hV2_succ]; exact hih1.2.2.2.2.2.2.1
      · rw [hV_other .dummy (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))),
            (hother 0).2.2.2.2, hV2_succ]; exact hih1.2.2.2.2.2.2.2

lemma bridgeV2_top_strictAnti {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {s1 s2 : ℕ} (h1 : bridgeT K + 1 ≤ s1) (hlt : s1 < s2) (h2 : s2 ≤ 2 * bridgeT K - 1) :
    bridgeV2 K hK lam hlam s2 .top < bridgeV2 K hK lam hlam s1 .top := by
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrt_lt : bridgeRtop K lam < 1 := by linarith [bridgeRtop_le_28 hK hlam]
  induction hd : s2 - s1 generalizing s1 with
  | zero => omega
  | succ m ih =>
    have hstep : bridgeV2 K hK lam hlam (s1 + 1) .top < bridgeV2 K hK lam hlam s1 .top := by
      have := ((bridgeV2_phase1_spec hK hlam s1 h1 (by omega)).1 (by omega)).2.1 (by omega)
      nlinarith only [this, hgp, hrt_lt]
    by_cases hm : m = 0
    · have : s2 = s1 + 1 := by omega
      rwa [this]
    · exact lt_trans (ih (s1 := s1 + 1) (by omega) (by omega) (by omega)) hstep

lemma bridgeV2_bot_tail_strictAnti {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {s1 s2 : ℕ} (h1 : 2 * bridgeT K - 2 * K ≤ s1) (hlt : s1 < s2) (h2 : s2 ≤ 2 * bridgeT K) :
    bridgeV2 K hK lam hlam s2 .bot < bridgeV2 K hK lam hlam s1 .bot := by
  have hTge := bridgeT_ge K hK
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrb_lt : bridgeRbot K lam < 1 := by linarith [bridgeRbot_lt_Rtop hK hlam, bridgeRtop_le_28 hK hlam]
  have hlo : bridgeT K + 1 ≤ 2 * bridgeT K - 2 * K := by
    unfold bridgeT bridgeHact bridgeHbuf; omega
  induction hd : s2 - s1 generalizing s1 with
  | zero => omega
  | succ m ih =>
    have hstep : bridgeV2 K hK lam hlam (s1 + 1) .bot < bridgeV2 K hK lam hlam s1 .bot := by
      have := ((bridgeV2_phase1_spec hK hlam s1 (by omega) (by omega)).2.1 h1).2.1 (by omega)
      nlinarith only [this, hgp, hrb_lt]
    by_cases hm : m = 0
    · have : s2 = s1 + 1 := by omega
      rwa [this]
    · exact lt_trans (ih (s1 := s1 + 1) (by omega) (by omega) (by omega)) hstep

lemma bridgeV2_walk_zero_of_gt {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K)
    {k : Fin (K - 1)} (hgt : st + walkCoord k > 2 * bridgeT K) :
    bridgeV2 K hK lam hlam st (.walk k) = 0 := by
  have hk_lt := k.isLt
  rw [(bridgeV2_phase1_spec hK hlam st hst1 hst2).2.2.1 k]
  unfold bridgeV2WalkTarget
  have hgt2 : st + (2 * K - walkCoord k + 1) > 2 * bridgeT K := by unfold walkCoord at hgt ⊢; omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma bridge_non_target_lt_target_M2 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    (89 / 100 : ℝ) * ((bridgeT K : ℝ) - 1) + (bridgeT K : ℝ) * bridgeGamma K lam <
      (1 - bridgeRtop K lam) * ((bridgeT K : ℝ) - 1) := by
  have hTge : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast bridgeT_ge K hK
  have hrt : bridgeRtop K lam ≤ 1 / 28 := bridgeRtop_le_28 hK hlam
  have hTg : (bridgeT K : ℝ) * bridgeGamma K lam ≤ 1 / 300 := by
    rw [bridgeT_mul_gamma hlam]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  nlinarith only [hTge, hrt, hTg]

lemma bridgeV2_bot_act_lower {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    bridgeV2 K hK lam hlam (bridgeT K + 1) .bot ≥
      (1 - (1 - 2 * bridgeRbot K lam) ^ (K * K)) *
        ((1 - bridgeRtop K lam) * ((bridgeT K : ℝ) - 1)) := by
  have hTge := bridgeT_ge K hK
  have hTe := bridgeT_even K
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrb_p := bridgeRbot_pos hK hlam
  have h2rb : 2 * bridgeRbot K lam ≤ 1 / 14 := by
    linarith [bridgeRbot_lt_Rtop hK hlam, bridgeRtop_le_28 hK hlam]
  have hrw_b : ∀ (h : Fin (bridgeH K)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew2 K lam hlam).r h .bot a = bridgeGamma K lam := by
    intro h a h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) .bot a).2]; simp
  let targ := (1 - bridgeRtop K lam) * ((bridgeT K : ℝ) - 1)
  have hind : ∀ d : ℕ, d ≤ bridgeHact K →
      bridgeV2 K hK lam hlam (bridgeT K + bridgeHact K + 1 - d) .bot ≥
        (1 - (1 - 2 * bridgeRbot K lam) ^ ((d + 1) / 2)) * targ := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, zero_add, show (1 : ℕ) / 2 = 0 by decide, pow_zero, sub_self, zero_mul]
      unfold bridgeV2
      exact (valAt_bounds (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam) (bridgePi2 K) _ .bot).1
    | succ d ih =>
      intro hd
      generalize hu_def : bridgeT K + bridgeHact K + 1 - (d + 1) = u
      have hHact_eq : bridgeHact K = 2 * (K * K) := by unfold bridgeHact; ring
      have hT_eq : bridgeT K = bridgeHact K + (2 * K + 4) := rfl
      have hu1 : bridgeT K + 1 ≤ u := by omega
      have hu2 : u ≤ bridgeT K + bridgeHact K := by omega
      have hu2' : u ≤ 2 * bridgeT K - 1 := by omega
      have hlt : u - 1 < bridgeH K := by unfold bridgeH; omega
      have hih := ih (by omega)
      rw [show bridgeT K + bridgeHact K + 1 - d = u + 1 by omega] at hih
      have hpb := bridgePi2_prob_p1_bot hK hu1 hu2' hlt
      have hqb := fun a => qVal_p1_bot hK hlam (bridgeRew2 K lam hlam) hrw_b (bridgePi2 K) u hu1 hu2' a
      have hV2_succ : ∀ s, valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) u s =
          bridgeV2 K hK lam hlam (u + 1) s := fun s => by unfold bridgeV2; rw [Nat.add_sub_cancel]
      by_cases hp : u % 2 = 0
      · rw [if_pos ⟨hu2, hp⟩] at hpb
        have hVb : bridgeV2 K hK lam hlam u .bot =
            bridgeGamma K lam +
              (2 * bridgeRbot K lam) * bridgeV2 K hK lam hlam (u + 1) (.walk ⟨0, by omega⟩) +
              (1 - 2 * bridgeRbot K lam) * bridgeV2 K hK lam hlam (u + 1) .bot := by
          rw [show bridgeV2 K hK lam hlam u .bot =
                valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) (u - 1) .bot from rfl,
              valAt_detAct hpb, hqb 1, if_pos hu2, if_pos ⟨hp, rfl⟩, hV2_succ, hV2_succ]; ring
        have hw_ge : bridgeV2 K hK lam hlam (u + 1) (.walk ⟨0, by omega⟩) ≥ targ := by
          have hw := (bridgeV2_phase1_spec hK hlam (u + 1) (by omega) (by omega)).2.2.1 ⟨0, by omega⟩
          unfold bridgeV2WalkTarget at hw
          have hwc : walkCoord (K := K) ⟨0, by omega⟩ = 1 := rfl
          rw [hwc] at hw
          have hc1 : ¬ ((u + 1 + 1) % 2 = 1 ∧ u + 1 + 1 ≤ 2 * bridgeT K - 1) := by omega
          have hc2 : (u + 1 + 1) % 2 = 0 ∧ u + 1 + (2 * K - 1 + 1) ≤ 2 * bridgeT K - 1 := by omega
          rw [if_neg hc1, if_pos hc2] at hw
          rw [hw]
          have htop := ((bridgeV2_phase1_spec hK hlam (u + 1 + (2 * K - 1 + 1)) (by omega) (by omega)).1 (by omega)).1
          linarith only [htop, hgp]
        have hdiv : (d + 1 + 1) / 2 = (d + 1) / 2 + 1 := by omega
        rw [hVb, hdiv, pow_succ]
        have hcomb : (2 * bridgeRbot K lam) * targ +
            (1 - 2 * bridgeRbot K lam) * ((1 - (1 - 2 * bridgeRbot K lam) ^ ((d + 1) / 2)) * targ) =
            (1 - (1 - 2 * bridgeRbot K lam) ^ ((d + 1) / 2) * (1 - 2 * bridgeRbot K lam)) * targ := by ring
        have h1' : (2 * bridgeRbot K lam) * targ ≤
            (2 * bridgeRbot K lam) * bridgeV2 K hK lam hlam (u + 1) (.walk ⟨0, by omega⟩) :=
          mul_le_mul_of_nonneg_left hw_ge (by linarith only [hrb_p])
        have h2' : (1 - 2 * bridgeRbot K lam) * ((1 - (1 - 2 * bridgeRbot K lam) ^ ((d + 1) / 2)) * targ) ≤
            (1 - 2 * bridgeRbot K lam) * bridgeV2 K hK lam hlam (u + 1) .bot :=
          mul_le_mul_of_nonneg_left hih (by linarith only [h2rb])
        linarith only [hgp, hcomb, h1', h2']
      · rw [if_neg (fun hc => hp hc.2)] at hpb
        have hVb : bridgeV2 K hK lam hlam u .bot =
            bridgeGamma K lam + bridgeV2 K hK lam hlam (u + 1) .bot := by
          rw [show bridgeV2 K hK lam hlam u .bot =
                valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) (u - 1) .bot from rfl,
              valAt_half01 hpb, hqb 0, hqb 1]
          simp only [hu2, hp, false_and, ↓reduceIte, hV2_succ]; ring
        have hdiv : (d + 1 + 1) / 2 = (d + 1) / 2 := by omega
        rw [hVb, hdiv]; linarith only [hgp, hih]
  have h := hind (bridgeHact K) (le_refl _)
  have hHdiv : (bridgeHact K + 1) / 2 = K * K := by
    have : bridgeHact K = 2 * (K * K) := by unfold bridgeHact; ring
    omega
  rw [show bridgeT K + bridgeHact K + 1 - bridgeHact K = bridgeT K + 1 by omega, hHdiv] at h
  exact h

lemma bridgeV2_phase0_exact {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (st : ℕ) (hst1 : 2 ≤ st) (hst2 : st ≤ bridgeT K) (s : BridgeState K) :
    bridgeV2 K hK lam hlam st s =
      (if s = .bot then ((bridgeT K - st : ℕ) : ℝ) else 0) + bridgeV2 K hK lam hlam (bridgeT K) s := by
  have hTge := bridgeT_ge K hK
  induction hd : bridgeT K - st generalizing st with
  | zero =>
    have : st = bridgeT K := by omega
    subst this; simp
  | succ m ih =>
    have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
    have hih := ih (st + 1) (by omega) (by omega) (by omega)
    have hV2_succ : valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) st s =
        bridgeV2 K hK lam hlam (st + 1) s := by unfold bridgeV2; rw [Nat.add_sub_cancel]
    have hq : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K)
        ⟨st - 1, hlt⟩ s a = (if s = .bot then (1 : ℝ) else 0) + bridgeV2 K hK lam hlam (st + 1) s := by
      intro a; unfold qValAt
      rw [if_pos (by dsimp; unfold bridgeH; omega), bridgeTrans_P,
          show (⟨st - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = st by dsimp; omega]
      simp_rw [bridgeP_phase0 hK lam ⟨st - 1, hlt⟩ (by dsimp; omega) (by dsimp; omega)]
      rw [sum_dirac_mul_right, hV2_succ]
      unfold bridgeRew2; dsimp only
      have hst' : st - 1 + 1 = st := by omega
      rw [hst', if_neg (by omega), if_pos (by omega)]
    have hV : bridgeV2 K hK lam hlam st s =
        (if s = .bot then (1 : ℝ) else 0) + bridgeV2 K hK lam hlam (st + 1) s := by
      rw [show bridgeV2 K hK lam hlam st s =
            valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) (st - 1) s from rfl,
          valAt_eq (h := ⟨st - 1, hlt⟩)]
      simp_rw [hq, ← Finset.sum_mul, (bridgePi2 K).sum_one, one_mul]
    rw [hV, hih]
    split_ifs <;> (push_cast; ring)

lemma bridgeV2_stage2_bounds {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    bridgeV2 K hK lam hlam 2 .bot ≥
      ((bridgeT K : ℝ) - 1) * (1 + (1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam)) ∧
    bridgeV2 K hK lam hlam 2 .top ≤
      ((bridgeT K : ℝ) - 1) + (bridgeT K : ℝ) * bridgeGamma K lam ∧
    bridgeV2 K hK lam hlam 2 .dummy = 0 := by
  have hTge := bridgeT_ge K hK
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrp := bridgeR_pos hK hlam
  have hrb_gt : bridgeR K lam < bridgeRbot K lam := bridgeR_lt_Rbot hK hlam
  have hrb_le : bridgeRbot K lam ≤ 1 / 28 :=
    le_trans (bridgeRbot_lt_Rtop hK hlam).le (bridgeRtop_le_28 hK hlam)
  have hT1_nn : (0 : ℝ) ≤ (bridgeT K : ℝ) - 1 := by
    have : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast hTge
    linarith
  let targ := (1 - bridgeRtop K lam) * ((bridgeT K : ℝ) - 1)
  have htarg_nn : 0 ≤ targ :=
    mul_nonneg (by linarith [bridgeRtop_le_28 hK hlam]) hT1_nn
  have hltT : bridgeT K - 1 < bridgeH K := by unfold bridgeH; omega
  have hV2_T1 : ∀ s, valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) (bridgeT K) s =
      bridgeV2 K hK lam hlam (bridgeT K + 1) s := fun s => by unfold bridgeV2; rw [Nat.add_sub_cancel]
  have hVT_eq : ∀ s, bridgeV2 K hK lam hlam (bridgeT K) s =
      (if s = .bot then (1 : ℝ) else 0) +
        ∑ s' : BridgeState K, bridgeP K hK lam ⟨bridgeT K - 1, hltT⟩ s 0 s' *
          bridgeV2 K hK lam hlam (bridgeT K + 1) s' := by
    intro s
    rw [show bridgeV2 K hK lam hlam (bridgeT K) s =
          valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) (bridgeT K - 1) s from rfl,
        valAt_eq (h := ⟨bridgeT K - 1, hltT⟩)]
    have hq : ∀ a, qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K)
        ⟨bridgeT K - 1, hltT⟩ s a =
        (if s = .bot then (1 : ℝ) else 0) +
          ∑ s' : BridgeState K, bridgeP K hK lam ⟨bridgeT K - 1, hltT⟩ s 0 s' *
            bridgeV2 K hK lam hlam (bridgeT K + 1) s' := by
      intro a; unfold qValAt
      rw [if_pos (by dsimp; unfold bridgeH; omega), bridgeTrans_P,
          show (⟨bridgeT K - 1, hltT⟩ : Fin (bridgeH K)).val + 1 = bridgeT K by dsimp; omega]
      simp_rw [hV2_T1, bridgeP_stageT hK lam ⟨bridgeT K - 1, hltT⟩ (by dsimp; omega)]
      unfold bridgeRew2; dsimp only
      have hT' : bridgeT K - 1 + 1 = bridgeT K := by omega
      rw [hT', if_neg (by omega), if_pos (le_refl _)]
    simp_rw [hq, ← Finset.sum_mul, (bridgePi2 K).sum_one, one_mul]
  have hseed_ge : ∀ s ∈ ({.ka, .kb} : Finset (BridgeState K)),
      bridgeV2 K hK lam hlam (bridgeT K + 1) s ≥ targ := by
    intro s hs
    have hT_eq : bridgeT K = 2 * K * K + (2 * K + 4) := rfl
    have h1 := bridgeV2_phase1_spec hK hlam (bridgeT K + 1) (le_refl _) (by omega)
    have h2 := bridgeV2_phase1_spec hK hlam (bridgeT K + 2) (by omega) (by omega)
    have h3 := bridgeV2_phase1_spec hK hlam (bridgeT K + 3) (by omega) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [h1.2.2.2.1, if_pos (by omega), h2.2.2.2.2.1, if_pos (by omega), h3.2.2.1 ⟨K - 2, by omega⟩]
      unfold bridgeV2WalkTarget
      have hwc : walkCoord (K := K) ⟨K - 2, by omega⟩ = K - 1 := by unfold walkCoord; dsimp only; omega
      rw [hwc]
      by_cases hp : (bridgeT K + 3 + (K - 1)) % 2 = 1
      · rw [if_pos ⟨hp, by omega⟩]
        have ht := ((bridgeV2_phase1_spec hK hlam (bridgeT K + 3 + (K - 1)) (by omega) (by omega)).1 (by omega)).1
        linarith only [ht, hgp]
      · have hp0 : (bridgeT K + 3 + (K - 1)) % 2 = 0 := by omega
        rw [if_neg (fun hc => hp hc.1), if_pos ⟨hp0, by omega⟩]
        have ht := ((bridgeV2_phase1_spec hK hlam (bridgeT K + 3 + (2 * K - (K - 1) + 1)) (by omega) (by omega)).1 (by omega)).1
        linarith only [ht, hgp]
    · rw [h1.2.2.2.2.1, if_pos (by omega), h2.2.2.1 ⟨K - 2, by omega⟩]
      unfold bridgeV2WalkTarget
      have hwc : walkCoord (K := K) ⟨K - 2, by omega⟩ = K - 1 := by unfold walkCoord; dsimp only; omega
      rw [hwc]
      by_cases hp : (bridgeT K + 2 + (K - 1)) % 2 = 1
      · rw [if_pos ⟨hp, by omega⟩]
        have ht := ((bridgeV2_phase1_spec hK hlam (bridgeT K + 2 + (K - 1)) (by omega) (by omega)).1 (by omega)).1
        linarith only [ht, hgp]
      · have hp0 : (bridgeT K + 2 + (K - 1)) % 2 = 0 := by omega
        rw [if_neg (fun hc => hp hc.1), if_pos ⟨hp0, by omega⟩]
        have ht := ((bridgeV2_phase1_spec hK hlam (bridgeT K + 2 + (2 * K - (K - 1) + 1)) (by omega) (by omega)).1 (by omega)).1
        linarith only [ht, hgp]
  have hseed_walk : ∀ k : Fin (K - 1),
      bridgeV2 K hK lam hlam (bridgeT K + 1) (.walk k) ≥ targ := by
    intro k
    have hT_eq : bridgeT K = 2 * K * K + (2 * K + 4) := rfl
    have hk_lt := k.isLt
    have hc1 : 1 ≤ walkCoord k := by unfold walkCoord; omega
    have hc2 : walkCoord k ≤ K - 1 := by unfold walkCoord; omega
    rw [(bridgeV2_phase1_spec hK hlam (bridgeT K + 1) (le_refl _) (by omega)).2.2.1 k]
    unfold bridgeV2WalkTarget
    by_cases hp : (bridgeT K + 1 + walkCoord k) % 2 = 1
    · rw [if_pos ⟨hp, by omega⟩]
      have ht := ((bridgeV2_phase1_spec hK hlam (bridgeT K + 1 + walkCoord k) (by omega) (by omega)).1 (by omega)).1
      linarith only [ht, hgp]
    · have hp0 : (bridgeT K + 1 + walkCoord k) % 2 = 0 := by omega
      rw [if_neg (fun hc => hp hc.1), if_pos ⟨hp0, by omega⟩]
      have ht := ((bridgeV2_phase1_spec hK hlam (bridgeT K + 1 + (2 * K - walkCoord k + 1)) (by omega) (by omega)).1 (by omega)).1
      linarith only [ht, hgp]
  refine ⟨?_, ?_, ?_⟩
  · rw [bridgeV2_phase0_exact hK hlam 2 (le_refl _) (by omega) .bot, if_pos rfl, hVT_eq .bot, if_pos rfl]
    simp_rw [bridgeP_stageT hK lam ⟨bridgeT K - 1, hltT⟩ (by dsimp; omega)]
    rw [bridgeState_sum]; dsimp only
    have hbot_low := bridgeV2_bot_act_lower hK hlam
    have hka_low := hseed_ge .ka (by simp)
    have hkb_low := hseed_ge .kb (by simp)
    have hwalk_sum : (∑ k : Fin (K - 1), bridgeR K lam * bridgeV2 K hK lam hlam (bridgeT K + 1) (.walk k)) ≥
        ((K : ℝ) - 1) * (bridgeR K lam * targ) := by
      have h1 : (∑ k : Fin (K - 1), bridgeR K lam * targ) ≤
          ∑ k : Fin (K - 1), bridgeR K lam * bridgeV2 K hK lam hlam (bridgeT K + 1) (.walk k) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hseed_walk k) hrp.le)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at h1
      exact h1
    have h1KR : 0 ≤ 1 - (K : ℝ) * bridgeR K lam := by linarith [bridge_one_sub_KR_ge hK hlam]
    have hbot_mul : (1 - (K : ℝ) * bridgeR K lam) *
          ((1 - (1 - 2 * bridgeRbot K lam) ^ (K * K)) * targ) ≤
        (1 - (K : ℝ) * bridgeR K lam) * bridgeV2 K hK lam hlam (bridgeT K + 1) .bot :=
      mul_le_mul_of_nonneg_left hbot_low h1KR
    have hka_mul : (bridgeR K lam / 2) * targ ≤
        (bridgeR K lam / 2) * bridgeV2 K hK lam hlam (bridgeT K + 1) .ka :=
      mul_le_mul_of_nonneg_left hka_low (by linarith only [hrp])
    have hkb_mul : (bridgeR K lam / 2) * targ ≤
        (bridgeR K lam / 2) * bridgeV2 K hK lam hlam (bridgeT K + 1) .kb :=
      mul_le_mul_of_nonneg_left hkb_low (by linarith only [hrp])
    have hpow_le : (1 - 2 * bridgeRbot K lam) ^ (K * K) ≤ Real.exp (-1 / lam) := by
      have hrb_nn : 0 ≤ 1 - 2 * bridgeRbot K lam := by linarith only [hrb_le]
      have hle1 : (1 - 2 * bridgeRbot K lam) ^ (K * K) ≤ (1 - 2 * bridgeR K lam) ^ (K * K) :=
        pow_le_pow_left₀ hrb_nn (by linarith only [hrb_gt]) _
      have hle2 : (1 - 2 * bridgeR K lam) ^ (K * K) ≤ Real.exp (-(2 * bridgeR K lam)) ^ (K * K) :=
        pow_le_pow_left₀ (by linarith [bridgeR_le_32 hK hlam]) (one_sub_le_exp_neg _) _
      rw [← Real.exp_nat_mul] at hle2
      have hexp_eq : ((K * K : ℕ) : ℝ) * -(2 * bridgeR K lam) = -1 / lam := by
        unfold bridgeR
        have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
        have hl0 : lam ≠ 0 := by linarith
        push_cast; field_simp
      rw [hexp_eq] at hle2
      exact le_trans hle1 hle2
    have hpcross : (1 - Real.exp (-1)) / lam ≤
        1 - (1 - (K : ℝ) * bridgeR K lam) * (1 - 2 * bridgeRbot K lam) ^ (K * K) := by
      have h1 := one_sub_exp_neg_div_ge hlam
      have hKR_nn : 0 ≤ (K : ℝ) * bridgeR K lam := mul_nonneg (Nat.cast_nonneg K) hrp.le
      have hp_nn : 0 ≤ (1 - 2 * bridgeRbot K lam) ^ (K * K) := pow_nonneg (by linarith only [hrb_le]) _
      nlinarith only [h1, hpow_le, hKR_nn, hp_nn]
    have hT2 : ((bridgeT K - 2 : ℕ) : ℝ) + 1 = (bridgeT K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 2 ≤ bridgeT K)]; push_cast; ring
    have hcomb : (1 - (K : ℝ) * bridgeR K lam) * ((1 - (1 - 2 * bridgeRbot K lam) ^ (K * K)) * targ) +
        (bridgeR K lam / 2) * targ + (bridgeR K lam / 2) * targ +
        ((K : ℝ) - 1) * (bridgeR K lam * targ) =
        (1 - (1 - (K : ℝ) * bridgeR K lam) * (1 - 2 * bridgeRbot K lam) ^ (K * K)) * targ := by ring
    have hfinal : targ * ((1 - Real.exp (-1)) / lam) ≤
        (1 - (1 - (K : ℝ) * bridgeR K lam) * (1 - 2 * bridgeRbot K lam) ^ (K * K)) * targ := by
      nlinarith only [hpcross, htarg_nn]
    have hmul_rhs : ((bridgeT K : ℝ) - 1) * (1 + (1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam)) =
        ((bridgeT K : ℝ) - 1) + targ * ((1 - Real.exp (-1)) / lam) := by dsimp [targ]; ring
    simp only [zero_mul, zero_add, add_zero]
    rw [hmul_rhs]
    linarith only [hbot_mul, hka_mul, hkb_mul, hwalk_sum, hT2, hcomb, hfinal]
  · rw [bridgeV2_phase0_exact hK hlam 2 (le_refl _) (by omega) .top,
        if_neg (by intro hc; cases hc), zero_add, hVT_eq .top, if_neg (by intro hc; cases hc), zero_add]
    have h2 : ∀ π' s, valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r π' (2 * bridgeT K) s ≤
        (bridgeT K : ℝ) - 1 := by
      intro π' s
      have h := (bridge_val_phase2_exact hK hlam π' (2 * bridgeT K + 1) (le_refl _) (by omega) s).2
      rw [show 2 * bridgeT K + 1 - 1 = 2 * bridgeT K by omega,
          show 3 * bridgeT K - (2 * bridgeT K + 1) = bridgeT K - 1 by omega] at h
      rw [h]; split_ifs
      · rw [Nat.cast_sub (by omega : 1 ≤ bridgeT K)]; simp
      · exact hT1_nn
    have hp1 : ∀ (h : Fin (bridgeH K)) s a, bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K →
        (bridgeRew2 K lam hlam).r h s a ≤ bridgeGamma K lam := by
      intro h s a h1 h2'; rw [(bridgeRew_phase1_eq hK hlam h h1 h2' s a).2]; split_ifs <;> linarith
    rw [← bridgeTrans_P hK lam hlam]
    calc ∑ s' : BridgeState K, (bridgeTrans K hK lam hlam).P ⟨bridgeT K - 1, hltT⟩ .top 0 s' *
            bridgeV2 K hK lam hlam (bridgeT K + 1) s'
        ≤ ∑ s' : BridgeState K, (bridgeTrans K hK lam hlam).P ⟨bridgeT K - 1, hltT⟩ .top 0 s' *
            (((bridgeT K : ℝ) - 1) + (bridgeT K : ℝ) * bridgeGamma K lam) := by
          apply Finset.sum_le_sum; intro s' _
          apply mul_le_mul_of_nonneg_left _ ((bridgeTrans K hK lam hlam).nonneg _ _ _ _)
          have hub := bridge_val_phase1_upper hK hlam (bridgeRew2 K lam hlam) h2 hp1 (bridgePi2 K)
            (bridgeT K + 1) (le_refl _) (by omega) s'
          rw [show 2 * bridgeT K - (bridgeT K + 1) + 1 = bridgeT K by omega] at hub
          exact hub
      _ = ((bridgeT K : ℝ) - 1) + (bridgeT K : ℝ) * bridgeGamma K lam := by
          rw [← Finset.sum_mul, (bridgeTrans K hK lam hlam).sum_one, one_mul]
  · rw [bridgeV2_phase0_exact hK hlam 2 (le_refl _) (by omega) .dummy,
        if_neg (by intro hc; cases hc), zero_add, hVT_eq .dummy, if_neg (by intro hc; cases hc), zero_add]
    simp_rw [bridgeP_stageT hK lam ⟨bridgeT K - 1, hltT⟩ (by dsimp; omega)]
    rw [sum_dirac_mul_right]
    exact (bridgeV2_phase1_spec hK hlam (bridgeT K + 1) (le_refl _) (by omega)).2.2.2.2.2.2.2

lemma lemma2_3_opt_pi2_walk_gt {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1)
    {k : Fin (K - 1)} (hgt : st + walkCoord k > 2 * bridgeT K) (a : Fin 3) :
    (if a = 1 then bridgeV2 K hK lam hlam (st + 1) (walkRight k)
     else bridgeV2 K hK lam hlam (st + 1) (walkLeft st k)) ≤ 0 := by
  have hk_lt := k.isLt
  have hw_next := bridgeV2_phase1_spec hK hlam (st + 1) (by omega) (by omega)
  by_cases ha1 : a = 1
  · rw [if_pos ha1]; unfold walkRight
    by_cases hkr : k.val + 1 < K - 1
    · rw [dif_pos hkr, bridgeV2_walk_zero_of_gt hK hlam (by omega) (by omega)
        (by unfold walkCoord at hgt ⊢; dsimp only; omega)]
    · rw [dif_neg hkr, hw_next.2.2.2.1]
      by_cases h2 : st + 2 ≤ 2 * bridgeT K
      · rw [if_pos h2, (bridgeV2_phase1_spec hK hlam (st + 2) (by omega) h2).2.2.2.2.1]
        by_cases h3 : st + 3 ≤ 2 * bridgeT K
        · rw [if_pos h3, bridgeV2_walk_zero_of_gt hK hlam (by omega) h3
            (by unfold walkCoord at hgt ⊢; dsimp only; omega)]
        · rw [if_neg h3]
      · rw [if_neg h2]
  · rw [if_neg ha1]
    have hk_pos : k.val ≠ 0 := by unfold walkCoord at hgt; omega
    unfold walkLeft
    rw [dif_neg hk_pos, bridgeV2_walk_zero_of_gt hK hlam (by omega) (by omega)
      (by unfold walkCoord at hgt ⊢; dsimp only; omega)]

lemma lemma2_3_opt_pi2_walk_even {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1)
    (hlt : st - 1 < bridgeH K) (k : Fin (K - 1)) (a : Fin 3)
    (hnot1 : ¬ ((st + walkCoord k) % 2 = 1 ∧ st + walkCoord k ≤ 2 * bridgeT K - 1)) :
    (if a = 1 then bridgeV2 K hK lam hlam (st + 1) (walkRight k)
     else bridgeV2 K hK lam hlam (st + 1) (walkLeft st k)) ≤
    bridgeV2WalkTarget K hK lam hlam st k := by
  have hTge := bridgeT_ge K hK
  have hgp := bridgeGamma_pos (K := K) hlam
  have hnt := bridge_non_target_lt_target_M2 hK hlam
  have hk_lt := k.isLt
  have hrw_w : ∀ (h : Fin (bridgeH K)) (j : Fin (K - 1)) a',
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew2 K lam hlam).r h (.walk j) a' = 0 := by
    intro h j a' h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) (.walk j) a').2]; simp
  have hV2_succ : ∀ s', valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) st s' =
      bridgeV2 K hK lam hlam (st + 1) s' := fun s' => by unfold bridgeV2; rw [Nat.add_sub_cancel]
  have hw_st := (bridgeV2_phase1_spec hK hlam st hst1 (by omega)).2.2.1 k
  have hw_next := (bridgeV2_phase1_spec hK hlam (st + 1) (by omega) (by omega)).2.2.1
  have hka_next := (bridgeV2_phase1_spec hK hlam (st + 1) (by omega) (by omega)).2.2.2.1
  have htop_ge0 : ∀ u, bridgeT K + 1 ≤ u → u ≤ 2 * bridgeT K - 1 →
      (1 - bridgeRtop K lam) * ((bridgeT K : ℝ) - 1) + bridgeGamma K lam ≤ bridgeV2 K hK lam hlam u .top :=
    fun u h1 h2 => ((bridgeV2_phase1_spec hK hlam u h1 (by omega)).1 h2).1
  have hbot_lt_top : ∀ u v, bridgeT K + 1 ≤ u → u ≤ 2 * bridgeT K →
      bridgeT K + 1 ≤ v → v ≤ 2 * bridgeT K - 1 →
      bridgeV2 K hK lam hlam u .bot ≤ bridgeV2 K hK lam hlam v .top := by
    intro u v hu1 hu2 hv1 hv2
    have hub := bridge_val_bot_upper_M2 hK hlam (bridgePi2 K) u hu1 hu2
    have ht := htop_ge0 v hv1 hv2
    change bridgeV2 K hK lam hlam u .bot ≤ _ at hub
    linarith only [hub, hnt, ht, hgp]
  have h0_le_top : ∀ v, bridgeT K + 1 ≤ v → v ≤ 2 * bridgeT K - 1 →
      0 ≤ bridgeV2 K hK lam hlam v .top := by
    intro v hv1 hv2
    have ht := htop_ge0 v hv1 hv2
    have hTge' : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast hTge
    have hrt : bridgeRtop K lam ≤ 1 / 28 := bridgeRtop_le_28 hK hlam
    nlinarith only [ht, hTge', hrt, hgp]
  unfold bridgeV2WalkTarget
  rw [if_neg hnot1]
  by_cases c2 : (st + walkCoord k) % 2 = 0 ∧ st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K - 1
  · rw [if_pos c2]
    by_cases ha1 : a = 1
    · rw [if_pos ha1]
      have hpw := bridgePi2_prob_p1_walk hK hst1 hst2 hlt k
      rw [if_neg hnot1, if_pos c2] at hpw
      have heq : bridgeV2 K hK lam hlam st (.walk k) =
          bridgeV2 K hK lam hlam (st + 1) (walkRight k) := by
        rw [show bridgeV2 K hK lam hlam st (.walk k) =
              valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) (st - 1) (.walk k) from rfl,
            valAt_detAct hpw, qVal_p1_walk hK hlam (bridgeRew2 K lam hlam) hrw_w (bridgePi2 K) st hst1 hst2 k 1,
            if_pos rfl, hV2_succ]
      rw [← heq, hw_st]; unfold bridgeV2WalkTarget; rw [if_neg hnot1, if_pos c2]
    · rw [if_neg ha1]; unfold walkLeft
      by_cases hk0 : k.val = 0
      · rw [dif_pos hk0, if_neg (by unfold walkCoord at c2; omega)]
        exact hbot_lt_top _ _ (by omega) (by omega) (by omega) c2.2
      · rw [dif_neg hk0, hw_next ⟨k.val - 1, by omega⟩]; unfold bridgeV2WalkTarget
        have hp0 : (st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 0 := by
          unfold walkCoord at c2 ⊢; dsimp only; omega
        rw [if_neg (by omega)]
        split_ifs with h1' h2'
        · exact (bridgeV2_top_strictAnti hK hlam (by omega)
            (by unfold walkCoord; dsimp only; omega) h1'.2).le
        · exact hbot_lt_top _ _ (by omega) h2'.2 (by omega) c2.2
        · exact h0_le_top _ (by omega) c2.2
  · rw [if_neg c2]
    by_cases c3 : (st + walkCoord k) % 2 = 0 ∧ st + walkCoord k ≤ 2 * bridgeT K
    · rw [if_pos c3]
      have htail_ge : 2 * bridgeT K - 2 * K ≤ st + walkCoord k := by
        have hkc1 : 1 ≤ walkCoord k := by unfold walkCoord; omega
        have hkc2 : walkCoord k ≤ K - 1 := by unfold walkCoord; omega
        omega
      have hbot_pos : 0 ≤ bridgeV2 K hK lam hlam (st + walkCoord k) .bot := by
        have := ((bridgeV2_phase1_spec hK hlam (st + walkCoord k) (by omega) c3.2).2.1 htail_ge).1
        linarith only [this, hgp]
      by_cases ha1 : a = 1
      · rw [if_pos ha1]; unfold walkRight
        by_cases hkr : k.val + 1 < K - 1
        · rw [dif_pos hkr, hw_next ⟨k.val + 1, hkr⟩]; unfold bridgeV2WalkTarget
          have hp0 : (st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩) % 2 = 0 := by
            unfold walkCoord at c3 ⊢; dsimp only; omega
          have hgt2 : ¬ st + 1 + (2 * K - walkCoord (K := K) ⟨k.val + 1, hkr⟩ + 1) ≤ 2 * bridgeT K - 1 := by
            unfold walkCoord at c2 c3 ⊢; dsimp only; omega
          rw [if_neg (by omega), if_neg (fun hc => hgt2 hc.2)]
          by_cases hle2 : st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩ ≤ 2 * bridgeT K
          · rw [if_pos ⟨hp0, hle2⟩]
            exact (bridgeV2_bot_tail_strictAnti hK hlam htail_ge
              (by unfold walkCoord; dsimp only; omega) hle2).le
          · rw [if_neg (fun hc => hle2 hc.2)]; exact hbot_pos
        · rw [dif_neg hkr, hka_next]
          by_cases h2 : st + 2 ≤ 2 * bridgeT K
          · rw [if_pos h2, (bridgeV2_phase1_spec hK hlam (st + 2) (by omega) h2).2.2.2.2.1]
            by_cases h3 : st + 3 ≤ 2 * bridgeT K
            · rw [if_pos h3, bridgeV2_walk_zero_of_gt hK hlam (by omega) h3
                (by unfold walkCoord at c2 c3 ⊢; dsimp only; omega)]
              exact hbot_pos
            · rw [if_neg h3]; exact hbot_pos
          · rw [if_neg h2]; exact hbot_pos
      · rw [if_neg ha1]; unfold walkLeft
        by_cases hk0 : k.val = 0
        · rw [dif_pos hk0, if_neg (by unfold walkCoord at c3; omega)]
          exact le_of_eq (by congr 1; unfold walkCoord; omega)
        · rw [dif_neg hk0, hw_next ⟨k.val - 1, by omega⟩]; unfold bridgeV2WalkTarget
          have hc1' : ¬ ((st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 1 ∧
              st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ ≤ 2 * bridgeT K - 1) := by
            unfold walkCoord at c3 ⊢; dsimp only; omega
          have hc2' : ¬ ((st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 0 ∧
              st + 1 + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K - 1) := by
            unfold walkCoord at c2 c3 ⊢; dsimp only; omega
          have hc3' : (st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 0 ∧
              st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ ≤ 2 * bridgeT K := by
            unfold walkCoord at c3 ⊢; dsimp only; omega
          rw [if_neg hc1', if_neg hc2', if_pos hc3']
          exact le_of_eq (by congr 1; unfold walkCoord; dsimp only; omega)
    · rw [if_neg c3]
      exact lemma2_3_opt_pi2_walk_gt hK hlam hst1 hst2 (k := k) (by omega) a

lemma lemma2_3_opt_pi2_walk {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (hst1 : bridgeT K + 1 ≤ st) (hst2 : st ≤ 2 * bridgeT K - 1)
    (hlt : st - 1 < bridgeH K) (k : Fin (K - 1)) (a : Fin 3) :
    qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) ⟨st - 1, hlt⟩ (.walk k) a ≤
      bridgeV2 K hK lam hlam st (.walk k) := by
  have hTge := bridgeT_ge K hK
  have hgp := bridgeGamma_pos (K := K) hlam
  have hnt := bridge_non_target_lt_target_M2 hK hlam
  have hk_lt := k.isLt
  have hrw_w : ∀ (h : Fin (bridgeH K)) (j : Fin (K - 1)) a',
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew2 K lam hlam).r h (.walk j) a' = 0 := by
    intro h j a' h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) (.walk j) a').2]; simp
  have hV2_succ : ∀ s', valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) st s' =
      bridgeV2 K hK lam hlam (st + 1) s' := fun s' => by unfold bridgeV2; rw [Nat.add_sub_cancel]
  rw [qVal_p1_walk hK hlam (bridgeRew2 K lam hlam) hrw_w (bridgePi2 K) st hst1 hst2 k a,
      hV2_succ, hV2_succ]
  have hw_st := (bridgeV2_phase1_spec hK hlam st hst1 (by omega)).2.2.1 k
  rw [hw_st]
  by_cases c1 : (st + walkCoord k) % 2 = 1 ∧ st + walkCoord k ≤ 2 * bridgeT K - 1
  · have hw_next := bridgeV2_phase1_spec hK hlam (st + 1) (by omega) (by omega)
    have htop_ge0 : ∀ u, bridgeT K + 1 ≤ u → u ≤ 2 * bridgeT K - 1 →
        (1 - bridgeRtop K lam) * ((bridgeT K : ℝ) - 1) + bridgeGamma K lam ≤ bridgeV2 K hK lam hlam u .top :=
      fun u h1 h2 => ((bridgeV2_phase1_spec hK hlam u h1 (by omega)).1 h2).1
    have hbot_lt_top : ∀ u v, bridgeT K + 1 ≤ u → u ≤ 2 * bridgeT K →
        bridgeT K + 1 ≤ v → v ≤ 2 * bridgeT K - 1 →
        bridgeV2 K hK lam hlam u .bot ≤ bridgeV2 K hK lam hlam v .top := by
      intro u v hu1 hu2 hv1 hv2
      have hub := bridge_val_bot_upper_M2 hK hlam (bridgePi2 K) u hu1 hu2
      have ht := htop_ge0 v hv1 hv2
      change bridgeV2 K hK lam hlam u .bot ≤ _ at hub
      linarith only [hub, hnt, ht, hgp]
    have h0_le_top : ∀ v, bridgeT K + 1 ≤ v → v ≤ 2 * bridgeT K - 1 →
        0 ≤ bridgeV2 K hK lam hlam v .top := by
      intro v hv1 hv2
      have ht := htop_ge0 v hv1 hv2
      have hTge' : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast hTge
      have hrt : bridgeRtop K lam ≤ 1 / 28 := bridgeRtop_le_28 hK hlam
      nlinarith only [ht, hTge', hrt, hgp]
    unfold bridgeV2WalkTarget
    rw [if_pos c1]
    by_cases ha1 : a = 1
    · rw [if_pos ha1]; unfold walkRight
      by_cases hkr : k.val + 1 < K - 1
      · rw [dif_pos hkr, hw_next.2.2.1 ⟨k.val + 1, hkr⟩]; unfold bridgeV2WalkTarget
        have hp1 : (st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩) % 2 = 1 := by
          unfold walkCoord at c1 ⊢; dsimp only; omega
        by_cases hle2 : st + 1 + walkCoord (K := K) ⟨k.val + 1, hkr⟩ ≤ 2 * bridgeT K - 1
        · rw [if_pos ⟨hp1, hle2⟩]
          exact (bridgeV2_top_strictAnti hK hlam (by omega)
            (by unfold walkCoord; dsimp only; omega) hle2).le
        · rw [if_neg (fun hc => hle2 hc.2), if_neg (by omega), if_neg (by omega)]
          exact h0_le_top _ (by omega) c1.2
      · rw [dif_neg hkr, hw_next.2.2.2.1]
        by_cases h2 : st + 2 ≤ 2 * bridgeT K
        · rw [if_pos h2, (bridgeV2_phase1_spec hK hlam (st + 2) (by omega) h2).2.2.2.2.1]
          by_cases h3 : st + 3 ≤ 2 * bridgeT K
          · rw [if_pos h3, (bridgeV2_phase1_spec hK hlam (st + 3) (by omega) h3).2.2.1 ⟨K - 2, by omega⟩]
            unfold bridgeV2WalkTarget
            have hkc : walkCoord k = K - 1 := by unfold walkCoord; omega
            have hwc : walkCoord (K := K) ⟨K - 2, by omega⟩ = K - 1 := by unfold walkCoord; dsimp only; omega
            rw [hwc]
            have hp0 : (st + 3 + (K - 1)) % 2 = 0 := by omega
            rw [if_neg (by omega)]
            split_ifs with h1' h2'
            · exact (bridgeV2_top_strictAnti hK hlam (by omega) (by omega) h1'.2).le
            · exact hbot_lt_top _ _ (by omega) h2'.2 (by omega) c1.2
            · exact h0_le_top _ (by omega) c1.2
          · rw [if_neg h3]; exact h0_le_top _ (by omega) c1.2
        · rw [if_neg h2]; exact h0_le_top _ (by omega) c1.2
    · rw [if_neg ha1]; unfold walkLeft
      by_cases hk0 : k.val = 0
      · rw [dif_pos hk0, if_pos (by unfold walkCoord at c1; omega)]
        exact le_of_eq (by congr 1; unfold walkCoord; omega)
      · rw [dif_neg hk0, hw_next.2.2.1 ⟨k.val - 1, by omega⟩]; unfold bridgeV2WalkTarget
        have hc1' : (st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 1 ∧
            st + 1 + walkCoord (K := K) ⟨k.val - 1, by omega⟩ ≤ 2 * bridgeT K - 1 := by
          unfold walkCoord at c1 ⊢; dsimp only; omega
        rw [if_pos hc1']; exact le_of_eq (by congr 1; unfold walkCoord; dsimp only; omega)
  · exact lemma2_3_opt_pi2_walk_even hK hlam hst1 hst2 hlt k a c1

-- Lemma 2.3 (Part B): Global Optimality of π₂* in M2 over ALL HistPolicy
lemma lemma2_3_opt_pi2 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    IsOptimalMarkov .init (bridgeModel2 K hK lam hlam) (bridgePi2 K) := by
  have hTge := bridgeT_ge K hK
  have hgp := bridgeGamma_pos (K := K) hlam
  have hrp := bridgeRtop_pos hK hlam
  have hrb_p := bridgeRbot_pos hK hlam
  have hnt := bridge_non_target_lt_target_M2 hK hlam
  have hrw_t : ∀ (h : Fin (bridgeH K)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew2 K lam hlam).r h .top a = bridgeGamma K lam := by
    intro h a h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) .top a).2]; simp
  have hrw_b : ∀ (h : Fin (bridgeH K)) a,
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K - 1 →
      (bridgeRew2 K lam hlam).r h .bot a = bridgeGamma K lam := by
    intro h a h1 h2; rw [(bridgeRew_phase1_eq hK hlam h h1 (by omega) .bot a).2]; simp
  apply bellman_optimality_hist (bridgeH_pos K)
  intro h s a
  dsimp only [bridgeModel2]
  have hrew_indep : ∀ a', (bridgeRew2 K lam hlam).r h s a' = (bridgeRew2 K lam hlam).r h s 0 := fun _ => rfl
  by_cases h1 : h.val + 1 = 1
  · have hh0 : h = ⟨0, bridgeH_pos K⟩ := by ext; dsimp; omega
    subst hh0
    have hprob : (bridgePi2 K).prob ⟨0, bridgeH_pos K⟩ s = detAct 1 := by
      change bridgePi2Prob K ⟨0, bridgeH_pos K⟩ s = detAct 1
      unfold bridgePi2Prob; dsimp only; rw [if_pos rfl]
    rw [valAt_detAct hprob]
    by_cases hs : s = .init
    · subst hs
      have hq_init : ∀ a', qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K)
          ⟨0, bridgeH_pos K⟩ .init a' =
          if a' = 0 then bridgeV2 K hK lam hlam 2 .top
          else if a' = 1 then bridgeV2 K hK lam hlam 2 .bot
          else bridgeV2 K hK lam hlam 2 .dummy := by
        intro a'; unfold qValAt
        rw [if_pos (by dsimp; unfold bridgeH; omega), bridgeTrans_P]
        have hr0 : (bridgeRew2 K lam hlam).r ⟨0, bridgeH_pos K⟩ .init a' = 0 := by
          unfold bridgeRew2; dsimp only; rw [if_pos (Or.inl rfl)]
        rw [hr0, zero_add]
        simp_rw [bridgeP_stage1 hK lam ⟨0, bridgeH_pos K⟩ rfl]
        by_cases ha0 : a' = 0
        · simp_rw [if_pos ha0]; rw [sum_dirac_mul_right]; rfl
        · simp_rw [if_neg ha0]
          by_cases ha1 : a' = 1
          · simp_rw [if_pos ha1]; rw [sum_dirac_mul_right]; rfl
          · simp_rw [if_neg ha1]; rw [sum_dirac_mul_right]; rfl
      rw [hq_init a, hq_init 1, if_neg (by decide : (1 : Fin 3) ≠ 0), if_pos rfl]
      have h2b := bridgeV2_stage2_bounds hK hlam
      have hTge' : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast hTge
      have hrt : bridgeRtop K lam ≤ 1 / 28 := bridgeRtop_le_28 hK hlam
      have hTg : (bridgeT K : ℝ) * bridgeGamma K lam = 1 / (300 * lam) := bridgeT_mul_gamma hlam
      have hexp := one_sub_exp_neg_one_gt_0632
      have hlam_pos : (0 : ℝ) < lam := by linarith
      have hgap : (bridgeT K : ℝ) * bridgeGamma K lam <
          ((bridgeT K : ℝ) - 1) * ((1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam)) := by
        have hrew : ((bridgeT K : ℝ) - 1) * ((1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam)) =
            (300 * (((bridgeT K : ℝ) - 1) * ((1 - bridgeRtop K lam) * (1 - Real.exp (-1))))) / (300 * lam) := by
          field_simp
        rw [hTg, hrew]
        have h27 : (27 / 28 : ℝ) * (632 / 1000) < (1 - bridgeRtop K lam) * (1 - Real.exp (-1)) := by
          nlinarith only [hrt, hexp]
        exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by nlinarith only [hTge', h27])
      split_ifs
      · linarith only [h2b.1, h2b.2.1, hgap]
      · exact le_refl _
      · rw [h2b.2.2]
        have hpos1 : 0 < (1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam) :=
          mul_pos (by linarith only [hrt]) (div_pos (by linarith only [hexp]) hlam_pos)
        nlinarith only [h2b.1, hTge', hpos1]
    · have hPind : ∀ a' s', (bridgeTrans K hK lam hlam).P ⟨0, bridgeH_pos K⟩ s a' s' =
          (bridgeTrans K hK lam hlam).P ⟨0, bridgeH_pos K⟩ s 0 s' := by
        intro a' s'; rw [bridgeTrans_P, bridgeP_stage1 hK lam _ rfl, bridgeP_stage1 hK lam _ rfl]
        cases s with
        | init => exact absurd rfl hs
        | _ => rfl
      have hq := (qValAt_indep _ (bridgeRew2 K lam hlam).r (bridgePi2 K) _ s hrew_indep hPind).1
      rw [hq a, hq 1]
  · by_cases hleT : h.val + 1 ≤ bridgeT K
    · have hPind : ∀ a' s', (bridgeTrans K hK lam hlam).P h s a' s' =
          (bridgeTrans K hK lam hlam).P h s 0 s' := by
        intro a' s'; rw [bridgeTrans_P]
        by_cases hltT : h.val + 1 < bridgeT K
        · rw [bridgeP_phase0 hK lam h (by omega) hltT, bridgeP_phase0 hK lam h (by omega) hltT]
        · rw [bridgeP_stageT hK lam h (by omega), bridgeP_stageT hK lam h (by omega)]
      have hind := qValAt_indep _ (bridgeRew2 K lam hlam).r (bridgePi2 K) h s hrew_indep hPind
      rw [hind.1 a, hind.2]
    · by_cases hle2T1 : h.val + 1 ≤ 2 * bridgeT K - 1
      · let st := h.val + 1
        have hst1 : bridgeT K + 1 ≤ st := by omega
        have hst2 : st ≤ 2 * bridgeT K - 1 := by omega
        have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
        have hfin : h = ⟨st - 1, hlt⟩ := by ext; dsimp [st]
        rw [hfin]
        have hV2_succ : ∀ s', valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) st s' =
            bridgeV2 K hK lam hlam (st + 1) s' := fun s' => by unfold bridgeV2; rw [Nat.add_sub_cancel]
        change qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) ⟨st - 1, hlt⟩ s a ≤
            bridgeV2 K hK lam hlam st s
        have hother_eq : ∀ s0 ∈ ({.init, .ka, .kb, .stuck, .dummy} : Finset (BridgeState K)),
            qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) ⟨st - 1, hlt⟩ s0 a ≤
            bridgeV2 K hK lam hlam st s0 := by
          intro s0 hs0
          have hPind : ∀ a' s', (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ s0 a' s' =
              (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ s0 0 s' := by
            intro a' s'; rw [bridgeTrans_P,
              bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega),
              bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega)]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs0
            rcases hs0 with rfl | rfl | rfl | rfl | rfl <;> rfl
          have hind := qValAt_indep (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K)
            ⟨st - 1, hlt⟩ s0 (fun _ => rfl) hPind
          exact le_of_eq (hind.1 a |>.trans hind.2.symm)
        cases s with
        | init => exact hother_eq .init (by simp)
        | ka => exact hother_eq .ka (by simp)
        | kb => exact hother_eq .kb (by simp)
        | stuck => exact hother_eq .stuck (by simp)
        | dummy => exact hother_eq .dummy (by simp)
        | top =>
          rw [qVal_p1_top hK hlam (bridgeRew2 K lam hlam) hrw_t (bridgePi2 K) st hst1 hst2 a,
              bridgeV2_p1_top hK hlam hst1 hst2]
          simp_rw [hV2_succ]
          by_cases hact : st ≤ bridgeT K + bridgeHact K
          · rw [if_pos hact, if_pos (Or.inl hact)]
            by_cases hc : st % 2 = 1 ∧ a = 1
            · rw [if_pos hc]
              have hT_eq : bridgeT K = bridgeHact K + (2 * K + 4) := rfl
              have hw1 := (bridgeV2_phase1_spec hK hlam (st + 1) (by omega) (by omega)).2.2.1 ⟨0, by omega⟩
              unfold bridgeV2WalkTarget at hw1
              have hwc : walkCoord (K := K) ⟨0, by omega⟩ = 1 := rfl
              rw [hwc, if_pos (by omega)] at hw1
              rw [hw1, show st + 1 + 1 = st + 2 by omega]
              have hanti := bridgeV2_top_strictAnti hK hlam (by omega : bridgeT K + 1 ≤ st + 1)
                (by omega : st + 1 < st + 2) (by omega)
              nlinarith only [hanti, hrp]
            · rw [if_neg hc]
          · rw [if_neg hact]
            by_cases hp : st % 2 = 1
            · rw [if_pos hp, if_neg (by omega)]; linarith
            · rw [if_neg hp, if_pos (Or.inr (by omega))]
        | bot =>
          by_cases hact : st ≤ bridgeT K + bridgeHact K
          · by_cases hp : st % 2 = 0
            · have hpb := bridgePi2_prob_p1_bot hK hst1 hst2 hlt
              rw [if_pos ⟨hact, hp⟩] at hpb
              have hVb : bridgeV2 K hK lam hlam st .bot =
                  qValAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K) ⟨st - 1, hlt⟩ .bot 1 :=
                valAt_detAct hpb
              rw [hVb, qVal_p1_bot hK hlam (bridgeRew2 K lam hlam) hrw_b (bridgePi2 K) st hst1 hst2 a,
                  qVal_p1_bot hK hlam (bridgeRew2 K lam hlam) hrw_b (bridgePi2 K) st hst1 hst2 1]
              simp only [hact, hp, true_and, ↓reduceIte]
              by_cases ha1 : a = 1
              · rw [if_pos ha1]
              · rw [if_neg ha1, hV2_succ, hV2_succ]
                have hT_eq : bridgeT K = bridgeHact K + (2 * K + 4) := rfl
                have hw1 := (bridgeV2_phase1_spec hK hlam (st + 1) (by omega) (by omega)).2.2.1 ⟨0, by omega⟩
                unfold bridgeV2WalkTarget at hw1
                have hwc : walkCoord (K := K) ⟨0, by omega⟩ = 1 := rfl
                rw [hwc, if_neg (by omega), if_pos (by omega)] at hw1
                have htop_ge := ((bridgeV2_phase1_spec hK hlam (st + 1 + (2 * K - 1 + 1)) (by omega) (by omega)).1 (by omega)).1
                have hbot_ub := bridge_val_bot_upper_M2 hK hlam (bridgePi2 K) (st + 1) (by omega) (by omega)
                rw [show st + 1 - 1 = st by omega, hV2_succ] at hbot_ub
                rw [hw1]
                have hlt_w : bridgeV2 K hK lam hlam (st + 1) .bot <
                    bridgeV2 K hK lam hlam (st + 1 + (2 * K - 1 + 1)) .top :=
                  by linarith only [hbot_ub, hnt, htop_ge, hgp]
                nlinarith only [hlt_w, hrb_p]
            · have hPind : ∀ a' s', (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ .bot a' s' =
                  (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ .bot 0 s' := by
                intro a' s'; rw [bridgeTrans_P,
                  bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega),
                  bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega)]
                rw [show (⟨st - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = st by dsimp; omega]
                unfold bridgeP_phase1; dsimp only
                simp only [hact, hp, false_and, ↓reduceIte]
              have hind := qValAt_indep (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K)
                ⟨st - 1, hlt⟩ .bot (fun _ => rfl) hPind
              exact le_of_eq (hind.1 a |>.trans hind.2.symm)
          · have hPind : ∀ a' s', (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ .bot a' s' =
                (bridgeTrans K hK lam hlam).P ⟨st - 1, hlt⟩ .bot 0 s' := by
              intro a' s'; rw [bridgeTrans_P,
                bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega),
                bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega)]
              rw [show (⟨st - 1, hlt⟩ : Fin (bridgeH K)).val + 1 = st by dsimp; omega]
              unfold bridgeP_phase1; dsimp only; simp only [hact, ↓reduceIte]
            have hind := qValAt_indep (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K)
              ⟨st - 1, hlt⟩ .bot (fun _ => rfl) hPind
            exact le_of_eq (hind.1 a |>.trans hind.2.symm)
        | walk k => exact lemma2_3_opt_pi2_walk hK hlam hst1 hst2 hlt k a
      · have hPind : ∀ a' s', (bridgeTrans K hK lam hlam).P h s a' s' =
            (bridgeTrans K hK lam hlam).P h s 0 s' := by
          intro a' s'; rw [bridgeTrans_P]
          by_cases h2T : h.val + 1 = 2 * bridgeT K
          · rw [bridgeP_stage2T hK lam h h2T, bridgeP_stage2T hK lam h h2T]
          · rw [bridgeP_phase2 hK lam h (by omega), bridgeP_phase2 hK lam h (by omega)]
        have hind := qValAt_indep _ (bridgeRew2 K lam hlam).r (bridgePi2 K) h s hrew_indep hPind
        rw [hind.1 a, hind.2]

-- Lemma 2.3 (Part C): Combined Optimal Value Lower Bound
lemma lemma2_3_val_lower {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    min (J .init (bridgeModel1 K hK lam hlam) (bridgePi1 K).toHist)
        (J .init (bridgeModel2 K hK lam hlam) (bridgePi2 K).toHist) ≥
      ((bridgeT K : ℝ) - 1) * (1 + (1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam)) := by
  have hTge : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast bridgeT_ge K hK
  have hrt_pos := bridgeRtop_pos hK hlam
  have hexp := one_sub_exp_neg_one_gt_0632
  have hlam_pos : (0 : ℝ) < lam := by linarith
  have hJ1 : J .init (bridgeModel1 K hK lam hlam) (bridgePi1 K).toHist =
      bridgeV1 K hK lam hlam 2 .top := by
    rw [J_markov_eq_valAt_zero (bridgeH_pos K)]
    have hprob : (bridgePi1 K).prob ⟨0, bridgeH_pos K⟩ .init = detAct 0 := by
      change bridgePi1Prob K ⟨0, bridgeH_pos K⟩ .init = detAct 0
      unfold bridgePi1Prob; dsimp only; rw [if_pos rfl]
    change valAt (bridgeTrans K hK lam hlam) (bridgeRew1 K lam hlam).r (bridgePi1 K)
        (⟨0, bridgeH_pos K⟩ : Fin (bridgeH K)).val .init = _
    rw [valAt_detAct hprob]
    unfold qValAt
    rw [if_pos (by dsimp; unfold bridgeH; have := bridgeT_ge K hK; omega), bridgeTrans_P]
    have hr0 : (bridgeRew1 K lam hlam).r ⟨0, bridgeH_pos K⟩ .init 0 = 0 := by
      unfold bridgeRew1; dsimp only; rw [if_pos (Or.inl rfl)]
    rw [hr0, zero_add]
    simp only [bridgeP_stage1 hK lam ⟨0, bridgeH_pos K⟩ rfl, ↓reduceIte]
    rw [sum_dirac_mul_right]; rfl
  have hJ2 : J .init (bridgeModel2 K hK lam hlam) (bridgePi2 K).toHist =
      bridgeV2 K hK lam hlam 2 .bot := by
    rw [J_markov_eq_valAt_zero (bridgeH_pos K)]
    have hprob : (bridgePi2 K).prob ⟨0, bridgeH_pos K⟩ .init = detAct 1 := by
      change bridgePi2Prob K ⟨0, bridgeH_pos K⟩ .init = detAct 1
      unfold bridgePi2Prob; dsimp only; rw [if_pos rfl]
    change valAt (bridgeTrans K hK lam hlam) (bridgeRew2 K lam hlam).r (bridgePi2 K)
        (⟨0, bridgeH_pos K⟩ : Fin (bridgeH K)).val .init = _
    rw [valAt_detAct hprob]
    unfold qValAt
    rw [if_pos (by dsimp; unfold bridgeH; have := bridgeT_ge K hK; omega), bridgeTrans_P]
    have hr0 : (bridgeRew2 K lam hlam).r ⟨0, bridgeH_pos K⟩ .init 1 = 0 := by
      unfold bridgeRew2; dsimp only; rw [if_pos (Or.inl rfl)]
    rw [hr0, zero_add]
    simp only [bridgeP_stage1 hK lam ⟨0, bridgeH_pos K⟩ rfl,
      if_neg (by decide : (1 : Fin 3) ≠ 0), ↓reduceIte]
    rw [sum_dirac_mul_right]; rfl
  rw [hJ1, hJ2]
  apply le_min
  · have h1 := (bridgeV1_stage2_bounds hK hlam).1
    have hdiv_pos : 0 < (1 - Real.exp (-1)) / lam := div_pos (by linarith only [hexp]) hlam_pos
    have hT1_pos : (0 : ℝ) < (bridgeT K : ℝ) - 1 := by linarith only [hTge]
    have hprod_pos : 0 < ((bridgeT K : ℝ) - 1) * bridgeRtop K lam * ((1 - Real.exp (-1)) / lam) :=
      mul_pos (mul_pos hT1_pos hrt_pos) hdiv_pos
    have hdiff : ((bridgeT K : ℝ) - 1) * (1 + (1 - Real.exp (-1)) / lam) -
        ((bridgeT K : ℝ) - 1) * (1 + (1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam)) =
        ((bridgeT K : ℝ) - 1) * bridgeRtop K lam * ((1 - Real.exp (-1)) / lam) := by ring
    linarith only [h1, hdiff, hprod_pos]
  · exact (bridgeV2_stage2_bounds hK hlam).1

-- Lemma 2.5 (Part 2): Minimax Separation over ALL HistPolicy
lemma lemma2_5_minimax_sep {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : HistPolicy (bridgeH K) (BridgeState K) (Fin 3)) :
    (J .init (bridgeModel1 K hK lam hlam) (bridgePi1 K).toHist -
       J .init (bridgeModel1 K hK lam hlam) π) +
    (J .init (bridgeModel2 K hK lam hlam) (bridgePi2 K).toHist -
       J .init (bridgeModel2 K hK lam hlam) π) ≥
      2 * ((bridgeH K : ℝ) / (6 * lam)) := by
  have hTge : (44 : ℝ) ≤ bridgeT K := by exact_mod_cast bridgeT_ge K hK
  have hrt : bridgeRtop K lam ≤ 1 / 28 := bridgeRtop_le_28 hK hlam
  have hexp := one_sub_exp_neg_one_gt_0632
  have hlam_pos : (0 : ℝ) < lam := by linarith
  have hval := lemma2_3_val_lower hK hlam
  have hJ1 : ((bridgeT K : ℝ) - 1) * (1 + (1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam)) ≤
      J .init (bridgeModel1 K hK lam hlam) (bridgePi1 K).toHist := le_trans hval (min_le_left _ _)
  have hJ2 : ((bridgeT K : ℝ) - 1) * (1 + (1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam)) ≤
      J .init (bridgeModel2 K hK lam hlam) (bridgePi2 K).toHist := le_trans hval (min_le_right _ _)
  have hsum_pi : J .init (bridgeModel1 K hK lam hlam) π + J .init (bridgeModel2 K hK lam hlam) π ≤
      2 * ((bridgeT K : ℝ) - 1) + 2 * (bridgeT K : ℝ) * bridgeGamma K lam := by
    unfold J
    rw [← Finset.sum_add_distrib]
    calc ∑ τ, (trajProb .init (bridgeTrans K hK lam hlam) π τ * totalReward (bridgeRew1 K lam hlam) τ +
            trajProb .init (bridgeTrans K hK lam hlam) π τ * totalReward (bridgeRew2 K lam hlam) τ)
        = ∑ τ, trajProb .init (bridgeTrans K hK lam hlam) π τ *
            (totalReward (bridgeRew1 K lam hlam) τ + totalReward (bridgeRew2 K lam hlam) τ) := by
          apply Finset.sum_congr rfl; intro τ _; ring
      _ ≤ ∑ τ, trajProb .init (bridgeTrans K hK lam hlam) π τ *
            (2 * ((bridgeT K : ℝ) - 1) + 2 * (bridgeT K : ℝ) * bridgeGamma K lam) :=
          Finset.sum_le_sum (fun τ _ => mul_le_mul_of_nonneg_left
            (lemma2_5_pointwise_sum hK hlam τ) (trajProb_nonneg _ _ _ _))
      _ = 2 * ((bridgeT K : ℝ) - 1) + 2 * (bridgeT K : ℝ) * bridgeGamma K lam := by
          rw [← Finset.sum_mul, sum_trajProb_eq_one, one_mul]
  have hH_eq : (bridgeH K : ℝ) = 3 * (bridgeT K : ℝ) := by unfold bridgeH; push_cast; ring
  have hTg : (bridgeT K : ℝ) * bridgeGamma K lam = 1 / (300 * lam) := bridgeT_mul_gamma hlam
  have hdelta : (bridgeH K : ℝ) / (6 * lam) ≤
      ((bridgeT K : ℝ) - 1) * ((1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam)) -
        (bridgeT K : ℝ) * bridgeGamma K lam := by
    rw [hH_eq, hTg]
    have hlhs : 3 * (bridgeT K : ℝ) / (6 * lam) = (bridgeT K : ℝ) / (2 * lam) := by field_simp; ring
    have hrhs_rew : ((bridgeT K : ℝ) - 1) * ((1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam)) -
        1 / (300 * lam) =
        (300 * (((bridgeT K : ℝ) - 1) * ((1 - bridgeRtop K lam) * (1 - Real.exp (-1)))) - 1) / (300 * lam) := by
      field_simp
    have hlhs_rew : (bridgeT K : ℝ) / (2 * lam) = (150 * (bridgeT K : ℝ)) / (300 * lam) := by
      field_simp; ring
    rw [hlhs, hlhs_rew, hrhs_rew]
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr
    have hcoef : (27 / 28 : ℝ) * (632 / 1000) < (1 - bridgeRtop K lam) * (1 - Real.exp (-1)) := by
      nlinarith only [hrt, hexp]
    nlinarith only [hTge, hcoef]
  have hmul : ((bridgeT K : ℝ) - 1) * (1 + (1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam)) =
      ((bridgeT K : ℝ) - 1) + ((bridgeT K : ℝ) - 1) * ((1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam)) := by
    ring
  linarith only [hJ1, hJ2, hsum_pi, hdelta, hmul]

end
end FrontierRL.EpisodeTotal139

-- ============================================================================
-- Stage2d_BridgeCov.lean
-- ============================================================================

namespace FrontierRL.EpisodeTotal139

noncomputable section

-- Section 2.4: Exact State-Action Coverage Bound (Lemma 2.4)

lemma bridgeR_lt_Rtop {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    bridgeR K lam < bridgeRtop K lam := by
  unfold bridgeRtop
  have hr := bridgeR_pos hK hlam
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hden : 0 < 1 - (K : ℝ) * bridgeR K lam := by linarith only [bridge_one_sub_KR_ge hK hlam]
  rw [lt_div_iff₀ hden]
  have hmul : 0 < (K : ℝ) * bridgeR K lam * bridgeR K lam := by positivity
  have hdiff : bridgeR K lam - bridgeR K lam * (1 - (K : ℝ) * bridgeR K lam) =
      (K : ℝ) * bridgeR K lam * bridgeR K lam := by ring
  linarith only [hmul, hdiff]

lemma dirac_eq_zero {α : Type*} [DecidableEq α] {t s : α} (h : t ≠ s) : dirac t s = 0 :=
  if_neg (Ne.symm h)

lemma dirac_self {α : Type*} [DecidableEq α] (t : α) : dirac t t = 1 :=
  if_pos rfl

def bridgeOcc {K : ℕ} (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (st : ℕ) (s : BridgeState K) : ℝ :=
  if h : st - 1 < bridgeH K then
    occState .init (bridgeTrans K hK lam hlam) π.toHist ⟨st - 1, h⟩ s
  else 0

lemma bridgeOcc_eq {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    {st : ℕ} (h2 : st ≤ bridgeH K) (s : BridgeState K) :
    bridgeOcc hK lam hlam π st s =
      occState .init (bridgeTrans K hK lam hlam) π.toHist
        ⟨st - 1, by have := bridgeH_pos K; omega⟩ s := by
  unfold bridgeOcc
  rw [dif_pos (by have := bridgeH_pos K; omega)]

lemma bridgeOcc_nonneg {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (st : ℕ) (s : BridgeState K) :
    0 ≤ bridgeOcc hK lam hlam π st s := by
  unfold bridgeOcc
  split_ifs
  · exact occState_nonneg _ _ _ _ _
  · exact le_refl 0

lemma bridgeOcc_le_one {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (st : ℕ) (s : BridgeState K) :
    bridgeOcc hK lam hlam π st s ≤ 1 := by
  unfold bridgeOcc
  split_ifs
  · exact occState_le_one _ _ _ _ _
  · norm_num

lemma bridgeOcc_stage1 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3)) (s : BridgeState K) :
    bridgeOcc hK lam hlam π 1 s = if s = .init then 1 else 0 := by
  have h10 : 1 - 1 < bridgeH K := by have := bridgeH_pos K; omega
  unfold bridgeOcc
  rw [dif_pos h10]
  have h0 : (⟨1 - 1, h10⟩ : Fin (bridgeH K)) = ⟨0, bridgeH_pos K⟩ := Fin.ext (by simp)
  rw [h0, occState_zero (bridgeH_pos K)]

lemma bridgeOcc_succ {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    {st : ℕ} (h1 : 1 ≤ st) (h2 : st < bridgeH K) (s' : BridgeState K) :
    bridgeOcc hK lam hlam π (st + 1) s' =
      ∑ s : BridgeState K, bridgeOcc hK lam hlam π st s *
        ∑ a : Fin 3, π.prob ⟨st - 1, by omega⟩ s a *
          bridgeP K hK lam ⟨st - 1, by omega⟩ s a s' := by
  have hlt1 : st - 1 < bridgeH K := by omega
  have hlt2 : st + 1 - 1 < bridgeH K := by omega
  have hstep : (⟨st - 1, hlt1⟩ : Fin (bridgeH K)).val + 1 < bridgeH K := by dsimp; omega
  have hfin : (⟨st + 1 - 1, hlt2⟩ : Fin (bridgeH K)) =
      ⟨(⟨st - 1, hlt1⟩ : Fin (bridgeH K)).val + 1, hstep⟩ := Fin.ext (by dsimp; omega)
  unfold bridgeOcc
  rw [dif_pos hlt2, hfin, occState_succ_markov .init (bridgeTrans K hK lam hlam) π ⟨st - 1, hlt1⟩ hstep s']
  apply Finset.sum_congr rfl
  intro s _
  rw [dif_pos hlt1, bridgeTrans_P]

-- Helper: action-independent step sum and binary walk step sum
lemma sum_prob_mul_const {K : ℕ} (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (h : Fin (bridgeH K)) (s : BridgeState K) (c : ℝ) :
    ∑ a : Fin 3, π.prob h s a * c = c := by
  rw [← Finset.sum_mul, π.sum_one, one_mul]

lemma sum_prob_mul_ite_eq1 {K : ℕ} (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (h : Fin (bridgeH K)) (s : BridgeState K) (c1 c0 : ℝ) :
    ∑ a : Fin 3, π.prob h s a * (if a = 1 then c1 else c0) =
      π.prob h s 1 * c1 + (1 - π.prob h s 1) * c0 := by
  have hsum := π.sum_one h s
  rw [fin3_sum] at hsum ⊢
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h01, h21, ↓reduceIte]
  have h02 : π.prob h s 0 + π.prob h s 2 = 1 - π.prob h s 1 := by linarith only [hsum]
  calc π.prob h s 0 * c0 + π.prob h s 1 * c1 + π.prob h s 2 * c0
      = π.prob h s 1 * c1 + (π.prob h s 0 + π.prob h s 2) * c0 := by ring
    _ = π.prob h s 1 * c1 + (1 - π.prob h s 1) * c0 := by rw [h02]

-- Distance potentials for exact highway disjointness

def distFromTop (K : ℕ) (st : ℕ) : BridgeState K → ℕ
  | .top => 0
  | .walk k => if (st + walkCoord k) % 2 = 1 then walkCoord k else 2 * K + 1 - walkCoord k
  | .ka => K
  | .kb => K + 1
  | .bot => 2 * K + 1
  | .init => 2 * K + 2
  | .stuck => 2 * K + 2
  | .dummy => 2 * K + 2

def distFromBot (K : ℕ) (st : ℕ) : BridgeState K → ℕ
  | .bot => 0
  | .walk k => if (st + walkCoord k) % 2 = 0 then walkCoord k else 2 * K + 1 - walkCoord k
  | .ka => K
  | .kb => K + 1
  | .top => 2 * K + 1
  | .init => 2 * K + 2
  | .stuck => 2 * K + 2
  | .dummy => 2 * K + 2

lemma dirac_pos_eq {α : Type*} [DecidableEq α] {t s : α} (h : 0 < dirac t s) : s = t := by
  unfold dirac at h
  by_cases heq : s = t
  · exact heq
  · rw [if_neg heq] at h; exact absurd h (lt_irrefl 0)

lemma distFromTop_step {K : ℕ} (hK : 4 ≤ K) {lam : ℝ}
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (s : BridgeState K) (a : Fin 3) (s' : BridgeState K)
    (hpos : 0 < bridgeP K hK lam ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ s a s') :
    distFromTop K (st + 1) s' ≤ distFromTop K st s + 1 := by
  have hTge := bridgeT_ge K hK
  have hst_eq : (⟨st - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)).val + 1 = st := by dsimp; omega
  rw [bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega), hst_eq] at hpos
  unfold bridgeP_phase1 at hpos
  cases s with
  | init => dsimp only at hpos; rw [dirac_pos_eq hpos]; simp [distFromTop]
  | stuck => dsimp only at hpos; rw [dirac_pos_eq hpos]; simp [distFromTop]
  | dummy => dsimp only at hpos; rw [dirac_pos_eq hpos]; simp [distFromTop]
  | ka => dsimp only at hpos; rw [dirac_pos_eq hpos]; simp [distFromTop]
  | kb =>
    dsimp only at hpos
    rw [dirac_pos_eq hpos]; unfold distFromTop walkCoord; dsimp only; split_ifs <;> omega
  | bot =>
    unfold distFromTop
    cases s' with
    | walk k => dsimp only; have := k.isLt; unfold walkCoord; split_ifs <;> omega
    | _ => dsimp only; omega
  | top =>
    dsimp only at hpos
    have hcases : s' = .top ∨ (st % 2 = 1 ∧ s' = .walk ⟨0, by omega⟩) := by
      by_cases hact : st ≤ bridgeT K + bridgeHact K
      · rw [if_pos hact] at hpos
        by_cases hpa : st % 2 = 1 ∧ a = 1
        · rw [if_pos hpa] at hpos
          by_cases h1' : s' = .walk ⟨0, by omega⟩
          · exact Or.inr ⟨hpa.1, h1'⟩
          · by_cases h2' : s' = .top
            · exact Or.inl h2'
            · simp [h1', h2'] at hpos
        · rw [if_neg hpa] at hpos; exact Or.inl (dirac_pos_eq hpos)
      · rw [if_neg hact] at hpos
        by_cases hp : st % 2 = 1
        · rw [if_pos hp] at hpos
          by_cases h1' : s' = .walk ⟨0, by omega⟩
          · exact Or.inr ⟨hp, h1'⟩
          · by_cases h2' : s' = .top
            · exact Or.inl h2'
            · simp [h1', h2'] at hpos
        · rw [if_neg hp] at hpos; exact Or.inl (dirac_pos_eq hpos)
    rcases hcases with rfl | ⟨hodd, rfl⟩
    · simp [distFromTop]
    · unfold distFromTop walkCoord; dsimp only; rw [if_pos (by omega)]
  | walk k =>
    dsimp only at hpos
    have hk := k.isLt
    by_cases ha1 : a = 1
    · rw [if_pos ha1] at hpos
      rw [dirac_pos_eq hpos]; unfold walkRight
      by_cases hkr : k.val + 1 < K - 1
      · rw [dif_pos hkr]; unfold distFromTop walkCoord; dsimp only; split_ifs <;> omega
      · rw [dif_neg hkr]; unfold distFromTop walkCoord; dsimp only; split_ifs <;> omega
    · rw [if_neg ha1] at hpos
      rw [dirac_pos_eq hpos]; unfold walkLeft
      by_cases hk0 : k.val = 0
      · rw [dif_pos hk0]
        by_cases heven : (st + 1) % 2 = 1
        · rw [if_pos heven]; simp [distFromTop]
        · rw [if_neg heven]; unfold distFromTop walkCoord; dsimp only
          rw [if_neg (by omega)]; omega
      · rw [dif_neg hk0]; unfold distFromTop walkCoord; dsimp only; split_ifs <;> omega

lemma distFromBot_step {K : ℕ} (hK : 4 ≤ K) {lam : ℝ}
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (s : BridgeState K) (a : Fin 3) (s' : BridgeState K)
    (hpos : 0 < bridgeP K hK lam ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ s a s') :
    distFromBot K (st + 1) s' ≤ distFromBot K st s + 1 := by
  have hTge := bridgeT_ge K hK
  have hst_eq : (⟨st - 1, by unfold bridgeH; omega⟩ : Fin (bridgeH K)).val + 1 = st := by dsimp; omega
  rw [bridgeP_phase1_eq hK lam _ (by dsimp; omega) (by dsimp; omega), hst_eq] at hpos
  unfold bridgeP_phase1 at hpos
  cases s with
  | init => dsimp only at hpos; rw [dirac_pos_eq hpos]; simp [distFromBot]
  | stuck => dsimp only at hpos; rw [dirac_pos_eq hpos]; simp [distFromBot]
  | dummy => dsimp only at hpos; rw [dirac_pos_eq hpos]; simp [distFromBot]
  | ka => dsimp only at hpos; rw [dirac_pos_eq hpos]; simp [distFromBot]
  | kb =>
    dsimp only at hpos
    rw [dirac_pos_eq hpos]; unfold distFromBot walkCoord; dsimp only; split_ifs <;> omega
  | top =>
    unfold distFromBot
    cases s' with
    | walk k => dsimp only; have := k.isLt; unfold walkCoord; split_ifs <;> omega
    | _ => dsimp only; omega
  | bot =>
    dsimp only at hpos
    have hcases : s' = .bot ∨ (st % 2 = 0 ∧ s' = .walk ⟨0, by omega⟩) := by
      by_cases hact : st ≤ bridgeT K + bridgeHact K
      · rw [if_pos hact] at hpos
        by_cases hpa : st % 2 = 0 ∧ a = 1
        · rw [if_pos hpa] at hpos
          by_cases h1' : s' = .walk ⟨0, by omega⟩
          · exact Or.inr ⟨hpa.1, h1'⟩
          · by_cases h2' : s' = .bot
            · exact Or.inl h2'
            · simp [h1', h2'] at hpos
        · rw [if_neg hpa] at hpos; exact Or.inl (dirac_pos_eq hpos)
      · rw [if_neg hact] at hpos
        by_cases hp : st % 2 = 0
        · rw [if_pos hp] at hpos
          by_cases h1' : s' = .walk ⟨0, by omega⟩
          · exact Or.inr ⟨hp, h1'⟩
          · by_cases h2' : s' = .bot
            · exact Or.inl h2'
            · simp [h1', h2'] at hpos
        · rw [if_neg hp] at hpos; exact Or.inl (dirac_pos_eq hpos)
    rcases hcases with rfl | ⟨heven, rfl⟩
    · simp [distFromBot]
    · unfold distFromBot walkCoord; dsimp only; rw [if_pos (by omega)]
  | walk k =>
    dsimp only at hpos
    have hk := k.isLt
    by_cases ha1 : a = 1
    · rw [if_pos ha1] at hpos
      rw [dirac_pos_eq hpos]; unfold walkRight
      by_cases hkr : k.val + 1 < K - 1
      · rw [dif_pos hkr]; unfold distFromBot walkCoord; dsimp only; split_ifs <;> omega
      · rw [dif_neg hkr]; unfold distFromBot walkCoord; dsimp only; split_ifs <;> omega
    · rw [if_neg ha1] at hpos
      rw [dirac_pos_eq hpos]; unfold walkLeft
      by_cases hk0 : k.val = 0
      · rw [dif_pos hk0]
        by_cases heven : (st + 1) % 2 = 1
        · rw [if_pos heven]; unfold distFromBot walkCoord; dsimp only
          rw [if_neg (by omega)]; omega
        · rw [if_neg heven]; simp [distFromBot]
      · rw [dif_neg hk0]; unfold distFromBot walkCoord; dsimp only; split_ifs <;> omega

lemma trajProb_pos_step_trans {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {s₀ : S} {P : TransKernel H S A} {π : HistPolicy H S A} {τ : Traj H S A}
    (hpos : 0 < trajProb s₀ P π τ) {t : ℕ} (ht : t + 1 < H) :
    0 < P.P ⟨t, by omega⟩ (τ ⟨t, by omega⟩).1 (τ ⟨t, by omega⟩).2 (τ ⟨t + 1, ht⟩).1 := by
  by_contra hle
  push_neg at hle
  have hzero : P.P ⟨t, by omega⟩ (τ ⟨t, by omega⟩).1 (τ ⟨t, by omega⟩).2 (τ ⟨t + 1, ht⟩).1 = 0 :=
    le_antisymm hle (P.nonneg _ _ _ _)
  rw [trajProb_eq_prod] at hpos
  have hprod0 : (∏ h : Fin (H - 1), P.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1
      (τ ⟨h.val, by omega⟩).2 (τ ⟨h.val + 1, by omega⟩).1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨t, by omega⟩ : Fin (H - 1))) hzero
  rw [hprod0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

lemma bridge_occ_top_bot_disjoint {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    {st1 st2 : ℕ} (h1 : bridgeT K + 1 ≤ st1) (h12 : st1 ≤ st2)
    (h2 : st2 ≤ 2 * bridgeT K) (hdiff : st2 - st1 < 2 * K + 1) :
    bridgeOcc hK lam hlam π st1 .top + bridgeOcc hK lam hlam π st2 .bot ≤ 1 := by
  have hTge := bridgeT_ge K hK
  have hH : bridgeH K = 3 * bridgeT K := rfl
  have hst1_le : st1 ≤ bridgeH K := by omega
  have hst2_le : st2 ≤ bridgeH K := by omega
  rw [bridgeOcc_eq hK hlam π hst1_le, bridgeOcc_eq hK hlam π hst2_le]
  unfold occState
  rw [← Finset.sum_add_distrib, ← sum_trajProb_eq_one .init (bridgeTrans K hK lam hlam) π.toHist]
  apply Finset.sum_le_sum
  intro τ _
  by_cases hpos : 0 < trajProb .init (bridgeTrans K hK lam hlam) π.toHist τ
  · have hdist : ∀ (d : ℕ) (hd : st1 + d ≤ st2),
        distFromTop K (st1 + d) (τ ⟨st1 + d - 1, by omega⟩).1 ≤
          distFromTop K st1 (τ ⟨st1 - 1, by omega⟩).1 + d := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hstep_pos : 0 < bridgeP K hK lam ⟨st1 + m - 1, by omega⟩
            (τ ⟨st1 + m - 1, by omega⟩).1 (τ ⟨st1 + m - 1, by omega⟩).2 (τ ⟨st1 + m, by omega⟩).1 := by
          have hp := trajProb_pos_step_trans hpos (t := st1 + m - 1) (by omega)
          rw [bridgeTrans_P] at hp
          have hfin_m : (⟨st1 + m - 1 + 1, by omega⟩ : Fin (bridgeH K)) = ⟨st1 + m, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin_m] at hp
          exact hp
        have hstep := distFromTop_step hK (lam := lam) (st := st1 + m) (by omega) (by omega)
          (τ ⟨st1 + m - 1, by omega⟩).1 (τ ⟨st1 + m - 1, by omega⟩).2 (τ ⟨st1 + m, by omega⟩).1 hstep_pos
        have hprev := ih (by omega)
        have hfin_eq : (⟨st1 + (m + 1) - 1, by omega⟩ : Fin (bridgeH K)) = ⟨st1 + m, by omega⟩ :=
          Fin.ext (by simp)
        rw [hfin_eq]
        have hadd : st1 + (m + 1) = st1 + m + 1 := by omega
        rw [hadd]
        omega
    have hbot_not : ¬ ((τ ⟨st1 - 1, by omega⟩).1 = .top ∧ (τ ⟨st2 - 1, by omega⟩).1 = .bot) := by
      rintro ⟨htop, hbot⟩
      have hd := hdist (st2 - st1) (by omega)
      have hfin1 : (⟨st1 + (st2 - st1) - 1, by omega⟩ : Fin (bridgeH K)) = ⟨st2 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin1, htop, hbot] at hd
      simp only [distFromTop] at hd
      omega
    by_cases ht : (τ ⟨st1 - 1, by omega⟩).1 = .top
    · have hb : (τ ⟨st2 - 1, by omega⟩).1 ≠ .bot := fun h => hbot_not ⟨ht, h⟩
      simp [ht, hb]
    · by_cases hb : (τ ⟨st2 - 1, by omega⟩).1 = .bot
      · simp [ht, hb]
      · simp [ht, hb, trajProb_nonneg]
  · have hz : trajProb .init (bridgeTrans K hK lam hlam) π.toHist τ = 0 :=
      le_antisymm (not_lt.mp hpos) (trajProb_nonneg _ _ _ _)
    simp [hz]

lemma bridge_occ_bot_top_disjoint {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    {st1 st2 : ℕ} (h1 : bridgeT K + 1 ≤ st1) (h12 : st1 ≤ st2)
    (h2 : st2 ≤ 2 * bridgeT K) (hdiff : st2 - st1 < 2 * K + 1) :
    bridgeOcc hK lam hlam π st1 .bot + bridgeOcc hK lam hlam π st2 .top ≤ 1 := by
  have hTge := bridgeT_ge K hK
  have hH : bridgeH K = 3 * bridgeT K := rfl
  have hst1_le : st1 ≤ bridgeH K := by omega
  have hst2_le : st2 ≤ bridgeH K := by omega
  rw [bridgeOcc_eq hK hlam π hst1_le, bridgeOcc_eq hK hlam π hst2_le]
  unfold occState
  rw [← Finset.sum_add_distrib, ← sum_trajProb_eq_one .init (bridgeTrans K hK lam hlam) π.toHist]
  apply Finset.sum_le_sum
  intro τ _
  by_cases hpos : 0 < trajProb .init (bridgeTrans K hK lam hlam) π.toHist τ
  · have hdist : ∀ (d : ℕ) (hd : st1 + d ≤ st2),
        distFromBot K (st1 + d) (τ ⟨st1 + d - 1, by omega⟩).1 ≤
          distFromBot K st1 (τ ⟨st1 - 1, by omega⟩).1 + d := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hstep_pos : 0 < bridgeP K hK lam ⟨st1 + m - 1, by omega⟩
            (τ ⟨st1 + m - 1, by omega⟩).1 (τ ⟨st1 + m - 1, by omega⟩).2 (τ ⟨st1 + m, by omega⟩).1 := by
          have hp := trajProb_pos_step_trans hpos (t := st1 + m - 1) (by omega)
          rw [bridgeTrans_P] at hp
          have hfin_m : (⟨st1 + m - 1 + 1, by omega⟩ : Fin (bridgeH K)) = ⟨st1 + m, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin_m] at hp
          exact hp
        have hstep := distFromBot_step hK (lam := lam) (st := st1 + m) (by omega) (by omega)
          (τ ⟨st1 + m - 1, by omega⟩).1 (τ ⟨st1 + m - 1, by omega⟩).2 (τ ⟨st1 + m, by omega⟩).1 hstep_pos
        have hprev := ih (by omega)
        have hfin_eq : (⟨st1 + (m + 1) - 1, by omega⟩ : Fin (bridgeH K)) = ⟨st1 + m, by omega⟩ :=
          Fin.ext (by simp)
        rw [hfin_eq]
        have hadd : st1 + (m + 1) = st1 + m + 1 := by omega
        rw [hadd]
        omega
    have htop_not : ¬ ((τ ⟨st1 - 1, by omega⟩).1 = .bot ∧ (τ ⟨st2 - 1, by omega⟩).1 = .top) := by
      rintro ⟨hbot, htop⟩
      have hd := hdist (st2 - st1) (by omega)
      have hfin1 : (⟨st1 + (st2 - st1) - 1, by omega⟩ : Fin (bridgeH K)) = ⟨st2 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin1, hbot, htop] at hd
      simp only [distFromBot] at hd
      omega
    by_cases hb : (τ ⟨st1 - 1, by omega⟩).1 = .bot
    · have ht : (τ ⟨st2 - 1, by omega⟩).1 ≠ .top := fun h => htop_not ⟨hb, h⟩
      simp [hb, ht]
    · by_cases ht : (τ ⟨st2 - 1, by omega⟩).1 = .top
      · simp [hb, ht]
      · simp [hb, ht, trajProb_nonneg]
  · have hz : trajProb .init (bridgeTrans K hK lam hlam) π.toHist τ = 0 :=
      le_antisymm (not_lt.mp hpos) (trajProb_nonneg _ _ _ _)
    simp [hz]

-- Phase 0 and Stage T + 1 exact occupancies for π₁* and π₂*

lemma bridgeOcc_pi1_phase0 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    ∀ st, 2 ≤ st → st ≤ bridgeT K → ∀ s : BridgeState K,
      bridgeOcc hK lam hlam (bridgePi1 K) st s = if s = .top then 1 else 0 := by
  have hTge := bridgeT_ge K hK
  intro st h1 h2
  induction st with
  | zero => omega
  | succ m ih =>
    intro s'
    by_cases hm : m = 1
    · subst hm
      rw [bridgeOcc_succ hK hlam (bridgePi1 K) (le_refl 1) (by unfold bridgeH; omega)]
      simp_rw [bridgeOcc_stage1 hK hlam (bridgePi1 K)]
      rw [bridgeState_sum]
      simp only [↓reduceIte, reduceCtorEq, zero_mul, add_zero, Finset.sum_const_zero, one_mul]
      rw [fin3_sum]
      have hp0 : (bridgePi1 K).prob ⟨0, bridgeH_pos K⟩ .init = detAct 0 := by
        change bridgePi1Prob K ⟨0, bridgeH_pos K⟩ .init = detAct 0
        unfold bridgePi1Prob; dsimp only; rw [if_pos rfl]
      simp_rw [hp0, bridgeP_stage1 hK lam ⟨0, bridgeH_pos K⟩ rfl]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      simp only [detAct, ↓reduceIte, h10, h20, one_mul, zero_mul, add_zero, dirac]
    · rw [bridgeOcc_succ hK hlam (bridgePi1 K) (by omega) (by unfold bridgeH; omega)]
      simp_rw [ih (by omega) (by omega)]
      rw [bridgeState_sum]
      simp only [↓reduceIte, reduceCtorEq, zero_mul, add_zero, zero_add,
        Finset.sum_const_zero, one_mul]
      simp_rw [bridgeP_phase0 hK lam ⟨m - 1, by unfold bridgeH; omega⟩ (by dsimp; omega) (by dsimp; omega)]
      rw [sum_prob_mul_const]
      unfold dirac; rfl

lemma bridgeOcc_pi2_phase0 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    ∀ st, 2 ≤ st → st ≤ bridgeT K → ∀ s : BridgeState K,
      bridgeOcc hK lam hlam (bridgePi2 K) st s = if s = .bot then 1 else 0 := by
  have hTge := bridgeT_ge K hK
  intro st h1 h2
  induction st with
  | zero => omega
  | succ m ih =>
    intro s'
    by_cases hm : m = 1
    · subst hm
      rw [bridgeOcc_succ hK hlam (bridgePi2 K) (le_refl 1) (by unfold bridgeH; omega)]
      simp_rw [bridgeOcc_stage1 hK hlam (bridgePi2 K)]
      rw [bridgeState_sum]
      simp only [↓reduceIte, reduceCtorEq, zero_mul, add_zero, Finset.sum_const_zero, one_mul]
      rw [fin3_sum]
      have hp1 : (bridgePi2 K).prob ⟨0, bridgeH_pos K⟩ .init = detAct 1 := by
        change bridgePi2Prob K ⟨0, bridgeH_pos K⟩ .init = detAct 1
        unfold bridgePi2Prob; dsimp only; rw [if_pos rfl]
      simp_rw [hp1, bridgeP_stage1 hK lam ⟨0, bridgeH_pos K⟩ rfl]
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [detAct, ↓reduceIte, h01, h10, h21, one_mul, zero_mul, add_zero, zero_add, dirac]
    · rw [bridgeOcc_succ hK hlam (bridgePi2 K) (by omega) (by unfold bridgeH; omega)]
      simp_rw [ih (by omega) (by omega)]
      rw [bridgeState_sum]
      simp only [↓reduceIte, reduceCtorEq, zero_mul, add_zero, zero_add,
        Finset.sum_const_zero, one_mul]
      simp_rw [bridgeP_phase0 hK lam ⟨m - 1, by unfold bridgeH; omega⟩ (by dsimp; omega) (by dsimp; omega)]
      rw [sum_prob_mul_const]
      unfold dirac; rfl

lemma bridgeOcc_pi1_stageT1 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) (s' : BridgeState K) :
    bridgeOcc hK lam hlam (bridgePi1 K) (bridgeT K + 1) s' =
      match s' with
      | .top => 1 - (K : ℝ) * bridgeR K lam
      | .walk _ => bridgeR K lam
      | .ka => bridgeR K lam / 2
      | .kb => bridgeR K lam / 2
      | _ => 0 := by
  have hTge := bridgeT_ge K hK
  rw [bridgeOcc_succ hK hlam (bridgePi1 K) (by omega) (by unfold bridgeH; omega)]
  simp_rw [bridgeOcc_pi1_phase0 hK hlam (bridgeT K) (by omega) (le_refl _)]
  rw [bridgeState_sum]
  simp only [↓reduceIte, reduceCtorEq, zero_mul, add_zero, zero_add, Finset.sum_const_zero, one_mul]
  simp_rw [bridgeP_stageT hK lam ⟨bridgeT K - 1, by unfold bridgeH; omega⟩ (by dsimp; omega)]
  cases s' <;> exact sum_prob_mul_const _ _ _ _

lemma bridgeOcc_pi2_stageT1 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) (s' : BridgeState K) :
    bridgeOcc hK lam hlam (bridgePi2 K) (bridgeT K + 1) s' =
      match s' with
      | .bot => 1 - (K : ℝ) * bridgeR K lam
      | .walk _ => bridgeR K lam
      | .ka => bridgeR K lam / 2
      | .kb => bridgeR K lam / 2
      | _ => 0 := by
  have hTge := bridgeT_ge K hK
  rw [bridgeOcc_succ hK hlam (bridgePi2 K) (by omega) (by unfold bridgeH; omega)]
  simp_rw [bridgeOcc_pi2_phase0 hK hlam (bridgeT K) (by omega) (le_refl _)]
  rw [bridgeState_sum]
  simp only [↓reduceIte, reduceCtorEq, zero_mul, add_zero, zero_add, Finset.sum_const_zero, one_mul]
  simp_rw [bridgeP_stageT hK lam ⟨bridgeT K - 1, by unfold bridgeH; omega⟩ (by dsimp; omega)]
  cases s' <;> exact sum_prob_mul_const _ _ _ _

-- General Phase-1 one-step occupancy transitions for ANY MarkovPolicy π

lemma bridgeP_p1_top_walk0 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ}
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1) :
    ∑ a : Fin 3, π.prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ .top a *
      bridgeP K hK lam ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ .top a (.walk ⟨0, by omega⟩) =
      if st ≤ bridgeT K + bridgeHact K then
        if st % 2 = 1 then π.prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ .top 1 * (2 * bridgeRtop K lam) else 0
      else
        if st % 2 = 1 then bridgeRtop K lam else 0 := by
  have hTge := bridgeT_ge K hK
  let h : Fin (bridgeH K) := ⟨st - 1, by unfold bridgeH; omega⟩
  have hst_eq : h.val + 1 = st := by dsimp [h]; omega
  have hh1 : bridgeT K + 1 ≤ h.val + 1 := by omega
  have hh2 : h.val + 1 < 2 * bridgeT K := by omega
  change ∑ a : Fin 3, π.prob h .top a * bridgeP K hK lam h .top a (.walk ⟨0, by omega⟩) = _
  simp only [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq, bridgeP_phase1]
  by_cases hact : st ≤ bridgeT K + bridgeHact K
  · simp only [hact, ↓reduceIte]
    by_cases hp : st % 2 = 1
    · simp only [hp, true_and, ↓reduceIte, reduceCtorEq, add_zero, dirac]
      rw [sum_prob_mul_ite_eq1]; ring
    · simp only [hp, false_and, ↓reduceIte, dirac, reduceCtorEq, mul_zero, Finset.sum_const_zero]
  · simp only [hact, ↓reduceIte]
    by_cases hp : st % 2 = 1
    · simp only [hp, ↓reduceIte, reduceCtorEq, add_zero]
      exact sum_prob_mul_const π h .top (bridgeRtop K lam)
    · simp only [hp, ↓reduceIte, dirac, reduceCtorEq, mul_zero, Finset.sum_const_zero]

lemma bridgeP_p1_bot_walk0 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ}
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1) :
    ∑ a : Fin 3, π.prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ .bot a *
      bridgeP K hK lam ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ .bot a (.walk ⟨0, by omega⟩) =
      if st ≤ bridgeT K + bridgeHact K then
        if st % 2 = 0 then π.prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ .bot 1 * (2 * bridgeRbot K lam) else 0
      else
        if st % 2 = 0 then bridgeRbot K lam else 0 := by
  have hTge := bridgeT_ge K hK
  let h : Fin (bridgeH K) := ⟨st - 1, by unfold bridgeH; omega⟩
  have hst_eq : h.val + 1 = st := by dsimp [h]; omega
  have hh1 : bridgeT K + 1 ≤ h.val + 1 := by omega
  have hh2 : h.val + 1 < 2 * bridgeT K := by omega
  change ∑ a : Fin 3, π.prob h .bot a * bridgeP K hK lam h .bot a (.walk ⟨0, by omega⟩) = _
  simp only [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq, bridgeP_phase1]
  by_cases hact : st ≤ bridgeT K + bridgeHact K
  · simp only [hact, ↓reduceIte]
    by_cases hp : st % 2 = 0
    · simp only [hp, true_and, ↓reduceIte, reduceCtorEq, add_zero, dirac]
      rw [sum_prob_mul_ite_eq1]; ring
    · simp only [hp, false_and, ↓reduceIte, dirac, reduceCtorEq, mul_zero, Finset.sum_const_zero]
  · simp only [hact, ↓reduceIte]
    by_cases hp : st % 2 = 0
    · simp only [hp, ↓reduceIte, reduceCtorEq, add_zero]
      exact sum_prob_mul_const π h .bot (bridgeRbot K lam)
    · simp only [hp, ↓reduceIte, dirac, reduceCtorEq, mul_zero, Finset.sum_const_zero]

lemma bridgeP_p1_top_other {K : ℕ} (hK : 4 ≤ K) {lam : ℝ}
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (a : Fin 3) (s' : BridgeState K) (hs1 : s' ≠ .top) (hs2 : s' ≠ .walk ⟨0, by omega⟩) :
    bridgeP K hK lam ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ .top a s' = 0 := by
  have hTge := bridgeT_ge K hK
  let h : Fin (bridgeH K) := ⟨st - 1, by unfold bridgeH; omega⟩
  have hst_eq : h.val + 1 = st := by dsimp [h]; omega
  change bridgeP K hK lam h .top a s' = 0
  rw [bridgeP_phase1_eq hK lam h (by omega) (by omega), hst_eq]
  unfold bridgeP_phase1; dsimp only
  by_cases hact : st ≤ bridgeT K + bridgeHact K
  · rw [if_pos hact]
    by_cases hpa : st % 2 = 1 ∧ a = 1
    · rw [if_pos hpa, if_neg hs2, if_neg hs1, add_zero]
    · rw [if_neg hpa]; exact dirac_eq_zero (Ne.symm hs1)
  · rw [if_neg hact]
    by_cases hp : st % 2 = 1
    · rw [if_pos hp, if_neg hs2, if_neg hs1, add_zero]
    · rw [if_neg hp]; exact dirac_eq_zero (Ne.symm hs1)

lemma bridgeP_p1_bot_other {K : ℕ} (hK : 4 ≤ K) {lam : ℝ}
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (a : Fin 3) (s' : BridgeState K) (hs1 : s' ≠ .bot) (hs2 : s' ≠ .walk ⟨0, by omega⟩) :
    bridgeP K hK lam ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ .bot a s' = 0 := by
  have hTge := bridgeT_ge K hK
  let h : Fin (bridgeH K) := ⟨st - 1, by unfold bridgeH; omega⟩
  have hst_eq : h.val + 1 = st := by dsimp [h]; omega
  change bridgeP K hK lam h .bot a s' = 0
  rw [bridgeP_phase1_eq hK lam h (by omega) (by omega), hst_eq]
  unfold bridgeP_phase1; dsimp only
  by_cases hact : st ≤ bridgeT K + bridgeHact K
  · rw [if_pos hact]
    by_cases hpa : st % 2 = 0 ∧ a = 1
    · rw [if_pos hpa, if_neg hs2, if_neg hs1, add_zero]
    · rw [if_neg hpa]; exact dirac_eq_zero (Ne.symm hs1)
  · rw [if_neg hact]
    by_cases hp : st % 2 = 0
    · rw [if_pos hp, if_neg hs2, if_neg hs1, add_zero]
    · rw [if_neg hp]; exact dirac_eq_zero (Ne.symm hs1)

lemma bridgeOcc_p1_inactive {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (hi : bridgeOcc hK lam hlam π st .init = 0)
    (hs : bridgeOcc hK lam hlam π st .stuck = 0)
    (hd : bridgeOcc hK lam hlam π st .dummy = 0) :
    bridgeOcc hK lam hlam π (st + 1) .init = 0 ∧
    bridgeOcc hK lam hlam π (st + 1) .stuck = 0 ∧
    bridgeOcc hK lam hlam π (st + 1) .dummy = 0 := by
  have hTge := bridgeT_ge K hK
  let h : Fin (bridgeH K) := ⟨st - 1, by unfold bridgeH; omega⟩
  have hst_eq : h.val + 1 = st := by dsimp [h]; omega
  have hh1 : bridgeT K + 1 ≤ h.val + 1 := by omega
  have hh2 : h.val + 1 < 2 * bridgeT K := by omega
  have hzero : ∀ s' : BridgeState K, s' = .init ∨ s' = .stuck ∨ s' = .dummy →
      bridgeOcc hK lam hlam π (st + 1) s' = 0 := by
    intro s' hs'
    rw [bridgeOcc_succ hK hlam π (by omega) (by unfold bridgeH; omega), bridgeState_sum, hi, hs, hd]
    have hnt : s' ≠ .top := by rcases hs' with rfl | rfl | rfl <;> intro hc <;> cases hc
    have hnb : s' ≠ .bot := by rcases hs' with rfl | rfl | rfl <;> intro hc <;> cases hc
    have hnw : ∀ j : Fin (K - 1), s' ≠ .walk j := by
      intro j; rcases hs' with rfl | rfl | rfl <;> intro hc <;> cases hc
    have hnka : s' ≠ .ka := by rcases hs' with rfl | rfl | rfl <;> intro hc <;> cases hc
    have hnkb : s' ≠ .kb := by rcases hs' with rfl | rfl | rfl <;> intro hc <;> cases hc
    have htop0 : ∀ a, bridgeP K hK lam h .top a s' = 0 :=
      fun a => bridgeP_p1_top_other hK h1 h2 a s' hnt (hnw ⟨0, by omega⟩)
    have hbot0 : ∀ a, bridgeP K hK lam h .bot a s' = 0 :=
      fun a => bridgeP_p1_bot_other hK h1 h2 a s' hnb (hnw ⟨0, by omega⟩)
    have hka0 : ∀ a, bridgeP K hK lam h .ka a s' = 0 := by
      intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
      unfold bridgeP_phase1; exact dirac_eq_zero (Ne.symm hnkb)
    have hkb0 : ∀ a, bridgeP K hK lam h .kb a s' = 0 := by
      intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
      unfold bridgeP_phase1; exact dirac_eq_zero (Ne.symm (hnw _))
    have hw0 : ∀ (j : Fin (K - 1)) a, bridgeP K hK lam h (.walk j) a s' = 0 := by
      intro j a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
      unfold bridgeP_phase1; dsimp only
      by_cases ha1 : a = 1
      · rw [if_pos ha1]; unfold walkRight
        by_cases hkr : j.val + 1 < K - 1
        · rw [dif_pos hkr]; exact dirac_eq_zero (Ne.symm (hnw _))
        · rw [dif_neg hkr]; exact dirac_eq_zero (Ne.symm hnka)
      · rw [if_neg ha1]; unfold walkLeft
        by_cases hj0 : j.val = 0
        · rw [dif_pos hj0]
          by_cases hev : (st + 1) % 2 = 1
          · rw [if_pos hev]; exact dirac_eq_zero (Ne.symm hnt)
          · rw [if_neg hev]; exact dirac_eq_zero (Ne.symm hnb)
        · rw [dif_neg hj0]; exact dirac_eq_zero (Ne.symm (hnw _))
    simp [h, htop0, hbot0, hka0, hkb0, hw0]
  exact ⟨hzero .init (Or.inl rfl), hzero .stuck (Or.inr (Or.inl rfl)), hzero .dummy (Or.inr (Or.inr rfl))⟩

lemma bridgeOcc_p1_ka {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (hi : bridgeOcc hK lam hlam π st .init = 0)
    (hs : bridgeOcc hK lam hlam π st .stuck = 0)
    (hd : bridgeOcc hK lam hlam π st .dummy = 0) :
    bridgeOcc hK lam hlam π (st + 1) .ka =
      bridgeOcc hK lam hlam π st (.walk ⟨K - 2, by omega⟩) *
        π.prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ (.walk ⟨K - 2, by omega⟩) 1 := by
  have hTge := bridgeT_ge K hK
  let h : Fin (bridgeH K) := ⟨st - 1, by unfold bridgeH; omega⟩
  have hst_eq : h.val + 1 = st := by dsimp [h]; omega
  have hh1 : bridgeT K + 1 ≤ h.val + 1 := by omega
  have hh2 : h.val + 1 < 2 * bridgeT K := by omega
  rw [bridgeOcc_succ hK hlam π (by omega) (by unfold bridgeH; omega), bridgeState_sum, hi, hs, hd]
  have htop0 : ∀ a, bridgeP K hK lam h .top a .ka = 0 :=
    fun a => bridgeP_p1_top_other hK h1 h2 a .ka (by intro hc; cases hc) (by intro hc; cases hc)
  have hbot0 : ∀ a, bridgeP K hK lam h .bot a .ka = 0 :=
    fun a => bridgeP_p1_bot_other hK h1 h2 a .ka (by intro hc; cases hc) (by intro hc; cases hc)
  have hka0 : ∀ a, bridgeP K hK lam h .ka a .ka = 0 := by
    intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
    unfold bridgeP_phase1; exact dirac_eq_zero (by intro hc; cases hc)
  have hkb0 : ∀ a, bridgeP K hK lam h .kb a .ka = 0 := by
    intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
    unfold bridgeP_phase1; exact dirac_eq_zero (by intro hc; cases hc)
  change 0 * _ + _ * (∑ a, π.prob h .top a * bridgeP K hK lam h .top a .ka) +
      _ * (∑ a, π.prob h .bot a * bridgeP K hK lam h .bot a .ka) +
      _ * (∑ a, π.prob h .ka a * bridgeP K hK lam h .ka a .ka) +
      _ * (∑ a, π.prob h .kb a * bridgeP K hK lam h .kb a .ka) + 0 * _ + 0 * _ +
      (∑ j : Fin (K - 1), bridgeOcc hK lam hlam π st (.walk j) *
        ∑ a, π.prob h (.walk j) a * bridgeP K hK lam h (.walk j) a .ka) = _
  simp only [htop0, hbot0, hka0, hkb0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_eq_single (⟨K - 2, by omega⟩ : Fin (K - 1))]
  · have hP : ∀ a : Fin 3,
        bridgeP K hK lam h (.walk ⟨K - 2, by omega⟩) a .ka = if a = 1 then 1 else 0 := by
      intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
      unfold bridgeP_phase1; dsimp only
      by_cases ha1 : a = 1
      · rw [if_pos ha1, if_pos ha1]; unfold walkRight; rw [dif_neg (by dsimp; omega)]; exact dirac_self _
      · rw [if_neg ha1, if_neg ha1]; unfold walkLeft; rw [dif_neg (by dsimp; omega)]
        exact dirac_eq_zero (by intro hc; cases hc)
    simp_rw [hP, sum_prob_mul_ite_eq1]; ring
  · intro j _ hj
    have hjlt : j.val + 1 < K - 1 := by
      have := j.isLt
      have : j.val ≠ K - 2 := fun heq => hj (Fin.ext heq)
      omega
    have hP0 : ∀ a : Fin 3, bridgeP K hK lam h (.walk j) a .ka = 0 := by
      intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
      unfold bridgeP_phase1; dsimp only
      by_cases ha1 : a = 1
      · rw [if_pos ha1]; unfold walkRight; rw [dif_pos hjlt]; exact dirac_eq_zero (by intro hc; cases hc)
      · rw [if_neg ha1]; unfold walkLeft
        by_cases hj0 : j.val = 0
        · rw [dif_pos hj0]; split_ifs <;> exact dirac_eq_zero (by intro hc; cases hc)
        · rw [dif_neg hj0]; exact dirac_eq_zero (by intro hc; cases hc)
    simp [hP0]
  · intro h'; exact absurd (Finset.mem_univ _) h'

lemma bridgeOcc_p1_kb {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (hi : bridgeOcc hK lam hlam π st .init = 0)
    (hs : bridgeOcc hK lam hlam π st .stuck = 0)
    (hd : bridgeOcc hK lam hlam π st .dummy = 0) :
    bridgeOcc hK lam hlam π (st + 1) .kb = bridgeOcc hK lam hlam π st .ka := by
  have hTge := bridgeT_ge K hK
  let h : Fin (bridgeH K) := ⟨st - 1, by unfold bridgeH; omega⟩
  have hst_eq : h.val + 1 = st := by dsimp [h]; omega
  have hh1 : bridgeT K + 1 ≤ h.val + 1 := by omega
  have hh2 : h.val + 1 < 2 * bridgeT K := by omega
  rw [bridgeOcc_succ hK hlam π (by omega) (by unfold bridgeH; omega), bridgeState_sum, hi, hs, hd]
  have htop0 : ∀ a, bridgeP K hK lam h .top a .kb = 0 :=
    fun a => bridgeP_p1_top_other hK h1 h2 a .kb (by intro hc; cases hc) (by intro hc; cases hc)
  have hbot0 : ∀ a, bridgeP K hK lam h .bot a .kb = 0 :=
    fun a => bridgeP_p1_bot_other hK h1 h2 a .kb (by intro hc; cases hc) (by intro hc; cases hc)
  have hka1 : ∀ a, bridgeP K hK lam h .ka a .kb = 1 := by
    intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
    unfold bridgeP_phase1; exact dirac_self _
  have hkb0 : ∀ a, bridgeP K hK lam h .kb a .kb = 0 := by
    intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
    unfold bridgeP_phase1; exact dirac_eq_zero (by intro hc; cases hc)
  have hw0 : ∀ (j : Fin (K - 1)) a, bridgeP K hK lam h (.walk j) a .kb = 0 := by
    intro j a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
    unfold bridgeP_phase1; dsimp only
    by_cases ha1 : a = 1
    · rw [if_pos ha1]; unfold walkRight
      split_ifs <;> exact dirac_eq_zero (by intro hc; cases hc)
    · rw [if_neg ha1]; unfold walkLeft
      split_ifs <;> exact dirac_eq_zero (by intro hc; cases hc)
  change 0 * _ + _ * (∑ a, π.prob h .top a * bridgeP K hK lam h .top a .kb) +
      _ * (∑ a, π.prob h .bot a * bridgeP K hK lam h .bot a .kb) +
      _ * (∑ a, π.prob h .ka a * bridgeP K hK lam h .ka a .kb) +
      _ * (∑ a, π.prob h .kb a * bridgeP K hK lam h .kb a .kb) + 0 * _ + 0 * _ +
      (∑ j : Fin (K - 1), bridgeOcc hK lam hlam π st (.walk j) *
        ∑ a, π.prob h (.walk j) a * bridgeP K hK lam h (.walk j) a .kb) = _
  simp only [htop0, hbot0, hka1, hkb0, hw0, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, mul_one, π.sum_one]

lemma bridgeOcc_p1_walk_mid {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (hi : bridgeOcc hK lam hlam π st .init = 0)
    (hs : bridgeOcc hK lam hlam π st .stuck = 0)
    (hd : bridgeOcc hK lam hlam π st .dummy = 0)
    (k : Fin (K - 1)) (hk1 : 1 ≤ k.val) (hk2 : k.val + 1 < K - 1) :
    bridgeOcc hK lam hlam π (st + 1) (.walk k) =
      bridgeOcc hK lam hlam π st (.walk ⟨k.val - 1, by omega⟩) *
        π.prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ (.walk ⟨k.val - 1, by omega⟩) 1 +
      bridgeOcc hK lam hlam π st (.walk ⟨k.val + 1, hk2⟩) *
        (1 - π.prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ (.walk ⟨k.val + 1, hk2⟩) 1) := by
  have hTge := bridgeT_ge K hK
  let h : Fin (bridgeH K) := ⟨st - 1, by unfold bridgeH; omega⟩
  have hst_eq : h.val + 1 = st := by dsimp [h]; omega
  have hh1 : bridgeT K + 1 ≤ h.val + 1 := by omega
  have hh2 : h.val + 1 < 2 * bridgeT K := by omega
  have hne0 : BridgeState.walk k ≠ BridgeState.walk ⟨0, by omega⟩ := by
    intro heq; have := congrArg Fin.val (BridgeState.walk.inj heq); dsimp at this; omega
  have hneLast : BridgeState.walk k ≠ BridgeState.walk ⟨K - 2, by omega⟩ := by
    intro heq; have := congrArg Fin.val (BridgeState.walk.inj heq); dsimp at this; omega
  rw [bridgeOcc_succ hK hlam π (by omega) (by unfold bridgeH; omega), bridgeState_sum, hi, hs, hd]
  have htop0 : ∀ a, bridgeP K hK lam h .top a (.walk k) = 0 :=
    fun a => bridgeP_p1_top_other hK h1 h2 a (.walk k) (by intro hc; cases hc) hne0
  have hbot0 : ∀ a, bridgeP K hK lam h .bot a (.walk k) = 0 :=
    fun a => bridgeP_p1_bot_other hK h1 h2 a (.walk k) (by intro hc; cases hc) hne0
  have hka0 : ∀ a, bridgeP K hK lam h .ka a (.walk k) = 0 := by
    intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
    unfold bridgeP_phase1; exact dirac_eq_zero (by intro hc; cases hc)
  have hkb0 : ∀ a, bridgeP K hK lam h .kb a (.walk k) = 0 := by
    intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
    unfold bridgeP_phase1; exact dirac_eq_zero (Ne.symm hneLast)
  change 0 * _ + _ * (∑ a, π.prob h .top a * bridgeP K hK lam h .top a (.walk k)) +
      _ * (∑ a, π.prob h .bot a * bridgeP K hK lam h .bot a (.walk k)) +
      _ * (∑ a, π.prob h .ka a * bridgeP K hK lam h .ka a (.walk k)) +
      _ * (∑ a, π.prob h .kb a * bridgeP K hK lam h .kb a (.walk k)) + 0 * _ + 0 * _ +
      (∑ j : Fin (K - 1), bridgeOcc hK lam hlam π st (.walk j) *
        ∑ a, π.prob h (.walk j) a * bridgeP K hK lam h (.walk j) a (.walk k)) = _
  simp only [htop0, hbot0, hka0, hkb0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  let kl : Fin (K - 1) := ⟨k.val - 1, by omega⟩
  let kr : Fin (K - 1) := ⟨k.val + 1, hk2⟩
  have hne_lr : kl ≠ kr := by intro heq; have := congrArg Fin.val heq; dsimp [kl, kr] at this; omega
  have hsum_pair : ∀ f : Fin (K - 1) → ℝ, (∀ j, j ≠ kl → j ≠ kr → f j = 0) →
      ∑ j : Fin (K - 1), f j = f kl + f kr := by
    intro f hf
    rw [← Finset.sum_subset (s₁ := {kl, kr}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne_lr]
    · intro j _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hf j hnot.1 hnot.2
  rw [hsum_pair]
  · congr 1
    · have hPl : ∀ a : Fin 3, bridgeP K hK lam h (.walk kl) a (.walk k) = if a = 1 then 1 else 0 := by
        intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
        unfold bridgeP_phase1; dsimp only
        by_cases ha1 : a = 1
        · rw [if_pos ha1, if_pos ha1]; unfold walkRight
          rw [dif_pos (by dsimp [kl]; omega)]
          have heq : (⟨kl.val + 1, by dsimp [kl]; omega⟩ : Fin (K - 1)) = k := Fin.ext (by dsimp [kl]; omega)
          rw [heq]; exact dirac_self _
        · rw [if_neg ha1, if_neg ha1]; unfold walkLeft
          by_cases hkl0 : kl.val = 0
          · rw [dif_pos hkl0]; split_ifs <;> exact dirac_eq_zero (by intro hc; cases hc)
          · rw [dif_neg hkl0]
            apply dirac_eq_zero; intro hc
            have := congrArg Fin.val (BridgeState.walk.inj hc); dsimp [kl] at this; omega
      simp_rw [hPl, sum_prob_mul_ite_eq1]; ring
    · have hPr : ∀ a : Fin 3, bridgeP K hK lam h (.walk kr) a (.walk k) = if a = 1 then 0 else 1 := by
        intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
        unfold bridgeP_phase1; dsimp only
        by_cases ha1 : a = 1
        · rw [if_pos ha1, if_pos ha1]; unfold walkRight
          by_cases hkr' : kr.val + 1 < K - 1
          · rw [dif_pos hkr']; apply dirac_eq_zero; intro hc
            have := congrArg Fin.val (BridgeState.walk.inj hc); dsimp [kr] at this; omega
          · rw [dif_neg hkr']; exact dirac_eq_zero (by intro hc; cases hc)
        · rw [if_neg ha1, if_neg ha1]; unfold walkLeft
          rw [dif_neg (by dsimp [kr]; omega)]
          have heq : (⟨kr.val - 1, by omega⟩ : Fin (K - 1)) = k := Fin.ext (by simp [kr])
          rw [heq]; exact dirac_self _
      simp_rw [hPr, sum_prob_mul_ite_eq1]; ring
  · intro j hjl hjr
    have hjv1 : j.val ≠ k.val - 1 := fun heq => hjl (Fin.ext heq)
    have hjv2 : j.val ≠ k.val + 1 := fun heq => hjr (Fin.ext heq)
    have hP0 : ∀ a : Fin 3, bridgeP K hK lam h (.walk j) a (.walk k) = 0 := by
      intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
      unfold bridgeP_phase1; dsimp only
      by_cases ha1 : a = 1
      · rw [if_pos ha1]; unfold walkRight
        by_cases hjr' : j.val + 1 < K - 1
        · rw [dif_pos hjr']; apply dirac_eq_zero; intro hc
          have := congrArg Fin.val (BridgeState.walk.inj hc); dsimp at this; omega
        · rw [dif_neg hjr']; exact dirac_eq_zero (by intro hc; cases hc)
      · rw [if_neg ha1]; unfold walkLeft
        by_cases hj0 : j.val = 0
        · rw [dif_pos hj0]; split_ifs <;> exact dirac_eq_zero (by intro hc; cases hc)
        · rw [dif_neg hj0]; apply dirac_eq_zero; intro hc
          have := congrArg Fin.val (BridgeState.walk.inj hc); dsimp at this; omega
    simp [hP0]

lemma bridgeOcc_p1_walk_last {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (hi : bridgeOcc hK lam hlam π st .init = 0)
    (hs : bridgeOcc hK lam hlam π st .stuck = 0)
    (hd : bridgeOcc hK lam hlam π st .dummy = 0) :
    bridgeOcc hK lam hlam π (st + 1) (.walk ⟨K - 2, by omega⟩) =
      bridgeOcc hK lam hlam π st (.walk ⟨K - 3, by omega⟩) *
        π.prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ (.walk ⟨K - 3, by omega⟩) 1 +
      bridgeOcc hK lam hlam π st .kb := by
  have hTge := bridgeT_ge K hK
  let h : Fin (bridgeH K) := ⟨st - 1, by unfold bridgeH; omega⟩
  have hst_eq : h.val + 1 = st := by dsimp [h]; omega
  have hh1 : bridgeT K + 1 ≤ h.val + 1 := by omega
  have hh2 : h.val + 1 < 2 * bridgeT K := by omega
  have hne0 : BridgeState.walk (K := K) ⟨K - 2, by omega⟩ ≠ BridgeState.walk ⟨0, by omega⟩ := by
    intro heq; have := congrArg Fin.val (BridgeState.walk.inj heq); dsimp at this; omega
  rw [bridgeOcc_succ hK hlam π (by omega) (by unfold bridgeH; omega), bridgeState_sum, hi, hs, hd]
  have htop0 : ∀ a, bridgeP K hK lam h .top a (.walk ⟨K - 2, by omega⟩) = 0 :=
    fun a => bridgeP_p1_top_other hK h1 h2 a _ (by intro hc; cases hc) hne0
  have hbot0 : ∀ a, bridgeP K hK lam h .bot a (.walk ⟨K - 2, by omega⟩) = 0 :=
    fun a => bridgeP_p1_bot_other hK h1 h2 a _ (by intro hc; cases hc) hne0
  have hka0 : ∀ a, bridgeP K hK lam h .ka a (.walk ⟨K - 2, by omega⟩) = 0 := by
    intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
    unfold bridgeP_phase1; exact dirac_eq_zero (by intro hc; cases hc)
  have hkb1 : ∀ a, bridgeP K hK lam h .kb a (.walk ⟨K - 2, by omega⟩) = 1 := by
    intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
    unfold bridgeP_phase1; exact dirac_self _
  change 0 * _ + _ * (∑ a, π.prob h .top a * bridgeP K hK lam h .top a _) +
      _ * (∑ a, π.prob h .bot a * bridgeP K hK lam h .bot a _) +
      _ * (∑ a, π.prob h .ka a * bridgeP K hK lam h .ka a _) +
      _ * (∑ a, π.prob h .kb a * bridgeP K hK lam h .kb a _) + 0 * _ + 0 * _ +
      (∑ j : Fin (K - 1), bridgeOcc hK lam hlam π st (.walk j) *
        ∑ a, π.prob h (.walk j) a * bridgeP K hK lam h (.walk j) a _) = _
  simp only [htop0, hbot0, hka0, hkb1, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, mul_one, π.sum_one]
  rw [add_comm]
  congr 1
  rw [Finset.sum_eq_single (⟨K - 3, by omega⟩ : Fin (K - 1))]
  · have hP : ∀ a : Fin 3,
        bridgeP K hK lam h (.walk ⟨K - 3, by omega⟩) a (.walk ⟨K - 2, by omega⟩) =
          if a = 1 then 1 else 0 := by
      intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
      unfold bridgeP_phase1; dsimp only
      by_cases ha1 : a = 1
      · rw [if_pos ha1, if_pos ha1]; unfold walkRight
        rw [dif_pos (by dsimp; omega)]
        have heq : (⟨(⟨K - 3, by omega⟩ : Fin (K - 1)).val + 1, by dsimp; omega⟩ : Fin (K - 1)) =
            ⟨K - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact dirac_self _
      · rw [if_neg ha1, if_neg ha1]; unfold walkLeft
        rw [dif_neg (by dsimp; omega)]
        apply dirac_eq_zero; intro hc
        have := congrArg Fin.val (BridgeState.walk.inj hc); dsimp at this; omega
    simp_rw [hP, sum_prob_mul_ite_eq1]; ring
  · intro j _ hj
    have hjv : j.val ≠ K - 3 := fun heq => hj (Fin.ext heq)
    have hjlt := j.isLt
    have hP0 : ∀ a : Fin 3,
        bridgeP K hK lam h (.walk j) a (.walk ⟨K - 2, by omega⟩) = 0 := by
      intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
      unfold bridgeP_phase1; dsimp only
      by_cases ha1 : a = 1
      · rw [if_pos ha1]; unfold walkRight
        by_cases hjr' : j.val + 1 < K - 1
        · rw [dif_pos hjr']; apply dirac_eq_zero; intro hc
          have := congrArg Fin.val (BridgeState.walk.inj hc); dsimp at this; omega
        · rw [dif_neg hjr']; exact dirac_eq_zero (by intro hc; cases hc)
      · rw [if_neg ha1]; unfold walkLeft
        by_cases hj0 : j.val = 0
        · rw [dif_pos hj0]; split_ifs <;> exact dirac_eq_zero (by intro hc; cases hc)
        · rw [dif_neg hj0]; apply dirac_eq_zero; intro hc
          have := congrArg Fin.val (BridgeState.walk.inj hc); dsimp at this; omega
    simp [hP0]
  · intro h'; exact absurd (Finset.mem_univ _) h'

lemma bridgeOcc_p1_walk0 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (hi : bridgeOcc hK lam hlam π st .init = 0)
    (hs : bridgeOcc hK lam hlam π st .stuck = 0)
    (hd : bridgeOcc hK lam hlam π st .dummy = 0) :
    bridgeOcc hK lam hlam π (st + 1) (.walk ⟨0, by omega⟩) =
      bridgeOcc hK lam hlam π st .top *
        (if st ≤ bridgeT K + bridgeHact K then
          if st % 2 = 1 then π.prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ .top 1 * (2 * bridgeRtop K lam) else 0
        else
          if st % 2 = 1 then bridgeRtop K lam else 0) +
      bridgeOcc hK lam hlam π st .bot *
        (if st ≤ bridgeT K + bridgeHact K then
          if st % 2 = 0 then π.prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ .bot 1 * (2 * bridgeRbot K lam) else 0
        else
          if st % 2 = 0 then bridgeRbot K lam else 0) +
      bridgeOcc hK lam hlam π st (.walk ⟨1, by omega⟩) *
        (1 - π.prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ (.walk ⟨1, by omega⟩) 1) := by
  have hTge := bridgeT_ge K hK
  let h : Fin (bridgeH K) := ⟨st - 1, by unfold bridgeH; omega⟩
  have hst_eq : h.val + 1 = st := by dsimp [h]; omega
  have hh1 : bridgeT K + 1 ≤ h.val + 1 := by omega
  have hh2 : h.val + 1 < 2 * bridgeT K := by omega
  have hneLast : BridgeState.walk (K := K) ⟨0, by omega⟩ ≠ BridgeState.walk ⟨K - 2, by omega⟩ := by
    intro heq; have := congrArg Fin.val (BridgeState.walk.inj heq); dsimp at this; omega
  rw [bridgeOcc_succ hK hlam π (by omega) (by unfold bridgeH; omega), bridgeState_sum, hi, hs, hd]
  have hka0 : ∀ a, bridgeP K hK lam h .ka a (.walk ⟨0, by omega⟩) = 0 := by
    intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
    unfold bridgeP_phase1; exact dirac_eq_zero (by intro hc; cases hc)
  have hkb0 : ∀ a, bridgeP K hK lam h .kb a (.walk ⟨0, by omega⟩) = 0 := by
    intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
    unfold bridgeP_phase1; exact dirac_eq_zero (Ne.symm hneLast)
  rw [bridgeP_p1_top_walk0 hK π h1 h2, bridgeP_p1_bot_walk0 hK π h1 h2]
  change 0 * _ + _ + _ +
      _ * (∑ a, π.prob h .ka a * bridgeP K hK lam h .ka a (.walk ⟨0, by omega⟩)) +
      _ * (∑ a, π.prob h .kb a * bridgeP K hK lam h .kb a (.walk ⟨0, by omega⟩)) + 0 * _ + 0 * _ +
      (∑ j : Fin (K - 1), bridgeOcc hK lam hlam π st (.walk j) *
        ∑ a, π.prob h (.walk j) a * bridgeP K hK lam h (.walk j) a (.walk ⟨0, by omega⟩)) = _
  simp only [hka0, hkb0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have hwsum : ∑ j : Fin (K - 1), bridgeOcc hK lam hlam π st (.walk j) *
      ∑ a : Fin 3, π.prob h (.walk j) a *
        bridgeP K hK lam h (.walk j) a (.walk ⟨0, by omega⟩) =
      bridgeOcc hK lam hlam π st (.walk ⟨1, by omega⟩) *
        (1 - π.prob h (.walk ⟨1, by omega⟩) 1) := by
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (K - 1))]
    · have hP : ∀ a : Fin 3,
          bridgeP K hK lam h (.walk ⟨1, by omega⟩) a (.walk ⟨0, by omega⟩) =
            if a = 1 then 0 else 1 := by
        intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
        unfold bridgeP_phase1; dsimp only
        by_cases ha1 : a = 1
        · rw [if_pos ha1, if_pos ha1]; unfold walkRight
          by_cases hkr' : 1 + 1 < K - 1
          · rw [dif_pos hkr']; apply dirac_eq_zero; intro hc
            have := congrArg Fin.val (BridgeState.walk.inj hc); dsimp at this; omega
          · rw [dif_neg hkr']; exact dirac_eq_zero (by intro hc; cases hc)
        · rw [if_neg ha1, if_neg ha1]; unfold walkLeft
          rw [dif_neg (by dsimp; omega)]
          have heq : (⟨(⟨1, by omega⟩ : Fin (K - 1)).val - 1, by dsimp; omega⟩ : Fin (K - 1)) = ⟨0, by omega⟩ := rfl
          rw [heq]; exact dirac_self _
      simp_rw [hP, sum_prob_mul_ite_eq1]; ring
    · intro j _ hj
      have hjv : j.val ≠ 1 := fun heq => hj (Fin.ext heq)
      have hP0 : ∀ a : Fin 3,
          bridgeP K hK lam h (.walk j) a (.walk ⟨0, by omega⟩) = 0 := by
        intro a; rw [bridgeP_phase1_eq hK lam h hh1 hh2, hst_eq]
        unfold bridgeP_phase1; dsimp only
        by_cases ha1 : a = 1
        · rw [if_pos ha1]; unfold walkRight
          by_cases hjr' : j.val + 1 < K - 1
          · rw [dif_pos hjr']; apply dirac_eq_zero; intro hc
            have := congrArg Fin.val (BridgeState.walk.inj hc); dsimp at this; omega
          · rw [dif_neg hjr']; exact dirac_eq_zero (by intro hc; cases hc)
        · rw [if_neg ha1]; unfold walkLeft
          by_cases hj0 : j.val = 0
          · rw [dif_pos hj0]; split_ifs <;> exact dirac_eq_zero (by intro hc; cases hc)
          · rw [dif_neg hj0]; apply dirac_eq_zero; intro hc
            have := congrArg Fin.val (BridgeState.walk.inj hc); dsimp at this; omega
      simp [hP0]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hwsum]

-- Policy action-1 evaluation helpers in Phase 1

lemma bridgePi1_prob_walk_1 {K : ℕ} (hK : 4 ≤ K) {st : ℕ}
    (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1) (k : Fin (K - 1)) :
    (bridgePi1 K).prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ (.walk k) 1 =
      if (st + walkCoord k) % 2 = 0 ∧ st + walkCoord k ≤ 2 * bridgeT K then 0
      else if (st + walkCoord k) % 2 = 1 ∧ st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K then 1
      else if (st + walkCoord k) % 2 = 1 ∧ st + walkCoord k ≤ 2 * bridgeT K then 0
      else 1 / 2 := by
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; have := bridgeT_ge K hK; omega
  have hp := bridgePi1_prob_p1_walk hK h1 h2 hlt k
  have hval := congrFun hp 1
  rw [hval]
  split_ifs <;> simp [detAct, half01]

lemma bridgePi2_prob_walk_1 {K : ℕ} (hK : 4 ≤ K) {st : ℕ}
    (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1) (k : Fin (K - 1)) :
    (bridgePi2 K).prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ (.walk k) 1 =
      if (st + walkCoord k) % 2 = 1 ∧ st + walkCoord k ≤ 2 * bridgeT K - 1 then 0
      else if (st + walkCoord k) % 2 = 0 ∧ st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K - 1 then 1
      else if (st + walkCoord k) % 2 = 0 ∧ st + walkCoord k ≤ 2 * bridgeT K then 0
      else 1 / 2 := by
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; have := bridgeT_ge K hK; omega
  have hp := bridgePi2_prob_p1_walk hK h1 h2 hlt k
  have hval := congrFun hp 1
  rw [hval]
  split_ifs <;> simp [detAct, half01]

-- Wave origin maps for π₁* and π₂*

def waveOrigin1 (K : ℕ) (st : ℕ) : BridgeState K → ℕ
  | .walk k => if (st + walkCoord k) % 2 = 1 then st - walkCoord k else st - (2 * K + 1 - walkCoord k)
  | .ka => st - K
  | .kb => st - (K + 1)
  | _ => 0

def waveOrigin2 (K : ℕ) (st : ℕ) : BridgeState K → ℕ
  | .walk k => if (st + walkCoord k) % 2 = 0 then st - walkCoord k else st - (2 * K + 1 - walkCoord k)
  | .ka => st - K
  | .kb => st - (K + 1)
  | _ => 0

-- Bundled Phase-1 invariant predicate for π₁*
def BridgeCovInv1 (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam) (st : ℕ) : Prop :=
  (bridgeOcc hK lam hlam (bridgePi1 K) st .init = 0 ∧
   bridgeOcc hK lam hlam (bridgePi1 K) st .stuck = 0 ∧
   bridgeOcc hK lam hlam (bridgePi1 K) st .dummy = 0) ∧
  ((∀ k : Fin (K - 1), bridgeOcc hK lam hlam (bridgePi1 K) st (.walk k) ≤ 2 * bridgeRtop K lam) ∧
   bridgeOcc hK lam hlam (bridgePi1 K) st .ka ≤ 2 * bridgeRtop K lam ∧
   bridgeOcc hK lam hlam (bridgePi1 K) st .kb ≤ 2 * bridgeRtop K lam) ∧
  ((st = bridgeT K + 1 →
      (∀ k : Fin (K - 1), bridgeOcc hK lam hlam (bridgePi1 K) st (.walk k) = bridgeR K lam) ∧
      bridgeOcc hK lam hlam (bridgePi1 K) st .ka = bridgeR K lam / 2 ∧
      bridgeOcc hK lam hlam (bridgePi1 K) st .kb = bridgeR K lam / 2) ∧
   (st = bridgeT K + 2 →
      bridgeOcc hK lam hlam (bridgePi1 K) st (.walk ⟨K - 3, by omega⟩) ≤ bridgeR K lam ∧
      bridgeOcc hK lam hlam (bridgePi1 K) st .kb = bridgeR K lam / 2)) ∧
  ((bridgeT K + 2 ≤ st → 0 < bridgeOcc hK lam hlam (bridgePi1 K) st .ka → (st + K) % 2 = 1) ∧
   (bridgeT K + 3 ≤ st → 0 < bridgeOcc hK lam hlam (bridgePi1 K) st .kb → (st + K) % 2 = 0)) ∧
  ((st ≤ 2 * bridgeT K - 1 → ∀ k : Fin (K - 1), st + walkCoord k > 2 * bridgeT K →
      bridgeOcc hK lam hlam (bridgePi1 K) st (.walk k) = 0) ∧
   (st ≤ 2 * bridgeT K - 1 → ∀ k : Fin (K - 1), (st + walkCoord k) % 2 = 1 → 2 ≤ walkCoord k →
      st + (2 * K - walkCoord k + 1) > 2 * bridgeT K →
      bridgeOcc hK lam hlam (bridgePi1 K) st (.walk k) = 0) ∧
   (st + K + 1 > 2 * bridgeT K → bridgeOcc hK lam hlam (bridgePi1 K) st .ka = 0) ∧
   (st + K > 2 * bridgeT K → bridgeOcc hK lam hlam (bridgePi1 K) st .kb = 0)) ∧
  ((∀ k : Fin (K - 1), (k.val = 0 → (st + 1) % 2 = 1) →
      bridgeT K + 1 ≤ waveOrigin1 K st (.walk k) →
      bridgeOcc hK lam hlam (bridgePi1 K) st (.walk k) ≤
        2 * bridgeRtop K lam * bridgeOcc hK lam hlam (bridgePi1 K) (waveOrigin1 K st (.walk k)) .top) ∧
   (bridgeT K + 1 ≤ waveOrigin1 K st .ka →
      bridgeOcc hK lam hlam (bridgePi1 K) st .ka ≤
        2 * bridgeRtop K lam * bridgeOcc hK lam hlam (bridgePi1 K) (waveOrigin1 K st .ka) .top) ∧
   (bridgeT K + 1 ≤ waveOrigin1 K st .kb →
      bridgeOcc hK lam hlam (bridgePi1 K) st .kb ≤
        2 * bridgeRtop K lam * bridgeOcc hK lam hlam (bridgePi1 K) (waveOrigin1 K st .kb) .top))

lemma bridgeCovInv1_step_walk_right_zero {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (hinv : BridgeCovInv1 K hK lam hlam st) (k : Fin (K - 1))
    (hno : ¬ ((st + walkCoord k) % 2 = 1 ∧ st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K)) :
    bridgeOcc hK lam hlam (bridgePi1 K) st (.walk k) *
      (bridgePi1 K).prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ (.walk k) 1 = 0 := by
  rw [bridgePi1_prob_walk_1 hK h1 h2 k]
  by_cases c1 : (st + walkCoord k) % 2 = 0 ∧ st + walkCoord k ≤ 2 * bridgeT K
  · rw [if_pos c1, mul_zero]
  · rw [if_neg c1, if_neg hno]
    by_cases c3 : (st + walkCoord k) % 2 = 1 ∧ st + walkCoord k ≤ 2 * bridgeT K
    · rw [if_pos c3, mul_zero]
    · rw [if_neg c3]
      have hgt : st + walkCoord k > 2 * bridgeT K := by omega
      rw [hinv.2.2.2.2.1.1 h2 k hgt, zero_mul]

lemma bridgeCovInv1_step_walk_left_zero {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (hinv : BridgeCovInv1 K hK lam hlam st) (k : Fin (K - 1))
    (h2c : 2 ≤ walkCoord k) (hodd : (st + walkCoord k) % 2 = 1) :
    bridgeOcc hK lam hlam (bridgePi1 K) st (.walk k) *
      (1 - (bridgePi1 K).prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ (.walk k) 1) = 0 := by
  by_cases hc2 : st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K
  · rw [bridgePi1_prob_walk_1 hK h1 h2 k, if_neg (by omega), if_pos ⟨hodd, hc2⟩]
    ring
  · rw [hinv.2.2.2.2.1.2.1 h2 k hodd h2c (by omega), zero_mul]

lemma bridgeCovInv1_step {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (hinv : BridgeCovInv1 K hK lam hlam st) :
    BridgeCovInv1 K hK lam hlam (st + 1) := by
  have hTge := bridgeT_ge K hK
  have hr_pos := bridgeR_pos hK hlam
  have hrt_gt : bridgeR K lam < bridgeRtop K lam := bridgeR_lt_Rtop hK hlam
  have hrb_lt : bridgeRbot K lam < bridgeRtop K lam := bridgeRbot_lt_Rtop hK hlam
  have hrt_pos := bridgeRtop_pos hK hlam
  have hi := hinv.1.1
  have hs := hinv.1.2.1
  have hd := hinv.1.2.2
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
  have hp_le1 : ∀ s a, (bridgePi1 K).prob ⟨st - 1, hlt⟩ s a ≤ 1 := by
    intro s a
    rw [← (bridgePi1 K).sum_one ⟨st - 1, hlt⟩ s]
    exact Finset.single_le_sum (fun x _ => (bridgePi1 K).nonneg ⟨st - 1, hlt⟩ s x) (Finset.mem_univ a)
  have hp_nn : ∀ s a, 0 ≤ (bridgePi1 K).prob ⟨st - 1, hlt⟩ s a :=
    fun s a => (bridgePi1 K).nonneg ⟨st - 1, hlt⟩ s a
  have hka_eq := bridgeOcc_p1_ka hK hlam (bridgePi1 K) h1 h2 hi hs hd
  have hkb_eq := bridgeOcc_p1_kb hK hlam (bridgePi1 K) h1 h2 hi hs hd
  have hlast_eq := bridgeOcc_p1_walk_last hK hlam (bridgePi1 K) h1 h2 hi hs hd
  have hwalk0_eq := bridgeOcc_p1_walk0 hK hlam (bridgePi1 K) h1 h2 hi hs hd
  have hka_le : bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) .ka ≤ 2 * bridgeRtop K lam := by
    rw [hka_eq]
    have hnn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st (.walk ⟨K - 2, by omega⟩)
    have hle := hinv.2.1.1 ⟨K - 2, by omega⟩
    nlinarith only [hnn, hle, hp_le1 (.walk ⟨K - 2, by omega⟩) 1]
  have hkb_le : bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) .kb ≤ 2 * bridgeRtop K lam := by
    rw [hkb_eq]; exact hinv.2.1.2.1
  have hka_par : bridgeT K + 2 ≤ st + 1 → 0 < bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) .ka →
      (st + 1 + K) % 2 = 1 := by
    intro _ hpos; rw [hka_eq] at hpos
    by_contra hne
    have hwc : walkCoord (K := K) ⟨K - 2, by omega⟩ = K - 1 := by unfold walkCoord; dsimp; omega
    have hno : ¬ ((st + walkCoord (K := K) ⟨K - 2, by omega⟩) % 2 = 1 ∧
        st + (2 * K - walkCoord (K := K) ⟨K - 2, by omega⟩ + 1) ≤ 2 * bridgeT K) := by
      rw [hwc]; omega
    rw [bridgeCovInv1_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 2, by omega⟩ hno] at hpos
    exact lt_irrefl 0 hpos
  have hkb_par : bridgeT K + 3 ≤ st + 1 → 0 < bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) .kb →
      (st + 1 + K) % 2 = 0 := by
    intro h3 hpos; rw [hkb_eq] at hpos
    have hprev := hinv.2.2.2.1.1 (by omega) hpos
    omega
  have hka_zero : st + 1 + K + 1 > 2 * bridgeT K → bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) .ka = 0 := by
    intro hgt; rw [hka_eq]
    have hwc : walkCoord (K := K) ⟨K - 2, by omega⟩ = K - 1 := by unfold walkCoord; dsimp; omega
    exact bridgeCovInv1_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 2, by omega⟩ (by rw [hwc]; omega)
  have hkb_zero : st + 1 + K > 2 * bridgeT K → bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) .kb = 0 := by
    intro hgt; rw [hkb_eq]; exact hinv.2.2.2.2.1.2.2.1 (by omega)
  have hwalk_le : ∀ k : Fin (K - 1), bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) (.walk k) ≤ 2 * bridgeRtop K lam := by
    intro k
    have hklt := k.isLt
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk_eq, hwalk0_eq]
      by_cases hodd : st % 2 = 1
      · have hodd2 : (st + walkCoord (K := K) ⟨1, by omega⟩) % 2 = 1 := by
          unfold walkCoord; dsimp; omega
        rw [bridgeCovInv1_step_walk_left_zero hK hlam h1 h2 hinv ⟨1, by omega⟩
          (by unfold walkCoord; dsimp; omega) hodd2, add_zero]
        have hbot0 : (if st ≤ bridgeT K + bridgeHact K then
            if st % 2 = 0 then (bridgePi1 K).prob ⟨st - 1, hlt⟩ .bot 1 * (2 * bridgeRbot K lam) else 0
          else if st % 2 = 0 then bridgeRbot K lam else 0) = 0 := by
          split_ifs <;> first | rfl | omega
        rw [hbot0, mul_zero, add_zero]
        have htop_le1 := bridgeOcc_le_one hK hlam (bridgePi1 K) st .top
        have htop_nn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st .top
        split_ifs
        · have h1' : (bridgePi1 K).prob ⟨st - 1, hlt⟩ .top 1 * (2 * bridgeRtop K lam) ≤ 2 * bridgeRtop K lam := by
            nlinarith only [hp_le1 .top 1, hrt_pos]
          nlinarith only [h1', htop_le1, htop_nn, hrt_pos]
        · nlinarith only [htop_le1, htop_nn, hrt_pos]
      · have hev : st % 2 = 0 := by omega
        have htop0 : (if st ≤ bridgeT K + bridgeHact K then
            if st % 2 = 1 then (bridgePi1 K).prob ⟨st - 1, hlt⟩ .top 1 * (2 * bridgeRtop K lam) else 0
          else if st % 2 = 1 then bridgeRtop K lam else 0) = 0 := by
          have hno : ¬ st % 2 = 1 := by omega
          simp [hno]
        rw [htop0, mul_zero, zero_add]
        by_cases hact : st ≤ bridgeT K + bridgeHact K
        · rw [if_pos hact, if_pos hev]
          have hpb := bridgePi1_prob_p1_bot hK h1 h2 hlt
          rw [if_pos ⟨hact, hev⟩] at hpb
          have hpb1 : (bridgePi1 K).prob ⟨st - 1, hlt⟩ .bot 1 = 0 := by
            rw [congrFun hpb 1]; simp [detAct]
          rw [hpb1, zero_mul, mul_zero, zero_add]
          have hnn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st (.walk ⟨1, by omega⟩)
          have hle := hinv.2.1.1 ⟨1, by omega⟩
          nlinarith only [hnn, hle, hp_nn (.walk ⟨1, by omega⟩) 1]
        · rw [if_neg hact, if_pos hev]
          have hwo_eq : waveOrigin1 K st (.walk ⟨1, by omega⟩) = st - (2 * K - 1) := by
            unfold waveOrigin1 walkCoord; dsimp only; rw [if_neg (by omega)]; omega
          have hwo_ge : bridgeT K + 1 ≤ waveOrigin1 K st (.walk ⟨1, by omega⟩) := by
            rw [hwo_eq]; unfold bridgeHact at hact
            have hKsq : 2 * K ≤ 2 * K * K := by nlinarith only [hK]
            omega
          have hw_wo := hinv.2.2.2.2.2.1 ⟨1, by omega⟩ (fun hz => by dsimp at hz; omega) hwo_ge
          rw [hwo_eq] at hw_wo
          have hdisj := bridge_occ_top_bot_disjoint hK hlam (bridgePi1 K) (st1 := st - (2 * K - 1))
            (st2 := st) (by rw [← hwo_eq]; exact hwo_ge) (by omega) (by omega) (by omega)
          have hbot_nn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st .bot
          have hw1_nn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st (.walk ⟨1, by omega⟩)
          have hw1_le : bridgeOcc hK lam hlam (bridgePi1 K) st (.walk ⟨1, by omega⟩) *
              (1 - (bridgePi1 K).prob ⟨st - 1, hlt⟩ (.walk ⟨1, by omega⟩) 1) ≤
              bridgeOcc hK lam hlam (bridgePi1 K) st (.walk ⟨1, by omega⟩) := by
            nlinarith only [hw1_nn, hp_nn (.walk ⟨1, by omega⟩) 1]
          nlinarith only [hw1_le, hw_wo, hdisj, hbot_nn, hrb_lt, hrt_pos]
    · by_cases hklast : k.val + 1 < K - 1
      · rw [bridgeOcc_p1_walk_mid hK hlam (bridgePi1 K) h1 h2 hi hs hd k (by omega) hklast]
        by_cases hodd : (st + 1 + walkCoord k) % 2 = 1
        · have hodd_r : (st + walkCoord (K := K) ⟨k.val + 1, hklast⟩) % 2 = 1 := by
            unfold walkCoord at hodd ⊢; dsimp only; omega
          have h2c : 2 ≤ walkCoord (K := K) ⟨k.val + 1, hklast⟩ := by
            unfold walkCoord; dsimp only; omega
          rw [bridgeCovInv1_step_walk_left_zero hK hlam h1 h2 hinv ⟨k.val + 1, hklast⟩ h2c hodd_r, add_zero]
          have hnn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st (.walk ⟨k.val - 1, by omega⟩)
          have hle := hinv.2.1.1 ⟨k.val - 1, by omega⟩
          nlinarith only [hnn, hle, hp_le1 (.walk ⟨k.val - 1, by omega⟩) 1]
        · have hev_l : ¬ ((st + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 1 ∧
              st + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K) := by
            unfold walkCoord at hodd ⊢; dsimp only; omega
          rw [bridgeCovInv1_step_walk_right_zero hK hlam h1 h2 hinv ⟨k.val - 1, by omega⟩ hev_l, zero_add]
          have hnn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st (.walk ⟨k.val + 1, hklast⟩)
          have hle := hinv.2.1.1 ⟨k.val + 1, hklast⟩
          nlinarith only [hnn, hle, hp_nn (.walk ⟨k.val + 1, hklast⟩) 1]
      · have hk_eq : k = ⟨K - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hk_eq, hlast_eq]
        by_cases hst1 : st = bridgeT K + 1
        · have hbase := hinv.2.2.1.1 hst1
          rw [hbase.1 ⟨K - 3, by omega⟩, hbase.2.2]
          nlinarith only [hr_pos, hrt_gt, hp_le1 (.walk ⟨K - 3, by omega⟩) 1]
        · by_cases hst2 : st = bridgeT K + 2
          · have hbase := hinv.2.2.1.2 hst2
            rw [hbase.2]
            have hnn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st (.walk ⟨K - 3, by omega⟩)
            nlinarith only [hbase.1, hnn, hr_pos, hrt_gt, hp_le1 (.walk ⟨K - 3, by omega⟩) 1]
          · have hge3 : bridgeT K + 3 ≤ st := by omega
            by_cases hpar : (st + K) % 2 = 1
            · have hkb0 : bridgeOcc hK lam hlam (bridgePi1 K) st .kb = 0 := by
                by_contra hne
                have hpos : 0 < bridgeOcc hK lam hlam (bridgePi1 K) st .kb :=
                  lt_of_le_of_ne (bridgeOcc_nonneg hK hlam _ _ _) (Ne.symm hne)
                have := hinv.2.2.2.1.2 hge3 hpos; omega
              rw [hkb0, add_zero]
              have hnn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st (.walk ⟨K - 3, by omega⟩)
              have hle := hinv.2.1.1 ⟨K - 3, by omega⟩
              nlinarith only [hnn, hle, hp_le1 (.walk ⟨K - 3, by omega⟩) 1]
            · have hno : ¬ ((st + walkCoord (K := K) ⟨K - 3, by omega⟩) % 2 = 1 ∧
                  st + (2 * K - walkCoord (K := K) ⟨K - 3, by omega⟩ + 1) ≤ 2 * bridgeT K) := by
                unfold walkCoord; dsimp only; omega
              rw [bridgeCovInv1_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 3, by omega⟩ hno, zero_add]
              exact hinv.2.1.2.2
  have hearly2 : st + 1 = bridgeT K + 2 →
      bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) (.walk ⟨K - 3, by omega⟩) ≤ bridgeR K lam ∧
      bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) .kb = bridgeR K lam / 2 := by
    intro hst2
    have hst1 : st = bridgeT K + 1 := by omega
    have hbase := hinv.2.2.1.1 hst1
    refine ⟨?_, by rw [hkb_eq, hbase.2.1]⟩
    have hm1 : 1 ≤ (⟨K - 3, by omega⟩ : Fin (K - 1)).val := by dsimp; omega
    have hm2 : (⟨K - 3, by omega⟩ : Fin (K - 1)).val + 1 < K - 1 := by dsimp; omega
    rw [bridgeOcc_p1_walk_mid hK hlam (bridgePi1 K) h1 h2 hi hs hd ⟨K - 3, by omega⟩ hm1 hm2]
    by_cases hodd : (st + 1 + walkCoord (K := K) ⟨K - 3, by omega⟩) % 2 = 1
    · have hodd_r : (st + walkCoord (K := K) ⟨(⟨K - 3, by omega⟩ : Fin (K - 1)).val + 1, hm2⟩) % 2 = 1 := by
        unfold walkCoord at hodd ⊢; dsimp only at hodd ⊢; omega
      have h2c_r : 2 ≤ walkCoord (K := K) ⟨(⟨K - 3, by omega⟩ : Fin (K - 1)).val + 1, hm2⟩ := by
        unfold walkCoord; dsimp only; omega
      rw [bridgeCovInv1_step_walk_left_zero hK hlam h1 h2 hinv _ h2c_r hodd_r, add_zero, hbase.1 _]
      nlinarith only [hr_pos, hp_le1 (.walk ⟨(⟨K - 3, by omega⟩ : Fin (K - 1)).val - 1, by omega⟩) 1]
    · have hev_l : ¬ ((st + walkCoord (K := K) ⟨(⟨K - 3, by omega⟩ : Fin (K - 1)).val - 1, by omega⟩) % 2 = 1 ∧
          st + (2 * K - walkCoord (K := K) ⟨(⟨K - 3, by omega⟩ : Fin (K - 1)).val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K) := by
        unfold walkCoord at hodd ⊢; dsimp only at hodd ⊢; omega
      rw [bridgeCovInv1_step_walk_right_zero hK hlam h1 h2 hinv _ hev_l, zero_add, hbase.1 _]
      nlinarith only [hr_pos, hp_nn (.walk ⟨(⟨K - 3, by omega⟩ : Fin (K - 1)).val + 1, hm2⟩) 1]
  have hzero_a : st + 1 ≤ 2 * bridgeT K - 1 → ∀ k : Fin (K - 1), st + 1 + walkCoord k > 2 * bridgeT K →
      bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) (.walk k) = 0 := by
    intro hle k hgt
    have hklt := k.isLt
    have hk1 : 1 ≤ k.val := by unfold walkCoord at hgt; omega
    by_cases hklast : k.val + 1 < K - 1
    · rw [bridgeOcc_p1_walk_mid hK hlam (bridgePi1 K) h1 h2 hi hs hd k hk1 hklast]
      have hno : ¬ ((st + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 1 ∧
          st + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K) := by
        unfold walkCoord at hgt ⊢; dsimp only; omega
      rw [bridgeCovInv1_step_walk_right_zero hK hlam h1 h2 hinv ⟨k.val - 1, by omega⟩ hno, zero_add]
      rw [hinv.2.2.2.2.1.1 h2 ⟨k.val + 1, hklast⟩ (by unfold walkCoord at hgt ⊢; dsimp only; omega), zero_mul]
    · have hk_eq : k = ⟨K - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq, hlast_eq]
      rw [hk_eq] at hgt
      have hno : ¬ ((st + walkCoord (K := K) ⟨K - 3, by omega⟩) % 2 = 1 ∧
          st + (2 * K - walkCoord (K := K) ⟨K - 3, by omega⟩ + 1) ≤ 2 * bridgeT K) := by
        unfold walkCoord at hgt ⊢; dsimp only at hgt ⊢; omega
      rw [bridgeCovInv1_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 3, by omega⟩ hno, zero_add]
      exact hinv.2.2.2.2.1.2.2.2 (by unfold walkCoord at hgt; dsimp only at hgt; omega)
  have hzero_b : st + 1 ≤ 2 * bridgeT K - 1 → ∀ k : Fin (K - 1),
      (st + 1 + walkCoord k) % 2 = 1 → 2 ≤ walkCoord k →
      st + 1 + (2 * K - walkCoord k + 1) > 2 * bridgeT K →
      bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) (.walk k) = 0 := by
    intro hle k hodd h2c hgt
    have hklt := k.isLt
    have hk1 : 1 ≤ k.val := by unfold walkCoord at h2c; omega
    by_cases hklast : k.val + 1 < K - 1
    · rw [bridgeOcc_p1_walk_mid hK hlam (bridgePi1 K) h1 h2 hi hs hd k hk1 hklast]
      have hno : ¬ ((st + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 1 ∧
          st + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K) := by
        unfold walkCoord at hgt ⊢; dsimp only; omega
      rw [bridgeCovInv1_step_walk_right_zero hK hlam h1 h2 hinv ⟨k.val - 1, by omega⟩ hno, zero_add]
      exact bridgeCovInv1_step_walk_left_zero hK hlam h1 h2 hinv ⟨k.val + 1, hklast⟩
        (by unfold walkCoord; dsimp only; omega)
        (by unfold walkCoord at hodd ⊢; dsimp only; omega)
    · have hk_eq : k = ⟨K - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq, hlast_eq]
      rw [hk_eq] at hodd hgt
      have hno : ¬ ((st + walkCoord (K := K) ⟨K - 3, by omega⟩) % 2 = 1 ∧
          st + (2 * K - walkCoord (K := K) ⟨K - 3, by omega⟩ + 1) ≤ 2 * bridgeT K) := by
        unfold walkCoord at hgt ⊢; dsimp only at hgt ⊢; omega
      rw [bridgeCovInv1_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 3, by omega⟩ hno, zero_add]
      have hge3 : bridgeT K + 3 ≤ st := by
        unfold walkCoord at hgt; dsimp only at hgt
        unfold bridgeT bridgeHact bridgeHbuf at hgt ⊢
        have hKsq : 2 * K + 6 ≤ 2 * K * K := by nlinarith only [hK]
        omega
      by_contra hne
      have hpos : 0 < bridgeOcc hK lam hlam (bridgePi1 K) st .kb :=
        lt_of_le_of_ne (bridgeOcc_nonneg hK hlam _ _ _) (Ne.symm hne)
      have hpar := hinv.2.2.2.1.2 hge3 hpos
      unfold walkCoord at hodd; dsimp only at hodd; omega
  have hwo_ka : bridgeT K + 1 ≤ waveOrigin1 K (st + 1) .ka →
      bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) .ka ≤
        2 * bridgeRtop K lam * bridgeOcc hK lam hlam (bridgePi1 K) (waveOrigin1 K (st + 1) .ka) .top := by
    intro hwo; rw [hka_eq]
    by_cases hodd : (st + walkCoord (K := K) ⟨K - 2, by omega⟩) % 2 = 1
    · have hwo_eq : waveOrigin1 K (st + 1) .ka = waveOrigin1 K st (.walk ⟨K - 2, by omega⟩) := by
        unfold waveOrigin1; dsimp only; rw [if_pos hodd]; unfold walkCoord; dsimp only; omega
      rw [hwo_eq]
      have hprev := hinv.2.2.2.2.2.1 ⟨K - 2, by omega⟩ (fun hz => by dsimp at hz; omega)
        (by rw [← hwo_eq]; exact hwo)
      have hnn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st (.walk ⟨K - 2, by omega⟩)
      nlinarith only [hprev, hnn, hp_le1 (.walk ⟨K - 2, by omega⟩) 1]
    · rw [bridgeCovInv1_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 2, by omega⟩ (by omega)]
      exact mul_nonneg (by linarith only [hrt_pos]) (bridgeOcc_nonneg hK hlam _ _ _)
  have hwo_kb : bridgeT K + 1 ≤ waveOrigin1 K (st + 1) .kb →
      bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) .kb ≤
        2 * bridgeRtop K lam * bridgeOcc hK lam hlam (bridgePi1 K) (waveOrigin1 K (st + 1) .kb) .top := by
    intro hwo; rw [hkb_eq]
    have hwo_eq : waveOrigin1 K (st + 1) .kb = waveOrigin1 K st .ka := by
      unfold waveOrigin1; dsimp only; omega
    rw [hwo_eq]; exact hinv.2.2.2.2.2.2.1 (by rw [← hwo_eq]; exact hwo)
  have hwo_walk : ∀ k : Fin (K - 1), (k.val = 0 → (st + 1 + 1) % 2 = 1) →
      bridgeT K + 1 ≤ waveOrigin1 K (st + 1) (.walk k) →
      bridgeOcc hK lam hlam (bridgePi1 K) (st + 1) (.walk k) ≤
        2 * bridgeRtop K lam * bridgeOcc hK lam hlam (bridgePi1 K) (waveOrigin1 K (st + 1) (.walk k)) .top := by
    intro k hk0_par hwo
    have hklt := k.isLt
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      have hodd : st % 2 = 1 := by have := hk0_par hk0; omega
      rw [hk_eq]
      have hwo_eq : waveOrigin1 K (st + 1) (.walk ⟨0, by omega⟩) = st := by
        unfold waveOrigin1 walkCoord; dsimp only; rw [if_pos (by omega)]; omega
      rw [hwo_eq, hwalk0_eq]
      rw [bridgeCovInv1_step_walk_left_zero hK hlam h1 h2 hinv ⟨1, by omega⟩
        (by unfold walkCoord; dsimp; omega) (by unfold walkCoord; dsimp; omega), add_zero]
      have hbot0 : (if st ≤ bridgeT K + bridgeHact K then
          if st % 2 = 0 then (bridgePi1 K).prob ⟨st - 1, hlt⟩ .bot 1 * (2 * bridgeRbot K lam) else 0
        else if st % 2 = 0 then bridgeRbot K lam else 0) = 0 := by
        split_ifs <;> first | rfl | omega
      rw [hbot0, mul_zero, add_zero]
      have htop_nn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st .top
      split_ifs
      · have h1' : (bridgePi1 K).prob ⟨st - 1, hlt⟩ .top 1 * (2 * bridgeRtop K lam) ≤ 2 * bridgeRtop K lam := by
          nlinarith only [hp_le1 .top 1, hrt_pos]
        nlinarith only [h1', htop_nn, hrt_pos]
      · nlinarith only [htop_nn, hrt_pos]
    · by_cases hklast : k.val + 1 < K - 1
      · rw [bridgeOcc_p1_walk_mid hK hlam (bridgePi1 K) h1 h2 hi hs hd k (by omega) hklast]
        by_cases hodd : (st + 1 + walkCoord k) % 2 = 1
        · rw [bridgeCovInv1_step_walk_left_zero hK hlam h1 h2 hinv ⟨k.val + 1, hklast⟩
            (by unfold walkCoord; dsimp; omega)
            (by unfold walkCoord at hodd ⊢; dsimp only; omega), add_zero]
          have hwo_eq : waveOrigin1 K (st + 1) (.walk k) = waveOrigin1 K st (.walk ⟨k.val - 1, by omega⟩) := by
            unfold waveOrigin1 walkCoord at hodd ⊢; dsimp only
            rw [if_pos hodd, if_pos (by omega)]; omega
          rw [hwo_eq]
          have hprev := hinv.2.2.2.2.2.1 ⟨k.val - 1, by omega⟩
            (fun hz => by dsimp at hz; unfold walkCoord at hodd; omega) (by rw [← hwo_eq]; exact hwo)
          have hnn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st (.walk ⟨k.val - 1, by omega⟩)
          nlinarith only [hprev, hnn, hp_le1 (.walk ⟨k.val - 1, by omega⟩) 1]
        · have hev_l : ¬ ((st + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 1 ∧
              st + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K) := by
            unfold walkCoord at hodd ⊢; dsimp only; omega
          rw [bridgeCovInv1_step_walk_right_zero hK hlam h1 h2 hinv ⟨k.val - 1, by omega⟩ hev_l, zero_add]
          have hwo_eq : waveOrigin1 K (st + 1) (.walk k) = waveOrigin1 K st (.walk ⟨k.val + 1, hklast⟩) := by
            unfold waveOrigin1 walkCoord at hodd ⊢; dsimp only
            rw [if_neg hodd, if_neg (by omega)]; omega
          rw [hwo_eq]
          have hprev := hinv.2.2.2.2.2.1 ⟨k.val + 1, hklast⟩
            (fun hz => by dsimp at hz; omega) (by rw [← hwo_eq]; exact hwo)
          have hnn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st (.walk ⟨k.val + 1, hklast⟩)
          nlinarith only [hprev, hnn, hp_nn (.walk ⟨k.val + 1, hklast⟩) 1]
      · have hk_eq : k = ⟨K - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hk_eq, hlast_eq]
        rw [hk_eq] at hwo
        by_cases hodd : (st + 1 + walkCoord (K := K) ⟨K - 2, by omega⟩) % 2 = 1
        · have hwo_eq : waveOrigin1 K (st + 1) (.walk ⟨K - 2, by omega⟩) =
              waveOrigin1 K st (.walk ⟨K - 3, by omega⟩) := by
            unfold waveOrigin1 walkCoord at hodd ⊢; dsimp only at hodd ⊢
            rw [if_pos hodd, if_pos (by omega)]; omega
          have hge3 : bridgeT K + 3 ≤ st := by
            unfold waveOrigin1 walkCoord at hodd hwo; dsimp only at hodd hwo
            rw [if_pos hodd] at hwo; omega
          have hkb0 : bridgeOcc hK lam hlam (bridgePi1 K) st .kb = 0 := by
            by_contra hne
            have hpos : 0 < bridgeOcc hK lam hlam (bridgePi1 K) st .kb :=
              lt_of_le_of_ne (bridgeOcc_nonneg hK hlam _ _ _) (Ne.symm hne)
            have hpar := hinv.2.2.2.1.2 hge3 hpos
            unfold walkCoord at hodd; dsimp only at hodd; omega
          rw [hkb0, add_zero, hwo_eq]
          have hprev := hinv.2.2.2.2.2.1 ⟨K - 3, by omega⟩
            (fun hz => by dsimp at hz; omega) (by rw [← hwo_eq]; exact hwo)
          have hnn := bridgeOcc_nonneg hK hlam (bridgePi1 K) st (.walk ⟨K - 3, by omega⟩)
          nlinarith only [hprev, hnn, hp_le1 (.walk ⟨K - 3, by omega⟩) 1]
        · have hwo_eq : waveOrigin1 K (st + 1) (.walk ⟨K - 2, by omega⟩) = waveOrigin1 K st .kb := by
            unfold waveOrigin1 walkCoord at hodd ⊢; dsimp only at hodd ⊢
            rw [if_neg hodd]; omega
          have hev_l : ¬ ((st + walkCoord (K := K) ⟨K - 3, by omega⟩) % 2 = 1 ∧
              st + (2 * K - walkCoord (K := K) ⟨K - 3, by omega⟩ + 1) ≤ 2 * bridgeT K) := by
            unfold walkCoord at hodd ⊢; dsimp only at hodd ⊢; omega
          rw [bridgeCovInv1_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 3, by omega⟩ hev_l, zero_add, hwo_eq]
          exact hinv.2.2.2.2.2.2.2 (by rw [← hwo_eq]; exact hwo)
  refine ⟨bridgeOcc_p1_inactive hK hlam (bridgePi1 K) h1 h2 hi hs hd,
          ⟨hwalk_le, hka_le, hkb_le⟩,
          ⟨fun h => by omega, hearly2⟩,
          ⟨hka_par, hkb_par⟩,
          ⟨hzero_a, hzero_b, hka_zero, hkb_zero⟩,
          ⟨hwo_walk, hwo_ka, hwo_kb⟩⟩

lemma bridgeOcc_pi1_phase1_spec {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    ∀ st, bridgeT K + 1 ≤ st → st ≤ 2 * bridgeT K → BridgeCovInv1 K hK lam hlam st := by
  have hTge := bridgeT_ge K hK
  have hr_pos := bridgeR_pos hK hlam
  have hrt_gt := bridgeR_lt_Rtop hK hlam
  intro st h1 h2
  induction st with
  | zero => omega
  | succ m ih =>
    by_cases hbase : m + 1 = bridgeT K + 1
    · rw [hbase]
      have hst1 := bridgeOcc_pi1_stageT1 hK hlam
      have hT_big : 2 * K + 2 < bridgeT K := by
        unfold bridgeT bridgeHact bridgeHbuf; nlinarith only [hK]
      refine ⟨⟨by rw [hst1], by rw [hst1], by rw [hst1]⟩,
              ⟨fun k => by rw [hst1]; linarith only [hr_pos, hrt_gt],
               by rw [hst1]; linarith only [hr_pos, hrt_gt],
               by rw [hst1]; linarith only [hr_pos, hrt_gt]⟩,
              ⟨fun _ => ⟨fun k => hst1 (.walk k), hst1 .ka, hst1 .kb⟩, fun h => by omega⟩,
              ⟨fun h => by omega, fun h => by omega⟩,
              ⟨fun _ k hgt => by unfold walkCoord at hgt; have := k.isLt; omega,
               fun _ k _ _ hgt => by unfold walkCoord at hgt; omega,
               fun hgt => by omega, fun hgt => by omega⟩,
              ⟨fun k _ hwo => by
                unfold waveOrigin1 walkCoord at hwo; dsimp only at hwo
                have := k.isLt; split_ifs at hwo <;> omega,
               fun hwo => by unfold waveOrigin1 at hwo; dsimp only at hwo; omega,
               fun hwo => by unfold waveOrigin1 at hwo; dsimp only at hwo; omega⟩⟩
    · exact bridgeCovInv1_step hK hlam (by omega) (by omega) (ih (by omega) (by omega))

-- Symmetric Phase-1 invariant predicate and induction for π₂*

def BridgeCovInv2 (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam) (st : ℕ) : Prop :=
  (bridgeOcc hK lam hlam (bridgePi2 K) st .init = 0 ∧
   bridgeOcc hK lam hlam (bridgePi2 K) st .stuck = 0 ∧
   bridgeOcc hK lam hlam (bridgePi2 K) st .dummy = 0) ∧
  ((∀ k : Fin (K - 1), bridgeOcc hK lam hlam (bridgePi2 K) st (.walk k) ≤ 2 * bridgeRtop K lam) ∧
   bridgeOcc hK lam hlam (bridgePi2 K) st .ka ≤ 2 * bridgeRtop K lam ∧
   bridgeOcc hK lam hlam (bridgePi2 K) st .kb ≤ 2 * bridgeRtop K lam) ∧
  ((st = bridgeT K + 1 →
      (∀ k : Fin (K - 1), bridgeOcc hK lam hlam (bridgePi2 K) st (.walk k) = bridgeR K lam) ∧
      bridgeOcc hK lam hlam (bridgePi2 K) st .ka = bridgeR K lam / 2 ∧
      bridgeOcc hK lam hlam (bridgePi2 K) st .kb = bridgeR K lam / 2) ∧
   (st = bridgeT K + 2 →
      bridgeOcc hK lam hlam (bridgePi2 K) st (.walk ⟨K - 3, by omega⟩) ≤ bridgeR K lam ∧
      bridgeOcc hK lam hlam (bridgePi2 K) st .kb = bridgeR K lam / 2)) ∧
  ((bridgeT K + 2 ≤ st → 0 < bridgeOcc hK lam hlam (bridgePi2 K) st .ka → (st + K) % 2 = 0) ∧
   (bridgeT K + 3 ≤ st → 0 < bridgeOcc hK lam hlam (bridgePi2 K) st .kb → (st + K) % 2 = 1)) ∧
  ((st ≤ 2 * bridgeT K - 1 → ∀ k : Fin (K - 1), st + walkCoord k > 2 * bridgeT K →
      bridgeOcc hK lam hlam (bridgePi2 K) st (.walk k) = 0) ∧
   (st ≤ 2 * bridgeT K - 1 → ∀ k : Fin (K - 1), (st + walkCoord k) % 2 = 0 → 2 ≤ walkCoord k →
      st + (2 * K - walkCoord k + 1) > 2 * bridgeT K - 1 →
      bridgeOcc hK lam hlam (bridgePi2 K) st (.walk k) = 0) ∧
   (st + K + 1 > 2 * bridgeT K - 1 → bridgeOcc hK lam hlam (bridgePi2 K) st .ka = 0) ∧
   (st + K > 2 * bridgeT K - 1 → bridgeOcc hK lam hlam (bridgePi2 K) st .kb = 0)) ∧
  ((∀ k : Fin (K - 1), (k.val = 0 → (st + 1) % 2 = 0) →
      bridgeT K + 1 ≤ waveOrigin2 K st (.walk k) →
      bridgeOcc hK lam hlam (bridgePi2 K) st (.walk k) ≤
        2 * bridgeRbot K lam * bridgeOcc hK lam hlam (bridgePi2 K) (waveOrigin2 K st (.walk k)) .bot) ∧
   (bridgeT K + 1 ≤ waveOrigin2 K st .ka →
      bridgeOcc hK lam hlam (bridgePi2 K) st .ka ≤
        2 * bridgeRbot K lam * bridgeOcc hK lam hlam (bridgePi2 K) (waveOrigin2 K st .ka) .bot) ∧
   (bridgeT K + 1 ≤ waveOrigin2 K st .kb →
      bridgeOcc hK lam hlam (bridgePi2 K) st .kb ≤
        2 * bridgeRbot K lam * bridgeOcc hK lam hlam (bridgePi2 K) (waveOrigin2 K st .kb) .bot))

lemma bridgeCovInv2_step_walk_right_zero {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (hinv : BridgeCovInv2 K hK lam hlam st) (k : Fin (K - 1))
    (hno : ¬ ((st + walkCoord k) % 2 = 0 ∧ st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K - 1)) :
    bridgeOcc hK lam hlam (bridgePi2 K) st (.walk k) *
      (bridgePi2 K).prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ (.walk k) 1 = 0 := by
  rw [bridgePi2_prob_walk_1 hK h1 h2 k]
  by_cases c1 : (st + walkCoord k) % 2 = 1 ∧ st + walkCoord k ≤ 2 * bridgeT K - 1
  · rw [if_pos c1, mul_zero]
  · rw [if_neg c1, if_neg hno]
    by_cases c3 : (st + walkCoord k) % 2 = 0 ∧ st + walkCoord k ≤ 2 * bridgeT K
    · rw [if_pos c3, mul_zero]
    · rw [if_neg c3]
      have hgt : st + walkCoord k > 2 * bridgeT K := by omega
      rw [hinv.2.2.2.2.1.1 h2 k hgt, zero_mul]

lemma bridgeCovInv2_step_walk_left_zero {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (hinv : BridgeCovInv2 K hK lam hlam st) (k : Fin (K - 1))
    (h2c : 2 ≤ walkCoord k) (heven : (st + walkCoord k) % 2 = 0) :
    bridgeOcc hK lam hlam (bridgePi2 K) st (.walk k) *
      (1 - (bridgePi2 K).prob ⟨st - 1, by unfold bridgeH; have := bridgeT_ge K hK; omega⟩ (.walk k) 1) = 0 := by
  by_cases hc2 : st + (2 * K - walkCoord k + 1) ≤ 2 * bridgeT K - 1
  · rw [bridgePi2_prob_walk_1 hK h1 h2 k, if_neg (by omega), if_pos ⟨heven, hc2⟩]
    ring
  · rw [hinv.2.2.2.2.1.2.1 h2 k heven h2c (by omega), zero_mul]

lemma bridgeCovInv2_step {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {st : ℕ} (h1 : bridgeT K + 1 ≤ st) (h2 : st ≤ 2 * bridgeT K - 1)
    (hinv : BridgeCovInv2 K hK lam hlam st) :
    BridgeCovInv2 K hK lam hlam (st + 1) := by
  have hTge := bridgeT_ge K hK
  have hr_pos := bridgeR_pos hK hlam
  have hrt_gt : bridgeR K lam < bridgeRtop K lam := bridgeR_lt_Rtop hK hlam
  have hrb_lt : bridgeRbot K lam < bridgeRtop K lam := bridgeRbot_lt_Rtop hK hlam
  have hrt_pos := bridgeRtop_pos hK hlam
  have hrb_pos := bridgeRbot_pos hK hlam
  have hi := hinv.1.1
  have hs := hinv.1.2.1
  have hd := hinv.1.2.2
  have hlt : st - 1 < bridgeH K := by unfold bridgeH; omega
  have hp_le1 : ∀ s a, (bridgePi2 K).prob ⟨st - 1, hlt⟩ s a ≤ 1 := by
    intro s a
    rw [← (bridgePi2 K).sum_one ⟨st - 1, hlt⟩ s]
    exact Finset.single_le_sum (fun x _ => (bridgePi2 K).nonneg ⟨st - 1, hlt⟩ s x) (Finset.mem_univ a)
  have hp_nn : ∀ s a, 0 ≤ (bridgePi2 K).prob ⟨st - 1, hlt⟩ s a :=
    fun s a => (bridgePi2 K).nonneg ⟨st - 1, hlt⟩ s a
  have hka_eq := bridgeOcc_p1_ka hK hlam (bridgePi2 K) h1 h2 hi hs hd
  have hkb_eq := bridgeOcc_p1_kb hK hlam (bridgePi2 K) h1 h2 hi hs hd
  have hlast_eq := bridgeOcc_p1_walk_last hK hlam (bridgePi2 K) h1 h2 hi hs hd
  have hwalk0_eq := bridgeOcc_p1_walk0 hK hlam (bridgePi2 K) h1 h2 hi hs hd
  have hka_le : bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) .ka ≤ 2 * bridgeRtop K lam := by
    rw [hka_eq]
    have hnn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st (.walk ⟨K - 2, by omega⟩)
    have hle := hinv.2.1.1 ⟨K - 2, by omega⟩
    nlinarith only [hnn, hle, hp_le1 (.walk ⟨K - 2, by omega⟩) 1]
  have hkb_le : bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) .kb ≤ 2 * bridgeRtop K lam := by
    rw [hkb_eq]; exact hinv.2.1.2.1
  have hka_par : bridgeT K + 2 ≤ st + 1 → 0 < bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) .ka →
      (st + 1 + K) % 2 = 0 := by
    intro _ hpos; rw [hka_eq] at hpos
    by_contra hne
    have hwc : walkCoord (K := K) ⟨K - 2, by omega⟩ = K - 1 := by unfold walkCoord; dsimp; omega
    have hno : ¬ ((st + walkCoord (K := K) ⟨K - 2, by omega⟩) % 2 = 0 ∧
        st + (2 * K - walkCoord (K := K) ⟨K - 2, by omega⟩ + 1) ≤ 2 * bridgeT K - 1) := by
      rw [hwc]; omega
    rw [bridgeCovInv2_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 2, by omega⟩ hno] at hpos
    exact lt_irrefl 0 hpos
  have hkb_par : bridgeT K + 3 ≤ st + 1 → 0 < bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) .kb →
      (st + 1 + K) % 2 = 1 := by
    intro h3 hpos; rw [hkb_eq] at hpos
    have hprev := hinv.2.2.2.1.1 (by omega) hpos
    omega
  have hka_zero : st + 1 + K + 1 > 2 * bridgeT K - 1 → bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) .ka = 0 := by
    intro hgt; rw [hka_eq]
    have hwc : walkCoord (K := K) ⟨K - 2, by omega⟩ = K - 1 := by unfold walkCoord; dsimp; omega
    exact bridgeCovInv2_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 2, by omega⟩ (by rw [hwc]; omega)
  have hkb_zero : st + 1 + K > 2 * bridgeT K - 1 → bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) .kb = 0 := by
    intro hgt; rw [hkb_eq]; exact hinv.2.2.2.2.1.2.2.1 (by omega)
  have hwalk_le : ∀ k : Fin (K - 1), bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) (.walk k) ≤ 2 * bridgeRtop K lam := by
    intro k
    have hklt := k.isLt
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk_eq, hwalk0_eq]
      by_cases hev : st % 2 = 0
      · have hev2 : (st + walkCoord (K := K) ⟨1, by omega⟩) % 2 = 0 := by
          unfold walkCoord; dsimp; omega
        rw [bridgeCovInv2_step_walk_left_zero hK hlam h1 h2 hinv ⟨1, by omega⟩
          (by unfold walkCoord; dsimp; omega) hev2, add_zero]
        have htop0 : (if st ≤ bridgeT K + bridgeHact K then
            if st % 2 = 1 then (bridgePi2 K).prob ⟨st - 1, hlt⟩ .top 1 * (2 * bridgeRtop K lam) else 0
          else if st % 2 = 1 then bridgeRtop K lam else 0) = 0 := by
          split_ifs <;> first | rfl | omega
        rw [htop0, mul_zero, zero_add]
        have hbot_le1 := bridgeOcc_le_one hK hlam (bridgePi2 K) st .bot
        have hbot_nn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st .bot
        split_ifs
        · have h1' : (bridgePi2 K).prob ⟨st - 1, hlt⟩ .bot 1 * (2 * bridgeRbot K lam) ≤ 2 * bridgeRtop K lam := by
            nlinarith only [hp_le1 .bot 1, hrb_lt, hrb_pos, hrt_pos]
          nlinarith only [h1', hbot_le1, hbot_nn, hrt_pos]
        · nlinarith only [hbot_le1, hbot_nn, hrb_lt, hrb_pos, hrt_pos]
      · have hodd : st % 2 = 1 := by omega
        have hbot0 : (if st ≤ bridgeT K + bridgeHact K then
            if st % 2 = 0 then (bridgePi2 K).prob ⟨st - 1, hlt⟩ .bot 1 * (2 * bridgeRbot K lam) else 0
          else if st % 2 = 0 then bridgeRbot K lam else 0) = 0 := by
          have hno : ¬ st % 2 = 0 := by omega
          simp [hno]
        rw [hbot0, mul_zero, add_zero]
        by_cases hact : st ≤ bridgeT K + bridgeHact K
        · rw [if_pos hact, if_pos hodd]
          have hpt := bridgePi2_prob_p1_top hK h1 h2 hlt
          rw [if_pos ⟨hact, hodd⟩] at hpt
          have hpt1 : (bridgePi2 K).prob ⟨st - 1, hlt⟩ .top 1 = 0 := by
            rw [congrFun hpt 1]; simp [detAct]
          rw [hpt1, zero_mul, mul_zero, zero_add]
          have hnn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st (.walk ⟨1, by omega⟩)
          have hle := hinv.2.1.1 ⟨1, by omega⟩
          nlinarith only [hnn, hle, hp_nn (.walk ⟨1, by omega⟩) 1]
        · rw [if_neg hact, if_pos hodd]
          have hwo_eq : waveOrigin2 K st (.walk ⟨1, by omega⟩) = st - (2 * K - 1) := by
            unfold waveOrigin2 walkCoord; dsimp only; rw [if_neg (by omega)]; omega
          have hwo_ge : bridgeT K + 1 ≤ waveOrigin2 K st (.walk ⟨1, by omega⟩) := by
            rw [hwo_eq]; unfold bridgeHact at hact
            have hKsq : 2 * K ≤ 2 * K * K := by nlinarith only [hK]
            omega
          have hw_wo := hinv.2.2.2.2.2.1 ⟨1, by omega⟩ (fun hz => by dsimp at hz; omega) hwo_ge
          rw [hwo_eq] at hw_wo
          have hdisj := bridge_occ_bot_top_disjoint hK hlam (bridgePi2 K) (st1 := st - (2 * K - 1))
            (st2 := st) (by rw [← hwo_eq]; exact hwo_ge) (by omega) (by omega) (by omega)
          have htop_nn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st .top
          have hbot_nn := bridgeOcc_nonneg hK hlam (bridgePi2 K) (st - (2 * K - 1)) .bot
          have hw1_nn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st (.walk ⟨1, by omega⟩)
          have hw1_le : bridgeOcc hK lam hlam (bridgePi2 K) st (.walk ⟨1, by omega⟩) *
              (1 - (bridgePi2 K).prob ⟨st - 1, hlt⟩ (.walk ⟨1, by omega⟩) 1) ≤
              bridgeOcc hK lam hlam (bridgePi2 K) st (.walk ⟨1, by omega⟩) := by
            nlinarith only [hw1_nn, hp_nn (.walk ⟨1, by omega⟩) 1]
          nlinarith only [hw1_le, hw_wo, hdisj, htop_nn, hbot_nn, hrb_lt, hrt_pos]
    · by_cases hklast : k.val + 1 < K - 1
      · rw [bridgeOcc_p1_walk_mid hK hlam (bridgePi2 K) h1 h2 hi hs hd k (by omega) hklast]
        by_cases hev : (st + 1 + walkCoord k) % 2 = 0
        · have hev_r : (st + walkCoord (K := K) ⟨k.val + 1, hklast⟩) % 2 = 0 := by
            unfold walkCoord at hev ⊢; dsimp only; omega
          rw [bridgeCovInv2_step_walk_left_zero hK hlam h1 h2 hinv ⟨k.val + 1, hklast⟩
            (by unfold walkCoord; dsimp; omega) hev_r, add_zero]
          have hnn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st (.walk ⟨k.val - 1, by omega⟩)
          have hle := hinv.2.1.1 ⟨k.val - 1, by omega⟩
          nlinarith only [hnn, hle, hp_le1 (.walk ⟨k.val - 1, by omega⟩) 1]
        · have hodd_l : ¬ ((st + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 0 ∧
              st + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K - 1) := by
            unfold walkCoord at hev ⊢; dsimp only; omega
          rw [bridgeCovInv2_step_walk_right_zero hK hlam h1 h2 hinv ⟨k.val - 1, by omega⟩ hodd_l, zero_add]
          have hnn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st (.walk ⟨k.val + 1, hklast⟩)
          have hle := hinv.2.1.1 ⟨k.val + 1, hklast⟩
          nlinarith only [hnn, hle, hp_nn (.walk ⟨k.val + 1, hklast⟩) 1]
      · have hk_eq : k = ⟨K - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hk_eq, hlast_eq]
        by_cases hst1 : st = bridgeT K + 1
        · have hbase := hinv.2.2.1.1 hst1
          rw [hbase.1 ⟨K - 3, by omega⟩, hbase.2.2]
          nlinarith only [hr_pos, hrt_gt, hp_le1 (.walk ⟨K - 3, by omega⟩) 1]
        · by_cases hst2 : st = bridgeT K + 2
          · have hbase := hinv.2.2.1.2 hst2
            rw [hbase.2]
            have hnn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st (.walk ⟨K - 3, by omega⟩)
            nlinarith only [hbase.1, hnn, hr_pos, hrt_gt, hp_le1 (.walk ⟨K - 3, by omega⟩) 1]
          · have hge3 : bridgeT K + 3 ≤ st := by omega
            by_cases hpar : (st + K) % 2 = 0
            · have hkb0 : bridgeOcc hK lam hlam (bridgePi2 K) st .kb = 0 := by
                by_contra hne
                have hpos : 0 < bridgeOcc hK lam hlam (bridgePi2 K) st .kb :=
                  lt_of_le_of_ne (bridgeOcc_nonneg hK hlam _ _ _) (Ne.symm hne)
                have := hinv.2.2.2.1.2 hge3 hpos; omega
              rw [hkb0, add_zero]
              have hnn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st (.walk ⟨K - 3, by omega⟩)
              have hle := hinv.2.1.1 ⟨K - 3, by omega⟩
              nlinarith only [hnn, hle, hp_le1 (.walk ⟨K - 3, by omega⟩) 1]
            · have hno : ¬ ((st + walkCoord (K := K) ⟨K - 3, by omega⟩) % 2 = 0 ∧
                  st + (2 * K - walkCoord (K := K) ⟨K - 3, by omega⟩ + 1) ≤ 2 * bridgeT K - 1) := by
                unfold walkCoord; dsimp only; omega
              rw [bridgeCovInv2_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 3, by omega⟩ hno, zero_add]
              exact hinv.2.1.2.2
  have hearly2 : st + 1 = bridgeT K + 2 →
      bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) (.walk ⟨K - 3, by omega⟩) ≤ bridgeR K lam ∧
      bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) .kb = bridgeR K lam / 2 := by
    intro hst2
    have hst1 : st = bridgeT K + 1 := by omega
    have hbase := hinv.2.2.1.1 hst1
    refine ⟨?_, by rw [hkb_eq, hbase.2.1]⟩
    have hm1 : 1 ≤ (⟨K - 3, by omega⟩ : Fin (K - 1)).val := by dsimp; omega
    have hm2 : (⟨K - 3, by omega⟩ : Fin (K - 1)).val + 1 < K - 1 := by dsimp; omega
    rw [bridgeOcc_p1_walk_mid hK hlam (bridgePi2 K) h1 h2 hi hs hd ⟨K - 3, by omega⟩ hm1 hm2]
    by_cases hev : (st + 1 + walkCoord (K := K) ⟨K - 3, by omega⟩) % 2 = 0
    · have hev_r : (st + walkCoord (K := K) ⟨(⟨K - 3, by omega⟩ : Fin (K - 1)).val + 1, hm2⟩) % 2 = 0 := by
        unfold walkCoord at hev ⊢; dsimp only at hev ⊢; omega
      have h2c_r : 2 ≤ walkCoord (K := K) ⟨(⟨K - 3, by omega⟩ : Fin (K - 1)).val + 1, hm2⟩ := by
        unfold walkCoord; dsimp only; omega
      rw [bridgeCovInv2_step_walk_left_zero hK hlam h1 h2 hinv _ h2c_r hev_r, add_zero, hbase.1 _]
      nlinarith only [hr_pos, hp_le1 (.walk ⟨(⟨K - 3, by omega⟩ : Fin (K - 1)).val - 1, by omega⟩) 1]
    · have hodd_l : ¬ ((st + walkCoord (K := K) ⟨(⟨K - 3, by omega⟩ : Fin (K - 1)).val - 1, by omega⟩) % 2 = 0 ∧
          st + (2 * K - walkCoord (K := K) ⟨(⟨K - 3, by omega⟩ : Fin (K - 1)).val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K - 1) := by
        unfold walkCoord at hev ⊢; dsimp only at hev ⊢; omega
      rw [bridgeCovInv2_step_walk_right_zero hK hlam h1 h2 hinv _ hodd_l, zero_add, hbase.1 _]
      nlinarith only [hr_pos, hp_nn (.walk ⟨(⟨K - 3, by omega⟩ : Fin (K - 1)).val + 1, hm2⟩) 1]
  have hzero_a : st + 1 ≤ 2 * bridgeT K - 1 → ∀ k : Fin (K - 1), st + 1 + walkCoord k > 2 * bridgeT K →
      bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) (.walk k) = 0 := by
    intro hle k hgt
    have hklt := k.isLt
    have hk1 : 1 ≤ k.val := by unfold walkCoord at hgt; omega
    by_cases hklast : k.val + 1 < K - 1
    · rw [bridgeOcc_p1_walk_mid hK hlam (bridgePi2 K) h1 h2 hi hs hd k hk1 hklast]
      have hno : ¬ ((st + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 0 ∧
          st + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K - 1) := by
        unfold walkCoord at hgt ⊢; dsimp only; omega
      rw [bridgeCovInv2_step_walk_right_zero hK hlam h1 h2 hinv ⟨k.val - 1, by omega⟩ hno, zero_add]
      rw [hinv.2.2.2.2.1.1 h2 ⟨k.val + 1, hklast⟩ (by unfold walkCoord at hgt ⊢; dsimp only; omega), zero_mul]
    · have hk_eq : k = ⟨K - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq, hlast_eq]
      rw [hk_eq] at hgt
      have hno : ¬ ((st + walkCoord (K := K) ⟨K - 3, by omega⟩) % 2 = 0 ∧
          st + (2 * K - walkCoord (K := K) ⟨K - 3, by omega⟩ + 1) ≤ 2 * bridgeT K - 1) := by
        unfold walkCoord at hgt ⊢; dsimp only at hgt ⊢; omega
      rw [bridgeCovInv2_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 3, by omega⟩ hno, zero_add]
      exact hinv.2.2.2.2.1.2.2.2 (by unfold walkCoord at hgt; dsimp only at hgt; omega)
  have hzero_b : st + 1 ≤ 2 * bridgeT K - 1 → ∀ k : Fin (K - 1),
      (st + 1 + walkCoord k) % 2 = 0 → 2 ≤ walkCoord k →
      st + 1 + (2 * K - walkCoord k + 1) > 2 * bridgeT K - 1 →
      bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) (.walk k) = 0 := by
    intro hle k hev h2c hgt
    have hklt := k.isLt
    have hk1 : 1 ≤ k.val := by unfold walkCoord at h2c; omega
    by_cases hklast : k.val + 1 < K - 1
    · rw [bridgeOcc_p1_walk_mid hK hlam (bridgePi2 K) h1 h2 hi hs hd k hk1 hklast]
      have hno : ¬ ((st + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 0 ∧
          st + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K - 1) := by
        unfold walkCoord at hgt ⊢; dsimp only; omega
      rw [bridgeCovInv2_step_walk_right_zero hK hlam h1 h2 hinv ⟨k.val - 1, by omega⟩ hno, zero_add]
      exact bridgeCovInv2_step_walk_left_zero hK hlam h1 h2 hinv ⟨k.val + 1, hklast⟩
        (by unfold walkCoord; dsimp only; omega)
        (by unfold walkCoord at hev ⊢; dsimp only; omega)
    · have hk_eq : k = ⟨K - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq, hlast_eq]
      rw [hk_eq] at hev hgt
      have hno : ¬ ((st + walkCoord (K := K) ⟨K - 3, by omega⟩) % 2 = 0 ∧
          st + (2 * K - walkCoord (K := K) ⟨K - 3, by omega⟩ + 1) ≤ 2 * bridgeT K - 1) := by
        unfold walkCoord at hgt ⊢; dsimp only at hgt ⊢; omega
      rw [bridgeCovInv2_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 3, by omega⟩ hno, zero_add]
      have hge3 : bridgeT K + 3 ≤ st := by
        unfold walkCoord at hgt; dsimp only at hgt
        unfold bridgeT bridgeHact bridgeHbuf at hgt ⊢
        have hKsq : 2 * K + 6 ≤ 2 * K * K := by nlinarith only [hK]
        omega
      by_contra hne
      have hpos : 0 < bridgeOcc hK lam hlam (bridgePi2 K) st .kb :=
        lt_of_le_of_ne (bridgeOcc_nonneg hK hlam _ _ _) (Ne.symm hne)
      have hpar := hinv.2.2.2.1.2 hge3 hpos
      unfold walkCoord at hev; dsimp only at hev; omega
  have hwo_ka : bridgeT K + 1 ≤ waveOrigin2 K (st + 1) .ka →
      bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) .ka ≤
        2 * bridgeRbot K lam * bridgeOcc hK lam hlam (bridgePi2 K) (waveOrigin2 K (st + 1) .ka) .bot := by
    intro hwo; rw [hka_eq]
    by_cases hev : (st + walkCoord (K := K) ⟨K - 2, by omega⟩) % 2 = 0
    · have hwo_eq : waveOrigin2 K (st + 1) .ka = waveOrigin2 K st (.walk ⟨K - 2, by omega⟩) := by
        unfold waveOrigin2; dsimp only; rw [if_pos hev]; unfold walkCoord; dsimp only; omega
      rw [hwo_eq]
      have hprev := hinv.2.2.2.2.2.1 ⟨K - 2, by omega⟩ (fun hz => by dsimp at hz; omega)
        (by rw [← hwo_eq]; exact hwo)
      have hnn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st (.walk ⟨K - 2, by omega⟩)
      nlinarith only [hprev, hnn, hp_le1 (.walk ⟨K - 2, by omega⟩) 1]
    · rw [bridgeCovInv2_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 2, by omega⟩ (by omega)]
      exact mul_nonneg (by linarith only [hrb_pos]) (bridgeOcc_nonneg hK hlam _ _ _)
  have hwo_kb : bridgeT K + 1 ≤ waveOrigin2 K (st + 1) .kb →
      bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) .kb ≤
        2 * bridgeRbot K lam * bridgeOcc hK lam hlam (bridgePi2 K) (waveOrigin2 K (st + 1) .kb) .bot := by
    intro hwo; rw [hkb_eq]
    have hwo_eq : waveOrigin2 K (st + 1) .kb = waveOrigin2 K st .ka := by
      unfold waveOrigin2; dsimp only; omega
    rw [hwo_eq]; exact hinv.2.2.2.2.2.2.1 (by rw [← hwo_eq]; exact hwo)
  have hwo_walk : ∀ k : Fin (K - 1), (k.val = 0 → (st + 1 + 1) % 2 = 0) →
      bridgeT K + 1 ≤ waveOrigin2 K (st + 1) (.walk k) →
      bridgeOcc hK lam hlam (bridgePi2 K) (st + 1) (.walk k) ≤
        2 * bridgeRbot K lam * bridgeOcc hK lam hlam (bridgePi2 K) (waveOrigin2 K (st + 1) (.walk k)) .bot := by
    intro k hk0_par hwo
    have hklt := k.isLt
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      have hev : st % 2 = 0 := by have := hk0_par hk0; omega
      rw [hk_eq]
      have hwo_eq : waveOrigin2 K (st + 1) (.walk ⟨0, by omega⟩) = st := by
        unfold waveOrigin2 walkCoord; dsimp only; rw [if_pos (by omega)]; omega
      rw [hwo_eq, hwalk0_eq]
      rw [bridgeCovInv2_step_walk_left_zero hK hlam h1 h2 hinv ⟨1, by omega⟩
        (by unfold walkCoord; dsimp; omega) (by unfold walkCoord; dsimp; omega), add_zero]
      have htop0 : (if st ≤ bridgeT K + bridgeHact K then
          if st % 2 = 1 then (bridgePi2 K).prob ⟨st - 1, hlt⟩ .top 1 * (2 * bridgeRtop K lam) else 0
        else if st % 2 = 1 then bridgeRtop K lam else 0) = 0 := by
        split_ifs <;> first | rfl | omega
      rw [htop0, mul_zero, zero_add]
      have hbot_nn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st .bot
      split_ifs
      · have h1' : (bridgePi2 K).prob ⟨st - 1, hlt⟩ .bot 1 * (2 * bridgeRbot K lam) ≤ 2 * bridgeRbot K lam := by
          nlinarith only [hp_le1 .bot 1, hrb_pos]
        nlinarith only [h1', hbot_nn, hrb_pos]
      · nlinarith only [hbot_nn, hrb_pos]
    · by_cases hklast : k.val + 1 < K - 1
      · rw [bridgeOcc_p1_walk_mid hK hlam (bridgePi2 K) h1 h2 hi hs hd k (by omega) hklast]
        by_cases hev : (st + 1 + walkCoord k) % 2 = 0
        · rw [bridgeCovInv2_step_walk_left_zero hK hlam h1 h2 hinv ⟨k.val + 1, hklast⟩
            (by unfold walkCoord; dsimp; omega)
            (by unfold walkCoord at hev ⊢; dsimp only; omega), add_zero]
          have hwo_eq : waveOrigin2 K (st + 1) (.walk k) = waveOrigin2 K st (.walk ⟨k.val - 1, by omega⟩) := by
            unfold waveOrigin2 walkCoord at hev ⊢; dsimp only
            rw [if_pos hev, if_pos (by omega)]; omega
          rw [hwo_eq]
          have hprev := hinv.2.2.2.2.2.1 ⟨k.val - 1, by omega⟩
            (fun hz => by dsimp at hz; unfold walkCoord at hev; omega) (by rw [← hwo_eq]; exact hwo)
          have hnn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st (.walk ⟨k.val - 1, by omega⟩)
          nlinarith only [hprev, hnn, hp_le1 (.walk ⟨k.val - 1, by omega⟩) 1]
        · have hodd_l : ¬ ((st + walkCoord (K := K) ⟨k.val - 1, by omega⟩) % 2 = 0 ∧
              st + (2 * K - walkCoord (K := K) ⟨k.val - 1, by omega⟩ + 1) ≤ 2 * bridgeT K - 1) := by
            unfold walkCoord at hev ⊢; dsimp only; omega
          rw [bridgeCovInv2_step_walk_right_zero hK hlam h1 h2 hinv ⟨k.val - 1, by omega⟩ hodd_l, zero_add]
          have hwo_eq : waveOrigin2 K (st + 1) (.walk k) = waveOrigin2 K st (.walk ⟨k.val + 1, hklast⟩) := by
            unfold waveOrigin2 walkCoord at hev ⊢; dsimp only
            rw [if_neg hev, if_neg (by omega)]; omega
          rw [hwo_eq]
          have hprev := hinv.2.2.2.2.2.1 ⟨k.val + 1, hklast⟩
            (fun hz => by dsimp at hz; omega) (by rw [← hwo_eq]; exact hwo)
          have hnn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st (.walk ⟨k.val + 1, hklast⟩)
          nlinarith only [hprev, hnn, hp_nn (.walk ⟨k.val + 1, hklast⟩) 1]
      · have hk_eq : k = ⟨K - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hk_eq, hlast_eq]
        rw [hk_eq] at hwo
        by_cases hev : (st + 1 + walkCoord (K := K) ⟨K - 2, by omega⟩) % 2 = 0
        · have hwo_eq : waveOrigin2 K (st + 1) (.walk ⟨K - 2, by omega⟩) =
              waveOrigin2 K st (.walk ⟨K - 3, by omega⟩) := by
            unfold waveOrigin2 walkCoord at hev ⊢; dsimp only at hev ⊢
            rw [if_pos hev, if_pos (by omega)]; omega
          have hge3 : bridgeT K + 3 ≤ st := by
            unfold waveOrigin2 walkCoord at hev hwo; dsimp only at hev hwo
            rw [if_pos hev] at hwo; omega
          have hkb0 : bridgeOcc hK lam hlam (bridgePi2 K) st .kb = 0 := by
            by_contra hne
            have hpos : 0 < bridgeOcc hK lam hlam (bridgePi2 K) st .kb :=
              lt_of_le_of_ne (bridgeOcc_nonneg hK hlam _ _ _) (Ne.symm hne)
            have hpar := hinv.2.2.2.1.2 hge3 hpos
            unfold walkCoord at hev; dsimp only at hev; omega
          rw [hkb0, add_zero, hwo_eq]
          have hprev := hinv.2.2.2.2.2.1 ⟨K - 3, by omega⟩
            (fun hz => by dsimp at hz; omega) (by rw [← hwo_eq]; exact hwo)
          have hnn := bridgeOcc_nonneg hK hlam (bridgePi2 K) st (.walk ⟨K - 3, by omega⟩)
          nlinarith only [hprev, hnn, hp_le1 (.walk ⟨K - 3, by omega⟩) 1]
        · have hwo_eq : waveOrigin2 K (st + 1) (.walk ⟨K - 2, by omega⟩) = waveOrigin2 K st .kb := by
            unfold waveOrigin2 walkCoord at hev ⊢; dsimp only at hev ⊢
            rw [if_neg hev]; omega
          have hodd_l : ¬ ((st + walkCoord (K := K) ⟨K - 3, by omega⟩) % 2 = 0 ∧
              st + (2 * K - walkCoord (K := K) ⟨K - 3, by omega⟩ + 1) ≤ 2 * bridgeT K - 1) := by
            unfold walkCoord at hev ⊢; dsimp only at hev ⊢; omega
          rw [bridgeCovInv2_step_walk_right_zero hK hlam h1 h2 hinv ⟨K - 3, by omega⟩ hodd_l, zero_add, hwo_eq]
          exact hinv.2.2.2.2.2.2.2 (by rw [← hwo_eq]; exact hwo)
  refine ⟨bridgeOcc_p1_inactive hK hlam (bridgePi2 K) h1 h2 hi hs hd,
          ⟨hwalk_le, hka_le, hkb_le⟩,
          ⟨fun h => by omega, hearly2⟩,
          ⟨hka_par, hkb_par⟩,
          ⟨hzero_a, hzero_b, hka_zero, hkb_zero⟩,
          ⟨hwo_walk, hwo_ka, hwo_kb⟩⟩

lemma bridgeOcc_pi2_phase1_spec {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    ∀ st, bridgeT K + 1 ≤ st → st ≤ 2 * bridgeT K → BridgeCovInv2 K hK lam hlam st := by
  have hTge := bridgeT_ge K hK
  have hr_pos := bridgeR_pos hK hlam
  have hrt_gt := bridgeR_lt_Rtop hK hlam
  intro st h1 h2
  induction st with
  | zero => omega
  | succ m ih =>
    by_cases hbase : m + 1 = bridgeT K + 1
    · rw [hbase]
      have hst1 := bridgeOcc_pi2_stageT1 hK hlam
      have hT_big : 2 * K + 2 < bridgeT K := by
        unfold bridgeT bridgeHact bridgeHbuf; nlinarith only [hK]
      refine ⟨⟨by rw [hst1], by rw [hst1], by rw [hst1]⟩,
              ⟨fun k => by rw [hst1]; linarith only [hr_pos, hrt_gt],
               by rw [hst1]; linarith only [hr_pos, hrt_gt],
               by rw [hst1]; linarith only [hr_pos, hrt_gt]⟩,
              ⟨fun _ => ⟨fun k => hst1 (.walk k), hst1 .ka, hst1 .kb⟩, fun h => by omega⟩,
              ⟨fun h => by omega, fun h => by omega⟩,
              ⟨fun _ k hgt => by unfold walkCoord at hgt; have := k.isLt; omega,
               fun _ k _ _ hgt => by unfold walkCoord at hgt; omega,
               fun hgt => by omega, fun hgt => by omega⟩,
              ⟨fun k _ hwo => by
                unfold waveOrigin2 walkCoord at hwo; dsimp only at hwo
                have := k.isLt; split_ifs at hwo <;> omega,
               fun hwo => by unfold waveOrigin2 at hwo; dsimp only at hwo; omega,
               fun hwo => by unfold waveOrigin2 at hwo; dsimp only at hwo; omega⟩⟩
    · exact bridgeCovInv2_step hK hlam (by omega) (by omega) (ih (by omega) (by omega))

-- Phase 2 exact occupancy for any policy π

lemma bridgeOcc_phase2_exact {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (hi : bridgeOcc hK lam hlam π (2 * bridgeT K) .init = 0)
    (hs : bridgeOcc hK lam hlam π (2 * bridgeT K) .stuck = 0)
    (hd : bridgeOcc hK lam hlam π (2 * bridgeT K) .dummy = 0) :
    ∀ st, 2 * bridgeT K + 1 ≤ st → st ≤ 3 * bridgeT K →
      (∀ s' : BridgeState K,
        bridgeOcc hK lam hlam π st s' =
          match s' with
          | .top => bridgeOcc hK lam hlam π (2 * bridgeT K) .top
          | .bot => bridgeOcc hK lam hlam π (2 * bridgeT K) .bot
          | .stuck =>
              (∑ k : Fin (K - 1), bridgeOcc hK lam hlam π (2 * bridgeT K) (.walk k)) +
              bridgeOcc hK lam hlam π (2 * bridgeT K) .ka +
              bridgeOcc hK lam hlam π (2 * bridgeT K) .kb
          | _ => 0) := by
  have hTge := bridgeT_ge K hK
  intro st h1 h2
  induction st with
  | zero => omega
  | succ m ih =>
    intro s'
    by_cases hbase : m = 2 * bridgeT K
    · subst hbase
      rw [bridgeOcc_succ hK hlam π (by omega) (by unfold bridgeH; omega), bridgeState_sum, hi, hs, hd]
      simp_rw [bridgeP_stage2T hK lam ⟨2 * bridgeT K - 1, by unfold bridgeH; omega⟩ (by dsimp; omega)]
      simp_rw [sum_prob_mul_const]
      cases s' with
      | stuck => simp [dirac]; ring
      | _ => simp [dirac]
    · rw [bridgeOcc_succ hK hlam π (by omega) (by unfold bridgeH; omega)]
      simp_rw [bridgeP_phase2 hK lam ⟨m - 1, by unfold bridgeH; omega⟩ (by dsimp; omega),
               sum_prob_mul_const, ih (by omega) (by omega)]
      rw [bridgeState_sum]
      cases s' <;> simp [dirac]

-- Shared arithmetic wrapper proving Lemma 2.4 for any policy satisfying the walk/phase bounds

lemma lemma2_4_cov_from_bounds {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {Cscale : ℝ} (hC : 1 ≤ Cscale)
    (π : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3))
    (hact2 : ∀ (h : Fin (bridgeH K)) (s : BridgeState K), π.prob h s 2 = 0)
    (hp0_prob : ∀ (h : Fin (bridgeH K)) (s : BridgeState K) (a : Fin 3),
      2 ≤ h.val + 1 → h.val + 1 ≤ bridgeT K → a ≠ 2 → π.prob h s a = 1 / 2)
    (hp0_occ : ∀ (h : Fin (bridgeH K)) (s : BridgeState K),
      2 ≤ h.val + 1 → h.val + 1 ≤ bridgeT K → s ≠ .top → s ≠ .bot →
        bridgeOcc hK lam hlam π (h.val + 1) s = 0)
    (hp1_inact : ∀ st, bridgeT K + 1 ≤ st → st ≤ 2 * bridgeT K →
      bridgeOcc hK lam hlam π st .init = 0 ∧
      bridgeOcc hK lam hlam π st .stuck = 0 ∧
      bridgeOcc hK lam hlam π st .dummy = 0)
    (hp1_walk : ∀ st, bridgeT K + 1 ≤ st → st ≤ 2 * bridgeT K →
      (∀ k : Fin (K - 1), bridgeOcc hK lam hlam π st (.walk k) ≤ 2 * bridgeRtop K lam) ∧
      bridgeOcc hK lam hlam π st .ka ≤ 2 * bridgeRtop K lam ∧
      bridgeOcc hK lam hlam π st .kb ≤ 2 * bridgeRtop K lam)
    (hp1_tie_top : ∀ (h : Fin (bridgeH K)) (a : Fin 3),
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K → (h.val + 1) % 2 = 0 → a ≠ 2 →
      π.prob h .top a = 1 / 2)
    (hp1_tie_bot : ∀ (h : Fin (bridgeH K)) (a : Fin 3),
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K → (h.val + 1) % 2 = 1 → a ≠ 2 →
      π.prob h .bot a = 1 / 2)
    (hp1_tie_kakb : ∀ (h : Fin (bridgeH K)) (s : BridgeState K) (a : Fin 3),
      bridgeT K + 1 ≤ h.val + 1 → h.val + 1 ≤ 2 * bridgeT K → (s = .ka ∨ s = .kb) → a ≠ 2 →
      π.prob h s a = 1 / 2)
    (hp2_prob : ∀ (h : Fin (bridgeH K)) (s : BridgeState K) (a : Fin 3),
      2 * bridgeT K + 1 ≤ h.val + 1 → a ≠ 2 → π.prob h s a = 1 / 2) :
    HasCoverage .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC) π ((32 / 7 : ℝ) * Cscale) := by
  have hTge := bridgeT_ge K hK
  have hCpos : (0 : ℝ) < Cscale := by linarith only [hC]
  have hCne : Cscale ≠ 0 := by linarith only [hCpos]
  have hr_pos := bridgeR_pos hK hlam
  have hr_le : bridgeR K lam ≤ 1 / 32 := bridgeR_le_32 hK hlam
  have h78 : (7 / 8 : ℝ) ≤ 1 - (K : ℝ) * bridgeR K lam := bridge_one_sub_KR_ge hK hlam
  have h2rt : 2 * bridgeRtop K lam ≤ (16 / 7 : ℝ) * bridgeR K lam := by
    have := bridgeRtop_le hK hlam; linarith only [this]
  have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨by linarith only [hCpos], ?_⟩
  intro h s a
  rw [occSA_markov_eq, occSA_markov_eq, lemma2_1_mu_stationarity hK hlam hC h s]
  have hst_le : h.val + 1 ≤ bridgeH K := h.isLt
  have hocc_eq : occState .init (bridgeTrans K hK lam hlam) π.toHist h s =
      bridgeOcc hK lam hlam π (h.val + 1) s := by
    rw [bridgeOcc_eq hK hlam π hst_le]
    congr 1
  rw [hocc_eq]
  have hocc_nn := bridgeOcc_nonneg hK hlam π (h.val + 1) s
  have hocc_le1 := bridgeOcc_le_one hK hlam π (h.val + 1) s
  have hp_le1 : π.prob h s a ≤ 1 := by
    rw [← π.sum_one h s]
    exact Finset.single_le_sum (fun x _ => π.nonneg h s x) (Finset.mem_univ a)
  have hmu_nn : 0 ≤ (bridgeMu K Cscale hC).prob h s a := (bridgeMu K Cscale hC).nonneg h s a
  have hmu_occ_nn : 0 ≤ bridgeMuTargetOcc K lam Cscale (h.val + 1) s := by
    rw [← lemma2_1_mu_stationarity hK hlam hC h s]
    exact occState_nonneg _ _ _ _ _
  by_cases ha2 : a = 2
  · rw [ha2, hact2 h s, mul_zero]
    exact mul_nonneg (by linarith only [hCpos]) (mul_nonneg hmu_occ_nn (by rw [← ha2]; exact hmu_nn))
  · have ha01 : a = 0 ∨ a = 1 := by fin_cases a <;> simp at ha2 ⊢
    by_cases h1 : h.val + 1 = 1
    · have hh0 : h.val = 0 := by omega
      have hmu_p : (bridgeMu K Cscale hC).prob h s a = 1 / (2 * Cscale) := by
        unfold bridgeMu; dsimp only; rw [if_pos hh0]
        rcases ha01 with rfl | rfl <;> simp
      rw [h1, bridgeOcc_stage1 hK hlam π s, hmu_p]
      unfold bridgeMuTargetOcc; rw [if_pos rfl]
      by_cases hs0 : s = .init
      · rw [if_pos hs0, one_mul, one_mul]
        have hrhs : (32 / 7 : ℝ) * Cscale * (1 / (2 * Cscale)) = 16 / 7 := by field_simp; ring
        rw [hrhs]; linarith only [hp_le1]
      · rw [if_neg hs0, zero_mul, zero_mul, mul_zero]
    · have hhpos : h.val ≠ 0 := by omega
      have hmu_p : (bridgeMu K Cscale hC).prob h s a = 1 / 2 := by
        unfold bridgeMu; dsimp only; rw [if_neg hhpos]
        rcases ha01 with rfl | rfl <;> simp
      rw [hmu_p]
      by_cases hp0 : h.val + 1 ≤ bridgeT K
      · rw [bridgeMuTargetOcc_phase0 lam Cscale (by omega) hp0 s]
        by_cases htb : s = .top ∨ s = .bot
        · rcases htb with rfl | rfl
          · rw [hp0_prob h .top a (by omega) hp0 ha2]
            have hrhs : (32 / 7 : ℝ) * Cscale * (1 / Cscale / 2 * (1 / 2)) = 8 / 7 := by
              field_simp; ring
            rw [hrhs]; linarith only [hocc_le1]
          · rw [hp0_prob h .bot a (by omega) hp0 ha2]
            have hrhs : (32 / 7 : ℝ) * Cscale * (1 / Cscale / 2 * (1 / 2)) = 8 / 7 := by
              field_simp; ring
            rw [hrhs]; linarith only [hocc_le1]
        · push_neg at htb
          rw [hp0_occ h s (by omega) hp0 htb.1 htb.2, zero_mul]
          have hnn : 0 ≤ bridgeMuTargetOcc K lam Cscale (h.val + 1) s := hmu_occ_nn
          rw [bridgeMuTargetOcc_phase0 lam Cscale (by omega) hp0 s] at hnn
          exact mul_nonneg (by linarith only [hCpos]) (mul_nonneg hnn (by norm_num))
      · by_cases hp1 : h.val + 1 ≤ 2 * bridgeT K
        · rw [bridgeMuTargetOcc_phase1 lam Cscale (by omega) hp1 s]
          have hinact := hp1_inact (h.val + 1) (by omega) hp1
          have hwalk := hp1_walk (h.val + 1) (by omega) hp1
          cases s with
          | init => rw [hinact.1, zero_mul]; simp
          | stuck => rw [hinact.2.1, zero_mul]; simp
          | dummy =>
            rw [hinact.2.2, zero_mul]
            have h1sub : 0 ≤ 1 - 1 / Cscale := by
              have : 1 / Cscale ≤ 1 := by rw [div_le_one hCpos]; exact hC
              linarith only [this]
            nlinarith only [hCpos, h1sub]
          | top =>
            dsimp only
            by_cases hodd : (h.val + 1) % 2 = 1
            · rw [if_pos hodd]
              have hrhs : (32 / 7 : ℝ) * Cscale *
                  (1 / Cscale * (1 - (K : ℝ) * bridgeR K lam) / 2 * (1 / 2)) =
                  (8 / 7 : ℝ) * (1 - (K : ℝ) * bridgeR K lam) := by field_simp; ring
              rw [hrhs]
              nlinarith only [hocc_le1, hocc_nn, hp_le1, h78]
            · rw [if_neg hodd, hp1_tie_top h a (by omega) hp1 (by omega) ha2]
              have hrhs : (32 / 7 : ℝ) * Cscale *
                  (1 / Cscale * (1 - (K : ℝ) * bridgeR K lam - bridgeR K lam) / 2 * (1 / 2)) =
                  (8 / 7 : ℝ) * (1 - (K : ℝ) * bridgeR K lam - bridgeR K lam) := by field_simp; ring
              rw [hrhs]
              linarith only [hocc_le1, h78, hr_le]
          | bot =>
            dsimp only
            by_cases hodd : (h.val + 1) % 2 = 1
            · rw [if_pos hodd, hp1_tie_bot h a (by omega) hp1 hodd ha2]
              have hrhs : (32 / 7 : ℝ) * Cscale *
                  (1 / Cscale * (1 - (K : ℝ) * bridgeR K lam) / 2 * (1 / 2)) =
                  (8 / 7 : ℝ) * (1 - (K : ℝ) * bridgeR K lam) := by field_simp; ring
              rw [hrhs]
              linarith only [hocc_le1, h78]
            · rw [if_neg hodd]
              have hrhs : (32 / 7 : ℝ) * Cscale *
                  (1 / Cscale * (1 - (K : ℝ) * bridgeR K lam + bridgeR K lam) / 2 * (1 / 2)) =
                  (8 / 7 : ℝ) * (1 - (K : ℝ) * bridgeR K lam + bridgeR K lam) := by field_simp; ring
              rw [hrhs]
              nlinarith only [hocc_le1, hocc_nn, hp_le1, h78, hr_pos]
          | walk k =>
            dsimp only
            have hrhs : (32 / 7 : ℝ) * Cscale * (1 / Cscale * bridgeR K lam * (1 / 2)) =
                (16 / 7 : ℝ) * bridgeR K lam := by field_simp; ring
            rw [hrhs]
            have hle := hwalk.1 k
            nlinarith only [hle, hocc_nn, hp_le1, h2rt]
          | ka =>
            dsimp only
            rw [hp1_tie_kakb h .ka a (by omega) hp1 (Or.inl rfl) ha2]
            have hrhs : (32 / 7 : ℝ) * Cscale * (1 / Cscale * bridgeR K lam / 2 * (1 / 2)) =
                (8 / 7 : ℝ) * bridgeR K lam := by field_simp; ring
            rw [hrhs]
            linarith only [hwalk.2.1, h2rt]
          | kb =>
            dsimp only
            rw [hp1_tie_kakb h .kb a (by omega) hp1 (Or.inr rfl) ha2]
            have hrhs : (32 / 7 : ℝ) * Cscale * (1 / Cscale * bridgeR K lam / 2 * (1 / 2)) =
                (8 / 7 : ℝ) * bridgeR K lam := by field_simp; ring
            rw [hrhs]
            linarith only [hwalk.2.2, h2rt]
        · have hp2_ge : 2 * bridgeT K + 1 ≤ h.val + 1 := by omega
          have hp2_le : h.val + 1 ≤ 3 * bridgeT K := by unfold bridgeH at hst_le; exact hst_le
          rw [bridgeMuTargetOcc_phase2 lam Cscale hp2_ge s, hp2_prob h s a hp2_ge ha2]
          have hin2T := hp1_inact (2 * bridgeT K) (by omega) (le_refl _)
          have hw2T := hp1_walk (2 * bridgeT K) (by omega) (le_refl _)
          rw [bridgeOcc_phase2_exact hK hlam π hin2T.1 hin2T.2.1 hin2T.2.2 (h.val + 1) hp2_ge hp2_le s]
          cases s with
          | top =>
            dsimp only
            have hrhs : (32 / 7 : ℝ) * Cscale *
                (1 / Cscale * (1 - (K : ℝ) * bridgeR K lam - bridgeR K lam) / 2 * (1 / 2)) =
                (8 / 7 : ℝ) * (1 - (K : ℝ) * bridgeR K lam - bridgeR K lam) := by field_simp; ring
            rw [hrhs]
            have hle := bridgeOcc_le_one hK hlam π (2 * bridgeT K) .top
            linarith only [hle, h78, hr_le]
          | bot =>
            dsimp only
            have hrhs : (32 / 7 : ℝ) * Cscale *
                (1 / Cscale * (1 - (K : ℝ) * bridgeR K lam + bridgeR K lam) / 2 * (1 / 2)) =
                (8 / 7 : ℝ) * (1 - (K : ℝ) * bridgeR K lam + bridgeR K lam) := by field_simp; ring
            rw [hrhs]
            have hle := bridgeOcc_le_one hK hlam π (2 * bridgeT K) .bot
            linarith only [hle, h78, hr_pos]
          | stuck =>
            dsimp only
            have hrhs : (32 / 7 : ℝ) * Cscale *
                (1 / Cscale * (K : ℝ) * bridgeR K lam * (1 / 2)) =
                (16 / 7 : ℝ) * (K : ℝ) * bridgeR K lam := by field_simp; ring
            rw [hrhs]
            have hsum_le : (∑ k : Fin (K - 1), bridgeOcc hK lam hlam π (2 * bridgeT K) (.walk k)) ≤
                ((K : ℝ) - 1) * (2 * bridgeRtop K lam) := by
              calc ∑ k : Fin (K - 1), bridgeOcc hK lam hlam π (2 * bridgeT K) (.walk k)
                  ≤ ∑ _k : Fin (K - 1), (2 * bridgeRtop K lam) :=
                    Finset.sum_le_sum (fun k _ => hw2T.1 k)
                _ = ((K - 1 : ℕ) : ℝ) * (2 * bridgeRtop K lam) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
                _ = ((K : ℝ) - 1) * (2 * bridgeRtop K lam) := by
                    rw [Nat.cast_sub (by omega : 1 ≤ K)]; simp
            have htot : ((∑ k : Fin (K - 1), bridgeOcc hK lam hlam π (2 * bridgeT K) (.walk k)) +
                bridgeOcc hK lam hlam π (2 * bridgeT K) .ka +
                bridgeOcc hK lam hlam π (2 * bridgeT K) .kb) ≤
                ((K : ℝ) + 1) * ((16 / 7 : ℝ) * bridgeR K lam) := by
              have h1' : ((K : ℝ) + 1) * (2 * bridgeRtop K lam) ≤ ((K : ℝ) + 1) * ((16 / 7 : ℝ) * bridgeR K lam) :=
                mul_le_mul_of_nonneg_left h2rt (by linarith only [hK4])
              linarith only [hsum_le, hw2T.2.1, hw2T.2.2, h1']
            nlinarith only [htot, hK4, hr_pos]
          | dummy =>
            dsimp only; rw [zero_mul]
            have h1sub : 0 ≤ 1 - 1 / Cscale := by
              have : 1 / Cscale ≤ 1 := by rw [div_le_one hCpos]; exact hC
              linarith only [this]
            nlinarith only [hCpos, h1sub]
          | _ => simp

-- Lemma 2.4: Exact State-Action Coverage Bounds for π₁* and π₂*

lemma lemma2_4_cov_pi1 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {Cscale : ℝ} (hC : 1 ≤ Cscale) :
    HasCoverage .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC) (bridgePi1 K)
      ((32 / 7 : ℝ) * Cscale) := by
  have hTge := bridgeT_ge K hK
  refine lemma2_4_cov_from_bounds hK hlam hC (bridgePi1 K) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h s; change bridgePi1Prob K h s 2 = 0
    unfold bridgePi1Prob; dsimp only
    by_cases h1 : h.val + 1 = 1
    · rw [if_pos h1]; simp [detAct]
    · rw [if_neg h1]
      by_cases hp : bridgeT K + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 2 * bridgeT K - 1
      · rw [if_pos hp]
        cases s with
        | top => dsimp only; split_ifs <;> simp [detAct, half01]
        | bot => dsimp only; split_ifs <;> simp [detAct, half01]
        | walk k => dsimp only; split_ifs <;> simp [detAct, half01]
        | _ => simp [half01]
      · rw [if_neg hp]; simp [half01]
  · intro h s a h1 h2 ha2; change bridgePi1Prob K h s a = 1 / 2
    unfold bridgePi1Prob; dsimp only
    rw [if_neg (by omega), if_neg (by omega)]
    unfold half01; fin_cases a <;> simp at ha2 ⊢
  · intro h s h1 h2 hnt _; rw [bridgeOcc_pi1_phase0 hK hlam (h.val + 1) h1 h2 s, if_neg hnt]
  · intro st h1 h2; exact (bridgeOcc_pi1_phase1_spec hK hlam st h1 h2).1
  · intro st h1 h2; exact (bridgeOcc_pi1_phase1_spec hK hlam st h1 h2).2.1
  · intro h a h1 h2 hev ha2; change bridgePi1Prob K h .top a = 1 / 2
    unfold bridgePi1Prob; dsimp only
    rw [if_neg (by omega)]
    by_cases hlt : h.val + 1 ≤ 2 * bridgeT K - 1
    · rw [if_pos ⟨h1, hlt⟩]; rw [if_neg (by omega)]
      unfold half01; fin_cases a <;> simp at ha2 ⊢
    · rw [if_neg (by omega)]; unfold half01; fin_cases a <;> simp at ha2 ⊢
  · intro h a h1 h2 hodd ha2; change bridgePi1Prob K h .bot a = 1 / 2
    unfold bridgePi1Prob; dsimp only
    rw [if_neg (by omega)]
    by_cases hlt : h.val + 1 ≤ 2 * bridgeT K - 1
    · rw [if_pos ⟨h1, hlt⟩]; rw [if_neg (by omega)]
      unfold half01; fin_cases a <;> simp at ha2 ⊢
    · rw [if_neg (by omega)]; unfold half01; fin_cases a <;> simp at ha2 ⊢
  · intro h s a h1 h2 hkakb ha2; change bridgePi1Prob K h s a = 1 / 2
    unfold bridgePi1Prob; dsimp only
    rw [if_neg (by omega)]
    rcases hkakb with rfl | rfl <;> split_ifs <;> (unfold half01; fin_cases a <;> simp at ha2 ⊢)
  · intro h s a h1 ha2; change bridgePi1Prob K h s a = 1 / 2
    unfold bridgePi1Prob; dsimp only
    rw [if_neg (by omega), if_neg (by omega)]
    unfold half01; fin_cases a <;> simp at ha2 ⊢

lemma lemma2_4_cov_pi2 {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {Cscale : ℝ} (hC : 1 ≤ Cscale) :
    HasCoverage .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC) (bridgePi2 K)
      ((32 / 7 : ℝ) * Cscale) := by
  have hTge := bridgeT_ge K hK
  refine lemma2_4_cov_from_bounds hK hlam hC (bridgePi2 K) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h s; change bridgePi2Prob K h s 2 = 0
    unfold bridgePi2Prob; dsimp only
    by_cases h1 : h.val + 1 = 1
    · rw [if_pos h1]; simp [detAct]
    · rw [if_neg h1]
      by_cases hp : bridgeT K + 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 2 * bridgeT K - 1
      · rw [if_pos hp]
        cases s with
        | top => dsimp only; split_ifs <;> simp [detAct, half01]
        | bot => dsimp only; split_ifs <;> simp [detAct, half01]
        | walk k => dsimp only; split_ifs <;> simp [detAct, half01]
        | _ => simp [half01]
      · rw [if_neg hp]; simp [half01]
  · intro h s a h1 h2 ha2; change bridgePi2Prob K h s a = 1 / 2
    unfold bridgePi2Prob; dsimp only
    rw [if_neg (by omega), if_neg (by omega)]
    unfold half01; fin_cases a <;> simp at ha2 ⊢
  · intro h s h1 h2 _ hnb; rw [bridgeOcc_pi2_phase0 hK hlam (h.val + 1) h1 h2 s, if_neg hnb]
  · intro st h1 h2; exact (bridgeOcc_pi2_phase1_spec hK hlam st h1 h2).1
  · intro st h1 h2; exact (bridgeOcc_pi2_phase1_spec hK hlam st h1 h2).2.1
  · intro h a h1 h2 hev ha2; change bridgePi2Prob K h .top a = 1 / 2
    unfold bridgePi2Prob; dsimp only
    rw [if_neg (by omega)]
    by_cases hlt : h.val + 1 ≤ 2 * bridgeT K - 1
    · rw [if_pos ⟨h1, hlt⟩]; rw [if_neg (by omega)]
      unfold half01; fin_cases a <;> simp at ha2 ⊢
    · rw [if_neg (by omega)]; unfold half01; fin_cases a <;> simp at ha2 ⊢
  · intro h a h1 h2 hodd ha2; change bridgePi2Prob K h .bot a = 1 / 2
    unfold bridgePi2Prob; dsimp only
    rw [if_neg (by omega)]
    by_cases hlt : h.val + 1 ≤ 2 * bridgeT K - 1
    · rw [if_pos ⟨h1, hlt⟩]; rw [if_neg (by omega)]
      unfold half01; fin_cases a <;> simp at ha2 ⊢
    · rw [if_neg (by omega)]; unfold half01; fin_cases a <;> simp at ha2 ⊢
  · intro h s a h1 h2 hkakb ha2; change bridgePi2Prob K h s a = 1 / 2
    unfold bridgePi2Prob; dsimp only
    rw [if_neg (by omega)]
    rcases hkakb with rfl | rfl <;> split_ifs <;> (unfold half01; fin_cases a <;> simp at ha2 ⊢)
  · intro h s a h1 ha2; change bridgePi2Prob K h s a = 1 / 2
    unfold bridgePi2Prob; dsimp only
    rw [if_neg (by omega), if_neg (by omega)]
    unfold half01; fin_cases a <;> simp at ha2 ⊢

lemma lemma2_4_cov_five {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {Cscale : ℝ} (hC : 1 ≤ Cscale) :
    HasCoverage .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC) (bridgePi1 K) (5 * Cscale) ∧
    HasCoverage .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC) (bridgePi2 K) (5 * Cscale) := by
  have h1 := lemma2_4_cov_pi1 hK hlam hC
  have h2 := lemma2_4_cov_pi2 hK hlam hC
  have hCpos : 0 ≤ Cscale := by linarith only [hC]
  have hle : (32 / 7 : ℝ) * Cscale ≤ 5 * Cscale := by linarith only [hCpos]
  refine ⟨⟨by linarith only [hCpos], fun h s a => le_trans (h1.2 h s a)
            (mul_le_mul_of_nonneg_right hle (occSA_nonneg _ _ _ _ _ _))⟩,
          ⟨by linarith only [hCpos], fun h s a => le_trans (h2.2 h s a)
            (mul_le_mul_of_nonneg_right hle (occSA_nonneg _ _ _ _ _ _))⟩⟩

end

end FrontierRL.EpisodeTotal139

-- ============================================================================
-- Stage3_LowerBounds.lean
-- ============================================================================

namespace FrontierRL.EpisodeTotal139

open Finset
open scoped BigOperators Classical

noncomputable section

-- Section 2.3: Proof of Theorem 1 (Disproof of FRL-139)

lemma bridgeH_le_nine_K_sq {K : ℕ} (hK : 4 ≤ K) :
    (bridgeH K : ℝ) ≤ 9 * (K : ℝ) ^ 2 := by
  have hH : (bridgeH K : ℝ) = 6 * (K : ℝ) ^ 2 + 6 * (K : ℝ) + 12 := by
    unfold bridgeH bridgeT bridgeHact bridgeHbuf
    push_cast; ring
  have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  nlinarith only [hH, hK4]

lemma bridgeH_succ_le_nine_K_sq {K : ℕ} (hK : 4 ≤ K) :
    ((bridgeH K + 1 : ℕ) : ℝ) ≤ 9 * (K : ℝ) ^ 2 := by
  have hH : ((bridgeH K + 1 : ℕ) : ℝ) = 6 * (K : ℝ) ^ 2 + 6 * (K : ℝ) + 13 := by
    unfold bridgeH bridgeT bridgeHact bridgeHbuf
    push_cast; ring
  have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  nlinarith only [hH, hK4]

lemma bridge_models_ne {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    bridgeModel1 K hK lam hlam ≠ bridgeModel2 K hK lam hlam := by
  intro heq
  have hTge := bridgeT_ge K hK
  have h1 : (bridgeRew1 K lam hlam).r ⟨1, by unfold bridgeH; omega⟩ .top 0 =
      (bridgeRew2 K lam hlam).r ⟨1, by unfold bridgeH; omega⟩ .top 0 := by
    have hr := congrArg LayeredModel.rew heq
    exact congrFun (congrFun (congrFun (congrArg RewardFn.r hr) ⟨1, by unfold bridgeH; omega⟩) .top) 0
  unfold bridgeRew1 bridgeRew2 at h1
  dsimp only at h1
  rw [if_neg (by omega), if_pos (by omega), if_pos rfl,
      if_neg (by omega), if_pos (by omega), if_neg (by intro hc; cases hc)] at h1
  norm_num at h1

-- Abstract two-point Le Cam lower bound (keeps H abstract so prefixProb is never unfolded)
lemma two_point_le_cam_lower {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (M1 M2 : LayeredModel H S A)
    (hP1 : M1.trans = P) (hP2 : M2.trans = P)
    (μ : MarkovPolicy H S A) {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (E1 E2 : HistPolicy H S A → Prop)
    (hcov : ∀ π, E1 π ∨ E2 π)
    (hε_bound : (∑ τ : Traj H S A,
      if totalReward M1.rew τ ≠ totalReward M2.rew τ then trajProb s₀ P μ.toHist τ else 0) ≤
      1 / 2)
    (hpow_cond : 2 * (n : ℝ) * (∑ τ : Traj H S A,
      if totalReward M1.rew τ ≠ totalReward M2.rew τ then trajProb s₀ P μ.toHist τ else 0) ≤
      Real.log (1 / (4 * δ)))
    (alg : ObsDataset H S A n → PMF (HistPolicy H S A)) :
    max (learnerEventProb s₀ M1 μ n alg E1) (learnerEventProb s₀ M2 μ n alg E2) > δ := by
  let Eeq : Dataset H S A n → Prop :=
    fun D => ∀ i : Fin n, totalReward M1.rew (D i) = totalReward M2.rew (D i)
  have hsum_ge :
      learnerEventProb s₀ M1 μ n alg E1 + learnerEventProb s₀ M2 μ n alg E2 ≥
        ∑ D : Dataset H S A n, if Eeq D then datasetProb s₀ P μ D else 0 := by
    unfold learnerEventProb
    rw [hP1, hP2, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro D _
    have hd_nn : 0 ≤ datasetProb s₀ P μ D := datasetProb_nonneg s₀ P μ D
    by_cases hD : Eeq D
    · rw [if_pos hD]
      have hobs : observeDataset M1.rew D = observeDataset M2.rew D := by
        funext i; unfold observeDataset; exact Prod.ext rfl (hD i)
      rw [hobs, ← mul_add]
      have h1 := pmfProb_union_ge_one (alg (observeDataset M2.rew D)) hcov
      nlinarith only [hd_nn, h1]
    · rw [if_neg hD]
      exact add_nonneg (mul_nonneg hd_nn (pmfProb_nonneg _ _))
        (mul_nonneg hd_nn (pmfProb_nonneg _ _))
  let ε := ∑ τ : Traj H S A,
    if totalReward M1.rew τ ≠ totalReward M2.rew τ then trajProb s₀ P μ.toHist τ else 0
  have hEeq_eq : (∑ D : Dataset H S A n, if Eeq D then datasetProb s₀ P μ D else 0) = (1 - ε) ^ n := by
    have hprod_eq : ∀ D : Dataset H S A n,
        (if Eeq D then datasetProb s₀ P μ D else 0) =
          ∏ i : Fin n, (if totalReward M1.rew (D i) = totalReward M2.rew (D i)
            then trajProb s₀ P μ.toHist (D i) else 0) := by
      intro D
      by_cases hD : Eeq D
      · rw [if_pos hD]; unfold datasetProb
        apply Finset.prod_congr rfl; intro i _; rw [if_pos (hD i)]
      · rw [if_neg hD]
        have ⟨i0, hi0⟩ : ∃ i : Fin n, totalReward M1.rew (D i) ≠ totalReward M2.rew (D i) := by
          by_contra hall; push_neg at hall; exact hD hall
        exact (Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)).symm
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (τ : Traj H S A) =>
      if totalReward M1.rew τ = totalReward M2.rew τ then trajProb s₀ P μ.toHist τ else 0)]
    have hsingle : (∑ τ : Traj H S A,
        if totalReward M1.rew τ = totalReward M2.rew τ then trajProb s₀ P μ.toHist τ else 0) = 1 - ε := by
      have hadd : (∑ τ : Traj H S A,
          if totalReward M1.rew τ = totalReward M2.rew τ then trajProb s₀ P μ.toHist τ else 0) + ε = 1 := by
        dsimp only [ε]
        rw [← Finset.sum_add_distrib, ← sum_trajProb_eq_one s₀ P μ.toHist]
        apply Finset.sum_congr rfl; intro τ _
        by_cases h : totalReward M1.rew τ = totalReward M2.rew τ <;> simp [h]
      linarith only [hadd]
    simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hε_nn : 0 ≤ ε :=
    Finset.sum_nonneg (fun τ _ => by split_ifs; exact trajProb_nonneg _ _ _ _; exact le_refl 0)
  have hpow_ge : (1 - ε) ^ n ≥ 4 * δ := by
    have h1 := one_sub_ge_exp_neg_two hε_nn hε_bound
    have h2 : (Real.exp (-2 * ε)) ^ n ≤ (1 - ε) ^ n :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1 n
    rw [← Real.exp_nat_mul] at h2
    have hexp_arg : -Real.log (1 / (4 * δ)) ≤ (n : ℝ) * (-2 * ε) := by
      linarith only [hpow_cond]
    have h3 := Real.exp_le_exp.mpr hexp_arg
    have h4 : Real.exp (-Real.log (1 / (4 * δ))) = 4 * δ := by
      rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / (4 * δ))]; field_simp
    linarith only [h2, h3, h4]
  rw [hEeq_eq] at hsum_ge
  have h2δ : learnerEventProb s₀ M1 μ n alg E1 + learnerEventProb s₀ M2 μ n alg E2 > 2 * δ := by
    linarith only [hsum_ge, hpow_ge, hδ0]
  have hm1 := le_max_left (learnerEventProb s₀ M1 μ n alg E1) (learnerEventProb s₀ M2 μ n alg E2)
  have hm2 := le_max_right (learnerEventProb s₀ M1 μ n alg E1) (learnerEventProb s₀ M2 μ n alg E2)
  linarith only [h2δ, hm1, hm2]

-- Core two-point Le Cam lower bound on the bridge instance for any λ ≥ 1 and Cscale ≥ 1
lemma bridge_two_point_lower {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {Cscale : ℝ} (hC : 1 ≤ Cscale) {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hlam_cond : 4 * (n : ℝ) / ((K : ℝ) * lam * Cscale) ≤ Real.log (1 / (4 * δ)))
    (alg : ObsDataset (bridgeH K) (BridgeState K) (Fin 3) n →
      PMF (HistPolicy (bridgeH K) (BridgeState K) (Fin 3))) :
    let Δ := (bridgeH K : ℝ) / (6 * lam)
    max
      (learnerEventProb .init (bridgeModel1 K hK lam hlam) (bridgeMu K Cscale hC) n alg
        (fun π => J .init (bridgeModel1 K hK lam hlam) (bridgePi1 K).toHist -
          J .init (bridgeModel1 K hK lam hlam) π ≥ Δ))
      (learnerEventProb .init (bridgeModel2 K hK lam hlam) (bridgeMu K Cscale hC) n alg
        (fun π => J .init (bridgeModel2 K hK lam hlam) (bridgePi2 K).toHist -
          J .init (bridgeModel2 K hK lam hlam) π ≥ Δ)) > δ := by
  intro Δ
  have hε_le : (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
      if totalReward (bridgeModel1 K hK lam hlam).rew τ ≠
          totalReward (bridgeModel2 K hK lam hlam).rew τ
      then trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ else 0) ≤
      2 / ((K : ℝ) * lam * Cscale) := lemma2_2_disagreement_prob hK hlam hC
  have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hε_half : (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
      if totalReward (bridgeModel1 K hK lam hlam).rew τ ≠
          totalReward (bridgeModel2 K hK lam hlam).rew τ
      then trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ else 0) ≤ 1 / 2 := by
    have h2 : 2 / ((K : ℝ) * lam * Cscale) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have h1 : 4 ≤ (K : ℝ) * lam := by nlinarith only [hK4, hlam]
      nlinarith only [h1, hC]
    linarith only [hε_le, h2]
  have hpow_cond : 2 * (n : ℝ) * (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
      if totalReward (bridgeModel1 K hK lam hlam).rew τ ≠
          totalReward (bridgeModel2 K hK lam hlam).rew τ
      then trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ else 0) ≤
      Real.log (1 / (4 * δ)) := by
    have hmul := mul_le_mul_of_nonneg_left hε_le (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have heq : 2 * (n : ℝ) * (2 / ((K : ℝ) * lam * Cscale)) = 4 * (n : ℝ) / ((K : ℝ) * lam * Cscale) := by ring
    linarith only [hmul, heq, hlam_cond]
  have hcov : ∀ π : HistPolicy (bridgeH K) (BridgeState K) (Fin 3),
      (J .init (bridgeModel1 K hK lam hlam) (bridgePi1 K).toHist -
        J .init (bridgeModel1 K hK lam hlam) π ≥ Δ) ∨
      (J .init (bridgeModel2 K hK lam hlam) (bridgePi2 K).toHist -
        J .init (bridgeModel2 K hK lam hlam) π ≥ Δ) := by
    intro π
    have hsep := lemma2_5_minimax_sep hK hlam π
    by_contra hnot; push_neg at hnot; dsimp only [Δ] at hnot
    linarith only [hsep, hnot.1, hnot.2]
  exact two_point_le_cam_lower BridgeState.init (bridgeTrans K hK lam hlam)
    (bridgeModel1 K hK lam hlam) (bridgeModel2 K hK lam hlam) rfl rfl
    (bridgeMu K Cscale hC) hδ0 _ _ hcov hε_half hpow_cond alg

-- Theorem 1: Main Disproof of Linear-H Bound for Exact-Total-Reward Offline RL
theorem theorem1_disproof (K : ℕ) (hK : 4 ≤ K) (C0 : ℝ) (hC0 : 5 ≤ C0)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (n : ℕ) (hn : 1 ≤ n) :
    let Cscale : ℝ := C0 / 5
    let hC : 1 ≤ Cscale := by dsimp [Cscale]; linarith
    let lam : ℝ := max 1 (4 * (n : ℝ) / ((K : ℝ) * Cscale * Real.log (1 / (4 * δ))))
    let hlam : 1 ≤ lam := le_max_left _ _
    let M1 := bridgeModel1 K hK lam hlam
    let M2 := bridgeModel2 K hK lam hlam
    let μ := bridgeMu K Cscale hC
    let π1 := bridgePi1 K
    let π2 := bridgePi2 K
    M1.trans = M2.trans ∧ M1 ≠ M2 ∧
    IsOptimalMarkov .init M1 π1 ∧ IsOptimalMarkov .init M2 π2 ∧
    HasCoverage .init M1.trans μ π1 C0 ∧ HasCoverage .init M2.trans μ π2 C0 ∧
    ∀ alg : ObsDataset (bridgeH K) (BridgeState K) (Fin 3) n →
        PMF (HistPolicy (bridgeH K) (BridgeState K) (Fin 3)),
      let err := (1 / 6 : ℝ) * min (bridgeH K : ℝ)
        ((bridgeH K : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log (1 / (4 * δ)) / (60 * (n : ℝ)))
      max
        (learnerEventProb .init M1 μ n alg (fun π => J .init M1 π1.toHist - J .init M1 π ≥ err))
        (learnerEventProb .init M2 μ n alg (fun π => J .init M2 π2.toHist - J .init M2 π ≥ err)) > δ := by
  intro Cscale hC lam hlam M1 M2 μ π1 π2
  have h5C : 5 * Cscale = C0 := by dsimp only [Cscale]; ring
  have hcov := lemma2_4_cov_five hK hlam hC
  rw [h5C] at hcov
  refine ⟨rfl, bridge_models_ne hK hlam, lemma2_3_opt_pi1 hK hlam, lemma2_3_opt_pi2 hK hlam,
          hcov.1, hcov.2, ?_⟩
  intro alg err
  have hlog_pos : 0 < Real.log (1 / (4 * δ)) := by
    apply Real.log_pos; rw [lt_div_iff₀ (by linarith only [hδ0])]; linarith only [hδ1]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hCpos : (0 : ℝ) < Cscale := by linarith only [hC]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlam_pos : (0 : ℝ) < lam := by linarith only [hlam]
  have hlam_ge : 4 * (n : ℝ) / ((K : ℝ) * Cscale * Real.log (1 / (4 * δ))) ≤ lam := le_max_right _ _
  have hlam_cond : 4 * (n : ℝ) / ((K : ℝ) * lam * Cscale) ≤ Real.log (1 / (4 * δ)) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (by positivity : 0 < (K : ℝ) * Cscale * Real.log (1 / (4 * δ)))).mp hlam_ge
    linarith only [h1]
  have herr_le : err ≤ (bridgeH K : ℝ) / (6 * lam) := by
    have hH_nn : (0 : ℝ) ≤ bridgeH K := by positivity
    have hH_le : (bridgeH K : ℝ) ≤ 9 * (K : ℝ) ^ 2 := bridgeH_le_nine_K_sq hK
    have hsqrt_le : Real.sqrt (bridgeH K : ℝ) ≤ 3 * (K : ℝ) := by
      have hsq : Real.sqrt (bridgeH K : ℝ) ^ 2 ≤ (3 * (K : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hH_nn]; nlinarith only [hH_le]
      nlinarith only [hsq, Real.sqrt_nonneg (bridgeH K : ℝ), hKpos]
    have hH32 : (bridgeH K : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * (bridgeH K : ℝ) * (K : ℝ) := by
      rw [rpow_three_halves hH_nn]
      nlinarith only [hsqrt_le, hH_nn]
    have hnum_le : (bridgeH K : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log (1 / (4 * δ)) / (60 * (n : ℝ)) ≤
        (bridgeH K : ℝ) * (K : ℝ) * Cscale * Real.log (1 / (4 * δ)) / (4 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (bridgeH K : ℝ) ^ (3 / 2 : ℝ) * (5 * Cscale) * Real.log (1 / (4 * δ)) * (4 * (n : ℝ)) ≤
          (3 * (bridgeH K : ℝ) * (K : ℝ)) * (5 * Cscale) * Real.log (1 / (4 * δ)) * (4 * (n : ℝ)) := by
        have hfac : 0 ≤ (5 * Cscale) * Real.log (1 / (4 * δ)) * (4 * (n : ℝ)) := by positivity
        nlinarith only [hH32, hfac]
      rw [← h5C]
      linarith only [h1]
    have hdiv_eq : (bridgeH K : ℝ) / (6 * lam) =
        (1 / 6 : ℝ) * min (bridgeH K : ℝ)
          ((bridgeH K : ℝ) * (K : ℝ) * Cscale * Real.log (1 / (4 * δ)) / (4 * (n : ℝ))) := by
      by_cases h1 : 1 ≤ 4 * (n : ℝ) / ((K : ℝ) * Cscale * Real.log (1 / (4 * δ)))
      · have hlam_eq : lam = 4 * (n : ℝ) / ((K : ℝ) * Cscale * Real.log (1 / (4 * δ))) :=
          max_eq_right h1
        have hmin_eq : min (bridgeH K : ℝ)
            ((bridgeH K : ℝ) * (K : ℝ) * Cscale * Real.log (1 / (4 * δ)) / (4 * (n : ℝ))) =
            (bridgeH K : ℝ) * (K : ℝ) * Cscale * Real.log (1 / (4 * δ)) / (4 * (n : ℝ)) := by
          apply min_eq_right
          rw [div_le_iff₀ (by positivity)]
          have h1' := (le_div_iff₀ (by positivity : 0 < (K : ℝ) * Cscale * Real.log (1 / (4 * δ)))).mp h1
          have h2' : (bridgeH K : ℝ) * ((K : ℝ) * Cscale * Real.log (1 / (4 * δ))) ≤
              (bridgeH K : ℝ) * (4 * (n : ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [h1']) hH_nn
          linarith only [h2']
        rw [hlam_eq, hmin_eq]; field_simp
      · push_neg at h1
        have hlam_eq : lam = 1 := max_eq_left h1.le
        have hmin_eq : min (bridgeH K : ℝ)
            ((bridgeH K : ℝ) * (K : ℝ) * Cscale * Real.log (1 / (4 * δ)) / (4 * (n : ℝ))) =
            (bridgeH K : ℝ) := by
          apply min_eq_left
          rw [le_div_iff₀ (by positivity)]
          have h1' := (div_lt_iff₀ (by positivity : 0 < (K : ℝ) * Cscale * Real.log (1 / (4 * δ)))).mp h1
          have h2' : (bridgeH K : ℝ) * (4 * (n : ℝ)) ≤
              (bridgeH K : ℝ) * ((K : ℝ) * Cscale * Real.log (1 / (4 * δ))) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1']) hH_nn
          linarith only [h2']
        rw [hlam_eq, hmin_eq]; ring
    rw [hdiv_eq]
    dsimp only [err]
    exact mul_le_mul_of_nonneg_left (min_le_min_left _ hnum_le) (by norm_num)
  have hmain := bridge_two_point_lower hK hlam hC hδ0 hlam_cond alg
  have hmono1 : learnerEventProb .init M1 μ n alg
      (fun π => J .init M1 π1.toHist - J .init M1 π ≥ (bridgeH K : ℝ) / (6 * lam)) ≤
      learnerEventProb .init M1 μ n alg (fun π => J .init M1 π1.toHist - J .init M1 π ≥ err) := by
    unfold learnerEventProb
    apply Finset.sum_le_sum; intro D _
    exact mul_le_mul_of_nonneg_left
      (pmfProb_mono _ (fun π h => le_trans herr_le h)) (datasetProb_nonneg _ _ _ _)
  have hmono2 : learnerEventProb .init M2 μ n alg
      (fun π => J .init M2 π2.toHist - J .init M2 π ≥ (bridgeH K : ℝ) / (6 * lam)) ≤
      learnerEventProb .init M2 μ n alg (fun π => J .init M2 π2.toHist - J .init M2 π ≥ err) := by
    unfold learnerEventProb
    apply Finset.sum_le_sum; intro D _
    exact mul_le_mul_of_nonneg_left
      (pmfProb_mono _ (fun π h => le_trans herr_le h)) (datasetProb_nonneg _ _ _ _)
  exact lt_of_lt_of_le hmain (max_le_max hmono1 hmono2)

-- Special case: C0 = 5, δ = 1/8, n = floor((log 2 / 4) * K) for K ≥ 6
theorem theorem1_special_case (K : ℕ) (hK : 6 ≤ K) :
    let hK4 : 4 ≤ K := by omega
    let n : ℕ := Nat.floor ((Real.log 2 / 4) * (K : ℝ))
    1 ≤ n ∧
    HasCoverage .init (bridgeTrans K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) (bridgePi1 K) 5 ∧
    HasCoverage .init (bridgeTrans K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) (bridgePi2 K) 5 ∧
    ∀ alg : ObsDataset (bridgeH K) (BridgeState K) (Fin 3) n →
        PMF (HistPolicy (bridgeH K) (BridgeState K) (Fin 3)),
      max
        (learnerEventProb .init (bridgeModel1 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
          (fun π => J .init (bridgeModel1 K hK4 1 le_rfl) (bridgePi1 K).toHist -
            J .init (bridgeModel1 K hK4 1 le_rfl) π ≥ (bridgeH K : ℝ) / 6))
        (learnerEventProb .init (bridgeModel2 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
          (fun π => J .init (bridgeModel2 K hK4 1 le_rfl) (bridgePi2 K).toHist -
            J .init (bridgeModel2 K hK4 1 le_rfl) π ≥ (bridgeH K : ℝ) / 6)) > 1 / 8 := by
  intro hK4 n
  have hlog2 := log_two_gt_069
  have hK6 : (6 : ℝ) ≤ K := by exact_mod_cast hK
  have hn1 : 1 ≤ n := by
    dsimp only [n]
    exact Nat.le_floor (by push_cast; nlinarith only [hlog2, hK6] : ((1 : ℕ) : ℝ) ≤ (Real.log 2 / 4) * (K : ℝ))
  have hcov := lemma2_4_cov_five hK4 le_rfl le_rfl
  simp only [mul_one] at hcov
  refine ⟨hn1, hcov.1, hcov.2, ?_⟩
  intro alg
  have hKpos : (0 : ℝ) < K := by linarith only [hK6]
  have hfl : (n : ℝ) ≤ (Real.log 2 / 4) * (K : ℝ) :=
    Nat.floor_le (by positivity)
  have hcond : 4 * (n : ℝ) / ((K : ℝ) * 1 * 1) ≤ Real.log (1 / (4 * (1 / 8 : ℝ))) := by
    have hlog_eq : Real.log (1 / (4 * (1 / 8 : ℝ))) = Real.log 2 := by congr 1; norm_num
    rw [hlog_eq, mul_one, mul_one, div_le_iff₀ hKpos]
    linarith only [hfl]
  have hmain := bridge_two_point_lower hK4 le_rfl le_rfl (n := n) (δ := 1 / 8) (by norm_num) hcond alg
  simpa only [mul_one] using hmain

-- Step-labeled n = 1 zero-error learner on the exact same instance
def stepLabeledLearner (K : ℕ) (hK : 4 ≤ K)
    (obs : Traj (bridgeH K) (BridgeState K) (Fin 3) × (Fin (bridgeH K) → ℝ)) :
    MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3) :=
  let h1 : Fin (bridgeH K) := ⟨1, by have := bridgeH_ge K hK; omega⟩
  if (obs.1 h1).1 = .top then
    if obs.2 h1 = 1 then bridgePi1 K else bridgePi2 K
  else
    if obs.2 h1 = 0 then bridgePi1 K else bridgePi2 K

theorem theorem1_step_labeled_n1 (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam) :
    let P := bridgeTrans K hK lam hlam
    let M1 := bridgeModel1 K hK lam hlam
    let M2 := bridgeModel2 K hK lam hlam
    let μ := bridgeMu K 1 le_rfl
    (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
      if J .init M1 (bridgePi1 K).toHist -
          J .init M1 (stepLabeledLearner K hK (τ, fun h => M1.rew.r h (τ h).1 (τ h).2)).toHist = 0
      then trajProb .init P μ.toHist τ else 0) = 1 ∧
    (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
      if J .init M2 (bridgePi2 K).toHist -
          J .init M2 (stepLabeledLearner K hK (τ, fun h => M2.rew.r h (τ h).1 (τ h).2)).toHist = 0
      then trajProb .init P μ.toHist τ else 0) = 1 := by
  intro P M1 M2 μ
  have hTge := bridgeT_ge K hK
  have hHge := bridgeH_ge K hK
  let h1 : Fin (bridgeH K) := ⟨1, by omega⟩
  have hstage2_tb : ∀ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
      0 < trajProb .init P μ.toHist τ → (τ h1).1 = .top ∨ (τ h1).1 = .bot := by
    intro τ hpos
    have hocc_other : ∀ s : BridgeState K, s ≠ .top → s ≠ .bot →
        occState .init P μ.toHist h1 s = 0 := by
      intro s hnt hnb
      rw [lemma2_1_mu_stationarity hK hlam le_rfl h1 s,
          bridgeMuTargetOcc_phase0 lam 1 (st := 2) (le_refl 2) (by omega) s]
      cases s <;> simp at hnt hnb ⊢
    by_contra hnot
    push_neg at hnot
    have hz := hocc_other (τ h1).1 hnot.1 hnot.2
    have hge : trajProb .init P μ.toHist τ ≤ occState .init P μ.toHist h1 (τ h1).1 := by
      unfold occState
      have hmem := Finset.single_le_sum
        (f := fun τ' => if (τ' h1).1 = (τ h1).1 then trajProb .init P μ.toHist τ' else 0)
        (fun τ' _ => by dsimp only; split_ifs; exact trajProb_nonneg _ _ _ _; exact le_refl 0)
        (Finset.mem_univ τ)
      simpa using hmem
    linarith only [hpos, hz, hge]
  have hr1_top : M1.rew.r h1 .top = fun _ => 1 := by
    funext a; unfold M1 bridgeModel1 bridgeRew1; dsimp only [h1]
    rw [if_neg (by omega), if_pos (by omega), if_pos rfl]
  have hr1_bot : M1.rew.r h1 .bot = fun _ => 0 := by
    funext a; unfold M1 bridgeModel1 bridgeRew1; dsimp only [h1]
    rw [if_neg (by omega), if_pos (by omega), if_neg (by intro hc; cases hc)]
  have hr2_top : M2.rew.r h1 .top = fun _ => 0 := by
    funext a; unfold M2 bridgeModel2 bridgeRew2; dsimp only [h1]
    rw [if_neg (by omega), if_pos (by omega), if_neg (by intro hc; cases hc)]
  have hr2_bot : M2.rew.r h1 .bot = fun _ => 1 := by
    funext a; unfold M2 bridgeModel2 bridgeRew2; dsimp only [h1]
    rw [if_neg (by omega), if_pos (by omega), if_pos rfl]
  constructor
  · rw [← sum_trajProb_eq_one .init P μ.toHist]
    apply Finset.sum_congr rfl; intro τ _
    by_cases hpos : 0 < trajProb .init P μ.toHist τ
    · have hrec : stepLabeledLearner K hK (τ, fun h => M1.rew.r h (τ h).1 (τ h).2) = bridgePi1 K := by
        unfold stepLabeledLearner; dsimp only
        rcases hstage2_tb τ hpos with ht | hb
        · rw [if_pos ht, ht, congrFun hr1_top _, if_pos rfl]
        · rw [if_neg (by rw [hb]; intro hc; cases hc), hb, congrFun hr1_bot _, if_pos rfl]
      rw [hrec, sub_self, if_pos rfl]
    · have hz : trajProb .init P μ.toHist τ = 0 := le_antisymm (not_lt.mp hpos) (trajProb_nonneg _ _ _ _)
      rw [hz]; split_ifs <;> rfl
  · rw [← sum_trajProb_eq_one .init P μ.toHist]
    apply Finset.sum_congr rfl; intro τ _
    by_cases hpos : 0 < trajProb .init P μ.toHist τ
    · have hrec : stepLabeledLearner K hK (τ, fun h => M2.rew.r h (τ h).1 (τ h).2) = bridgePi2 K := by
        unfold stepLabeledLearner; dsimp only
        rcases hstage2_tb τ hpos with ht | hb
        · rw [if_pos ht, ht, congrFun hr2_top _, if_neg (by norm_num)]
        · rw [if_neg (by rw [hb]; intro hc; cases hc), hb, congrFun hr2_bot _, if_neg (by norm_num)]
      rw [hrec, sub_self, if_pos rfl]
    · have hz : trajProb .init P μ.toHist τ = 0 := le_antisymm (not_lt.mp hpos) (trajProb_nonneg _ _ _ _)
      rw [hz]; split_ifs <;> rfl

-- Elementary real log growth bound: log x ≤ x^γ / γ for all x > 0, γ > 0
lemma log_le_rpow_div {x γ : ℝ} (hx : 0 < x) (hγ : 0 < γ) :
    Real.log x ≤ x ^ γ / γ := by
  have h1 : Real.log (x ^ γ) ≤ x ^ γ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx γ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hγ]
  linarith only [h1]

-- Asymptotic refutation of every uniform exponent α < 5/4 (with any polylog factor β ≥ 0)
theorem theorem1_refutes_alpha_lt_five_quarters
    (α : ℝ) (hα : α < 5 / 4) (A : ℝ) (hA : 0 < A) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (K : ℕ) (hK : 6 ≤ K),
      let hK4 : 4 ≤ K := by omega
      let H : ℝ := (bridgeH K : ℝ)
      let n : ℕ := Nat.floor ((Real.log 2 / 4) * (K : ℝ))
      let C0 : ℝ := 5
      let δ : ℝ := 1 / 8
      1 ≤ n ∧
      A * H ^ α * Real.sqrt (C0 * Real.log (2 / δ) / (n : ℝ)) *
          (Real.log (2 + H * C0 * (n : ℝ) / δ)) ^ β < H / 6 ∧
      (∀ alg : ObsDataset (bridgeH K) (BridgeState K) (Fin 3) n →
          PMF (HistPolicy (bridgeH K) (BridgeState K) (Fin 3)),
        max
          (learnerEventProb .init (bridgeModel1 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
            (fun π => J .init (bridgeModel1 K hK4 1 le_rfl) (bridgePi1 K).toHist -
              J .init (bridgeModel1 K hK4 1 le_rfl) π ≥ H / 6))
          (learnerEventProb .init (bridgeModel2 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
            (fun π => J .init (bridgeModel2 K hK4 1 le_rfl) (bridgePi2 K).toHist -
              J .init (bridgeModel2 K hK4 1 le_rfl) π ≥ H / 6)) > δ) := by
  have hgap : 0 < 5 / 2 - 2 * α := by linarith only [hα]
  let γ : ℝ := min (1 / 2) ((5 / 2 - 2 * α) / (6 * (β + 1)))
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; apply lt_min (by norm_num); positivity
  have hγ_le_half : γ ≤ 1 / 2 := min_le_left _ _
  have hγ_le_frac : γ ≤ (5 / 2 - 2 * α) / (6 * (β + 1)) := min_le_right _ _
  have hexp_pos : 0 < 5 / 2 - 2 * α - 3 * β * γ := by
    have h1 : 3 * β * γ ≤ 3 * β * ((5 / 2 - 2 * α) / (6 * (β + 1))) :=
      mul_le_mul_of_nonneg_left hγ_le_frac (by linarith only [hβ])
    have h2 : 3 * β * ((5 / 2 - 2 * α) / (6 * (β + 1))) ≤ (5 / 2 - 2 * α) / 2 := by
      have h3 : (3 * β) / (6 * (β + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith only [hβ]) (by norm_num : (0 : ℝ) < 2)]
        linarith only [hβ]
      have heq : 3 * β * ((5 / 2 - 2 * α) / (6 * (β + 1))) =
          ((3 * β) / (6 * (β + 1))) * (5 / 2 - 2 * α) := by ring
      rw [heq]
      nlinarith only [h3, hgap]
    linarith only [h1, h2, hgap]
  let B : ℝ := A * (max 1 (9 ^ α)) * Real.sqrt (5 * Real.log 16 * 12) * ((100 / γ) ^ β)
  have hB_pos : 0 < B := by
    have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
    have h1 : 0 < max (1 : ℝ) (9 ^ α) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp only [B]; positivity
  let p : ℝ := 5 / 2 - 2 * α - 3 * β * γ
  have hp_pos : 0 < p := hexp_pos
  have hK0_exists : ∃ K : ℕ, 12 ≤ K ∧ B < (K : ℝ) ^ p := by
    let target : ℝ := (B + 1) ^ (1 / p)
    obtain ⟨K0, hK0⟩ := exists_nat_gt target
    refine ⟨max 12 K0, le_max_left _ _, ?_⟩
    have hK_gt : target < (max 12 K0 : ℕ) := by
      have h1 : (K0 : ℝ) ≤ (max 12 K0 : ℕ) := by exact_mod_cast le_max_right 12 K0
      linarith only [hK0, h1]
    have hB1 : B + 1 = target ^ p := by
      dsimp only [target]
      rw [← Real.rpow_mul (by linarith only [hB_pos]), one_div_mul_cancel (ne_of_gt hp_pos),
          Real.rpow_one]
    have hlt : target ^ p < ((max 12 K0 : ℕ) : ℝ) ^ p :=
      Real.rpow_lt_rpow (by dsimp only [target]; positivity) hK_gt hp_pos
    linarith only [hB1, hlt]
  rcases hK0_exists with ⟨K, hK12, hKB⟩
  have hK6 : 6 ≤ K := by omega
  refine ⟨K, hK6, ?_⟩
  have hspec := theorem1_special_case K hK6
  refine ⟨hspec.1, ?_, hspec.2.2.2⟩
  set n : ℕ := Nat.floor ((Real.log 2 / 4) * (K : ℝ))
  have hK4 : 4 ≤ K := by omega
  have hK12r : (12 : ℝ) ≤ K := by exact_mod_cast hK12
  have hK6r : (6 : ℝ) ≤ K := by exact_mod_cast hK6
  have hK_pos : (0 : ℝ) < K := by linarith only [hK6r]
  have hH_ge : 6 * (K : ℝ) ^ 2 ≤ (bridgeH K : ℝ) := by
    have hH : (bridgeH K : ℝ) = 6 * (K : ℝ) ^ 2 + 6 * (K : ℝ) + 12 := by
      unfold bridgeH bridgeT bridgeHact bridgeHbuf; push_cast; ring
    linarith only [hH, hK_pos]
  have hH_le : (bridgeH K : ℝ) ≤ 9 * (K : ℝ) ^ 2 := bridgeH_le_nine_K_sq hK4
  have hH_pos : (0 : ℝ) < (bridgeH K : ℝ) := by nlinarith only [hH_ge, hK_pos]
  have hlog2 := log_two_gt_069
  have hlog2_lt := log_two_lt_070
  have hn_ge : (K : ℝ) / 12 ≤ (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Real.log 2 / 4) * (K : ℝ))
    have h1 : (Real.log 2 / 4) * (K : ℝ) - 1 < (n : ℝ) := by linarith only [hlt]
    have h2 : (K : ℝ) / 12 ≤ (Real.log 2 / 4) * (K : ℝ) - 1 := by
      nlinarith only [hlog2, hK12r]
    linarith only [h1, h2]
  have hn_le : (n : ℝ) ≤ (K : ℝ) := by
    have h1 := Nat.floor_le (by positivity : 0 ≤ (Real.log 2 / 4) * (K : ℝ))
    nlinarith only [h1, hlog2_lt, hK_pos]
  have hn_pos : (0 : ℝ) < n := by linarith only [hn_ge, hK_pos]
  have hHa : (bridgeH K : ℝ) ^ α ≤ max 1 (9 ^ α) * (K : ℝ) ^ (2 * α) := by
    have hbase : (K : ℝ) ^ 2 ≤ (bridgeH K : ℝ) := by nlinarith only [hH_ge, hK_pos]
    by_cases hα0 : 0 ≤ α
    · calc (bridgeH K : ℝ) ^ α ≤ (9 * (K : ℝ) ^ 2) ^ α :=
            Real.rpow_le_rpow hH_pos.le hH_le hα0
        _ = 9 ^ α * ((K : ℝ) ^ 2) ^ α := Real.mul_rpow (by norm_num) (by positivity)
        _ = 9 ^ α * (K : ℝ) ^ (2 * α) := by
            rw [← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul hK_pos.le]; norm_num
        _ ≤ max 1 (9 ^ α) * (K : ℝ) ^ (2 * α) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hK_pos.le _)
    · push_neg at hα0
      have h1 : (bridgeH K : ℝ) ^ α ≤ ((K : ℝ) ^ 2) ^ α :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbase hα0.le
      rw [← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul hK_pos.le] at h1
      have h2 : ((K : ℝ) ^ ((2 : ℕ) * α)) = (K : ℝ) ^ (2 * α) := by norm_num
      rw [h2] at h1
      calc (bridgeH K : ℝ) ^ α ≤ 1 * (K : ℝ) ^ (2 * α) := by linarith only [h1]
        _ ≤ max 1 (9 ^ α) * (K : ℝ) ^ (2 * α) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hK_pos.le _)
  have hsqrt : Real.sqrt (5 * Real.log (2 / (1 / 8 : ℝ)) / (n : ℝ)) ≤
      Real.sqrt (5 * Real.log 16 * 12) * (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h16 : (2 : ℝ) / (1 / 8 : ℝ) = 16 := by norm_num
    rw [h16]
    have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
    have hdiv : 5 * Real.log 16 / (n : ℝ) ≤ (5 * Real.log 16 * 12) / (K : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hK_pos]
      have h1 : (K : ℝ) ≤ 12 * (n : ℝ) := by linarith only [hn_ge]
      nlinarith only [h1, hlog16]
    calc Real.sqrt (5 * Real.log 16 / (n : ℝ))
        ≤ Real.sqrt ((5 * Real.log 16 * 12) / (K : ℝ)) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt (5 * Real.log 16 * 12) / Real.sqrt (K : ℝ) := Real.sqrt_div (by positivity) _
      _ = Real.sqrt (5 * Real.log 16 * 12) * (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hK_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have harg_le : 2 + (bridgeH K : ℝ) * 5 * (n : ℝ) / (1 / 8 : ℝ) ≤ 1000 * (K : ℝ) ^ 3 := by
    have h1 : (bridgeH K : ℝ) * 5 * (n : ℝ) / (1 / 8 : ℝ) = 40 * (bridgeH K : ℝ) * (n : ℝ) := by ring
    rw [h1]
    have h2 : 40 * (bridgeH K : ℝ) * (n : ℝ) ≤ 40 * (9 * (K : ℝ) ^ 2) * (K : ℝ) := by
      have h2a : 40 * (bridgeH K : ℝ) ≤ 40 * (9 * (K : ℝ) ^ 2) := by linarith only [hH_le]
      exact mul_le_mul h2a hn_le hn_pos.le (by positivity)
    have hK3 : (2 : ℝ) ≤ (K : ℝ) ^ 3 := by
      have hK2 : (36 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith only [hK6r]
      nlinarith only [hK2, hK6r]
    nlinarith only [h2, hK3]
  have harg_ge : (2 : ℝ) < 2 + (bridgeH K : ℝ) * 5 * (n : ℝ) / (1 / 8 : ℝ) := by
    have : 0 < (bridgeH K : ℝ) * 5 * (n : ℝ) / (1 / 8 : ℝ) := by positivity
    linarith only [this]
  have hlog_nn : 0 ≤ Real.log (2 + (bridgeH K : ℝ) * 5 * (n : ℝ) / (1 / 8 : ℝ)) :=
    Real.log_nonneg (by linarith only [harg_ge])
  have hlog_le : Real.log (2 + (bridgeH K : ℝ) * 5 * (n : ℝ) / (1 / 8 : ℝ)) ≤
      (100 / γ) * (K : ℝ) ^ (3 * γ) := by
    have h1 := log_le_rpow_div (x := 2 + (bridgeH K : ℝ) * 5 * (n : ℝ) / (1 / 8 : ℝ))
      (by linarith only [harg_ge]) hγ_pos
    have h2 : (2 + (bridgeH K : ℝ) * 5 * (n : ℝ) / (1 / 8 : ℝ)) ^ γ ≤ (1000 * (K : ℝ) ^ 3) ^ γ :=
      Real.rpow_le_rpow (by linarith only [harg_ge]) harg_le hγ_pos.le
    have h3 : (1000 * (K : ℝ) ^ 3) ^ γ = 1000 ^ γ * (K : ℝ) ^ (3 * γ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (K : ℝ) 3,
          ← Real.rpow_mul hK_pos.le]; norm_num
    have h1000 : (1000 : ℝ) ^ γ ≤ 100 := by
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1000) hγ_le_half)
        (by rw [← Real.sqrt_eq_rpow]; rw [Real.sqrt_le_iff]; norm_num)
    have h4 : (1000 * (K : ℝ) ^ 3) ^ γ / γ ≤ (100 / γ) * (K : ℝ) ^ (3 * γ) := by
      rw [h3, div_eq_mul_inv, div_eq_mul_inv]
      have : 1000 ^ γ * (K : ℝ) ^ (3 * γ) * γ⁻¹ ≤ 100 * (K : ℝ) ^ (3 * γ) * γ⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1000 (Real.rpow_nonneg hK_pos.le _)) (inv_nonneg.mpr hγ_pos.le)
      linarith only [this]
    have hdiv2 : (2 + (bridgeH K : ℝ) * 5 * (n : ℝ) / (1 / 8 : ℝ)) ^ γ / γ ≤
        (1000 * (K : ℝ) ^ 3) ^ γ / γ := div_le_div_of_nonneg_right h2 hγ_pos.le
    linarith only [h1, hdiv2, h4]
  have hlog_pow : (Real.log (2 + (bridgeH K : ℝ) * 5 * (n : ℝ) / (1 / 8 : ℝ))) ^ β ≤
      (100 / γ) ^ β * (K : ℝ) ^ (3 * β * γ) := by
    calc (Real.log (2 + (bridgeH K : ℝ) * 5 * (n : ℝ) / (1 / 8 : ℝ))) ^ β
        ≤ ((100 / γ) * (K : ℝ) ^ (3 * γ)) ^ β := Real.rpow_le_rpow hlog_nn hlog_le hβ
      _ = (100 / γ) ^ β * ((K : ℝ) ^ (3 * γ)) ^ β := Real.mul_rpow (by positivity) (by positivity)
      _ = (100 / γ) ^ β * (K : ℝ) ^ (3 * β * γ) := by
          rw [← Real.rpow_mul hK_pos.le]; congr 2; ring
  have hprod : A * (bridgeH K : ℝ) ^ α * Real.sqrt (5 * Real.log (2 / (1 / 8 : ℝ)) / (n : ℝ)) *
      (Real.log (2 + (bridgeH K : ℝ) * 5 * (n : ℝ) / (1 / 8 : ℝ))) ^ β ≤
      B * (K : ℝ) ^ (2 * α - 1 / 2 + 3 * β * γ) := by
    have h1 : A * (bridgeH K : ℝ) ^ α ≤ A * (max 1 (9 ^ α) * (K : ℝ) ^ (2 * α)) :=
      mul_le_mul_of_nonneg_left hHa hA.le
    have h2 : A * (bridgeH K : ℝ) ^ α * Real.sqrt (5 * Real.log (2 / (1 / 8 : ℝ)) / (n : ℝ)) ≤
        (A * (max 1 (9 ^ α) * (K : ℝ) ^ (2 * α))) *
          (Real.sqrt (5 * Real.log 16 * 12) * (K : ℝ) ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul h1 hsqrt (Real.sqrt_nonneg _) (by positivity)
    have h3 : A * (bridgeH K : ℝ) ^ α * Real.sqrt (5 * Real.log (2 / (1 / 8 : ℝ)) / (n : ℝ)) *
        (Real.log (2 + (bridgeH K : ℝ) * 5 * (n : ℝ) / (1 / 8 : ℝ))) ^ β ≤
        ((A * (max 1 (9 ^ α) * (K : ℝ) ^ (2 * α))) *
          (Real.sqrt (5 * Real.log 16 * 12) * (K : ℝ) ^ (-(1 / 2 : ℝ)))) *
          ((100 / γ) ^ β * (K : ℝ) ^ (3 * β * γ)) :=
      mul_le_mul h2 hlog_pow (Real.rpow_nonneg hlog_nn _) (by positivity)
    have hpow_comb : (K : ℝ) ^ (2 * α) * (K : ℝ) ^ (-(1 / 2 : ℝ)) * (K : ℝ) ^ (3 * β * γ) =
        (K : ℝ) ^ (2 * α - 1 / 2 + 3 * β * γ) := by
      rw [← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]
      congr 1
    have heq : ((A * (max 1 (9 ^ α) * (K : ℝ) ^ (2 * α))) *
          (Real.sqrt (5 * Real.log 16 * 12) * (K : ℝ) ^ (-(1 / 2 : ℝ)))) *
          ((100 / γ) ^ β * (K : ℝ) ^ (3 * β * γ)) =
        B * (K : ℝ) ^ (2 * α - 1 / 2 + 3 * β * γ) := by
      dsimp only [B]; rw [← hpow_comb]; ring
    linarith only [h3, heq]
  have hBK2 : B * (K : ℝ) ^ (2 * α - 1 / 2 + 3 * β * γ) < (K : ℝ) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hKB (Real.rpow_pos_of_pos hK_pos (2 * α - 1 / 2 + 3 * β * γ))
    have hadd : (K : ℝ) ^ p * (K : ℝ) ^ (2 * α - 1 / 2 + 3 * β * γ) = (K : ℝ) ^ 2 := by
      rw [← Real.rpow_add hK_pos]
      have hexp : p + (2 * α - 1 / 2 + 3 * β * γ) = ((2 : ℕ) : ℝ) := by dsimp only [p]; norm_num
      rw [hexp, Real.rpow_natCast]
    linarith only [hmul, hadd]
  linarith only [hprod, hBK2, hH_ge]

-- Special corollary for α = 1: refutes linear-H polylog bound
theorem theorem1_refutes_linear_H_polylog (A : ℝ) (hA : 0 < A) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (K : ℕ) (hK : 6 ≤ K),
      let hK4 : 4 ≤ K := by omega
      let H : ℝ := (bridgeH K : ℝ)
      let n : ℕ := Nat.floor ((Real.log 2 / 4) * (K : ℝ))
      let C0 : ℝ := 5
      let δ : ℝ := 1 / 8
      1 ≤ n ∧
      A * H * Real.sqrt (C0 * Real.log (2 / δ) / (n : ℝ)) *
          (Real.log (2 + H * C0 * (n : ℝ) / δ)) ^ β < H / 6 ∧
      (∀ alg : ObsDataset (bridgeH K) (BridgeState K) (Fin 3) n →
          PMF (HistPolicy (bridgeH K) (BridgeState K) (Fin 3)),
        max
          (learnerEventProb .init (bridgeModel1 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
            (fun π => J .init (bridgeModel1 K hK4 1 le_rfl) (bridgePi1 K).toHist -
              J .init (bridgeModel1 K hK4 1 le_rfl) π ≥ H / 6))
          (learnerEventProb .init (bridgeModel2 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
            (fun π => J .init (bridgeModel2 K hK4 1 le_rfl) (bridgePi2 K).toHist -
              J .init (bridgeModel2 K hK4 1 le_rfl) π ≥ H / 6)) > δ) := by
  obtain ⟨K, hK, hn1, hlt, hfail⟩ :=
    theorem1_refutes_alpha_lt_five_quarters 1 (by norm_num) A hA β hβ
  refine ⟨K, hK, hn1, ?_, hfail⟩
  simpa only [Real.rpow_one] using hlt

-- Section 3: Full Minimax Lower Bound Including |M| Scaling (Theorem 2)

-- Unified Parallel Bridge Construction for m ≥ 1 copies (horizon bridgeH K + 1)

abbrev ParState (m K : ℕ) := Option (Fin m × BridgeState K)

def parTrans (m K : ℕ) (hm : 0 < m) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam) :
    TransKernel (bridgeH K + 1) (ParState m K) (Fin 3) where
  P h s a s' :=
    if h0 : h.val = 0 then
      match s with
      | none =>
        match s' with
        | some (_, .init) => 1 / (m : ℝ)
        | _ => 0
      | some x => dirac (some x) s'
    else
      match s with
      | none => dirac none s'
      | some (j, sb) =>
        match s' with
        | none => 0
        | some (j', sb') =>
          if j' = j then bridgeP K hK lam ⟨h.val - 1, by omega⟩ sb a sb' else 0
  nonneg h s a s' := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    split_ifs with h0
    · cases s with
      | none =>
        cases s' with
        | none => exact le_refl 0
        | some x =>
          rcases x with ⟨_, sb⟩
          cases sb <;> dsimp only <;> first | exact le_refl 0 | positivity
      | some x => exact dirac_nonneg _ _
    · cases s with
      | none => exact dirac_nonneg _ _
      | some x =>
        cases s' with
        | none => exact le_refl 0
        | some y =>
          dsimp only; split_ifs
          · exact (bridgeTrans K hK lam hlam).nonneg _ _ _ _
          · exact le_refl 0
  sum_one h s a := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    split_ifs with h0
    · cases s with
      | none =>
        rw [Fintype.sum_option, Fintype.sum_prod_type]
        dsimp only
        rw [zero_add]
        trans (∑ _j : Fin m, (1 / (m : ℝ)))
        · apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_eq_single .init]
          · intro sb _ hne; cases sb <;> first | exact absurd rfl hne | rfl
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      | some x => exact sum_dirac _
    · cases s with
      | none => exact sum_dirac _
      | some x =>
        rw [Fintype.sum_option, zero_add, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x.1]
        · simp only [↓reduceIte]
          exact (bridgeTrans K hK lam hlam).sum_one ⟨h.val - 1, by omega⟩ x.2 a
        · intro j' _ hj'; simp [hj']
        · intro h'; exact absurd (Finset.mem_univ _) h'

def parRew (m K : ℕ) (lam : ℝ) (hlam : 1 ≤ lam) (σ : Fin m → Bool) :
    RewardFn (bridgeH K + 1) (ParState m K) (Fin 3) where
  r h s a :=
    if h0 : h.val = 0 then 0
    else
      match s with
      | none => 0
      | some (j, sb) =>
        if σ j = false then (bridgeRew1 K lam hlam).r ⟨h.val - 1, by omega⟩ sb a
        else (bridgeRew2 K lam hlam).r ⟨h.val - 1, by omega⟩ sb a
  nonneg h s a := by
    split_ifs
    · exact le_refl 0
    · cases s with
      | none => exact le_refl 0
      | some x =>
        dsimp only; split_ifs
        · exact (bridgeRew1 K lam hlam).nonneg _ _ _
        · exact (bridgeRew2 K lam hlam).nonneg _ _ _
  le_one h s a := by
    split_ifs
    · norm_num
    · cases s with
      | none => norm_num
      | some x =>
        dsimp only; split_ifs
        · exact (bridgeRew1 K lam hlam).le_one _ _ _
        · exact (bridgeRew2 K lam hlam).le_one _ _ _

def parModel (m K : ℕ) (hm : 0 < m) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam)
    (σ : Fin m → Bool) : LayeredModel (bridgeH K + 1) (ParState m K) (Fin 3) :=
  ⟨parTrans m K hm hK lam hlam, parRew m K lam hlam σ⟩

def parMu (m K : ℕ) (Cscale : ℝ) (hC : 1 ≤ Cscale) :
    MarkovPolicy (bridgeH K + 1) (ParState m K) (Fin 3) where
  prob h s a :=
    if h0 : h.val = 0 then half01 a
    else
      match s with
      | none => half01 a
      | some (_, sb) => (bridgeMu K Cscale hC).prob ⟨h.val - 1, by omega⟩ sb a
  nonneg h s a := by
    split_ifs
    · exact half01_nonneg a
    · cases s with
      | none => exact half01_nonneg a
      | some x => exact (bridgeMu K Cscale hC).nonneg _ _ _
  sum_one h s := by
    split_ifs
    · exact half01_sum
    · cases s with
      | none => exact half01_sum
      | some x => exact (bridgeMu K Cscale hC).sum_one _ _

def parPiOpt (m K : ℕ) (σ : Fin m → Bool) :
    MarkovPolicy (bridgeH K + 1) (ParState m K) (Fin 3) where
  prob h s a :=
    if h0 : h.val = 0 then half01 a
    else
      match s with
      | none => half01 a
      | some (j, sb) =>
        if σ j = false then (bridgePi1 K).prob ⟨h.val - 1, by omega⟩ sb a
        else (bridgePi2 K).prob ⟨h.val - 1, by omega⟩ sb a
  nonneg h s a := by
    split_ifs
    · exact half01_nonneg a
    · cases s with
      | none => exact half01_nonneg a
      | some x =>
        dsimp only; split_ifs
        · exact (bridgePi1 K).nonneg _ _ _
        · exact (bridgePi2 K).nonneg _ _ _
  sum_one h s := by
    split_ifs
    · exact half01_sum
    · cases s with
      | none => exact half01_sum
      | some x =>
        dsimp only; split_ifs
        · exact (bridgePi1 K).sum_one _ _
        · exact (bridgePi2 K).sum_one _ _

-- Trajectory lift & policy slice connecting ParallelBridge directly to Bridge

def liftTraj {m K : ℕ} (a0 : Fin 3) (j : Fin m)
    (τ : Traj (bridgeH K) (BridgeState K) (Fin 3)) :
    Traj (bridgeH K + 1) (ParState m K) (Fin 3) :=
  fun h =>
    if h0 : h.val = 0 then (none, a0)
    else (some (j, (τ ⟨h.val - 1, by omega⟩).1), (τ ⟨h.val - 1, by omega⟩).2)

def liftHist {m K : ℕ} (a0 : Fin 3) (j : Fin m) {k : ℕ}
    (hist : Hist (BridgeState K) (Fin 3) k) : Hist (ParState m K) (Fin 3) (k + 1) :=
  (fun t => if ht : t.val = 0 then (none, a0) else (some (j, (hist.1 ⟨t.val - 1, by omega⟩).1), (hist.1 ⟨t.val - 1, by omega⟩).2),
   some (j, hist.2))

def slicePolicy {m K : ℕ} (π : HistPolicy (bridgeH K + 1) (ParState m K) (Fin 3))
    (a0 : Fin 3) (j : Fin m) : HistPolicy (bridgeH K) (BridgeState K) (Fin 3) where
  prob h hist a := π.prob ⟨h.val + 1, by omega⟩ (liftHist a0 j hist) a
  nonneg h hist a := π.nonneg _ _ _
  sum_one h hist := π.sum_one _ _

lemma liftTraj_inj {m K : ℕ} :
    Function.Injective (fun x : Fin 3 × Fin m × Traj (bridgeH K) (BridgeState K) (Fin 3) =>
      liftTraj x.1 x.2.1 x.2.2) := by
  rintro ⟨a1, j1, τ1⟩ ⟨a2, j2, τ2⟩ heq
  have hHpos := bridgeH_pos K
  have h0 := congrFun heq ⟨0, by omega⟩
  dsimp only [liftTraj] at h0
  rw [dif_pos rfl, dif_pos rfl] at h0
  have ha : a1 = a2 := (Prod.mk.inj h0).2
  have h1 := congrFun heq ⟨1, by omega⟩
  dsimp only [liftTraj] at h1
  rw [dif_neg (by omega), dif_neg (by omega)] at h1
  have hj : j1 = j2 := (Prod.mk.inj (Option.some.inj (Prod.mk.inj h1).1)).1
  subst ha; subst hj
  have hτ : τ1 = τ2 := by
    funext h
    have hh := congrFun heq ⟨h.val + 1, by omega⟩
    dsimp only [liftTraj] at hh
    rw [dif_neg (by omega), dif_neg (by omega)] at hh
    have hfst := (Prod.mk.inj (Option.some.inj (Prod.mk.inj hh).1)).2
    have hsnd := (Prod.mk.inj hh).2
    have hidx : (⟨h.val + 1 - 1, by omega⟩ : Fin (bridgeH K)) = h := Fin.ext (by simp)
    rw [hidx] at hfst hsnd
    exact Prod.ext hfst hsnd
  subst hτ; rfl

lemma par_trajProb_lift {m K : ℕ} (hm : 0 < m) (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : HistPolicy (bridgeH K + 1) (ParState m K) (Fin 3))
    (a0 : Fin 3) (j : Fin m) (τ : Traj (bridgeH K) (BridgeState K) (Fin 3)) :
    trajProb none (parTrans m K hm hK lam hlam) π (liftTraj a0 j τ) =
      π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 * (1 / (m : ℝ)) *
        trajProb .init (bridgeTrans K hK lam hlam) (slicePolicy π a0 j) τ := by
  have hHpos := bridgeH_pos K
  rw [trajProb_eq_prod, trajProb_eq_prod]
  have hstart : (liftTraj a0 j τ ⟨0, by omega⟩).1 = none := by
    unfold liftTraj; rw [dif_pos rfl]
  simp only [Nat.zero_lt_succ, ↓reduceDIte, hstart, ↓reduceIte, one_mul, hHpos]
  rw [Fin.prod_univ_succ]
  have hpi0 : π.prob 0 (trajHist (liftTraj a0 j τ) 0) (liftTraj a0 j τ 0).2 =
      π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 := by
    have h1 : (liftTraj a0 j τ 0).2 = a0 := by unfold liftTraj; rw [dif_pos (Fin.val_zero _)]
    have h2 : trajHist (liftTraj a0 j τ) 0 = (Fin.elim0, none) := by
      unfold trajHist
      apply Prod.ext
      · funext t; exact Fin.elim0 t
      · unfold liftTraj; rw [dif_pos (Fin.val_zero _)]
    rw [h1, h2]; rfl
  have hpi_tail : (∏ h : Fin (bridgeH K),
      π.prob h.succ (trajHist (liftTraj a0 j τ) h.succ) (liftTraj a0 j τ h.succ).2) =
      ∏ h : Fin (bridgeH K), (slicePolicy π a0 j).prob h (trajHist τ h) (τ h).2 := by
    apply Finset.prod_congr rfl; intro h _
    dsimp only [slicePolicy]
    have hact : (liftTraj a0 j τ h.succ).2 = (τ h).2 := by
      unfold liftTraj; rw [dif_neg (by simp)]
      have : (⟨h.succ.val - 1, by have := h.isLt; simp⟩ : Fin (bridgeH K)) = h := Fin.ext (by simp)
      dsimp only; rw [this]
    have hhist : trajHist (liftTraj a0 j τ) h.succ = liftHist a0 j (trajHist τ h) := by
      unfold trajHist liftHist trajPrefix
      apply Prod.ext
      · funext t; rfl
      · dsimp only [liftTraj]; rw [dif_neg (by simp)]
        have : (⟨h.succ.val - 1, by have := h.isLt; simp⟩ : Fin (bridgeH K)) = h := Fin.ext (by simp)
        dsimp only; rw [this]
    rw [hact, hhist]; rfl
  have hP_split : (∏ h : Fin (bridgeH K + 1 - 1),
      (parTrans m K hm hK lam hlam).P ⟨h.val, by omega⟩
        (liftTraj a0 j τ ⟨h.val, by omega⟩).1 (liftTraj a0 j τ ⟨h.val, by omega⟩).2
        (liftTraj a0 j τ ⟨h.val + 1, by omega⟩).1) =
      (1 / (m : ℝ)) * (if (τ ⟨0, hHpos⟩).1 = .init then (1 : ℝ) else 0) *
        (∏ h : Fin (bridgeH K - 1),
          (bridgeTrans K hK lam hlam).P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1
            (τ ⟨h.val, by omega⟩).2 (τ ⟨h.val + 1, by omega⟩).1) := by
    have heqH : bridgeH K + 1 - 1 = (bridgeH K - 1) + 1 := by omega
    let f : Fin (bridgeH K) → ℝ := fun h =>
      (parTrans m K hm hK lam hlam).P ⟨h.val, by omega⟩
        (liftTraj a0 j τ ⟨h.val, by omega⟩).1 (liftTraj a0 j τ ⟨h.val, by omega⟩).2
        (liftTraj a0 j τ ⟨h.val + 1, by omega⟩).1
    have hprod_eq : (∏ h : Fin (bridgeH K + 1 - 1),
        (parTrans m K hm hK lam hlam).P ⟨h.val, by omega⟩
          (liftTraj a0 j τ ⟨h.val, by omega⟩).1 (liftTraj a0 j τ ⟨h.val, by omega⟩).2
          (liftTraj a0 j τ ⟨h.val + 1, by omega⟩).1) = ∏ h : Fin ((bridgeH K - 1) + 1),
        f ⟨h.val, by omega⟩ := by
      refine Finset.prod_bij (fun h _ => ⟨h.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hprod_eq, Fin.prod_univ_succ]
    have hf0 : f ⟨0, hHpos⟩ = (1 / (m : ℝ)) * (if (τ ⟨0, hHpos⟩).1 = .init then 1 else 0) := by
      dsimp only [f, parTrans, liftTraj]
      rw [dif_pos rfl, dif_pos rfl, dif_neg (by omega)]
      dsimp only
      have h0eq : (⟨0 + 1 - 1, by omega⟩ : Fin (bridgeH K)) = ⟨0, hHpos⟩ := rfl
      rw [h0eq]
      cases (τ ⟨0, hHpos⟩).1 <;> simp
    have hftail : (∏ h : Fin (bridgeH K - 1), f ⟨h.succ.val, by omega⟩) =
        ∏ h : Fin (bridgeH K - 1),
          (bridgeTrans K hK lam hlam).P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1
            (τ ⟨h.val, by omega⟩).2 (τ ⟨h.val + 1, by omega⟩).1 := by
      apply Finset.prod_congr rfl; intro h _
      dsimp only [f, parTrans, liftTraj, bridgeTrans]
      have hne1 : h.succ.val ≠ 0 := by simp
      have hne2 : h.succ.val + 1 ≠ 0 := by omega
      rw [dif_neg hne1, dif_neg hne1, dif_neg hne2]
      dsimp only
      rw [if_pos rfl]
      congr 1
    have h0fin : (⟨(0 : Fin ((bridgeH K - 1) + 1)).val, by omega⟩ : Fin (bridgeH K)) = ⟨0, hHpos⟩ :=
      Fin.ext (by simp)
    rw [h0fin, hf0, hftail]
  rw [hpi0, hpi_tail, hP_split]; ring

lemma par_trajProb_pos_exists_lift {m K : ℕ} (hm : 0 < m) (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : HistPolicy (bridgeH K + 1) (ParState m K) (Fin 3))
    (τ : Traj (bridgeH K + 1) (ParState m K) (Fin 3))
    (hpos : 0 < trajProb none (parTrans m K hm hK lam hlam) π τ) :
    ∃ (a0 : Fin 3) (j : Fin m) (τ_in : Traj (bridgeH K) (BridgeState K) (Fin 3)),
      τ = liftTraj a0 j τ_in := by
  have hHpos := bridgeH_pos K
  have h0 : (τ ⟨0, by omega⟩).1 = none := by
    by_contra hne
    rw [trajProb_eq_prod] at hpos
    simp only [Nat.zero_lt_succ, ↓reduceDIte, hne, ↓reduceIte, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hstep0 := trajProb_pos_step_trans hpos (t := 0) (by omega)
  dsimp only [parTrans] at hstep0
  rw [dif_pos rfl, h0] at hstep0
  have h1_some : ∃ j : Fin m, (τ ⟨1, by omega⟩).1 = some (j, .init) := by
    cases hst1 : (τ ⟨1, by omega⟩).1 with
    | none => rw [hst1] at hstep0; exact absurd hstep0 (lt_irrefl 0)
    | some x =>
      rcases x with ⟨j, sb⟩
      rw [hst1] at hstep0
      cases sb with
      | init => exact ⟨j, rfl⟩
      | _ => exact absurd hstep0 (lt_irrefl 0)
  rcases h1_some with ⟨j, hj1⟩
  have hstay : ∀ (t : ℕ) (ht : t < bridgeH K), ∃ sb : BridgeState K, (τ ⟨t + 1, by omega⟩).1 = some (j, sb) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨.init, hj1⟩
    | succ u ih =>
      intro hu
      rcases ih (by omega) with ⟨sb_u, hsu⟩
      have hst := trajProb_pos_step_trans hpos (t := u + 1) (by omega)
      dsimp only [parTrans] at hst
      rw [dif_neg (by omega), hsu] at hst
      cases hnext : (τ ⟨u + 2, by omega⟩).1 with
      | none => rw [hnext] at hst; exact absurd hst (lt_irrefl 0)
      | some y =>
        rw [hnext] at hst; dsimp only at hst
        by_cases hjeq : y.1 = j
        · exact ⟨y.2, by rw [← hjeq]⟩
        · rw [if_neg hjeq] at hst; exact absurd hst (lt_irrefl 0)
  let τ_in : Traj (bridgeH K) (BridgeState K) (Fin 3) := fun h =>
    ((hstay h.val h.isLt).choose, (τ ⟨h.val + 1, by omega⟩).2)
  refine ⟨(τ ⟨0, by omega⟩).2, j, τ_in, ?_⟩
  funext h
  unfold liftTraj
  by_cases hh0 : h.val = 0
  · rw [dif_pos hh0]
    have heq0 : h = ⟨0, by omega⟩ := Fin.ext hh0
    rw [heq0, ← h0]
  · rw [dif_neg hh0]
    have hidx : (⟨h.val - 1 + 1, by omega⟩ : Fin (bridgeH K + 1)) = h := Fin.ext (by dsimp; omega)
    have hs := (hstay (h.val - 1) (by omega)).choose_spec
    dsimp only [τ_in]
    apply Prod.ext
    · rw [← hs, hidx]
    · exact congrArg (fun x => (τ x).2) hidx.symm

lemma par_sum_trajProb {m K : ℕ} (hm : 0 < m) (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : HistPolicy (bridgeH K + 1) (ParState m K) (Fin 3))
    (f : Traj (bridgeH K + 1) (ParState m K) (Fin 3) → ℝ) :
    ∑ τ : Traj (bridgeH K + 1) (ParState m K) (Fin 3),
        trajProb none (parTrans m K hm hK lam hlam) π τ * f τ =
      ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
        ((1 / (m : ℝ)) * ∑ j : Fin m, ∑ τ_in : Traj (bridgeH K) (BridgeState K) (Fin 3),
          trajProb .init (bridgeTrans K hK lam hlam) (slicePolicy π a0 j) τ_in *
            f (liftTraj a0 j τ_in)) := by
  let S_img : Finset (Traj (bridgeH K + 1) (ParState m K) (Fin 3)) :=
    Finset.univ.image (fun x : Fin 3 × Fin m × Traj (bridgeH K) (BridgeState K) (Fin 3) =>
      liftTraj x.1 x.2.1 x.2.2)
  have hsub : ∑ τ : Traj (bridgeH K + 1) (ParState m K) (Fin 3),
      trajProb none (parTrans m K hm hK lam hlam) π τ * f τ =
      ∑ τ ∈ S_img, trajProb none (parTrans m K hm hK lam hlam) π τ * f τ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro τ _ hnot
    have hz : trajProb none (parTrans m K hm hK lam hlam) π τ = 0 := by
      by_contra hne
      have hpos : 0 < trajProb none (parTrans m K hm hK lam hlam) π τ :=
        lt_of_le_of_ne (trajProb_nonneg _ _ _ _) (Ne.symm hne)
      rcases par_trajProb_pos_exists_lift hm hK hlam π τ hpos with ⟨a0, j, τ_in, rfl⟩
      exact hnot (Finset.mem_image.mpr ⟨(a0, j, τ_in), Finset.mem_univ _, rfl⟩)
    rw [hz, zero_mul]
  rw [hsub, Finset.sum_image (fun x _ y _ hxy => liftTraj_inj hxy)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a0 _
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro τ_in _
  rw [par_trajProb_lift hm hK hlam π a0 j τ_in]; ring

lemma par_totalReward_lift {m K : ℕ} {lam : ℝ} (hlam : 1 ≤ lam)
    (σ : Fin m → Bool) (a0 : Fin 3) (j : Fin m) (τ : Traj (bridgeH K) (BridgeState K) (Fin 3)) :
    totalReward (parRew m K lam hlam σ) (liftTraj a0 j τ) =
      if σ j = false then totalReward (bridgeRew1 K lam hlam) τ
      else totalReward (bridgeRew2 K lam hlam) τ := by
  unfold totalReward
  rw [Fin.sum_univ_succ]
  have h0 : (parRew m K lam hlam σ).r 0 (liftTraj a0 j τ 0).1 (liftTraj a0 j τ 0).2 = 0 := by
    unfold parRew; dsimp only; rw [dif_pos (Fin.val_zero _)]
  rw [h0, zero_add]
  by_cases hσ : σ j = false
  · rw [if_pos hσ]
    apply Finset.sum_congr rfl; intro h _
    unfold parRew liftTraj; dsimp only; rw [dif_neg (by simp), dif_neg (by simp)]
    dsimp only; rw [if_pos hσ]
    have hidx : (⟨h.succ.val - 1, by have := h.isLt; simp⟩ : Fin (bridgeH K)) = h := Fin.ext (by simp)
    rw [hidx]
  · rw [if_neg hσ]
    apply Finset.sum_congr rfl; intro h _
    unfold parRew liftTraj; dsimp only; rw [dif_neg (by simp), dif_neg (by simp)]
    dsimp only; rw [if_neg hσ]
    have hidx : (⟨h.succ.val - 1, by have := h.isLt; simp⟩ : Fin (bridgeH K)) = h := Fin.ext (by simp)
    rw [hidx]

def copyModel (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam) (b : Bool) :
    LayeredModel (bridgeH K) (BridgeState K) (Fin 3) :=
  if b = false then bridgeModel1 K hK lam hlam else bridgeModel2 K hK lam hlam

def copyPiOpt (K : ℕ) (b : Bool) : MarkovPolicy (bridgeH K) (BridgeState K) (Fin 3) :=
  if b = false then bridgePi1 K else bridgePi2 K

lemma par_J_eq_avg {m K : ℕ} (hm : 0 < m) (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (σ : Fin m → Bool) (π : HistPolicy (bridgeH K + 1) (ParState m K) (Fin 3)) :
    J none (parModel m K hm hK lam hlam σ) π =
      ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
        ((1 / (m : ℝ)) * ∑ j : Fin m, J .init (copyModel K hK lam hlam (σ j)) (slicePolicy π a0 j)) := by
  unfold J
  dsimp only [parModel]
  rw [par_sum_trajProb hm hK hlam π]
  apply Finset.sum_congr rfl; intro a0 _
  congr 2
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro τ_in _
  rw [par_totalReward_lift hlam σ a0 j τ_in]
  unfold copyModel; split_ifs <;> rfl

lemma par_slice_opt {m K : ℕ} (σ : Fin m → Bool) (a0 : Fin 3) (j : Fin m) :
    slicePolicy (parPiOpt m K σ).toHist a0 j = (copyPiOpt K (σ j)).toHist := by
  unfold slicePolicy parPiOpt copyPiOpt MarkovPolicy.toHist
  congr 1
  funext h hist a
  dsimp only [liftHist]
  rw [dif_neg (by omega)]
  have hidx : (⟨h.val + 1 - 1, by omega⟩ : Fin (bridgeH K)) = h := Fin.ext (by simp)
  rw [hidx]
  cases σ j <;> simp

lemma par_slice_mu {m K : ℕ} (Cscale : ℝ) (hC : 1 ≤ Cscale) (a0 : Fin 3) (j : Fin m) :
    slicePolicy (parMu m K Cscale hC).toHist a0 j = (bridgeMu K Cscale hC).toHist := by
  unfold slicePolicy parMu MarkovPolicy.toHist
  congr 1

lemma par_J_opt_eq {m K : ℕ} (hm : 0 < m) (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (σ : Fin m → Bool) :
    J none (parModel m K hm hK lam hlam σ) (parPiOpt m K σ).toHist =
      (1 / (m : ℝ)) * ∑ j : Fin m, J .init (copyModel K hK lam hlam (σ j)) (copyPiOpt K (σ j)).toHist := by
  rw [par_J_eq_avg hm hK hlam σ (parPiOpt m K σ).toHist]
  have hinner : ∀ a0 : Fin 3,
      ∑ j : Fin m, J .init (copyModel K hK lam hlam (σ j)) (slicePolicy (parPiOpt m K σ).toHist a0 j) =
      ∑ j : Fin m, J .init (copyModel K hK lam hlam (σ j)) (copyPiOpt K (σ j)).toHist := by
    intro a0; apply Finset.sum_congr rfl; intro j _
    rw [par_slice_opt σ a0 j]
  simp_rw [hinner, ← Finset.sum_mul]
  have hsum1 : ∑ a0 : Fin 3, (parPiOpt m K σ).toHist.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 = 1 :=
    (parPiOpt m K σ).toHist.sum_one _ _
  rw [hsum1, one_mul]

lemma par_is_optimal {m K : ℕ} (hm : 0 < m) (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (σ : Fin m → Bool) :
    IsOptimalMarkov none (parModel m K hm hK lam hlam σ) (parPiOpt m K σ) := by
  intro π
  rw [par_J_eq_avg hm hK hlam σ π, par_J_opt_eq hm hK hlam σ]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∀ a0 : Fin 3,
      (1 / (m : ℝ)) * ∑ j : Fin m, J .init (copyModel K hK lam hlam (σ j)) (slicePolicy π a0 j) ≤
      (1 / (m : ℝ)) * ∑ j : Fin m, J .init (copyModel K hK lam hlam (σ j)) (copyPiOpt K (σ j)).toHist := by
    intro a0
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro j _
    unfold copyModel copyPiOpt
    cases σ j
    · simp only [↓reduceIte]; exact lemma2_3_opt_pi1 hK hlam _
    · simp only [Bool.true_eq_false, ↓reduceIte]; exact lemma2_3_opt_pi2 hK hlam _
  calc ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
          ((1 / (m : ℝ)) * ∑ j : Fin m, J .init (copyModel K hK lam hlam (σ j)) (slicePolicy π a0 j))
      ≤ ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
          ((1 / (m : ℝ)) * ∑ j : Fin m, J .init (copyModel K hK lam hlam (σ j)) (copyPiOpt K (σ j)).toHist) :=
        Finset.sum_le_sum (fun a0 _ => mul_le_mul_of_nonneg_left (h1 a0) (π.nonneg _ _ _))
    _ = (1 / (m : ℝ)) * ∑ j : Fin m, J .init (copyModel K hK lam hlam (σ j)) (copyPiOpt K (σ j)).toHist := by
        rw [← Finset.sum_mul, π.sum_one, one_mul]

lemma par_occSA_eq {m K : ℕ} (hm : 0 < m) (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    (π : HistPolicy (bridgeH K + 1) (ParState m K) (Fin 3)) (h : Fin (bridgeH K + 1))
    (s : ParState m K) (a : Fin 3) :
    occSA none (parTrans m K hm hK lam hlam) π h s a =
      if h0 : h.val = 0 then
        if s = none then π.prob ⟨0, by omega⟩ (Fin.elim0, none) a else 0
      else
        match s with
        | none => 0
        | some (j, sb) =>
          (1 / (m : ℝ)) * ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
            occSA .init (bridgeTrans K hK lam hlam) (slicePolicy π a0 j) ⟨h.val - 1, by omega⟩ sb a := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hrew : occSA none (parTrans m K hm hK lam hlam) π h s a =
      ∑ τ : Traj (bridgeH K + 1) (ParState m K) (Fin 3),
        trajProb none (parTrans m K hm hK lam hlam) π τ *
          (if (τ h).1 = s ∧ (τ h).2 = a then (1 : ℝ) else 0) := by
    unfold occSA; apply Finset.sum_congr rfl; intro τ _; split_ifs <;> ring
  rw [hrew, par_sum_trajProb hm hK hlam π]
  by_cases h0 : h.val = 0
  · rw [dif_pos h0]
    have hterm : ∀ (a0 : Fin 3) (j : Fin m) (τ_in : Traj (bridgeH K) (BridgeState K) (Fin 3)),
        (if (liftTraj a0 j τ_in h).1 = s ∧ (liftTraj a0 j τ_in h).2 = a then (1 : ℝ) else 0) =
          if none = s ∧ a0 = a then 1 else 0 := by
      intro a0 j τ_in; unfold liftTraj; rw [dif_pos h0]
    simp only [hterm, ← Finset.sum_mul, sum_trajProb_eq_one, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsimp : ∀ a0 : Fin 3,
        π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
          ((1 / (m : ℝ)) * ((m : ℝ) * if none = s ∧ a0 = a then (1 : ℝ) else 0)) =
        if s = none ∧ a0 = a then π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 else 0 := by
      intro a0
      by_cases hs : s = none
      · subst hs
        by_cases ha : a0 = a
        · simp [ha]; field_simp
        · simp [ha]
      · have hns : none ≠ s := Ne.symm hs
        simp [hs, hns]
    simp_rw [hsimp]
    by_cases hs : s = none
    · rw [if_pos hs]; simp [hs]
    · rw [if_neg hs]; simp [hs]
  · rw [dif_neg h0]
    cases s with
    | none =>
      have hterm : ∀ (a0 : Fin 3) (j : Fin m) (τ_in : Traj (bridgeH K) (BridgeState K) (Fin 3)),
          (if (liftTraj a0 j τ_in h).1 = none ∧ (liftTraj a0 j τ_in h).2 = a then (1 : ℝ) else 0) = 0 := by
        intro a0 j τ_in; unfold liftTraj; rw [dif_neg h0]; simp
      simp [hterm]
    | some x =>
      rcases x with ⟨j0, sb⟩
      dsimp only
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a0 _
      have hj_sum : ∑ j : Fin m, ∑ τ_in : Traj (bridgeH K) (BridgeState K) (Fin 3),
          trajProb .init (bridgeTrans K hK lam hlam) (slicePolicy π a0 j) τ_in *
            (if (liftTraj a0 j τ_in h).1 = some (j0, sb) ∧ (liftTraj a0 j τ_in h).2 = a then (1 : ℝ) else 0) =
          occSA .init (bridgeTrans K hK lam hlam) (slicePolicy π a0 j0) ⟨h.val - 1, by omega⟩ sb a := by
        rw [Finset.sum_eq_single j0]
        · unfold occSA; apply Finset.sum_congr rfl; intro τ_in _
          unfold liftTraj; rw [dif_neg h0]; dsimp only
          split_ifs <;> simp_all
        · intro j _ hj
          apply Finset.sum_eq_zero; intro τ_in _
          unfold liftTraj; rw [dif_neg h0]; simp [hj]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hj_sum]; ring

lemma par_has_coverage {m K : ℕ} (hm : 0 < m) (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {Cscale : ℝ} (hC : 1 ≤ Cscale) (σ : Fin m → Bool) :
    HasCoverage none (parTrans m K hm hK lam hlam) (parMu m K Cscale hC) (parPiOpt m K σ) (5 * Cscale) := by
  have hcov := lemma2_4_cov_five hK hlam hC
  have hCpos : 0 ≤ Cscale := by linarith only [hC]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨by linarith only [hCpos], ?_⟩
  intro h s a
  rw [par_occSA_eq hm hK hlam (parPiOpt m K σ).toHist h s a,
      par_occSA_eq hm hK hlam (parMu m K Cscale hC).toHist h s a]
  by_cases h0 : h.val = 0
  · rw [dif_pos h0, dif_pos h0]
    by_cases hs : s = none
    · rw [if_pos hs, if_pos hs]
      have hp1 : (parPiOpt m K σ).toHist.prob ⟨0, by omega⟩ (Fin.elim0, none) a = half01 a := by
        unfold parPiOpt MarkovPolicy.toHist; dsimp only; rw [dif_pos rfl]
      have hp2 : (parMu m K Cscale hC).toHist.prob ⟨0, by omega⟩ (Fin.elim0, none) a = half01 a := by
        unfold parMu MarkovPolicy.toHist; dsimp only; rw [dif_pos rfl]
      rw [hp1, hp2]
      have hnn := half01_nonneg a
      nlinarith only [hC, hnn]
    · rw [if_neg hs, if_neg hs, mul_zero]
  · rw [dif_neg h0, dif_neg h0]
    cases s with
    | none => simp
    | some x =>
      rcases x with ⟨j, sb⟩
      dsimp only
      simp_rw [par_slice_opt σ _ j, par_slice_mu Cscale hC _ j]
      simp_rw [← Finset.sum_mul, (parPiOpt m K σ).toHist.sum_one, (parMu m K Cscale hC).toHist.sum_one, one_mul]
      have hc : occSA .init (bridgeTrans K hK lam hlam) (copyPiOpt K (σ j)).toHist ⟨h.val - 1, by omega⟩ sb a ≤
          (5 * Cscale) * occSA .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist ⟨h.val - 1, by omega⟩ sb a := by
        unfold copyPiOpt; cases σ j
        · simp only [↓reduceIte]; exact hcov.1.2 _ _ _
        · simp only [Bool.true_eq_false, ↓reduceIte]; exact hcov.2.2 _ _ _
      have h1 : (1 / (m : ℝ)) * occSA .init (bridgeTrans K hK lam hlam) (copyPiOpt K (σ j)).toHist ⟨h.val - 1, by omega⟩ sb a ≤
          (1 / (m : ℝ)) * ((5 * Cscale) * occSA .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist ⟨h.val - 1, by omega⟩ sb a) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      linarith only [h1]

lemma par_models_injective {m K : ℕ} (hm : 0 < m) (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) :
    Function.Injective (parModel m K hm hK lam hlam) := by
  intro σ1 σ2 heq
  funext j
  by_contra hne
  have hTge := bridgeT_ge K hK
  have h2_lt : 2 < bridgeH K + 1 := by unfold bridgeH; omega
  have hr : (parRew m K lam hlam σ1).r ⟨2, h2_lt⟩ (some (j, .top)) 0 =
      (parRew m K lam hlam σ2).r ⟨2, h2_lt⟩ (some (j, .top)) 0 :=
    congrFun (congrFun (congrFun (congrArg RewardFn.r (congrArg LayeredModel.rew heq)) ⟨2, h2_lt⟩) (some (j, .top))) 0
  unfold parRew at hr; dsimp only at hr
  rw [dif_neg (by omega), dif_neg (by omega)] at hr
  have h1r : (bridgeRew1 K lam hlam).r ⟨1, by unfold bridgeH; omega⟩ .top 0 = 1 := by
    unfold bridgeRew1; dsimp only; rw [if_neg (by omega), if_pos (by omega), if_pos rfl]
  have h2r : (bridgeRew2 K lam hlam).r ⟨1, by unfold bridgeH; omega⟩ .top 0 = 0 := by
    unfold bridgeRew2; dsimp only; rw [if_neg (by omega), if_pos (by omega), if_neg (by intro hc; cases hc)]
  cases hσ1 : σ1 j <;> cases hσ2 : σ2 j
  · exact hne (by rw [hσ1, hσ2])
  · rw [hσ1, hσ2] at hr; simp only [↓reduceIte, Bool.true_eq_false] at hr
    rw [h1r, h2r] at hr; norm_num at hr
  · rw [hσ1, hσ2] at hr; simp only [↓reduceIte, Bool.true_eq_false] at hr
    rw [h1r, h2r] at hr; norm_num at hr
  · exact hne (by rw [hσ1, hσ2])

-- Constant stage-0 reward models for padding Case 1 of Theorem 2 to 2^m distinct models
def parConstRew (m K : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    RewardFn (bridgeH K + 1) (ParState m K) (Fin 3) where
  r h _ _ := if h.val = 0 then c else 0
  nonneg h _ _ := by split_ifs; exact hc0; exact le_refl 0
  le_one h _ _ := by split_ifs; exact hc1; norm_num

lemma parConstRew_opt_mu {m K : ℕ} (hm : 0 < m) (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {Cscale : ℝ} (hC : 1 ≤ Cscale) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsOptimalMarkov none ⟨parTrans m K hm hK lam hlam, parConstRew m K c hc0 hc1⟩
      (parMu m K Cscale hC) := by
  intro π
  have htot : ∀ τ : Traj (bridgeH K + 1) (ParState m K) (Fin 3),
      totalReward (parConstRew m K c hc0 hc1) τ = c := by
    intro τ; unfold totalReward parConstRew
    rw [Fin.sum_univ_succ]; simp
  unfold J
  simp_rw [htot, ← Finset.sum_mul, sum_trajProb_eq_one, one_mul]
  exact le_refl c

-- Disagreement predicate on parallel trajectories
def parCopyIdx {m K : ℕ} (hm : 0 < m) (τ : Traj (bridgeH K + 1) (ParState m K) (Fin 3)) : Fin m :=
  match (τ ⟨1, by have := bridgeH_pos K; omega⟩).1 with
  | some (j, _) => j
  | none => ⟨0, hm⟩

def parTailTraj {m K : ℕ} (τ : Traj (bridgeH K + 1) (ParState m K) (Fin 3)) :
    Traj (bridgeH K) (BridgeState K) (Fin 3) :=
  fun h =>
    match (τ ⟨h.val + 1, by omega⟩).1 with
    | some (_, sb) => (sb, (τ ⟨h.val + 1, by omega⟩).2)
    | none => (.init, (τ ⟨h.val + 1, by omega⟩).2)

def parIsDisagree {m K : ℕ} (lam : ℝ) (hlam : 1 ≤ lam)
    (τ : Traj (bridgeH K + 1) (ParState m K) (Fin 3)) : Prop :=
  totalReward (bridgeRew1 K lam hlam) (parTailTraj τ) ≠
    totalReward (bridgeRew2 K lam hlam) (parTailTraj τ)

lemma parTailTraj_lift {m K : ℕ} (a0 : Fin 3) (j : Fin m)
    (τ : Traj (bridgeH K) (BridgeState K) (Fin 3)) :
    parTailTraj (liftTraj a0 j τ) = τ := by
  funext h; unfold parTailTraj liftTraj
  rw [dif_neg (by dsimp; omega)]; dsimp only
  have hidx : (⟨h.val + 1 - 1, by omega⟩ : Fin (bridgeH K)) = h := Fin.ext (by simp)
  rw [hidx]

lemma parCopyIdx_lift {m K : ℕ} (hm : 0 < m) (a0 : Fin 3) (j : Fin m)
    (τ : Traj (bridgeH K) (BridgeState K) (Fin 3)) :
    parCopyIdx hm (liftTraj a0 j τ) = j := by
  unfold parCopyIdx liftTraj
  rw [dif_neg (by simp)]

lemma par_disagree_prob_le {m K : ℕ} (hm : 0 < m) (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
    {Cscale : ℝ} (hC : 1 ≤ Cscale) :
    (∑ τ : Traj (bridgeH K + 1) (ParState m K) (Fin 3),
      if parIsDisagree lam hlam τ then trajProb none (parTrans m K hm hK lam hlam) (parMu m K Cscale hC).toHist τ else 0) ≤
      2 / ((K : ℝ) * lam * Cscale) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hrew : (∑ τ : Traj (bridgeH K + 1) (ParState m K) (Fin 3),
      if parIsDisagree lam hlam τ then trajProb none (parTrans m K hm hK lam hlam) (parMu m K Cscale hC).toHist τ else 0) =
      ∑ τ : Traj (bridgeH K + 1) (ParState m K) (Fin 3),
        trajProb none (parTrans m K hm hK lam hlam) (parMu m K Cscale hC).toHist τ *
          (if parIsDisagree lam hlam τ then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl; intro τ _; split_ifs <;> ring
  rw [hrew, par_sum_trajProb hm hK hlam (parMu m K Cscale hC).toHist]
  have hinner : ∀ (a0 : Fin 3) (j : Fin m),
      (∑ τ_in : Traj (bridgeH K) (BridgeState K) (Fin 3),
        trajProb .init (bridgeTrans K hK lam hlam) (slicePolicy (parMu m K Cscale hC).toHist a0 j) τ_in *
          (if parIsDisagree lam hlam (liftTraj a0 j τ_in) then (1 : ℝ) else 0)) ≤
      2 / ((K : ℝ) * lam * Cscale) := by
    intro a0 j
    rw [par_slice_mu Cscale hC a0 j]
    have hcongr : (∑ τ_in : Traj (bridgeH K) (BridgeState K) (Fin 3),
        trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ_in *
          (if parIsDisagree lam hlam (liftTraj a0 j τ_in) then (1 : ℝ) else 0)) =
        ∑ τ_in : Traj (bridgeH K) (BridgeState K) (Fin 3),
          if totalReward (bridgeRew1 K lam hlam) τ_in ≠ totalReward (bridgeRew2 K lam hlam) τ_in
          then trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ_in else 0 := by
      apply Finset.sum_congr rfl; intro τ_in _
      unfold parIsDisagree; rw [parTailTraj_lift]; split_ifs <;> ring
    rw [hcongr]
    exact lemma2_2_disagreement_prob hK hlam hC
  calc ∑ a0 : Fin 3, (parMu m K Cscale hC).toHist.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
          ((1 / (m : ℝ)) * ∑ j : Fin m, ∑ τ_in : Traj (bridgeH K) (BridgeState K) (Fin 3),
            trajProb .init (bridgeTrans K hK lam hlam) (slicePolicy (parMu m K Cscale hC).toHist a0 j) τ_in *
              (if parIsDisagree lam hlam (liftTraj a0 j τ_in) then (1 : ℝ) else 0))
      ≤ ∑ a0 : Fin 3, (parMu m K Cscale hC).toHist.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
          ((1 / (m : ℝ)) * ∑ _j : Fin m, (2 / ((K : ℝ) * lam * Cscale))) := by
        apply Finset.sum_le_sum; intro a0 _
        apply mul_le_mul_of_nonneg_left _ ((parMu m K Cscale hC).toHist.nonneg _ _ _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun j _ => hinner a0 j)
    _ = 2 / ((K : ℝ) * lam * Cscale) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h1 : (1 / (m : ℝ)) * ((m : ℝ) * (2 / ((K : ℝ) * lam * Cscale))) =
            2 / ((K : ℝ) * lam * Cscale) := by field_simp
        rw [h1, ← Finset.sum_mul, (parMu m K Cscale hC).toHist.sum_one, one_mul]

-- Two-point symmetric Hoeffding on a Finset U of independent uniform bits
lemma uniform_bits_hoeffding {m : ℕ} (hm : 0 < m) (U : Finset (Fin m)) (hU : m ≤ 2 * U.card)
    (Δ : ℝ) (hΔ : 0 < Δ) (a : Fin m → Bool → ℝ)
    (ha_nn : ∀ j b, 0 ≤ a j b) (ha_le : ∀ j b, a j b ≤ 2 * Δ)
    (ha_sum : ∀ j, 2 * Δ ≤ a j false + a j true) :
    (1 - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ U.card ≤
      ∑ τ : U → Bool,
        if (m : ℝ) * (Δ / 4) ≤ ∑ j : U, a j.1 (τ j) then (1 : ℝ) else 0 := by
  have hcard_eq : (∑ _τ : U → Bool, (1 : ℝ)) = (2 : ℝ) ^ U.card := by
    simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool]
  have hcomp : (∑ τ : U → Bool, if (m : ℝ) * (Δ / 4) ≤ ∑ j : U, a j.1 (τ j) then (1 : ℝ) else 0) +
      (∑ τ : U → Bool, if ∑ j : U, a j.1 (τ j) < (m : ℝ) * (Δ / 4) then (1 : ℝ) else 0) =
      (2 : ℝ) ^ U.card := by
    rw [← Finset.sum_add_distrib, ← hcard_eq]
    apply Finset.sum_congr rfl; intro τ _
    by_cases h : (m : ℝ) * (Δ / 4) ≤ ∑ j : U, a j.1 (τ j)
    · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
    · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]
  suffices hbad : (∑ τ : U → Bool, if ∑ j : U, a j.1 (τ j) < (m : ℝ) * (Δ / 4) then (1 : ℝ) else 0) ≤
      Real.exp (-(m : ℝ) / 32) * (2 : ℝ) ^ U.card by
    linarith only [hcomp, hbad]
  let s : ℝ := 1 / (4 * Δ)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  let μ_val : Fin m → ℝ := fun j => (a j false + a j true) / 2
  have hμ_ge : ∀ j, Δ ≤ μ_val j := fun j => by dsimp only [μ_val]; linarith only [ha_sum j]
  have hmarkov : ∀ τ : U → Bool,
      (if ∑ j : U, a j.1 (τ j) < (m : ℝ) * (Δ / 4) then (1 : ℝ) else 0) ≤
        Real.exp (-(m : ℝ) / 16) * ∏ j : U, Real.exp (s * (μ_val j.1 - a j.1 (τ j))) := by
    intro τ
    by_cases hlt : ∑ j : U, a j.1 (τ j) < (m : ℝ) * (Δ / 4)
    · rw [if_pos hlt, ← Real.exp_sum, ← Real.exp_add]
      have hUge : (m : ℝ) ≤ 2 * (U.card : ℝ) := by exact_mod_cast hU
      have hsum_μ : (U.card : ℝ) * Δ ≤ ∑ j : U, μ_val j.1 := by
        calc (U.card : ℝ) * Δ = ∑ _j : U, Δ := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j : U, μ_val j.1 := Finset.sum_le_sum (fun j _ => hμ_ge j.1)
      have hdiff_ge : (m : ℝ) * Δ / 4 ≤ ∑ j : U, (μ_val j.1 - a j.1 (τ j)) := by
        rw [Finset.sum_sub_distrib]
        nlinarith only [hUge, hsum_μ, hlt, hΔ]
      have harg_nn : 0 ≤ -(m : ℝ) / 16 + ∑ j : U, s * (μ_val j.1 - a j.1 (τ j)) := by
        rw [← Finset.mul_sum]
        have h1 : s * ((m : ℝ) * Δ / 4) = (m : ℝ) / 16 := by dsimp only [s]; field_simp; ring
        have h2 : s * ((m : ℝ) * Δ / 4) ≤ s * ∑ j : U, (μ_val j.1 - a j.1 (τ j)) :=
          mul_le_mul_of_nonneg_left hdiff_ge hs_pos.le
        linarith only [h1, h2]
      exact Real.one_le_exp harg_nn
    · rw [if_neg hlt]; positivity
  have hsum_mgf : (∑ τ : U → Bool, ∏ j : U, Real.exp (s * (μ_val j.1 - a j.1 (τ j)))) ≤
      Real.exp ((m : ℝ) / 32) * (2 : ℝ) ^ U.card := by
    rw [← Fintype.prod_sum (fun (j : U) (b : Bool) => Real.exp (s * (μ_val j.1 - a j.1 b)))]
    have hterm : ∀ j : U, (∑ b : Bool, Real.exp (s * (μ_val j.1 - a j.1 b))) ≤
        2 * Real.exp (1 / 32) := by
      intro j
      rw [Fintype.sum_bool]
      let d := (a j.1 true - a j.1 false) / 2
      have hd_abs : |d| ≤ Δ := by
        dsimp only [d]; rw [abs_le]
        constructor <;> linarith only [ha_nn j.1 false, ha_nn j.1 true, ha_le j.1 false, ha_le j.1 true]
      have htrue : μ_val j.1 - a j.1 true = -d := by dsimp only [μ_val, d]; ring
      have hfalse : μ_val j.1 - a j.1 false = d := by dsimp only [μ_val, d]; ring
      rw [htrue, hfalse, mul_neg]
      have h1 := cosh_le_exp_half_sq (s * d)
      have hsq : (s * d) ^ 2 / 2 ≤ 1 / 32 := by
        have habs : |s * d| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_pos hs_pos]
          have : s * Δ = 1 / 4 := by dsimp only [s]; field_simp
          nlinarith only [hd_abs, hs_pos, this]
        have hsd : (s * d) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs (s * d)]
          nlinarith only [habs, abs_nonneg (s * d)]
        linarith only [hsd]
      have h2 : Real.exp ((s * d) ^ 2 / 2) ≤ Real.exp (1 / 32) := Real.exp_le_exp.mpr hsq
      linarith only [h1, h2]
    calc ∏ j : U, ∑ b : Bool, Real.exp (s * (μ_val j.1 - a j.1 b))
        ≤ ∏ _j : U, (2 * Real.exp (1 / 32)) :=
          Finset.prod_le_prod (fun j _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
            (fun j _ => hterm j)
      _ = (2 * Real.exp (1 / 32)) ^ U.card := by simp
      _ = Real.exp ((U.card : ℝ) / 32) * (2 : ℝ) ^ U.card := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp ((m : ℝ) / 32) * (2 : ℝ) ^ U.card := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply Real.exp_le_exp.mpr
          have hcard_le : (U.card : ℝ) ≤ m := by
            have hle : U.card ≤ m := by
              have := Finset.card_le_univ U; simpa using this
            exact_mod_cast hle
          linarith only [hcard_le]
  calc (∑ τ : U → Bool, if ∑ j : U, a j.1 (τ j) < (m : ℝ) * (Δ / 4) then (1 : ℝ) else 0)
      ≤ ∑ τ : U → Bool, Real.exp (-(m : ℝ) / 16) * ∏ j : U, Real.exp (s * (μ_val j.1 - a j.1 (τ j))) :=
        Finset.sum_le_sum (fun τ _ => hmarkov τ)
    _ = Real.exp (-(m : ℝ) / 16) * ∑ τ : U → Bool, ∏ j : U, Real.exp (s * (μ_val j.1 - a j.1 (τ j))) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp (-(m : ℝ) / 16) * (Real.exp ((m : ℝ) / 32) * (2 : ℝ) ^ U.card) :=
        mul_le_mul_of_nonneg_left hsum_mgf (Real.exp_pos _).le
    _ = Real.exp (-(m : ℝ) / 32) * (2 : ℝ) ^ U.card := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

-- Equivalence splitting (Fin m -> Bool) into (U^c -> Bool) × (U -> Bool)
def splitBitsEquiv {m : ℕ} (U : Finset (Fin m)) :
    (Fin m → Bool) ≃ ({j : Fin m // j ∉ U} → Bool) × (U → Bool) where
  toFun σ := (fun j => σ j.1, fun j => σ j.1)
  invFun p j := if hj : j ∈ U then p.2 ⟨j, hj⟩ else p.1 ⟨j, hj⟩
  left_inv σ := by funext j; dsimp only; split_ifs <;> rfl
  right_inv p := by
    ext x
    · dsimp only; rw [dif_neg x.2]
    · dsimp only; rw [dif_pos x.2]

-- Case 2 of Theorem 2: m-copy parallel product with Chernoff + clipped-loss Hoeffding
lemma theorem2_case2 {K : ℕ} (hK : 4 ≤ K) {C0 : ℝ} (hC0 : 5 ≤ C0) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n)
    (hcase2 : 300 * Real.log (1 / δ) < (m : ℝ) * Real.log 2) :
    let hmpos : 0 < m := by omega
    let Cscale : ℝ := C0 / 5
    let hC : 1 ≤ Cscale := by dsimp [Cscale]; linarith
    let lam : ℝ := max 1 (16 * (n : ℝ) / ((m : ℝ) * (K : ℝ) * Cscale))
    let hlam : 1 ≤ lam := le_max_left _ _
    let P := parTrans m K hmpos hK lam hlam
    let μ := parMu m K Cscale hC
    let H' : ℕ := bridgeH K + 1
    let err : ℝ := (1 / 1000000 : ℝ) * min (H' : ℝ)
      ((H' : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log ((2 ^ m : ℝ) / δ) / (n : ℝ))
    (∀ σ : Fin m → Bool, IsOptimalMarkov none (parModel m K hmpos hK lam hlam σ) (parPiOpt m K σ) ∧
      HasCoverage none P μ (parPiOpt m K σ) C0) ∧
    (∀ alg : ObsDataset H' (ParState m K) (Fin 3) n → PMF (HistPolicy H' (ParState m K) (Fin 3)),
      ∃ σ : Fin m → Bool,
        learnerEventProb none (parModel m K hmpos hK lam hlam σ) μ n alg
          (fun π => J none (parModel m K hmpos hK lam hlam σ) (parPiOpt m K σ).toHist -
            J none (parModel m K hmpos hK lam hlam σ) π ≥ err) > δ) := by
  intro hmpos Cscale hC lam hlam P μ H' err
  have h5C : 5 * Cscale = C0 := by dsimp only [Cscale]; ring
  constructor
  · intro σ
    have hcov := par_has_coverage hmpos hK hlam hC σ
    rw [h5C] at hcov
    exact ⟨par_is_optimal hmpos hK hlam σ, hcov⟩
  intro alg
  have hlog2_pos : 0 < Real.log 2 := by linarith only [log_two_gt_069]
  have hlog_invδ : 3 * Real.log 2 ≤ Real.log (1 / δ) := by
    have h8 : (8 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ1]
    have h1 := Real.log_le_log (by norm_num) h8
    have h2 : Real.log 8 = 3 * Real.log 2 := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith only [h1, h2]
  have hm_big : (900 : ℝ) < m := by
    have h1 : 900 * Real.log 2 < (m : ℝ) * Real.log 2 := by nlinarith only [hcase2, hlog_invδ]
    nlinarith only [h1, hlog2_pos]
  let Δ : ℝ := (bridgeH K : ℝ) / (6 * lam)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hm_pos : (0 : ℝ) < m := by linarith only [hm_big]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hCpos : (0 : ℝ) < Cscale := by linarith only [hC]
  have hlam_pos : (0 : ℝ) < lam := by linarith only [hlam]
  have hH_ge : (132 : ℝ) ≤ bridgeH K := by exact_mod_cast bridgeH_ge K hK
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  -- Step 1: Show err ≤ Δ / 4
  have herr_le : err ≤ Δ / 4 := by
    have hH'_eq : (H' : ℝ) = (bridgeH K : ℝ) + 1 := by dsimp only [H']; push_cast; rfl
    have hH'_pos : (0 : ℝ) < H' := by linarith only [hH'_eq, hH_ge]
    have hratio : (132 / 133 : ℝ) * (H' : ℝ) ≤ (bridgeH K : ℝ) := by linarith only [hH'_eq, hH_ge]
    have hlog_lt_m : Real.log ((2 ^ m : ℝ) / δ) < (m : ℝ) := by
      have hdiv : Real.log ((2 ^ m : ℝ) / δ) = (m : ℝ) * Real.log 2 + Real.log (1 / δ) := by
        rw [div_eq_mul_inv, Real.log_mul (by positivity) (inv_ne_zero hδ0.ne'),
            Real.log_pow, ← one_div]
      have hlt70 := log_two_lt_070
      nlinarith only [hdiv, hcase2, hlt70, hm_pos]
    have hsqrt_le : Real.sqrt (H' : ℝ) ≤ 3 * (K : ℝ) := by
      have hH'9 : (H' : ℝ) ≤ 9 * (K : ℝ) ^ 2 := bridgeH_succ_le_nine_K_sq hK
      have hsq : Real.sqrt (H' : ℝ) ^ 2 ≤ (3 * (K : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hH'_pos.le]; nlinarith only [hH'9]
      nlinarith only [hsq, Real.sqrt_nonneg (H' : ℝ), hKpos]
    have hH'32 : (H' : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * (H' : ℝ) * (K : ℝ) := by
      rw [rpow_three_halves hH'_pos.le]; nlinarith only [hsqrt_le, hH'_pos]
    by_cases h1 : 1 ≤ 16 * (n : ℝ) / ((m : ℝ) * (K : ℝ) * Cscale)
    · have hlam_eq : lam = 16 * (n : ℝ) / ((m : ℝ) * (K : ℝ) * Cscale) := max_eq_right h1
      have hΔ4 : Δ / 4 = (bridgeH K : ℝ) * (m : ℝ) * (K : ℝ) * Cscale / (384 * (n : ℝ)) := by
        dsimp only [Δ]; rw [hlam_eq]; field_simp; ring
      have hmin_le : err ≤ (1 / 1000000 : ℝ) * ((H' : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log ((2 ^ m : ℝ) / δ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      have hlog_nn : 0 ≤ Real.log ((2 ^ m : ℝ) / δ) := by
        apply Real.log_nonneg; rw [one_le_div hδ0]
        have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
        linarith only [h2m, hδ1]
      have hnum : (H' : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log ((2 ^ m : ℝ) / δ) ≤
          (3 * (H' : ℝ) * (K : ℝ)) * (5 * Cscale) * (m : ℝ) := by
        have h1' : (H' : ℝ) ^ (3 / 2 : ℝ) * C0 ≤ (3 * (H' : ℝ) * (K : ℝ)) * (5 * Cscale) := by
          rw [← h5C]; nlinarith only [hH'32, hCpos]
        exact mul_le_mul h1' hlog_lt_m.le hlog_nn (by positivity)
      have hnum2 : (1 / 1000000 : ℝ) * ((3 * (H' : ℝ) * (K : ℝ)) * (5 * Cscale) * (m : ℝ) / (n : ℝ)) ≤
          (bridgeH K : ℝ) * (m : ℝ) * (K : ℝ) * Cscale / (384 * (n : ℝ)) := by
        have hcoeff : (1 / 1000000 : ℝ) * 15 * (H' : ℝ) ≤ (1 / 384 : ℝ) * (bridgeH K : ℝ) := by
          linarith only [hratio, hH'_pos]
        have hfac : 0 ≤ (m : ℝ) * (K : ℝ) * Cscale / (n : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hcoeff hfac
        have hl : (1 / 1000000 : ℝ) * 15 * (H' : ℝ) * ((m : ℝ) * (K : ℝ) * Cscale / (n : ℝ)) =
            (1 / 1000000 : ℝ) * ((3 * (H' : ℝ) * (K : ℝ)) * (5 * Cscale) * (m : ℝ) / (n : ℝ)) := by ring
        have hr : (1 / 384 : ℝ) * (bridgeH K : ℝ) * ((m : ℝ) * (K : ℝ) * Cscale / (n : ℝ)) =
            (bridgeH K : ℝ) * (m : ℝ) * (K : ℝ) * Cscale / (384 * (n : ℝ)) := by ring
        linarith only [hmul, hl, hr]
      have hstep : (1 / 1000000 : ℝ) * ((H' : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log ((2 ^ m : ℝ) / δ) / (n : ℝ)) ≤
          (1 / 1000000 : ℝ) * ((3 * (H' : ℝ) * (K : ℝ)) * (5 * Cscale) * (m : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hn_pos.le) (by norm_num)
      linarith only [hmin_le, hstep, hnum2, hΔ4]
    · push_neg at h1
      have hlam_eq : lam = 1 := max_eq_left h1.le
      have hmin_le : err ≤ (1 / 1000000 : ℝ) * (H' : ℝ) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      dsimp only [Δ]; rw [hlam_eq]
      linarith only [hmin_le, hratio, hH'_pos]
  -- Step 2: Chernoff bound on Dcount > m / 2
  let Dcount : Dataset H' (ParState m K) (Fin 3) n → ℕ := fun D =>
    (Finset.univ.filter (fun i : Fin n => parIsDisagree lam hlam (D i))).card
  have hε_le : (∑ τ : Traj H' (ParState m K) (Fin 3),
      if parIsDisagree lam hlam τ then trajProb none P μ.toHist τ else 0) ≤
      2 / ((K : ℝ) * lam * Cscale) := par_disagree_prob_le hmpos hK hlam hC
  have hchernoff : (∑ D : Dataset H' (ParState m K) (Fin 3) n,
      if m < 2 * Dcount D then datasetProb none P μ D else 0) ≤ Real.exp (-(m : ℝ) / 4) := by
    have h4pow : ∀ D : Dataset H' (ParState m K) (Fin 3) n,
        (if m < 2 * Dcount D then datasetProb none P μ D else 0) * (2 : ℝ) ^ m ≤
          datasetProb none P μ D * (4 : ℝ) ^ (Dcount D) := by
      intro D
      have hd_nn := datasetProb_nonneg none P μ D
      by_cases hgt : m < 2 * Dcount D
      · rw [if_pos hgt]
        have hpow : (2 : ℝ) ^ m ≤ (4 : ℝ) ^ (Dcount D) := by
          have h4eq : (4 : ℝ) ^ (Dcount D) = (2 : ℝ) ^ (2 * Dcount D) := by
            rw [pow_mul]; norm_num
          rw [h4eq]
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        exact mul_le_mul_of_nonneg_left hpow hd_nn
      · rw [if_neg hgt, zero_mul]; exact mul_nonneg hd_nn (by positivity)
    have hmgf : (∑ D : Dataset H' (ParState m K) (Fin 3) n,
        datasetProb none P μ D * (4 : ℝ) ^ (Dcount D)) ≤ Real.exp (3 * (m : ℝ) / 8) := by
      have hfac : ∀ D : Dataset H' (ParState m K) (Fin 3) n,
          datasetProb none P μ D * (4 : ℝ) ^ (Dcount D) =
            ∏ i : Fin n, trajProb none P μ.toHist (D i) *
              (if parIsDisagree lam hlam (D i) then (4 : ℝ) else 1) := by
        intro D
        unfold datasetProb
        rw [Finset.prod_mul_distrib]
        congr 1
        have h4c : (∏ i : Fin n, if parIsDisagree lam hlam (D i) then (4 : ℝ) else 1) =
            (4 : ℝ) ^ (Dcount D) := by
          rw [← Finset.prod_filter]; simp [Dcount]
        exact h4c.symm
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (τ : Traj H' (ParState m K) (Fin 3)) =>
        trajProb none P μ.toHist τ * (if parIsDisagree lam hlam τ then (4 : ℝ) else 1))]
      let ε := ∑ τ : Traj H' (ParState m K) (Fin 3),
        if parIsDisagree lam hlam τ then trajProb none P μ.toHist τ else 0
      have hsingle : (∑ τ : Traj H' (ParState m K) (Fin 3),
          trajProb none P μ.toHist τ * (if parIsDisagree lam hlam τ then (4 : ℝ) else 1)) = 1 + 3 * ε := by
        have hsplit : ∀ τ : Traj H' (ParState m K) (Fin 3),
            trajProb none P μ.toHist τ * (if parIsDisagree lam hlam τ then (4 : ℝ) else 1) =
              trajProb none P μ.toHist τ + 3 * (if parIsDisagree lam hlam τ then trajProb none P μ.toHist τ else 0) := by
          intro τ; split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, sum_trajProb_eq_one]; rfl
      simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hε_nn : 0 ≤ ε :=
        Finset.sum_nonneg (fun τ _ => by split_ifs; exact trajProb_nonneg _ _ _ _; exact le_refl 0)
      have h1 : 1 + 3 * ε ≤ Real.exp (3 * ε) := by
        have := Real.add_one_le_exp (3 * ε); linarith only [this]
      have h2 : (1 + 3 * ε) ^ n ≤ Real.exp (3 * (n : ℝ) * ε) := by
        have hpow := pow_le_pow_left₀ (by linarith only [hε_nn]) h1 n
        rw [← Real.exp_nat_mul] at hpow
        have heq : (n : ℝ) * (3 * ε) = 3 * (n : ℝ) * ε := by ring
        rw [heq] at hpow; exact hpow
      have hne_le : (n : ℝ) * ε ≤ (m : ℝ) / 8 := by
        have hlam_ge : 16 * (n : ℝ) / ((m : ℝ) * (K : ℝ) * Cscale) ≤ lam := le_max_right _ _
        have h1' := (div_le_iff₀ (by positivity : 0 < (m : ℝ) * (K : ℝ) * Cscale)).mp hlam_ge
        have h2' : (n : ℝ) * (2 / ((K : ℝ) * lam * Cscale)) ≤ (m : ℝ) / 8 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
          linarith only [h1']
        have h3' : (n : ℝ) * ε ≤ (n : ℝ) * (2 / ((K : ℝ) * lam * Cscale)) :=
          mul_le_mul_of_nonneg_left hε_le hn_pos.le
        linarith only [h2', h3']
      exact le_trans h2 (Real.exp_le_exp.mpr (by linarith only [hne_le]))
    have hsum_bound : (∑ D : Dataset H' (ParState m K) (Fin 3) n,
        if m < 2 * Dcount D then datasetProb none P μ D else 0) * (2 : ℝ) ^ m ≤
        Real.exp (3 * (m : ℝ) / 8) := by
      rw [Finset.sum_mul]
      exact le_trans (Finset.sum_le_sum (fun D _ => h4pow D)) hmgf
    have hbase : Real.exp (3 / 8 : ℝ) / 2 ≤ Real.exp (-(1 / 4 : ℝ)) := by
      have hpow8 : (Real.exp (3 / 8 : ℝ) / 2) ^ 8 ≤ (Real.exp (-(1 / 4 : ℝ))) ^ 8 := by
        rw [div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have h1 : (8 : ℕ) * (3 / 8 : ℝ) = 3 := by norm_num
        have h2 : (8 : ℕ) * (-(1 / 4 : ℝ)) = -2 := by norm_num
        have h3 : (2 : ℝ) ^ 8 = 256 := by norm_num
        rw [h1, h2, h3]
        exact exp_three_div_256_le_exp_neg_two
      by_contra hlt; push_neg at hlt
      have := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by decide : 8 ≠ 0)
      linarith only [hpow8, this]
    have hpowm : Real.exp (3 * (m : ℝ) / 8) / (2 : ℝ) ^ m ≤ Real.exp (-(m : ℝ) / 4) := by
      have h1 : (Real.exp (3 / 8 : ℝ) / 2) ^ m ≤ (Real.exp (-(1 / 4 : ℝ))) ^ m :=
        pow_le_pow_left₀ (by positivity) hbase m
      rw [div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at h1
      have he1 : (m : ℝ) * (3 / 8 : ℝ) = 3 * (m : ℝ) / 8 := by ring
      have he2 : (m : ℝ) * (-(1 / 4 : ℝ)) = -(m : ℝ) / 4 := by ring
      rw [he1, he2] at h1; exact h1
    rw [← le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)] at hsum_bound
    exact le_trans hsum_bound hpowm
  -- Step 3: Average over all σ : Fin m → Bool and apply conditional Hoeffding on good D
  let E_err : (Fin m → Bool) → HistPolicy H' (ParState m K) (Fin 3) → Prop :=
    fun σ π => J none (parModel m K hmpos hK lam hlam σ) (parPiOpt m K σ).toHist -
      J none (parModel m K hmpos hK lam hlam σ) π ≥ Δ / 4
  have havg_ge : (∑ σ : Fin m → Bool,
      learnerEventProb none (parModel m K hmpos hK lam hlam σ) μ n alg (E_err σ)) ≥
      (1 - Real.exp (-(m : ℝ) / 4) - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ m := by
    unfold learnerEventProb
    dsimp only [parModel]
    rw [Finset.sum_comm]
    have hD_bound : ∀ D : Dataset H' (ParState m K) (Fin 3) n,
        (if ¬ m < 2 * Dcount D then datasetProb none P μ D else 0) *
            ((1 - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ m) ≤
          ∑ σ : Fin m → Bool, datasetProb none P μ D *
            pmfProb (alg (observeDataset (parRew m K lam hlam σ) D)) (E_err σ) := by
      intro D
      have hd_nn := datasetProb_nonneg none P μ D
      by_cases hgood : m < 2 * Dcount D
      · rw [if_neg (not_not.mpr hgood), zero_mul]
        exact Finset.sum_nonneg (fun σ _ => mul_nonneg hd_nn (pmfProb_nonneg _ _))
      · rw [if_pos hgood, ← Finset.mul_sum]
        by_cases hd0 : datasetProb none P μ D = 0
        · rw [hd0, zero_mul, zero_mul]
        · have hd_pos : 0 < datasetProb none P μ D := lt_of_le_of_ne hd_nn (Ne.symm hd0)
          apply mul_le_mul_of_nonneg_left _ hd_nn
          let U : Finset (Fin m) :=
            Finset.univ.filter (fun j : Fin m => ∀ i : Fin n, ¬ (parCopyIdx hmpos (D i) = j ∧ parIsDisagree lam hlam (D i)))
          have hU_card : m ≤ 2 * U.card := by
            let seen : Finset (Fin m) :=
              (Finset.univ.filter (fun i : Fin n => parIsDisagree lam hlam (D i))).image
                (fun i => parCopyIdx hmpos (D i))
            have hU_eq : U = Finset.univ \ seen := by
              ext j; simp only [U, seen, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_sdiff, Finset.mem_image, not_exists, not_and]
              constructor
              · intro h i hi hEq; exact h i hEq hi
              · intro h i hEq hi; exact h i hi hEq
            have hseen_le : seen.card ≤ Dcount D := Finset.card_image_le
            have hcard_sdiff : U.card = m - seen.card := by
              rw [hU_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            omega
          -- Split sum over σ into σ_out (on Uᶜ) and σ_in (on U)
          rw [← Equiv.sum_comp (splitBitsEquiv U).symm, Fintype.sum_prod_type]
          have hcard_out : Fintype.card ({j : Fin m // j ∉ U} → Bool) = 2 ^ (m - U.card) := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
                Fintype.card_coe]
          have hpow_split : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - U.card) * (2 : ℝ) ^ U.card := by
            rw [← pow_add]
            have hUle : U.card ≤ m := by have := Finset.card_le_univ U; simpa using this
            rw [Nat.sub_add_cancel hUle]
          rw [hpow_split, show (1 - Real.exp (-(m : ℝ) / 32)) * ((2 : ℝ) ^ (m - U.card) * (2 : ℝ) ^ U.card) =
              (2 : ℝ) ^ (m - U.card) * ((1 - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ U.card) by ring]
          have hconst_out : (2 : ℝ) ^ (m - U.card) * ((1 - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ U.card) =
              ∑ _σ_out : ({j : Fin m // j ∉ U} → Bool),
                ((1 - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ U.card) := by
            rw [Finset.sum_const, Finset.card_univ, hcard_out, nsmul_eq_mul]; push_cast; rfl
          rw [hconst_out]
          apply Finset.sum_le_sum; intro σ_out _
          -- Show observeDataset is constant across all σ_in : U → Bool!
          let σ_ref : Fin m → Bool := (splitBitsEquiv U).symm (σ_out, fun _ => false)
          have hobs_const : ∀ σ_in : U → Bool,
              observeDataset (parRew m K lam hlam ((splitBitsEquiv U).symm (σ_out, σ_in))) D =
                observeDataset (parRew m K lam hlam σ_ref) D := by
            intro σ_in
            funext i
            unfold observeDataset
            apply Prod.ext; · rfl
            have hpos_i : 0 < trajProb none P μ.toHist (D i) := by
              by_contra hle; push_neg at hle
              have hz : trajProb none P μ.toHist (D i) = 0 := le_antisymm hle (trajProb_nonneg _ _ _ _)
              have : datasetProb none P μ D = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i) hz
              exact hd0 this
            rcases par_trajProb_pos_exists_lift hmpos hK hlam μ.toHist (D i) hpos_i with ⟨a0, j, τ_in, hDi⟩
            rw [hDi, par_totalReward_lift hlam, par_totalReward_lift hlam]
            by_cases hjU : j ∈ U
            · have hnotdis : ¬ parIsDisagree lam hlam (D i) := by
                have hmem := (Finset.mem_filter.mp hjU).2 i
                have hc : parCopyIdx hmpos (D i) = j := by rw [hDi]; exact parCopyIdx_lift hmpos a0 j τ_in
                exact fun hdis => hmem ⟨hc, hdis⟩
              unfold parIsDisagree at hnotdis
              rw [hDi, parTailTraj_lift] at hnotdis
              push_neg at hnotdis
              split_ifs <;> first | rfl | exact hnotdis | exact hnotdis.symm
            · have hsame : (splitBitsEquiv U).symm (σ_out, σ_in) j = σ_ref j := by
                dsimp only [σ_ref, splitBitsEquiv, Equiv.coe_fn_symm_mk]
                rw [dif_neg hjU, dif_neg hjU]
              rw [hsame]
          simp_rw [hobs_const]
          have h1sub_nn : 0 ≤ (1 - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ U.card := by
            have : Real.exp (-(m : ℝ) / 32) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hm_pos])
            nlinarith only [this, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) U.card]
          apply pmfProb_finset_sum_ge _ Finset.univ _ _ h1sub_nn
          intro π
          -- Clipped per-copy loss for fixed π
          let copyLoss : Fin m → Bool → ℝ := fun j b =>
            J .init (copyModel K hK lam hlam b) (copyPiOpt K b).toHist -
              ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                J .init (copyModel K hK lam hlam b) (slicePolicy π a0 j)
          have hcl_nn : ∀ j b, 0 ≤ copyLoss j b := by
            intro j b; dsimp only [copyLoss]
            have hle : ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                J .init (copyModel K hK lam hlam b) (slicePolicy π a0 j) ≤
                J .init (copyModel K hK lam hlam b) (copyPiOpt K b).toHist := by
              calc ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                      J .init (copyModel K hK lam hlam b) (slicePolicy π a0 j)
                  ≤ ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                      J .init (copyModel K hK lam hlam b) (copyPiOpt K b).toHist := by
                    apply Finset.sum_le_sum; intro a0 _
                    apply mul_le_mul_of_nonneg_left _ (π.nonneg _ _ _)
                    unfold copyModel copyPiOpt; cases b
                    · simp only [↓reduceIte]; exact lemma2_3_opt_pi1 hK hlam _
                    · simp only [Bool.true_eq_false, ↓reduceIte]; exact lemma2_3_opt_pi2 hK hlam _
                _ = J .init (copyModel K hK lam hlam b) (copyPiOpt K b).toHist := by
                    rw [← Finset.sum_mul, π.sum_one, one_mul]
            linarith only [hle]
          have hcl_sum : ∀ j, 2 * Δ ≤ copyLoss j false + copyLoss j true := by
            intro j; dsimp only [copyLoss]
            have h1 : (J .init (copyModel K hK lam hlam false) (copyPiOpt K false).toHist -
                ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                  J .init (copyModel K hK lam hlam false) (slicePolicy π a0 j)) +
                (J .init (copyModel K hK lam hlam true) (copyPiOpt K true).toHist -
                ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                  J .init (copyModel K hK lam hlam true) (slicePolicy π a0 j)) =
                ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                  ((J .init (bridgeModel1 K hK lam hlam) (bridgePi1 K).toHist -
                      J .init (bridgeModel1 K hK lam hlam) (slicePolicy π a0 j)) +
                   (J .init (bridgeModel2 K hK lam hlam) (bridgePi2 K).toHist -
                      J .init (bridgeModel2 K hK lam hlam) (slicePolicy π a0 j))) := by
              have hsum1 := π.sum_one ⟨0, by omega⟩ (Fin.elim0, none)
              have hrew : ∀ x : ℝ, x = ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 * x :=
                fun x => by rw [← Finset.sum_mul, hsum1, one_mul]
              conv_lhs =>
                rw [hrew (J .init (copyModel K hK lam hlam false) (copyPiOpt K false).toHist),
                    hrew (J .init (copyModel K hK lam hlam true) (copyPiOpt K true).toHist)]
              rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro a0 _
              unfold copyModel copyPiOpt; simp only [↓reduceIte, Bool.true_eq_false]; ring
            rw [h1]
            calc ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                    ((J .init (bridgeModel1 K hK lam hlam) (bridgePi1 K).toHist -
                        J .init (bridgeModel1 K hK lam hlam) (slicePolicy π a0 j)) +
                     (J .init (bridgeModel2 K hK lam hlam) (bridgePi2 K).toHist -
                        J .init (bridgeModel2 K hK lam hlam) (slicePolicy π a0 j)))
                ≥ ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 * (2 * Δ) :=
                  Finset.sum_le_sum (fun a0 _ => mul_le_mul_of_nonneg_left
                    (lemma2_5_minimax_sep hK hlam (slicePolicy π a0 j)) (π.nonneg _ _ _))
              _ = 2 * Δ := by rw [← Finset.sum_mul, π.sum_one, one_mul]
          let a : Fin m → Bool → ℝ := fun j b => min (2 * Δ) (copyLoss j b)
          have ha_nn : ∀ j b, 0 ≤ a j b := fun j b => le_min (by linarith only [hΔ_pos]) (hcl_nn j b)
          have ha_le : ∀ j b, a j b ≤ 2 * Δ := fun j b => min_le_left _ _
          have ha_sum : ∀ j, 2 * Δ ≤ a j false + a j true := by
            intro j; dsimp only [a]
            by_cases h1 : 2 * Δ ≤ copyLoss j false
            · rw [min_eq_left h1]; linarith only [ha_nn j true]
            · by_cases h2 : 2 * Δ ≤ copyLoss j true
              · rw [min_eq_left h2]; linarith only [ha_nn j false]
              · rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
                exact hcl_sum j
          have hhoeff := uniform_bits_hoeffding hmpos U hU_card Δ hΔ_pos a ha_nn ha_le ha_sum
          refine le_trans hhoeff (Finset.sum_le_sum ?_)
          intro σ_in _
          by_cases hge : (m : ℝ) * (Δ / 4) ≤ ∑ j : U, a j.1 (σ_in j)
          · rw [if_pos hge]
            have hE : E_err ((splitBitsEquiv U).symm (σ_out, σ_in)) π := by
              let σ := (splitBitsEquiv U).symm (σ_out, σ_in)
              dsimp only [E_err]
              rw [par_J_opt_eq hmpos hK hlam σ, par_J_eq_avg hmpos hK hlam σ π]
              have hdiff_eq : (1 / (m : ℝ)) * ∑ j : Fin m, J .init (copyModel K hK lam hlam (σ j)) (copyPiOpt K (σ j)).toHist -
                  ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                    ((1 / (m : ℝ)) * ∑ j : Fin m, J .init (copyModel K hK lam hlam (σ j)) (slicePolicy π a0 j)) =
                  (1 / (m : ℝ)) * ∑ j : Fin m, copyLoss j (σ j) := by
                have hswap : ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                    ((1 / (m : ℝ)) * ∑ j : Fin m, J .init (copyModel K hK lam hlam (σ j)) (slicePolicy π a0 j)) =
                    (1 / (m : ℝ)) * ∑ j : Fin m, ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                      J .init (copyModel K hK lam hlam (σ j)) (slicePolicy π a0 j) := by
                  simp_rw [← mul_assoc, mul_comm _ (1 / (m : ℝ)), mul_assoc, ← Finset.mul_sum]
                  congr 1
                  simp_rw [Finset.mul_sum]; exact Finset.sum_comm
                rw [hswap, ← mul_sub, ← Finset.sum_sub_distrib]
              rw [hdiff_eq]
              have hU_le_all : ∑ j : U, a j.1 (σ_in j) ≤ ∑ j : Fin m, copyLoss j (σ j) := by
                have hsub1 : ∑ j : U, a j.1 (σ_in j) = ∑ j ∈ U, a j (σ j) := by
                  rw [← Finset.sum_attach U (fun j => a j (σ j))]
                  apply Finset.sum_congr rfl; intro j _
                  dsimp only [σ, splitBitsEquiv, Equiv.coe_fn_symm_mk]; rw [dif_pos j.2]
                rw [hsub1]
                calc ∑ j ∈ U, a j (σ j)
                    ≤ ∑ j ∈ U, copyLoss j (σ j) := Finset.sum_le_sum (fun j _ => min_le_right _ _)
                  _ ≤ ∑ j : Fin m, copyLoss j (σ j) :=
                      Finset.sum_le_univ_sum_of_nonneg (fun j => hcl_nn j (σ j))
              have hfinal : Δ / 4 ≤ (1 / (m : ℝ)) * ∑ j : Fin m, copyLoss j (σ j) := by
                rw [one_div_mul_eq_div, le_div_iff₀ hm_pos]
                linarith only [hge, hU_le_all]
              exact hfinal
            rw [if_pos hE]
          · rw [if_neg hge]; split_ifs <;> norm_num
    have hsum_good : (∑ D : Dataset H' (ParState m K) (Fin 3) n,
        if ¬ m < 2 * Dcount D then datasetProb none P μ D else 0) ≥ 1 - Real.exp (-(m : ℝ) / 4) := by
      have htot : (∑ D : Dataset H' (ParState m K) (Fin 3) n,
          if ¬ m < 2 * Dcount D then datasetProb none P μ D else 0) +
          (∑ D : Dataset H' (ParState m K) (Fin 3) n,
          if m < 2 * Dcount D then datasetProb none P μ D else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← sum_datasetProb_eq_one none P μ n]
        apply Finset.sum_congr rfl; intro D _
        by_cases h : m < 2 * Dcount D <;> simp [h]
      linarith only [htot, hchernoff]
    have h1 := Finset.sum_le_sum (fun D (_ : D ∈ Finset.univ) => hD_bound D)
    rw [← Finset.sum_mul] at h1
    have h2 : (1 - Real.exp (-(m : ℝ) / 4)) * ((1 - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ m) ≤
        (∑ D : Dataset H' (ParState m K) (Fin 3) n,
          if ¬ m < 2 * Dcount D then datasetProb none P μ D else 0) *
        ((1 - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ m) := by
      have hnn : 0 ≤ (1 - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ m := by
        have : Real.exp (-(m : ℝ) / 32) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hm_pos])
        nlinarith only [this, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
      exact mul_le_mul_of_nonneg_right hsum_good hnn
    have h3 : (1 - Real.exp (-(m : ℝ) / 4) - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ m ≤
        (1 - Real.exp (-(m : ℝ) / 4)) * ((1 - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ m) := by
      have hprod_nn : 0 ≤ Real.exp (-(m : ℝ) / 4) * Real.exp (-(m : ℝ) / 32) := by positivity
      have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
      have hdiff : (1 - Real.exp (-(m : ℝ) / 4)) * ((1 - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ m) -
          (1 - Real.exp (-(m : ℝ) / 4) - Real.exp (-(m : ℝ) / 32)) * (2 : ℝ) ^ m =
          Real.exp (-(m : ℝ) / 4) * Real.exp (-(m : ℝ) / 32) * (2 : ℝ) ^ m := by ring
      nlinarith only [hprod_nn, h2m_nn, hdiff]
    linarith only [h1, h2, h3]
  -- Step 4: Pigeonhole over σ : Fin m → Bool
  have hexp_small : Real.exp (-(m : ℝ) / 4) + Real.exp (-(m : ℝ) / 32) < 1 / 2 := by
    have he3 : (8 : ℝ) < Real.exp 3 := by
      have h1 := exp_one_gt_two
      have h2 : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; exact h2
    have hle1 : Real.exp (-(m : ℝ) / 32) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by linarith only [hm_big])
    have hle2 : Real.exp (-(m : ℝ) / 4) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by linarith only [hm_big])
    have hneg3 : Real.exp (-3) < 1 / 8 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)]; norm_num; exact he3
    linarith only [hle1, hle2, hneg3]
  have hgt_avg : δ * (2 : ℝ) ^ m < ∑ σ : Fin m → Bool,
      learnerEventProb none (parModel m K hmpos hK lam hlam σ) μ n alg (E_err σ) := by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    nlinarith only [havg_ge, hexp_small, hδ1, h2m_pos]
  by_contra hall; push_neg at hall
  have hle_sum : ∑ σ : Fin m → Bool,
      learnerEventProb none (parModel m K hmpos hK lam hlam σ) μ n alg (E_err σ) ≤
      δ * (2 : ℝ) ^ m := by
    have hmono : ∀ σ, learnerEventProb none (parModel m K hmpos hK lam hlam σ) μ n alg (E_err σ) ≤ δ := by
      intro σ
      have hle := hall σ
      have hm_le : learnerEventProb none (parModel m K hmpos hK lam hlam σ) μ n alg (E_err σ) ≤
          learnerEventProb none (parModel m K hmpos hK lam hlam σ) μ n alg
            (fun π => J none (parModel m K hmpos hK lam hlam σ) (parPiOpt m K σ).toHist -
              J none (parModel m K hmpos hK lam hlam σ) π ≥ err) := by
        unfold learnerEventProb
        apply Finset.sum_le_sum; intro D _
        exact mul_le_mul_of_nonneg_left
          (pmfProb_mono _ (fun π h => le_trans herr_le h)) (datasetProb_nonneg _ _ _ _)
      linarith only [hle, hm_le]
    calc ∑ σ : Fin m → Bool, learnerEventProb none (parModel m K hmpos hK lam hlam σ) μ n alg (E_err σ)
        ≤ ∑ _σ : Fin m → Bool, δ := Finset.sum_le_sum (fun σ _ => hmono σ)
      _ = δ * (2 : ℝ) ^ m := by
          simp [Finset.sum_const, Fintype.card_bool]; ring
  linarith only [hgt_avg, hle_sum]

-- Theorem 2: Full Sharp Minimax Lower Bound Including |M| = 2^m Scaling (c0 = 10^-6)
theorem theorem2_minimax_lower_bound (K : ℕ) (hK : 4 ≤ K) (C0 : ℝ) (hC0 : 5 ≤ C0)
    (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) (n : ℕ) (hn : 1 ≤ n) :
    let H' : ℕ := bridgeH K + 1
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (s₀ : S)
      (P : TransKernel H' S (Fin 3))
      (M : Fin (2 ^ m) → LayeredModel H' S (Fin 3))
      (μ : MarkovPolicy H' S (Fin 3))
      (πstar : Fin (2 ^ m) → MarkovPolicy H' S (Fin 3)),
      Function.Injective M ∧
      (∀ i, (M i).trans = P) ∧
      (∀ i, IsOptimalMarkov s₀ (M i) (πstar i)) ∧
      (∀ i, HasCoverage s₀ P μ (πstar i) C0) ∧
      (∀ alg : ObsDataset H' S (Fin 3) n → PMF (HistPolicy H' S (Fin 3)),
        ∃ i : Fin (2 ^ m),
          learnerEventProb s₀ (M i) μ n alg
            (fun π => J s₀ (M i) (πstar i).toHist - J s₀ (M i) π ≥
              (1 / 1000000 : ℝ) * min (H' : ℝ)
                ((H' : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log ((2 ^ m : ℝ) / δ) / (n : ℝ))) > δ) := by
  intro H'
  by_cases hcase2 : 300 * Real.log (1 / δ) < (m : ℝ) * Real.log 2
  · -- Case 2: m-copy parallel bridge
    have hmpos : 0 < m := by omega
    let Cscale : ℝ := C0 / 5
    have hC : 1 ≤ Cscale := by dsimp [Cscale]; linarith only [hC0]
    let lam : ℝ := max 1 (16 * (n : ℝ) / ((m : ℝ) * (K : ℝ) * Cscale))
    have hlam : 1 ≤ lam := le_max_left _ _
    have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by
      simp [Fintype.card_bool]
    let e : Fin (2 ^ m) ≃ (Fin m → Bool) := (Fintype.equivFinOfCardEq hcard).symm
    have hc2 := theorem2_case2 hK hC0 hm hδ0 hδ1 hn hcase2
    refine ⟨ParState m K, inferInstance, inferInstance, none,
            parTrans m K hmpos hK lam hlam,
            fun i => parModel m K hmpos hK lam hlam (e i),
            parMu m K Cscale hC,
            fun i => parPiOpt m K (e i),
            ?_, fun _ => rfl, fun i => (hc2.1 (e i)).1, fun i => (hc2.1 (e i)).2, ?_⟩
    · exact (par_models_injective hmpos hK hlam).comp e.injective
    · intro alg
      rcases hc2.2 alg with ⟨σ, hσ⟩
      refine ⟨e.symm σ, ?_⟩
      simpa only [Equiv.apply_symm_apply] using hσ
  · -- Case 1: 1-stage-padded Theorem 1 + (2^m - 2) distinct constant stage-0 reward models
    push_neg at hcase2
    let Cscale : ℝ := C0 / 5
    have hC : 1 ≤ Cscale := by dsimp [Cscale]; linarith only [hC0]
    have hlog_pos : 0 < Real.log (1 / (4 * δ)) := by
      apply Real.log_pos; rw [lt_div_iff₀ (by linarith only [hδ0])]; linarith only [hδ1]
    let lam : ℝ := max 1 (4 * (n : ℝ) / ((K : ℝ) * Cscale * Real.log (1 / (4 * δ))))
    have hlam : 1 ≤ lam := le_max_left _ _
    let P := parTrans 1 K Nat.zero_lt_one hK lam hlam
    let μ := parMu 1 K Cscale hC
    let M_fn : Fin (2 ^ m) → LayeredModel H' (ParState 1 K) (Fin 3) := fun i =>
      if i.val = 0 then parModel 1 K Nat.zero_lt_one hK lam hlam (fun _ => false)
      else if i.val = 1 then parModel 1 K Nat.zero_lt_one hK lam hlam (fun _ => true)
      else ⟨P, parConstRew 1 K (((i.val : ℝ) + 1) / (2 ^ (m + 1) : ℝ))
        (by positivity)
        (by
          rw [div_le_one (by positivity : (0 : ℝ) < (2 ^ (m + 1) : ℝ))]
          have hi : (i.val : ℝ) + 1 ≤ (2 ^ m : ℝ) := by
            have : i.val + 1 ≤ 2 ^ m := i.isLt
            exact_mod_cast this
          have h2m : (2 ^ m : ℝ) ≤ (2 ^ (m + 1) : ℝ) := by
            rw [pow_succ]; nlinarith only [pow_pos (by norm_num : (0 : ℝ) < 2) m]
          linarith only [hi, h2m])⟩
    let π_fn : Fin (2 ^ m) → MarkovPolicy H' (ParState 1 K) (Fin 3) := fun i =>
      if i.val = 0 then parPiOpt 1 K (fun _ => false)
      else if i.val = 1 then parPiOpt 1 K (fun _ => true)
      else μ
    have h5C : 5 * Cscale = C0 := by dsimp only [Cscale]; ring
    have h2m_ge2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    refine ⟨ParState 1 K, inferInstance, inferInstance, none, P, M_fn, μ, π_fn, ?_, ?_, ?_, ?_, ?_⟩
    · -- Injectivity of M_fn
      intro i j heq
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · exfalso
        by_cases hj1 : j.val = 1
        · dsimp only [M_fn] at heq; rw [if_pos hi0, if_neg hj0, if_pos hj1] at heq
          have hσ := par_models_injective Nat.zero_lt_one hK hlam heq
          have := congrFun hσ ⟨0, Nat.zero_lt_one⟩; cases this
        · dsimp only [M_fn] at heq; rw [if_pos hi0, if_neg hj0, if_neg hj1] at heq
          have hr := congrFun (congrFun (congrFun (congrArg RewardFn.r (congrArg LayeredModel.rew heq))
            ⟨0, by omega⟩) none) 0
          unfold parModel parRew parConstRew at hr; dsimp only at hr
          rw [dif_pos rfl, if_pos rfl] at hr
          have hpos : (0 : ℝ) < ((j.val : ℝ) + 1) / (2 ^ (m + 1) : ℝ) := by positivity
          linarith only [hr, hpos]
      · exfalso
        by_cases hi1 : i.val = 1
        · dsimp only [M_fn] at heq; rw [if_neg hi0, if_pos hi1, if_pos hj0] at heq
          have hσ := par_models_injective Nat.zero_lt_one hK hlam heq
          have := congrFun hσ ⟨0, Nat.zero_lt_one⟩; cases this
        · dsimp only [M_fn] at heq; rw [if_neg hi0, if_neg hi1, if_pos hj0] at heq
          have hr := congrFun (congrFun (congrFun (congrArg RewardFn.r (congrArg LayeredModel.rew heq))
            ⟨0, by omega⟩) none) 0
          unfold parModel parRew parConstRew at hr; dsimp only at hr
          rw [dif_pos rfl, if_pos rfl] at hr
          have hpos : (0 : ℝ) < ((i.val : ℝ) + 1) / (2 ^ (m + 1) : ℝ) := by positivity
          linarith only [hr, hpos]
      · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
        · exact Fin.ext (by omega)
        · exfalso
          dsimp only [M_fn] at heq; rw [if_neg hi0, if_pos hi1, if_neg hj0, if_neg hj1] at heq
          have hr := congrFun (congrFun (congrFun (congrArg RewardFn.r (congrArg LayeredModel.rew heq))
            ⟨0, by omega⟩) none) 0
          unfold parModel parRew parConstRew at hr; dsimp only at hr
          rw [dif_pos rfl, if_pos rfl] at hr
          have hpos : (0 : ℝ) < ((j.val : ℝ) + 1) / (2 ^ (m + 1) : ℝ) := by positivity
          linarith only [hr, hpos]
        · exfalso
          dsimp only [M_fn] at heq; rw [if_neg hi0, if_neg hi1, if_neg hj0, if_pos hj1] at heq
          have hr := congrFun (congrFun (congrFun (congrArg RewardFn.r (congrArg LayeredModel.rew heq))
            ⟨0, by omega⟩) none) 0
          unfold parModel parRew parConstRew at hr; dsimp only at hr
          rw [dif_pos rfl, if_pos rfl] at hr
          have hpos : (0 : ℝ) < ((i.val : ℝ) + 1) / (2 ^ (m + 1) : ℝ) := by positivity
          linarith only [hr, hpos]
        · dsimp only [M_fn] at heq; rw [if_neg hi0, if_neg hi1, if_neg hj0, if_neg hj1] at heq
          have hr := congrFun (congrFun (congrFun (congrArg RewardFn.r (congrArg LayeredModel.rew heq))
            ⟨0, by omega⟩) none) 0
          unfold parConstRew at hr; dsimp only at hr
          rw [if_pos rfl, if_pos rfl] at hr
          have hne : (2 ^ (m + 1) : ℝ) ≠ 0 := by positivity
          have hnum : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 := (div_left_inj' hne).mp hr
          have hij : (i.val : ℝ) = (j.val : ℝ) := by linarith only [hnum]
          exact Fin.ext (by exact_mod_cast hij)
    · -- Shared transition kernel P
      intro i; dsimp only [M_fn]; split_ifs <;> rfl
    · -- Optimality of π_fn i
      intro i; dsimp only [M_fn, π_fn]
      split_ifs
      · exact par_is_optimal Nat.zero_lt_one hK hlam _
      · exact par_is_optimal Nat.zero_lt_one hK hlam _
      · exact parConstRew_opt_mu Nat.zero_lt_one hK hlam hC _ _
    · -- Coverage ≤ C0 of π_fn i
      intro i; dsimp only [π_fn]
      split_ifs
      · have hc := par_has_coverage Nat.zero_lt_one hK hlam hC (fun _ => false)
        rw [h5C] at hc; exact hc
      · have hc := par_has_coverage Nat.zero_lt_one hK hlam hC (fun _ => true)
        rw [h5C] at hc; exact hc
      · refine ⟨by linarith only [hC0], fun h s a => ?_⟩
        have hnn := occSA_nonneg none P μ.toHist h s a
        nlinarith only [hC0, hnn]
    · -- Failure probability > δ on M_fn 0 or M_fn 1
      intro alg
      let Δ : ℝ := (bridgeH K : ℝ) / (6 * lam)
      let err : ℝ := (1 / 1000000 : ℝ) * min (H' : ℝ)
        ((H' : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log ((2 ^ m : ℝ) / δ) / (n : ℝ))
      have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hCpos : (0 : ℝ) < Cscale := by linarith only [hC]
      have hlam_pos : (0 : ℝ) < lam := by linarith only [hlam]
      have hH_ge : (132 : ℝ) ≤ bridgeH K := by exact_mod_cast bridgeH_ge K hK
      have hH'_eq : (H' : ℝ) = (bridgeH K : ℝ) + 1 := by dsimp only [H']; push_cast; rfl
      have hH'_pos : (0 : ℝ) < H' := by linarith only [hH'_eq, hH_ge]
      have hratio : (132 / 133 : ℝ) * (H' : ℝ) ≤ (bridgeH K : ℝ) := by linarith only [hH'_eq, hH_ge]
      -- Bound err ≤ Δ
      have herr_le : err ≤ Δ := by
        have hlog_invδ : 3 * Real.log 2 ≤ Real.log (1 / δ) := by
          have h8 : (8 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ1]
          have h1 := Real.log_le_log (by norm_num) h8
          have h2 : Real.log 8 = 3 * Real.log 2 := by
            have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            rw [this, Real.log_pow]; norm_num
          linarith only [h1, h2]
        have hlog4 : Real.log (1 / δ) ≤ 3 * Real.log (1 / (4 * δ)) := by
          have heq : Real.log (1 / (4 * δ)) = Real.log (1 / δ) - 2 * Real.log 2 := by
            have h1 : (1 : ℝ) / (4 * δ) = (1 / δ) / 4 := by ring
            have h4 : Real.log 4 = 2 * Real.log 2 := by
              have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
              rw [this, Real.log_pow]; norm_num
            rw [h1, Real.log_div (by positivity) (by norm_num), h4]
          linarith only [heq, hlog_invδ]
        have hlog_le : Real.log ((2 ^ m : ℝ) / δ) ≤ 903 * Real.log (1 / (4 * δ)) := by
          have hdiv : Real.log ((2 ^ m : ℝ) / δ) = (m : ℝ) * Real.log 2 + Real.log (1 / δ) := by
            rw [div_eq_mul_inv, Real.log_mul (by positivity) (inv_ne_zero hδ0.ne'),
                Real.log_pow, ← one_div]
          linarith only [hdiv, hcase2, hlog4]
        have hsqrt_le : Real.sqrt (H' : ℝ) ≤ 3 * (K : ℝ) := by
          have hH'9 : (H' : ℝ) ≤ 9 * (K : ℝ) ^ 2 := bridgeH_succ_le_nine_K_sq hK
          have hsq : Real.sqrt (H' : ℝ) ^ 2 ≤ (3 * (K : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt hH'_pos.le]; nlinarith only [hH'9]
          nlinarith only [hsq, Real.sqrt_nonneg (H' : ℝ), hKpos]
        have hH'32 : (H' : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * (H' : ℝ) * (K : ℝ) := by
          rw [rpow_three_halves hH'_pos.le]; nlinarith only [hsqrt_le, hH'_pos]
        by_cases h1 : 1 ≤ 4 * (n : ℝ) / ((K : ℝ) * Cscale * Real.log (1 / (4 * δ)))
        · have hlam_eq : lam = 4 * (n : ℝ) / ((K : ℝ) * Cscale * Real.log (1 / (4 * δ))) := max_eq_right h1
          have hΔ_eq : Δ = (bridgeH K : ℝ) * (K : ℝ) * Cscale * Real.log (1 / (4 * δ)) / (24 * (n : ℝ)) := by
            dsimp only [Δ]; rw [hlam_eq]; field_simp; ring
          have hmin_le : err ≤ (1 / 1000000 : ℝ) * ((H' : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log ((2 ^ m : ℝ) / δ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
          have hlog_nn : 0 ≤ Real.log ((2 ^ m : ℝ) / δ) := by
            apply Real.log_nonneg; rw [one_le_div hδ0]
            have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
            linarith only [h2m, hδ1]
          have hnum : (H' : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log ((2 ^ m : ℝ) / δ) ≤
              (3 * (H' : ℝ) * (K : ℝ)) * (5 * Cscale) * (903 * Real.log (1 / (4 * δ))) := by
            have h1' : (H' : ℝ) ^ (3 / 2 : ℝ) * C0 ≤ (3 * (H' : ℝ) * (K : ℝ)) * (5 * Cscale) := by
              rw [← h5C]; nlinarith only [hH'32, hCpos]
            exact mul_le_mul h1' hlog_le hlog_nn (by positivity)
          have hcoeff : (1 / 1000000 : ℝ) * (15 * 903) * (H' : ℝ) ≤ (1 / 24 : ℝ) * (bridgeH K : ℝ) := by
            linarith only [hratio, hH'_pos]
          have hfac : 0 ≤ (K : ℝ) * Cscale * Real.log (1 / (4 * δ)) * (n : ℝ)⁻¹ := by positivity
          have hmul := mul_le_mul_of_nonneg_right hcoeff hfac
          have hstep : (1 / 1000000 : ℝ) * ((H' : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log ((2 ^ m : ℝ) / δ) / (n : ℝ)) ≤
              (1 / 1000000 : ℝ) * (15 * 903) * (H' : ℝ) * ((K : ℝ) * Cscale * Real.log (1 / (4 * δ)) * (n : ℝ)⁻¹) := by
            have hdiv := div_le_div_of_nonneg_right hnum hn_pos.le
            have heq : (1 / 1000000 : ℝ) * ((3 * (H' : ℝ) * (K : ℝ)) * (5 * Cscale) * (903 * Real.log (1 / (4 * δ))) / (n : ℝ)) =
                (1 / 1000000 : ℝ) * (15 * 903) * (H' : ℝ) * ((K : ℝ) * Cscale * Real.log (1 / (4 * δ)) * (n : ℝ)⁻¹) := by
              rw [div_eq_mul_inv]; ring
            nlinarith only [hdiv, heq]
          have hr : (1 / 24 : ℝ) * (bridgeH K : ℝ) * ((K : ℝ) * Cscale * Real.log (1 / (4 * δ)) * (n : ℝ)⁻¹) = Δ := by
            rw [hΔ_eq]; field_simp
          linarith only [hmin_le, hstep, hmul, hr]
        · push_neg at h1
          have hlam_eq : lam = 1 := max_eq_left h1.le
          have hmin_le : err ≤ (1 / 1000000 : ℝ) * (H' : ℝ) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
          dsimp only [Δ]; rw [hlam_eq]
          linarith only [hmin_le, hratio, hH'_pos]
      -- Two-point Le Cam between i0 = 0 and i1 = 1
      let i0 : Fin (2 ^ m) := ⟨0, by omega⟩
      let i1 : Fin (2 ^ m) := ⟨1, by omega⟩
      have hM0 : M_fn i0 = parModel 1 K Nat.zero_lt_one hK lam hlam (fun _ => false) := by
        dsimp only [M_fn, i0]; rw [if_pos rfl]
      have hM1 : M_fn i1 = parModel 1 K Nat.zero_lt_one hK lam hlam (fun _ => true) := by
        dsimp only [M_fn, i1]; rw [if_neg (by decide), if_pos rfl]
      have hπ0 : π_fn i0 = parPiOpt 1 K (fun _ => false) := by
        dsimp only [π_fn, i0]; rw [if_pos rfl]
      have hπ1 : π_fn i1 = parPiOpt 1 K (fun _ => true) := by
        dsimp only [π_fn, i1]; rw [if_neg (by decide), if_pos rfl]
      let E0 : HistPolicy H' (ParState 1 K) (Fin 3) → Prop :=
        fun π => J none (M_fn i0) (π_fn i0).toHist - J none (M_fn i0) π ≥ Δ
      let E1 : HistPolicy H' (ParState 1 K) (Fin 3) → Prop :=
        fun π => J none (M_fn i1) (π_fn i1).toHist - J none (M_fn i1) π ≥ Δ
      let Eeq : Dataset H' (ParState 1 K) (Fin 3) n → Prop :=
        fun D => ∀ t : Fin n, ¬ parIsDisagree lam hlam (D t)
      have hcov_sep : ∀ π, E0 π ∨ E1 π := by
        intro π
        have hsep : (J none (M_fn i0) (π_fn i0).toHist - J none (M_fn i0) π) +
            (J none (M_fn i1) (π_fn i1).toHist - J none (M_fn i1) π) ≥ 2 * Δ := by
          rw [hM0, hM1, hπ0, hπ1, par_J_opt_eq Nat.zero_lt_one hK hlam,
              par_J_opt_eq Nat.zero_lt_one hK hlam, par_J_eq_avg Nat.zero_lt_one hK hlam,
              par_J_eq_avg Nat.zero_lt_one hK hlam]
          simp only [Nat.cast_one, one_div, inv_one, one_mul, Fin.sum_univ_one]
          have hsum1 := π.sum_one ⟨0, by omega⟩ (Fin.elim0, none)
          have hrew : ∀ x : ℝ, x = ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 * x :=
            fun x => by rw [← Finset.sum_mul, hsum1, one_mul]
          conv_lhs =>
            rw [hrew (J .init (copyModel K hK lam hlam false) (copyPiOpt K false).toHist),
                hrew (J .init (copyModel K hK lam hlam true) (copyPiOpt K true).toHist)]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          calc ∑ a0 : Fin 3, (π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                  J .init (copyModel K hK lam hlam false) (copyPiOpt K false).toHist -
                π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                  J .init (copyModel K hK lam hlam false) (slicePolicy π a0 0) +
                (π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                  J .init (copyModel K hK lam hlam true) (copyPiOpt K true).toHist -
                π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                  J .init (copyModel K hK lam hlam true) (slicePolicy π a0 0)))
              ≥ ∑ a0 : Fin 3, π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 * (2 * Δ) := by
                apply Finset.sum_le_sum; intro a0 _
                have hs := lemma2_5_minimax_sep hK hlam (slicePolicy π a0 0)
                have hnn := π.nonneg ⟨0, by omega⟩ (Fin.elim0, none) a0
                unfold copyModel copyPiOpt; simp only [↓reduceIte, Bool.true_eq_false]
                have heq : π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                    J .init (bridgeModel1 K hK lam hlam) (bridgePi1 K).toHist -
                  π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                    J .init (bridgeModel1 K hK lam hlam) (slicePolicy π a0 0) +
                  (π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                    J .init (bridgeModel2 K hK lam hlam) (bridgePi2 K).toHist -
                  π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                    J .init (bridgeModel2 K hK lam hlam) (slicePolicy π a0 0)) =
                  π.prob ⟨0, by omega⟩ (Fin.elim0, none) a0 *
                    ((J .init (bridgeModel1 K hK lam hlam) (bridgePi1 K).toHist -
                        J .init (bridgeModel1 K hK lam hlam) (slicePolicy π a0 0)) +
                     (J .init (bridgeModel2 K hK lam hlam) (bridgePi2 K).toHist -
                        J .init (bridgeModel2 K hK lam hlam) (slicePolicy π a0 0))) := by ring
                rw [heq]; exact mul_le_mul_of_nonneg_left hs hnn
            _ = 2 * Δ := by rw [← Finset.sum_mul, hsum1, one_mul]
        by_contra hnot; push_neg at hnot; dsimp only [E0, E1] at hnot; linarith only [hsep, hnot.1, hnot.2]
      have hsum_ge : learnerEventProb none (M_fn i0) μ n alg E0 +
          learnerEventProb none (M_fn i1) μ n alg E1 ≥
          ∑ D : Dataset H' (ParState 1 K) (Fin 3) n, if Eeq D then datasetProb none P μ D else 0 := by
        unfold learnerEventProb
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro D _
        have hd_nn := datasetProb_nonneg none P μ D
        by_cases hD : Eeq D
        · rw [if_pos hD, show (M_fn i0).trans = P from by rw [hM0]; rfl,
              show (M_fn i1).trans = P from by rw [hM1]; rfl]
          by_cases hd0 : datasetProb none P μ D = 0
          · rw [hd0, zero_mul, zero_mul, add_zero]
          · have hobs : observeDataset (M_fn i0).rew D = observeDataset (M_fn i1).rew D := by
              funext t; unfold observeDataset; apply Prod.ext; · rfl
              have hpos_t : 0 < trajProb none P μ.toHist (D t) := by
                by_contra hle; push_neg at hle
                exact hd0 (Finset.prod_eq_zero (Finset.mem_univ t) (le_antisymm hle (trajProb_nonneg _ _ _ _)))
              rcases par_trajProb_pos_exists_lift Nat.zero_lt_one hK hlam μ.toHist (D t) hpos_t with
                ⟨a0, j, τ_in, hDt⟩
              have hnot := hD t; unfold parIsDisagree at hnot; rw [hDt, parTailTraj_lift] at hnot
              push_neg at hnot
              rw [hM0, hM1, hDt]; unfold parModel; dsimp only
              rw [par_totalReward_lift hlam, par_totalReward_lift hlam]
              simp only [↓reduceIte, Bool.true_eq_false]
              exact hnot
            rw [hobs, ← mul_add]
            have h1 := pmfProb_union_ge_one (alg (observeDataset (M_fn i1).rew D)) hcov_sep
            nlinarith only [hd_nn, h1]
        · rw [if_neg hD]
          exact add_nonneg (mul_nonneg (datasetProb_nonneg _ _ _ _) (pmfProb_nonneg _ _))
            (mul_nonneg (datasetProb_nonneg _ _ _ _) (pmfProb_nonneg _ _))
      let ε := ∑ τ : Traj H' (ParState 1 K) (Fin 3),
        if parIsDisagree lam hlam τ then trajProb none P μ.toHist τ else 0
      have hEeq_eq : (∑ D : Dataset H' (ParState 1 K) (Fin 3) n,
          if Eeq D then datasetProb none P μ D else 0) = (1 - ε) ^ n := by
        have hprod_eq : ∀ D : Dataset H' (ParState 1 K) (Fin 3) n,
            (if Eeq D then datasetProb none P μ D else 0) =
              ∏ t : Fin n, (if ¬ parIsDisagree lam hlam (D t) then trajProb none P μ.toHist (D t) else 0) := by
          intro D; by_cases hD : Eeq D
          · rw [if_pos hD]; unfold datasetProb; apply Finset.prod_congr rfl; intro t _; rw [if_pos (hD t)]
          · rw [if_neg hD]
            have ⟨t0, ht0⟩ : ∃ t : Fin n, parIsDisagree lam hlam (D t) := by
              by_contra hall; push_neg at hall; exact hD hall
            exact (Finset.prod_eq_zero (Finset.mem_univ t0) (if_neg (not_not.mpr ht0))).symm
        simp_rw [hprod_eq]
        rw [← Fintype.prod_sum (fun (_ : Fin n) (τ : Traj H' (ParState 1 K) (Fin 3)) =>
          if ¬ parIsDisagree lam hlam τ then trajProb none P μ.toHist τ else 0)]
        have hsingle : (∑ τ : Traj H' (ParState 1 K) (Fin 3),
            if ¬ parIsDisagree lam hlam τ then trajProb none P μ.toHist τ else 0) = 1 - ε := by
          have hadd : (∑ τ : Traj H' (ParState 1 K) (Fin 3),
              if ¬ parIsDisagree lam hlam τ then trajProb none P μ.toHist τ else 0) + ε = 1 := by
            dsimp only [ε]; rw [← Finset.sum_add_distrib, ← sum_trajProb_eq_one none P μ.toHist]
            apply Finset.sum_congr rfl; intro τ _; by_cases h : parIsDisagree lam hlam τ <;> simp [h]
          linarith only [hadd]
        simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hε_nn : 0 ≤ ε :=
        Finset.sum_nonneg (fun τ _ => by split_ifs; exact trajProb_nonneg _ _ _ _; exact le_refl 0)
      have hε_le : ε ≤ 2 / ((K : ℝ) * lam * Cscale) := par_disagree_prob_le Nat.zero_lt_one hK hlam hC
      have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
      have hε_half : ε ≤ 1 / 2 := by
        have h2 : 2 / ((K : ℝ) * lam * Cscale) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          have h1 : 4 ≤ (K : ℝ) * lam := by nlinarith only [hK4, hlam]
          nlinarith only [h1, hC]
        linarith only [hε_le, h2]
      have hlam_cond : 4 * (n : ℝ) / ((K : ℝ) * lam * Cscale) ≤ Real.log (1 / (4 * δ)) := by
        have hlam_ge : 4 * (n : ℝ) / ((K : ℝ) * Cscale * Real.log (1 / (4 * δ))) ≤ lam := le_max_right _ _
        rw [div_le_iff₀ (by positivity)]
        have h1 := (div_le_iff₀ (by positivity : 0 < (K : ℝ) * Cscale * Real.log (1 / (4 * δ)))).mp hlam_ge
        linarith only [h1]
      have hpow_ge : (1 - ε) ^ n ≥ 4 * δ := by
        have h1 := one_sub_ge_exp_neg_two hε_nn hε_half
        have h2 : (Real.exp (-2 * ε)) ^ n ≤ (1 - ε) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
        rw [← Real.exp_nat_mul] at h2
        have hexp_arg : -Real.log (1 / (4 * δ)) ≤ (n : ℝ) * (-2 * ε) := by
          have hne : 2 * (n : ℝ) * ε ≤ 4 * (n : ℝ) / ((K : ℝ) * lam * Cscale) := by
            have hmul : 2 * (n : ℝ) * ε ≤ 2 * (n : ℝ) * (2 / ((K : ℝ) * lam * Cscale)) :=
              mul_le_mul_of_nonneg_left hε_le (by positivity)
            have heq : 2 * (n : ℝ) * (2 / ((K : ℝ) * lam * Cscale)) = 4 * (n : ℝ) / ((K : ℝ) * lam * Cscale) := by ring
            linarith only [hmul, heq]
          linarith only [hne, hlam_cond]
        have h3 := Real.exp_le_exp.mpr hexp_arg
        have h4 : Real.exp (-Real.log (1 / (4 * δ))) = 4 * δ := by
          rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / (4 * δ))]; field_simp
        linarith only [h2, h3, h4]
      rw [hEeq_eq] at hsum_ge
      have htot : learnerEventProb none (M_fn i0) μ n alg E0 +
          learnerEventProb none (M_fn i1) μ n alg E1 > 2 * δ := by linarith only [hsum_ge, hpow_ge, hδ0]
      have hmono : ∀ idx : Fin (2 ^ m),
          learnerEventProb none (M_fn idx) μ n alg
            (fun π => J none (M_fn idx) (π_fn idx).toHist - J none (M_fn idx) π ≥ Δ) ≤
          learnerEventProb none (M_fn idx) μ n alg
            (fun π => J none (M_fn idx) (π_fn idx).toHist - J none (M_fn idx) π ≥ err) := by
        intro idx; unfold learnerEventProb
        apply Finset.sum_le_sum; intro D _
        exact mul_le_mul_of_nonneg_left (pmfProb_mono _ (fun π h => le_trans herr_le h))
          (datasetProb_nonneg _ _ _ _)
      by_cases h0_gt : learnerEventProb none (M_fn i0) μ n alg E0 > δ
      · exact ⟨i0, lt_of_lt_of_le h0_gt (hmono i0)⟩
      · exact ⟨i1, lt_of_lt_of_le (by linarith only [htot, h0_gt]) (hmono i1)⟩

end

end FrontierRL.EpisodeTotal139

-- ============================================================================
-- Stage4_Martingale.lean
-- ============================================================================

namespace FrontierRL.EpisodeTotal139

open Finset
open scoped BigOperators Classical

noncomputable section

-- Section 4.2: Finite-Space Filtrations, Martingales, and Lemma 4.1

structure FinFiltration (Ω : Type*) [Fintype Ω] (N : ℕ) where
  V : Type*
  [finV : Fintype V]
  [decV : DecidableEq V]
  proj : Fin (N + 1) → Ω → V
  refines : ∀ (t : ℕ) (ht : t + 1 ≤ N) (ω₁ ω₂ : Ω),
    proj ⟨t + 1, by omega⟩ ω₁ = proj ⟨t + 1, by omega⟩ ω₂ →
    proj ⟨t, by omega⟩ ω₁ = proj ⟨t, by omega⟩ ω₂

attribute [instance] FinFiltration.finV FinFiltration.decV

def IsAdapted {Ω α : Type*} [Fintype Ω] {N : ℕ} (F : FinFiltration Ω N)
    (t : Fin (N + 1)) (X : Ω → α) : Prop :=
  ∀ ω₁ ω₂ : Ω, F.proj t ω₁ = F.proj t ω₂ → X ω₁ = X ω₂

lemma FinFiltration.refines_le {Ω : Type*} [Fintype Ω] {N : ℕ} (F : FinFiltration Ω N) :
    ∀ {t₁ t₂ : Fin (N + 1)}, t₁.val ≤ t₂.val →
      ∀ ω₁ ω₂ : Ω, F.proj t₂ ω₁ = F.proj t₂ ω₂ → F.proj t₁ ω₁ = F.proj t₁ ω₂ := by
  intro t₁ t₂ hle ω₁ ω₂ heq
  rcases t₁ with ⟨a, ha⟩
  rcases t₂ with ⟨b, hb⟩
  dsimp only at hle
  suffices h : ∀ (d b : ℕ) (hb : b < N + 1), b - a = d → a ≤ b →
      F.proj ⟨b, hb⟩ ω₁ = F.proj ⟨b, hb⟩ ω₂ → F.proj ⟨a, ha⟩ ω₁ = F.proj ⟨a, ha⟩ ω₂ by
    exact h (b - a) b hb rfl hle heq
  intro d
  induction d with
  | zero =>
    intro b hb hsub hle' heq'
    have hab : a = b := by omega
    subst hab; exact heq'
  | succ m ih =>
    intro b hb hsub hle' heq'
    have hprev : F.proj ⟨b - 1, by omega⟩ ω₁ = F.proj ⟨b - 1, by omega⟩ ω₂ := by
      have h1 := F.refines (b - 1) (by omega) ω₁ ω₂
      have hidx : (⟨b - 1 + 1, by omega⟩ : Fin (N + 1)) = ⟨b, hb⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      exact h1 heq'
    exact ih (b - 1) (by omega) (by omega) (by omega) hprev

lemma IsAdapted.mono {Ω α : Type*} [Fintype Ω] {N : ℕ} {F : FinFiltration Ω N}
    {t₁ t₂ : Fin (N + 1)} (hle : t₁.val ≤ t₂.val) {X : Ω → α} (hX : IsAdapted F t₁ X) :
    IsAdapted F t₂ X :=
  fun ω₁ ω₂ heq => hX ω₁ ω₂ (F.refines_le hle ω₁ ω₂ heq)

def IsMartingale {Ω : Type*} [Fintype Ω] {N : ℕ} (p : Ω → ℝ) (F : FinFiltration Ω N)
    (Y : Fin (N + 1) → Ω → ℂ) : Prop :=
  (∀ t, IsAdapted F t (Y t)) ∧
  (∀ (t : ℕ) (ht : t + 1 ≤ N) (v : F.V),
    ∑ ω : Ω, (if F.proj ⟨t, by omega⟩ ω = v then
      (p ω : ℂ) * (Y ⟨t + 1, by omega⟩ ω - Y ⟨t, by omega⟩ ω) else 0) = 0)

def IsStoppingTime {Ω : Type*} [Fintype Ω] {N : ℕ} (F : FinFiltration Ω N)
    (σ : Ω → Fin (N + 1)) : Prop :=
  ∀ t : Fin (N + 1), IsAdapted F t (fun ω => (σ ω).val ≤ t.val)

lemma sum_partition_by_proj {Ω V M : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    [AddCommMonoid M] (proj : Ω → V) (f : Ω → M) :
    ∑ ω : Ω, f ω = ∑ v : V, ∑ ω : Ω, if proj ω = v then f ω else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ω _
  simp

lemma martingale_orthog_step {Ω : Type*} [Fintype Ω] {N : ℕ} {p : Ω → ℝ}
    {F : FinFiltration Ω N} {Y : Fin (N + 1) → Ω → ℂ} (hM : IsMartingale p F Y)
    {t : ℕ} (ht : t + 1 ≤ N) {Z : Ω → ℂ} (hZ : IsAdapted F ⟨t, by omega⟩ Z) :
    ∑ ω : Ω, (p ω : ℂ) * Z ω * (Y ⟨t + 1, by omega⟩ ω - Y ⟨t, by omega⟩ ω) = 0 := by
  rw [sum_partition_by_proj (F.proj ⟨t, by omega⟩)]
  apply Finset.sum_eq_zero; intro v _
  by_cases hex : ∃ ω₀ : Ω, F.proj ⟨t, by omega⟩ ω₀ = v
  · rcases hex with ⟨ω₀, hω₀⟩
    have hconst : ∀ ω : Ω,
        (if F.proj ⟨t, by omega⟩ ω = v then
          (p ω : ℂ) * Z ω * (Y ⟨t + 1, by omega⟩ ω - Y ⟨t, by omega⟩ ω) else 0) =
        Z ω₀ * (if F.proj ⟨t, by omega⟩ ω = v then
          (p ω : ℂ) * (Y ⟨t + 1, by omega⟩ ω - Y ⟨t, by omega⟩ ω) else 0) := by
      intro ω
      by_cases hv : F.proj ⟨t, by omega⟩ ω = v
      · rw [if_pos hv, if_pos hv, hZ ω ω₀ (hv.trans hω₀.symm)]; ring
      · rw [if_neg hv, if_neg hv, mul_zero]
    simp_rw [hconst, ← Finset.mul_sum, hM.2 t ht v, mul_zero]
  · push_neg at hex
    apply Finset.sum_eq_zero; intro ω _
    rw [if_neg (hex ω)]

lemma complex_norm_sq_add (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (starRingEnd ℂ a * b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]; ring

lemma martingale_stopped_L2 {Ω : Type*} [Fintype Ω] {N : ℕ} {p : Ω → ℝ}
    {F : FinFiltration Ω N} {Y : Fin (N + 1) → Ω → ℂ} (hM : IsMartingale p F Y)
    (hY0 : ∀ ω, Y ⟨0, Nat.zero_lt_succ N⟩ ω = 0)
    {σ : Ω → Fin (N + 1)} (hσ : IsStoppingTime F σ) :
    ∑ ω : Ω, p ω * ∑ t : Fin N,
        (if t.val < (σ ω).val then ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) =
      ∑ ω : Ω, p ω * ‖Y (σ ω) ω‖ ^ 2 := by
  let Ys : (k : ℕ) → k ≤ N → Ω → ℂ := fun k hk ω => Y ⟨min k (σ ω).val, by omega⟩ ω
  have hYs_adapt : ∀ (k : ℕ) (hk : k ≤ N), IsAdapted F ⟨k, by omega⟩ (Ys k hk) := by
    intro k hk ω₁ ω₂ heq
    dsimp only [Ys]
    by_cases hle1 : (σ ω₁).val ≤ k
    · have hσk := hσ ⟨k, by omega⟩ ω₁ ω₂ heq
      dsimp only at hσk
      have hle2 : (σ ω₂).val ≤ k := hσk.mp hle1
      have hsame_σ : (σ ω₁).val = (σ ω₂).val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have heq' := F.refines_le (t₁ := σ ω₁) (t₂ := ⟨k, by omega⟩) hle1 ω₁ ω₂ heq
          have hσ1 := hσ (σ ω₁) ω₁ ω₂ heq'
          dsimp only at hσ1
          have h2 : (σ ω₂).val ≤ (σ ω₁).val := hσ1.mp (le_refl _)
          omega
        · have heq' := F.refines_le (t₁ := σ ω₂) (t₂ := ⟨k, by omega⟩) hle2 ω₁ ω₂ heq
          have hσ2 := hσ (σ ω₂) ω₁ ω₂ heq'
          dsimp only at hσ2
          have h1 : (σ ω₁).val ≤ (σ ω₂).val := hσ2.mpr (le_refl _)
          omega
      have hidx : (⟨min k (σ ω₁).val, by omega⟩ : Fin (N + 1)) = ⟨min k (σ ω₂).val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [← hidx]
      exact (hM.1 ⟨min k (σ ω₁).val, by omega⟩).mono (by dsimp; omega) ω₁ ω₂ heq
    · have hσk := hσ ⟨k, by omega⟩ ω₁ ω₂ heq
      dsimp only at hσk
      have hnot2 : ¬ (σ ω₂).val ≤ k := fun h => hle1 (hσk.mpr h)
      have hidx1 : (⟨min k (σ ω₁).val, by omega⟩ : Fin (N + 1)) = ⟨k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨min k (σ ω₂).val, by omega⟩ : Fin (N + 1)) = ⟨k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2]
      exact hM.1 ⟨k, by omega⟩ ω₁ ω₂ heq
  have hind : ∀ (k : ℕ) (hk : k ≤ N),
      ∑ ω : Ω, p ω * ∑ t : Fin N,
          (if t.val < min k (σ ω).val then
            ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) =
        ∑ ω : Ω, p ω * ‖Ys k hk ω‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 : ∀ ω : Ω, Ys 0 hk ω = 0 := fun ω => by
        dsimp only [Ys]
        have h0 : (⟨min 0 (σ ω).val, by omega⟩ : Fin (N + 1)) = ⟨0, Nat.zero_lt_succ N⟩ :=
          Fin.ext (by simp)
        rw [h0, hY0 ω]
      simp [h1]
    | succ m ih =>
      intro hm
      have hstep : ∀ ω : Ω,
          Ys (m + 1) hm ω = Ys m (by omega) ω +
            (if m < (σ ω).val then Y ⟨m + 1, by omega⟩ ω - Y ⟨m, by omega⟩ ω else 0) := by
        intro ω; dsimp only [Ys]
        by_cases hlt : m < (σ ω).val
        · rw [if_pos hlt]
          have h1 : (⟨min (m + 1) (σ ω).val, by omega⟩ : Fin (N + 1)) = ⟨m + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2 : (⟨min m (σ ω).val, by omega⟩ : Fin (N + 1)) = ⟨m, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h1, h2]; ring
        · rw [if_neg hlt, add_zero]
          have h1 : (⟨min (m + 1) (σ ω).val, by omega⟩ : Fin (N + 1)) = ⟨min m (σ ω).val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h1]
      have hcross : ∑ ω : Ω, p ω * (starRingEnd ℂ (Ys m (by omega) ω) *
          (if m < (σ ω).val then Y ⟨m + 1, by omega⟩ ω - Y ⟨m, by omega⟩ ω else 0)).re = 0 := by
        let Z : Ω → ℂ := fun ω => starRingEnd ℂ (Ys m (by omega) ω) * (if m < (σ ω).val then (1 : ℂ) else 0)
        have hZ : IsAdapted F ⟨m, by omega⟩ Z := by
          intro ω₁ ω₂ heq; dsimp only [Z]
          rw [hYs_adapt m (by omega) ω₁ ω₂ heq]
          have hle := hσ ⟨m, by omega⟩ ω₁ ω₂ heq
          dsimp only at hle
          by_cases h1 : m < (σ ω₁).val
          · have h2 : m < (σ ω₂).val := by
              have : ¬ (σ ω₂).val ≤ m := fun h => by have := hle.mpr h; omega
              omega
            rw [if_pos h1, if_pos h2]
          · have h2 : ¬ m < (σ ω₂).val := by
              have : (σ ω₂).val ≤ m := hle.mp (by omega)
              omega
            rw [if_neg h1, if_neg h2]
        have h0 := martingale_orthog_step hM hm hZ
        have hre := congrArg Complex.re h0
        simp only [Complex.re_sum, Complex.zero_re] at hre
        rw [← hre]
        apply Finset.sum_congr rfl; intro ω _
        dsimp only [Z]
        by_cases hlt : m < (σ ω).val
        · rw [if_pos hlt, if_pos hlt, mul_one, mul_assoc, Complex.re_ofReal_mul]
        · simp [hlt]
      have hdiff_sum : ∑ ω : Ω, p ω * ‖Ys (m + 1) hm ω‖ ^ 2 =
          (∑ ω : Ω, p ω * ‖Ys m (by omega) ω‖ ^ 2) +
          (∑ ω : Ω, p ω * (if m < (σ ω).val then ‖Y ⟨m + 1, by omega⟩ ω - Y ⟨m, by omega⟩ ω‖ ^ 2 else 0)) := by
        have hpw : ∀ ω : Ω, p ω * ‖Ys (m + 1) hm ω‖ ^ 2 =
            p ω * ‖Ys m (by omega) ω‖ ^ 2 +
            p ω * (if m < (σ ω).val then ‖Y ⟨m + 1, by omega⟩ ω - Y ⟨m, by omega⟩ ω‖ ^ 2 else 0) +
            2 * (p ω * (starRingEnd ℂ (Ys m (by omega) ω) *
              (if m < (σ ω).val then Y ⟨m + 1, by omega⟩ ω - Y ⟨m, by omega⟩ ω else 0)).re) := by
          intro ω
          rw [hstep ω, complex_norm_sq_add]
          by_cases hlt : m < (σ ω).val
          · simp [hlt]; ring
          · simp [hlt]
        simp_rw [hpw, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
      rw [hdiff_sum, ← ih (by omega), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ω _
      rw [← mul_add]
      congr 1
      have hsplit : ∀ t : Fin N,
          (if t.val < min (m + 1) (σ ω).val then
            ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) =
          (if t.val < min m (σ ω).val then
            ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) +
          (if t = ⟨m, by omega⟩ then
            (if m < (σ ω).val then ‖Y ⟨m + 1, by omega⟩ ω - Y ⟨m, by omega⟩ ω‖ ^ 2 else 0) else 0) := by
        intro t
        by_cases ht : t = ⟨m, by omega⟩
        · subst ht; dsimp only
          have hnot : ¬ m < min m (σ ω).val := by omega
          rw [if_pos rfl, if_neg hnot, zero_add]
          by_cases hlt : m < (σ ω).val
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
        · have hne : t.val ≠ m := fun hv => ht (Fin.ext hv)
          rw [if_neg ht, add_zero]
          have hiff : (t.val < min (m + 1) (σ ω).val) ↔ (t.val < min m (σ ω).val) := by omega
          by_cases h : t.val < min m (σ ω).val
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp
  have hN := hind N (le_refl N)
  have heq_min : ∀ ω : Ω, min N (σ ω).val = (σ ω).val := fun ω => by
    have := (σ ω).isLt; omega
  have hYsN : ∀ ω : Ω, Ys N (le_refl N) ω = Y (σ ω) ω := fun ω => by
    dsimp only [Ys]; congr 1; exact Fin.ext (by dsimp; exact heq_min ω)
  simp_rw [heq_min, hYsN] at hN
  exact hN

lemma martingale_submartingale_opt_stop {Ω : Type*} [Fintype Ω] {N : ℕ} {p : Ω → ℝ}
    (hp_nn : ∀ ω, 0 ≤ p ω) {F : FinFiltration Ω N} {Y : Fin (N + 1) → Ω → ℂ}
    (hM : IsMartingale p F Y) {σ : Ω → Fin (N + 1)} {E : Ω → Prop}
    (hAE : ∀ t : Fin (N + 1), IsAdapted F t (fun ω => (σ ω).val ≤ t.val ∧ E ω)) :
    ∑ ω : Ω, (if E ω then p ω * ‖Y (σ ω) ω‖ else 0) ≤
      ∑ ω : Ω, (if E ω then p ω * ‖Y ⟨N, Nat.lt_succ_self N⟩ ω‖ else 0) := by
  let Z : (k : ℕ) → k ≤ N → Ω → ℝ := fun k hk ω =>
    if E ω then p ω * ‖Y ⟨max k (σ ω).val, by omega⟩ ω‖ else 0
  have hind : ∀ (k : ℕ) (hk : k ≤ N), ∑ ω : Ω, Z 0 (Nat.zero_le N) ω ≤ ∑ ω : Ω, Z k hk ω := by
    intro k
    induction k with
    | zero => intro _; exact le_refl _
    | succ m ih =>
      intro hm
      refine le_trans (ih (by omega)) ?_
      rw [sum_partition_by_proj (F.proj ⟨m, by omega⟩),
          sum_partition_by_proj (F.proj ⟨m, by omega⟩)]
      apply Finset.sum_le_sum; intro v _
      by_cases hex : ∃ ω₀ : Ω, F.proj ⟨m, by omega⟩ ω₀ = v ∧ (σ ω₀).val ≤ m ∧ E ω₀
      · rcases hex with ⟨ω₀, hω₀, hσ₀, hE₀⟩
        have hall_AE : ∀ ω : Ω, F.proj ⟨m, by omega⟩ ω = v → (σ ω).val ≤ m ∧ E ω := by
          intro ω hv
          have := hAE ⟨m, by omega⟩ ω ω₀ (hv.trans hω₀.symm)
          exact this.mpr ⟨hσ₀, hE₀⟩
        have hall_Y : ∀ ω : Ω, F.proj ⟨m, by omega⟩ ω = v → Y ⟨m, by omega⟩ ω = Y ⟨m, by omega⟩ ω₀ :=
          fun ω hv => hM.1 ⟨m, by omega⟩ ω ω₀ (hv.trans hω₀.symm)
        have hlhs : ∑ ω : Ω, (if F.proj ⟨m, by omega⟩ ω = v then Z m (by omega) ω else 0) =
            ‖∑ ω : Ω, if F.proj ⟨m, by omega⟩ ω = v then (p ω : ℂ) * Y ⟨m, by omega⟩ ω else 0‖ := by
          have h1 : ∑ ω : Ω, (if F.proj ⟨m, by omega⟩ ω = v then (p ω : ℂ) * Y ⟨m, by omega⟩ ω else 0) =
              ((∑ ω : Ω, if F.proj ⟨m, by omega⟩ ω = v then p ω else 0 : ℝ) : ℂ) * Y ⟨m, by omega⟩ ω₀ := by
            rw [Complex.ofReal_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro ω _
            by_cases hv : F.proj ⟨m, by omega⟩ ω = v
            · rw [if_pos hv, if_pos hv, hall_Y ω hv]
            · simp [hv]
          rw [h1, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Finset.sum_nonneg (fun ω _ => by split_ifs; exact hp_nn ω; exact le_refl 0)),
              Finset.sum_mul]
          apply Finset.sum_congr rfl; intro ω _
          by_cases hv : F.proj ⟨m, by omega⟩ ω = v
          · have hAEω := hall_AE ω hv
            rw [if_pos hv, if_pos hv]
            dsimp only [Z]; rw [if_pos hAEω.2]
            have hidx : (⟨max m (σ ω).val, by omega⟩ : Fin (N + 1)) = ⟨m, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, hall_Y ω hv]
          · simp [hv]
        have hmart : ∑ ω : Ω, (if F.proj ⟨m, by omega⟩ ω = v then (p ω : ℂ) * Y ⟨m, by omega⟩ ω else 0) =
            ∑ ω : Ω, (if F.proj ⟨m, by omega⟩ ω = v then (p ω : ℂ) * Y ⟨m + 1, by omega⟩ ω else 0) := by
          have h0 := hM.2 m hm v
          have hsplit : ∑ ω : Ω, (if F.proj ⟨m, by omega⟩ ω = v then
              (p ω : ℂ) * (Y ⟨m + 1, by omega⟩ ω - Y ⟨m, by omega⟩ ω) else 0) =
              (∑ ω : Ω, if F.proj ⟨m, by omega⟩ ω = v then (p ω : ℂ) * Y ⟨m + 1, by omega⟩ ω else 0) -
              (∑ ω : Ω, if F.proj ⟨m, by omega⟩ ω = v then (p ω : ℂ) * Y ⟨m, by omega⟩ ω else 0) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro ω _
            by_cases hv : F.proj ⟨m, by omega⟩ ω = v <;> simp [hv, mul_sub]
          rw [hsplit] at h0
          exact (sub_eq_zero.mp h0).symm
        rw [hlhs, hmart]
        calc ‖∑ ω : Ω, if F.proj ⟨m, by omega⟩ ω = v then (p ω : ℂ) * Y ⟨m + 1, by omega⟩ ω else 0‖
            ≤ ∑ ω : Ω, ‖if F.proj ⟨m, by omega⟩ ω = v then (p ω : ℂ) * Y ⟨m + 1, by omega⟩ ω else 0‖ :=
              norm_sum_le _ _
          _ = ∑ ω : Ω, if F.proj ⟨m, by omega⟩ ω = v then Z (m + 1) hm ω else 0 := by
              apply Finset.sum_congr rfl; intro ω _
              by_cases hv : F.proj ⟨m, by omega⟩ ω = v
              · have hAEω := hall_AE ω hv
                rw [if_pos hv, if_pos hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn ω)]
                dsimp only [Z]; rw [if_pos hAEω.2]
                have hidx : (⟨max (m + 1) (σ ω).val, by omega⟩ : Fin (N + 1)) = ⟨m + 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx]
              · simp [hv]
      · push_neg at hex
        apply le_of_eq
        apply Finset.sum_congr rfl; intro ω _
        by_cases hv : F.proj ⟨m, by omega⟩ ω = v
        · rw [if_pos hv, if_pos hv]
          dsimp only [Z]
          by_cases hE : E ω
          · rw [if_pos hE, if_pos hE]
            have hgt : m < (σ ω).val := by
              by_contra hle; push_neg at hle; exact hex ω hv hle hE
            have hidx : (⟨max m (σ ω).val, by omega⟩ : Fin (N + 1)) =
                ⟨max (m + 1) (σ ω).val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]
          · rw [if_neg hE, if_neg hE]
        · rw [if_neg hv, if_neg hv]
  have hN := hind N (le_refl N)
  have h0_eq : ∀ ω : Ω, Z 0 (Nat.zero_le N) ω = if E ω then p ω * ‖Y (σ ω) ω‖ else 0 := fun ω => by
    dsimp only [Z]
    have hidx : (⟨max 0 (σ ω).val, by omega⟩ : Fin (N + 1)) = σ ω := Fin.ext (by simp)
    rw [hidx]
  have hN_eq : ∀ ω : Ω, Z N (le_refl N) ω = if E ω then p ω * ‖Y ⟨N, Nat.lt_succ_self N⟩ ω‖ else 0 := fun ω => by
    dsimp only [Z]
    have hidx : (⟨max N (σ ω).val, by omega⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ :=
      Fin.ext (by dsimp; have := (σ ω).isLt; omega)
    rw [hidx]
  simp_rw [h0_eq, hN_eq] at hN
  exact hN

-- Lemma 4.1: Dyadic Stopping Square-Function Inequality
theorem lemma4_1_dyadic_square_function {Ω : Type*} [Fintype Ω] {N : ℕ} (hN : 1 ≤ N)
    {p : Ω → ℝ} (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    {F : FinFiltration Ω N} {Y : Fin (N + 1) → Ω → ℂ} (hM : IsMartingale p F Y)
    (hY0 : ∀ ω, Y ⟨0, Nat.zero_lt_succ N⟩ ω = 0)
    {M η : ℝ} (hη0 : 0 < η) (hηM : η ≤ M)
    (hY_le : ∀ t ω, ‖Y t ω‖ ≤ M)
    (hYN : ∑ ω : Ω, p ω * ‖Y ⟨N, Nat.lt_succ_self N⟩ ω‖ ≤ η) :
    ∑ ω : Ω, p ω * Real.sqrt (∑ t : Fin N, ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2) ≤
      4 * η * (Real.logb 2 (M / η) + 3) := by
  let L : ℕ := Nat.ceil (Real.logb 2 (M / η)) + 1
  have hL_ge1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hlogb_nn : 0 ≤ Real.logb 2 (M / η) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    rw [one_le_div hη0]; exact hηM
  have hM_lt_2L : M < (2 : ℝ) ^ L * η := by
    have hceil : Real.logb 2 (M / η) ≤ (Nat.ceil (Real.logb 2 (M / η)) : ℝ) := Nat.le_ceil _
    have hpow : M / η ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (M / η))) := by
      have h1 : M / η = (2 : ℝ) ^ (Real.logb 2 (M / η)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (div_pos (lt_of_lt_of_le hη0 hηM) hη0)).symm
      conv_lhs => rw [h1]
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    have h2 : M ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (M / η))) * η := (div_le_iff₀ hη0).mp hpow
    have hL_eq : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (M / η))) := by
      dsimp only [L]; rw [pow_succ']
    rw [hL_eq]
    have hpos : 0 < (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (M / η))) * η := by positivity
    linarith only [h2, hpos]
  let hitProp (k : ℕ) (ω : Ω) (t : ℕ) : Prop :=
    (∃ ht : t ≤ N, (2 : ℝ) ^ k * η < ‖Y ⟨t, by omega⟩ ω‖) ∨ t = N + 1
  have hit_ex : ∀ k ω, ∃ t, hitProp k ω t := fun k ω => ⟨N + 1, Or.inr rfl⟩
  let τ : ℕ → Ω → ℕ := fun k ω => Nat.find (hit_ex k ω)
  have hτ_le : ∀ k ω, τ k ω ≤ N + 1 := fun k ω => Nat.find_min' (hit_ex k ω) (Or.inr rfl)
  have hτ_pos : ∀ k ω, 0 < τ k ω := by
    intro k ω
    by_contra h0; push_neg at h0
    have hz : τ k ω = 0 := by omega
    have hspec : hitProp k ω (τ k ω) := Nat.find_spec (hit_ex k ω)
    rw [hz] at hspec
    rcases hspec with ⟨_, hgt⟩ | hEq
    · rw [hY0 ω, norm_zero] at hgt
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k * η := by positivity
      linarith only [hgt, hpos]
    · omega
  have hτ_L : ∀ ω, τ L ω = N + 1 := by
    intro ω
    apply le_antisymm (hτ_le L ω)
    by_contra hlt; push_neg at hlt
    have hspec : hitProp L ω (τ L ω) := Nat.find_spec (hit_ex L ω)
    rcases hspec with ⟨ht, hgt⟩ | hEq
    · have := hY_le ⟨τ L ω, by omega⟩ ω
      linarith only [this, hgt, hM_lt_2L]
    · omega
  have hτ_mono : ∀ k ω, τ k ω ≤ τ (k + 1) ω := by
    intro k ω
    apply Nat.find_min' (hit_ex k ω)
    have hspec : hitProp (k + 1) ω (τ (k + 1) ω) := Nat.find_spec (hit_ex (k + 1) ω)
    rcases hspec with ⟨ht, hgt⟩ | hEq
    · left; refine ⟨ht, ?_⟩
      have h2k : (2 : ℝ) ^ k * η ≤ (2 : ℝ) ^ (k + 1) * η := by
        rw [pow_succ]; nlinarith only [pow_pos (by norm_num : (0 : ℝ) < 2) k, hη0]
      linarith only [hgt, h2k]
    · exact Or.inr hEq
  have hτ_le_iff : ∀ (k : ℕ) (t : ℕ) (ht : t ≤ N) (ω : Ω),
      τ k ω ≤ t ↔ ∃ s : Fin (N + 1), s.val ≤ t ∧ (2 : ℝ) ^ k * η < ‖Y s ω‖ := by
    intro k t ht ω
    constructor
    · intro hle
      have hspec : hitProp k ω (τ k ω) := Nat.find_spec (hit_ex k ω)
      rcases hspec with ⟨ht', hgt⟩ | hEq
      · exact ⟨⟨τ k ω, by omega⟩, hle, hgt⟩
      · omega
    · rintro ⟨s, hs, hgt⟩
      exact le_trans (Nat.find_min' (hit_ex k ω) (Or.inl ⟨by omega, hgt⟩)) hs
  have hτ_before : ∀ (k : ℕ) (ω : Ω) (s : Fin (N + 1)), s.val < τ k ω → ‖Y s ω‖ ≤ (2 : ℝ) ^ k * η := by
    intro k ω s hlt
    by_contra hgt; push_neg at hgt
    have hmin : τ k ω ≤ s.val := Nat.find_min' (hit_ex k ω) (Or.inl ⟨by omega, hgt⟩)
    omega
  have hτ_adapt : ∀ (k : ℕ) (t : Fin (N + 1)), IsAdapted F t (fun ω => τ k ω ≤ t.val) := by
    intro k t ω₁ ω₂ heq
    dsimp only
    rw [hτ_le_iff k t.val (by omega) ω₁, hτ_le_iff k t.val (by omega) ω₂]
    apply propext; constructor <;> rintro ⟨s, hs, hgt⟩
    · refine ⟨s, hs, ?_⟩; rw [← (hM.1 s).mono hs ω₁ ω₂ heq]; exact hgt
    · refine ⟨s, hs, ?_⟩; rw [(hM.1 s).mono hs ω₁ ω₂ heq]; exact hgt
  let σ : ℕ → Ω → Fin (N + 1) := fun k ω => ⟨min (τ k ω) N, by omega⟩
  have hσ_stop : ∀ k, IsStoppingTime F (σ k) := by
    intro k t
    by_cases htN : t.val = N
    · intro ω₁ ω₂ _; dsimp only [σ]; simp [htN]
    · have hiff : ∀ ω, ((σ k ω).val ≤ t.val) = (τ k ω ≤ t.val) := fun ω =>
        propext (by dsimp only [σ]; omega)
      intro ω₁ ω₂ heq; dsimp only; rw [hiff ω₁, hiff ω₂]; exact hτ_adapt k t ω₁ ω₂ heq
  have hσE_adapt : ∀ k (t : Fin (N + 1)), IsAdapted F t (fun ω => (σ k ω).val ≤ t.val ∧ τ k ω ≤ N) := by
    intro k t
    have hiff : ∀ ω, ((σ k ω).val ≤ t.val ∧ τ k ω ≤ N) = (τ k ω ≤ t.val) := fun ω =>
      propext (by dsimp only [σ]; have := t.isLt; omega)
    intro ω₁ ω₂ heq; dsimp only; rw [hiff ω₁, hiff ω₂]; exact hτ_adapt k t ω₁ ω₂ heq
  -- Eq (2): Stopped L2 bound for each k ≤ L
  have hL2_bound : ∀ k,
      ∑ ω : Ω, p ω * ∑ t : Fin N,
          (if t.val + 1 < τ k ω then ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) ≤
        (2 : ℝ) ^ (k + 1) * η ^ 2 := by
    intro k
    have horth := martingale_stopped_L2 hM hY0 (hσ_stop k)
    have hpw : ∀ ω : Ω,
        (∑ t : Fin N, if t.val + 1 < τ k ω then ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) =
        (∑ t : Fin N, if t.val < (σ k ω).val then ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) -
        (if hle : τ k ω ≤ N then
          ‖Y ⟨τ k ω, by omega⟩ ω - Y ⟨τ k ω - 1, by omega⟩ ω‖ ^ 2 else 0) := by
      intro ω
      by_cases hle : τ k ω ≤ N
      · rw [dif_pos hle]
        have hpos := hτ_pos k ω
        have hσ_eq : (σ k ω).val = τ k ω := by dsimp only [σ]; omega
        have hsplit : ∑ t : Fin N, (if t.val < (σ k ω).val then
            ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) =
            (∑ t : Fin N, if t.val + 1 < τ k ω then
              ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) +
            (∑ t : Fin N, if t = ⟨τ k ω - 1, by omega⟩ then
              ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro t _
          by_cases ht : t = ⟨τ k ω - 1, by omega⟩
          · subst ht; dsimp only
            rw [if_pos (by omega), if_neg (by omega), if_pos rfl, zero_add]
          · have hne : t.val ≠ τ k ω - 1 := fun hv => ht (Fin.ext hv)
            rw [if_neg ht, add_zero]
            have hiff : (t.val < (σ k ω).val) ↔ (t.val + 1 < τ k ω) := by omega
            by_cases h : t.val + 1 < τ k ω
            · rw [if_pos (hiff.mpr h), if_pos h]
            · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
        rw [hsplit]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hidx : (⟨(⟨τ k ω - 1, by omega⟩ : Fin N).val + 1, by dsimp; omega⟩ : Fin (N + 1)) =
            ⟨τ k ω, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; ring
      · rw [dif_neg hle, sub_zero]
        apply Finset.sum_congr rfl; intro t _
        have hτN1 : τ k ω = N + 1 := by have := hτ_le k ω; omega
        have hσN : (σ k ω).val = N := by dsimp only [σ]; omega
        have h1 : t.val + 1 < τ k ω := by omega
        have h2 : t.val < (σ k ω).val := by omega
        rw [if_pos h1, if_pos h2]
    have hpw_le : ∀ ω : Ω,
        ‖Y (σ k ω) ω‖ ^ 2 - (if hle : τ k ω ≤ N then
          ‖Y ⟨τ k ω, by omega⟩ ω - Y ⟨τ k ω - 1, by omega⟩ ω‖ ^ 2 else 0) ≤
        (2 : ℝ) ^ (k + 1) * η * ‖Y (σ k ω) ω‖ := by
      intro ω
      by_cases hle : τ k ω ≤ N
      · rw [dif_pos hle]
        have hpos := hτ_pos k ω
        have hσ_eq : σ k ω = ⟨τ k ω, by omega⟩ := Fin.ext (by dsimp only [σ]; omega)
        rw [hσ_eq]
        have hprev : ‖Y ⟨τ k ω - 1, by omega⟩ ω‖ ≤ (2 : ℝ) ^ k * η :=
          hτ_before k ω ⟨τ k ω - 1, by omega⟩ (by dsimp; omega)
        have hid := complex_norm_sq_sub_le (Y ⟨τ k ω, by omega⟩ ω) (Y ⟨τ k ω - 1, by omega⟩ ω)
        have hpow_eq : 2 * ((2 : ℝ) ^ k * η) = (2 : ℝ) ^ (k + 1) * η := by rw [pow_succ']; ring
        have hmul : 2 * ‖Y ⟨τ k ω, by omega⟩ ω‖ * ‖Y ⟨τ k ω - 1, by omega⟩ ω‖ ≤
            (2 : ℝ) ^ (k + 1) * η * ‖Y ⟨τ k ω, by omega⟩ ω‖ := by
          rw [← hpow_eq]; nlinarith only [hprev, norm_nonneg (Y ⟨τ k ω, by omega⟩ ω)]
        linarith only [hid, hmul]
      · rw [dif_neg hle, sub_zero]
        have hτN1 : τ k ω = N + 1 := by have := hτ_le k ω; omega
        have hbd : ‖Y (σ k ω) ω‖ ≤ (2 : ℝ) ^ k * η :=
          hτ_before k ω (σ k ω) (by dsimp only [σ]; omega)
        have hpow2 : (2 : ℝ) ^ k * η ≤ (2 : ℝ) ^ (k + 1) * η := by
          rw [pow_succ']; nlinarith only [pow_pos (by norm_num : (0 : ℝ) < 2) k, hη0]
        nlinarith only [hbd, hpow2, norm_nonneg (Y (σ k ω) ω)]
    have hopt_all := martingale_submartingale_opt_stop hp_nn hM (σ := σ k) (E := fun _ => True)
      (fun t ω₁ ω₂ heq => by
        simp only [and_true]
        exact hσ_stop k t ω₁ ω₂ heq)
    simp only [↓reduceIte] at hopt_all
    calc ∑ ω : Ω, p ω * ∑ t : Fin N,
            (if t.val + 1 < τ k ω then ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0)
        = (∑ ω : Ω, p ω * ‖Y (σ k ω) ω‖ ^ 2) -
          (∑ ω : Ω, p ω * if hle : τ k ω ≤ N then
            ‖Y ⟨τ k ω, by omega⟩ ω - Y ⟨τ k ω - 1, by omega⟩ ω‖ ^ 2 else 0) := by
          rw [← horth, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro ω _; rw [hpw ω]; ring
      _ = ∑ ω : Ω, p ω * (‖Y (σ k ω) ω‖ ^ 2 -
            if hle : τ k ω ≤ N then ‖Y ⟨τ k ω, by omega⟩ ω - Y ⟨τ k ω - 1, by omega⟩ ω‖ ^ 2 else 0) := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ω _; ring
      _ ≤ ∑ ω : Ω, p ω * ((2 : ℝ) ^ (k + 1) * η * ‖Y (σ k ω) ω‖) :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpw_le ω) (hp_nn ω))
      _ = (2 : ℝ) ^ (k + 1) * η * ∑ ω : Ω, p ω * ‖Y (σ k ω) ω‖ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
      _ ≤ (2 : ℝ) ^ (k + 1) * η * η :=
          mul_le_mul_of_nonneg_left (le_trans hopt_all hYN) (by positivity)
      _ = (2 : ℝ) ^ (k + 1) * η ^ 2 := by ring
  -- Eq (3): Doob's weak maximal inequality P(τ_j ≤ N) ≤ 2^(-j)
  have hdoob : ∀ j,
      (∑ ω : Ω, if τ j ω ≤ N then p ω else 0) ≤ ((2 : ℝ) ^ j)⁻¹ ∧
      (∑ ω : Ω, if τ j ω ≤ N then p ω * ‖Y (σ j ω) ω‖ else 0) ≤ η := by
    intro j
    have hopt := martingale_submartingale_opt_stop hp_nn hM (σ := σ j) (E := fun ω => τ j ω ≤ N)
      (hσE_adapt j)
    have hopt' : (∑ ω : Ω, if τ j ω ≤ N then p ω * ‖Y (σ j ω) ω‖ else 0) ≤
        ∑ ω : Ω, if τ j ω ≤ N then p ω * ‖Y ⟨N, Nat.lt_succ_self N⟩ ω‖ else 0 := by
      convert hopt
    have hle_η : (∑ ω : Ω, if τ j ω ≤ N then p ω * ‖Y (σ j ω) ω‖ else 0) ≤ η := by
      calc ∑ ω : Ω, (if τ j ω ≤ N then p ω * ‖Y (σ j ω) ω‖ else 0)
          ≤ ∑ ω : Ω, (if τ j ω ≤ N then p ω * ‖Y ⟨N, Nat.lt_succ_self N⟩ ω‖ else 0) := hopt'
        _ ≤ ∑ ω : Ω, p ω * ‖Y ⟨N, Nat.lt_succ_self N⟩ ω‖ :=
            Finset.sum_le_sum (fun ω _ => by split_ifs; exact le_refl _; exact mul_nonneg (hp_nn ω) (norm_nonneg _))
        _ ≤ η := hYN
    refine ⟨?_, hle_η⟩
    have hmul_le : (2 : ℝ) ^ j * η * (∑ ω : Ω, if τ j ω ≤ N then p ω else 0) ≤
        ∑ ω : Ω, if τ j ω ≤ N then p ω * ‖Y (σ j ω) ω‖ else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro ω _
      by_cases hle : τ j ω ≤ N
      · rw [if_pos hle, if_pos hle]
        have hgt : (2 : ℝ) ^ j * η < ‖Y (σ j ω) ω‖ := by
          have hspec : hitProp j ω (τ j ω) := Nat.find_spec (hit_ex j ω)
          rcases hspec with ⟨_, hgt⟩ | hEq
          · have hσ_eq : σ j ω = ⟨τ j ω, by omega⟩ := Fin.ext (by dsimp only [σ]; omega)
            rw [hσ_eq]; exact hgt
          · omega
        nlinarith only [hgt, hp_nn ω]
      · rw [if_neg hle, if_neg hle, mul_zero]
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [← one_div, le_div_iff₀' h2j_pos]
    have h1 : (2 : ℝ) ^ j * (∑ ω : Ω, if τ j ω ≤ N then p ω else 0) * η ≤ 1 * η := by
      linarith only [hmul_le, hle_η]
    exact le_of_mul_le_mul_right h1 hη0
  -- Eq (1): Pointwise dyadic decomposition of √(∑ ‖D_t‖^2)
  have hdecomp : ∀ ω : Ω,
      Real.sqrt (∑ t : Fin N, ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2) ≤
      Real.sqrt (∑ t : Fin N, if t.val + 1 < τ 0 ω then ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) +
      (∑ k : Fin L, if τ k.val ω ≤ N then
        Real.sqrt (∑ t : Fin N, if t.val + 1 < τ (k.val + 1) ω then
          ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) else 0) +
      (∑ k : Fin L, if hle : τ k.val ω ≤ N then
        ‖Y ⟨τ k.val ω, by omega⟩ ω - Y ⟨τ k.val ω - 1, by omega⟩ ω‖ else 0) := by
    intro ω
    let g_good : Fin (L + 1) → ℝ := fun k =>
      if k.val = 0 then
        ∑ t : Fin N, if t.val + 1 < τ 0 ω then ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0
      else if τ (k.val - 1) ω ≤ N then
        ∑ t : Fin N, if t.val + 1 < τ k.val ω then ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0
      else 0
    let g_jump : Fin L → ℝ := fun k =>
      if hle : τ k.val ω ≤ N then
        ‖Y ⟨τ k.val ω, by omega⟩ ω - Y ⟨τ k.val ω - 1, by omega⟩ ω‖ ^ 2 else 0
    have hsum_le : (∑ t : Fin N, ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2) ≤
        (∑ k : Fin (L + 1), g_good k) + ∑ k : Fin L, g_jump k := by
      have hex_t : ∀ t : Fin N, ∃ k : ℕ, t.val + 1 ≤ τ k ω :=
        fun t => ⟨L, by rw [hτ_L ω]; omega⟩
      let kOf (t : Fin N) : ℕ := Nat.find (hex_t t)
      have hkOf_le : ∀ t : Fin N, kOf t ≤ L :=
        fun t => Nat.find_min' (hex_t t) (by rw [hτ_L ω]; omega)
      have hkOf_ge : ∀ t : Fin N, t.val + 1 ≤ τ (kOf t) ω :=
        fun t => Nat.find_spec (hex_t t)
      have hsplit_t : ∀ t : Fin N,
          ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 ≤
          (∑ k : Fin (L + 1), if k.val = kOf t ∧ t.val + 1 < τ k.val ω then
            ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) +
          (∑ k : Fin L, if k.val = kOf t ∧ τ k.val ω = t.val + 1 then
            ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) := by
        intro t
        have h1 := hkOf_le t; have h2 := hkOf_ge t
        by_cases heq : τ (kOf t) ω = t.val + 1
        · have hltL : kOf t < L := by
            by_contra hge; have : kOf t = L := by omega
            rw [this, hτ_L ω] at heq; omega
          have hright : ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 ≤
              ∑ k : Fin L, if k.val = kOf t ∧ τ k.val ω = t.val + 1 then
                ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0 := by
            have hmem := Finset.single_le_sum (s := Finset.univ)
              (f := fun k : Fin L => if k.val = kOf t ∧ τ k.val ω = t.val + 1 then
                ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0)
              (fun k _ => by dsimp only; split_ifs <;> positivity) (Finset.mem_univ (⟨kOf t, hltL⟩ : Fin L))
            simpa [heq] using hmem
          have hnn : 0 ≤ ∑ k : Fin (L + 1), if k.val = kOf t ∧ t.val + 1 < τ k.val ω then
              ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0 :=
            Finset.sum_nonneg (fun k _ => by split_ifs <;> positivity)
          linarith only [hright, hnn]
        · have hleft : ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 ≤
              ∑ k : Fin (L + 1), if k.val = kOf t ∧ t.val + 1 < τ k.val ω then
                ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0 := by
            have hmem := Finset.single_le_sum (s := Finset.univ)
              (f := fun k : Fin (L + 1) => if k.val = kOf t ∧ t.val + 1 < τ k.val ω then
                ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0)
              (fun k _ => by dsimp only; split_ifs <;> positivity) (Finset.mem_univ (⟨kOf t, by omega⟩ : Fin (L + 1)))
            simpa [show t.val + 1 < τ (kOf t) ω by omega] using hmem
          have hnn : 0 ≤ ∑ k : Fin L, if k.val = kOf t ∧ τ k.val ω = t.val + 1 then
              ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0 :=
            Finset.sum_nonneg (fun k _ => by split_ifs <;> positivity)
          linarith only [hleft, hnn]
      calc ∑ t : Fin N, ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2
          ≤ ∑ t : Fin N,
              ((∑ k : Fin (L + 1), if k.val = kOf t ∧ t.val + 1 < τ k.val ω then
                ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) +
               (∑ k : Fin L, if k.val = kOf t ∧ τ k.val ω = t.val + 1 then
                ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0)) :=
            Finset.sum_le_sum (fun t _ => hsplit_t t)
        _ = (∑ k : Fin (L + 1), ∑ t : Fin N, if k.val = kOf t ∧ t.val + 1 < τ k.val ω then
              ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) +
            (∑ k : Fin L, ∑ t : Fin N, if k.val = kOf t ∧ τ k.val ω = t.val + 1 then
              ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · exact Finset.sum_comm
            · exact Finset.sum_comm
        _ ≤ (∑ k : Fin (L + 1), g_good k) + ∑ k : Fin L, g_jump k := by
            apply add_le_add
            · apply Finset.sum_le_sum; intro k _
              dsimp only [g_good]
              by_cases hk0 : k.val = 0
              · rw [if_pos hk0]
                apply Finset.sum_le_sum; intro t _
                split_ifs with c1 c2
                · exact le_refl _
                · exact absurd (by have h1 := c1.2; rwa [hk0] at h1) c2
                · positivity
                · exact le_refl _
              · rw [if_neg hk0]
                by_cases hprev : τ (k.val - 1) ω ≤ N
                · rw [if_pos hprev]
                  apply Finset.sum_le_sum; intro t _
                  split_ifs with c1 c2
                  · exact le_refl _
                  · exact absurd c1.2 c2
                  · positivity
                  · exact le_refl _
                · rw [if_neg hprev]
                  apply Finset.sum_nonpos; intro t _
                  by_cases hc : k.val = kOf t ∧ t.val + 1 < τ k.val ω
                  · exfalso
                    have hlt_k : k.val - 1 < kOf t := by omega
                    have hmin : ¬ t.val + 1 ≤ τ (k.val - 1) ω := Nat.find_min (hex_t t) hlt_k
                    omega
                  · rw [if_neg hc]
            · apply Finset.sum_le_sum; intro k _
              dsimp only [g_jump]
              by_cases hle : τ k.val ω ≤ N
              · rw [dif_pos hle]
                have hpos := hτ_pos k.val ω
                rw [Finset.sum_eq_single (⟨τ k.val ω - 1, by omega⟩ : Fin N)]
                · by_cases hc : k.val = kOf ⟨τ k.val ω - 1, by omega⟩ ∧ τ k.val ω = (⟨τ k.val ω - 1, by omega⟩ : Fin N).val + 1
                  · rw [if_pos hc]
                    have hidx : (⟨(⟨τ k.val ω - 1, by omega⟩ : Fin N).val + 1, by dsimp; omega⟩ : Fin (N + 1)) =
                        ⟨τ k.val ω, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hidx]
                  · rw [if_neg hc]; positivity
                · intro t _ hne
                  have hne' : t.val ≠ τ k.val ω - 1 := fun hv => hne (Fin.ext hv)
                  rw [if_neg (by intro hc; omega)]
                · intro h'; exact absurd (Finset.mem_univ _) h'
              · rw [dif_neg hle]
                apply Finset.sum_nonpos; intro t _
                rw [if_neg (by intro hc; omega)]
    have hg_nn : ∀ k, 0 ≤ g_good k := fun k => by
      dsimp only [g_good]; split_ifs <;> first | exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity) | exact le_refl 0
    have hj_nn : ∀ k, 0 ≤ g_jump k := fun k => by
      dsimp only [g_jump]; split_ifs <;> positivity
    calc Real.sqrt (∑ t : Fin N, ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2)
        ≤ Real.sqrt ((∑ k : Fin (L + 1), g_good k) + ∑ k : Fin L, g_jump k) := Real.sqrt_le_sqrt hsum_le
      _ ≤ Real.sqrt (∑ k : Fin (L + 1), g_good k) + Real.sqrt (∑ k : Fin L, g_jump k) :=
          sqrt_add_le (Finset.sum_nonneg (fun k _ => hg_nn k)) (Finset.sum_nonneg (fun k _ => hj_nn k))
      _ ≤ (∑ k : Fin (L + 1), Real.sqrt (g_good k)) + ∑ k : Fin L, Real.sqrt (g_jump k) :=
          add_le_add (sqrt_finset_sum_le _ _ (fun k _ => hg_nn k))
            (sqrt_finset_sum_le _ _ (fun k _ => hj_nn k))
      _ = Real.sqrt (∑ t : Fin N, if t.val + 1 < τ 0 ω then ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) +
          (∑ k : Fin L, if τ k.val ω ≤ N then
            Real.sqrt (∑ t : Fin N, if t.val + 1 < τ (k.val + 1) ω then
              ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) else 0) +
          (∑ k : Fin L, if hle : τ k.val ω ≤ N then
            ‖Y ⟨τ k.val ω, by omega⟩ ω - Y ⟨τ k.val ω - 1, by omega⟩ ω‖ else 0) := by
          rw [Fin.sum_univ_succ]
          congr 1
          · congr 1
            apply Finset.sum_congr rfl; intro k _
            dsimp only [g_good]
            have hne : k.succ.val ≠ 0 := by simp
            rw [if_neg hne]
            have hsub : k.succ.val - 1 = k.val := by simp
            have hsucc : k.succ.val = k.val + 1 := rfl
            rw [hsub, hsucc]
            by_cases hle : τ k.val ω ≤ N <;> simp [hle]
          · apply Finset.sum_congr rfl; intro k _
            dsimp only [g_jump]
            by_cases hle : τ k.val ω ≤ N
            · rw [dif_pos hle, dif_pos hle, Real.sqrt_sq (norm_nonneg _)]
            · rw [dif_neg hle, dif_neg hle, Real.sqrt_zero]
  -- Bound each of the three expected parts!
  have hpart0 : ∑ ω : Ω, p ω * Real.sqrt (∑ t : Fin N,
      if t.val + 1 < τ 0 ω then ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) ≤
      Real.sqrt 2 * η := by
    have hcs := finset_sq_sum_le_weighted Finset.univ p
      (fun ω => Real.sqrt (∑ t : Fin N, if t.val + 1 < τ 0 ω then
        ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0))
      (fun ω _ => hp_nn ω) hp_sum
    have hsq_eq : ∑ ω : Ω, p ω * (Real.sqrt (∑ t : Fin N, if t.val + 1 < τ 0 ω then
        ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0)) ^ 2 =
        ∑ ω : Ω, p ω * ∑ t : Fin N, if t.val + 1 < τ 0 ω then
          ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl; intro ω _
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))]
    rw [hsq_eq] at hcs
    have hL2 := hL2_bound 0
    have hle_2η : (∑ ω : Ω, p ω * Real.sqrt (∑ t : Fin N, if t.val + 1 < τ 0 ω then
        ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0)) ^ 2 ≤ (Real.sqrt 2 * η) ^ 2 := by
      have h1 : (2 : ℝ) ^ (0 + 1) * η ^ 2 = (Real.sqrt 2 * η) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      linarith only [hcs, hL2, h1]
    have hlhs_nn : 0 ≤ ∑ ω : Ω, p ω * Real.sqrt (∑ t : Fin N, if t.val + 1 < τ 0 ω then
        ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) :=
      Finset.sum_nonneg (fun ω _ => mul_nonneg (hp_nn ω) (Real.sqrt_nonneg _))
    have hrhs_nn : 0 ≤ Real.sqrt 2 * η := by positivity
    nlinarith only [hle_2η, hlhs_nn, hrhs_nn]
  have hpart1 : ∀ k : Fin L,
      ∑ ω : Ω, p ω * (if τ k.val ω ≤ N then Real.sqrt (∑ t : Fin N,
        if t.val + 1 < τ (k.val + 1) ω then
          ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) else 0) ≤ 2 * η := by
    intro k
    let S_sum : Ω → ℝ := fun ω => ∑ t : Fin N,
      if t.val + 1 < τ (k.val + 1) ω then ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0
    have hcs : (∑ ω : Ω, p ω * (if τ k.val ω ≤ N then Real.sqrt (S_sum ω) else 0)) ^ 2 ≤
        (∑ ω : Ω, if τ k.val ω ≤ N then p ω else 0) * (∑ ω : Ω, p ω * S_sum ω) := by
      let u : Ω → ℝ := fun ω => if τ k.val ω ≤ N then Real.sqrt (p ω) else 0
      let v : Ω → ℝ := fun ω => Real.sqrt (p ω) * Real.sqrt (S_sum ω)
      have hrew : ∑ ω : Ω, p ω * (if τ k.val ω ≤ N then Real.sqrt (S_sum ω) else 0) =
          ∑ ω : Ω, u ω * v ω := by
        apply Finset.sum_congr rfl; intro ω _
        dsimp only [u, v]
        by_cases hle : τ k.val ω ≤ N
        · rw [if_pos hle, if_pos hle, ← mul_assoc, Real.mul_self_sqrt (hp_nn ω)]
        · rw [if_neg hle, if_neg hle, mul_zero, zero_mul]
      rw [hrew]
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      have hu2 : ∑ ω : Ω, u ω ^ 2 = ∑ ω : Ω, if τ k.val ω ≤ N then p ω else 0 := by
        apply Finset.sum_congr rfl; intro ω _; dsimp only [u]
        by_cases hle : τ k.val ω ≤ N
        · rw [if_pos hle, if_pos hle, Real.sq_sqrt (hp_nn ω)]
        · simp [hle]
      have hv2 : ∑ ω : Ω, v ω ^ 2 = ∑ ω : Ω, p ω * S_sum ω := by
        apply Finset.sum_congr rfl; intro ω _; dsimp only [v]
        rw [mul_pow, Real.sq_sqrt (hp_nn ω),
            Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))]
      rw [hu2, hv2] at hsq
      exact hsq
    have hd := (hdoob k.val).1
    have hL2 := hL2_bound (k.val + 1)
    have hprod_le : (∑ ω : Ω, if τ k.val ω ≤ N then p ω else 0) * (∑ ω : Ω, p ω * S_sum ω) ≤
        ((2 : ℝ) ^ k.val)⁻¹ * ((2 : ℝ) ^ (k.val + 1 + 1) * η ^ 2) :=
      mul_le_mul hd hL2 (Finset.sum_nonneg (fun ω _ => mul_nonneg (hp_nn ω)
        (Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))) (by positivity)
    have hrhs_eq : ((2 : ℝ) ^ k.val)⁻¹ * ((2 : ℝ) ^ (k.val + 1 + 1) * η ^ 2) = (2 * η) ^ 2 := by
      have h2ne : (2 : ℝ) ^ k.val ≠ 0 := by positivity
      have hpow : (2 : ℝ) ^ (k.val + 1 + 1) = 4 * (2 : ℝ) ^ k.val := by
        rw [pow_succ, pow_succ]; ring
      rw [hpow]; field_simp; ring
    have hlhs_nn : 0 ≤ ∑ ω : Ω, p ω * (if τ k.val ω ≤ N then Real.sqrt (S_sum ω) else 0) :=
      Finset.sum_nonneg (fun ω _ => mul_nonneg (hp_nn ω) (by split_ifs; exact Real.sqrt_nonneg _; exact le_refl 0))
    nlinarith only [hcs, hprod_le, hrhs_eq, hlhs_nn, hη0]
  have hpart2 : ∀ k : Fin L,
      ∑ ω : Ω, p ω * (if hle : τ k.val ω ≤ N then
        ‖Y ⟨τ k.val ω, by omega⟩ ω - Y ⟨τ k.val ω - 1, by omega⟩ ω‖ else 0) ≤ 2 * η := by
    intro k
    have hpw : ∀ ω : Ω,
        p ω * (if hle : τ k.val ω ≤ N then
          ‖Y ⟨τ k.val ω, by omega⟩ ω - Y ⟨τ k.val ω - 1, by omega⟩ ω‖ else 0) ≤
        (if τ k.val ω ≤ N then p ω * ‖Y (σ k.val ω) ω‖ else 0) +
        ((2 : ℝ) ^ k.val * η) * (if τ k.val ω ≤ N then p ω else 0) := by
      intro ω
      by_cases hle : τ k.val ω ≤ N
      · rw [dif_pos hle, if_pos hle, if_pos hle]
        have hpos := hτ_pos k.val ω
        have hσ_eq : σ k.val ω = ⟨τ k.val ω, by omega⟩ := Fin.ext (by dsimp only [σ]; omega)
        rw [hσ_eq]
        have htri : ‖Y ⟨τ k.val ω, by omega⟩ ω - Y ⟨τ k.val ω - 1, by omega⟩ ω‖ ≤
            ‖Y ⟨τ k.val ω, by omega⟩ ω‖ + ‖Y ⟨τ k.val ω - 1, by omega⟩ ω‖ := norm_sub_le _ _
        have hprev : ‖Y ⟨τ k.val ω - 1, by omega⟩ ω‖ ≤ (2 : ℝ) ^ k.val * η :=
          hτ_before k.val ω ⟨τ k.val ω - 1, by omega⟩ (by dsimp; omega)
        nlinarith only [htri, hprev, hp_nn ω]
      · rw [dif_neg hle, if_neg hle, if_neg hle, mul_zero, mul_zero, add_zero]
    have hd := hdoob k.val
    calc ∑ ω : Ω, p ω * (if hle : τ k.val ω ≤ N then
            ‖Y ⟨τ k.val ω, by omega⟩ ω - Y ⟨τ k.val ω - 1, by omega⟩ ω‖ else 0)
        ≤ (∑ ω : Ω, if τ k.val ω ≤ N then p ω * ‖Y (σ k.val ω) ω‖ else 0) +
          ((2 : ℝ) ^ k.val * η) * (∑ ω : Ω, if τ k.val ω ≤ N then p ω else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun ω _ => hpw ω)
      _ ≤ η + ((2 : ℝ) ^ k.val * η) * ((2 : ℝ) ^ k.val)⁻¹ :=
          add_le_add hd.2 (mul_le_mul_of_nonneg_left hd.1 (by positivity))
      _ = 2 * η := by
          have h2ne : (2 : ℝ) ^ k.val ≠ 0 := by positivity
          field_simp; ring
  -- Combine all parts!
  have htotal : ∑ ω : Ω, p ω * Real.sqrt (∑ t : Fin N,
      ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2) ≤
      (4 * (L : ℝ) + Real.sqrt 2) * η := by
    calc ∑ ω : Ω, p ω * Real.sqrt (∑ t : Fin N,
            ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2)
        ≤ ∑ ω : Ω, p ω * (
            Real.sqrt (∑ t : Fin N, if t.val + 1 < τ 0 ω then ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) +
            (∑ k : Fin L, if τ k.val ω ≤ N then
              Real.sqrt (∑ t : Fin N, if t.val + 1 < τ (k.val + 1) ω then
                ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) else 0) +
            (∑ k : Fin L, if hle : τ k.val ω ≤ N then
              ‖Y ⟨τ k.val ω, by omega⟩ ω - Y ⟨τ k.val ω - 1, by omega⟩ ω‖ else 0)) :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hdecomp ω) (hp_nn ω))
      _ = (∑ ω : Ω, p ω * Real.sqrt (∑ t : Fin N, if t.val + 1 < τ 0 ω then ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0)) +
          (∑ k : Fin L, ∑ ω : Ω, p ω * (if τ k.val ω ≤ N then
            Real.sqrt (∑ t : Fin N, if t.val + 1 < τ (k.val + 1) ω then
              ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2 else 0) else 0)) +
          (∑ k : Fin L, ∑ ω : Ω, p ω * (if hle : τ k.val ω ≤ N then
            ‖Y ⟨τ k.val ω, by omega⟩ ω - Y ⟨τ k.val ω - 1, by omega⟩ ω‖ else 0)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · congr 1; exact Finset.sum_comm
          · exact Finset.sum_comm
      _ ≤ Real.sqrt 2 * η + (∑ _k : Fin L, (2 * η)) + (∑ _k : Fin L, (2 * η)) :=
          add_le_add (add_le_add hpart0 (Finset.sum_le_sum (fun k _ => hpart1 k)))
            (Finset.sum_le_sum (fun k _ => hpart2 k))
      _ = (4 * (L : ℝ) + Real.sqrt 2) * η := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hL_le : (L : ℝ) ≤ Real.logb 2 (M / η) + 2 := by
    have hlt := Nat.ceil_lt_add_one hlogb_nn
    dsimp only [L]; push_cast; linarith only [hlt]
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hcoeff : 4 * (L : ℝ) + Real.sqrt 2 ≤ 4 * (Real.logb 2 (M / η) + 3) := by
    linarith only [hL_le, hsqrt2]
  have hfinal := mul_le_mul_of_nonneg_right hcoeff hη0.le
  linarith only [htotal, hfinal]

-- Trajectory Filtration for Episodic Layered MDPs

abbrev TrajView (H : ℕ) (S A : Type*) := Fin H → Option (S × Option A)

def trajProj {H : ℕ} {S A : Type*} (t : Fin (2 * H + 1)) (τ : Traj H S A) : TrajView H S A :=
  fun j =>
    if 2 * j.val + 2 ≤ t.val then some ((τ j).1, some (τ j).2)
    else if 2 * j.val + 1 ≤ t.val then some ((τ j).1, none)
    else none

def trajFiltration (H : ℕ) (S A : Type*) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] :
    FinFiltration (Traj H S A) (2 * H) where
  V := TrajView H S A
  proj := trajProj
  refines t ht τ₁ τ₂ heq := by
    funext j
    have hj := congrFun heq j
    unfold trajProj at hj ⊢; dsimp only at hj ⊢
    by_cases h1 : 2 * j.val + 2 ≤ t
    · rw [if_pos h1, if_pos h1]
      rw [if_pos (by omega), if_pos (by omega)] at hj
      exact hj
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : 2 * j.val + 1 ≤ t
      · rw [if_pos h2, if_pos h2]
        by_cases h3 : 2 * j.val + 2 ≤ t + 1
        · rw [if_pos h3, if_pos h3] at hj
          have hp := Prod.mk.inj (Option.some.inj hj)
          rw [hp.1]
        · rw [if_neg h3, if_neg h3, if_pos (by omega), if_pos (by omega)] at hj
          exact hj
      · rw [if_neg h2, if_neg h2]

lemma trajProj_eq_state {H : ℕ} {S A : Type*} {t : Fin (2 * H + 1)} {τ₁ τ₂ : Traj H S A}
    (heq : trajProj t τ₁ = trajProj t τ₂) {j : Fin H} (hj : 2 * j.val + 1 ≤ t.val) :
    (τ₁ j).1 = (τ₂ j).1 := by
  have h := congrFun heq j
  unfold trajProj at h
  by_cases h2 : 2 * j.val + 2 ≤ t.val
  · rw [if_pos h2, if_pos h2] at h; exact (Prod.mk.inj (Option.some.inj h)).1
  · rw [if_neg h2, if_neg h2, if_pos hj, if_pos hj] at h; exact (Prod.mk.inj (Option.some.inj h)).1

lemma trajProj_eq_sa {H : ℕ} {S A : Type*} {t : Fin (2 * H + 1)} {τ₁ τ₂ : Traj H S A}
    (heq : trajProj t τ₁ = trajProj t τ₂) {j : Fin H} (hj : 2 * j.val + 2 ≤ t.val) :
    τ₁ j = τ₂ j := by
  have h := congrFun heq j
  unfold trajProj at h
  rw [if_pos hj, if_pos hj] at h
  have hp := Prod.mk.inj (Option.some.inj h)
  exact Prod.ext hp.1 (Option.some.inj hp.2)

-- Fiber indicator depends ONLY on prefix/hist, enabling expect_step_action / expect_step_trans!
lemma trajProj_odd_eq_of_hist {H : ℕ} {S A : Type*} {h : Fin H} {τ₁ τ₂ : Traj H S A}
    (heq : trajHist τ₁ h = trajHist τ₂ h) :
    trajProj ⟨2 * h.val + 1, by omega⟩ τ₁ = trajProj ⟨2 * h.val + 1, by omega⟩ τ₂ := by
  funext j; unfold trajProj; dsimp only
  by_cases hlt : j.val < h.val
  · rw [if_pos (by omega), if_pos (by omega)]
    have hp := congrFun (Prod.mk.inj heq).1 ⟨j.val, hlt⟩
    dsimp only [trajPrefix] at hp
    have hfin : (⟨j.val, lt_of_lt_of_le hlt (le_of_lt h.isLt)⟩ : Fin H) = j := Fin.ext rfl
    rw [hfin] at hp; rw [hp]
  · have h1 : ¬ (2 * j.val + 2 ≤ 2 * h.val + 1) := by omega
    rw [if_neg h1, if_neg h1]
    by_cases he : j.val = h.val
    · have h2 : 2 * j.val + 1 ≤ 2 * h.val + 1 := by omega
      rw [if_pos h2, if_pos h2]
      have hj : j = h := Fin.ext he
      rw [hj, (Prod.mk.inj heq).2]
    · have h2 : ¬ (2 * j.val + 1 ≤ 2 * h.val + 1) := by omega
      rw [if_neg h2, if_neg h2]

lemma trajProj_even_eq_of_prefix {H : ℕ} {S A : Type*} {k : ℕ} (hk : k ≤ H) {τ₁ τ₂ : Traj H S A}
    (heq : trajPrefix k hk τ₁ = trajPrefix k hk τ₂) :
    trajProj ⟨2 * k, by omega⟩ τ₁ = trajProj ⟨2 * k, by omega⟩ τ₂ := by
  funext j; unfold trajProj; dsimp only
  by_cases hlt : j.val < k
  · have h1 : 2 * j.val + 2 ≤ 2 * k := by omega
    rw [if_pos h1, if_pos h1]
    have hp := congrFun heq ⟨j.val, hlt⟩
    dsimp only [trajPrefix] at hp
    have hfin : (⟨j.val, lt_of_lt_of_le hlt hk⟩ : Fin H) = j := Fin.ext rfl
    rw [hfin] at hp; rw [hp]
  · have h1 : ¬ (2 * j.val + 2 ≤ 2 * k) := by omega
    have h2 : ¬ (2 * j.val + 1 ≤ 2 * k) := by omega
    rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

-- General Markov martingale verification on trajFiltration
lemma traj_martingale_of_steps {H : ℕ} {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (P : TransKernel H S A) (μ : MarkovPolicy H S A)
    (Y : Fin (2 * H + 1) → Traj H S A → ℂ)
    (hadapt : ∀ t, IsAdapted (trajFiltration H S A) t (Y t))
    (hstep0 : ∀ (hH : 0 < H) (τ : Traj H S A),
      (τ ⟨0, hH⟩).1 = s₀ → Y ⟨1, by omega⟩ τ = Y ⟨0, by omega⟩ τ)
    (hstep_act : ∀ (h : Fin H),
      ∃ f : Hist S A h.val → A → ℂ,
        (∀ τ, Y ⟨2 * h.val + 2, by omega⟩ τ - Y ⟨2 * h.val + 1, by omega⟩ τ = f (trajHist τ h) (τ h).2) ∧
        (∀ hist, ∑ a : A, (μ.prob h hist.2 a : ℂ) * f hist a = 0))
    (hstep_trans : ∀ (h : Fin H) (hh : h.val + 1 < H),
      ∃ (g : (Fin (h.val + 1) → S × A) → ℂ) (v : S → ℂ) (q : (Fin (h.val + 1) → S × A) → ℂ),
        (∀ τ, Y ⟨2 * h.val + 3, by omega⟩ τ - Y ⟨2 * h.val + 2, by omega⟩ τ =
          g (trajPrefix (h.val + 1) (le_of_lt hh) τ) * v (τ ⟨h.val + 1, hh⟩).1 -
          q (trajPrefix (h.val + 1) (le_of_lt hh) τ)) ∧
        (∀ p : Fin (h.val + 1) → S × A,
          g p * (∑ s' : S, (P.P h (p (Fin.last h.val)).1 (p (Fin.last h.val)).2 s' : ℂ) * v s') = q p)) :
    IsMartingale (trajProb s₀ P μ.toHist) (trajFiltration H S A) Y := by
  refine ⟨hadapt, ?_⟩
  intro t ht v
  dsimp only [trajFiltration]
  by_cases h0 : t = 0
  · subst h0
    have hH : 0 < H := by omega
    apply Finset.sum_eq_zero; intro τ _
    by_cases hv : trajProj ⟨0, by omega⟩ τ = v
    · rw [if_pos hv]
      by_cases hs0 : (τ ⟨0, hH⟩).1 = s₀
      · rw [hstep0 hH τ hs0, sub_self, mul_zero]
      · have hz : trajProb s₀ P μ.toHist τ = 0 := by
          rw [trajProb_eq_prod]; simp [hH, hs0]
        rw [hz]; simp
    · rw [if_neg hv]
  · by_cases hodd : t % 2 = 1
    · let h : Fin H := ⟨t / 2, by omega⟩
      have ht_eq : t = 2 * h.val + 1 := by dsimp only [h]; omega
      rcases hstep_act h with ⟨f, hf_eq, hf_sum⟩
      let ind : Hist S A h.val → ℂ := fun hist =>
        if ∃ τ₀ : Traj H S A, trajHist τ₀ h = hist ∧ trajProj ⟨2 * h.val + 1, by omega⟩ τ₀ = v
        then 1 else 0
      have hind_eq : ∀ τ : Traj H S A,
          (if trajProj ⟨t, by omega⟩ τ = v then (1 : ℂ) else 0) = ind (trajHist τ h) := by
        intro τ
        have hfin : (⟨t, by omega⟩ : Fin (2 * H + 1)) = ⟨2 * h.val + 1, by omega⟩ := Fin.ext ht_eq
        rw [hfin]; dsimp only [ind]
        by_cases hv : trajProj ⟨2 * h.val + 1, by omega⟩ τ = v
        · rw [if_pos hv, if_pos ⟨τ, rfl, hv⟩]
        · rw [if_neg hv, if_neg]
          rintro ⟨τ₀, hhist, hv₀⟩
          exact hv ((trajProj_odd_eq_of_hist hhist.symm).trans hv₀)
      have hrew : ∑ τ : Traj H S A, (if trajProj ⟨t, by omega⟩ τ = v then
          (trajProb s₀ P μ.toHist τ : ℂ) * (Y ⟨t + 1, by omega⟩ τ - Y ⟨t, by omega⟩ τ) else 0) =
          ∑ τ : Traj H S A, (trajProb s₀ P μ.toHist τ : ℂ) *
            (ind (trajHist τ h) * f (trajHist τ h) (τ h).2) := by
        apply Finset.sum_congr rfl; intro τ _
        have hfin1 : (⟨t, by omega⟩ : Fin (2 * H + 1)) = ⟨2 * h.val + 1, by omega⟩ := Fin.ext ht_eq
        have hfin2 : (⟨t + 1, by omega⟩ : Fin (2 * H + 1)) = ⟨2 * h.val + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hif := hind_eq τ
        by_cases hv : trajProj ⟨t, by omega⟩ τ = v
        · rw [if_pos hv] at hif ⊢
          rw [← hif, one_mul, hfin1, hfin2, hf_eq τ]
        · rw [if_neg hv] at hif ⊢
          rw [← hif, zero_mul, mul_zero]
      rw [hrew, expect_step_action_complex s₀ P μ.toHist h (fun hist a => ind hist * f hist a)]
      apply Finset.sum_eq_zero; intro τ _
      have hinner : ∑ a : A, ((μ.toHist.prob h (trajHist τ h) a : ℂ) *
          (ind (trajHist τ h) * f (trajHist τ h) a)) = 0 := by
        have : ∀ a : A, (μ.toHist.prob h (trajHist τ h) a : ℂ) *
            (ind (trajHist τ h) * f (trajHist τ h) a) =
            ind (trajHist τ h) * ((μ.prob h (trajHist τ h).2 a : ℂ) * f (trajHist τ h) a) :=
          fun a => by dsimp only [MarkovPolicy.toHist]; ring
        simp_rw [this, ← Finset.mul_sum, hf_sum, mul_zero]
      rw [hinner, mul_zero]
    · let h : Fin H := ⟨t / 2 - 1, by omega⟩
      have hh : h.val + 1 < H := by dsimp only [h]; omega
      have ht_eq : t = 2 * h.val + 2 := by dsimp only [h]; omega
      rcases hstep_trans h hh with ⟨g, w, q, hdiff_eq, hq_eq⟩
      let ind : (Fin (h.val + 1) → S × A) → ℂ := fun pref =>
        if ∃ τ₀ : Traj H S A, trajPrefix (h.val + 1) (le_of_lt hh) τ₀ = pref ∧
          trajProj ⟨2 * (h.val + 1), by omega⟩ τ₀ = v
        then 1 else 0
      have hind_eq : ∀ τ : Traj H S A,
          (if trajProj ⟨t, by omega⟩ τ = v then (1 : ℂ) else 0) =
            ind (trajPrefix (h.val + 1) (le_of_lt hh) τ) := by
        intro τ
        have hfin : (⟨t, by omega⟩ : Fin (2 * H + 1)) = ⟨2 * (h.val + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin]; dsimp only [ind]
        by_cases hv : trajProj ⟨2 * (h.val + 1), by omega⟩ τ = v
        · rw [if_pos hv, if_pos ⟨τ, rfl, hv⟩]
        · rw [if_neg hv, if_neg]
          rintro ⟨τ₀, hpref, hv₀⟩
          exact hv ((trajProj_even_eq_of_prefix (le_of_lt hh) hpref.symm).trans hv₀)
      have hrew : ∑ τ : Traj H S A, (if trajProj ⟨t, by omega⟩ τ = v then
          (trajProb s₀ P μ.toHist τ : ℂ) * (Y ⟨t + 1, by omega⟩ τ - Y ⟨t, by omega⟩ τ) else 0) =
          (∑ τ : Traj H S A, (trajProb s₀ P μ.toHist τ : ℂ) *
            ((ind (trajPrefix (h.val + 1) (le_of_lt hh) τ) *
              g (trajPrefix (h.val + 1) (le_of_lt hh) τ)) * w (τ ⟨h.val + 1, hh⟩).1)) -
          (∑ τ : Traj H S A, (trajProb s₀ P μ.toHist τ : ℂ) *
            (ind (trajPrefix (h.val + 1) (le_of_lt hh) τ) *
              q (trajPrefix (h.val + 1) (le_of_lt hh) τ))) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro τ _
        have hfin1 : (⟨t, by omega⟩ : Fin (2 * H + 1)) = ⟨2 * h.val + 2, by omega⟩ := Fin.ext ht_eq
        have hfin2 : (⟨t + 1, by omega⟩ : Fin (2 * H + 1)) = ⟨2 * h.val + 3, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hif := hind_eq τ
        by_cases hv : trajProj ⟨t, by omega⟩ τ = v
        · rw [if_pos hv] at hif ⊢
          rw [← hif, one_mul, one_mul, hfin1, hfin2, hdiff_eq τ]; ring
        · rw [if_neg hv] at hif ⊢
          rw [← hif]; ring
      rw [hrew, expect_step_trans_complex s₀ P μ.toHist h hh (fun pref => ind pref * g pref) w]
      rw [sub_eq_zero]
      apply Finset.sum_congr rfl; intro τ _
      congr 1
      have hlast : (trajPrefix (h.val + 1) (le_of_lt hh) τ (Fin.last h.val)) = τ h := by
        dsimp only [trajPrefix]; exact congrArg τ (Fin.ext (by simp))
      have hqτ := hq_eq (trajPrefix (h.val + 1) (le_of_lt hh) τ)
      rw [hlast] at hqτ
      rw [mul_assoc, hqτ]

-- Section 4.4: Lemma 4.3 (Exact-Reward Transfer Bound — Fast 1/n Rate)

lemma valAt_abs_le {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (g : Fin H → S → A → ℝ) (μ : MarkovPolicy H S A)
    (hg : ∀ h s a, |g h s a| ≤ 1) :
    ∀ (k : ℕ) (s : S), |valAt P g μ k s| ≤ ((H - k : ℕ) : ℝ) := by
  intro k
  induction hm : H - k generalizing k with
  | zero => intro s; rw [valAt_ge_H P g μ (by omega)]; simp
  | succ m ih =>
    intro s
    have hk : k < H := by omega
    rw [valAt_eq P g μ ⟨k, hk⟩ s]
    have hq : ∀ a : A, |qValAt P g μ ⟨k, hk⟩ s a| ≤ ((m + 1 : ℕ) : ℝ) := by
      intro a; unfold qValAt
      split_ifs with hh
      · have ih1 := ih (k + 1) (by omega)
        have hsum : |∑ s' : S, P.P ⟨k, hk⟩ s a s' * valAt P g μ (k + 1) s'| ≤ (m : ℝ) := by
          calc |∑ s' : S, P.P ⟨k, hk⟩ s a s' * valAt P g μ (k + 1) s'|
              ≤ ∑ s' : S, |P.P ⟨k, hk⟩ s a s' * valAt P g μ (k + 1) s'| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ s' : S, P.P ⟨k, hk⟩ s a s' * |valAt P g μ (k + 1) s'| := by
                apply Finset.sum_congr rfl; intro s' _
                rw [abs_mul, abs_of_nonneg (P.nonneg _ _ _ _)]
            _ ≤ ∑ s' : S, P.P ⟨k, hk⟩ s a s' * (m : ℝ) :=
                Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (ih1 s') (P.nonneg _ _ _ _))
            _ = (m : ℝ) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
        calc |g ⟨k, hk⟩ s a + ∑ s' : S, P.P ⟨k, hk⟩ s a s' * valAt P g μ (k + 1) s'|
            ≤ |g ⟨k, hk⟩ s a| + |∑ s' : S, P.P ⟨k, hk⟩ s a s' * valAt P g μ (k + 1) s'| := abs_add_le _ _
          _ ≤ 1 + (m : ℝ) := add_le_add (hg _ _ _) hsum
          _ = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      · rw [add_zero]
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith only [hg ⟨k, hk⟩ s a, h1]
    calc |∑ a : A, μ.prob ⟨k, hk⟩ s a * qValAt P g μ ⟨k, hk⟩ s a|
        ≤ ∑ a : A, |μ.prob ⟨k, hk⟩ s a * qValAt P g μ ⟨k, hk⟩ s a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : A, μ.prob ⟨k, hk⟩ s a * |qValAt P g μ ⟨k, hk⟩ s a| := by
          apply Finset.sum_congr rfl; intro a _
          rw [abs_mul, abs_of_nonneg (μ.nonneg _ _ _)]
      _ ≤ ∑ a : A, μ.prob ⟨k, hk⟩ s a * ((m + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hq a) (μ.nonneg _ _ _))
      _ = ((m + 1 : ℕ) : ℝ) := by rw [← Finset.sum_mul, μ.sum_one, one_mul]

lemma qValAt_abs_le {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (g : Fin H → S → A → ℝ) (μ : MarkovPolicy H S A)
    (hg : ∀ h s a, |g h s a| ≤ 1) (h : Fin H) (s : S) (a : A) :
    |qValAt P g μ h s a| ≤ ((H - h.val : ℕ) : ℝ) := by
  unfold qValAt
  split_ifs with hh
  · have hb := valAt_abs_le P g μ hg (h.val + 1)
    have hsum : |∑ s' : S, P.P h s a s' * valAt P g μ (h.val + 1) s'| ≤ ((H - (h.val + 1) : ℕ) : ℝ) := by
      calc |∑ s' : S, P.P h s a s' * valAt P g μ (h.val + 1) s'|
          ≤ ∑ s' : S, |P.P h s a s' * valAt P g μ (h.val + 1) s'| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s' : S, P.P h s a s' * |valAt P g μ (h.val + 1) s'| := by
            apply Finset.sum_congr rfl; intro s' _
            rw [abs_mul, abs_of_nonneg (P.nonneg _ _ _ _)]
        _ ≤ ∑ s' : S, P.P h s a s' * ((H - (h.val + 1) : ℕ) : ℝ) :=
            Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (hb s') (P.nonneg _ _ _ _))
        _ = ((H - (h.val + 1) : ℕ) : ℝ) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
    have hcast : (1 : ℝ) + ((H - (h.val + 1) : ℕ) : ℝ) = ((H - h.val : ℕ) : ℝ) := by
      have : 1 + (H - (h.val + 1)) = H - h.val := by omega
      exact_mod_cast this
    calc |g h s a + ∑ s' : S, P.P h s a s' * valAt P g μ (h.val + 1) s'|
        ≤ |g h s a| + |∑ s' : S, P.P h s a s' * valAt P g μ (h.val + 1) s'| := abs_add_le _ _
      _ ≤ 1 + ((H - (h.val + 1) : ℕ) : ℝ) := add_le_add (hg h s a) hsum
      _ = ((H - h.val : ℕ) : ℝ) := hcast
  · rw [add_zero]
    have h1 : (1 : ℝ) ≤ ((H - h.val : ℕ) : ℝ) := by
      have : 1 ≤ H - h.val := by omega
      exact_mod_cast this
    linarith only [hg h s a, h1]

theorem lemma4_3_exact_reward_transfer {H : ℕ} (hH : 1 ≤ H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (Pstar : TransKernel H S A) (rstar rM : RewardFn H S A)
    (μ πstar : MarkovPolicy H S A) {C εn : ℝ}
    (hcov : HasCoverage s₀ Pstar μ πstar C) (hε0 : 0 < εn) (hε1 : εn < 1)
    (hdis : (∑ τ : Traj H S A, if totalReward rM τ ≠ totalReward rstar τ
      then trajProb s₀ Pstar μ.toHist τ else 0) ≤ εn) :
    |J s₀ ⟨Pstar, rstar⟩ πstar.toHist - J s₀ ⟨Pstar, rM⟩ πstar.toHist| ≤
      9 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3) := by
  let g : Fin H → S → A → ℝ := fun h s a => rstar.r h s a - rM.r h s a
  have hg_abs : ∀ h s a, |g h s a| ≤ 1 := fun h s a => by
    dsimp only [g]; rw [abs_le]
    constructor <;> linarith only [rstar.nonneg h s a, rstar.le_one h s a, rM.nonneg h s a, rM.le_one h s a]
  let V := valAt Pstar g μ
  let Q := qValAt Pstar g μ
  let f : Traj H S A → ℝ := fun τ => ∑ h : Fin H, g h (τ h).1 (τ h).2
  have hf_eq : ∀ τ, f τ = totalReward rstar τ - totalReward rM τ := fun τ => by
    dsimp only [f, g, totalReward]; rw [Finset.sum_sub_distrib]
  have hEf : ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * f τ = V 0 s₀ := by
    have hpdl := pdl_shared_trans hH s₀ Pstar g μ μ.toHist
    have h0 : ∑ h : Fin H, ∑ s : S, ∑ a : A,
        occSA s₀ Pstar μ.toHist h s a * (Q h s a - V h.val s) = 0 := by
      apply Finset.sum_eq_zero; intro h _
      apply Finset.sum_eq_zero; intro s _
      simp_rw [occSA_markov_eq, mul_assoc, ← Finset.mul_sum]
      have hsub : ∑ a : A, μ.prob h s a * (Q h s a - V h.val s) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_one, one_mul]
        rw [← valAt_eq Pstar g μ h s, sub_self]
      rw [hsub, mul_zero]
    rw [h0] at hpdl; dsimp only [f, V]; linarith only [hpdl]
  have hEf_abs : ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * |f τ| ≤ (H : ℝ) * εn := by
    calc ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * |f τ|
        ≤ ∑ τ : Traj H S A, (if totalReward rM τ ≠ totalReward rstar τ
            then trajProb s₀ Pstar μ.toHist τ else 0) * (H : ℝ) := by
          apply Finset.sum_le_sum; intro τ _
          by_cases hne : totalReward rM τ ≠ totalReward rstar τ
          · rw [if_pos hne]
            have hf_le : |f τ| ≤ (H : ℝ) := by
              calc |f τ| ≤ ∑ h : Fin H, |g h (τ h).1 (τ h).2| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _h : Fin H, (1 : ℝ) := Finset.sum_le_sum (fun h _ => hg_abs h _ _)
                _ = (H : ℝ) := by simp
            exact mul_le_mul_of_nonneg_left hf_le (trajProb_nonneg _ _ _ _)
          · push_neg at hne
            rw [if_neg (not_not.mpr hne), zero_mul, hf_eq τ, hne, sub_self, abs_zero, mul_zero]
      _ = (∑ τ : Traj H S A, if totalReward rM τ ≠ totalReward rstar τ
            then trajProb s₀ Pstar μ.toHist τ else 0) * (H : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ εn * (H : ℝ) := mul_le_mul_of_nonneg_right hdis (by positivity)
      _ = (H : ℝ) * εn := by ring
  have hV0_abs : |V 0 s₀| ≤ (H : ℝ) * εn := by
    rw [← hEf]
    calc |∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * f τ|
        ≤ ∑ τ : Traj H S A, |trajProb s₀ Pstar μ.toHist τ * f τ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * |f τ| := by
          apply Finset.sum_congr rfl; intro τ _
          rw [abs_mul, abs_of_nonneg (trajProb_nonneg _ _ _ _)]
      _ ≤ (H : ℝ) * εn := hEf_abs
  -- Define explicit Markov Doob martingale Y_t
  let prefSum (k : ℕ) (τ : Traj H S A) : ℝ :=
    ∑ j : Fin H, if j.val < k then g j (τ j).1 (τ j).2 else 0
  let Y : Fin (2 * H + 1) → Traj H S A → ℂ := fun t τ =>
    if h0 : t.val = 0 then 0
    else if hodd : t.val % 2 = 1 then
      ((prefSum (t.val / 2) τ + V (t.val / 2) (τ ⟨t.val / 2, by omega⟩).1 - V 0 s₀ : ℝ) : ℂ)
    else
      ((prefSum (t.val / 2 - 1) τ + Q ⟨t.val / 2 - 1, by omega⟩ (τ ⟨t.val / 2 - 1, by omega⟩).1
        (τ ⟨t.val / 2 - 1, by omega⟩).2 - V 0 s₀ : ℝ) : ℂ)
  have hpref_adapt : ∀ (k : ℕ) (t : Fin (2 * H + 1)), 2 * k ≤ t.val →
      IsAdapted (trajFiltration H S A) t (prefSum k) := by
    intro k t hle τ₁ τ₂ heq
    dsimp only [prefSum]
    apply Finset.sum_congr rfl; intro j _
    by_cases hjk : j.val < k
    · rw [if_pos hjk, if_pos hjk, trajProj_eq_sa heq (by omega)]
    · rw [if_neg hjk, if_neg hjk]
  have hY_adapt : ∀ t, IsAdapted (trajFiltration H S A) t (Y t) := by
    intro t τ₁ τ₂ heq; dsimp only [Y]
    by_cases h0 : t.val = 0
    · rw [dif_pos h0, dif_pos h0]
    · rw [dif_neg h0, dif_neg h0]
      by_cases hodd : t.val % 2 = 1
      · rw [dif_pos hodd, dif_pos hodd]
        rw [hpref_adapt (t.val / 2) t (by omega) τ₁ τ₂ heq,
            trajProj_eq_state heq (j := ⟨t.val / 2, by omega⟩) (by dsimp; omega)]
      · rw [dif_neg hodd, dif_neg hodd]
        rw [hpref_adapt (t.val / 2 - 1) t (by omega) τ₁ τ₂ heq,
            trajProj_eq_sa heq (j := ⟨t.val / 2 - 1, by omega⟩) (by dsimp; omega)]
  have hY_odd : ∀ (h : Fin H) (τ : Traj H S A),
      Y ⟨2 * h.val + 1, by omega⟩ τ = ((prefSum h.val τ + V h.val (τ h).1 - V 0 s₀ : ℝ) : ℂ) := by
    intro h τ; dsimp only [Y]
    rw [dif_neg (by omega), dif_pos (by omega)]
    have hdiv : (2 * h.val + 1) / 2 = h.val := by omega
    simp only [hdiv]
  have hY_even : ∀ (h : Fin H) (τ : Traj H S A),
      Y ⟨2 * h.val + 2, by omega⟩ τ = ((prefSum h.val τ + Q h (τ h).1 (τ h).2 - V 0 s₀ : ℝ) : ℂ) := by
    intro h τ; dsimp only [Y]
    rw [dif_neg (by omega), dif_neg (by omega)]
    have hdiv : (2 * h.val + 2) / 2 - 1 = h.val := by omega
    simp only [hdiv]
  have hpref_succ : ∀ (h : Fin H) (τ : Traj H S A),
      prefSum (h.val + 1) τ = prefSum h.val τ + g h (τ h).1 (τ h).2 := by
    intro h τ; dsimp only [prefSum]
    have hsplit : ∀ j : Fin H,
        (if j.val < h.val + 1 then g j (τ j).1 (τ j).2 else 0) =
        (if j.val < h.val then g j (τ j).1 (τ j).2 else 0) +
        (if j = h then g j (τ j).1 (τ j).2 else 0) := by
      intro j
      by_cases hlt : j.val < h.val
      · have hne : j ≠ h := fun he => by subst he; omega
        rw [if_pos (by omega), if_pos hlt, if_neg hne, add_zero]
      · by_cases he : j = h
        · subst he; simp
        · have hne : j.val ≠ h.val := fun hv => he (Fin.ext hv)
          rw [if_neg (by omega), if_neg hlt, if_neg he, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]; simp
  have hM : IsMartingale (trajProb s₀ Pstar μ.toHist) (trajFiltration H S A) Y := by
    apply traj_martingale_of_steps s₀ Pstar μ Y hY_adapt
    · intro hH' τ hs0
      have h0_eq : Y ⟨0, by omega⟩ τ = 0 := by dsimp only [Y]; rw [dif_pos rfl]
      have h1_eq : Y ⟨1, by omega⟩ τ = ((prefSum 0 τ + V 0 (τ ⟨0, hH'⟩).1 - V 0 s₀ : ℝ) : ℂ) :=
        hY_odd ⟨0, hH'⟩ τ
      have hp0 : prefSum 0 τ = 0 := by dsimp only [prefSum]; simp
      rw [h0_eq, h1_eq, hp0, hs0]; simp
    · intro h
      refine ⟨fun hist a => ((Q h hist.2 a - V h.val hist.2 : ℝ) : ℂ), ?_, ?_⟩
      · intro τ; rw [hY_even h τ, hY_odd h τ]; dsimp only [trajHist]
        rw [← Complex.ofReal_sub]; congr 1; ring
      · intro hist
        have hrew : ∀ a : A, (μ.prob h hist.2 a : ℂ) * ((Q h hist.2 a - V h.val hist.2 : ℝ) : ℂ) =
            ((μ.prob h hist.2 a * (Q h hist.2 a - V h.val hist.2) : ℝ) : ℂ) :=
          fun a => (Complex.ofReal_mul _ _).symm
        simp_rw [hrew, ← Complex.ofReal_sum]
        have : ∑ a : A, μ.prob h hist.2 a * (Q h hist.2 a - V h.val hist.2) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_one, one_mul]
          rw [← valAt_eq Pstar g μ h hist.2, sub_self]
        rw [this]; simp
    · intro h hh
      refine ⟨fun _ => (1 : ℂ), fun s' => (V (h.val + 1) s' : ℂ),
              fun pref => ((∑ s' : S, Pstar.P h (pref (Fin.last h.val)).1 (pref (Fin.last h.val)).2 s' *
                V (h.val + 1) s' : ℝ) : ℂ), ?_, ?_⟩
      · intro τ
        have hfin3 : (⟨2 * h.val + 3, by omega⟩ : Fin (2 * H + 1)) =
            ⟨2 * (⟨h.val + 1, hh⟩ : Fin H).val + 1, by dsimp; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin3, hY_odd ⟨h.val + 1, hh⟩ τ, hY_even h τ, hpref_succ h τ]
        have hlast : (trajPrefix (h.val + 1) (le_of_lt hh) τ (Fin.last h.val)) = τ h := by
          dsimp only [trajPrefix]; exact congrArg τ (Fin.ext (by simp))
        dsimp only
        rw [hlast, one_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
        congr 1
        dsimp only [Q, qValAt]; rw [if_pos hh]; ring
      · intro pref; dsimp only; rw [one_mul, Complex.ofReal_sum]; simp [Complex.ofReal_mul]
  have hY0 : ∀ τ, Y ⟨0, Nat.zero_lt_succ (2 * H)⟩ τ = 0 := fun τ => by dsimp only [Y]; rw [dif_pos rfl]
  have hY_le : ∀ t τ, ‖Y t τ‖ ≤ 2 * (H : ℝ) := by
    intro t τ
    have hV0_le : |V 0 s₀| ≤ (H : ℝ) := by
      have := valAt_abs_le Pstar g μ hg_abs 0 s₀; simpa using this
    have hpref_le : ∀ k, k ≤ H → |prefSum k τ| ≤ (k : ℝ) := by
      intro k hk; dsimp only [prefSum]
      calc |∑ j : Fin H, if j.val < k then g j (τ j).1 (τ j).2 else 0|
          ≤ ∑ j : Fin H, |if j.val < k then g j (τ j).1 (τ j).2 else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin H, (if j.val < k then (1 : ℝ) else 0) :=
            Finset.sum_le_sum (fun j _ => by split_ifs; exact hg_abs _ _ _; simp)
        _ = (k : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard : (Finset.univ.filter (fun j : Fin H => j.val < k)).card = k := by
              have hbij : Finset.univ.filter (fun j : Fin H => j.val < k) =
                  Finset.univ.image (fun i : Fin k => (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin H)) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro hlt; exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
                · rintro ⟨i, rfl⟩; exact i.isLt
              rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (Fin.mk.inj hab)),
                  Finset.card_univ, Fintype.card_fin]
            exact_mod_cast hcard
    dsimp only [Y]
    by_cases h0 : t.val = 0
    · rw [dif_pos h0, norm_zero]; positivity
    · rw [dif_neg h0]
      by_cases hodd : t.val % 2 = 1
      · rw [dif_pos hodd, Complex.norm_real, Real.norm_eq_abs]
        have h1 := hpref_le (t.val / 2) (by omega)
        have h2 := valAt_abs_le Pstar g μ hg_abs (t.val / 2) (τ ⟨t.val / 2, by omega⟩).1
        have hcast : ((t.val / 2 : ℕ) : ℝ) + ((H - t.val / 2 : ℕ) : ℝ) = (H : ℝ) := by
          have : t.val / 2 + (H - t.val / 2) = H := by omega
          exact_mod_cast this
        have htri : |prefSum (t.val / 2) τ + V (t.val / 2) (τ ⟨t.val / 2, by omega⟩).1 - V 0 s₀| ≤
            |prefSum (t.val / 2) τ| + |V (t.val / 2) (τ ⟨t.val / 2, by omega⟩).1| + |V 0 s₀| := by
          have := abs_sub (prefSum (t.val / 2) τ + V (t.val / 2) (τ ⟨t.val / 2, by omega⟩).1) (V 0 s₀)
          have := abs_add_le (prefSum (t.val / 2) τ) (V (t.val / 2) (τ ⟨t.val / 2, by omega⟩).1)
          linarith
        linarith only [htri, h1, h2, hV0_le, hcast]
      · rw [dif_neg hodd, Complex.norm_real, Real.norm_eq_abs]
        have h1 := hpref_le (t.val / 2 - 1) (by omega)
        have h2 := qValAt_abs_le Pstar g μ hg_abs ⟨t.val / 2 - 1, by omega⟩
          (τ ⟨t.val / 2 - 1, by omega⟩).1 (τ ⟨t.val / 2 - 1, by omega⟩).2
        have hcast : ((t.val / 2 - 1 : ℕ) : ℝ) + ((H - (t.val / 2 - 1) : ℕ) : ℝ) = (H : ℝ) := by
          have : t.val / 2 - 1 + (H - (t.val / 2 - 1)) = H := by omega
          exact_mod_cast this
        have htri : |prefSum (t.val / 2 - 1) τ +
            Q ⟨t.val / 2 - 1, by omega⟩ (τ ⟨t.val / 2 - 1, by omega⟩).1 (τ ⟨t.val / 2 - 1, by omega⟩).2 - V 0 s₀| ≤
            |prefSum (t.val / 2 - 1) τ| +
            |Q ⟨t.val / 2 - 1, by omega⟩ (τ ⟨t.val / 2 - 1, by omega⟩).1 (τ ⟨t.val / 2 - 1, by omega⟩).2| +
            |V 0 s₀| := by
          have := abs_sub (prefSum (t.val / 2 - 1) τ +
            Q ⟨t.val / 2 - 1, by omega⟩ (τ ⟨t.val / 2 - 1, by omega⟩).1 (τ ⟨t.val / 2 - 1, by omega⟩).2) (V 0 s₀)
          have := abs_add_le (prefSum (t.val / 2 - 1) τ)
            (Q ⟨t.val / 2 - 1, by omega⟩ (τ ⟨t.val / 2 - 1, by omega⟩).1 (τ ⟨t.val / 2 - 1, by omega⟩).2)
          linarith
        dsimp only at h2
        linarith only [htri, h1, h2, hV0_le, hcast]
  have hY2H : ∀ τ : Traj H S A, Y ⟨2 * H, Nat.lt_succ_self (2 * H)⟩ τ = ((f τ - V 0 s₀ : ℝ) : ℂ) := by
    intro τ
    have hfin : (⟨2 * H, Nat.lt_succ_self (2 * H)⟩ : Fin (2 * H + 1)) =
        ⟨2 * (⟨H - 1, by omega⟩ : Fin H).val + 2, by dsimp; omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin, hY_even ⟨H - 1, by omega⟩ τ]
    have hq_last : Q ⟨H - 1, by omega⟩ (τ ⟨H - 1, by omega⟩).1 (τ ⟨H - 1, by omega⟩).2 =
        g ⟨H - 1, by omega⟩ (τ ⟨H - 1, by omega⟩).1 (τ ⟨H - 1, by omega⟩).2 := by
      dsimp only [Q, qValAt]; rw [if_neg (by omega), add_zero]
    rw [hq_last, ← hpref_succ ⟨H - 1, by omega⟩ τ]
    have hpH : prefSum ((⟨H - 1, by omega⟩ : Fin H).val + 1) τ = f τ := by
      dsimp only [prefSum, f]; apply Finset.sum_congr rfl; intro j _
      rw [if_pos (by omega)]
    rw [hpH]
  have hYN_bound : ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
      ‖Y ⟨2 * H, Nat.lt_succ_self (2 * H)⟩ τ‖ ≤ 2 * (H : ℝ) * εn := by
    calc ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * ‖Y ⟨2 * H, Nat.lt_succ_self (2 * H)⟩ τ‖
        = ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * |f τ - V 0 s₀| := by
          apply Finset.sum_congr rfl; intro τ _
          rw [hY2H τ, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * (|f τ| + |V 0 s₀|) :=
          Finset.sum_le_sum (fun τ _ => mul_le_mul_of_nonneg_left (abs_sub _ _) (trajProb_nonneg _ _ _ _))
      _ = (∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * |f τ|) + |V 0 s₀| := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_trajProb_eq_one, one_mul]
      _ ≤ (H : ℝ) * εn + (H : ℝ) * εn := add_le_add hEf_abs hV0_abs
      _ = 2 * (H : ℝ) * εn := by ring
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  have hdyad := lemma4_1_dyadic_square_function (N := 2 * H) (by omega)
    (trajProb_nonneg s₀ Pstar μ.toHist) (sum_trajProb_eq_one s₀ Pstar μ.toHist)
    hM hY0 (M := 2 * (H : ℝ)) (η := 2 * (H : ℝ) * εn) (by positivity)
    (by nlinarith only [hH_pos, hε1]) hY_le hYN_bound
  have hdiv_eq : (2 * (H : ℝ)) / (2 * (H : ℝ) * εn) = 1 / εn := by field_simp
  rw [hdiv_eq] at hdyad
  -- Cauchy-Schwarz over h = 0 .. H-1 inside expectation
  have hA_sum : ∑ h : Fin H, ∑ s : S, ∑ a : A, occSA s₀ Pstar μ.toHist h s a * |Q h s a - V h.val s| ≤
      8 * (H : ℝ) ^ (3 / 2 : ℝ) * εn * (Real.logb 2 (1 / εn) + 3) := by
    have hrew_occ : ∑ h : Fin H, ∑ s : S, ∑ a : A, occSA s₀ Pstar μ.toHist h s a * |Q h s a - V h.val s| =
        ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * ∑ h : Fin H, |Q h (τ h).1 (τ h).2 - V h.val (τ h).1| := by
      simp_rw [← expect_sa_eq_sum_occSA s₀ Pstar μ.toHist]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro τ _; rw [Finset.mul_sum]
    rw [hrew_occ]
    have hpw_cs : ∀ τ : Traj H S A,
        (∑ h : Fin H, |Q h (τ h).1 (τ h).2 - V h.val (τ h).1|) ≤
          Real.sqrt (H : ℝ) * Real.sqrt (∑ t : Fin (2 * H),
            ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2) := by
      intro τ
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin H => (1 : ℝ))
        (fun h => |Q h (τ h).1 (τ h).2 - V h.val (τ h).1|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, sq_abs] at hcs
      have hsub_sq : (∑ h : Fin H, (Q h (τ h).1 (τ h).2 - V h.val (τ h).1) ^ 2) ≤
          ∑ t : Fin (2 * H), ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2 := by
        let f_even : Fin H → Fin (2 * H) := fun h => ⟨2 * h.val + 1, by omega⟩
        have hinj : Function.Injective f_even := fun a b hab => by
          have := Fin.mk.inj hab; exact Fin.ext (by omega)
        calc ∑ h : Fin H, (Q h (τ h).1 (τ h).2 - V h.val (τ h).1) ^ 2
            = ∑ h : Fin H, ‖Y ⟨(f_even h).val + 1, by omega⟩ τ - Y ⟨(f_even h).val, by omega⟩ τ‖ ^ 2 := by
              apply Finset.sum_congr rfl; intro h _
              dsimp only [f_even]
              have h1 : (⟨2 * h.val + 1 + 1, by omega⟩ : Fin (2 * H + 1)) = ⟨2 * h.val + 2, by omega⟩ := rfl
              rw [h1, hY_even h τ, hY_odd h τ, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
              congr 1; ring
          _ = ∑ t ∈ Finset.univ.image f_even, ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2 := by
              rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
          _ ≤ ∑ t : Fin (2 * H), ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
      have hsq_le : (∑ h : Fin H, |Q h (τ h).1 (τ h).2 - V h.val (τ h).1|) ^ 2 ≤
          (Real.sqrt (H : ℝ) * Real.sqrt (∑ t : Fin (2 * H),
            ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hH_pos.le, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
        have hmul := mul_le_mul_of_nonneg_left hsub_sq hH_pos.le
        linarith only [hcs, hmul]
      have hlhs_nn : 0 ≤ ∑ h : Fin H, |Q h (τ h).1 (τ h).2 - V h.val (τ h).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have hrhs_nn : 0 ≤ Real.sqrt (H : ℝ) * Real.sqrt (∑ t : Fin (2 * H),
          ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2) := by positivity
      nlinarith only [hsq_le, hlhs_nn, hrhs_nn]
    calc ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * ∑ h : Fin H, |Q h (τ h).1 (τ h).2 - V h.val (τ h).1|
        ≤ ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
            (Real.sqrt (H : ℝ) * Real.sqrt (∑ t : Fin (2 * H),
              ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2)) :=
          Finset.sum_le_sum (fun τ _ => mul_le_mul_of_nonneg_left (hpw_cs τ) (trajProb_nonneg _ _ _ _))
      _ = Real.sqrt (H : ℝ) * ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
            Real.sqrt (∑ t : Fin (2 * H), ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τ _; ring
      _ ≤ Real.sqrt (H : ℝ) * (4 * (2 * (H : ℝ) * εn) * (Real.logb 2 (1 / εn) + 3)) :=
          mul_le_mul_of_nonneg_left hdyad (Real.sqrt_nonneg _)
      _ = 8 * (H : ℝ) ^ (3 / 2 : ℝ) * εn * (Real.logb 2 (1 / εn) + 3) := by
          rw [rpow_three_halves hH_pos.le]; ring
  -- Combine with Performance Difference Lemma and single-policy coverage!
  have hpdl := pdl_shared_trans hH s₀ Pstar g μ πstar.toHist
  have hJ_diff : J s₀ ⟨Pstar, rstar⟩ πstar.toHist - J s₀ ⟨Pstar, rM⟩ πstar.toHist =
      V 0 s₀ + ∑ h : Fin H, ∑ s : S, ∑ a : A, occSA s₀ Pstar πstar.toHist h s a * (Q h s a - V h.val s) := by
    have hlhs : J s₀ ⟨Pstar, rstar⟩ πstar.toHist - J s₀ ⟨Pstar, rM⟩ πstar.toHist =
        ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ * ∑ h : Fin H, g h (τ h).1 (τ h).2 := by
      unfold J totalReward; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro τ _
      dsimp only [g]; rw [Finset.sum_sub_distrib]; ring
    rw [hlhs]; dsimp only [V, Q]; linarith only [hpdl]
  have hC1 : 1 ≤ C := hcov.one_le hH
  have hH_le_H32 : (H : ℝ) ≤ (H : ℝ) ^ (3 / 2 : ℝ) := by
    rw [rpow_three_halves hH_pos.le]
    have h1 : (1 : ℝ) ≤ Real.sqrt (H : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hH_pos.le]; norm_num; exact_mod_cast hH
    nlinarith only [h1, hH_pos]
  have hlog_ge : (0 : ℝ) ≤ Real.logb 2 (1 / εn) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    rw [one_le_div hε0]; exact hε1.le
  rw [hJ_diff]
  calc |V 0 s₀ + ∑ h : Fin H, ∑ s : S, ∑ a : A, occSA s₀ Pstar πstar.toHist h s a * (Q h s a - V h.val s)|
      ≤ |V 0 s₀| + |∑ h : Fin H, ∑ s : S, ∑ a : A, occSA s₀ Pstar πstar.toHist h s a * (Q h s a - V h.val s)| :=
        abs_add_le _ _
    _ ≤ (H : ℝ) * εn + ∑ h : Fin H, ∑ s : S, ∑ a : A,
          occSA s₀ Pstar πstar.toHist h s a * |Q h s a - V h.val s| := by
        apply add_le_add hV0_abs
        calc |∑ h : Fin H, ∑ s : S, ∑ a : A, occSA s₀ Pstar πstar.toHist h s a * (Q h s a - V h.val s)|
            ≤ ∑ h : Fin H, |∑ s : S, ∑ a : A, occSA s₀ Pstar πstar.toHist h s a * (Q h s a - V h.val s)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ h : Fin H, ∑ s : S, |∑ a : A, occSA s₀ Pstar πstar.toHist h s a * (Q h s a - V h.val s)| :=
              Finset.sum_le_sum (fun h _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ h : Fin H, ∑ s : S, ∑ a : A, |occSA s₀ Pstar πstar.toHist h s a * (Q h s a - V h.val s)| :=
              Finset.sum_le_sum (fun h _ => Finset.sum_le_sum (fun s _ => Finset.abs_sum_le_sum_abs _ _))
          _ = ∑ h : Fin H, ∑ s : S, ∑ a : A, occSA s₀ Pstar πstar.toHist h s a * |Q h s a - V h.val s| := by
              apply Finset.sum_congr rfl; intro h _
              apply Finset.sum_congr rfl; intro s _
              apply Finset.sum_congr rfl; intro a _
              rw [abs_mul, abs_of_nonneg (occSA_nonneg _ _ _ _ _ _)]
    _ ≤ (H : ℝ) * εn + C * ∑ h : Fin H, ∑ s : S, ∑ a : A,
          occSA s₀ Pstar μ.toHist h s a * |Q h s a - V h.val s| := by
        apply add_le_add_left
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro h _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro a _
        have hc := mul_le_mul_of_nonneg_right (hcov.2 h s a) (abs_nonneg (Q h s a - V h.val s))
        linarith only [hc]
    _ ≤ (H : ℝ) * εn + C * (8 * (H : ℝ) ^ (3 / 2 : ℝ) * εn * (Real.logb 2 (1 / εn) + 3)) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hA_sum hcov.1) _
    _ ≤ 9 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3) := by
        have h1 : (H : ℝ) * εn ≤ (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3) := by
          have ha : (H : ℝ) ≤ (H : ℝ) ^ (3 / 2 : ℝ) * C := by nlinarith only [hH_le_H32, hC1, hH_pos]
          have hb : (H : ℝ) * εn ≤ (H : ℝ) ^ (3 / 2 : ℝ) * C * εn := mul_le_mul_of_nonneg_right ha hε0.le
          have hc : 1 ≤ Real.logb 2 (1 / εn) + 3 := by linarith only [hlog_ge]
          have hnn : 0 ≤ (H : ℝ) ^ (3 / 2 : ℝ) * C * εn := by positivity
          nlinarith only [hb, hc, hnn]
        linarith only [h1]

-- Section 4.5: Lemma 4.4 (Finite Discrete Fourier Exact-Zero Transfer)

lemma multValAt_norm_le_one {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (z : Fin H → S → A → ℂ) (μ : MarkovPolicy H S A)
    (hz : ∀ h s a, ‖z h s a‖ ≤ 1) :
    ∀ (k : ℕ) (s : S), ‖multValAt P z μ k s‖ ≤ 1 := by
  intro k
  induction hm : H - k generalizing k with
  | zero =>
    intro s; rw [multValAt, dif_neg (by omega)]; simp
  | succ m ih =>
    intro s
    have hk : k < H := by omega
    rw [multValAt_eq P z μ ⟨k, hk⟩ s]
    have hq : ∀ a : A, ‖multQValAt P z μ ⟨k, hk⟩ s a‖ ≤ 1 := by
      intro a; unfold multQValAt
      rw [norm_mul]
      have h2 : ‖if k + 1 < H then ∑ s' : S, (P.P ⟨k, hk⟩ s a s' : ℂ) * multValAt P z μ (k + 1) s' else 1‖ ≤ 1 := by
        split_ifs with hh
        · have ih1 := ih (k + 1) (by omega)
          calc ‖∑ s' : S, (P.P ⟨k, hk⟩ s a s' : ℂ) * multValAt P z μ (k + 1) s'‖
              ≤ ∑ s' : S, ‖(P.P ⟨k, hk⟩ s a s' : ℂ) * multValAt P z μ (k + 1) s'‖ := norm_sum_le _ _
            _ = ∑ s' : S, P.P ⟨k, hk⟩ s a s' * ‖multValAt P z μ (k + 1) s'‖ := by
                apply Finset.sum_congr rfl; intro s' _
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.nonneg _ _ _ _)]
            _ ≤ ∑ s' : S, P.P ⟨k, hk⟩ s a s' * 1 :=
                Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (ih1 s') (P.nonneg _ _ _ _))
            _ = 1 := by rw [← Finset.sum_mul, P.sum_one, one_mul]
        · simp
      calc ‖z ⟨k, hk⟩ s a‖ * ‖if k + 1 < H then _ else 1‖
          ≤ 1 * 1 := mul_le_mul (hz _ _ _) h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖∑ a : A, (μ.prob ⟨k, hk⟩ s a : ℂ) * multQValAt P z μ ⟨k, hk⟩ s a‖
        ≤ ∑ a : A, ‖(μ.prob ⟨k, hk⟩ s a : ℂ) * multQValAt P z μ ⟨k, hk⟩ s a‖ := norm_sum_le _ _
      _ = ∑ a : A, μ.prob ⟨k, hk⟩ s a * ‖multQValAt P z μ ⟨k, hk⟩ s a‖ := by
          apply Finset.sum_congr rfl; intro a _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (μ.nonneg _ _ _)]
      _ ≤ ∑ a : A, μ.prob ⟨k, hk⟩ s a * 1 :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hq a) (μ.nonneg _ _ _))
      _ = 1 := by rw [← Finset.sum_mul, μ.sum_one, one_mul]

lemma multQValAt_norm_le_one {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (z : Fin H → S → A → ℂ) (μ : MarkovPolicy H S A)
    (hz : ∀ h s a, ‖z h s a‖ ≤ 1) (h : Fin H) (s : S) (a : A) :
    ‖multQValAt P z μ h s a‖ ≤ 1 := by
  unfold multQValAt; rw [norm_mul]
  have h2 : ‖if h.val + 1 < H then ∑ s' : S, (P.P h s a s' : ℂ) * multValAt P z μ (h.val + 1) s' else 1‖ ≤ 1 := by
    split_ifs with hh
    · have ih1 := multValAt_norm_le_one P z μ hz (h.val + 1)
      calc ‖∑ s' : S, (P.P h s a s' : ℂ) * multValAt P z μ (h.val + 1) s'‖
          ≤ ∑ s' : S, ‖(P.P h s a s' : ℂ) * multValAt P z μ (h.val + 1) s'‖ := norm_sum_le _ _
        _ = ∑ s' : S, P.P h s a s' * ‖multValAt P z μ (h.val + 1) s'‖ := by
            apply Finset.sum_congr rfl; intro s' _
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.nonneg _ _ _ _)]
        _ ≤ ∑ s' : S, P.P h s a s' * 1 :=
            Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (ih1 s') (P.nonneg _ _ _ _))
        _ = 1 := by rw [← Finset.sum_mul, P.sum_one, one_mul]
    · simp
  calc ‖z h s a‖ * ‖if h.val + 1 < H then _ else 1‖
      ≤ 1 * 1 := mul_le_mul (hz h s a) h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

-- Finite root-of-unity exact indicator identity for k ∈ {0, ..., H - 1}
lemma root_of_unity_indicator {H : ℕ} (hH : 1 ≤ H) {k : ℕ} (hk : k < H) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (H : ℂ))
    (if k ≠ 0 then (1 : ℂ) else 0) = (1 / (H : ℂ)) * ∑ m : Fin H, (1 - ω ^ (m.val * k)) := by
  intro ω
  have hHne : (H : ℂ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [if_pos hk0]
    have hωk_ne : ω ^ k ≠ 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨n, hn⟩
      have hre_div : ((k : ℝ) / (H : ℝ)) = (n : ℝ) := by
        have h1 : ((k : ℂ) * (2 * ↑Real.pi * Complex.I / (H : ℂ))) =
            (((k : ℝ) / (H : ℝ) : ℝ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          push_cast; ring
        rw [h1] at hn
        have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have heq_c : (((k : ℝ) / (H : ℝ) : ℝ) : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi hn
        exact_mod_cast heq_c
      have h0lt : (0 : ℝ) < (k : ℝ) / (H : ℝ) := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) (by exact_mod_cast hH)
      have hlt1 : (k : ℝ) / (H : ℝ) < 1 := by
        rw [div_lt_one (by exact_mod_cast hH)]; exact_mod_cast hk
      rw [hre_div] at h0lt hlt1
      have hn0 : (0 : ℤ) < n := by exact_mod_cast h0lt
      have hn1 : n < (1 : ℤ) := by exact_mod_cast hlt1
      omega
    have hωkH : (ω ^ k) ^ H = 1 := by
      dsimp only [ω]
      rw [← pow_mul, ← Complex.exp_nat_mul]
      have harg : ((k * H : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / (H : ℂ)) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(k : ℤ), by push_cast; rfl⟩
    have hgeom : ∑ m : Fin H, ω ^ (m.val * k) = 0 := by
      have hrew : ∑ m : Fin H, ω ^ (m.val * k) = ∑ m ∈ Finset.range H, (ω ^ k) ^ m := by
        rw [Fin.sum_univ_eq_sum_range (fun m => ω ^ (m * k))]
        apply Finset.sum_congr rfl; intro m _
        rw [← pow_mul, mul_comm]
      rw [hrew, geom_sum_eq hωk_ne, hωkH, sub_self, zero_div]
    rw [Finset.sum_sub_distrib, hgeom, sub_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp

lemma lemma4_4_mode_A_sum {H : ℕ} (hH : 2 ≤ H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (Pstar : TransKernel H S A) (μ : MarkovPolicy H S A)
    (b : Fin H → S → A → Bool) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hB_mu : (∑ τ : Traj H S A,
        if (∑ h : Fin H, if h.val + 1 < H ∧ b h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0) ≠ 0
        then trajProb s₀ Pstar μ.toHist τ else 0) ≤ p)
    (m : Fin H) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (H : ℂ))
    let z : Fin H → S → A → ℂ := fun h s a =>
      if h.val + 1 < H ∧ b h s a = true then ω ^ m.val else 1
    ‖1 - multValAt Pstar z μ 0 s₀‖ ≤ 2 * p ∧
    ∑ h : Fin H, ∑ s : S, ∑ a : A,
        occSA s₀ Pstar μ.toHist h s a *
          ‖multQValAt Pstar z μ h s a - multValAt Pstar z μ h.val s‖ ≤
      16 * Real.sqrt (H : ℝ) * p * (Real.logb 2 (1 / (2 * p)) + 3) := by
  intro ω z
  have hH1 : 1 ≤ H := by omega
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH1
  let B : Traj H S A → ℕ := fun τ =>
    ∑ h : Fin H, if h.val + 1 < H ∧ b h (τ h).1 (τ h).2 = true then 1 else 0
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    have harg : (2 * ↑Real.pi * Complex.I / (H : ℂ)) = ((2 * Real.pi / (H : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hmode_body : ‖1 - multValAt Pstar z μ 0 s₀‖ ≤ 2 * p ∧
      ∑ h : Fin H, ∑ s : S, ∑ a : A,
          occSA s₀ Pstar μ.toHist h s a *
            ‖multQValAt Pstar z μ h s a - multValAt Pstar z μ h.val s‖ ≤
        16 * Real.sqrt (H : ℝ) * p * (Real.logb 2 (1 / (2 * p)) + 3) := by
    have hz_norm : ∀ h s a, ‖z h s a‖ = 1 := fun h s a => by
      dsimp only [z]; split_ifs
      · rw [norm_pow, hω_norm, one_pow]
      · simp
    have hprod_z : ∀ τ : Traj H S A, (∏ h : Fin H, z h (τ h).1 (τ h).2) = ω ^ (m.val * B τ) := by
      intro τ
      have hterm : ∀ h : Fin H, z h (τ h).1 (τ h).2 =
          ω ^ (m.val * if h.val + 1 < H ∧ b h (τ h).1 (τ h).2 = true then 1 else 0) := by
        intro h; dsimp only [z]; split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
    let W := multValAt Pstar z μ
    let Q := multQValAt Pstar z μ
    have hEW : (∑ τ : Traj H S A, (trajProb s₀ Pstar μ.toHist τ : ℂ) * ω ^ (m.val * B τ)) = W 0 s₀ := by
      have hpdl := pdl_mult_shared_trans hH1 s₀ Pstar z μ μ.toHist
      simp_rw [hprod_z] at hpdl
      have h0 : ∑ h : Fin H, ∑ τ : Traj H S A, (trajProb s₀ Pstar μ.toHist τ : ℂ) *
          ((∏ t : Fin h.val, z ⟨t.val, lt_trans t.isLt h.isLt⟩
              (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).1 (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).2) *
            (Q h (τ h).1 (τ h).2 - W h.val (τ h).1)) = 0 := by
        apply Finset.sum_eq_zero; intro h _
        let pref_h : Hist S A h.val → ℂ := fun hist =>
          ∏ t : Fin h.val, z ⟨t.val, lt_trans t.isLt h.isLt⟩ (hist.1 t).1 (hist.1 t).2
        have hrew : ∑ τ : Traj H S A, (trajProb s₀ Pstar μ.toHist τ : ℂ) *
            ((∏ t : Fin h.val, z ⟨t.val, lt_trans t.isLt h.isLt⟩
                (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).1 (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).2) *
              (Q h (τ h).1 (τ h).2 - W h.val (τ h).1)) =
            ∑ τ : Traj H S A, (trajProb s₀ Pstar μ.toHist τ : ℂ) *
              (pref_h (trajHist τ h) * (Q h (trajHist τ h).2 (τ h).2 - W h.val (trajHist τ h).2)) := rfl
        rw [hrew, expect_step_action_complex s₀ Pstar μ.toHist h
          (fun hist a => pref_h hist * (Q h hist.2 a - W h.val hist.2))]
        apply Finset.sum_eq_zero; intro τ _
        have hinner : ∑ a : A, (μ.toHist.prob h (trajHist τ h) a : ℂ) *
            (pref_h (trajHist τ h) * (Q h (trajHist τ h).2 a - W h.val (trajHist τ h).2)) = 0 := by
          have : ∀ a : A, (μ.toHist.prob h (trajHist τ h) a : ℂ) *
              (pref_h (trajHist τ h) * (Q h (trajHist τ h).2 a - W h.val (trajHist τ h).2)) =
              pref_h (trajHist τ h) * ((μ.prob h (trajHist τ h).2 a : ℂ) * Q h (trajHist τ h).2 a -
                (μ.prob h (trajHist τ h).2 a : ℂ) * W h.val (trajHist τ h).2) :=
            fun a => by dsimp only [MarkovPolicy.toHist]; ring
          simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
          rw [← Complex.ofReal_sum, μ.sum_one, Complex.ofReal_one, one_mul,
              ← multValAt_eq Pstar z μ h (trajHist τ h).2]
          dsimp only [W]; rw [sub_self, mul_zero]
        rw [hinner, mul_zero]
      rw [h0] at hpdl
      exact sub_eq_zero.mp hpdl
    have hE_diff_norm : ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * ‖ω ^ (m.val * B τ) - 1‖ ≤ 2 * p := by
      calc ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * ‖ω ^ (m.val * B τ) - 1‖
          ≤ ∑ τ : Traj H S A, (if B τ ≠ 0 then trajProb s₀ Pstar μ.toHist τ else 0) * 2 := by
            apply Finset.sum_le_sum; intro τ _
            by_cases hne : B τ ≠ 0
            · rw [if_pos hne]
              have hle2 : ‖ω ^ (m.val * B τ) - 1‖ ≤ 2 := by
                calc ‖ω ^ (m.val * B τ) - 1‖ ≤ ‖ω ^ (m.val * B τ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                  _ = 2 := by rw [norm_pow, hω_norm, one_pow, norm_one]; norm_num
              exact mul_le_mul_of_nonneg_left hle2 (trajProb_nonneg _ _ _ _)
            · push_neg at hne
              rw [if_neg (not_not.mpr hne), zero_mul, hne, mul_zero, pow_zero, sub_self, norm_zero, mul_zero]
        _ = (∑ τ : Traj H S A, if B τ ≠ 0 then trajProb s₀ Pstar μ.toHist τ else 0) * 2 :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ p * 2 := mul_le_mul_of_nonneg_right hB_mu (by norm_num)
        _ = 2 * p := by ring
    have hW0_diff : ‖1 - W 0 s₀‖ ≤ 2 * p := by
      have h1 : 1 - W 0 s₀ = ∑ τ : Traj H S A, (trajProb s₀ Pstar μ.toHist τ : ℂ) * (1 - ω ^ (m.val * B τ)) := by
        rw [← hEW]
        have hsum1 : (∑ τ : Traj H S A, (trajProb s₀ Pstar μ.toHist τ : ℂ)) = 1 := by
          rw [← Complex.ofReal_sum, sum_trajProb_eq_one, Complex.ofReal_one]
        calc 1 - ∑ τ : Traj H S A, (trajProb s₀ Pstar μ.toHist τ : ℂ) * ω ^ (m.val * B τ)
            = (∑ τ : Traj H S A, (trajProb s₀ Pstar μ.toHist τ : ℂ) * 1) -
              (∑ τ : Traj H S A, (trajProb s₀ Pstar μ.toHist τ : ℂ) * ω ^ (m.val * B τ)) := by
              simp_rw [mul_one, hsum1]
          _ = ∑ τ : Traj H S A, (trajProb s₀ Pstar μ.toHist τ : ℂ) * (1 - ω ^ (m.val * B τ)) := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro τ _; ring
      rw [h1]
      calc ‖∑ τ : Traj H S A, (trajProb s₀ Pstar μ.toHist τ : ℂ) * (1 - ω ^ (m.val * B τ))‖
          ≤ ∑ τ : Traj H S A, ‖(trajProb s₀ Pstar μ.toHist τ : ℂ) * (1 - ω ^ (m.val * B τ))‖ := norm_sum_le _ _
        _ = ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * ‖ω ^ (m.val * B τ) - 1‖ := by
            apply Finset.sum_congr rfl; intro τ _
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (trajProb_nonneg _ _ _ _), norm_sub_rev]
        _ ≤ 2 * p := hE_diff_norm
    -- Explicit complex multiplicative Doob martingale Y_t
    let prefProd (k : ℕ) (τ : Traj H S A) : ℂ :=
      ∏ j : Fin H, if j.val < k then z j (τ j).1 (τ j).2 else 1
    have hpref_norm : ∀ k τ, ‖prefProd k τ‖ = 1 := fun k τ => by
      dsimp only [prefProd]; rw [norm_prod]
      exact Finset.prod_eq_one (fun j _ => by split_ifs; exact hz_norm _ _ _; simp)
    have hpref_succ : ∀ (h : Fin H) (τ : Traj H S A),
        prefProd (h.val + 1) τ = prefProd h.val τ * z h (τ h).1 (τ h).2 := by
      intro h τ; dsimp only [prefProd]
      have hsplit : ∀ j : Fin H,
          (if j.val < h.val + 1 then z j (τ j).1 (τ j).2 else 1) =
          (if j.val < h.val then z j (τ j).1 (τ j).2 else 1) *
          (if j = h then z j (τ j).1 (τ j).2 else 1) := by
        intro j
        by_cases hlt : j.val < h.val
        · have hne : j ≠ h := fun he => by subst he; omega
          rw [if_pos (by omega), if_pos hlt, if_neg hne, mul_one]
        · by_cases he : j = h
          · subst he; simp
          · have hne : j.val ≠ h.val := fun hv => he (Fin.ext hv)
            rw [if_neg (by omega), if_neg hlt, if_neg he, mul_one]
      simp_rw [hsplit, Finset.prod_mul_distrib]; simp
    let Y : Fin (2 * H + 1) → Traj H S A → ℂ := fun t τ =>
      if h0 : t.val = 0 then 0
      else if hodd : t.val % 2 = 1 then
        prefProd (t.val / 2) τ * W (t.val / 2) (τ ⟨t.val / 2, by omega⟩).1 - W 0 s₀
      else
        prefProd (t.val / 2 - 1) τ * Q ⟨t.val / 2 - 1, by omega⟩
          (τ ⟨t.val / 2 - 1, by omega⟩).1 (τ ⟨t.val / 2 - 1, by omega⟩).2 - W 0 s₀
    have hpref_adapt : ∀ (k : ℕ) (t : Fin (2 * H + 1)), 2 * k ≤ t.val →
        IsAdapted (trajFiltration H S A) t (prefProd k) := by
      intro k t hle τ₁ τ₂ heq; dsimp only [prefProd]
      apply Finset.prod_congr rfl; intro j _
      by_cases hjk : j.val < k
      · rw [if_pos hjk, if_pos hjk, trajProj_eq_sa heq (by omega)]
      · rw [if_neg hjk, if_neg hjk]
    have hY_adapt : ∀ t, IsAdapted (trajFiltration H S A) t (Y t) := by
      intro t τ₁ τ₂ heq; dsimp only [Y]
      by_cases h0 : t.val = 0
      · rw [dif_pos h0, dif_pos h0]
      · rw [dif_neg h0, dif_neg h0]
        by_cases hodd : t.val % 2 = 1
        · rw [dif_pos hodd, dif_pos hodd]
          rw [hpref_adapt (t.val / 2) t (by omega) τ₁ τ₂ heq,
              trajProj_eq_state heq (j := ⟨t.val / 2, by omega⟩) (by dsimp; omega)]
        · rw [dif_neg hodd, dif_neg hodd]
          rw [hpref_adapt (t.val / 2 - 1) t (by omega) τ₁ τ₂ heq,
              trajProj_eq_sa heq (j := ⟨t.val / 2 - 1, by omega⟩) (by dsimp; omega)]
    have hY_odd : ∀ (h : Fin H) (τ : Traj H S A),
        Y ⟨2 * h.val + 1, by omega⟩ τ = prefProd h.val τ * W h.val (τ h).1 - W 0 s₀ := by
      intro h τ; dsimp only [Y]; rw [dif_neg (by omega), dif_pos (by omega)]
      have hdiv : (2 * h.val + 1) / 2 = h.val := by omega
      simp only [hdiv]
    have hY_even : ∀ (h : Fin H) (τ : Traj H S A),
        Y ⟨2 * h.val + 2, by omega⟩ τ = prefProd h.val τ * Q h (τ h).1 (τ h).2 - W 0 s₀ := by
      intro h τ; dsimp only [Y]; rw [dif_neg (by omega), dif_neg (by omega)]
      have hdiv : (2 * h.val + 2) / 2 - 1 = h.val := by omega
      simp only [hdiv]
    have hM : IsMartingale (trajProb s₀ Pstar μ.toHist) (trajFiltration H S A) Y := by
      apply traj_martingale_of_steps s₀ Pstar μ Y hY_adapt
      · intro hH' τ hs0
        have h0_eq : Y ⟨0, by omega⟩ τ = 0 := by dsimp only [Y]; rw [dif_pos rfl]
        have h1_eq : Y ⟨1, by omega⟩ τ = prefProd 0 τ * W 0 (τ ⟨0, hH'⟩).1 - W 0 s₀ :=
          hY_odd ⟨0, hH'⟩ τ
        have hp0 : prefProd 0 τ = 1 := by dsimp only [prefProd]; simp
        rw [h0_eq, h1_eq, hp0, one_mul, hs0, sub_self]
      · intro h
        let pref_h : Hist S A h.val → ℂ := fun hist =>
          ∏ t : Fin h.val, z ⟨t.val, lt_trans t.isLt h.isLt⟩ (hist.1 t).1 (hist.1 t).2
        have hpref_eq : ∀ τ, prefProd h.val τ = pref_h (trajHist τ h) := by
          intro τ; dsimp only [prefProd, pref_h, trajHist, trajPrefix]
          rw [← Finset.prod_filter]
          refine Finset.prod_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))
            (fun i _ => ⟨⟨i.val, lt_trans i.isLt h.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        refine ⟨fun hist a => pref_h hist * (Q h hist.2 a - W h.val hist.2), ?_, ?_⟩
        · intro τ; rw [hY_even h τ, hY_odd h τ, hpref_eq τ]; dsimp only [trajHist]; ring
        · intro hist
          have hrew : ∀ a : A, (μ.prob h hist.2 a : ℂ) * (pref_h hist * (Q h hist.2 a - W h.val hist.2)) =
              pref_h hist * ((μ.prob h hist.2 a : ℂ) * Q h hist.2 a - (μ.prob h hist.2 a : ℂ) * W h.val hist.2) :=
            fun a => by ring
          simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
          rw [← Complex.ofReal_sum, μ.sum_one, Complex.ofReal_one, one_mul,
              ← multValAt_eq Pstar z μ h hist.2]
          dsimp only [W]; rw [sub_self, mul_zero]
      · intro h hh
        let g_p : (Fin (h.val + 1) → S × A) → ℂ := fun pref =>
          ∏ t : Fin (h.val + 1), z ⟨t.val, lt_of_lt_of_le t.isLt (le_of_lt hh)⟩ (pref t).1 (pref t).2
        have hgp_eq : ∀ τ, prefProd (h.val + 1) τ = g_p (trajPrefix (h.val + 1) (le_of_lt hh) τ) := by
          intro τ; dsimp only [prefProd, g_p, trajPrefix]
          rw [← Finset.prod_filter]
          refine Finset.prod_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))
            (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt (le_of_lt hh)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        refine ⟨g_p, W (h.val + 1),
          fun pref => g_p pref * ∑ s' : S, (Pstar.P h (pref (Fin.last h.val)).1 (pref (Fin.last h.val)).2 s' : ℂ) *
            W (h.val + 1) s', ?_, fun _ => rfl⟩
        intro τ
        have hfin3 : (⟨2 * h.val + 3, by omega⟩ : Fin (2 * H + 1)) =
            ⟨2 * (⟨h.val + 1, hh⟩ : Fin H).val + 1, by dsimp; omega⟩ := Fin.ext (by dsimp; omega)
        dsimp only
        rw [hfin3, hY_odd ⟨h.val + 1, hh⟩ τ, hY_even h τ, ← hgp_eq τ, hpref_succ h τ]
        have hlast : (trajPrefix (h.val + 1) (le_of_lt hh) τ (Fin.last h.val)) = τ h := by
          dsimp only [trajPrefix]; exact congrArg τ (Fin.ext (by simp))
        rw [hlast]; dsimp only [Q, multQValAt]; rw [if_pos hh]; ring
    have hY0 : ∀ τ, Y ⟨0, Nat.zero_lt_succ (2 * H)⟩ τ = 0 := fun τ => by dsimp only [Y]; rw [dif_pos rfl]
    have hY_le : ∀ t τ, ‖Y t τ‖ ≤ 2 := by
      intro t τ
      have hW0_le : ‖W 0 s₀‖ ≤ 1 := multValAt_norm_le_one Pstar z μ (fun h s a => (hz_norm h s a).le) 0 s₀
      dsimp only [Y]
      by_cases h0 : t.val = 0
      · rw [dif_pos h0, norm_zero]; norm_num
      · rw [dif_neg h0]
        by_cases hodd : t.val % 2 = 1
        · rw [dif_pos hodd]
          have h1 := multValAt_norm_le_one Pstar z μ (fun h s a => (hz_norm h s a).le)
            (t.val / 2) (τ ⟨t.val / 2, by omega⟩).1
          calc ‖prefProd (t.val / 2) τ * W (t.val / 2) (τ ⟨t.val / 2, by omega⟩).1 - W 0 s₀‖
              ≤ ‖prefProd (t.val / 2) τ * W (t.val / 2) (τ ⟨t.val / 2, by omega⟩).1‖ + ‖W 0 s₀‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_mul, hpref_norm, one_mul]; exact add_le_add h1 hW0_le
            _ = 2 := by norm_num
        · rw [dif_neg hodd]
          have h1 := multQValAt_norm_le_one Pstar z μ (fun h s a => (hz_norm h s a).le)
            ⟨t.val / 2 - 1, by omega⟩ (τ ⟨t.val / 2 - 1, by omega⟩).1 (τ ⟨t.val / 2 - 1, by omega⟩).2
          calc ‖prefProd (t.val / 2 - 1) τ * Q ⟨t.val / 2 - 1, by omega⟩ _ _ - W 0 s₀‖
              ≤ ‖prefProd (t.val / 2 - 1) τ * Q ⟨t.val / 2 - 1, by omega⟩ _ _‖ + ‖W 0 s₀‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_mul, hpref_norm, one_mul]; exact add_le_add h1 hW0_le
            _ = 2 := by norm_num
    have hY2H : ∀ τ, Y ⟨2 * H, Nat.lt_succ_self (2 * H)⟩ τ = ω ^ (m.val * B τ) - W 0 s₀ := by
      intro τ
      have hfin : (⟨2 * H, Nat.lt_succ_self (2 * H)⟩ : Fin (2 * H + 1)) =
          ⟨2 * (⟨H - 1, by omega⟩ : Fin H).val + 2, by dsimp; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, hY_even ⟨H - 1, by omega⟩ τ]
      have hq_last : Q ⟨H - 1, by omega⟩ (τ ⟨H - 1, by omega⟩).1 (τ ⟨H - 1, by omega⟩).2 =
          z ⟨H - 1, by omega⟩ (τ ⟨H - 1, by omega⟩).1 (τ ⟨H - 1, by omega⟩).2 := by
        dsimp only [Q, multQValAt]; rw [if_neg (by omega), mul_one]
      rw [hq_last, ← hpref_succ ⟨H - 1, by omega⟩ τ]
      have hpH : prefProd ((⟨H - 1, by omega⟩ : Fin H).val + 1) τ = ω ^ (m.val * B τ) := by
        rw [← hprod_z τ]; dsimp only [prefProd]
        apply Finset.prod_congr rfl; intro j _; rw [if_pos (by omega)]
      rw [hpH]
    have hYN_bound : ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
        ‖Y ⟨2 * H, Nat.lt_succ_self (2 * H)⟩ τ‖ ≤ 4 * p := by
      calc ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * ‖Y ⟨2 * H, Nat.lt_succ_self (2 * H)⟩ τ‖
          = ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * ‖(ω ^ (m.val * B τ) - 1) + (1 - W 0 s₀)‖ := by
            apply Finset.sum_congr rfl; intro τ _; rw [hY2H τ]; congr 2; ring
        _ ≤ ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * (‖ω ^ (m.val * B τ) - 1‖ + ‖1 - W 0 s₀‖) :=
            Finset.sum_le_sum (fun τ _ => mul_le_mul_of_nonneg_left (norm_add_le _ _) (trajProb_nonneg _ _ _ _))
        _ = (∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * ‖ω ^ (m.val * B τ) - 1‖) + ‖1 - W 0 s₀‖ := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_trajProb_eq_one, one_mul]
        _ ≤ 2 * p + 2 * p := add_le_add hE_diff_norm hW0_diff
        _ = 4 * p := by ring
    have hdyad := lemma4_1_dyadic_square_function (N := 2 * H) (by omega)
      (trajProb_nonneg s₀ Pstar μ.toHist) (sum_trajProb_eq_one s₀ Pstar μ.toHist)
      hM hY0 (M := 2) (η := 4 * p) (by positivity) (by linarith only [hp1]) hY_le hYN_bound
    have hdiv_eq : (2 : ℝ) / (4 * p) = 1 / (2 * p) := by field_simp; ring
    rw [hdiv_eq] at hdyad
    have hA_sum : ∑ h : Fin H, ∑ s : S, ∑ a : A, occSA s₀ Pstar μ.toHist h s a * ‖Q h s a - W h.val s‖ ≤
        16 * Real.sqrt (H : ℝ) * p * (Real.logb 2 (1 / (2 * p)) + 3) := by
      have hrew_occ : ∑ h : Fin H, ∑ s : S, ∑ a : A, occSA s₀ Pstar μ.toHist h s a * ‖Q h s a - W h.val s‖ =
          ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * ∑ h : Fin H, ‖Q h (τ h).1 (τ h).2 - W h.val (τ h).1‖ := by
        simp_rw [← expect_sa_eq_sum_occSA s₀ Pstar μ.toHist]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro τ _; rw [Finset.mul_sum]
      rw [hrew_occ]
      have hpw_cs : ∀ τ : Traj H S A,
          (∑ h : Fin H, ‖Q h (τ h).1 (τ h).2 - W h.val (τ h).1‖) ≤
            Real.sqrt (H : ℝ) * Real.sqrt (∑ t : Fin (2 * H),
              ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2) := by
        intro τ
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin H => (1 : ℝ))
          (fun h => ‖Q h (τ h).1 (τ h).2 - W h.val (τ h).1‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
        have hsub_sq : (∑ h : Fin H, ‖Q h (τ h).1 (τ h).2 - W h.val (τ h).1‖ ^ 2) ≤
            ∑ t : Fin (2 * H), ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2 := by
          let f_even : Fin H → Fin (2 * H) := fun h => ⟨2 * h.val + 1, by omega⟩
          have hinj : Function.Injective f_even := fun a b hab => by
            have := Fin.mk.inj hab; exact Fin.ext (by omega)
          calc ∑ h : Fin H, ‖Q h (τ h).1 (τ h).2 - W h.val (τ h).1‖ ^ 2
              = ∑ h : Fin H, ‖Y ⟨(f_even h).val + 1, by omega⟩ τ - Y ⟨(f_even h).val, by omega⟩ τ‖ ^ 2 := by
                apply Finset.sum_congr rfl; intro h _
                dsimp only [f_even]
                have h1 : (⟨2 * h.val + 1 + 1, by omega⟩ : Fin (2 * H + 1)) = ⟨2 * h.val + 2, by omega⟩ := rfl
                rw [h1, hY_even h τ, hY_odd h τ]
                have hfac : prefProd h.val τ * Q h (τ h).1 (τ h).2 - W 0 s₀ -
                    (prefProd h.val τ * W h.val (τ h).1 - W 0 s₀) =
                    prefProd h.val τ * (Q h (τ h).1 (τ h).2 - W h.val (τ h).1) := by ring
                rw [hfac, norm_mul, hpref_norm, one_mul]
            _ = ∑ t ∈ Finset.univ.image f_even, ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2 := by
                rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
            _ ≤ ∑ t : Fin (2 * H), ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
        have hsq_le : (∑ h : Fin H, ‖Q h (τ h).1 (τ h).2 - W h.val (τ h).1‖) ^ 2 ≤
            (Real.sqrt (H : ℝ) * Real.sqrt (∑ t : Fin (2 * H),
              ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hH_pos.le, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
          have hmul := mul_le_mul_of_nonneg_left hsub_sq hH_pos.le
          linarith only [hcs, hmul]
        have hlhs_nn : 0 ≤ ∑ h : Fin H, ‖Q h (τ h).1 (τ h).2 - W h.val (τ h).1‖ :=
          Finset.sum_nonneg (fun _ _ => norm_nonneg _)
        have hrhs_nn : 0 ≤ Real.sqrt (H : ℝ) * Real.sqrt (∑ t : Fin (2 * H),
            ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith only [hsq_le, hlhs_nn, hrhs_nn]
      calc ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * ∑ h : Fin H, ‖Q h (τ h).1 (τ h).2 - W h.val (τ h).1‖
          ≤ ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
              (Real.sqrt (H : ℝ) * Real.sqrt (∑ t : Fin (2 * H),
                ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2)) :=
            Finset.sum_le_sum (fun τ _ => mul_le_mul_of_nonneg_left (hpw_cs τ) (trajProb_nonneg _ _ _ _))
        _ = Real.sqrt (H : ℝ) * ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
              Real.sqrt (∑ t : Fin (2 * H), ‖Y ⟨t.val + 1, by omega⟩ τ - Y ⟨t.val, by omega⟩ τ‖ ^ 2) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τ _; ring
        _ ≤ Real.sqrt (H : ℝ) * (4 * (4 * p) * (Real.logb 2 (1 / (2 * p)) + 3)) :=
            mul_le_mul_of_nonneg_left hdyad (Real.sqrt_nonneg _)
        _ = 16 * Real.sqrt (H : ℝ) * p * (Real.logb 2 (1 / (2 * p)) + 3) := by ring
    exact ⟨hW0_diff, hA_sum⟩
  exact hmode_body

lemma lemma4_4_fourier_mode {H : ℕ} (hH : 2 ≤ H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (Pstar : TransKernel H S A) (μ πstar : MarkovPolicy H S A)
    (b : Fin H → S → A → Bool) {C p : ℝ}
    (hcov : HasCoverage s₀ Pstar μ πstar C) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hB_mu : (∑ τ : Traj H S A,
        if (∑ h : Fin H, if h.val + 1 < H ∧ b h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0) ≠ 0
        then trajProb s₀ Pstar μ.toHist τ else 0) ≤ p)
    (m : Fin H) :
    let B : Traj H S A → ℕ := fun τ =>
      ∑ h : Fin H, if h.val + 1 < H ∧ b h (τ h).1 (τ h).2 = true then 1 else 0
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (H : ℂ))
    ‖∑ τ : Traj H S A, (trajProb s₀ Pstar πstar.toHist τ : ℂ) * (1 - ω ^ (m.val * B τ))‖ ≤
      18 * Real.sqrt (H : ℝ) * C * p * (Real.logb 2 (1 / (2 * p)) + 3) := by
  intro B ω
  have hH1 : 1 ≤ H := by omega
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    have harg : (2 * ↑Real.pi * Complex.I / (H : ℂ)) = ((2 * Real.pi / (H : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  let z : Fin H → S → A → ℂ := fun h s a =>
    if h.val + 1 < H ∧ b h s a = true then ω ^ m.val else 1
  have hz_norm : ∀ h s a, ‖z h s a‖ = 1 := fun h s a => by
    dsimp only [z]; split_ifs
    · rw [norm_pow, hω_norm, one_pow]
    · simp
  have hprod_z : ∀ τ : Traj H S A, (∏ h : Fin H, z h (τ h).1 (τ h).2) = ω ^ (m.val * B τ) := by
    intro τ
    have hterm : ∀ h : Fin H, z h (τ h).1 (τ h).2 =
        ω ^ (m.val * if h.val + 1 < H ∧ b h (τ h).1 (τ h).2 = true then 1 else 0) := by
      intro h; dsimp only [z]; split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  let W := multValAt Pstar z μ
  let Q := multQValAt Pstar z μ
  obtain ⟨hW0_diff, hA_sum⟩ := lemma4_4_mode_A_sum hH s₀ Pstar μ b hp0 hp1 hB_mu m
  -- Multiplicative PDL under (P*, π*)
  have hmode_body : ‖∑ τ : Traj H S A, (trajProb s₀ Pstar πstar.toHist τ : ℂ) * (1 - ω ^ (m.val * B τ))‖ ≤
      18 * Real.sqrt (H : ℝ) * C * p * (Real.logb 2 (1 / (2 * p)) + 3) := by
    have hpdl := pdl_mult_shared_trans hH1 s₀ Pstar z μ πstar.toHist
    simp_rw [hprod_z] at hpdl
    have hsum_pi : (∑ τ : Traj H S A, (trajProb s₀ Pstar πstar.toHist τ : ℂ) * (1 - ω ^ (m.val * B τ))) =
        (1 - W 0 s₀) - ∑ h : Fin H, ∑ τ : Traj H S A, (trajProb s₀ Pstar πstar.toHist τ : ℂ) *
          ((∏ t : Fin h.val, z ⟨t.val, lt_trans t.isLt h.isLt⟩
              (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).1 (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).2) *
            (Q h (τ h).1 (τ h).2 - W h.val (τ h).1)) := by
      have h1 : (∑ τ : Traj H S A, (trajProb s₀ Pstar πstar.toHist τ : ℂ) * (1 - ω ^ (m.val * B τ))) =
          1 - ∑ τ : Traj H S A, (trajProb s₀ Pstar πstar.toHist τ : ℂ) * ω ^ (m.val * B τ) := by
        have hsum1 : (∑ τ : Traj H S A, (trajProb s₀ Pstar πstar.toHist τ : ℂ)) = 1 := by
          rw [← Complex.ofReal_sum, sum_trajProb_eq_one, Complex.ofReal_one]
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, hsum1]
      rw [h1, ← hpdl]; dsimp only [W]; ring
    have hC1 : 1 ≤ C := hcov.one_le hH1
    have hsqrtH_ge1 : 1 ≤ Real.sqrt (H : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hH_pos.le]; norm_num; exact_mod_cast hH1
    have hlog_ge : 0 ≤ Real.logb 2 (1 / (2 * p)) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      rw [one_le_div (by positivity)]; linarith only [hp1]
    rw [hsum_pi]
    calc ‖(1 - W 0 s₀) - ∑ h : Fin H, ∑ τ : Traj H S A, (trajProb s₀ Pstar πstar.toHist τ : ℂ) *
            ((∏ t : Fin h.val, z ⟨t.val, lt_trans t.isLt h.isLt⟩
                (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).1 (τ ⟨t.val, lt_trans t.isLt h.isLt⟩).2) *
              (Q h (τ h).1 (τ h).2 - W h.val (τ h).1))‖
        ≤ ‖1 - W 0 s₀‖ + ∑ h : Fin H, ∑ τ : Traj H S A,
            trajProb s₀ Pstar πstar.toHist τ * ‖Q h (τ h).1 (τ h).2 - W h.val (τ h).1‖ := by
          refine le_trans (norm_sub_le _ _) (add_le_add_left ?_ _)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun h _ => ?_))
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun τ _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (trajProb_nonneg _ _ _ _),
              norm_mul, norm_prod, Finset.prod_eq_one (fun t _ => hz_norm _ _ _), one_mul]
      _ = ‖1 - W 0 s₀‖ + ∑ h : Fin H, ∑ s : S, ∑ a : A,
            occSA s₀ Pstar πstar.toHist h s a * ‖Q h s a - W h.val s‖ := by
          congr 1; apply Finset.sum_congr rfl; intro h _
          exact expect_sa_eq_sum_occSA s₀ Pstar πstar.toHist h (fun s a => ‖Q h s a - W h.val s‖)
      _ ≤ 2 * p + C * ∑ h : Fin H, ∑ s : S, ∑ a : A,
            occSA s₀ Pstar μ.toHist h s a * ‖Q h s a - W h.val s‖ := by
          apply add_le_add hW0_diff
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro h _
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro s _
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro a _
          have hc := mul_le_mul_of_nonneg_right (hcov.2 h s a) (norm_nonneg (Q h s a - W h.val s))
          linarith only [hc]
      _ ≤ 2 * p + C * (16 * Real.sqrt (H : ℝ) * p * (Real.logb 2 (1 / (2 * p)) + 3)) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hA_sum hcov.1) _
      _ ≤ 18 * Real.sqrt (H : ℝ) * C * p * (Real.logb 2 (1 / (2 * p)) + 3) := by
          have h2p : 2 * p ≤ 2 * Real.sqrt (H : ℝ) * C * p * (Real.logb 2 (1 / (2 * p)) + 3) := by
            have h1 : 1 ≤ Real.sqrt (H : ℝ) * C := by nlinarith only [hsqrtH_ge1, hC1]
            have h2 : 1 ≤ Real.logb 2 (1 / (2 * p)) + 3 := by linarith only [hlog_ge]
            have h3 : 1 ≤ Real.sqrt (H : ℝ) * C * (Real.logb 2 (1 / (2 * p)) + 3) := by
              nlinarith only [h1, h2]
            nlinarith only [h3, hp0]
          linarith only [h2p]
  exact hmode_body

theorem lemma4_4_fourier_exact_zero_transfer {H : ℕ} (hH : 2 ≤ H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (Pstar : TransKernel H S A) (μ πstar : MarkovPolicy H S A)
    (b : Fin H → S → A → Bool) {C p : ℝ}
    (hcov : HasCoverage s₀ Pstar μ πstar C) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hB_mu : (∑ τ : Traj H S A,
        if (∑ h : Fin H, if h.val + 1 < H ∧ b h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0) ≠ 0
        then trajProb s₀ Pstar μ.toHist τ else 0) ≤ p) :
    (∑ τ : Traj H S A,
        if (∑ h : Fin H, if h.val + 1 < H ∧ b h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0) ≠ 0
        then trajProb s₀ Pstar πstar.toHist τ else 0) ≤
      18 * Real.sqrt (H : ℝ) * C * p * (Real.logb 2 (1 / (2 * p)) + 3) := by
  have hH1 : 1 ≤ H := by omega
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH1
  let B : Traj H S A → ℕ := fun τ =>
    ∑ h : Fin H, if h.val + 1 < H ∧ b h (τ h).1 (τ h).2 = true then 1 else 0
  have hB_lt : ∀ τ, B τ < H := by
    intro τ; dsimp only [B]
    have hsplit : (∑ h : Fin H, if h.val + 1 < H ∧ b h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0) ≤
        ∑ h : Fin H, if h.val + 1 < H then (1 : ℕ) else 0 :=
      Finset.sum_le_sum (fun h _ => by split_ifs <;> omega)
    have hcard : (∑ h : Fin H, if h.val + 1 < H then (1 : ℕ) else 0) = H - 1 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hbij : Finset.univ.filter (fun h : Fin H => h.val + 1 < H) =
          Finset.univ.image (fun i : Fin (H - 1) => (⟨i.val, by omega⟩ : Fin H)) := by
        ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hlt; exact ⟨⟨h.val, by omega⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; have := i.isLt; dsimp; omega
      rw [hbij, Finset.card_image_of_injective _ (fun x y hxy => Fin.ext (Fin.mk.inj hxy)),
          Finset.card_univ, Fintype.card_fin]
    omega
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (H : ℂ))
  have hmode : ∀ m : Fin H,
      ‖∑ τ : Traj H S A, (trajProb s₀ Pstar πstar.toHist τ : ℂ) * (1 - ω ^ (m.val * B τ))‖ ≤
        18 * Real.sqrt (H : ℝ) * C * p * (Real.logb 2 (1 / (2 * p)) + 3) :=
    fun m => lemma4_4_fourier_mode hH s₀ Pstar μ πstar b hcov hp0 hp1 hB_mu m
  -- Average over m = 0 .. H-1 via exact root-of-unity indicator
  have hind_eq : ((∑ τ : Traj H S A, if B τ ≠ 0 then trajProb s₀ Pstar πstar.toHist τ else 0 : ℝ) : ℂ) =
      (1 / (H : ℂ)) * ∑ m : Fin H,
        ∑ τ : Traj H S A, (trajProb s₀ Pstar πstar.toHist τ : ℂ) * (1 - ω ^ (m.val * B τ)) := by
    rw [Complex.ofReal_sum]
    have h1 : ∀ τ : Traj H S A,
        ((if B τ ≠ 0 then trajProb s₀ Pstar πstar.toHist τ else 0 : ℝ) : ℂ) =
          (trajProb s₀ Pstar πstar.toHist τ : ℂ) *
            ((1 / (H : ℂ)) * ∑ m : Fin H, (1 - ω ^ (m.val * B τ))) := by
      intro τ
      rw [← root_of_unity_indicator hH1 (hB_lt τ)]
      by_cases hne : B τ ≠ 0 <;> simp [hne]
    simp_rw [h1, ← mul_assoc, mul_comm _ (1 / (H : ℂ)), mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hnorm_lhs : ∑ τ : Traj H S A, (if B τ ≠ 0 then trajProb s₀ Pstar πstar.toHist τ else 0) =
      ‖((∑ τ : Traj H S A, if B τ ≠ 0 then trajProb s₀ Pstar πstar.toHist τ else 0 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg (fun τ _ => by split_ifs; exact trajProb_nonneg _ _ _ _; exact le_refl 0))]
  rw [hnorm_lhs, hind_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (H : ℝ)) * ‖∑ m : Fin H, ∑ τ : Traj H S A,
          (trajProb s₀ Pstar πstar.toHist τ : ℂ) * (1 - ω ^ (m.val * B τ))‖
      ≤ (1 / (H : ℝ)) * ∑ m : Fin H, ‖∑ τ : Traj H S A,
          (trajProb s₀ Pstar πstar.toHist τ : ℂ) * (1 - ω ^ (m.val * B τ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (H : ℝ)) * ∑ _m : Fin H, (18 * Real.sqrt (H : ℝ) * C * p * (Real.logb 2 (1 / (2 * p)) + 3)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => hmode m)) (by positivity)
    _ = 18 * Real.sqrt (H : ℝ) * C * p * (Real.logb 2 (1 / (2 * p)) + 3) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end

end FrontierRL.EpisodeTotal139

-- ============================================================================
-- Stage5a_MLE_Trans.lean
-- ============================================================================

namespace FrontierRL.EpisodeTotal139

open Finset
open scoped BigOperators Classical

noncomputable section

-- Section 4.1 & 4.3: Hellinger Distance, Pessimistic Exact-Reward-Consistent Transition-MLE,
-- and Lemma 4.2 (High-Probability Concentration of Confidence Set)

def hellingerSq {S : Type*} [Fintype S] (p q : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s : S, (Real.sqrt (p s) - Real.sqrt (q s)) ^ 2

lemma hellingerSq_nonneg {S : Type*} [Fintype S] (p q : S → ℝ) :
    0 ≤ hellingerSq p q := by
  unfold hellingerSq
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma one_sub_hellingerSq {S : Type*} [Fintype S] {p q : S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s : S, p s = 1)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s : S, q s = 1) :
    1 - hellingerSq p q = ∑ s : S, Real.sqrt (p s * q s) := by
  unfold hellingerSq
  have hterm : ∀ s : S,
      (Real.sqrt (p s) - Real.sqrt (q s)) ^ 2 =
        p s + q s - 2 * Real.sqrt (p s * q s) := by
    intro s
    rw [sub_sq, Real.sq_sqrt (hp s), Real.sq_sqrt (hq s), Real.sqrt_mul (hp s)]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp1, hq1, ← Finset.mul_sum]
  ring

lemma hellingerSq_le_one {S : Type*} [Fintype S] {p q : S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s : S, p s = 1)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s : S, q s = 1) :
    hellingerSq p q ≤ 1 := by
  have h1 := one_sub_hellingerSq hp hp1 hq hq1
  have hnn : 0 ≤ ∑ s : S, Real.sqrt (p s * q s) :=
    Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  linarith only [h1, hnn]

def finVar {S : Type*} [Fintype S] (p V : S → ℝ) : ℝ :=
  ∑ s : S, p s * (V s - ∑ s' : S, p s' * V s') ^ 2

lemma finVar_nonneg {S : Type*} [Fintype S] {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (V : S → ℝ) :
    0 ≤ finVar p V :=
  Finset.sum_nonneg (fun s _ => mul_nonneg (hp s) (sq_nonneg _))

lemma finVar_eq_sub_sq {S : Type*} [Fintype S] {p : S → ℝ} (hp1 : ∑ s : S, p s = 1) (V : S → ℝ) :
    finVar p V = (∑ s : S, p s * V s ^ 2) - (∑ s : S, p s * V s) ^ 2 := by
  unfold finVar
  set m := ∑ s' : S, p s' * V s'
  have hterm : ∀ s : S, p s * (V s - m) ^ 2 = p s * V s ^ 2 - 2 * m * (p s * V s) + m ^ 2 * p s :=
    fun s => by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1]
  ring

-- Hellinger-to-variance inequality (Section 4.5, Step 4)
lemma abs_expect_sub_le_hellinger {S : Type*} [Fintype S] {p q V : S → ℝ} {B : ℝ}
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s : S, p s = 1)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s : S, q s = 1)
    (hV : ∀ s, 0 ≤ V s ∧ V s ≤ B) :
    |(∑ s : S, p s * V s) - (∑ s : S, q s * V s)| ≤
      2 * Real.sqrt (2 * finVar p V * hellingerSq p q) + 2 * B * hellingerSq p q := by
  set m := ∑ s : S, p s * V s
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun s _ => mul_nonneg (hp s) (hV s).1)
  have hmB : m ≤ B := by
    calc m ≤ ∑ s : S, p s * B :=
          Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hV s).2 (hp s))
      _ = B := by rw [← Finset.sum_mul, hp1, one_mul]
  have habs_diff : ∀ s : S, |V s - m| ≤ B := by
    intro s; rw [abs_le]; constructor <;> linarith only [(hV s).1, (hV s).2, hm0, hmB]
  have hcenter : (∑ s : S, p s * V s) - (∑ s : S, q s * V s) =
      ∑ s : S, (V s - m) * (p s - q s) := by
    have h0 : ∑ s : S, m * (p s - q s) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp1, hq1, sub_self, mul_zero]
    have hsplit : ∀ s : S, (V s - m) * (p s - q s) = (p s * V s - q s * V s) - m * (p s - q s) :=
      fun s => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, h0, sub_zero]
  have hdecomp : ∀ s : S, p s - q s =
      2 * Real.sqrt (p s) * (Real.sqrt (p s) - Real.sqrt (q s)) -
        (Real.sqrt (p s) - Real.sqrt (q s)) ^ 2 := by
    intro s
    have hps := Real.sq_sqrt (hp s)
    have hqs := Real.sq_sqrt (hq s)
    nlinarith only [hps, hqs]
  have hsum_split : ∑ s : S, (V s - m) * (p s - q s) =
      2 * (∑ s : S, (Real.sqrt (p s) * (V s - m)) * (Real.sqrt (p s) - Real.sqrt (q s))) -
      (∑ s : S, (V s - m) * (Real.sqrt (p s) - Real.sqrt (q s)) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro s _
    rw [hdecomp s]; ring
  rw [hcenter, hsum_split]
  have htri := abs_sub
    (2 * ∑ s : S, (Real.sqrt (p s) * (V s - m)) * (Real.sqrt (p s) - Real.sqrt (q s)))
    (∑ s : S, (V s - m) * (Real.sqrt (p s) - Real.sqrt (q s)) ^ 2)
  have hpart1 : |2 * ∑ s : S, (Real.sqrt (p s) * (V s - m)) * (Real.sqrt (p s) - Real.sqrt (q s))| ≤
      2 * Real.sqrt (2 * finVar p V * hellingerSq p q) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s : S => Real.sqrt (p s) * (V s - m))
      (fun s : S => Real.sqrt (p s) - Real.sqrt (q s))
    have hu : ∑ s : S, (Real.sqrt (p s) * (V s - m)) ^ 2 = finVar p V := by
      unfold finVar
      apply Finset.sum_congr rfl; intro s _
      rw [mul_pow, Real.sq_sqrt (hp s)]
    have hv : ∑ s : S, (Real.sqrt (p s) - Real.sqrt (q s)) ^ 2 = 2 * hellingerSq p q := by
      unfold hellingerSq; ring
    rw [hu, hv] at hcs
    have hsq : |∑ s : S, (Real.sqrt (p s) * (V s - m)) * (Real.sqrt (p s) - Real.sqrt (q s))| ^ 2 ≤
        (Real.sqrt (2 * finVar p V * hellingerSq p q)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (finVar_nonneg hp V))
        (hellingerSq_nonneg p q))]
      linarith only [hcs]
    have hrhs_nn : 0 ≤ Real.sqrt (2 * finVar p V * hellingerSq p q) := Real.sqrt_nonneg _
    nlinarith only [hsq, abs_nonneg (∑ s : S, (Real.sqrt (p s) * (V s - m)) * (Real.sqrt (p s) - Real.sqrt (q s))), hrhs_nn]
  have hpart2 : |∑ s : S, (V s - m) * (Real.sqrt (p s) - Real.sqrt (q s)) ^ 2| ≤
      2 * B * hellingerSq p q := by
    calc |∑ s : S, (V s - m) * (Real.sqrt (p s) - Real.sqrt (q s)) ^ 2|
        ≤ ∑ s : S, |(V s - m) * (Real.sqrt (p s) - Real.sqrt (q s)) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : S, |V s - m| * (Real.sqrt (p s) - Real.sqrt (q s)) ^ 2 := by
          apply Finset.sum_congr rfl; intro s _
          rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sqrt (p s) - Real.sqrt (q s)))]
      _ ≤ ∑ s : S, B * (Real.sqrt (p s) - Real.sqrt (q s)) ^ 2 :=
          Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_right (habs_diff s) (sq_nonneg _))
      _ = 2 * B * hellingerSq p q := by rw [← Finset.mul_sum]; unfold hellingerSq; ring
  linarith only [htri, hpart1, hpart2]

-- Step Hellinger error, trajectory Hellinger sum, and transition likelihood products

def stepHellinger {H : ℕ} {S A : Type*} [Fintype S]
    (P1 P2 : TransKernel H S A) (h : Fin H) (s : S) (a : A) : ℝ :=
  hellingerSq (P1.P h s a) (P2.P h s a)

lemma stepHellinger_nonneg {H : ℕ} {S A : Type*} [Fintype S]
    (P1 P2 : TransKernel H S A) (h : Fin H) (s : S) (a : A) :
    0 ≤ stepHellinger P1 P2 h s a :=
  hellingerSq_nonneg _ _

lemma stepHellinger_le_one {H : ℕ} {S A : Type*} [Fintype S]
    (P1 P2 : TransKernel H S A) (h : Fin H) (s : S) (a : A) :
    stepHellinger P1 P2 h s a ≤ 1 :=
  hellingerSq_le_one (P1.nonneg h s a) (P1.sum_one h s a) (P2.nonneg h s a) (P2.sum_one h s a)

def trajHellingerSum {H : ℕ} {S A : Type*} [Fintype S]
    (P1 P2 : TransKernel H S A) (τ : Traj H S A) : ℝ :=
  ∑ h : Fin (H - 1),
    stepHellinger P1 P2 ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2

lemma trajHellingerSum_nonneg {H : ℕ} {S A : Type*} [Fintype S]
    (P1 P2 : TransKernel H S A) (τ : Traj H S A) :
    0 ≤ trajHellingerSum P1 P2 τ :=
  Finset.sum_nonneg (fun _ _ => stepHellinger_nonneg _ _ _ _ _)

def trajTransProd {H : ℕ} {S A : Type*} [Fintype S] (P : TransKernel H S A) (τ : Traj H S A) : ℝ :=
  ∏ h : Fin (H - 1),
    P.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 (τ ⟨h.val + 1, by omega⟩).1

lemma trajTransProd_nonneg {H : ℕ} {S A : Type*} [Fintype S] (P : TransKernel H S A) (τ : Traj H S A) :
    0 ≤ trajTransProd P τ :=
  Finset.prod_nonneg (fun _ _ => P.nonneg _ _ _ _)

def datasetTransProd {H : ℕ} {S A : Type*} [Fintype S] (P : TransKernel H S A) {n : ℕ}
    (D : Dataset H S A n) : ℝ :=
  ∏ i : Fin n, trajTransProd P (D i)

lemma datasetTransProd_nonneg {H : ℕ} {S A : Type*} [Fintype S] (P : TransKernel H S A) {n : ℕ}
    (D : Dataset H S A n) :
    0 ≤ datasetTransProd P D :=
  Finset.prod_nonneg (fun _ _ => trajTransProd_nonneg _ _)

-- Pessimistic Exact-Reward-Consistent Transition-MLE Learner (Section 4.1)

def obsRewardConsistent {H : ℕ} {S A : Type*} [Fintype S] {K_M n : ℕ}
    (M : Fin K_M → LayeredModel H S A) (obs : ObsDataset H S A n) : Finset (Fin K_M) :=
  Finset.univ.filter (fun j => ∀ i : Fin n, totalReward (M j).rew (obs i).1 = (obs i).2)

def obsConfidenceSet {H : ℕ} {S A : Type*} [Fintype S] {K_M n : ℕ}
    (M : Fin K_M → LayeredModel H S A) (β : ℝ) (obs : ObsDataset H S A n) : Finset (Fin K_M) :=
  (obsRewardConsistent M obs).filter (fun j =>
    ∀ j' ∈ obsRewardConsistent M obs,
      datasetTransProd (M j').trans (fun i => (obs i).1) ≤
        Real.exp β * datasetTransProd (M j).trans (fun i => (obs i).1))

def pessimisticVal {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {K_M n : ℕ} (s₀ : S) (M : Fin K_M → LayeredModel H S A) (β : ℝ)
    (obs : ObsDataset H S A n) (π : MarkovPolicy H S A) : ℝ :=
  if hne : (obsConfidenceSet M β obs).Nonempty then
    (obsConfidenceSet M β obs).inf' hne (fun j => J s₀ (M j) π.toHist)
  else 0

lemma pessimisticVal_le_H {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {K_M n : ℕ} (s₀ : S) (M : Fin K_M → LayeredModel H S A) (β : ℝ)
    (obs : ObsDataset H S A n) (π : MarkovPolicy H S A) :
    pessimisticVal s₀ M β obs π ≤ (H : ℝ) := by
  unfold pessimisticVal
  split_ifs with hne
  · rcases hne with ⟨j0, hj0⟩
    exact le_trans (Finset.inf'_le (fun j => J s₀ (M j) π.toHist) hj0)
      (J_le_H s₀ (M j0) π.toHist)
  · positivity

lemma exists_approx_maximin_markov {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] {K_M n : ℕ} (hn : 1 ≤ n)
    (s₀ : S) (M : Fin K_M → LayeredModel H S A) (β : ℝ) (obs : ObsDataset H S A n) :
    ∃ πhat : MarkovPolicy H S A,
      ∀ π : MarkovPolicy H S A,
        pessimisticVal s₀ M β obs π - 1 / (n : ℝ) ≤ pessimisticVal s₀ M β obs πhat := by
  let Sval : Set ℝ := Set.range (pessimisticVal s₀ M β obs)
  have hne : Sval.Nonempty := ⟨pessimisticVal s₀ M β obs uniformMarkovPolicy, uniformMarkovPolicy, rfl⟩
  have hbdd : BddAbove Sval := ⟨(H : ℝ), by rintro _ ⟨π, rfl⟩; exact pessimisticVal_le_H s₀ M β obs π⟩
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hlt : sSup Sval - 1 / (n : ℝ) < sSup Sval := by linarith only [hinv_pos]
  rcases (lt_csSup_iff hbdd hne).mp hlt with ⟨v, ⟨πhat, rfl⟩, hv⟩
  refine ⟨πhat, fun π => ?_⟩
  have hle : pessimisticVal s₀ M β obs π ≤ sSup Sval := le_csSup hbdd ⟨π, rfl⟩
  linarith only [hle, hv]

def pessimisticMLE {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] {K_M n : ℕ} (hn : 1 ≤ n)
    (s₀ : S) (M : Fin K_M → LayeredModel H S A) (β : ℝ)
    (obs : ObsDataset H S A n) : MarkovPolicy H S A :=
  Classical.choose (exists_approx_maximin_markov hn s₀ M β obs)

lemma pessimisticMLE_spec {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] {K_M n : ℕ} (hn : 1 ≤ n)
    (s₀ : S) (M : Fin K_M → LayeredModel H S A) (β : ℝ)
    (obs : ObsDataset H S A n) (π : MarkovPolicy H S A) :
    pessimisticVal s₀ M β obs π - 1 / (n : ℝ) ≤
      pessimisticVal s₀ M β obs (pessimisticMLE hn s₀ M β obs) :=
  Classical.choose_spec (exists_approx_maximin_markov hn s₀ M β obs) π

-- Recursive Hellinger MGF prefix weight (avoids 0/0 division completely!)

def prefixHellingerWeight {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P Pstar : TransKernel H S A) (μ : MarkovPolicy H S A) :
    (k : ℕ) → (k ≤ H) → (Fin k → S × A) → ℝ
  | 0, _, _ => 1
  | 1, hk, p =>
      (if (p ⟨0, Nat.zero_lt_one⟩).1 = s₀ then (1 : ℝ) else 0) *
        μ.prob ⟨0, hk⟩ (p ⟨0, Nat.zero_lt_one⟩).1 (p ⟨0, Nat.zero_lt_one⟩).2
  | m + 2, hk, p =>
      prefixHellingerWeight s₀ P Pstar μ (m + 1) (Nat.le_of_succ_le hk) (fun t => p t.castSucc) *
        Real.sqrt (P.P ⟨m, by omega⟩ (p ⟨m, by omega⟩).1 (p ⟨m, by omega⟩).2 (p (Fin.last (m + 1))).1 *
          Pstar.P ⟨m, by omega⟩ (p ⟨m, by omega⟩).1 (p ⟨m, by omega⟩).2 (p (Fin.last (m + 1))).1) *
        Real.exp (stepHellinger P Pstar ⟨m, by omega⟩ (p ⟨m, by omega⟩).1 (p ⟨m, by omega⟩).2) *
        μ.prob ⟨m + 1, hk⟩ (p (Fin.last (m + 1))).1 (p (Fin.last (m + 1))).2

lemma prefixHellingerWeight_nonneg {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P Pstar : TransKernel H S A) (μ : MarkovPolicy H S A) :
    ∀ (k : ℕ) (hk : k ≤ H) (p : Fin k → S × A), 0 ≤ prefixHellingerWeight s₀ P Pstar μ k hk p
  | 0, _, _ => zero_le_one
  | 1, _, _ => mul_nonneg (by split_ifs <;> norm_num) (μ.nonneg _ _ _)
  | m + 2, hk, p =>
      mul_nonneg (mul_nonneg (mul_nonneg
        (prefixHellingerWeight_nonneg s₀ P Pstar μ (m + 1) (Nat.le_of_succ_le hk) _)
        (Real.sqrt_nonneg _)) (Real.exp_pos _).le) (μ.nonneg _ _ _)

lemma sum_prefixHellingerWeight_le_one {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P Pstar : TransKernel H S A) (μ : MarkovPolicy H S A) :
    ∀ (k : ℕ) (hk : k ≤ H), ∑ p : Fin k → S × A, prefixHellingerWeight s₀ P Pstar μ k hk p ≤ 1
  | 0, _ => by
      have h : ∑ p : Fin 0 → S × A, prefixHellingerWeight s₀ P Pstar μ 0 (Nat.zero_le H) p = 1 := by
        rw [Fintype.sum_unique]; rfl
      exact h.le
  | 1, hk => by
      rw [← Equiv.sum_comp (finSnocEquiv (S × A) 0).symm, Fintype.sum_prod_type]
      rw [Fintype.sum_unique, Fintype.sum_prod_type]
      have hinner : ∀ s : S, ∑ a : A, prefixHellingerWeight s₀ P Pstar μ 1 hk
          ((finSnocEquiv (S × A) 0).symm (default, (s, a))) = if s = s₀ then 1 else 0 := by
        intro s
        have hterm : ∀ a : A, prefixHellingerWeight s₀ P Pstar μ 1 hk
            ((finSnocEquiv (S × A) 0).symm (default, (s, a))) =
            (if s = s₀ then (1 : ℝ) else 0) * μ.prob ⟨0, hk⟩ s a := by
          intro a; dsimp only [prefixHellingerWeight, finSnocEquiv, Equiv.coe_fn_symm_mk]
          have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = Fin.last 0 := rfl
          rw [h0, Fin.snoc_last]
        simp_rw [hterm, ← Finset.mul_sum, μ.sum_one, mul_one]
      simp_rw [hinner]
      rw [Finset.sum_eq_single s₀]
      · simp
      · intro s _ hne; exact if_neg hne
      · intro h'; exact absurd (Finset.mem_univ _) h'
  | m + 2, hk => by
      rw [← Equiv.sum_comp (finSnocEquiv (S × A) (m + 1)).symm, Fintype.sum_prod_type]
      have hstep : ∀ p : Fin (m + 1) → S × A,
          ∑ x : S × A, prefixHellingerWeight s₀ P Pstar μ (m + 2) hk
            ((finSnocEquiv (S × A) (m + 1)).symm (p, x)) ≤
          prefixHellingerWeight s₀ P Pstar μ (m + 1) (Nat.le_of_succ_le hk) p := by
        intro p
        rw [Fintype.sum_prod_type]
        let s_prev := (p (Fin.last m)).1
        let a_prev := (p (Fin.last m)).2
        have hinner : ∀ s' : S,
            ∑ a' : A, prefixHellingerWeight s₀ P Pstar μ (m + 2) hk
              ((finSnocEquiv (S × A) (m + 1)).symm (p, (s', a'))) =
            prefixHellingerWeight s₀ P Pstar μ (m + 1) (Nat.le_of_succ_le hk) p *
              Real.exp (stepHellinger P Pstar ⟨m, by omega⟩ s_prev a_prev) *
              Real.sqrt (P.P ⟨m, by omega⟩ s_prev a_prev s' * Pstar.P ⟨m, by omega⟩ s_prev a_prev s') := by
          intro s'
          have hterm : ∀ a' : A,
              prefixHellingerWeight s₀ P Pstar μ (m + 2) hk
                ((finSnocEquiv (S × A) (m + 1)).symm (p, (s', a'))) =
              (prefixHellingerWeight s₀ P Pstar μ (m + 1) (Nat.le_of_succ_le hk) p *
                Real.exp (stepHellinger P Pstar ⟨m, by omega⟩ s_prev a_prev) *
                Real.sqrt (P.P ⟨m, by omega⟩ s_prev a_prev s' * Pstar.P ⟨m, by omega⟩ s_prev a_prev s')) *
                μ.prob ⟨m + 1, hk⟩ s' a' := by
            intro a'
            dsimp only [prefixHellingerWeight, finSnocEquiv, Equiv.coe_fn_symm_mk]
            have hinit : (fun t : Fin (m + 1) => Fin.snoc (α := fun _ => S × A) p (s', a') t.castSucc) = p := by
              funext t; exact Fin.snoc_castSucc (α := fun _ => S × A) (s', a') p t
            have hprev : Fin.snoc (α := fun _ => S × A) p (s', a') ⟨m, by omega⟩ = p (Fin.last m) := by
              have : (⟨m, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc := rfl
              rw [this, Fin.snoc_castSucc]
            rw [hinit, hprev, Fin.snoc_last]; ring
          simp_rw [hterm, ← Finset.mul_sum, μ.sum_one, mul_one]
        simp_rw [hinner, ← Finset.mul_sum]
        have hhel : 1 - stepHellinger P Pstar ⟨m, by omega⟩ s_prev a_prev =
            ∑ s' : S, Real.sqrt (P.P ⟨m, by omega⟩ s_prev a_prev s' * Pstar.P ⟨m, by omega⟩ s_prev a_prev s') :=
          one_sub_hellingerSq (P.nonneg ⟨m, by omega⟩ s_prev a_prev)
            (P.sum_one ⟨m, by omega⟩ s_prev a_prev)
            (Pstar.nonneg ⟨m, by omega⟩ s_prev a_prev)
            (Pstar.sum_one ⟨m, by omega⟩ s_prev a_prev)
        rw [← hhel]
        have hle1 : Real.exp (stepHellinger P Pstar ⟨m, by omega⟩ s_prev a_prev) *
            (1 - stepHellinger P Pstar ⟨m, by omega⟩ s_prev a_prev) ≤ 1 := by
          have h1 := one_sub_le_exp_neg (stepHellinger P Pstar ⟨m, by omega⟩ s_prev a_prev)
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (stepHellinger P Pstar ⟨m, by omega⟩ s_prev a_prev)).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
          exact h2
        rw [mul_assoc]
        have hnn := prefixHellingerWeight_nonneg s₀ P Pstar μ (m + 1) (Nat.le_of_succ_le hk) p
        have hmul := mul_le_mul_of_nonneg_left hle1 hnn
        linarith only [hmul]
      exact le_trans (Finset.sum_le_sum (fun p _ => hstep p))
        (sum_prefixHellingerWeight_le_one s₀ P Pstar μ (m + 1) (Nat.le_of_succ_le hk))

lemma prefixHellingerWeight_eq_sqrt_prod {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P Pstar : TransKernel H S A) (μ : MarkovPolicy H S A) :
    ∀ (k : ℕ) (hk : k ≤ H) (p : Fin k → S × A),
      prefixHellingerWeight s₀ P Pstar μ k hk p =
        Real.sqrt (prefixProb s₀ P μ.toHist k hk p * prefixProb s₀ Pstar μ.toHist k hk p) *
          Real.exp (∑ h : Fin (k - 1),
            stepHellinger P Pstar ⟨h.val, by omega⟩ (p ⟨h.val, by omega⟩).1 (p ⟨h.val, by omega⟩).2)
  | 0, _, _ => by simp [prefixHellingerWeight, prefixProb]
  | 1, hk, p => by
      dsimp only [prefixHellingerWeight, prefixProb, MarkovPolicy.toHist]
      rw [Fin.sum_univ_zero, Real.exp_zero, mul_one, one_mul]
      have h0 : Fin.last 0 = (⟨0, Nat.zero_lt_one⟩ : Fin 1) := rfl
      rw [h0]
      have hnn : 0 ≤ (if (p ⟨0, Nat.zero_lt_one⟩).1 = s₀ then (1 : ℝ) else 0) *
          μ.prob ⟨0, hk⟩ (p ⟨0, Nat.zero_lt_one⟩).1 (p ⟨0, Nat.zero_lt_one⟩).2 :=
        mul_nonneg (by split_ifs <;> norm_num) (μ.nonneg _ _ _)
      rw [Real.sqrt_mul_self hnn]
  | m + 2, hk, p => by
      dsimp only [prefixHellingerWeight]
      rw [prefixHellingerWeight_eq_sqrt_prod s₀ P Pstar μ (m + 1) (Nat.le_of_succ_le hk)]
      have hpp1 : prefixProb s₀ P μ.toHist (m + 2) hk p =
          prefixProb s₀ P μ.toHist (m + 1) (Nat.le_of_succ_le hk) (fun t => p t.castSucc) *
            P.P ⟨m, by omega⟩ (p ⟨m, by omega⟩).1 (p ⟨m, by omega⟩).2 (p (Fin.last (m + 1))).1 *
            μ.prob ⟨m + 1, hk⟩ (p (Fin.last (m + 1))).1 (p (Fin.last (m + 1))).2 := rfl
      have hpp2 : prefixProb s₀ Pstar μ.toHist (m + 2) hk p =
          prefixProb s₀ Pstar μ.toHist (m + 1) (Nat.le_of_succ_le hk) (fun t => p t.castSucc) *
            Pstar.P ⟨m, by omega⟩ (p ⟨m, by omega⟩).1 (p ⟨m, by omega⟩).2 (p (Fin.last (m + 1))).1 *
            μ.prob ⟨m + 1, hk⟩ (p (Fin.last (m + 1))).1 (p (Fin.last (m + 1))).2 := rfl
      rw [hpp1, hpp2]
      have hsum_split : (∑ h : Fin (m + 2 - 1),
          stepHellinger P Pstar ⟨h.val, by omega⟩ (p ⟨h.val, by omega⟩).1 (p ⟨h.val, by omega⟩).2) =
          (∑ h : Fin (m + 1 - 1),
            stepHellinger P Pstar ⟨h.val, by omega⟩ (p ⟨h.val, by omega⟩).1 (p ⟨h.val, by omega⟩).2) +
          stepHellinger P Pstar ⟨m, by omega⟩ (p ⟨m, by omega⟩).1 (p ⟨m, by omega⟩).2 := by
        have hrew : m + 2 - 1 = m + 1 := by omega
        have hrew2 : m + 1 - 1 = m := by omega
        let f : Fin (m + 1) → ℝ := fun h =>
          stepHellinger P Pstar ⟨h.val, by omega⟩ (p ⟨h.val, by omega⟩).1 (p ⟨h.val, by omega⟩).2
        have h1 : (∑ h : Fin (m + 2 - 1),
            stepHellinger P Pstar ⟨h.val, by omega⟩ (p ⟨h.val, by omega⟩).1 (p ⟨h.val, by omega⟩).2) =
            ∑ h : Fin (m + 1), f h := rfl
        have h2 : (∑ h : Fin (m + 1 - 1),
            stepHellinger P Pstar ⟨h.val, by omega⟩ (p ⟨h.val, by omega⟩).1 (p ⟨h.val, by omega⟩).2) =
            ∑ h : Fin m, f h.castSucc := rfl
        rw [h1, h2, Fin.sum_univ_castSucc]; rfl
      rw [hsum_split, Real.exp_add]
      set a1 := prefixProb s₀ P μ.toHist (m + 1) (Nat.le_of_succ_le hk) (fun t => p t.castSucc)
      set a2 := prefixProb s₀ Pstar μ.toHist (m + 1) (Nat.le_of_succ_le hk) (fun t => p t.castSucc)
      set b1 := P.P ⟨m, by omega⟩ (p ⟨m, by omega⟩).1 (p ⟨m, by omega⟩).2 (p (Fin.last (m + 1))).1
      set b2 := Pstar.P ⟨m, by omega⟩ (p ⟨m, by omega⟩).1 (p ⟨m, by omega⟩).2 (p (Fin.last (m + 1))).1
      set c := μ.prob ⟨m + 1, hk⟩ (p (Fin.last (m + 1))).1 (p (Fin.last (m + 1))).2
      have ha_nn : 0 ≤ a1 * a2 := mul_nonneg (prefixProb_nonneg _ _ _ _ _ _) (prefixProb_nonneg _ _ _ _ _ _)
      have hb_nn : 0 ≤ b1 * b2 := mul_nonneg (P.nonneg _ _ _ _) (Pstar.nonneg _ _ _ _)
      have hc_nn : 0 ≤ c := μ.nonneg _ _ _
      have hprod_eq : (a1 * b1 * c) * (a2 * b2 * c) = (a1 * a2) * (b1 * b2) * (c * c) := by ring
      rw [hprod_eq, Real.sqrt_mul (mul_nonneg ha_nn hb_nn), Real.sqrt_mul ha_nn,
          Real.sqrt_mul_self hc_nn]
      have hcast : ∀ h : Fin m,
          p (⟨h.val, by omega⟩ : Fin (m + 1)).castSucc = p ⟨h.val, by omega⟩ := fun _ => rfl
      simp_rw [hcast]
      ring

lemma expect_hellinger_mgf_le_one {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P Pstar : TransKernel H S A) (μ : MarkovPolicy H S A) :
    ∑ τ : Traj H S A,
      Real.sqrt (trajProb s₀ P μ.toHist τ * trajProb s₀ Pstar μ.toHist τ) *
        Real.exp (trajHellingerSum P Pstar τ) ≤ 1 := by
  have hrew : ∀ τ : Traj H S A,
      Real.sqrt (trajProb s₀ P μ.toHist τ * trajProb s₀ Pstar μ.toHist τ) *
        Real.exp (trajHellingerSum P Pstar τ) =
      prefixHellingerWeight s₀ P Pstar μ H (le_refl H) τ := fun τ =>
    (prefixHellingerWeight_eq_sqrt_prod s₀ P Pstar μ H (le_refl H) τ).symm
  simp_rw [hrew]
  exact sum_prefixHellingerWeight_le_one s₀ P Pstar μ H (le_refl H)

lemma trajProb_mul_transProd_eq {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P Pstar : TransKernel H S A) (μ : MarkovPolicy H S A) (τ : Traj H S A) :
    trajProb s₀ Pstar μ.toHist τ * trajTransProd P τ =
      trajProb s₀ P μ.toHist τ * trajTransProd Pstar τ := by
  rw [trajProb_eq_prod, trajProb_eq_prod]
  unfold trajTransProd
  ring

lemma datasetProb_mul_transProd_eq {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P Pstar : TransKernel H S A) (μ : MarkovPolicy H S A) {n : ℕ}
    (D : Dataset H S A n) :
    datasetProb s₀ Pstar μ D * datasetTransProd P D =
      datasetProb s₀ P μ D * datasetTransProd Pstar D := by
  unfold datasetProb datasetTransProd
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  exact trajProb_mul_transProd_eq s₀ P Pstar μ (D i)

lemma trajTransProd_pos_of_trajProb_pos {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {s₀ : S} {P : TransKernel H S A} {μ : MarkovPolicy H S A} {τ : Traj H S A}
    (hpos : 0 < trajProb s₀ P μ.toHist τ) :
    0 < trajTransProd P τ := by
  by_contra hle; push_neg at hle
  have hz : trajTransProd P τ = 0 := le_antisymm hle (trajTransProd_nonneg P τ)
  rw [trajProb_eq_prod] at hpos
  unfold trajTransProd at hz
  rw [hz, mul_zero] at hpos
  exact lt_irrefl 0 hpos

lemma datasetTransProd_pos_of_datasetProb_pos {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {s₀ : S} {P : TransKernel H S A} {μ : MarkovPolicy H S A} {n : ℕ} {D : Dataset H S A n}
    (hpos : 0 < datasetProb s₀ P μ D) :
    0 < datasetTransProd P D := by
  unfold datasetTransProd
  apply Finset.prod_pos; intro i _
  have hi : 0 < trajProb s₀ P μ.toHist (D i) := by
    by_contra hle; push_neg at hle
    have hz : trajProb s₀ P μ.toHist (D i) = 0 := le_antisymm hle (trajProb_nonneg _ _ _ _)
    have : datasetProb s₀ P μ D = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    linarith only [hpos, this]
  exact trajTransProd_pos_of_trajProb_pos hi

-- Lemma 4.2: High-Probability Concentration of Confidence Set M_hat
theorem lemma4_2_mle_concentration {H : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {K_M : ℕ} (hKM : 1 ≤ K_M) (s₀ : S)
    (M : Fin K_M → LayeredModel H S A) (i_star : Fin K_M)
    (μ : MarkovPolicy H S A) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Mstar := M i_star
    let β : ℝ := Real.log (4 * (K_M : ℝ) / δ)
    let εn : ℝ := β / (n : ℝ)
    (∑ D : Dataset H S A n,
      if i_star ∈ obsConfidenceSet M β (observeDataset Mstar.rew D) ∧
         (∀ j ∈ obsConfidenceSet M β (observeDataset Mstar.rew D),
           (∑ τ : Traj H S A, if totalReward (M j).rew τ ≠ totalReward Mstar.rew τ
             then trajProb s₀ Mstar.trans μ.toHist τ else 0) ≤ εn) ∧
         (∀ j ∈ obsConfidenceSet M β (observeDataset Mstar.rew D),
           (∑ τ : Traj H S A, trajProb s₀ Mstar.trans μ.toHist τ *
             min 1 (trajHellingerSum (M j).trans Mstar.trans τ)) ≤ 5 * εn)
      then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ := by
  intro Mstar β εn
  have hKM_pos : (0 : ℝ) < K_M := by exact_mod_cast (by omega : 0 < K_M)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h4KMδ_pos : 0 < 4 * (K_M : ℝ) / δ := by positivity
  have hexp_negβ : Real.exp (-β) = δ / (4 * (K_M : ℝ)) := by
    dsimp only [β]
    rw [Real.exp_neg, Real.exp_log h4KMδ_pos, inv_div]
  have hKM_exp : (K_M : ℝ) * Real.exp (-β) = δ / 4 := by
    rw [hexp_negβ]; field_simp
  -- Four bad events B1, B2, B3, B4, each with probability ≤ δ / 4
  let B1 (D : Dataset H S A n) : Prop :=
    ∃ j : Fin K_M, Real.exp β * datasetTransProd Mstar.trans D < datasetTransProd (M j).trans D
  let rewErr (j : Fin K_M) : ℝ :=
    ∑ τ : Traj H S A, if totalReward (M j).rew τ ≠ totalReward Mstar.rew τ
      then trajProb s₀ Mstar.trans μ.toHist τ else 0
  let B2 (D : Dataset H S A n) : Prop :=
    ∃ j : Fin K_M, εn < rewErr j ∧ j ∈ obsRewardConsistent M (observeDataset Mstar.rew D)
  let B3 (D : Dataset H S A n) : Prop :=
    ∃ j : Fin K_M, Real.exp β * Real.sqrt (datasetTransProd Mstar.trans D) <
      Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) *
        Real.sqrt (datasetTransProd (M j).trans D)
  let muZ (j : Fin K_M) : ℝ :=
    ∑ τ : Traj H S A, trajProb s₀ Mstar.trans μ.toHist τ *
      min 1 (trajHellingerSum (M j).trans Mstar.trans τ)
  let B4 (D : Dataset H S A n) : Prop :=
    ∃ j : Fin K_M, (1 / 2 : ℝ) * (∑ i : Fin n, min 1 (trajHellingerSum (M j).trans Mstar.trans (D i))) + β <
      (3 / 8 : ℝ) * (n : ℝ) * muZ j
  -- Bound P(B1) ≤ δ / 4
  have hPB1 : (∑ D : Dataset H S A n, if B1 D then datasetProb s₀ Mstar.trans μ D else 0) ≤ δ / 4 := by
    have hunion : ∀ D : Dataset H S A n,
        (if B1 D then datasetProb s₀ Mstar.trans μ D else 0) ≤
        ∑ j : Fin K_M, if Real.exp β * datasetTransProd Mstar.trans D < datasetTransProd (M j).trans D
          then datasetProb s₀ Mstar.trans μ D else 0 := by
      intro D; by_cases hB : B1 D
      · rw [if_pos hB]; rcases hB with ⟨j0, hj0⟩
        have hmem := Finset.single_le_sum (s := Finset.univ)
          (f := fun j : Fin K_M => if Real.exp β * datasetTransProd Mstar.trans D < datasetTransProd (M j).trans D
            then datasetProb s₀ Mstar.trans μ D else 0)
          (fun j _ => by dsimp only; split_ifs; exact datasetProb_nonneg _ _ _ _; exact le_refl 0)
          (Finset.mem_univ j0)
        dsimp only at hmem; rw [if_pos hj0] at hmem; exact hmem
      · rw [if_neg hB]
        exact Finset.sum_nonneg (fun j _ => by split_ifs; exact datasetProb_nonneg _ _ _ _; exact le_refl 0)
    have hper_j : ∀ j : Fin K_M,
        (∑ D : Dataset H S A n, if Real.exp β * datasetTransProd Mstar.trans D < datasetTransProd (M j).trans D
          then datasetProb s₀ Mstar.trans μ D else 0) ≤ Real.exp (-β) := by
      intro j
      have hpw : ∀ D : Dataset H S A n,
          (if Real.exp β * datasetTransProd Mstar.trans D < datasetTransProd (M j).trans D
            then datasetProb s₀ Mstar.trans μ D else 0) ≤
          Real.exp (-β) * datasetProb s₀ (M j).trans μ D := by
        intro D
        by_cases hgt : Real.exp β * datasetTransProd Mstar.trans D < datasetTransProd (M j).trans D
        · rw [if_pos hgt]
          by_cases hd0 : datasetProb s₀ Mstar.trans μ D = 0
          · rw [hd0]; exact mul_nonneg (Real.exp_pos _).le (datasetProb_nonneg _ _ _ _)
          · have hd_pos : 0 < datasetProb s₀ Mstar.trans μ D :=
              lt_of_le_of_ne (datasetProb_nonneg _ _ _ _) (Ne.symm hd0)
            have htp_pos : 0 < datasetTransProd Mstar.trans D :=
              datasetTransProd_pos_of_datasetProb_pos hd_pos
            have hrel := datasetProb_mul_transProd_eq s₀ (M j).trans Mstar.trans μ D
            have h1 : Real.exp β * datasetProb s₀ Mstar.trans μ D * datasetTransProd Mstar.trans D ≤
                datasetProb s₀ Mstar.trans μ D * datasetTransProd (M j).trans D := by
              have hmul := mul_le_mul_of_nonneg_left hgt.le hd_pos.le
              linarith only [hmul]
            rw [hrel] at h1
            have h2 : Real.exp β * datasetProb s₀ Mstar.trans μ D ≤ datasetProb s₀ (M j).trans μ D :=
              le_of_mul_le_mul_right h1 htp_pos
            have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-β)).le
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h3
            exact h3
        · rw [if_neg hgt]; exact mul_nonneg (Real.exp_pos _).le (datasetProb_nonneg _ _ _ _)
      calc (∑ D : Dataset H S A n, if Real.exp β * datasetTransProd Mstar.trans D < datasetTransProd (M j).trans D
              then datasetProb s₀ Mstar.trans μ D else 0)
          ≤ ∑ D : Dataset H S A n, Real.exp (-β) * datasetProb s₀ (M j).trans μ D :=
            Finset.sum_le_sum (fun D _ => hpw D)
        _ = Real.exp (-β) := by rw [← Finset.mul_sum, sum_datasetProb_eq_one, mul_one]
    calc (∑ D : Dataset H S A n, if B1 D then datasetProb s₀ Mstar.trans μ D else 0)
        ≤ ∑ D : Dataset H S A n, ∑ j : Fin K_M,
            if Real.exp β * datasetTransProd Mstar.trans D < datasetTransProd (M j).trans D
            then datasetProb s₀ Mstar.trans μ D else 0 := Finset.sum_le_sum (fun D _ => hunion D)
      _ = ∑ j : Fin K_M, ∑ D : Dataset H S A n,
            if Real.exp β * datasetTransProd Mstar.trans D < datasetTransProd (M j).trans D
            then datasetProb s₀ Mstar.trans μ D else 0 := Finset.sum_comm
      _ ≤ ∑ _j : Fin K_M, Real.exp (-β) := Finset.sum_le_sum (fun j _ => hper_j j)
      _ = δ / 4 := by simp [Finset.sum_const, hKM_exp]
  -- Bound P(B2) ≤ δ / 4
  have hPB2 : (∑ D : Dataset H S A n, if B2 D then datasetProb s₀ Mstar.trans μ D else 0) ≤ δ / 4 := by
    have hunion : ∀ D : Dataset H S A n,
        (if B2 D then datasetProb s₀ Mstar.trans μ D else 0) ≤
        ∑ j : Fin K_M, if εn < rewErr j ∧ j ∈ obsRewardConsistent M (observeDataset Mstar.rew D)
          then datasetProb s₀ Mstar.trans μ D else 0 := by
      intro D; by_cases hB : B2 D
      · rw [if_pos hB]; rcases hB with ⟨j0, hj0⟩
        have hmem := Finset.single_le_sum (s := Finset.univ)
          (f := fun j : Fin K_M => if εn < rewErr j ∧ j ∈ obsRewardConsistent M (observeDataset Mstar.rew D)
            then datasetProb s₀ Mstar.trans μ D else 0)
          (fun j _ => by dsimp only; split_ifs; exact datasetProb_nonneg _ _ _ _; exact le_refl 0)
          (Finset.mem_univ j0)
        dsimp only at hmem; rw [if_pos hj0] at hmem; exact hmem
      · rw [if_neg hB]
        exact Finset.sum_nonneg (fun j _ => by split_ifs; exact datasetProb_nonneg _ _ _ _; exact le_refl 0)
    have hper_j : ∀ j : Fin K_M,
        (∑ D : Dataset H S A n,
          if εn < rewErr j ∧ j ∈ obsRewardConsistent M (observeDataset Mstar.rew D)
          then datasetProb s₀ Mstar.trans μ D else 0) ≤ Real.exp (-β) := by
      intro j
      by_cases hgt : εn < rewErr j
      · have hprod_eq : ∀ D : Dataset H S A n,
            (if εn < rewErr j ∧ j ∈ obsRewardConsistent M (observeDataset Mstar.rew D)
              then datasetProb s₀ Mstar.trans μ D else 0) =
            ∏ i : Fin n, (if totalReward (M j).rew (D i) = totalReward Mstar.rew (D i)
              then trajProb s₀ Mstar.trans μ.toHist (D i) else 0) := by
          intro D
          have hmem_iff : j ∈ obsRewardConsistent M (observeDataset Mstar.rew D) ↔
              ∀ i : Fin n, totalReward (M j).rew (D i) = totalReward Mstar.rew (D i) := by
            simp [obsRewardConsistent, observeDataset]
          by_cases hall : ∀ i : Fin n, totalReward (M j).rew (D i) = totalReward Mstar.rew (D i)
          · rw [if_pos ⟨hgt, hmem_iff.mpr hall⟩]; unfold datasetProb
            apply Finset.prod_congr rfl; intro i _; rw [if_pos (hall i)]
          · rw [if_neg (fun hc => hall (hmem_iff.mp hc.2))]
            push_neg at hall; rcases hall with ⟨i0, hi0⟩
            exact (Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)).symm
        simp_rw [hprod_eq]
        rw [← Fintype.prod_sum (fun (_ : Fin n) (τ : Traj H S A) =>
          if totalReward (M j).rew τ = totalReward Mstar.rew τ
          then trajProb s₀ Mstar.trans μ.toHist τ else 0)]
        have hsingle : (∑ τ : Traj H S A,
            if totalReward (M j).rew τ = totalReward Mstar.rew τ
            then trajProb s₀ Mstar.trans μ.toHist τ else 0) = 1 - rewErr j := by
          have hadd : (∑ τ : Traj H S A,
              if totalReward (M j).rew τ = totalReward Mstar.rew τ
              then trajProb s₀ Mstar.trans μ.toHist τ else 0) + rewErr j = 1 := by
            dsimp only [rewErr]
            rw [← Finset.sum_add_distrib, ← sum_trajProb_eq_one s₀ Mstar.trans μ.toHist]
            apply Finset.sum_congr rfl; intro τ _
            by_cases h : totalReward (M j).rew τ = totalReward Mstar.rew τ <;> simp [h]
          linarith only [hadd]
        simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h1sub_nn : 0 ≤ 1 - rewErr j := by
          rw [← hsingle]
          exact Finset.sum_nonneg (fun τ _ => by split_ifs; exact trajProb_nonneg _ _ _ _; exact le_refl 0)
        have hpow := pow_le_pow_left₀ h1sub_nn (one_sub_le_exp_neg (rewErr j)) n
        rw [← Real.exp_nat_mul] at hpow
        have hexp_le : (n : ℝ) * -rewErr j ≤ -β := by
          have h1 : β < (n : ℝ) * rewErr j := by
            have := (div_lt_iff₀ hn_pos).mp hgt
            linarith only [this]
          linarith only [h1]
        exact le_trans hpow (Real.exp_le_exp.mpr hexp_le)
      · have h0 : ∑ D : Dataset H S A n,
            (if εn < rewErr j ∧ j ∈ obsRewardConsistent M (observeDataset Mstar.rew D)
              then datasetProb s₀ Mstar.trans μ D else 0) = 0 := by
          apply Finset.sum_eq_zero; intro D _; rw [if_neg (fun hc => hgt hc.1)]
        rw [h0]; exact (Real.exp_pos _).le
    calc (∑ D : Dataset H S A n, if B2 D then datasetProb s₀ Mstar.trans μ D else 0)
        ≤ ∑ D : Dataset H S A n, ∑ j : Fin K_M,
            if εn < rewErr j ∧ j ∈ obsRewardConsistent M (observeDataset Mstar.rew D)
            then datasetProb s₀ Mstar.trans μ D else 0 := Finset.sum_le_sum (fun D _ => hunion D)
      _ = ∑ j : Fin K_M, ∑ D : Dataset H S A n,
            if εn < rewErr j ∧ j ∈ obsRewardConsistent M (observeDataset Mstar.rew D)
            then datasetProb s₀ Mstar.trans μ D else 0 := Finset.sum_comm
      _ ≤ ∑ _j : Fin K_M, Real.exp (-β) := Finset.sum_le_sum (fun j _ => hper_j j)
      _ = δ / 4 := by simp [Finset.sum_const, hKM_exp]
  -- Bound P(B3) ≤ δ / 4
  have hPB3 : (∑ D : Dataset H S A n, if B3 D then datasetProb s₀ Mstar.trans μ D else 0) ≤ δ / 4 := by
    have hunion : ∀ D : Dataset H S A n,
        (if B3 D then datasetProb s₀ Mstar.trans μ D else 0) ≤
        ∑ j : Fin K_M,
          if Real.exp β * Real.sqrt (datasetTransProd Mstar.trans D) <
            Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) *
              Real.sqrt (datasetTransProd (M j).trans D)
          then datasetProb s₀ Mstar.trans μ D else 0 := by
      intro D; by_cases hB : B3 D
      · rw [if_pos hB]; rcases hB with ⟨j0, hj0⟩
        have hmem := Finset.single_le_sum (s := Finset.univ)
          (f := fun j : Fin K_M =>
            if Real.exp β * Real.sqrt (datasetTransProd Mstar.trans D) <
              Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) *
                Real.sqrt (datasetTransProd (M j).trans D)
            then datasetProb s₀ Mstar.trans μ D else 0)
          (fun j _ => by dsimp only; split_ifs; exact datasetProb_nonneg _ _ _ _; exact le_refl 0)
          (Finset.mem_univ j0)
        dsimp only at hmem; rw [if_pos hj0] at hmem; exact hmem
      · rw [if_neg hB]
        exact Finset.sum_nonneg (fun j _ => by split_ifs; exact datasetProb_nonneg _ _ _ _; exact le_refl 0)
    have hper_j : ∀ j : Fin K_M,
        (∑ D : Dataset H S A n,
          if Real.exp β * Real.sqrt (datasetTransProd Mstar.trans D) <
            Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) *
              Real.sqrt (datasetTransProd (M j).trans D)
          then datasetProb s₀ Mstar.trans μ D else 0) ≤ Real.exp (-β) := by
      intro j
      have hpw : ∀ D : Dataset H S A n,
          (if Real.exp β * Real.sqrt (datasetTransProd Mstar.trans D) <
              Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) *
                Real.sqrt (datasetTransProd (M j).trans D)
            then datasetProb s₀ Mstar.trans μ D else 0) ≤
          Real.exp (-β) *
            ∏ i : Fin n, (Real.sqrt (trajProb s₀ (M j).trans μ.toHist (D i) *
              trajProb s₀ Mstar.trans μ.toHist (D i)) *
              Real.exp (trajHellingerSum (M j).trans Mstar.trans (D i))) := by
        intro D
        have hprod_id : (∏ i : Fin n, (Real.sqrt (trajProb s₀ (M j).trans μ.toHist (D i) *
              trajProb s₀ Mstar.trans μ.toHist (D i)) *
              Real.exp (trajHellingerSum (M j).trans Mstar.trans (D i)))) =
            Real.sqrt (datasetProb s₀ (M j).trans μ D * datasetProb s₀ Mstar.trans μ D) *
              Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum]
          congr 1
          unfold datasetProb
          rw [← Finset.prod_mul_distrib]
          have hsq : (∏ i : Fin n, Real.sqrt (trajProb s₀ (M j).trans μ.toHist (D i) *
              trajProb s₀ Mstar.trans μ.toHist (D i))) ^ 2 =
              ∏ i : Fin n, (trajProb s₀ (M j).trans μ.toHist (D i) *
                trajProb s₀ Mstar.trans μ.toHist (D i)) := by
            rw [← Finset.prod_pow]
            apply Finset.prod_congr rfl; intro i _
            exact Real.sq_sqrt (mul_nonneg (trajProb_nonneg _ _ _ _) (trajProb_nonneg _ _ _ _))
          have hnn : 0 ≤ ∏ i : Fin n, Real.sqrt (trajProb s₀ (M j).trans μ.toHist (D i) *
              trajProb s₀ Mstar.trans μ.toHist (D i)) :=
            Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
          rw [← hsq, Real.sqrt_sq hnn]
        rw [hprod_id]
        by_cases hgt : Real.exp β * Real.sqrt (datasetTransProd Mstar.trans D) <
            Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) *
              Real.sqrt (datasetTransProd (M j).trans D)
        · rw [if_pos hgt]
          by_cases hd0 : datasetProb s₀ Mstar.trans μ D = 0
          · rw [hd0]; positivity
          · have hd_pos : 0 < datasetProb s₀ Mstar.trans μ D :=
              lt_of_le_of_ne (datasetProb_nonneg _ _ _ _) (Ne.symm hd0)
            have htp_pos : 0 < datasetTransProd Mstar.trans D :=
              datasetTransProd_pos_of_datasetProb_pos hd_pos
            have hsq_rel : datasetProb s₀ Mstar.trans μ D * Real.sqrt (datasetTransProd (M j).trans D) =
                Real.sqrt (datasetProb s₀ (M j).trans μ D * datasetProb s₀ Mstar.trans μ D) *
                  Real.sqrt (datasetTransProd Mstar.trans D) := by
              have hrel := datasetProb_mul_transProd_eq s₀ (M j).trans Mstar.trans μ D
              have hsq1 : (datasetProb s₀ Mstar.trans μ D * Real.sqrt (datasetTransProd (M j).trans D)) ^ 2 =
                  (Real.sqrt (datasetProb s₀ (M j).trans μ D * datasetProb s₀ Mstar.trans μ D) *
                    Real.sqrt (datasetTransProd Mstar.trans D)) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (datasetTransProd_nonneg _ _),
                    Real.sq_sqrt (mul_nonneg (datasetProb_nonneg _ _ _ _) hd_pos.le),
                    Real.sq_sqrt htp_pos.le]
                calc datasetProb s₀ Mstar.trans μ D ^ 2 * datasetTransProd (M j).trans D
                    = datasetProb s₀ Mstar.trans μ D * (datasetProb s₀ Mstar.trans μ D * datasetTransProd (M j).trans D) := by ring
                  _ = datasetProb s₀ Mstar.trans μ D * (datasetProb s₀ (M j).trans μ D * datasetTransProd Mstar.trans D) := by rw [hrel]
                  _ = datasetProb s₀ (M j).trans μ D * datasetProb s₀ Mstar.trans μ D * datasetTransProd Mstar.trans D := by ring
              have hnn1 : 0 ≤ datasetProb s₀ Mstar.trans μ D * Real.sqrt (datasetTransProd (M j).trans D) := by positivity
              have hnn2 : 0 ≤ Real.sqrt (datasetProb s₀ (M j).trans μ D * datasetProb s₀ Mstar.trans μ D) *
                  Real.sqrt (datasetTransProd Mstar.trans D) := by positivity
              nlinarith only [hsq1, hnn1, hnn2]
            have h1 : Real.exp β * datasetProb s₀ Mstar.trans μ D * Real.sqrt (datasetTransProd Mstar.trans D) ≤
                Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) *
                  (datasetProb s₀ Mstar.trans μ D * Real.sqrt (datasetTransProd (M j).trans D)) := by
              have hmul := mul_le_mul_of_nonneg_left hgt.le hd_pos.le
              linarith only [hmul]
            rw [hsq_rel] at h1
            have h1' : (Real.exp β * datasetProb s₀ Mstar.trans μ D) * Real.sqrt (datasetTransProd Mstar.trans D) ≤
                (Real.sqrt (datasetProb s₀ (M j).trans μ D * datasetProb s₀ Mstar.trans μ D) *
                  Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i))) *
                Real.sqrt (datasetTransProd Mstar.trans D) := by linarith only [h1]
            have h2 := le_of_mul_le_mul_right h1' (Real.sqrt_pos.mpr htp_pos)
            have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-β)).le
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h3
            exact h3
        · rw [if_neg hgt]; positivity
      calc (∑ D : Dataset H S A n,
            if Real.exp β * Real.sqrt (datasetTransProd Mstar.trans D) <
              Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) *
                Real.sqrt (datasetTransProd (M j).trans D)
            then datasetProb s₀ Mstar.trans μ D else 0)
          ≤ ∑ D : Dataset H S A n, Real.exp (-β) *
              ∏ i : Fin n, (Real.sqrt (trajProb s₀ (M j).trans μ.toHist (D i) *
                trajProb s₀ Mstar.trans μ.toHist (D i)) *
                Real.exp (trajHellingerSum (M j).trans Mstar.trans (D i))) :=
            Finset.sum_le_sum (fun D _ => hpw D)
        _ = Real.exp (-β) * ∏ _i : Fin n, ∑ τ : Traj H S A,
              Real.sqrt (trajProb s₀ (M j).trans μ.toHist τ * trajProb s₀ Mstar.trans μ.toHist τ) *
                Real.exp (trajHellingerSum (M j).trans Mstar.trans τ) := by
            rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin n) (τ : Traj H S A) =>
              Real.sqrt (trajProb s₀ (M j).trans μ.toHist τ * trajProb s₀ Mstar.trans μ.toHist τ) *
                Real.exp (trajHellingerSum (M j).trans Mstar.trans τ))]
        _ ≤ Real.exp (-β) * ∏ _i : Fin n, (1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            exact Finset.prod_le_prod
              (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
              (fun _ _ => expect_hellinger_mgf_le_one s₀ (M j).trans Mstar.trans μ)
        _ = Real.exp (-β) := by simp
    calc (∑ D : Dataset H S A n, if B3 D then datasetProb s₀ Mstar.trans μ D else 0)
        ≤ ∑ D : Dataset H S A n, ∑ j : Fin K_M,
            if Real.exp β * Real.sqrt (datasetTransProd Mstar.trans D) <
              Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) *
                Real.sqrt (datasetTransProd (M j).trans D)
            then datasetProb s₀ Mstar.trans μ D else 0 := Finset.sum_le_sum (fun D _ => hunion D)
      _ = ∑ j : Fin K_M, ∑ D : Dataset H S A n,
            if Real.exp β * Real.sqrt (datasetTransProd Mstar.trans D) <
              Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) *
                Real.sqrt (datasetTransProd (M j).trans D)
            then datasetProb s₀ Mstar.trans μ D else 0 := Finset.sum_comm
      _ ≤ ∑ _j : Fin K_M, Real.exp (-β) := Finset.sum_le_sum (fun j _ => hper_j j)
      _ = δ / 4 := by simp [Finset.sum_const, hKM_exp]
  -- Bound P(B4) ≤ δ / 4
  have hPB4 : (∑ D : Dataset H S A n, if B4 D then datasetProb s₀ Mstar.trans μ D else 0) ≤ δ / 4 := by
    have hunion : ∀ D : Dataset H S A n,
        (if B4 D then datasetProb s₀ Mstar.trans μ D else 0) ≤
        ∑ j : Fin K_M,
          if (1 / 2 : ℝ) * (∑ i : Fin n, min 1 (trajHellingerSum (M j).trans Mstar.trans (D i))) + β <
            (3 / 8 : ℝ) * (n : ℝ) * muZ j
          then datasetProb s₀ Mstar.trans μ D else 0 := by
      intro D; by_cases hB : B4 D
      · rw [if_pos hB]; rcases hB with ⟨j0, hj0⟩
        have hmem := Finset.single_le_sum (s := Finset.univ)
          (f := fun j : Fin K_M =>
            if (1 / 2 : ℝ) * (∑ i : Fin n, min 1 (trajHellingerSum (M j).trans Mstar.trans (D i))) + β <
              (3 / 8 : ℝ) * (n : ℝ) * muZ j
            then datasetProb s₀ Mstar.trans μ D else 0)
          (fun j _ => by dsimp only; split_ifs; exact datasetProb_nonneg _ _ _ _; exact le_refl 0)
          (Finset.mem_univ j0)
        dsimp only at hmem; rw [if_pos hj0] at hmem; exact hmem
      · rw [if_neg hB]
        exact Finset.sum_nonneg (fun j _ => by split_ifs; exact datasetProb_nonneg _ _ _ _; exact le_refl 0)
    have hper_j : ∀ j : Fin K_M,
        (∑ D : Dataset H S A n,
          if (1 / 2 : ℝ) * (∑ i : Fin n, min 1 (trajHellingerSum (M j).trans Mstar.trans (D i))) + β <
            (3 / 8 : ℝ) * (n : ℝ) * muZ j
          then datasetProb s₀ Mstar.trans μ D else 0) ≤ Real.exp (-β) := by
      intro j
      have hpw : ∀ D : Dataset H S A n,
          (if (1 / 2 : ℝ) * (∑ i : Fin n, min 1 (trajHellingerSum (M j).trans Mstar.trans (D i))) + β <
              (3 / 8 : ℝ) * (n : ℝ) * muZ j
            then datasetProb s₀ Mstar.trans μ D else 0) ≤
          Real.exp (-β) *
            ∏ i : Fin n, (trajProb s₀ Mstar.trans μ.toHist (D i) *
              Real.exp ((3 / 8 : ℝ) * muZ j - (1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans (D i)))) := by
        intro D
        have hprod_id : (∏ i : Fin n, (trajProb s₀ Mstar.trans μ.toHist (D i) *
              Real.exp ((3 / 8 : ℝ) * muZ j - (1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans (D i))))) =
            datasetProb s₀ Mstar.trans μ D *
              Real.exp ((3 / 8 : ℝ) * (n : ℝ) * muZ j -
                (1 / 2 : ℝ) * ∑ i : Fin n, min 1 (trajHellingerSum (M j).trans Mstar.trans (D i))) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum]; unfold datasetProb; congr 2
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]; ring
        rw [hprod_id]
        by_cases hgt : (1 / 2 : ℝ) * (∑ i : Fin n, min 1 (trajHellingerSum (M j).trans Mstar.trans (D i))) + β <
            (3 / 8 : ℝ) * (n : ℝ) * muZ j
        · rw [if_pos hgt, ← mul_assoc, mul_comm (Real.exp (-β)), mul_assoc, ← Real.exp_add]
          have hge1 : 1 ≤ Real.exp (-β + ((3 / 8 : ℝ) * (n : ℝ) * muZ j -
              (1 / 2 : ℝ) * ∑ i : Fin n, min 1 (trajHellingerSum (M j).trans Mstar.trans (D i)))) :=
            Real.one_le_exp (by linarith only [hgt])
          have hmul := mul_le_mul_of_nonneg_left hge1 (datasetProb_nonneg s₀ Mstar.trans μ D)
          linarith only [hmul]
        · rw [if_neg hgt]
          exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (datasetProb_nonneg _ _ _ _) (Real.exp_pos _).le)
      have hsingle : (∑ τ : Traj H S A, trajProb s₀ Mstar.trans μ.toHist τ *
          Real.exp ((3 / 8 : ℝ) * muZ j - (1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ))) ≤ 1 := by
        have h1 : ∀ τ : Traj H S A,
            Real.exp (-(1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ)) ≤
              1 - (3 / 8 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ) := by
          intro τ
          have hz0 : 0 ≤ min 1 (trajHellingerSum (M j).trans Mstar.trans τ) :=
            le_min zero_le_one (trajHellingerSum_nonneg _ _ _)
          have hz1 : min 1 (trajHellingerSum (M j).trans Mstar.trans τ) ≤ 1 := min_le_left _ _
          have he := exp_neg_half_mul_le hz0 hz1
          have heq : -min 1 (trajHellingerSum (M j).trans Mstar.trans τ) / 2 =
              -(1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ) := by ring
          rw [heq] at he; exact he
        have h2 : (∑ τ : Traj H S A, trajProb s₀ Mstar.trans μ.toHist τ *
            Real.exp (-(1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ))) ≤
            Real.exp (-(3 / 8 : ℝ) * muZ j) := by
          calc ∑ τ : Traj H S A, trajProb s₀ Mstar.trans μ.toHist τ *
                  Real.exp (-(1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ))
              ≤ ∑ τ : Traj H S A, trajProb s₀ Mstar.trans μ.toHist τ *
                  (1 - (3 / 8 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ)) :=
                Finset.sum_le_sum (fun τ _ => mul_le_mul_of_nonneg_left (h1 τ) (trajProb_nonneg _ _ _ _))
            _ = 1 - (3 / 8 : ℝ) * muZ j := by
                have hsplit : ∀ τ : Traj H S A,
                    trajProb s₀ Mstar.trans μ.toHist τ *
                      (1 - (3 / 8 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ)) =
                    trajProb s₀ Mstar.trans μ.toHist τ -
                      (3 / 8 : ℝ) * (trajProb s₀ Mstar.trans μ.toHist τ *
                        min 1 (trajHellingerSum (M j).trans Mstar.trans τ)) := fun _ => by ring
                simp_rw [hsplit, Finset.sum_sub_distrib, sum_trajProb_eq_one, ← Finset.mul_sum]; rfl
            _ ≤ Real.exp (-(3 / 8 : ℝ) * muZ j) := by
                have := one_sub_le_exp_neg ((3 / 8 : ℝ) * muZ j)
                have heq : -((3 / 8 : ℝ) * muZ j) = -(3 / 8 : ℝ) * muZ j := by ring
                rwa [heq] at this
        have hfac : ∀ τ : Traj H S A,
            trajProb s₀ Mstar.trans μ.toHist τ *
              Real.exp ((3 / 8 : ℝ) * muZ j - (1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ)) =
            Real.exp ((3 / 8 : ℝ) * muZ j) *
              (trajProb s₀ Mstar.trans μ.toHist τ *
                Real.exp (-(1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ))) := by
          intro τ
          have heq : (3 / 8 : ℝ) * muZ j - (1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ) =
              (3 / 8 : ℝ) * muZ j + -(1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ) := by ring
          rw [heq, Real.exp_add]; ring
        simp_rw [hfac, ← Finset.mul_sum]
        have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ((3 / 8 : ℝ) * muZ j)).le
        rw [← Real.exp_add] at hmul
        have h0 : (3 / 8 : ℝ) * muZ j + -(3 / 8 : ℝ) * muZ j = 0 := by ring
        rw [h0, Real.exp_zero] at hmul; exact hmul
      calc (∑ D : Dataset H S A n,
            if (1 / 2 : ℝ) * (∑ i : Fin n, min 1 (trajHellingerSum (M j).trans Mstar.trans (D i))) + β <
              (3 / 8 : ℝ) * (n : ℝ) * muZ j
            then datasetProb s₀ Mstar.trans μ D else 0)
          ≤ ∑ D : Dataset H S A n, Real.exp (-β) *
              ∏ i : Fin n, (trajProb s₀ Mstar.trans μ.toHist (D i) *
                Real.exp ((3 / 8 : ℝ) * muZ j - (1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans (D i)))) :=
            Finset.sum_le_sum (fun D _ => hpw D)
        _ = Real.exp (-β) * ∏ _i : Fin n, ∑ τ : Traj H S A,
              trajProb s₀ Mstar.trans μ.toHist τ *
                Real.exp ((3 / 8 : ℝ) * muZ j - (1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ)) := by
            rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin n) (τ : Traj H S A) =>
              trajProb s₀ Mstar.trans μ.toHist τ *
                Real.exp ((3 / 8 : ℝ) * muZ j - (1 / 2 : ℝ) * min 1 (trajHellingerSum (M j).trans Mstar.trans τ)))]
        _ ≤ Real.exp (-β) * ∏ _i : Fin n, (1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            exact Finset.prod_le_prod
              (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_nonneg (trajProb_nonneg _ _ _ _) (Real.exp_pos _).le))
              (fun _ _ => hsingle)
        _ = Real.exp (-β) := by simp
    calc (∑ D : Dataset H S A n, if B4 D then datasetProb s₀ Mstar.trans μ D else 0)
        ≤ ∑ D : Dataset H S A n, ∑ j : Fin K_M,
            if (1 / 2 : ℝ) * (∑ i : Fin n, min 1 (trajHellingerSum (M j).trans Mstar.trans (D i))) + β <
              (3 / 8 : ℝ) * (n : ℝ) * muZ j
            then datasetProb s₀ Mstar.trans μ D else 0 := Finset.sum_le_sum (fun D _ => hunion D)
      _ = ∑ j : Fin K_M, ∑ D : Dataset H S A n,
            if (1 / 2 : ℝ) * (∑ i : Fin n, min 1 (trajHellingerSum (M j).trans Mstar.trans (D i))) + β <
              (3 / 8 : ℝ) * (n : ℝ) * muZ j
            then datasetProb s₀ Mstar.trans μ D else 0 := Finset.sum_comm
      _ ≤ ∑ _j : Fin K_M, Real.exp (-β) := Finset.sum_le_sum (fun j _ => hper_j j)
      _ = δ / 4 := by simp [Finset.sum_const, hKM_exp]
  -- On ¬(B1 ∨ B2 ∨ B3 ∨ B4) ∧ datasetProb > 0, all three properties hold!
  have hgood_imp : ∀ D : Dataset H S A n,
      0 < datasetProb s₀ Mstar.trans μ D →
      ¬ B1 D → ¬ B2 D → ¬ B3 D → ¬ B4 D →
      i_star ∈ obsConfidenceSet M β (observeDataset Mstar.rew D) ∧
      (∀ j ∈ obsConfidenceSet M β (observeDataset Mstar.rew D), rewErr j ≤ εn) ∧
      (∀ j ∈ obsConfidenceSet M β (observeDataset Mstar.rew D), muZ j ≤ 5 * εn) := by
    intro D hd_pos h1 h2 h3 h4
    have htp_pos : 0 < datasetTransProd Mstar.trans D := datasetTransProd_pos_of_datasetProb_pos hd_pos
    have h1' : ∀ j : Fin K_M, datasetTransProd (M j).trans D ≤ Real.exp β * datasetTransProd Mstar.trans D := by
      intro j; by_contra hlt; push_neg at hlt; exact h1 ⟨j, hlt⟩
    have h2' : ∀ j : Fin K_M, j ∈ obsRewardConsistent M (observeDataset Mstar.rew D) → rewErr j ≤ εn := by
      intro j hj; by_contra hlt; push_neg at hlt; exact h2 ⟨j, hlt, hj⟩
    have h3' : ∀ j : Fin K_M,
        Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) *
          Real.sqrt (datasetTransProd (M j).trans D) ≤
        Real.exp β * Real.sqrt (datasetTransProd Mstar.trans D) := by
      intro j; by_contra hlt; push_neg at hlt; exact h3 ⟨j, hlt⟩
    have h4' : ∀ j : Fin K_M,
        (3 / 8 : ℝ) * (n : ℝ) * muZ j ≤
          (1 / 2 : ℝ) * (∑ i : Fin n, min 1 (trajHellingerSum (M j).trans Mstar.trans (D i))) + β := by
      intro j; by_contra hlt; push_neg at hlt; exact h4 ⟨j, hlt⟩
    have hi_rew : i_star ∈ obsRewardConsistent M (observeDataset Mstar.rew D) := by
      simp [obsRewardConsistent, observeDataset, Mstar]
    have hi_conf : i_star ∈ obsConfidenceSet M β (observeDataset Mstar.rew D) := by
      unfold obsConfidenceSet; rw [Finset.mem_filter]
      refine ⟨hi_rew, fun j' _ => h1' j'⟩
    refine ⟨hi_conf, fun j hj => h2' j (Finset.mem_filter.mp hj).1, fun j hj => ?_⟩
    have hconf_j := (Finset.mem_filter.mp hj).2 i_star hi_rew
    dsimp only [observeDataset] at hconf_j
    have htp_j_pos : 0 < datasetTransProd (M j).trans D := by
      by_contra hle; push_neg at hle
      have hz : datasetTransProd (M j).trans D = 0 := le_antisymm hle (datasetTransProd_nonneg _ _)
      rw [hz, mul_zero] at hconf_j
      linarith only [htp_pos, hconf_j]
    have hsqrt_le : Real.sqrt (datasetTransProd Mstar.trans D) ≤
        Real.exp (β / 2) * Real.sqrt (datasetTransProd (M j).trans D) := by
      have hsq : Real.sqrt (datasetTransProd Mstar.trans D) ^ 2 ≤
          (Real.exp (β / 2) * Real.sqrt (datasetTransProd (M j).trans D)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt htp_pos.le, Real.sq_sqrt htp_j_pos.le, ← Real.exp_nat_mul]
        have h2b : (2 : ℕ) * (β / 2) = β := by push_cast; ring
        rw [h2b]; exact hconf_j
      have hnn1 := Real.sqrt_nonneg (datasetTransProd Mstar.trans D)
      have hnn2 : 0 ≤ Real.exp (β / 2) * Real.sqrt (datasetTransProd (M j).trans D) := by positivity
      nlinarith only [hsq, hnn1, hnn2]
    have hW_exp : Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) ≤
        Real.exp ((3 / 2 : ℝ) * β) := by
      have hmul : Real.exp (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) *
          Real.sqrt (datasetTransProd (M j).trans D) ≤
          Real.exp ((3 / 2 : ℝ) * β) * Real.sqrt (datasetTransProd (M j).trans D) := by
        have hstep := le_trans (h3' j) (mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos β).le)
        rw [← mul_assoc, ← Real.exp_add] at hstep
        have heq : β + β / 2 = (3 / 2 : ℝ) * β := by ring
        rwa [heq] at hstep
      exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr htp_j_pos)
    have hW_sum : (∑ i : Fin n, trajHellingerSum (M j).trans Mstar.trans (D i)) ≤ (3 / 2 : ℝ) * β :=
      Real.exp_le_exp.mp hW_exp
    have hZ_sum : (∑ i : Fin n, min 1 (trajHellingerSum (M j).trans Mstar.trans (D i))) ≤ (3 / 2 : ℝ) * β :=
      le_trans (Finset.sum_le_sum (fun i _ => min_le_right _ _)) hW_sum
    have hmu_le : (3 / 8 : ℝ) * (n : ℝ) * muZ j ≤ (7 / 4 : ℝ) * β := by
      linarith only [h4' j, hZ_sum]
    have hβ_pos : 0 ≤ β := by
      have hKM_ge1 : (1 : ℝ) ≤ (K_M : ℝ) := by exact_mod_cast hKM
      dsimp only [β]; apply Real.log_nonneg; rw [one_le_div hδ0]; linarith only [hKM_ge1, hδ1]
    have hfinal : muZ j ≤ (14 / 3 : ℝ) * εn := by
      dsimp only [εn]
      rw [mul_div_assoc', le_div_iff₀ hn_pos]
      nlinarith only [hmu_le]
    have hεn_nn : 0 ≤ εn := div_nonneg hβ_pos hn_pos.le
    linarith only [hfinal, hεn_nn]
  -- Combine via union bound: P(Good) ≥ 1 - P(B1) - P(B2) - P(B3) - P(B4) ≥ 1 - δ
  have hpoint : ∀ D : Dataset H S A n,
      datasetProb s₀ Mstar.trans μ D ≤
        (if i_star ∈ obsConfidenceSet M β (observeDataset Mstar.rew D) ∧
           (∀ j ∈ obsConfidenceSet M β (observeDataset Mstar.rew D), rewErr j ≤ εn) ∧
           (∀ j ∈ obsConfidenceSet M β (observeDataset Mstar.rew D), muZ j ≤ 5 * εn)
         then datasetProb s₀ Mstar.trans μ D else 0) +
        (if B1 D then datasetProb s₀ Mstar.trans μ D else 0) +
        (if B2 D then datasetProb s₀ Mstar.trans μ D else 0) +
        (if B3 D then datasetProb s₀ Mstar.trans μ D else 0) +
        (if B4 D then datasetProb s₀ Mstar.trans μ D else 0) := by
    intro D
    have hnn := datasetProb_nonneg s₀ Mstar.trans μ D
    by_cases hd0 : datasetProb s₀ Mstar.trans μ D = 0
    · simp [hd0]
    · have hd_pos : 0 < datasetProb s₀ Mstar.trans μ D := lt_of_le_of_ne hnn (Ne.symm hd0)
      by_cases h1 : B1 D
      · rw [if_pos h1]; split_ifs <;> linarith only [hnn]
      · by_cases h2 : B2 D
        · rw [if_pos h2]; split_ifs <;> linarith only [hnn]
        · by_cases h3 : B3 D
          · rw [if_pos h3]; split_ifs <;> linarith only [hnn]
          · by_cases h4 : B4 D
            · rw [if_pos h4]; split_ifs <;> linarith only [hnn]
            · rw [if_pos (hgood_imp D hd_pos h1 h2 h3 h4), if_neg h1, if_neg h2, if_neg h3, if_neg h4]
              linarith only []
  have hsum := Finset.sum_le_sum (fun D (_ : D ∈ Finset.univ) => hpoint D)
  simp only [sum_datasetProb_eq_one, Finset.sum_add_distrib] at hsum
  linarith only [hsum, hPB1, hPB2, hPB3, hPB4]

-- Section 4.5: Lemma 4.5 (Variance-Aware Stopped Transition-Error Bound)

-- Exponential survival potential U_k^μ(s) = E_{P*, μ}[exp(-∑_{t=k}^{H-2} d_t) | s_k = s]
def survValAt {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (d : Fin H → S → A → ℝ) (μ : MarkovPolicy H S A) :
    ℕ → S → ℝ
  | k, s =>
    if hk : k + 1 < H then
      ∑ a : A, μ.prob ⟨k, by omega⟩ s a * Real.exp (-d ⟨k, by omega⟩ s a) *
        ∑ s' : S, P.P ⟨k, by omega⟩ s a s' * survValAt P d μ (k + 1) s'
    else 1
termination_by k => H - k

lemma survValAt_eq {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (d : Fin H → S → A → ℝ) (μ : MarkovPolicy H S A)
    {k : ℕ} (hk : k + 1 < H) (s : S) :
    survValAt P d μ k s =
      ∑ a : A, μ.prob ⟨k, by omega⟩ s a * Real.exp (-d ⟨k, by omega⟩ s a) *
        ∑ s' : S, P.P ⟨k, by omega⟩ s a s' * survValAt P d μ (k + 1) s' := by
  rw [survValAt]; simp [hk]

lemma survValAt_ge {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (d : Fin H → S → A → ℝ) (μ : MarkovPolicy H S A)
    {k : ℕ} (hk : H ≤ k + 1) (s : S) :
    survValAt P d μ k s = 1 := by
  rw [survValAt]; simp [Nat.not_lt.mpr hk]

lemma survValAt_bounds {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (d : Fin H → S → A → ℝ) (μ : MarkovPolicy H S A)
    (hd : ∀ h s a, 0 ≤ d h s a) :
    ∀ (k : ℕ) (s : S), 0 ≤ survValAt P d μ k s ∧ survValAt P d μ k s ≤ 1 := by
  intro k
  induction hm : H - k generalizing k with
  | zero => intro s; rw [survValAt_ge P d μ (by omega)]; exact ⟨zero_le_one, le_refl 1⟩
  | succ m ih =>
    intro s
    by_cases hk : k + 1 < H
    · rw [survValAt_eq P d μ hk]
      have ih1 := ih (k + 1) (by omega)
      constructor
      · apply Finset.sum_nonneg; intro a _
        apply mul_nonneg (mul_nonneg (μ.nonneg _ _ _) (Real.exp_pos _).le)
        exact Finset.sum_nonneg (fun s' _ => mul_nonneg (P.nonneg _ _ _ _) (ih1 s').1)
      · calc ∑ a : A, μ.prob ⟨k, by omega⟩ s a * Real.exp (-d ⟨k, by omega⟩ s a) *
                ∑ s' : S, P.P ⟨k, by omega⟩ s a s' * survValAt P d μ (k + 1) s'
            ≤ ∑ a : A, μ.prob ⟨k, by omega⟩ s a * 1 * 1 := by
              apply Finset.sum_le_sum; intro a _
              have hexp : Real.exp (-d ⟨k, by omega⟩ s a) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by linarith only [hd ⟨k, by omega⟩ s a])
              have hinner : ∑ s' : S, P.P ⟨k, by omega⟩ s a s' * survValAt P d μ (k + 1) s' ≤ 1 := by
                calc ∑ s' : S, P.P ⟨k, by omega⟩ s a s' * survValAt P d μ (k + 1) s'
                    ≤ ∑ s' : S, P.P ⟨k, by omega⟩ s a s' * 1 :=
                      Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (ih1 s').2 (P.nonneg _ _ _ _))
                  _ = 1 := by simp [P.sum_one]
              have hinner_nn : 0 ≤ ∑ s' : S, P.P ⟨k, by omega⟩ s a s' * survValAt P d μ (k + 1) s' :=
                Finset.sum_nonneg (fun s' _ => mul_nonneg (P.nonneg _ _ _ _) (ih1 s').1)
              have h1 := mul_le_mul_of_nonneg_left hexp (μ.nonneg ⟨k, by omega⟩ s a)
              exact mul_le_mul h1 hinner hinner_nn (mul_nonneg (μ.nonneg _ _ _) zero_le_one)
          _ = 1 := by simp [μ.sum_one]
    · rw [survValAt_ge P d μ (by omega)]; exact ⟨zero_le_one, le_refl 1⟩

-- Tail survival conditional expectation for ANY prefix-measurable weight g
lemma survValAt_tail_expect {H : ℕ} (hH : 1 ≤ H) {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (s₀ : S) (P : TransKernel H S A) (d : Fin H → S → A → ℝ) (μ : MarkovPolicy H S A) :
    ∀ (k : ℕ) (hk : k < H) (g : (Fin (k + 1) → S × A) → ℝ),
      (∀ p₁ p₂ : Fin (k + 1) → S × A,
        (∀ t : Fin k, p₁ t.castSucc = p₂ t.castSucc) → (p₁ (Fin.last k)).1 = (p₂ (Fin.last k)).1 → g p₁ = g p₂) →
      ∑ τ : Traj H S A, trajProb s₀ P μ.toHist τ *
          (g (trajPrefix (k + 1) hk τ) *
            Real.exp (-∑ h : Fin (H - 1), if k ≤ h.val then d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0)) =
      ∑ τ : Traj H S A, trajProb s₀ P μ.toHist τ *
          (g (trajPrefix (k + 1) hk τ) * survValAt P d μ k (τ ⟨k, hk⟩).1) := by
  intro k
  induction hm : H - 1 - k generalizing k with
  | zero =>
    intro hk g _
    have hk_eq : k = H - 1 := by omega
    apply Finset.sum_congr rfl; intro τ _
    rw [survValAt_ge P d μ (by omega)]
    have hsum0 : (∑ h : Fin (H - 1), if k ≤ h.val then d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0) = 0 :=
      Finset.sum_eq_zero (fun h _ => if_neg (by omega))
    rw [hsum0, neg_zero, Real.exp_zero]
  | succ m ih =>
    intro hk g hg_state
    have hk1 : k + 1 < H := by omega
    -- Factor out exp(-d_k) and use IH at k + 1!
    let g1 : (Fin (k + 2) → S × A) → ℝ := fun p =>
      g (fun t => p t.castSucc) * Real.exp (-d ⟨k, hk⟩ (p ⟨k, by omega⟩).1 (p ⟨k, by omega⟩).2)
    have hg1_state : ∀ p₁ p₂ : Fin (k + 2) → S × A,
        (∀ t : Fin (k + 1), p₁ t.castSucc = p₂ t.castSucc) → (p₁ (Fin.last (k + 1))).1 = (p₂ (Fin.last (k + 1))).1 →
        g1 p₁ = g1 p₂ := by
      intro p₁ p₂ hpre _
      dsimp only [g1]
      have h1 : (fun t : Fin (k + 1) => p₁ t.castSucc) = (fun t : Fin (k + 1) => p₂ t.castSucc) := funext hpre
      have h2 := hpre (Fin.last k)
      have hidx : (Fin.last k).castSucc = (⟨k, by omega⟩ : Fin (k + 2)) := rfl
      rw [hidx] at h2
      rw [h1, h2]
    have hsplit_exp : ∀ τ : Traj H S A,
        g (trajPrefix (k + 1) hk τ) *
          Real.exp (-∑ h : Fin (H - 1), if k ≤ h.val then d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0) =
        g1 (trajPrefix (k + 2) hk1 τ) *
          Real.exp (-∑ h : Fin (H - 1), if k + 1 ≤ h.val then d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0) := by
      intro τ
      have hsum : (∑ h : Fin (H - 1), if k ≤ h.val then d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0) =
          d ⟨k, hk⟩ (τ ⟨k, hk⟩).1 (τ ⟨k, hk⟩).2 +
          (∑ h : Fin (H - 1), if k + 1 ≤ h.val then d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0) := by
        have hpw : ∀ h : Fin (H - 1),
            (if k ≤ h.val then d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0) =
            (if h = ⟨k, by omega⟩ then d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0) +
            (if k + 1 ≤ h.val then d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0) := by
          intro h
          by_cases he : h = ⟨k, by omega⟩
          · subst he; simp
          · have hne : h.val ≠ k := fun hv => he (Fin.ext hv)
            rw [if_neg he, zero_add]
            by_cases hle : k + 1 ≤ h.val
            · rw [if_pos (by omega), if_pos hle]
            · rw [if_neg (by omega), if_neg hle]
        simp_rw [hpw, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum, neg_add, Real.exp_add]
      dsimp only [g1]
      have hpre_eq : (fun t : Fin (k + 1) => trajPrefix (k + 2) hk1 τ t.castSucc) = trajPrefix (k + 1) hk τ := by
        funext t; rfl
      have hk_eq : (trajPrefix (k + 2) hk1 τ ⟨k, by omega⟩) = τ ⟨k, hk⟩ := rfl
      rw [hpre_eq, hk_eq]; ring
    simp_rw [hsplit_exp]
    rw [ih (k + 1) (by omega) hk1 g1 hg1_state]
    -- Apply expect_step_trans at ⟨k, hk⟩ to average survValAt (k + 1) over P*!
    let g_pref : (Fin (k + 1) → S × A) → ℝ := fun p =>
      g p * Real.exp (-d ⟨k, hk⟩ (p (Fin.last k)).1 (p (Fin.last k)).2)
    have hrew1 : ∀ τ : Traj H S A,
        g1 (trajPrefix (k + 2) hk1 τ) * survValAt P d μ (k + 1) (τ ⟨k + 1, hk1⟩).1 =
        g_pref (trajPrefix (k + 1) (le_of_lt hk1) τ) * survValAt P d μ (k + 1) (τ ⟨k + 1, hk1⟩).1 := by
      intro τ; dsimp only [g1, g_pref, trajPrefix]; rfl
    simp_rw [hrew1]
    rw [expect_step_trans s₀ P μ.toHist ⟨k, hk⟩ hk1 g_pref (survValAt P d μ (k + 1))]
    -- Now apply expect_step_action at ⟨k, hk⟩ to average over μ!
    let f_act : Hist S A k → A → ℝ := fun hist a =>
      g (Fin.snoc (α := fun _ => S × A) hist.1 (hist.2, a)) *
        Real.exp (-d ⟨k, hk⟩ hist.2 a) *
        ∑ s' : S, P.P ⟨k, hk⟩ hist.2 a s' * survValAt P d μ (k + 1) s'
    have hrew2 : ∀ τ : Traj H S A,
        g_pref (trajPrefix (k + 1) (le_of_lt hk1) τ) *
          (∑ s' : S, P.P ⟨k, hk⟩ (τ ⟨k, hk⟩).1 (τ ⟨k, hk⟩).2 s' * survValAt P d μ (k + 1) s') =
        f_act (trajHist τ ⟨k, hk⟩) (τ ⟨k, hk⟩).2 := by
      intro τ; dsimp only [g_pref, f_act, trajHist]
      have hsnoc : Fin.snoc (α := fun _ => S × A) (trajPrefix k (le_of_lt hk) τ) ((τ ⟨k, hk⟩).1, (τ ⟨k, hk⟩).2) =
          trajPrefix (k + 1) (le_of_lt hk1) τ := by
        funext t
        by_cases hlt : t.val < k
        · have ht : t = (⟨t.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
          rw [ht, Fin.snoc_castSucc]; rfl
        · have ht : t = Fin.last k := Fin.ext (by have := t.isLt; dsimp; omega)
          rw [ht, Fin.snoc_last]; rfl
      rw [hsnoc]; rfl
    simp_rw [hrew2]
    rw [expect_step_action s₀ P μ.toHist ⟨k, hk⟩ f_act]
    apply Finset.sum_congr rfl; intro τ _
    congr 1
    rw [survValAt_eq P d μ hk1]
    have hconst_g : ∀ a : A,
        g (Fin.snoc (α := fun _ => S × A) (trajHist τ ⟨k, hk⟩).1 ((trajHist τ ⟨k, hk⟩).2, a)) =
        g (trajPrefix (k + 1) hk τ) := by
      intro a; apply hg_state
      · intro t; rw [Fin.snoc_castSucc]; rfl
      · rw [Fin.snoc_last]; rfl
    dsimp only [f_act, MarkovPolicy.toHist]
    simp_rw [hconst_g]
    dsimp only [trajHist]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring

-- Exact stopped telescoping identity (pure pointwise Fin H identity!)
lemma stopped_telescoping_pointwise {H : ℕ} (hH : 1 ≤ H) {S A : Type*} [Fintype S] [Fintype A]
    (P : TransKernel H S A) (r : RewardFn H S A) (π : MarkovPolicy H S A)
    (τ : Traj H S A) :
    ∀ (m : ℕ) (hm : m < H),
      totalReward r τ - valAt P r.r π 0 (τ ⟨0, hH⟩).1 =
        (∑ h : Fin H, if h.val ≤ m then qValAt P r.r π h (τ h).1 (τ h).2 - valAt P r.r π h.val (τ h).1 else 0) +
        (∑ h : Fin (H - 1), if h.val < m then
          r.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 +
            valAt P r.r π (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 -
            qValAt P r.r π ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
          else 0) +
        (if m + 1 < H then
          (∑ h : Fin H, if m ≤ h.val then r.r h (τ h).1 (τ h).2 else 0) -
            qValAt P r.r π ⟨m, hm⟩ (τ ⟨m, hm⟩).1 (τ ⟨m, hm⟩).2
         else 0) := by
  intro m
  induction m with
  | zero =>
    intro hm
    have hs1 : (∑ h : Fin H, if h.val ≤ 0 then qValAt P r.r π h (τ h).1 (τ h).2 - valAt P r.r π h.val (τ h).1 else 0) =
        qValAt P r.r π ⟨0, hH⟩ (τ ⟨0, hH⟩).1 (τ ⟨0, hH⟩).2 - valAt P r.r π 0 (τ ⟨0, hH⟩).1 := by
      rw [Finset.sum_eq_single (⟨0, hH⟩ : Fin H)]
      · simp
      · intro h _ hne; rw [if_neg (by intro h0; exact hne (Fin.ext (by dsimp; omega)))]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hs2 : (∑ h : Fin (H - 1), if h.val < 0 then
        r.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 +
          valAt P r.r π (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 -
          qValAt P r.r π ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
        else 0) = 0 := Finset.sum_eq_zero (fun _ _ => if_neg (Nat.not_lt_zero _))
    rw [hs1, hs2, add_zero]
    by_cases hH2 : 0 + 1 < H
    · rw [if_pos hH2]
      have htot : (∑ h : Fin H, if 0 ≤ h.val then r.r h (τ h).1 (τ h).2 else 0) = totalReward r τ := by
        unfold totalReward; apply Finset.sum_congr rfl; intro h _; simp
      rw [htot]; ring
    · rw [if_neg hH2, add_zero]
      have hH1 : H = 1 := by omega
      have hq : qValAt P r.r π ⟨0, hH⟩ (τ ⟨0, hH⟩).1 (τ ⟨0, hH⟩).2 =
          r.r ⟨0, hH⟩ (τ ⟨0, hH⟩).1 (τ ⟨0, hH⟩).2 := by
        unfold qValAt; rw [if_neg (by dsimp; omega), add_zero]
      have htot : totalReward r τ = r.r ⟨0, hH⟩ (τ ⟨0, hH⟩).1 (τ ⟨0, hH⟩).2 := by
        unfold totalReward
        rw [Finset.sum_eq_single (⟨0, hH⟩ : Fin H)]
        · intro h _ hne; exact absurd (Fin.ext (by omega)) hne
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hq, htot]
  | succ k ih =>
    intro hk1
    have ihk := ih (by omega)
    rw [if_pos hk1] at ihk
    have hs1 : (∑ h : Fin H, if h.val ≤ k + 1 then qValAt P r.r π h (τ h).1 (τ h).2 - valAt P r.r π h.val (τ h).1 else 0) =
        (∑ h : Fin H, if h.val ≤ k then qValAt P r.r π h (τ h).1 (τ h).2 - valAt P r.r π h.val (τ h).1 else 0) +
        (qValAt P r.r π ⟨k + 1, hk1⟩ (τ ⟨k + 1, hk1⟩).1 (τ ⟨k + 1, hk1⟩).2 - valAt P r.r π (k + 1) (τ ⟨k + 1, hk1⟩).1) := by
      have hsplit : ∀ h : Fin H,
          (if h.val ≤ k + 1 then qValAt P r.r π h (τ h).1 (τ h).2 - valAt P r.r π h.val (τ h).1 else 0) =
          (if h.val ≤ k then qValAt P r.r π h (τ h).1 (τ h).2 - valAt P r.r π h.val (τ h).1 else 0) +
          (if h = ⟨k + 1, hk1⟩ then qValAt P r.r π h (τ h).1 (τ h).2 - valAt P r.r π h.val (τ h).1 else 0) := by
        intro h
        by_cases he : h = ⟨k + 1, hk1⟩
        · subst he; simp
        · have hne : h.val ≠ k + 1 := fun hv => he (Fin.ext hv)
          rw [if_neg he, add_zero]
          by_cases hle : h.val ≤ k
          · rw [if_pos (by omega), if_pos hle]
          · rw [if_neg (by omega), if_neg hle]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hs2 : (∑ h : Fin (H - 1), if h.val < k + 1 then
          r.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 +
            valAt P r.r π (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 -
            qValAt P r.r π ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
          else 0) =
        (∑ h : Fin (H - 1), if h.val < k then
          r.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 +
            valAt P r.r π (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 -
            qValAt P r.r π ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
          else 0) +
        (r.r ⟨k, by omega⟩ (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2 +
          valAt P r.r π (k + 1) (τ ⟨k + 1, hk1⟩).1 -
          qValAt P r.r π ⟨k, by omega⟩ (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2) := by
      have hsplit : ∀ h : Fin (H - 1),
          (if h.val < k + 1 then
            r.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 +
              valAt P r.r π (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 -
              qValAt P r.r π ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
          else 0) =
          (if h.val < k then
            r.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 +
              valAt P r.r π (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 -
              qValAt P r.r π ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
          else 0) +
          (if h = ⟨k, by omega⟩ then
            r.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 +
              valAt P r.r π (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 -
              qValAt P r.r π ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
          else 0) := by
        intro h
        by_cases he : h = ⟨k, by omega⟩
        · subst he; simp
        · have hne : h.val ≠ k := fun hv => he (Fin.ext hv)
          rw [if_neg he, add_zero]
          by_cases hlt : h.val < k
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hr_split : (∑ h : Fin H, if k ≤ h.val then r.r h (τ h).1 (τ h).2 else 0) =
        r.r ⟨k, by omega⟩ (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2 +
        (∑ h : Fin H, if k + 1 ≤ h.val then r.r h (τ h).1 (τ h).2 else 0) := by
      have hpw : ∀ h : Fin H,
          (if k ≤ h.val then r.r h (τ h).1 (τ h).2 else 0) =
          (if h = ⟨k, by omega⟩ then r.r h (τ h).1 (τ h).2 else 0) +
          (if k + 1 ≤ h.val then r.r h (τ h).1 (τ h).2 else 0) := by
        intro h
        by_cases he : h = ⟨k, by omega⟩
        · subst he; simp
        · have hne : h.val ≠ k := fun hv => he (Fin.ext hv)
          rw [if_neg he, zero_add]
          by_cases hle : k + 1 ≤ h.val
          · rw [if_pos (by omega), if_pos hle]
          · rw [if_neg (by omega), if_neg hle]
      simp_rw [hpw, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hs1, hs2]
    by_cases hk2 : k + 1 + 1 < H
    · rw [if_pos hk2]; rw [hr_split] at ihk; linarith only [ihk]
    · rw [if_neg hk2, add_zero]
      have hlast_r : (∑ h : Fin H, if k + 1 ≤ h.val then r.r h (τ h).1 (τ h).2 else 0) =
          r.r ⟨k + 1, hk1⟩ (τ ⟨k + 1, hk1⟩).1 (τ ⟨k + 1, hk1⟩).2 := by
        rw [Finset.sum_eq_single (⟨k + 1, hk1⟩ : Fin H)]
        · simp
        · intro h _ hne; rw [if_neg (by have := h.isLt; intro hle; exact hne (Fin.ext (by dsimp; omega)))]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hlast_q : qValAt P r.r π ⟨k + 1, hk1⟩ (τ ⟨k + 1, hk1⟩).1 (τ ⟨k + 1, hk1⟩).2 =
          r.r ⟨k + 1, hk1⟩ (τ ⟨k + 1, hk1⟩).1 (τ ⟨k + 1, hk1⟩).2 := by
        unfold qValAt; rw [if_neg (by dsimp; omega), add_zero]
      rw [hr_split, hlast_r] at ihk
      rw [hlast_q]
      linarith only [ihk]

-- Pointwise stopped variance telescoping identity
lemma stopped_sq_telescoping_pointwise {H : ℕ} (hH : 1 ≤ H) {S A : Type*} [Fintype S] [Fintype A]
    (V : ℕ → S → ℝ) (Q : Fin H → S → A → ℝ) (τ : Traj H S A) :
    ∀ (m : ℕ) (hm : m < H),
      (∑ h : Fin (H - 1), if h.val < m then
        V (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 ^ 2 -
          Q ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) =
      Q ⟨m, hm⟩ (τ ⟨m, hm⟩).1 (τ ⟨m, hm⟩).2 ^ 2 - V 0 (τ ⟨0, hH⟩).1 ^ 2 +
      (∑ h : Fin H, if h.val ≤ m then
        V h.val (τ h).1 ^ 2 - Q h (τ h).1 (τ h).2 ^ 2 else 0) := by
  intro m
  induction m with
  | zero =>
    intro hm
    have hs1 : (∑ h : Fin (H - 1), if h.val < 0 then
        V (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 ^ 2 -
          Q ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero (fun _ _ => if_neg (Nat.not_lt_zero _))
    have hs2 : (∑ h : Fin H, if h.val ≤ 0 then V h.val (τ h).1 ^ 2 - Q h (τ h).1 (τ h).2 ^ 2 else 0) =
        V 0 (τ ⟨0, hH⟩).1 ^ 2 - Q ⟨0, hH⟩ (τ ⟨0, hH⟩).1 (τ ⟨0, hH⟩).2 ^ 2 := by
      rw [Finset.sum_eq_single (⟨0, hH⟩ : Fin H)]
      · simp
      · intro h _ hne; rw [if_neg (by intro h0; exact hne (Fin.ext (by dsimp; omega)))]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hs1, hs2]; ring
  | succ k ih =>
    intro hk1
    have ihk := ih (by omega)
    have hs1 : (∑ h : Fin (H - 1), if h.val < k + 1 then
          V (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 ^ 2 -
            Q ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) =
        (∑ h : Fin (H - 1), if h.val < k then
          V (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 ^ 2 -
            Q ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) +
        (V (k + 1) (τ ⟨k + 1, hk1⟩).1 ^ 2 - Q ⟨k, by omega⟩ (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2 ^ 2) := by
      have hsplit : ∀ h : Fin (H - 1),
          (if h.val < k + 1 then V (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 ^ 2 -
            Q ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) =
          (if h.val < k then V (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 ^ 2 -
            Q ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) +
          (if h = ⟨k, by omega⟩ then V (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 ^ 2 -
            Q ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) := by
        intro h
        by_cases he : h = ⟨k, by omega⟩
        · subst he; simp
        · have hne : h.val ≠ k := fun hv => he (Fin.ext hv)
          rw [if_neg he, add_zero]
          by_cases hlt : h.val < k
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (H - 1))]
      · simp
      · intro h _ hne; exact if_neg hne
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hs2 : (∑ h : Fin H, if h.val ≤ k + 1 then V h.val (τ h).1 ^ 2 - Q h (τ h).1 (τ h).2 ^ 2 else 0) =
        (∑ h : Fin H, if h.val ≤ k then V h.val (τ h).1 ^ 2 - Q h (τ h).1 (τ h).2 ^ 2 else 0) +
        (V (k + 1) (τ ⟨k + 1, hk1⟩).1 ^ 2 - Q ⟨k + 1, hk1⟩ (τ ⟨k + 1, hk1⟩).1 (τ ⟨k + 1, hk1⟩).2 ^ 2) := by
      have hsplit : ∀ h : Fin H,
          (if h.val ≤ k + 1 then V h.val (τ h).1 ^ 2 - Q h (τ h).1 (τ h).2 ^ 2 else 0) =
          (if h.val ≤ k then V h.val (τ h).1 ^ 2 - Q h (τ h).1 (τ h).2 ^ 2 else 0) +
          (if h = ⟨k + 1, hk1⟩ then V h.val (τ h).1 ^ 2 - Q h (τ h).1 (τ h).2 ^ 2 else 0) := by
        intro h
        by_cases he : h = ⟨k + 1, hk1⟩
        · subst he; simp
        · have hne : h.val ≠ k + 1 := fun hv => he (Fin.ext hv)
          rw [if_neg he, add_zero]
          by_cases hle : h.val ≤ k
          · rw [if_pos (by omega), if_pos hle]
          · rw [if_neg (by omega), if_neg hle]
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (⟨k + 1, hk1⟩ : Fin H)]
      · simp
      · intro h _ hne; exact if_neg hne
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hs1, hs2]; linarith only [ihk]

-- Lemma 4.5 (Steps 1 & 2): Existence of stopping time τ_sa with bounded stopped Hellinger sum and hitting prob
lemma lemma4_5_stopping_bounds {H : ℕ} (hH2 : 2 ≤ H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (Pstar PM : TransKernel H S A)
    (μ πstar : MarkovPolicy H S A) {C εn : ℝ}
    (hcov : HasCoverage s₀ Pstar μ πstar C)
    (hε0 : 0 < εn) (hε_lt : εn < 1 / 20)
    (hW_mu : (∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
        min 1 (trajHellingerSum PM Pstar τ)) ≤ 5 * εn) :
    ∃ (τsa : Traj H S A → ℕ),
      (∀ τ, τsa τ < H) ∧
      (∀ (k : ℕ) (hk : k + 1 < H) (τ₁ τ₂ : Traj H S A),
        trajPrefix (k + 1) (le_of_lt hk) τ₁ = trajPrefix (k + 1) (le_of_lt hk) τ₂ →
        (k < τsa τ₁ ↔ k < τsa τ₂)) ∧
      (∀ (h : Fin H) (τ₁ τ₂ : Traj H S A),
        trajHist τ₁ h = trajHist τ₂ h → (h.val ≤ τsa τ₁ ↔ h.val ≤ τsa τ₂)) ∧
      ((∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
          ∑ h : Fin (H - 1), if h.val < τsa τ then
            stepHellinger PM Pstar ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0) ≤
        40 * C * εn) ∧
      ((∑ τ : Traj H S A, if τsa τ < H - 1 then trajProb s₀ Pstar πstar.toHist τ else 0) ≤
        180 * Real.sqrt (H : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3)) := by
  have hH : 1 ≤ H := by omega
  have hC1 : 1 ≤ C := hcov.one_le hH
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  let d : Fin H → S → A → ℝ := stepHellinger PM Pstar
  have hd_nn : ∀ h s a, 0 ≤ d h s a := stepHellinger_nonneg PM Pstar
  have hd_le1 : ∀ h s a, d h s a ≤ 1 := stepHellinger_le_one PM Pstar
  let U : ℕ → S → ℝ := survValAt Pstar d μ
  have hU_bd : ∀ k s, 0 ≤ U k s ∧ U k s ≤ 1 := survValAt_bounds Pstar d μ hd_nn
  -- Step 1: 1 - U_0(s_0) ≤ 5 * εn, good SA set G, and ∑ E_{π*}[d_h 1_G] ≤ 40 C εn
  have hHpos : 0 < H := by omega
  have h1_sub_U0 : 1 - U 0 s₀ ≤ 5 * εn := by
    have hE_U0 : ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
        Real.exp (-trajHellingerSum PM Pstar τ) = U 0 s₀ := by
      have htail := survValAt_tail_expect hH s₀ Pstar d μ 0 hH (fun _ => 1) (fun _ _ _ _ => rfl)
      simp only [one_mul, Nat.zero_le, ↓reduceIte] at htail
      have h0eq : ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * U 0 (τ ⟨0, hH⟩).1 = U 0 s₀ := by
        have hpw : ∀ τ : Traj H S A,
            trajProb s₀ Pstar μ.toHist τ * U 0 (τ ⟨0, hH⟩).1 =
            trajProb s₀ Pstar μ.toHist τ * U 0 s₀ := by
          intro τ
          by_cases hs : (τ ⟨0, hH⟩).1 = s₀
          · rw [hs]
          · have hz : trajProb s₀ Pstar μ.toHist τ = 0 := by
              rw [trajProb_eq_prod]; simp [hHpos, hs]
            rw [hz, zero_mul, zero_mul]
        simp_rw [hpw, ← Finset.sum_mul, sum_trajProb_eq_one, one_mul]
      rw [← h0eq]
      exact htail
    have h1_sub : 1 - U 0 s₀ = ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
        (1 - Real.exp (-trajHellingerSum PM Pstar τ)) := by
      rw [← hE_U0]
      have h1 : (1 : ℝ) = ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * 1 := by
        simp [sum_trajProb_eq_one]
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro τ _; ring
    rw [h1_sub]
    refine le_trans (Finset.sum_le_sum (fun τ _ => ?_)) hW_mu
    apply mul_le_mul_of_nonneg_left _ (trajProb_nonneg _ _ _ _)
    have hle1 : 1 - Real.exp (-trajHellingerSum PM Pstar τ) ≤ 1 := by
      linarith only [Real.exp_pos (-trajHellingerSum PM Pstar τ)]
    have hleW : 1 - Real.exp (-trajHellingerSum PM Pstar τ) ≤ trajHellingerSum PM Pstar τ := by
      have := Real.add_one_le_exp (-trajHellingerSum PM Pstar τ)
      linarith only [this]
    exact le_min hle1 hleW
  have hhalf_sum : (1 / 2 : ℝ) * ∑ h : Fin (H - 1), ∑ s : S, ∑ a : A,
      occSA s₀ Pstar μ.toHist ⟨h.val, by omega⟩ s a *
        (d ⟨h.val, by omega⟩ s a * ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * U (h.val + 1) s') ≤
      5 * εn := by
    have hstep_diff : ∀ h : Fin (H - 1),
        (1 / 2 : ℝ) * (∑ s : S, ∑ a : A, occSA s₀ Pstar μ.toHist ⟨h.val, by omega⟩ s a *
          (d ⟨h.val, by omega⟩ s a * ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * U (h.val + 1) s')) ≤
        (∑ s : S, occState s₀ Pstar μ.toHist ⟨h.val + 1, by omega⟩ s * U (h.val + 1) s) -
        (∑ s : S, occState s₀ Pstar μ.toHist ⟨h.val, by omega⟩ s * U h.val s) := by
      intro h
      have hsucc : ∑ s' : S, occState s₀ Pstar μ.toHist ⟨h.val + 1, by omega⟩ s' * U (h.val + 1) s' =
          ∑ s : S, ∑ a : A, occSA s₀ Pstar μ.toHist ⟨h.val, by omega⟩ s a *
            ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * U (h.val + 1) s' := by
        have h1 : ∀ s' : S, occState s₀ Pstar μ.toHist ⟨h.val + 1, by omega⟩ s' * U (h.val + 1) s' =
            ∑ s : S, ∑ a : A, occSA s₀ Pstar μ.toHist ⟨h.val, by omega⟩ s a *
              (Pstar.P ⟨h.val, by omega⟩ s a s' * U (h.val + 1) s') := by
          intro s'
          rw [occState_succ_markov s₀ Pstar μ ⟨h.val, by omega⟩ (by dsimp; omega), Finset.sum_mul]
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _
          rw [occSA_markov_eq s₀ Pstar μ ⟨h.val, by omega⟩ s a]; ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [← Finset.mul_sum]
      have hcurr : ∑ s : S, occState s₀ Pstar μ.toHist ⟨h.val, by omega⟩ s * U h.val s =
          ∑ s : S, ∑ a : A, occSA s₀ Pstar μ.toHist ⟨h.val, by omega⟩ s a *
            (Real.exp (-d ⟨h.val, by omega⟩ s a) *
              ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * U (h.val + 1) s') := by
        apply Finset.sum_congr rfl; intro s _
        dsimp only [U]
        rw [survValAt_eq Pstar d μ (by omega : h.val + 1 < H) s, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [occSA_markov_eq s₀ Pstar μ ⟨h.val, by omega⟩ s a]; ring
      rw [hsucc, hcurr, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum; intro s _
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum; intro a _
      have hhalf := one_sub_exp_neg_ge_half (hd_nn ⟨h.val, by omega⟩ s a) (hd_le1 ⟨h.val, by omega⟩ s a)
      have hPU_nn : 0 ≤ ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * U (h.val + 1) s' :=
        Finset.sum_nonneg (fun s' _ => mul_nonneg (Pstar.nonneg _ _ _ _) (hU_bd _ _).1)
      have hocc_nn := occSA_nonneg s₀ Pstar μ.toHist ⟨h.val, by omega⟩ s a
      have hmul := mul_le_mul_of_nonneg_right hhalf hPU_nn
      have hmul2 := mul_le_mul_of_nonneg_left hmul hocc_nn
      linarith only [hmul2]
    have htele : ∑ h : Fin (H - 1),
        ((∑ s : S, occState s₀ Pstar μ.toHist ⟨h.val + 1, by omega⟩ s * U (h.val + 1) s) -
         (∑ s : S, occState s₀ Pstar μ.toHist ⟨h.val, by omega⟩ s * U h.val s)) =
        1 - U 0 s₀ := by
      let f : ℕ → ℝ := fun k =>
        if hk : k < H then ∑ s : S, occState s₀ Pstar μ.toHist ⟨k, hk⟩ s * U k s else 0
      have hrew : ∑ h : Fin (H - 1),
          ((∑ s : S, occState s₀ Pstar μ.toHist ⟨h.val + 1, by omega⟩ s * U (h.val + 1) s) -
           (∑ s : S, occState s₀ Pstar μ.toHist ⟨h.val, by omega⟩ s * U h.val s)) =
          ∑ k ∈ Finset.range (H - 1), (f (k + 1) - f k) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k)]
        apply Finset.sum_congr rfl; intro h _
        dsimp only [f]; rw [dif_pos (by omega), dif_pos (by omega)]
      rw [hrew, Finset.sum_range_sub]
      dsimp only [f]; rw [dif_pos (by omega), dif_pos hHpos]
      have hfH : ∑ s : S, occState s₀ Pstar μ.toHist ⟨H - 1, by omega⟩ s * U (H - 1) s = 1 := by
        have hU1 : ∀ s, U (H - 1) s = 1 := fun s => survValAt_ge Pstar d μ (by omega) s
        simp_rw [hU1, mul_one]; exact sum_occState_eq_one _ _ _ _
      have hf0 : ∑ s : S, occState s₀ Pstar μ.toHist ⟨0, hH⟩ s * U 0 s = U 0 s₀ := by
        simp_rw [occState_zero hH]; simp
      rw [hfH, hf0]
    rw [Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum (fun h _ => hstep_diff h)) (by rw [htele]; exact h1_sub_U0)
  let goodSA : Fin H → S → A → Bool := fun h s a =>
    decide ((1 / 4 : ℝ) ≤ ∑ s' : S, Pstar.P h s a s' * U (h.val + 1) s')
  let badSA : Fin H → S → A → Bool := fun h s a => !goodSA h s a
  have hgood_sum_pi : ∑ h : Fin (H - 1), ∑ s : S, ∑ a : A,
      occSA s₀ Pstar πstar.toHist ⟨h.val, by omega⟩ s a *
        (if goodSA ⟨h.val, by omega⟩ s a = true then d ⟨h.val, by omega⟩ s a else 0) ≤
      40 * C * εn := by
    calc ∑ h : Fin (H - 1), ∑ s : S, ∑ a : A,
            occSA s₀ Pstar πstar.toHist ⟨h.val, by omega⟩ s a *
              (if goodSA ⟨h.val, by omega⟩ s a = true then d ⟨h.val, by omega⟩ s a else 0)
        ≤ ∑ h : Fin (H - 1), ∑ s : S, ∑ a : A,
            (C * occSA s₀ Pstar μ.toHist ⟨h.val, by omega⟩ s a) *
              (4 * (d ⟨h.val, by omega⟩ s a * ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * U (h.val + 1) s')) := by
          apply Finset.sum_le_sum; intro h _
          apply Finset.sum_le_sum; intro s _
          apply Finset.sum_le_sum; intro a _
          have hc := hcov.2 ⟨h.val, by omega⟩ s a
          have hd_g : (if goodSA ⟨h.val, by omega⟩ s a = true then d ⟨h.val, by omega⟩ s a else 0) ≤
              4 * (d ⟨h.val, by omega⟩ s a * ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * U (h.val + 1) s') := by
            by_cases hg : goodSA ⟨h.val, by omega⟩ s a = true
            · rw [if_pos hg]
              have hge : (1 / 4 : ℝ) ≤ ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * U (h.val + 1) s' :=
                of_decide_eq_true hg
              nlinarith only [hge, hd_nn ⟨h.val, by omega⟩ s a]
            · rw [if_neg hg]
              have hPU_nn : 0 ≤ ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * U (h.val + 1) s' :=
                Finset.sum_nonneg (fun s' _ => mul_nonneg (Pstar.nonneg _ _ _ _) (hU_bd _ _).1)
              have := hd_nn ⟨h.val, by omega⟩ s a
              positivity
          have hnn1 : 0 ≤ if goodSA ⟨h.val, by omega⟩ s a = true then d ⟨h.val, by omega⟩ s a else 0 := by
            split_ifs; exact hd_nn _ _ _; exact le_refl 0
          exact mul_le_mul hc hd_g hnn1 (mul_nonneg hcov.1 (occSA_nonneg _ _ _ _ _ _))
      _ = 8 * C * ((1 / 2 : ℝ) * ∑ h : Fin (H - 1), ∑ s : S, ∑ a : A,
            occSA s₀ Pstar μ.toHist ⟨h.val, by omega⟩ s a *
              (d ⟨h.val, by omega⟩ s a * ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * U (h.val + 1) s')) := by
          rw [← mul_assoc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      _ ≤ 8 * C * (5 * εn) := mul_le_mul_of_nonneg_left hhalf_sum (by positivity)
      _ = 40 * C * εn := by ring
  -- Step 2: Stopping time τ_sa and hitting probability under μ and π*
  let hitBad (τ : Traj H S A) (k : ℕ) : Prop :=
    (∃ hk : k + 1 < H, badSA ⟨k, by omega⟩ (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2 = true) ∨ k = H - 1
  have hit_ex : ∀ τ, ∃ k, hitBad τ k := fun τ => ⟨H - 1, Or.inr rfl⟩
  let τsa (τ : Traj H S A) : ℕ := Nat.find (hit_ex τ)
  have hτsa_le : ∀ τ, τsa τ ≤ H - 1 := fun τ => Nat.find_min' (hit_ex τ) (Or.inr rfl)
  have hτsa_lt_H : ∀ τ, τsa τ < H := fun τ => by have := hτsa_le τ; omega
  have hτsa_good_before : ∀ (τ : Traj H S A) (h : Fin (H - 1)),
      h.val < τsa τ → goodSA ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 = true := by
    intro τ h hlt
    have hnot : ¬ hitBad τ h.val := Nat.find_min (hit_ex τ) hlt
    have hnb : badSA ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ≠ true :=
      fun hb => hnot (Or.inl ⟨by omega, hb⟩)
    dsimp only [badSA] at hnb
    cases hg : goodSA ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
    · exfalso; rw [hg] at hnb; exact hnb rfl
    · rfl
  have hτsa_bad_at : ∀ (τ : Traj H S A) (h : Fin (H - 1)),
      τsa τ = h.val → badSA ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 = true := by
    intro τ h heq
    have hspec : hitBad τ (τsa τ) := Nat.find_spec (hit_ex τ)
    rw [heq] at hspec
    rcases hspec with ⟨_, hb⟩ | hH1
    · exact hb
    · omega
  have hτsa_lt_iff_B : ∀ τ : Traj H S A,
      (τsa τ < H - 1) ↔
      (∑ h : Fin H, if h.val + 1 < H ∧ badSA h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0) ≠ 0 := by
    intro τ
    constructor
    · intro hlt hsum0
      have hb := hτsa_bad_at τ ⟨τsa τ, hlt⟩ rfl
      have hge1 : 1 ≤ ∑ h : Fin H, if h.val + 1 < H ∧ badSA h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0 := by
        have hmem := Finset.single_le_sum (s := Finset.univ)
          (f := fun h : Fin H => if h.val + 1 < H ∧ badSA h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨τsa τ, by omega⟩ : Fin H))
        have hcond : (⟨τsa τ, by omega⟩ : Fin H).val + 1 < H ∧
            badSA ⟨τsa τ, by omega⟩ (τ ⟨τsa τ, by omega⟩).1 (τ ⟨τsa τ, by omega⟩).2 = true := ⟨by dsimp; omega, hb⟩
        simpa [hcond] using hmem
      omega
    · intro hne
      have hex : ∃ h : Fin H, h.val + 1 < H ∧ badSA h (τ h).1 (τ h).2 = true := by
        by_contra hall; push_neg at hall
        have hz : (∑ h : Fin H, if h.val + 1 < H ∧ badSA h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero (fun h _ => if_neg (fun hc => hall h hc.1 hc.2))
        exact hne hz
      rcases hex with ⟨h, hh, hb⟩
      have hmin : τsa τ ≤ h.val := Nat.find_min' (hit_ex τ) (Or.inl ⟨hh, hb⟩)
      omega
  -- Measurability of {τsa = k}, {k < τsa}, {k ≤ τsa} from prefixes
  have hτsa_eq_prefix : ∀ (k : ℕ) (hk : k + 1 < H) (τ₁ τ₂ : Traj H S A),
      trajPrefix (k + 1) (le_of_lt hk) τ₁ = trajPrefix (k + 1) (le_of_lt hk) τ₂ →
      (τsa τ₁ = k ↔ τsa τ₂ = k) := by
    intro k hk τ₁ τ₂ hpref
    have hagree : ∀ t : ℕ, (ht : t ≤ k) → τ₁ ⟨t, by omega⟩ = τ₂ ⟨t, by omega⟩ := fun t ht => by
      have hp := congrFun hpref ⟨t, by omega⟩
      dsimp only [trajPrefix] at hp; exact hp
    have hiff : ∀ τ : Traj H S A, τsa τ = k ↔
        (badSA ⟨k, by omega⟩ (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2 = true ∧
          ∀ t : ℕ, (ht : t < k) → badSA ⟨t, by omega⟩ (τ ⟨t, by omega⟩).1 (τ ⟨t, by omega⟩).2 ≠ true) := by
      intro τ; constructor
      · intro heq
        refine ⟨hτsa_bad_at τ ⟨k, by omega⟩ heq, fun t ht hb => ?_⟩
        have hmin : τsa τ ≤ t := Nat.find_min' (hit_ex τ) (Or.inl ⟨by omega, hb⟩)
        omega
      · rintro ⟨hbk, hprev⟩
        apply le_antisymm (Nat.find_min' (hit_ex τ) (Or.inl ⟨hk, hbk⟩))
        by_contra hlt; push_neg at hlt
        change τsa τ < k at hlt
        have hb := hτsa_bad_at τ ⟨τsa τ, by omega⟩ rfl
        exact hprev (τsa τ) hlt hb
    rw [hiff τ₁, hiff τ₂, hagree k (le_refl k)]
    constructor <;> (rintro ⟨hb, hp⟩; refine ⟨hb, fun t ht => ?_⟩)
    · rw [← hagree t (le_of_lt ht)]; exact hp t ht
    · rw [hagree t (le_of_lt ht)]; exact hp t ht
  have hτsa_gt_prefix : ∀ (k : ℕ) (hk : k + 1 < H) (τ₁ τ₂ : Traj H S A),
      trajPrefix (k + 1) (le_of_lt hk) τ₁ = trajPrefix (k + 1) (le_of_lt hk) τ₂ →
      (k < τsa τ₁ ↔ k < τsa τ₂) := by
    intro k hk τ₁ τ₂ hpref
    have hagree : ∀ t : ℕ, (ht : t ≤ k) → τ₁ ⟨t, by omega⟩ = τ₂ ⟨t, by omega⟩ := fun t ht => by
      have hp := congrFun hpref ⟨t, by omega⟩
      dsimp only [trajPrefix] at hp; exact hp
    have hiff : ∀ τ : Traj H S A, k < τsa τ ↔
        ∀ t : ℕ, (ht : t ≤ k) → badSA ⟨t, by omega⟩ (τ ⟨t, by omega⟩).1 (τ ⟨t, by omega⟩).2 ≠ true := by
      intro τ; constructor
      · intro hlt t ht hb
        have hmin : τsa τ ≤ t := Nat.find_min' (hit_ex τ) (Or.inl ⟨by omega, hb⟩)
        omega
      · intro hall; by_contra hle; push_neg at hle
        exact hall (τsa τ) hle (hτsa_bad_at τ ⟨τsa τ, by omega⟩ rfl)
    rw [hiff τ₁, hiff τ₂]
    constructor
    · intro h t ht; rw [← hagree t ht]; exact h t ht
    · intro h t ht; rw [hagree t ht]; exact h t ht
  have hτsa_ge_hist : ∀ (h : Fin H) (τ₁ τ₂ : Traj H S A),
      trajHist τ₁ h = trajHist τ₂ h → (h.val ≤ τsa τ₁ ↔ h.val ≤ τsa τ₂) := by
    intro h τ₁ τ₂ hhist
    by_cases h0 : h.val = 0
    · simp [h0]
    · have hp : trajPrefix h.val (le_of_lt h.isLt) τ₁ = trajPrefix h.val (le_of_lt h.isLt) τ₂ :=
        (Prod.mk.inj hhist).1
      have hiff := hτsa_gt_prefix (h.val - 1) (by omega) τ₁ τ₂ (by
        have h1 : h.val - 1 + 1 = h.val := by omega
        funext t; have := congrFun hp ⟨t.val, by omega⟩; dsimp only [trajPrefix] at this ⊢; exact this)
      omega
  -- P_{P*, μ}(τsa < H - 1) ≤ 10 * εn
  have hPmu_hit : (∑ τ : Traj H S A, if τsa τ < H - 1 then trajProb s₀ Pstar μ.toHist τ else 0) ≤ 10 * εn := by
    have hsum_part : (∑ τ : Traj H S A, if τsa τ < H - 1 then trajProb s₀ Pstar μ.toHist τ else 0) =
        ∑ h : Fin (H - 1), ∑ τ : Traj H S A, if τsa τ = h.val then trajProb s₀ Pstar μ.toHist τ else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro τ _
      by_cases hlt : τsa τ < H - 1
      · rw [if_pos hlt, Finset.sum_eq_single (⟨τsa τ, hlt⟩ : Fin (H - 1))]
        · simp
        · intro h _ hne; rw [if_neg (fun heq => hne (Fin.ext heq.symm))]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [if_neg hlt]
        exact (Finset.sum_eq_zero (fun h _ => if_neg (by omega))).symm
    have hper_h : ∀ h : Fin (H - 1),
        (3 / 4 : ℝ) * (∑ τ : Traj H S A, if τsa τ = h.val then trajProb s₀ Pstar μ.toHist τ else 0) ≤
        ∑ τ : Traj H S A, if τsa τ = h.val then
          trajProb s₀ Pstar μ.toHist τ * (1 - Real.exp (-trajHellingerSum PM Pstar τ)) else 0 := by
      intro h
      let ind : (Fin (h.val + 1) → S × A) → ℝ := fun p =>
        if ∃ τ₀ : Traj H S A, trajPrefix (h.val + 1) (by omega) τ₀ = p ∧ τsa τ₀ = h.val then 1 else 0
      have hind_eq : ∀ τ : Traj H S A,
          ind (trajPrefix (h.val + 1) (by omega) τ) = if τsa τ = h.val then 1 else 0 := by
        intro τ; dsimp only [ind]
        by_cases heq : τsa τ = h.val
        · rw [if_pos ⟨τ, rfl, heq⟩, if_pos heq]
        · rw [if_neg, if_neg heq]; rintro ⟨τ₀, hp, heq₀⟩
          exact heq ((hτsa_eq_prefix h.val (by omega) τ₀ τ hp).mp heq₀)
      let g_next : (Fin (h.val + 2) → S × A) → ℝ := fun p => ind (fun t => p t.castSucc)
      have htail := survValAt_tail_expect hH s₀ Pstar d μ (h.val + 1) (by omega) g_next
        (fun p₁ p₂ hpre _ => by dsimp only [g_next]; congr 1; exact funext hpre)
      have htrans := expect_step_trans s₀ Pstar μ.toHist ⟨h.val, by omega⟩ (by dsimp; omega) ind (U (h.val + 1))
      have hle_tail : ∑ τ : Traj H S A, (if τsa τ = h.val then
            trajProb s₀ Pstar μ.toHist τ * Real.exp (-trajHellingerSum PM Pstar τ) else 0) ≤
          ∑ τ : Traj H S A, (if τsa τ = h.val then
            trajProb s₀ Pstar μ.toHist τ *
              Real.exp (-∑ t : Fin (H - 1), if h.val + 1 ≤ t.val then d ⟨t.val, by omega⟩ (τ ⟨t.val, by omega⟩).1 (τ ⟨t.val, by omega⟩).2 else 0) else 0) := by
        apply Finset.sum_le_sum; intro τ _
        by_cases heq : τsa τ = h.val
        · rw [if_pos heq, if_pos heq]
          apply mul_le_mul_of_nonneg_left _ (trajProb_nonneg _ _ _ _)
          apply Real.exp_le_exp.mpr
          have hsum_ge : (∑ t : Fin (H - 1), if h.val + 1 ≤ t.val then d ⟨t.val, by omega⟩ (τ ⟨t.val, by omega⟩).1 (τ ⟨t.val, by omega⟩).2 else 0) ≤
              trajHellingerSum PM Pstar τ :=
            Finset.sum_le_sum (fun t _ => by split_ifs; exact le_refl _; exact hd_nn _ _ _)
          linarith only [hsum_ge]
        · rw [if_neg heq, if_neg heq]
      have hrew_tail : ∑ τ : Traj H S A, (if τsa τ = h.val then
            trajProb s₀ Pstar μ.toHist τ *
              Real.exp (-∑ t : Fin (H - 1), if h.val + 1 ≤ t.val then d ⟨t.val, by omega⟩ (τ ⟨t.val, by omega⟩).1 (τ ⟨t.val, by omega⟩).2 else 0) else 0) =
          ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
            (ind (trajPrefix (h.val + 1) (by omega) τ) *
              ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * U (h.val + 1) s') := by
        have h1 : ∑ τ : Traj H S A, (if τsa τ = h.val then
              trajProb s₀ Pstar μ.toHist τ *
                Real.exp (-∑ t : Fin (H - 1), if h.val + 1 ≤ t.val then d ⟨t.val, by omega⟩ (τ ⟨t.val, by omega⟩).1 (τ ⟨t.val, by omega⟩).2 else 0) else 0) =
            ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
              (g_next (trajPrefix (h.val + 2) (by omega) τ) *
                Real.exp (-∑ t : Fin (H - 1), if h.val + 1 ≤ t.val then d ⟨t.val, by omega⟩ (τ ⟨t.val, by omega⟩).1 (τ ⟨t.val, by omega⟩).2 else 0)) := by
          apply Finset.sum_congr rfl; intro τ _
          have hgp : g_next (trajPrefix (h.val + 2) (by omega) τ) = ind (trajPrefix (h.val + 1) (by omega) τ) := rfl
          rw [hgp, hind_eq τ]; split_ifs <;> ring
        rw [h1, htail]
        have h2 : ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
              (g_next (trajPrefix (h.val + 2) (by omega) τ) * U (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1) =
            ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
              (ind (trajPrefix (h.val + 1) (by omega) τ) * U (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1) := rfl
        rw [h2]; exact htrans
      have hbad_quarter : ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
            (ind (trajPrefix (h.val + 1) (by omega) τ) *
              ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * U (h.val + 1) s') ≤
          (1 / 4 : ℝ) * ∑ τ : Traj H S A, if τsa τ = h.val then trajProb s₀ Pstar μ.toHist τ else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro τ _
        rw [hind_eq τ]
        by_cases heq : τsa τ = h.val
        · rw [if_pos heq, if_pos heq, one_mul]
          have hbad := hτsa_bad_at τ h heq
          dsimp only [badSA, goodSA] at hbad
          have hlt : ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * U (h.val + 1) s' < 1 / 4 := by
            by_contra hge; push_neg at hge
            have htrue : decide ((1 / 4 : ℝ) ≤ ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * U (h.val + 1) s') = true :=
              decide_eq_true hge
            rw [htrue] at hbad; cases hbad
          have hmul := mul_le_mul_of_nonneg_left hlt.le (trajProb_nonneg s₀ Pstar μ.toHist τ)
          linarith only [hmul]
        · rw [if_neg heq, if_neg heq, zero_mul, mul_zero, mul_zero]
      have hdiff : ∑ τ : Traj H S A, (if τsa τ = h.val then
            trajProb s₀ Pstar μ.toHist τ * (1 - Real.exp (-trajHellingerSum PM Pstar τ)) else 0) =
          (∑ τ : Traj H S A, if τsa τ = h.val then trajProb s₀ Pstar μ.toHist τ else 0) -
          (∑ τ : Traj H S A, if τsa τ = h.val then
            trajProb s₀ Pstar μ.toHist τ * Real.exp (-trajHellingerSum PM Pstar τ) else 0) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro τ _
        split_ifs <;> ring
      rw [hdiff]
      linarith only [hle_tail, hrew_tail, hbad_quarter]
    have hsum_ge : (3 / 4 : ℝ) * (∑ τ : Traj H S A, if τsa τ < H - 1 then trajProb s₀ Pstar μ.toHist τ else 0) ≤
        ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * (1 - Real.exp (-trajHellingerSum PM Pstar τ)) := by
      rw [hsum_part, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum (fun h _ => hper_h h)) ?_
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro τ _
      by_cases hlt : τsa τ < H - 1
      · rw [Finset.sum_eq_single (⟨τsa τ, hlt⟩ : Fin (H - 1))]
        · simp
        · intro h _ hne; rw [if_neg (fun heq => hne (Fin.ext heq.symm))]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [Finset.sum_eq_zero (fun h _ => if_neg (by omega))]
        exact mul_nonneg (trajProb_nonneg _ _ _ _)
          (by have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (trajHellingerSum_nonneg PM Pstar τ)); linarith only [this])
    have h1_sub_le : ∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ * (1 - Real.exp (-trajHellingerSum PM Pstar τ)) ≤ 5 * εn := by
      refine le_trans (Finset.sum_le_sum (fun τ _ => mul_le_mul_of_nonneg_left ?_ (trajProb_nonneg _ _ _ _))) hW_mu
      exact le_min (by linarith only [Real.exp_pos (-trajHellingerSum PM Pstar τ)])
        (by have := Real.add_one_le_exp (-trajHellingerSum PM Pstar τ); linarith only [this])
    linarith only [hsum_ge, h1_sub_le, hε0]
  -- Apply Lemma 4.4 (Fourier Exact-Zero Transfer) to get P_{P*, π*}(τsa < H - 1)!
  have hPpi_hit : (∑ τ : Traj H S A, if τsa τ < H - 1 then trajProb s₀ Pstar πstar.toHist τ else 0) ≤
      180 * Real.sqrt (H : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3) := by
    have hB_mu : (∑ τ : Traj H S A,
        if (∑ h : Fin H, if h.val + 1 < H ∧ badSA h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0) ≠ 0
        then trajProb s₀ Pstar μ.toHist τ else 0) ≤ 10 * εn := by
      have hcongr : ∀ τ : Traj H S A,
          (if (∑ h : Fin H, if h.val + 1 < H ∧ badSA h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0) ≠ 0
            then trajProb s₀ Pstar μ.toHist τ else 0) =
          (if τsa τ < H - 1 then trajProb s₀ Pstar μ.toHist τ else 0) := by
        intro τ; by_cases h : τsa τ < H - 1
        · rw [if_pos ((hτsa_lt_iff_B τ).mp h), if_pos h]
        · rw [if_neg (fun hb => h ((hτsa_lt_iff_B τ).mpr hb)), if_neg h]
      simp_rw [hcongr]; exact hPmu_hit
    have hfour := lemma4_4_fourier_exact_zero_transfer hH2 s₀ Pstar μ πstar badSA hcov
      (by positivity : 0 < 10 * εn) (by linarith only [hε_lt]) hB_mu
    have hrew_pi : (∑ τ : Traj H S A, if τsa τ < H - 1 then trajProb s₀ Pstar πstar.toHist τ else 0) =
        ∑ τ : Traj H S A,
          if (∑ h : Fin H, if h.val + 1 < H ∧ badSA h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0) ≠ 0
          then trajProb s₀ Pstar πstar.toHist τ else 0 := by
      apply Finset.sum_congr rfl; intro τ _
      by_cases h : τsa τ < H - 1
      · rw [if_pos h, if_pos ((hτsa_lt_iff_B τ).mp h)]
      · rw [if_neg h, if_neg (fun hb => h ((hτsa_lt_iff_B τ).mpr hb))]
    rw [hrew_pi]
    have hlog_mono : Real.logb 2 (1 / (2 * (10 * εn))) ≤ Real.logb 2 (1 / εn) := by
      apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      rw [div_le_div_iff₀ (by positivity) hε0]; linarith only [hε0]
    have hmul : 18 * Real.sqrt (H : ℝ) * C * (10 * εn) * (Real.logb 2 (1 / (2 * (10 * εn))) + 3) ≤
        180 * Real.sqrt (H : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3) := by
      have heq : 18 * Real.sqrt (H : ℝ) * C * (10 * εn) = 180 * Real.sqrt (H : ℝ) * C * εn := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith only [hlog_mono]) (by positivity)
    linarith only [hfour, hmul]
  have hD_le : (∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
      ∑ h : Fin (H - 1), if h.val < τsa τ then
        d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0) ≤ 40 * C * εn := by
    calc (∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
            ∑ h : Fin (H - 1), if h.val < τsa τ then
              d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0)
        ≤ ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
            ∑ h : Fin (H - 1), if goodSA ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 = true
              then d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0 := by
          apply Finset.sum_le_sum; intro τ _
          apply mul_le_mul_of_nonneg_left _ (trajProb_nonneg _ _ _ _)
          apply Finset.sum_le_sum; intro h _
          by_cases hlt : h.val < τsa τ
          · rw [if_pos hlt, if_pos (hτsa_good_before τ h hlt)]
          · rw [if_neg hlt]; split_ifs; exact hd_nn _ _ _; exact le_refl 0
      _ = ∑ h : Fin (H - 1), ∑ s : S, ∑ a : A,
            occSA s₀ Pstar πstar.toHist ⟨h.val, by omega⟩ s a *
              (if goodSA ⟨h.val, by omega⟩ s a = true then d ⟨h.val, by omega⟩ s a else 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro h _
          exact expect_sa_eq_sum_occSA s₀ Pstar πstar.toHist ⟨h.val, by omega⟩
            (fun s a => if goodSA ⟨h.val, by omega⟩ s a = true then d ⟨h.val, by omega⟩ s a else 0)
      _ ≤ 40 * C * εn := hgood_sum_pi
  exact ⟨τsa, hτsa_lt_H, hτsa_gt_prefix, hτsa_ge_hist, hD_le, hPpi_hit⟩

-- Lemma 4.5: Variance-Aware Stopped Transition-Error Bound
-- Step 3 helper for Lemma 4.5: stopped telescoping of V^M, Q^M under (P*, π*)
lemma lemma4_5_step3_telescoping {H : ℕ} (hH : 1 ≤ H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (Pstar PM : TransKernel H S A) (rM : RewardFn H S A)
    (πstar : MarkovPolicy H S A) (τsa : Traj H S A → ℕ)
    (hτsa_lt_H : ∀ τ, τsa τ < H)
    (hτsa_gt_prefix : ∀ (h : ℕ) (hh : h + 1 < H) (τ₁ τ₂ : Traj H S A),
      trajPrefix (h + 1) (le_of_lt hh) τ₁ = trajPrefix (h + 1) (le_of_lt hh) τ₂ → (h < τsa τ₁ ↔ h < τsa τ₂))
    (hτsa_ge_hist : ∀ (h : Fin H) (τ₁ τ₂ : Traj H S A),
      trajHist τ₁ h = trajHist τ₂ h → (h.val ≤ τsa τ₁ ↔ h.val ≤ τsa τ₂)) :
    |J s₀ { trans := Pstar, rew := rM } πstar.toHist -
      J s₀ { trans := PM, rew := rM } πstar.toHist| ≤
      (∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
        ∑ h : Fin (H - 1), if h.val < τsa τ then
          |(∑ s' : S, Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * valAt PM rM.r πstar (h.val + 1) s') -
           (∑ s' : S, PM.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * valAt PM rM.r πstar (h.val + 1) s')|
        else 0) +
      (H : ℝ) * (∑ τ : Traj H S A, if τsa τ < H - 1 then trajProb s₀ Pstar πstar.toHist τ else 0) := by
  have hHpos : 0 < H := by omega
  let VM : ℕ → S → ℝ := valAt PM rM.r πstar
  let QM : Fin H → S → A → ℝ := qValAt PM rM.r πstar
  let Δ : Fin (H - 1) → S → A → ℝ := fun h s a =>
    (∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * VM (h.val + 1) s') -
    (∑ s' : S, PM.P ⟨h.val, by omega⟩ s a s' * VM (h.val + 1) s')
  let S_err : ℝ := ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
    ∑ h : Fin (H - 1), if h.val < τsa τ then |Δ h (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2| else 0
  have hJM : J s₀ { trans := PM, rew := rM } πstar.toHist = VM 0 s₀ :=
    J_markov_eq_valAt_zero hH s₀ { trans := PM, rew := rM } πstar
  have hdiff_E : J s₀ { trans := Pstar, rew := rM } πstar.toHist -
      J s₀ { trans := PM, rew := rM } πstar.toHist =
      ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
        (totalReward rM τ - VM 0 (τ ⟨0, hH⟩).1) := by
    rw [hJM]; unfold J; dsimp only
    have hV0 : VM 0 s₀ = ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ * VM 0 (τ ⟨0, hH⟩).1 := by
      have hpw : ∀ τ : Traj H S A,
          trajProb s₀ Pstar πstar.toHist τ * VM 0 (τ ⟨0, hH⟩).1 =
          trajProb s₀ Pstar πstar.toHist τ * VM 0 s₀ := by
        intro τ; by_cases hs : (τ ⟨0, hH⟩).1 = s₀
        · rw [hs]
        · have hz : trajProb s₀ Pstar πstar.toHist τ = 0 := by rw [trajProb_eq_prod]; simp [hHpos, hs]
          rw [hz, zero_mul, zero_mul]
      simp_rw [hpw, ← Finset.sum_mul, sum_trajProb_eq_one, one_mul]
    conv_lhs => rw [hV0]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro τ _; ring
  rw [hdiff_E]
  have hpw_tele : ∀ τ : Traj H S A,
      totalReward rM τ - VM 0 (τ ⟨0, hH⟩).1 =
      (∑ h : Fin H, if h.val ≤ τsa τ then QM h (τ h).1 (τ h).2 - VM h.val (τ h).1 else 0) +
      (∑ h : Fin (H - 1), if h.val < τsa τ then
        rM.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 +
          VM (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 -
          QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
        else 0) +
      (if τsa τ < H - 1 then
        (∑ h : Fin H, if τsa τ ≤ h.val then rM.r h (τ h).1 (τ h).2 else 0) -
          QM ⟨τsa τ, hτsa_lt_H τ⟩ (τ ⟨τsa τ, hτsa_lt_H τ⟩).1 (τ ⟨τsa τ, hτsa_lt_H τ⟩).2
       else 0) := by
    intro τ
    have ht := stopped_telescoping_pointwise hH PM rM πstar τ (τsa τ) (hτsa_lt_H τ)
    have hiff : (τsa τ + 1 < H) ↔ (τsa τ < H - 1) := by omega
    simpa only [hiff] using ht
  simp_rw [hpw_tele, mul_add, Finset.sum_add_distrib]
  -- Part A: first sum = 0 by expect_step_action
  have hpartA : ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
      (∑ h : Fin H, if h.val ≤ τsa τ then QM h (τ h).1 (τ h).2 - VM h.val (τ h).1 else 0) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro h _
    let ind : Hist S A h.val → ℝ := fun hist =>
      if ∃ τ₀ : Traj H S A, trajHist τ₀ h = hist ∧ h.val ≤ τsa τ₀ then 1 else 0
    have hind : ∀ τ : Traj H S A,
        ind (trajHist τ h) = if h.val ≤ τsa τ then 1 else 0 := by
      intro τ; dsimp only [ind]
      by_cases hle : h.val ≤ τsa τ
      · rw [if_pos ⟨τ, rfl, hle⟩, if_pos hle]
      · rw [if_neg, if_neg hle]; rintro ⟨τ₀, hh, hle₀⟩
        exact hle ((hτsa_ge_hist h τ₀ τ hh).mp hle₀)
    have hrew : ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
          (if h.val ≤ τsa τ then QM h (τ h).1 (τ h).2 - VM h.val (τ h).1 else 0) =
        ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
          (ind (trajHist τ h) * (QM h (trajHist τ h).2 (τ h).2 - VM h.val (trajHist τ h).2)) := by
      apply Finset.sum_congr rfl; intro τ _; rw [hind τ]; dsimp only [trajHist]; split_ifs <;> ring
    rw [hrew, expect_step_action s₀ Pstar πstar.toHist h
      (fun hist a => ind hist * (QM h hist.2 a - VM h.val hist.2))]
    apply Finset.sum_eq_zero; intro τ _
    have hinner : ∑ a : A, πstar.toHist.prob h (trajHist τ h) a *
        (ind (trajHist τ h) * (QM h (trajHist τ h).2 a - VM h.val (trajHist τ h).2)) = 0 := by
      have h1 : ∀ a : A, πstar.toHist.prob h (trajHist τ h) a *
          (ind (trajHist τ h) * (QM h (trajHist τ h).2 a - VM h.val (trajHist τ h).2)) =
          ind (trajHist τ h) * (πstar.prob h (trajHist τ h).2 a * QM h (trajHist τ h).2 a -
            πstar.prob h (trajHist τ h).2 a * VM h.val (trajHist τ h).2) := fun a => by
        dsimp only [MarkovPolicy.toHist]; ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, πstar.sum_one,
        one_mul]
      dsimp only [QM, VM]
      rw [← valAt_eq PM rM.r πstar h (trajHist τ h).2, sub_self, mul_zero]
    rw [hinner, mul_zero]
  -- Part B: second sum = E[∑_{h < τsa} Δ_h] by expect_step_trans
  have hpartB : ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
      (∑ h : Fin (H - 1), if h.val < τsa τ then
        rM.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 +
          VM (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 -
          QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
        else 0) =
      ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
        ∑ h : Fin (H - 1), if h.val < τsa τ then Δ h (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0 := by
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro h _
    let ind : (Fin (h.val + 1) → S × A) → ℝ := fun p =>
      if ∃ τ₀ : Traj H S A, trajPrefix (h.val + 1) (by omega) τ₀ = p ∧ h.val < τsa τ₀ then 1 else 0
    have hind : ∀ τ : Traj H S A,
        ind (trajPrefix (h.val + 1) (by omega) τ) = if h.val < τsa τ then 1 else 0 := by
      intro τ; dsimp only [ind]
      by_cases hlt : h.val < τsa τ
      · rw [if_pos ⟨τ, rfl, hlt⟩, if_pos hlt]
      · rw [if_neg, if_neg hlt]; rintro ⟨τ₀, hp, hlt₀⟩
        exact hlt ((hτsa_gt_prefix h.val (by omega) τ₀ τ hp).mp hlt₀)
    have htrans := expect_step_trans s₀ Pstar πstar.toHist ⟨h.val, by omega⟩ (by dsimp; omega) ind (VM (h.val + 1))
    have hrew_l : ∀ τ : Traj H S A,
        trajProb s₀ Pstar πstar.toHist τ *
          (if h.val < τsa τ then
            rM.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 +
              VM (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 -
              QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
           else 0) =
        trajProb s₀ Pstar πstar.toHist τ *
          (ind (trajPrefix (h.val + 1) (by omega) τ) * VM (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1) -
        trajProb s₀ Pstar πstar.toHist τ *
          (ind (trajPrefix (h.val + 1) (by omega) τ) *
            ∑ s' : S, PM.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * VM (h.val + 1) s') := by
      intro τ; rw [hind τ]
      have hq : QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 =
          rM.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 +
            ∑ s' : S, PM.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * VM (h.val + 1) s' := by
        dsimp only [QM, qValAt]; rw [if_pos (by omega)]
      rw [hq]; split_ifs <;> ring
    simp_rw [hrew_l, Finset.sum_sub_distrib, htrans, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro τ _
    rw [hind τ]; dsimp only [Δ]; split_ifs <;> ring
  rw [hpartA, zero_add, hpartB]
  have htri := abs_add_le
    (∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
      ∑ h : Fin (H - 1), if h.val < τsa τ then Δ h (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0)
    (∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
      if τsa τ < H - 1 then
        (∑ h : Fin H, if τsa τ ≤ h.val then rM.r h (τ h).1 (τ h).2 else 0) -
          QM ⟨τsa τ, hτsa_lt_H τ⟩ (τ ⟨τsa τ, hτsa_lt_H τ⟩).1 (τ ⟨τsa τ, hτsa_lt_H τ⟩).2
      else 0)
  have hB_le : |∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
      ∑ h : Fin (H - 1), if h.val < τsa τ then Δ h (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0| ≤ S_err := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun τ _ => ?_))
    rw [abs_mul, abs_of_nonneg (trajProb_nonneg _ _ _ _)]
    apply mul_le_mul_of_nonneg_left _ (trajProb_nonneg _ _ _ _)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun h _ => ?_))
    split_ifs <;> simp
  have hC_le : |∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
      if τsa τ < H - 1 then
        (∑ h : Fin H, if τsa τ ≤ h.val then rM.r h (τ h).1 (τ h).2 else 0) -
          QM ⟨τsa τ, hτsa_lt_H τ⟩ (τ ⟨τsa τ, hτsa_lt_H τ⟩).1 (τ ⟨τsa τ, hτsa_lt_H τ⟩).2
      else 0| ≤
      (H : ℝ) * ∑ τ : Traj H S A, if τsa τ < H - 1 then trajProb s₀ Pstar πstar.toHist τ else 0 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro τ _
    by_cases hlt : τsa τ < H - 1
    · rw [if_pos hlt, if_pos hlt, abs_mul, abs_of_nonneg (trajProb_nonneg _ _ _ _)]
      have hrem_nn : 0 ≤ ∑ h : Fin H, if τsa τ ≤ h.val then rM.r h (τ h).1 (τ h).2 else 0 :=
        Finset.sum_nonneg (fun h _ => by split_ifs; exact rM.nonneg _ _ _; exact le_refl 0)
      have hrem_le : (∑ h : Fin H, if τsa τ ≤ h.val then rM.r h (τ h).1 (τ h).2 else 0) ≤ (H : ℝ) := by
        calc ∑ h : Fin H, (if τsa τ ≤ h.val then rM.r h (τ h).1 (τ h).2 else 0)
            ≤ ∑ _h : Fin H, (1 : ℝ) := Finset.sum_le_sum (fun h _ => by split_ifs; exact rM.le_one _ _ _; exact zero_le_one)
          _ = (H : ℝ) := by simp
      have hq_bd := qValAt_bounds PM rM πstar ⟨τsa τ, hτsa_lt_H τ⟩
        (τ ⟨τsa τ, hτsa_lt_H τ⟩).1 (τ ⟨τsa τ, hτsa_lt_H τ⟩).2
      have habs : |(∑ h : Fin H, if τsa τ ≤ h.val then rM.r h (τ h).1 (τ h).2 else 0) -
          QM ⟨τsa τ, hτsa_lt_H τ⟩ (τ ⟨τsa τ, hτsa_lt_H τ⟩).1 (τ ⟨τsa τ, hτsa_lt_H τ⟩).2| ≤ (H : ℝ) := by
        rw [abs_le]; constructor <;> linarith only [hrem_nn, hrem_le, hq_bd.1, hq_bd.2]
      have hmul := mul_le_mul_of_nonneg_left habs (trajProb_nonneg s₀ Pstar πstar.toHist τ)
      linarith only [hmul]
    · rw [if_neg hlt, if_neg hlt, mul_zero, abs_zero, mul_zero]
  exact le_trans htri (add_le_add hB_le hC_le)

-- Step 4 helper for Lemma 4.5: self-bounding Law of Total Variance under (P*, π*)
lemma lemma4_5_step4_variance {H : ℕ} (hH : 1 ≤ H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (Pstar PM : TransKernel H S A) (rM : RewardFn H S A)
    (πstar : MarkovPolicy H S A) (τsa : Traj H S A → ℕ)
    (hτsa_lt_H : ∀ τ, τsa τ < H)
    (hτsa_gt_prefix : ∀ (h : ℕ) (hh : h + 1 < H) (τ₁ τ₂ : Traj H S A),
      trajPrefix (h + 1) (le_of_lt hh) τ₁ = trajPrefix (h + 1) (le_of_lt hh) τ₂ → (h < τsa τ₁ ↔ h < τsa τ₂))
    (hτsa_ge_hist : ∀ (h : Fin H) (τ₁ τ₂ : Traj H S A),
      trajHist τ₁ h = trajHist τ₂ h → (h.val ≤ τsa τ₁ ↔ h.val ≤ τsa τ₂)) :
    (∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
      ∑ h : Fin (H - 1), if h.val < τsa τ then
        finVar (Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2)
          (valAt PM rM.r πstar (h.val + 1))
      else 0) ≤
    3 * (H : ℝ) ^ 2 + 2 * (H : ℝ) *
      (∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
        ∑ h : Fin (H - 1), if h.val < τsa τ then
          |(∑ s' : S, Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * valAt PM rM.r πstar (h.val + 1) s') -
           (∑ s' : S, PM.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * valAt PM rM.r πstar (h.val + 1) s')|
        else 0) := by
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  let VM : ℕ → S → ℝ := valAt PM rM.r πstar
  let QM : Fin H → S → A → ℝ := qValAt PM rM.r πstar
  let Δ : Fin (H - 1) → S → A → ℝ := fun h s a =>
    (∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * VM (h.val + 1) s') -
    (∑ s' : S, PM.P ⟨h.val, by omega⟩ s a s' * VM (h.val + 1) s')
  let S_err : ℝ := ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
    ∑ h : Fin (H - 1), if h.val < τsa τ then |Δ h (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2| else 0
  let varSum : ℝ := ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
    ∑ h : Fin (H - 1), if h.val < τsa τ then
      finVar (Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2) (VM (h.val + 1))
    else 0
  change varSum ≤ 3 * (H : ℝ) ^ 2 + 2 * (H : ℝ) * S_err
  -- Pointwise variance bound at each (h, s, a)
  have hvar_pw : ∀ (h : Fin (H - 1)) (s : S) (a : A),
      finVar (Pstar.P ⟨h.val, by omega⟩ s a) (VM (h.val + 1)) ≤
      (∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * VM (h.val + 1) s' ^ 2) -
        QM ⟨h.val, by omega⟩ s a ^ 2 +
        2 * (H : ℝ) * rM.r ⟨h.val, by omega⟩ s a + 2 * (H : ℝ) * |Δ h s a| := by
    intro h s a
    rw [finVar_eq_sub_sq (Pstar.sum_one ⟨h.val, by omega⟩ s a)]
    set Ep := ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * VM (h.val + 1) s'
    set Em := ∑ s' : S, PM.P ⟨h.val, by omega⟩ s a s' * VM (h.val + 1) s'
    have hq_eq : QM ⟨h.val, by omega⟩ s a = rM.r ⟨h.val, by omega⟩ s a + Em := by
      dsimp only [QM, qValAt]; rw [if_pos (by omega)]
    have hEp_bd : 0 ≤ Ep ∧ Ep ≤ (H : ℝ) := by
      constructor
      · exact Finset.sum_nonneg (fun s' _ => mul_nonneg (Pstar.nonneg _ _ _ _) (valAt_bounds PM rM πstar _ s').1)
      · calc Ep ≤ ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * (H : ℝ) :=
              Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left
                (le_trans (valAt_bounds PM rM πstar _ s').2 (by exact_mod_cast Nat.sub_le H _))
                (Pstar.nonneg _ _ _ _))
          _ = (H : ℝ) := by rw [← Finset.sum_mul, Pstar.sum_one, one_mul]
    have hEm_bd : 0 ≤ Em ∧ Em ≤ (H : ℝ) := by
      constructor
      · exact Finset.sum_nonneg (fun s' _ => mul_nonneg (PM.nonneg _ _ _ _) (valAt_bounds PM rM πstar _ s').1)
      · calc Em ≤ ∑ s' : S, PM.P ⟨h.val, by omega⟩ s a s' * (H : ℝ) :=
              Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left
                (le_trans (valAt_bounds PM rM πstar _ s').2 (by exact_mod_cast Nat.sub_le H _))
                (PM.nonneg _ _ _ _))
          _ = (H : ℝ) := by rw [← Finset.sum_mul, PM.sum_one, one_mul]
    have hΔ_eq : Ep - Em = Δ h s a := rfl
    have hdiff1 : Em ^ 2 - Ep ^ 2 ≤ 2 * (H : ℝ) * |Δ h s a| := by
      have hfac : Em ^ 2 - Ep ^ 2 = -(Ep + Em) * (Ep - Em) := by ring
      have hle1 : -(Ep + Em) * (Ep - Em) ≤ (Ep + Em) * |Ep - Em| := by
        have : -(Ep - Em) ≤ |Ep - Em| := neg_le_abs _
        have hnn : 0 ≤ Ep + Em := by linarith only [hEp_bd.1, hEm_bd.1]
        nlinarith only [this, hnn]
      have hsum_le : Ep + Em ≤ 2 * (H : ℝ) := by linarith only [hEp_bd.2, hEm_bd.2]
      nlinarith only [hfac, hle1, hsum_le, abs_nonneg (Ep - Em), hΔ_eq]
    have hdiff2 : QM ⟨h.val, by omega⟩ s a ^ 2 - Em ^ 2 ≤ 2 * (H : ℝ) * rM.r ⟨h.val, by omega⟩ s a := by
      have hq_le := (qValAt_bounds PM rM πstar ⟨h.val, by omega⟩ s a).2
      have hfac : QM ⟨h.val, by omega⟩ s a ^ 2 - Em ^ 2 =
          (QM ⟨h.val, by omega⟩ s a + Em) * rM.r ⟨h.val, by omega⟩ s a := by rw [hq_eq]; ring
      have hr_nn := rM.nonneg ⟨h.val, by omega⟩ s a
      nlinarith only [hfac, hq_le, hEm_bd.2, hr_nn]
    linarith only [hdiff1, hdiff2]
  -- Replace E_{P*}[V^2] by V(s_{h+1})^2 via expect_step_trans and telescope!
  have htele_sq : ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
      (∑ h : Fin (H - 1), if h.val < τsa τ then
        (∑ s' : S, Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * VM (h.val + 1) s' ^ 2) -
        QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) ≤ (H : ℝ) ^ 2 := by
    have hswap : ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
          (∑ h : Fin (H - 1), if h.val < τsa τ then
            (∑ s' : S, Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * VM (h.val + 1) s' ^ 2) -
            QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) =
        ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
          (∑ h : Fin (H - 1), if h.val < τsa τ then
            VM (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 ^ 2 -
            QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) := by
      simp_rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro h _
      let ind : (Fin (h.val + 1) → S × A) → ℝ := fun p =>
        if ∃ τ₀ : Traj H S A, trajPrefix (h.val + 1) (by omega) τ₀ = p ∧ h.val < τsa τ₀ then 1 else 0
      have hind : ∀ τ : Traj H S A, ind (trajPrefix (h.val + 1) (by omega) τ) = if h.val < τsa τ then 1 else 0 := by
        intro τ; dsimp only [ind]
        by_cases hlt : h.val < τsa τ
        · rw [if_pos ⟨τ, rfl, hlt⟩, if_pos hlt]
        · rw [if_neg, if_neg hlt]; rintro ⟨τ₀, hp, hlt₀⟩; exact hlt ((hτsa_gt_prefix h.val (by omega) τ₀ τ hp).mp hlt₀)
      have htr := expect_step_trans s₀ Pstar πstar.toHist ⟨h.val, by omega⟩ (by dsimp; omega) ind (fun s' => VM (h.val + 1) s' ^ 2)
      have hl : ∀ τ : Traj H S A,
          trajProb s₀ Pstar πstar.toHist τ *
            (if h.val < τsa τ then
              (∑ s' : S, Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * VM (h.val + 1) s' ^ 2) -
              QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) =
          trajProb s₀ Pstar πstar.toHist τ *
            (ind (trajPrefix (h.val + 1) (by omega) τ) *
              ∑ s' : S, Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * VM (h.val + 1) s' ^ 2) -
          trajProb s₀ Pstar πstar.toHist τ *
            (if h.val < τsa τ then QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) := by
        intro τ; rw [hind τ]; split_ifs <;> ring
      have hr : ∀ τ : Traj H S A,
          trajProb s₀ Pstar πstar.toHist τ *
            (if h.val < τsa τ then
              VM (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 ^ 2 -
              QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) =
          trajProb s₀ Pstar πstar.toHist τ *
            (ind (trajPrefix (h.val + 1) (by omega) τ) * VM (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 ^ 2) -
          trajProb s₀ Pstar πstar.toHist τ *
            (if h.val < τsa τ then QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) := by
        intro τ; rw [hind τ]; split_ifs <;> ring
      simp_rw [hl, hr, Finset.sum_sub_distrib]
      rw [← htr]
    rw [hswap]
    have hpw_sq : ∀ τ : Traj H S A,
        (∑ h : Fin (H - 1), if h.val < τsa τ then
          VM (h.val + 1) (τ ⟨h.val + 1, by omega⟩).1 ^ 2 -
          QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) =
        (QM ⟨τsa τ, hτsa_lt_H τ⟩ (τ ⟨τsa τ, hτsa_lt_H τ⟩).1 (τ ⟨τsa τ, hτsa_lt_H τ⟩).2 ^ 2 -
          VM 0 (τ ⟨0, hH⟩).1 ^ 2) +
        (∑ h : Fin H, if h.val ≤ τsa τ then VM h.val (τ h).1 ^ 2 - QM h (τ h).1 (τ h).2 ^ 2 else 0) :=
      fun τ => stopped_sq_telescoping_pointwise hH VM QM τ (τsa τ) (hτsa_lt_H τ)
    simp_rw [hpw_sq, mul_add, Finset.sum_add_distrib]
    have hjensen : ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
        (∑ h : Fin H, if h.val ≤ τsa τ then VM h.val (τ h).1 ^ 2 - QM h (τ h).1 (τ h).2 ^ 2 else 0) ≤ 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_nonpos; intro h _
      let ind : Hist S A h.val → ℝ := fun hist =>
        if ∃ τ₀ : Traj H S A, trajHist τ₀ h = hist ∧ h.val ≤ τsa τ₀ then 1 else 0
      have hind : ∀ τ : Traj H S A, ind (trajHist τ h) = if h.val ≤ τsa τ then 1 else 0 := by
        intro τ; dsimp only [ind]
        by_cases hle : h.val ≤ τsa τ
        · rw [if_pos ⟨τ, rfl, hle⟩, if_pos hle]
        · rw [if_neg, if_neg hle]; rintro ⟨τ₀, hh, hle₀⟩; exact hle ((hτsa_ge_hist h τ₀ τ hh).mp hle₀)
      have hrew : ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
            (if h.val ≤ τsa τ then VM h.val (τ h).1 ^ 2 - QM h (τ h).1 (τ h).2 ^ 2 else 0) =
          ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
            (ind (trajHist τ h) * (VM h.val (trajHist τ h).2 ^ 2 - QM h (trajHist τ h).2 (τ h).2 ^ 2)) := by
        apply Finset.sum_congr rfl; intro τ _; rw [hind τ]; dsimp only [trajHist]; split_ifs <;> ring
      rw [hrew, expect_step_action s₀ Pstar πstar.toHist h
        (fun hist a => ind hist * (VM h.val hist.2 ^ 2 - QM h hist.2 a ^ 2))]
      apply Finset.sum_nonpos; intro τ _
      apply mul_nonpos_of_nonneg_of_nonpos (trajProb_nonneg _ _ _ _)
      have hinner : ∑ a : A, πstar.toHist.prob h (trajHist τ h) a *
          (ind (trajHist τ h) * (VM h.val (trajHist τ h).2 ^ 2 - QM h (trajHist τ h).2 a ^ 2)) =
          ind (trajHist τ h) * (VM h.val (trajHist τ h).2 ^ 2 -
            ∑ a : A, πstar.prob h (trajHist τ h).2 a * QM h (trajHist τ h).2 a ^ 2) := by
        have h1 : ∀ a : A, πstar.toHist.prob h (trajHist τ h) a *
            (ind (trajHist τ h) * (VM h.val (trajHist τ h).2 ^ 2 - QM h (trajHist τ h).2 a ^ 2)) =
            ind (trajHist τ h) * (πstar.prob h (trajHist τ h).2 a * VM h.val (trajHist τ h).2 ^ 2 -
              πstar.prob h (trajHist τ h).2 a * QM h (trajHist τ h).2 a ^ 2) := fun a => by
          dsimp only [MarkovPolicy.toHist]; ring
        simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, πstar.sum_one, one_mul]
      rw [hinner]
      have hind_nn : 0 ≤ ind (trajHist τ h) := by dsimp only [ind]; split_ifs <;> norm_num
      have hcs := finset_sq_sum_le_weighted Finset.univ
        (fun a : A => πstar.prob h (trajHist τ h).2 a)
        (fun a : A => QM h (trajHist τ h).2 a)
        (fun a _ => πstar.nonneg _ _ _) (πstar.sum_one _ _)
      have hveq : VM h.val (trajHist τ h).2 = ∑ a : A, πstar.prob h (trajHist τ h).2 a * QM h (trajHist τ h).2 a :=
        valAt_eq PM rM.r πstar h (trajHist τ h).2
      rw [← hveq] at hcs
      exact mul_nonpos_of_nonneg_of_nonpos hind_nn (by linarith only [hcs])
    have hQ2_le : ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
        (QM ⟨τsa τ, hτsa_lt_H τ⟩ (τ ⟨τsa τ, hτsa_lt_H τ⟩).1 (τ ⟨τsa τ, hτsa_lt_H τ⟩).2 ^ 2 -
          VM 0 (τ ⟨0, hH⟩).1 ^ 2) ≤ (H : ℝ) ^ 2 := by
      calc ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
              (QM ⟨τsa τ, hτsa_lt_H τ⟩ (τ ⟨τsa τ, hτsa_lt_H τ⟩).1 (τ ⟨τsa τ, hτsa_lt_H τ⟩).2 ^ 2 -
                VM 0 (τ ⟨0, hH⟩).1 ^ 2)
          ≤ ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ * (H : ℝ) ^ 2 := by
            apply Finset.sum_le_sum; intro τ _
            apply mul_le_mul_of_nonneg_left _ (trajProb_nonneg _ _ _ _)
            have hq := qValAt_bounds PM rM πstar ⟨τsa τ, hτsa_lt_H τ⟩
              (τ ⟨τsa τ, hτsa_lt_H τ⟩).1 (τ ⟨τsa τ, hτsa_lt_H τ⟩).2
            nlinarith only [hq.1, hq.2, sq_nonneg (VM 0 (τ ⟨0, hH⟩).1)]
        _ = (H : ℝ) ^ 2 := by rw [← Finset.sum_mul, sum_trajProb_eq_one, one_mul]
    linarith only [hQ2_le, hjensen]
  have hr_sum_le : ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
      (∑ h : Fin (H - 1), if h.val < τsa τ then 2 * (H : ℝ) * rM.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0) ≤
      2 * (H : ℝ) ^ 2 := by
    calc ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
            (∑ h : Fin (H - 1), if h.val < τsa τ then 2 * (H : ℝ) * rM.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0)
        ≤ ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ * (2 * (H : ℝ) ^ 2) := by
          apply Finset.sum_le_sum; intro τ _
          apply mul_le_mul_of_nonneg_left _ (trajProb_nonneg _ _ _ _)
          calc ∑ h : Fin (H - 1), (if h.val < τsa τ then 2 * (H : ℝ) * rM.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0)
              ≤ ∑ _h : Fin (H - 1), (2 * (H : ℝ)) := by
                apply Finset.sum_le_sum; intro h _
                split_ifs
                · have hr1 := rM.le_one ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
                  nlinarith only [hr1, hH_pos]
                · linarith only [hH_pos]
            _ = ((H - 1 : ℕ) : ℝ) * (2 * (H : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (H : ℝ) * (2 * (H : ℝ)) := by
                have hle : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
                nlinarith only [hle, hH_pos]
            _ = 2 * (H : ℝ) ^ 2 := by ring
      _ = 2 * (H : ℝ) ^ 2 := by rw [← Finset.sum_mul, sum_trajProb_eq_one, one_mul]
  have hsplit_varSum : varSum ≤
      (∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
        ∑ h : Fin (H - 1), if h.val < τsa τ then
          (∑ s' : S, Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * VM (h.val + 1) s' ^ 2) -
          QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) +
      (∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
        ∑ h : Fin (H - 1), if h.val < τsa τ then
          2 * (H : ℝ) * rM.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0) +
      2 * (H : ℝ) * S_err := by
    dsimp only [varSum, S_err]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro τ _
    have hfac : trajProb s₀ Pstar πstar.toHist τ *
          (∑ h : Fin (H - 1), if h.val < τsa τ then
            (∑ s' : S, Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * VM (h.val + 1) s' ^ 2) -
            QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 else 0) +
        trajProb s₀ Pstar πstar.toHist τ *
          (∑ h : Fin (H - 1), if h.val < τsa τ then
            2 * (H : ℝ) * rM.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0) +
        2 * (H : ℝ) * (trajProb s₀ Pstar πstar.toHist τ *
          ∑ h : Fin (H - 1), if h.val < τsa τ then |Δ h (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2| else 0) =
        trajProb s₀ Pstar πstar.toHist τ *
          ∑ h : Fin (H - 1), if h.val < τsa τ then
            ((∑ s' : S, Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 s' * VM (h.val + 1) s' ^ 2) -
              QM ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 ^ 2 +
              2 * (H : ℝ) * rM.r ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 +
              2 * (H : ℝ) * |Δ h (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2|) else 0 := by
      rw [← mul_assoc, mul_comm (2 * (H : ℝ)), mul_assoc, ← mul_add, ← mul_add, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro h _; split_ifs <;> ring
    rw [hfac]
    apply mul_le_mul_of_nonneg_left _ (trajProb_nonneg _ _ _ _)
    apply Finset.sum_le_sum; intro h _
    split_ifs
    · exact hvar_pw h (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2
    · exact le_refl 0
  linarith only [hsplit_varSum, htele_sq, hr_sum_le]

-- Lemma 4.5 (Variance-Aware Stopped Transition-Error Bound)
theorem lemma4_5_transition_error {H : ℕ} (hH : 1 ≤ H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (s₀ : S) (Pstar PM : TransKernel H S A) (rM : RewardFn H S A)
    (μ πstar : MarkovPolicy H S A) {C εn : ℝ}
    (hcov : HasCoverage s₀ Pstar μ πstar C)
    (hε0 : 0 < εn) (hε_lt : εn < 1 / 20)
    (hW_mu : (∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
        min 1 (trajHellingerSum PM Pstar τ)) ≤ 5 * εn) :
    |J s₀ { trans := Pstar, rew := rM } πstar.toHist -
      J s₀ { trans := PM, rew := rM } πstar.toHist| ≤
      62 * (H : ℝ) * Real.sqrt (C * εn) + 800 * (H : ℝ) * C * εn +
        180 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3) := by
  have hC1 : 1 ≤ C := hcov.one_le hH
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  have hHpos : 0 < H := by omega
  have hlog_nn : 0 ≤ Real.logb 2 (1 / εn) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    rw [one_le_div hε0]; linarith only [hε_lt]
  by_cases hH2 : H < 2
  · have hH1 : H = 1 := by omega
    have hJeq : J s₀ { trans := Pstar, rew := rM } πstar.toHist =
        J s₀ { trans := PM, rew := rM } πstar.toHist := by
      unfold J; apply Finset.sum_congr rfl; intro τ _
      congr 1; rw [trajProb_eq_prod, trajProb_eq_prod]
      have h0 : H - 1 = 0 := by omega
      have hp1 : (∏ h : Fin (H - 1), Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 (τ ⟨h.val + 1, by omega⟩).1) = 1 :=
        Finset.prod_eq_one (fun h _ => absurd h.isLt (by omega))
      have hp2 : (∏ h : Fin (H - 1), PM.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 (τ ⟨h.val + 1, by omega⟩).1) = 1 :=
        Finset.prod_eq_one (fun h _ => absurd h.isLt (by omega))
      rw [hp1, hp2]
    rw [hJeq, sub_self, abs_zero]
    have h1 : 0 ≤ 62 * (H : ℝ) * Real.sqrt (C * εn) := by positivity
    have h2 : 0 ≤ 800 * (H : ℝ) * C * εn := by positivity
    have h3 : 0 ≤ 180 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3) := by
      have : 0 ≤ Real.logb 2 (1 / εn) + 3 := by linarith only [hlog_nn]
      positivity
    linarith only [h1, h2, h3]
  push_neg at hH2
  let d : Fin H → S → A → ℝ := stepHellinger PM Pstar
  have hd_nn : ∀ h s a, 0 ≤ d h s a := stepHellinger_nonneg PM Pstar
  obtain ⟨τsa, hτsa_lt_H, hτsa_gt_prefix, hτsa_ge_hist, hD_le, hPpi_hit⟩ :=
    lemma4_5_stopping_bounds hH2 s₀ Pstar PM μ πstar hcov hε0 hε_lt hW_mu
  let VM : ℕ → S → ℝ := valAt PM rM.r πstar
  let Δ : Fin (H - 1) → S → A → ℝ := fun h s a =>
    (∑ s' : S, Pstar.P ⟨h.val, by omega⟩ s a s' * VM (h.val + 1) s') -
    (∑ s' : S, PM.P ⟨h.val, by omega⟩ s a s' * VM (h.val + 1) s')
  let S_err : ℝ := ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
    ∑ h : Fin (H - 1), if h.val < τsa τ then |Δ h (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2| else 0
  have hS_nn : 0 ≤ S_err :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (trajProb_nonneg _ _ _ _)
      (Finset.sum_nonneg (fun _ _ => by split_ifs; exact abs_nonneg _; exact le_refl 0)))
  have hstep3 : |J s₀ { trans := Pstar, rew := rM } πstar.toHist -
      J s₀ { trans := PM, rew := rM } πstar.toHist| ≤
      S_err + (H : ℝ) * (∑ τ : Traj H S A, if τsa τ < H - 1 then trajProb s₀ Pstar πstar.toHist τ else 0) :=
    lemma4_5_step3_telescoping hH s₀ Pstar PM rM πstar τsa hτsa_lt_H hτsa_gt_prefix hτsa_ge_hist
  let varSum : ℝ := ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
    ∑ h : Fin (H - 1), if h.val < τsa τ then
      finVar (Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2) (VM (h.val + 1))
    else 0
  have hvarSum_nn : 0 ≤ varSum :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (trajProb_nonneg _ _ _ _)
      (Finset.sum_nonneg (fun h _ => by split_ifs; exact finVar_nonneg (Pstar.nonneg _ _ _) _; exact le_refl 0)))
  have hvarSum_le : varSum ≤ 3 * (H : ℝ) ^ 2 + 2 * (H : ℝ) * S_err :=
    lemma4_5_step4_variance hH s₀ Pstar PM rM πstar τsa hτsa_lt_H hτsa_gt_prefix hτsa_ge_hist
  -- Stopped Hellinger sum ≤ 40 * C * εn (from lemma4_5_stopping_bounds)
  let D_stop : ℝ := ∑ τ : Traj H S A, trajProb s₀ Pstar πstar.toHist τ *
    ∑ h : Fin (H - 1), if h.val < τsa τ then d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 else 0
  have hD_nn : 0 ≤ D_stop :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (trajProb_nonneg _ _ _ _)
      (Finset.sum_nonneg (fun _ _ => by split_ifs; exact hd_nn _ _ _; exact le_refl 0)))
  have hD_le' : D_stop ≤ 40 * C * εn := hD_le
  -- Cauchy-Schwarz + Hellinger-to-variance + AM-GM -> S_err ≤ 62 H √(C εn) + 800 H C εn
  have hS_bound : S_err ≤ 62 * (H : ℝ) * Real.sqrt (C * εn) + 800 * (H : ℝ) * C * εn := by
    have hhel_sum : S_err ≤
        2 * Real.sqrt 2 * (∑ τ : Traj H S A, ∑ h : Fin (H - 1),
          if h.val < τsa τ then
            trajProb s₀ Pstar πstar.toHist τ *
              Real.sqrt (finVar (Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2) (VM (h.val + 1))) *
              Real.sqrt (d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2)
          else 0) +
        2 * (H : ℝ) * D_stop := by
      dsimp only [S_err, D_stop]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro τ _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro h _
      by_cases hlt : h.val < τsa τ
      · rw [if_pos hlt, if_pos hlt, if_pos hlt]
        have hhel := abs_expect_sub_le_hellinger (B := (H : ℝ))
          (Pstar.nonneg ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2)
          (Pstar.sum_one ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2)
          (PM.nonneg ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2)
          (PM.sum_one ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2)
          (fun s' => ⟨(valAt_bounds PM rM πstar (h.val + 1) s').1,
            le_trans (valAt_bounds PM rM πstar (h.val + 1) s').2 (by exact_mod_cast Nat.sub_le H (h.val + 1))⟩)
        have hhel_symm : hellingerSq (Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2)
            (PM.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2) =
            d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2 := by
          unfold d stepHellinger hellingerSq
          congr 1; apply Finset.sum_congr rfl; intro s' _; ring
        rw [hhel_symm] at hhel
        have hsqrt_split : Real.sqrt (2 * finVar (Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2) (VM (h.val + 1)) *
            d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2) =
            Real.sqrt 2 * Real.sqrt (finVar (Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2) (VM (h.val + 1))) *
            Real.sqrt (d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2) := by
          rw [Real.sqrt_mul (mul_nonneg (by norm_num) (finVar_nonneg (Pstar.nonneg _ _ _) _)),
              Real.sqrt_mul (by norm_num)]
        rw [hsqrt_split] at hhel
        have hmul := mul_le_mul_of_nonneg_left hhel (trajProb_nonneg s₀ Pstar πstar.toHist τ)
        dsimp only [Δ]; linarith only [hmul]
      · rw [if_neg hlt, if_neg hlt, if_neg hlt]; simp
    have hcs_pair : (∑ τ : Traj H S A, ∑ h : Fin (H - 1),
          if h.val < τsa τ then
            trajProb s₀ Pstar πstar.toHist τ *
              Real.sqrt (finVar (Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2) (VM (h.val + 1))) *
              Real.sqrt (d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2)
          else 0) ≤ Real.sqrt (varSum * D_stop) := by
      let u : Traj H S A × Fin (H - 1) → ℝ := fun x =>
        if x.2.val < τsa x.1 then
          Real.sqrt (trajProb s₀ Pstar πstar.toHist x.1) *
            Real.sqrt (finVar (Pstar.P ⟨x.2.val, by omega⟩ (x.1 ⟨x.2.val, by omega⟩).1 (x.1 ⟨x.2.val, by omega⟩).2) (VM (x.2.val + 1)))
        else 0
      let v : Traj H S A × Fin (H - 1) → ℝ := fun x =>
        if x.2.val < τsa x.1 then
          Real.sqrt (trajProb s₀ Pstar πstar.toHist x.1) *
            Real.sqrt (d ⟨x.2.val, by omega⟩ (x.1 ⟨x.2.val, by omega⟩).1 (x.1 ⟨x.2.val, by omega⟩).2)
        else 0
      have hrew : (∑ τ : Traj H S A, ∑ h : Fin (H - 1),
          if h.val < τsa τ then
            trajProb s₀ Pstar πstar.toHist τ *
              Real.sqrt (finVar (Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2) (VM (h.val + 1))) *
              Real.sqrt (d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2)
          else 0) = ∑ x : Traj H S A × Fin (H - 1), u x * v x := by
        rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro τ _
        apply Finset.sum_congr rfl; intro h _; dsimp only [u, v]
        by_cases hlt : h.val < τsa τ
        · rw [if_pos hlt, if_pos hlt, if_pos hlt]
          have hsq := Real.mul_self_sqrt (trajProb_nonneg s₀ Pstar πstar.toHist τ)
          calc trajProb s₀ Pstar πstar.toHist τ *
                  Real.sqrt (finVar (Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2) (VM (h.val + 1))) *
                  Real.sqrt (d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2)
              = (Real.sqrt (trajProb s₀ Pstar πstar.toHist τ) * Real.sqrt (trajProb s₀ Pstar πstar.toHist τ)) *
                  Real.sqrt (finVar (Pstar.P ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2) (VM (h.val + 1))) *
                  Real.sqrt (d ⟨h.val, by omega⟩ (τ ⟨h.val, by omega⟩).1 (τ ⟨h.val, by omega⟩).2) := by rw [hsq]
            _ = _ := by ring
        · rw [if_neg hlt, if_neg hlt, if_neg hlt, mul_zero]
      have hu2 : ∑ x : Traj H S A × Fin (H - 1), u x ^ 2 = varSum := by
        rw [Fintype.sum_prod_type]; dsimp only [varSum]
        apply Finset.sum_congr rfl; intro τ _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h _; dsimp only [u]
        by_cases hlt : h.val < τsa τ
        · rw [if_pos hlt, if_pos hlt, mul_pow, Real.sq_sqrt (trajProb_nonneg _ _ _ _),
              Real.sq_sqrt (finVar_nonneg (Pstar.nonneg _ _ _) _)]
        · rw [if_neg hlt, if_neg hlt, zero_pow (by decide), mul_zero]
      have hv2 : ∑ x : Traj H S A × Fin (H - 1), v x ^ 2 = D_stop := by
        rw [Fintype.sum_prod_type]; dsimp only [D_stop]
        apply Finset.sum_congr rfl; intro τ _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h _; dsimp only [v]
        by_cases hlt : h.val < τsa τ
        · rw [if_pos hlt, if_pos hlt, mul_pow, Real.sq_sqrt (trajProb_nonneg _ _ _ _),
              Real.sq_sqrt (hd_nn _ _ _)]
        · rw [if_neg hlt, if_neg hlt, zero_pow (by decide), mul_zero]
      rw [hrew]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      rw [hu2, hv2] at hcs
      have hlhs_nn : 0 ≤ ∑ x : Traj H S A × Fin (H - 1), u x * v x :=
        Finset.sum_nonneg (fun x _ => by
          dsimp only [u, v]; split_ifs <;> positivity)
      have hsq : (∑ x : Traj H S A × Fin (H - 1), u x * v x) ^ 2 ≤ (Real.sqrt (varSum * D_stop)) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg hvarSum_nn hD_nn)]; exact hcs
      nlinarith only [hsq, hlhs_nn, Real.sqrt_nonneg (varSum * D_stop)]
    have hprod_bound : 2 * Real.sqrt 2 * Real.sqrt (varSum * D_stop) ≤
        8 * Real.sqrt 15 * (H : ℝ) * Real.sqrt (C * εn) + (1 / 2 : ℝ) * S_err + 320 * (H : ℝ) * C * εn := by
      have h1 : varSum * D_stop ≤ (3 * (H : ℝ) ^ 2 + 2 * (H : ℝ) * S_err) * (40 * C * εn) :=
        mul_le_mul hvarSum_le hD_le' hD_nn (by positivity)
      have h2 : Real.sqrt (varSum * D_stop) ≤
          Real.sqrt (120 * (H : ℝ) ^ 2 * (C * εn)) + Real.sqrt (80 * ((H : ℝ) * C * εn) * S_err) := by
        have hrew : (3 * (H : ℝ) ^ 2 + 2 * (H : ℝ) * S_err) * (40 * C * εn) =
            120 * (H : ℝ) ^ 2 * (C * εn) + 80 * ((H : ℝ) * C * εn) * S_err := by ring
        rw [hrew] at h1
        exact le_trans (Real.sqrt_le_sqrt h1) (sqrt_add_le (by positivity) (by positivity))
      have ha : 2 * Real.sqrt 2 * Real.sqrt (120 * (H : ℝ) ^ 2 * (C * εn)) =
          8 * Real.sqrt 15 * (H : ℝ) * Real.sqrt (C * εn) := by
        have h120 : 120 * (H : ℝ) ^ 2 * (C * εn) = (120 * (H : ℝ) ^ 2) * (C * εn) := by ring
        have h15 : (2 : ℝ) * (120 : ℝ) = (16 : ℝ) * 15 := by norm_num
        rw [h120, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
            Real.sqrt_sq hH_pos.le]
        have hcomb : Real.sqrt 2 * Real.sqrt 120 = 4 * Real.sqrt 15 := by
          rw [← Real.sqrt_mul (by norm_num), h15, Real.sqrt_mul (by norm_num)]
          have h16 : Real.sqrt 16 = 4 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h16]
        calc 2 * Real.sqrt 2 * (Real.sqrt 120 * (H : ℝ) * Real.sqrt (C * εn))
            = 2 * (Real.sqrt 2 * Real.sqrt 120) * (H : ℝ) * Real.sqrt (C * εn) := by ring
          _ = 8 * Real.sqrt 15 * (H : ℝ) * Real.sqrt (C * εn) := by rw [hcomb]; ring
      have hb : 2 * Real.sqrt 2 * Real.sqrt (80 * ((H : ℝ) * C * εn) * S_err) ≤
          (1 / 2 : ℝ) * S_err + 320 * (H : ℝ) * C * εn := by
        have hsq : (2 * Real.sqrt 2 * Real.sqrt (80 * ((H : ℝ) * C * εn) * S_err)) ^ 2 =
            640 * ((H : ℝ) * C * εn) * S_err := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring
        have hamgm : 640 * ((H : ℝ) * C * εn) * S_err ≤ ((1 / 2 : ℝ) * S_err + 320 * (H : ℝ) * C * εn) ^ 2 := by
          nlinarith only [sq_nonneg ((1 / 2 : ℝ) * S_err - 320 * (H : ℝ) * C * εn)]
        have hnn1 : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (80 * ((H : ℝ) * C * εn) * S_err) := by positivity
        have hnn2 : 0 ≤ (1 / 2 : ℝ) * S_err + 320 * (H : ℝ) * C * εn := by positivity
        nlinarith only [hsq, hamgm, hnn1, hnn2]
      have hmul2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
      linarith only [hmul2, ha, hb]
    have h16sqrt15 : 16 * Real.sqrt 15 ≤ 62 := by
      have hsq : (16 * Real.sqrt 15) ^ 2 ≤ 62 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, Real.sqrt_nonneg 15]
    have hS_half : (1 / 2 : ℝ) * S_err ≤
        8 * Real.sqrt 15 * (H : ℝ) * Real.sqrt (C * εn) + 400 * (H : ℝ) * C * εn := by
      have h2D : 2 * (H : ℝ) * D_stop ≤ 80 * (H : ℝ) * C * εn := by
        have := mul_le_mul_of_nonneg_left hD_le' (by positivity : (0 : ℝ) ≤ 2 * (H : ℝ))
        linarith only [this]
      have hcs2 := mul_le_mul_of_nonneg_left hcs_pair (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
      linarith only [hhel_sum, hcs2, hprod_bound, h2D]
    have hcoeff_mul : 16 * Real.sqrt 15 * ((H : ℝ) * Real.sqrt (C * εn)) ≤
        62 * ((H : ℝ) * Real.sqrt (C * εn)) :=
      mul_le_mul_of_nonneg_right h16sqrt15 (by positivity)
    linarith only [hS_half, hcoeff_mul]
  -- Combine Step 3, hS_bound, and Step 2 (hPpi_hit)
  have hH_hit : (H : ℝ) * (∑ τ : Traj H S A, if τsa τ < H - 1 then trajProb s₀ Pstar πstar.toHist τ else 0) ≤
      180 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3) := by
    have hmul := mul_le_mul_of_nonneg_left hPpi_hit hH_pos.le
    have h32 : (H : ℝ) * (180 * Real.sqrt (H : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3)) =
        180 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3) := by
      rw [rpow_three_halves hH_pos.le]; ring
    linarith only [hmul, h32]
  linarith only [hstep3, hS_bound, hH_hit]

end

end FrontierRL.EpisodeTotal139

-- ============================================================================
-- Stage5b_Theorem3_Cor4.lean
-- ============================================================================

namespace FrontierRL.EpisodeTotal139

open Finset
open scoped BigOperators Classical

noncomputable section

-- Section 4.6: Proof of Theorem 3 (Sharp Upper Bound for Exact-Total-Reward Offline RL)
-- and Corollary 4 (Sharp Horizon Gap Characterization, Phase Transition, and Exponent alpha* = 5/4)

lemma log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  have h1 := log_two_gt_069
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith only [h1, h4]

lemma log_four_KM_div_δ_gt_one {K_M : ℕ} (hKM : 1 ≤ K_M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 < Real.log (4 * (K_M : ℝ) / δ) := by
  have hKM1 : (1 : ℝ) ≤ K_M := by exact_mod_cast hKM
  have hge4 : (4 : ℝ) ≤ 4 * (K_M : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith only [hKM1, hδ1]
  exact lt_of_lt_of_le log_four_gt_one (Real.log_le_log (by norm_num) hge4)

lemma min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt (a * b) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h]
    calc a = Real.sqrt (a * a) := (Real.sqrt_mul_self ha).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h ha)
  · push_neg at h
    rw [min_eq_right h.le]
    calc b = Real.sqrt (b * b) := (Real.sqrt_mul_self hb).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h.le hb)

lemma min_add_le_add_min {H a b : ℝ} (ha : 0 ≤ a) :
    min H (a + b) ≤ a + min H b := by
  by_cases hb : H ≤ b
  · rw [min_eq_left hb]
    exact le_trans (min_le_left H (a + b)) (by linarith only [ha])
  · push_neg at hb
    rw [min_eq_right hb.le]
    exact min_le_right H (a + b)

-- Theorem 3: Sharp Upper Bound for Exact-Total-Reward Offline RL (Main + Consequences 1, 2, 3)
theorem theorem3_sharp_upper_bound {H : ℕ} (hH : 1 ≤ H) {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    {K_M : ℕ} (hKM : 1 ≤ K_M) (s₀ : S)
    (M : Fin K_M → LayeredModel H S A) (i_star : Fin K_M)
    (μ πstar : MarkovPolicy H S A) {C : ℝ}
    (hcov : HasCoverage s₀ (M i_star).trans μ πstar C)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Mstar := M i_star
    let β : ℝ := Real.log (4 * (K_M : ℝ) / δ)
    let εn : ℝ := β / (n : ℝ)
    let L : ℝ := Real.logb 2 (1 / min εn (1 / 2)) + 3
    let alg := pessimisticMLE hn s₀ M β
    -- Main sharp two-regime bound (constants 63 and 350)
    ((∑ D : Dataset H S A n,
      if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
          min (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
      then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) ∧
    -- Consequence (1): Uniform H^(5/4) * sqrt(1/n) form for ALL n ≥ 1 (constants 63 and 19)
    ((∑ D : Dataset H S A n,
      if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
          (63 * (H : ℝ) + 19 * (H : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt L) * Real.sqrt (C * εn)
      then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) ∧
    -- Consequence (2): Large-sample linear-H regime n ≥ H * C * log(4|M|/δ)
    ((H : ℝ) * C * β ≤ (n : ℝ) →
      (∑ D : Dataset H S A n,
        if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
            (63 + 350 * L) * (H : ℝ) * Real.sqrt (C * εn)
        then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) ∧
    -- Consequence (3): Known-transition fast 1/n rate (constant 10)
    ((∀ j : Fin K_M, (M j).trans = Mstar.trans) →
      (∑ D : Dataset H S A n,
        if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
            min (H : ℝ) (10 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
        then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) := by
  intro Mstar β εn L alg
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH_pos : (0 : ℝ) < H := by linarith only [hH1]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith only [hn1]
  have hC1 : 1 ≤ C := hcov.one_le hH
  have hC_pos : 0 < C := by linarith only [hC1]
  have hβ_gt1 : 1 < β := log_four_KM_div_δ_gt_one hKM hδ0 hδ1
  have hε_pos : 0 < εn := div_pos (by linarith only [hβ_gt1]) hn_pos
  have hmin_pos : 0 < min εn (1 / 2) := lt_min hε_pos (by norm_num)
  have hmin_le_half : min εn (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hlogb_ge1 : 1 ≤ Real.logb 2 (1 / min εn (1 / 2)) := by
    have hge2 : (2 : ℝ) ≤ 1 / min εn (1 / 2) := by
      rw [le_div_iff₀ hmin_pos]; linarith only [hmin_le_half]
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hge2
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h1
    exact h1
  have hL_ge4 : 4 ≤ L := by dsimp only [L]; linarith only [hlogb_ge1]
  have hL_pos : 0 < L := by linarith only [hL_ge4]
  have hH32_ge_H : (H : ℝ) ≤ (H : ℝ) ^ (3 / 2 : ℝ) := by
    rw [rpow_three_halves hH_pos.le]
    have hsq1 : 1 ≤ Real.sqrt (H : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hH_pos.le]; norm_num; exact hH
    nlinarith only [hH_pos, hsq1]
  have hsubopt_le_H : ∀ π : MarkovPolicy H S A, J s₀ Mstar πstar.toHist - J s₀ Mstar π.toHist ≤ (H : ℝ) := by
    intro π
    have h1 := J_le_H s₀ Mstar πstar.toHist
    have h2 := J_nonneg s₀ Mstar π.toHist
    linarith only [h1, h2]
  -- Helper: Consequence (1) follows deterministically from the main bound!
  have hmain_to_c1 : ∀ x : ℝ,
      x ≤ min (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L) →
      x ≤ (63 * (H : ℝ) + 19 * (H : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt L) * Real.sqrt (C * εn) := by
    intro x hx
    have ha_nn : 0 ≤ 63 * (H : ℝ) * Real.sqrt (C * εn) := by positivity
    have hb_nn : 0 ≤ 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L := by positivity
    have h1 : min (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L) ≤
        63 * (H : ℝ) * Real.sqrt (C * εn) + min (H : ℝ) (350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L) :=
      min_add_le_add_min ha_nn
    have h2 : min (H : ℝ) (350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L) ≤
        Real.sqrt ((H : ℝ) * (350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)) :=
      min_le_sqrt_mul hH_pos.le hb_nn
    have h3 : Real.sqrt ((H : ℝ) * (350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)) ≤
        19 * (H : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt L * Real.sqrt (C * εn) := by
      have hsq_eq : (19 * (H : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt L * Real.sqrt (C * εn)) ^ 2 =
          361 * ((H : ℝ) * (H : ℝ) ^ (3 / 2 : ℝ)) * L * (C * εn) := by
        have hH54 : ((H : ℝ) ^ (5 / 4 : ℝ)) ^ 2 = (H : ℝ) * (H : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ((H : ℝ) ^ (5 / 4 : ℝ)) 2, ← Real.rpow_mul hH_pos.le]
          have h52 : (5 / 4 : ℝ) * (2 : ℕ) = 1 + 3 / 2 := by norm_num
          rw [h52, Real.rpow_add hH_pos, Real.rpow_one]
        rw [mul_pow, mul_pow, mul_pow, hH54, Real.sq_sqrt hL_pos.le, Real.sq_sqrt (by positivity)]
        ring
      have hlhs_sq : Real.sqrt ((H : ℝ) * (350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)) ^ 2 =
          350 * ((H : ℝ) * (H : ℝ) ^ (3 / 2 : ℝ)) * L * (C * εn) := by
        rw [Real.sq_sqrt (by positivity)]; ring
      have hsq_le : Real.sqrt ((H : ℝ) * (350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)) ^ 2 ≤
          (19 * (H : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt L * Real.sqrt (C * εn)) ^ 2 := by
        rw [hlhs_sq, hsq_eq]
        have hfac : 0 ≤ ((H : ℝ) * (H : ℝ) ^ (3 / 2 : ℝ)) * L * (C * εn) := by positivity
        nlinarith only [hfac]
      have hnn1 := Real.sqrt_nonneg ((H : ℝ) * (350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L))
      have hnn2 : 0 ≤ 19 * (H : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt L * Real.sqrt (C * εn) := by positivity
      nlinarith only [hsq_le, hnn1, hnn2]
    linarith only [hx, h1, h2, h3]
  -- Helper: Consequence (2) follows deterministically from the main bound when H * C * β ≤ n!
  have hmain_to_c2 : (H : ℝ) * C * β ≤ (n : ℝ) → ∀ x : ℝ,
      x ≤ min (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L) →
      x ≤ (63 + 350 * L) * (H : ℝ) * Real.sqrt (C * εn) := by
    intro hlarge x hx
    have hHCε : (H : ℝ) * C * εn ≤ 1 := by
      dsimp only [εn]; rw [mul_div_assoc', div_le_one hn_pos]; exact hlarge
    have hsqrt_le1 : Real.sqrt ((H : ℝ) * C * εn) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hHCε
    have hterm : (H : ℝ) ^ (3 / 2 : ℝ) * C * εn ≤ (H : ℝ) * Real.sqrt (C * εn) := by
      have hrew : (H : ℝ) ^ (3 / 2 : ℝ) * C * εn =
          (H : ℝ) * Real.sqrt ((H : ℝ) * C * εn) * Real.sqrt (C * εn) := by
        rw [rpow_three_halves hH_pos.le, mul_assoc (H : ℝ) C εn, Real.sqrt_mul hH_pos.le]
        have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ C * εn)
        calc (H : ℝ) * Real.sqrt (H : ℝ) * C * εn
            = (H : ℝ) * Real.sqrt (H : ℝ) * (C * εn) := by ring
          _ = (H : ℝ) * Real.sqrt (H : ℝ) * (Real.sqrt (C * εn) * Real.sqrt (C * εn)) := by rw [hsq]
          _ = (H : ℝ) * (Real.sqrt (H : ℝ) * Real.sqrt (C * εn)) * Real.sqrt (C * εn) := by ring
      rw [hrew]
      have h1 : (H : ℝ) * Real.sqrt ((H : ℝ) * C * εn) ≤ (H : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hsqrt_le1 hH_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (C * εn))
      linarith only [h2]
    have hmin_r := min_le_right (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
    have hmulL : 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L ≤ 350 * L * (H : ℝ) * Real.sqrt (C * εn) := by
      have := mul_le_mul_of_nonneg_right hterm (by positivity : 0 ≤ 350 * L)
      linarith only [this]
    linarith only [hx, hmin_r, hmulL]
  -- Prove main bound and Consequence (3) by splitting on εn < 1 / 20 vs 1 / 20 ≤ εn
  have hmain : (∑ D : Dataset H S A n,
      if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
          min (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
      then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ := by
    by_cases hε_small : εn < 1 / 20
    · have hconc := lemma4_2_mle_concentration hKM s₀ M i_star μ hn hδ0 hδ1
      refine le_trans hconc (Finset.sum_le_sum (fun D _ => ?_))
      by_cases hgood : i_star ∈ obsConfidenceSet M β (observeDataset Mstar.rew D) ∧
          (∀ j ∈ obsConfidenceSet M β (observeDataset Mstar.rew D),
            (∑ τ : Traj H S A, if totalReward (M j).rew τ ≠ totalReward Mstar.rew τ
              then trajProb s₀ Mstar.trans μ.toHist τ else 0) ≤ εn) ∧
          (∀ j ∈ obsConfidenceSet M β (observeDataset Mstar.rew D),
            (∑ τ : Traj H S A, trajProb s₀ Mstar.trans μ.toHist τ *
              min 1 (trajHellingerSum (M j).trans Mstar.trans τ)) ≤ 5 * εn)
      · rw [if_pos hgood]
        rcases hgood with ⟨hi_conf, hrew_all, hW_all⟩
        have hbound : J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
            min (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L) := by
          apply le_min (hsubopt_le_H _)
          have hne : (obsConfidenceSet M β (observeDataset Mstar.rew D)).Nonempty := ⟨i_star, hi_conf⟩
          -- Pessimism: J_{M*}(π̂) ≥ min_{j ∈ M_hat} J_{M_j}(π̂) ≥ min_{j ∈ M_hat} J_{M_j}(π*) - 1/n
          have hpess1 : pessimisticVal s₀ M β (observeDataset Mstar.rew D) (alg (observeDataset Mstar.rew D)) ≤
              J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist := by
            unfold pessimisticVal; rw [dif_pos hne]
            exact Finset.inf'_le (fun j => J s₀ (M j) (alg (observeDataset Mstar.rew D)).toHist) hi_conf
          have hpess2 := pessimisticMLE_spec hn s₀ M β (observeDataset Mstar.rew D) πstar
          obtain ⟨j0, hj0_mem, hj0_eq⟩ := Finset.exists_mem_eq_inf' hne (fun j => J s₀ (M j) πstar.toHist)
          have hpess_val : pessimisticVal s₀ M β (observeDataset Mstar.rew D) πstar = J s₀ (M j0) πstar.toHist := by
            unfold pessimisticVal; rw [dif_pos hne]; exact hj0_eq
          have hsub_le : J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
              (J s₀ Mstar πstar.toHist - J s₀ (M j0) πstar.toHist) + 1 / (n : ℝ) := by
            dsimp only [alg]; linarith only [hpess1, hpess2, hpess_val]
          -- Decompose J_{M*}(π*) - J_{M_{j0}}(π*) = reward error + transition error
          let Mmid : LayeredModel H S A := { trans := Mstar.trans, rew := (M j0).rew }
          have hrew_err : |J s₀ Mstar πstar.toHist - J s₀ Mmid πstar.toHist| ≤
              9 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3) :=
            lemma4_3_exact_reward_transfer hH s₀ Mstar.trans Mstar.rew (M j0).rew μ πstar
              hcov hε_pos (by linarith only [hε_small]) (hrew_all j0 hj0_mem)
          have htr_err : |J s₀ Mmid πstar.toHist - J s₀ (M j0) πstar.toHist| ≤
              62 * (H : ℝ) * Real.sqrt (C * εn) + 800 * (H : ℝ) * C * εn +
                180 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3) :=
            lemma4_5_transition_error hH s₀ Mstar.trans (M j0).trans (M j0).rew μ πstar
              hcov hε_pos hε_small (hW_all j0 hj0_mem)
          have hL_eq : L = Real.logb 2 (1 / εn) + 3 := by
            dsimp only [L]; rw [min_eq_left (by linarith only [hε_small])]
          have hL_gt7 : 7 < L := by
            rw [hL_eq]
            have h16 : (16 : ℝ) < 1 / εn := by rw [lt_div_iff₀ hε_pos]; linarith only [hε_small]
            have hlog4 : (4 : ℝ) < Real.logb 2 (1 / εn) := by
              have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 16) h16
              have h16_eq : Real.logb 2 16 = 4 := by
                rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
                    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
              linarith only [h1, h16_eq]
            linarith only [hlog4]
          have h1n_le : 1 / (n : ℝ) ≤ (H : ℝ) * Real.sqrt (C * εn) := by
            have h1n_lt_ε : 1 / (n : ℝ) < εn := by
              dsimp only [εn]; rw [div_lt_div_iff_of_pos_right hn_pos]; exact hβ_gt1
            have hsq : (1 / (n : ℝ)) ^ 2 ≤ ((H : ℝ) * Real.sqrt (C * εn)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              have h1 : (1 / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by
                have hle1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact hn1
                have hnn : 0 ≤ 1 / (n : ℝ) := by positivity
                nlinarith only [hle1, hnn]
              have h2 : εn ≤ (H : ℝ) ^ 2 * (C * εn) := by
                have hHC : 1 ≤ (H : ℝ) ^ 2 * C := by nlinarith only [hH1, hC1]
                nlinarith only [hHC, hε_pos]
              linarith only [h1, h1n_lt_ε, h2]
            have hnn1 : 0 ≤ 1 / (n : ℝ) := by positivity
            have hnn2 : 0 ≤ (H : ℝ) * Real.sqrt (C * εn) := by positivity
            nlinarith only [hsq, hnn1, hnn2]
          have h800_le : 800 * (H : ℝ) * C * εn ≤ 115 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L := by
            have h1 : 800 * (H : ℝ) ≤ 115 * (H : ℝ) ^ (3 / 2 : ℝ) * L := by
              nlinarith only [hH32_ge_H, hL_gt7, hH_pos]
            have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C * εn)
            linarith only [hmul]
          have hdiff1 : J s₀ Mstar πstar.toHist - J s₀ Mmid πstar.toHist ≤
              |J s₀ Mstar πstar.toHist - J s₀ Mmid πstar.toHist| := le_abs_self _
          have hdiff2 : J s₀ Mmid πstar.toHist - J s₀ (M j0) πstar.toHist ≤
              |J s₀ Mmid πstar.toHist - J s₀ (M j0) πstar.toHist| := le_abs_self _
          have h304 : (9 + 180 + 115 : ℝ) * ((H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L) ≤
              350 * ((H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L) := by
            have hpos_term : 0 ≤ (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L := by positivity
            nlinarith only [hpos_term]
          rw [← hL_eq] at hrew_err htr_err
          linarith only [hsub_le, hdiff1, hdiff2, hrew_err, htr_err, h1n_le, h800_le, h304]
        rw [if_pos hbound]
      · rw [if_neg hgood]
        split_ifs
        · exact datasetProb_nonneg _ _ _ _
        · exact le_refl 0
    · push_neg at hε_small
      -- Trivial case εn ≥ 1/20: 63 * H * √(C εn) ≥ H so min = H ≥ J(π*) - J(π̂) always!
      have hgeH : (H : ℝ) ≤ 63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L := by
        have h1 : 1 ≤ 63 * Real.sqrt (C * εn) := by
          have hsq : (1 : ℝ) ^ 2 ≤ (63 * Real.sqrt (C * εn)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have hCε : (1 / 20 : ℝ) ≤ C * εn := by nlinarith only [hC1, hε_small]
            nlinarith only [hCε]
          nlinarith only [hsq, Real.sqrt_nonneg (C * εn)]
        have h2 : (H : ℝ) ≤ 63 * (H : ℝ) * Real.sqrt (C * εn) := by nlinarith only [h1, hH_pos]
        have h3 : 0 ≤ 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L := by positivity
        linarith only [h2, h3]
      have hall : ∀ D : Dataset H S A n,
          J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
            min (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L) :=
        fun D => le_min (hsubopt_le_H _) (le_trans (hsubopt_le_H _) hgeH)
      have h1 : (∑ D : Dataset H S A n,
          if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
              min (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
          then datasetProb s₀ Mstar.trans μ D else 0) = 1 := by
        rw [← sum_datasetProb_eq_one s₀ Mstar.trans μ n]
        apply Finset.sum_congr rfl; intro D _; rw [if_pos (hall D)]
      linarith only [h1, hδ0]
  -- Consequence (1)
  have hc1 : (∑ D : Dataset H S A n,
      if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
          (63 * (H : ℝ) + 19 * (H : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt L) * Real.sqrt (C * εn)
      then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ := by
    refine le_trans hmain (Finset.sum_le_sum (fun D _ => ?_))
    by_cases h : J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
        min (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
    · rw [if_pos h, if_pos (hmain_to_c1 _ h)]
    · rw [if_neg h]; split_ifs; exact datasetProb_nonneg _ _ _ _; exact le_refl 0
  -- Consequence (2)
  have hc2 : (H : ℝ) * C * β ≤ (n : ℝ) →
      (∑ D : Dataset H S A n,
        if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
            (63 + 350 * L) * (H : ℝ) * Real.sqrt (C * εn)
        then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ := by
    intro hlarge
    refine le_trans hmain (Finset.sum_le_sum (fun D _ => ?_))
    by_cases h : J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
        min (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
    · rw [if_pos h, if_pos (hmain_to_c2 hlarge _ h)]
    · rw [if_neg h]; split_ifs; exact datasetProb_nonneg _ _ _ _; exact le_refl 0
  -- Consequence (3): Known-transition fast 1/n rate
  have hc3 : (∀ j : Fin K_M, (M j).trans = Mstar.trans) →
      (∑ D : Dataset H S A n,
        if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
            min (H : ℝ) (10 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
        then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ := by
    intro hknown
    by_cases hε_small : εn < 1 / 20
    · have hconc := lemma4_2_mle_concentration hKM s₀ M i_star μ hn hδ0 hδ1
      refine le_trans hconc (Finset.sum_le_sum (fun D _ => ?_))
      by_cases hgood : i_star ∈ obsConfidenceSet M β (observeDataset Mstar.rew D) ∧
          (∀ j ∈ obsConfidenceSet M β (observeDataset Mstar.rew D),
            (∑ τ : Traj H S A, if totalReward (M j).rew τ ≠ totalReward Mstar.rew τ
              then trajProb s₀ Mstar.trans μ.toHist τ else 0) ≤ εn) ∧
          (∀ j ∈ obsConfidenceSet M β (observeDataset Mstar.rew D),
            (∑ τ : Traj H S A, trajProb s₀ Mstar.trans μ.toHist τ *
              min 1 (trajHellingerSum (M j).trans Mstar.trans τ)) ≤ 5 * εn)
      · rw [if_pos hgood]
        rcases hgood with ⟨hi_conf, hrew_all, _⟩
        have hbound : J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
            min (H : ℝ) (10 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L) := by
          apply le_min (hsubopt_le_H _)
          have hne : (obsConfidenceSet M β (observeDataset Mstar.rew D)).Nonempty := ⟨i_star, hi_conf⟩
          have hpess1 : pessimisticVal s₀ M β (observeDataset Mstar.rew D) (alg (observeDataset Mstar.rew D)) ≤
              J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist := by
            unfold pessimisticVal; rw [dif_pos hne]
            exact Finset.inf'_le (fun j => J s₀ (M j) (alg (observeDataset Mstar.rew D)).toHist) hi_conf
          have hpess2 := pessimisticMLE_spec hn s₀ M β (observeDataset Mstar.rew D) πstar
          obtain ⟨j0, hj0_mem, hj0_eq⟩ := Finset.exists_mem_eq_inf' hne (fun j => J s₀ (M j) πstar.toHist)
          have hpess_val : pessimisticVal s₀ M β (observeDataset Mstar.rew D) πstar = J s₀ (M j0) πstar.toHist := by
            unfold pessimisticVal; rw [dif_pos hne]; exact hj0_eq
          have hsub_le : J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
              (J s₀ Mstar πstar.toHist - J s₀ (M j0) πstar.toHist) + 1 / (n : ℝ) := by
            dsimp only [alg]; linarith only [hpess1, hpess2, hpess_val]
          have hMj0_eq : M j0 = { trans := Mstar.trans, rew := (M j0).rew } := by
            cases hMj : M j0 with
            | mk tr rw' =>
              have htr : tr = Mstar.trans := by have := hknown j0; rw [hMj] at this; exact this
              subst htr; rfl
          have hrew_err : |J s₀ Mstar πstar.toHist - J s₀ (M j0) πstar.toHist| ≤
              9 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3) := by
            rw [hMj0_eq]
            exact lemma4_3_exact_reward_transfer hH s₀ Mstar.trans Mstar.rew (M j0).rew μ πstar
              hcov hε_pos (by linarith only [hε_small]) (hrew_all j0 hj0_mem)
          have hL_eq : L = Real.logb 2 (1 / εn) + 3 := by
            dsimp only [L]; rw [min_eq_left (by linarith only [hε_small])]
          rw [← hL_eq] at hrew_err
          have h1n_le : 1 / (n : ℝ) ≤ (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L := by
            have h1 : 1 / (n : ℝ) ≤ εn := by
              dsimp only [εn]; rw [div_le_div_iff_of_pos_right hn_pos]; linarith only [hβ_gt1]
            have h2 : 1 ≤ (H : ℝ) ^ (3 / 2 : ℝ) * C * L := by
              have hHC : 1 ≤ (H : ℝ) ^ (3 / 2 : ℝ) * C := by nlinarith only [hH1, hH32_ge_H, hC1]
              nlinarith only [hHC, hL_ge4]
            nlinarith only [h1, h2, hε_pos]
          have hdiff := le_abs_self (J s₀ Mstar πstar.toHist - J s₀ (M j0) πstar.toHist)
          linarith only [hsub_le, hdiff, hrew_err, h1n_le]
        rw [if_pos hbound]
      · rw [if_neg hgood]; split_ifs; exact datasetProb_nonneg _ _ _ _; exact le_refl 0
    · push_neg at hε_small
      have hgeH : (H : ℝ) ≤ 10 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L := by
        have h1 : (1 : ℝ) ≤ 10 * C * εn * L := by
          have hCε : (1 / 20 : ℝ) ≤ C * εn := by nlinarith only [hC1, hε_small]
          nlinarith only [hCε, hL_ge4]
        nlinarith only [h1, hH32_ge_H, hH_pos]
      have h1 : (∑ D : Dataset H S A n,
          if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
              min (H : ℝ) (10 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
          then datasetProb s₀ Mstar.trans μ D else 0) = 1 := by
        rw [← sum_datasetProb_eq_one s₀ Mstar.trans μ n]
        apply Finset.sum_congr rfl; intro D _
        rw [if_pos (le_min (hsubopt_le_H _) (le_trans (hsubopt_le_H _) hgeH))]
      linarith only [h1, hδ0]
  exact ⟨hmain, hc1, hc2, hc3⟩

-- Corollary 4: Complete Sharp Horizon Gap Characterization, Phase Transition,
-- and Sharp Uniform sqrt(1/n) Exponent alpha* = 5/4
theorem corollary4_sharp_horizon_gap :
    -- (1) Sharp Upper Bound (Two-Regime + Uniform H^(5/4) + Phase Transition n ≥ H C log(4|M|/δ) + Known-Transition Fast 1/n)
    (∀ {H : ℕ} (hH : 1 ≤ H) {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
       {K_M : ℕ} (hKM : 1 ≤ K_M) (s₀ : S) (M : Fin K_M → LayeredModel H S A) (i_star : Fin K_M)
       (μ πstar : MarkovPolicy H S A) {C : ℝ} (hcov : HasCoverage s₀ (M i_star).trans μ πstar C)
       {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1),
       let Mstar := M i_star
       let β : ℝ := Real.log (4 * (K_M : ℝ) / δ)
       let εn : ℝ := β / (n : ℝ)
       let L : ℝ := Real.logb 2 (1 / min εn (1 / 2)) + 3
       let alg := pessimisticMLE hn s₀ M β
       ((∑ D : Dataset H S A n,
         if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
             min (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
         then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) ∧
       ((∑ D : Dataset H S A n,
         if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
             (63 * (H : ℝ) + 19 * (H : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt L) * Real.sqrt (C * εn)
         then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) ∧
       ((H : ℝ) * C * β ≤ (n : ℝ) →
         (∑ D : Dataset H S A n,
           if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
               (63 + 350 * L) * (H : ℝ) * Real.sqrt (C * εn)
           then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) ∧
       ((∀ j : Fin K_M, (M j).trans = Mstar.trans) →
         (∑ D : Dataset H S A n,
           if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
               min (H : ℝ) (10 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
           then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ)) ∧
    -- (2) Matching Minimax Lower Bound (c0 = 10^-6, full |M| = 2^m scaling, known transitions)
    (∀ (K : ℕ), 4 ≤ K → ∀ (C0 : ℝ), 5 ≤ C0 → ∀ (m : ℕ), 1 ≤ m →
       ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 8 → ∀ (n : ℕ), 1 ≤ n →
       let H' : ℕ := bridgeH K + 1
       ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (s₀ : S)
         (P : TransKernel H' S (Fin 3)) (M : Fin (2 ^ m) → LayeredModel H' S (Fin 3))
         (μ : MarkovPolicy H' S (Fin 3)) (πstar : Fin (2 ^ m) → MarkovPolicy H' S (Fin 3)),
         Function.Injective M ∧ (∀ i, (M i).trans = P) ∧
         (∀ i, IsOptimalMarkov s₀ (M i) (πstar i)) ∧ (∀ i, HasCoverage s₀ P μ (πstar i) C0) ∧
         (∀ alg : ObsDataset H' S (Fin 3) n → PMF (HistPolicy H' S (Fin 3)),
           ∃ i : Fin (2 ^ m),
             learnerEventProb s₀ (M i) μ n alg
               (fun π => J s₀ (M i) (πstar i).toHist - J s₀ (M i) π ≥
                 (1 / 1000000 : ℝ) * min (H' : ℝ)
                   ((H' : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log ((2 ^ m : ℝ) / δ) / (n : ℝ))) > δ)) ∧
    -- (3) Sharp Uniform sqrt(1/n) Exponent alpha* = 5/4: every alpha < 5/4 is refuted even for |M| = 2, C = 5, δ = 1/8
    (∀ (α : ℝ), α < 5 / 4 → ∀ (A : ℝ), 0 < A → ∀ (β : ℝ), 0 ≤ β →
       ∃ (K : ℕ) (hK : 6 ≤ K),
         let hK4 : 4 ≤ K := by omega
         let H : ℝ := (bridgeH K : ℝ)
         let n : ℕ := Nat.floor ((Real.log 2 / 4) * (K : ℝ))
         1 ≤ n ∧
         A * H ^ α * Real.sqrt (5 * Real.log (2 / (1 / 8 : ℝ)) / (n : ℝ)) *
             (Real.log (2 + H * 5 * (n : ℝ) / (1 / 8 : ℝ))) ^ β < H / 6 ∧
         (∀ alg : ObsDataset (bridgeH K) (BridgeState K) (Fin 3) n →
             PMF (HistPolicy (bridgeH K) (BridgeState K) (Fin 3)),
           max
             (learnerEventProb .init (bridgeModel1 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
               (fun π => J .init (bridgeModel1 K hK4 1 le_rfl) (bridgePi1 K).toHist -
                 J .init (bridgeModel1 K hK4 1 le_rfl) π ≥ H / 6))
             (learnerEventProb .init (bridgeModel2 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
               (fun π => J .init (bridgeModel2 K hK4 1 le_rfl) (bridgePi2 K).toHist -
                 J .init (bridgeModel2 K hK4 1 le_rfl) π ≥ H / 6)) > 1 / 8)) ∧
    -- (4) Direct Step-Labeled (n = 1, 0 error) vs Exact-Total (n = floor(log 2 / 4 * K), error ≥ H/6) Separation
    (∀ (K : ℕ) (hK : 6 ≤ K),
       let hK4 : 4 ≤ K := by omega
       let P := bridgeTrans K hK4 1 le_rfl
       let M1 := bridgeModel1 K hK4 1 le_rfl
       let M2 := bridgeModel2 K hK4 1 le_rfl
       let μ := bridgeMu K 1 le_rfl
       let n : ℕ := Nat.floor ((Real.log 2 / 4) * (K : ℝ))
       1 ≤ n ∧
       HasCoverage .init P μ (bridgePi1 K) 5 ∧
       HasCoverage .init P μ (bridgePi2 K) 5 ∧
       (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
         if J .init M1 (bridgePi1 K).toHist -
             J .init M1 (stepLabeledLearner K hK4 (τ, fun h => M1.rew.r h (τ h).1 (τ h).2)).toHist = 0
         then trajProb .init P μ.toHist τ else 0) = 1 ∧
       (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
         if J .init M2 (bridgePi2 K).toHist -
             J .init M2 (stepLabeledLearner K hK4 (τ, fun h => M2.rew.r h (τ h).1 (τ h).2)).toHist = 0
         then trajProb .init P μ.toHist τ else 0) = 1 ∧
       (∀ alg : ObsDataset (bridgeH K) (BridgeState K) (Fin 3) n →
           PMF (HistPolicy (bridgeH K) (BridgeState K) (Fin 3)),
         max
           (learnerEventProb .init M1 μ n alg
             (fun π => J .init M1 (bridgePi1 K).toHist - J .init M1 π ≥ (bridgeH K : ℝ) / 6))
           (learnerEventProb .init M2 μ n alg
             (fun π => J .init M2 (bridgePi2 K).toHist - J .init M2 π ≥ (bridgeH K : ℝ) / 6)) > 1 / 8)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H hH S A _ _ _ _ _ K_M hKM s₀ M i_star μ πstar C hcov n hn δ hδ0 hδ1
    exact theorem3_sharp_upper_bound hH hKM s₀ M i_star μ πstar hcov hn hδ0 hδ1
  · exact theorem2_minimax_lower_bound
  · exact theorem1_refutes_alpha_lt_five_quarters
  · intro K hK
    have hK4 : 4 ≤ K := by omega
    have hsp := theorem1_special_case K hK
    have hst := theorem1_step_labeled_n1 K hK4 1 le_rfl
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hst.1, hst.2, hsp.2.2.2⟩

end

end FrontierRL.EpisodeTotal139

-- ============================================================================
-- Stage6_Certificate.lean
-- ============================================================================

-- Stage 6: Public Certificate Interface for FRL-139
-- Packages the complete theorem suite (Lemmas 2.1-2.5, Theorems 1-3, Lemmas 4.1-4.5, Corollary 4)
-- under FrontierRL.EpisodeTotal139.Certificate with exact, unweakened Prop targets.



namespace FrontierRL.EpisodeTotal139.Certificate

open FrontierRL.EpisodeTotal139
open Finset
open scoped Classical

noncomputable section

-- Target 1: Bridge Exact 2-Periodic Stationarity (Lemma 2.1) and Disagreement Bound (Lemma 2.2)
def bridgeStationarityAndDisagreementTarget : Prop :=
  (∀ {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) {Cscale : ℝ} (hC : 1 ≤ Cscale)
     (h : Fin (bridgeH K)) (s : BridgeState K),
     occState .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist h s =
       bridgeMuTargetOcc K lam Cscale (h.val + 1) s) ∧
  (∀ {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) {Cscale : ℝ} (hC : 1 ≤ Cscale),
     (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
       if totalReward (bridgeRew1 K lam hlam) τ ≠ totalReward (bridgeRew2 K lam hlam) τ
       then trajProb .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC).toHist τ else 0) ≤
     2 / ((K : ℝ) * lam * Cscale))

theorem checkedBridgeStationarityAndDisagreement :
    bridgeStationarityAndDisagreementTarget := by
  refine ⟨?_, ?_⟩
  · intro K hK lam hlam Cscale hC h s
    exact lemma2_1_mu_stationarity hK hlam hC h s
  · intro K hK lam hlam Cscale hC
    exact lemma2_2_disagreement_prob hK hlam hC

-- Target 2: Bridge Exact Optimality (Lemma 2.3), Concentrability <= (32/7) C_scale < 5 C_scale (Lemma 2.4),
-- and Minimax Separation >= H / (6 lam) (Lemma 2.5)
def bridgeOptimalityAndCoverageTarget : Prop :=
  (∀ {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam),
     IsOptimalMarkov .init (bridgeModel1 K hK lam hlam) (bridgePi1 K) ∧
     IsOptimalMarkov .init (bridgeModel2 K hK lam hlam) (bridgePi2 K) ∧
     min (J .init (bridgeModel1 K hK lam hlam) (bridgePi1 K).toHist)
         (J .init (bridgeModel2 K hK lam hlam) (bridgePi2 K).toHist) ≥
       ((bridgeT K : ℝ) - 1) * (1 + (1 - bridgeRtop K lam) * ((1 - Real.exp (-1)) / lam))) ∧
  (∀ {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam) {Cscale : ℝ} (hC : 1 ≤ Cscale),
     HasCoverage .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC) (bridgePi1 K)
       ((32 / 7 : ℝ) * Cscale) ∧
     HasCoverage .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC) (bridgePi2 K)
       ((32 / 7 : ℝ) * Cscale) ∧
     HasCoverage .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC) (bridgePi1 K)
       (5 * Cscale) ∧
     HasCoverage .init (bridgeTrans K hK lam hlam) (bridgeMu K Cscale hC) (bridgePi2 K)
       (5 * Cscale)) ∧
  (∀ {K : ℕ} (hK : 4 ≤ K) {lam : ℝ} (hlam : 1 ≤ lam)
     (π : HistPolicy (bridgeH K) (BridgeState K) (Fin 3)),
     (J .init (bridgeModel1 K hK lam hlam) (bridgePi1 K).toHist -
        J .init (bridgeModel1 K hK lam hlam) π) +
     (J .init (bridgeModel2 K hK lam hlam) (bridgePi2 K).toHist -
        J .init (bridgeModel2 K hK lam hlam) π) ≥
       2 * ((bridgeH K : ℝ) / (6 * lam)))

theorem checkedBridgeOptimalityAndCoverage :
    bridgeOptimalityAndCoverageTarget := by
  refine ⟨?_, ?_, ?_⟩
  · intro K hK lam hlam
    exact ⟨lemma2_3_opt_pi1 hK hlam, lemma2_3_opt_pi2 hK hlam, lemma2_3_val_lower hK hlam⟩
  · intro K hK lam hlam Cscale hC
    have h5 := lemma2_4_cov_five hK hlam hC
    exact ⟨lemma2_4_cov_pi1 hK hlam hC, lemma2_4_cov_pi2 hK hlam hC, h5.1, h5.2⟩
  · intro K hK lam hlam π
    exact lemma2_5_minimax_sep hK hlam π

-- Target 3: Theorem 1 — Complete Disproof of O~(H sqrt(C log(|M|/delta) / n)) and
-- Every Uniform Exponent alpha < 5/4, Plus n = 1 Zero-Error Step-Labeled Separation
def theorem1DisproofTarget : Prop :=
  (∀ (K : ℕ) (hK : 4 ≤ K) (C0 : ℝ) (hC0 : 5 ≤ C0)
     (δ : ℝ), 0 < δ → δ < 1 / 4 → ∀ (n : ℕ), 1 ≤ n →
     let Cscale : ℝ := C0 / 5
     let hC : 1 ≤ Cscale := by dsimp [Cscale]; linarith
     let lam : ℝ := max 1 (4 * (n : ℝ) / ((K : ℝ) * Cscale * Real.log (1 / (4 * δ))))
     let hlam : 1 ≤ lam := le_max_left _ _
     let M1 := bridgeModel1 K hK lam hlam
     let M2 := bridgeModel2 K hK lam hlam
     let μ := bridgeMu K Cscale hC
     let π1 := bridgePi1 K
     let π2 := bridgePi2 K
     M1.trans = M2.trans ∧ M1 ≠ M2 ∧
     IsOptimalMarkov .init M1 π1 ∧ IsOptimalMarkov .init M2 π2 ∧
     HasCoverage .init M1.trans μ π1 C0 ∧ HasCoverage .init M2.trans μ π2 C0 ∧
     ∀ alg : ObsDataset (bridgeH K) (BridgeState K) (Fin 3) n →
         PMF (HistPolicy (bridgeH K) (BridgeState K) (Fin 3)),
       let err := (1 / 6 : ℝ) * min (bridgeH K : ℝ)
         ((bridgeH K : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log (1 / (4 * δ)) / (60 * (n : ℝ)))
       max
         (learnerEventProb .init M1 μ n alg (fun π => J .init M1 π1.toHist - J .init M1 π ≥ err))
         (learnerEventProb .init M2 μ n alg (fun π => J .init M2 π2.toHist - J .init M2 π ≥ err)) > δ) ∧
  (∀ (K : ℕ) (hK : 4 ≤ K) (lam : ℝ) (hlam : 1 ≤ lam),
     let P := bridgeTrans K hK lam hlam
     let M1 := bridgeModel1 K hK lam hlam
     let M2 := bridgeModel2 K hK lam hlam
     let μ := bridgeMu K 1 le_rfl
     (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
       if J .init M1 (bridgePi1 K).toHist -
           J .init M1 (stepLabeledLearner K hK (τ, fun h => M1.rew.r h (τ h).1 (τ h).2)).toHist = 0
       then trajProb .init P μ.toHist τ else 0) = 1 ∧
     (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
       if J .init M2 (bridgePi2 K).toHist -
           J .init M2 (stepLabeledLearner K hK (τ, fun h => M2.rew.r h (τ h).1 (τ h).2)).toHist = 0
       then trajProb .init P μ.toHist τ else 0) = 1) ∧
  (∀ (α : ℝ), α < 5 / 4 → ∀ (A : ℝ), 0 < A → ∀ (β : ℝ), 0 ≤ β →
     ∃ (K : ℕ) (hK : 6 ≤ K),
       let hK4 : 4 ≤ K := by omega
       let H : ℝ := (bridgeH K : ℝ)
       let n : ℕ := Nat.floor ((Real.log 2 / 4) * (K : ℝ))
       1 ≤ n ∧
       A * H ^ α * Real.sqrt (5 * Real.log (2 / (1 / 8 : ℝ)) / (n : ℝ)) *
           (Real.log (2 + H * 5 * (n : ℝ) / (1 / 8 : ℝ))) ^ β < H / 6 ∧
       (∀ alg : ObsDataset (bridgeH K) (BridgeState K) (Fin 3) n →
           PMF (HistPolicy (bridgeH K) (BridgeState K) (Fin 3)),
         max
           (learnerEventProb .init (bridgeModel1 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
             (fun π => J .init (bridgeModel1 K hK4 1 le_rfl) (bridgePi1 K).toHist -
               J .init (bridgeModel1 K hK4 1 le_rfl) π ≥ H / 6))
           (learnerEventProb .init (bridgeModel2 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
             (fun π => J .init (bridgeModel2 K hK4 1 le_rfl) (bridgePi2 K).toHist -
               J .init (bridgeModel2 K hK4 1 le_rfl) π ≥ H / 6)) > 1 / 8)) ∧
  (∀ (A : ℝ), 0 < A → ∀ (β : ℝ), 0 ≤ β →
     ∃ (K : ℕ) (hK : 6 ≤ K),
       let hK4 : 4 ≤ K := by omega
       let H : ℝ := (bridgeH K : ℝ)
       let n : ℕ := Nat.floor ((Real.log 2 / 4) * (K : ℝ))
       1 ≤ n ∧
       A * H * Real.sqrt (5 * Real.log (2 / (1 / 8 : ℝ)) / (n : ℝ)) *
           (Real.log (2 + H * 5 * (n : ℝ) / (1 / 8 : ℝ))) ^ β < H / 6 ∧
       (∀ alg : ObsDataset (bridgeH K) (BridgeState K) (Fin 3) n →
           PMF (HistPolicy (bridgeH K) (BridgeState K) (Fin 3)),
         max
           (learnerEventProb .init (bridgeModel1 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
             (fun π => J .init (bridgeModel1 K hK4 1 le_rfl) (bridgePi1 K).toHist -
               J .init (bridgeModel1 K hK4 1 le_rfl) π ≥ H / 6))
           (learnerEventProb .init (bridgeModel2 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
             (fun π => J .init (bridgeModel2 K hK4 1 le_rfl) (bridgePi2 K).toHist -
               J .init (bridgeModel2 K hK4 1 le_rfl) π ≥ H / 6)) > 1 / 8))

theorem checkedTheorem1Disproof : theorem1DisproofTarget :=
  ⟨fun K hK C0 hC0 δ hδ0 hδ1 n hn => theorem1_disproof K hK C0 hC0 δ hδ0 hδ1 n hn,
   theorem1_step_labeled_n1,
   theorem1_refutes_alpha_lt_five_quarters,
   theorem1_refutes_linear_H_polylog⟩

-- Target 4: Theorem 2 — Full Minimax Lower Bound Including |M| = 2^m Scaling (c0 = 10^-6)
def theorem2MinimaxLowerBoundTarget : Prop :=
  ∀ (K : ℕ), 4 ≤ K → ∀ (C0 : ℝ), 5 ≤ C0 → ∀ (m : ℕ), 1 ≤ m →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 8 → ∀ (n : ℕ), 1 ≤ n →
    let H' : ℕ := bridgeH K + 1
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (s₀ : S)
      (P : TransKernel H' S (Fin 3))
      (M : Fin (2 ^ m) → LayeredModel H' S (Fin 3))
      (μ : MarkovPolicy H' S (Fin 3))
      (πstar : Fin (2 ^ m) → MarkovPolicy H' S (Fin 3)),
      Function.Injective M ∧
      (∀ i, (M i).trans = P) ∧
      (∀ i, IsOptimalMarkov s₀ (M i) (πstar i)) ∧
      (∀ i, HasCoverage s₀ P μ (πstar i) C0) ∧
      (∀ alg : ObsDataset H' S (Fin 3) n → PMF (HistPolicy H' S (Fin 3)),
        ∃ i : Fin (2 ^ m),
          learnerEventProb s₀ (M i) μ n alg
            (fun π => J s₀ (M i) (πstar i).toHist - J s₀ (M i) π ≥
              (1 / 1000000 : ℝ) * min (H' : ℝ)
                ((H' : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log ((2 ^ m : ℝ) / δ) / (n : ℝ))) > δ)

theorem checkedTheorem2MinimaxLowerBound : theorem2MinimaxLowerBoundTarget :=
  theorem2_minimax_lower_bound

-- Target 5: Martingale & Fourier Engine — Lemma 4.1 (Dyadic Square-Function, constant 4),
-- Lemma 4.3 (Exact Reward Transfer, constant 9), Lemma 4.4 (Discrete Fourier Exact-Zero Transfer, constant 18)
def dyadicSquareFunctionAndTransfersTarget : Prop :=
  (∀ {Ω : Type} [Fintype Ω] {N : ℕ}, 1 ≤ N →
     ∀ {p : Ω → ℝ}, (∀ ω, 0 ≤ p ω) → (∑ ω : Ω, p ω = 1) →
     ∀ {F : FinFiltration.{0, 0} Ω N} {Y : Fin (N + 1) → Ω → ℂ}, IsMartingale p F Y →
     (∀ ω, Y ⟨0, Nat.zero_lt_succ N⟩ ω = 0) →
     ∀ {M η : ℝ}, 0 < η → η ≤ M → (∀ t ω, ‖Y t ω‖ ≤ M) →
     (∑ ω : Ω, p ω * ‖Y ⟨N, Nat.lt_succ_self N⟩ ω‖ ≤ η) →
     ∑ ω : Ω, p ω * Real.sqrt (∑ t : Fin N, ‖Y ⟨t.val + 1, by omega⟩ ω - Y ⟨t.val, by omega⟩ ω‖ ^ 2) ≤
       4 * η * (Real.logb 2 (M / η) + 3)) ∧
  (∀ {H : ℕ}, 1 ≤ H → ∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
     (s₀ : S) (Pstar : TransKernel H S A) (rstar rM : RewardFn H S A)
     (μ πstar : MarkovPolicy H S A) {C εn : ℝ},
     HasCoverage s₀ Pstar μ πstar C → 0 < εn → εn < 1 →
     (∑ τ : Traj H S A, if totalReward rM τ ≠ totalReward rstar τ
       then trajProb s₀ Pstar μ.toHist τ else 0) ≤ εn →
     |J s₀ ⟨Pstar, rstar⟩ πstar.toHist - J s₀ ⟨Pstar, rM⟩ πstar.toHist| ≤
       9 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3)) ∧
  (∀ {H : ℕ}, 2 ≤ H → ∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
     (s₀ : S) (Pstar : TransKernel H S A) (μ πstar : MarkovPolicy H S A)
     (b : Fin H → S → A → Bool) {C p : ℝ},
     HasCoverage s₀ Pstar μ πstar C → 0 < p → p < 1 / 2 →
     (∑ τ : Traj H S A,
       if (∑ h : Fin H, if h.val + 1 < H ∧ b h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0) ≠ 0
       then trajProb s₀ Pstar μ.toHist τ else 0) ≤ p →
     (∑ τ : Traj H S A,
       if (∑ h : Fin H, if h.val + 1 < H ∧ b h (τ h).1 (τ h).2 = true then (1 : ℕ) else 0) ≠ 0
       then trajProb s₀ Pstar πstar.toHist τ else 0) ≤
       18 * Real.sqrt (H : ℝ) * C * p * (Real.logb 2 (1 / (2 * p)) + 3))

theorem checkedDyadicSquareFunctionAndTransfers :
    dyadicSquareFunctionAndTransfersTarget := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ N hN p hp_nn hp_sum F Y hM hY0 M η hη0 hηM hY_le hYN
    exact lemma4_1_dyadic_square_function hN hp_nn hp_sum hM hY0 hη0 hηM hY_le hYN
  · intro H hH S A _ _ _ _ s₀ Pstar rstar rM μ πstar C εn hcov hε0 hε1 hdis
    exact lemma4_3_exact_reward_transfer hH s₀ Pstar rstar rM μ πstar hcov hε0 hε1 hdis
  · intro H hH S A _ _ _ _ s₀ Pstar μ πstar b C p hcov hp0 hp1 hB_mu
    exact lemma4_4_fourier_exact_zero_transfer hH s₀ Pstar μ πstar b hcov hp0 hp1 hB_mu

-- Target 6: MLE Concentration (Lemma 4.2) and Variance-Aware Stopped Transition Error (Lemma 4.5)
def mleConcentrationAndTransitionErrorTarget : Prop :=
  (∀ {H : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
     {K_M : ℕ}, 1 ≤ K_M → ∀ (s₀ : S)
     (M : Fin K_M → LayeredModel H S A) (i_star : Fin K_M)
     (μ : MarkovPolicy H S A) {n : ℕ}, 1 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ < 1 →
     let Mstar := M i_star
     let β : ℝ := Real.log (4 * (K_M : ℝ) / δ)
     let εn : ℝ := β / (n : ℝ)
     (∑ D : Dataset H S A n,
       if i_star ∈ obsConfidenceSet M β (observeDataset Mstar.rew D) ∧
          (∀ j ∈ obsConfidenceSet M β (observeDataset Mstar.rew D),
            (∑ τ : Traj H S A, if totalReward (M j).rew τ ≠ totalReward Mstar.rew τ
              then trajProb s₀ Mstar.trans μ.toHist τ else 0) ≤ εn) ∧
          (∀ j ∈ obsConfidenceSet M β (observeDataset Mstar.rew D),
            (∑ τ : Traj H S A, trajProb s₀ Mstar.trans μ.toHist τ *
              min 1 (trajHellingerSum (M j).trans Mstar.trans τ)) ≤ 5 * εn)
       then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) ∧
  (∀ {H : ℕ}, 1 ≤ H → ∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
     (s₀ : S) (Pstar PM : TransKernel H S A) (rM : RewardFn H S A)
     (μ πstar : MarkovPolicy H S A) {C εn : ℝ},
     HasCoverage s₀ Pstar μ πstar C → 0 < εn → εn < 1 / 20 →
     (∑ τ : Traj H S A, trajProb s₀ Pstar μ.toHist τ *
       min 1 (trajHellingerSum PM Pstar τ)) ≤ 5 * εn →
     |J s₀ { trans := Pstar, rew := rM } πstar.toHist -
       J s₀ { trans := PM, rew := rM } πstar.toHist| ≤
       62 * (H : ℝ) * Real.sqrt (C * εn) + 800 * (H : ℝ) * C * εn +
         180 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * (Real.logb 2 (1 / εn) + 3))

theorem checkedMLEConcentrationAndTransitionError :
    mleConcentrationAndTransitionErrorTarget := by
  refine ⟨?_, ?_⟩
  · intro H S A _ _ _ K_M hKM s₀ M i_star μ n hn δ hδ0 hδ1
    exact lemma4_2_mle_concentration hKM s₀ M i_star μ hn hδ0 hδ1
  · intro H hH S A _ _ _ _ s₀ Pstar PM rM μ πstar C εn hcov hε0 hε_lt hW_mu
    exact lemma4_5_transition_error hH s₀ Pstar PM rM μ πstar hcov hε0 hε_lt hW_mu

-- Target 7: Theorem 3 — Matching Sharp Upper Bound (Pessimistic Exact-Reward-Consistent Transition MLE)
def theorem3SharpUpperBoundTarget : Prop :=
  ∀ {H : ℕ}, 1 ≤ H → ∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    {K_M : ℕ}, 1 ≤ K_M → ∀ (s₀ : S)
    (M : Fin K_M → LayeredModel H S A) (i_star : Fin K_M)
    (μ πstar : MarkovPolicy H S A) {C : ℝ},
    HasCoverage s₀ (M i_star).trans μ πstar C →
    ∀ {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}, 0 < δ → δ < 1 →
    let Mstar := M i_star
    let β : ℝ := Real.log (4 * (K_M : ℝ) / δ)
    let εn : ℝ := β / (n : ℝ)
    let L : ℝ := Real.logb 2 (1 / min εn (1 / 2)) + 3
    let alg := pessimisticMLE hn s₀ M β
    ((∑ D : Dataset H S A n,
      if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
          min (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
      then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) ∧
    ((∑ D : Dataset H S A n,
      if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
          (63 * (H : ℝ) + 19 * (H : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt L) * Real.sqrt (C * εn)
      then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) ∧
    ((H : ℝ) * C * β ≤ (n : ℝ) →
      (∑ D : Dataset H S A n,
        if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
            (63 + 350 * L) * (H : ℝ) * Real.sqrt (C * εn)
        then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) ∧
    ((∀ j : Fin K_M, (M j).trans = Mstar.trans) →
      (∑ D : Dataset H S A n,
        if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
            min (H : ℝ) (10 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
        then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ)

theorem checkedTheorem3SharpUpperBound : theorem3SharpUpperBoundTarget := by
  intro H hH S A _ _ _ _ _ K_M hKM s₀ M i_star μ πstar C hcov n hn δ hδ0 hδ1
  exact theorem3_sharp_upper_bound hH hKM s₀ M i_star μ πstar hcov hn hδ0 hδ1

-- Target 8: Corollary 4 — Sharp Horizon Gap Characterization, Phase Transition, and Exponent alpha* = 5/4
def corollary4SharpHorizonGapTarget : Prop :=
  (∀ {H : ℕ}, 1 ≤ H → ∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
     {K_M : ℕ}, 1 ≤ K_M → ∀ (s₀ : S) (M : Fin K_M → LayeredModel H S A) (i_star : Fin K_M)
     (μ πstar : MarkovPolicy H S A) {C : ℝ}, HasCoverage s₀ (M i_star).trans μ πstar C →
     ∀ {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}, 0 < δ → δ < 1 →
     let Mstar := M i_star
     let β : ℝ := Real.log (4 * (K_M : ℝ) / δ)
     let εn : ℝ := β / (n : ℝ)
     let L : ℝ := Real.logb 2 (1 / min εn (1 / 2)) + 3
     let alg := pessimisticMLE hn s₀ M β
     ((∑ D : Dataset H S A n,
       if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
           min (H : ℝ) (63 * (H : ℝ) * Real.sqrt (C * εn) + 350 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
       then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) ∧
     ((∑ D : Dataset H S A n,
       if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
           (63 * (H : ℝ) + 19 * (H : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt L) * Real.sqrt (C * εn)
       then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) ∧
     ((H : ℝ) * C * β ≤ (n : ℝ) →
       (∑ D : Dataset H S A n,
         if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
             (63 + 350 * L) * (H : ℝ) * Real.sqrt (C * εn)
         then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ) ∧
     ((∀ j : Fin K_M, (M j).trans = Mstar.trans) →
       (∑ D : Dataset H S A n,
         if J s₀ Mstar πstar.toHist - J s₀ Mstar (alg (observeDataset Mstar.rew D)).toHist ≤
             min (H : ℝ) (10 * (H : ℝ) ^ (3 / 2 : ℝ) * C * εn * L)
         then datasetProb s₀ Mstar.trans μ D else 0) ≥ 1 - δ)) ∧
  (∀ (K : ℕ), 4 ≤ K → ∀ (C0 : ℝ), 5 ≤ C0 → ∀ (m : ℕ), 1 ≤ m →
     ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 8 → ∀ (n : ℕ), 1 ≤ n →
     let H' : ℕ := bridgeH K + 1
     ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (s₀ : S)
       (P : TransKernel H' S (Fin 3)) (M : Fin (2 ^ m) → LayeredModel H' S (Fin 3))
       (μ : MarkovPolicy H' S (Fin 3)) (πstar : Fin (2 ^ m) → MarkovPolicy H' S (Fin 3)),
       Function.Injective M ∧ (∀ i, (M i).trans = P) ∧
       (∀ i, IsOptimalMarkov s₀ (M i) (πstar i)) ∧ (∀ i, HasCoverage s₀ P μ (πstar i) C0) ∧
       (∀ alg : ObsDataset H' S (Fin 3) n → PMF (HistPolicy H' S (Fin 3)),
         ∃ i : Fin (2 ^ m),
           learnerEventProb s₀ (M i) μ n alg
             (fun π => J s₀ (M i) (πstar i).toHist - J s₀ (M i) π ≥
               (1 / 1000000 : ℝ) * min (H' : ℝ)
                 ((H' : ℝ) ^ (3 / 2 : ℝ) * C0 * Real.log ((2 ^ m : ℝ) / δ) / (n : ℝ))) > δ)) ∧
  (∀ (α : ℝ), α < 5 / 4 → ∀ (A : ℝ), 0 < A → ∀ (β : ℝ), 0 ≤ β →
     ∃ (K : ℕ) (hK : 6 ≤ K),
       let hK4 : 4 ≤ K := by omega
       let H : ℝ := (bridgeH K : ℝ)
       let n : ℕ := Nat.floor ((Real.log 2 / 4) * (K : ℝ))
       1 ≤ n ∧
       A * H ^ α * Real.sqrt (5 * Real.log (2 / (1 / 8 : ℝ)) / (n : ℝ)) *
           (Real.log (2 + H * 5 * (n : ℝ) / (1 / 8 : ℝ))) ^ β < H / 6 ∧
       (∀ alg : ObsDataset (bridgeH K) (BridgeState K) (Fin 3) n →
           PMF (HistPolicy (bridgeH K) (BridgeState K) (Fin 3)),
         max
           (learnerEventProb .init (bridgeModel1 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
             (fun π => J .init (bridgeModel1 K hK4 1 le_rfl) (bridgePi1 K).toHist -
               J .init (bridgeModel1 K hK4 1 le_rfl) π ≥ H / 6))
           (learnerEventProb .init (bridgeModel2 K hK4 1 le_rfl) (bridgeMu K 1 le_rfl) n alg
             (fun π => J .init (bridgeModel2 K hK4 1 le_rfl) (bridgePi2 K).toHist -
               J .init (bridgeModel2 K hK4 1 le_rfl) π ≥ H / 6)) > 1 / 8)) ∧
  (∀ (K : ℕ) (hK : 6 ≤ K),
     let hK4 : 4 ≤ K := by omega
     let P := bridgeTrans K hK4 1 le_rfl
     let M1 := bridgeModel1 K hK4 1 le_rfl
     let M2 := bridgeModel2 K hK4 1 le_rfl
     let μ := bridgeMu K 1 le_rfl
     let n : ℕ := Nat.floor ((Real.log 2 / 4) * (K : ℝ))
     1 ≤ n ∧
     HasCoverage .init P μ (bridgePi1 K) 5 ∧
     HasCoverage .init P μ (bridgePi2 K) 5 ∧
     (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
       if J .init M1 (bridgePi1 K).toHist -
           J .init M1 (stepLabeledLearner K hK4 (τ, fun h => M1.rew.r h (τ h).1 (τ h).2)).toHist = 0
       then trajProb .init P μ.toHist τ else 0) = 1 ∧
     (∑ τ : Traj (bridgeH K) (BridgeState K) (Fin 3),
       if J .init M2 (bridgePi2 K).toHist -
           J .init M2 (stepLabeledLearner K hK4 (τ, fun h => M2.rew.r h (τ h).1 (τ h).2)).toHist = 0
       then trajProb .init P μ.toHist τ else 0) = 1 ∧
     (∀ alg : ObsDataset (bridgeH K) (BridgeState K) (Fin 3) n →
         PMF (HistPolicy (bridgeH K) (BridgeState K) (Fin 3)),
       max
         (learnerEventProb .init M1 μ n alg
           (fun π => J .init M1 (bridgePi1 K).toHist - J .init M1 π ≥ (bridgeH K : ℝ) / 6))
         (learnerEventProb .init M2 μ n alg
           (fun π => J .init M2 (bridgePi2 K).toHist - J .init M2 π ≥ (bridgeH K : ℝ) / 6)) > 1 / 8))

theorem checkedCorollary4SharpHorizonGap : corollary4SharpHorizonGapTarget :=
  corollary4_sharp_horizon_gap

end

end FrontierRL.EpisodeTotal139.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.EpisodeTotal139.Certificate.bridgeStationarityAndDisagreementTarget := FrontierRL.EpisodeTotal139.Certificate.checkedBridgeStationarityAndDisagreement
#print axioms FrontierRL.EpisodeTotal139.Certificate.checkedBridgeStationarityAndDisagreement
example : FrontierRL.EpisodeTotal139.Certificate.bridgeOptimalityAndCoverageTarget := FrontierRL.EpisodeTotal139.Certificate.checkedBridgeOptimalityAndCoverage
#print axioms FrontierRL.EpisodeTotal139.Certificate.checkedBridgeOptimalityAndCoverage
example : FrontierRL.EpisodeTotal139.Certificate.theorem1DisproofTarget := FrontierRL.EpisodeTotal139.Certificate.checkedTheorem1Disproof
#print axioms FrontierRL.EpisodeTotal139.Certificate.checkedTheorem1Disproof
example : FrontierRL.EpisodeTotal139.Certificate.theorem2MinimaxLowerBoundTarget := FrontierRL.EpisodeTotal139.Certificate.checkedTheorem2MinimaxLowerBound
#print axioms FrontierRL.EpisodeTotal139.Certificate.checkedTheorem2MinimaxLowerBound
example : FrontierRL.EpisodeTotal139.Certificate.dyadicSquareFunctionAndTransfersTarget := FrontierRL.EpisodeTotal139.Certificate.checkedDyadicSquareFunctionAndTransfers
#print axioms FrontierRL.EpisodeTotal139.Certificate.checkedDyadicSquareFunctionAndTransfers
example : FrontierRL.EpisodeTotal139.Certificate.mleConcentrationAndTransitionErrorTarget := FrontierRL.EpisodeTotal139.Certificate.checkedMLEConcentrationAndTransitionError
#print axioms FrontierRL.EpisodeTotal139.Certificate.checkedMLEConcentrationAndTransitionError
example : FrontierRL.EpisodeTotal139.Certificate.theorem3SharpUpperBoundTarget := FrontierRL.EpisodeTotal139.Certificate.checkedTheorem3SharpUpperBound
#print axioms FrontierRL.EpisodeTotal139.Certificate.checkedTheorem3SharpUpperBound
example : FrontierRL.EpisodeTotal139.Certificate.corollary4SharpHorizonGapTarget := FrontierRL.EpisodeTotal139.Certificate.checkedCorollary4SharpHorizonGap
#print axioms FrontierRL.EpisodeTotal139.Certificate.checkedCorollary4SharpHorizonGap

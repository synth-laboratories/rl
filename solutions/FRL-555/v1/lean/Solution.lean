import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.PrefFreeMORL555

open Finset Classical

noncomputable section

-- ============================================================================
-- Section 1: Elementary Analytic Inequalities
-- ============================================================================

lemma exp_one_gt : (2.71 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma exp_one_lt : Real.exp 1 < (2.72 : ℝ) := by
  have h := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)
    (by norm_num : 0 < 6)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have h1 : Real.exp 1 < 4 := by linarith [exp_one_lt]
  have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hpos : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
  nlinarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  linarith [exp_one_gt]

lemma one_add_inv_pow_le_exp (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n) :
    (1 + 1 / (n : ℝ)) ^ k ≤ Real.exp 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (n : ℝ))]
  calc (1 + 1 / (n : ℝ)) ^ k
      ≤ (Real.exp (1 / (n : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp ((k : ℝ) * (1 / (n : ℝ))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_one hn_pos]
        exact_mod_cast hk

lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  rw [← Real.sqrt_sq h1]
  apply Real.sqrt_le_sqrt
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * Real.sqrt a * Real.sqrt b := by
    calc (Real.sqrt a + Real.sqrt b) ^ 2
        = (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 + 2 * Real.sqrt a * Real.sqrt b := by ring
      _ = a + b + 2 * Real.sqrt a * Real.sqrt b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hprod : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
  linarith

lemma sqrt_add4_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a + b + c + d) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d := by
  have h1 := sqrt_add_le (show 0 ≤ a + b + c by linarith) hd
  have h2 := sqrt_add_le (show 0 ≤ a + b by linarith) hc
  have h3 := sqrt_add_le ha hb
  linarith

lemma am_gm_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  have h1 : (Real.sqrt a - Real.sqrt b) ^ 2 ≥ 0 := sq_nonneg _
  rw [Real.sqrt_mul ha]
  have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * (Real.sqrt a * Real.sqrt b) := by
    calc (Real.sqrt a - Real.sqrt b) ^ 2
        = (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) := by ring
      _ = a + b - 2 * (Real.sqrt a * Real.sqrt b) := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

lemma harmonic_sum_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / m ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have hk : 1 ≤ k + 1 := by omega
      have hsplit : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hk
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk2_pos)
        rw [Real.log_div hk1_pos.ne' hk2_pos.ne'] at hlog
        have hdiff : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

lemma exp_ge_quad_nonneg {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma bernstein_aux_nonneg {t : ℝ} (ht : 0 ≤ t) :
    2 * (1 - t / 3) * (Real.exp t - 1 - t) ≤ t ^ 2 := by
  let φ : ℝ → ℝ := fun u => (2 + 4 / 3 * u + 1 / 3 * u ^ 2) * Real.exp (-u) - (2 - 2 / 3 * u)
  have hderiv : ∀ u : ℝ, HasDerivAt φ
      (2 / 3 * (1 - (1 + u + u ^ 2 / 2) * Real.exp (-u))) u := by
    intro u
    have h1 : HasDerivAt (fun x => (2 + 4 / 3 * x + 1 / 3 * x ^ 2 : ℝ))
        (4 / 3 + 2 / 3 * u) u := by
      have ha : HasDerivAt (fun x : ℝ => (2 : ℝ)) 0 u := hasDerivAt_const u 2
      have hb : HasDerivAt (fun x : ℝ => 4 / 3 * x) (4 / 3) u := by
        simpa using (hasDerivAt_id u).const_mul (4 / 3 : ℝ)
      have hc : HasDerivAt (fun x : ℝ => 1 / 3 * x ^ 2) (1 / 3 * (2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_mul (1 / 3 : ℝ)
      convert (ha.add hb).add hc using 1
      ring
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    have h3 : HasDerivAt (fun x => (2 - 2 / 3 * x : ℝ)) (-2 / 3) u := by
      have ha : HasDerivAt (fun x : ℝ => (2 : ℝ)) 0 u := hasDerivAt_const u 2
      have hb : HasDerivAt (fun x : ℝ => 2 / 3 * x) (2 / 3) u := by
        simpa using (hasDerivAt_id u).const_mul (2 / 3 : ℝ)
      convert ha.sub hb using 1
      ring
    convert (h1.mul h2).sub h3 using 1
    ring
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact continuousOn_of_forall_continuousAt fun u _ => (hderiv u).differentiableAt.continuousAt
    · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hderiv u).deriv]
      have hexp := exp_ge_quad_nonneg (le_of_lt hu)
      have hmul : (1 + u + u ^ 2 / 2) * Real.exp (-u) ≤ 1 := by
        have hpos : 0 < Real.exp u := Real.exp_pos u
        calc (1 + u + u ^ 2 / 2) * Real.exp (-u)
            ≤ Real.exp u * Real.exp (-u) :=
              mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      linarith
  have hφ0 : φ 0 ≤ φ t := hmono (Set.left_mem_Ici) ht ht
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_ge : 0 ≤ φ t := by linarith
  have hpos : 0 < Real.exp t := Real.exp_pos t
  have hmul := mul_nonneg hφ_ge hpos.le
  have hid : φ t * Real.exp t =
      (2 + 4 / 3 * t + 1 / 3 * t ^ 2) - (2 - 2 / 3 * t) * Real.exp t := by
    dsimp [φ]
    rw [sub_mul, mul_assoc, ← Real.exp_add]
    simp
  linarith

lemma bernstein_aux_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
  let η : ℝ → ℝ := fun u => 1 + u + u ^ 2 / 2 - Real.exp u
  have hderiv : ∀ u : ℝ, HasDerivAt η (1 + u - Real.exp u) u := by
    intro u
    have h1 : HasDerivAt (fun z : ℝ => 1 + z + z ^ 2 / 2) (1 + u) u := by
      have ha : HasDerivAt (fun z : ℝ => (1 : ℝ)) 0 u := hasDerivAt_const u 1
      have hb : HasDerivAt (fun z : ℝ => z) 1 u := hasDerivAt_id u
      have hc : HasDerivAt (fun z : ℝ => z ^ 2 / 2) (2 * u / 2) u := by
        simpa using (hasDerivAt_pow 2 u).div_const 2
      convert (ha.add hb).add hc using 1
      ring
    exact h1.sub (Real.hasDerivAt_exp u)
  have hanti : AntitoneOn η (Set.Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
    · exact continuousOn_of_forall_continuousAt fun u _ => (hderiv u).differentiableAt.continuousAt
    · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    · intro u _
      rw [(hderiv u).deriv]
      linarith [Real.add_one_le_exp u]
  have hη : η 0 ≤ η x := hanti hx (Set.right_mem_Iic) hx
  have hη0 : η 0 = 0 := by simp [η]
  rw [hη0] at hη
  dsimp [η] at hη
  linarith

lemma bernstein_exp_pointwise {t x : ℝ} (ht0 : 0 < t) (ht3 : t < 3) (hx : |x| ≤ t) :
    Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - t / 3)) := by
  have hden : 0 < 1 - t / 3 := by linarith
  have h2den : 0 < 2 * (1 - t / 3) := by linarith
  rcases le_or_gt x 0 with hx0 | hx0
  · have h1 := bernstein_aux_nonpos hx0
    have h2 : x ^ 2 / 2 ≤ x ^ 2 / (2 * (1 - t / 3)) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) h2den]
      nlinarith [sq_nonneg x]
    linarith
  · have hxt : x ≤ t := (le_abs_self x).trans hx
    have h1 := bernstein_aux_nonneg hx0.le
    have hrem : 0 ≤ Real.exp x - 1 - x := by linarith [Real.add_one_le_exp x]
    have h2 : 2 * (1 - t / 3) * (Real.exp x - 1 - x) ≤ x ^ 2 := by
      calc 2 * (1 - t / 3) * (Real.exp x - 1 - x)
          ≤ 2 * (1 - x / 3) * (Real.exp x - 1 - x) := by nlinarith
        _ ≤ x ^ 2 := h1
    have h3 : Real.exp x - 1 - x ≤ x ^ 2 / (2 * (1 - t / 3)) := by
      rw [le_div_iff₀ h2den]
      linarith
    linarith

lemma exp_neg_log_two_mul_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (-(Real.log 2) * y) ≤ 1 - y / 2 := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(Real.log 2)))
    (by linarith : 0 ≤ 1 - y) hy0 (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  have harg : y * -Real.log 2 = -(Real.log 2) * y := by ring
  rw [harg] at hconv
  linarith

lemma exp_log_two_mul_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp ((Real.log 2) * y) ≤ 1 + y := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (by linarith : 0 ≤ 1 - y) hy0 (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  have harg : y * Real.log 2 = (Real.log 2) * y := by ring
  rw [harg] at hconv
  linarith

-- ============================================================================
-- Section 2: Finite-Space Inner Products and Variance
-- ============================================================================

def dotP {S : ℕ} (p v : Fin S → ℝ) : ℝ :=
  ∑ s : Fin S, p s * v s

def varP {S : ℕ} (p v : Fin S → ℝ) : ℝ :=
  ∑ s : Fin S, p s * (v s - dotP p v) ^ 2

lemma dotP_nonneg {S : ℕ} {p v : Fin S → ℝ} (hp : ∀ s, 0 ≤ p s) (hv : ∀ s, 0 ≤ v s) :
    0 ≤ dotP p v :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hp s) (hv s)

lemma dotP_le_dotP {S : ℕ} {p u v : Fin S → ℝ} (hp : ∀ s, 0 ≤ p s) (huv : ∀ s, u s ≤ v s) :
    dotP p u ≤ dotP p v :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (huv s) (hp s)

lemma dotP_const {S : ℕ} {p : Fin S → ℝ} (hp1 : ∑ s : Fin S, p s = 1) (c : ℝ) :
    dotP p (fun _ => c) = c := by
  simp [dotP, ← Finset.sum_mul, hp1]

lemma dotP_le_const {S : ℕ} {p v : Fin S → ℝ} (hp0 : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s : Fin S, p s = 1) {B : ℝ} (hv : ∀ s, v s ≤ B) :
    dotP p v ≤ B := by
  calc dotP p v ≤ dotP p (fun _ => B) := dotP_le_dotP hp0 hv
    _ = B := dotP_const hp1 B

lemma dotP_add {S : ℕ} (p u v : Fin S → ℝ) :
    dotP p (fun s => u s + v s) = dotP p u + dotP p v := by
  simp [dotP, mul_add, Finset.sum_add_distrib]

lemma dotP_sub {S : ℕ} (p u v : Fin S → ℝ) :
    dotP p (fun s => u s - v s) = dotP p u - dotP p v := by
  simp [dotP, mul_sub, Finset.sum_sub_distrib]

lemma dotP_mul_const {S : ℕ} (p v : Fin S → ℝ) (c : ℝ) :
    dotP p (fun s => c * v s) = c * dotP p v := by
  simp only [dotP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

lemma varP_nonneg {S : ℕ} {p : Fin S → ℝ} (hp0 : ∀ s, 0 ≤ p s) (v : Fin S → ℝ) :
    0 ≤ varP p v :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hp0 s) (sq_nonneg _)

lemma varP_le_shift {S : ℕ} {p : Fin S → ℝ} (hp1 : ∑ s : Fin S, p s = 1)
    (v : Fin S → ℝ) (c : ℝ) :
    varP p v ≤ ∑ s : Fin S, p s * (v s - c) ^ 2 := by
  set μ := dotP p v
  have hexp : ∑ s : Fin S, p s * (v s - c) ^ 2 =
      varP p v + (μ - c) ^ 2 := by
    have h1 : ∀ s : Fin S, p s * (v s - c) ^ 2 =
        p s * (v s - μ) ^ 2 + 2 * (μ - c) * (p s * (v s - μ)) + p s * (μ - c) ^ 2 := by
      intro s; ring
    simp_rw [h1, Finset.sum_add_distrib]
    have hmid : ∑ s : Fin S, 2 * (μ - c) * (p s * (v s - μ)) = 0 := by
      rw [← Finset.mul_sum]
      have hz : ∑ s : Fin S, p s * (v s - μ) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
        exact sub_self μ
      rw [hz, mul_zero]
    have hlast : ∑ s : Fin S, p s * (μ - c) ^ 2 = (μ - c) ^ 2 := by
      rw [← Finset.sum_mul, hp1, one_mul]
    rw [hmid, add_zero, hlast]
    rfl
  linarith [sq_nonneg (μ - c)]

lemma varP_le_dot_sq {S : ℕ} {p : Fin S → ℝ} (hp1 : ∑ s : Fin S, p s = 1) (v : Fin S → ℝ) :
    varP p v ≤ dotP p (fun s => (v s) ^ 2) := by
  simpa [dotP] using varP_le_shift hp1 v 0

lemma varP_le_popoviciu {S : ℕ} {p : Fin S → ℝ} (hp0 : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s : Fin S, p s = 1) {v : Fin S → ℝ} {B : ℝ}
    (hv0 : ∀ s, 0 ≤ v s) (hvB : ∀ s, v s ≤ B) :
    varP p v ≤ B ^ 2 / 4 := by
  calc varP p v
      ≤ ∑ s : Fin S, p s * (v s - B / 2) ^ 2 := varP_le_shift hp1 v (B / 2)
    _ ≤ ∑ s : Fin S, p s * (B ^ 2 / 4) := by
        refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hp0 s)
        have h1 := hv0 s
        have h2 := hvB s
        nlinarith
    _ = B ^ 2 / 4 := by rw [← Finset.sum_mul, hp1, one_mul]

lemma sqrt_varP_add_le {S : ℕ} {p : Fin S → ℝ} (hp0 : ∀ s, 0 ≤ p s) (u v : Fin S → ℝ) :
    Real.sqrt (varP p (fun s => u s + v s)) ≤ Real.sqrt (varP p u) + Real.sqrt (varP p v) := by
  have h1 : 0 ≤ Real.sqrt (varP p u) + Real.sqrt (varP p v) := by positivity
  rw [← Real.sqrt_sq h1]
  apply Real.sqrt_le_sqrt
  set μu := dotP p u
  set μv := dotP p v
  have hsum : varP p (fun s => u s + v s) =
      varP p u + varP p v + 2 * ∑ s : Fin S, p s * (u s - μu) * (v s - μv) := by
    have hpt : ∀ s : Fin S, p s * (u s + v s - dotP p (fun s => u s + v s)) ^ 2 =
        p s * (u s - μu) ^ 2 + p s * (v s - μv) ^ 2 + 2 * (p s * (u s - μu) * (v s - μv)) := by
      intro s; rw [dotP_add]; ring
    dsimp [varP]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hcs : ∑ s : Fin S, p s * (u s - μu) * (v s - μv) ≤
      Real.sqrt (varP p u) * Real.sqrt (varP p v) := by
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s : Fin S => Real.sqrt (p s) * (u s - μu))
      (fun s : Fin S => Real.sqrt (p s) * (v s - μv))
    have hlhs : ∑ s : Fin S, (Real.sqrt (p s) * (u s - μu)) * (Real.sqrt (p s) * (v s - μv)) =
        ∑ s : Fin S, p s * (u s - μu) * (v s - μv) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsq : Real.sqrt (p s) * Real.sqrt (p s) = p s := Real.mul_self_sqrt (hp0 s)
      calc (Real.sqrt (p s) * (u s - μu)) * (Real.sqrt (p s) * (v s - μv))
          = (Real.sqrt (p s) * Real.sqrt (p s)) * (u s - μu) * (v s - μv) := by ring
        _ = p s * (u s - μu) * (v s - μv) := by rw [hsq]
    have hru : ∑ s : Fin S, (Real.sqrt (p s) * (u s - μu)) ^ 2 = varP p u := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_pow, Real.sq_sqrt (hp0 s)]
    have hrv : ∑ s : Fin S, (Real.sqrt (p s) * (v s - μv)) ^ 2 = varP p v := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_pow, Real.sq_sqrt (hp0 s)]
    rw [hlhs, hru, hrv] at hcs2
    have hprod : 0 ≤ Real.sqrt (varP p u) * Real.sqrt (varP p v) := by positivity
    nlinarith [Real.sq_sqrt (varP_nonneg hp0 u), Real.sq_sqrt (varP_nonneg hp0 v)]
  have hsq : (Real.sqrt (varP p u) + Real.sqrt (varP p v)) ^ 2 =
      varP p u + varP p v + 2 * (Real.sqrt (varP p u) * Real.sqrt (varP p v)) := by
    calc (Real.sqrt (varP p u) + Real.sqrt (varP p v)) ^ 2
        = (Real.sqrt (varP p u)) ^ 2 + (Real.sqrt (varP p v)) ^ 2 +
            2 * (Real.sqrt (varP p u) * Real.sqrt (varP p v)) := by ring
      _ = varP p u + varP p v + 2 * (Real.sqrt (varP p u) * Real.sqrt (varP p v)) := by
          rw [Real.sq_sqrt (varP_nonneg hp0 u), Real.sq_sqrt (varP_nonneg hp0 v)]
  linarith

lemma varP_add_le {S : ℕ} {p : Fin S → ℝ} (hp0 : ∀ s, 0 ≤ p s) (u v : Fin S → ℝ) :
    varP p (fun s => u s + v s) ≤ 2 * varP p u + 2 * varP p v := by
  have hm := sqrt_varP_add_le hp0 u v
  have hsq : varP p (fun s => u s + v s) ≤ (Real.sqrt (varP p u) + Real.sqrt (varP p v)) ^ 2 := by
    calc varP p (fun s => u s + v s)
        = (Real.sqrt (varP p (fun s => u s + v s))) ^ 2 :=
          (Real.sq_sqrt (varP_nonneg hp0 _)).symm
      _ ≤ (Real.sqrt (varP p u) + Real.sqrt (varP p v)) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
  have h2 : (Real.sqrt (varP p u) + Real.sqrt (varP p v)) ^ 2 ≤
      2 * (Real.sqrt (varP p u)) ^ 2 + 2 * (Real.sqrt (varP p v)) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (varP p u) - Real.sqrt (varP p v))]
  rw [Real.sq_sqrt (varP_nonneg hp0 u), Real.sq_sqrt (varP_nonneg hp0 v)] at h2
  linarith

lemma varP_neg {S : ℕ} (p v : Fin S → ℝ) :
    varP p (fun s => -v s) = varP p v := by
  simp only [varP, dotP, mul_neg, Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

lemma sqrt_varP_sub_le {S : ℕ} {p : Fin S → ℝ} (hp0 : ∀ s, 0 ≤ p s) (u v : Fin S → ℝ) :
    Real.sqrt (varP p u) ≤ Real.sqrt (varP p v) + Real.sqrt (varP p (fun s => u s - v s)) := by
  have heq : u = fun s => v s + (u s - v s) := by ext s; ring
  conv_lhs => rw [heq]
  exact sqrt_varP_add_le hp0 v (fun s => u s - v s)

-- ============================================================================
-- Section 3: Exact Episodic MDP Model and Bellman Optimality (Lemma 1)
-- ============================================================================

def ValidKernel {S A : ℕ} (P : Fin S → Fin A → Fin S → ℝ) : Prop :=
  ∀ s a, (∀ s', 0 ≤ P s a s') ∧ ∑ s' : Fin S, P s a s' = 1

def ValidReward {H S A d : ℕ} (r : Fin H → Fin S → Fin A → Fin d → ℝ) : Prop :=
  ∀ h s a i, 0 ≤ r h s a i ∧ r h s a i ≤ 1

def InSimplex {d : ℕ} (w : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i : Fin d, w i = 1

def ValidPolicy {H S A : ℕ} (π : Fin H → Fin S → Fin A → ℝ) : Prop :=
  ∀ h s, (∀ a, 0 ≤ π h s a) ∧ ∑ a : Fin A, π h s a = 1

abbrev DetPolicy (H S A : ℕ) := Fin H → Fin S → Fin A

def detToRand {H S A : ℕ} (π : DetPolicy H S A) : Fin H → Fin S → Fin A → ℝ :=
  fun h s a => if a = π h s then 1 else 0

lemma validPolicy_detToRand {H S A : ℕ} (π : DetPolicy H S A) :
    ValidPolicy (detToRand π) := by
  intro h s
  constructor
  · intro a; dsimp [detToRand]; split_ifs <;> norm_num
  · simp [detToRand]

def scalarReward {H S A d : ℕ} (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    (h : Fin H) (s : Fin S) (a : Fin A) (w : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, w i * r h s a i

lemma scalarReward_nonneg {H S A d : ℕ} {r : Fin H → Fin S → Fin A → Fin d → ℝ}
    (hr : ValidReward r) {w : Fin d → ℝ} (hw : InSimplex w) (h : Fin H) (s : Fin S) (a : Fin A) :
    0 ≤ scalarReward r h s a w :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) (hr h s a i).1

lemma scalarReward_le_one {H S A d : ℕ} {r : Fin H → Fin S → Fin A → Fin d → ℝ}
    (hr : ValidReward r) {w : Fin d → ℝ} (hw : InSimplex w) (h : Fin H) (s : Fin S) (a : Fin A) :
    scalarReward r h s a w ≤ 1 := by
  calc scalarReward r h s a w
      ≤ ∑ i : Fin d, w i * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr h s a i).2 (hw.1 i)
    _ = 1 := by simp [hw.2]

lemma abs_scalarReward_sub_le {H S A d : ℕ} {r : Fin H → Fin S → Fin A → Fin d → ℝ}
    (hr : ValidReward r) (h : Fin H) (s : Fin S) (a : Fin A) (w w' : Fin d → ℝ) :
    |scalarReward r h s a w - scalarReward r h s a w'| ≤ ∑ i : Fin d, |w i - w' i| := by
  have hsub : scalarReward r h s a w - scalarReward r h s a w' =
      ∑ i : Fin d, (w i - w' i) * r h s a i := by
    simp only [scalarReward, ← Finset.sum_sub_distrib, sub_mul]
  rw [hsub]
  calc |∑ i : Fin d, (w i - w' i) * r h s a i|
      ≤ ∑ i : Fin d, |(w i - w' i) * r h s a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, |w i - w' i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hr h s a i).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hr h s a i).2

-- Deterministic minimum-index argmax on Fin A (for A ≥ 1)
def argmaxAux {A : ℕ} (f : Fin A → ℝ) : (n : ℕ) → n < A → Fin A
  | 0, h => ⟨0, h⟩
  | n + 1, h =>
      let prev := argmaxAux f n (by omega)
      if f prev < f ⟨n + 1, h⟩ then ⟨n + 1, h⟩ else prev

def argmaxFin {A : ℕ} (hA : 1 ≤ A) (f : Fin A → ℝ) : Fin A :=
  argmaxAux f (A - 1) (by omega)

lemma le_argmaxAux {A : ℕ} (f : Fin A → ℝ) (n : ℕ) (hn : n < A) :
    ∀ a : Fin A, a.1 ≤ n → f a ≤ f (argmaxAux f n hn) := by
  induction n with
  | zero =>
    intro a ha
    have : a = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
    subst this; exact le_rfl
  | succ k ih =>
    intro a ha
    dsimp only [argmaxAux]
    split_ifs with hlt
    · rcases Nat.lt_or_eq_of_le ha with hlt' | heq
      · exact (ih (by omega) a (by omega)).trans hlt.le
      · have : a = ⟨k + 1, hn⟩ := by ext; exact heq
        subst this; exact le_rfl
    · push_neg at hlt
      rcases Nat.lt_or_eq_of_le ha with hlt' | heq
      · exact ih (by omega) a (by omega)
      · have : a = ⟨k + 1, hn⟩ := by ext; exact heq
        subst this; exact hlt

lemma le_argmaxFin {A : ℕ} (hA : 1 ≤ A) (f : Fin A → ℝ) (a : Fin A) :
    f a ≤ f (argmaxFin hA f) :=
  le_argmaxAux f (A - 1) (by omega) a (by omega)

-- Backward Bellman recursion for randomized policies and optimal value
def bellmanV {H S A d : ℕ} (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    (π : Fin H → Fin S → Fin A → ℝ) (w : Fin d → ℝ) : ℕ → Fin S → ℝ
  | h =>
    if hh : h < H then
      fun s => ∑ a : Fin A, π ⟨h, hh⟩ s a *
        (scalarReward r ⟨h, hh⟩ s a w + dotP (P s a) (bellmanV P r π w (h + 1)))
    else fun _ => 0
termination_by h => H - h

def bellmanQ {H S A d : ℕ} (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    (π : Fin H → Fin S → Fin A → ℝ) (w : Fin d → ℝ) (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  scalarReward r h s a w + dotP (P s a) (bellmanV P r π w (h.1 + 1))

lemma bellmanV_eq_zero {H S A d : ℕ} (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (π : Fin H → Fin S → Fin A → ℝ) (w : Fin d → ℝ)
    {h : ℕ} (hh : H ≤ h) (s : Fin S) :
    bellmanV P r π w h s = 0 := by
  rw [bellmanV, dif_neg (by omega)]

lemma bellmanV_eq_step {H S A d : ℕ} (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (π : Fin H → Fin S → Fin A → ℝ) (w : Fin d → ℝ)
    (h : Fin H) (s : Fin S) :
    bellmanV P r π w h.1 s = ∑ a : Fin A, π h s a * bellmanQ P r π w h s a := by
  rw [bellmanV, dif_pos h.2]; rfl

lemma bellmanV_det_eq {H S A d : ℕ} (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (π : DetPolicy H S A) (w : Fin d → ℝ)
    (h : Fin H) (s : Fin S) :
    bellmanV P r (detToRand π) w h.1 s =
      scalarReward r h s (π h s) w + dotP (P s (π h s)) (bellmanV P r (detToRand π) w (h.1 + 1)) := by
  rw [bellmanV_eq_step]
  simp [detToRand, bellmanQ]

def bellmanVStar {H S A d : ℕ} (hA : 1 ≤ A) (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (w : Fin d → ℝ) : ℕ → Fin S → ℝ
  | h =>
    if hh : h < H then
      fun s =>
        let q : Fin A → ℝ := fun a =>
          scalarReward r ⟨h, hh⟩ s a w + dotP (P s a) (bellmanVStar hA P r w (h + 1))
        q (argmaxFin hA q)
    else fun _ => 0
termination_by h => H - h

def bellmanQStar {H S A d : ℕ} (hA : 1 ≤ A) (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (w : Fin d → ℝ)
    (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  scalarReward r h s a w + dotP (P s a) (bellmanVStar hA P r w (h.1 + 1))

def optDetPolicy {H S A d : ℕ} (hA : 1 ≤ A) (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (w : Fin d → ℝ) : DetPolicy H S A :=
  fun h s => argmaxFin hA (bellmanQStar hA P r w h s)

lemma bellmanVStar_eq_zero {H S A d : ℕ} (hA : 1 ≤ A) (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (w : Fin d → ℝ) {h : ℕ} (hh : H ≤ h) (s : Fin S) :
    bellmanVStar hA P r w h s = 0 := by
  rw [bellmanVStar, dif_neg (by omega)]

lemma bellmanVStar_eq_step {H S A d : ℕ} (hA : 1 ≤ A) (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (w : Fin d → ℝ) (h : Fin H) (s : Fin S) :
    bellmanVStar hA P r w h.1 s =
      bellmanQStar hA P r w h s (optDetPolicy hA P r w h s) := by
  rw [bellmanVStar, dif_pos h.2]; rfl

lemma bellmanQStar_le_bellmanVStar {H S A d : ℕ} (hA : 1 ≤ A) (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (w : Fin d → ℝ) (h : Fin H) (s : Fin S) (a : Fin A) :
    bellmanQStar hA P r w h s a ≤ bellmanVStar hA P r w h.1 s := by
  rw [bellmanVStar_eq_step]
  exact le_argmaxFin hA (bellmanQStar hA P r w h s) a

-- Lemma 1(1): Bounds and optimal deterministic policy attainment
lemma bellmanV_bounds {H S A d : ℕ} (hA : 1 ≤ A)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {π : Fin H → Fin S → Fin A → ℝ} (hπ : ValidPolicy π)
    {w : Fin d → ℝ} (hw : InSimplex w) :
    ∀ k ≤ H, ∀ s : Fin S,
      0 ≤ bellmanV P r π w (H - k) s ∧
      bellmanV P r π w (H - k) s ≤ bellmanVStar hA P r w (H - k) s ∧
      bellmanVStar hA P r w (H - k) s ≤ (k : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _ s
    simp [bellmanV_eq_zero, bellmanVStar_eq_zero]
  | succ k ih =>
    intro hk s
    have hlt : H - (k + 1) < H := by omega
    have hsucc : H - (k + 1) + 1 = H - k := by omega
    have hih := ih (by omega)
    let hf : Fin H := ⟨H - (k + 1), hlt⟩
    rw [show H - (k + 1) = hf.1 from rfl, bellmanV_eq_step]
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.sum_nonneg fun a _ => mul_nonneg ((hπ hf s).1 a) ?_
      dsimp [bellmanQ]
      have hsr := scalarReward_nonneg hr hw hf s a
      have hdot : 0 ≤ dotP (P s a) (bellmanV P r π w (hf.1 + 1)) := by
        rw [show hf.1 + 1 = H - k from hsucc]
        exact dotP_nonneg (hP s a).1 (fun s' => (hih s').1)
      linarith
    · calc ∑ a : Fin A, π hf s a * bellmanQ P r π w hf s a
          ≤ ∑ a : Fin A, π hf s a * bellmanVStar hA P r w hf.1 s := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ((hπ hf s).1 a)
            have hq : bellmanQ P r π w hf s a ≤ bellmanQStar hA P r w hf s a := by
              dsimp [bellmanQ, bellmanQStar]
              have hdot : dotP (P s a) (bellmanV P r π w (hf.1 + 1)) ≤
                  dotP (P s a) (bellmanVStar hA P r w (hf.1 + 1)) := by
                rw [show hf.1 + 1 = H - k from hsucc]
                exact dotP_le_dotP (hP s a).1 (fun s' => (hih s').2.1)
              linarith
            exact hq.trans (bellmanQStar_le_bellmanVStar hA P r w hf s a)
        _ = bellmanVStar hA P r w hf.1 s := by rw [← Finset.sum_mul, (hπ hf s).2, one_mul]
    · rw [bellmanVStar_eq_step]
      dsimp [bellmanQStar]
      set astar := optDetPolicy hA P r w hf s
      have hsr := scalarReward_le_one hr hw hf s astar
      have hdot : dotP (P s astar) (bellmanVStar hA P r w (hf.1 + 1)) ≤ (k : ℝ) := by
        rw [show hf.1 + 1 = H - k from hsucc]
        exact dotP_le_const (hP s astar).1 (hP s astar).2 (fun s' => (hih s').2.2)
      push_cast
      linarith

lemma bellmanV_optDetPolicy_eq_VStar {H S A d : ℕ} (hA : 1 ≤ A)
    (P : Fin S → Fin A → Fin S → ℝ) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (w : Fin d → ℝ) :
    ∀ k ≤ H, ∀ s : Fin S,
      bellmanV P r (detToRand (optDetPolicy hA P r w)) w (H - k) s =
        bellmanVStar hA P r w (H - k) s := by
  intro k
  induction k with
  | zero =>
    intro _ s
    simp [bellmanV_eq_zero, bellmanVStar_eq_zero]
  | succ k ih =>
    intro hk s
    have hlt : H - (k + 1) < H := by omega
    have hsucc : H - (k + 1) + 1 = H - k := by omega
    let hf : Fin H := ⟨H - (k + 1), hlt⟩
    rw [show H - (k + 1) = hf.1 from rfl, bellmanV_det_eq, bellmanVStar_eq_step]
    dsimp [bellmanQStar]
    have hfn : bellmanV P r (detToRand (optDetPolicy hA P r w)) w (hf.1 + 1) =
        bellmanVStar hA P r w (hf.1 + 1) := by
      ext s'
      rw [show hf.1 + 1 = H - k from hsucc]
      exact ih (by omega) s'
    rw [hfn]

-- Lemma 1(2) & (3): Weight-Lipschitz continuity
lemma bellmanV_lipschitz {H S A d : ℕ}
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {π : Fin H → Fin S → Fin A → ℝ} (hπ : ValidPolicy π)
    (w w' : Fin d → ℝ) :
    ∀ k ≤ H, ∀ s : Fin S,
      |bellmanV P r π w (H - k) s - bellmanV P r π w' (H - k) s| ≤
        (k : ℝ) * ∑ i : Fin d, |w i - w' i| := by
  intro k
  induction k with
  | zero =>
    intro _ s
    simp [bellmanV_eq_zero]
  | succ k ih =>
    intro hk s
    have hlt : H - (k + 1) < H := by omega
    have hsucc : H - (k + 1) + 1 = H - k := by omega
    let hf : Fin H := ⟨H - (k + 1), hlt⟩
    rw [show H - (k + 1) = hf.1 from rfl, bellmanV_eq_step, bellmanV_eq_step]
    rw [← Finset.sum_sub_distrib]
    calc |∑ a : Fin A, (π hf s a * bellmanQ P r π w hf s a -
            π hf s a * bellmanQ P r π w' hf s a)|
        ≤ ∑ a : Fin A, |π hf s a * (bellmanQ P r π w hf s a - bellmanQ P r π w' hf s a)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_sub]
      _ ≤ ∑ a : Fin A, π hf s a * (((k + 1 : ℕ) : ℝ) * ∑ i : Fin d, |w i - w' i|) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg ((hπ hf s).1 a)]
          refine mul_le_mul_of_nonneg_left ?_ ((hπ hf s).1 a)
          dsimp [bellmanQ]
          have hsub : scalarReward r hf s a w + dotP (P s a) (bellmanV P r π w (hf.1 + 1)) -
              (scalarReward r hf s a w' + dotP (P s a) (bellmanV P r π w' (hf.1 + 1))) =
              (scalarReward r hf s a w - scalarReward r hf s a w') +
              dotP (P s a) (fun s' => bellmanV P r π w (hf.1 + 1) s' -
                bellmanV P r π w' (hf.1 + 1) s') := by
            rw [dotP_sub]; ring
          rw [hsub]
          have h1 := abs_scalarReward_sub_le hr hf s a w w'
          have h2 : |dotP (P s a) (fun s' => bellmanV P r π w (hf.1 + 1) s' -
              bellmanV P r π w' (hf.1 + 1) s')| ≤ (k : ℝ) * ∑ i : Fin d, |w i - w' i| := by
            calc |∑ s' : Fin S, P s a s' * (bellmanV P r π w (hf.1 + 1) s' -
                    bellmanV P r π w' (hf.1 + 1) s')|
                ≤ ∑ s' : Fin S, |P s a s' * (bellmanV P r π w (hf.1 + 1) s' -
                    bellmanV P r π w' (hf.1 + 1) s')| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ s' : Fin S, P s a s' * ((k : ℝ) * ∑ i : Fin d, |w i - w' i|) := by
                  refine Finset.sum_le_sum fun s' _ => ?_
                  rw [abs_mul, abs_of_nonneg ((hP s a).1 s')]
                  refine mul_le_mul_of_nonneg_left ?_ ((hP s a).1 s')
                  rw [show hf.1 + 1 = H - k from hsucc]
                  exact ih (by omega) s'
              _ = (k : ℝ) * ∑ i : Fin d, |w i - w' i| := by
                  rw [← Finset.sum_mul, (hP s a).2, one_mul]
          calc |scalarReward r hf s a w - scalarReward r hf s a w' +
                dotP (P s a) (fun s' => bellmanV P r π w (hf.1 + 1) s' -
                  bellmanV P r π w' (hf.1 + 1) s')|
              ≤ |scalarReward r hf s a w - scalarReward r hf s a w'| +
                |dotP (P s a) (fun s' => bellmanV P r π w (hf.1 + 1) s' -
                  bellmanV P r π w' (hf.1 + 1) s')| := abs_add_le _ _
            _ ≤ ((k + 1 : ℕ) : ℝ) * ∑ i : Fin d, |w i - w' i| := by push_cast; linarith
      _ = ((k + 1 : ℕ) : ℝ) * ∑ i : Fin d, |w i - w' i| := by
          rw [← Finset.sum_mul, (hπ hf s).2, one_mul]

lemma bellmanVStar_lipschitz {H S A d : ℕ} (hA : 1 ≤ A)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {w w' : Fin d → ℝ} (hw : InSimplex w) (hw' : InSimplex w') :
    ∀ k ≤ H, ∀ s : Fin S,
      |bellmanVStar hA P r w (H - k) s - bellmanVStar hA P r w' (H - k) s| ≤
        (k : ℝ) * ∑ i : Fin d, |w i - w' i| := by
  intro k hk s
  rw [abs_le]
  constructor
  · have h1 := (bellmanV_bounds hA hP hr (validPolicy_detToRand (optDetPolicy hA P r w')) hw k hk s).2.1
    have h2 := bellmanV_optDetPolicy_eq_VStar hA P r w' k hk s
    have h3 := (abs_le.mp (bellmanV_lipschitz hP hr
      (validPolicy_detToRand (optDetPolicy hA P r w')) w w' k hk s)).1
    linarith
  · have h1 := (bellmanV_bounds hA hP hr (validPolicy_detToRand (optDetPolicy hA P r w)) hw' k hk s).2.1
    have h2 := bellmanV_optDetPolicy_eq_VStar hA P r w k hk s
    have h3 := (abs_le.mp (bellmanV_lipschitz hP hr
      (validPolicy_detToRand (optDetPolicy hA P r w)) w w' k hk s)).2
    linarith

-- Direct Trajectory Distribution and Expected Return (verbatim from question.json)
def trajProb {H S A : ℕ} (hH : 1 ≤ H) (P : Fin S → Fin A → Fin S → ℝ)
    (π : Fin H → Fin S → Fin A → ℝ) (x₁ : Fin S) (τ : Fin H → Fin S × Fin A) : ℝ :=
  (if (τ ⟨0, hH⟩).1 = x₁ then 1 else 0) *
  (∏ h : Fin H, π h (τ h).1 (τ h).2) *
  (∏ h : Fin (H - 1), P (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 (τ ⟨h.1 + 1, by omega⟩).1)

def trajValue {H S A d : ℕ} (hH : 1 ≤ H) (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    (π : Fin H → Fin S → Fin A → ℝ) (x₁ : Fin S) (w : Fin d → ℝ) : ℝ :=
  ∑ τ : Fin H → Fin S × Fin A,
    trajProb hH P π x₁ τ * ∑ h : Fin H, scalarReward r h (τ h).1 (τ h).2 w

lemma trajProb_nonneg {H S A : ℕ} (hH : 1 ≤ H) {P : Fin S → Fin A → Fin S → ℝ}
    (hP : ValidKernel P) {π : Fin H → Fin S → Fin A → ℝ} (hπ : ValidPolicy π)
    (x₁ : Fin S) (τ : Fin H → Fin S × Fin A) :
    0 ≤ trajProb hH P π x₁ τ := by
  dsimp [trajProb]
  apply mul_nonneg
  · apply mul_nonneg
    · split_ifs <;> norm_num
    · exact Finset.prod_nonneg fun h _ => (hπ h (τ h).1).1 (τ h).2
  · exact Finset.prod_nonneg fun h _ => (hP _ _).1 _

lemma trajProb_succ_eq {H S A : ℕ} (hH : 1 ≤ H) (P : Fin S → Fin A → Fin S → ℝ)
    (π : Fin (H + 1) → Fin S → Fin A → ℝ) (x₁ : Fin S)
    (sa : Fin S × Fin A) (τ' : Fin H → Fin S × Fin A) :
    trajProb (by omega : 1 ≤ H + 1) P π x₁ (Fin.cons (α := fun _ => Fin S × Fin A) sa τ') =
      (if sa.1 = x₁ then 1 else 0) * π 0 sa.1 sa.2 * P sa.1 sa.2 (τ' ⟨0, hH⟩).1 *
      trajProb hH P (fun h => π h.succ) (τ' ⟨0, hH⟩).1 τ' := by
  let τ : Fin (H + 1) → Fin S × Fin A := Fin.cons sa τ'
  have hpi : ∏ h : Fin (H + 1), π h (τ h).1 (τ h).2 =
      π 0 sa.1 sa.2 * ∏ h : Fin H, π h.succ (τ' h).1 (τ' h).2 := by
    rw [Fin.prod_univ_succ]; rfl
  have hPprod :
      ∏ h : Fin (H + 1 - 1),
        P (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2
          (τ ⟨h.1 + 1, by omega⟩).1 =
      P sa.1 sa.2 (τ' ⟨0, hH⟩).1 *
      ∏ h : Fin (H - 1),
        P (τ' ⟨h.1, by omega⟩).1 (τ' ⟨h.1, by omega⟩).2 (τ' ⟨h.1 + 1, by omega⟩).1 := by
    have hH' : ∃ m, H = m + 1 := ⟨H - 1, by omega⟩
    rcases hH' with ⟨m, rfl⟩
    change ∏ h : Fin (m + 1),
        P (τ ⟨h.1, by omega⟩).1 (τ ⟨h.1, by omega⟩).2 (τ ⟨h.1 + 1, by omega⟩).1 = _
    rw [Fin.prod_univ_succ]
    congr 1
  dsimp [trajProb]
  change (if (τ ⟨0, _⟩).1 = x₁ then 1 else 0) * (∏ h : Fin (H + 1), π h (τ h).1 (τ h).2) *
      (∏ h : Fin (H + 1 - 1), P (τ ⟨h.1, _⟩).1 (τ ⟨h.1, _⟩).2 (τ ⟨h.1 + 1, _⟩).1) = _
  rw [hpi, hPprod]
  have h0 : τ ⟨0, by omega⟩ = sa := rfl
  rw [h0]
  have hself : (if (τ' ⟨0, hH⟩).1 = (τ' ⟨0, hH⟩).1 then (1 : ℝ) else 0) = 1 := if_pos rfl
  rw [hself]
  ring

lemma sum_trajProb_eq_one :
    ∀ {H S A : ℕ} (hH : 1 ≤ H) {P : Fin S → Fin A → Fin S → ℝ}, ValidKernel P →
    ∀ {π : Fin H → Fin S → Fin A → ℝ}, ValidPolicy π →
    ∀ x₁ : Fin S, ∑ τ : Fin H → Fin S × Fin A, trajProb hH P π x₁ τ = 1 := by
  intro H
  induction H with
  | zero => intro _ _ hH; omega
  | succ H ih =>
    intro S A _ P hP π hπ x₁
    rcases H with _ | H
    · let e : (Fin 1 → Fin S × Fin A) ≃ Fin S × Fin A :=
        { toFun := fun τ => τ 0
          invFun := fun sa _ => sa
          left_inv := fun τ => funext fun i => by fin_cases i; rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e.symm]
      have hterm : ∀ sa : Fin S × Fin A,
          trajProb (by omega : 1 ≤ 1) P π x₁ (e.symm sa) =
            (if sa.1 = x₁ then 1 else 0) * π 0 sa.1 sa.2 := by
        intro sa
        dsimp [trajProb, e]
        rw [Fin.prod_univ_one]
        have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
        rw [hempty, Finset.prod_empty, mul_one]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (hπ 0 x₁).2
    · have hH1 : 1 ≤ H + 1 := by omega
      rw [← (Fin.consEquiv (fun _ : Fin (H + 2) => Fin S × Fin A)).sum_comp]
      rw [Fintype.sum_prod_type]
      change ∑ sa : Fin S × Fin A, ∑ τ' : Fin (H + 1) → Fin S × Fin A,
        trajProb (by omega : 1 ≤ H + 2) P π x₁ (Fin.cons sa τ') = 1
      simp_rw [trajProb_succ_eq hH1]
      have hπ' : ValidPolicy (fun h : Fin (H + 1) => π h.succ) := fun h s => hπ h.succ s
      have hinner : ∀ sa : Fin S × Fin A,
          ∑ τ' : Fin (H + 1) → Fin S × Fin A,
            (if sa.1 = x₁ then (1 : ℝ) else 0) * π 0 sa.1 sa.2 * P sa.1 sa.2 (τ' ⟨0, hH1⟩).1 *
            trajProb hH1 P (fun h => π h.succ) (τ' ⟨0, hH1⟩).1 τ' =
          (if sa.1 = x₁ then (1 : ℝ) else 0) * π 0 sa.1 sa.2 := by
        intro sa
        have hfact : ∀ τ' : Fin (H + 1) → Fin S × Fin A,
            P sa.1 sa.2 (τ' ⟨0, hH1⟩).1 *
              trajProb hH1 P (fun h => π h.succ) (τ' ⟨0, hH1⟩).1 τ' =
            ∑ s₁ : Fin S, P sa.1 sa.2 s₁ *
              trajProb hH1 P (fun h => π h.succ) s₁ τ' := by
          intro τ'
          rw [Finset.sum_eq_single (τ' ⟨0, hH1⟩).1]
          · intro s₁ _ hne
            have hz : trajProb hH1 P (fun h => π h.succ) s₁ τ' = 0 := by
              dsimp [trajProb]
              rw [if_neg (Ne.symm (show s₁ ≠ (τ' 0).1 from hne))]; ring
            rw [hz, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        simp_rw [hfact]
        rw [Finset.sum_comm]
        have hsum1 : ∑ s₁ : Fin S, ∑ τ' : Fin (H + 1) → Fin S × Fin A,
            P sa.1 sa.2 s₁ * trajProb hH1 P (fun h => π h.succ) s₁ τ' = 1 := by
          simp_rw [← Finset.mul_sum, ih hH1 hP hπ']
          simp [(hP sa.1 sa.2).2]
        rw [hsum1, mul_one]
      simp_rw [hinner]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (hπ 0 x₁).2

lemma bellmanV_shift_eq {H S A d : ℕ} (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin (H + 1) → Fin S → Fin A → Fin d → ℝ)
    (π : Fin (H + 1) → Fin S → Fin A → ℝ) (w : Fin d → ℝ) :
    ∀ k ≤ H, ∀ s : Fin S,
      bellmanV P (fun h => r h.succ) (fun h => π h.succ) w (H - k) s =
        bellmanV P r π w (H + 1 - k) s := by
  intro k
  induction k with
  | zero =>
    intro _ s
    simp [bellmanV_eq_zero]
  | succ k ih =>
    intro hk s
    have hlt1 : H - (k + 1) < H := by omega
    have hlt2 : H + 1 - (k + 1) < H + 1 := by omega
    let f1 : Fin H := ⟨H - (k + 1), hlt1⟩
    let f2 : Fin (H + 1) := ⟨H + 1 - (k + 1), hlt2⟩
    have hf2 : f2 = f1.succ := by ext; simp [f1, f2]; omega
    rw [show H - (k + 1) = f1.1 from rfl, show H + 1 - (k + 1) = f2.1 from rfl]
    rw [bellmanV_eq_step, bellmanV_eq_step, hf2]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [bellmanQ]
    have hnext : bellmanV P (fun h => r h.succ) (fun h => π h.succ) w (f1.1 + 1) =
        bellmanV P r π w (f1.succ.1 + 1) := by
      ext s'
      have he1 : f1.1 + 1 = H - k := by dsimp [f1]; omega
      have he2 : f1.succ.1 + 1 = H + 1 - k := by dsimp [f1]; omega
      rw [he1, he2]
      exact ih (by omega) s'
    rw [hnext]
    rfl

lemma trajValue_eq_bellmanV :
    ∀ {H S A d : ℕ} (hH : 1 ≤ H) {P : Fin S → Fin A → Fin S → ℝ}, ValidKernel P →
    ∀ (r : Fin H → Fin S → Fin A → Fin d → ℝ)
      {π : Fin H → Fin S → Fin A → ℝ}, ValidPolicy π →
    ∀ (x₁ : Fin S) (w : Fin d → ℝ),
      trajValue hH P r π x₁ w = bellmanV P r π w 0 x₁ := by
  intro H
  induction H with
  | zero => intro _ _ _ hH; omega
  | succ H ih =>
    intro S A d _ P hP r π hπ x₁ w
    rcases H with _ | H
    · let e : (Fin 1 → Fin S × Fin A) ≃ Fin S × Fin A :=
        { toFun := fun τ => τ 0
          invFun := fun sa _ => sa
          left_inv := fun τ => funext fun i => by fin_cases i; rfl
          right_inv := fun _ => rfl }
      dsimp [trajValue]
      rw [← Equiv.sum_comp e.symm]
      have hterm : ∀ sa : Fin S × Fin A,
          trajProb (by omega : 1 ≤ 1) P π x₁ (e.symm sa) *
            ∑ h : Fin 1, scalarReward r h (e.symm sa h).1 (e.symm sa h).2 w =
          (if sa.1 = x₁ then 1 else 0) * π 0 sa.1 sa.2 * scalarReward r 0 sa.1 sa.2 w := by
        intro sa
        dsimp [trajProb, e]
        rw [Fin.prod_univ_one, Fin.sum_univ_one]
        have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
        rw [hempty, Finset.prod_empty, mul_one]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [bellmanV_eq_step P r π w ⟨0, by omega⟩ x₁]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [bellmanQ]
      have hz : dotP (P x₁ a) (bellmanV P r π w 1) = 0 := by
        dsimp [dotP]
        refine Finset.sum_eq_zero fun s' _ => ?_
        rw [bellmanV_eq_zero P r π w (le_refl 1) s', mul_zero]
      rw [hz, add_zero]
    · have hH1 : 1 ≤ H + 1 := by omega
      dsimp [trajValue]
      rw [← (Fin.consEquiv (fun _ : Fin (H + 2) => Fin S × Fin A)).sum_comp]
      rw [Fintype.sum_prod_type]
      have hcons : ∀ sa τ',
          (Fin.consEquiv (fun _ : Fin (H + 2) => Fin S × Fin A)) (sa, τ') =
            Fin.cons (α := fun _ => Fin S × Fin A) sa τ' := fun _ _ => rfl
      have hsum1 : ∀ sa τ',
          ∑ h : Fin (H + 2),
            scalarReward r h (Fin.cons (α := fun _ => Fin S × Fin A) sa τ' h).1
              (Fin.cons (α := fun _ => Fin S × Fin A) sa τ' h).2 w =
          scalarReward r 0 sa.1 sa.2 w +
            ∑ h : Fin (H + 1), scalarReward r h.succ (τ' h).1 (τ' h).2 w := by
        intro sa τ'
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      simp_rw [hcons, trajProb_succ_eq hH1, hsum1]
      have hπ' : ValidPolicy (fun h : Fin (H + 1) => π h.succ) := fun h s => hπ h.succ s
      have hinner : ∀ sa : Fin S × Fin A,
          ∑ τ' : Fin (H + 1) → Fin S × Fin A,
            (if sa.1 = x₁ then (1 : ℝ) else 0) * π 0 sa.1 sa.2 * P sa.1 sa.2 (τ' ⟨0, hH1⟩).1 *
            trajProb hH1 P (fun h => π h.succ) (τ' ⟨0, hH1⟩).1 τ' *
            (scalarReward r 0 sa.1 sa.2 w +
              ∑ h : Fin (H + 1), scalarReward r h.succ (τ' h).1 (τ' h).2 w) =
          (if sa.1 = x₁ then (1 : ℝ) else 0) * π 0 sa.1 sa.2 *
            (scalarReward r 0 sa.1 sa.2 w + dotP (P sa.1 sa.2) (bellmanV P r π w 1)) := by
        intro sa
        have hfact : ∀ τ' : Fin (H + 1) → Fin S × Fin A,
            P sa.1 sa.2 (τ' ⟨0, hH1⟩).1 *
              trajProb hH1 P (fun h => π h.succ) (τ' ⟨0, hH1⟩).1 τ' =
            ∑ s₁ : Fin S, P sa.1 sa.2 s₁ *
              trajProb hH1 P (fun h => π h.succ) s₁ τ' := by
          intro τ'
          rw [Finset.sum_eq_single (τ' ⟨0, hH1⟩).1]
          · intro s₁ _ hne
            have hz : trajProb hH1 P (fun h => π h.succ) s₁ τ' = 0 := by
              dsimp [trajProb]
              rw [if_neg (Ne.symm (show s₁ ≠ (τ' 0).1 from hne))]; ring
            rw [hz, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hrew : ∀ τ' : Fin (H + 1) → Fin S × Fin A,
            (if sa.1 = x₁ then (1 : ℝ) else 0) * π 0 sa.1 sa.2 * P sa.1 sa.2 (τ' ⟨0, hH1⟩).1 *
              trajProb hH1 P (fun h => π h.succ) (τ' ⟨0, hH1⟩).1 τ' *
              (scalarReward r 0 sa.1 sa.2 w +
                ∑ h : Fin (H + 1), scalarReward r h.succ (τ' h).1 (τ' h).2 w) =
            ((if sa.1 = x₁ then (1 : ℝ) else 0) * π 0 sa.1 sa.2) *
              (∑ s₁ : Fin S, P sa.1 sa.2 s₁ *
                (trajProb hH1 P (fun h => π h.succ) s₁ τ' * scalarReward r 0 sa.1 sa.2 w +
                 trajProb hH1 P (fun h => π h.succ) s₁ τ' *
                   ∑ h : Fin (H + 1), scalarReward r h.succ (τ' h).1 (τ' h).2 w)) := by
          intro τ'
          have := hfact τ'
          calc (if sa.1 = x₁ then (1 : ℝ) else 0) * π 0 sa.1 sa.2 * P sa.1 sa.2 (τ' ⟨0, hH1⟩).1 *
                trajProb hH1 P (fun h => π h.succ) (τ' ⟨0, hH1⟩).1 τ' *
                (scalarReward r 0 sa.1 sa.2 w +
                  ∑ h : Fin (H + 1), scalarReward r h.succ (τ' h).1 (τ' h).2 w)
              = ((if sa.1 = x₁ then (1 : ℝ) else 0) * π 0 sa.1 sa.2) *
                ((P sa.1 sa.2 (τ' ⟨0, hH1⟩).1 *
                  trajProb hH1 P (fun h => π h.succ) (τ' ⟨0, hH1⟩).1 τ') *
                (scalarReward r 0 sa.1 sa.2 w +
                  ∑ h : Fin (H + 1), scalarReward r h.succ (τ' h).1 (τ' h).2 w)) := by ring
            _ = ((if sa.1 = x₁ then (1 : ℝ) else 0) * π 0 sa.1 sa.2) *
                ((∑ s₁ : Fin S, P sa.1 sa.2 s₁ *
                  trajProb hH1 P (fun h => π h.succ) s₁ τ') *
                (scalarReward r 0 sa.1 sa.2 w +
                  ∑ h : Fin (H + 1), scalarReward r h.succ (τ' h).1 (τ' h).2 w)) := by rw [this]
            _ = _ := by
                congr 1
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun s₁ _ => ?_
                ring
        simp_rw [hrew]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        have hpart : ∀ s₁ : Fin S,
            ∑ τ' : Fin (H + 1) → Fin S × Fin A,
              P sa.1 sa.2 s₁ *
                (trajProb hH1 P (fun h => π h.succ) s₁ τ' * scalarReward r 0 sa.1 sa.2 w +
                 trajProb hH1 P (fun h => π h.succ) s₁ τ' *
                   ∑ h : Fin (H + 1), scalarReward r h.succ (τ' h).1 (τ' h).2 w) =
            P sa.1 sa.2 s₁ * scalarReward r 0 sa.1 sa.2 w +
            P sa.1 sa.2 s₁ * bellmanV P r π w 1 s₁ := by
          intro s₁
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
          rw [sum_trajProb_eq_one hH1 hP hπ' s₁, one_mul]
          have htv : ∑ τ' : Fin (H + 1) → Fin S × Fin A,
              trajProb hH1 P (fun h => π h.succ) s₁ τ' *
                ∑ h : Fin (H + 1), scalarReward r h.succ (τ' h).1 (τ' h).2 w =
              bellmanV P r π w 1 s₁ := by
            have h1 := ih hH1 hP (fun h => r h.succ) hπ' s₁ w
            have h2 := bellmanV_shift_eq P r π w (H + 1) (le_refl _) s₁
            simp only [Nat.sub_self, Nat.add_sub_cancel_left] at h2
            dsimp [trajValue] at h1
            exact h1.trans h2
          rw [htv, mul_add]
        simp_rw [hpart]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, (hP sa.1 sa.2).2, one_mul]
        rfl
      trans ∑ sa : Fin S × Fin A,
          (if sa.1 = x₁ then (1 : ℝ) else 0) * π 0 sa.1 sa.2 *
            (scalarReward r 0 sa.1 sa.2 w + dotP (P sa.1 sa.2) (bellmanV P r π w 1))
      · refine Finset.sum_congr rfl fun sa _ => hinner sa
      · rw [Fintype.sum_prod_type]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [bellmanV_eq_step P r π w ⟨0, by omega⟩ x₁]
        rfl

-- ============================================================================
-- Section 4: Simplex Grid (Lemma 3) and Hypercube Grid (Lemma 4)
-- ============================================================================

def simplexGrid (d M : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range (M + 1))).filter
    (fun z => ∑ i : Fin d, z i = M)

lemma simplexGrid_card_le (d M : ℕ) :
    (simplexGrid d M).card ≤ (M + 1) ^ d := by
  calc (simplexGrid d M).card
      ≤ (Fintype.piFinset (fun _ : Fin d => Finset.range (M + 1))).card :=
        Finset.card_filter_le _ _
    _ = (M + 1) ^ d := by simp [Fintype.card_piFinset]

lemma simplexGrid_nonempty {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    (simplexGrid d M).Nonempty := by
  refine ⟨fun i => if i = ⟨0, hd⟩ then M else 0, ?_⟩
  simp only [simplexGrid, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · intro i; split_ifs <;> omega
  · simp

def gridPoint {d : ℕ} (M : ℕ) (z : Fin d → ℕ) : Fin d → ℝ :=
  fun i => (z i : ℝ) / (M : ℝ)

lemma inSimplex_gridPoint {d M : ℕ} (hM : 1 ≤ M) {z : Fin d → ℕ} (hz : z ∈ simplexGrid d M) :
    InSimplex (gridPoint M z) := by
  simp only [simplexGrid, Finset.mem_filter] at hz
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  constructor
  · intro i; dsimp [gridPoint]; positivity
  · simp only [gridPoint, div_eq_mul_inv, ← Finset.sum_mul]
    have hsum : (∑ i : Fin d, (z i : ℝ)) = (M : ℝ) := by exact_mod_cast hz.2
    rw [hsum, mul_inv_cancel₀ hMpos.ne']

def simplexRound {d : ℕ} (M : ℕ) (w : Fin d → ℝ) : Fin d → ℕ :=
  let z0 : Fin d → ℕ := fun i => Nat.floor ((M : ℝ) * w i)
  let rem : Fin d → ℝ := fun i => (M : ℝ) * w i - (z0 i : ℝ)
  let R : ℕ := M - ∑ i : Fin d, z0 i
  let Splus : Finset (Fin d) := Finset.univ.filter (fun i => 0 < rem i)
  if hR : R ≤ Splus.card then
    let I : Finset (Fin d) :=
      (Finset.univ : Finset (Fin R)).image
        (fun k => (Splus.orderEmbOfFin rfl) ⟨k.1, by omega⟩)
    fun i => z0 i + if i ∈ I then 1 else 0
  else z0

lemma simplexRound_spec {d M : ℕ} (hM : 1 ≤ M) {w : Fin d → ℝ} (hw : InSimplex w) :
    simplexRound M w ∈ simplexGrid d M ∧
    ∑ i : Fin d, |w i - gridPoint M (simplexRound M w) i| ≤ (d : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  set z0 : Fin d → ℕ := fun i => Nat.floor ((M : ℝ) * w i)
  set rem : Fin d → ℝ := fun i => (M : ℝ) * w i - (z0 i : ℝ)
  set R : ℕ := M - ∑ i : Fin d, z0 i
  set Splus : Finset (Fin d) := Finset.univ.filter (fun i => 0 < rem i)
  have hrem0 : ∀ i, 0 ≤ rem i := fun i => by
    dsimp [rem, z0]; linarith [Nat.floor_le (mul_nonneg hMpos.le (hw.1 i))]
  have hrem1 : ∀ i, rem i < 1 := fun i => by
    dsimp [rem, z0]; linarith [Nat.lt_floor_add_one ((M : ℝ) * w i)]
  have hsum_Mw : ∑ i : Fin d, (M : ℝ) * w i = (M : ℝ) := by
    rw [← Finset.mul_sum, hw.2, mul_one]
  have hsum_z0_le : ∑ i : Fin d, z0 i ≤ M := by
    have h1 : (∑ i : Fin d, (z0 i : ℝ)) ≤ (M : ℝ) := by
      calc (∑ i : Fin d, (z0 i : ℝ))
          ≤ ∑ i : Fin d, (M : ℝ) * w i :=
            Finset.sum_le_sum fun i _ => Nat.floor_le (mul_nonneg hMpos.le (hw.1 i))
        _ = (M : ℝ) := hsum_Mw
    exact_mod_cast h1
  have hR_real : (R : ℝ) = ∑ i : Fin d, rem i := by
    have hsub : (R : ℝ) = (M : ℝ) - ∑ i : Fin d, (z0 i : ℝ) := by
      dsimp [R]; rw [Nat.cast_sub hsum_z0_le]; push_cast; rfl
    rw [hsub, ← hsum_Mw, ← Finset.sum_sub_distrib]
  have hR_le_card : R ≤ Splus.card := by
    rcases Nat.eq_zero_or_pos R with hR0 | hRpos
    · omega
    · have hsum_sp : ∑ i : Fin d, rem i = ∑ i ∈ Splus, rem i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ Splus)
        intro i _ hi
        simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        linarith [hrem0 i]
      have hlt : (R : ℝ) < (Splus.card : ℝ) := by
        rw [hR_real, hsum_sp]
        have hne : Splus.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, Finset.sum_empty] at hsum_sp
          have hRposR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hRpos
          linarith
        calc ∑ i ∈ Splus, rem i
            < ∑ _i ∈ Splus, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hrem1 i)
          _ = (Splus.card : ℝ) := by simp
      have hlt_nat : R < Splus.card := by exact_mod_cast hlt
      omega
  set I : Finset (Fin d) :=
    (Finset.univ : Finset (Fin R)).image
      (fun k => (Splus.orderEmbOfFin rfl) ⟨k.1, by omega⟩)
  have hI_sub : I ⊆ Splus := by
    intro i hi
    simp only [I, Finset.mem_image, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨k, rfl⟩
    exact Finset.orderEmbOfFin_mem Splus rfl ⟨k.1, by omega⟩
  have hI_card : I.card = R := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro k1 k2 h
      have h' := (Splus.orderEmbOfFin rfl).injective h
      exact Fin.ext (Fin.mk.inj h')
  have hdef : simplexRound M w = fun i => z0 i + if i ∈ I then 1 else 0 := by
    dsimp [simplexRound]
    rw [dif_pos hR_le_card]
  rw [hdef]
  have hsum_z : ∑ i : Fin d, (z0 i + if i ∈ I then 1 else 0) = M := by
    rw [Finset.sum_add_distrib]
    have hcard_sum : ∑ i : Fin d, (if i ∈ I then 1 else 0) = R := by
      simp [hI_card]
    rw [hcard_sum]
    dsimp [R]
    omega
  constructor
  · simp only [simplexGrid, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun i => ?_, hsum_z⟩
    have hle : z0 i + (if i ∈ I then 1 else 0) ≤
        ∑ j : Fin d, (z0 j + if j ∈ I then 1 else 0) :=
      Finset.single_le_sum (f := fun j => z0 j + if j ∈ I then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · calc ∑ i : Fin d, |w i - gridPoint M (fun j => z0 j + if j ∈ I then 1 else 0) i|
        = ∑ i : Fin d, |(M : ℝ) * w i - ((z0 i + if i ∈ I then 1 else 0 : ℕ) : ℝ)| / (M : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [gridPoint]
          have hrew : w i - ((z0 i + if i ∈ I then 1 else 0 : ℕ) : ℝ) / (M : ℝ) =
              ((M : ℝ) * w i - ((z0 i + if i ∈ I then 1 else 0 : ℕ) : ℝ)) / (M : ℝ) := by
            field_simp [hMpos.ne']
          rw [hrew, abs_div, abs_of_pos hMpos]
      _ = (∑ i : Fin d, |(M : ℝ) * w i - ((z0 i + if i ∈ I then 1 else 0 : ℕ) : ℝ)|) / (M : ℝ) := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      _ ≤ (∑ _i : Fin d, (1 : ℝ)) / (M : ℝ) := by
          apply div_le_div_of_nonneg_right _ hMpos.le
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : i ∈ I
          · simp only [hi, ↓reduceIte, Nat.cast_add, Nat.cast_one]
            have hsp : i ∈ Splus := hI_sub hi
            simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and] at hsp
            have h1 := hrem1 i
            rw [abs_le]
            dsimp [rem] at hsp h1
            constructor <;> linarith
          · simp only [hi, ↓reduceIte, add_zero]
            have h0 := hrem0 i
            have h1 := hrem1 i
            rw [abs_le]
            dsimp [rem] at h0 h1
            constructor <;> linarith
      _ = (d : ℝ) / (M : ℝ) := by simp

def boxGrid (S mV : ℕ) : Finset (Fin S → ℕ) :=
  Fintype.piFinset (fun _ : Fin S => Finset.range (mV + 1))

lemma boxGrid_card (S mV : ℕ) : (boxGrid S mV).card = (mV + 1) ^ S := by
  simp [boxGrid, Fintype.card_piFinset]

def boxPoint {S : ℕ} (H : ℝ) (mV : ℕ) (z : Fin S → ℕ) : Fin S → ℝ :=
  fun s => H / (mV : ℝ) * (z s : ℝ)

lemma boxApprox_exists {S : ℕ} {H ζ : ℝ} (hH : 0 < H) (hζ : 0 < ζ)
    (mV : ℕ) (hmV : H / ζ ≤ (mV : ℝ))
    {u : Fin S → ℝ} (hu0 : ∀ s, 0 ≤ u s) (huH : ∀ s, u s ≤ H) :
    ∃ z ∈ boxGrid S mV, ∀ s : Fin S,
      0 ≤ boxPoint H mV z s ∧ boxPoint H mV z s ≤ H ∧ |u s - boxPoint H mV z s| ≤ ζ := by
  have hmV_pos : (0 : ℝ) < (mV : ℝ) := lt_of_lt_of_le (div_pos hH hζ) hmV
  let z : Fin S → ℕ := fun s => Nat.floor ((mV : ℝ) * u s / H)
  refine ⟨z, ?_, ?_⟩
  · simp only [boxGrid, Fintype.mem_piFinset, Finset.mem_range]
    intro s
    have hle : (z s : ℝ) ≤ (mV : ℝ) := by
      calc (z s : ℝ) ≤ (mV : ℝ) * u s / H :=
            Nat.floor_le (div_nonneg (mul_nonneg hmV_pos.le (hu0 s)) hH.le)
        _ ≤ (mV : ℝ) * H / H :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (huH s) hmV_pos.le) hH.le
        _ = (mV : ℝ) := mul_div_cancel_right₀ _ hH.ne'
    have hle_nat : z s ≤ mV := by exact_mod_cast hle
    omega
  · intro s
    have h0 : 0 ≤ boxPoint H mV z s := by dsimp [boxPoint]; positivity
    have hle_u : boxPoint H mV z s ≤ u s := by
      dsimp [boxPoint, z]
      have hf := Nat.floor_le (div_nonneg (mul_nonneg hmV_pos.le (hu0 s)) hH.le)
      calc H / (mV : ℝ) * (Nat.floor ((mV : ℝ) * u s / H) : ℝ)
          ≤ H / (mV : ℝ) * ((mV : ℝ) * u s / H) :=
            mul_le_mul_of_nonneg_left hf (div_nonneg hH.le hmV_pos.le)
        _ = u s := by field_simp [hmV_pos.ne', hH.ne']
    have hgap : u s - boxPoint H mV z s ≤ H / (mV : ℝ) := by
      dsimp [boxPoint, z]
      have hf := Nat.lt_floor_add_one ((mV : ℝ) * u s / H)
      have hmul := mul_le_mul_of_nonneg_left hf.le (div_nonneg hH.le hmV_pos.le)
      have hlhs : H / (mV : ℝ) * ((mV : ℝ) * u s / H) = u s := by field_simp [hmV_pos.ne', hH.ne']
      rw [hlhs, mul_add, mul_one] at hmul
      linarith
    have hHmV : H / (mV : ℝ) ≤ ζ := by
      rw [div_le_iff₀ hmV_pos]
      have := (div_le_iff₀ hζ).mp hmV
      linarith
    refine ⟨h0, hle_u.trans (huH s), ?_⟩
    rw [abs_of_nonneg (by linarith)]
    linarith

-- ============================================================================
-- Section 5: Prefix Probability Space, Ville's Inequality (Lemma 5),
--            and Anytime Martingale Bernstein (Lemma 6)
-- ============================================================================

abbrev Pref (S t : ℕ) := Fin t → Fin S

def truncPref {S T t : ℕ} (ht : t ≤ T) (ω : Pref S T) : Pref S t :=
  fun i => ω ⟨i.1, by omega⟩

def snocPref {S t : ℕ} (pre : Pref S t) (s : Fin S) : Pref S (t + 1) :=
  Fin.snoc pre s

lemma truncPref_snocPref {S t : ℕ} (pre : Pref S t) (s : Fin S) :
    truncPref (Nat.le_succ t) (snocPref pre s) = pre := by
  ext i
  simp [truncPref, snocPref, Fin.snoc]

lemma snocPref_last {S t : ℕ} (pre : Pref S t) (s : Fin S) :
    snocPref pre s ⟨t, Nat.lt_succ_self t⟩ = s := by
  simp [snocPref, Fin.snoc]

lemma snocPref_truncPref_last {S t : ℕ} (pre' : Pref S (t + 1)) :
    snocPref (truncPref (Nat.le_succ t) pre') (pre' ⟨t, Nat.lt_succ_self t⟩) = pre' := by
  ext i
  by_cases hi : i.1 < t
  · simp [snocPref, truncPref, Fin.snoc, hi]
  · have heq : i = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext (by dsimp; omega)
    subst heq
    simp [snocPref, Fin.snoc]

def snocEquiv (S t : ℕ) : (Pref S t × Fin S) ≃ Pref S (t + 1) where
  toFun p := snocPref p.1 p.2
  invFun pre' := (truncPref (Nat.le_succ t) pre', pre' ⟨t, Nat.lt_succ_self t⟩)
  left_inv p := Prod.ext (truncPref_snocPref p.1 p.2) (snocPref_last p.1 p.2)
  right_inv pre' := snocPref_truncPref_last pre'

def ValidStepKernel {S T : ℕ} (Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ) : Prop :=
  ∀ (t : Fin T) (pre : Pref S t.1),
    (∀ s', 0 ≤ Kstep t pre s') ∧ ∑ s' : Fin S, Kstep t pre s' = 1

def prefProb {S T : ℕ} (Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ)
    (t : ℕ) (ht : t ≤ T) (pre : Pref S t) : ℝ :=
  ∏ i : Fin t, Kstep ⟨i.1, lt_of_lt_of_le i.2 ht⟩ (truncPref (le_of_lt i.2) pre) (pre i)

def fullProb {S T : ℕ} (Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ) (ω : Pref S T) : ℝ :=
  prefProb Kstep T (le_refl T) ω

def probEvent {S T : ℕ} (Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ)
    (E : Pref S T → Prop) : ℝ :=
  ∑ ω : Pref S T, if E ω then fullProb Kstep ω else 0

def expectVal {S T : ℕ} (Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ)
    (f : Pref S T → ℝ) : ℝ :=
  ∑ ω : Pref S T, fullProb Kstep ω * f ω

lemma prefProb_zero {S T : ℕ} (Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ)
    (pre : Pref S 0) :
    prefProb Kstep 0 (Nat.zero_le T) pre = 1 := by
  simp [prefProb]

lemma prefProb_succ {S T : ℕ} (Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ)
    {t : ℕ} (ht : t + 1 ≤ T) (pre : Pref S t) (s : Fin S) :
    prefProb Kstep (t + 1) ht (snocPref pre s) =
      prefProb Kstep t (by omega) pre * Kstep ⟨t, by omega⟩ pre s := by
  dsimp [prefProb]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have htr : truncPref (by omega : i.1 ≤ t + 1) (snocPref pre s) =
        truncPref (by omega : i.1 ≤ t) pre := by
      ext j
      simp [truncPref, snocPref, Fin.snoc, show j.1 < t by omega]
    have hpt : snocPref pre s i.castSucc = pre i := by
      simp [snocPref, Fin.snoc, i.2]
    rw [htr, hpt]
    rfl
  · have htr : truncPref (le_of_lt (Fin.last t).2) (snocPref pre s) = pre :=
      truncPref_snocPref pre s
    have hpt : snocPref pre s (Fin.last t) = s := snocPref_last pre s
    change Kstep ⟨t, by omega⟩ (truncPref (le_of_lt (Fin.last t).2) (snocPref pre s))
      (snocPref pre s (Fin.last t)) = Kstep ⟨t, by omega⟩ pre s
    rw [htr, hpt]

lemma prefProb_nonneg {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}
    (hK : ValidStepKernel Kstep) (t : ℕ) (ht : t ≤ T) (pre : Pref S t) :
    0 ≤ prefProb Kstep t ht pre :=
  Finset.prod_nonneg fun i _ => (hK ⟨i.1, by omega⟩ _).1 _

lemma expect_step_split {S T : ℕ} (Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ)
    {t : ℕ} (ht : t + 1 ≤ T) (f : Pref S (t + 1) → ℝ) :
    ∑ pre' : Pref S (t + 1), prefProb Kstep (t + 1) ht pre' * f pre' =
      ∑ pre : Pref S t, prefProb Kstep t (by omega) pre *
        ∑ s : Fin S, Kstep ⟨t, by omega⟩ pre s * f (snocPref pre s) := by
  rw [← (snocEquiv S t).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pre _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [snocEquiv, Equiv.coe_fn_mk, prefProb_succ]
  ring

lemma sum_prefProb_eq_one {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}
    (hK : ValidStepKernel Kstep) :
    ∀ (t : ℕ) (ht : t ≤ T), ∑ pre : Pref S t, prefProb Kstep t ht pre = 1 := by
  intro t
  induction t with
  | zero =>
    intro ht
    have hcard : (Finset.univ : Finset (Pref S 0)).card = 1 := by simp
    simp [prefProb_zero]
  | succ t ih =>
    intro ht
    have h := expect_step_split Kstep ht (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h]
    have h1 : ∀ pre : Pref S t, ∑ s : Fin S, Kstep ⟨t, by omega⟩ pre s = 1 :=
      fun pre => (hK ⟨t, by omega⟩ pre).2
    simp_rw [h1, mul_one]
    exact ih (by omega)

lemma expect_trunc_eq_pref {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}
    (hK : ValidStepKernel Kstep) :
    ∀ {t u : ℕ} (htu : t ≤ u) (hu : u ≤ T) (f : Pref S t → ℝ),
      ∑ pre : Pref S u, prefProb Kstep u hu pre * f (truncPref htu pre) =
        ∑ pre : Pref S t, prefProb Kstep t (by omega) pre * f pre := by
  intro t u
  induction u with
  | zero =>
    intro htu hu f
    obtain rfl : t = 0 := by omega
    rfl
  | succ u ih =>
    intro htu hu f
    rcases Nat.eq_or_lt_of_le htu with rfl | hlt
    · rfl
    · rw [expect_step_split Kstep hu]
      have hinner : ∀ pre : Pref S u,
          ∑ s : Fin S, Kstep ⟨u, by omega⟩ pre s * f (truncPref htu (snocPref pre s)) =
            f (truncPref (by omega) pre) := by
        intro pre
        have htr : ∀ s : Fin S, truncPref htu (snocPref pre s) = truncPref (by omega) pre := by
          intro s; ext i
          simp [truncPref, snocPref, Fin.snoc, show i.1 < u by omega]
        simp_rw [htr, ← Finset.sum_mul, (hK ⟨u, by omega⟩ pre).2, one_mul]
      simp_rw [hinner]
      exact ih (by omega) (by omega) f

lemma probEvent_nonneg {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}
    (hK : ValidStepKernel Kstep) (E : Pref S T → Prop) :
    0 ≤ probEvent Kstep E := by
  dsimp [probEvent]
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact prefProb_nonneg hK T (le_refl T) ω
  · exact le_rfl

lemma probEvent_le_one {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}
    (hK : ValidStepKernel Kstep) (E : Pref S T → Prop) :
    probEvent Kstep E ≤ 1 := by
  calc probEvent Kstep E
      ≤ ∑ ω : Pref S T, fullProb Kstep ω := by
        dsimp [probEvent]
        refine Finset.sum_le_sum fun ω _ => ?_
        split_ifs
        · exact le_rfl
        · exact prefProb_nonneg hK T (le_refl T) ω
    _ = 1 := sum_prefProb_eq_one hK T (le_refl T)

lemma probEvent_compl {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}
    (hK : ValidStepKernel Kstep) (E : Pref S T → Prop) :
    probEvent Kstep E + probEvent Kstep (fun ω => ¬ E ω) = 1 := by
  dsimp [probEvent]
  rw [← Finset.sum_add_distrib]
  trans ∑ ω : Pref S T, fullProb Kstep ω
  · refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hE : E ω
    · rw [if_pos hE, if_neg (not_not.mpr hE), add_zero]
    · rw [if_neg hE, if_pos hE, zero_add]
  · exact sum_prefProb_eq_one hK T (le_refl T)

lemma probEvent_mono {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}
    (hK : ValidStepKernel Kstep) {E1 E2 : Pref S T → Prop} (himp : ∀ ω, E1 ω → E2 ω) :
    probEvent Kstep E1 ≤ probEvent Kstep E2 := by
  dsimp [probEvent]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h1 : E1 ω
  · rw [if_pos h1, if_pos (himp ω h1)]
  · rw [if_neg h1]
    split_ifs
    · exact prefProb_nonneg hK T (le_refl T) ω
    · exact le_rfl

lemma probEvent_or_le {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}
    (hK : ValidStepKernel Kstep) (E1 E2 : Pref S T → Prop) :
    probEvent Kstep (fun ω => E1 ω ∨ E2 ω) ≤ probEvent Kstep E1 + probEvent Kstep E2 := by
  dsimp [probEvent]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hp : 0 ≤ fullProb Kstep ω := prefProb_nonneg hK T (le_refl T) ω
  by_cases h1 : E1 ω
  · rw [if_pos (Or.inl h1), if_pos h1]
    split_ifs <;> linarith
  · by_cases h2 : E2 ω
    · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]; linarith
    · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2]; linarith

lemma probEvent_exists_le {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}
    (hK : ValidStepKernel Kstep) {ι : Type*} (s : Finset ι) (E : ι → Pref S T → Prop) :
    probEvent Kstep (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, probEvent Kstep (E i) := by
  dsimp [probEvent]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hp : 0 ≤ fullProb Kstep ω := prefProb_nonneg hK T (le_refl T) ω
  by_cases hex : ∃ i ∈ s, E i ω
  · rw [if_pos hex]
    rcases hex with ⟨i, his, hEi⟩
    calc fullProb Kstep ω
        = (if E i ω then fullProb Kstep ω else 0) := (if_pos hEi).symm
      _ ≤ ∑ j ∈ s, (if E j ω then fullProb Kstep ω else 0) :=
          Finset.single_le_sum (f := fun j => if E j ω then fullProb Kstep ω else 0)
            (fun j _ => by by_cases h : E j ω <;> simp [h, hp]) his
  · rw [if_neg hex]
    refine Finset.sum_nonneg fun j _ => by by_cases h : E j ω <;> simp [h, hp]

lemma markov_ineq {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}
    (hK : ValidStepKernel Kstep) {f : Pref S T → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    {α : ℝ} (hα : 0 < α) :
    probEvent Kstep (fun ω => α ≤ f ω) ≤ expectVal Kstep f / α := by
  rw [le_div_iff₀ hα]
  dsimp [probEvent, expectVal]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hp := prefProb_nonneg hK T (le_refl T) ω
  by_cases h : α ≤ f ω
  · rw [if_pos h]; exact mul_le_mul_of_nonneg_left h hp
  · rw [if_neg h, zero_mul]; exact mul_nonneg hp (hf ω)

-- Lemma 5: Discrete-Time Ville's Inequality via Recursive Stopped Supermartingale
def stoppedProcess {S T : ℕ} (M : (t : ℕ) → t ≤ T → Pref S t → ℝ) (α : ℝ) :
    (t : ℕ) → t ≤ T → Pref S t → ℝ
  | 0, h0, pre => M 0 h0 pre
  | t + 1, ht, pre' =>
      let prev := stoppedProcess M α t (by omega) (truncPref (Nat.le_succ t) pre')
      if α ≤ prev then prev else M (t + 1) ht pre'

lemma stoppedProcess_nonneg {S T : ℕ} {M : (t : ℕ) → t ≤ T → Pref S t → ℝ}
    (hM0 : ∀ t ht pre, 0 ≤ M t ht pre) (α : ℝ) :
    ∀ t ht pre, 0 ≤ stoppedProcess M α t ht pre := by
  intro t
  induction t with
  | zero => intro h0 pre; exact hM0 0 h0 pre
  | succ t ih =>
    intro ht pre'
    dsimp only [stoppedProcess]
    split_ifs
    · exact ih (by omega) _
    · exact hM0 (t + 1) ht pre'

lemma stoppedProcess_eq_of_lt {S T : ℕ} (M : (t : ℕ) → t ≤ T → Pref S t → ℝ) (α : ℝ) :
    ∀ t ht pre, stoppedProcess M α t ht pre < α → stoppedProcess M α t ht pre = M t ht pre := by
  intro t
  induction t with
  | zero => intro _ _ _; rfl
  | succ t _ =>
    intro ht pre' hlt
    dsimp only [stoppedProcess] at hlt ⊢
    by_cases hge : α ≤ stoppedProcess M α t (by omega) (truncPref (Nat.le_succ t) pre')
    · rw [if_pos hge] at hlt; linarith
    · rw [if_neg hge]

lemma stoppedProcess_ge_of_hit {S T : ℕ} (M : (t : ℕ) → t ≤ T → Pref S t → ℝ) (α : ℝ) :
    ∀ t (ht : t ≤ T) (pre : Pref S t),
      (∃ j : ℕ, ∃ hj : j ≤ t, α ≤ M j (by omega) (truncPref hj pre)) →
      α ≤ stoppedProcess M α t ht pre := by
  intro t
  induction t with
  | zero =>
    intro h0 pre ⟨j, hj, hhit⟩
    obtain rfl : j = 0 := by omega
    have htr : truncPref hj pre = pre := by ext i; exact Fin.elim0 i
    rw [htr] at hhit
    exact hhit
  | succ t ih =>
    intro ht pre' ⟨j, hj, hhit⟩
    dsimp only [stoppedProcess]
    split_ifs with hge
    · exact hge
    · rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have htr : truncPref hj pre' = pre' := by ext i; rfl
        rw [htr] at hhit
        exact hhit
      · exfalso
        have htr : truncPref hj pre' =
            truncPref (by omega : j ≤ t) (truncPref (Nat.le_succ t) pre') := by
          ext i; rfl
        rw [htr] at hhit
        have := ih (by omega) (truncPref (Nat.le_succ t) pre') ⟨j, by omega, hhit⟩
        exact hge this

lemma stoppedProcess_expect_le {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}
    (hK : ValidStepKernel Kstep)
    {M : (t : ℕ) → t ≤ T → Pref S t → ℝ}
    (hinit : ∀ pre, M 0 (Nat.zero_le T) pre = 1)
    (hsuper : ∀ (t : ℕ) (ht : t + 1 ≤ T) (pre : Pref S t),
      ∑ s : Fin S, Kstep ⟨t, by omega⟩ pre s * M (t + 1) ht (snocPref pre s) ≤
        M t (by omega) pre)
    (α : ℝ) :
    ∀ t (ht : t ≤ T),
      ∑ pre : Pref S t, prefProb Kstep t ht pre * stoppedProcess M α t ht pre ≤ 1 := by
  intro t
  induction t with
  | zero =>
    intro h0
    have h1 : ∀ pre : Pref S 0, stoppedProcess M α 0 h0 pre = 1 := hinit
    simp_rw [h1, mul_one]
    exact (sum_prefProb_eq_one hK 0 h0).le
  | succ t ih =>
    intro ht
    rw [expect_step_split Kstep ht]
    calc ∑ pre : Pref S t, prefProb Kstep t (by omega) pre *
            ∑ s : Fin S, Kstep ⟨t, by omega⟩ pre s *
              stoppedProcess M α (t + 1) ht (snocPref pre s)
        ≤ ∑ pre : Pref S t, prefProb Kstep t (by omega) pre *
            stoppedProcess M α t (by omega) pre := by
          refine Finset.sum_le_sum fun pre _ =>
            mul_le_mul_of_nonneg_left ?_ (prefProb_nonneg hK t (by omega) pre)
          have hstep : ∀ s : Fin S,
              stoppedProcess M α (t + 1) ht (snocPref pre s) =
                if α ≤ stoppedProcess M α t (by omega) pre then
                  stoppedProcess M α t (by omega) pre
                else M (t + 1) ht (snocPref pre s) := by
            intro s
            dsimp only [stoppedProcess]
            rw [truncPref_snocPref]
          simp_rw [hstep]
          by_cases hge : α ≤ stoppedProcess M α t (by omega) pre
          · simp_rw [if_pos hge, ← Finset.sum_mul, (hK ⟨t, by omega⟩ pre).2, one_mul]
            exact le_rfl
          · simp_rw [if_neg hge]
            have hlt : stoppedProcess M α t (by omega) pre < α := lt_of_not_ge hge
            rw [stoppedProcess_eq_of_lt M α t (by omega) pre hlt]
            exact hsuper t ht pre
      _ ≤ 1 := ih (by omega)

theorem ville_ineq {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}
    (hK : ValidStepKernel Kstep)
    {M : (t : ℕ) → t ≤ T → Pref S t → ℝ}
    (hinit : ∀ pre, M 0 (Nat.zero_le T) pre = 1)
    (hnonneg : ∀ t ht pre, 0 ≤ M t ht pre)
    (hsuper : ∀ (t : ℕ) (ht : t + 1 ≤ T) (pre : Pref S t),
      ∑ s : Fin S, Kstep ⟨t, by omega⟩ pre s * M (t + 1) ht (snocPref pre s) ≤
        M t (by omega) pre)
    {α : ℝ} (hα : 0 < α) :
    probEvent Kstep (fun ω => ∃ j : ℕ, ∃ hj : j ≤ T, α ≤ M j hj (truncPref hj ω)) ≤ 1 / α := by
  have h1 := probEvent_mono hK (E2 := fun ω => α ≤ stoppedProcess M α T (le_refl T) ω)
    (fun ω hhit => stoppedProcess_ge_of_hit M α T (le_refl T) ω hhit)
  have h2 := markov_ineq hK (stoppedProcess_nonneg hnonneg α T (le_refl T)) hα
  have h3 := stoppedProcess_expect_le hK hinit hsuper α T (le_refl T)
  calc probEvent Kstep (fun ω => ∃ j : ℕ, ∃ hj : j ≤ T, α ≤ M j hj (truncPref hj ω))
      ≤ probEvent Kstep (fun ω => α ≤ stoppedProcess M α T (le_refl T) ω) := h1
    _ ≤ expectVal Kstep (stoppedProcess M α T (le_refl T)) / α := h2
    _ ≤ 1 / α := div_le_div_of_nonneg_right h3 hα.le

-- Bernstein MGF step bound
lemma bernstein_mgf_le {S : ℕ} {p : Fin S → ℝ} (hp0 : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s : Fin S, p s = 1) {v : Fin S → ℝ} {B : ℝ} (hB : 0 < B)
    (hv0 : ∀ s, 0 ≤ v s) (hvB : ∀ s, v s ≤ B)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam3 : lam < 3 / B) :
    ∑ s : Fin S, p s * Real.exp (lam * (v s - dotP p v)) ≤
      Real.exp (lam ^ 2 * varP p v / (2 * (1 - lam * B / 3))) := by
  set t := lam * B
  have ht0 : 0 < t := mul_pos hlam0 hB
  have ht3 : t < 3 := by
    have := (lt_div_iff₀ hB).mp hlam3
    linarith
  have hμ0 : 0 ≤ dotP p v := dotP_nonneg hp0 hv0
  have hμB : dotP p v ≤ B := dotP_le_const hp0 hp1 hvB
  have hpt : ∀ s : Fin S,
      Real.exp (lam * (v s - dotP p v)) ≤
        1 + lam * (v s - dotP p v) +
          (lam * (v s - dotP p v)) ^ 2 / (2 * (1 - t / 3)) := by
    intro s
    apply bernstein_exp_pointwise ht0 ht3
    rw [abs_mul, abs_of_pos hlam0]
    have hdiff : |v s - dotP p v| ≤ B := by
      rw [abs_le]
      constructor <;> linarith [hv0 s, hvB s]
    exact mul_le_mul_of_nonneg_left hdiff hlam0.le
  calc ∑ s : Fin S, p s * Real.exp (lam * (v s - dotP p v))
      ≤ ∑ s : Fin S, p s *
          (1 + lam * (v s - dotP p v) +
            (lam * (v s - dotP p v)) ^ 2 / (2 * (1 - t / 3))) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (hp0 s)
    _ = 1 + lam ^ 2 * varP p v / (2 * (1 - t / 3)) := by
        have hrew : ∀ s : Fin S,
            p s * (1 + lam * (v s - dotP p v) +
              (lam * (v s - dotP p v)) ^ 2 / (2 * (1 - t / 3))) =
            p s + lam * (p s * (v s - dotP p v)) +
              (lam ^ 2 / (2 * (1 - t / 3))) * (p s * (v s - dotP p v) ^ 2) := by
          intro s; ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hz : ∑ s : Fin S, p s * (v s - dotP p v) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
          exact sub_self (dotP p v)
        rw [hp1, hz, mul_zero, add_zero]
        dsimp [varP]
        ring
    _ ≤ Real.exp (lam ^ 2 * varP p v / (2 * (1 - t / 3))) := by
        linarith [Real.add_one_le_exp (lam ^ 2 * varP p v / (2 * (1 - t / 3)))]

-- Lemma 6: Anytime Martingale Bernstein Inequality (general causal indicator)
def causalCount {S T : ℕ} (I : (t : Fin T) → Pref S t.1 → Bool)
    (t : ℕ) (ht : t ≤ T) (pre : Pref S t) : ℕ :=
  ∑ i : Fin t, if I ⟨i.1, lt_of_lt_of_le i.2 ht⟩ (truncPref (le_of_lt i.2) pre) then 1 else 0

def causalSum {S T : ℕ} (I : (t : Fin T) → Pref S t.1 → Bool)
    (p v : Fin S → ℝ) (t : ℕ) (ht : t ≤ T) (pre : Pref S t) : ℝ :=
  ∑ i : Fin t, if I ⟨i.1, lt_of_lt_of_le i.2 ht⟩ (truncPref (le_of_lt i.2) pre) then
    v (pre i) - dotP p v else 0

lemma causalCount_zero {S T : ℕ} (I : (t : Fin T) → Pref S t.1 → Bool) (pre : Pref S 0) :
    causalCount I 0 (Nat.zero_le T) pre = 0 := by
  simp [causalCount]

lemma causalSum_zero {S T : ℕ} (I : (t : Fin T) → Pref S t.1 → Bool) (p v : Fin S → ℝ)
    (pre : Pref S 0) :
    causalSum I p v 0 (Nat.zero_le T) pre = 0 := by
  simp [causalSum]

lemma causalCount_succ {S T : ℕ} (I : (t : Fin T) → Pref S t.1 → Bool)
    {t : ℕ} (ht : t + 1 ≤ T) (pre : Pref S t) (s : Fin S) :
    causalCount I (t + 1) ht (snocPref pre s) =
      causalCount I t (by omega) pre + if I ⟨t, by omega⟩ pre then 1 else 0 := by
  dsimp [causalCount]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have htr : truncPref (le_of_lt i.castSucc.2) (snocPref pre s) =
        truncPref (le_of_lt i.2) pre := by
      ext j; simp [truncPref, snocPref, Fin.snoc, show j.1 < t by omega]
    change (if I ⟨i.1, _⟩ (truncPref (le_of_lt i.castSucc.2) (snocPref pre s)) = true then 1 else 0) = _
    rw [htr]
  · change (if I ⟨t, _⟩ (truncPref (le_of_lt (Fin.last t).2) (snocPref pre s)) = true then 1 else 0) = _
    rw [truncPref_snocPref]

lemma causalSum_succ {S T : ℕ} (I : (t : Fin T) → Pref S t.1 → Bool)
    (p v : Fin S → ℝ) {t : ℕ} (ht : t + 1 ≤ T) (pre : Pref S t) (s : Fin S) :
    causalSum I p v (t + 1) ht (snocPref pre s) =
      causalSum I p v t (by omega) pre +
        if I ⟨t, by omega⟩ pre then v s - dotP p v else 0 := by
  dsimp [causalSum]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have htr : truncPref (le_of_lt i.castSucc.2) (snocPref pre s) =
        truncPref (le_of_lt i.2) pre := by
      ext j; simp [truncPref, snocPref, Fin.snoc, show j.1 < t by omega]
    have hpt : snocPref pre s i.castSucc = pre i := by
      simp [snocPref, Fin.snoc, i.2]
    change (if I ⟨i.1, _⟩ (truncPref (le_of_lt i.castSucc.2) (snocPref pre s)) = true then
      v (snocPref pre s i.castSucc) - dotP p v else 0) = _
    rw [htr, hpt]
  · change (if I ⟨t, _⟩ (truncPref (le_of_lt (Fin.last t).2) (snocPref pre s)) = true then
      v (snocPref pre s (Fin.last t)) - dotP p v else 0) = _
    rw [truncPref_snocPref, show snocPref pre s (Fin.last t) = s from snocPref_last pre s]

lemma causalCount_le {S T : ℕ} (I : (t : Fin T) → Pref S t.1 → Bool)
    (t : ℕ) (ht : t ≤ T) (pre : Pref S t) :
    causalCount I t ht pre ≤ t := by
  calc causalCount I t ht pre
      ≤ ∑ _i : Fin t, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = t := by simp

lemma bernstein_params_spec {B σ2 ι m : ℝ} (hB : 0 < B) (hσ : 0 < σ2) (hι : 0 < ι) (hm : 0 < m) :
    ∃ u lam : ℝ,
      0 < u ∧ u ≤ Real.sqrt (2 * σ2 * ι / m) + B * ι / m ∧
      0 < lam ∧ lam < 3 / B ∧
      lam ^ 2 * σ2 / (2 * (1 - lam * B / 3)) = ι / m ∧
      lam * u = 2 * ι / m := by
  set R := Real.sqrt (4 / 9 * B ^ 2 * ι ^ 2 + 8 * m * σ2 * ι)
  set u := (2 / 3 * B * ι + R) / (2 * m)
  set lam := u / (σ2 + 1 / 3 * B * u)
  refine ⟨u, lam, ?_⟩
  have hrad_pos : 0 < 4 / 9 * B ^ 2 * ι ^ 2 + 8 * m * σ2 * ι := by positivity
  have hR2 : R ^ 2 = 4 / 9 * B ^ 2 * ι ^ 2 + 8 * m * σ2 * ι := Real.sq_sqrt hrad_pos.le
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hu_pos : 0 < u := div_pos (by positivity) (by positivity)
  have hu_quad : m * u ^ 2 - 2 / 3 * B * ι * u - 2 * σ2 * ι = 0 := by
    have h2mu : 2 * m * u = 2 / 3 * B * ι + R := by dsimp [u]; field_simp [hm.ne']
    have hdiff : (2 * m * u - 2 / 3 * B * ι) ^ 2 = R ^ 2 := by rw [h2mu]; ring
    rw [hR2] at hdiff
    have hmul : 4 * m * (m * u ^ 2 - 2 / 3 * B * ι * u - 2 * σ2 * ι) = 0 := by linarith [hdiff]
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have h2eq : m * u ^ 2 = 2 * ι * (σ2 + 1 / 3 * B * u) := by linarith
  have hden_pos : 0 < σ2 + 1 / 3 * B * u := by positivity
  have hlam_pos : 0 < lam := div_pos hu_pos hden_pos
  have hlam_lt : lam < 3 / B := by
    dsimp [lam]; rw [div_lt_div_iff₀ hden_pos hB]; linarith
  have hu_le : u ≤ Real.sqrt (2 * σ2 * ι / m) + B * ι / m := by
    have h1 : R ≤ Real.sqrt (4 / 9 * B ^ 2 * ι ^ 2) + Real.sqrt (8 * m * σ2 * ι) :=
      sqrt_add_le (by positivity) (by positivity)
    have h2 : Real.sqrt (4 / 9 * B ^ 2 * ι ^ 2) = 2 / 3 * B * ι := by
      rw [show 4 / 9 * B ^ 2 * ι ^ 2 = (2 / 3 * B * ι) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    have h3 : Real.sqrt (8 * m * σ2 * ι) / (2 * m) = Real.sqrt (2 * σ2 * ι / m) := by
      have h4 : Real.sqrt (8 * m * σ2 * ι) = (2 * m) * Real.sqrt (2 * σ2 * ι / m) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * m), ← Real.sqrt_mul (sq_nonneg _)]
        congr 1; field_simp [hm.ne']; ring
      rw [h4, mul_div_cancel_left₀ _ (by positivity)]
    have h6 : u ≤ (2 / 3 * B * ι + (2 / 3 * B * ι + Real.sqrt (8 * m * σ2 * ι))) / (2 * m) := by
      dsimp [u]; apply div_le_div_of_nonneg_right _ (by positivity); linarith
    have h7 : (2 / 3 * B * ι + (2 / 3 * B * ι + Real.sqrt (8 * m * σ2 * ι))) / (2 * m) =
        2 / 3 * (B * ι / m) + Real.sqrt (2 * σ2 * ι / m) := by
      rw [← h3]; field_simp [hm.ne']; ring
    have hBi_pos : 0 ≤ B * ι / m := by positivity
    linarith
  have hmgf_eq : lam ^ 2 * σ2 / (2 * (1 - lam * B / 3)) = ι / m := by
    have h1 : 1 - lam * B / 3 = σ2 / (σ2 + 1 / 3 * B * u) := by
      dsimp [lam]; field_simp [hden_pos.ne']; ring
    rw [h1]
    have h1pos : 0 < σ2 / (σ2 + 1 / 3 * B * u) := div_pos hσ hden_pos
    rw [div_eq_div_iff (by positivity) hm.ne']
    have hlam_eq : lam * (σ2 + 1 / 3 * B * u) = u := div_mul_cancel₀ u hden_pos.ne'
    calc lam ^ 2 * σ2 * m
        = m * (lam * (σ2 + 1 / 3 * B * u)) ^ 2 * (σ2 / (σ2 + 1 / 3 * B * u) ^ 2) := by
          field_simp [hden_pos.ne']
      _ = m * u ^ 2 * (σ2 / (σ2 + 1 / 3 * B * u) ^ 2) := by rw [hlam_eq]
      _ = (2 * ι * (σ2 + 1 / 3 * B * u)) * (σ2 / (σ2 + 1 / 3 * B * u) ^ 2) := by rw [h2eq]
      _ = ι * (2 * (σ2 / (σ2 + 1 / 3 * B * u))) := by field_simp [hden_pos.ne']
  have hlam_u : lam * u = 2 * ι / m := by
    dsimp [lam]
    rw [div_mul_eq_mul_div, div_eq_div_iff hden_pos.ne' hm.ne']
    nlinarith [h2eq]
  exact ⟨hu_pos, hu_le, hlam_pos, hlam_lt, hmgf_eq, hlam_u⟩

lemma anytime_bernstein_one_sided {S T : ℕ}
    {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ} (hK : ValidStepKernel Kstep)
    (I : (t : Fin T) → Pref S t.1 → Bool)
    {p : Fin S → ℝ} (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s : Fin S, p s = 1)
    (hmatch : ∀ (t : Fin T) (pre : Pref S t.1), I t pre = true → Kstep t pre = p)
    {v : Fin S → ℝ} {B : ℝ} (hB : 0 < B)
    (hv0 : ∀ s, 0 ≤ v s) (hvB : ∀ s, v s ≤ B)
    {ι : ℝ} (hι : 0 < ι) :
    probEvent Kstep (fun ω =>
      ∃ (t : ℕ) (ht : t ≤ T),
        1 ≤ causalCount I t ht (truncPref ht ω) ∧
        Real.sqrt (2 * varP p v * ι / (causalCount I t ht (truncPref ht ω) : ℝ)) +
          B * ι / (causalCount I t ht (truncPref ht ω) : ℝ) ≤
          causalSum I p v t ht (truncPref ht ω) / (causalCount I t ht (truncPref ht ω) : ℝ)) ≤
      (T : ℝ) * Real.exp (-ι) := by
  set σ2 := varP p v
  have hσ2_nn : 0 ≤ σ2 := varP_nonneg hp0 v
  rcases eq_or_lt_of_le hσ2_nn with hσ0 | hσpos
  · -- Degenerate variance 0 case: D_t = 0 on all positive-probability paths
    have hzero_on_pos : ∀ ω : Pref S T, 0 < fullProb Kstep ω →
        ∀ (t : ℕ) (ht : t ≤ T), causalSum I p v t ht (truncPref ht ω) = 0 := by
      intro ω hpos t ht
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hI
      · have hpi_pos : 0 < p (truncPref ht ω i) := by
          have hfac : 0 < Kstep ⟨i.1, by omega⟩ (truncPref (by omega) ω) (ω ⟨i.1, by omega⟩) := by
            by_contra hle
            push_neg at hle
            have h0 : Kstep ⟨i.1, by omega⟩ (truncPref (by omega) ω) (ω ⟨i.1, by omega⟩) = 0 :=
              le_antisymm hle ((hK _ _).1 _)
            have hprod0 : fullProb Kstep ω = 0 := by
              dsimp [fullProb, prefProb]
              exact Finset.prod_eq_zero (Finset.mem_univ ⟨i.1, by omega⟩) h0
            linarith
          have htr : truncPref (by omega : i.1 ≤ t) (truncPref ht ω) =
              truncPref (by omega : i.1 ≤ T) ω := by ext j; rfl
          rw [htr] at hI
          rw [hmatch ⟨i.1, by omega⟩ _ hI] at hfac
          exact hfac
        have hsq0 : p (truncPref ht ω i) * (v (truncPref ht ω i) - dotP p v) ^ 2 = 0 := by
          have hle : p (truncPref ht ω i) * (v (truncPref ht ω i) - dotP p v) ^ 2 ≤ σ2 :=
            Finset.single_le_sum (f := fun s => p s * (v s - dotP p v) ^ 2)
              (fun s _ => mul_nonneg (hp0 s) (sq_nonneg _))
              (Finset.mem_univ (truncPref ht ω i))
          linarith [mul_nonneg (hp0 (truncPref ht ω i)) (sq_nonneg (v (truncPref ht ω i) - dotP p v))]
        have hsq' : (v (truncPref ht ω i) - dotP p v) ^ 2 = 0 :=
          (mul_eq_zero.mp hsq0).resolve_left hpi_pos.ne'
        exact sq_eq_zero_iff.mp hsq'
      · rfl
    have hprob0 : probEvent Kstep (fun ω =>
        ∃ (t : ℕ) (ht : t ≤ T),
          1 ≤ causalCount I t ht (truncPref ht ω) ∧
          Real.sqrt (2 * σ2 * ι / (causalCount I t ht (truncPref ht ω) : ℝ)) +
            B * ι / (causalCount I t ht (truncPref ht ω) : ℝ) ≤
            causalSum I p v t ht (truncPref ht ω) / (causalCount I t ht (truncPref ht ω) : ℝ)) = 0 := by
      dsimp [probEvent]
      refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with hE
      · by_contra hne
        have hpos : 0 < fullProb Kstep ω :=
          lt_of_le_of_ne (prefProb_nonneg hK T (le_refl T) ω) (Ne.symm hne)
        rcases hE with ⟨t, ht, hN1, hge⟩
        rw [hzero_on_pos ω hpos t ht, zero_div] at hge
        have hNpos : (0 : ℝ) < (causalCount I t ht (truncPref ht ω) : ℝ) := by
          exact_mod_cast (show 0 < causalCount I t ht (truncPref ht ω) by omega)
        have hBpos : 0 < B * ι / (causalCount I t ht (truncPref ht ω) : ℝ) := by positivity
        have hsqnn : 0 ≤ Real.sqrt (2 * σ2 * ι / (causalCount I t ht (truncPref ht ω) : ℝ)) :=
          Real.sqrt_nonneg _
        linarith
      · rfl
    rw [hprob0]
    positivity
  · -- Positive variance σ2 > 0: union bound over m ∈ Icc 1 T
    have hsub : ∀ ω : Pref S T,
        (∃ (t : ℕ) (ht : t ≤ T),
          1 ≤ causalCount I t ht (truncPref ht ω) ∧
          Real.sqrt (2 * σ2 * ι / (causalCount I t ht (truncPref ht ω) : ℝ)) +
            B * ι / (causalCount I t ht (truncPref ht ω) : ℝ) ≤
            causalSum I p v t ht (truncPref ht ω) / (causalCount I t ht (truncPref ht ω) : ℝ)) →
        ∃ m ∈ Finset.Icc 1 T, ∃ (t : ℕ) (ht : t ≤ T),
          causalCount I t ht (truncPref ht ω) = m ∧
          Real.sqrt (2 * σ2 * ι / (m : ℝ)) + B * ι / (m : ℝ) ≤
            causalSum I p v t ht (truncPref ht ω) / (m : ℝ) := by
      intro ω ⟨t, ht, hN1, hge⟩
      refine ⟨causalCount I t ht (truncPref ht ω), ?_, t, ht, rfl, hge⟩
      simp only [Finset.mem_Icc]
      exact ⟨hN1, (causalCount_le I t ht _).trans ht⟩
    calc probEvent Kstep (fun ω =>
            ∃ (t : ℕ) (ht : t ≤ T),
              1 ≤ causalCount I t ht (truncPref ht ω) ∧
              Real.sqrt (2 * σ2 * ι / (causalCount I t ht (truncPref ht ω) : ℝ)) +
                B * ι / (causalCount I t ht (truncPref ht ω) : ℝ) ≤
                causalSum I p v t ht (truncPref ht ω) / (causalCount I t ht (truncPref ht ω) : ℝ))
        ≤ probEvent Kstep (fun ω =>
            ∃ m ∈ Finset.Icc 1 T, ∃ (t : ℕ) (ht : t ≤ T),
              causalCount I t ht (truncPref ht ω) = m ∧
              Real.sqrt (2 * σ2 * ι / (m : ℝ)) + B * ι / (m : ℝ) ≤
                causalSum I p v t ht (truncPref ht ω) / (m : ℝ)) :=
          probEvent_mono hK hsub
      _ ≤ ∑ m ∈ Finset.Icc 1 T, probEvent Kstep (fun ω =>
            ∃ (t : ℕ) (ht : t ≤ T),
              causalCount I t ht (truncPref ht ω) = m ∧
              Real.sqrt (2 * σ2 * ι / (m : ℝ)) + B * ι / (m : ℝ) ≤
                causalSum I p v t ht (truncPref ht ω) / (m : ℝ)) :=
          probEvent_exists_le hK (Finset.Icc 1 T) _
      _ ≤ ∑ _m ∈ Finset.Icc 1 T, Real.exp (-ι) := by
          refine Finset.sum_le_sum fun m hm => ?_
          simp only [Finset.mem_Icc] at hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          rcases bernstein_params_spec hB hσpos hι hm_pos with
            ⟨u, lam, _, hu_le, hlam_pos, hlam_lt, hmgf_eq, hlam_u⟩
          let M : (t : ℕ) → t ≤ T → Pref S t → ℝ := fun t ht pre =>
            Real.exp (lam * causalSum I p v t ht pre - (causalCount I t ht pre : ℝ) * (ι / (m : ℝ)))
          have hM_init : ∀ pre, M 0 (Nat.zero_le T) pre = 1 := by
            intro pre; simp [M, causalSum_zero, causalCount_zero]
          have hM_nn : ∀ t ht pre, 0 ≤ M t ht pre := fun _ _ _ => (Real.exp_pos _).le
          have hM_super : ∀ (t : ℕ) (ht : t + 1 ≤ T) (pre : Pref S t),
              ∑ s : Fin S, Kstep ⟨t, by omega⟩ pre s * M (t + 1) ht (snocPref pre s) ≤
                M t (by omega) pre := by
            intro t ht pre
            by_cases hI : I ⟨t, by omega⟩ pre = true
            · have hKeq : Kstep ⟨t, by omega⟩ pre = p := hmatch ⟨t, by omega⟩ pre hI
              rw [hKeq]
              have hfac : ∀ s : Fin S,
                  M (t + 1) ht (snocPref pre s) =
                    M t (by omega) pre *
                      (Real.exp (lam * (v s - dotP p v)) * Real.exp (-(ι / (m : ℝ)))) := by
                intro s
                dsimp [M]
                rw [causalSum_succ, causalCount_succ, if_pos hI, if_pos hI]
                push_cast
                rw [← Real.exp_add, ← Real.exp_add]
                congr 1; ring
              simp_rw [hfac]
              have hsum_rew : ∑ s : Fin S, p s * (M t (by omega) pre *
                  (Real.exp (lam * (v s - dotP p v)) * Real.exp (-(ι / (m : ℝ))))) =
                  M t (by omega) pre * Real.exp (-(ι / (m : ℝ))) *
                    ∑ s : Fin S, p s * Real.exp (lam * (v s - dotP p v)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                ring
              rw [hsum_rew]
              have hmgf := bernstein_mgf_le hp0 hp1 hB hv0 hvB hlam_pos hlam_lt
              rw [hmgf_eq] at hmgf
              calc M t (by omega) pre * Real.exp (-(ι / (m : ℝ))) *
                    ∑ s : Fin S, p s * Real.exp (lam * (v s - dotP p v))
                  ≤ M t (by omega) pre * Real.exp (-(ι / (m : ℝ))) * Real.exp (ι / (m : ℝ)) :=
                    mul_le_mul_of_nonneg_left hmgf (mul_nonneg (hM_nn _ _ _) (Real.exp_pos _).le)
                _ = M t (by omega) pre := by
                    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
            · have hIf : I ⟨t, by omega⟩ pre = false := Bool.eq_false_iff.mpr hI
              have hconst : ∀ s : Fin S, M (t + 1) ht (snocPref pre s) = M t (by omega) pre := by
                intro s
                dsimp [M]
                rw [causalSum_succ, causalCount_succ, hIf]
                simp
              simp_rw [hconst, ← Finset.sum_mul, (hK ⟨t, by omega⟩ pre).2, one_mul]
              exact le_rfl
          have hville := ville_ineq hK hM_init hM_nn hM_super (Real.exp_pos ι)
          rw [one_div, ← Real.exp_neg] at hville
          refine (probEvent_mono hK ?_).trans hville
          intro ω ⟨t, ht, hNm, hge⟩
          refine ⟨t, ht, ?_⟩
          dsimp [M]
          rw [hNm]
          apply Real.exp_le_exp.mpr
          have hDge : (m : ℝ) * u ≤ causalSum I p v t ht (truncPref ht ω) := by
            have h1 : u ≤ causalSum I p v t ht (truncPref ht ω) / (m : ℝ) := hu_le.trans hge
            exact (le_div_iff₀ hm_pos).mp h1 |> fun h => by linarith
          have hlamD : lam * ((m : ℝ) * u) ≤ lam * causalSum I p v t ht (truncPref ht ω) :=
            mul_le_mul_of_nonneg_left hDge hlam_pos.le
          have hlhs : lam * ((m : ℝ) * u) - (m : ℝ) * (ι / (m : ℝ)) = ι := by
            calc lam * ((m : ℝ) * u) - (m : ℝ) * (ι / (m : ℝ))
                = (m : ℝ) * (lam * u) - (m : ℝ) * (ι / (m : ℝ)) := by ring
              _ = (m : ℝ) * (2 * ι / (m : ℝ)) - (m : ℝ) * (ι / (m : ℝ)) := by rw [hlam_u]
              _ = ι := by field_simp [hm_pos.ne']; ring
          linarith
      _ = (T : ℝ) * Real.exp (-ι) := by simp

theorem anytime_bernstein {S T : ℕ}
    {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ} (hK : ValidStepKernel Kstep)
    (I : (t : Fin T) → Pref S t.1 → Bool)
    {p : Fin S → ℝ} (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s : Fin S, p s = 1)
    (hmatch : ∀ (t : Fin T) (pre : Pref S t.1), I t pre = true → Kstep t pre = p)
    {v : Fin S → ℝ} {B : ℝ} (hB : 0 < B)
    (hv0 : ∀ s, 0 ≤ v s) (hvB : ∀ s, v s ≤ B)
    {ι : ℝ} (hι : 0 < ι) :
    probEvent Kstep (fun ω =>
      ∃ (t : ℕ) (ht : t ≤ T),
        1 ≤ causalCount I t ht (truncPref ht ω) ∧
        Real.sqrt (2 * varP p v * ι / (causalCount I t ht (truncPref ht ω) : ℝ)) +
          B * ι / (causalCount I t ht (truncPref ht ω) : ℝ) ≤
          |causalSum I p v t ht (truncPref ht ω) / (causalCount I t ht (truncPref ht ω) : ℝ)|) ≤
      2 * (T : ℝ) * Real.exp (-ι) := by
  have hpos := anytime_bernstein_one_sided hK I hp0 hp1 hmatch hB hv0 hvB hι
  let v' : Fin S → ℝ := fun s => B - v s
  have hv'0 : ∀ s, 0 ≤ v' s := fun s => by dsimp [v']; linarith [hvB s]
  have hv'B : ∀ s, v' s ≤ B := fun s => by dsimp [v']; linarith [hv0 s]
  have hneg := anytime_bernstein_one_sided hK I hp0 hp1 hmatch hB hv'0 hv'B hι
  have hvar_eq : varP p v' = varP p v := by
    have hdot : dotP p v' = B - dotP p v := by
      dsimp [v']; rw [dotP_sub, dotP_const hp1 B]
    dsimp [varP]
    rw [hdot]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [v']; ring
  have hsum_eq : ∀ t ht pre, causalSum I p v' t ht pre = -causalSum I p v t ht pre := by
    intro t ht pre
    have hdot : dotP p v' = B - dotP p v := by
      dsimp [v']; rw [dotP_sub, dotP_const hp1 B]
    dsimp [causalSum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · dsimp [v']; rw [hdot]; ring
    · simp
  rw [hvar_eq] at hneg
  have hsplit : ∀ ω : Pref S T,
      (∃ (t : ℕ) (ht : t ≤ T),
        1 ≤ causalCount I t ht (truncPref ht ω) ∧
        Real.sqrt (2 * varP p v * ι / (causalCount I t ht (truncPref ht ω) : ℝ)) +
          B * ι / (causalCount I t ht (truncPref ht ω) : ℝ) ≤
          |causalSum I p v t ht (truncPref ht ω) / (causalCount I t ht (truncPref ht ω) : ℝ)|) →
      (∃ (t : ℕ) (ht : t ≤ T),
        1 ≤ causalCount I t ht (truncPref ht ω) ∧
        Real.sqrt (2 * varP p v * ι / (causalCount I t ht (truncPref ht ω) : ℝ)) +
          B * ι / (causalCount I t ht (truncPref ht ω) : ℝ) ≤
          causalSum I p v t ht (truncPref ht ω) / (causalCount I t ht (truncPref ht ω) : ℝ)) ∨
      (∃ (t : ℕ) (ht : t ≤ T),
        1 ≤ causalCount I t ht (truncPref ht ω) ∧
        Real.sqrt (2 * varP p v * ι / (causalCount I t ht (truncPref ht ω) : ℝ)) +
          B * ι / (causalCount I t ht (truncPref ht ω) : ℝ) ≤
          causalSum I p v' t ht (truncPref ht ω) / (causalCount I t ht (truncPref ht ω) : ℝ)) := by
    intro ω ⟨t, ht, hN, hge⟩
    rcases le_or_gt 0 (causalSum I p v t ht (truncPref ht ω) /
        (causalCount I t ht (truncPref ht ω) : ℝ)) with hnn | hlt
    · left; rw [abs_of_nonneg hnn] at hge; exact ⟨t, ht, hN, hge⟩
    · right
      rw [abs_of_neg hlt] at hge
      refine ⟨t, ht, hN, ?_⟩
      rw [hsum_eq, neg_div]
      exact hge
  calc probEvent Kstep _
      ≤ probEvent Kstep _ := probEvent_mono hK hsplit
    _ ≤ probEvent Kstep _ + probEvent Kstep _ := probEvent_or_le hK _ _
    _ ≤ (T : ℝ) * Real.exp (-ι) + (T : ℝ) * Real.exp (-ι) := add_le_add hpos hneg
    _ = 2 * (T : ℝ) * Real.exp (-ι) := by ring

-- ============================================================================
-- Section 6: Single-Episode Rollouts, Law of Total Variance (Lemma 2),
--            Block Factorization, and Forward/Reverse Supermartingales (Lemma 7)
-- ============================================================================

def epState {H S : ℕ} (x₁ : Fin S) (ep : Fin (H - 1) → Fin S) (h : Fin H) : Fin S :=
  if hh : h.1 = 0 then x₁ else ep ⟨h.1 - 1, by omega⟩

lemma epState_zero {H S : ℕ} (hH : 1 ≤ H) (x₁ : Fin S) (ep : Fin (H - 1) → Fin S) :
    epState x₁ ep ⟨0, hH⟩ = x₁ := by
  simp [epState]

lemma epState_succ {H S : ℕ} (x₁ : Fin S) (ep : Fin (H - 1) → Fin S) (h : Fin (H - 1)) :
    epState x₁ ep ⟨h.1 + 1, by omega⟩ = ep h := by
  simp [epState]

def epProb {H S A : ℕ} (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (π : DetPolicy H S A) (ep : Fin (H - 1) → Fin S) : ℝ :=
  ∏ h : Fin (H - 1),
    P (epState x₁ ep ⟨h.1, by omega⟩) (π ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩)) (ep h)

def epExpect {H S A : ℕ} (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (π : DetPolicy H S A) (g : (Fin (H - 1) → Fin S) → ℝ) : ℝ :=
  ∑ ep : Fin (H - 1) → Fin S, epProb P x₁ π ep * g ep

-- Canonical step kernel for a single deterministic episode of length m = H - 1
def epStepKernel {H S A : ℕ} (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (π : DetPolicy H S A) (h : Fin (H - 1)) (pre : Pref S h.1) : Fin S → ℝ :=
  let s := if hh : h.1 = 0 then x₁ else pre ⟨h.1 - 1, by omega⟩
  P s (π ⟨h.1, by omega⟩ s)

lemma validStepKernel_epStepKernel {H S A : ℕ} {P : Fin S → Fin A → Fin S → ℝ}
    (hP : ValidKernel P) (x₁ : Fin S) (π : DetPolicy H S A) :
    ValidStepKernel (epStepKernel P x₁ π) := by
  intro h pre; exact hP _ _

lemma epProb_eq_fullProb {H S A : ℕ} (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (π : DetPolicy H S A) (ep : Fin (H - 1) → Fin S) :
    epProb P x₁ π ep = fullProb (epStepKernel P x₁ π) ep := rfl

lemma epProb_nonneg {H S A : ℕ} {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P)
    (x₁ : Fin S) (π : DetPolicy H S A) (ep : Fin (H - 1) → Fin S) :
    0 ≤ epProb P x₁ π ep := by
  rw [epProb_eq_fullProb]
  exact prefProb_nonneg (validStepKernel_epStepKernel hP x₁ π) _ (le_refl _) ep

lemma sum_epProb_eq_one {H S A : ℕ} {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P)
    (x₁ : Fin S) (π : DetPolicy H S A) :
    ∑ ep : Fin (H - 1) → Fin S, epProb P x₁ π ep = 1 := by
  simp_rw [epProb_eq_fullProb]
  exact sum_prefProb_eq_one (validStepKernel_epStepKernel hP x₁ π) _ (le_refl _)

-- Stage-h state occupancy distribution under deterministic policy π
def occ {H S A : ℕ} (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (π : DetPolicy H S A) : (h : ℕ) → h < H → Fin S → ℝ
  | 0, _, s => if s = x₁ then 1 else 0
  | h + 1, hh, s' =>
      ∑ s : Fin S, occ P x₁ π h (by omega) s * P s (π ⟨h, by omega⟩ s) s'

lemma occ_nonneg {H S A : ℕ} {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P)
    (x₁ : Fin S) (π : DetPolicy H S A) :
    ∀ (h : ℕ) (hh : h < H) (s : Fin S), 0 ≤ occ P x₁ π h hh s := by
  intro h
  induction h with
  | zero => intro _ s; dsimp [occ]; split_ifs <;> norm_num
  | succ h ih =>
    intro hh s'
    exact Finset.sum_nonneg fun s _ => mul_nonneg (ih (by omega) s) ((hP s _).1 s')

lemma sum_occ_eq_one {H S A : ℕ} {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P)
    (x₁ : Fin S) (π : DetPolicy H S A) :
    ∀ (h : ℕ) (hh : h < H), ∑ s : Fin S, occ P x₁ π h hh s = 1 := by
  intro h
  induction h with
  | zero => intro _; simp [occ]
  | succ h ih =>
    intro hh
    dsimp [occ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hP _ _).2, mul_one]
    exact ih (by omega)

lemma epExpect_state_eq_occ {H S A : ℕ} {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P)
    (x₁ : Fin S) (π : DetPolicy H S A) :
    ∀ (h : ℕ) (hh : h < H) (f : Fin S → ℝ),
      epExpect P x₁ π (fun ep => f (epState x₁ ep ⟨h, hh⟩)) =
        ∑ s : Fin S, occ P x₁ π h hh s * f s := by
  intro h
  induction h with
  | zero =>
    intro hh f
    dsimp [epExpect]
    simp_rw [epState_zero (by omega : 1 ≤ H)]
    rw [← Finset.sum_mul, sum_epProb_eq_one hP x₁ π, one_mul]
    simp [occ]
  | succ h ih =>
    intro hh f
    dsimp [epExpect]
    simp_rw [epProb_eq_fullProb]
    have htr : ∀ ep : Fin (H - 1) → Fin S,
        f (epState x₁ ep ⟨h + 1, hh⟩) =
          f (truncPref (by omega : h + 1 ≤ H - 1) ep ⟨h, Nat.lt_succ_self h⟩) := by
      intro ep; simp [epState, truncPref]
    simp_rw [htr]
    dsimp [fullProb]
    rw [expect_trunc_eq_pref (validStepKernel_epStepKernel hP x₁ π)
      (by omega : h + 1 ≤ H - 1) (le_refl (H - 1))
      (fun pre => f (pre ⟨h, Nat.lt_succ_self h⟩))]
    rw [expect_step_split (epStepKernel P x₁ π) (by omega : h + 1 ≤ H - 1)]
    have hinner : ∀ pre : Pref S h,
        ∑ s' : Fin S, epStepKernel P x₁ π ⟨h, by omega⟩ pre s' *
          f (snocPref pre s' ⟨h, Nat.lt_succ_self h⟩) =
        ∑ s' : Fin S, P (if hh0 : h = 0 then x₁ else pre ⟨h - 1, by omega⟩)
          (π ⟨h, by omega⟩ (if hh0 : h = 0 then x₁ else pre ⟨h - 1, by omega⟩)) s' * f s' := by
      intro pre
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [snocPref_last]; rfl
    simp_rw [hinner]
    let g : Fin S → ℝ := fun s => ∑ s' : Fin S, P s (π ⟨h, by omega⟩ s) s' * f s'
    have hrew : ∑ pre : Pref S h,
        prefProb (epStepKernel P x₁ π) h (by omega) pre *
          g (if hh0 : h = 0 then x₁ else pre ⟨h - 1, by omega⟩) =
        epExpect P x₁ π (fun ep => g (epState x₁ ep ⟨h, by omega⟩)) := by
      dsimp [epExpect]
      simp_rw [epProb_eq_fullProb]
      symm
      have htr2 : ∀ ep : Fin (H - 1) → Fin S,
          g (epState x₁ ep ⟨h, by omega⟩) =
            g (if hh0 : h = 0 then x₁ else truncPref (by omega : h ≤ H - 1) ep ⟨h - 1, by omega⟩) := by
        intro ep; dsimp [epState, truncPref]
      simp_rw [htr2]
      exact expect_trunc_eq_pref (validStepKernel_epStepKernel hP x₁ π)
        (by omega : h ≤ H - 1) (le_refl (H - 1))
        (fun pre => g (if hh0 : h = 0 then x₁ else pre ⟨h - 1, by omega⟩))
    change ∑ pre : Pref S h,
        prefProb (epStepKernel P x₁ π) h (by omega) pre *
          g (if hh0 : h = 0 then x₁ else pre ⟨h - 1, by omega⟩) = _
    rw [hrew, ih (by omega) g]
    dsimp [g, occ]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => by ring

-- Lemma 2: Law of Total Variance for Deterministic Markov Policies
def epReturn {H S A d : ℕ} (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    (x₁ : Fin S) (π : DetPolicy H S A) (w : Fin d → ℝ) (ep : Fin (H - 1) → Fin S) : ℝ :=
  ∑ h : Fin H, scalarReward r h (epState x₁ ep h) (π h (epState x₁ ep h)) w

lemma epReturn_nonneg {H S A d : ℕ} {r : Fin H → Fin S → Fin A → Fin d → ℝ}
    (hr : ValidReward r) (x₁ : Fin S) (π : DetPolicy H S A)
    {w : Fin d → ℝ} (hw : InSimplex w) (ep : Fin (H - 1) → Fin S) :
    0 ≤ epReturn r x₁ π w ep :=
  Finset.sum_nonneg fun h _ => scalarReward_nonneg hr hw h _ _

lemma epReturn_le_H {H S A d : ℕ} {r : Fin H → Fin S → Fin A → Fin d → ℝ}
    (hr : ValidReward r) (x₁ : Fin S) (π : DetPolicy H S A)
    {w : Fin d → ℝ} (hw : InSimplex w) (ep : Fin (H - 1) → Fin S) :
    epReturn r x₁ π w ep ≤ (H : ℝ) := by
  calc epReturn r x₁ π w ep
      ≤ ∑ _h : Fin H, (1 : ℝ) := Finset.sum_le_sum fun h _ => scalarReward_le_one hr hw h _ _
    _ = (H : ℝ) := by simp

theorem law_of_total_variance {H S A d : ℕ} (hH : 2 ≤ H)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    (x₁ : Fin S) (π : DetPolicy H S A) {w : Fin d → ℝ} (hw : InSimplex w) :
    ∑ h : Fin (H - 1), ∑ s : Fin S, occ P x₁ π h.1 (by omega) s *
        varP (P s (π ⟨h.1, by omega⟩ s)) (bellmanV P r (detToRand π) w (h.1 + 1)) ≤
      (H : ℝ) ^ 2 / 4 := by
  let V : ℕ → Fin S → ℝ := bellmanV P r (detToRand π) w
  let D : Fin (H - 1) → (Fin (H - 1) → Fin S) → ℝ := fun h ep =>
    V (h.1 + 1) (ep h) - dotP (P (epState x₁ ep ⟨h.1, by omega⟩)
      (π ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩))) (V (h.1 + 1))
  -- Step 1: Telescoping identity ∑ D_h = epReturn - V 0 x₁
  have htelesc : ∀ ep : Fin (H - 1) → Fin S,
      ∑ h : Fin (H - 1), D h ep = epReturn r x₁ π w ep - V 0 x₁ := by
    intro ep
    have hterm : ∀ h : Fin (H - 1),
        D h ep = V (h.1 + 1) (epState x₁ ep ⟨h.1 + 1, by omega⟩) -
          V h.1 (epState x₁ ep ⟨h.1, by omega⟩) +
          scalarReward r ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩)
            (π ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩)) w := by
      intro h
      dsimp [D]
      rw [epState_succ]
      have hbell := bellmanV_det_eq P r π w ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩)
      dsimp [V]
      linarith
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum_diff : ∑ h : Fin (H - 1),
        (V (h.1 + 1) (epState x₁ ep ⟨h.1 + 1, by omega⟩) -
          V h.1 (epState x₁ ep ⟨h.1, by omega⟩)) =
        V (H - 1) (epState x₁ ep ⟨H - 1, by omega⟩) - V 0 x₁ := by
      let g : ℕ → ℝ := fun i => if hi : i < H then V i (epState x₁ ep ⟨i, hi⟩) else 0
      have hconv : ∑ h : Fin (H - 1),
          (V (h.1 + 1) (epState x₁ ep ⟨h.1 + 1, by omega⟩) -
            V h.1 (epState x₁ ep ⟨h.1, by omega⟩)) =
          ∑ i ∈ Finset.range (H - 1), (g (i + 1) - g i) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => g (i + 1) - g i)]
        refine Finset.sum_congr rfl fun h _ => ?_
        dsimp [g]
        rw [dif_pos (by omega : h.1 + 1 < H), dif_pos (by omega : h.1 < H)]
      rw [hconv, Finset.sum_range_sub]
      dsimp [g]
      rw [dif_pos (by omega : H - 1 < H), dif_pos (by omega : 0 < H), epState_zero (by omega)]
    rw [hsum_diff]
    have hVlast : V (H - 1) (epState x₁ ep ⟨H - 1, by omega⟩) =
        scalarReward r ⟨H - 1, by omega⟩ (epState x₁ ep ⟨H - 1, by omega⟩)
          (π ⟨H - 1, by omega⟩ (epState x₁ ep ⟨H - 1, by omega⟩)) w := by
      dsimp [V]
      have hbell := bellmanV_det_eq P r π w ⟨H - 1, by omega⟩ (epState x₁ ep ⟨H - 1, by omega⟩)
      dsimp at hbell
      have hz : dotP (P (epState x₁ ep ⟨H - 1, by omega⟩)
          (π ⟨H - 1, by omega⟩ (epState x₁ ep ⟨H - 1, by omega⟩)))
          (bellmanV P r (detToRand π) w (H - 1 + 1)) = 0 := by
        dsimp [dotP]
        refine Finset.sum_eq_zero fun s' _ => ?_
        rw [bellmanV_eq_zero P r (detToRand π) w (by omega : H ≤ H - 1 + 1) s', mul_zero]
      linarith
    rw [hVlast]
    have hret : epReturn r x₁ π w ep =
        (∑ h : Fin (H - 1),
          scalarReward r ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩)
            (π ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩)) w) +
        scalarReward r ⟨H - 1, by omega⟩ (epState x₁ ep ⟨H - 1, by omega⟩)
          (π ⟨H - 1, by omega⟩ (epState x₁ ep ⟨H - 1, by omega⟩)) w := by
      dsimp [epReturn]
      let f : ℕ → ℝ := fun i =>
        if hi : i < H then
          scalarReward r ⟨i, hi⟩ (epState x₁ ep ⟨i, hi⟩) (π ⟨i, hi⟩ (epState x₁ ep ⟨i, hi⟩)) w
        else 0
      have hl : ∑ h : Fin H,
          scalarReward r h (epState x₁ ep h) (π h (epState x₁ ep h)) w =
          ∑ i ∈ Finset.range H, f i := by
        rw [← Fin.sum_univ_eq_sum_range f]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp [f, h.2]
      have hr1 : ∑ h : Fin (H - 1),
          scalarReward r ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩)
            (π ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩)) w =
          ∑ i ∈ Finset.range (H - 1), f i := by
        rw [← Fin.sum_univ_eq_sum_range f]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp [f, show h.1 < H by omega]
      have hsplit : Finset.range H = insert (H - 1) (Finset.range (H - 1)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hl, hr1, hsplit, Finset.sum_insert (by simp)]
      have hlast : f (H - 1) = scalarReward r ⟨H - 1, by omega⟩ (epState x₁ ep ⟨H - 1, by omega⟩)
          (π ⟨H - 1, by omega⟩ (epState x₁ ep ⟨H - 1, by omega⟩)) w := by
        dsimp [f]; rw [dif_pos (by omega : H - 1 < H)]
      rw [hlast, add_comm]
    linarith
  -- Step 2: Orthogonality E[D_h * D_h'] = 0 for h < h'
  have hortho : ∀ h h' : Fin (H - 1), h.1 < h'.1 →
      epExpect P x₁ π (fun ep => D h ep * D h' ep) = 0 := by
    intro h h' hlt
    dsimp [epExpect]
    simp_rw [epProb_eq_fullProb]
    let g : Pref S (h'.1 + 1) → ℝ := fun pre =>
      let sh := if hh0 : h.1 = 0 then x₁ else pre ⟨h.1 - 1, by omega⟩
      let sh' := if hh0' : h'.1 = 0 then x₁ else pre ⟨h'.1 - 1, by omega⟩
      (V (h.1 + 1) (pre ⟨h.1, by omega⟩) - dotP (P sh (π ⟨h.1, by omega⟩ sh)) (V (h.1 + 1))) *
      (V (h'.1 + 1) (pre ⟨h'.1, Nat.lt_succ_self _⟩) -
        dotP (P sh' (π ⟨h'.1, by omega⟩ sh')) (V (h'.1 + 1)))
    have hrew : ∀ ep : Fin (H - 1) → Fin S,
        D h ep * D h' ep = g (truncPref (by omega : h'.1 + 1 ≤ H - 1) ep) := by
      intro ep
      dsimp [D, g, epState, truncPref]
      by_cases hh0 : h.1 = 0 <;> by_cases hh0' : h'.1 = 0 <;> simp [hh0, hh0']
    simp_rw [hrew]
    dsimp [fullProb]
    rw [expect_trunc_eq_pref (validStepKernel_epStepKernel hP x₁ π)
      (by omega : h'.1 + 1 ≤ H - 1) (le_refl (H - 1)) g]
    rw [expect_step_split (epStepKernel P x₁ π) (by omega : h'.1 + 1 ≤ H - 1) g]
    refine Finset.sum_eq_zero fun pre _ => ?_
    have hinner : ∑ s' : Fin S,
        epStepKernel P x₁ π ⟨h'.1, h'.2⟩ pre s' * g (snocPref pre s') = 0 := by
      set sh := if hh0 : h.1 = 0 then x₁ else pre ⟨h.1 - 1, by omega⟩
      set sh' := if hh0' : h'.1 = 0 then x₁ else pre ⟨h'.1 - 1, by omega⟩
      set c := V (h.1 + 1) (pre ⟨h.1, by omega⟩) - dotP (P sh (π ⟨h.1, by omega⟩ sh)) (V (h.1 + 1))
      have hfact : ∀ s' : Fin S,
          epStepKernel P x₁ π ⟨h'.1, h'.2⟩ pre s' * g (snocPref pre s') =
          c * (P sh' (π ⟨h'.1, by omega⟩ sh') s' *
            (V (h'.1 + 1) s' - dotP (P sh' (π ⟨h'.1, by omega⟩ sh')) (V (h'.1 + 1)))) := by
        intro s'
        have h1 : (if hh0 : h.1 = 0 then x₁ else snocPref pre s' ⟨h.1 - 1, by omega⟩) = sh := by
          by_cases hh0 : h.1 = 0
          · simp [sh, hh0]
          · simp [sh, hh0, snocPref, Fin.snoc, show h.1 - 1 < h'.1 by omega]
        have h2 : (if hh0' : h'.1 = 0 then x₁ else snocPref pre s' ⟨h'.1 - 1, by omega⟩) = sh' := by
          by_cases hh0' : h'.1 = 0
          · simp [sh', hh0']
          · simp [sh', hh0', snocPref, Fin.snoc, show h'.1 - 1 < h'.1 by omega]
        have h3 : snocPref pre s' ⟨h.1, by omega⟩ = pre ⟨h.1, by omega⟩ := by
          simp [snocPref, Fin.snoc, hlt]
        have h4 : snocPref pre s' ⟨h'.1, Nat.lt_succ_self _⟩ = s' := snocPref_last pre s'
        have hstep : epStepKernel P x₁ π ⟨h'.1, h'.2⟩ pre s' =
            P sh' (π ⟨h'.1, by omega⟩ sh') s' := rfl
        rw [hstep]
        dsimp only [g]
        rw [h1, h2, h3, h4]
        change P sh' (π ⟨h'.1, by omega⟩ sh') s' *
            (c * (V (h'.1 + 1) s' - dotP (P sh' (π ⟨h'.1, by omega⟩ sh')) (V (h'.1 + 1)))) = _
        ring
      simp_rw [hfact, ← Finset.mul_sum]
      have hz : ∑ s' : Fin S, P sh' (π ⟨h'.1, by omega⟩ sh') s' *
          (V (h'.1 + 1) s' - dotP (P sh' (π ⟨h'.1, by omega⟩ sh')) (V (h'.1 + 1))) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hP _ _).2, one_mul]
        exact sub_self (dotP (P sh' (π ⟨h'.1, by omega⟩ sh')) (V (h'.1 + 1)))
      rw [hz, mul_zero]
    rw [hinner, mul_zero]
  -- Step 3: Diagonal expectation E[D_h^2] = ∑ s, occ h s * varP (P s (π h s)) (V (h+1))
  have hdiag : ∀ h : Fin (H - 1),
      epExpect P x₁ π (fun ep => (D h ep) ^ 2) =
        ∑ s : Fin S, occ P x₁ π h.1 (by omega) s *
          varP (P s (π ⟨h.1, by omega⟩ s)) (V (h.1 + 1)) := by
    intro h
    dsimp [epExpect]
    simp_rw [epProb_eq_fullProb]
    let g : Pref S (h.1 + 1) → ℝ := fun pre =>
      let sh := if hh0 : h.1 = 0 then x₁ else pre ⟨h.1 - 1, by omega⟩
      (V (h.1 + 1) (pre ⟨h.1, Nat.lt_succ_self _⟩) -
        dotP (P sh (π ⟨h.1, by omega⟩ sh)) (V (h.1 + 1))) ^ 2
    have hrew : ∀ ep : Fin (H - 1) → Fin S,
        (D h ep) ^ 2 = g (truncPref (by omega : h.1 + 1 ≤ H - 1) ep) := by
      intro ep
      dsimp [D, g, epState, truncPref]
      by_cases hh0 : h.1 = 0 <;> simp [hh0]
    simp_rw [hrew]
    dsimp [fullProb]
    rw [expect_trunc_eq_pref (validStepKernel_epStepKernel hP x₁ π)
      (by omega : h.1 + 1 ≤ H - 1) (le_refl (H - 1)) g]
    rw [expect_step_split (epStepKernel P x₁ π) (by omega : h.1 + 1 ≤ H - 1) g]
    have hinner : ∀ pre : Pref S h.1,
        ∑ s' : Fin S, epStepKernel P x₁ π ⟨h.1, h.2⟩ pre s' * g (snocPref pre s') =
          varP (P (if hh0 : h.1 = 0 then x₁ else pre ⟨h.1 - 1, by omega⟩)
            (π ⟨h.1, by omega⟩ (if hh0 : h.1 = 0 then x₁ else pre ⟨h.1 - 1, by omega⟩)))
            (V (h.1 + 1)) := by
      intro pre
      dsimp [varP, g, epStepKernel]
      refine Finset.sum_congr rfl fun s' _ => ?_
      by_cases hh0 : h.1 = 0
      · simp [hh0, snocPref, Fin.snoc]
      · simp [hh0, snocPref, Fin.snoc, show h.1 - 1 < h.1 by omega]
    simp_rw [hinner]
    let f : Fin S → ℝ := fun s => varP (P s (π ⟨h.1, by omega⟩ s)) (V (h.1 + 1))
    have hrew2 : ∑ pre : Pref S h.1,
        prefProb (epStepKernel P x₁ π) h.1 (by omega) pre *
          f (if hh0 : h.1 = 0 then x₁ else pre ⟨h.1 - 1, by omega⟩) =
        epExpect P x₁ π (fun ep => f (epState x₁ ep ⟨h.1, by omega⟩)) := by
      dsimp [epExpect]
      simp_rw [epProb_eq_fullProb]
      symm
      have htr2 : ∀ ep : Fin (H - 1) → Fin S,
          f (epState x₁ ep ⟨h.1, by omega⟩) =
            f (if hh0 : h.1 = 0 then x₁ else truncPref (by omega : h.1 ≤ H - 1) ep ⟨h.1 - 1, by omega⟩) := by
        intro ep; dsimp [epState, truncPref]
      simp_rw [htr2]
      exact expect_trunc_eq_pref (validStepKernel_epStepKernel hP x₁ π)
        (by omega : h.1 ≤ H - 1) (le_refl (H - 1))
        (fun pre => f (if hh0 : h.1 = 0 then x₁ else pre ⟨h.1 - 1, by omega⟩))
    change ∑ pre : Pref S h.1,
        prefProb (epStepKernel P x₁ π) h.1 (by omega) pre *
          f (if hh0 : h.1 = 0 then x₁ else pre ⟨h.1 - 1, by omega⟩) = _
    rw [hrew2, epExpect_state_eq_occ hP x₁ π h.1 (by omega) f]
  -- Step 4: Combine via E[(∑ D_h)^2] = ∑ E[D_h^2] and Popoviciu on epReturn ∈ [0, H]
  have hvar_eq : ∑ h : Fin (H - 1), ∑ s : Fin S, occ P x₁ π h.1 (by omega) s *
      varP (P s (π ⟨h.1, by omega⟩ s)) (V (h.1 + 1)) =
      epExpect P x₁ π (fun ep => (epReturn r x₁ π w ep - V 0 x₁) ^ 2) := by
    simp_rw [← hdiag, ← htelesc]
    have hsq_exp : ∀ ep : Fin (H - 1) → Fin S,
        (∑ h : Fin (H - 1), D h ep) ^ 2 =
          ∑ h : Fin (H - 1), ∑ h' : Fin (H - 1), D h ep * D h' ep := by
      intro ep
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq_exp]
    dsimp [epExpect]
    have hrhs : ∑ ep : Fin (H - 1) → Fin S, epProb P x₁ π ep *
          ∑ h : Fin (H - 1), ∑ h' : Fin (H - 1), D h ep * D h' ep =
        ∑ h : Fin (H - 1), ∑ h' : Fin (H - 1),
          ∑ ep : Fin (H - 1) → Fin S, epProb P x₁ π ep * (D h ep * D h' ep) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single h]
    · refine Finset.sum_congr rfl fun ep _ => by ring
    · intro h' _ hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hz := hortho h' h hlt
        dsimp [epExpect] at hz
        have hcomm : ∑ ep : Fin (H - 1) → Fin S, epProb P x₁ π ep * (D h ep * D h' ep) =
            ∑ ep : Fin (H - 1) → Fin S, epProb P x₁ π ep * (D h' ep * D h ep) :=
          Finset.sum_congr rfl fun ep _ => by ring
        rw [hcomm, hz]
      · exact hortho h h' hgt
    · intro hmem; exact absurd (Finset.mem_univ h) hmem
  rw [hvar_eq]
  -- Popoviciu bound on epReturn ∈ [0, H] (centered at V 0 x₁ = E[epReturn])
  have hmean : epExpect P x₁ π (fun ep => epReturn r x₁ π w ep - V 0 x₁) = 0 := by
    simp_rw [← htelesc]
    dsimp [epExpect]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun h _ => ?_
    have hz : epExpect P x₁ π (D h) = 0 := by
      dsimp [epExpect]
      simp_rw [epProb_eq_fullProb]
      let g : Pref S (h.1 + 1) → ℝ := fun pre =>
        let sh := if hh0 : h.1 = 0 then x₁ else pre ⟨h.1 - 1, by omega⟩
        V (h.1 + 1) (pre ⟨h.1, Nat.lt_succ_self _⟩) -
          dotP (P sh (π ⟨h.1, by omega⟩ sh)) (V (h.1 + 1))
      have hrew : ∀ ep : Fin (H - 1) → Fin S,
          D h ep = g (truncPref (by omega : h.1 + 1 ≤ H - 1) ep) := by
        intro ep; dsimp [D, g, epState, truncPref]; by_cases hh0 : h.1 = 0 <;> simp [hh0]
      simp_rw [hrew]
      dsimp [fullProb]
      rw [expect_trunc_eq_pref (validStepKernel_epStepKernel hP x₁ π)
        (by omega : h.1 + 1 ≤ H - 1) (le_refl (H - 1)) g]
      rw [expect_step_split (epStepKernel P x₁ π) (by omega : h.1 + 1 ≤ H - 1) g]
      refine Finset.sum_eq_zero fun pre _ => ?_
      have hinner : ∑ s' : Fin S, epStepKernel P x₁ π ⟨h.1, h.2⟩ pre s' * g (snocPref pre s') = 0 := by
        set sh := if hh0 : h.1 = 0 then x₁ else pre ⟨h.1 - 1, by omega⟩
        have hrew2 : ∀ s' : Fin S,
            epStepKernel P x₁ π ⟨h.1, h.2⟩ pre s' * g (snocPref pre s') =
              P sh (π ⟨h.1, by omega⟩ sh) s' *
                (V (h.1 + 1) s' - dotP (P sh (π ⟨h.1, by omega⟩ sh)) (V (h.1 + 1))) := by
          intro s'
          dsimp [epStepKernel, g]
          by_cases hh0 : h.1 = 0
          · simp [sh, hh0, snocPref, Fin.snoc]
          · simp [sh, hh0, snocPref, Fin.snoc, show h.1 - 1 < h.1 by omega]
        simp_rw [hrew2, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hP _ _).2, one_mul]
        exact sub_self (dotP (P sh (π ⟨h.1, by omega⟩ sh)) (V (h.1 + 1)))
      rw [hinner, mul_zero]
    exact hz
  have hshift : epExpect P x₁ π (fun ep => (epReturn r x₁ π w ep - V 0 x₁) ^ 2) ≤
      epExpect P x₁ π (fun ep => (epReturn r x₁ π w ep - (H : ℝ) / 2) ^ 2) := by
    have hdiff : epExpect P x₁ π (fun ep => (epReturn r x₁ π w ep - (H : ℝ) / 2) ^ 2) =
        epExpect P x₁ π (fun ep => (epReturn r x₁ π w ep - V 0 x₁) ^ 2) +
          (V 0 x₁ - (H : ℝ) / 2) ^ 2 := by
      dsimp [epExpect] at hmean ⊢
      have hpt : ∀ ep : Fin (H - 1) → Fin S,
          epProb P x₁ π ep * (epReturn r x₁ π w ep - (H : ℝ) / 2) ^ 2 =
          epProb P x₁ π ep * (epReturn r x₁ π w ep - V 0 x₁) ^ 2 +
          2 * (V 0 x₁ - (H : ℝ) / 2) * (epProb P x₁ π ep * (epReturn r x₁ π w ep - V 0 x₁)) +
          epProb P x₁ π ep * (V 0 x₁ - (H : ℝ) / 2) ^ 2 := by
        intro ep; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hmean, mul_zero, add_zero, sum_epProb_eq_one hP x₁ π, one_mul]
    linarith [sq_nonneg (V 0 x₁ - (H : ℝ) / 2)]
  calc epExpect P x₁ π (fun ep => (epReturn r x₁ π w ep - V 0 x₁) ^ 2)
      ≤ epExpect P x₁ π (fun ep => (epReturn r x₁ π w ep - (H : ℝ) / 2) ^ 2) := hshift
    _ ≤ epExpect P x₁ π (fun _ => (H : ℝ) ^ 2 / 4) := by
        dsimp [epExpect]
        refine Finset.sum_le_sum fun ep _ =>
          mul_le_mul_of_nonneg_left ?_ (epProb_nonneg hP x₁ π ep)
        have h0 := epReturn_nonneg hr x₁ π hw ep
        have hHle := epReturn_le_H hr x₁ π hw ep
        nlinarith
    _ = (H : ℝ) ^ 2 / 4 := by
        dsimp [epExpect]
        rw [← Finset.sum_mul, sum_epProb_eq_one hP x₁ π, one_mul]

-- ============================================================================
-- Section 7: Preference-Free Algorithm Interface, Block Factorization,
--            and Forward/Reverse Supermartingales (Lemma 7)
-- ============================================================================

structure PrefFreeAlg (S A H d : ℕ) where
  K : ℕ
  explore : (k : Fin K) → Pref S (k.1 * (H - 1)) → DetPolicy H S A
  rule : Pref S (K * (H - 1)) → (Fin d → ℝ) → DetPolicy H S A

lemma dep_fn_congr {ι : Type*} {α : ι → Type*} {β : Type*}
    (f : (i : ι) → α i → β) {i₁ i₂ : ι} (hi : i₁ = i₂)
    {x₁ : α i₁} {x₂ : α i₂} (hx : HEq x₁ x₂) : f i₁ x₁ = f i₂ x₂ := by
  subst hi; subst hx; rfl

lemma fin_val_eq_of_heq {a b : ℕ} (h : a = b) {i : Fin a} {j : Fin b} (hij : HEq i j) :
    i.1 = j.1 := by
  subst h; subst hij; rfl

def concatBlock {S k m : ℕ} (pre : Pref S (k * m)) (ep : Pref S m) : Pref S ((k + 1) * m) :=
  fun i =>
    if hi : i.1 < k * m then pre ⟨i.1, hi⟩
    else ep ⟨i.1 - k * m, by
      have hi2 : i.1 < (k + 1) * m := i.2
      have hmul : (k + 1) * m = k * m + m := Nat.succ_mul k m
      omega⟩

def tailBlock {S k m : ℕ} (pre' : Pref S ((k + 1) * m)) : Pref S m :=
  fun i => pre' ⟨k * m + i.1, by rw [Nat.succ_mul]; omega⟩

lemma truncPref_concatBlock {S k m : ℕ} (pre : Pref S (k * m)) (ep : Pref S m) :
    truncPref (Nat.mul_le_mul_right m (Nat.le_succ k)) (concatBlock pre ep) = pre := by
  ext i
  simp [truncPref, concatBlock, i.2]

lemma tailBlock_concatBlock {S k m : ℕ} (pre : Pref S (k * m)) (ep : Pref S m) :
    tailBlock (concatBlock pre ep) = ep := by
  ext i
  dsimp [tailBlock, concatBlock]
  rw [dif_neg (by omega : ¬ (k * m + i.1 < k * m))]
  have hidx : (⟨k * m + i.1 - k * m, by omega⟩ : Fin m) = i :=
    Fin.ext (Nat.add_sub_cancel_left (k * m) i.1)
  rw [hidx]

lemma concatBlock_trunc_tail {S k m : ℕ} (pre' : Pref S ((k + 1) * m)) :
    concatBlock (truncPref (Nat.mul_le_mul_right m (Nat.le_succ k)) pre') (tailBlock pre') =
      pre' := by
  ext i
  dsimp [concatBlock, truncPref, tailBlock]
  split_ifs with hi
  · rfl
  · have hidx : (⟨k * m + (i.1 - k * m), by
        have hi2 : i.1 < (k + 1) * m := i.2
        have hmul : (k + 1) * m = k * m + m := Nat.succ_mul k m
        omega⟩ : Fin ((k + 1) * m)) = i :=
      Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi))
    rw [hidx]

def blockEquiv (S k m : ℕ) : (Pref S (k * m) × Pref S m) ≃ Pref S ((k + 1) * m) where
  toFun p := concatBlock p.1 p.2
  invFun pre' := (truncPref (Nat.mul_le_mul_right m (Nat.le_succ k)) pre', tailBlock pre')
  left_inv p := Prod.ext (truncPref_concatBlock p.1 p.2) (tailBlock_concatBlock p.1 p.2)
  right_inv pre' := concatBlock_trunc_tail pre'

-- Step kernel induced by executing `explore` for K episodes in stationary MDP P
def algStepKernel {S A H K : ℕ} (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (explore : (k : Fin K) → Pref S (k.1 * (H - 1)) → DetPolicy H S A)
    (t : Fin (K * (H - 1))) (pre : Pref S t.1) : Fin S → ℝ :=
  if hm : H - 1 = 0 then fun _ => 0
  else
    let m := H - 1
    let k := t.1 / m
    let h := t.1 % m
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hk : k < K := (Nat.div_lt_iff_lt_mul hm_pos).mpr t.2
    have hkm_le : k * m ≤ t.1 := Nat.div_mul_le_self t.1 m
    let π := explore ⟨k, hk⟩ (truncPref hkm_le pre)
    let s := if hh0 : h = 0 then x₁ else pre ⟨t.1 - 1, by
      have : 0 < h := Nat.pos_of_ne_zero hh0
      have : t.1 = m * k + h := (Nat.div_add_mod t.1 m).symm
      omega⟩
    P s (π ⟨h, by
      have : h < m := Nat.mod_lt t.1 hm_pos
      omega⟩ s)

lemma validStepKernel_algStepKernel {S A H K : ℕ} {P : Fin S → Fin A → Fin S → ℝ}
    (hP : ValidKernel P) (x₁ : Fin S)
    (explore : (k : Fin K) → Pref S (k.1 * (H - 1)) → DetPolicy H S A) :
    ValidStepKernel (algStepKernel P x₁ explore) := by
  intro t pre
  dsimp [algStepKernel]
  by_cases hm : H - 1 = 0
  · exfalso
    have ht : t.1 < K * (H - 1) := t.2
    have h0 : K * (H - 1) = 0 := by rw [hm, mul_zero]
    omega
  · rw [dif_neg hm]; exact hP _ _

lemma algStepKernel_at_block {S A H K : ℕ} (hH : 2 ≤ H)
    (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (explore : (k : Fin K) → Pref S (k.1 * (H - 1)) → DetPolicy H S A)
    (k : Fin K) (pre : Pref S (k.1 * (H - 1))) (ep : Pref S (H - 1))
    (h : Fin (H - 1)) (ht_lt : k.1 * (H - 1) + h.1 < K * (H - 1))
    (ht_le : k.1 * (H - 1) + h.1 ≤ (k.1 + 1) * (H - 1)) :
    algStepKernel P x₁ explore ⟨k.1 * (H - 1) + h.1, ht_lt⟩
      (truncPref ht_le (concatBlock pre ep)) =
      P (epState x₁ ep ⟨h.1, by omega⟩)
        (explore k pre ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩)) := by
  have hm_ne : H - 1 ≠ 0 := by omega
  have hm_pos : 0 < H - 1 := by omega
  dsimp only [algStepKernel]
  rw [dif_neg hm_ne]
  have hdiv : (k.1 * (H - 1) + h.1) / (H - 1) = k.1 := by
    rw [mul_comm k.1 (H - 1), Nat.mul_add_div hm_pos, Nat.div_eq_of_lt h.2, add_zero]
  have hmod : (k.1 * (H - 1) + h.1) % (H - 1) = h.1 := by
    rw [mul_comm k.1 (H - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt h.2]
  have hpi_eq :
      explore ⟨(k.1 * (H - 1) + h.1) / (H - 1), (Nat.div_lt_iff_lt_mul hm_pos).mpr ht_lt⟩
        (truncPref (Nat.div_mul_le_self (k.1 * (H - 1) + h.1) (H - 1))
          (truncPref ht_le (concatBlock pre ep))) =
      explore k pre := by
    refine dep_fn_congr explore (Fin.ext hdiv) ?_
    have heq_n : ((k.1 * (H - 1) + h.1) / (H - 1)) * (H - 1) = k.1 * (H - 1) :=
      congrArg (· * (H - 1)) hdiv
    refine Function.hfunext (congrArg Fin heq_n) fun i1 i2 hi => ?_
    have hval : i1.1 = i2.1 := fin_val_eq_of_heq heq_n hi
    dsimp [truncPref, concatBlock]
    rw [dif_pos (by have := i2.2; omega : i1.1 < k.1 * (H - 1))]
    exact heq_of_eq (congrArg pre (Fin.ext hval))
  have hs_eq :
      (if hh0 : (k.1 * (H - 1) + h.1) % (H - 1) = 0 then x₁
       else truncPref ht_le (concatBlock pre ep)
         ⟨k.1 * (H - 1) + h.1 - 1, by
           have : 0 < (k.1 * (H - 1) + h.1) % (H - 1) := Nat.pos_of_ne_zero hh0
           have : k.1 * (H - 1) + h.1 = (H - 1) * ((k.1 * (H - 1) + h.1) / (H - 1)) +
             (k.1 * (H - 1) + h.1) % (H - 1) := (Nat.div_add_mod _ _).symm
           omega⟩) =
      epState x₁ ep ⟨h.1, by omega⟩ := by
    dsimp [epState, truncPref]
    by_cases hh0 : h.1 = 0
    · rw [dif_pos (by omega), dif_pos hh0]
    · rw [dif_neg (by omega), dif_neg hh0]
      dsimp [concatBlock]
      rw [dif_neg (by omega : ¬ (k.1 * (H - 1) + h.1 - 1 < k.1 * (H - 1)))]
      exact congrArg ep (Fin.ext (by dsimp only; omega))
  rw [hpi_eq, hs_eq]
  have hfin_h : (⟨(k.1 * (H - 1) + h.1) % (H - 1), by
      have : (k.1 * (H - 1) + h.1) % (H - 1) < H - 1 := Nat.mod_lt _ hm_pos
      omega⟩ : Fin H) = ⟨h.1, by omega⟩ := Fin.ext hmod
  rw [hfin_h]

lemma block_prefProb_factor {S A H K : ℕ} (hH : 2 ≤ H)
    (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (explore : (k : Fin K) → Pref S (k.1 * (H - 1)) → DetPolicy H S A)
    (k : Fin K) (pre : Pref S (k.1 * (H - 1))) (ep : Pref S (H - 1)) :
    prefProb (algStepKernel P x₁ explore) ((k.1 + 1) * (H - 1))
      (Nat.mul_le_mul_right (H - 1) (Nat.succ_le_of_lt k.2))
      (concatBlock pre ep) =
    prefProb (algStepKernel P x₁ explore) (k.1 * (H - 1))
      (Nat.mul_le_mul_right (H - 1) (le_of_lt k.2)) pre *
    epProb P x₁ (explore k pre) ep := by
  let m := H - 1
  dsimp [prefProb, epProb]
  have hlen : (k.1 + 1) * m = k.1 * m + m := Nat.succ_mul k.1 m
  let e : Fin (k.1 * m) ⊕ Fin m ≃ Fin ((k.1 + 1) * m) :=
    finSumFinEquiv.trans (finCongr hlen.symm)
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hi_val : (e (Sum.inl i)).1 = i.1 := by simp [e]
    have hval : concatBlock pre ep (e (Sum.inl i)) = pre i := by
      dsimp [concatBlock]
      rw [dif_pos (by omega : (e (Sum.inl i)).1 < k.1 * m)]
      exact congrArg pre (Fin.ext hi_val)
    rw [hval]
    have hker : algStepKernel P x₁ explore
        ⟨(e (Sum.inl i)).1, lt_of_lt_of_le (e (Sum.inl i)).2
          (Nat.mul_le_mul_right m (Nat.succ_le_of_lt k.2))⟩
        (truncPref (le_of_lt (e (Sum.inl i)).2) (concatBlock pre ep)) =
        algStepKernel P x₁ explore
        ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_le_mul_right m (le_of_lt k.2))⟩
        (truncPref (le_of_lt i.2) pre) := by
      refine dep_fn_congr (algStepKernel P x₁ explore) (Fin.ext hi_val) ?_
      refine Function.hfunext (by rw [hi_val]) fun j1 j2 hj => ?_
      have hjv : j1.1 = j2.1 := by cases hj; rfl
      dsimp [truncPref, concatBlock]
      have hj1_lt : j1.1 < k.1 * m := by
        have hj2 : j2.1 < i.1 := j2.2
        have hi2 : i.1 < k.1 * m := i.2
        omega
      rw [dif_pos hj1_lt]
      exact heq_of_eq (congrArg pre (Fin.ext hjv))
    exact congrFun hker (pre i)
  · refine Finset.prod_congr rfl fun h _ => ?_
    have hh_val : (e (Sum.inr h)).1 = k.1 * m + h.1 := by simp [e]
    have hval : concatBlock pre ep (e (Sum.inr h)) = ep h := by
      dsimp [concatBlock]
      rw [dif_neg (by omega : ¬ ((e (Sum.inr h)).1 < k.1 * m))]
      exact congrArg ep (Fin.ext (by dsimp only; dsimp only [m] at hh_val; omega))
    rw [hval]
    have ht_lt : k.1 * m + h.1 < K * m := by
      have : (k.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt k.2)
      rw [Nat.succ_mul] at this; omega
    have ht_le : k.1 * m + h.1 ≤ (k.1 + 1) * m := by rw [Nat.succ_mul]; omega
    have hker : algStepKernel P x₁ explore
        ⟨(e (Sum.inr h)).1, lt_of_lt_of_le (e (Sum.inr h)).2
          (Nat.mul_le_mul_right m (Nat.succ_le_of_lt k.2))⟩
        (truncPref (le_of_lt (e (Sum.inr h)).2) (concatBlock pre ep)) =
        algStepKernel P x₁ explore ⟨k.1 * m + h.1, ht_lt⟩
          (truncPref ht_le (concatBlock pre ep)) := by
      refine dep_fn_congr (algStepKernel P x₁ explore) (Fin.ext hh_val) ?_
      refine Function.hfunext (by rw [hh_val]) fun j1 j2 hj => ?_
      have hjv : j1.1 = j2.1 := by cases hj; rfl
      dsimp [truncPref]
      exact heq_of_eq (congrArg (concatBlock pre ep) (Fin.ext hjv))
    rw [hker]
    exact congrFun (algStepKernel_at_block hH P x₁ explore k pre ep h ht_lt ht_le) (ep h)

lemma block_expect_split {S A H K : ℕ} (hH : 2 ≤ H)
    (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (explore : (k : Fin K) → Pref S (k.1 * (H - 1)) → DetPolicy H S A)
    (k : Fin K) (f : Pref S ((k.1 + 1) * (H - 1)) → ℝ) :
    ∑ pre' : Pref S ((k.1 + 1) * (H - 1)),
      prefProb (algStepKernel P x₁ explore) ((k.1 + 1) * (H - 1))
        (Nat.mul_le_mul_right (H - 1) (Nat.succ_le_of_lt k.2)) pre' * f pre' =
    ∑ pre : Pref S (k.1 * (H - 1)),
      prefProb (algStepKernel P x₁ explore) (k.1 * (H - 1))
        (Nat.mul_le_mul_right (H - 1) (le_of_lt k.2)) pre *
      epExpect P x₁ (explore k pre) (fun ep => f (concatBlock pre ep)) := by
  rw [← (blockEquiv S k.1 (H - 1)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pre _ => ?_
  dsimp [epExpect, blockEquiv]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ep _ => ?_
  rw [block_prefProb_factor hH P x₁ explore k pre ep]
  ring

-- Extract episode k's transition outcomes and prior prefix from a trajectory
def episodeSlice {S H K : ℕ} (ω : Pref S (K * (H - 1))) (k : Fin K) : Pref S (H - 1) :=
  fun h => ω ⟨k.1 * (H - 1) + h.1, by
    have : (k.1 + 1) * (H - 1) ≤ K * (H - 1) :=
      Nat.mul_le_mul_right (H - 1) (Nat.succ_le_of_lt k.2)
    rw [Nat.succ_mul] at this; omega⟩

def episodePrefix {S H K : ℕ} (ω : Pref S (K * (H - 1))) (k : ℕ) (hk : k ≤ K) :
    Pref S (k * (H - 1)) :=
  truncPref (Nat.mul_le_mul_right (H - 1) hk) ω

-- Unified exponential supermartingale tail lemma over episode blocks
lemma block_exp_supermartingale {S A H K : ℕ} (hH : 2 ≤ H)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    (explore : (k : Fin K) → Pref S (k.1 * (H - 1)) → DetPolicy H S A)
    (F : (k : Fin K) → Pref S (k.1 * (H - 1)) → Pref S (H - 1) → ℝ)
    (hstep : ∀ (k : Fin K) (pre : Pref S (k.1 * (H - 1))),
      epExpect P x₁ (explore k pre) (fun ep => Real.exp (F k pre ep)) ≤ 1)
    {δ' : ℝ} (hδ'0 : 0 < δ') :
    probEvent (algStepKernel P x₁ explore) (fun ω =>
      ∑ k : Fin K, F k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
        Real.log (1 / δ')) ≥ 1 - δ' := by
  let Kstep := algStepKernel P x₁ explore
  have hK := validStepKernel_algStepKernel hP x₁ explore
  let L : (k : ℕ) → (hk : k ≤ K) → Pref S (k * (H - 1)) → ℝ := fun k hk pre =>
    ∏ j : Fin k, Real.exp (F ⟨j.1, lt_of_lt_of_le j.2 hk⟩
      (episodePrefix (H := H) (K := k) pre j.1 (le_of_lt j.2))
      (episodeSlice (H := H) (K := k) pre j))
  have hEL : ∀ (k : ℕ) (hk : k ≤ K),
      ∑ pre : Pref S (k * (H - 1)),
        prefProb Kstep (k * (H - 1)) (Nat.mul_le_mul_right (H - 1) hk) pre * L k hk pre ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro h0
      have hL0 : ∀ pre : Pref S (0 * (H - 1)), L 0 h0 pre = 1 := fun _ => by simp [L]
      simp_rw [hL0, mul_one]
      exact (sum_prefProb_eq_one hK (0 * (H - 1)) _).le
    | succ k ih =>
      intro hk
      let kf : Fin K := ⟨k, by omega⟩
      rw [block_expect_split hH P x₁ explore kf (L (k + 1) hk)]
      calc ∑ pre : Pref S (k * (H - 1)),
              prefProb Kstep (k * (H - 1)) (Nat.mul_le_mul_right (H - 1) (le_of_lt kf.2)) pre *
              epExpect P x₁ (explore kf pre) (fun ep => L (k + 1) hk (concatBlock pre ep))
          ≤ ∑ pre : Pref S (k * (H - 1)),
              prefProb Kstep (k * (H - 1)) (Nat.mul_le_mul_right (H - 1) (le_of_lt kf.2)) pre *
              L k (by omega) pre := by
            refine Finset.sum_le_sum fun pre _ =>
              mul_le_mul_of_nonneg_left ?_ (prefProb_nonneg hK _ _ pre)
            have hfac : ∀ ep : Pref S (H - 1),
                L (k + 1) hk (concatBlock pre ep) = L k (by omega) pre * Real.exp (F kf pre ep) := by
              intro ep
              dsimp [L]
              rw [Fin.prod_univ_castSucc]
              congr 1
              · refine Finset.prod_congr rfl fun j _ => ?_
                have hpreJ : episodePrefix (H := H) (K := k + 1) (concatBlock pre ep)
                    j.castSucc.1 (le_of_lt j.castSucc.2) =
                    episodePrefix (H := H) (K := k) pre j.1 (le_of_lt j.2) := by
                  ext i; dsimp [episodePrefix, truncPref, concatBlock]
                  rw [dif_pos (by
                    have : j.1 * (H - 1) ≤ k * (H - 1) := Nat.mul_le_mul_right _ (le_of_lt j.2)
                    omega)]
                have hepJ : episodeSlice (H := H) (K := k + 1) (concatBlock pre ep) j.castSucc =
                    episodeSlice (H := H) (K := k) pre j := by
                  ext h; dsimp [episodeSlice, concatBlock]
                  rw [dif_pos (by
                    have : (j.1 + 1) * (H - 1) ≤ k * (H - 1) :=
                      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.2)
                    rw [Nat.succ_mul] at this; omega)]
                rw [hpreJ, hepJ]
                rfl
              · have hpreL : episodePrefix (H := H) (K := k + 1) (concatBlock pre ep)
                    (Fin.last k).1 (le_of_lt (Fin.last k).2) = pre :=
                  truncPref_concatBlock pre ep
                have hepL : episodeSlice (H := H) (K := k + 1) (concatBlock pre ep) (Fin.last k) = ep :=
                  tailBlock_concatBlock pre ep
                change Real.exp (F kf (episodePrefix (H := H) (K := k + 1) (concatBlock pre ep)
                    (Fin.last k).1 (le_of_lt (Fin.last k).2))
                  (episodeSlice (H := H) (K := k + 1) (concatBlock pre ep) (Fin.last k))) = _
                rw [hpreL, hepL]
            dsimp [epExpect]
            simp_rw [hfac]
            have hrew : ∑ ep : Pref S (H - 1), epProb P x₁ (explore kf pre) ep *
                (L k (by omega) pre * Real.exp (F kf pre ep)) =
                L k (by omega) pre *
                  epExpect P x₁ (explore kf pre) (fun ep => Real.exp (F kf pre ep)) := by
              dsimp [epExpect]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ep _ => by ring
            rw [hrew]
            have hLnn : 0 ≤ L k (by omega) pre :=
              Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
            calc L k (by omega) pre *
                  epExpect P x₁ (explore kf pre) (fun ep => Real.exp (F kf pre ep))
                ≤ L k (by omega) pre * 1 := mul_le_mul_of_nonneg_left (hstep kf pre) hLnn
              _ = L k (by omega) pre := mul_one _
        _ ≤ 1 := ih (by omega)
  have hmarkov := markov_ineq hK (f := L K (le_refl K))
    (fun ω => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (one_div_pos.mpr hδ'0)
  have hprob_bad : probEvent Kstep (fun ω => 1 / δ' ≤ L K (le_refl K) ω) ≤ δ' := by
    calc probEvent Kstep (fun ω => 1 / δ' ≤ L K (le_refl K) ω)
        ≤ expectVal Kstep (L K (le_refl K)) / (1 / δ') := hmarkov
      _ ≤ 1 / (1 / δ') := div_le_div_of_nonneg_right (hEL K (le_refl K)) (one_div_pos.mpr hδ'0).le
      _ = δ' := by field_simp [hδ'0.ne']
  have hgood_imp : ∀ ω : Pref S (K * (H - 1)), ¬ (1 / δ' ≤ L K (le_refl K) ω) →
      ∑ k : Fin K, F k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
        Real.log (1 / δ') := by
    intro ω hlt
    push_neg at hlt
    have hL_eq : L K (le_refl K) ω =
        Real.exp (∑ k : Fin K, F k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)) := by
      dsimp [L]; rw [← Real.exp_sum]
    rw [hL_eq] at hlt
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at hlog
    exact hlog.le
  have hcompl := probEvent_compl hK (fun ω => 1 / δ' ≤ L K (le_refl K) ω)
  have hmono := probEvent_mono hK hgood_imp
  linarith

-- Lemma 7(1): Forward Exponential Supermartingale for Bounded Nonnegative Episode Sequences
theorem forward_exp_supermartingale {S A H K : ℕ} (hH : 2 ≤ H)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    (explore : (k : Fin K) → Pref S (k.1 * (H - 1)) → DetPolicy H S A)
    (W : (k : Fin K) → Pref S (k.1 * (H - 1)) → Pref S (H - 1) → ℝ)
    {B δ' : ℝ} (hB : 0 < B) (hδ'0 : 0 < δ')
    (hW0 : ∀ k pre ep, 0 ≤ W k pre ep) (hWB : ∀ k pre ep, W k pre ep ≤ B) :
    probEvent (algStepKernel P x₁ explore) (fun ω =>
      ∑ k : Fin K, epExpect P x₁ (explore k (episodePrefix ω k.1 (le_of_lt k.2)))
        (W k (episodePrefix ω k.1 (le_of_lt k.2))) ≤
      2 * (∑ k : Fin K, W k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)) +
        2 * B * Real.log (1 / δ')) ≥ 1 - δ' := by
  let μ : (k : Fin K) → Pref S (k.1 * (H - 1)) → ℝ := fun k pre =>
    epExpect P x₁ (explore k pre) (W k pre)
  let F : (k : Fin K) → Pref S (k.1 * (H - 1)) → Pref S (H - 1) → ℝ := fun k pre ep =>
    (1 / 2) * (μ k pre / B) - Real.log 2 * (W k pre ep / B)
  have hstep : ∀ (k : Fin K) (pre : Pref S (k.1 * (H - 1))),
      epExpect P x₁ (explore k pre) (fun ep => Real.exp (F k pre ep)) ≤ 1 := by
    intro k pre
    dsimp [epExpect, F]
    have hsplit : ∀ ep : Pref S (H - 1),
        Real.exp ((1 / 2) * (μ k pre / B) - Real.log 2 * (W k pre ep / B)) =
        Real.exp ((1 / 2) * (μ k pre / B)) * Real.exp (-(Real.log 2) * (W k pre ep / B)) := by
      intro ep; rw [← Real.exp_add]; congr 1; ring
    simp_rw [hsplit]
    have hrew : ∑ ep : Pref S (H - 1), epProb P x₁ (explore k pre) ep *
        (Real.exp ((1 / 2) * (μ k pre / B)) * Real.exp (-(Real.log 2) * (W k pre ep / B))) =
        Real.exp ((1 / 2) * (μ k pre / B)) *
          ∑ ep : Pref S (H - 1), epProb P x₁ (explore k pre) ep *
            Real.exp (-(Real.log 2) * (W k pre ep / B)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ep _ => by ring
    rw [hrew]
    have hsum_le : ∑ ep : Pref S (H - 1), epProb P x₁ (explore k pre) ep *
        Real.exp (-(Real.log 2) * (W k pre ep / B)) ≤ Real.exp (-((1 / 2) * (μ k pre / B))) := by
      calc ∑ ep : Pref S (H - 1), epProb P x₁ (explore k pre) ep *
            Real.exp (-(Real.log 2) * (W k pre ep / B))
          ≤ ∑ ep : Pref S (H - 1), epProb P x₁ (explore k pre) ep * (1 - (W k pre ep / B) / 2) := by
            refine Finset.sum_le_sum fun ep _ =>
              mul_le_mul_of_nonneg_left ?_ (epProb_nonneg hP x₁ _ ep)
            exact exp_neg_log_two_mul_le (div_nonneg (hW0 k pre ep) hB.le)
              ((div_le_one hB).mpr (hWB k pre ep))
        _ = 1 - (1 / 2) * (μ k pre / B) := by
            have hpt : ∀ ep : Pref S (H - 1),
                epProb P x₁ (explore k pre) ep * (1 - (W k pre ep / B) / 2) =
                epProb P x₁ (explore k pre) ep -
                  (1 / (2 * B)) * (epProb P x₁ (explore k pre) ep * W k pre ep) := by
              intro ep; field_simp [hB.ne']
            simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_epProb_eq_one hP x₁ _]
            change 1 - 1 / (2 * B) * μ k pre = 1 - 1 / 2 * (μ k pre / B); ring
        _ ≤ Real.exp (-((1 / 2) * (μ k pre / B))) := by
            linarith [Real.add_one_le_exp (-((1 / 2) * (μ k pre / B)))]
    calc Real.exp ((1 / 2) * (μ k pre / B)) *
          ∑ ep : Pref S (H - 1), epProb P x₁ (explore k pre) ep *
            Real.exp (-(Real.log 2) * (W k pre ep / B))
        ≤ Real.exp ((1 / 2) * (μ k pre / B)) * Real.exp (-((1 / 2) * (μ k pre / B))) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hbase := block_exp_supermartingale hH hP x₁ explore F hstep hδ'0
  refine hbase.trans (probEvent_mono (validStepKernel_algStepKernel hP x₁ explore) ?_)
  intro ω hle
  dsimp [F] at hle
  rw [Finset.sum_sub_distrib] at hle
  have h1 : ∑ k : Fin K, 1 / 2 * (μ k (episodePrefix ω k.1 (le_of_lt k.2)) / B) =
      (1 / (2 * B)) * ∑ k : Fin K, μ k (episodePrefix ω k.1 (le_of_lt k.2)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k : Fin K, Real.log 2 * (W k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) / B) =
      (Real.log 2 / B) * ∑ k : Fin K, W k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * B by positivity)
  have hlhs : 2 * B * ((1 / (2 * B)) * ∑ k : Fin K, μ k (episodePrefix ω k.1 (le_of_lt k.2)) -
      (Real.log 2 / B) * ∑ k : Fin K, W k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)) =
      (∑ k : Fin K, μ k (episodePrefix ω k.1 (le_of_lt k.2))) -
        2 * Real.log 2 * ∑ k : Fin K, W k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) := by
    field_simp [hB.ne']
  rw [hlhs] at hmul
  have hWsum_nn : 0 ≤ ∑ k : Fin K, W k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) :=
    Finset.sum_nonneg fun k _ => hW0 k _ _
  have hlog2 := log_two_lt_one
  nlinarith

-- Lemma 7(2): Reverse Exponential Supermartingale for Bounded Nonnegative Episode Sequences
theorem reverse_exp_supermartingale {S A H K : ℕ} (hH : 2 ≤ H)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    (explore : (k : Fin K) → Pref S (k.1 * (H - 1)) → DetPolicy H S A)
    (W : (k : Fin K) → Pref S (k.1 * (H - 1)) → Pref S (H - 1) → ℝ)
    {B δ' : ℝ} (hB : 0 < B) (hδ'0 : 0 < δ')
    (hW0 : ∀ k pre ep, 0 ≤ W k pre ep) (hWB : ∀ k pre ep, W k pre ep ≤ B) :
    probEvent (algStepKernel P x₁ explore) (fun ω =>
      ∑ k : Fin K, W k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
      2 * (∑ k : Fin K, epExpect P x₁ (explore k (episodePrefix ω k.1 (le_of_lt k.2)))
        (W k (episodePrefix ω k.1 (le_of_lt k.2)))) +
        2 * B * Real.log (1 / δ')) ≥ 1 - δ' := by
  let μ : (k : Fin K) → Pref S (k.1 * (H - 1)) → ℝ := fun k pre =>
    epExpect P x₁ (explore k pre) (W k pre)
  let F : (k : Fin K) → Pref S (k.1 * (H - 1)) → Pref S (H - 1) → ℝ := fun k pre ep =>
    Real.log 2 * (W k pre ep / B) - μ k pre / B
  have hstep : ∀ (k : Fin K) (pre : Pref S (k.1 * (H - 1))),
      epExpect P x₁ (explore k pre) (fun ep => Real.exp (F k pre ep)) ≤ 1 := by
    intro k pre
    dsimp [epExpect, F]
    have hsplit : ∀ ep : Pref S (H - 1),
        Real.exp (Real.log 2 * (W k pre ep / B) - μ k pre / B) =
        Real.exp (-(μ k pre / B)) * Real.exp (Real.log 2 * (W k pre ep / B)) := by
      intro ep; rw [← Real.exp_add]; congr 1; ring
    simp_rw [hsplit]
    have hrew : ∑ ep : Pref S (H - 1), epProb P x₁ (explore k pre) ep *
        (Real.exp (-(μ k pre / B)) * Real.exp (Real.log 2 * (W k pre ep / B))) =
        Real.exp (-(μ k pre / B)) *
          ∑ ep : Pref S (H - 1), epProb P x₁ (explore k pre) ep *
            Real.exp (Real.log 2 * (W k pre ep / B)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ep _ => by ring
    rw [hrew]
    have hsum_le : ∑ ep : Pref S (H - 1), epProb P x₁ (explore k pre) ep *
        Real.exp (Real.log 2 * (W k pre ep / B)) ≤ Real.exp (μ k pre / B) := by
      calc ∑ ep : Pref S (H - 1), epProb P x₁ (explore k pre) ep *
            Real.exp (Real.log 2 * (W k pre ep / B))
          ≤ ∑ ep : Pref S (H - 1), epProb P x₁ (explore k pre) ep * (1 + W k pre ep / B) := by
            refine Finset.sum_le_sum fun ep _ =>
              mul_le_mul_of_nonneg_left ?_ (epProb_nonneg hP x₁ _ ep)
            exact exp_log_two_mul_le (div_nonneg (hW0 k pre ep) hB.le)
              ((div_le_one hB).mpr (hWB k pre ep))
        _ = 1 + μ k pre / B := by
            have hpt : ∀ ep : Pref S (H - 1),
                epProb P x₁ (explore k pre) ep * (1 + W k pre ep / B) =
                epProb P x₁ (explore k pre) ep +
                  (1 / B) * (epProb P x₁ (explore k pre) ep * W k pre ep) := by
              intro ep; field_simp [hB.ne']
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_epProb_eq_one hP x₁ _]
            change 1 + 1 / B * μ k pre = 1 + μ k pre / B; ring
        _ ≤ Real.exp (μ k pre / B) := by
            linarith [Real.add_one_le_exp (μ k pre / B)]
    calc Real.exp (-(μ k pre / B)) *
          ∑ ep : Pref S (H - 1), epProb P x₁ (explore k pre) ep *
            Real.exp (Real.log 2 * (W k pre ep / B))
        ≤ Real.exp (-(μ k pre / B)) * Real.exp (μ k pre / B) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hbase := block_exp_supermartingale hH hP x₁ explore F hstep hδ'0
  refine hbase.trans (probEvent_mono (validStepKernel_algStepKernel hP x₁ explore) ?_)
  intro ω hle
  dsimp [F] at hle
  rw [Finset.sum_sub_distrib] at hle
  have h1 : ∑ k : Fin K, Real.log 2 * (W k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) / B) =
      (Real.log 2 / B) * ∑ k : Fin K, W k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k : Fin K, μ k (episodePrefix ω k.1 (le_of_lt k.2)) / B =
      (1 / B) * ∑ k : Fin K, μ k (episodePrefix ω k.1 (le_of_lt k.2)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * B by positivity)
  have hlhs : 2 * B * ((Real.log 2 / B) * ∑ k : Fin K, W k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) -
      (1 / B) * ∑ k : Fin K, μ k (episodePrefix ω k.1 (le_of_lt k.2))) =
      2 * Real.log 2 * ∑ k : Fin K, W k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) -
        2 * ∑ k : Fin K, μ k (episodePrefix ω k.1 (le_of_lt k.2)) := by
    field_simp [hB.ne']
  rw [hlhs] at hmul
  have hWsum_nn : 0 ≤ ∑ k : Fin K, W k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) :=
    Finset.sum_nonneg fun k _ => hW0 k _ _
  have hlog2 := log_two_gt_half
  nlinarith

-- ============================================================================
-- Section 8: Explicit PF-UCB-B Parameters, Planning Subroutine, and Causal Loop
-- ============================================================================

def paramQ (S A H d : ℕ) (ε δ : ℝ) : ℝ :=
  10000 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (d : ℝ) / (ε * δ)

def paramZeta (S A H d : ℕ) (ε δ : ℝ) : ℝ :=
  ε / ((H : ℝ) * paramQ S A H d ε δ)

def paramW (S A H d : ℕ) (ε : ℝ) : ℝ :=
  300000 * ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2 +
    60000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε

def paramB0 (S A H d : ℕ) (ε δ : ℝ) : ℝ :=
  200000 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (d : ℝ) ^ 2 / (ε ^ 2 * δ ^ 2)

def paramK (S A H d : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (36 * paramW S A H d ε *
    (Real.log (paramW S A H d ε * paramB0 S A H d ε δ)) ^ 2)

def paramIota0 (S A H d : ℕ) (ε δ : ℝ) : ℝ :=
  Real.log (8 * (S : ℝ) ^ 2 * (A : ℝ) * (paramK S A H d ε δ : ℝ) * (H : ℝ) / δ)

def paramIota2 (δ : ℝ) : ℝ :=
  Real.log (6 / δ)

def paramMw (S A H d : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil ((d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ)

def paramMv (S A H d : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil ((H : ℝ) / paramZeta S A H d ε δ)

def paramIota1 (S A H d : ℕ) (ε δ : ℝ) : ℝ :=
  if d ≤ S then
    Real.log (8 * (S : ℝ) * (A : ℝ) * (paramK S A H d ε δ : ℝ) * (H : ℝ) ^ 2 / δ) +
      (d : ℝ) * Real.log ((paramMw S A H d ε δ : ℝ) + 1)
  else
    Real.log (8 * (S : ℝ) * (A : ℝ) * (paramK S A H d ε δ : ℝ) * (H : ℝ) / δ) +
      (S : ℝ) * Real.log ((paramMv S A H d ε δ : ℝ) + 1)

def paramMalg (H d : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (4 * (d : ℝ) * (H : ℝ) / ε)

def Wfin (H d : ℕ) (ε : ℝ) : Finset (Fin d → ℕ) :=
  simplexGrid d (paramMalg H d ε)

-- Basic positivity and lower bounds for H ≥ 2 parameters
lemma paramQ_ge {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    20000 ≤ paramQ S A H d ε δ := by
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hεδ : ε * δ < 1 := by nlinarith
  have h1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
  have h2 : (2 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith
  have hnum : (20000 : ℝ) ≤ 10000 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (d : ℝ) := by nlinarith
  dsimp [paramQ]
  rw [le_div_iff₀ (mul_pos hε0 hδ0)]
  nlinarith

lemma paramZeta_pos {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < paramZeta S A H d ε δ := by
  have hQ : 0 < paramQ S A H d ε δ := lt_of_lt_of_le (by norm_num) (paramQ_ge hS hA hH hd hε0 hε1 hδ0 hδ1)
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  dsimp [paramZeta]; positivity

lemma paramW_ge {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1000000 ≤ paramW S A H d ε := by
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hdm : (1 : ℝ) ≤ ((min d S : ℕ) : ℝ) := by exact_mod_cast (le_min hd hS)
  have h1 : (1200000 : ℝ) ≤ 300000 * ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε0)]
    have hε2 : ε ^ 2 < 1 := by nlinarith
    have hH2 : (4 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
    have hp1 : (4 : ℝ) ≤ ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 := by nlinarith
    have hp2 : (4 : ℝ) ≤ ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) := by nlinarith
    have hnum : (1200000 : ℝ) ≤ 300000 * ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) := by
      nlinarith
    nlinarith
  have h2 : 0 ≤ 60000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε := by positivity
  dsimp [paramW]; linarith

lemma paramB0_ge {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    6000000 ≤ paramB0 S A H d ε δ := by
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : ε ^ 2 * δ ^ 2 < 1 := by
    have h1 : ε ^ 2 < 1 := by nlinarith
    have h2 : δ ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg ε, sq_nonneg δ]
  dsimp [paramB0]
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hε0) (sq_pos_of_pos hδ0))]
  have hH5 : (32 : ℝ) ≤ (H : ℝ) ^ 5 := by
    have : (2 : ℝ) ^ 5 ≤ (H : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hHr 5
    norm_num at this; exact this
  have hS3 : (1 : ℝ) ≤ (S : ℝ) ^ 3 := one_le_pow₀ hSr
  have hA2 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ hAr
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hdr
  have hprod : (32 : ℝ) ≤ (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (d : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 3 * (A : ℝ) ^ 2 := by nlinarith
    have h2 : (32 : ℝ) ≤ (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 := by nlinarith
    nlinarith
  nlinarith

lemma paramWB0_ge_exp1 {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.exp 1 ≤ paramW S A H d ε * paramB0 S A H d ε δ := by
  have hW := paramW_ge hS hA hH hd hε0 hε1
  have hB := paramB0_ge hS hA hH hd hε0 hε1 hδ0 hδ1
  have he := exp_one_lt
  nlinarith

lemma paramK_ge_one {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ paramK S A H d ε δ := by
  have hW := paramW_ge hS hA hH hd hε0 hε1
  have hWB := paramWB0_ge_exp1 hS hA hH hd hε0 hε1 hδ0 hδ1
  have hlog : (1 : ℝ) ≤ Real.log (paramW S A H d ε * paramB0 S A H d ε δ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hWB
  have hval : (1 : ℝ) ≤ 36 * paramW S A H d ε *
      (Real.log (paramW S A H d ε * paramB0 S A H d ε δ)) ^ 2 := by
    have hsq : (1 : ℝ) ≤ (Real.log (paramW S A H d ε * paramB0 S A H d ε δ)) ^ 2 := by nlinarith
    nlinarith
  have hceil : (1 : ℝ) ≤ (paramK S A H d ε δ : ℝ) := hval.trans (Nat.le_ceil _)
  exact_mod_cast hceil

lemma paramMalg_ge_one {H d : ℕ} (hH : 2 ≤ H) (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 ≤ paramMalg H d ε := by
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ 4 * (d : ℝ) * (H : ℝ) / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  dsimp [paramMalg]
  exact_mod_cast (h1.trans (Nat.le_ceil _))

lemma paramIota0_pos {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < paramIota0 S A H d ε δ := by
  dsimp [paramIota0]
  apply Real.log_pos
  rw [one_lt_div hδ0]
  have hK : (1 : ℝ) ≤ paramK S A H d ε δ := by
    exact_mod_cast paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hS2 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := one_le_pow₀ hSr
  have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) := by nlinarith
  have h2 : (1 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) * (paramK S A H d ε δ : ℝ) := by nlinarith
  nlinarith

lemma paramIota1_pos {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < paramIota1 S A H d ε δ := by
  have hK : (1 : ℝ) ≤ paramK S A H d ε δ := by
    exact_mod_cast paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  dsimp [paramIota1]
  split_ifs
  · have hlog1 : 0 < Real.log (8 * (S : ℝ) * (A : ℝ) * (paramK S A H d ε δ : ℝ) * (H : ℝ) ^ 2 / δ) := by
      apply Real.log_pos; rw [one_lt_div hδ0]
      have h1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
      have h2 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (paramK S A H d ε δ : ℝ) := by nlinarith
      nlinarith
    have hlog2 : 0 ≤ Real.log ((paramMw S A H d ε δ : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (paramMw S A H d ε δ)])
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  · have hlog1 : 0 < Real.log (8 * (S : ℝ) * (A : ℝ) * (paramK S A H d ε δ : ℝ) * (H : ℝ) / δ) := by
      apply Real.log_pos; rw [one_lt_div hδ0]
      have h1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
      have h2 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (paramK S A H d ε δ : ℝ) := by nlinarith
      nlinarith
    have hlog2 : 0 ≤ Real.log ((paramMv S A H d ε δ : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (paramMv S A H d ε δ)])
    have hS_nn : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    nlinarith

lemma paramIota2_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < paramIota2 δ := by
  dsimp [paramIota2]; apply Real.log_pos; rw [one_lt_div hδ0]; linarith

-- Empirical transition kernel from pooled counts
def empKernel {S A : ℕ} (N : Fin S → Fin A → ℕ) (Nsas : Fin S → Fin A → Fin S → ℕ)
    (s : Fin S) (a : Fin A) (s' : Fin S) : ℝ :=
  if N s a = 0 then 0 else (Nsas s a s' : ℝ) / (N s a : ℝ)

-- Bonuses and single-function backward dynamic programming subroutine Plan
def bTilde {S A : ℕ} (H : ℕ) (ι0 ι1 ζ : ℝ)
    (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → Fin S → ℝ)
    (Vnext : Fin S → ℝ) (s : Fin S) (a : Fin A) : ℝ :=
  Real.sqrt (4 * varP (Phat s a) Vnext * ι1 / (N s a : ℝ)) +
    (9 * (H : ℝ) ^ 2 * ι1 + 6 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1)) / (N s a : ℝ) +
    (2 + Real.sqrt (2 * ι1)) * ζ

def bFull {S A : ℕ} (H : ℕ) (ι0 ι1 ζ : ℝ)
    (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → Fin S → ℝ)
    (Vnext Unext : Fin S → ℝ) (s : Fin S) (a : Fin A) : ℝ :=
  bTilde H ι0 ι1 ζ N Phat Vnext s a + (1 / (8 * (H : ℝ))) * dotP (Phat s a) Unext

def planStep {H S A d : ℕ} (hA : 1 ≤ A) (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    (ι0 ι1 ζ : ℝ) (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → Fin S → ℝ)
    (w : Fin d → ℝ) : ℕ → (Fin S → ℝ) × (Fin S → ℝ) × (Fin S → Fin A)
  | h =>
    if hh : h < H then
      if hlast : h + 1 = H then
        let q : Fin S → Fin A → ℝ := fun s a => scalarReward r ⟨h, hh⟩ s a w
        let pi : Fin S → Fin A := fun s => argmaxFin hA (q s)
        (fun s => q s (pi s), fun _ => 0, pi)
      else
        let next := planStep hA r ι0 ι1 ζ N Phat w (h + 1)
        let Vnext := next.1
        let Unext := next.2.1
        let rem : ℝ := ((H - h : ℕ) : ℝ)
        let q : Fin S → Fin A → ℝ := fun s a =>
          if N s a = 0 then rem
          else min rem (scalarReward r ⟨h, hh⟩ s a w + dotP (Phat s a) Vnext +
            bFull H ι0 ι1 ζ N Phat Vnext Unext s a)
        let pi : Fin S → Fin A := fun s => argmaxFin hA (q s)
        let Vbar : Fin S → ℝ := fun s => q s (pi s)
        let U : Fin S → ℝ := fun s =>
          let a := pi s
          if N s a = 0 then rem
          else min rem (2 * bTilde H ι0 ι1 ζ N Phat Vnext s a +
            8 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (N s a : ℝ) +
            (1 + 1 / (2 * (H : ℝ))) * dotP (Phat s a) Unext)
        (Vbar, U, pi)
    else (fun _ => 0, fun _ => 0, fun _ => ⟨0, hA⟩)
termination_by h => H - h

def planV {H S A d : ℕ} (hA : 1 ≤ A) (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    (ι0 ι1 ζ : ℝ) (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → Fin S → ℝ)
    (w : Fin d → ℝ) (h : ℕ) : Fin S → ℝ :=
  (planStep hA r ι0 ι1 ζ N Phat w h).1

def planU {H S A d : ℕ} (hA : 1 ≤ A) (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    (ι0 ι1 ζ : ℝ) (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → Fin S → ℝ)
    (w : Fin d → ℝ) (h : ℕ) : Fin S → ℝ :=
  (planStep hA r ι0 ι1 ζ N Phat w h).2.1

def planPi {H S A d : ℕ} (hA : 1 ≤ A) (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    (ι0 ι1 ζ : ℝ) (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → Fin S → ℝ)
    (w : Fin d → ℝ) : DetPolicy H S A :=
  fun h => (planStep hA r ι0 ι1 ζ N Phat w h.1).2.2

def planQ {H S A d : ℕ} (hA : 1 ≤ A) (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    (ι0 ι1 ζ : ℝ) (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → Fin S → ℝ)
    (w : Fin d → ℝ) (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  if h.1 + 1 = H then scalarReward r h s a w
  else if N s a = 0 then ((H - h.1 : ℕ) : ℝ)
  else min ((H - h.1 : ℕ) : ℝ) (scalarReward r h s a w +
    dotP (Phat s a) (planV hA r ι0 ι1 ζ N Phat w (h.1 + 1)) +
    bFull H ι0 ι1 ζ N Phat (planV hA r ι0 ι1 ζ N Phat w (h.1 + 1))
      (planU hA r ι0 ι1 ζ N Phat w (h.1 + 1)) s a)

lemma planV_last {H S A d : ℕ} (hH : 1 ≤ H) (hA : 1 ≤ A)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ι0 ι1 ζ : ℝ)
    (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → Fin S → ℝ) (w : Fin d → ℝ) (s : Fin S) :
    planV hA r ι0 ι1 ζ N Phat w (H - 1) s =
      scalarReward r ⟨H - 1, by omega⟩ s (planPi hA r ι0 ι1 ζ N Phat w ⟨H - 1, by omega⟩ s) w ∧
    planU hA r ι0 ι1 ζ N Phat w (H - 1) s = 0 ∧
    planPi hA r ι0 ι1 ζ N Phat w ⟨H - 1, by omega⟩ s =
      argmaxFin hA (fun a => scalarReward r ⟨H - 1, by omega⟩ s a w) := by
  dsimp [planV, planU, planPi]
  rw [planStep, dif_pos (by omega : H - 1 < H), dif_pos (by omega : H - 1 + 1 = H)]
  exact ⟨rfl, rfl, rfl⟩

lemma planStep_lt {H S A d : ℕ} (hA : 1 ≤ A)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ι0 ι1 ζ : ℝ)
    (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → Fin S → ℝ) (w : Fin d → ℝ)
    (h : Fin (H - 1)) (s : Fin S) :
    planPi hA r ι0 ι1 ζ N Phat w ⟨h.1, by omega⟩ s =
      argmaxFin hA (planQ hA r ι0 ι1 ζ N Phat w ⟨h.1, by omega⟩ s) ∧
    planV hA r ι0 ι1 ζ N Phat w h.1 s =
      planQ hA r ι0 ι1 ζ N Phat w ⟨h.1, by omega⟩ s (planPi hA r ι0 ι1 ζ N Phat w ⟨h.1, by omega⟩ s) ∧
    planU hA r ι0 ι1 ζ N Phat w h.1 s =
      (let a := planPi hA r ι0 ι1 ζ N Phat w ⟨h.1, by omega⟩ s
       if N s a = 0 then ((H - h.1 : ℕ) : ℝ)
       else min ((H - h.1 : ℕ) : ℝ)
         (2 * bTilde H ι0 ι1 ζ N Phat (planV hA r ι0 ι1 ζ N Phat w (h.1 + 1)) s a +
          8 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (N s a : ℝ) +
          (1 + 1 / (2 * (H : ℝ))) * dotP (Phat s a) (planU hA r ι0 ι1 ζ N Phat w (h.1 + 1)))) := by
  have hh : h.1 < H := by omega
  have hne : h.1 + 1 ≠ H := by omega
  have hq : ∀ a, planQ hA r ι0 ι1 ζ N Phat w ⟨h.1, hh⟩ s a =
      if N s a = 0 then ((H - h.1 : ℕ) : ℝ)
      else min ((H - h.1 : ℕ) : ℝ) (scalarReward r ⟨h.1, hh⟩ s a w +
        dotP (Phat s a) (planV hA r ι0 ι1 ζ N Phat w (h.1 + 1)) +
        bFull H ι0 ι1 ζ N Phat (planV hA r ι0 ι1 ζ N Phat w (h.1 + 1))
          (planU hA r ι0 ι1 ζ N Phat w (h.1 + 1)) s a) := by
    intro a; dsimp [planQ]; rw [if_neg hne]
  dsimp [planV, planU, planPi]
  rw [planStep, dif_pos hh, dif_neg hne]
  simp only [planV, planU] at hq
  have hpi : argmaxFin hA (fun a => if N s a = 0 then ((H - h.1 : ℕ) : ℝ) else
      min ((H - h.1 : ℕ) : ℝ) (scalarReward r ⟨h.1, hh⟩ s a w +
        dotP (Phat s a) (planStep hA r ι0 ι1 ζ N Phat w (h.1 + 1)).1 +
        bFull H ι0 ι1 ζ N Phat (planStep hA r ι0 ι1 ζ N Phat w (h.1 + 1)).1
          (planStep hA r ι0 ι1 ζ N Phat w (h.1 + 1)).2.1 s a)) =
      argmaxFin hA (planQ hA r ι0 ι1 ζ N Phat w ⟨h.1, hh⟩ s) := by
    congr 1; funext a; exact (hq a).symm
  exact ⟨hpi, by dsimp only; rw [hpi, hq], rfl⟩

lemma bTilde_nonneg {S A : ℕ} (H : ℕ) {ι0 ι1 ζ : ℝ} (_hι0 : 0 ≤ ι0) (hι1 : 0 ≤ ι1) (hζ : 0 ≤ ζ)
    (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → Fin S → ℝ)
    (Vnext : Fin S → ℝ) (s : Fin S) (a : Fin A) :
    0 ≤ bTilde H ι0 ι1 ζ N Phat Vnext s a := by
  dsimp [bTilde]
  have h1 : 0 ≤ Real.sqrt (4 * varP (Phat s a) Vnext * ι1 / (N s a : ℝ)) := Real.sqrt_nonneg _
  have h2 : 0 ≤ (9 * (H : ℝ) ^ 2 * ι1 + 6 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1)) / (N s a : ℝ) := by
    positivity
  have h3 : 0 ≤ (2 + Real.sqrt (2 * ι1)) * ζ := by positivity
  linarith

lemma planV_planU_bounds {H S A d : ℕ} (hH : 1 ≤ H) (hA : 1 ≤ A)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ι0 ι1 ζ : ℝ} (hι0 : 0 ≤ ι0) (hι1 : 0 ≤ ι1) (hζ : 0 ≤ ζ)
    (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → Fin S → ℝ)
    (hPhat0 : ∀ s a s', 0 ≤ Phat s a s')
    {w : Fin d → ℝ} (hw : InSimplex w) :
    ∀ k, 1 ≤ k → k ≤ H → ∀ s : Fin S,
      0 ≤ planV hA r ι0 ι1 ζ N Phat w (H - k) s ∧
      planV hA r ι0 ι1 ζ N Phat w (H - k) s ≤ (k : ℝ) ∧
      0 ≤ planU hA r ι0 ι1 ζ N Phat w (H - k) s ∧
      planU hA r ι0 ι1 ζ N Phat w (H - k) s ≤ (k : ℝ) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hkH s
    rcases k with _ | k
    · obtain ⟨hV, hU, _⟩ := planV_last hH hA r ι0 ι1 ζ N Phat w s
      rw [hV, hU]
      exact ⟨scalarReward_nonneg hr hw _ _ _,
        by simpa using scalarReward_le_one hr hw ⟨H - 1, by omega⟩ s _, le_rfl, by norm_num⟩
    · have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1 (by omega)
      let hf : Fin (H - 1) := ⟨H - (k + 2), by omega⟩
      have hsucc : hf.1 + 1 = H - (k + 1) := by dsimp [hf]; omega
      have hrem : H - hf.1 = k + 2 := by dsimp [hf]; omega
      obtain ⟨_, hVeq, hUeq⟩ := planStep_lt hA r ι0 ι1 ζ N Phat w hf s
      change 0 ≤ planV hA r ι0 ι1 ζ N Phat w hf.1 s ∧
        planV hA r ι0 ι1 ζ N Phat w hf.1 s ≤ ((k + 2 : ℕ) : ℝ) ∧
        0 ≤ planU hA r ι0 ι1 ζ N Phat w hf.1 s ∧
        planU hA r ι0 ι1 ζ N Phat w hf.1 s ≤ ((k + 2 : ℕ) : ℝ)
      rw [hVeq, hUeq]
      set a := planPi hA r ι0 ι1 ζ N Phat w ⟨hf.1, by omega⟩ s
      have hVnext0 : ∀ s', 0 ≤ planV hA r ι0 ι1 ζ N Phat w (hf.1 + 1) s' := fun s' => by
        rw [hsucc]; exact (hih s').1
      have hUnext0 : ∀ s', 0 ≤ planU hA r ι0 ι1 ζ N Phat w (hf.1 + 1) s' := fun s' => by
        rw [hsucc]; exact (hih s').2.2.1
      have hQrew : planQ hA r ι0 ι1 ζ N Phat w ⟨hf.1, by omega⟩ s a =
          if N s a = 0 then ((k + 2 : ℕ) : ℝ)
          else min ((k + 2 : ℕ) : ℝ) (scalarReward r ⟨hf.1, by omega⟩ s a w +
            dotP (Phat s a) (planV hA r ι0 ι1 ζ N Phat w (hf.1 + 1)) +
            bFull H ι0 ι1 ζ N Phat (planV hA r ι0 ι1 ζ N Phat w (hf.1 + 1))
              (planU hA r ι0 ι1 ζ N Phat w (hf.1 + 1)) s a) := by
        dsimp [planQ]; rw [if_neg (by dsimp [hf]; omega), hrem]
      rw [hQrew, hrem]
      by_cases hN0 : N s a = 0
      · rw [if_pos hN0, if_pos hN0]
        exact ⟨by positivity, le_rfl, by positivity, le_rfl⟩
      · rw [if_neg hN0, if_neg hN0]
        have hbt := bTilde_nonneg H hι0 hι1 hζ N Phat (planV hA r ι0 ι1 ζ N Phat w (hf.1 + 1)) s a
        have hdotV := dotP_nonneg (hPhat0 s a) hVnext0
        have hdotU := dotP_nonneg (hPhat0 s a) hUnext0
        have hbf : 0 ≤ bFull H ι0 ι1 ζ N Phat (planV hA r ι0 ι1 ζ N Phat w (hf.1 + 1))
            (planU hA r ι0 ι1 ζ N Phat w (hf.1 + 1)) s a := by
          dsimp [bFull]; positivity
        have hsr := scalarReward_nonneg hr hw ⟨hf.1, by omega⟩ s a
        refine ⟨le_min (by positivity) (by linarith), min_le_left _ _,
          le_min (by positivity) (by positivity), min_le_left _ _⟩

-- Causal PF-UCB-B Exploration Loop (for H ≥ 2; strictly independent of P!)
def selectMaxW {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (N : Fin S → Fin A → ℕ) (Nsas : Fin S → Fin A → Fin S → ℕ) : Fin d → ℕ :=
  Classical.choose (Finset.exists_max_image (Wfin H d ε)
    (fun z => planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ)
      (paramZeta S A H d ε δ) N (empKernel N Nsas) (gridPoint (paramMalg H d ε) z) 0 x₁)
    (simplexGrid_nonempty hd _))

lemma selectMaxW_mem {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (N : Fin S → Fin A → ℕ) (Nsas : Fin S → Fin A → Fin S → ℕ) :
    selectMaxW hA hd x₁ r ε δ N Nsas ∈ Wfin H d ε :=
  (Classical.choose_spec (Finset.exists_max_image (Wfin H d ε) _ (simplexGrid_nonempty hd _))).1

lemma le_selectMaxW {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (N : Fin S → Fin A → ℕ) (Nsas : Fin S → Fin A → Fin S → ℕ)
    {z : Fin d → ℕ} (hz : z ∈ Wfin H d ε) :
    planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ)
      (paramZeta S A H d ε δ) N (empKernel N Nsas) (gridPoint (paramMalg H d ε) z) 0 x₁ ≤
    planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ)
      (paramZeta S A H d ε δ) N (empKernel N Nsas)
      (gridPoint (paramMalg H d ε) (selectMaxW hA hd x₁ r ε δ N Nsas)) 0 x₁ :=
  (Classical.choose_spec (Finset.exists_max_image (Wfin H d ε)
    (fun z => planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ)
      (paramZeta S A H d ε δ) N (empKernel N Nsas) (gridPoint (paramMalg H d ε) z) 0 x₁)
    (simplexGrid_nonempty hd _))).2 z hz

def pfucbState {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ) :
    (k : ℕ) → Pref S (k * (H - 1)) → (Fin S → Fin A → ℕ) × (Fin S → Fin A → Fin S → ℕ)
  | 0, _ => (fun _ _ => 0, fun _ _ _ => 0)
  | k + 1, pre' =>
      let pre := truncPref (Nat.mul_le_mul_right (H - 1) (Nat.le_succ k)) pre'
      let ep := tailBlock pre'
      let st := pfucbState hA hd x₁ r ε δ k pre
      let wk := gridPoint (paramMalg H d ε) (selectMaxW hA hd x₁ r ε δ st.1 st.2)
      let πk := planPi hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ)
        (paramZeta S A H d ε δ) st.1 (empKernel st.1 st.2) wk
      let N' : Fin S → Fin A → ℕ := fun s a =>
        st.1 s a + ∑ h : Fin (H - 1),
          if epState x₁ ep ⟨h.1, by omega⟩ = s ∧ πk ⟨h.1, by omega⟩ s = a then 1 else 0
      let Nsas' : Fin S → Fin A → Fin S → ℕ := fun s a s' =>
        st.2 s a s' + ∑ h : Fin (H - 1),
          if epState x₁ ep ⟨h.1, by omega⟩ = s ∧ πk ⟨h.1, by omega⟩ s = a ∧ ep h = s' then 1 else 0
      (N', Nsas')

def pfucbW {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (k : ℕ) (pre : Pref S (k * (H - 1))) : Fin d → ℝ :=
  let st := pfucbState hA hd x₁ r ε δ k pre
  gridPoint (paramMalg H d ε) (selectMaxW hA hd x₁ r ε δ st.1 st.2)

def pfucbExplore {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (k : Fin (paramK S A H d ε δ)) (pre : Pref S (k.1 * (H - 1))) : DetPolicy H S A :=
  let st := pfucbState hA hd x₁ r ε δ k.1 pre
  planPi hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ)
    (paramZeta S A H d ε δ) st.1 (empKernel st.1 st.2) (pfucbW hA hd x₁ r ε δ k.1 pre)

-- Basic properties of pfucbState: sum of Nsas = N, empKernel is a valid kernel when N ≥ 1
lemma pfucbState_sum_Nsas {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ) :
    ∀ (k : ℕ) (pre : Pref S (k * (H - 1))) (s : Fin S) (a : Fin A),
      ∑ s' : Fin S, (pfucbState hA hd x₁ r ε δ k pre).2 s a s' =
        (pfucbState hA hd x₁ r ε δ k pre).1 s a := by
  intro k
  induction k with
  | zero => intro _ _ _; simp [pfucbState]
  | succ k ih =>
    intro pre' s a
    dsimp [pfucbState]
    rw [Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hcond : epState x₁ (tailBlock pre') ⟨h.1, by omega⟩ = s ∧
        planPi hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
          (pfucbState hA hd x₁ r ε δ k (truncPref (Nat.mul_le_mul_right (H - 1) (Nat.le_succ k)) pre')).1
          (empKernel (pfucbState hA hd x₁ r ε δ k (truncPref (Nat.mul_le_mul_right (H - 1) (Nat.le_succ k)) pre')).1
            (pfucbState hA hd x₁ r ε δ k (truncPref (Nat.mul_le_mul_right (H - 1) (Nat.le_succ k)) pre')).2)
          (gridPoint (paramMalg H d ε) (selectMaxW hA hd x₁ r ε δ
            (pfucbState hA hd x₁ r ε δ k (truncPref (Nat.mul_le_mul_right (H - 1) (Nat.le_succ k)) pre')).1
            (pfucbState hA hd x₁ r ε δ k (truncPref (Nat.mul_le_mul_right (H - 1) (Nat.le_succ k)) pre')).2))
          ⟨h.1, by omega⟩ s = a
    · rw [if_pos hcond]
      have h1 : ∀ s' : Fin S,
          (if epState x₁ (tailBlock pre') ⟨h.1, by omega⟩ = s ∧
            planPi hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
              (pfucbState hA hd x₁ r ε δ k (truncPref (Nat.mul_le_mul_right (H - 1) (Nat.le_succ k)) pre')).1
              (empKernel (pfucbState hA hd x₁ r ε δ k (truncPref (Nat.mul_le_mul_right (H - 1) (Nat.le_succ k)) pre')).1
                (pfucbState hA hd x₁ r ε δ k (truncPref (Nat.mul_le_mul_right (H - 1) (Nat.le_succ k)) pre')).2)
              (gridPoint (paramMalg H d ε) (selectMaxW hA hd x₁ r ε δ
                (pfucbState hA hd x₁ r ε δ k (truncPref (Nat.mul_le_mul_right (H - 1) (Nat.le_succ k)) pre')).1
                (pfucbState hA hd x₁ r ε δ k (truncPref (Nat.mul_le_mul_right (H - 1) (Nat.le_succ k)) pre')).2))
              ⟨h.1, by omega⟩ s = a ∧ tailBlock pre' h = s' then 1 else 0) =
          if tailBlock pre' h = s' then 1 else 0 := by
        intro s'; simp [hcond]
      simp_rw [h1]; simp
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [if_neg]; tauto

lemma empKernel_nonneg {S A : ℕ} (N : Fin S → Fin A → ℕ) (Nsas : Fin S → Fin A → Fin S → ℕ)
    (s : Fin S) (a : Fin A) (s' : Fin S) :
    0 ≤ empKernel N Nsas s a s' := by
  dsimp [empKernel]; split_ifs <;> positivity

lemma sum_empKernel_eq_one {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (k : ℕ) (pre : Pref S (k * (H - 1))) (s : Fin S) (a : Fin A)
    (hN : 1 ≤ (pfucbState hA hd x₁ r ε δ k pre).1 s a) :
    ∑ s' : Fin S, empKernel (pfucbState hA hd x₁ r ε δ k pre).1
      (pfucbState hA hd x₁ r ε δ k pre).2 s a s' = 1 := by
  set st := pfucbState hA hd x₁ r ε δ k pre
  have hne : st.1 s a ≠ 0 := by omega
  have hpos : (0 : ℝ) < (st.1 s a : ℝ) := by exact_mod_cast (show 0 < st.1 s a by omega)
  simp only [empKernel, if_neg hne, div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : (∑ s' : Fin S, (st.2 s a s' : ℝ)) = (st.1 s a : ℝ) := by
    exact_mod_cast pfucbState_sum_Nsas hA hd x₁ r ε δ k pre s a
  rw [hsum, mul_inv_cancel₀ hpos.ne']

-- Bridge between pfucbState counts and Stage 1's causalCount / causalSum
def visitInd {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (s : Fin S) (a : Fin A)
    (t : Fin (paramK S A H d ε δ * (H - 1))) (pre : Pref S t.1) : Bool :=
  if hm : H - 1 = 0 then false
  else
    let m := H - 1
    let k := t.1 / m
    let h := t.1 % m
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hk : k < paramK S A H d ε δ := (Nat.div_lt_iff_lt_mul hm_pos).mpr t.2
    have hkm_le : k * m ≤ t.1 := Nat.div_mul_le_self t.1 m
    let π := pfucbExplore hA hd x₁ r ε δ ⟨k, hk⟩ (truncPref hkm_le pre)
    let st := if hh0 : h = 0 then x₁ else pre ⟨t.1 - 1, by
      have : 0 < h := Nat.pos_of_ne_zero hh0
      have : t.1 = m * k + h := (Nat.div_add_mod t.1 m).symm
      omega⟩
    decide (st = s ∧ π ⟨h, by have : h < m := Nat.mod_lt t.1 hm_pos; omega⟩ st = a)

lemma algStepKernel_eq_of_visitInd {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (s : Fin S) (a : Fin A)
    (t : Fin (paramK S A H d ε δ * (H - 1))) (pre : Pref S t.1)
    (hI : visitInd hA hd x₁ r ε δ s a t pre = true) :
    algStepKernel P x₁ (pfucbExplore hA hd x₁ r ε δ) t pre = P s a := by
  dsimp only [visitInd] at hI
  by_cases hm : H - 1 = 0
  · rw [dif_pos hm] at hI; exact absurd hI (by decide)
  · rw [dif_neg hm] at hI
    have hpair := of_decide_eq_true hI
    dsimp only [algStepKernel]
    rw [dif_neg hm]
    rcases hpair with ⟨hs, ha⟩
    rw [hs] at ha ⊢
    rw [ha]

lemma visitInd_at_block {H S A d : ℕ} (hH : 2 ≤ H) (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (s : Fin S) (a : Fin A)
    (k : Fin (paramK S A H d ε δ)) (pre : Pref S (k.1 * (H - 1))) (ep : Pref S (H - 1))
    (h : Fin (H - 1)) (ht_lt : k.1 * (H - 1) + h.1 < paramK S A H d ε δ * (H - 1))
    (ht_le : k.1 * (H - 1) + h.1 ≤ (k.1 + 1) * (H - 1)) :
    visitInd hA hd x₁ r ε δ s a ⟨k.1 * (H - 1) + h.1, ht_lt⟩
      (truncPref ht_le (concatBlock pre ep)) =
    decide (epState x₁ ep ⟨h.1, by omega⟩ = s ∧
      pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s = a) := by
  have hm_ne : H - 1 ≠ 0 := by omega
  have hm_pos : 0 < H - 1 := by omega
  dsimp only [visitInd]
  rw [dif_neg hm_ne]
  have hdiv : (k.1 * (H - 1) + h.1) / (H - 1) = k.1 := by
    rw [mul_comm k.1 (H - 1), Nat.mul_add_div hm_pos, Nat.div_eq_of_lt h.2, add_zero]
  have hmod : (k.1 * (H - 1) + h.1) % (H - 1) = h.1 := by
    rw [mul_comm k.1 (H - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt h.2]
  have hpi_eq :
      pfucbExplore hA hd x₁ r ε δ
        ⟨(k.1 * (H - 1) + h.1) / (H - 1), (Nat.div_lt_iff_lt_mul hm_pos).mpr ht_lt⟩
        (truncPref (Nat.div_mul_le_self (k.1 * (H - 1) + h.1) (H - 1))
          (truncPref ht_le (concatBlock pre ep))) =
      pfucbExplore hA hd x₁ r ε δ k pre := by
    refine dep_fn_congr (pfucbExplore hA hd x₁ r ε δ) (Fin.ext hdiv) ?_
    have heq_n : ((k.1 * (H - 1) + h.1) / (H - 1)) * (H - 1) = k.1 * (H - 1) :=
      congrArg (· * (H - 1)) hdiv
    refine Function.hfunext (congrArg Fin heq_n) fun i1 i2 hi => ?_
    have hval : i1.1 = i2.1 := fin_val_eq_of_heq heq_n hi
    dsimp [truncPref, concatBlock]
    rw [dif_pos (by have := i2.2; omega : i1.1 < k.1 * (H - 1))]
    exact heq_of_eq (congrArg pre (Fin.ext hval))
  have hs_eq :
      (if hh0 : (k.1 * (H - 1) + h.1) % (H - 1) = 0 then x₁
       else truncPref ht_le (concatBlock pre ep)
         ⟨k.1 * (H - 1) + h.1 - 1, by
           have : 0 < (k.1 * (H - 1) + h.1) % (H - 1) := Nat.pos_of_ne_zero hh0
           have : k.1 * (H - 1) + h.1 = (H - 1) * ((k.1 * (H - 1) + h.1) / (H - 1)) +
             (k.1 * (H - 1) + h.1) % (H - 1) := (Nat.div_add_mod _ _).symm
           omega⟩) =
      epState x₁ ep ⟨h.1, by omega⟩ := by
    dsimp [epState, truncPref]
    by_cases hh0 : h.1 = 0
    · rw [dif_pos (by omega), dif_pos hh0]
    · rw [dif_neg (by omega), dif_neg hh0]
      dsimp [concatBlock]
      rw [dif_neg (by omega : ¬ (k.1 * (H - 1) + h.1 - 1 < k.1 * (H - 1)))]
      exact congrArg ep (Fin.ext (by dsimp only; omega))
  have hfin_h : (⟨(k.1 * (H - 1) + h.1) % (H - 1), by
      have : (k.1 * (H - 1) + h.1) % (H - 1) < H - 1 := Nat.mod_lt _ hm_pos
      omega⟩ : Fin H) = ⟨h.1, by omega⟩ := Fin.ext hmod
  rw [hpi_eq, hs_eq, hfin_h]
  by_cases hst : epState x₁ ep ⟨h.1, by omega⟩ = s
  · rw [hst]
  · simp [hst]

lemma pfucbState_eq_causal {H S A d : ℕ} (hH : 2 ≤ H) (hA : 1 ≤ A) (hd : 1 ≤ d)
    (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (s : Fin S) (a : Fin A) (v : Fin S → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ paramK S A H d ε δ) (pre : Pref S (k * (H - 1))),
      (pfucbState hA hd x₁ r ε δ k pre).1 s a =
        causalCount (visitInd hA hd x₁ r ε δ s a) (k * (H - 1))
          (Nat.mul_le_mul_right (H - 1) hk) pre ∧
      (∑ s' : Fin S, ((pfucbState hA hd x₁ r ε δ k pre).2 s a s' : ℝ) * v s') -
          ((pfucbState hA hd x₁ r ε δ k pre).1 s a : ℝ) * dotP (P s a) v =
        causalSum (visitInd hA hd x₁ r ε δ s a) (P s a) v (k * (H - 1))
          (Nat.mul_le_mul_right (H - 1) hk) pre := by
  intro k
  induction k with
  | zero =>
    intro _ pre
    have huniv : (Finset.univ : Finset (Fin (0 * (H - 1)))) = ∅ := by
      ext x; have := x.2; omega
    dsimp [pfucbState, causalCount, causalSum]
    simp [huniv]
  | succ k ih =>
    intro hk pre'
    let m := H - 1
    let kf : Fin (paramK S A H d ε δ) := ⟨k, by omega⟩
    let pre := truncPref (Nat.mul_le_mul_right m (Nat.le_succ k)) pre'
    let ep := tailBlock pre'
    have hpre'_eq : pre' = concatBlock pre ep := (concatBlock_trunc_tail pre').symm
    have hih := ih (by omega) pre
    have hlen : (k + 1) * m = k * m + m := Nat.succ_mul k m
    let e : Fin (k * m) ⊕ Fin m ≃ Fin ((k + 1) * m) :=
      finSumFinEquiv.trans (finCongr hlen.symm)
    have hI_left : ∀ i : Fin (k * m),
        visitInd hA hd x₁ r ε δ s a
          ⟨(e (Sum.inl i)).1, lt_of_lt_of_le (e (Sum.inl i)).2 (Nat.mul_le_mul_right m hk)⟩
          (truncPref (le_of_lt (e (Sum.inl i)).2) (concatBlock pre ep)) =
        visitInd hA hd x₁ r ε δ s a
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_le_mul_right m (by omega : k ≤ paramK S A H d ε δ))⟩
          (truncPref (le_of_lt i.2) pre) := by
      intro i
      have hi_val : (e (Sum.inl i)).1 = i.1 := by simp [e]
      refine dep_fn_congr (visitInd hA hd x₁ r ε δ s a) (Fin.ext hi_val) ?_
      refine Function.hfunext (congrArg Fin hi_val) fun j1 j2 hj => ?_
      have hjv : j1.1 = j2.1 := fin_val_eq_of_heq hi_val hj
      dsimp [truncPref, concatBlock]
      have hj1_lt : j1.1 < k * m := by
        have hj2 : j2.1 < i.1 := j2.2
        have hi2 : i.1 < k * m := i.2
        omega
      rw [dif_pos hj1_lt]
      exact heq_of_eq (congrArg pre (Fin.ext hjv))
    have hI_right : ∀ h : Fin m,
        visitInd hA hd x₁ r ε δ s a
          ⟨(e (Sum.inr h)).1, lt_of_lt_of_le (e (Sum.inr h)).2 (Nat.mul_le_mul_right m hk)⟩
          (truncPref (le_of_lt (e (Sum.inr h)).2) (concatBlock pre ep)) =
        decide (epState x₁ ep ⟨h.1, by omega⟩ = s ∧
          pfucbExplore hA hd x₁ r ε δ kf pre ⟨h.1, by omega⟩ s = a) := by
      intro h
      have hh_val : (e (Sum.inr h)).1 = k * m + h.1 := by simp [e]
      have ht_lt : k * m + h.1 < paramK S A H d ε δ * m := by
        have : (k + 1) * m ≤ paramK S A H d ε δ * m := Nat.mul_le_mul_right m hk
        rw [Nat.succ_mul] at this; omega
      have ht_le : k * m + h.1 ≤ (k + 1) * m := by rw [Nat.succ_mul]; omega
      have hdep : visitInd hA hd x₁ r ε δ s a
          ⟨(e (Sum.inr h)).1, lt_of_lt_of_le (e (Sum.inr h)).2 (Nat.mul_le_mul_right m hk)⟩
          (truncPref (le_of_lt (e (Sum.inr h)).2) (concatBlock pre ep)) =
          visitInd hA hd x₁ r ε δ s a ⟨k * m + h.1, ht_lt⟩
            (truncPref ht_le (concatBlock pre ep)) := by
        refine dep_fn_congr (visitInd hA hd x₁ r ε δ s a) (Fin.ext hh_val) ?_
        refine Function.hfunext (congrArg Fin hh_val) fun j1 j2 hj => ?_
        have hjv : j1.1 = j2.1 := fin_val_eq_of_heq hh_val hj
        dsimp [truncPref]
        exact heq_of_eq (congrArg (concatBlock pre ep) (Fin.ext hjv))
      rw [hdep]
      exact visitInd_at_block hH hA hd x₁ r ε δ s a kf pre ep h ht_lt ht_le
    constructor
    · rw [hpre'_eq]
      dsimp [causalCount]
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      have hl : ∑ i : Fin (k * m),
          (if visitInd hA hd x₁ r ε δ s a
              ⟨(e (Sum.inl i)).1, lt_of_lt_of_le (e (Sum.inl i)).2 (Nat.mul_le_mul_right m hk)⟩
              (truncPref (le_of_lt (e (Sum.inl i)).2) (concatBlock pre ep)) = true then 1 else 0) =
          (pfucbState hA hd x₁ r ε δ k pre).1 s a := by
        rw [hih.1]; dsimp [causalCount]
        refine Finset.sum_congr rfl fun i _ => by rw [hI_left i]
      have hr : ∑ h : Fin m,
          (if visitInd hA hd x₁ r ε δ s a
              ⟨(e (Sum.inr h)).1, lt_of_lt_of_le (e (Sum.inr h)).2 (Nat.mul_le_mul_right m hk)⟩
              (truncPref (le_of_lt (e (Sum.inr h)).2) (concatBlock pre ep)) = true then 1 else 0) =
          ∑ h : Fin m,
            if epState x₁ ep ⟨h.1, by omega⟩ = s ∧
              pfucbExplore hA hd x₁ r ε δ kf pre ⟨h.1, by omega⟩ s = a then 1 else 0 := by
        refine Finset.sum_congr rfl fun h _ => by rw [hI_right h]; simp
      rw [hl, hr]
      dsimp [pfucbState, pfucbExplore, pfucbW]
      rw [truncPref_concatBlock, tailBlock_concatBlock]
    · rw [hpre'_eq]
      dsimp [causalSum]
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      have hl : ∑ i : Fin (k * m),
          (if visitInd hA hd x₁ r ε δ s a
              ⟨(e (Sum.inl i)).1, lt_of_lt_of_le (e (Sum.inl i)).2 (Nat.mul_le_mul_right m hk)⟩
              (truncPref (le_of_lt (e (Sum.inl i)).2) (concatBlock pre ep)) = true then
            v (concatBlock pre ep (e (Sum.inl i))) - dotP (P s a) v else 0) =
          (∑ s' : Fin S, ((pfucbState hA hd x₁ r ε δ k pre).2 s a s' : ℝ) * v s') -
            ((pfucbState hA hd x₁ r ε δ k pre).1 s a : ℝ) * dotP (P s a) v := by
        rw [hih.2]; dsimp [causalSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi_val : (e (Sum.inl i)).1 = i.1 := by simp [e]
        have hval : concatBlock pre ep (e (Sum.inl i)) = pre i := by
          dsimp [concatBlock]; rw [dif_pos (by have := i.2; omega)]
          exact congrArg pre (Fin.ext hi_val)
        rw [hI_left i, hval]
      have hr : ∑ h : Fin m,
          (if visitInd hA hd x₁ r ε δ s a
              ⟨(e (Sum.inr h)).1, lt_of_lt_of_le (e (Sum.inr h)).2 (Nat.mul_le_mul_right m hk)⟩
              (truncPref (le_of_lt (e (Sum.inr h)).2) (concatBlock pre ep)) = true then
            v (concatBlock pre ep (e (Sum.inr h))) - dotP (P s a) v else 0) =
          ∑ h : Fin m,
            if epState x₁ ep ⟨h.1, by omega⟩ = s ∧
              pfucbExplore hA hd x₁ r ε δ kf pre ⟨h.1, by omega⟩ s = a then
              v (ep h) - dotP (P s a) v else 0 := by
        refine Finset.sum_congr rfl fun h _ => ?_
        have hh_val : (e (Sum.inr h)).1 = k * m + h.1 := by simp [e]
        have hval : concatBlock pre ep (e (Sum.inr h)) = ep h := by
          dsimp [concatBlock]; rw [dif_neg (by omega : ¬ ((e (Sum.inr h)).1 < k * m))]
          exact congrArg ep (Fin.ext (by dsimp only; rw [hh_val, Nat.add_sub_cancel_left]))
        rw [hI_right h, hval]; simp
      rw [hl, hr]
      dsimp [pfucbState, pfucbExplore, pfucbW]
      rw [truncPref_concatBlock, tailBlock_concatBlock]
      push_cast
      have hstep_v : ∑ s' : Fin S,
          (((pfucbState hA hd x₁ r ε δ k pre).2 s a s' : ℝ) +
            ∑ h : Fin m, if epState x₁ ep ⟨h.1, by omega⟩ = s ∧
              pfucbExplore hA hd x₁ r ε δ kf pre ⟨h.1, by omega⟩ s = a ∧ ep h = s' then (1 : ℝ) else 0) * v s' =
          (∑ s' : Fin S, ((pfucbState hA hd x₁ r ε δ k pre).2 s a s' : ℝ) * v s') +
            ∑ h : Fin m, if epState x₁ ep ⟨h.1, by omega⟩ = s ∧
              pfucbExplore hA hd x₁ r ε δ kf pre ⟨h.1, by omega⟩ s = a then v (ep h) else 0 := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases hc : epState x₁ ep ⟨h.1, by omega⟩ = s ∧
            pfucbExplore hA hd x₁ r ε δ kf pre ⟨h.1, by omega⟩ s = a
        · rw [if_pos hc]
          trans ∑ s' : Fin S, if ep h = s' then v s' else 0
          · refine Finset.sum_congr rfl fun s' _ => by simp [hc]
          · simp
        · rw [if_neg hc]
          refine Finset.sum_eq_zero fun s' _ => ?_
          rw [if_neg (fun ⟨h1, h2, _⟩ => hc ⟨h1, h2⟩), zero_mul]
      have hstep_c : ((∑ h : Fin m, if epState x₁ ep ⟨h.1, by omega⟩ = s ∧
            pfucbExplore hA hd x₁ r ε δ kf pre ⟨h.1, by omega⟩ s = a then (1 : ℝ) else 0)) *
          dotP (P s a) v =
          ∑ h : Fin m, if epState x₁ ep ⟨h.1, by omega⟩ = s ∧
            pfucbExplore hA hd x₁ r ε δ kf pre ⟨h.1, by omega⟩ s = a then dotP (P s a) v else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
      have hdiff_sum : (∑ h : Fin m, if epState x₁ ep ⟨h.1, by omega⟩ = s ∧
            pfucbExplore hA hd x₁ r ε δ kf pre ⟨h.1, by omega⟩ s = a then v (ep h) else 0) -
          (∑ h : Fin m, if epState x₁ ep ⟨h.1, by omega⟩ = s ∧
            pfucbExplore hA hd x₁ r ε δ kf pre ⟨h.1, by omega⟩ s = a then dotP (P s a) v else 0) =
          ∑ h : Fin m, if epState x₁ ep ⟨h.1, by omega⟩ = s ∧
            pfucbExplore hA hd x₁ r ε δ kf pre ⟨h.1, by omega⟩ s = a then
            v (ep h) - dotP (P s a) v else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
      dsimp [pfucbExplore, pfucbW] at hstep_v hstep_c hdiff_sum ⊢
      have hpush1 : ∀ s' : Fin S,
          ((∑ h : Fin m, if epState x₁ ep ⟨h.1, by omega⟩ = s ∧
            planPi hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
              (pfucbState hA hd x₁ r ε δ k pre).1
              (empKernel (pfucbState hA hd x₁ r ε δ k pre).1 (pfucbState hA hd x₁ r ε δ k pre).2)
              (gridPoint (paramMalg H d ε) (selectMaxW hA hd x₁ r ε δ
                (pfucbState hA hd x₁ r ε δ k pre).1 (pfucbState hA hd x₁ r ε δ k pre).2))
              ⟨h.1, by omega⟩ s = a ∧ ep h = s' then (1 : ℕ) else 0 : ℕ) : ℝ) =
          ∑ h : Fin m, if epState x₁ ep ⟨h.1, by omega⟩ = s ∧
            planPi hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
              (pfucbState hA hd x₁ r ε δ k pre).1
              (empKernel (pfucbState hA hd x₁ r ε δ k pre).1 (pfucbState hA hd x₁ r ε δ k pre).2)
              (gridPoint (paramMalg H d ε) (selectMaxW hA hd x₁ r ε δ
                (pfucbState hA hd x₁ r ε δ k pre).1 (pfucbState hA hd x₁ r ε δ k pre).2))
              ⟨h.1, by omega⟩ s = a ∧ ep h = s' then (1 : ℝ) else 0 := by
        intro s'; push_cast; rfl
      have hpush2 : ((∑ h : Fin m, if epState x₁ ep ⟨h.1, by omega⟩ = s ∧
            planPi hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
              (pfucbState hA hd x₁ r ε δ k pre).1
              (empKernel (pfucbState hA hd x₁ r ε δ k pre).1 (pfucbState hA hd x₁ r ε δ k pre).2)
              (gridPoint (paramMalg H d ε) (selectMaxW hA hd x₁ r ε δ
                (pfucbState hA hd x₁ r ε δ k pre).1 (pfucbState hA hd x₁ r ε δ k pre).2))
              ⟨h.1, by omega⟩ s = a then (1 : ℕ) else 0 : ℕ) : ℝ) =
          ∑ h : Fin m, if epState x₁ ep ⟨h.1, by omega⟩ = s ∧
            planPi hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
              (pfucbState hA hd x₁ r ε δ k pre).1
              (empKernel (pfucbState hA hd x₁ r ε δ k pre).1 (pfucbState hA hd x₁ r ε δ k pre).2)
              (gridPoint (paramMalg H d ε) (selectMaxW hA hd x₁ r ε δ
                (pfucbState hA hd x₁ r ε δ k pre).1 (pfucbState hA hd x₁ r ε δ k pre).2))
              ⟨h.1, by omega⟩ s = a then (1 : ℝ) else 0 := by
        push_cast; rfl
      simp_rw [hpush1, hpush2] at *
      linarith

lemma empKernel_dotP_sub_eq_causalSum {H S A d : ℕ} (hH : 2 ≤ H) (hA : 1 ≤ A) (hd : 1 ≤ d)
    (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (s : Fin S) (a : Fin A) (v : Fin S → ℝ)
    (k : Fin (paramK S A H d ε δ)) (pre : Pref S (k.1 * (H - 1)))
    (hN : 1 ≤ (pfucbState hA hd x₁ r ε δ k.1 pre).1 s a) :
    dotP (empKernel (pfucbState hA hd x₁ r ε δ k.1 pre).1
      (pfucbState hA hd x₁ r ε δ k.1 pre).2 s a) v - dotP (P s a) v =
    causalSum (visitInd hA hd x₁ r ε δ s a) (P s a) v (k.1 * (H - 1))
      (Nat.mul_le_mul_right (H - 1) (le_of_lt k.2)) pre /
      ((pfucbState hA hd x₁ r ε δ k.1 pre).1 s a : ℝ) := by
  set st := pfucbState hA hd x₁ r ε δ k.1 pre
  have hne : st.1 s a ≠ 0 := by omega
  have hpos : (0 : ℝ) < (st.1 s a : ℝ) := by exact_mod_cast (show 0 < st.1 s a by omega)
  have hcs := (pfucbState_eq_causal hH hA hd P x₁ r ε δ s a v k.1 (le_of_lt k.2) pre).2
  rw [← hcs]
  dsimp [dotP, empKernel]
  have h1 : ∑ s' : Fin S, (if st.1 s a = 0 then (0 : ℝ) else (st.2 s a s' : ℝ) / (st.1 s a : ℝ)) * v s' =
      (∑ s' : Fin S, (st.2 s a s' : ℝ) * v s') / (st.1 s a : ℝ) := by
    simp only [if_neg hne, div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s' _ => by ring
  rw [h1, sub_div, mul_div_cancel_left₀ _ hpos.ne']

-- ============================================================================
-- Section 9: High-Probability Good Events E1, E2, E3 (Lemmas 8, 9, 10)
-- ============================================================================

-- Unified min{d, S} deterministic net V ⊂ [0, H]^S (analysis-only)
def valNet {H S A d : ℕ} (hA : 1 ≤ A) (P : Fin S → Fin A → Fin S → ℝ)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ) : Finset (Fin S → ℝ) :=
  if d ≤ S then
    (Finset.univ : Finset (Fin (H - 1))).biUnion fun h =>
      (simplexGrid d (paramMw S A H d ε δ)).image fun z =>
        bellmanVStar hA P r (gridPoint (paramMw S A H d ε δ) z) (h.1 + 1)
  else
    (boxGrid S (paramMv S A H d ε δ)).image (boxPoint (H : ℝ) (paramMv S A H d ε δ))

lemma valNet_bounds {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {v : Fin S → ℝ} (hv : v ∈ valNet hA P r ε δ) (s : Fin S) :
    0 ≤ v s ∧ v s ≤ (H : ℝ) := by
  have hζpos := paramZeta_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hdr : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  dsimp [valNet] at hv
  split_ifs at hv with hds
  · rw [Finset.mem_biUnion] at hv
    rcases hv with ⟨h, _, hv⟩
    rw [Finset.mem_image] at hv
    rcases hv with ⟨z, hz, rfl⟩
    have hmw1 : 1 ≤ paramMw S A H d ε δ := by
      have : (0 : ℝ) < (d : ℝ) * H / paramZeta S A H d ε δ := by positivity
      exact Nat.ceil_pos.mpr this
    have hw := inSimplex_gridPoint hmw1 hz
    let π0 : DetPolicy H S A := fun _ _ => ⟨0, hA⟩
    have hb := bellmanV_bounds hA hP hr (validPolicy_detToRand π0) hw (H - (h.1 + 1)) (by omega) s
    rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hb
    refine ⟨hb.1.trans hb.2.1, hb.2.2.trans ?_⟩
    exact_mod_cast (show H - (h.1 + 1) ≤ H by omega)
  · rw [Finset.mem_image] at hv
    rcases hv with ⟨z, hz, rfl⟩
    simp only [boxGrid, Fintype.mem_piFinset, Finset.mem_range] at hz
    have hmv1 : 1 ≤ paramMv S A H d ε δ := Nat.ceil_pos.mpr (by positivity)
    have hmv_pos : (0 : ℝ) < (paramMv S A H d ε δ : ℝ) := by exact_mod_cast (show 0 < paramMv S A H d ε δ by omega)
    dsimp [boxPoint]
    refine ⟨by positivity, ?_⟩
    have hzle : (z s : ℝ) ≤ (paramMv S A H d ε δ : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp (hz s))
    calc (H : ℝ) / (paramMv S A H d ε δ : ℝ) * (z s : ℝ)
        ≤ (H : ℝ) / (paramMv S A H d ε δ : ℝ) * (paramMv S A H d ε δ : ℝ) :=
          mul_le_mul_of_nonneg_left hzle (by positivity)
      _ = (H : ℝ) := div_mul_cancel₀ _ hmv_pos.ne'

def EventE1 {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (ω : Pref S (paramK S A H d ε δ * (H - 1))) : Prop :=
  ∀ (s : Fin S) (a : Fin A) (k : Fin (paramK S A H d ε δ))
    (v : Fin S → ℝ), v ∈ valNet hA P r ε δ →
    let st := pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))
    1 ≤ st.1 s a →
    |dotP (empKernel st.1 st.2 s a) v - dotP (P s a) v| ≤
      Real.sqrt (2 * varP (P s a) v * paramIota1 S A H d ε δ / (st.1 s a : ℝ)) +
        (H : ℝ) * paramIota1 S A H d ε δ / (st.1 s a : ℝ)

-- Lemma 8(1): P(E1) ≥ 1 - δ / 4
theorem prob_EventE1 {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    probEvent (algStepKernel P x₁ (pfucbExplore hA hd x₁ r ε δ))
      (EventE1 hA hd P x₁ r ε δ) ≥ 1 - δ / 4 := by
  let K := paramK S A H d ε δ
  let Kstep := algStepKernel P x₁ (pfucbExplore hA hd x₁ r ε δ)
  have hK := validStepKernel_algStepKernel hP x₁ (pfucbExplore hA hd x₁ r ε δ)
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hι1 := paramIota1_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  let bad : (Fin S × Fin A) × (Fin S → ℝ) → Pref S (K * (H - 1)) → Prop := fun p ω =>
    ∃ (t : ℕ) (ht : t ≤ K * (H - 1)),
      1 ≤ causalCount (visitInd hA hd x₁ r ε δ p.1.1 p.1.2) t ht (truncPref ht ω) ∧
      Real.sqrt (2 * varP (P p.1.1 p.1.2) p.2 * paramIota1 S A H d ε δ /
          (causalCount (visitInd hA hd x₁ r ε δ p.1.1 p.1.2) t ht (truncPref ht ω) : ℝ)) +
        (H : ℝ) * paramIota1 S A H d ε δ /
          (causalCount (visitInd hA hd x₁ r ε δ p.1.1 p.1.2) t ht (truncPref ht ω) : ℝ) ≤
        |causalSum (visitInd hA hd x₁ r ε δ p.1.1 p.1.2) (P p.1.1 p.1.2) p.2 t ht (truncPref ht ω) /
          (causalCount (visitInd hA hd x₁ r ε δ p.1.1 p.1.2) t ht (truncPref ht ω) : ℝ)|
  let idxSet : Finset ((Fin S × Fin A) × (Fin S → ℝ)) :=
    (Finset.univ : Finset (Fin S × Fin A)) ×ˢ valNet hA P r ε δ
  have hcompl_sub : ∀ ω : Pref S (K * (H - 1)), ¬ EventE1 hA hd P x₁ r ε δ ω →
      ∃ p ∈ idxSet, bad p ω := by
    intro ω hnot
    dsimp [EventE1] at hnot
    push_neg at hnot
    rcases hnot with ⟨s, a, k, v, hv, hN1, hgt⟩
    refine ⟨((s, a), v), Finset.mem_product.mpr ⟨Finset.mem_univ _, hv⟩,
      k.1 * (H - 1), Nat.mul_le_mul_right (H - 1) (le_of_lt k.2), ?_, ?_⟩
    · have hceq := (pfucbState_eq_causal hH hA hd P x₁ r ε δ s a v k.1 (le_of_lt k.2)
        (episodePrefix ω k.1 (le_of_lt k.2))).1
      dsimp [episodePrefix] at hceq hN1
      rw [← hceq]; exact hN1
    · have hceq := (pfucbState_eq_causal hH hA hd P x₁ r ε δ s a v k.1 (le_of_lt k.2)
        (episodePrefix ω k.1 (le_of_lt k.2))).1
      have hdeq := empKernel_dotP_sub_eq_causalSum hH hA hd P x₁ r ε δ s a v k
        (episodePrefix ω k.1 (le_of_lt k.2)) hN1
      dsimp [episodePrefix] at hceq hdeq hgt
      rw [← hceq, ← hdeq]
      exact hgt.le
  have hbad_le : probEvent Kstep (fun ω => ¬ EventE1 hA hd P x₁ r ε δ ω) ≤ δ / 4 := by
    calc probEvent Kstep (fun ω => ¬ EventE1 hA hd P x₁ r ε δ ω)
        ≤ probEvent Kstep (fun ω => ∃ p ∈ idxSet, bad p ω) := probEvent_mono hK hcompl_sub
      _ ≤ ∑ p ∈ idxSet, probEvent Kstep (bad p) := probEvent_exists_le hK idxSet bad
      _ ≤ ∑ _p ∈ idxSet, 2 * ((K * (H - 1) : ℕ) : ℝ) * Real.exp (-(paramIota1 S A H d ε δ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hv : p.2 ∈ valNet hA P r ε δ := (Finset.mem_product.mp hp).2
          exact anytime_bernstein hK (visitInd hA hd x₁ r ε δ p.1.1 p.1.2)
            (hP p.1.1 p.1.2).1 (hP p.1.1 p.1.2).2
            (fun t pre hI => algStepKernel_eq_of_visitInd hA hd P x₁ r ε δ p.1.1 p.1.2 t pre hI)
            hHr (fun s' => (valNet_bounds hS hA hH hd hP hr hε0 hε1 hδ0 hδ1 hv s').1)
            (fun s' => (valNet_bounds hS hA hH hd hP hr hε0 hε1 hδ0 hδ1 hv s').2) hι1
      _ = (idxSet.card : ℝ) * (2 * ((K * (H - 1) : ℕ) : ℝ) * Real.exp (-(paramIota1 S A H d ε δ))) := by
          simp
      _ ≤ δ / 4 := by
          have hcard_idx : (idxSet.card : ℝ) = (S : ℝ) * (A : ℝ) * ((valNet hA P r ε δ).card : ℝ) := by
            simp [idxSet, Finset.card_product]
          rw [hcard_idx]
          have hHm1 : ((K * (H - 1) : ℕ) : ℝ) ≤ (K : ℝ) * (H : ℝ) := by
            push_cast
            have : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
            nlinarith [Nat.cast_nonneg (α := ℝ) K]
          have hKpos : (0 : ℝ) < (K : ℝ) := by
            exact_mod_cast (show 0 < K by have := paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1; omega)
          have hSr : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
          have hAr : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
          dsimp [paramIota1]
          split_ifs with hds
          · have hvcard : ((valNet hA P r ε δ).card : ℝ) ≤
                (H : ℝ) * ((paramMw S A H d ε δ : ℝ) + 1) ^ d := by
              have hc : (valNet hA P r ε δ).card ≤ (H - 1) * (paramMw S A H d ε δ + 1) ^ d := by
                dsimp [valNet]; rw [if_pos hds]
                calc ((Finset.univ : Finset (Fin (H - 1))).biUnion _).card
                    ≤ ∑ _h : Fin (H - 1), ((simplexGrid d (paramMw S A H d ε δ)).image _).card :=
                      Finset.card_biUnion_le
                  _ ≤ ∑ _h : Fin (H - 1), (paramMw S A H d ε δ + 1) ^ d := by
                      refine Finset.sum_le_sum fun _ _ =>
                        Finset.card_image_le.trans (simplexGrid_card_le d _)
                  _ = (H - 1) * (paramMw S A H d ε δ + 1) ^ d := by simp
              have hcR : ((valNet hA P r ε δ).card : ℝ) ≤
                  ((H - 1 : ℕ) : ℝ) * ((paramMw S A H d ε δ : ℝ) + 1) ^ d := by exact_mod_cast hc
              have hleH : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
              nlinarith [pow_nonneg (show (0 : ℝ) ≤ (paramMw S A H d ε δ : ℝ) + 1 by positivity) d]
            have hexp : Real.exp (-(Real.log (8 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ) +
                (d : ℝ) * Real.log ((paramMw S A H d ε δ : ℝ) + 1))) =
                (δ / (8 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2)) *
                  (((paramMw S A H d ε δ : ℝ) + 1) ^ d)⁻¹ := by
              rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
                Real.exp_log (by positivity), ← Real.log_pow,
                Real.exp_log (by positivity), inv_div]
            rw [hexp]
            have hmw_pos : (0 : ℝ) < ((paramMw S A H d ε δ : ℝ) + 1) ^ d := by positivity
            have hbound : (S : ℝ) * (A : ℝ) * ((valNet hA P r ε δ).card : ℝ) *
                (2 * ((K * (H - 1) : ℕ) : ℝ) *
                  ((δ / (8 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2)) *
                    (((paramMw S A H d ε δ : ℝ) + 1) ^ d)⁻¹)) ≤
                (S : ℝ) * (A : ℝ) * ((H : ℝ) * ((paramMw S A H d ε δ : ℝ) + 1) ^ d) *
                (2 * ((K : ℝ) * (H : ℝ)) *
                  ((δ / (8 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2)) *
                    (((paramMw S A H d ε δ : ℝ) + 1) ^ d)⁻¹)) := by
              gcongr
            refine hbound.trans_eq ?_
            field_simp [hSr.ne', hAr.ne', hKpos.ne', hHr.ne', hmw_pos.ne']
            ring
          · have hvcard : ((valNet hA P r ε δ).card : ℝ) ≤ ((paramMv S A H d ε δ : ℝ) + 1) ^ S := by
              have hc : (valNet hA P r ε δ).card ≤ (paramMv S A H d ε δ + 1) ^ S := by
                dsimp [valNet]; rw [if_neg hds]
                exact Finset.card_image_le.trans (boxGrid_card S _).le
              exact_mod_cast hc
            have hexp : Real.exp (-(Real.log (8 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (H : ℝ) / δ) +
                (S : ℝ) * Real.log ((paramMv S A H d ε δ : ℝ) + 1))) =
                (δ / (8 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (H : ℝ))) *
                  (((paramMv S A H d ε δ : ℝ) + 1) ^ S)⁻¹ := by
              rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
                Real.exp_log (by positivity), ← Real.log_pow,
                Real.exp_log (by positivity), inv_div]
            rw [hexp]
            have hmv_pos : (0 : ℝ) < ((paramMv S A H d ε δ : ℝ) + 1) ^ S := by positivity
            have hbound : (S : ℝ) * (A : ℝ) * ((valNet hA P r ε δ).card : ℝ) *
                (2 * ((K * (H - 1) : ℕ) : ℝ) *
                  ((δ / (8 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (H : ℝ))) *
                    (((paramMv S A H d ε δ : ℝ) + 1) ^ S)⁻¹)) ≤
                (S : ℝ) * (A : ℝ) * (((paramMv S A H d ε δ : ℝ) + 1) ^ S) *
                (2 * ((K : ℝ) * (H : ℝ)) *
                  ((δ / (8 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (H : ℝ))) *
                    (((paramMv S A H d ε δ : ℝ) + 1) ^ S)⁻¹)) := by
              gcongr
            refine hbound.trans_eq ?_
            field_simp [hSr.ne', hAr.ne', hKpos.ne', hHr.ne', hmv_pos.ne']
            ring
  have hcompl := probEvent_compl hK (EventE1 hA hd P x₁ r ε δ)
  linarith

-- Lemma 8(2): Continuous extension (E1*) to ALL w ∈ Δ_d
lemma EventE1_continuous {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ω : Pref S (paramK S A H d ε δ * (H - 1))}
    (hE1 : EventE1 hA hd P x₁ r ε δ ω)
    (s : Fin S) (a : Fin A) (k : Fin (paramK S A H d ε δ)) (h : Fin (H - 1))
    {w : Fin d → ℝ} (hw : InSimplex w)
    (hN : 1 ≤ (pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))).1 s a) :
    let st := pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))
    |dotP (empKernel st.1 st.2 s a) (bellmanVStar hA P r w (h.1 + 1)) -
      dotP (P s a) (bellmanVStar hA P r w (h.1 + 1))| ≤
    Real.sqrt (2 * varP (P s a) (bellmanVStar hA P r w (h.1 + 1)) * paramIota1 S A H d ε δ /
        (st.1 s a : ℝ)) +
      (H : ℝ) * paramIota1 S A H d ε δ / (st.1 s a : ℝ) +
      (2 + Real.sqrt (2 * paramIota1 S A H d ε δ)) * paramZeta S A H d ε δ := by
  set st := pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))
  set u := bellmanVStar hA P r w (h.1 + 1)
  set ζ := paramZeta S A H d ε δ
  set ι1 := paramIota1 S A H d ε δ
  have hζpos : 0 < ζ := paramZeta_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hι1pos : 0 < ι1 := paramIota1_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hNpos : (0 : ℝ) < (st.1 s a : ℝ) := by exact_mod_cast (show 0 < st.1 s a by omega)
  have hNge1 : (1 : ℝ) ≤ (st.1 s a : ℝ) := by exact_mod_cast hN
  -- Find v ∈ valNet with ‖u - v‖_∞ ≤ ζ
  have hex_v : ∃ v ∈ valNet hA P r ε δ, ∀ s' : Fin S, |u s' - v s'| ≤ ζ := by
    dsimp [valNet]
    split_ifs with hds
    · have hmw_ge : (d : ℝ) * H / ζ ≤ (paramMw S A H d ε δ : ℝ) := Nat.le_ceil _
      have hmw1 : 1 ≤ paramMw S A H d ε δ :=
        Nat.ceil_pos.mpr (div_pos (by positivity) hζpos)
      have hmw_pos : (0 : ℝ) < (paramMw S A H d ε δ : ℝ) := by exact_mod_cast (show 0 < paramMw S A H d ε δ by omega)
      obtain ⟨hzmem, hl1⟩ := simplexRound_spec hmw1 hw
      let z := simplexRound (paramMw S A H d ε δ) w
      refine ⟨bellmanVStar hA P r (gridPoint (paramMw S A H d ε δ) z) (h.1 + 1), ?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ h, Finset.mem_image.mpr ⟨z, hzmem, rfl⟩⟩
      · intro s'
        have hlip := bellmanVStar_lipschitz hA hP hr hw (inSimplex_gridPoint hmw1 hzmem)
          (H - (h.1 + 1)) (by omega) s'
        rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hlip
        have hrem_le : ((H - (h.1 + 1) : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show H - (h.1 + 1) ≤ H by omega)
        have hsum_nn : 0 ≤ ∑ i : Fin d, |w i - gridPoint (paramMw S A H d ε δ) z i| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hdH_le : (H : ℝ) * ((d : ℝ) / (paramMw S A H d ε δ : ℝ)) ≤ ζ := by
          have := (div_le_iff₀ hζpos).mp hmw_ge
          rw [mul_div_assoc', div_le_iff₀ hmw_pos]
          linarith
        calc |u s' - bellmanVStar hA P r (gridPoint (paramMw S A H d ε δ) z) (h.1 + 1) s'|
            ≤ ((H - (h.1 + 1) : ℕ) : ℝ) * ∑ i : Fin d, |w i - gridPoint (paramMw S A H d ε δ) z i| := hlip
          _ ≤ (H : ℝ) * ((d : ℝ) / (paramMw S A H d ε δ : ℝ)) := by
              calc ((H - (h.1 + 1) : ℕ) : ℝ) * _ ≤ (H : ℝ) * _ :=
                    mul_le_mul_of_nonneg_right hrem_le hsum_nn
                _ ≤ (H : ℝ) * ((d : ℝ) / (paramMw S A H d ε δ : ℝ)) :=
                    mul_le_mul_of_nonneg_left hl1 hHr.le
          _ ≤ ζ := hdH_le
    · have hmv_ge : (H : ℝ) / ζ ≤ (paramMv S A H d ε δ : ℝ) := Nat.le_ceil _
      let π0 : DetPolicy H S A := fun _ _ => ⟨0, hA⟩
      have hu0 : ∀ s', 0 ≤ u s' := fun s' => by
        have hb := bellmanV_bounds hA hP hr (validPolicy_detToRand π0) hw (H - (h.1 + 1)) (by omega) s'
        rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hb
        exact hb.1.trans hb.2.1
      have huH : ∀ s', u s' ≤ (H : ℝ) := fun s' => by
        have hb := bellmanV_bounds hA hP hr (validPolicy_detToRand π0) hw (H - (h.1 + 1)) (by omega) s'
        rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hb
        exact hb.2.2.trans (by exact_mod_cast (show H - (h.1 + 1) ≤ H by omega))
      obtain ⟨z, hz, hspec⟩ := boxApprox_exists hHr hζpos (paramMv S A H d ε δ) hmv_ge hu0 huH
      exact ⟨boxPoint (H : ℝ) (paramMv S A H d ε δ) z,
        Finset.mem_image.mpr ⟨z, hz, rfl⟩, fun s' => (hspec s').2.2⟩
  rcases hex_v with ⟨v, hv_mem, hv_close⟩
  have hconc := hE1 s a k v hv_mem hN
  -- Transfer |(Phat - P)·u| ≤ |(Phat - P)·v| + 2ζ and √Var(v) ≤ √Var(u) + ζ
  have hdot_err : |(dotP (empKernel st.1 st.2 s a) u - dotP (P s a) u) -
      (dotP (empKernel st.1 st.2 s a) v - dotP (P s a) v)| ≤ 2 * ζ := by
    have hrew : (dotP (empKernel st.1 st.2 s a) u - dotP (P s a) u) -
        (dotP (empKernel st.1 st.2 s a) v - dotP (P s a) v) =
        dotP (empKernel st.1 st.2 s a) (fun s' => u s' - v s') -
        dotP (P s a) (fun s' => u s' - v s') := by
      rw [dotP_sub, dotP_sub]; ring
    rw [hrew]
    have h1 : |dotP (empKernel st.1 st.2 s a) (fun s' => u s' - v s')| ≤ ζ := by
      calc |∑ s' : Fin S, empKernel st.1 st.2 s a s' * (u s' - v s')|
          ≤ ∑ s' : Fin S, |empKernel st.1 st.2 s a s' * (u s' - v s')| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s' : Fin S, empKernel st.1 st.2 s a s' * ζ := by
            refine Finset.sum_le_sum fun s' _ => ?_
            rw [abs_mul, abs_of_nonneg (empKernel_nonneg _ _ s a s')]
            exact mul_le_mul_of_nonneg_left (hv_close s') (empKernel_nonneg _ _ s a s')
        _ = ζ := by rw [← Finset.sum_mul, sum_empKernel_eq_one hA hd x₁ r ε δ k.1 _ s a hN, one_mul]
    have h2 : |dotP (P s a) (fun s' => u s' - v s')| ≤ ζ := by
      calc |∑ s' : Fin S, P s a s' * (u s' - v s')|
          ≤ ∑ s' : Fin S, |P s a s' * (u s' - v s')| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s' : Fin S, P s a s' * ζ := by
            refine Finset.sum_le_sum fun s' _ => ?_
            rw [abs_mul, abs_of_nonneg ((hP s a).1 s')]
            exact mul_le_mul_of_nonneg_left (hv_close s') ((hP s a).1 s')
        _ = ζ := by rw [← Finset.sum_mul, (hP s a).2, one_mul]
    calc |dotP (empKernel st.1 st.2 s a) (fun s' => u s' - v s') - dotP (P s a) (fun s' => u s' - v s')|
        ≤ |dotP (empKernel st.1 st.2 s a) (fun s' => u s' - v s')| +
          |dotP (P s a) (fun s' => u s' - v s')| := abs_sub _ _
      _ ≤ 2 * ζ := by linarith
  have hvar_err : Real.sqrt (varP (P s a) v) ≤ Real.sqrt (varP (P s a) u) + ζ := by
    have hm := sqrt_varP_sub_le (hP s a).1 v u
    have hd_var : varP (P s a) (fun s' => v s' - u s') ≤ ζ ^ 2 := by
      calc varP (P s a) (fun s' => v s' - u s')
          ≤ dotP (P s a) (fun s' => (v s' - u s') ^ 2) := varP_le_dot_sq (hP s a).2 _
        _ ≤ dotP (P s a) (fun _ => ζ ^ 2) := by
            refine dotP_le_dotP (hP s a).1 fun s' => ?_
            have h1 : |v s' - u s'| ≤ ζ := by rw [abs_sub_comm]; exact hv_close s'
            calc (v s' - u s') ^ 2 = |v s' - u s'| ^ 2 := (sq_abs _).symm
              _ ≤ ζ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ζ ^ 2 := dotP_const (hP s a).2 _
    have hsq : Real.sqrt (varP (P s a) (fun s' => v s' - u s')) ≤ ζ := by
      calc Real.sqrt (varP (P s a) (fun s' => v s' - u s'))
          ≤ Real.sqrt (ζ ^ 2) := Real.sqrt_le_sqrt hd_var
        _ = ζ := Real.sqrt_sq hζpos.le
    linarith
  have hfac_le : Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) ≤ Real.sqrt (2 * ι1) := by
    apply Real.sqrt_le_sqrt
    exact div_le_self (by positivity) hNge1
  have hsqrt_split : ∀ f : Fin S → ℝ,
      Real.sqrt (2 * varP (P s a) f * ι1 / (st.1 s a : ℝ)) =
      Real.sqrt (varP (P s a) f) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) := by
    intro f
    rw [show 2 * varP (P s a) f * ι1 / (st.1 s a : ℝ) =
        varP (P s a) f * (2 * ι1 / (st.1 s a : ℝ)) by ring]
    exact Real.sqrt_mul (varP_nonneg (hP s a).1 f) _
  have htri : |dotP (empKernel st.1 st.2 s a) u - dotP (P s a) u| ≤
      |dotP (empKernel st.1 st.2 s a) v - dotP (P s a) v| + 2 * ζ := by
    have := abs_sub_abs_le_abs_sub (dotP (empKernel st.1 st.2 s a) u - dotP (P s a) u)
      (dotP (empKernel st.1 st.2 s a) v - dotP (P s a) v)
    linarith
  have hconc' : |dotP (empKernel st.1 st.2 s a) v - dotP (P s a) v| ≤
      Real.sqrt (varP (P s a) v) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) +
        (H : ℝ) * ι1 / (st.1 s a : ℝ) := by
    rw [← hsqrt_split v]; exact hconc
  dsimp only
  rw [hsqrt_split u]
  have hmul : Real.sqrt (varP (P s a) v) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) ≤
      Real.sqrt (varP (P s a) u) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) +
        Real.sqrt (2 * ι1) * ζ := by
    calc Real.sqrt (varP (P s a) v) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ))
        ≤ (Real.sqrt (varP (P s a) u) + ζ) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) :=
          mul_le_mul_of_nonneg_right hvar_err (Real.sqrt_nonneg _)
      _ = Real.sqrt (varP (P s a) u) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) +
          ζ * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) := by ring
      _ ≤ Real.sqrt (varP (P s a) u) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) +
          Real.sqrt (2 * ι1) * ζ := by nlinarith
  linarith [htri, hconc', hmul]

-- Event E2: Entrywise transition concentration (independent of d!)
def EventE2 {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (ω : Pref S (paramK S A H d ε δ * (H - 1))) : Prop :=
  ∀ (s : Fin S) (a : Fin A) (s' : Fin S) (k : Fin (paramK S A H d ε δ)),
    let st := pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))
    1 ≤ st.1 s a →
    |empKernel st.1 st.2 s a s' - P s a s'| ≤
      Real.sqrt (2 * P s a s' * paramIota0 S A H d ε δ / (st.1 s a : ℝ)) +
        paramIota0 S A H d ε δ / (st.1 s a : ℝ)

-- Lemma 9(1): P(E2) ≥ 1 - δ / 4
theorem prob_EventE2 {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ}
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    probEvent (algStepKernel P x₁ (pfucbExplore hA hd x₁ r ε δ))
      (EventE2 hA hd P x₁ r ε δ) ≥ 1 - δ / 4 := by
  let K := paramK S A H d ε δ
  let Kstep := algStepKernel P x₁ (pfucbExplore hA hd x₁ r ε δ)
  have hK := validStepKernel_algStepKernel hP x₁ (pfucbExplore hA hd x₁ r ε δ)
  have hι0 := paramIota0_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  let indV : Fin S → Fin S → ℝ := fun s' s'' => if s'' = s' then 1 else 0
  have hdot_ind : ∀ (p : Fin S → ℝ) (s' : Fin S), dotP p (indV s') = p s' := by
    intro p s'; simp [dotP, indV]
  have hvar_ind : ∀ (s : Fin S) (a : Fin A) (s' : Fin S),
      varP (P s a) (indV s') ≤ P s a s' := by
    intro s a s'
    calc varP (P s a) (indV s')
        ≤ dotP (P s a) (fun s'' => (indV s' s'') ^ 2) := varP_le_dot_sq (hP s a).2 _
      _ = P s a s' := by simp [dotP, indV]
  let bad : (Fin S × Fin A × Fin S) → Pref S (K * (H - 1)) → Prop := fun p ω =>
    ∃ (t : ℕ) (ht : t ≤ K * (H - 1)),
      1 ≤ causalCount (visitInd hA hd x₁ r ε δ p.1 p.2.1) t ht (truncPref ht ω) ∧
      Real.sqrt (2 * varP (P p.1 p.2.1) (indV p.2.2) * paramIota0 S A H d ε δ /
          (causalCount (visitInd hA hd x₁ r ε δ p.1 p.2.1) t ht (truncPref ht ω) : ℝ)) +
        1 * paramIota0 S A H d ε δ /
          (causalCount (visitInd hA hd x₁ r ε δ p.1 p.2.1) t ht (truncPref ht ω) : ℝ) ≤
        |causalSum (visitInd hA hd x₁ r ε δ p.1 p.2.1) (P p.1 p.2.1) (indV p.2.2) t ht (truncPref ht ω) /
          (causalCount (visitInd hA hd x₁ r ε δ p.1 p.2.1) t ht (truncPref ht ω) : ℝ)|
  have hcompl_sub : ∀ ω : Pref S (K * (H - 1)), ¬ EventE2 hA hd P x₁ r ε δ ω →
      ∃ p ∈ (Finset.univ : Finset (Fin S × Fin A × Fin S)), bad p ω := by
    intro ω hnot
    dsimp [EventE2] at hnot
    push_neg at hnot
    rcases hnot with ⟨s, a, s', k, hN1, hgt⟩
    refine ⟨(s, a, s'), Finset.mem_univ _,
      k.1 * (H - 1), Nat.mul_le_mul_right (H - 1) (le_of_lt k.2), ?_, ?_⟩
    · have hceq := (pfucbState_eq_causal hH hA hd P x₁ r ε δ s a (indV s') k.1 (le_of_lt k.2)
        (episodePrefix ω k.1 (le_of_lt k.2))).1
      dsimp [episodePrefix] at hceq hN1
      rw [← hceq]; exact hN1
    · have hceq := (pfucbState_eq_causal hH hA hd P x₁ r ε δ s a (indV s') k.1 (le_of_lt k.2)
        (episodePrefix ω k.1 (le_of_lt k.2))).1
      have hdeq := empKernel_dotP_sub_eq_causalSum hH hA hd P x₁ r ε δ s a (indV s') k
        (episodePrefix ω k.1 (le_of_lt k.2)) hN1
      rw [hdot_ind, hdot_ind] at hdeq
      dsimp [episodePrefix] at hceq hdeq hgt
      rw [← hceq, ← hdeq, one_mul]
      have hsq_le : Real.sqrt (2 * varP (P s a) (indV s') * paramIota0 S A H d ε δ /
          ((pfucbState hA hd x₁ r ε δ k.1 (truncPref (Nat.mul_le_mul_right (H - 1) (le_of_lt k.2)) ω)).1 s a : ℝ)) ≤
          Real.sqrt (2 * P s a s' * paramIota0 S A H d ε δ /
            ((pfucbState hA hd x₁ r ε δ k.1 (truncPref (Nat.mul_le_mul_right (H - 1) (le_of_lt k.2)) ω)).1 s a : ℝ)) := by
        apply Real.sqrt_le_sqrt
        have hvi := hvar_ind s a s'
        gcongr
      linarith
  have hbad_le : probEvent Kstep (fun ω => ¬ EventE2 hA hd P x₁ r ε δ ω) ≤ δ / 4 := by
    calc probEvent Kstep (fun ω => ¬ EventE2 hA hd P x₁ r ε δ ω)
        ≤ probEvent Kstep (fun ω => ∃ p ∈ (Finset.univ : Finset (Fin S × Fin A × Fin S)), bad p ω) :=
          probEvent_mono hK hcompl_sub
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin S × Fin A × Fin S)), probEvent Kstep (bad p) :=
          probEvent_exists_le hK _ bad
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin S × Fin A × Fin S)),
            2 * ((K * (H - 1) : ℕ) : ℝ) * Real.exp (-(paramIota0 S A H d ε δ)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          exact anytime_bernstein hK (visitInd hA hd x₁ r ε δ p.1 p.2.1)
            (hP p.1 p.2.1).1 (hP p.1 p.2.1).2
            (fun t pre hI => algStepKernel_eq_of_visitInd hA hd P x₁ r ε δ p.1 p.2.1 t pre hI)
            one_pos (fun s'' => by dsimp [indV]; split_ifs <;> norm_num)
            (fun s'' => by dsimp [indV]; split_ifs <;> norm_num) hι0
      _ = ((S : ℝ) ^ 2 * (A : ℝ)) * (2 * ((K * (H - 1) : ℕ) : ℝ) * Real.exp (-(paramIota0 S A H d ε δ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring
      _ ≤ δ / 4 := by
          have hSr : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
          have hAr : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
          have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
          have hKpos : (0 : ℝ) < (K : ℝ) := by
            exact_mod_cast (show 0 < K by have := paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1; omega)
          have hHm1 : ((K * (H - 1) : ℕ) : ℝ) ≤ (K : ℝ) * (H : ℝ) := by
            push_cast
            have : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
            nlinarith [Nat.cast_nonneg (α := ℝ) K]
          have hexp : Real.exp (-(paramIota0 S A H d ε δ)) =
              δ / (8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ)) := by
            dsimp [paramIota0]
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          rw [hexp]
          have hbound : (S : ℝ) ^ 2 * (A : ℝ) *
              (2 * ((K * (H - 1) : ℕ) : ℝ) * (δ / (8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ)))) ≤
              (S : ℝ) ^ 2 * (A : ℝ) *
              (2 * ((K : ℝ) * (H : ℝ)) * (δ / (8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hHm1 (by norm_num)) (by positivity))
              (by positivity)
          refine hbound.trans_eq ?_
          field_simp [hSr.ne', hAr.ne', hKpos.ne', hHr.ne']
          ring
  have hcompl := probEvent_compl hK (EventE2 hA hd P x₁ r ε δ)
  linarith

-- Lemma 9(2): Algebraic consequences (E2a)-(E2e)
lemma E2_algebraic {p phat ι0 N H : ℝ} (hp : 0 ≤ p) (hphat : 0 ≤ phat)
    (hι0 : 0 ≤ ι0) (hN : 0 < N) (hH : 1 ≤ H)
    (hE2 : |phat - p| ≤ Real.sqrt (2 * p * ι0 / N) + ι0 / N) :
    p ≤ 2 * phat + 4 * ι0 / N ∧
    phat ≤ 2 * p + 2 * ι0 / N ∧
    |phat - p| ≤ Real.sqrt (4 * phat * ι0 / N) + 4 * ι0 / N ∧
    |phat - p| ≤ (1 / (4 * H)) * phat + 8 * H * ι0 / N ∧
    |phat - p| ≤ (1 / (4 * H)) * p + 3 * H * ι0 / N := by
  have hHpos : 0 < H := by linarith
  have hιN : 0 ≤ ι0 / N := by positivity
  have h2mul : ∀ {x : ℝ}, 0 ≤ x → 2 * Real.sqrt x = Real.sqrt (4 * x) := fun {x} _ => by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
  -- (E2a)
  have ha : p ≤ 2 * phat + 4 * ι0 / N := by
    have h1 : p - phat ≤ Real.sqrt (2 * p * ι0 / N) + ι0 / N := by
      have := (abs_le.mp hE2).1; linarith
    have h2 : Real.sqrt (2 * p * ι0 / N) ≤ p / 2 + ι0 / N := by
      have hgm := am_gm_sqrt (show 0 ≤ p / 2 by positivity) (show 0 ≤ ι0 / N by positivity)
      have heq : 2 * Real.sqrt (p / 2 * (ι0 / N)) = Real.sqrt (2 * p * ι0 / N) := by
        rw [h2mul (by positivity)]; congr 1; ring
      linarith
    have hr : 4 * ι0 / N = 4 * (ι0 / N) := by ring
    linarith
  -- (E2b)
  have hb : phat ≤ 2 * p + 2 * ι0 / N := by
    have h1 : phat - p ≤ Real.sqrt (2 * p * ι0 / N) + ι0 / N := by
      have := (abs_le.mp hE2).2; linarith
    have h2 : Real.sqrt (2 * p * ι0 / N) ≤ p + ι0 / (2 * N) := by
      have hgm := am_gm_sqrt hp (show 0 ≤ ι0 / (2 * N) by positivity)
      have heq : 2 * Real.sqrt (p * (ι0 / (2 * N))) = Real.sqrt (2 * p * ι0 / N) := by
        rw [h2mul (by positivity)]; congr 1; ring
      linarith
    have h3 : ι0 / (2 * N) ≤ ι0 / N := by
      rw [div_le_div_iff₀ (by positivity) hN]; nlinarith
    have hr : 2 * ι0 / N = 2 * (ι0 / N) := by ring
    linarith
  -- (E2c)
  have hc : |phat - p| ≤ Real.sqrt (4 * phat * ι0 / N) + 4 * ι0 / N := by
    have h1 : 2 * p * ι0 / N ≤ 4 * phat * ι0 / N + 8 * (ι0 / N) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right ha (show 0 ≤ 2 * ι0 / N by positivity)
      have hr : (2 * phat + 4 * ι0 / N) * (2 * ι0 / N) =
          4 * phat * ι0 / N + 8 * (ι0 / N) ^ 2 := by ring
      have hl : p * (2 * ι0 / N) = 2 * p * ι0 / N := by ring
      linarith
    have h2 : Real.sqrt (2 * p * ι0 / N) ≤
        Real.sqrt (4 * phat * ι0 / N) + Real.sqrt (8 * (ι0 / N) ^ 2) :=
      (Real.sqrt_le_sqrt h1).trans (sqrt_add_le (by positivity) (by positivity))
    have h3 : Real.sqrt (8 * (ι0 / N) ^ 2) ≤ 3 * (ι0 / N) := by
      rw [← Real.sqrt_sq (show 0 ≤ 3 * (ι0 / N) by positivity)]
      apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (ι0 / N)]
    have h4 : 3 * (ι0 / N) + ι0 / N = 4 * ι0 / N := by ring
    linarith
  -- (E2d)
  have hd : |phat - p| ≤ (1 / (4 * H)) * phat + 8 * H * ι0 / N := by
    have hgm := am_gm_sqrt (show 0 ≤ phat / (4 * H) by positivity)
      (show 0 ≤ 4 * H * ι0 / N by positivity)
    have heq : 2 * Real.sqrt (phat / (4 * H) * (4 * H * ι0 / N)) =
        Real.sqrt (4 * phat * ι0 / N) := by
      rw [h2mul (by positivity)]
      congr 1
      calc 4 * (phat / (4 * H) * (4 * H * ι0 / N))
          = (4 * H / (4 * H)) * (4 * phat * ι0 / N) := by ring
        _ = 4 * phat * ι0 / N := by rw [div_self (by positivity), one_mul]
    have h4 : 4 * ι0 / N ≤ 4 * H * ι0 / N := by
      have : 4 * ι0 ≤ 4 * H * ι0 := by nlinarith
      exact div_le_div_of_nonneg_right this hN.le
    have hr1 : phat / (4 * H) = 1 / (4 * H) * phat := by ring
    have hr2 : 4 * H * ι0 / N + 4 * H * ι0 / N = 8 * H * ι0 / N := by ring
    linarith
  -- (E2e)
  have he : |phat - p| ≤ (1 / (4 * H)) * p + 3 * H * ι0 / N := by
    have hgm := am_gm_sqrt (show 0 ≤ p / (4 * H) by positivity)
      (show 0 ≤ 2 * H * ι0 / N by positivity)
    have heq : 2 * Real.sqrt (p / (4 * H) * (2 * H * ι0 / N)) =
        Real.sqrt (2 * p * ι0 / N) := by
      rw [h2mul (by positivity)]
      congr 1
      calc 4 * (p / (4 * H) * (2 * H * ι0 / N))
          = (4 * H / (4 * H)) * (2 * p * ι0 / N) := by ring
        _ = 2 * p * ι0 / N := by rw [div_self (by positivity), one_mul]
    have h1 : ι0 / N ≤ H * ι0 / N := by
      have : ι0 ≤ H * ι0 := by nlinarith
      exact div_le_div_of_nonneg_right this hN.le
    have hr1 : p / (4 * H) = 1 / (4 * H) * p := by ring
    have hr2 : 2 * H * ι0 / N + H * ι0 / N = 3 * H * ι0 / N := by ring
    linarith
  exact ⟨ha, hb, hc, hd, he⟩

-- Event E3: Trajectory martingale concentration (Lemma 10)
def barBeta {H S A d : ℕ} (hA : 1 ≤ A) (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    (ι0 ι1 ζ : ℝ) (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → Fin S → ℝ)
    (w : Fin d → ℝ) (h : Fin (H - 1)) (s : Fin S) (a : Fin A) : ℝ :=
  if N s a < H then (H : ℝ)
  else min (H : ℝ) (2 * bTilde H ι0 ι1 ζ N Phat (planV hA r ι0 ι1 ζ N Phat w (h.1 + 1)) s a +
    13 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (N s a : ℝ))

def epX {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (k : Fin (paramK S A H d ε δ)) (pre : Pref S (k.1 * (H - 1))) (ep : Pref S (H - 1)) : ℝ :=
  let st := pfucbState hA hd x₁ r ε δ k.1 pre
  let wk := pfucbW hA hd x₁ r ε δ k.1 pre
  let πk := pfucbExplore hA hd x₁ r ε δ k pre
  ∑ h : Fin (H - 1), barBeta hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ)
    (paramZeta S A H d ε δ) st.1 (empKernel st.1 st.2) wk h
    (epState x₁ ep ⟨h.1, by omega⟩) (πk ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩))

def epY {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (k : Fin (paramK S A H d ε δ)) (pre : Pref S (k.1 * (H - 1))) (ep : Pref S (H - 1)) : ℝ :=
  let wk := pfucbW hA hd x₁ r ε δ k.1 pre
  let πk := pfucbExplore hA hd x₁ r ε δ k pre
  ∑ h : Fin (H - 1),
    varP (P (epState x₁ ep ⟨h.1, by omega⟩) (πk ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩)))
      (bellmanV P r (detToRand πk) wk (h.1 + 1))

def epZ {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (k : Fin (paramK S A H d ε δ)) (pre : Pref S (k.1 * (H - 1))) (ep : Pref S (H - 1)) : ℝ :=
  let st := pfucbState hA hd x₁ r ε δ k.1 pre
  let wk := pfucbW hA hd x₁ r ε δ k.1 pre
  let πk := pfucbExplore hA hd x₁ r ε δ k pre
  ∑ h : Fin (H - 1),
    dotP (P (epState x₁ ep ⟨h.1, by omega⟩) (πk ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩)))
      (planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ)
        (paramZeta S A H d ε δ) st.1 (empKernel st.1 st.2) wk (h.1 + 1))

def EventE3 {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (ω : Pref S (paramK S A H d ε δ * (H - 1))) : Prop :=
  (∑ k : Fin (paramK S A H d ε δ),
      epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
        (epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))) ≤
    2 * (∑ k : Fin (paramK S A H d ε δ),
        epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)) +
      2 * (H : ℝ) ^ 2 * paramIota2 δ) ∧
  (∑ k : Fin (paramK S A H d ε δ),
      epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
    2 * (∑ k : Fin (paramK S A H d ε δ),
        epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
          (epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
      (1 / 2) * (H : ℝ) ^ 3 * paramIota2 δ) ∧
  (∑ k : Fin (paramK S A H d ε δ),
      epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
    2 * (∑ k : Fin (paramK S A H d ε δ),
        epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
          (epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
      2 * (H : ℝ) ^ 2 * paramIota2 δ)

def GoodEvent {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S)
    (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (ω : Pref S (paramK S A H d ε δ * (H - 1))) : Prop :=
  EventE1 hA hd P x₁ r ε δ ω ∧ EventE2 hA hd P x₁ r ε δ ω ∧ EventE3 hA hd P x₁ r ε δ ω

-- Lemma 10: P(E3) ≥ 1 - δ / 2 and P(GoodEvent) ≥ 1 - δ
theorem prob_GoodEvent {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    probEvent (algStepKernel P x₁ (pfucbExplore hA hd x₁ r ε δ))
      (GoodEvent hA hd P x₁ r ε δ) ≥ 1 - δ := by
  let Kstep := algStepKernel P x₁ (pfucbExplore hA hd x₁ r ε δ)
  have hK := validStepKernel_algStepKernel hP x₁ (pfucbExplore hA hd x₁ r ε δ)
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hHm1 : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
  have hι0 := (paramIota0_pos hS hA hH hd hε0 hε1 hδ0 hδ1).le
  have hι1 := (paramIota1_pos hS hA hH hd hε0 hε1 hδ0 hδ1).le
  have hζ := (paramZeta_pos hS hA hH hd hε0 hε1 hδ0 hδ1).le
  have hMalg1 := paramMalg_ge_one hH hd hε0 hε1
  have hδ6 : 0 < δ / 6 := by positivity
  have hlog6 : Real.log (1 / (δ / 6)) = paramIota2 δ := by
    dsimp [paramIota2]; congr 1; field_simp [hδ0.ne']
  -- Uniform bounds on epX, epY, epZ
  have hX0 : ∀ k pre ep, 0 ≤ epX hA hd x₁ r ε δ k pre ep := fun k pre ep => by
    refine Finset.sum_nonneg fun h _ => ?_
    dsimp [barBeta]
    split_ifs
    · positivity
    · exact le_min hHr.le (by
        have hbt := bTilde_nonneg H hι0 hι1 hζ (pfucbState hA hd x₁ r ε δ k.1 pre).1
          (empKernel (pfucbState hA hd x₁ r ε δ k.1 pre).1 (pfucbState hA hd x₁ r ε δ k.1 pre).2)
          (planV hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
            (pfucbState hA hd x₁ r ε δ k.1 pre).1
            (empKernel (pfucbState hA hd x₁ r ε δ k.1 pre).1 (pfucbState hA hd x₁ r ε δ k.1 pre).2)
            (pfucbW hA hd x₁ r ε δ k.1 pre) (h.1 + 1))
          (epState x₁ ep ⟨h.1, by omega⟩)
          (pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩))
        have h2 : 0 ≤ 13 * (H : ℝ) ^ 2 * (S : ℝ) * paramIota0 S A H d ε δ /
            ((pfucbState hA hd x₁ r ε δ k.1 pre).1 (epState x₁ ep ⟨h.1, by omega⟩)
              (pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ (epState x₁ ep ⟨h.1, by omega⟩)) : ℝ) := by
          positivity
        linarith)
  have hXB : ∀ k pre ep, epX hA hd x₁ r ε δ k pre ep ≤ (H : ℝ) ^ 2 := fun k pre ep => by
    calc epX hA hd x₁ r ε δ k pre ep
        ≤ ∑ _h : Fin (H - 1), (H : ℝ) := Finset.sum_le_sum fun h _ => by
          dsimp [barBeta]; split_ifs
          · exact le_rfl
          · exact min_le_left _ _
      _ = ((H - 1 : ℕ) : ℝ) * (H : ℝ) := by simp
      _ ≤ (H : ℝ) ^ 2 := by nlinarith
  have hY0 : ∀ k pre ep, 0 ≤ epY hA hd P x₁ r ε δ k pre ep := fun k pre ep =>
    Finset.sum_nonneg fun h _ => varP_nonneg (hP _ _).1 _
  have hYB : ∀ k pre ep, epY hA hd P x₁ r ε δ k pre ep ≤ (H : ℝ) ^ 3 / 4 := fun k pre ep => by
    calc epY hA hd P x₁ r ε δ k pre ep
        ≤ ∑ _h : Fin (H - 1), (H : ℝ) ^ 2 / 4 := by
          refine Finset.sum_le_sum fun h _ => ?_
          have hwk : InSimplex (pfucbW hA hd x₁ r ε δ k.1 pre) :=
            inSimplex_gridPoint hMalg1 (selectMaxW_mem hA hd x₁ r ε δ _ _)
          apply varP_le_popoviciu (hP _ _).1 (hP _ _).2
          · intro s'
            have hb := bellmanV_bounds hA hP hr
              (validPolicy_detToRand (pfucbExplore hA hd x₁ r ε δ k pre)) hwk
              (H - (h.1 + 1)) (by omega) s'
            rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hb
            exact hb.1
          · intro s'
            have hb := bellmanV_bounds hA hP hr
              (validPolicy_detToRand (pfucbExplore hA hd x₁ r ε δ k pre)) hwk
              (H - (h.1 + 1)) (by omega) s'
            rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hb
            exact (hb.2.1.trans hb.2.2).trans (by exact_mod_cast (show H - (h.1 + 1) ≤ H by omega))
      _ = ((H - 1 : ℕ) : ℝ) * ((H : ℝ) ^ 2 / 4) := by simp
      _ ≤ (H : ℝ) ^ 3 / 4 := by nlinarith [sq_nonneg (H : ℝ)]
  have hZ0 : ∀ k pre ep, 0 ≤ epZ hA hd P x₁ r ε δ k pre ep := fun k pre ep => by
    refine Finset.sum_nonneg fun h _ => dotP_nonneg (hP _ _).1 fun s' => ?_
    have hwk : InSimplex (pfucbW hA hd x₁ r ε δ k.1 pre) :=
      inSimplex_gridPoint hMalg1 (selectMaxW_mem hA hd x₁ r ε δ _ _)
    have hb := planV_planU_bounds (by omega) hA hr hι0 hι1 hζ
      (pfucbState hA hd x₁ r ε δ k.1 pre).1
      (empKernel (pfucbState hA hd x₁ r ε δ k.1 pre).1 (pfucbState hA hd x₁ r ε δ k.1 pre).2)
      (empKernel_nonneg _ _) hwk (H - (h.1 + 1)) (by omega) (by omega) s'
    rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hb
    exact hb.2.2.1
  have hZB : ∀ k pre ep, epZ hA hd P x₁ r ε δ k pre ep ≤ (H : ℝ) ^ 2 := fun k pre ep => by
    calc epZ hA hd P x₁ r ε δ k pre ep
        ≤ ∑ _h : Fin (H - 1), (H : ℝ) := by
          refine Finset.sum_le_sum fun h _ => dotP_le_const (hP _ _).1 (hP _ _).2 fun s' => ?_
          have hwk : InSimplex (pfucbW hA hd x₁ r ε δ k.1 pre) :=
            inSimplex_gridPoint hMalg1 (selectMaxW_mem hA hd x₁ r ε δ _ _)
          have hb := planV_planU_bounds (by omega) hA hr hι0 hι1 hζ
            (pfucbState hA hd x₁ r ε δ k.1 pre).1
            (empKernel (pfucbState hA hd x₁ r ε δ k.1 pre).1 (pfucbState hA hd x₁ r ε δ k.1 pre).2)
            (empKernel_nonneg _ _) hwk (H - (h.1 + 1)) (by omega) (by omega) s'
          rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hb
          exact hb.2.2.2.trans (by exact_mod_cast (show H - (h.1 + 1) ≤ H by omega))
      _ = ((H - 1 : ℕ) : ℝ) * (H : ℝ) := by simp
      _ ≤ (H : ℝ) ^ 2 := by nlinarith
  have hE3a := forward_exp_supermartingale hH hP x₁ (pfucbExplore hA hd x₁ r ε δ)
    (epX hA hd x₁ r ε δ) (by positivity : (0 : ℝ) < (H : ℝ) ^ 2) hδ6 hX0 hXB
  have hE3b := reverse_exp_supermartingale hH hP x₁ (pfucbExplore hA hd x₁ r ε δ)
    (epY hA hd P x₁ r ε δ) (by positivity : (0 : ℝ) < (H : ℝ) ^ 3 / 4) hδ6 hY0 hYB
  have hE3c := reverse_exp_supermartingale hH hP x₁ (pfucbExplore hA hd x₁ r ε δ)
    (epZ hA hd P x₁ r ε δ) (by positivity : (0 : ℝ) < (H : ℝ) ^ 2) hδ6 hZ0 hZB
  rw [hlog6] at hE3a hE3b hE3c
  have h24 : 2 * ((H : ℝ) ^ 3 / 4) * paramIota2 δ = (1 / 2) * (H : ℝ) ^ 3 * paramIota2 δ := by ring
  rw [h24] at hE3b
  have hE1 := prob_EventE1 hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1
  have hE2 := prob_EventE2 hS hA hH hd hP x₁ (r := r) hε0 hε1 hδ0 hδ1
  -- Combine 5 failure probabilities via union bound: δ/4 + δ/4 + δ/6 + δ/6 + δ/6 = δ
  have hfail_le : ∀ E : Pref S (paramK S A H d ε δ * (H - 1)) → Prop,
      ∀ q : ℝ, probEvent Kstep E ≥ 1 - q → probEvent Kstep (fun ω => ¬ E ω) ≤ q := by
    intro E q h; have hc := probEvent_compl hK E; linarith
  have hnot_sub : ∀ ω, ¬ GoodEvent hA hd P x₁ r ε δ ω →
      (¬ EventE1 hA hd P x₁ r ε δ ω ∨ ¬ EventE2 hA hd P x₁ r ε δ ω) ∨
      ((¬ (∑ k : Fin (paramK S A H d ε δ),
            epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
              (epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))) ≤
          2 * (∑ k : Fin (paramK S A H d ε δ),
              epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)) +
            2 * (H : ℝ) ^ 2 * paramIota2 δ)) ∨
       (¬ (∑ k : Fin (paramK S A H d ε δ),
            epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
          2 * (∑ k : Fin (paramK S A H d ε δ),
              epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                (epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
            (1 / 2) * (H : ℝ) ^ 3 * paramIota2 δ)) ∨
       (¬ (∑ k : Fin (paramK S A H d ε δ),
            epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
          2 * (∑ k : Fin (paramK S A H d ε δ),
              epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                (epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
            2 * (H : ℝ) ^ 2 * paramIota2 δ))) := by
    intro ω hnot; dsimp [GoodEvent, EventE3] at hnot; tauto
  have hbad_le : probEvent Kstep (fun ω => ¬ GoodEvent hA hd P x₁ r ε δ ω) ≤ δ := by
    calc probEvent Kstep (fun ω => ¬ GoodEvent hA hd P x₁ r ε δ ω)
        ≤ probEvent Kstep (fun ω =>
            (¬ EventE1 hA hd P x₁ r ε δ ω ∨ ¬ EventE2 hA hd P x₁ r ε δ ω) ∨
            ((¬ (∑ k : Fin (paramK S A H d ε δ),
                  epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                    (epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))) ≤
                2 * (∑ k : Fin (paramK S A H d ε δ),
                    epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)) +
                  2 * (H : ℝ) ^ 2 * paramIota2 δ)) ∨
             (¬ (∑ k : Fin (paramK S A H d ε δ),
                  epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
                2 * (∑ k : Fin (paramK S A H d ε δ),
                    epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                      (epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
                  (1 / 2) * (H : ℝ) ^ 3 * paramIota2 δ)) ∨
             (¬ (∑ k : Fin (paramK S A H d ε δ),
                  epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
                2 * (∑ k : Fin (paramK S A H d ε δ),
                    epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                      (epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
                  2 * (H : ℝ) ^ 2 * paramIota2 δ)))) := probEvent_mono hK hnot_sub
      _ ≤ probEvent Kstep (fun ω => ¬ EventE1 hA hd P x₁ r ε δ ω ∨ ¬ EventE2 hA hd P x₁ r ε δ ω) +
          probEvent Kstep (fun ω =>
            (¬ (∑ k : Fin (paramK S A H d ε δ),
                  epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                    (epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))) ≤
                2 * (∑ k : Fin (paramK S A H d ε δ),
                    epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)) +
                  2 * (H : ℝ) ^ 2 * paramIota2 δ)) ∨
            ((¬ (∑ k : Fin (paramK S A H d ε δ),
                  epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
                2 * (∑ k : Fin (paramK S A H d ε δ),
                    epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                      (epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
                  (1 / 2) * (H : ℝ) ^ 3 * paramIota2 δ)) ∨
             (¬ (∑ k : Fin (paramK S A H d ε δ),
                  epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
                2 * (∑ k : Fin (paramK S A H d ε δ),
                    epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                      (epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
                  2 * (H : ℝ) ^ 2 * paramIota2 δ)))) := probEvent_or_le hK _ _
      _ ≤ (probEvent Kstep (fun ω => ¬ EventE1 hA hd P x₁ r ε δ ω) +
           probEvent Kstep (fun ω => ¬ EventE2 hA hd P x₁ r ε δ ω)) +
          (probEvent Kstep (fun ω =>
            ¬ (∑ k : Fin (paramK S A H d ε δ),
                  epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                    (epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))) ≤
                2 * (∑ k : Fin (paramK S A H d ε δ),
                    epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)) +
                  2 * (H : ℝ) ^ 2 * paramIota2 δ)) +
           (probEvent Kstep (fun ω =>
              ¬ (∑ k : Fin (paramK S A H d ε δ),
                  epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
                2 * (∑ k : Fin (paramK S A H d ε δ),
                    epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                      (epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
                  (1 / 2) * (H : ℝ) ^ 3 * paramIota2 δ)) +
            probEvent Kstep (fun ω =>
              ¬ (∑ k : Fin (paramK S A H d ε δ),
                  epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
                2 * (∑ k : Fin (paramK S A H d ε δ),
                    epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                      (epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
                  2 * (H : ℝ) ^ 2 * paramIota2 δ)))) := by
          have ha := probEvent_or_le hK (fun ω => ¬ EventE1 hA hd P x₁ r ε δ ω)
            (fun ω => ¬ EventE2 hA hd P x₁ r ε δ ω)
          have hb := probEvent_or_le hK
            (fun ω => ¬ (∑ k : Fin (paramK S A H d ε δ),
                epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                  (epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))) ≤
              2 * (∑ k : Fin (paramK S A H d ε δ),
                  epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)) +
                2 * (H : ℝ) ^ 2 * paramIota2 δ))
            (fun ω =>
              (¬ (∑ k : Fin (paramK S A H d ε δ),
                  epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
                2 * (∑ k : Fin (paramK S A H d ε δ),
                    epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                      (epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
                  (1 / 2) * (H : ℝ) ^ 3 * paramIota2 δ)) ∨
               (¬ (∑ k : Fin (paramK S A H d ε δ),
                  epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
                2 * (∑ k : Fin (paramK S A H d ε δ),
                    epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                      (epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
                  2 * (H : ℝ) ^ 2 * paramIota2 δ)))
          have hc' := probEvent_or_le hK
            (fun ω => ¬ (∑ k : Fin (paramK S A H d ε δ),
                epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
              2 * (∑ k : Fin (paramK S A H d ε δ),
                  epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                    (epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
                (1 / 2) * (H : ℝ) ^ 3 * paramIota2 δ))
            (fun ω => ¬ (∑ k : Fin (paramK S A H d ε δ),
                epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k) ≤
              2 * (∑ k : Fin (paramK S A H d ε δ),
                  epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
                    (epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))) +
                2 * (H : ℝ) ^ 2 * paramIota2 δ))
          linarith [ha, hb, hc']
      _ ≤ (δ / 4 + δ / 4) + (δ / 6 + (δ / 6 + δ / 6)) := by
          linarith [hfail_le _ (δ / 4) hE1, hfail_le _ (δ / 4) hE2,
            hfail_le _ (δ / 6) hE3a, hfail_le _ (δ / 6) hE3b, hfail_le _ (δ / 6) hE3c]
      _ = δ := by ring
  have hc := probEvent_compl hK (GoodEvent hA hd P x₁ r ε δ)
  linarith [hbad_le, hc]

-- ============================================================================
-- Section 10: Optimism, Uncertainty Domination, and Unrolling (Lemmas 11-13)
-- ============================================================================

-- Lemma 11: Empirical-Variance Upper Bound on Transition Error
lemma empirical_var_transition_bound {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ω : Pref S (paramK S A H d ε δ * (H - 1))}
    (hE1 : EventE1 hA hd P x₁ r ε δ ω) (hE2 : EventE2 hA hd P x₁ r ε δ ω)
    (k : Fin (paramK S A H d ε δ)) (h : Fin (H - 1))
    (s : Fin S) (a : Fin A) {w : Fin d → ℝ} (hw : InSimplex w)
    (hN : 1 ≤ (pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))).1 s a)
    (hIH : ∀ s' : Fin S,
      let st := pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))
      let Phat := empKernel st.1 st.2
      0 ≤ planV hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
          st.1 Phat w (h.1 + 1) s' - bellmanVStar hA P r w (h.1 + 1) s' ∧
      planV hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
          st.1 Phat w (h.1 + 1) s' - bellmanVStar hA P r w (h.1 + 1) s' ≤
        planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
          st.1 Phat w (h.1 + 1) s') :
    let st := pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))
    let Phat := empKernel st.1 st.2
    |dotP (Phat s a) (bellmanVStar hA P r w (h.1 + 1)) -
      dotP (P s a) (bellmanVStar hA P r w (h.1 + 1))| ≤
    bFull H (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
      st.1 Phat
      (planV hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
        st.1 Phat w (h.1 + 1))
      (planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
        st.1 Phat w (h.1 + 1)) s a := by
  let st := pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))
  let Phat := empKernel st.1 st.2
  let ι0 := paramIota0 S A H d ε δ
  let ι1 := paramIota1 S A H d ε δ
  let ζ := paramZeta S A H d ε δ
  let Vstar := bellmanVStar hA P r w (h.1 + 1)
  let Vbar := planV hA r ι0 ι1 ζ st.1 Phat w (h.1 + 1)
  let U := planU hA r ι0 ι1 ζ st.1 Phat w (h.1 + 1)
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hHpos : (0 : ℝ) < H := by linarith
  have hNpos : (0 : ℝ) < (st.1 s a : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hι0 : 0 < ι0 := paramIota0_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hι1 : 0 < ι1 := paramIota1_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hζ : 0 < ζ := paramZeta_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hPhat0 : ∀ s', 0 ≤ Phat s a s' := empKernel_nonneg st.1 st.2 s a
  have hPhat1 : ∑ s' : Fin S, Phat s a s' = 1 :=
    sum_empKernel_eq_one hA hd x₁ r ε δ k.1 _ s a hN
  have hVU_b : ∀ s', 0 ≤ Vbar s' ∧ Vbar s' ≤ (H : ℝ) ∧ 0 ≤ U s' ∧ U s' ≤ (H : ℝ) := fun s' => by
    have hb := planV_planU_bounds (by omega) hA hr hι0.le hι1.le hζ.le st.1 Phat
      (empKernel_nonneg st.1 st.2) hw (H - (h.1 + 1)) (by omega) (by omega) s'
    rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hb
    have hrem : ((H - (h.1 + 1) : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show H - (h.1 + 1) ≤ H by omega)
    exact ⟨hb.1, hb.2.1.trans hrem, hb.2.2.1, hb.2.2.2.trans hrem⟩
  -- E2a coordinatewise
  have hE2a : ∀ s' : Fin S, P s a s' ≤ 2 * Phat s a s' + 4 * ι0 / (st.1 s a : ℝ) := fun s' =>
    (E2_algebraic ((hP s a).1 s') (hPhat0 s') hι0.le hNpos hHr (hE2 s a s' k hN)).1
  -- Step 1: √Var_P(V*) ≤ √Var_P(V̄) + √(P·U²)
  have h1 : Real.sqrt (varP (P s a) Vstar) ≤
      Real.sqrt (varP (P s a) Vbar) + Real.sqrt (dotP (P s a) (fun s' => (U s') ^ 2)) := by
    have hm := sqrt_varP_sub_le (hP s a).1 Vstar Vbar
    have hdiff : varP (P s a) (fun s' => Vstar s' - Vbar s') ≤ dotP (P s a) (fun s' => (U s') ^ 2) := by
      calc varP (P s a) (fun s' => Vstar s' - Vbar s')
          ≤ dotP (P s a) (fun s' => (Vstar s' - Vbar s') ^ 2) := varP_le_dot_sq (hP s a).2 _
        _ ≤ dotP (P s a) (fun s' => (U s') ^ 2) := by
            refine dotP_le_dotP (hP s a).1 fun s' => ?_
            have hih := hIH s'
            have hnn : 0 ≤ Vbar s' - Vstar s' := hih.1
            have hle : Vbar s' - Vstar s' ≤ U s' := hih.2
            have heq : (Vstar s' - Vbar s') ^ 2 = (Vbar s' - Vstar s') ^ 2 := by ring
            rw [heq]; exact pow_le_pow_left₀ hnn hle 2
    linarith [Real.sqrt_le_sqrt hdiff]
  -- Step 2: Var_P(V̄) ≤ 2 Var_{P̂}(V̄) + 4 H² S ι0 / N
  have h2 : Real.sqrt (varP (P s a) Vbar) ≤
      Real.sqrt (2 * varP (Phat s a) Vbar) + 2 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 / (st.1 s a : ℝ)) := by
    set μhat := dotP (Phat s a) Vbar
    have hμ0 : 0 ≤ μhat := dotP_nonneg hPhat0 (fun s' => (hVU_b s').1)
    have hμH : μhat ≤ (H : ℝ) := dotP_le_const hPhat0 hPhat1 (fun s' => (hVU_b s').2.1)
    have hvar_le : varP (P s a) Vbar ≤
        2 * varP (Phat s a) Vbar + 4 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by
      calc varP (P s a) Vbar
          ≤ ∑ s' : Fin S, P s a s' * (Vbar s' - μhat) ^ 2 := varP_le_shift (hP s a).2 Vbar μhat
        _ ≤ ∑ s' : Fin S, (2 * Phat s a s' + 4 * ι0 / (st.1 s a : ℝ)) * (Vbar s' - μhat) ^ 2 :=
            Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_right (hE2a s') (sq_nonneg _)
        _ ≤ ∑ s' : Fin S, (2 * (Phat s a s' * (Vbar s' - μhat) ^ 2) +
              4 * ι0 / (st.1 s a : ℝ) * (H : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun s' _ => ?_
            have hsq_le : (Vbar s' - μhat) ^ 2 ≤ (H : ℝ) ^ 2 := by
              have hb := hVU_b s'; nlinarith
            have := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ 4 * ι0 / (st.1 s a : ℝ) by positivity)
            linarith
        _ = 2 * varP (Phat s a) Vbar + 4 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [varP]; ring
    calc Real.sqrt (varP (P s a) Vbar)
        ≤ Real.sqrt (2 * varP (Phat s a) Vbar + 4 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ)) :=
          Real.sqrt_le_sqrt hvar_le
      _ ≤ Real.sqrt (2 * varP (Phat s a) Vbar) +
          Real.sqrt (4 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ)) :=
          sqrt_add_le (mul_nonneg (by norm_num) (varP_nonneg hPhat0 Vbar)) (by positivity)
      _ = Real.sqrt (2 * varP (Phat s a) Vbar) +
          2 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 / (st.1 s a : ℝ)) := by
          congr 1
          rw [show 4 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) =
              (2 * (H : ℝ)) ^ 2 * ((S : ℝ) * ι0 / (st.1 s a : ℝ)) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- Step 3: P·U² ≤ 2 H (P̂·U) + 4 H² S ι0 / N
  have h3 : Real.sqrt (dotP (P s a) (fun s' => (U s') ^ 2)) ≤
      Real.sqrt (2 * (H : ℝ) * dotP (Phat s a) U) + 2 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 / (st.1 s a : ℝ)) := by
    have hU2_le : dotP (P s a) (fun s' => (U s') ^ 2) ≤
        2 * (H : ℝ) * dotP (Phat s a) U + 4 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by
      calc ∑ s' : Fin S, P s a s' * (U s') ^ 2
          ≤ ∑ s' : Fin S, (2 * Phat s a s' + 4 * ι0 / (st.1 s a : ℝ)) * (U s') ^ 2 :=
            Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_right (hE2a s') (sq_nonneg _)
        _ ≤ ∑ s' : Fin S, (2 * (H : ℝ) * (Phat s a s' * U s') +
              4 * ι0 / (st.1 s a : ℝ) * (H : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun s' _ => ?_
            have hb := hVU_b s'
            have h1 : (U s') ^ 2 ≤ (H : ℝ) * U s' := by nlinarith
            have h2 : (U s') ^ 2 ≤ (H : ℝ) ^ 2 := by nlinarith
            have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hPhat0 s'))
            have hm2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * ι0 / (st.1 s a : ℝ) by positivity)
            linarith
        _ = 2 * (H : ℝ) * dotP (Phat s a) U + 4 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [dotP]; ring
    have hdotU_nn : 0 ≤ dotP (Phat s a) U := dotP_nonneg hPhat0 (fun s' => (hVU_b s').2.2.1)
    calc Real.sqrt (dotP (P s a) (fun s' => (U s') ^ 2))
        ≤ Real.sqrt (2 * (H : ℝ) * dotP (Phat s a) U + 4 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ)) :=
          Real.sqrt_le_sqrt hU2_le
      _ ≤ Real.sqrt (2 * (H : ℝ) * dotP (Phat s a) U) +
          Real.sqrt (4 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ)) :=
          sqrt_add_le (mul_nonneg (by positivity) hdotU_nn) (by positivity)
      _ = Real.sqrt (2 * (H : ℝ) * dotP (Phat s a) U) +
          2 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 / (st.1 s a : ℝ)) := by
          congr 1
          rw [show 4 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) =
              (2 * (H : ℝ)) ^ 2 * ((S : ℝ) * ι0 / (st.1 s a : ℝ)) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- Step 4: Multiply by √(2 ι1 / N), apply AM-GM, and plug into (E1*)
  have hcomb : Real.sqrt (varP (P s a) Vstar) ≤
      Real.sqrt (2 * varP (Phat s a) Vbar) + Real.sqrt (2 * (H : ℝ) * dotP (Phat s a) U) +
        4 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 / (st.1 s a : ℝ)) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.sqrt_nonneg (2 * ι1 / (st.1 s a : ℝ)))
  have hlhs : Real.sqrt (varP (P s a) Vstar) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) =
      Real.sqrt (2 * varP (P s a) Vstar * ι1 / (st.1 s a : ℝ)) := by
    rw [← Real.sqrt_mul (varP_nonneg (hP s a).1 _)]; congr 1; ring
  have ht1 : Real.sqrt (2 * varP (Phat s a) Vbar) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) =
      Real.sqrt (4 * varP (Phat s a) Vbar * ι1 / (st.1 s a : ℝ)) := by
    rw [← Real.sqrt_mul (mul_nonneg (by norm_num) (varP_nonneg hPhat0 _))]; congr 1; ring
  have hdotU_nn : 0 ≤ dotP (Phat s a) U := dotP_nonneg hPhat0 (fun s' => (hVU_b s').2.2.1)
  have ht2 : Real.sqrt (2 * (H : ℝ) * dotP (Phat s a) U) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) ≤
      (1 / (8 * (H : ℝ))) * dotP (Phat s a) U + 8 * (H : ℝ) ^ 2 * ι1 / (st.1 s a : ℝ) := by
    have hgm := am_gm_sqrt (show 0 ≤ (1 / (8 * (H : ℝ))) * dotP (Phat s a) U by positivity)
      (show 0 ≤ 8 * (H : ℝ) ^ 2 * ι1 / (st.1 s a : ℝ) by positivity)
    have heq : Real.sqrt (2 * (H : ℝ) * dotP (Phat s a) U) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) =
        2 * Real.sqrt ((1 / (8 * (H : ℝ))) * dotP (Phat s a) U *
          (8 * (H : ℝ) ^ 2 * ι1 / (st.1 s a : ℝ))) := by
      have h2mul : ∀ {x : ℝ}, 0 ≤ x → 2 * Real.sqrt x = Real.sqrt (4 * x) := fun {x} _ => by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
      rw [← Real.sqrt_mul (mul_nonneg (by positivity) hdotU_nn), h2mul (by positivity)]
      congr 1
      calc 2 * (H : ℝ) * dotP (Phat s a) U * (2 * ι1 / (st.1 s a : ℝ))
          = (8 * (H : ℝ) / (8 * (H : ℝ))) * (4 * (H : ℝ) * dotP (Phat s a) U * ι1 / (st.1 s a : ℝ)) := by
            rw [div_self (by positivity), one_mul]; ring
        _ = 4 * (1 / (8 * (H : ℝ)) * dotP (Phat s a) U * (8 * (H : ℝ) ^ 2 * ι1 / (st.1 s a : ℝ))) := by
            ring
    linarith
  have ht3 : 4 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 / (st.1 s a : ℝ)) *
      Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) ≤
      6 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) / (st.1 s a : ℝ) := by
    have heq : Real.sqrt ((S : ℝ) * ι0 / (st.1 s a : ℝ)) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) =
        Real.sqrt 2 * Real.sqrt ((S : ℝ) * ι0 * ι1) / (st.1 s a : ℝ) := by
      rw [← Real.sqrt_mul (by positivity),
        show (S : ℝ) * ι0 / (st.1 s a : ℝ) * (2 * ι1 / (st.1 s a : ℝ)) =
          (2 * ((S : ℝ) * ι0 * ι1)) / (st.1 s a : ℝ) ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq hNpos.le, Real.sqrt_mul (by norm_num)]
    have h42 : 4 * Real.sqrt 2 ≤ 6 := by
      have h6eq : (6 : ℝ) = Real.sqrt 36 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h6eq]
      calc 4 * Real.sqrt 2 = Real.sqrt (4 ^ 2 * 2) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 ^ 2), Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt 36 := Real.sqrt_le_sqrt (by norm_num)
    rw [mul_assoc, heq]
    have hfac : 0 ≤ (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) / (st.1 s a : ℝ) := by positivity
    have hrew3 : 4 * (H : ℝ) * (Real.sqrt 2 * Real.sqrt ((S : ℝ) * ι0 * ι1) / (st.1 s a : ℝ)) =
        (4 * Real.sqrt 2) * ((H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) / (st.1 s a : ℝ)) := by ring
    have hrew4 : 6 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) / (st.1 s a : ℝ) =
        6 * ((H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) / (st.1 s a : ℝ)) := by ring
    rw [hrew3, hrew4]
    exact mul_le_mul_of_nonneg_right h42 hfac
  have hH_le_H2 : (H : ℝ) * ι1 / (st.1 s a : ℝ) ≤ (H : ℝ) ^ 2 * ι1 / (st.1 s a : ℝ) := by
    apply div_le_div_of_nonneg_right _ hNpos.le
    have hHsq : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith [hHr]
    exact mul_le_mul_of_nonneg_right hHsq hι1.le
  have hE1star : |dotP (Phat s a) Vstar - dotP (P s a) Vstar| ≤
      Real.sqrt (2 * varP (P s a) Vstar * ι1 / (st.1 s a : ℝ)) +
        (H : ℝ) * ι1 / (st.1 s a : ℝ) + (2 + Real.sqrt (2 * ι1)) * ζ :=
    EventE1_continuous hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1 hE1 s a k h hw hN
  have hmul' : Real.sqrt (2 * varP (P s a) Vstar * ι1 / (st.1 s a : ℝ)) ≤
      Real.sqrt (4 * varP (Phat s a) Vbar * ι1 / (st.1 s a : ℝ)) +
      (1 / (8 * (H : ℝ))) * dotP (Phat s a) U + 8 * (H : ℝ) ^ 2 * ι1 / (st.1 s a : ℝ) +
      6 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) / (st.1 s a : ℝ) := by
    have hdist : (Real.sqrt (2 * varP (Phat s a) Vbar) +
        Real.sqrt (2 * (H : ℝ) * dotP (Phat s a) U) +
        4 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 / (st.1 s a : ℝ))) *
        Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) =
        Real.sqrt (2 * varP (Phat s a) Vbar) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) +
        Real.sqrt (2 * (H : ℝ) * dotP (Phat s a) U) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) +
        4 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 / (st.1 s a : ℝ)) * Real.sqrt (2 * ι1 / (st.1 s a : ℝ)) := by
      ring
    linarith [hmul, hdist, hlhs, ht1, ht2, ht3]
  have hrew : (9 * (H : ℝ) ^ 2 * ι1 + 6 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1)) / (st.1 s a : ℝ) =
      8 * (H : ℝ) ^ 2 * ι1 / (st.1 s a : ℝ) + (H : ℝ) ^ 2 * ι1 / (st.1 s a : ℝ) +
        6 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) / (st.1 s a : ℝ) := by ring
  change |dotP (Phat s a) Vstar - dotP (P s a) Vstar| ≤
    Real.sqrt (4 * varP (Phat s a) Vbar * ι1 / (st.1 s a : ℝ)) +
      (9 * (H : ℝ) ^ 2 * ι1 + 6 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1)) / (st.1 s a : ℝ) +
      (2 + Real.sqrt (2 * ι1)) * ζ + (1 / (8 * (H : ℝ))) * dotP (Phat s a) U
  linarith [hE1star, hmul', hH_le_H2, hrew]

-- Lemma 12: Simultaneous Optimism and Uncertainty Domination
theorem optimism_and_domination {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ω : Pref S (paramK S A H d ε δ * (H - 1))}
    (hE1 : EventE1 hA hd P x₁ r ε δ ω) (hE2 : EventE2 hA hd P x₁ r ε δ ω)
    (k : Fin (paramK S A H d ε δ)) {w : Fin d → ℝ} (hw : InSimplex w) :
    let st := pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))
    let Phat := empKernel st.1 st.2
    let ι0 := paramIota0 S A H d ε δ
    let ι1 := paramIota1 S A H d ε δ
    let ζ := paramZeta S A H d ε δ
    let πw := planPi hA r ι0 ι1 ζ st.1 Phat w
    ∀ rem, 1 ≤ rem → rem ≤ H → ∀ s : Fin S,
      bellmanVStar hA P r w (H - rem) s ≤ planV hA r ι0 ι1 ζ st.1 Phat w (H - rem) s ∧
      planV hA r ι0 ι1 ζ st.1 Phat w (H - rem) s - bellmanV P r (detToRand πw) w (H - rem) s ≤
        planU hA r ι0 ι1 ζ st.1 Phat w (H - rem) s := by
  intro st Phat ι0 ι1 ζ πw rem
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hHpos : (0 : ℝ) < H := by linarith
  have hι0 := paramIota0_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hι1 := paramIota1_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hζ := paramZeta_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  induction rem with
  | zero => intro h; omega
  | succ rem ih =>
    intro _ hremH s
    rcases rem with _ | rem
    · -- Base case: h = H - 1
      obtain ⟨hV, hU, hpi⟩ := planV_last (by omega) hA r ι0 ι1 ζ st.1 Phat w s
      have hVstar : bellmanVStar hA P r w (H - 1) s =
          scalarReward r ⟨H - 1, by omega⟩ s (optDetPolicy hA P r w ⟨H - 1, by omega⟩ s) w := by
        have hstep := bellmanVStar_eq_step hA P r w ⟨H - 1, by omega⟩ s
        dsimp at hstep
        rw [hstep]
        dsimp [bellmanQStar]
        have hz : dotP (P s (optDetPolicy hA P r w ⟨H - 1, by omega⟩ s))
            (bellmanVStar hA P r w (H - 1 + 1)) = 0 := by
          dsimp [dotP]; refine Finset.sum_eq_zero fun s' _ => ?_
          rw [bellmanVStar_eq_zero hA P r w (by omega : H ≤ H - 1 + 1) s', mul_zero]
        rw [hz, add_zero]
      have hVpi : bellmanV P r (detToRand πw) w (H - 1) s =
          scalarReward r ⟨H - 1, by omega⟩ s (πw ⟨H - 1, by omega⟩ s) w := by
        have hstep := bellmanV_det_eq P r πw w ⟨H - 1, by omega⟩ s
        dsimp at hstep
        rw [hstep]
        have hz : dotP (P s (πw ⟨H - 1, by omega⟩ s))
            (bellmanV P r (detToRand πw) w (H - 1 + 1)) = 0 := by
          dsimp [dotP]; refine Finset.sum_eq_zero fun s' _ => ?_
          rw [bellmanV_eq_zero P r (detToRand πw) w (by omega : H ≤ H - 1 + 1) s', mul_zero]
        rw [hz, add_zero]
      rw [hV, hU, hVstar, hVpi]
      have hmax : scalarReward r ⟨H - 1, by omega⟩ s (optDetPolicy hA P r w ⟨H - 1, by omega⟩ s) w ≤
          scalarReward r ⟨H - 1, by omega⟩ s (πw ⟨H - 1, by omega⟩ s) w := by
        change _ ≤ scalarReward r ⟨H - 1, by omega⟩ s (planPi hA r ι0 ι1 ζ st.1 Phat w ⟨H - 1, by omega⟩ s) w
        rw [hpi]
        exact le_argmaxFin hA (fun a => scalarReward r ⟨H - 1, by omega⟩ s a w) _
      exact ⟨hmax, by linarith⟩
    · -- Inductive step: h = H - (rem + 2) < H - 1
      have hih := ih (by omega) (by omega)
      let hf : Fin (H - 1) := ⟨H - (rem + 2), by omega⟩
      have hsucc : hf.1 + 1 = H - (rem + 1) := by dsimp [hf]; omega
      have hrem_eq : H - hf.1 = rem + 2 := by dsimp [hf]; omega
      have hIH_next : ∀ s' : Fin S,
          0 ≤ planV hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1) s' - bellmanVStar hA P r w (hf.1 + 1) s' ∧
          planV hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1) s' - bellmanVStar hA P r w (hf.1 + 1) s' ≤
            planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1) s' := by
        intro s'
        rw [hsucc]
        have h1 := hih s'
        have h2 := (bellmanV_bounds hA hP hr (validPolicy_detToRand πw) hw (rem + 1) (by omega) s').2.1
        exact ⟨by linarith, by linarith⟩
      obtain ⟨hpi_eq, hV_eq, hU_eq⟩ := planStep_lt hA r ι0 ι1 ζ st.1 Phat w hf s
      change bellmanVStar hA P r w hf.1 s ≤ planV hA r ι0 ι1 ζ st.1 Phat w hf.1 s ∧
        planV hA r ι0 ι1 ζ st.1 Phat w hf.1 s - bellmanV P r (detToRand πw) w hf.1 s ≤
          planU hA r ι0 ι1 ζ st.1 Phat w hf.1 s
      constructor
      · -- Part (i): V* ≤ Vbar
        have hstep_v : bellmanVStar hA P r w hf.1 s =
            bellmanQStar hA P r w ⟨hf.1, by omega⟩ s (optDetPolicy hA P r w ⟨hf.1, by omega⟩ s) :=
          bellmanVStar_eq_step hA P r w ⟨hf.1, by omega⟩ s
        rw [hstep_v]
        set astar := optDetPolicy hA P r w ⟨hf.1, by omega⟩ s
        have hQ_ge : bellmanQStar hA P r w ⟨hf.1, by omega⟩ s astar ≤
            planQ hA r ι0 ι1 ζ st.1 Phat w ⟨hf.1, by omega⟩ s astar := by
          dsimp [planQ]
          rw [if_neg (by dsimp [hf]; omega)]
          have hQstar_le : bellmanQStar hA P r w ⟨hf.1, by omega⟩ s astar ≤ ((H - hf.1 : ℕ) : ℝ) := by
            have hb := (bellmanV_bounds hA hP hr (validPolicy_detToRand πw) hw (rem + 2) hremH s).2.2
            rw [show H - (rem + 2) = hf.1 from rfl, hstep_v] at hb
            rw [hrem_eq]; exact hb
          by_cases hN0 : st.1 s astar = 0
          · rw [if_pos hN0]; exact hQstar_le
          · rw [if_neg hN0]
            refine le_min hQstar_le ?_
            have hN1 : 1 ≤ st.1 s astar := Nat.pos_of_ne_zero hN0
            have h11 := empirical_var_transition_bound hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1
              hE1 hE2 k hf s astar hw hN1 hIH_next
            have hdot_nn : 0 ≤ dotP (Phat s astar) (fun s' =>
                planV hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1) s' - bellmanVStar hA P r w (hf.1 + 1) s') :=
              dotP_nonneg (empKernel_nonneg st.1 st.2 s astar) (fun s' => (hIH_next s').1)
            rw [dotP_sub] at hdot_nn
            have habs := (abs_le.mp h11).1
            dsimp [bellmanQStar]
            linarith
        rw [hV_eq]
        exact hQ_ge.trans (by rw [hpi_eq]; exact le_argmaxFin hA _ astar)
      · -- Part (ii): Vbar - V^{πw} ≤ U
        set a := planPi hA r ι0 ι1 ζ st.1 Phat w ⟨hf.1, by omega⟩ s
        have hdiff_le_rem : planV hA r ι0 ι1 ζ st.1 Phat w hf.1 s -
            bellmanV P r (detToRand πw) w hf.1 s ≤ ((H - hf.1 : ℕ) : ℝ) := by
          have hVb := (planV_planU_bounds (by omega) hA hr hι0.le hι1.le hζ.le st.1 Phat
            (empKernel_nonneg st.1 st.2) hw (rem + 2) (by omega) hremH s).2.1
          have hVpi0 := (bellmanV_bounds hA hP hr (validPolicy_detToRand πw) hw (rem + 2) hremH s).1
          rw [hrem_eq]; linarith
        rw [hU_eq]
        change planV hA r ι0 ι1 ζ st.1 Phat w hf.1 s - bellmanV P r (detToRand πw) w hf.1 s ≤
          if st.1 s a = 0 then ((H - hf.1 : ℕ) : ℝ)
          else min ((H - hf.1 : ℕ) : ℝ)
            (2 * bTilde H ι0 ι1 ζ st.1 Phat (planV hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1)) s a +
             8 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) +
             (1 + 1 / (2 * (H : ℝ))) * dotP (Phat s a) (planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1)))
        by_cases hN0 : st.1 s a = 0
        · rw [if_pos hN0]; exact hdiff_le_rem
        · rw [if_neg hN0]
          refine le_min hdiff_le_rem ?_
          have hN1 : 1 ≤ st.1 s a := Nat.pos_of_ne_zero hN0
          have hNpos : (0 : ℝ) < (st.1 s a : ℝ) := by exact_mod_cast (show 0 < st.1 s a by omega)
          have hV_le : planV hA r ι0 ι1 ζ st.1 Phat w hf.1 s ≤
              scalarReward r ⟨hf.1, by omega⟩ s a w +
              dotP (Phat s a) (planV hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1)) +
              bFull H ι0 ι1 ζ st.1 Phat (planV hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1))
                (planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1)) s a := by
            rw [hV_eq]; dsimp [planQ]; rw [if_neg (by dsimp [hf]; omega), if_neg hN0]
            exact min_le_right _ _
          have hVpi_eq : bellmanV P r (detToRand πw) w hf.1 s =
              scalarReward r ⟨hf.1, by omega⟩ s a w +
              dotP (P s a) (bellmanV P r (detToRand πw) w (hf.1 + 1)) := by
            have hstep := bellmanV_det_eq P r πw w ⟨hf.1, by omega⟩ s
            dsimp at hstep
            rw [hstep]
          -- V*-centered decomposition
          have h11 := empirical_var_transition_bound hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1
            hE1 hE2 k hf s a hw hN1 hIH_next
          have ht1 : dotP (Phat s a) (fun s' =>
              planV hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1) s' -
                bellmanV P r (detToRand πw) w (hf.1 + 1) s') ≤
              dotP (Phat s a) (planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1)) := by
            refine dotP_le_dotP (empKernel_nonneg st.1 st.2 s a) fun s' => ?_
            rw [hsucc]; exact (hih s').2
          have ht2 : dotP (Phat s a) (bellmanVStar hA P r w (hf.1 + 1)) -
              dotP (P s a) (bellmanVStar hA P r w (hf.1 + 1)) ≤
              bFull H ι0 ι1 ζ st.1 Phat (planV hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1))
                (planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1)) s a :=
            (abs_le.mp h11).2
          -- Entrywise (E2d) bound on |(Phat - P) · (V* - V^{πw})|
          let g : Fin S → ℝ := fun s' =>
            bellmanVStar hA P r w (hf.1 + 1) s' - bellmanV P r (detToRand πw) w (hf.1 + 1) s'
          have hg_b : ∀ s', 0 ≤ g s' ∧ g s' ≤ planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1) s' ∧
              g s' ≤ (H : ℝ) := fun s' => by
            dsimp [g]; rw [hsucc]
            have h1 := hih s'
            have h2 := (bellmanV_bounds hA hP hr (validPolicy_detToRand πw) hw (rem + 1) (by omega) s')
            have hUb := (planV_planU_bounds (by omega) hA hr hι0.le hι1.le hζ.le st.1 Phat
              (empKernel_nonneg st.1 st.2) hw (rem + 1) (by omega) (by omega) s').2.2.2
            have hrem1 : ((rem + 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show rem + 1 ≤ H by omega)
            exact ⟨by linarith [h2.2.1], by linarith [h1.1, h1.2], by linarith [h1.1, h1.2, hUb, hrem1]⟩
          have ht3 : |dotP (Phat s a) g - dotP (P s a) g| ≤
              (1 / (4 * (H : ℝ))) * dotP (Phat s a) (planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1)) +
              8 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by
            have hsub : dotP (Phat s a) g - dotP (P s a) g =
                ∑ s' : Fin S, (Phat s a s' - P s a s') * g s' := by
              simp [dotP, ← Finset.sum_sub_distrib, sub_mul]
            rw [hsub]
            calc |∑ s' : Fin S, (Phat s a s' - P s a s') * g s'|
                ≤ ∑ s' : Fin S, |(Phat s a s' - P s a s') * g s'| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ s' : Fin S, ((1 / (4 * (H : ℝ))) * Phat s a s' *
                    planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1) s' +
                    8 * (H : ℝ) * ι0 / (st.1 s a : ℝ) * (H : ℝ)) := by
                  refine Finset.sum_le_sum fun s' _ => ?_
                  rw [abs_mul, abs_of_nonneg (hg_b s').1]
                  have hE2d := (E2_algebraic ((hP s a).1 s') (empKernel_nonneg st.1 st.2 s a s')
                    hι0.le hNpos hHr (hE2 s a s' k hN1)).2.2.2.1
                  have hm1 := mul_le_mul_of_nonneg_right hE2d (hg_b s').1
                  have hm2 := mul_le_mul_of_nonneg_left (hg_b s').2.1
                    (show 0 ≤ (1 / (4 * (H : ℝ))) * Phat s a s' by
                      have := empKernel_nonneg st.1 st.2 s a s'; positivity)
                  have hm3 := mul_le_mul_of_nonneg_left (hg_b s').2.2
                    (show 0 ≤ 8 * (H : ℝ) * ι0 / (st.1 s a : ℝ) by positivity)
                  linarith
              _ = (1 / (4 * (H : ℝ))) * dotP (Phat s a) (planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1)) +
                  8 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by
                  rw [Finset.sum_add_distrib]
                  have hs1 : ∑ s' : Fin S, (1 / (4 * (H : ℝ))) * Phat s a s' *
                      planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1) s' =
                      (1 / (4 * (H : ℝ))) * dotP (Phat s a) (planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1)) := by
                    dsimp [dotP]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ => by ring
                  rw [hs1]; simp; ring
          have hid : dotP (Phat s a) (planV hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1)) -
              dotP (P s a) (bellmanV P r (detToRand πw) w (hf.1 + 1)) =
              dotP (Phat s a) (fun s' => planV hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1) s' -
                bellmanV P r (detToRand πw) w (hf.1 + 1) s') +
              (dotP (Phat s a) (bellmanVStar hA P r w (hf.1 + 1)) -
                dotP (P s a) (bellmanVStar hA P r w (hf.1 + 1))) -
              (dotP (Phat s a) g - dotP (P s a) g) := by
            dsimp [g]; rw [dotP_sub, dotP_sub, dotP_sub]; ring
          have ht3' := (abs_le.mp ht3).1
          dsimp [bFull] at hV_le ht2
          have hcoeff : 1 + 2 * (1 / (8 * (H : ℝ))) + 1 / (4 * (H : ℝ)) =
              1 + 1 / (2 * (H : ℝ)) := by field_simp [hHpos.ne']; ring
          have hcomb : dotP (Phat s a) (planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1)) +
              2 * ((1 / (8 * (H : ℝ))) * dotP (Phat s a) (planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1))) +
              (1 / (4 * (H : ℝ))) * dotP (Phat s a) (planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1)) =
              (1 + 1 / (2 * (H : ℝ))) * dotP (Phat s a) (planU hA r ι0 ι1 ζ st.1 Phat w (hf.1 + 1)) := by
            rw [← hcoeff]; ring
          linarith

lemma occ_congr {H S A : ℕ} (P : Fin S → Fin A → Fin S → ℝ) (x₁ : Fin S) (π : DetPolicy H S A)
    {a b : ℕ} (hab : a = b) (ha : a < H) (hb : b < H) (s : Fin S) :
    occ P x₁ π a ha s = occ P x₁ π b hb s := by subst hab; rfl

-- Lemma 13: True-Kernel Unrolling of U^k on E2
theorem true_kernel_unrolling {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ω : Pref S (paramK S A H d ε δ * (H - 1))}
    (hE2 : EventE2 hA hd P x₁ r ε δ ω)
    (k : Fin (paramK S A H d ε δ)) :
    let pre := episodePrefix ω k.1 (le_of_lt k.2)
    let st := pfucbState hA hd x₁ r ε δ k.1 pre
    let wk := pfucbW hA hd x₁ r ε δ k.1 pre
    let πk := pfucbExplore hA hd x₁ r ε δ k pre
    let μX := epExpect P x₁ πk (epX hA hd x₁ r ε δ k pre)
    let μZ := epExpect P x₁ πk (epZ hA hd P x₁ r ε δ k pre)
    planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
        st.1 (empKernel st.1 st.2) wk 0 x₁ ≤ Real.exp 1 * μX ∧
    μZ ≤ Real.exp 1 * (H : ℝ) * μX := by
  intro pre st wk πk μX μZ
  let ι0 := paramIota0 S A H d ε δ
  let ι1 := paramIota1 S A H d ε δ
  let ζ := paramZeta S A H d ε δ
  let Phat := empKernel st.1 st.2
  let α : ℝ := 1 + 1 / (H : ℝ)
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hHpos : (0 : ℝ) < H := by linarith
  have hι0 := paramIota0_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hι1 := paramIota1_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hζ := paramZeta_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hwk : InSimplex wk := inSimplex_gridPoint (paramMalg_ge_one hH hd hε0 hε1)
    (selectMaxW_mem hA hd x₁ r ε δ st.1 st.2)
  -- Step 1: Pointwise statewise bound U_h(s) ≤ barBeta_h(s, a) + α * P(s, a) · U_{h+1}
  have hpt : ∀ (h : Fin (H - 1)) (s : Fin S),
      planU hA r ι0 ι1 ζ st.1 Phat wk h.1 s ≤
        barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s) +
        α * dotP (P s (πk ⟨h.1, by omega⟩ s)) (planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)) := by
    intro h s
    set a := πk ⟨h.1, by omega⟩ s
    have hUb : ∀ s', 0 ≤ planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1) s' ∧
        planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1) s' ≤ (H : ℝ) := fun s' => by
      have hb := planV_planU_bounds (by omega) hA hr hι0.le hι1.le hζ.le st.1 Phat
        (empKernel_nonneg st.1 st.2) hwk (H - (h.1 + 1)) (by omega) (by omega) s'
      rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hb
      exact ⟨hb.2.2.1, hb.2.2.2.trans (by exact_mod_cast (show H - (h.1 + 1) ≤ H by omega))⟩
    have hdotP_nn : 0 ≤ dotP (P s a) (planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)) :=
      dotP_nonneg (hP s a).1 (fun s' => (hUb s').1)
    by_cases hlt : st.1 s a < H
    · dsimp [barBeta]; rw [if_pos hlt]
      have hU_le_H : planU hA r ι0 ι1 ζ st.1 Phat wk h.1 s ≤ (H : ℝ) := by
        have hb := planV_planU_bounds (by omega) hA hr hι0.le hι1.le hζ.le st.1 Phat
          (empKernel_nonneg st.1 st.2) hwk (H - h.1) (by omega) (by omega) s
        rw [show H - (H - h.1) = h.1 by omega] at hb
        exact hb.2.2.2.trans (by exact_mod_cast (show H - h.1 ≤ H by omega))
      have hα_nn : 0 ≤ α := by dsimp [α]; positivity
      nlinarith
    · push_neg at hlt
      have hN1 : 1 ≤ st.1 s a := by omega
      have hNne : st.1 s a ≠ 0 := by omega
      have hNpos : (0 : ℝ) < (st.1 s a : ℝ) := by exact_mod_cast (show 0 < st.1 s a by omega)
      -- Apply (E2e) coordinatewise to U_{h+1} ∈ [0, H]
      have hPhat_le : dotP (Phat s a) (planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)) ≤
          (1 + 1 / (4 * (H : ℝ))) * dotP (P s a) (planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)) +
          3 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by
        calc ∑ s' : Fin S, Phat s a s' * planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1) s'
            ≤ ∑ s' : Fin S, ((1 + 1 / (4 * (H : ℝ))) * P s a s' *
                planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1) s' +
                3 * (H : ℝ) * ι0 / (st.1 s a : ℝ) * (H : ℝ)) := by
              refine Finset.sum_le_sum fun s' _ => ?_
              have hE2e := (E2_algebraic ((hP s a).1 s') (empKernel_nonneg st.1 st.2 s a s')
                hι0.le hNpos hHr (hE2 s a s' k hN1)).2.2.2.2
              have hle : Phat s a s' ≤ (1 + 1 / (4 * (H : ℝ))) * P s a s' +
                  3 * (H : ℝ) * ι0 / (st.1 s a : ℝ) := by
                have := (abs_le.mp hE2e).2; linarith
              have hm1 := mul_le_mul_of_nonneg_right hle (hUb s').1
              have hm2 := mul_le_mul_of_nonneg_left (hUb s').2
                (show 0 ≤ 3 * (H : ℝ) * ι0 / (st.1 s a : ℝ) by positivity)
              linarith
          _ = (1 + 1 / (4 * (H : ℝ))) * dotP (P s a) (planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)) +
              3 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by
              rw [Finset.sum_add_distrib]
              have hs1 : ∑ s' : Fin S, (1 + 1 / (4 * (H : ℝ))) * P s a s' *
                  planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1) s' =
                  (1 + 1 / (4 * (H : ℝ))) * dotP (P s a) (planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)) := by
                dsimp [dotP]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ => by ring
              rw [hs1]; simp; ring
      have hmul_coeff : (1 + 1 / (2 * (H : ℝ))) * (1 + 1 / (4 * (H : ℝ))) ≤ α := by
        dsimp [α]
        have h1 : 1 / (8 * (H : ℝ) ^ 2) ≤ 1 / (4 * (H : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hid : (1 + 1 / (2 * (H : ℝ))) * (1 + 1 / (4 * (H : ℝ))) =
            1 + 3 / (4 * (H : ℝ)) + 1 / (8 * (H : ℝ) ^ 2) := by field_simp [hHpos.ne']; ring
        have hid2 : 1 + 3 / (4 * (H : ℝ)) + 1 / (4 * (H : ℝ)) = 1 + 1 / (H : ℝ) := by
          field_simp [hHpos.ne']; ring
        linarith
      have h15 : 1 + 1 / (2 * (H : ℝ)) ≤ 3 / 2 := by
        have : 1 / (2 * (H : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hscaled : (1 + 1 / (2 * (H : ℝ))) *
          dotP (Phat s a) (planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)) ≤
          α * dotP (P s a) (planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)) +
          5 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by
        have hm1 := mul_le_mul_of_nonneg_left hPhat_le (by positivity : 0 ≤ 1 + 1 / (2 * (H : ℝ)))
        rw [mul_add, ← mul_assoc] at hm1
        have hm2 := mul_le_mul_of_nonneg_right hmul_coeff hdotP_nn
        have hm3 : (1 + 1 / (2 * (H : ℝ))) * (3 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ)) ≤
            5 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by
          have hnn : 0 ≤ (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by positivity
          have hr1 : (3 / 2 : ℝ) * (3 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ)) =
              (9 / 2 : ℝ) * ((H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ)) := by ring
          have hr2 : 5 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) =
              5 * ((H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ)) := by ring
          have hm4 := mul_le_mul_of_nonneg_right h15
            (show 0 ≤ 3 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) by positivity)
          linarith [hm4, hr1, hr2, hnn]
        linarith
      obtain ⟨_, _, hUeq⟩ := planStep_lt hA r ι0 ι1 ζ st.1 Phat wk h s
      rw [hUeq]
      change (if st.1 s a = 0 then ((H - h.1 : ℕ) : ℝ) else min ((H - h.1 : ℕ) : ℝ) _) ≤ _
      rw [if_neg hNne]
      dsimp [barBeta]
      rw [if_neg (not_lt.mpr hlt)]
      have hrem_le_H : ((H - h.1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show H - h.1 ≤ H by omega)
      have hαdot_nn : 0 ≤ α * dotP (P s a) (planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)) := by
        dsimp [α]; positivity
      -- min(H - h, A + B) ≤ min(H, A) + B
      rcases le_total (H : ℝ) (2 * bTilde H ι0 ι1 ζ st.1 Phat
          (planV hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)) s a +
          13 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ)) with hmin | hmin
      · rw [min_eq_left hmin]
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right hmin]
        refine (min_le_right _ _).trans ?_
        have ha_eq : planPi hA r ι0 ι1 ζ st.1 Phat wk ⟨h.1, by omega⟩ s = a := rfl
        have h85 : 8 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) +
            5 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) =
            13 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by ring
        rw [ha_eq]
        linarith [hscaled, h85]
  -- Step 2: Unroll via state occupancy distribution occ
  have hμX_eq : μX = ∑ h : Fin (H - 1), ∑ s : Fin S,
      occ P x₁ πk h.1 (by omega) s *
        barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s) := by
    dsimp [μX, epX, epExpect]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    exact epExpect_state_eq_occ hP x₁ πk h.1 (by omega)
      (fun s => barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s))
  have hβ_nn : ∀ (h : Fin (H - 1)) (s : Fin S),
      0 ≤ barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s) := fun h s => by
    dsimp [barBeta]; split_ifs
    · positivity
    · refine le_min hHpos.le ?_
      have hb := bTilde_nonneg H hι0.le hι1.le hζ.le st.1 Phat
        (planV hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)) s (πk ⟨h.1, by omega⟩ s)
      have h2 : 0 ≤ 13 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s (πk ⟨h.1, by omega⟩ s) : ℝ) := by positivity
      linarith
  have hstep_occ : ∀ (h : Fin (H - 1)),
      ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s * planU hA r ι0 ι1 ζ st.1 Phat wk h.1 s ≤
      (∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
        barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s)) +
      α * ∑ s' : Fin S, occ P x₁ πk (h.1 + 1) (by omega) s' *
        planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1) s' := by
    intro h
    calc ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s * planU hA r ι0 ι1 ζ st.1 Phat wk h.1 s
        ≤ ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
            (barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s) +
              α * dotP (P s (πk ⟨h.1, by omega⟩ s)) (planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1))) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt h s) (occ_nonneg hP x₁ πk _ _ s)
      _ = (∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
            barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s)) +
          α * ∑ s' : Fin S, occ P x₁ πk (h.1 + 1) (by omega) s' *
            planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1) s' := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          calc ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
                  (α * dotP (P s (πk ⟨h.1, by omega⟩ s)) (planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)))
              = α * ∑ s : Fin S, ∑ s' : Fin S,
                  occ P x₁ πk h.1 (by omega) s * P s (πk ⟨h.1, by omega⟩ s) s' *
                    planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1) s' := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                dsimp [dotP]; rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun s' _ => by ring
            _ = α * ∑ s' : Fin S, occ P x₁ πk (h.1 + 1) (by omega) s' *
                  planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1) s' := by
                rw [Finset.sum_comm]
                congr 1; refine Finset.sum_congr rfl fun s' _ => ?_
                dsimp [occ]; rw [Finset.sum_mul]
  -- Backward induction: ∑ s, occ j s * U_j(s) ≤ e * μX for every j < H
  have hunroll : ∀ rem (hrem1 : 1 ≤ rem) (hremH : rem ≤ H),
      ∑ s : Fin S, occ P x₁ πk (H - rem) (by omega) s *
        planU hA r ι0 ι1 ζ st.1 Phat wk (H - rem) s ≤
      ∑ h : Fin (H - 1),
        if H - rem ≤ h.1 then
          α ^ (h.1 - (H - rem)) * ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
            barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s)
        else 0 := by
    intro rem
    induction rem with
    | zero => intro h; omega
    | succ rem ih =>
      intro _ hremH
      rcases rem with _ | rem
      · have hU0 : ∀ s, planU hA r ι0 ι1 ζ st.1 Phat wk (H - 1) s = 0 :=
          fun s => (planV_last (by omega) hA r ι0 ι1 ζ st.1 Phat wk s).2.1
        simp_rw [hU0, mul_zero, Finset.sum_const_zero]
        refine Finset.sum_nonneg fun h _ => ?_
        split_ifs
        · have hα_nn : 0 ≤ α := by dsimp [α]; positivity
          exact mul_nonneg (pow_nonneg hα_nn _) (Finset.sum_nonneg fun s _ =>
            mul_nonneg (occ_nonneg hP x₁ πk _ _ s) (hβ_nn h s))
        · exact le_rfl
      · let j : Fin (H - 1) := ⟨H - (rem + 2), by omega⟩
        have hsucc : j.1 + 1 = H - (rem + 1) := by dsimp [j]; omega
        have h1 := hstep_occ j
        have h2 := ih (by omega) (by omega)
        have hα_nn : 0 ≤ α := by dsimp [α]; positivity
        have h3 := mul_le_mul_of_nonneg_left h2 hα_nn
        have hsum_eq : ∑ s : Fin S, occ P x₁ πk (j.1 + 1) (by omega) s *
              planU hA r ι0 ι1 ζ st.1 Phat wk (j.1 + 1) s =
            ∑ s : Fin S, occ P x₁ πk (H - (rem + 1)) (by omega) s *
              planU hA r ι0 ι1 ζ st.1 Phat wk (H - (rem + 1)) s :=
          Finset.sum_congr rfl fun s _ => by rw [occ_congr P x₁ πk hsucc, hsucc]
        have hrhs_eq : ∑ h : Fin (H - 1),
              (if H - (rem + 1) ≤ h.1 then
                α ^ (h.1 - (H - (rem + 1))) * ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
                  barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s)
              else 0) =
            ∑ h : Fin (H - 1),
              (if j.1 + 1 ≤ h.1 then
                α ^ (h.1 - (j.1 + 1)) * ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
                  barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s)
              else 0) :=
          Finset.sum_congr rfl fun h _ => by rw [hsucc]
        have hcomb : ∑ s : Fin S, occ P x₁ πk j.1 (by omega) s *
            planU hA r ι0 ι1 ζ st.1 Phat wk j.1 s ≤
            (∑ s : Fin S, occ P x₁ πk j.1 (by omega) s *
              barBeta hA r ι0 ι1 ζ st.1 Phat wk j s (πk ⟨j.1, by omega⟩ s)) +
            α * ∑ h : Fin (H - 1),
              if j.1 + 1 ≤ h.1 then
                α ^ (h.1 - (j.1 + 1)) * ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
                  barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s)
              else 0 := by
          rw [hsum_eq] at h1
          rw [hrhs_eq] at h3
          linarith
        refine hcomb.trans_eq ?_
        rw [Finset.mul_sum]
        have hsplit : ∑ h : Fin (H - 1),
            (if j.1 ≤ h.1 then
              α ^ (h.1 - j.1) * ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
                barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s)
            else 0) =
            (∑ s : Fin S, occ P x₁ πk j.1 (by omega) s *
              barBeta hA r ι0 ι1 ζ st.1 Phat wk j s (πk ⟨j.1, by omega⟩ s)) +
            ∑ h : Fin (H - 1),
              α * (if j.1 + 1 ≤ h.1 then
                α ^ (h.1 - (j.1 + 1)) * ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
                  barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s)
              else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hself : (if j.1 ≤ j.1 then α ^ (j.1 - j.1) *
              ∑ s : Fin S, occ P x₁ πk j.1 (by omega) s *
                barBeta hA r ι0 ι1 ζ st.1 Phat wk j s (πk ⟨j.1, by omega⟩ s) else 0) =
              ∑ s : Fin S, occ P x₁ πk j.1 (by omega) s *
                barBeta hA r ι0 ι1 ζ st.1 Phat wk j s (πk ⟨j.1, by omega⟩ s) := by simp
          rw [hself]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hj0 : α * (if j.1 + 1 ≤ j.1 then
              α ^ (j.1 - (j.1 + 1)) * ∑ s : Fin S, occ P x₁ πk j.1 (by omega) s *
                barBeta hA r ι0 ι1 ζ st.1 Phat wk j s (πk ⟨j.1, by omega⟩ s) else 0) = 0 := by
            rw [if_neg (by omega), mul_zero]
          rw [hj0, zero_add]
          refine Finset.sum_congr rfl fun h hh => ?_
          have hne : h.1 ≠ j.1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hh)
          by_cases hle : j.1 ≤ h.1
          · have hge : j.1 + 1 ≤ h.1 := by omega
            rw [if_pos hle, if_pos hge, ← mul_assoc, ← pow_succ',
              show h.1 - (j.1 + 1) + 1 = h.1 - j.1 by omega]
          · rw [if_neg hle, if_neg (by omega), mul_zero]
        exact hsplit.symm
  have hunroll_e : ∀ j : Fin H,
      ∑ s : Fin S, occ P x₁ πk j.1 j.2 s * planU hA r ι0 ι1 ζ st.1 Phat wk j.1 s ≤
        Real.exp 1 * μX := by
    intro j
    have hj_eq : H - (H - j.1) = j.1 := by omega
    have h1 := hunroll (H - j.1) (by omega) (by omega)
    have hlhs : ∑ s : Fin S, occ P x₁ πk (H - (H - j.1)) (by omega) s *
          planU hA r ι0 ι1 ζ st.1 Phat wk (H - (H - j.1)) s =
        ∑ s : Fin S, occ P x₁ πk j.1 j.2 s * planU hA r ι0 ι1 ζ st.1 Phat wk j.1 s :=
      Finset.sum_congr rfl fun s _ => by rw [occ_congr P x₁ πk hj_eq, hj_eq]
    have hrhs : ∑ h : Fin (H - 1),
          (if H - (H - j.1) ≤ h.1 then
            α ^ (h.1 - (H - (H - j.1))) * ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
              barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s)
          else 0) =
        ∑ h : Fin (H - 1),
          (if j.1 ≤ h.1 then
            α ^ (h.1 - j.1) * ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
              barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s)
          else 0) :=
      Finset.sum_congr rfl fun h _ => by rw [hj_eq]
    rw [hlhs, hrhs] at h1
    refine h1.trans ?_
    rw [hμX_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    have hsum_nn : 0 ≤ ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
        barBeta hA r ι0 ι1 ζ st.1 Phat wk h s (πk ⟨h.1, by omega⟩ s) :=
      Finset.sum_nonneg fun s _ => mul_nonneg (occ_nonneg hP x₁ πk _ _ s) (hβ_nn h s)
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ hsum_nn
      exact one_add_inv_pow_le_exp H (by omega) (h.1 - j.1) (by omega)
    · exact mul_nonneg (Real.exp_pos 1).le hsum_nn
  constructor
  · -- Claim (1): U_0(x₁) ≤ e * μX
    have h0 := hunroll_e ⟨0, by omega⟩
    simp only [occ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  · -- Claim (2): μZ ≤ e * H * μX
    have hμZ_eq : μZ = ∑ h : Fin (H - 1), ∑ s' : Fin S,
        occ P x₁ πk (h.1 + 1) (by omega) s' * planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1) s' := by
      dsimp [μZ, epZ, epExpect]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      have h1 := epExpect_state_eq_occ hP x₁ πk h.1 (by omega)
        (fun s => dotP (P s (πk ⟨h.1, by omega⟩ s)) (planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)))
      dsimp [epExpect] at h1
      rw [h1]
      dsimp [occ, dotP]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hμZ_eq]
    calc ∑ h : Fin (H - 1), ∑ s' : Fin S,
            occ P x₁ πk (h.1 + 1) (by omega) s' * planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1) s'
        ≤ ∑ _h : Fin (H - 1), Real.exp 1 * μX :=
          Finset.sum_le_sum fun h _ => hunroll_e ⟨h.1 + 1, by omega⟩
      _ = ((H - 1 : ℕ) : ℝ) * (Real.exp 1 * μX) := by simp
      _ ≤ Real.exp 1 * (H : ℝ) * μX := by
          have hμX_nn : 0 ≤ μX := by
            rw [hμX_eq]
            exact Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun s _ =>
              mul_nonneg (occ_nonneg hP x₁ πk _ _ s) (hβ_nn h s)
          have hHm1 : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
          have hnn : 0 ≤ Real.exp 1 * μX := mul_nonneg (Real.exp_pos 1).le hμX_nn
          nlinarith

-- ============================================================================
-- Section 11: Stationary Count-Splitting, Empirical Variance Sum,
--             and Self-Bounding Resolution (Lemmas 14, 15, 16)
-- ============================================================================

def Lhar (S A H K : ℕ) : ℝ :=
  2 * (S : ℝ) * (A : ℝ) * (1 + Real.log ((K : ℝ) * (H : ℝ)))

-- Lemma 14: Deterministic Stationary Count-Splitting and Harmonic Sum
lemma stationary_count_splitting {H S A d : ℕ} (hH : 2 ≤ H) (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (hK1 : 1 ≤ paramK S A H d ε δ)
    (ω : Pref S (paramK S A H d ε δ * (H - 1))) :
    let K := paramK S A H d ε δ
    (∑ k : Fin K, ∑ h : Fin (H - 1),
      let pre := episodePrefix ω k.1 (le_of_lt k.2)
      let ep := episodeSlice ω k
      let st := pfucbState hA hd x₁ r ε δ k.1 pre
      let s := epState x₁ ep ⟨h.1, by omega⟩
      let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
      if st.1 s a < H then (1 : ℝ) else 0) ≤ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) ∧
    (∑ k : Fin K, ∑ h : Fin (H - 1),
      let pre := episodePrefix ω k.1 (le_of_lt k.2)
      let ep := episodeSlice ω k
      let st := pfucbState hA hd x₁ r ε δ k.1 pre
      let s := epState x₁ ep ⟨h.1, by omega⟩
      let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
      if H ≤ st.1 s a then (1 : ℝ) / (st.1 s a : ℝ) else 0) ≤ Lhar S A H K := by
  intro K
  -- Helper: per-(s, a) step count n_k(s,a) and recurrence N^{k+1} = N^k + n_k
  let N_at : (k : ℕ) → k ≤ K → Fin S → Fin A → ℕ := fun k hk s a =>
    (pfucbState hA hd x₁ r ε δ k (episodePrefix ω k hk)).1 s a
  let n_at : Fin K → Fin S → Fin A → ℕ := fun k s a =>
    ∑ h : Fin (H - 1),
      if epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩ = s ∧
        pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))
          ⟨h.1, by omega⟩ s = a then 1 else 0
  have hn_lt : ∀ k s a, n_at k s a ≤ H - 1 := fun k s a => by
    calc n_at k s a ≤ ∑ _h : Fin (H - 1), 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = H - 1 := by simp
  have hN_zero : ∀ s a, N_at 0 (Nat.zero_le K) s a = 0 := fun _ _ => rfl
  have hN_succ : ∀ (k : ℕ) (hk : k < K) (s : Fin S) (a : Fin A),
      N_at (k + 1) hk s a = N_at k (le_of_lt hk) s a + n_at ⟨k, hk⟩ s a := by
    intro k hk s a
    dsimp [N_at, n_at, pfucbState, pfucbExplore, pfucbW]
    have htr : truncPref (Nat.mul_le_mul_right (H - 1) (Nat.le_succ k))
        (episodePrefix ω (k + 1) hk) =
        episodePrefix ω k (le_of_lt hk) := by
      ext i; rfl
    have htail : tailBlock (episodePrefix ω (k + 1) hk) = episodeSlice ω ⟨k, hk⟩ := by
      ext h; rfl
    rw [htr, htail]
  have hN_mono : ∀ {k1 k2 : ℕ} (hk1 : k1 ≤ K) (hk2 : k2 ≤ K) (hle : k1 ≤ k2) (s : Fin S) (a : Fin A),
      N_at k1 hk1 s a ≤ N_at k2 hk2 s a := by
    intro k1 k2 hk1 hk2 hle s a
    induction k2 with
    | zero =>
      obtain rfl : k1 = 0 := by omega
      exact le_rfl
    | succ k2 ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have hrec := hN_succ k2 (by omega) s a
        have hih := ih (by omega) (by omega)
        omega
  have hN_le_KH : ∀ (k : ℕ) (hk : k ≤ K) (s : Fin S) (a : Fin A), N_at k hk s a ≤ K * H := by
    intro k hk s a
    have hle : N_at k hk s a ≤ k * (H - 1) := by
      induction k with
      | zero => simp [hN_zero]
      | succ k ih =>
        have hrec := hN_succ k (by omega) s a
        have h1 := ih (by omega)
        have h2 := hn_lt ⟨k, by omega⟩ s a
        rw [Nat.succ_mul]
        omega
    calc N_at k hk s a ≤ k * (H - 1) := hle
      _ ≤ K * H := Nat.mul_le_mul hk (Nat.sub_le H 1)
  constructor
  · -- Part (1): Small counts ≤ 2 H S A
    have hrew : (∑ k : Fin K, ∑ h : Fin (H - 1),
        let pre := episodePrefix ω k.1 (le_of_lt k.2)
        let ep := episodeSlice ω k
        let st := pfucbState hA hd x₁ r ε δ k.1 pre
        let s := epState x₁ ep ⟨h.1, by omega⟩
        let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
        if st.1 s a < H then (1 : ℝ) else 0) =
        ∑ sa : Fin S × Fin A, ∑ k : Fin K,
          if N_at k.1 (le_of_lt k.2) sa.1 sa.2 < H then (n_at k sa.1 sa.2 : ℝ) else 0 := by
      have hpart : ∀ k : Fin K,
          (∑ h : Fin (H - 1),
            if N_at k.1 (le_of_lt k.2) (epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩)
              (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))
                ⟨h.1, by omega⟩ (epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩)) < H then (1 : ℝ) else 0) =
          ∑ sa : Fin S × Fin A, if N_at k.1 (le_of_lt k.2) sa.1 sa.2 < H then (n_at k sa.1 sa.2 : ℝ) else 0 := by
        intro k
        trans ∑ h : Fin (H - 1), ∑ sa : Fin S × Fin A,
            if epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩ = sa.1 ∧
              pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) ⟨h.1, by omega⟩ sa.1 = sa.2 then
              (if N_at k.1 (le_of_lt k.2) sa.1 sa.2 < H then (1 : ℝ) else 0)
            else 0
        · refine Finset.sum_congr rfl fun h _ => ?_
          let s0 := epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩
          let a0 := pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) ⟨h.1, by omega⟩ s0
          symm
          rw [Finset.sum_eq_single (s0, a0)]
          · simp [s0, a0]
          · intro sa _ hne
            rw [if_neg]
            intro ⟨hs, ha⟩
            exact hne (Prod.ext hs.symm (by rw [← hs] at ha; exact ha.symm))
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun sa _ => ?_
          dsimp [n_at]
          by_cases hlt : N_at k.1 (le_of_lt k.2) sa.1 sa.2 < H
          · simp only [if_pos hlt]
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
          · simp only [if_neg hlt, ite_self, Finset.sum_const_zero]
      exact (Finset.sum_congr rfl fun k _ => hpart k).trans Finset.sum_comm
    rw [hrew]
    calc ∑ sa : Fin S × Fin A, ∑ k : Fin K,
            (if N_at k.1 (le_of_lt k.2) sa.1 sa.2 < H then (n_at k sa.1 sa.2 : ℝ) else 0)
        ≤ ∑ _sa : Fin S × Fin A, 2 * (H : ℝ) := by
          refine Finset.sum_le_sum fun sa _ => ?_
          -- Induction on m ≤ K: sum over k < m of (if N_k < H then n_k else 0) ≤ min(N_m, 2H)
          suffices hnat : ∀ (m : ℕ) (hm : m ≤ K),
              (∑ k : Fin m, if N_at k.1 (by omega) sa.1 sa.2 < H then
                n_at ⟨k.1, by omega⟩ sa.1 sa.2 else 0) ≤ 2 * H by
            have h1 : (∑ k : Fin K, if N_at k.1 (le_of_lt k.2) sa.1 sa.2 < H then
                (n_at k sa.1 sa.2 : ℝ) else 0) =
                ((∑ k : Fin K, if N_at k.1 (le_of_lt k.2) sa.1 sa.2 < H then
                  n_at k sa.1 sa.2 else 0 : ℕ) : ℝ) := by
              push_cast; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
            rw [h1]
            exact_mod_cast hnat K (le_refl K)
          -- Even cleaner: the sum is ≤ N_{k0+1} where k0 is last index with N_{k0} < H!
          intro m hm
          have hbound : ∀ (m : ℕ) (hm : m ≤ K),
              (∑ k : Fin m, if N_at k.1 (by omega) sa.1 sa.2 < H then
                n_at ⟨k.1, by omega⟩ sa.1 sa.2 else 0) ≤
              if N_at m hm sa.1 sa.2 < H then N_at m hm sa.1 sa.2 else 2 * H := by
            intro m
            induction m with
            | zero => intro _; simp [hN_zero]
            | succ m ih =>
              intro hm
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_last, Fin.coe_castSucc]
              have hih := ih (by omega)
              have hrec := hN_succ m (by omega) sa.1 sa.2
              have hnl := hn_lt ⟨m, by omega⟩ sa.1 sa.2
              by_cases hlt_m : N_at m (by omega) sa.1 sa.2 < H
              · rw [if_pos hlt_m] at hih ⊢
                by_cases hlt_s : N_at (m + 1) hm sa.1 sa.2 < H
                · rw [if_pos hlt_s]; omega
                · rw [if_neg hlt_s]; omega
              · rw [if_neg hlt_m] at hih ⊢
                have hge_s : ¬ (N_at (m + 1) hm sa.1 sa.2 < H) := by omega
                rw [if_neg hge_s]; omega
          have h1 := hbound m hm
          split_ifs at h1 <;> omega
      _ = 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) := by simp; ring
  · -- Part (2): Harmonic sum ≤ 2 S A (1 + log (K H))
    have hrew : (∑ k : Fin K, ∑ h : Fin (H - 1),
        let pre := episodePrefix ω k.1 (le_of_lt k.2)
        let ep := episodeSlice ω k
        let st := pfucbState hA hd x₁ r ε δ k.1 pre
        let s := epState x₁ ep ⟨h.1, by omega⟩
        let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
        if H ≤ st.1 s a then (1 : ℝ) / (st.1 s a : ℝ) else 0) =
        ∑ sa : Fin S × Fin A, ∑ k : Fin K,
          if H ≤ N_at k.1 (le_of_lt k.2) sa.1 sa.2 then
            (n_at k sa.1 sa.2 : ℝ) / (N_at k.1 (le_of_lt k.2) sa.1 sa.2 : ℝ)
          else 0 := by
      have hpart : ∀ k : Fin K,
          (∑ h : Fin (H - 1),
            if H ≤ N_at k.1 (le_of_lt k.2) (epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩)
              (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))
                ⟨h.1, by omega⟩ (epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩)) then
              (1 : ℝ) / (N_at k.1 (le_of_lt k.2) (epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩)
                (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))
                  ⟨h.1, by omega⟩ (epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩)) : ℝ)
            else 0) =
          ∑ sa : Fin S × Fin A,
            if H ≤ N_at k.1 (le_of_lt k.2) sa.1 sa.2 then
              (n_at k sa.1 sa.2 : ℝ) / (N_at k.1 (le_of_lt k.2) sa.1 sa.2 : ℝ)
            else 0 := by
        intro k
        trans ∑ h : Fin (H - 1), ∑ sa : Fin S × Fin A,
            if epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩ = sa.1 ∧
              pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) ⟨h.1, by omega⟩ sa.1 = sa.2 then
              (if H ≤ N_at k.1 (le_of_lt k.2) sa.1 sa.2 then
                (1 : ℝ) / (N_at k.1 (le_of_lt k.2) sa.1 sa.2 : ℝ) else 0)
            else 0
        · refine Finset.sum_congr rfl fun h _ => ?_
          let s0 := epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩
          let a0 := pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) ⟨h.1, by omega⟩ s0
          symm
          rw [Finset.sum_eq_single (s0, a0)]
          · simp [s0, a0]
          · intro sa _ hne
            rw [if_neg]; intro ⟨hs, ha⟩
            exact hne (Prod.ext hs.symm (by rw [← hs] at ha; exact ha.symm))
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun sa _ => ?_
          dsimp [n_at]
          by_cases hge : H ≤ N_at k.1 (le_of_lt k.2) sa.1 sa.2
          · simp only [if_pos hge]
            simp_rw [div_eq_mul_inv]
            rw [Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
          · simp only [if_neg hge, ite_self, Finset.sum_const_zero]
      exact (Finset.sum_congr rfl fun k _ => hpart k).trans Finset.sum_comm
    rw [hrew]
    dsimp [Lhar]
    calc ∑ sa : Fin S × Fin A, ∑ k : Fin K,
            (if H ≤ N_at k.1 (le_of_lt k.2) sa.1 sa.2 then
              (n_at k sa.1 sa.2 : ℝ) / (N_at k.1 (le_of_lt k.2) sa.1 sa.2 : ℝ)
            else 0)
        ≤ ∑ _sa : Fin S × Fin A, 2 * (1 + Real.log ((K : ℝ) * (H : ℝ))) := by
          refine Finset.sum_le_sum fun sa _ => ?_
          -- Induction on m ≤ K: sum_{k < m} ≤ ∑_{i ∈ Icc 1 (N_m)} 2 / i
          have hharm : ∀ (m : ℕ) (hm : m ≤ K),
              (∑ k : Fin m, if H ≤ N_at k.1 (by omega) sa.1 sa.2 then
                (n_at ⟨k.1, by omega⟩ sa.1 sa.2 : ℝ) / (N_at k.1 (by omega) sa.1 sa.2 : ℝ) else 0) ≤
              ∑ j ∈ Finset.Icc 1 (N_at m hm sa.1 sa.2), (2 : ℝ) / (j : ℝ) := by
            intro m
            induction m with
            | zero => intro _; simp [hN_zero]
            | succ m ih =>
              intro hm
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_last, Fin.coe_castSucc]
              have hih := ih (by omega)
              have hrec := hN_succ m (by omega) sa.1 sa.2
              have hnl := hn_lt ⟨m, by omega⟩ sa.1 sa.2
              have hsplit_icc : Finset.Icc 1 (N_at (m + 1) hm sa.1 sa.2) =
                  Finset.Icc 1 (N_at m (by omega) sa.1 sa.2) ∪
                  Finset.Icc (N_at m (by omega) sa.1 sa.2 + 1) (N_at (m + 1) hm sa.1 sa.2) := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
              have hdisj : Disjoint (Finset.Icc 1 (N_at m (by omega) sa.1 sa.2))
                  (Finset.Icc (N_at m (by omega) sa.1 sa.2 + 1) (N_at (m + 1) hm sa.1 sa.2)) := by
                rw [Finset.disjoint_left]
                intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
              rw [hsplit_icc, Finset.sum_union hdisj]
              have hstep : (if H ≤ N_at m (by omega) sa.1 sa.2 then
                  (n_at ⟨m, by omega⟩ sa.1 sa.2 : ℝ) / (N_at m (by omega) sa.1 sa.2 : ℝ) else 0) ≤
                  ∑ j ∈ Finset.Icc (N_at m (by omega) sa.1 sa.2 + 1) (N_at (m + 1) hm sa.1 sa.2),
                    (2 : ℝ) / (j : ℝ) := by
                by_cases hge : H ≤ N_at m (by omega) sa.1 sa.2
                · rw [if_pos hge]
                  have hNpos : (0 : ℝ) < (N_at m (by omega) sa.1 sa.2 : ℝ) := by
                    exact_mod_cast (show 0 < N_at m (by omega) sa.1 sa.2 by omega)
                  have hcard : (Finset.Icc (N_at m (by omega) sa.1 sa.2 + 1)
                      (N_at (m + 1) hm sa.1 sa.2)).card = n_at ⟨m, by omega⟩ sa.1 sa.2 := by
                    rw [Nat.card_Icc]; omega
                  calc (n_at ⟨m, by omega⟩ sa.1 sa.2 : ℝ) / (N_at m (by omega) sa.1 sa.2 : ℝ)
                      = ∑ _j ∈ Finset.Icc (N_at m (by omega) sa.1 sa.2 + 1) (N_at (m + 1) hm sa.1 sa.2),
                          (1 : ℝ) / (N_at m (by omega) sa.1 sa.2 : ℝ) := by
                        simp [hcard, div_eq_mul_inv]
                    _ ≤ ∑ j ∈ Finset.Icc (N_at m (by omega) sa.1 sa.2 + 1) (N_at (m + 1) hm sa.1 sa.2),
                          (2 : ℝ) / (j : ℝ) := by
                        refine Finset.sum_le_sum fun j hj => ?_
                        simp only [Finset.mem_Icc] at hj
                        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
                        rw [div_le_div_iff₀ hNpos hjpos]
                        have hle : j ≤ 2 * N_at m (by omega) sa.1 sa.2 := by omega
                        have hleR : (j : ℝ) ≤ 2 * (N_at m (by omega) sa.1 sa.2 : ℝ) := by exact_mod_cast hle
                        linarith
                · rw [if_neg hge]
                  exact Finset.sum_nonneg fun j _ => by positivity
              linarith
          have h1 := hharm K (le_refl K)
          have hsub : Finset.Icc 1 (N_at K (le_refl K) sa.1 sa.2) ⊆ Finset.Icc 1 (K * H) :=
            Finset.Icc_subset_Icc_right (hN_le_KH K (le_refl K) sa.1 sa.2)
          have h2 : ∑ j ∈ Finset.Icc 1 (N_at K (le_refl K) sa.1 sa.2), (2 : ℝ) / (j : ℝ) ≤
              ∑ j ∈ Finset.Icc 1 (K * H), (2 : ℝ) / (j : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
          have h3 : ∑ j ∈ Finset.Icc 1 (K * H), (2 : ℝ) / (j : ℝ) =
              2 * ∑ j ∈ Finset.Icc 1 (K * H), (1 : ℝ) / (j : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have hKH1 : 1 ≤ K * H := Nat.mul_le_mul hK1 (show 1 ≤ H by omega)
          have h4 := harmonic_sum_le (K * H) hKH1
          rw [Nat.cast_mul] at h4
          linarith
      _ = 2 * (S : ℝ) * (A : ℝ) * (1 + Real.log ((K : ℝ) * (H : ℝ))) := by simp; ring

-- Empirical variance sum V_K over large-count visits
def empVarSum {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (ω : Pref S (paramK S A H d ε δ * (H - 1))) : ℝ :=
  ∑ k : Fin (paramK S A H d ε δ), ∑ h : Fin (H - 1),
    let pre := episodePrefix ω k.1 (le_of_lt k.2)
    let ep := episodeSlice ω k
    let st := pfucbState hA hd x₁ r ε δ k.1 pre
    let wk := pfucbW hA hd x₁ r ε δ k.1 pre
    let s := epState x₁ ep ⟨h.1, by omega⟩
    let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
    if H ≤ st.1 s a then
      varP (empKernel st.1 st.2 s a)
        (planV hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
          st.1 (empKernel st.1 st.2) wk (h.1 + 1))
    else 0

def sumSK {H S A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ) (ε δ : ℝ)
    (ω : Pref S (paramK S A H d ε δ * (H - 1))) : ℝ :=
  ∑ k : Fin (paramK S A H d ε δ),
    epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)

-- Pointwise step helper for Lemma 15
lemma empirical_var_step_bound {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ω : Pref S (paramK S A H d ε δ * (H - 1))}
    (hE1 : EventE1 hA hd P x₁ r ε δ ω) (hE2 : EventE2 hA hd P x₁ r ε δ ω)
    (k : Fin (paramK S A H d ε δ)) (h : Fin (H - 1)) :
    let pre := episodePrefix ω k.1 (le_of_lt k.2)
    let ep := episodeSlice ω k
    let st := pfucbState hA hd x₁ r ε δ k.1 pre
    let wk := pfucbW hA hd x₁ r ε δ k.1 pre
    let πk := pfucbExplore hA hd x₁ r ε δ k pre
    let s := epState x₁ ep ⟨h.1, by omega⟩
    let a := πk ⟨h.1, by omega⟩ s
    let ι0 := paramIota0 S A H d ε δ
    let ι1 := paramIota1 S A H d ε δ
    let ζ := paramZeta S A H d ε δ
    (if H ≤ st.1 s a then
      varP (empKernel st.1 st.2 s a) (planV hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1))
     else 0) ≤
    4 * varP (P s a) (bellmanV P r (detToRand πk) wk (h.1 + 1)) +
    4 * (H : ℝ) * dotP (P s a) (planU hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1)) +
    2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 * (if H ≤ st.1 s a then (1 : ℝ) / (st.1 s a : ℝ) else 0) := by
  intro pre ep st wk πk s a ι0 ι1 ζ
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hHpos : (0 : ℝ) < H := by linarith
  have hι0 : 0 < ι0 := paramIota0_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hι1 : 0 < ι1 := paramIota1_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hζ : 0 < ζ := paramZeta_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hwk : InSimplex wk := inSimplex_gridPoint (paramMalg_ge_one hH hd hε0 hε1)
    (selectMaxW_mem hA hd x₁ r ε δ st.1 st.2)
  have hvar_nn : 0 ≤ varP (P s a) (bellmanV P r (detToRand πk) wk (h.1 + 1)) :=
    varP_nonneg (hP s a).1 _
  have hU_nn : ∀ s', 0 ≤ planU hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1) s' := fun s' => by
    have hb := planV_planU_bounds (by omega) hA hr hι0.le hι1.le hζ.le st.1 (empKernel st.1 st.2)
      (empKernel_nonneg st.1 st.2) hwk (H - (h.1 + 1)) (by omega) (by omega) s'
    rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hb; exact hb.2.2.1
  have hdotU_nn : 0 ≤ dotP (P s a) (planU hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1)) :=
    dotP_nonneg (hP s a).1 hU_nn
  by_cases hge : H ≤ st.1 s a
  · rw [if_pos hge, if_pos hge]
    have hN1 : 1 ≤ st.1 s a := by omega
    have hNpos : (0 : ℝ) < (st.1 s a : ℝ) := by exact_mod_cast (show 0 < st.1 s a by omega)
    let Phat := empKernel st.1 st.2
    let Vbar := planV hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)
    let Vpi := bellmanV P r (detToRand πk) wk (h.1 + 1)
    let U := planU hA r ι0 ι1 ζ st.1 Phat wk (h.1 + 1)
    have hPhat1 : ∑ s' : Fin S, Phat s a s' = 1 :=
      sum_empKernel_eq_one hA hd x₁ r ε δ k.1 pre s a hN1
    have hVb : ∀ s', 0 ≤ Vbar s' ∧ Vbar s' ≤ (H : ℝ) ∧ U s' ≤ (H : ℝ) := fun s' => by
      have hb := planV_planU_bounds (by omega) hA hr hι0.le hι1.le hζ.le st.1 Phat
        (empKernel_nonneg st.1 st.2) hwk (H - (h.1 + 1)) (by omega) (by omega) s'
      rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hb
      have hrem : ((H - (h.1 + 1) : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show H - (h.1 + 1) ≤ H by omega)
      exact ⟨hb.1, hb.2.1.trans hrem, hb.2.2.2.trans hrem⟩
    let μ := dotP (P s a) Vbar
    have hμ0 : 0 ≤ μ := dotP_nonneg (hP s a).1 (fun s' => (hVb s').1)
    have hμH : μ ≤ (H : ℝ) := dotP_le_const (hP s a).1 (hP s a).2 (fun s' => (hVb s').2.1)
    have hstep1 : varP (Phat s a) Vbar ≤
        2 * varP (P s a) Vbar + 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by
      calc varP (Phat s a) Vbar
          ≤ ∑ s' : Fin S, Phat s a s' * (Vbar s' - μ) ^ 2 := varP_le_shift hPhat1 Vbar μ
        _ ≤ ∑ s' : Fin S, (2 * P s a s' + 2 * ι0 / (st.1 s a : ℝ)) * (Vbar s' - μ) ^ 2 := by
            refine Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact (E2_algebraic ((hP s a).1 s') (empKernel_nonneg st.1 st.2 s a s')
              hι0.le hNpos hHr (hE2 s a s' k hN1)).2.1
        _ ≤ ∑ s' : Fin S, (2 * (P s a s' * (Vbar s' - μ) ^ 2) +
              2 * ι0 / (st.1 s a : ℝ) * (H : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun s' _ => ?_
            have hsq : (Vbar s' - μ) ^ 2 ≤ (H : ℝ) ^ 2 := by have := hVb s'; nlinarith
            have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * ι0 / (st.1 s a : ℝ) by positivity)
            linarith
        _ = 2 * varP (P s a) Vbar + 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [varP]; ring
    have hstep2 : varP (P s a) Vbar ≤ 2 * varP (P s a) Vpi + 2 * (H : ℝ) * dotP (P s a) U := by
      have hdecomp : Vbar = fun s' => Vpi s' + (Vbar s' - Vpi s') := by ext s'; ring
      have hadd : varP (P s a) Vbar ≤ 2 * varP (P s a) Vpi + 2 * varP (P s a) (fun s' => Vbar s' - Vpi s') := by
        conv_lhs => rw [hdecomp]
        exact varP_add_le (hP s a).1 Vpi (fun s' => Vbar s' - Vpi s')
      have hdom := optimism_and_domination hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1 hE1 hE2 k hwk
        (H - (h.1 + 1)) (by omega) (by omega)
      have hdiff_var : varP (P s a) (fun s' => Vbar s' - Vpi s') ≤ (H : ℝ) * dotP (P s a) U := by
        calc varP (P s a) (fun s' => Vbar s' - Vpi s')
            ≤ dotP (P s a) (fun s' => (Vbar s' - Vpi s') ^ 2) := varP_le_dot_sq (hP s a).2 _
          _ ≤ dotP (P s a) (fun s' => (H : ℝ) * U s') := by
              refine dotP_le_dotP (hP s a).1 fun s' => ?_
              have hd1 := hdom s'
              rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hd1
              have hvp := (bellmanV_bounds hA hP hr (validPolicy_detToRand πk) hwk
                (H - (h.1 + 1)) (by omega) s').2.1
              rw [show H - (H - (h.1 + 1)) = h.1 + 1 by omega] at hvp
              have hnn : 0 ≤ Vbar s' - Vpi s' := by linarith [hd1.1, hvp]
              have hleU : Vbar s' - Vpi s' ≤ U s' := hd1.2
              have hUH : U s' ≤ (H : ℝ) := (hVb s').2.2
              nlinarith
          _ = (H : ℝ) * dotP (P s a) U := dotP_mul_const _ _ _
      linarith
    have hrw : 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 * (1 / (st.1 s a : ℝ)) =
        2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 / (st.1 s a : ℝ) := by ring
    linarith
  · rw [if_neg hge, if_neg hge, mul_zero, add_zero]
    positivity

-- Lemma 15: Empirical-to-True Variance Sum Bound on GoodEvent
theorem empirical_variance_sum_bound {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ω : Pref S (paramK S A H d ε δ * (H - 1))}
    (hE : GoodEvent hA hd P x₁ r ε δ ω) :
    empVarSum hA hd x₁ r ε δ ω ≤
      2 * (paramK S A H d ε δ : ℝ) * (H : ℝ) ^ 2 +
      16 * Real.exp 1 * (H : ℝ) ^ 2 * sumSK hA hd x₁ r ε δ ω +
      58 * (H : ℝ) ^ 4 * paramIota2 δ +
      2 * (H : ℝ) ^ 2 * (S : ℝ) * paramIota0 S A H d ε δ *
        Lhar S A H (paramK S A H d ε δ) := by
  obtain ⟨hE1, hE2, hE3a, hE3b, hE3c⟩ := hE
  let K := paramK S A H d ε δ
  let ι0 := paramIota0 S A H d ε δ
  let ι2 := paramIota2 δ
  have hK1 := paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hHpos : (0 : ℝ) < H := by linarith
  have hι0 : 0 < ι0 := paramIota0_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hι2 : 0 < ι2 := paramIota2_pos hδ0 hδ1
  -- Step 1-2: Sum pointwise bound over (k, h) and apply Lemma 14(2)
  have hsum_V : empVarSum hA hd x₁ r ε δ ω ≤
      4 * (∑ k : Fin K, epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)) +
      4 * (H : ℝ) * (∑ k : Fin K, epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)) +
      2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 * Lhar S A H K := by
    have h1 : empVarSum hA hd x₁ r ε δ ω ≤
        4 * (∑ k : Fin K, epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)) +
        4 * (H : ℝ) * (∑ k : Fin K, epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) (episodeSlice ω k)) +
        2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 * (∑ k : Fin K, ∑ h : Fin (H - 1),
          let pre := episodePrefix ω k.1 (le_of_lt k.2)
          let ep := episodeSlice ω k
          let st := pfucbState hA hd x₁ r ε δ k.1 pre
          let s := epState x₁ ep ⟨h.1, by omega⟩
          let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
          if H ≤ st.1 s a then (1 : ℝ) / (st.1 s a : ℝ) else 0) := by
      dsimp [empVarSum, epY, epZ]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun h _ =>
        empirical_var_step_bound hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1 hE1 hE2 k h
    have hhar := (stationary_count_splitting hH hA hd x₁ r ε δ hK1 ω).2
    have hfac : 0 ≤ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 := by positivity
    have := mul_le_mul_of_nonneg_left hhar hfac
    linarith
  -- Step 3: Bound ∑ E[Y_k] ≤ K H² / 4 via Lemma 2 (Law of Total Variance)
  have hEY : ∑ k : Fin K,
      epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
        (epY hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))) ≤
      (K : ℝ) * ((H : ℝ) ^ 2 / 4) := by
    calc ∑ k : Fin K, _
        ≤ ∑ _k : Fin K, (H : ℝ) ^ 2 / 4 := by
          refine Finset.sum_le_sum fun k _ => ?_
          set pre := episodePrefix ω k.1 (le_of_lt k.2)
          set πk := pfucbExplore hA hd x₁ r ε δ k pre
          set wk := pfucbW hA hd x₁ r ε δ k.1 pre
          have hwk : InSimplex wk := inSimplex_gridPoint (paramMalg_ge_one hH hd hε0 hε1)
            (selectMaxW_mem hA hd x₁ r ε δ _ _)
          have heq : epExpect P x₁ πk (epY hA hd P x₁ r ε δ k pre) =
              ∑ h : Fin (H - 1), ∑ s : Fin S, occ P x₁ πk h.1 (by omega) s *
                varP (P s (πk ⟨h.1, by omega⟩ s)) (bellmanV P r (detToRand πk) wk (h.1 + 1)) := by
            dsimp [epExpect, epY]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ =>
              epExpect_state_eq_occ hP x₁ πk h.1 (by omega)
                (fun s => varP (P s (πk ⟨h.1, by omega⟩ s)) (bellmanV P r (detToRand πk) wk (h.1 + 1)))
          rw [heq]
          exact law_of_total_variance hH hP hr x₁ πk hwk
      _ = (K : ℝ) * ((H : ℝ) ^ 2 / 4) := by simp
  -- Step 4: Bound ∑ E[Z_k] ≤ e H ∑ E[X_k] via Lemma 13(2)
  have hEZ : ∑ k : Fin K,
      epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
        (epZ hA hd P x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))) ≤
      Real.exp 1 * (H : ℝ) * ∑ k : Fin K,
        epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
          (epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ =>
      (true_kernel_unrolling hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1 hE2 k).2
  -- Combine E3a, E3b, E3c, hEY, hEZ via opaque real abbreviations
  have hcombine : ∀ (V Y Z EY EZ EX SX : ℝ),
      V ≤ 4 * Y + 4 * (H : ℝ) * Z + 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 * Lhar S A H K →
      EY ≤ (K : ℝ) * ((H : ℝ) ^ 2 / 4) →
      EZ ≤ Real.exp 1 * (H : ℝ) * EX →
      EX ≤ 2 * SX + 2 * (H : ℝ) ^ 2 * ι2 →
      Y ≤ 2 * EY + (1 / 2) * (H : ℝ) ^ 3 * ι2 →
      Z ≤ 2 * EZ + 2 * (H : ℝ) ^ 2 * ι2 →
      V ≤ 2 * (K : ℝ) * (H : ℝ) ^ 2 + 16 * Real.exp 1 * (H : ℝ) ^ 2 * SX +
        58 * (H : ℝ) ^ 4 * ι2 + 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 * Lhar S A H K := by
    intro V Y Z EY EZ EX SX hV hEY' hEZ' hEX' hY' hZ'
    have heH_nn : 0 ≤ Real.exp 1 * (H : ℝ) := by positivity
    have hmul : Real.exp 1 * (H : ℝ) * EX ≤
        Real.exp 1 * (H : ℝ) * (2 * SX + 2 * (H : ℝ) ^ 2 * ι2) :=
      mul_le_mul_of_nonneg_left hEX' heH_nn
    have hZ1 : Z ≤ 4 * Real.exp 1 * (H : ℝ) * SX + (4 * Real.exp 1 * (H : ℝ) ^ 3 + 2 * (H : ℝ) ^ 2) * ι2 := by
      linarith only [hZ', hEZ', hmul]
    have he_lt : Real.exp 1 < 2.72 := exp_one_lt
    have hH2_nn : 0 ≤ (H : ℝ) ^ 2 := by positivity
    have hH3_nn : 0 ≤ (H : ℝ) ^ 3 := by positivity
    have hH2_le : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 3 := by
      calc (H : ℝ) ^ 2 = (H : ℝ) ^ 2 * 1 := by ring
        _ ≤ (H : ℝ) ^ 2 * (H : ℝ) := mul_le_mul_of_nonneg_left hHr hH2_nn
        _ = (H : ℝ) ^ 3 := by ring
    have hcoeff : (4 * Real.exp 1 * (H : ℝ) ^ 3 + 2 * (H : ℝ) ^ 2) * ι2 ≤ 14 * (H : ℝ) ^ 3 * ι2 := by
      have he4 : 4 * Real.exp 1 * (H : ℝ) ^ 3 ≤ 4 * 2.72 * (H : ℝ) ^ 3 := by
        have : 4 * Real.exp 1 ≤ 4 * 2.72 := by linarith only [he_lt]
        exact mul_le_mul_of_nonneg_right this hH3_nn
      have h1 : 4 * Real.exp 1 * (H : ℝ) ^ 3 + 2 * (H : ℝ) ^ 2 ≤ 14 * (H : ℝ) ^ 3 := by
        linarith only [he4, hH2_le, hH3_nn]
      exact mul_le_mul_of_nonneg_right h1 hι2.le
    have hZ_le : Z ≤ 4 * Real.exp 1 * (H : ℝ) * SX + 14 * (H : ℝ) ^ 3 * ι2 := by
      linarith only [hZ1, hcoeff]
    have h4HZ : 4 * (H : ℝ) * Z ≤ 16 * Real.exp 1 * (H : ℝ) ^ 2 * SX + 56 * (H : ℝ) ^ 4 * ι2 := by
      have h1 := mul_le_mul_of_nonneg_left hZ_le (show 0 ≤ 4 * (H : ℝ) by positivity)
      linarith only [h1]
    have hY_le : 4 * Y ≤ 2 * (K : ℝ) * (H : ℝ) ^ 2 + 2 * (H : ℝ) ^ 3 * ι2 := by
      linarith only [hY', hEY']
    have hH3_le : (H : ℝ) ^ 3 * ι2 ≤ (H : ℝ) ^ 4 * ι2 := by
      have h34 : (H : ℝ) ^ 3 ≤ (H : ℝ) ^ 4 := by
        calc (H : ℝ) ^ 3 = (H : ℝ) ^ 3 * 1 := by ring
          _ ≤ (H : ℝ) ^ 3 * (H : ℝ) := mul_le_mul_of_nonneg_left hHr hH3_nn
          _ = (H : ℝ) ^ 4 := by ring
      exact mul_le_mul_of_nonneg_right h34 hι2.le
    linarith only [hV, hY_le, h4HZ, hH3_le]
  exact hcombine _ _ _ _ _ _ _ hsum_V hEY hEZ hE3a hE3b hE3c

-- Lemma 16 error terms
def Pzeta (S A H d : ℕ) (ε δ : ℝ) : ℝ :=
  8 * Real.exp 1 * (H : ℝ) * (2 + Real.sqrt (2 * paramIota1 S A H d ε δ)) * paramZeta S A H d ε δ

def Plead (S A H d : ℕ) (ε δ : ℝ) : ℝ :=
  16 * Real.exp 1 * Real.sqrt (2 * paramIota1 S A H d ε δ * Lhar S A H (paramK S A H d ε δ) *
    (H : ℝ) ^ 2 / (paramK S A H d ε δ : ℝ))

def Plow (S A H d : ℕ) (ε δ : ℝ) : ℝ :=
  let K := paramK S A H d ε δ
  let ι0 := paramIota0 S A H d ε δ
  let ι1 := paramIota1 S A H d ε δ
  let ι2 := paramIota2 δ
  let Lh := Lhar S A H K
  (2 * Real.exp 1 / (K : ℝ)) *
    (4 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) +
     Lh * (36 * (H : ℝ) ^ 2 * ι1 + 24 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
       26 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
     256 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 +
     8 * Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2) +
     8 * Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
     (H : ℝ) ^ 2 * ι2)

-- Step 1 helper for Lemma 16: count-splitting + Cauchy-Schwarz bound on S_K
lemma sumSK_step1_bound {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ω : Pref S (paramK S A H d ε δ * (H - 1))) :
    let K := paramK S A H d ε δ
    let ι0 := paramIota0 S A H d ε δ
    let ι1 := paramIota1 S A H d ε δ
    let ζ := paramZeta S A H d ε δ
    let Lh := Lhar S A H K
    sumSK hA hd x₁ r ε δ ω ≤
      (2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) +
       Lh * (18 * (H : ℝ) ^ 2 * ι1 + 12 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
         13 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
       2 * (K : ℝ) * (H : ℝ) * (2 + Real.sqrt (2 * ι1)) * ζ) +
      4 * Real.sqrt (ι1 * Lh * empVarSum hA hd x₁ r ε δ ω) := by
  intro K ι0 ι1 ζ Lh
  let SK := sumSK hA hd x₁ r ε δ ω
  let VK := empVarSum hA hd x₁ r ε δ ω
  have hK1 := paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hHpos : (0 : ℝ) < H := by linarith
  have hι0 : 0 < ι0 := paramIota0_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hι1 : 0 < ι1 := paramIota1_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hζ : 0 < ζ := paramZeta_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hVK_nn : 0 ≤ VK := by
    dsimp [VK, empVarSum]
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun h _ => ?_
    dsimp only
    split_ifs
    · exact varP_nonneg (empKernel_nonneg _ _ _ _) _
    · exact le_rfl
  have hsplit := stationary_count_splitting hH hA hd x₁ r ε δ hK1 ω
  have hpt : ∀ (k : Fin K) (h : Fin (H - 1)),
      let pre := episodePrefix ω k.1 (le_of_lt k.2)
      let ep := episodeSlice ω k
      let st := pfucbState hA hd x₁ r ε δ k.1 pre
      let wk := pfucbW hA hd x₁ r ε δ k.1 pre
      let s := epState x₁ ep ⟨h.1, by omega⟩
      let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
      barBeta hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk h s a ≤
        (H : ℝ) * (if st.1 s a < H then (1 : ℝ) else 0) +
        (18 * (H : ℝ) ^ 2 * ι1 + 12 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
          13 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) * (if H ≤ st.1 s a then (1 : ℝ) / (st.1 s a : ℝ) else 0) +
        2 * (2 + Real.sqrt (2 * ι1)) * ζ +
        4 * Real.sqrt ι1 *
          (if H ≤ st.1 s a then
            Real.sqrt (varP (empKernel st.1 st.2 s a)
              (planV hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1))) *
            Real.sqrt ((1 : ℝ) / (st.1 s a : ℝ))
           else 0) := by
    intro k h pre ep st wk s a
    dsimp [barBeta]
    by_cases hlt : st.1 s a < H
    · rw [if_pos hlt, if_pos hlt, if_neg (not_le.mpr hlt), if_neg (not_le.mpr hlt)]
      have h1 : 0 ≤ 2 * (2 + Real.sqrt (2 * ι1)) * ζ := by positivity
      linarith
    · have hge : H ≤ st.1 s a := le_of_not_gt hlt
      rw [if_neg hlt, if_neg hlt, if_pos hge, if_pos hge]
      refine (min_le_right _ _).trans ?_
      dsimp [bTilde]
      have hsqrt_rew : 2 * Real.sqrt (4 * varP (empKernel st.1 st.2 s a)
          (planV hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1)) * ι1 / (st.1 s a : ℝ)) =
          4 * Real.sqrt ι1 *
            (Real.sqrt (varP (empKernel st.1 st.2 s a)
              (planV hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1))) *
            Real.sqrt ((1 : ℝ) / (st.1 s a : ℝ))) := by
        have hvnn := varP_nonneg (empKernel_nonneg st.1 st.2 s a)
          (planV hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1))
        have h4eq : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [show 4 * varP (empKernel st.1 st.2 s a)
              (planV hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1)) * ι1 / (st.1 s a : ℝ) =
            4 * (ι1 * (varP (empKernel st.1 st.2 s a)
              (planV hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1)) *
              ((1 : ℝ) / (st.1 s a : ℝ)))) by ring]
        rw [Real.sqrt_mul (by norm_num), h4eq, Real.sqrt_mul hι1.le, Real.sqrt_mul hvnn]
        ring
      rw [mul_add, mul_add, hsqrt_rew]
      ring_nf; linarith
  have hcs : (∑ k : Fin K, ∑ h : Fin (H - 1),
      let pre := episodePrefix ω k.1 (le_of_lt k.2)
      let ep := episodeSlice ω k
      let st := pfucbState hA hd x₁ r ε δ k.1 pre
      let wk := pfucbW hA hd x₁ r ε δ k.1 pre
      let s := epState x₁ ep ⟨h.1, by omega⟩
      let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
      if H ≤ st.1 s a then
        Real.sqrt (varP (empKernel st.1 st.2 s a)
          (planV hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1))) *
        Real.sqrt ((1 : ℝ) / (st.1 s a : ℝ))
      else 0) ≤ Real.sqrt (VK * Lh) := by
    let f : Fin K × Fin (H - 1) → ℝ := fun kh =>
      let pre := episodePrefix ω kh.1.1 (le_of_lt kh.1.2)
      let ep := episodeSlice ω kh.1
      let st := pfucbState hA hd x₁ r ε δ kh.1.1 pre
      let wk := pfucbW hA hd x₁ r ε δ kh.1.1 pre
      let s := epState x₁ ep ⟨kh.2.1, by omega⟩
      let a := pfucbExplore hA hd x₁ r ε δ kh.1 pre ⟨kh.2.1, by omega⟩ s
      if H ≤ st.1 s a then
        Real.sqrt (varP (empKernel st.1 st.2 s a)
          (planV hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (kh.2.1 + 1)))
      else 0
    let g : Fin K × Fin (H - 1) → ℝ := fun kh =>
      let pre := episodePrefix ω kh.1.1 (le_of_lt kh.1.2)
      let ep := episodeSlice ω kh.1
      let st := pfucbState hA hd x₁ r ε δ kh.1.1 pre
      let s := epState x₁ ep ⟨kh.2.1, by omega⟩
      let a := pfucbExplore hA hd x₁ r ε δ kh.1 pre ⟨kh.2.1, by omega⟩ s
      if H ≤ st.1 s a then Real.sqrt ((1 : ℝ) / (st.1 s a : ℝ)) else 0
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K × Fin (H - 1))) f g
    have hlhs_eq : ∑ kh : Fin K × Fin (H - 1), f kh * g kh =
        ∑ k : Fin K, ∑ h : Fin (H - 1),
          let pre := episodePrefix ω k.1 (le_of_lt k.2)
          let ep := episodeSlice ω k
          let st := pfucbState hA hd x₁ r ε δ k.1 pre
          let wk := pfucbW hA hd x₁ r ε δ k.1 pre
          let s := epState x₁ ep ⟨h.1, by omega⟩
          let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
          if H ≤ st.1 s a then
            Real.sqrt (varP (empKernel st.1 st.2 s a)
              (planV hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1))) *
            Real.sqrt ((1 : ℝ) / (st.1 s a : ℝ))
          else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
      dsimp [f, g]; split_ifs <;> ring
    have hf2 : ∑ kh : Fin K × Fin (H - 1), (f kh) ^ 2 = VK := by
      rw [Fintype.sum_prod_type]
      dsimp [VK, empVarSum, f]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
      split_ifs
      · exact Real.sq_sqrt (varP_nonneg (empKernel_nonneg _ _ _ _) _)
      · ring
    have hg2 : ∑ kh : Fin K × Fin (H - 1), (g kh) ^ 2 ≤ Lh := by
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_).trans_le hsplit.2
      dsimp [g]
      split_ifs
      · exact Real.sq_sqrt (by positivity)
      · ring
    rw [hlhs_eq, hf2] at hcs2
    have hsq : (∑ k : Fin K, ∑ h : Fin (H - 1),
        let pre := episodePrefix ω k.1 (le_of_lt k.2)
        let ep := episodeSlice ω k
        let st := pfucbState hA hd x₁ r ε δ k.1 pre
        let wk := pfucbW hA hd x₁ r ε δ k.1 pre
        let s := epState x₁ ep ⟨h.1, by omega⟩
        let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
        if H ≤ st.1 s a then
          Real.sqrt (varP (empKernel st.1 st.2 s a)
            (planV hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1))) *
          Real.sqrt ((1 : ℝ) / (st.1 s a : ℝ))
        else 0) ^ 2 ≤ VK * Lh :=
      hcs2.trans (mul_le_mul_of_nonneg_left hg2 hVK_nn)
    have hnn : 0 ≤ ∑ k : Fin K, ∑ h : Fin (H - 1),
        let pre := episodePrefix ω k.1 (le_of_lt k.2)
        let ep := episodeSlice ω k
        let st := pfucbState hA hd x₁ r ε δ k.1 pre
        let wk := pfucbW hA hd x₁ r ε δ k.1 pre
        let s := epState x₁ ep ⟨h.1, by omega⟩
        let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
        if H ≤ st.1 s a then
          Real.sqrt (varP (empKernel st.1 st.2 s a)
            (planV hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1))) *
          Real.sqrt ((1 : ℝ) / (st.1 s a : ℝ))
        else 0 :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun h _ => by
        dsimp only; split_ifs <;> positivity
    calc _ = Real.sqrt ((_) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (VK * Lh) := Real.sqrt_le_sqrt hsq
  have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    Finset.sum_le_sum (s := Finset.univ) fun h (_ : h ∈ Finset.univ) => hpt k h
  have hSK_def : SK = ∑ k : Fin K, ∑ h : Fin (H - 1),
      let pre := episodePrefix ω k.1 (le_of_lt k.2)
      let ep := episodeSlice ω k
      let st := pfucbState hA hd x₁ r ε δ k.1 pre
      let wk := pfucbW hA hd x₁ r ε δ k.1 pre
      let s := epState x₁ ep ⟨h.1, by omega⟩
      let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
      barBeta hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk h s a := rfl
  rw [← hSK_def] at hsum_all
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  have hconst_sum : 2 * (2 + Real.sqrt (2 * ι1)) * (∑ _k : Fin K, ∑ _h : Fin (H - 1), ζ) ≤
      2 * (K : ℝ) * (H : ℝ) * (2 + Real.sqrt (2 * ι1)) * ζ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hHm1 : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
    have hfac : 0 ≤ (K : ℝ) * (2 * (2 + Real.sqrt (2 * ι1)) * ζ) := by positivity
    nlinarith
  have hsmall : (H : ℝ) * (∑ k : Fin K, ∑ h : Fin (H - 1),
      let pre := episodePrefix ω k.1 (le_of_lt k.2)
      let ep := episodeSlice ω k
      let st := pfucbState hA hd x₁ r ε δ k.1 pre
      let s := epState x₁ ep ⟨h.1, by omega⟩
      let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
      if st.1 s a < H then (1 : ℝ) else 0) ≤ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsplit.1 hHpos.le; linarith
  have hlarge : (18 * (H : ℝ) ^ 2 * ι1 + 12 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
      13 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) *
      (∑ k : Fin K, ∑ h : Fin (H - 1),
        let pre := episodePrefix ω k.1 (le_of_lt k.2)
        let ep := episodeSlice ω k
        let st := pfucbState hA hd x₁ r ε δ k.1 pre
        let s := epState x₁ ep ⟨h.1, by omega⟩
        let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
        if H ≤ st.1 s a then (1 : ℝ) / (st.1 s a : ℝ) else 0) ≤
      Lh * (18 * (H : ℝ) ^ 2 * ι1 + 12 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
        13 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) := by
    have hfac : 0 ≤ 18 * (H : ℝ) ^ 2 * ι1 + 12 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
        13 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 := by positivity
    have := mul_le_mul_of_nonneg_left hsplit.2 hfac; linarith
  have hcs_scaled : 4 * Real.sqrt ι1 * (∑ k : Fin K, ∑ h : Fin (H - 1),
      let pre := episodePrefix ω k.1 (le_of_lt k.2)
      let ep := episodeSlice ω k
      let st := pfucbState hA hd x₁ r ε δ k.1 pre
      let wk := pfucbW hA hd x₁ r ε δ k.1 pre
      let s := epState x₁ ep ⟨h.1, by omega⟩
      let a := pfucbExplore hA hd x₁ r ε δ k pre ⟨h.1, by omega⟩ s
      if H ≤ st.1 s a then
        Real.sqrt (varP (empKernel st.1 st.2 s a)
          (planV hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) wk (h.1 + 1))) *
        Real.sqrt ((1 : ℝ) / (st.1 s a : ℝ))
      else 0) ≤ 4 * Real.sqrt (ι1 * Lh * VK) := by
    have h1 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 4 * Real.sqrt ι1 by positivity)
    have h2 : 4 * Real.sqrt ι1 * Real.sqrt (VK * Lh) = 4 * Real.sqrt (ι1 * Lh * VK) := by
      rw [mul_assoc, ← Real.sqrt_mul hι1.le]; congr 2; ring
    linarith
  linarith [hsum_all, hsmall, hlarge, hconst_sum, hcs_scaled]

-- Lemma 16: Self-Bounding Resolution for (1/K) ∑ U_0^k(x₁; w^k) on GoodEvent
theorem self_bounding_resolution {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ω : Pref S (paramK S A H d ε δ * (H - 1))}
    (hE : GoodEvent hA hd P x₁ r ε δ ω) :
    (1 / (paramK S A H d ε δ : ℝ)) * (∑ k : Fin (paramK S A H d ε δ),
      let pre := episodePrefix ω k.1 (le_of_lt k.2)
      let st := pfucbState hA hd x₁ r ε δ k.1 pre
      planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
        st.1 (empKernel st.1 st.2) (pfucbW hA hd x₁ r ε δ k.1 pre) 0 x₁) ≤
    Pzeta S A H d ε δ + Plead S A H d ε δ + Plow S A H d ε δ := by
  let K := paramK S A H d ε δ
  let ι0 := paramIota0 S A H d ε δ
  let ι1 := paramIota1 S A H d ε δ
  let ι2 := paramIota2 δ
  let ζ := paramZeta S A H d ε δ
  let Lh := Lhar S A H K
  let SK := sumSK hA hd x₁ r ε δ ω
  let VK := empVarSum hA hd x₁ r ε δ ω
  have hK1 := paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hHpos : (0 : ℝ) < H := by linarith
  have hι0 : 0 < ι0 := paramIota0_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hι1 : 0 < ι1 := paramIota1_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hι2 : 0 < ι2 := paramIota2_pos hδ0 hδ1
  have hζ : 0 < ζ := paramZeta_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hLh_nn : 0 ≤ Lh := by
    dsimp [Lh, Lhar]
    have hKH1 : (1 : ℝ) ≤ (K : ℝ) * (H : ℝ) := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      nlinarith
    have hlog : 0 ≤ Real.log ((K : ℝ) * (H : ℝ)) := Real.log_nonneg hKH1
    positivity
  have hSK_nn : 0 ≤ SK := by
    dsimp [SK, sumSK, epX]
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun h _ => ?_
    dsimp [barBeta]; split_ifs
    · positivity
    · refine le_min hHpos.le ?_
      have hb := bTilde_nonneg H hι0.le hι1.le hζ.le
        (pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))).1
        (empKernel (pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))).1
          (pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))).2)
        (planV hA r ι0 ι1 ζ (pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))).1
          (empKernel (pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))).1
            (pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))).2)
          (pfucbW hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))) (h.1 + 1))
        (epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩)
        (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) ⟨h.1, by omega⟩
          (epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩))
      have h2 : 0 ≤ 13 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 /
          ((pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))).1
            (epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩)
            (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)) ⟨h.1, by omega⟩
              (epState x₁ (episodeSlice ω k) ⟨h.1, by omega⟩)) : ℝ) := by positivity
      linarith
  let Tlow : ℝ := 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) +
    Lh * (18 * (H : ℝ) ^ 2 * ι1 + 12 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
      13 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
    2 * (K : ℝ) * (H : ℝ) * (2 + Real.sqrt (2 * ι1)) * ζ
  -- Step 1: Split S_K into small counts + large counts + Cauchy-Schwarz on √Var
  have hSK_step1 : SK ≤ Tlow + 4 * Real.sqrt (ι1 * Lh * VK) :=
    sumSK_step1_bound hS hA hH hd x₁ r hε0 hε1 hδ0 hδ1 ω
  -- Step 2: Plug Lemma 15 into 4√(ι1 Lh VK), apply √(a+b+c+d) ≤ √a+√b+√c+√d and AM-GM
  have h15 := empirical_variance_sum_bound hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1 hE
  have hsqrt_VK : Real.sqrt (ι1 * Lh * VK) ≤
      Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 * (K : ℝ)) +
      Real.sqrt (16 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 * SK) +
      Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2) +
      Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) := by
    have hmul : ι1 * Lh * VK ≤
        2 * ι1 * Lh * (H : ℝ) ^ 2 * (K : ℝ) +
        16 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 * SK +
        58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2 +
        2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 := by
      have := mul_le_mul_of_nonneg_left h15 (show 0 ≤ ι1 * Lh by positivity)
      linarith
    exact (Real.sqrt_le_sqrt hmul).trans
      (sqrt_add4_le (by positivity) (by positivity) (by positivity) (by positivity))
  have hamgm : 4 * Real.sqrt (16 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 * SK) ≤
      (1 / 2) * SK + 128 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 := by
    have hgm := am_gm_sqrt (show 0 ≤ (1 / 2) * SK by positivity)
      (show 0 ≤ 128 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 by positivity)
    have heq : 4 * Real.sqrt (16 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 * SK) =
        2 * Real.sqrt ((1 / 2) * SK * (128 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2)) := by
      have h2mul : ∀ {x : ℝ}, 0 ≤ x → 2 * Real.sqrt x = Real.sqrt (4 * x) := fun {x} _ => by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
      congr 1
      rw [h2mul (by positivity)]
      congr 1; ring
    linarith [hgm, heq]
  have hSK_closed : SK ≤
      2 * Tlow + 8 * Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 * (K : ℝ)) +
      256 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 +
      8 * Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2) +
      8 * Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) := by
    linarith [hSK_step1, hsqrt_VK, hamgm]
  -- Step 3: ∑ U_0^k(x₁; w^k) ≤ e ∑ E[X_k] ≤ 2 e S_K + 2 e H² ι2, then divide by K
  have hsumU : (∑ k : Fin K,
      let pre := episodePrefix ω k.1 (le_of_lt k.2)
      let st := pfucbState hA hd x₁ r ε δ k.1 pre
      planU hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) (pfucbW hA hd x₁ r ε δ k.1 pre) 0 x₁) ≤
      2 * Real.exp 1 * SK + 2 * Real.exp 1 * (H : ℝ) ^ 2 * ι2 := by
    have h1 : (∑ k : Fin K,
        let pre := episodePrefix ω k.1 (le_of_lt k.2)
        let st := pfucbState hA hd x₁ r ε δ k.1 pre
        planU hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) (pfucbW hA hd x₁ r ε δ k.1 pre) 0 x₁) ≤
        Real.exp 1 * ∑ k : Fin K,
          epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
            (epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ =>
        (true_kernel_unrolling hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1 hE.2.1 k).1
    have hE3a' : ∑ k : Fin K,
          epExpect P x₁ (pfucbExplore hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2)))
            (epX hA hd x₁ r ε δ k (episodePrefix ω k.1 (le_of_lt k.2))) ≤
        2 * SK + 2 * (H : ℝ) ^ 2 * ι2 := hE.2.2.1
    have h2 := mul_le_mul_of_nonneg_left hE3a' (Real.exp_pos 1).le
    linarith [h1, h2]
  have hmul_SK := mul_le_mul_of_nonneg_left hSK_closed (show 0 ≤ 2 * Real.exp 1 by positivity)
  have hU_tot : (∑ k : Fin K,
      let pre := episodePrefix ω k.1 (le_of_lt k.2)
      let st := pfucbState hA hd x₁ r ε δ k.1 pre
      planU hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) (pfucbW hA hd x₁ r ε δ k.1 pre) 0 x₁) ≤
      (K : ℝ) * (Pzeta S A H d ε δ + Plead S A H d ε δ + Plow S A H d ε δ) := by
    have hlead_eq : (K : ℝ) * Plead S A H d ε δ =
        16 * Real.exp 1 * Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 * (K : ℝ)) := by
      dsimp [Plead, ι1, Lh, K]
      have hsq : (K : ℝ) * Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 / (K : ℝ)) =
          Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 * (K : ℝ)) := by
        rw [show (K : ℝ) * Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 / (K : ℝ)) =
              Real.sqrt ((K : ℝ) ^ 2) * Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 / (K : ℝ)) from
            congrArg (· * _) (Real.sqrt_sq hKpos.le).symm,
          ← Real.sqrt_mul (sq_nonneg _)]
        congr 1
        calc (K : ℝ) ^ 2 * (2 * ι1 * Lh * (H : ℝ) ^ 2 / (K : ℝ))
            = ((K : ℝ) / (K : ℝ)) * (2 * ι1 * Lh * (H : ℝ) ^ 2 * (K : ℝ)) := by ring
          _ = 2 * ι1 * Lh * (H : ℝ) ^ 2 * (K : ℝ) := by rw [div_self hKpos.ne', one_mul]
      calc (K : ℝ) * (16 * Real.exp 1 * Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 / (K : ℝ)))
          = 16 * Real.exp 1 * ((K : ℝ) * Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 / (K : ℝ))) := by ring
        _ = 16 * Real.exp 1 * Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 * (K : ℝ)) := by rw [hsq]
    have hlow_eq : (K : ℝ) * Plow S A H d ε δ =
        2 * Real.exp 1 *
          (4 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) +
           Lh * (36 * (H : ℝ) ^ 2 * ι1 + 24 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
             26 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
           256 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 +
           8 * Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2) +
           8 * Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
           (H : ℝ) ^ 2 * ι2) := by
      dsimp only [Plow]
      calc (K : ℝ) * ((2 * Real.exp 1 / (K : ℝ)) *
              (4 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) +
               Lh * (36 * (H : ℝ) ^ 2 * ι1 + 24 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
                 26 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
               256 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 +
               8 * Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2) +
               8 * Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
               (H : ℝ) ^ 2 * ι2))
          = ((K : ℝ) / (K : ℝ)) * (2 * Real.exp 1 *
              (4 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) +
               Lh * (36 * (H : ℝ) ^ 2 * ι1 + 24 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
                 26 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
               256 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 +
               8 * Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2) +
               8 * Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
               (H : ℝ) ^ 2 * ι2)) := by ring
        _ = 2 * Real.exp 1 *
              (4 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) +
               Lh * (36 * (H : ℝ) ^ 2 * ι1 + 24 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
                 26 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
               256 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 +
               8 * Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2) +
               8 * Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
               (H : ℝ) ^ 2 * ι2) := by rw [div_self hKpos.ne', one_mul]
    have hzeta_eq : (K : ℝ) * Pzeta S A H d ε δ =
        2 * Real.exp 1 * (2 * (2 * (K : ℝ) * (H : ℝ) * (2 + Real.sqrt (2 * ι1)) * ζ)) := by
      dsimp only [Pzeta]; ring
    rw [mul_add, mul_add, hlead_eq, hlow_eq, hzeta_eq]
    have hclose : ∀ (SU sk : ℝ),
        SU ≤ 2 * Real.exp 1 * sk + 2 * Real.exp 1 * (H : ℝ) ^ 2 * ι2 →
        2 * Real.exp 1 * sk ≤ 2 * Real.exp 1 *
          (2 * (2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) +
             Lh * (18 * (H : ℝ) ^ 2 * ι1 + 12 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
               13 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
             2 * (K : ℝ) * (H : ℝ) * (2 + Real.sqrt (2 * ι1)) * ζ) +
           8 * Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 * (K : ℝ)) +
           256 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 +
           8 * Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2) +
           8 * Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0)) →
        SU ≤ 2 * Real.exp 1 * (2 * (2 * (K : ℝ) * (H : ℝ) * (2 + Real.sqrt (2 * ι1)) * ζ)) +
          16 * Real.exp 1 * Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 * (K : ℝ)) +
          2 * Real.exp 1 *
            (4 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) +
             Lh * (36 * (H : ℝ) ^ 2 * ι1 + 24 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
               26 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
             256 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 +
             8 * Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2) +
             8 * Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
             (H : ℝ) ^ 2 * ι2) := by
      intro SU sk h1 h2; linarith
    exact hclose _ SK hsumU hmul_SK
  rw [one_div_mul_eq_div, div_le_iff₀ hKpos]
  calc (∑ k : Fin K,
        let pre := episodePrefix ω k.1 (le_of_lt k.2)
        let st := pfucbState hA hd x₁ r ε δ k.1 pre
        planU hA r ι0 ι1 ζ st.1 (empKernel st.1 st.2) (pfucbW hA hd x₁ r ε δ k.1 pre) 0 x₁)
      ≤ (K : ℝ) * (Pzeta S A H d ε δ + Plead S A H d ε δ + Plow S A H d ε δ) := hU_tot
    _ = (Pzeta S A H d ε δ + Plead S A H d ε δ + Plow S A H d ε δ) * (K : ℝ) := mul_comm _ _

-- ============================================================================
-- Section 12: Logarithmic Inversion (Lemma 17) and Parameter Relations
-- ============================================================================

lemma log_le_div_exp_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

lemma log_37_lt_four : Real.log 37 < 4 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 37)]
  have h1 : (2.71 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
    pow_lt_pow_left₀ exp_one_gt (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at h1
  norm_num at h1
  linarith

-- Lemma 17 (part 1): For every M ≥ e, log(37 M (log M)^2) < 6 log M
lemma log_inversion {M : ℝ} (hM : Real.exp 1 ≤ M) :
    Real.log (37 * M * (Real.log M) ^ 2) < 6 * Real.log M := by
  have hMpos : 0 < M := lt_of_lt_of_le (Real.exp_pos 1) hM
  have ht1 : 1 ≤ Real.log M := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hM
  have htpos : 0 < Real.log M := by linarith
  have hsplit : Real.log (37 * M * (Real.log M) ^ 2) =
      Real.log 37 + Real.log M + 2 * Real.log (Real.log M) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hMpos.ne', Real.log_pow]
    push_cast; ring
  rw [hsplit]
  have hlogt : Real.log (Real.log M) ≤ Real.log M / Real.exp 1 := log_le_div_exp_one htpos
  have hdiv : 2 / Real.exp 1 < 3 / 4 := by
    rw [div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    linarith [exp_one_gt]
  have h2logt : 2 * Real.log (Real.log M) < (3 / 4) * Real.log M := by
    have h1 : 2 * Real.log (Real.log M) ≤ (2 / Real.exp 1) * Real.log M := by
      have := mul_le_mul_of_nonneg_left hlogt (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show 2 * (Real.log M / Real.exp 1) = (2 / Real.exp 1) * Real.log M by ring]
    have h2 : (2 / Real.exp 1) * Real.log M < (3 / 4) * Real.log M :=
      mul_lt_mul_of_pos_right hdiv htpos
    linarith
  have h37 : Real.log 37 < 4 * Real.log M := by linarith [log_37_lt_four]
  linarith

-- Lemma 17 (part 2): Applied to K = paramK S A H d ε δ
lemma paramK_bounds {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let W := paramW S A H d ε
    let B0 := paramB0 S A H d ε δ
    let K := paramK S A H d ε δ
    (K : ℝ) ≤ 37 * W * (Real.log (W * B0)) ^ 2 ∧
    Real.log (B0 * (K : ℝ)) < 6 * Real.log (W * B0) ∧
    W * (Real.log (B0 * (K : ℝ))) ^ 2 < (K : ℝ) := by
  intro W B0 K
  have hW := paramW_ge hS hA hH hd hε0 hε1
  have hB := paramB0_ge hS hA hH hd hε0 hε1 hδ0 hδ1
  have hWB := paramWB0_ge_exp1 hS hA hH hd hε0 hε1 hδ0 hδ1
  have hK1 := paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1
  have hKr1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hlogWB : 1 ≤ Real.log (W * B0) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hWB
  have hWlog2 : 1 ≤ W * (Real.log (W * B0)) ^ 2 := by
    have hsq : 1 ≤ (Real.log (W * B0)) ^ 2 := by nlinarith
    nlinarith
  have hK_le : (K : ℝ) ≤ 37 * W * (Real.log (W * B0)) ^ 2 := by
    have hceil : (K : ℝ) < 36 * W * (Real.log (W * B0)) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hK_ge : 36 * W * (Real.log (W * B0)) ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hlog_lt : Real.log (B0 * (K : ℝ)) < 6 * Real.log (W * B0) := by
    have hBK_le : B0 * (K : ℝ) ≤ 37 * (W * B0) * (Real.log (W * B0)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hK_le (by linarith : 0 ≤ B0)
      linarith
    have h1 : Real.log (B0 * (K : ℝ)) ≤ Real.log (37 * (W * B0) * (Real.log (W * B0)) ^ 2) :=
      Real.log_le_log (by positivity) hBK_le
    exact lt_of_le_of_lt h1 (log_inversion hWB)
  have hW_lt_K : W * (Real.log (B0 * (K : ℝ))) ^ 2 < (K : ℝ) := by
    have hlogBK_nn : 0 ≤ Real.log (B0 * (K : ℝ)) :=
      Real.log_nonneg (by nlinarith)
    have hsq : (Real.log (B0 * (K : ℝ))) ^ 2 < (6 * Real.log (W * B0)) ^ 2 :=
      pow_lt_pow_left₀ hlog_lt hlogBK_nn (by norm_num)
    have hmul : W * (Real.log (B0 * (K : ℝ))) ^ 2 < W * (6 * Real.log (W * B0)) ^ 2 :=
      mul_lt_mul_of_pos_left hsq (by linarith)
    linarith
  exact ⟨hK_le, hlog_lt, hW_lt_K⟩

-- Common logarithmic upper bound Γ
def paramGamma (S A H d : ℕ) (ε δ : ℝ) : ℝ :=
  Real.log (8 * (S : ℝ) ^ 2 * (A : ℝ) * (paramK S A H d ε δ : ℝ) * (H : ℝ) ^ 2 / δ) +
    Real.log ((d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ + 2)

-- Step 1 of Theorem 1: Relations among Γ, ι0, ι1, ι2, Lhar, K, Q, W, B0
lemma paramGamma_relations {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Γ := paramGamma S A H d ε δ
    let K := paramK S A H d ε δ
    let W := paramW S A H d ε
    let B0 := paramB0 S A H d ε δ
    let Q := paramQ S A H d ε δ
    1 ≤ Γ ∧
    paramIota0 S A H d ε δ ≤ Γ ∧
    paramIota2 δ ≤ Γ ∧
    Lhar S A H K ≤ 2 * (S : ℝ) * (A : ℝ) * Γ ∧
    paramIota1 S A H d ε δ ≤ ((min d S : ℕ) : ℝ) * Γ ∧
    Γ < Real.log (B0 * (K : ℝ)) ∧
    Γ < 6 * Real.log (W * B0) ∧
    W * Γ ^ 2 < (K : ℝ) ∧
    Real.log (W * B0) ≤ 7 * Real.log Q := by
  intro Γ K W B0 Q
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK1 := paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hζ := paramZeta_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hS2 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := one_le_pow₀ hSr
  have hH2 : (4 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hHr]
  have hSA : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith only [hSr, hAr]
  have hS2A : (1 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) := by nlinarith only [hS2, hAr]
  have hS2AK : (1 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) := by nlinarith only [hS2A, hKr]
  have hS2AKH2 : (4 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 := by
    nlinarith only [hS2AK, hH2]
  have hbig : 32 ≤ 8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith only [hS2AKH2, hδ0, hδ1]
  have hlog1_ge1 : 1 ≤ Real.log (8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith only [hbig, exp_one_lt])
  have hlog2_nn : 0 ≤ Real.log ((d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ + 2) := by
    apply Real.log_nonneg
    have : 0 ≤ (d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ := by positivity
    linarith only [this]
  -- (1) 1 ≤ Γ
  have hΓ1 : 1 ≤ Γ := by dsimp [Γ, paramGamma]; linarith only [hlog1_ge1, hlog2_nn]
  -- (2) ι0 ≤ Γ
  have hι0_le : paramIota0 S A H d ε δ ≤ Γ := by
    dsimp [paramIota0, Γ, paramGamma]
    have harg : 8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) / δ ≤
        8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ := by
      apply div_le_div_of_nonneg_right _ hδ0.le
      have hHle : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hHr]
      exact mul_le_mul_of_nonneg_left hHle (by positivity)
    have hlog := Real.log_le_log (by positivity) harg
    linarith only [hlog, hlog2_nn]
  -- (3) ι2 ≤ Γ
  have hι2_le : paramIota2 δ ≤ Γ := by
    dsimp [paramIota2, Γ, paramGamma]
    have harg : 6 / δ ≤ 8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ := by
      apply div_le_div_of_nonneg_right _ hδ0.le
      linarith only [hS2AKH2]
    have hlog := Real.log_le_log (by positivity) harg
    linarith only [hlog, hlog2_nn]
  -- (4) Lhar ≤ 2 S A Γ
  have hLhar_le : Lhar S A H K ≤ 2 * (S : ℝ) * (A : ℝ) * Γ := by
    dsimp [Lhar]
    have h1log : 1 + Real.log ((K : ℝ) * (H : ℝ)) ≤ Γ := by
      have heq : 1 + Real.log ((K : ℝ) * (H : ℝ)) = Real.log (Real.exp 1 * ((K : ℝ) * (H : ℝ))) := by
        rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      rw [heq]
      dsimp [Γ, paramGamma]
      have harg : Real.exp 1 * ((K : ℝ) * (H : ℝ)) ≤
          8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ := by
        rw [le_div_iff₀ hδ0]
        have he8 : Real.exp 1 * δ ≤ 8 := by nlinarith only [exp_one_lt, hδ0, hδ1]
        have hKH_le : (K : ℝ) * (H : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 := by
          have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) * (H : ℝ) := by nlinarith only [hS2A, hHr]
          have hKH_nn : 0 ≤ (K : ℝ) * (H : ℝ) := by positivity
          calc (K : ℝ) * (H : ℝ) = 1 * ((K : ℝ) * (H : ℝ)) := by ring
            _ ≤ ((S : ℝ) ^ 2 * (A : ℝ) * (H : ℝ)) * ((K : ℝ) * (H : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 hKH_nn
            _ = (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 := by ring
        calc Real.exp 1 * ((K : ℝ) * (H : ℝ)) * δ
            = (Real.exp 1 * δ) * ((K : ℝ) * (H : ℝ)) := by ring
          _ ≤ 8 * ((S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2) :=
            mul_le_mul he8 hKH_le (by positivity) (by norm_num)
          _ = 8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 := by ring
      have hlog := Real.log_le_log (by positivity) harg
      linarith only [hlog, hlog2_nn]
    have h2SA : 0 ≤ 2 * (S : ℝ) * (A : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left h1log h2SA
  -- (5) ι1 ≤ min{d, S} * Γ
  have hι1_le : paramIota1 S A H d ε δ ≤ ((min d S : ℕ) : ℝ) * Γ := by
    dsimp [paramIota1, Γ, paramGamma]
    split_ifs with hds
    · have hmin : ((min d S : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast min_eq_left hds
      rw [hmin]
      have hlog1 : Real.log (8 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ) ≤
          Real.log (8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ) := by
        apply Real.log_le_log (by positivity)
        apply div_le_div_of_nonneg_right _ hδ0.le
        have hSle : (S : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith only [hSr]
        have hfac : 0 ≤ 8 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 := by positivity
        have hm := mul_le_mul_of_nonneg_right hSle hfac
        linarith only [hm]
      have hmw : (paramMw S A H d ε δ : ℝ) + 1 ≤ (d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ + 2 := by
        dsimp [paramMw]
        have hc := Nat.ceil_lt_add_one (show 0 ≤ (d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ by positivity)
        linarith only [hc]
      have hlog2 : Real.log ((paramMw S A H d ε δ : ℝ) + 1) ≤
          Real.log ((d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ + 2) :=
        Real.log_le_log (by positivity) hmw
      have h1d : Real.log (8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ) ≤
          (d : ℝ) * Real.log (8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ) := by
        nlinarith only [hlog1_ge1, hdr]
      have h2d := mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ d by positivity)
      linarith only [hlog1, h1d, h2d]
    · have hmin : ((min d S : ℕ) : ℝ) = (S : ℝ) := by exact_mod_cast min_eq_right (le_of_not_ge hds)
      rw [hmin]
      have hlog1 : Real.log (8 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (H : ℝ) / δ) ≤
          Real.log (8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ) := by
        apply Real.log_le_log (by positivity)
        apply div_le_div_of_nonneg_right _ hδ0.le
        have hSH : (S : ℝ) * (H : ℝ) ≤ (S : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
          have h1 : (S : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith only [hSr]
          have h2 : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hHr]
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        have hfac : 0 ≤ 8 * (A : ℝ) * (K : ℝ) := by positivity
        have hm := mul_le_mul_of_nonneg_right hSH hfac
        linarith only [hm]
      have hmv : (paramMv S A H d ε δ : ℝ) + 1 ≤ (d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ + 2 := by
        dsimp [paramMv]
        have hc := Nat.ceil_lt_add_one (show 0 ≤ (H : ℝ) / paramZeta S A H d ε δ by positivity)
        have hH_le_dH : (H : ℝ) / paramZeta S A H d ε δ ≤ (d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ := by
          apply div_le_div_of_nonneg_right _ hζ.le
          nlinarith only [hdr, hHr]
        linarith only [hc, hH_le_dH]
      have hlog2 : Real.log ((paramMv S A H d ε δ : ℝ) + 1) ≤
          Real.log ((d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ + 2) :=
        Real.log_le_log (by positivity) hmv
      have h1S : Real.log (8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ) ≤
          (S : ℝ) * Real.log (8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ) := by
        nlinarith only [hlog1_ge1, hSr]
      have h2S := mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ S by positivity)
      linarith only [hlog1, h1S, h2S]
  -- (6) Γ < log(B0 * K)
  have hΓ_lt_BK : Γ < Real.log (B0 * (K : ℝ)) := by
    dsimp [Γ, paramGamma]
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_lt_log (by positivity)
    have hdHz : (d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ =
        10000 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * (d : ℝ) ^ 2 / (ε ^ 2 * δ) := by
      dsimp [paramZeta, paramQ]
      have hHne : (H : ℝ) ≠ 0 := by linarith only [hHr]
      field_simp [hHne, hε0.ne', hδ0.ne']
    have h2_le : (2 : ℝ) ≤ (d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ := by
      rw [hdHz, le_div_iff₀ (by positivity)]
      have hH3 : (8 : ℝ) ≤ (H : ℝ) ^ 3 := by
        have : (2 : ℝ) ^ 3 ≤ (H : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hHr 3
        norm_num at this; exact this
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hdr
      have hden : ε ^ 2 * δ < 1 := by
        have hε2 : ε ^ 2 < 1 := by nlinarith only [hε0, hε1]
        nlinarith only [hε2, hδ0, hδ1, sq_nonneg ε]
      have hp1 : (8 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 := by nlinarith only [hSA, hH3]
      have hp2 : (8 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * (d : ℝ) ^ 2 := by nlinarith only [hp1, hd2]
      nlinarith only [hp2, hden]
    have hplus2 : (d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ + 2 ≤
        20000 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * (d : ℝ) ^ 2 / (ε ^ 2 * δ) := by
      have hr : 2 * (10000 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * (d : ℝ) ^ 2 / (ε ^ 2 * δ)) =
          20000 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * (d : ℝ) ^ 2 / (ε ^ 2 * δ) := by ring
      linarith only [hdHz, h2_le, hr]
    have hprod_le : (8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ) *
        ((d : ℝ) * (H : ℝ) / paramZeta S A H d ε δ + 2) ≤
        160000 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (d : ℝ) ^ 2 / (ε ^ 2 * δ ^ 2) * (K : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hplus2
        (show 0 ≤ 8 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * (H : ℝ) ^ 2 / δ by positivity)
      refine hm.trans_eq ?_
      ring
    have hlt_B0 : 160000 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (d : ℝ) ^ 2 / (ε ^ 2 * δ ^ 2) * (K : ℝ) <
        B0 * (K : ℝ) := by
      dsimp [B0, paramB0]
      have hpos : 0 < (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (d : ℝ) ^ 2 / (ε ^ 2 * δ ^ 2) * (K : ℝ) := by
        positivity
      have hr1 : 160000 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (d : ℝ) ^ 2 / (ε ^ 2 * δ ^ 2) * (K : ℝ) =
          160000 * ((S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (d : ℝ) ^ 2 / (ε ^ 2 * δ ^ 2) * (K : ℝ)) := by ring
      have hr2 : 200000 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (d : ℝ) ^ 2 / (ε ^ 2 * δ ^ 2) * (K : ℝ) =
          200000 * ((S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (d : ℝ) ^ 2 / (ε ^ 2 * δ ^ 2) * (K : ℝ)) := by ring
      linarith only [hpos, hr1, hr2]
    exact lt_of_le_of_lt hprod_le hlt_B0
  -- (7)-(8) Γ < 6 log(W B0) and W Γ^2 < K from Lemma 17
  have h17 := paramK_bounds hS hA hH hd hε0 hε1 hδ0 hδ1
  have hΓ_lt_6 : Γ < 6 * Real.log (W * B0) := lt_trans hΓ_lt_BK h17.2.1
  have hWΓ2_lt_K : W * Γ ^ 2 < (K : ℝ) := by
    have hsq : Γ ^ 2 < (Real.log (B0 * (K : ℝ))) ^ 2 :=
      pow_lt_pow_left₀ hΓ_lt_BK (by linarith only [hΓ1]) (by norm_num)
    have hWpos : 0 < W := lt_of_lt_of_le (by norm_num) (paramW_ge hS hA hH hd hε0 hε1)
    have hm := mul_lt_mul_of_pos_left hsq hWpos
    exact lt_trans hm h17.2.2
  -- (9) log(W * B0) ≤ 7 log Q
  have hWB_le_Q7 : Real.log (W * B0) ≤ 7 * Real.log Q := by
    have hW_le : W ≤ 360000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε ^ 2 := by
      dsimp [W, paramW]
      have hminS : ((min d S : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast min_le_right d S
      have h1 : 300000 * ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2 ≤
          300000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
        have hfac : 0 ≤ 300000 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) := by positivity
        have hm := mul_le_mul_of_nonneg_right hminS hfac
        linarith only [hm]
      have h2 : 60000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε ≤
          60000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε ^ 2 := by
        rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]
        have hε2 : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
        exact mul_le_mul_of_nonneg_left hε2 (by positivity)
      have hr : 300000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε ^ 2 +
          60000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε ^ 2 =
          360000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε ^ 2 := by ring
      linarith only [h1, h2, hr]
    have hWB_le : W * B0 ≤ Q ^ 7 := by
      have hBpos : 0 ≤ B0 := by linarith [paramB0_ge hS hA hH hd hε0 hε1 hδ0 hδ1]
      have h1 : W * B0 ≤ (360000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε ^ 2) * B0 :=
        mul_le_mul_of_nonneg_right hW_le hBpos
      have h2 : (360000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε ^ 2) * B0 =
          72000000000 * (S : ℝ) ^ 5 * (A : ℝ) ^ 3 * (H : ℝ) ^ 7 * (d : ℝ) ^ 2 / (ε ^ 4 * δ ^ 2) := by
        dsimp [B0, paramB0]; ring
      have h3 : Q ^ 7 =
          (10000 : ℝ) ^ 7 * (S : ℝ) ^ 7 * (A : ℝ) ^ 7 * (H : ℝ) ^ 7 * (d : ℝ) ^ 7 / (ε ^ 7 * δ ^ 7) := by
        dsimp [Q, paramQ]; ring
      have hnum : 72000000000 * (S : ℝ) ^ 5 * (A : ℝ) ^ 3 * (H : ℝ) ^ 7 * (d : ℝ) ^ 2 ≤
          (10000 : ℝ) ^ 7 * (S : ℝ) ^ 7 * (A : ℝ) ^ 7 * (H : ℝ) ^ 7 * (d : ℝ) ^ 7 := by
        have hS57 : (S : ℝ) ^ 5 ≤ (S : ℝ) ^ 7 := pow_le_pow_right₀ hSr (by norm_num)
        have hA37 : (A : ℝ) ^ 3 ≤ (A : ℝ) ^ 7 := pow_le_pow_right₀ hAr (by norm_num)
        have hd27 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 7 := pow_le_pow_right₀ hdr (by norm_num)
        have hc : (72000000000 : ℝ) ≤ (10000 : ℝ) ^ 7 := by norm_num
        have hp1 : 72000000000 * (S : ℝ) ^ 5 ≤ (10000 : ℝ) ^ 7 * (S : ℝ) ^ 7 :=
          mul_le_mul hc hS57 (by positivity) (by positivity)
        have hp2 : 72000000000 * (S : ℝ) ^ 5 * (A : ℝ) ^ 3 ≤
            (10000 : ℝ) ^ 7 * (S : ℝ) ^ 7 * (A : ℝ) ^ 7 :=
          mul_le_mul hp1 hA37 (by positivity) (by positivity)
        have hp3 : 72000000000 * (S : ℝ) ^ 5 * (A : ℝ) ^ 3 * (H : ℝ) ^ 7 ≤
            (10000 : ℝ) ^ 7 * (S : ℝ) ^ 7 * (A : ℝ) ^ 7 * (H : ℝ) ^ 7 :=
          mul_le_mul_of_nonneg_right hp2 (by positivity)
        exact mul_le_mul hp3 hd27 (by positivity) (by positivity)
      have hden : ε ^ 7 * δ ^ 7 ≤ ε ^ 4 * δ ^ 2 := by
        have hε74 : ε ^ 7 ≤ ε ^ 4 := pow_le_pow_of_le_one hε0.le hε1.le (by norm_num)
        have hδ72 : δ ^ 7 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ0.le hδ1.le (by norm_num)
        exact mul_le_mul hε74 hδ72 (by positivity) (by positivity)
      have hdiv : 72000000000 * (S : ℝ) ^ 5 * (A : ℝ) ^ 3 * (H : ℝ) ^ 7 * (d : ℝ) ^ 2 / (ε ^ 4 * δ ^ 2) ≤
          (10000 : ℝ) ^ 7 * (S : ℝ) ^ 7 * (A : ℝ) ^ 7 * (H : ℝ) ^ 7 * (d : ℝ) ^ 7 / (ε ^ 7 * δ ^ 7) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      rw [h3]; exact h1.trans (h2.le.trans hdiv)
    have hlog := Real.log_le_log (by
      have := paramWB0_ge_exp1 hS hA hH hd hε0 hε1 hδ0 hδ1
      exact lt_of_lt_of_le (Real.exp_pos 1) this) hWB_le
    rw [Real.log_pow] at hlog
    push_cast at hlog
    exact hlog
  exact ⟨hΓ1, hι0_le, hι2_le, hLhar_le, hι1_le, hΓ_lt_BK, hΓ_lt_6, hWΓ2_lt_K, hWB_le_Q7⟩

-- Explicit episode complexity bound (Step 2 of Theorem 1)
def explicitEpisodeBound (S A H d : ℕ) (ε δ : ℝ) : ℝ :=
  (600000000 * ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2 +
   200000000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε) *
  (Real.log (10000 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (d : ℝ) / (ε * δ))) ^ 2

theorem paramK_le_explicitBound {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (paramK S A H d ε δ : ℝ) ≤ explicitEpisodeBound S A H d ε δ := by
  have h17 := (paramK_bounds hS hA hH hd hε0 hε1 hδ0 hδ1).1
  have hrel := (paramGamma_relations hS hA hH hd hε0 hε1 hδ0 hδ1).2.2.2.2.2.2.2.2
  have hWB := paramWB0_ge_exp1 hS hA hH hd hε0 hε1 hδ0 hδ1
  have hlogWB_nn : 0 ≤ Real.log (paramW S A H d ε * paramB0 S A H d ε δ) :=
    Real.log_nonneg (le_trans (by linarith [exp_one_gt]) hWB)
  have hsq : (Real.log (paramW S A H d ε * paramB0 S A H d ε δ)) ^ 2 ≤
      (7 * Real.log (paramQ S A H d ε δ)) ^ 2 :=
    pow_le_pow_left₀ hlogWB_nn hrel 2
  have hWpos : 0 ≤ paramW S A H d ε := by linarith [paramW_ge hS hA hH hd hε0 hε1]
  have h1 : (paramK S A H d ε δ : ℝ) ≤ 1813 * paramW S A H d ε * (Real.log (paramQ S A H d ε δ)) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 37) hWpos)
    linarith [h17, hm, show 37 * paramW S A H d ε * (7 * Real.log (paramQ S A H d ε δ)) ^ 2 =
      1813 * paramW S A H d ε * (Real.log (paramQ S A H d ε δ)) ^ 2 by ring]
  have h2 : 1813 * paramW S A H d ε ≤
      600000000 * ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2 +
      200000000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε := by
    dsimp [paramW]
    have ht1 : 0 ≤ ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2 := by positivity
    have ht2 : 0 ≤ (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε := by positivity
    have hr1 : 1813 * (300000 * ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2) =
        543900000 * (((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2) := by ring
    have hr2 : 1813 * (60000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε) =
        108780000 * ((H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε) := by ring
    have hr3 : 600000000 * ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2 =
        600000000 * (((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2) := by ring
    have hr4 : 200000000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε =
        200000000 * ((H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε) := by ring
    linarith
  dsimp [explicitEpisodeBound, paramQ] at *
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

lemma one_le_explicitBound {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 : ℝ) ≤ explicitEpisodeBound S A H d ε δ := by
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm : (1 : ℝ) ≤ ((min d S : ℕ) : ℝ) := by exact_mod_cast (le_min hd hS)
  have hQge : 10000 ≤ 10000 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (d : ℝ) / (ε * δ) := by
    rw [le_div_iff₀ (mul_pos hε0 hδ0)]
    have hεδ : ε * δ < 1 := by nlinarith
    have h1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
    have h2 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith
    have h3 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * (d : ℝ) := by nlinarith
    nlinarith
  have hlog1 : 1 ≤ Real.log (10000 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (d : ℝ) / (ε * δ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [exp_one_lt])
  have hlog2 : 1 ≤ (Real.log (10000 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (d : ℝ) / (ε * δ))) ^ 2 := by
    nlinarith
  have hbr : 1 ≤ 600000000 * ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2 +
      200000000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε := by
    have h1 : 1 ≤ 600000000 * ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      have hε2 : ε ^ 2 < 1 := by nlinarith
      have hH2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := one_le_pow₀ hHr
      have hp1 : (1 : ℝ) ≤ ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 := by nlinarith
      have hp2 : (1 : ℝ) ≤ ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) := by nlinarith
      have hp3 : (1 : ℝ) ≤ ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) := by nlinarith
      nlinarith
    have h2 : 0 ≤ 200000000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε := by positivity
    linarith
  dsimp [explicitEpisodeBound]
  nlinarith

-- ============================================================================
-- Section 13: Bounds on Pzeta, Plead, Plow (Theorem 1, Step 3)
-- ============================================================================

lemma log_div_antitone : AntitoneOn (fun x : ℝ => Real.log x / x) (Set.Ici (Real.exp 1)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 1))
  · refine ContinuousOn.div ?_ continuousOn_id fun x hx => ?_
    · exact Real.continuousOn_log.mono fun x hx =>
        ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) hx)
    · exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) hx)
  · intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := lt_trans (Real.exp_pos 1) hx
    exact ((Real.differentiableAt_log hxpos.ne').div differentiableAt_id hxpos.ne').differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := lt_trans (Real.exp_pos 1) hx
    have hd : HasDerivAt (fun t : ℝ => Real.log t / t) ((x⁻¹ * x - Real.log x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_log hxpos.ne').div (hasDerivAt_id x) hxpos.ne'
    rw [hd.deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
    rw [inv_mul_cancel₀ hxpos.ne', mul_one]
    have h1 : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hx.le
    linarith

lemma log_20000_lt_ten : Real.log 20000 < 10 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 20000)]
  have h1 : (2.71 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
    pow_lt_pow_left₀ exp_one_gt (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at h1
  norm_num at h1
  linarith

-- Theorem 1 Step 3(1): Pzeta ≤ ε / 6
lemma Pzeta_le {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Pzeta S A H d ε δ ≤ ε / 6 := by
  let Q := paramQ S A H d ε δ
  let ι1 := paramIota1 S A H d ε δ
  have hrel := paramGamma_relations hS hA hH hd hε0 hε1 hδ0 hδ1
  have hQ20000 : 20000 ≤ Q := paramQ_ge hS hA hH hd hε0 hε1 hδ0 hδ1
  have hQpos : 0 < Q := by linarith
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- Q ≥ 20000 * S
  have hQS : 20000 * (S : ℝ) ≤ Q := by
    dsimp [Q, paramQ]
    rw [le_div_iff₀ (mul_pos hε0 hδ0)]
    have hεδ : ε * δ < 1 := by nlinarith
    have h1 : (2 : ℝ) ≤ (A : ℝ) * (H : ℝ) := by nlinarith
    have h2 : (2 : ℝ) ≤ (A : ℝ) * (H : ℝ) * (d : ℝ) := by nlinarith
    have h3 : 20000 * (S : ℝ) ≤ 10000 * (S : ℝ) * (A : ℝ) * (H : ℝ) * (d : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 10000 * S by positivity)
      linarith
    have h4 : 20000 * (S : ℝ) * (ε * δ) ≤ 20000 * (S : ℝ) := by nlinarith
    linarith
  have hSQ : (S : ℝ) / Q ≤ 1 / 20000 := by
    rw [div_le_div_iff₀ hQpos (by norm_num)]
    linarith
  have hlogQ_Q : Real.log Q / Q ≤ 1 / 2000 := by
    have hanti := log_div_antitone (show Real.exp 1 ≤ 20000 by linarith [exp_one_lt])
      (le_trans (by linarith [exp_one_lt]) hQ20000) hQ20000
    have hlt : Real.log 20000 / 20000 ≤ 1 / 2000 := by
      linarith [log_20000_lt_ten]
    exact hanti.trans hlt
  -- ι1 ≤ 42 * S * log Q
  have hι1_le : ι1 ≤ 42 * (S : ℝ) * Real.log Q := by
    have hminS : ((min d S : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast min_le_right d S
    have hΓ_le : paramGamma S A H d ε δ ≤ 42 * Real.log Q := by
      linarith [hrel.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2]
    have h1 : ι1 ≤ ((min d S : ℕ) : ℝ) * paramGamma S A H d ε δ := hrel.2.2.2.2.1
    have h2 : ((min d S : ℕ) : ℝ) * paramGamma S A H d ε δ ≤ (S : ℝ) * (42 * Real.log Q) :=
      mul_le_mul hminS hΓ_le (by linarith [hrel.1]) (by positivity)
    linarith
  have hsqrt_le : Real.sqrt (2 * ι1) / Q ≤ 15 / 10000 := by
    have h1 : 2 * ι1 / Q ^ 2 ≤ (15 / 10000 : ℝ) ^ 2 := by
      have hnum : 2 * ι1 ≤ 84 * (S : ℝ) * Real.log Q := by linarith
      have hd1 : 2 * ι1 / Q ^ 2 ≤ 84 * ((S : ℝ) / Q) * (Real.log Q / Q) := by
        calc 2 * ι1 / Q ^ 2 ≤ 84 * (S : ℝ) * Real.log Q / Q ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg Q)
          _ = 84 * ((S : ℝ) / Q) * (Real.log Q / Q) := by ring
      have hlogQ_nn : 0 ≤ Real.log Q / Q :=
        div_nonneg (Real.log_nonneg (by linarith)) hQpos.le
      have hd2 : 84 * ((S : ℝ) / Q) * (Real.log Q / Q) ≤ 84 * (1 / 20000) * (1 / 2000) := by
        have hm1 : 84 * ((S : ℝ) / Q) ≤ 84 * (1 / 20000) := by linarith
        exact mul_le_mul hm1 hlogQ_Q hlogQ_nn (by norm_num)
      linarith [hd1, hd2, show (84 : ℝ) * (1 / 20000) * (1 / 2000) ≤ (15 / 10000) ^ 2 by norm_num]
    have heq : Real.sqrt (2 * ι1) / Q = Real.sqrt (2 * ι1 / Q ^ 2) := by
      rw [Real.sqrt_div (by linarith [paramIota1_pos hS hA hH hd hε0 hε1 hδ0 hδ1]),
        Real.sqrt_sq hQpos.le]
    rw [heq]
    calc Real.sqrt (2 * ι1 / Q ^ 2) ≤ Real.sqrt ((15 / 10000 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 15 / 10000 := Real.sqrt_sq (by norm_num)
  have h2Q : 2 / Q ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ hQpos (by norm_num)]; linarith
  have hPeq : Pzeta S A H d ε δ = ε * (8 * Real.exp 1 * (2 / Q + Real.sqrt (2 * ι1) / Q)) := by
    dsimp [Pzeta, paramZeta, Q, ι1]
    field_simp [hHpos.ne', hQpos.ne']
  rw [hPeq]
  have hcoeff : 8 * Real.exp 1 * (2 / Q + Real.sqrt (2 * ι1) / Q) ≤ 1 / 6 := by
    have hsum : 2 / Q + Real.sqrt (2 * ι1) / Q ≤ 16 / 10000 := by linarith
    have hm1 : 8 * Real.exp 1 * (2 / Q + Real.sqrt (2 * ι1) / Q) ≤
        8 * Real.exp 1 * (16 / 10000) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith [hm1, exp_one_lt]
  have hm := mul_le_mul_of_nonneg_left hcoeff hε0.le
  linarith

-- Theorem 1 Step 3(2): Plead ≤ ε / 6
lemma Plead_le {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Plead S A H d ε δ ≤ ε / 6 := by
  let K := paramK S A H d ε δ
  let Γ := paramGamma S A H d ε δ
  let ι1 := paramIota1 S A H d ε δ
  let Lh := Lhar S A H K
  let dmin : ℝ := ((min d S : ℕ) : ℝ)
  have hrel := paramGamma_relations hS hA hH hd hε0 hε1 hδ0 hδ1
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (show 0 < K by have := paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1; omega)
  have hdmin_pos : 0 < dmin := by
    dsimp [dmin]; exact_mod_cast (show 0 < min d S by have := le_min hd hS; omega)
  have hSpos : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hApos : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hΓpos : 0 < Γ := by linarith [hrel.1]
  have hK_ge : (300000 * dmin * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2) * Γ ^ 2 ≤ (K : ℝ) := by
    have hWge : 300000 * dmin * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2 ≤ paramW S A H d ε := by
      dsimp [paramW, dmin]
      have : 0 ≤ 60000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε := by positivity
      linarith
    have hm := mul_le_mul_of_nonneg_right hWge (sq_nonneg Γ)
    exact hm.trans hrel.2.2.2.2.2.2.2.1.le
  have hnum : 2 * ι1 * Lh * (H : ℝ) ^ 2 ≤ 4 * dmin * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) * Γ ^ 2 := by
    have hι1_le : ι1 ≤ dmin * Γ := hrel.2.2.2.2.1
    have hLh_le : Lh ≤ 2 * (S : ℝ) * (A : ℝ) * Γ := hrel.2.2.2.1
    have hι1_nn : 0 ≤ ι1 := (paramIota1_pos hS hA hH hd hε0 hε1 hδ0 hδ1).le
    have hLh_nn : 0 ≤ Lh := by
      dsimp [Lh, Lhar]
      have hKH1 : (1 : ℝ) ≤ (K : ℝ) * (H : ℝ) := by
        have h1 : (1 : ℝ) ≤ K := by exact_mod_cast paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1
        have h2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
        nlinarith
      have := Real.log_nonneg hKH1
      positivity
    have h1 : ι1 * Lh ≤ (dmin * Γ) * (2 * (S : ℝ) * (A : ℝ) * Γ) :=
      mul_le_mul hι1_le hLh_le hLh_nn (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * (H : ℝ) ^ 2 by positivity)
    linarith
  have hfrac : 2 * ι1 * Lh * (H : ℝ) ^ 2 / (K : ℝ) ≤ 4 * ε ^ 2 / 300000 := by
    have h1 : 2 * ι1 * Lh * (H : ℝ) ^ 2 / (K : ℝ) ≤
        (4 * dmin * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) * Γ ^ 2) /
        ((300000 * dmin * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2) * Γ ^ 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) hK_ge
    refine h1.trans_eq ?_
    field_simp [hdmin_pos.ne', hSpos.ne', hApos.ne', hHpos.ne', hΓpos.ne', hε0.ne']
  dsimp [Plead]
  have hsq : Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 / (K : ℝ)) ≤
      Real.sqrt (4 / 300000) * ε := by
    calc Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 / (K : ℝ))
        ≤ Real.sqrt (4 * ε ^ 2 / 300000) := Real.sqrt_le_sqrt hfrac
      _ = Real.sqrt ((4 / 300000) * ε ^ 2) := by congr 1; ring
      _ = Real.sqrt (4 / 300000) * Real.sqrt (ε ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt (4 / 300000) * ε := by rw [Real.sqrt_sq hε0.le]
  have hcoeff : 16 * Real.exp 1 * Real.sqrt (4 / 300000) ≤ 1 / 6 := by
    have h1 : 16 * Real.exp 1 * Real.sqrt (4 / 300000) ≤ 16 * 2.72 * Real.sqrt (4 / 300000) := by
      have : 16 * Real.exp 1 ≤ 16 * 2.72 := by linarith [exp_one_lt]
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have h2 : 16 * 2.72 * Real.sqrt (4 / 300000) ≤ 1 / 6 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 6),
        show (16 * 2.72 : ℝ) * Real.sqrt (4 / 300000) =
          Real.sqrt ((16 * 2.72) ^ 2) * Real.sqrt (4 / 300000) by
            rw [Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact h1.trans h2
  calc 16 * Real.exp 1 * Real.sqrt (2 * ι1 * Lh * (H : ℝ) ^ 2 / (K : ℝ))
      ≤ 16 * Real.exp 1 * (Real.sqrt (4 / 300000) * ε) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (16 * Real.exp 1 * Real.sqrt (4 / 300000)) * ε := by ring
    _ ≤ (1 / 6) * ε := mul_le_mul_of_nonneg_right hcoeff hε0.le
    _ = ε / 6 := by ring

-- Theorem 1 Step 3(3): Plow ≤ ε / 6
lemma Plow_le {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Plow S A H d ε δ ≤ ε / 6 := by
  let K := paramK S A H d ε δ
  let Γ := paramGamma S A H d ε δ
  let ι0 := paramIota0 S A H d ε δ
  let ι1 := paramIota1 S A H d ε δ
  let ι2 := paramIota2 δ
  let Lh := Lhar S A H K
  let M : ℝ := (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * Γ ^ 2
  have hrel := paramGamma_relations hS hA hH hd hε0 hε1 hδ0 hδ1
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hΓ1 : 1 ≤ Γ := hrel.1
  have hι0_pos : 0 < ι0 := paramIota0_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hι1_pos : 0 < ι1 := paramIota1_pos hS hA hH hd hε0 hε1 hδ0 hδ1
  have hι2_pos : 0 < ι2 := paramIota2_pos hδ0 hδ1
  have hι0_le : ι0 ≤ Γ := hrel.2.1
  have hι2_le : ι2 ≤ Γ := hrel.2.2.1
  have hLh_le : Lh ≤ 2 * (S : ℝ) * (A : ℝ) * Γ := hrel.2.2.2.1
  have hι1_le : ι1 ≤ (S : ℝ) * Γ := by
    have hminS : ((min d S : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast min_le_right d S
    exact hrel.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hminS (by linarith))
  have hLh_nn : 0 ≤ Lh := by
    dsimp [Lh, Lhar]
    have hKH1 : (1 : ℝ) ≤ (K : ℝ) * (H : ℝ) := by
      have h1 : (1 : ℝ) ≤ K := by exact_mod_cast paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1
      nlinarith only [h1, hHr]
    have := Real.log_nonneg hKH1
    positivity
  have hS_le_S2 : (S : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith only [hSr]
  have hΓ_le_Γ2 : Γ ≤ Γ ^ 2 := by nlinarith only [hΓ1]
  have h2H_le_H2 : 2 * (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hHr]
  have hS2A1 : (1 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) := by nlinarith only [hSr, hAr, hS_le_S2]
  have hΓ2_1 : (1 : ℝ) ≤ Γ ^ 2 := by nlinarith only [hΓ1]
  have hMpos : 0 < M := by dsimp [M]; positivity
  -- Bound each of the 8 bracket terms by c_i * M
  have ht1 : 4 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) ≤ 4 * M := by
    dsimp [M]
    have h1 : (S : ℝ) * 1 ≤ (S : ℝ) ^ 2 * Γ ^ 2 :=
      mul_le_mul hS_le_S2 hΓ2_1 (by norm_num) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (H : ℝ) ^ 2 * (A : ℝ) by positivity)
    linarith only [h2]
  have ht2 : Lh * (36 * (H : ℝ) ^ 2 * ι1) ≤ 72 * M := by
    dsimp [M]
    have h1 : Lh * ι1 ≤ (2 * (S : ℝ) * (A : ℝ) * Γ) * ((S : ℝ) * Γ) :=
      mul_le_mul hLh_le hι1_le hι1_pos.le (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 36 * (H : ℝ) ^ 2 by positivity)
    linarith only [h2]
  have ht3 : Lh * (24 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1)) ≤ 24 * M := by
    dsimp [M]
    have hsq : Real.sqrt ((S : ℝ) * ι0 * ι1) ≤ (S : ℝ) * Γ := by
      have h1 : (S : ℝ) * ι0 * ι1 ≤ ((S : ℝ) * Γ) ^ 2 := by
        have hp : ι0 * ι1 ≤ Γ * ((S : ℝ) * Γ) :=
          mul_le_mul hι0_le hι1_le hι1_pos.le (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ S by positivity)
        linarith only [h2]
      calc Real.sqrt ((S : ℝ) * ι0 * ι1) ≤ Real.sqrt (((S : ℝ) * Γ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = (S : ℝ) * Γ := Real.sqrt_sq (by positivity)
    have h1 : Lh * Real.sqrt ((S : ℝ) * ι0 * ι1) ≤ (2 * (S : ℝ) * (A : ℝ) * Γ) * ((S : ℝ) * Γ) :=
      mul_le_mul hLh_le hsq (Real.sqrt_nonneg _) (by positivity)
    have h2 : Lh * (24 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1)) ≤
        24 * (2 * (H : ℝ)) * ((S : ℝ) ^ 2 * (A : ℝ) * Γ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 24 * (H : ℝ) by positivity)
      linarith only [hm]
    have h3 : 24 * (2 * (H : ℝ)) * ((S : ℝ) ^ 2 * (A : ℝ) * Γ ^ 2) ≤
        24 * (H : ℝ) ^ 2 * ((S : ℝ) ^ 2 * (A : ℝ) * Γ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2H_le_H2 (by norm_num)) (by positivity)
    linarith only [h2, h3]
  have ht4 : Lh * (26 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) ≤ 52 * M := by
    dsimp [M]
    have h1 : Lh * ι0 ≤ (2 * (S : ℝ) * (A : ℝ) * Γ) * Γ :=
      mul_le_mul hLh_le hι0_le hι0_pos.le (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 26 * (H : ℝ) ^ 2 * (S : ℝ) by positivity)
    linarith only [h2]
  have ht5 : 256 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 ≤ 512 * 2.72 * M := by
    dsimp [M]
    have h1 : ι1 * Lh ≤ ((S : ℝ) * Γ) * (2 * (S : ℝ) * (A : ℝ) * Γ) :=
      mul_le_mul hι1_le hLh_le hLh_nn (by positivity)
    have h2 : 256 * Real.exp 1 * (ι1 * Lh) * (H : ℝ) ^ 2 ≤
        256 * 2.72 * (((S : ℝ) * Γ) * (2 * (S : ℝ) * (A : ℝ) * Γ)) * (H : ℝ) ^ 2 := by
      have he : 256 * Real.exp 1 ≤ 256 * 2.72 := by linarith only [exp_one_lt]
      have hm1 := mul_le_mul he h1 (mul_nonneg hι1_pos.le hLh_nn) (by norm_num)
      exact mul_le_mul_of_nonneg_right hm1 (by positivity)
    linarith only [h2]
  have ht6 : 8 * Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2) ≤ 88 * M := by
    have hrad : 58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2 ≤ (11 * M) ^ 2 := by
      have h1 : ι1 * Lh ≤ ((S : ℝ) * Γ) * (2 * (S : ℝ) * (A : ℝ) * Γ) :=
        mul_le_mul hι1_le hLh_le hLh_nn (by positivity)
      have h2 : ι1 * Lh * ι2 ≤ ((S : ℝ) * Γ) * (2 * (S : ℝ) * (A : ℝ) * Γ) * Γ :=
        mul_le_mul h1 hι2_le hι2_pos.le (by positivity)
      have h3 : 58 * (ι1 * Lh * ι2) * (H : ℝ) ^ 4 ≤
          116 * (H : ℝ) ^ 4 * (S : ℝ) ^ 2 * (A : ℝ) * Γ ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 58 * (H : ℝ) ^ 4 by positivity)
        linarith only [hm]
      have h4 : 116 * (H : ℝ) ^ 4 * (S : ℝ) ^ 2 * (A : ℝ) * Γ ^ 3 ≤
          121 * (H : ℝ) ^ 4 * (S : ℝ) ^ 4 * (A : ℝ) ^ 2 * Γ ^ 4 := by
        have hS24 : (S : ℝ) ^ 2 ≤ (S : ℝ) ^ 4 := pow_le_pow_right₀ hSr (by norm_num)
        have hA12 : (A : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith only [hAr]
        have hΓ34 : Γ ^ 3 ≤ Γ ^ 4 := pow_le_pow_right₀ hΓ1 (by norm_num)
        have hp1 : 116 * (S : ℝ) ^ 2 ≤ 121 * (S : ℝ) ^ 4 :=
          mul_le_mul (by norm_num) hS24 (by positivity) (by norm_num)
        have hp2 : 116 * (S : ℝ) ^ 2 * (A : ℝ) ≤ 121 * (S : ℝ) ^ 4 * (A : ℝ) ^ 2 :=
          mul_le_mul hp1 hA12 (by positivity) (by positivity)
        have hp3 : 116 * (S : ℝ) ^ 2 * (A : ℝ) * Γ ^ 3 ≤
            121 * (S : ℝ) ^ 4 * (A : ℝ) ^ 2 * Γ ^ 4 :=
          mul_le_mul hp2 hΓ34 (by positivity) (by positivity)
        have hp4 := mul_le_mul_of_nonneg_left hp3 (show 0 ≤ (H : ℝ) ^ 4 by positivity)
        linarith only [hp4]
      have h5 : 121 * (H : ℝ) ^ 4 * (S : ℝ) ^ 4 * (A : ℝ) ^ 2 * Γ ^ 4 = (11 * M) ^ 2 := by
        dsimp [M]; ring
      linarith only [h3, h4, h5]
    have hsq : Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2) ≤ 11 * M := by
      calc Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2)
          ≤ Real.sqrt ((11 * M) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = 11 * M := Real.sqrt_sq (by positivity)
    linarith only [hsq]
  have ht7 : 8 * Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) ≤ 12 * M := by
    have hrad : 2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 ≤ ((3 / 2 : ℝ) * M) ^ 2 := by
      have hLh2 : Lh ^ 2 ≤ (2 * (S : ℝ) * (A : ℝ) * Γ) ^ 2 :=
        pow_le_pow_left₀ hLh_nn hLh_le 2
      have h1 : ι1 * ι0 ≤ ((S : ℝ) * Γ) * Γ :=
        mul_le_mul hι1_le hι0_le hι0_pos.le (by positivity)
      have h2 : ι1 * ι0 * Lh ^ 2 ≤ ((S : ℝ) * Γ * Γ) * (2 * (S : ℝ) * (A : ℝ) * Γ) ^ 2 :=
        mul_le_mul h1 hLh2 (sq_nonneg Lh) (by positivity)
      have h3 : 2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0 ≤
          8 * (H : ℝ) ^ 2 * (S : ℝ) ^ 4 * (A : ℝ) ^ 2 * Γ ^ 4 := by
        have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (H : ℝ) ^ 2 * (S : ℝ) by positivity)
        linarith only [hm]
      have h4H2 : 8 * (H : ℝ) ^ 2 ≤ (9 / 4 : ℝ) * (H : ℝ) ^ 4 := by
        have hH2_4 : (4 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hHr]
        have hm := mul_le_mul_of_nonneg_left hH2_4 (show 0 ≤ (H : ℝ) ^ 2 by positivity)
        have hpow : (H : ℝ) ^ 2 * (H : ℝ) ^ 2 = (H : ℝ) ^ 4 := by ring
        linarith only [hm, hpow, hH2_4]
      have h4 : 8 * (H : ℝ) ^ 2 * (S : ℝ) ^ 4 * (A : ℝ) ^ 2 * Γ ^ 4 ≤ ((3 / 2 : ℝ) * M) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right h4H2
          (show 0 ≤ (S : ℝ) ^ 4 * (A : ℝ) ^ 2 * Γ ^ 4 by positivity)
        have h5 : (9 / 4 : ℝ) * (H : ℝ) ^ 4 * ((S : ℝ) ^ 4 * (A : ℝ) ^ 2 * Γ ^ 4) = ((3 / 2 : ℝ) * M) ^ 2 := by
          dsimp [M]; ring
        linarith only [hm, h5]
      linarith only [h3, h4]
    have hsq : Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) ≤ (3 / 2) * M := by
      calc Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0)
          ≤ Real.sqrt (((3 / 2 : ℝ) * M) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = (3 / 2) * M := Real.sqrt_sq (by positivity)
    linarith only [hsq]
  have ht8 : (H : ℝ) ^ 2 * ι2 ≤ M := by
    dsimp [M]
    have h1 : ι2 ≤ (S : ℝ) ^ 2 * (A : ℝ) * Γ ^ 2 := by
      have : Γ ≤ (S : ℝ) ^ 2 * (A : ℝ) * Γ ^ 2 := by
        calc Γ ≤ Γ ^ 2 := hΓ_le_Γ2
          _ = 1 * Γ ^ 2 := by ring
          _ ≤ ((S : ℝ) ^ 2 * (A : ℝ)) * Γ ^ 2 :=
            mul_le_mul_of_nonneg_right hS2A1 (sq_nonneg Γ)
      exact hι2_le.trans this
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (H : ℝ) ^ 2 by positivity)
    linarith only [hm]
  have hbrack : 4 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) +
      Lh * (36 * (H : ℝ) ^ 2 * ι1 + 24 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
        26 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
      256 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 +
      8 * Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2) +
      8 * Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
      (H : ℝ) ^ 2 * ι2 ≤ 1700 * M := by
    have hdist : Lh * (36 * (H : ℝ) ^ 2 * ι1 + 24 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
        26 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) =
        Lh * (36 * (H : ℝ) ^ 2 * ι1) +
        Lh * (24 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1)) +
        Lh * (26 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) := by ring
    linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, hdist, hMpos]
  -- K > W Γ^2 ≥ 60000 M / ε
  have hK_ge : 60000 * M / ε ≤ (K : ℝ) := by
    have hWge : 60000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε ≤ paramW S A H d ε := by
      dsimp [paramW]
      have hnn : 0 ≤ 300000 * ((min d S : ℕ) : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / ε ^ 2 := by positivity
      linarith only [hnn]
    have hm := mul_le_mul_of_nonneg_right hWge (sq_nonneg Γ)
    have hrew : (60000 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) / ε) * Γ ^ 2 = 60000 * M / ε := by
      dsimp [M]; ring
    rw [hrew] at hm
    exact hm.trans hrel.2.2.2.2.2.2.2.1.le
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge
  dsimp [Plow]
  calc (2 * Real.exp 1 / (K : ℝ)) *
        (4 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) +
         Lh * (36 * (H : ℝ) ^ 2 * ι1 + 24 * (H : ℝ) * Real.sqrt ((S : ℝ) * ι0 * ι1) +
           26 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
         256 * Real.exp 1 * ι1 * Lh * (H : ℝ) ^ 2 +
         8 * Real.sqrt (58 * ι1 * Lh * (H : ℝ) ^ 4 * ι2) +
         8 * Real.sqrt (2 * ι1 * Lh ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * ι0) +
         (H : ℝ) ^ 2 * ι2)
      ≤ (2 * Real.exp 1 / (K : ℝ)) * (1700 * M) :=
        mul_le_mul_of_nonneg_left hbrack (by positivity)
    _ ≤ (2 * 2.72 / (60000 * M / ε)) * (1700 * M) := by
        have h1 : 2 * Real.exp 1 / (K : ℝ) ≤ 2 * 2.72 / (60000 * M / ε) :=
          div_le_div₀ (by norm_num) (by linarith only [exp_one_lt]) (by positivity) hK_ge
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (9248 / 60000) * ε := by field_simp [hMpos.ne', hε0.ne']; ring
    _ ≤ ε / 6 := by linarith only [hε0]

-- Combined Step 3 bound: on GoodEvent, (1/K) ∑ U_0^k(x₁; w^k) ≤ ε / 2
theorem avg_U_le_half_eps {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ω : Pref S (paramK S A H d ε δ * (H - 1))}
    (hE : GoodEvent hA hd P x₁ r ε δ ω) :
    (1 / (paramK S A H d ε δ : ℝ)) * (∑ k : Fin (paramK S A H d ε δ),
      let pre := episodePrefix ω k.1 (le_of_lt k.2)
      let st := pfucbState hA hd x₁ r ε δ k.1 pre
      planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
        st.1 (empKernel st.1 st.2) (pfucbW hA hd x₁ r ε δ k.1 pre) 0 x₁) ≤ ε / 2 := by
  have h16 := self_bounding_resolution hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1 hE
  have h1 := Pzeta_le hS hA hH hd hε0 hε1 hδ0 hδ1
  have h2 := Plead_le hS hA hH hd hε0 hε1 hδ0 hδ1
  have h3 := Plow_le hS hA hH hd hε0 hε1 hδ0 hδ1
  linarith

-- ============================================================================
-- Section 14: Constructive Rule Selection, H = 1 Case, and Main Theorem 1
-- ============================================================================

-- Episode selector k* ∈ argmin_{k ∈ [K]} U_0^k(x₁; w^k) (independent of P and w!)
def selectMinK {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ω : Pref S (paramK S A H d ε δ * (H - 1))) : Fin (paramK S A H d ε δ) :=
  let K := paramK S A H d ε δ
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, by have := paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1; omega⟩, Finset.mem_univ _⟩
  Classical.choose (Finset.exists_min_image (Finset.univ : Finset (Fin K))
    (fun k =>
      let pre := episodePrefix ω k.1 (le_of_lt k.2)
      let st := pfucbState hA hd x₁ r ε δ k.1 pre
      planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
        st.1 (empKernel st.1 st.2) (pfucbW hA hd x₁ r ε δ k.1 pre) 0 x₁) hne)

lemma selectMinK_le {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ω : Pref S (paramK S A H d ε δ * (H - 1))) (k : Fin (paramK S A H d ε δ)) :
    let ks := selectMinK hS hA hH hd x₁ r hε0 hε1 hδ0 hδ1 ω
    let stS := pfucbState hA hd x₁ r ε δ ks.1 (episodePrefix ω ks.1 (le_of_lt ks.2))
    let stK := pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))
    planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
      stS.1 (empKernel stS.1 stS.2) (pfucbW hA hd x₁ r ε δ ks.1 (episodePrefix ω ks.1 (le_of_lt ks.2))) 0 x₁ ≤
    planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
      stK.1 (empKernel stK.1 stK.2) (pfucbW hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))) 0 x₁ := by
  let K := paramK S A H d ε δ
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, by have := paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1; omega⟩, Finset.mem_univ _⟩
  exact (Classical.choose_spec (Finset.exists_min_image (Finset.univ : Finset (Fin K))
    (fun j =>
      let pre := episodePrefix ω j.1 (le_of_lt j.2)
      let st := pfucbState hA hd x₁ r ε δ j.1 pre
      planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
        st.1 (empKernel st.1 st.2) (pfucbW hA hd x₁ r ε δ j.1 pre) 0 x₁) hne)).2 k (Finset.mem_univ k)

lemma selectMinK_le_avg {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ω : Pref S (paramK S A H d ε δ * (H - 1))) :
    let ks := selectMinK hS hA hH hd x₁ r hε0 hε1 hδ0 hδ1 ω
    let stS := pfucbState hA hd x₁ r ε δ ks.1 (episodePrefix ω ks.1 (le_of_lt ks.2))
    planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
      stS.1 (empKernel stS.1 stS.2) (pfucbW hA hd x₁ r ε δ ks.1 (episodePrefix ω ks.1 (le_of_lt ks.2))) 0 x₁ ≤
    (1 / (paramK S A H d ε δ : ℝ)) * (∑ k : Fin (paramK S A H d ε δ),
      let pre := episodePrefix ω k.1 (le_of_lt k.2)
      let st := pfucbState hA hd x₁ r ε δ k.1 pre
      planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
        st.1 (empKernel st.1 st.2) (pfucbW hA hd x₁ r ε δ k.1 pre) 0 x₁) := by
  intro ks stS
  have hKpos : (0 : ℝ) < (paramK S A H d ε δ : ℝ) := by
    exact_mod_cast (show 0 < paramK S A H d ε δ by
      have := paramK_ge_one hS hA hH hd hε0 hε1 hδ0 hδ1; omega)
  rw [one_div_mul_eq_div, le_div_iff₀ hKpos]
  calc planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
          stS.1 (empKernel stS.1 stS.2) (pfucbW hA hd x₁ r ε δ ks.1 (episodePrefix ω ks.1 (le_of_lt ks.2))) 0 x₁ *
          (paramK S A H d ε δ : ℝ)
      = ∑ _k : Fin (paramK S A H d ε δ),
          planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
            stS.1 (empKernel stS.1 stS.2) (pfucbW hA hd x₁ r ε δ ks.1 (episodePrefix ω ks.1 (le_of_lt ks.2))) 0 x₁ := by
        simp [mul_comm]
    _ ≤ ∑ k : Fin (paramK S A H d ε δ),
          let pre := episodePrefix ω k.1 (le_of_lt k.2)
          let st := pfucbState hA hd x₁ r ε δ k.1 pre
          planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
            st.1 (empKernel st.1 st.2) (pfucbW hA hd x₁ r ε δ k.1 pre) 0 x₁ :=
        Finset.sum_le_sum fun k _ => selectMinK_le hS hA hH hd x₁ r hε0 hε1 hδ0 hδ1 ω k

-- Constructive planning rule π(w) = π^{k*}(ŵ(w)) (strictly independent of P!)
def pfucbRule {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ω : Pref S (paramK S A H d ε δ * (H - 1))) (w : Fin d → ℝ) : DetPolicy H S A :=
  let ks := selectMinK hS hA hH hd x₁ r hε0 hε1 hδ0 hδ1 ω
  let st := pfucbState hA hd x₁ r ε δ ks.1 (episodePrefix ω ks.1 (le_of_lt ks.2))
  let what := gridPoint (paramMalg H d ε) (simplexRound (paramMalg H d ε) w)
  planPi hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
    st.1 (empKernel st.1 st.2) what

-- Theorem 1 Step 4: Simultaneous ε-optimality for ALL w ∈ Δ_d on GoodEvent (H ≥ 2)
theorem simultaneous_guarantee_on_GoodEvent {H S A d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 2 ≤ H) (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ} (hP : ValidKernel P) (x₁ : Fin S)
    {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ω : Pref S (paramK S A H d ε δ * (H - 1))}
    (hE : GoodEvent hA hd P x₁ r ε δ ω)
    {w : Fin d → ℝ} (hw : InSimplex w) :
    let π := pfucbRule hS hA hH hd x₁ r hε0 hε1 hδ0 hδ1 ω w
    bellmanVStar hA P r w 0 x₁ - bellmanV P r (detToRand π) w 0 x₁ ≤ ε ∧
    ∀ π' : Fin H → Fin S → Fin A → ℝ, ValidPolicy π' →
      trajValue (by omega) P r π' x₁ w - trajValue (by omega) P r (detToRand π) x₁ w ≤ ε := by
  intro π
  let M := paramMalg H d ε
  let ks := selectMinK hS hA hH hd x₁ r hε0 hε1 hδ0 hδ1 ω
  let st := pfucbState hA hd x₁ r ε δ ks.1 (episodePrefix ω ks.1 (le_of_lt ks.2))
  let zhat := simplexRound M w
  let what := gridPoint M zhat
  have hM1 : 1 ≤ M := paramMalg_ge_one hH hd hε0 hε1
  have hround := simplexRound_spec hM1 hw
  have hzhat_mem : zhat ∈ Wfin H d ε := hround.1
  have hwhat : InSimplex what := inSimplex_gridPoint hM1 hround.1
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  -- H * ‖w - ŵ‖₁ ≤ ε / 4
  have hl1 : (H : ℝ) * ∑ i : Fin d, |w i - what i| ≤ ε / 4 := by
    have hMge : 4 * (d : ℝ) * (H : ℝ) / ε ≤ (M : ℝ) := Nat.le_ceil _
    have hdM : (H : ℝ) * ((d : ℝ) / (M : ℝ)) ≤ ε / 4 := by
      have h1 : (H : ℝ) * ((d : ℝ) / (M : ℝ)) = ((d : ℝ) * (H : ℝ)) / (M : ℝ) := by ring
      rw [h1, div_le_iff₀ hMpos]
      have h2 := mul_le_mul_of_nonneg_left hMge (by positivity : (0 : ℝ) ≤ ε / 4)
      have hr : (ε / 4) * (4 * (d : ℝ) * (H : ℝ) / ε) = (d : ℝ) * (H : ℝ) := by
        field_simp [hε0.ne']
      linarith
    exact (mul_le_mul_of_nonneg_left hround.2 hHpos.le).trans hdM
  -- Lipschitz transfers for V* and V^π at h = 0 = H - H
  have hlip_star : bellmanVStar hA P r w 0 x₁ - bellmanVStar hA P r what 0 x₁ ≤ ε / 4 := by
    have h1 := bellmanVStar_lipschitz hA hP hr hw hwhat H (le_refl H) x₁
    rw [Nat.sub_self] at h1
    exact ((abs_le.mp h1).2).trans hl1
  have hlip_pi : bellmanV P r (detToRand π) what 0 x₁ - bellmanV P r (detToRand π) w 0 x₁ ≤ ε / 4 := by
    have h1 := bellmanV_lipschitz hP hr (validPolicy_detToRand π) w what H (le_refl H) x₁
    rw [Nat.sub_self] at h1
    linarith [(abs_le.mp h1).1, hl1]
  -- Optimism + domination at k* and ŵ
  have hdom := optimism_and_domination hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1 hE.1 hE.2.1 ks hwhat
    H (by omega) (le_refl H) x₁
  rw [Nat.sub_self] at hdom
  have hsub_what : bellmanVStar hA P r what 0 x₁ - bellmanV P r (detToRand π) what 0 x₁ ≤
      planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
        st.1 (empKernel st.1 st.2) what 0 x₁ := by
    change bellmanVStar hA P r what 0 x₁ -
      bellmanV P r (detToRand (planPi hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ)
        (paramZeta S A H d ε δ) st.1 (empKernel st.1 st.2) what)) what 0 x₁ ≤ _
    linarith [hdom.1, hdom.2]
  -- U^{k*}(x₁; ŵ) ≤ U^{k*}(x₁; w^{k*}) ≤ (1/K) ∑ U^k(x₁; w^k) ≤ ε / 2
  have hU_le_max : planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
        st.1 (empKernel st.1 st.2) what 0 x₁ ≤
      planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
        st.1 (empKernel st.1 st.2) (pfucbW hA hd x₁ r ε δ ks.1 (episodePrefix ω ks.1 (le_of_lt ks.2))) 0 x₁ :=
    le_selectMaxW hA hd x₁ r ε δ st.1 st.2 hzhat_mem
  have hU_le_avg := selectMinK_le_avg hS hA hH hd x₁ r hε0 hε1 hδ0 hδ1 ω
  have havg := avg_U_le_half_eps hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1 hE
  have hmain : bellmanVStar hA P r w 0 x₁ - bellmanV P r (detToRand π) w 0 x₁ ≤ ε := by
    linarith [hlip_star, hlip_pi, hsub_what, hU_le_max, hU_le_avg, havg]
  refine ⟨hmain, fun π' hπ' => ?_⟩
  rw [trajValue_eq_bellmanV (by omega) hP r hπ' x₁ w,
    trajValue_eq_bellmanV (by omega) hP r (validPolicy_detToRand π) x₁ w]
  have hle_star : bellmanV P r π' w 0 x₁ ≤ bellmanVStar hA P r w 0 x₁ := by
    have h1 := (bellmanV_bounds hA hP hr hπ' hw H (le_refl H) x₁).2.1
    rw [Nat.sub_self] at h1; exact h1
  linarith [hle_star, hmain]

-- Unified Preference-Free Algorithm PF-UCB-B for ALL H ≥ 1 (strictly independent of P!)
def pfucbAlg {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H) (hd : 1 ≤ d)
    (x₁ : Fin S) (r : Fin H → Fin S → Fin A → Fin d → ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    PrefFreeAlg S A H d :=
  if hH2 : 2 ≤ H then
    { K := paramK S A H d ε δ
      explore := pfucbExplore hA hd x₁ r ε δ
      rule := pfucbRule hS hA hH2 hd x₁ r hε0 hε1 hδ0 hδ1 }
  else
    { K := 1
      explore := fun _ _ _ _ => ⟨0, hA⟩
      rule := fun _ w _ s => argmaxFin hA (fun a => scalarReward r ⟨0, hH⟩ s a w) }

-- Main Theorem 1: Preference-free MORL achieves Õ(min{d,S} H² S A / ε² + H² S² A / ε)
theorem main_theorem_pref_free_morl
    {S A H d : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H) (hd : 1 ≤ d)
    (x₁ : Fin S) {r : Fin H → Fin S → Fin A → Fin d → ℝ} (hr : ValidReward r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ alg : PrefFreeAlg S A H d,
      1 ≤ alg.K ∧
      (alg.K : ℝ) ≤ explicitEpisodeBound S A H d ε δ ∧
      ∀ {P : Fin S → Fin A → Fin S → ℝ}, ValidKernel P →
        probEvent (algStepKernel P x₁ alg.explore) (fun ω =>
          ∀ w : Fin d → ℝ, InSimplex w →
            bellmanVStar hA P r w 0 x₁ - bellmanV P r (detToRand (alg.rule ω w)) w 0 x₁ ≤ ε ∧
            ∀ π' : Fin H → Fin S → Fin A → ℝ, ValidPolicy π' →
              trajValue hH P r π' x₁ w - trajValue hH P r (detToRand (alg.rule ω w)) x₁ w ≤ ε) ≥
        1 - δ := by
  refine ⟨pfucbAlg hS hA hH hd x₁ r hε0 hε1 hδ0 hδ1, ?_⟩
  by_cases hH2 : 2 ≤ H
  · -- Case H ≥ 2: Full PF-UCB-B analysis
    have halg : pfucbAlg hS hA hH hd x₁ r hε0 hε1 hδ0 hδ1 =
        { K := paramK S A H d ε δ
          explore := pfucbExplore hA hd x₁ r ε δ
          rule := pfucbRule hS hA hH2 hd x₁ r hε0 hε1 hδ0 hδ1 } := dif_pos hH2
    rw [halg]
    refine ⟨paramK_ge_one hS hA hH2 hd hε0 hε1 hδ0 hδ1,
      paramK_le_explicitBound hS hA hH2 hd hε0 hε1 hδ0 hδ1, ?_⟩
    intro P hP
    have hK := validStepKernel_algStepKernel hP x₁ (pfucbExplore hA hd x₁ r ε δ)
    have hmono : probEvent (algStepKernel P x₁ (pfucbExplore hA hd x₁ r ε δ))
          (GoodEvent hA hd P x₁ r ε δ) ≤
        probEvent (algStepKernel P x₁ (pfucbExplore hA hd x₁ r ε δ)) (fun ω =>
          ∀ w : Fin d → ℝ, InSimplex w →
            bellmanVStar hA P r w 0 x₁ -
              bellmanV P r (detToRand (pfucbRule hS hA hH2 hd x₁ r hε0 hε1 hδ0 hδ1 ω w)) w 0 x₁ ≤ ε ∧
            ∀ π' : Fin H → Fin S → Fin A → ℝ, ValidPolicy π' →
              trajValue hH P r π' x₁ w -
                trajValue hH P r (detToRand (pfucbRule hS hA hH2 hd x₁ r hε0 hε1 hδ0 hδ1 ω w)) x₁ w ≤ ε) :=
      probEvent_mono hK fun ω hE w hw =>
        simultaneous_guarantee_on_GoodEvent hS hA hH2 hd hP x₁ hr hε0 hε1 hδ0 hδ1 hE hw
    have hgood := prob_GoodEvent hS hA hH2 hd hP x₁ hr hε0 hε1 hδ0 hδ1
    linarith
  · -- Case H = 1: Exact greedy policy achieves 0 suboptimality with probability 1
    have hH1 : H = 1 := by omega
    have halg : pfucbAlg hS hA hH hd x₁ r hε0 hε1 hδ0 hδ1 =
        { K := 1
          explore := fun _ _ _ _ => ⟨0, hA⟩
          rule := fun _ w _ s => argmaxFin hA (fun a => scalarReward r ⟨0, hH⟩ s a w) } := dif_neg hH2
    rw [halg]
    refine ⟨le_refl 1, by simpa using one_le_explicitBound hS hA hH hd hε0 hε1 hδ0 hδ1, ?_⟩
    intro P hP
    -- For H = 1, 1 * (H - 1) = 0, so Pref S (1 * (H - 1)) is a singleton with fullProb = 1
    have hzero : 1 * (H - 1) = 0 := by omega
    let rule1 : Pref S (1 * (H - 1)) → (Fin d → ℝ) → DetPolicy H S A :=
      fun _ w _ s => argmaxFin hA (fun a => scalarReward r ⟨0, hH⟩ s a w)
    have hopt : ∀ (ω : Pref S (1 * (H - 1))) (w : Fin d → ℝ), InSimplex w →
        bellmanVStar hA P r w 0 x₁ - bellmanV P r (detToRand (rule1 ω w)) w 0 x₁ ≤ ε ∧
        ∀ π' : Fin H → Fin S → Fin A → ℝ, ValidPolicy π' →
          trajValue hH P r π' x₁ w - trajValue hH P r (detToRand (rule1 ω w)) x₁ w ≤ ε := by
      intro ω w hw
      have hVstar : bellmanVStar hA P r w 0 x₁ =
          scalarReward r ⟨0, hH⟩ x₁ (optDetPolicy hA P r w ⟨0, hH⟩ x₁) w := by
        have hs := bellmanVStar_eq_step hA P r w ⟨0, hH⟩ x₁
        dsimp [bellmanQStar] at hs
        rw [hs]
        have hz : dotP (P x₁ (optDetPolicy hA P r w ⟨0, hH⟩ x₁)) (bellmanVStar hA P r w 1) = 0 := by
          dsimp [dotP]; refine Finset.sum_eq_zero fun s' _ => ?_
          rw [bellmanVStar_eq_zero hA P r w (by omega) s', mul_zero]
        rw [hz, add_zero]
      have hVpi : bellmanV P r (detToRand (rule1 ω w)) w 0 x₁ =
          scalarReward r ⟨0, hH⟩ x₁ (argmaxFin hA (fun a => scalarReward r ⟨0, hH⟩ x₁ a w)) w := by
        have hs := bellmanV_det_eq P r (rule1 ω w) w ⟨0, hH⟩ x₁
        dsimp [rule1] at hs
        rw [hs]
        have hz : dotP (P x₁ (argmaxFin hA (fun a => scalarReward r ⟨0, hH⟩ x₁ a w)))
            (bellmanV P r (detToRand (rule1 ω w)) w 1) = 0 := by
          dsimp [dotP]; refine Finset.sum_eq_zero fun s' _ => ?_
          rw [bellmanV_eq_zero P r (detToRand (rule1 ω w)) w (by omega) s', mul_zero]
        rw [hz, add_zero]
      have hmax : scalarReward r ⟨0, hH⟩ x₁ (optDetPolicy hA P r w ⟨0, hH⟩ x₁) w ≤
          scalarReward r ⟨0, hH⟩ x₁ (argmaxFin hA (fun a => scalarReward r ⟨0, hH⟩ x₁ a w)) w :=
        le_argmaxFin hA (fun a => scalarReward r ⟨0, hH⟩ x₁ a w) _
      have h0 : bellmanVStar hA P r w 0 x₁ - bellmanV P r (detToRand (rule1 ω w)) w 0 x₁ ≤ ε := by
        linarith
      refine ⟨h0, fun π' hπ' => ?_⟩
      rw [trajValue_eq_bellmanV hH hP r hπ' x₁ w,
        trajValue_eq_bellmanV hH hP r (validPolicy_detToRand (rule1 ω w)) x₁ w]
      have hle_star : bellmanV P r π' w 0 x₁ ≤ bellmanVStar hA P r w 0 x₁ := by
        have h1 := (bellmanV_bounds hA hP hr hπ' hw H (le_refl H) x₁).2.1
        rw [Nat.sub_self] at h1; exact h1
      linarith
    have hprob1 : probEvent (algStepKernel P x₁ (fun (_ : Fin 1) (_ : Pref S _) (_ : Fin H) (_ : Fin S) => ⟨0, hA⟩))
        (fun ω =>
          ∀ w : Fin d → ℝ, InSimplex w →
            bellmanVStar hA P r w 0 x₁ - bellmanV P r (detToRand (rule1 ω w)) w 0 x₁ ≤ ε ∧
            ∀ π' : Fin H → Fin S → Fin A → ℝ, ValidPolicy π' →
              trajValue hH P r π' x₁ w - trajValue hH P r (detToRand (rule1 ω w)) x₁ w ≤ ε) = 1 := by
      dsimp [probEvent, fullProb, prefProb]
      have htrue : ∀ ω : Pref S (1 * (H - 1)),
          (if (∀ w : Fin d → ℝ, InSimplex w →
            bellmanVStar hA P r w 0 x₁ - bellmanV P r (detToRand (rule1 ω w)) w 0 x₁ ≤ ε ∧
            ∀ π' : Fin H → Fin S → Fin A → ℝ, ValidPolicy π' →
              trajValue hH P r π' x₁ w - trajValue hH P r (detToRand (rule1 ω w)) x₁ w ≤ ε)
           then ∏ i : Fin (1 * (H - 1)),
             algStepKernel P x₁ (fun (_ : Fin 1) (_ : Pref S _) (_ : Fin H) (_ : Fin S) => ⟨0, hA⟩)
               ⟨i.1, i.2⟩ (truncPref (le_of_lt i.2) ω) (ω i)
           else 0) = 1 := by
        intro ω
        rw [if_pos (hopt ω)]
        have hemp : (Finset.univ : Finset (Fin (1 * (H - 1)))) = ∅ := by
          ext i; have := i.2; omega
        rw [hemp, Finset.prod_empty]
      simp_rw [htrue]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hemp : (Finset.univ : Finset (Fin (1 * (H - 1)))) = ∅ := by
        ext i; have := i.2; omega
      rw [hemp, Finset.prod_empty]
      norm_num
    change probEvent _ _ ≥ 1 - δ
    rw [hprob1]
    linarith

-- ============================================================================
-- Section 15: Public Certification Interface
-- ============================================================================

namespace Certificate

def mdpModelAndLtv : Prop :=
  (∀ {H S A d : ℕ} (hH : 1 ≤ H) {P : Fin S → Fin A → Fin S → ℝ}, ValidKernel P →
    ∀ (r : Fin H → Fin S → Fin A → Fin d → ℝ) {π : Fin H → Fin S → Fin A → ℝ}, ValidPolicy π →
    ∀ (x₁ : Fin S) (w : Fin d → ℝ),
      trajValue hH P r π x₁ w = bellmanV P r π w 0 x₁) ∧
  (∀ {H S A d : ℕ} (hA : 1 ≤ A)
    {P : Fin S → Fin A → Fin S → ℝ}, ValidKernel P →
    ∀ {r : Fin H → Fin S → Fin A → Fin d → ℝ}, ValidReward r →
    ∀ {w w' : Fin d → ℝ}, InSimplex w → InSimplex w' →
    ∀ (s : Fin S),
      bellmanV P r (detToRand (optDetPolicy hA P r w)) w 0 s = bellmanVStar hA P r w 0 s ∧
      |bellmanVStar hA P r w 0 s - bellmanVStar hA P r w' 0 s| ≤ (H : ℝ) * ∑ i : Fin d, |w i - w' i|) ∧
  (∀ {H S A d : ℕ} (hH : 2 ≤ H)
    {P : Fin S → Fin A → Fin S → ℝ}, ValidKernel P →
    ∀ {r : Fin H → Fin S → Fin A → Fin d → ℝ}, ValidReward r →
    ∀ (x₁ : Fin S) (π : DetPolicy H S A) {w : Fin d → ℝ}, InSimplex w →
      ∑ h : Fin (H - 1), ∑ s : Fin S,
        occ P x₁ π h.1 (by omega) s *
          varP (P s (π ⟨h.1, by omega⟩ s)) (bellmanV P r (detToRand π) w (h.1 + 1)) ≤
      (H : ℝ) ^ 2 / 4)

theorem checkedMdpModelAndLtv : mdpModelAndLtv := by
  refine ⟨?_, ?_, ?_⟩
  · intro H S A d hH P hP r π hπ x₁ w
    exact trajValue_eq_bellmanV hH hP r hπ x₁ w
  · intro H S A d hA P hP r hr w w' hw hw' s
    have h1 := bellmanV_optDetPolicy_eq_VStar hA P r w H (le_refl H) s
    have h2 := bellmanVStar_lipschitz hA hP hr hw hw' H (le_refl H) s
    rw [Nat.sub_self] at h1 h2
    exact ⟨h1, h2⟩
  · intro H S A d hH P hP r hr x₁ π w hw
    exact law_of_total_variance hH hP hr x₁ π hw

def concentrationAndGrids : Prop :=
  (∀ (d M : ℕ), 1 ≤ M →
    (simplexGrid d M).card ≤ (M + 1) ^ d ∧
    ∀ {w : Fin d → ℝ}, InSimplex w →
      simplexRound M w ∈ simplexGrid d M ∧
      ∑ i : Fin d, |w i - gridPoint M (simplexRound M w) i| ≤ (d : ℝ) / (M : ℝ)) ∧
  (∀ (S mV : ℕ) {H ζ : ℝ}, 0 < H → 0 < ζ → H / ζ ≤ (mV : ℝ) →
    (boxGrid S mV).card = (mV + 1) ^ S ∧
    ∀ {u : Fin S → ℝ}, (∀ s, 0 ≤ u s) → (∀ s, u s ≤ H) →
      ∃ z ∈ boxGrid S mV, ∀ s,
        0 ≤ boxPoint H mV z s ∧ boxPoint H mV z s ≤ H ∧ |u s - boxPoint H mV z s| ≤ ζ) ∧
  (∀ {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}, ValidStepKernel Kstep →
    ∀ {M : (t : ℕ) → t ≤ T → Pref S t → ℝ},
      (∀ pre, M 0 (Nat.zero_le T) pre = 1) →
      (∀ t ht pre, 0 ≤ M t ht pre) →
      (∀ (t : ℕ) (ht : t + 1 ≤ T) (pre : Pref S t),
        ∑ s : Fin S, Kstep ⟨t, ht⟩ pre s * M (t + 1) ht (snocPref pre s) ≤
          M t (Nat.le_of_succ_le ht) pre) →
      ∀ {lam : ℝ}, 0 < lam →
        probEvent Kstep (fun ω => ∃ (t : ℕ) (ht : t ≤ T), lam ≤ M t ht (truncPref ht ω)) ≤
          1 / lam) ∧
  (∀ {S T : ℕ} {Kstep : (t : Fin T) → Pref S t.1 → Fin S → ℝ}, ValidStepKernel Kstep →
    ∀ (I : (t : Fin T) → Pref S t.1 → Bool) {p : Fin S → ℝ},
      (∀ s, 0 ≤ p s) → (∑ s : Fin S, p s = 1) →
      (∀ (t : Fin T) (pre : Pref S t.1), I t pre = true → Kstep t pre = p) →
      ∀ {v : Fin S → ℝ} {H : ℝ}, 0 < H → (∀ s, 0 ≤ v s) → (∀ s, v s ≤ H) →
      ∀ {ι : ℝ}, 0 < ι →
        probEvent Kstep (fun ω =>
          ∃ (t : ℕ) (ht : t ≤ T), 1 ≤ causalCount I t ht (truncPref ht ω) ∧
            Real.sqrt (2 * varP p v * ι / (causalCount I t ht (truncPref ht ω) : ℝ)) +
              H * ι / (causalCount I t ht (truncPref ht ω) : ℝ) ≤
            |causalSum I p v t ht (truncPref ht ω) / (causalCount I t ht (truncPref ht ω) : ℝ)|) ≤
        2 * (T : ℝ) * Real.exp (-ι))

theorem checkedConcentrationAndGrids : concentrationAndGrids := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d M hM
    exact ⟨simplexGrid_card_le d M, fun hw => simplexRound_spec hM hw⟩
  · intro S mV H ζ hH hζ hmV
    exact ⟨boxGrid_card S mV, fun hu0 huH => boxApprox_exists hH hζ mV hmV hu0 huH⟩
  · intro S T Kstep hK M hinit hnn hsup lam hlam
    exact ville_ineq hK hinit hnn hsup hlam
  · intro S T Kstep hK I p hp0 hp1 hmatch v H hH hv0 hvH ι hι
    exact anytime_bernstein hK I hp0 hp1 hmatch hH hv0 hvH hι

def dominationAndVariance : Prop :=
  (∀ {H S A d : ℕ}, 1 ≤ S → ∀ (hA : 1 ≤ A), 2 ≤ H → ∀ (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ}, ValidKernel P →
    ∀ (x₁ : Fin S) {r : Fin H → Fin S → Fin A → Fin d → ℝ}, ValidReward r →
    ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      probEvent (algStepKernel P x₁ (pfucbExplore hA hd x₁ r ε δ))
        (GoodEvent hA hd P x₁ r ε δ) ≥ 1 - δ) ∧
  (∀ {H S A d : ℕ}, 1 ≤ S → ∀ (hA : 1 ≤ A), 2 ≤ H → ∀ (hd : 1 ≤ d)
    {P : Fin S → Fin A → Fin S → ℝ}, ValidKernel P →
    ∀ (x₁ : Fin S) {r : Fin H → Fin S → Fin A → Fin d → ℝ}, ValidReward r →
    ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    ∀ {ω : Pref S (paramK S A H d ε δ * (H - 1))}, GoodEvent hA hd P x₁ r ε δ ω →
      (∀ (k : Fin (paramK S A H d ε δ)) {w : Fin d → ℝ}, InSimplex w →
        let st := pfucbState hA hd x₁ r ε δ k.1 (episodePrefix ω k.1 (le_of_lt k.2))
        let Phat := empKernel st.1 st.2
        let ι0 := paramIota0 S A H d ε δ
        let ι1 := paramIota1 S A H d ε δ
        let ζ := paramZeta S A H d ε δ
        bellmanVStar hA P r w 0 x₁ ≤ planV hA r ι0 ι1 ζ st.1 Phat w 0 x₁ ∧
        planV hA r ι0 ι1 ζ st.1 Phat w 0 x₁ -
          bellmanV P r (detToRand (planPi hA r ι0 ι1 ζ st.1 Phat w)) w 0 x₁ ≤
          planU hA r ι0 ι1 ζ st.1 Phat w 0 x₁) ∧
      ((1 / (paramK S A H d ε δ : ℝ)) * (∑ k : Fin (paramK S A H d ε δ),
        let pre := episodePrefix ω k.1 (le_of_lt k.2)
        let st := pfucbState hA hd x₁ r ε δ k.1 pre
        planU hA r (paramIota0 S A H d ε δ) (paramIota1 S A H d ε δ) (paramZeta S A H d ε δ)
          st.1 (empKernel st.1 st.2) (pfucbW hA hd x₁ r ε δ k.1 pre) 0 x₁) ≤
        Pzeta S A H d ε δ + Plead S A H d ε δ + Plow S A H d ε δ))

theorem checkedDominationAndVariance : dominationAndVariance := by
  refine ⟨?_, ?_⟩
  · intro H S A d hS hA hH hd P hP x₁ r hr ε δ hε0 hε1 hδ0 hδ1
    exact prob_GoodEvent hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1
  · intro H S A d hS hA hH hd P hP x₁ r hr ε δ hε0 hε1 hδ0 hδ1 ω hE
    refine ⟨fun k w hw => ?_, self_bounding_resolution hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1 hE⟩
    have h1 := optimism_and_domination hS hA hH hd hP x₁ hr hε0 hε1 hδ0 hδ1 hE.1 hE.2.1 k hw
      H (by omega) (le_refl H) x₁
    rw [Nat.sub_self] at h1
    exact h1

def logInversionAndSampleBound : Prop :=
  (∀ {M : ℝ}, Real.exp 1 ≤ M → Real.log (37 * M * (Real.log M) ^ 2) < 6 * Real.log M) ∧
  (∀ {S A H d : ℕ}, 1 ≤ S → 1 ≤ A → 2 ≤ H → 1 ≤ d →
    ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      (paramK S A H d ε δ : ℝ) ≤ explicitEpisodeBound S A H d ε δ ∧
      Pzeta S A H d ε δ ≤ ε / 6 ∧
      Plead S A H d ε δ ≤ ε / 6 ∧
      Plow S A H d ε δ ≤ ε / 6)

theorem checkedLogInversionAndSampleBound : logInversionAndSampleBound := by
  refine ⟨?_, ?_⟩
  · intro M hM
    exact log_inversion hM
  · intro S A H d hS hA hH hd ε δ hε0 hε1 hδ0 hδ1
    exact ⟨paramK_le_explicitBound hS hA hH hd hε0 hε1 hδ0 hδ1,
      Pzeta_le hS hA hH hd hε0 hε1 hδ0 hδ1,
      Plead_le hS hA hH hd hε0 hε1 hδ0 hδ1,
      Plow_le hS hA hH hd hε0 hε1 hδ0 hδ1⟩

def mainTheorem : Prop :=
  ∀ {S A H d : ℕ}, 1 ≤ S → ∀ (hA : 1 ≤ A) (hH : 1 ≤ H), 1 ≤ d →
    ∀ (x₁ : Fin S) {r : Fin H → Fin S → Fin A → Fin d → ℝ}, ValidReward r →
    ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    ∃ alg : PrefFreeAlg S A H d,
      1 ≤ alg.K ∧
      (alg.K : ℝ) ≤ explicitEpisodeBound S A H d ε δ ∧
      ∀ {P : Fin S → Fin A → Fin S → ℝ}, ValidKernel P →
        probEvent (algStepKernel P x₁ alg.explore) (fun ω =>
          ∀ w : Fin d → ℝ, InSimplex w →
            bellmanVStar hA P r w 0 x₁ - bellmanV P r (detToRand (alg.rule ω w)) w 0 x₁ ≤ ε ∧
            ∀ π' : Fin H → Fin S → Fin A → ℝ, ValidPolicy π' →
              trajValue hH P r π' x₁ w - trajValue hH P r (detToRand (alg.rule ω w)) x₁ w ≤ ε) ≥
        1 - δ

theorem checkedMainTheorem : mainTheorem := by
  intro S A H d hS hA hH hd x₁ r hr ε δ hε0 hε1 hδ0 hδ1
  exact main_theorem_pref_free_morl hS hA hH hd x₁ hr hε0 hε1 hδ0 hδ1

end Certificate

end

end FrontierRL.PrefFreeMORL555

-- Public target comparisons and axiom reports.
example : FrontierRL.PrefFreeMORL555.Certificate.mdpModelAndLtv := FrontierRL.PrefFreeMORL555.Certificate.checkedMdpModelAndLtv
#print axioms FrontierRL.PrefFreeMORL555.Certificate.checkedMdpModelAndLtv
example : FrontierRL.PrefFreeMORL555.Certificate.concentrationAndGrids := FrontierRL.PrefFreeMORL555.Certificate.checkedConcentrationAndGrids
#print axioms FrontierRL.PrefFreeMORL555.Certificate.checkedConcentrationAndGrids
example : FrontierRL.PrefFreeMORL555.Certificate.dominationAndVariance := FrontierRL.PrefFreeMORL555.Certificate.checkedDominationAndVariance
#print axioms FrontierRL.PrefFreeMORL555.Certificate.checkedDominationAndVariance
example : FrontierRL.PrefFreeMORL555.Certificate.logInversionAndSampleBound := FrontierRL.PrefFreeMORL555.Certificate.checkedLogInversionAndSampleBound
#print axioms FrontierRL.PrefFreeMORL555.Certificate.checkedLogInversionAndSampleBound
example : FrontierRL.PrefFreeMORL555.Certificate.mainTheorem := FrontierRL.PrefFreeMORL555.Certificate.checkedMainTheorem
#print axioms FrontierRL.PrefFreeMORL555.Certificate.checkedMainTheorem

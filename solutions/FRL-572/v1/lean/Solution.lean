import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace FrontierRL.Window572

open Finset Real
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

-- Normalized information in the first n pulls of a fresh consecutive block.
def info (c : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, c i

structure Cross (c : ℕ → ℝ) (z : ℝ) (n : ℕ) : Prop where
  hit : z ≤ info c n
  before : ∀ m, m < n → info c m < z

theorem Cross.minimal {c : ℕ → ℝ} {z : ℝ} {n m : ℕ} (h : Cross c z n)
    (hm : z ≤ info c m) : n ≤ m := le_of_not_gt (fun e => (h.before m e).not_ge hm)

theorem Cross.positive {c : ℕ → ℝ} {z : ℝ} {n : ℕ} (h : Cross c z n)
    (hz : 0 < z) : 0 < n := by
  by_contra! he
  have hn := h.hit
  simp [info, Nat.eq_zero_of_le_zero he] at hn
  linarith

theorem info_super {c : ℕ → ℝ} (hm : Monotone c) (n k : ℕ) :
    info c n + info c k ≤ info c (n+k) := by
  unfold info
  rw [sum_range_add]
  exact add_le_add le_rfl (sum_le_sum (fun i _ => hm (Nat.le_add_left i n)))

theorem info_blocks {c : ℕ → ℝ} (hm : Monotone c) (n k : ℕ) :
    (k:ℝ) * info c n ≤ info c (k*n) := by
  induction k with
  | zero => simp [info]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add ih le_rfl).trans (info_super hm _ _)

theorem first_exists {c : ℕ → ℝ} (hn : ∀ i, 0 ≤ c i) (hm : Monotone c)
    {M : ℕ} (hM : 0 < c M) (z : ℝ) : ∃ n, Cross c z n := by
  have h : 0 < info c (M+1) := by
    unfold info
    rw [sum_range_succ]
    exact add_pos_of_nonneg_of_pos (sum_nonneg (fun i _ => hn i)) hM
  have hh : ∃ k, z ≤ info c k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (z / info c (M+1))
    exact ⟨k*(M+1), ((div_lt_iff₀ h).mp hk).le.trans (info_blocks hm _ _)⟩
  classical
  exact ⟨Nat.find hh, Nat.find_spec hh, fun m he => lt_of_not_ge (Nat.find_min hh he)⟩

def precision (Δ : ℝ) (g : ℕ → ℝ) (M i : ℕ) : ℝ :=
  Δ^2 * g (min i M)^2

theorem precision_shape (Δ : ℝ) (M : ℕ) (g : ℕ → ℝ)
    (h : ∀ i, 0 ≤ g i) (hm : Monotone g) :
    Monotone (precision Δ g M) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h _) (hm (min_le_min_right M hij)) _)
    (sq_nonneg _)

theorem precision_cross {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) (g : ℕ → ℝ)
    (h : ∀ i, 0 ≤ g i) (hm : Monotone g) (hp : 0 < g M) (z : ℝ) :
    ∃ n, Cross (precision Δ g M) z n := by
  apply first_exists (M := M) _ (precision_shape Δ M _ h hm)
  · simp only [precision, min_self]
    positivity
  · intro i
    unfold precision
    positivity

theorem supported_window (Δ : ℝ) (g : ℕ → ℝ) (h : ∀ i, 0 ≤ g i)
    (hm : Monotone g) (n M : ℕ) (u v : ℕ → ℕ)
    (hu : ∀ i < n, u i ≤ min i M) (hv : ∀ i < n, min i M ≤ v i) :
    (∑ i ∈ range n, Δ^2 * g (u i)^2) ≤ info (precision Δ g M) n ∧
    info (precision Δ g M) n ≤ ∑ i ∈ range n, Δ^2 * g (v i)^2 := by
  constructor
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (h _) (hm (hu i (mem_range.mp hi))) _) (sq_nonneg _)
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (h _) (hm (hv i (mem_range.mp hi))) _) (sq_nonneg _)

-- The baseline n0 is the number of pulls for one unit of information.
def level (T K n₀ : ℕ) : ℝ :=
  1 + max 0 (Real.log ((T:ℝ) / (K*n₀)))

theorem level_one (T K n₀ : ℕ) : 1 ≤ level T K n₀ := by
  unfold level
  exact le_add_of_nonneg_right (le_max_left _ _)

theorem level_controls {T K n₀ : ℕ} (hT : 0 < T) (hK : 0 < K) (hn : 0 < n₀) :
    (T:ℝ) * Real.exp (-level T K n₀) ≤ K * (n₀:ℝ) := by
  have hl : Real.log (T / ((K:ℝ)*n₀)) ≤ level T K n₀ :=
    le_trans (le_max_right _ _) (le_add_of_nonneg_left (by norm_num))
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ (by positivity)).mp ((Real.log_le_iff_le_exp (by positivity)).mp hl)

theorem crossing_growth {c : ℕ → ℝ} (hm : Monotone c)
    {n₀ q : ℕ} {L : ℝ} (hn : Cross c 1 n₀) (hq : Cross c L q)
    (hL : 1 ≤ L) : n₀ ≤ q ∧ (q : ℝ) ≤ 2 * Real.exp ((L-1)/2) * n₀ := by
  refine ⟨hn.minimal (le_trans hL hq.hit), ?_⟩
  have h : q ≤ ⌈L⌉₊ * n₀ := by
    apply hq.minimal
    refine le_trans ?_ (info_blocks hm _ _)
    exact (Nat.le_ceil L).trans (le_mul_of_one_le_right (by positivity) hn.hit)
  have hg : (⌈L⌉₊ : ℝ) ≤ 2 * Real.exp ((L-1)/2) := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
    linarith [Real.add_one_le_exp ((L-1)/2)]
  calc
    _ ≤ ((⌈L⌉₊ * n₀ : ℕ):ℝ) := by exact_mod_cast h
    _ ≤ _ := by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hg (by positivity)

theorem information_scale {T K n₀ q : ℕ}
    (hT : 0 < T) (hK : 0 < K) (hn : 0 < n₀)
    (hq : (q:ℝ) ≤ 2 * Real.exp ((level T K n₀-1)/2) * n₀) :
    Real.exp ((level T K n₀-1)/2) * min (T:ℝ) (K*(q:ℝ)) ≤ 2*T := by
  let x : ℝ := T / ((K:ℝ)*n₀)
  by_cases small : Real.log x ≤ 0
  · have h : level T K n₀ = 1 := by
      unfold level
      rw [max_eq_left small, add_zero]
    rw [h, sub_self, zero_div, Real.exp_zero, one_mul]
    linarith [min_le_left (T:ℝ) (K*(q:ℝ)), Nat.cast_nonneg (α := ℝ) T]
  · let a : ℝ := (level T K n₀-1)/2
    have hx : 0 < x := by unfold x; positivity
    have he : Real.exp a * Real.exp a = x := by
      rw [← Real.exp_add]
      have h : a+a = Real.log x := by
        unfold a level
        rw [max_eq_right (le_of_not_ge small)]
        ring
      rw [h, Real.exp_log hx]
    calc
      _ ≤ Real.exp a * (K * (2 * Real.exp a * (n₀:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hq (by positivity))
      _ = 2 * ((Real.exp a * Real.exp a) * (K*(n₀:ℝ))) := by ring
      _ = _ := by
        rw [he]
        unfold x
        rw [div_mul_cancel₀ _ (by positivity)]

-- For a hard alternative record at most m observations of the changed arm.
def cut (q T : ℕ) : ℕ := min (q/16) (T/2)

theorem cut_length (q T : ℕ) : 2 * cut q T ≤ T := by
  unfold cut
  omega

theorem cut_information {c : ℕ → ℝ} (hm : Monotone c)
    {q : ℕ} {L : ℝ} (hL : 1 ≤ L) (hq : Cross c L q) (T : ℕ) :
    15 * info c (cut q T) < L := by
  have hp := hq.positive (by linarith)
  have h : 15 * cut q T < q := by unfold cut; omega
  have hc := (info_blocks hm (cut q T) 15).trans_lt (hq.before _ h)
  norm_num at hc
  exact hc

theorem cut_size {K : ℕ} (hK : 2 ≤ K) (q T : ℕ) :
    min (T:ℝ) (K * (q:ℝ)) ≤ 32 * ((K:ℝ) - 1) * (cut q T + (1:ℝ)) := by
  have h : (2:ℝ) ≤ K := by exact_mod_cast hK
  unfold cut
  by_cases hs : q/16 ≤ T/2
  · rw [min_eq_left hs]
    have hm : (q:ℝ) ≤ 16 * ((↑(q/16 : ℕ):ℝ) + 1) := by
      exact_mod_cast (show q ≤ 16 * (q/16 + 1) by omega)
    refine le_trans (min_le_right _ _) ?_
    calc
      _ ≤ (K:ℝ) * (16 * ((↑(q/16 : ℕ):ℝ)+1)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ K - 2)
          (by positivity : (0:ℝ) ≤ (↑(q/16 : ℕ):ℝ)+1)]
  · rw [min_eq_right (le_of_not_ge hs)]
    have ht : (T:ℝ) ≤ 2 * ((↑(T/2 : ℕ):ℝ)+1) := by
      exact_mod_cast (show T ≤ 2 * (T/2 + 1) by omega)
    exact (min_le_left _ _).trans (ht.trans (mul_le_mul_of_nonneg_right
      (by linarith) (by positivity)))

theorem null_event {K T q : ℕ} (hK : 2 ≤ K) {r a : ℝ}
    (hr : r < min (T:ℝ) (K*(q:ℝ)) / 256)
    (h : ((K:ℝ)-1) * (cut q T + (1:ℝ)) * (1-a) ≤ r) :
    1/2 ≤ a := by
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hp : 0 < ((K:ℝ)-1) * (cut q T + (1:ℝ)) :=
    mul_pos (by linarith) (by positivity)
  by_contra! bad
  have hh := mul_lt_mul_of_pos_left (by linarith : (1:ℝ)/2 < 1-a) hp
  linarith [cut_size hK q T]

theorem alternate_event {T q : ℕ} {r b : ℝ} (hb : 0 ≤ b)
    (h : ((T:ℝ)-cut q T) * b ≤ r) : (T:ℝ)*b ≤ 2*r := by
  have h' : 2 * (cut q T : ℝ) ≤ T := by exact_mod_cast cut_length q T
  nlinarith

-- One choice of the dual parameter in the change-of-measure argument.
def exponent (L : ℝ) : ℝ := Real.log 4 + (L-1)/2

theorem dual_lower (L : ℝ) : 3/4+(L-1)/2 ≤ exponent L := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4⁻¹ by norm_num)
  rw [Real.log_inv] at h
  unfold exponent
  linarith

theorem rare_alternative {L r b S T : ℝ} (hT : 0 < T) (hr : r < S/256)
    (hs : Real.exp ((L-1)/2) * S ≤ 2*T) (hb : T*b ≤ 2*r) :
    Real.exp (exponent L) * b < 1/16 := by
  have hh : T * b < S/128 := by linarith
  have hh' := mul_lt_mul_of_pos_left hh (Real.exp_pos ((L-1)/2))
  apply lt_of_mul_lt_mul_left _ hT.le
  unfold exponent
  rw [Real.exp_add, Real.exp_log (by norm_num)]
  linarith

theorem dual_gap {a b D L : ℝ} (hL : 1 ≤ L) (ha : 1/2 ≤ a) (hb : 0 ≤ b)
    (h : Real.exp (exponent L) * b < 1/16)
    (hd : exponent L * a - (Real.exp (exponent L)-1)*b ≤ D) :
    2*L/15 < D := by
  have hp : 0 ≤ exponent L := by linarith [dual_lower L]
  have he := mul_le_mul_of_nonneg_left ha hp
  linarith [dual_lower L]

-- The change-of-measure hypothesis below is an expectation inequality for the
-- event that arm j is pulled at most m times. D denotes the stopped divergence.
theorem stopped_lower {c : ℕ → ℝ} (hm : Monotone c)
    {T K n₀ q : ℕ} (hT : 0 < T) (hK : 2 ≤ K)
    (hn : Cross c 1 n₀) (hq : Cross c (level T K n₀) q)
    {a b r D : ℝ} (hb : 0 ≤ b)
    (h0 : ((K:ℝ)-1) * (cut q T + (1:ℝ)) * (1-a) ≤ r)
    (h1 : ((T:ℝ)-cut q T) * b ≤ r)
    (hd : exponent (level T K n₀) * a -
      (Real.exp (exponent (level T K n₀))-1)*b ≤ D)
    (hc : D ≤ 2 * info c (cut q T)) :
    min (T:ℝ) (K*(q:ℝ)) / 256 ≤ r := by
  by_contra! bad
  have hl := level_one T K n₀
  have hscale := information_scale hT (show 0 < K by omega)
    (hn.positive (by norm_num)) (crossing_growth hm hn hq hl).2
  have ha := null_event hK bad h0
  have hrare := rare_alternative (by exact_mod_cast hT) bad hscale (alternate_event hb h1)
  linarith [dual_gap hl ha hb hrare hd, cut_information hm hl hq T]

-- Continuous observations. The likelihood ratio below is oriented from the
-- reference observation law to the alternative.

def llr (x y z : ℝ) : ℝ :=
  Real.log (gaussianPDFReal x 1 z / gaussianPDFReal y 1 z)

theorem llr_formula (x y z : ℝ) :
    llr x y z = (x-y)*z + (y^2-x^2)/2 := by
  unfold llr
  have h := Real.pi_pos
  simp only [gaussianPDFReal, NNReal.coe_one]
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_exp]
  ring

theorem llr_integrable (x y : ℝ) : Integrable (llr x y) (gaussianReal x 1) := by
  have hi : Integrable (fun z => z) (gaussianReal x 1) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  have he : llr x y = fun z => (x-y)*id z + (y^2-x^2)/2 := funext (llr_formula x y)
  rw [he]
  exact (hi.const_mul _).add (integrable_const _)

theorem llr_integral (x y : ℝ) :
    ∫ z, llr x y z ∂gaussianReal x 1 = (y-x)^2 / 2 := by
  have hi : Integrable (fun z => z) (gaussianReal x 1) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  simp_rw [llr_formula]
  rw [integral_add (hi.const_mul _) (integrable_const _),
    integral_const_mul, integral_const]
  simp [Measure.real, integral_id_gaussianReal]
  ring

theorem per_pull (Δ w : ℝ) :
    ∫ z, llr ((1/2-Δ)*w) ((1/2+Δ)*w) z ∂gaussianReal ((1/2-Δ)*w) 1 =
      2 * (Δ^2 * w^2) := by
  rw [llr_integral]
  ring

theorem variational_point (s z e : ℝ) (he : e = 0 ∨ e = 1) :
    s*e + 1 - (Real.exp (-z) + (Real.exp s - 1) * (Real.exp (-z) * e)) ≤ z := by
  rcases he with rfl | rfl
  · linarith [Real.add_one_le_exp (-z)]
  · have h := Real.add_one_le_exp (s + -z)
    rw [Real.exp_add] at h
    linarith

-- Tilted indicator inequality, with u the log reference-to-alternative density.
theorem dual_test {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : ℝ) (u f : Ω → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hu : Integrable u P) (hi : Integrable f P)
    (hv : Integrable (fun x => Real.exp (-u x)) P)
    (hvf : Integrable (fun x => Real.exp (-u x) * f x) P)
    (h1 : ∫ x, Real.exp (-u x) ∂P = 1) :
    s * (∫ x, f x ∂P) - (Real.exp s - 1) * (∫ x, Real.exp (-u x) * f x ∂P) ≤
    ∫ x, u x ∂P := by
  have h₀ := (hi.const_mul s).add (integrable_const 1)
  have h₂ := hv.add (hvf.const_mul (Real.exp s - 1))
  have h := integral_mono (h₀.sub h₂) hu (fun x => variational_point s (u x) (f x) (hf x))
  simp only [Pi.sub_apply, Pi.add_apply] at h
  erw [integral_sub h₀ h₂, integral_add (hi.const_mul _) (integrable_const _),
    integral_add hv (hvf.const_mul _), integral_const_mul, integral_const_mul, h1] at h
  simp [Measure.real] at h
  linarith

-- The tournament numbers stages starting at zero.
def allocation (q s : ℕ) : ℕ := (4*(s+2))*q

theorem block_information {c : ℕ → ℝ} (hm : Monotone c) {q : ℕ} {L : ℝ}
    (hq : Cross c L q) (s : ℕ) :
    4*((s:ℝ)+2)*L ≤ info c (allocation q s) := by
  refine le_trans ?_ (info_blocks hm q (4*(s+2)))
  push_cast
  exact mul_le_mul_of_nonneg_left hq.hit (by positivity)

theorem gaussian_mgf (v : ℝ≥0) :
    HasSubgaussianMGF id v (gaussianReal 0 v) := by
  refine ⟨fun t => integrable_exp_mul_gaussianReal t, ?_⟩
  intro t
  rw [mgf_id_gaussianReal]
  simp

theorem gaussian_tail (v : ℝ≥0) (hv : 0 < (v:ℝ))
    {Δ gap a : ℝ} (hΔ : 0 < Δ) (hg : Δ ≤ gap) (hp : 2*a*(v:ℝ) ≤ Δ^2) :
    (gaussianReal 0 v).real {x | gap ≤ x} ≤ Real.exp (-a) := by
  have h := (gaussian_mgf v).measure_ge_le (hΔ.le.trans hg)
  refine h.trans (Real.exp_le_exp.mpr ?_)
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_le_sq' (by linarith : -gap ≤ Δ) hg]

theorem variance_charge {L Δ u v : ℝ} (s : ℕ)
    (hu : 0 < u) (hv : 0 < v)
    (hu' : 4*((s:ℝ)+2)*L ≤ Δ^2 * u) (hv' : 4*((s:ℝ)+2)*L ≤ Δ^2 * v) :
    2*(((s:ℝ)+2)*L)*(1/u + 1/v) ≤ Δ^2 := by
  have h₀ : 2*(((s:ℝ)+2)*L)/u ≤ Δ^2/2 := by
    rw [div_le_iff₀ hu]
    linarith
  have h₁ : 2*(((s:ℝ)+2)*L)/v ≤ Δ^2/2 := by
    rw [div_le_iff₀ hv]
    linarith
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one]
  linarith

theorem pairing_error {c : ℕ → ℝ} (hm : Monotone c) {q : ℕ} {L : ℝ}
    (hq : Cross c L q) (s : ℕ) {Δ gap u v : ℝ}
    (hΔ : 0 < Δ) (hg : Δ ≤ gap) (hu : 0 < u) (hv : 0 < v)
    (hu' : info c (allocation q s) ≤ Δ^2 * u)
    (hv' : info c (allocation q s) ≤ Δ^2 * v)
    (σ : ℝ≥0) (hσ : (σ:ℝ) = 1/u + 1/v) :
    (gaussianReal 0 σ).real {x | gap ≤ x} ≤ Real.exp (-(((s:ℝ)+2)*L)) := by
  have h := block_information hm hq s
  apply gaussian_tail σ (by rw [hσ]; positivity) hΔ hg
  rw [hσ]
  exact variance_charge s hu hv (h.trans hu') (h.trans hv')

-- The current count includes a possible bye. Surviving a bye costs no pulls.
def survivors (K : ℕ) : ℕ → ℕ
  | 0 => K
  | s+1 => (survivors K s + 1)/2

theorem survivors_budget (K s : ℕ) :
    (survivors K s - 1) * 2^s ≤ K := by
  induction s with
  | zero => simp [survivors]
  | succ s ih =>
    have h : (survivors K (s+1) - 1) * 2 ≤ survivors K s - 1 := by
      rw [survivors]
      omega
    rw [pow_succ', ← mul_assoc]
    exact (Nat.mul_le_mul_right _ h).trans ih

theorem finishes (K : ℕ) : survivors K K ≤ 1 := by
  have h := survivors_budget K K
  by_contra! bad
  have hg := Nat.lt_two_pow_self (n := K)
  have hm : 1 * 2^K ≤ (survivors K K - 1) * 2^K := by
    exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem stage_size (K s : ℕ) (h : 2 ≤ survivors K s) :
    (survivors K s:ℝ) ≤ 2*K / (2:ℝ)^s := by
  rw [le_div_iff₀ (by positivity)]
  have h' : survivors K s ≤ 2*(survivors K s-1) := by omega
  have hb := Nat.mul_le_mul_left 2 (survivors_budget K s)
  rw [← mul_assoc] at hb
  exact_mod_cast (Nat.mul_le_mul_right (2^s) h').trans hb

def budget_tail (s : ℕ) : ℝ := (2*(s:ℝ)+6)/2^s

theorem stage_budget (K q s : ℕ) (h : 2 ≤ survivors K s) :
    (survivors K s:ℝ) * allocation q s ≤
      8 * K * q * (budget_tail s - budget_tail (s+1)) := by
  have hs := mul_le_mul_of_nonneg_right (stage_size K s h)
    (Nat.cast_nonneg (α := ℝ) (allocation q s))
  refine hs.trans (le_of_eq ?_)
  unfold allocation budget_tail
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem tournament_length (K q n : ℕ) (pulls : ℕ → ℝ)
    (hp : ∀ s < n, 2 ≤ survivors K s ∧ pulls s ≤ (survivors K s:ℝ) * allocation q s) :
    ∑ s ∈ range n, pulls s ≤ 48*K*(q:ℝ) := by
  calc
    _ ≤ ∑ s ∈ range n, 8*K*(q:ℝ) * (budget_tail s - budget_tail (s+1)) := by
      apply sum_le_sum
      intro s hs
      have h := hp s (mem_range.mp hs)
      exact h.2.trans (stage_budget K q s h.1)
    _ = 8 * K * (q:ℝ) * (6 - budget_tail n) := by
      rw [← mul_sum, sum_range_sub']
      norm_num [budget_tail]
    _ ≤ _ := by
      have h : 0 ≤ 8 * K * (q:ℝ) * budget_tail n := by unfold budget_tail; positivity
      linarith

theorem stage_prob {L : ℝ} (hl : 1 ≤ L) (s : ℕ) :
    Real.exp (-(((s:ℝ)+2)*L)) ≤
      Real.exp (-L)^(s+1) - Real.exp (-L)^(s+2) := by
  have h : 2 * Real.exp (-L) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp L]
  have he : Real.exp (-(((s:ℝ)+2)*L)) = Real.exp (-L)^(s+2) := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [he, pow_succ _ (s+1)]
  nlinarith [mul_le_mul_of_nonneg_right h
    (show 0 ≤ (Real.exp (-L))^(s+1) by positivity)]

-- Charge a loss only at the first stage that eliminates the best arm.
theorem path_error {L : ℝ} (hl : 1 ≤ L) (n : ℕ) (loss : ℕ → ℝ)
    (h : ∀ s < n, loss s ≤ Real.exp (-(((s:ℝ)+2)*L))) :
    ∑ s ∈ range n, loss s ≤ Real.exp (-L) := by
  calc
    _ ≤ ∑ s ∈ range n, (Real.exp (-L)^(s+1) - Real.exp (-L)^((s+1)+1)) := by
      apply sum_le_sum
      intro s hs
      exact (h s (mem_range.mp hs)).trans (stage_prob hl s)
    _ = Real.exp (-L) - Real.exp (-L)^(n+1) := by
      rw [sum_range_sub' (fun i => Real.exp (-L)^(i+1))]
      simp
    _ ≤ _ := sub_le_self _ (by positivity)

theorem tournament_upper {T K n₀ q : ℕ}
    (hT : 0 < T) (hK : 0 < K) {c : ℕ → ℝ} (hm : Monotone c)
    (hn : Cross c 1 n₀) (hq : Cross c (level T K n₀) q)
    (n : ℕ) (pulls loss : ℕ → ℝ)
    (hp : ∀ s < n, 2 ≤ survivors K s ∧ pulls s ≤ (survivors K s:ℝ) * allocation q s)
    (he : ∀ s < n, loss s ≤ Real.exp (-(((s:ℝ)+2)*level T K n₀)))
    {r : ℝ} (hr : r ≤ 2*((∑ s ∈ range n, pulls s) + T * ∑ s ∈ range n, loss s))
    (hcap : r ≤ 2*T) : r ≤ 98 * min (T:ℝ) (K*(q:ℝ)) := by
  have hl := level_one T K n₀
  have h₀ := (crossing_growth hm hn hq hl).1
  have h₁ := level_controls hT hK (hn.positive (by norm_num))
  have h₂ : (K:ℝ) * n₀ ≤ K*(q:ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h₀) (by positivity)
  have hb := mul_le_mul_of_nonneg_left (path_error hl n loss he) (Nat.cast_nonneg (α := ℝ) T)
  rcases le_total (T:ℝ) (K*(q:ℝ)) with h | h
  · rw [min_eq_left h]
    linarith [Nat.cast_nonneg (α := ℝ) T]
  · rw [min_eq_right h]
    linarith [tournament_length K q n pulls hp]

-- Invert the information curve for the linear frequency response.
def linear (Δ : ℝ) (M : ℕ) := precision Δ (fun i => (i:ℝ)/M) M

def root (x : ℝ) := x ^ ((1:ℝ)/3)

def lengthScale (Δ : ℝ) (M : ℕ) (z : ℝ) :=
  max (z/Δ^2) (root ((M:ℝ)^2*z/Δ^2))

theorem cubed {x : ℝ} (hx : 0 ≤ x) : (root x)^3 = x := by
  unfold root
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem linear_upper (Δ : ℝ) {M : ℕ} (hM : 0 < M) (n : ℕ) :
    info (linear Δ M) n ≤ Δ^2 * n ∧
    info (linear Δ M) n ≤ Δ^2 * (n:ℝ)^3 / (M:ℝ)^2 := by
  have hp : 0 < (M : ℝ) := by exact_mod_cast hM
  have h (i : ℕ) : ((min i M : ℕ) : ℝ)/M ≤ 1 :=
    (div_le_one hp).mpr (by exact_mod_cast min_le_right i M)
  constructor
  · calc
      _ ≤ ∑ _i ∈ range n, Δ^2 := by
        apply sum_le_sum
        intro i _
        exact mul_le_of_le_one_right (sq_nonneg _)
          (pow_le_one₀ (by positivity) (h i))
      _ = _ := by simp [mul_comm]
  · calc
      _ ≤ ∑ _i ∈ range n, Δ^2 * ((n:ℝ)/M)^2 := by
        apply sum_le_sum
        intro i hi
        have h₁ : min i M ≤ n := (min_le_left _ _).trans (mem_range.mp hi).le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₁) hp.le) _) (sq_nonneg _)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

theorem linear_floor {Δ z : ℝ} {M q : ℕ} (hd : 0 < Δ) (hM : 0 < M)
    (hz : 1 ≤ z) (hq : Cross (linear Δ M) z q) : lengthScale Δ M z ≤ q := by
  have hu := linear_upper Δ hM q
  have h := hq.hit.trans hu.2
  refine max_le ?_ ?_
  · rw [div_le_iff₀ (by positivity), mul_comm]
    exact hq.hit.trans hu.1
  · have hp : 0 ≤ z := by linarith
    apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) (by positivity)
    rw [cubed (by positivity), div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h
    linarith

theorem linear_back {M n : ℕ} (Δ : ℝ) :
    (n:ℝ) * (Δ^2 * (((min n M : ℕ) : ℝ)/M)^2) ≤ info (linear Δ M) (n+n) := by
  unfold info
  rw [sum_range_add]
  have hp : 0 ≤ ∑ i ∈ range n, linear Δ M i := by
    apply sum_nonneg
    intro i _
    unfold linear precision
    positivity
  apply le_trans _ (le_add_of_nonneg_left hp)
  calc
    _ = ∑ _i ∈ range n, linear Δ M n := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      apply precision_shape Δ M (fun j => (j:ℝ)/M) _ _ (Nat.le_add_right _ _)
      · intro j
        positivity
      · intro j k hjk
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) (by positivity)

theorem scale_baseline {Δ z : ℝ} (hd : 0 < Δ) (hd' : Δ ≤ 1/4)
    (hz : 1 ≤ z) (M : ℕ) : 2 ≤ lengthScale Δ M z := by
  apply le_trans _ (le_max_left _ _)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem linear_ceiling {Δ z : ℝ} {M q : ℕ} (hd : 0 < Δ) (hd' : Δ ≤ 1/4)
    (hM : 0 < M) (hz : 1 ≤ z) (hq : Cross (linear Δ M) z q) :
    (q:ℝ) ≤ 3 * lengthScale Δ M z := by
  let n := ⌈lengthScale Δ M z⌉₊
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have he : lengthScale Δ M z ≤ n := Nat.le_ceil _
  have hp : 0 ≤ z := by linarith
  have hi : q ≤ n+n := by
    apply hq.minimal
    apply le_trans _ (linear_back Δ)
    rcases le_total n M with h | h
    · rw [min_eq_left h]
      have h₀ : root ((M:ℝ)^2*z/Δ^2) ≤ n := (le_max_right _ _).trans he
      have h₁ := pow_le_pow_left₀ (show 0 ≤ root ((M:ℝ)^2*z/Δ^2)
        by unfold root; positivity) h₀ 3
      rw [cubed (by positivity), div_le_iff₀ (by positivity)] at h₁
      field_simp
      linarith
    · rw [min_eq_right h, div_self hm.ne', one_pow, mul_one]
      exact (div_le_iff₀ (by positivity)).mp ((le_max_left _ _).trans he)
  have hq' : (q:ℝ) ≤ (n:ℝ)+n := by exact_mod_cast hi
  have hl := scale_baseline hd hd' hz M
  have hn : (n:ℝ) < lengthScale Δ M z + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

def effective (T K : ℕ) (b : ℝ) := 1 + max 0 (Real.log (T / ((K:ℝ)*b)))

theorem adjust_log {T K n₀ : ℕ} (hT : 0 < T) (hK : 0 < K)
    {b : ℝ} (hb : 0 < b) (h₁ : b ≤ n₀) (h₂ : (n₀:ℝ) ≤ 3*b) :
    level T K n₀ ≤ effective T K b ∧ effective T K b ≤ 3 * level T K n₀ := by
  have hn : 0 < (n₀:ℝ) := lt_of_lt_of_le hb h₁
  have h₃ : (T:ℝ)/(K*(n₀:ℝ)) ≤ T/(K*b) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h₄ : (T:ℝ)/(K*b) ≤ 3 * (T/(K*(n₀:ℝ))) := by
    field_simp
    linarith
  have hx := Real.log_le_log (by positivity) h₄
  rw [Real.log_mul (by norm_num) (by positivity)] at hx
  have hg := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
  constructor
  · exact add_le_add le_rfl (max_le_max le_rfl (Real.log_le_log (by positivity) h₃))
  · unfold effective level
    have h₅ := le_max_right (0:ℝ) (Real.log (T/((K:ℝ)*n₀)))
    have h₆ := le_max_left (0:ℝ) (Real.log (T/((K:ℝ)*n₀)))
    rcases le_total (Real.log (T/((K:ℝ)*b))) 0 with h | h
    · rw [max_eq_left h]
      linarith
    · rw [max_eq_right h]
      linarith

theorem scale_monotone (Δ : ℝ) (M : ℕ) {z v : ℝ} (hz : 1 ≤ z) (hzv : z ≤ v) :
    lengthScale Δ M z ≤ lengthScale Δ M v := by
  have hp : (0:ℝ) ≤ z := by linarith
  unfold lengthScale root
  exact max_le_max (div_le_div_of_nonneg_right hzv (sq_nonneg _))
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hzv (by positivity)) (sq_nonneg _)) (by norm_num))

theorem scale_growth {Δ z v : ℝ} (M : ℕ) (hz : 1 ≤ z) (hv : v ≤ 3*z)
    (hp : z ≤ v) : lengthScale Δ M v ≤ 3 * lengthScale Δ M z := by
  have hz' : 0 ≤ z := by linarith
  have hv' : 0 ≤ v := by linarith
  unfold lengthScale
  apply max_le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hv (sq_nonneg _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) (by unfold root; positivity)
    rw [cubed (by positivity), mul_pow, cubed (by positivity), ← mul_div_assoc]
    have hb := mul_le_mul_of_nonneg_left (show v ≤ 27*z by linarith) (sq_nonneg (M:ℝ))
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

def prediction (Δ : ℝ) (M T K : ℕ) :=
  lengthScale Δ M (effective T K (lengthScale Δ M 1))

theorem window_rate {Δ : ℝ} {M T K n₀ q : ℕ}
    (hd : 0 < Δ) (hd' : Δ ≤ 1/4) (hM : 0 < M)
    (hT : 0 < T) (hK : 0 < K)
    (hn : Cross (linear Δ M) 1 n₀)
    (hq : Cross (linear Δ M) (level T K n₀) q) :
    prediction Δ M T K ≤ 3 * (q:ℝ) ∧ (q:ℝ) ≤ 3 * prediction Δ M T K := by
  have hb := scale_baseline hd hd' le_rfl M
  have ha := adjust_log hT hK (by linarith : 0 < lengthScale Δ M 1)
    (linear_floor hd hM le_rfl hn) (linear_ceiling hd hd' hM le_rfl hn)
  have hl := level_one T K n₀
  constructor
  · exact (scale_growth M hl ha.2 ha.1).trans
      (mul_le_mul_of_nonneg_left (linear_floor hd hM hl hq) (by norm_num))
  · exact (linear_ceiling hd hd' hM hl hq).trans
      (mul_le_mul_of_nonneg_left (scale_monotone Δ M hl ha.1) (by norm_num))

-- Price the likelihood of an adaptive, padded transcript. Index w by pull
-- number of the changed arm, using zero after the last recorded observation.
theorem charge_observations {M m : ℕ} (Δ : ℝ) (g w : ℕ → ℝ)
    (hw : ∀ i < m, 0 ≤ w i ∧ w i ≤ g (min i M)) :
    (∑ i ∈ range m, 2 * (Δ^2 * w i ^ 2)) ≤ 2 * info (precision Δ g M) m := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i hi
  have h := hw i (mem_range.mp hi)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2 _) (sq_nonneg _)

theorem expected_charge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {M m : ℕ} (Δ : ℝ) (g : ℕ → ℝ) (w : Ω → ℕ → ℝ)
    (hw : ∀ x i, i < m → 0 ≤ w x i ∧ w x i ≤ g (min i M))
    (hi : Integrable (fun x => ∑ i ∈ range m, 2 * (Δ^2 * w x i ^ 2)) P) :
    (∫ x, ∑ i ∈ range m, 2 * (Δ^2 * w x i ^ 2) ∂P) ≤ 2 * info (precision Δ g M) m := by
  have h := integral_mono hi (integrable_const (2 * info (precision Δ g M) m))
    (fun x => charge_observations Δ g (w x) (hw x))
  simpa [Measure.real] using h

theorem null_charge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (a f : Ω → ℝ) (c r : ℝ)
    (ha : Integrable a P) (hf : Integrable f P)
    (he : ∀ x, c * (1-f x) ≤ a x) (hb : (∫ x, a x ∂P) ≤ r) :
    c * (1 - ∫ x, f x ∂P) ≤ r := by
  have h := integral_mono (((integrable_const (1:ℝ)).sub hf).const_mul c)
    ha (fun x => he x)
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul, integral_sub (integrable_const 1) hf] at h
  simpa [Measure.real] using h.trans hb

theorem other_charge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a f u : Ω → ℝ) (c r : ℝ)
    (ha : Integrable (fun x => Real.exp (-u x) * a x) P)
    (hf : Integrable (fun x => Real.exp (-u x) * f x) P)
    (he : ∀ x, c * f x ≤ a x)
    (hb : (∫ x, Real.exp (-u x) * a x ∂P) ≤ r) :
    c * (∫ x, Real.exp (-u x) * f x ∂P) ≤ r := by
  rw [← integral_const_mul]
  apply le_trans _ hb
  apply integral_mono (hf.const_mul c) ha
  intro x
  change c * (Real.exp (-u x) * f x) ≤ Real.exp (-u x) * a x
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he x) (Real.exp_pos _).le

-- f indicates that the stopping threshold was never crossed. Contributions
-- a and b lower-bound the scaled regrets in the two experiments, respectively.
theorem transcript_lower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {M T K n₀ q : ℕ}
    (hT : 0 < T) (hK : 2 ≤ K) (Δ : ℝ) (g : ℕ → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hm : Monotone g)
    (hn : Cross (precision Δ g M) 1 n₀)
    (hq : Cross (precision Δ g M) (level T K n₀) q)
    (a b f u : Ω → ℝ) (w : Ω → ℕ → ℝ) (r : ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1)
    (ha : Integrable a P)
    (hb : Integrable (fun x => Real.exp (-u x) * b x) P)
    (hu : Integrable u P) (hi : Integrable f P)
    (hv : Integrable (fun x => Real.exp (-u x)) P)
    (hvf : Integrable (fun x => Real.exp (-u x) * f x) P)
    (h1 : ∫ x, Real.exp (-u x) ∂P = 1)
    (ha' : ∀ x, ((K:ℝ)-1)*(cut q T+(1:ℝ))*(1-f x) ≤ a x)
    (hb' : ∀ x, ((T:ℝ)-cut q T)*f x ≤ b x)
    (hra : (∫ x, a x ∂P) ≤ r)
    (hrb : (∫ x, Real.exp (-u x) * b x ∂P) ≤ r)
    (hw : ∀ x i, i < cut q T → 0 ≤ w x i ∧ w x i ≤ g (min i M))
    (hw' : Integrable (fun x => ∑ i ∈ range (cut q T), 2 * (Δ^2 * w x i ^ 2)) P)
    (hchain : (∫ x, u x ∂P) =
      ∫ x, ∑ i ∈ range (cut q T), 2 * (Δ^2 * w x i ^ 2) ∂P) :
    min (T:ℝ) (K*(q:ℝ)) / 256 ≤ r := by
  have h0 := null_charge P a f _ r ha hi ha' hra
  have h2 := other_charge P b f u _ r hb hvf hb' hrb
  have h3 : 0 ≤ ∫ x, Real.exp (-u x) * f x ∂P := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (Real.exp_pos _).le
      (by rcases hf x with hx | hx <;> norm_num [hx])
  exact stopped_lower (precision_shape Δ M g hg hm) hT hK hn hq h3 h0 h2
    (dual_test P _ u f hf hu hi hv hvf h1)
    (hchain.le.trans (expected_charge P Δ g w hw hw'))

-- A probability space can encode each stage-start history by padding unused
-- coordinates. A zero conditional loss is allowed for a bye or a prior defeat.
def matchBound (c : ℕ → ℝ) (q s : ℕ) (Δ e : ℝ) : Prop :=
  e ≤ 0 ∨ ∃ (u v gap : ℝ) (σ : ℝ≥0),
    0 < u ∧ 0 < v ∧ Δ ≤ gap ∧
    info c (allocation q s) ≤ Δ^2 * u ∧
    info c (allocation q s) ≤ Δ^2 * v ∧
    (σ : ℝ) = 1/u + 1/v ∧ e ≤ (gaussianReal 0 σ).real {x | gap ≤ x}

theorem conditional_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {q s : ℕ} {c : ℕ → ℝ} (hm : Monotone c)
    {Δ L : ℝ} (hΔ : 0 < Δ) (hq : Cross c L q)
    (loss : Ω → ℝ) (hi : Integrable loss P)
    (hl : ∀ x, matchBound c q s Δ (loss x)) :
    (∫ x, loss x ∂P) ≤ Real.exp (-(((s:ℝ)+2)*L)) := by
  have h (x : Ω) : loss x ≤ Real.exp (-(((s:ℝ)+2)*L)) := by
    rcases hl x with h | ⟨u,v,gap,σ,hu,hv,hg,hu',hv',hσ,he⟩
    · exact h.trans (Real.exp_pos _).le
    · exact he.trans (pairing_error hm hq s hΔ hg hu hv hu' hv' σ hσ)
  simpa [Measure.real] using integral_mono hi
    (integrable_const (Real.exp (-(((s:ℝ)+2)*L)))) h

theorem stagewise_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T K n₀ q : ℕ} {Δ r : ℝ} (hΔ : 0 < Δ)
    (hT : 0 < T) (hK : 0 < K) {c : ℕ → ℝ} (hm : Monotone c)
    (hn : Cross c 1 n₀) (hq : Cross c (level T K n₀) q)
    (n : ℕ) (pulls : ℕ → ℝ) (loss : ℕ → Ω → ℝ)
    (hp : ∀ s < n, 2 ≤ survivors K s ∧ pulls s ≤ (survivors K s:ℝ)*allocation q s)
    (hi : ∀ s < n, Integrable (loss s) P)
    (hl : ∀ s < n, ∀ x, matchBound c q s Δ (loss s x))
    (hr : r ≤ 2*((∑ s ∈ range n, pulls s) + T * ∑ s ∈ range n, ∫ x, loss s x ∂P))
    (hcap : r ≤ 2*T) : r ≤ 98 * min (T:ℝ) (K*(q:ℝ)) := by
  exact tournament_upper hT hK hm hn hq n pulls (fun s => ∫ x, loss s x ∂P) hp
    (fun s hs => conditional_error P hm hΔ hq _ (hi s hs) (hl s hs)) hr hcap

theorem linear_cross {Δ : ℝ} (hd : 0 < Δ) {M : ℕ} (hM : 0 < M) (z : ℝ) :
    ∃ n, Cross (linear Δ M) z n := by
  refine precision_cross hd M (fun i => (i:ℝ)/M) ?_ ?_ ?_ z
  · intro i
    positivity
  · intro i j hij
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  · positivity

theorem cap_comparison (T K : ℕ) {x y : ℝ} (hxy : x ≤ 3*y) :
    min (T:ℝ) (K*x) ≤ 3 * min (T:ℝ) (K*y) := by
  rcases le_total (T:ℝ) (K*y) with h | h
  · rw [min_eq_left h]
    linarith [min_le_left (T:ℝ) (K*x), Nat.cast_nonneg (α := ℝ) T]
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by
      linarith [mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg (α := ℝ) K)])

theorem linear_constants {Δ : ℝ} {M T K n₀ q : ℕ}
    (hd : 0 < Δ) (hd' : Δ ≤ 1/4) (hM : 0 < M)
    (hT : 0 < T) (hK : 0 < K)
    (hn : Cross (linear Δ M) 1 n₀)
    (hq : Cross (linear Δ M) (level T K n₀) q)
    {r : ℝ} (hl : min (T:ℝ) (K*(q:ℝ)) / 256 ≤ r)
    (hu : r ≤ 98 * min (T:ℝ) (K*(q:ℝ))) :
    Δ * min (T:ℝ) (K*prediction Δ M T K) / 768 ≤ Δ*r ∧
    Δ*r ≤ 294 * Δ * min (T:ℝ) (K*prediction Δ M T K) := by
  have h := window_rate hd hd' hM hT hK hn hq
  constructor
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [cap_comparison T K h.1]) hd.le
  · rw [mul_comm 294, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [cap_comparison T K h.2]) hd.le

end

-- Target comparisons and dependency checks.
example : ∀ {c : ℕ → ℝ} {z : ℝ} {n m : ℕ} (_h : Cross c z n) (_hm : z ≤ info c m), n ≤ m := FrontierRL.Window572.Cross.minimal
#print axioms FrontierRL.Window572.Cross.minimal
example : ∀ {c : ℕ → ℝ} {z : ℝ} {n : ℕ} (_h : Cross c z n) (_hz : 0 < z), 0 < n := FrontierRL.Window572.Cross.positive
#print axioms FrontierRL.Window572.Cross.positive
example : ∀ {c : ℕ → ℝ} (_hm : Monotone c) (n k : ℕ), info c n + info c k ≤ info c (n+k) := FrontierRL.Window572.info_super
#print axioms FrontierRL.Window572.info_super
example : ∀ {c : ℕ → ℝ} (_hm : Monotone c) (n k : ℕ), (k:ℝ) * info c n ≤ info c (k*n) := FrontierRL.Window572.info_blocks
#print axioms FrontierRL.Window572.info_blocks
example : ∀ {c : ℕ → ℝ} (_hn : ∀ i, 0 ≤ c i) (_hm : Monotone c) {M : ℕ} (_hM : 0 < c M) (z : ℝ), ∃ n, Cross c z n := FrontierRL.Window572.first_exists
#print axioms FrontierRL.Window572.first_exists
example : ∀ (Δ : ℝ) (M : ℕ) (g : ℕ → ℝ) (_h : ∀ i, 0 ≤ g i) (_hm : Monotone g), Monotone (precision Δ g M) := FrontierRL.Window572.precision_shape
#print axioms FrontierRL.Window572.precision_shape
example : ∀ {Δ : ℝ} (_hΔ : 0 < Δ) (M : ℕ) (g : ℕ → ℝ) (_h : ∀ i, 0 ≤ g i) (_hm : Monotone g) (_hp : 0 < g M) (z : ℝ), ∃ n, Cross (precision Δ g M) z n := FrontierRL.Window572.precision_cross
#print axioms FrontierRL.Window572.precision_cross
example : ∀ (Δ : ℝ) (g : ℕ → ℝ) (_h : ∀ i, 0 ≤ g i) (_hm : Monotone g) (n M : ℕ) (u v : ℕ → ℕ) (_hu : ∀ i < n, u i ≤ min i M) (_hv : ∀ i < n, min i M ≤ v i), (∑ i ∈ range n, Δ^2 * g (u i)^2) ≤ info (precision Δ g M) n ∧ info (precision Δ g M) n ≤ ∑ i ∈ range n, Δ^2 * g (v i)^2 := FrontierRL.Window572.supported_window
#print axioms FrontierRL.Window572.supported_window
example : ∀ (T K n₀ : ℕ), 1 ≤ level T K n₀ := FrontierRL.Window572.level_one
#print axioms FrontierRL.Window572.level_one
example : ∀ {T K n₀ : ℕ} (_hT : 0 < T) (_hK : 0 < K) (_hn : 0 < n₀), (T:ℝ) * Real.exp (-level T K n₀) ≤ K * (n₀:ℝ) := FrontierRL.Window572.level_controls
#print axioms FrontierRL.Window572.level_controls
example : ∀ {c : ℕ → ℝ} (_hm : Monotone c) {n₀ q : ℕ} {L : ℝ} (_hn : Cross c 1 n₀) (_hq : Cross c L q) (_hL : 1 ≤ L), n₀ ≤ q ∧ (q : ℝ) ≤ 2 * Real.exp ((L-1)/2) * n₀ := FrontierRL.Window572.crossing_growth
#print axioms FrontierRL.Window572.crossing_growth
example : ∀ {T K n₀ q : ℕ} (_hT : 0 < T) (_hK : 0 < K) (_hn : 0 < n₀) (_hq : (q:ℝ) ≤ 2 * Real.exp ((level T K n₀-1)/2) * n₀), Real.exp ((level T K n₀-1)/2) * min (T:ℝ) (K*(q:ℝ)) ≤ 2*T := FrontierRL.Window572.information_scale
#print axioms FrontierRL.Window572.information_scale
example : ∀ (q T : ℕ), 2 * cut q T ≤ T := FrontierRL.Window572.cut_length
#print axioms FrontierRL.Window572.cut_length
example : ∀ {c : ℕ → ℝ} (_hm : Monotone c) {q : ℕ} {L : ℝ} (_hL : 1 ≤ L) (_hq : Cross c L q) (T : ℕ), 15 * info c (cut q T) < L := FrontierRL.Window572.cut_information
#print axioms FrontierRL.Window572.cut_information
example : ∀ {K : ℕ} (_hK : 2 ≤ K) (q T : ℕ), min (T:ℝ) (K * (q:ℝ)) ≤ 32 * ((K:ℝ) - 1) * (cut q T + (1:ℝ)) := FrontierRL.Window572.cut_size
#print axioms FrontierRL.Window572.cut_size
example : ∀ {K T q : ℕ} (_hK : 2 ≤ K) {r a : ℝ} (_hr : r < min (T:ℝ) (K*(q:ℝ)) / 256) (_h : ((K:ℝ)-1) * (cut q T + (1:ℝ)) * (1-a) ≤ r), 1/2 ≤ a := FrontierRL.Window572.null_event
#print axioms FrontierRL.Window572.null_event
example : ∀ {T q : ℕ} {r b : ℝ} (_hb : 0 ≤ b) (_h : ((T:ℝ)-cut q T) * b ≤ r), (T:ℝ)*b ≤ 2*r := FrontierRL.Window572.alternate_event
#print axioms FrontierRL.Window572.alternate_event
example : ∀ (L : ℝ), 3/4+(L-1)/2 ≤ exponent L := FrontierRL.Window572.dual_lower
#print axioms FrontierRL.Window572.dual_lower
example : ∀ {L r b S T : ℝ} (_hT : 0 < T) (_hr : r < S/256) (_hs : Real.exp ((L-1)/2) * S ≤ 2*T) (_hb : T*b ≤ 2*r), Real.exp (exponent L) * b < 1/16 := FrontierRL.Window572.rare_alternative
#print axioms FrontierRL.Window572.rare_alternative
example : ∀ {a b D L : ℝ} (_hL : 1 ≤ L) (_ha : 1/2 ≤ a) (_hb : 0 ≤ b) (_h : Real.exp (exponent L) * b < 1/16) (_hd : exponent L * a - (Real.exp (exponent L)-1)*b ≤ D), 2*L/15 < D := FrontierRL.Window572.dual_gap
#print axioms FrontierRL.Window572.dual_gap
example : ∀ {c : ℕ → ℝ} (_hm : Monotone c) {T K n₀ q : ℕ} (_hT : 0 < T) (_hK : 2 ≤ K) (_hn : Cross c 1 n₀) (_hq : Cross c (level T K n₀) q) {a b r D : ℝ} (_hb : 0 ≤ b) (_h0 : ((K:ℝ)-1) * (cut q T + (1:ℝ)) * (1-a) ≤ r) (_h1 : ((T:ℝ)-cut q T) * b ≤ r) (_hd : exponent (level T K n₀) * a - (Real.exp (exponent (level T K n₀))-1)*b ≤ D) (_hc : D ≤ 2 * info c (cut q T)), min (T:ℝ) (K*(q:ℝ)) / 256 ≤ r := FrontierRL.Window572.stopped_lower
#print axioms FrontierRL.Window572.stopped_lower
example : ∀ (x y z : ℝ), llr x y z = (x-y)*z + (y^2-x^2)/2 := FrontierRL.Window572.llr_formula
#print axioms FrontierRL.Window572.llr_formula
example : ∀ (x y : ℝ), Integrable (llr x y) (gaussianReal x 1) := FrontierRL.Window572.llr_integrable
#print axioms FrontierRL.Window572.llr_integrable
example : ∀ (x y : ℝ), ∫ z, llr x y z ∂gaussianReal x 1 = (y-x)^2 / 2 := FrontierRL.Window572.llr_integral
#print axioms FrontierRL.Window572.llr_integral
example : ∀ (Δ w : ℝ), ∫ z, llr ((1/2-Δ)*w) ((1/2+Δ)*w) z ∂gaussianReal ((1/2-Δ)*w) 1 = 2 * (Δ^2 * w^2) := FrontierRL.Window572.per_pull
#print axioms FrontierRL.Window572.per_pull
example : ∀ (s z e : ℝ) (_he : e = 0 ∨ e = 1), s*e + 1 - (Real.exp (-z) + (Real.exp s - 1) * (Real.exp (-z) * e)) ≤ z := FrontierRL.Window572.variational_point
#print axioms FrontierRL.Window572.variational_point
example : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (s : ℝ) (u f : Ω → ℝ) (_hf : ∀ x, f x = 0 ∨ f x = 1) (_hu : Integrable u P) (_hi : Integrable f P) (_hv : Integrable (fun x => Real.exp (-u x)) P) (_hvf : Integrable (fun x => Real.exp (-u x) * f x) P) (_h1 : ∫ x, Real.exp (-u x) ∂P = 1), s * (∫ x, f x ∂P) - (Real.exp s - 1) * (∫ x, Real.exp (-u x) * f x ∂P) ≤ ∫ x, u x ∂P := FrontierRL.Window572.dual_test
#print axioms FrontierRL.Window572.dual_test
example : ∀ {c : ℕ → ℝ} (_hm : Monotone c) {q : ℕ} {L : ℝ} (_hq : Cross c L q) (s : ℕ), 4*((s:ℝ)+2)*L ≤ info c (allocation q s) := FrontierRL.Window572.block_information
#print axioms FrontierRL.Window572.block_information
example : ∀ (v : ℝ≥0), HasSubgaussianMGF id v (gaussianReal 0 v) := FrontierRL.Window572.gaussian_mgf
#print axioms FrontierRL.Window572.gaussian_mgf
example : ∀ (v : ℝ≥0) (_hv : 0 < (v:ℝ)) {Δ gap a : ℝ} (_hΔ : 0 < Δ) (_hg : Δ ≤ gap) (_hp : 2*a*(v:ℝ) ≤ Δ^2), (gaussianReal 0 v).real {x | gap ≤ x} ≤ Real.exp (-a) := FrontierRL.Window572.gaussian_tail
#print axioms FrontierRL.Window572.gaussian_tail
example : ∀ {L Δ u v : ℝ} (s : ℕ) (_hu : 0 < u) (_hv : 0 < v) (_hu' : 4*((s:ℝ)+2)*L ≤ Δ^2 * u) (_hv' : 4*((s:ℝ)+2)*L ≤ Δ^2 * v), 2*(((s:ℝ)+2)*L)*(1/u + 1/v) ≤ Δ^2 := FrontierRL.Window572.variance_charge
#print axioms FrontierRL.Window572.variance_charge
example : ∀ {c : ℕ → ℝ} (_hm : Monotone c) {q : ℕ} {L : ℝ} (_hq : Cross c L q) (s : ℕ) {Δ gap u v : ℝ} (_hΔ : 0 < Δ) (_hg : Δ ≤ gap) (_hu : 0 < u) (_hv : 0 < v) (_hu' : info c (allocation q s) ≤ Δ^2 * u) (_hv' : info c (allocation q s) ≤ Δ^2 * v) (σ : ℝ≥0) (_hσ : (σ:ℝ) = 1/u + 1/v), (gaussianReal 0 σ).real {x | gap ≤ x} ≤ Real.exp (-(((s:ℝ)+2)*L)) := FrontierRL.Window572.pairing_error
#print axioms FrontierRL.Window572.pairing_error
example : ∀ (K s : ℕ), (survivors K s - 1) * 2^s ≤ K := FrontierRL.Window572.survivors_budget
#print axioms FrontierRL.Window572.survivors_budget
example : ∀ (K : ℕ), survivors K K ≤ 1 := FrontierRL.Window572.finishes
#print axioms FrontierRL.Window572.finishes
example : ∀ (K s : ℕ) (_h : 2 ≤ survivors K s), (survivors K s:ℝ) ≤ 2*K / (2:ℝ)^s := FrontierRL.Window572.stage_size
#print axioms FrontierRL.Window572.stage_size
example : ∀ (K q s : ℕ) (_h : 2 ≤ survivors K s), (survivors K s:ℝ) * allocation q s ≤ 8 * K * q * (budget_tail s - budget_tail (s+1)) := FrontierRL.Window572.stage_budget
#print axioms FrontierRL.Window572.stage_budget
example : ∀ (K q n : ℕ) (pulls : ℕ → ℝ) (_hp : ∀ s < n, 2 ≤ survivors K s ∧ pulls s ≤ (survivors K s:ℝ) * allocation q s), ∑ s ∈ range n, pulls s ≤ 48*K*(q:ℝ) := FrontierRL.Window572.tournament_length
#print axioms FrontierRL.Window572.tournament_length
example : ∀ {L : ℝ} (_hl : 1 ≤ L) (s : ℕ), Real.exp (-(((s:ℝ)+2)*L)) ≤ Real.exp (-L)^(s+1) - Real.exp (-L)^(s+2) := FrontierRL.Window572.stage_prob
#print axioms FrontierRL.Window572.stage_prob
example : ∀ {L : ℝ} (_hl : 1 ≤ L) (n : ℕ) (loss : ℕ → ℝ) (_h : ∀ s < n, loss s ≤ Real.exp (-(((s:ℝ)+2)*L))), ∑ s ∈ range n, loss s ≤ Real.exp (-L) := FrontierRL.Window572.path_error
#print axioms FrontierRL.Window572.path_error
example : ∀ {T K n₀ q : ℕ} (_hT : 0 < T) (_hK : 0 < K) {c : ℕ → ℝ} (_hm : Monotone c) (_hn : Cross c 1 n₀) (_hq : Cross c (level T K n₀) q) (n : ℕ) (pulls loss : ℕ → ℝ) (_hp : ∀ s < n, 2 ≤ survivors K s ∧ pulls s ≤ (survivors K s:ℝ) * allocation q s) (_he : ∀ s < n, loss s ≤ Real.exp (-(((s:ℝ)+2)*level T K n₀))) {r : ℝ} (_hr : r ≤ 2*((∑ s ∈ range n, pulls s) + T * ∑ s ∈ range n, loss s)) (_hcap : r ≤ 2*T), r ≤ 98 * min (T:ℝ) (K*(q:ℝ)) := FrontierRL.Window572.tournament_upper
#print axioms FrontierRL.Window572.tournament_upper
example : ∀ {x : ℝ} (_hx : 0 ≤ x), (root x)^3 = x := FrontierRL.Window572.cubed
#print axioms FrontierRL.Window572.cubed
example : ∀ (Δ : ℝ) {M : ℕ} (_hM : 0 < M) (n : ℕ), info (linear Δ M) n ≤ Δ^2 * n ∧ info (linear Δ M) n ≤ Δ^2 * (n:ℝ)^3 / (M:ℝ)^2 := FrontierRL.Window572.linear_upper
#print axioms FrontierRL.Window572.linear_upper
example : ∀ {Δ z : ℝ} {M q : ℕ} (_hd : 0 < Δ) (_hM : 0 < M) (_hz : 1 ≤ z) (_hq : Cross (linear Δ M) z q), lengthScale Δ M z ≤ q := FrontierRL.Window572.linear_floor
#print axioms FrontierRL.Window572.linear_floor
example : ∀ {M n : ℕ} (Δ : ℝ), (n:ℝ) * (Δ^2 * (((min n M : ℕ) : ℝ)/M)^2) ≤ info (linear Δ M) (n+n) := FrontierRL.Window572.linear_back
#print axioms FrontierRL.Window572.linear_back
example : ∀ {Δ z : ℝ} (_hd : 0 < Δ) (_hd' : Δ ≤ 1/4) (_hz : 1 ≤ z) (M : ℕ), 2 ≤ lengthScale Δ M z := FrontierRL.Window572.scale_baseline
#print axioms FrontierRL.Window572.scale_baseline
example : ∀ {Δ z : ℝ} {M q : ℕ} (_hd : 0 < Δ) (_hd' : Δ ≤ 1/4) (_hM : 0 < M) (_hz : 1 ≤ z) (_hq : Cross (linear Δ M) z q), (q:ℝ) ≤ 3 * lengthScale Δ M z := FrontierRL.Window572.linear_ceiling
#print axioms FrontierRL.Window572.linear_ceiling
example : ∀ {T K n₀ : ℕ} (_hT : 0 < T) (_hK : 0 < K) {b : ℝ} (_hb : 0 < b) (_h₁ : b ≤ n₀) (_h₂ : (n₀:ℝ) ≤ 3*b), level T K n₀ ≤ effective T K b ∧ effective T K b ≤ 3 * level T K n₀ := FrontierRL.Window572.adjust_log
#print axioms FrontierRL.Window572.adjust_log
example : ∀ (Δ : ℝ) (M : ℕ) {z v : ℝ} (_hz : 1 ≤ z) (_hzv : z ≤ v), lengthScale Δ M z ≤ lengthScale Δ M v := FrontierRL.Window572.scale_monotone
#print axioms FrontierRL.Window572.scale_monotone
example : ∀ {Δ z v : ℝ} (M : ℕ) (_hz : 1 ≤ z) (_hv : v ≤ 3*z) (_hp : z ≤ v), lengthScale Δ M v ≤ 3 * lengthScale Δ M z := FrontierRL.Window572.scale_growth
#print axioms FrontierRL.Window572.scale_growth
example : ∀ {Δ : ℝ} {M T K n₀ q : ℕ} (_hd : 0 < Δ) (_hd' : Δ ≤ 1/4) (_hM : 0 < M) (_hT : 0 < T) (_hK : 0 < K) (_hn : Cross (linear Δ M) 1 n₀) (_hq : Cross (linear Δ M) (level T K n₀) q), prediction Δ M T K ≤ 3 * (q:ℝ) ∧ (q:ℝ) ≤ 3 * prediction Δ M T K := FrontierRL.Window572.window_rate
#print axioms FrontierRL.Window572.window_rate
example : ∀ {M m : ℕ} (Δ : ℝ) (g w : ℕ → ℝ) (_hw : ∀ i < m, 0 ≤ w i ∧ w i ≤ g (min i M)), (∑ i ∈ range m, 2 * (Δ^2 * w i ^ 2)) ≤ 2 * info (precision Δ g M) m := FrontierRL.Window572.charge_observations
#print axioms FrontierRL.Window572.charge_observations
example : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {M m : ℕ} (Δ : ℝ) (g : ℕ → ℝ) (w : Ω → ℕ → ℝ) (_hw : ∀ x i, i < m → 0 ≤ w x i ∧ w x i ≤ g (min i M)) (_hi : Integrable (fun x => ∑ i ∈ range m, 2 * (Δ^2 * w x i ^ 2)) P), (∫ x, ∑ i ∈ range m, 2 * (Δ^2 * w x i ^ 2) ∂P) ≤ 2 * info (precision Δ g M) m := FrontierRL.Window572.expected_charge
#print axioms FrontierRL.Window572.expected_charge
example : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (a f : Ω → ℝ) (c r : ℝ) (_ha : Integrable a P) (_hf : Integrable f P) (_he : ∀ x, c * (1-f x) ≤ a x) (_hb : (∫ x, a x ∂P) ≤ r), c * (1 - ∫ x, f x ∂P) ≤ r := FrontierRL.Window572.null_charge
#print axioms FrontierRL.Window572.null_charge
example : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a f u : Ω → ℝ) (c r : ℝ) (_ha : Integrable (fun x => Real.exp (-u x) * a x) P) (_hf : Integrable (fun x => Real.exp (-u x) * f x) P) (_he : ∀ x, c * f x ≤ a x) (_hb : (∫ x, Real.exp (-u x) * a x ∂P) ≤ r), c * (∫ x, Real.exp (-u x) * f x ∂P) ≤ r := FrontierRL.Window572.other_charge
#print axioms FrontierRL.Window572.other_charge
example : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {M T K n₀ q : ℕ} (_hT : 0 < T) (_hK : 2 ≤ K) (Δ : ℝ) (g : ℕ → ℝ) (_hg : ∀ i, 0 ≤ g i) (_hm : Monotone g) (_hn : Cross (precision Δ g M) 1 n₀) (_hq : Cross (precision Δ g M) (level T K n₀) q) (a b f u : Ω → ℝ) (w : Ω → ℕ → ℝ) (r : ℝ) (_hf : ∀ x, f x = 0 ∨ f x = 1) (_ha : Integrable a P) (_hb : Integrable (fun x => Real.exp (-u x) * b x) P) (_hu : Integrable u P) (_hi : Integrable f P) (_hv : Integrable (fun x => Real.exp (-u x)) P) (_hvf : Integrable (fun x => Real.exp (-u x) * f x) P) (_h1 : ∫ x, Real.exp (-u x) ∂P = 1) (_ha' : ∀ x, ((K:ℝ)-1)*(cut q T+(1:ℝ))*(1-f x) ≤ a x) (_hb' : ∀ x, ((T:ℝ)-cut q T)*f x ≤ b x) (_hra : (∫ x, a x ∂P) ≤ r) (_hrb : (∫ x, Real.exp (-u x) * b x ∂P) ≤ r) (_hw : ∀ x i, i < cut q T → 0 ≤ w x i ∧ w x i ≤ g (min i M)) (_hw' : Integrable (fun x => ∑ i ∈ range (cut q T), 2 * (Δ^2 * w x i ^ 2)) P) (_hchain : (∫ x, u x ∂P) = ∫ x, ∑ i ∈ range (cut q T), 2 * (Δ^2 * w x i ^ 2) ∂P), min (T:ℝ) (K*(q:ℝ)) / 256 ≤ r := FrontierRL.Window572.transcript_lower
#print axioms FrontierRL.Window572.transcript_lower
example : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {q s : ℕ} {c : ℕ → ℝ} (_hm : Monotone c) {Δ L : ℝ} (_hΔ : 0 < Δ) (_hq : Cross c L q) (loss : Ω → ℝ) (_hi : Integrable loss P) (_hl : ∀ x, matchBound c q s Δ (loss x)), (∫ x, loss x ∂P) ≤ Real.exp (-(((s:ℝ)+2)*L)) := FrontierRL.Window572.conditional_error
#print axioms FrontierRL.Window572.conditional_error
example : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {T K n₀ q : ℕ} {Δ r : ℝ} (_hΔ : 0 < Δ) (_hT : 0 < T) (_hK : 0 < K) {c : ℕ → ℝ} (_hm : Monotone c) (_hn : Cross c 1 n₀) (_hq : Cross c (level T K n₀) q) (n : ℕ) (pulls : ℕ → ℝ) (loss : ℕ → Ω → ℝ) (_hp : ∀ s < n, 2 ≤ survivors K s ∧ pulls s ≤ (survivors K s:ℝ)*allocation q s) (_hi : ∀ s < n, Integrable (loss s) P) (_hl : ∀ s < n, ∀ x, matchBound c q s Δ (loss s x)) (_hr : r ≤ 2*((∑ s ∈ range n, pulls s) + T * ∑ s ∈ range n, ∫ x, loss s x ∂P)) (_hcap : r ≤ 2*T), r ≤ 98 * min (T:ℝ) (K*(q:ℝ)) := FrontierRL.Window572.stagewise_upper
#print axioms FrontierRL.Window572.stagewise_upper
example : ∀ {Δ : ℝ} (_hd : 0 < Δ) {M : ℕ} (_hM : 0 < M) (z : ℝ), ∃ n, Cross (linear Δ M) z n := FrontierRL.Window572.linear_cross
#print axioms FrontierRL.Window572.linear_cross
example : ∀ (T K : ℕ) {x y : ℝ} (_hxy : x ≤ 3*y), min (T:ℝ) (K*x) ≤ 3 * min (T:ℝ) (K*y) := FrontierRL.Window572.cap_comparison
#print axioms FrontierRL.Window572.cap_comparison
example : ∀ {Δ : ℝ} {M T K n₀ q : ℕ} (_hd : 0 < Δ) (_hd' : Δ ≤ 1/4) (_hM : 0 < M) (_hT : 0 < T) (_hK : 0 < K) (_hn : Cross (linear Δ M) 1 n₀) (_hq : Cross (linear Δ M) (level T K n₀) q) {r : ℝ} (_hl : min (T:ℝ) (K*(q:ℝ)) / 256 ≤ r) (_hu : r ≤ 98 * min (T:ℝ) (K*(q:ℝ))), Δ * min (T:ℝ) (K*prediction Δ M T K) / 768 ≤ Δ*r ∧ Δ*r ≤ 294 * Δ * min (T:ℝ) (K*prediction Δ M T K) := FrontierRL.Window572.linear_constants
#print axioms FrontierRL.Window572.linear_constants

end FrontierRL.Window572

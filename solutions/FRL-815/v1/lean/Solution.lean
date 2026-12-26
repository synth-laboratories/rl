import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Retained information for Gaussian prediction and control

The data of a Gaussian observation enter through the two signal maps
on a common support. Subsequent sections isolate spectral, probability,
and optimization arguments. Entropy estimates and limiting-distribution
arguments are stated separately in the manuscript.
-/

open Finset Real

namespace Retained

noncomputable section

/-! ## A contraction on the actual signal support -/

/-- The domain E can already be the range of the signal covariance.
There is no rank or injectivity assumption on either measurement map. -/
def support_factor_stmt : Prop :=
  ∀ {E F G : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →ₗ[ℝ] F) (R : E →ₗ[ℝ] G),
    (∀ x, ‖R x‖ ^ 2 ≤ ‖L x‖ ^ 2) ↔
    ∃ T : F →ₗ[ℝ] G, (∀ y, ‖T y‖ ≤ ‖y‖) ∧ R = T.comp L

theorem support_factor : support_factor_stmt := by
  intro E F G _ _ _ _ _ _ _ L R
  constructor
  · intro h
    have hs : ∀ x, ‖R x‖ ≤ ‖L x‖ := fun x => by
      nlinarith [h x, norm_nonneg (L x), norm_nonneg (R x)]
    obtain ⟨U, hu⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
    have hr : ∀ z : LinearMap.range L, L (U z) = (z : F) := fun z =>
      congrArg Subtype.val (LinearMap.congr_fun hu z)
    let P := (LinearMap.range L).orthogonalProjection
    refine ⟨(R.comp U).comp P.toLinearMap, ?_, ?_⟩
    · intro y
      change ‖R (U (P y))‖ ≤ ‖y‖
      refine (hs (U (P y))).trans ?_
      rw [hr, ← Submodule.coe_norm]
      exact Submodule.norm_orthogonalProjection_apply_le _ _
    · ext x
      change R x = R (U (P (L x)))
      have hpx : P (L x) = L.rangeRestrict x :=
        Submodule.orthogonalProjection_mem_subspace_eq_self (L.rangeRestrict x)
      rw [hpx]
      have hh := hs (x - U (L.rangeRestrict x))
      rw [map_sub, map_sub, hr] at hh
      change ‖R x - R (U (L.rangeRestrict x))‖ ≤ ‖L x - L x‖ at hh
      rw [sub_self, norm_zero] at hh
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  · rintro ⟨T, ht, rfl⟩ x
    exact pow_le_pow_left₀ (norm_nonneg _) (ht (L x)) 2

/-- On an active scalar mode the inverse noise is its excess precision. -/
def scaled_noise_stmt : Prop :=
  ∀ (s c : ℝ), 0 < c → c < s →
    let gain := 1 - c / s
    let noise := c * gain
    0 < gain ∧ 0 < 1/c - 1/s ∧ noise / gain^2 = (1/c - 1/s)⁻¹

theorem scaled_noise : scaled_noise_stmt := by
  intro s c hc hs
  dsimp only
  have hs0 : 0 < s := hc.trans hs
  have hg := sub_pos.mpr ((div_lt_one hs0).mpr hs)
  refine ⟨hg, sub_pos.mpr (one_div_lt_one_div_of_lt hc hs), ?_⟩
  rw [show 1/c - 1/s = (1 - c/s)/c by field_simp]
  rw [inv_div]
  field_simp

/-- Inactive directions contribute with the correct sign in the trace lower bound. -/
def trace_comparison_stmt : Prop :=
  ∀ (s c d : ℝ), 0 ≤ s → 0 < c → d ≤ 1 →
    let p := if c < s then c / s else 1
    c * (d/p - 1) ≤ s * (d-p)

theorem trace_comparison : trace_comparison_stmt := by
  intro s c d _ hc hd
  dsimp only
  split
  · rename_i h
    have hs := hc.trans h
    apply le_of_eq
    field_simp
  · rename_i h
    rw [div_one]
    exact mul_le_mul_of_nonpos_right (le_of_not_gt h) (sub_nonpos.mpr hd)

/-! ## From posterior entropy loss to the quantitative volume bound -/

def phi (z : ℝ) : ℝ := z - 1 - log z

lemma phi_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ phi z :=
  sub_nonneg.mpr (log_le_sub_one_of_pos hz)

def left_tail_stmt : Prop :=
  ∀ z : ℝ, 0 < z → z ≤ 1 → (1-z)^2 ≤ 2*phi z

theorem left_tail : left_tail_stmt := by
  intro z hz hz1
  let f : ℝ → ℝ := fun x => x - 1 - log x - (1-x)^2 / 2
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt f (2 - x - x⁻¹) x := by
    intro x hx
    have h := (((hasDerivAt_id' x).sub_const 1).sub
      (hasDerivAt_log hx.ne')).sub ((((hasDerivAt_id' x).const_sub 1).pow 2).div_const 2)
    convert h using 1
    norm_num
    ring
  have ha : AntitoneOn f (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hp : 0 < x := interior_subset hx
      rw [(hd x hp).deriv]
      apply nonpos_of_mul_nonpos_right _ hp
      nlinarith [mul_inv_cancel₀ hp.ne', sq_nonneg (x-1)]
  have ht := ha (show z ∈ Set.Ioi (0 : ℝ) from hz)
    (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from (zero_lt_one : (0:ℝ) < 1)) hz1
  unfold f at ht
  rw [log_one] at ht
  unfold phi
  linarith

def log_displacement_stmt : Prop :=
  ∀ z : ℝ, 0 < z →
    log z ≤ √(2*phi z) ∧ -log z ≤ phi z + √(2*phi z)

theorem log_displacement : log_displacement_stmt := by
  intro z hz
  have hp := phi_nonneg hz
  have hn := sqrt_nonneg (2*phi z)
  rcases le_total z 1 with h | h
  · refine ⟨(log_nonpos hz.le h).trans hn, ?_⟩
    have ht := le_sqrt_of_sq_le (left_tail z hz h)
    unfold phi at ht ⊢
    linarith
  · have hh := quadratic_le_exp_of_nonneg (log_nonneg h)
    rw [exp_log hz] at hh
    refine ⟨le_sqrt_of_sq_le ?_, by linarith [log_nonneg h]⟩
    unfold phi
    linarith

def aggregate_logs_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (z : ι → ℝ), (∀ i ∈ s, 0 < z i) →
    let total := ∑ i ∈ s, phi (z i)
    (∑ i ∈ s, log (z i)) ≤ √(2 * s.card * total) ∧
    (∑ i ∈ s, -log (z i)) ≤ total + √(2 * s.card * total)

theorem aggregate_logs : aggregate_logs_stmt := by
  intro ι s z hz
  dsimp only
  have h0 : ∀ i ∈ s, 0 ≤ phi (z i) := fun i hi => phi_nonneg (hz i hi)
  have h : (∑ i ∈ s, √(2 * phi (z i))) ≤ √(2 * s.card * ∑ i ∈ s, phi (z i)) := by
    apply le_sqrt_of_sq_le
    have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
      (fun i => √(2 * phi (z i)))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
    have he : (∑ i ∈ s, √(2 * phi (z i)) ^ 2) = ∑ i ∈ s, 2 * phi (z i) :=
      sum_congr rfl fun i hi => sq_sqrt (mul_nonneg (by norm_num) (h0 i hi))
    rw [he, ← Finset.mul_sum] at hcs
    nlinarith
  constructor
  · exact (sum_le_sum fun i hi => (log_displacement _ (hz i hi)).1).trans h
  · have hs := sum_le_sum (s := s) fun i hi => (log_displacement _ (hz i hi)).2
    rw [sum_add_distrib] at hs
    exact hs.trans (add_le_add le_rfl h)

def invert_volume_stmt : Prop :=
  ∀ a b k ell : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ k → 0 ≤ ell →
    ell ≤ a + √(2*k*a) + √(2*k*b) →
    (√(k+ell) - √k)^2 ≤ a + b

theorem invert_volume : invert_volume_stmt := by
  intro a b k ell ha hb hk hl he
  have h1 := sq_sqrt (show 0 ≤ 2*k*a by positivity)
  have h2 := sq_sqrt (show 0 ≤ 2*k*b by positivity)
  have h3 := sq_sqrt (show 0 ≤ k*(a+b) by positivity)
  have h4 : √(2*k*a) + √(2*k*b) ≤ 2*√(k*(a+b)) := by
    have h5 : (√(2*k*a)+√(2*k*b))^2 ≤ (2*√(k*(a+b)))^2 := by
      nlinarith only [h1, h2, h3, sq_nonneg (√(2*k*a)-√(2*k*b))]
    nlinarith only [h5, sqrt_nonneg (k*(a+b)), sqrt_nonneg (2*k*a), sqrt_nonneg (2*k*b)]
  rw [sqrt_mul hk] at h4
  have hg : √(k+ell) ≤ √k + √(a+b) := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_sqrt hk, sq_sqrt (add_nonneg ha hb)]⟩
  have hpos := sqrt_le_sqrt (show k ≤ k+ell by linarith)
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hpos)
    (sub_le_iff_le_add'.mpr hg) 2
  rwa [sq_sqrt (add_nonneg ha hb)] at hpow

/-- The hypotheses are the information budgets for the selected eigenvalues
and the log comparison from graph conditioning and interlacing. -/
def two_time_gap_stmt : Prop :=
  ∀ {k : ℕ} (z w : Fin k → ℝ) (a b eps ell : ℝ),
    (∀ i, 0 < z i) → (∀ i, 0 < w i) → 0 ≤ eps → 0 ≤ ell →
    2*eps + (∑ i, phi (z i)) ≤ a → (∑ i, phi (w i)) ≤ b →
    ell ≤ 2*eps + (∑ i, -log (z i)) + ∑ i, log (w i) →
    (√((k:ℝ)+ell) - √(k:ℝ))^2 ≤ a + b

theorem two_time_gap : two_time_gap_stmt := by
  intro k z w a b eps ell hz hw he hl ha hb h
  have hz0 : 0 ≤ ∑ i, phi (z i) := sum_nonneg fun i _ => phi_nonneg (hz i)
  have hw0 : 0 ≤ ∑ i, phi (w i) := sum_nonneg fun i _ => phi_nonneg (hw i)
  have h1 := (aggregate_logs univ z (fun i _ => hz i)).2
  have h2 := (aggregate_logs univ w (fun i _ => hw i)).1
  simp only [card_univ, Fintype.card_fin] at h1 h2
  have h3 := sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (show (∑ i, phi (z i)) ≤ a by linarith) (show 0 ≤ 2*(k:ℝ) by positivity))
  have h4 := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(k:ℝ) by positivity))
  apply invert_volume _ _ _ _ (by linarith) (by linarith) (by positivity) hl
  linarith

def strict_defect_stmt : Prop :=
  ∀ k ell : ℝ, 0 ≤ k → 0 < ell → 0 < (√(k+ell)-√k)^2

theorem strict_defect : strict_defect_stmt := by
  intro k ell hk he
  have ht : √k < √(k+ell) := by
    by_contra! h
    have hu := pow_le_pow_left₀ (sqrt_nonneg _) h 2
    rw [sq_sqrt hk, sq_sqrt (add_nonneg hk he.le)] at hu
    linarith
  exact pow_pos (sub_pos.mpr ht) _

/-- Sharp scalar inequalities underlying the two-step coupled example. -/
def early_storage_stmt : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → x ≤ y → 1/2 ≤ z →
    0 ≤ z*(exp (2*x)-1) + 16*z*(exp (2*y)-1)
      + 4*(exp (-2*x)-1) + 4*(exp (-2*y)-1)

theorem early_storage : early_storage_stmt := by
  intro x y z hx hxy hz
  have hx1 : 2*x ≤ exp (2*x)-1 := by linarith [add_one_le_exp (2*x)]
  have hy1 : 2*y ≤ exp (2*y)-1 := by linarith [add_one_le_exp (2*y)]
  have hz1 := mul_le_mul_of_nonneg_left hx1 (show 0 ≤ z by linarith)
  have hz2 := mul_le_mul_of_nonneg_left hy1 (show 0 ≤ z by linarith)
  have hy := hx.trans hxy
  nlinarith [add_one_le_exp (-2*x), add_one_le_exp (-2*y),
    mul_le_mul_of_nonneg_right hz hx, mul_le_mul_of_nonneg_right hz hy]

/-! ## Implementing a finite posterior flow, including null inputs -/

def stochastic {P M : Type} [Fintype M] (k : P → M → ℝ) : Prop :=
  (∀ p m, 0 ≤ k p m) ∧ ∀ p, ∑ m, k p m = 1

/-- A probability coupling can actually be drawn by a kernel on its first argument.
Rows of mass zero also define legal transitions. -/
def disintegrate_stmt : Prop :=
  ∀ {P M : Type} [Fintype M] [Nonempty M] (mass : P → ℝ) (joint : P → M → ℝ),
    (∀ p m, 0 ≤ joint p m) → (∀ p, ∑ m, joint p m = mass p) →
    ∃ k : P → M → ℝ, stochastic k ∧ ∀ p m, mass p * k p m = joint p m

theorem disintegrate : disintegrate_stmt := by
  intro P M _ hn mass joint h0 hsum
  classical
  obtain ⟨fallback⟩ := hn
  let k := fun p m => if mass p = 0 then (if m = fallback then 1 else 0)
    else joint p m / mass p
  have hm : ∀ p, 0 ≤ mass p := fun p => (hsum p) ▸ sum_nonneg (s := univ)
    (fun m _ => h0 p m)
  refine ⟨k, ⟨?_, ?_⟩, ?_⟩
  · intro p m
    by_cases hp : mass p = 0
    · simp only [k, if_pos hp]
      split <;> norm_num
    · simpa only [k, if_neg hp] using div_nonneg (h0 p m) (hm p)
  · intro p
    by_cases hp : mass p = 0
    · simp [k, hp]
    · simp only [k, if_neg hp, ← sum_div, hsum p, div_self hp]
  · intro p m
    by_cases hp : mass p = 0
    · have hm' := single_le_sum (f := joint p) (fun i _ => h0 p i) (mem_univ m)
      rw [hsum p, hp] at hm'
      rw [hp, zero_mul]
      exact le_antisymm (h0 p m) hm'
    · simp only [k, if_neg hp]
      field_simp

/-- beta is the posterior before compression, b is the desired posterior after it.
This is the martingale comparison in both directions, in joint mass coordinates. -/
def implement_compression_stmt : Prop :=
  ∀ {P M H : Type} [Fintype P] [Fintype M] [Nonempty M]
    (p : P → ℝ) (q : M → ℝ) (beta : P → H → ℝ) (b : M → H → ℝ),
    (∀ i, 0 ≤ p i) →
    ((∃ coupling : P → M → ℝ,
      (∀ i j, 0 ≤ coupling i j) ∧
      (∀ i, ∑ j, coupling i j = p i) ∧
      (∀ j, ∑ i, coupling i j = q j) ∧
      ∀ j h, ∑ i, coupling i j * beta i h = q j * b j h) ↔
    (∃ k : P → M → ℝ, stochastic k ∧
      (∀ j, ∑ i, p i * k i j = q j) ∧
      ∀ j h, ∑ i, p i * beta i h * k i j = q j * b j h))

theorem implement_compression : implement_compression_stmt := by
  intro P M H _ _ _ p q beta b hp
  constructor
  · rintro ⟨c,hc,hr,hs,hm⟩
    obtain ⟨k,hk,he⟩ := disintegrate p c hc hr
    refine ⟨k, hk, fun j => ?_, fun j h => ?_⟩
    · simp_rw [he]
      exact hs j
    · rw [← hm]
      refine sum_congr rfl fun i _ => ?_
      rw [← he]
      ring
  · rintro ⟨k,hk,hs,hm⟩
    refine ⟨fun i j => p i * k i j, fun i j => mul_nonneg (hp i) (hk.1 i j),
      ?_, hs, ?_⟩
    · intro i
      rw [← mul_sum, hk.2, mul_one]
    · intro j h
      rw [← hm]
      exact sum_congr rfl fun i _ => by ring

/-- If every conditional input law in a bin is near the bin average,
resampling the previous memory costs at most that error in joint L1. -/
def bin_resampling_stmt : Prop :=
  ∀ {I H : Type} [Fintype I] [Fintype H]
    (p : I → ℝ) (a b : I → H → ℝ) (d : ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∀ i, (∑ h, |a i h - b i h|) ≤ d) →
    (∑ i, ∑ h, |p i * a i h - p i * b i h|) ≤ d

theorem bin_resampling : bin_resampling_stmt := by
  intro I H _ _ p a b d hp hs he
  calc
    _ ≤ ∑ i, p i * d := by
      refine sum_le_sum fun i _ => ?_
      simp_rw [← mul_sub, abs_mul, abs_of_nonneg (hp i), ← mul_sum]
      exact mul_le_mul_of_nonneg_left (he i) (hp i)
    _ = _ := by rw [← sum_mul, hs, one_mul]

/-- Pointwise information bound after paying for the event that a switch
was observable in earlier actions. The first disjunct gives constant memory. -/
def erase_after_observation_stmt : Prop :=
  ∀ B r leak : ℝ, 0 < B → 0 ≤ r → 0 ≤ leak →
    let z := min 1 ((r + leak)/(B+r))
    0 ≤ z ∧ z ≤ 1 ∧ (z = 1 ∨ leak + (1-z)*(B+r) ≤ B)

theorem erase_after_observation : erase_after_observation_stmt := by
  intro B r leak hB hr hl
  have ht := add_pos_of_pos_of_nonneg hB hr
  refine ⟨le_min zero_le_one (div_nonneg (add_nonneg hr hl) ht.le), min_le_left _ _, ?_⟩
  rcases le_total 1 ((r+leak)/(B+r)) with h | h
  · exact Or.inl (min_eq_left h)
  · right
    dsimp only
    rw [min_eq_right h, sub_mul, one_mul, div_mul_cancel₀ _ ht.ne']
    linarith

/-! ## The budget of a simulated block -/

def kl {Y : Type} [Fintype Y] (p q : Y → ℝ) :=
  ∑ y, p y * (log (p y) - log (q y))

def outputLaw {X Y : Type} [Fintype X] (p : X → ℝ) (K : X → Y → ℝ) (y : Y) :=
  ∑ x, p x * K x y

def infoCharge {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (K : X → Y → ℝ) :=
  ∑ x, p x * kl (K x) (outputLaw p K)

def gibbs_stmt : Prop :=
  ∀ {Y : Type} [Fintype Y] (p q : Y → ℝ),
    (∀ y, 0 ≤ p y) → (∀ y, 0 < q y) →
    (∑ y, p y) = 1 → (∑ y, q y) = 1 → 0 ≤ kl p q

theorem gibbs : gibbs_stmt := by
  intro Y _ p q hp hq h1 h2
  calc
    0 = ∑ y, (p y - q y) := by rw [sum_sub_distrib,h1,h2,sub_self]
    _ ≤ kl p q := by
      refine sum_le_sum fun y _ => ?_
      rcases (hp y).eq_or_lt with h | h
      · rw [← h, zero_mul]
        exact sub_le_self _ (hq y).le
      · have hv := log_le_sub_one_of_pos (div_pos (hq y) h)
        rw [log_div (hq y).ne' h.ne'] at hv
        have ht := mul_le_mul_of_nonneg_left hv h.le
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at ht
        linarith

def trial_marginal_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (K : X → Y → ℝ) (q : Y → ℝ),
    ∑ x, p x * kl (K x) q = infoCharge p K + kl (outputLaw p K) q

theorem trial_marginal : trial_marginal_stmt := by
  intro X Y _ _ p K q
  unfold infoCharge
  have h : kl (outputLaw p K) q =
      ∑ x, p x * ∑ y, K x y * (log (outputLaw p K y) - log (q y)) := by
    simp_rw [mul_sum]
    rw [Finset.sum_comm (s := univ) (t := univ)
      (f := fun x y => p x * (K x y * (log (outputLaw p K y) - log (q y))))]
    refine sum_congr rfl fun y _ => ?_
    change (∑ x, p x*K x y) * _ = _
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by ring
  rw [h, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_add]
  congr 1
  unfold kl
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

/-- Density domination for a finite input and output law. Channels may have
zero entries. The reference output law has positive support. -/
def change_input_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (p p' : X → ℝ) (K : X → Y → ℝ) (L : ℝ),
    stochastic K → (∑ x, p x) = 1 → (∑ x, p' x) = 1 →
    (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ p' x) → (∀ x, p' x ≤ L * p x) →
    (∀ y, 0 < outputLaw p K y) →
    infoCharge p' K ≤ L * infoCharge p K

theorem change_input : change_input_stmt := by
  intro X Y _ _ p p' K L hk hp hh _ hj hL hq
  have mass : ∀ r : X → ℝ, (∑ x, r x) = 1 → (∑ y, outputLaw r K y) = 1 := by
    intro r hr
    unfold outputLaw
    rw [sum_comm]
    simp_rw [← mul_sum, hk.2, mul_one]
    exact hr
  have h1 := mass p hp
  have h2 := mass p' hh
  have hv : ∀ y, 0 ≤ outputLaw p' K y :=
    fun y => sum_nonneg fun x _ => mul_nonneg (hj x) (hk.1 x y)
  calc
    _ ≤ infoCharge p' K + kl (outputLaw p' K) (outputLaw p K) :=
      le_add_of_nonneg_right (gibbs _ _ hv hq h2 h1)
    _ = _ := (trial_marginal p' K (outputLaw p K)).symm
    _ ≤ L * infoCharge p K := by
      unfold infoCharge
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hL x) (gibbs _ _ (hk.1 x) hq (hk.2 x) h1)

/-- Each active phase appears once in a uniformly shifted block. The
information of the ideal procedure is allowed to vary across phases. -/
def phase_budget_stmt : Prop :=
  ∀ {n : ℕ} (_period : 0 < n) (π : Equiv.Perm (Fin n)) (b startup actual : Fin n → ℝ)
    (B J L : ℝ), 0 < B → 0 ≤ J → 1 ≤ L →
    (∑ i, b i) ≤ n * B → (∑ i, startup i) ≤ n * J →
    (∀ i, actual i ≤ L * b (π i) + startup i) →
    let w := B / (L * B + J)
    0 < w ∧ w ≤ 1 ∧ w * ((∑ i, actual i) / n) ≤ B

theorem phase_budget : phase_budget_stmt := by
  intro n hn π b startup actual B J L hB hJ hL hb hs hi
  dsimp only
  have hL0 : 0 ≤ L := by linarith
  have hd : B ≤ L*B+J := by nlinarith
  have ht := hB.trans_le hd
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib, ← mul_sum, Equiv.sum_comp π b] at ha
  have hx : ((∑ i, actual i) / n) ≤ L * B + J := by
    rw [div_le_iff₀ hn']
    nlinarith only [ha, hs, mul_le_mul_of_nonneg_left hb hL0]
  refine ⟨div_pos hB ht, (div_le_one ht).mpr hd, ?_⟩
  exact (mul_le_mul_of_nonneg_left hx (div_pos hB ht).le).trans_eq (div_mul_cancel₀ B ht.ne')

/-- Secant form of the convexity granted by a stored exogenous coin. -/
def secants (f : ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z →
    (z-x) * f y ≤ (z-y) * f x + (y-x) * f z

/-- A single strict secant on the tilted paired curve forces the entire
lower interval of scalar allocations to vanish. -/
def all_paired_stmt : Prop :=
  ∀ (p : ℝ → ℝ) (m k l r : ℝ), 0 < m → 0 < k → 0 ≤ l → l < r →
    secants (fun t => p t + k*m*t) →
    p r + k*m*r < p l + k*m*l →
    ∀ b s : ℝ, 0 < s → s ≤ b → b ≤ l →
      p b + m < p (b-s) + m * exp (-k*s)

theorem all_paired : all_paired_stmt := by
  intro p m k l r hm _ _ hl hc hh b s hs hsb hb
  let f := fun t => p t + k*m*t
  have h0 := hs.trans_le hsb
  have h1 : f r < f l := hh
  have h2 : f r < f b := by
    by_contra! h
    have h3 : (r-b)*f l ≤ (r-l)*f b+(l-b)*f r := hc b l r h0.le hb hl.le
    nlinarith only [h3, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hl.le),
      mul_lt_mul_of_pos_left h1 (sub_pos.mpr (hb.trans_lt hl))]
  have h3 : f b < f (b-s) := by
    by_contra! h
    have h4 : (r-(b-s))*f b ≤ (r-b)*f (b-s)+(b-(b-s))*f r :=
      hc (b-s) b r (sub_nonneg.mpr hsb) (by linarith) (hb.trans hl.le)
    nlinarith only [h4, mul_lt_mul_of_pos_left h2 hs,
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hb.trans hl.le))]
  unfold f at h3
  nlinarith only [h3, mul_le_mul_of_nonneg_left (add_one_le_exp (-k*s)) hm.le]

/-- On the opposite ray an explicit small shift to the scalar group
beats the corner. This proof also works at a kink of the paired curve. -/
def some_scalar_stmt : Prop :=
  ∀ (p : ℝ → ℝ) (m k l r : ℝ), 0 < m → 0 < k → 0 ≤ l → l < r →
    secants (fun t => p t + k*m*t) →
    p l + k*m*l < p r + k*m*r →
    ∀ b : ℝ, r ≤ b →
      ∃ s : ℝ, 0 < s ∧ s ≤ b ∧ p (b-s) + m * exp (-k*s) < p b + m

theorem some_scalar : some_scalar_stmt := by
  intro p m k l r hm hk hl hlt hc hh b hb
  let f := fun t => p t + k*m*t
  have h1 : f l < f r := hh
  have h2 : f l < f b := by
    by_contra! h
    have h3 : (b-l)*f r ≤ (b-r)*f l+(r-l)*f b := hc l r b hl hlt.le hb
    nlinarith only [h3, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hlt.le),
      mul_lt_mul_of_pos_left h1 (sub_pos.mpr (hlt.trans_le hb))]
  have hbl := sub_pos.mpr (hlt.trans_le hb)
  let a := (f b - f l) / (b-l)
  have ha : 0 < a := div_pos (sub_pos.mpr h2) hbl
  have he : (b-l)*a = f b - f l := mul_div_cancel₀ _ hbl.ne'
  let s := min (b-l) (a/(2*m*k^2))
  have hs : 0 < s := lt_min hbl (by positivity)
  have hs1 : s ≤ b-l := min_le_left _ _
  have hs2 := (le_div_iff₀ (by positivity : 0 < 2*m*k^2)).mp
    (min_le_right (b-l) (a/(2*m*k^2)))
  change s * _ ≤ a at hs2
  refine ⟨s, hs, by linarith, ?_⟩
  have h4 : f (b-s) ≤ f b - a*s := by
    apply le_of_mul_le_mul_left _ hbl
    have h5 : (b-l)*f (b-s) ≤ (b-(b-s))*f l+((b-s)-l)*f b :=
      hc l (b-s) b hl (by linarith) (by linarith)
    nlinarith only [h5, congrArg (· * s) he]
  have ht : exp (-k*s) ≤ 1-k*s+(k*s)^2 := by
    rw [neg_mul, exp_neg, inv_eq_one_div]
    rw [div_le_iff₀ (exp_pos _)]
    have hq : 0 ≤ 1-k*s+(k*s)^2 := by nlinarith [sq_nonneg (k*s-1/2)]
    nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (k*s)) hq,
      show 0 ≤ (k*s)^3 by positivity]
  unfold f at h4
  nlinarith only [h4, mul_le_mul_of_nonneg_left ht hm.le,
    mul_le_mul_of_nonneg_right hs2 hs.le, mul_pos ha hs]

/-! ## A sharp two-mode phase transition -/

def stein (p q r d x : ℝ) : Prop :=
  ∀ a b : ℝ, (p*a+q*b)^2 + x*(r*a+d*b)^2 ≤ a^2+x*b^2

def slope (p q r d : ℝ) := 1 - p^2 - d^2 + (p*d-q*r)^2

def transition (q r u : ℝ) :=
  2*q^2 / (u + √(u^2 - 4*q^2*r^2))

def schur_two_stmt : Prop :=
  ∀ A B C : ℝ, 0 < A →
    ((∀ a b : ℝ, 0 ≤ A*a^2 - 2*B*a*b + C*b^2) ↔ 0 ≤ A*C-B^2)

theorem schur_two : schur_two_stmt := by
  intro A B C hA
  constructor
  · intro h
    apply nonneg_of_mul_nonneg_right _ hA
    nlinarith only [h B A]
  · intro hd a b
    apply nonneg_of_mul_nonneg_right _ hA
    nlinarith only [sq_nonneg (A*a-B*b), mul_nonneg hd (sq_nonneg b)]

def stein_determinant_stmt : Prop :=
  ∀ p q r d x : ℝ, p^2+r^2 < 1 → x ≤ 1 →
    (stein p q r d x ↔ 0 ≤ -q^2 + slope p q r d*x - r^2*x^2)

theorem stein_determinant : stein_determinant_stmt := by
  intro p q r d x hnorm hx
  have hA : 0 < 1-p^2-x*r^2 := by nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg r)]
  have he : -q^2 + slope p q r d*x - r^2*x^2 =
      (1-p^2-x*r^2)*(x-q^2-x*d^2) - (p*q+x*r*d)^2 := by
    unfold slope
    ring
  rw [he, ← schur_two _ _ _ hA]
  constructor
  · intro h a b
    linarith only [h a b]
  · intro h a b
    linarith only [h a b]

def critical_root_stmt : Prop :=
  ∀ q r u : ℝ, q ≠ 0 → q^2+r^2 < u →
    let t := transition q r u
    0 < t ∧ t < 1 ∧ -q^2+u*t-r^2*t^2 = 0

theorem critical_root : critical_root_stmt := by
  intro q r u hq hu
  have hv : 0 < q^2 := sq_pos_of_ne_zero hq
  have hu0 : 0 < u := by nlinarith [sq_nonneg r]
  have hg : (q^2-r^2)^2 < u^2-4*q^2*r^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hu) (show 0 < u+(q^2+r^2) by positivity)]
  let z := √(u^2-4*q^2*r^2)
  have hz : z^2 = u^2-4*q^2*r^2 := sq_sqrt ((sq_nonneg _).trans hg.le)
  have hz0 : 0 ≤ z := sqrt_nonneg _
  have hz1 : q^2-r^2 < z := by nlinarith only [hg,hz,hz0]
  have hh : 0 < u+z := by positivity
  change 0 < 2*q^2/(u+z) ∧ 2*q^2/(u+z) < 1 ∧
    -q^2+u*(2*q^2/(u+z))-r^2*(2*q^2/(u+z))^2 = 0
  refine ⟨by positivity, (div_lt_one hh).mpr (by linarith), ?_⟩
  field_simp
  nlinarith only [congrArg (fun w => q^2*w) hz]

def stein_threshold_stmt : Prop :=
  ∀ p q r d x : ℝ, q ≠ 0 → p^2+q^2+r^2+d^2 < 1 → 0 ≤ x → x ≤ 1 →
    (stein p q r d x ↔ transition q r (slope p q r d) ≤ x)

theorem stein_threshold : stein_threshold_stmt := by
  intro p q r d x hq hf _ hx
  let u := slope p q r d
  let t := transition q r u
  have hu : q^2+r^2 < u := by
    unfold u slope
    nlinarith [sq_nonneg (p*d-q*r)]
  obtain ⟨ht, ht1, he⟩ := critical_root q r u hq hu
  change -q^2+u*t-r^2*t^2 = 0 at he
  have hp : 0 < u-r^2*(1+t) := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr ht1.le)
    change transition q r u < 1 at ht1
    nlinarith only [he, hu]
  have hp' : 0 < u-r^2*(x+t) := by
    nlinarith only [hp, mul_le_mul_of_nonneg_left hx (sq_nonneg r)]
  rw [stein_determinant p q r d x (by nlinarith [sq_nonneg q, sq_nonneg d]) hx]
  change 0 ≤ -q^2+u*x-r^2*x^2 ↔ t ≤ x
  have hh : -q^2+u*x-r^2*x^2 = (x-t)*(u-r^2*(x+t)) := by linarith only [he]
  rw [hh, mul_nonneg_iff_of_pos_right hp', sub_nonneg]

/-- Water level at which the second-to-first precision ratio reaches a given threshold. -/
def level_threshold_stmt : Prop :=
  ∀ H L c t : ℝ, 0 < c → c < L → L < H → 0 ≤ t → t < 1 →
    (t ≤ (1/c - 1/L)/(1/c - 1/H) ↔ c ≤ (1-t)/(1/L - t/H))

theorem level_threshold : level_threshold_stmt := by
  intro H L c t hc hcl hlh _ ht
  have hl := hc.trans hcl
  have hh := hl.trans hlh
  have hp := sub_pos.mpr (one_div_lt_one_div_of_lt hc (hcl.trans hlh))
  have hq : 0 < 1/L-t/H := by
    have hdiv := div_lt_div_of_pos_right ht hh
    exact sub_pos.mpr (hdiv.trans (one_div_lt_one_div_of_lt hl hlh))
  rw [le_div_iff₀ hp, le_div_iff₀ hq]
  constructor
  · intro h
    have h' := mul_le_mul_of_nonneg_left h hc.le
    field_simp at h' ⊢
    linarith
  · intro h
    field_simp at h ⊢
    linarith

/-! ## Strong-convexity correction used for the 80-bit enclosure -/

open scoped RealInnerProductSpace

/-- Whitened Frobenius coordinates. C is a small upper correction of the
trial gradient g in the dual order. U is the whitened prior and P the trial. -/
def tangent_correction_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g C U P S : E) (l : ℝ),
    0 < l → 0 ≤ ⟪C-g,U-S⟫ →
    ⟪g-C,U-P⟫ - ‖C‖^2 / (2*l) ≤ ⟪g,S-P⟫ + l/2*‖S-P‖^2

theorem tangent_correction : tangent_correction_stmt := by
  intro E _ _ g C U P S l hl h
  have h1 : -⟪C,S-P⟫ ≤ ‖C‖*‖S-P‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have h2 : ‖C‖*‖S-P‖ - l/2*‖S-P‖^2 ≤ ‖C‖^2 / (2*l) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*l)]
    nlinarith only [sq_nonneg (‖C‖-l*‖S-P‖)]
  have h3 : ⟪g-C,U-P⟫ + ⟪C,S-P⟫ ≤ ⟪g,S-P⟫ := by
    simp only [inner_sub_left, inner_sub_right] at h ⊢
    linarith
  linarith

/-- The inactive scalar optimum sits at its variance cap. -/
def scalar_tangent_stmt : Prop :=
  ∀ alpha cap u : ℝ, 0 < alpha → 0 < u → u ≤ cap →
    let q := min cap alpha
    q - alpha*log q + alpha*phi (u/q) ≤ u - alpha*log u

theorem scalar_tangent : scalar_tangent_stmt := by
  intro alpha cap u ha hu hcap
  let q := min cap alpha
  have hq : 0 < q := lt_min (hu.trans_le hcap) ha
  change q - alpha*log q + alpha*phi (u/q) ≤ u - alpha*log u
  unfold phi
  rw [log_div hu.ne' hq.ne']
  have h : 0 ≤ (q-alpha)*(u/q-1) := by
    rcases le_total cap alpha with h | h
    · have he : q = cap := min_eq_left h
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (he.le.trans h))
        (sub_nonpos.mpr ((div_le_one hq).mpr (hcap.trans he.ge)))
    · rw [show q = alpha from min_eq_right h, sub_self, zero_mul]
  have he : q*(u/q) = u := mul_div_cancel₀ _ hq.ne'
  linarith

/-- The matrix and scalar parts combine without requiring feasibility of
the trial point. The two log constraints have separated scalar dependence. -/
def two_multiplier_bound_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g C U P S : E) (f a b : E → ℝ) (l r cap u : ℝ),
    0 < l → 0 ≤ r → 0 < u → u ≤ cap →
    0 ≤ a S + log u → 0 ≤ b S + log u →
    0 ≤ ⟪C-g,U-S⟫ →
    f P - l*a P - r*b P + ⟪g,S-P⟫ + l/2*‖S-P‖^2 ≤ f S - l*a S - r*b S →
    let q := min cap (l+r)
    f P + q - l*(a P+log q) - r*(b P+log q)
      + ⟪g-C,U-P⟫ - ‖C‖^2/(2*l) + (l+r)*phi (u/q) ≤ f S + u

theorem two_multiplier_bound : two_multiplier_bound_stmt := by
  intro E _ _ g C U P S f a b l r cap u hl hr hu hcap h1 h2 h3 h4
  have ht := tangent_correction g C U P S l hl h3
  have hs := scalar_tangent (l+r) cap u (by linarith) hu hcap
  dsimp only at hs ⊢
  linarith only [ht,hs,h4, mul_nonneg hl.le h1, mul_nonneg hr h2]

/-- Converting the residual cost into a two-sided log allocation interval. -/
def allocation_width_stmt : Prop :=
  ∀ u q alpha lo hi : ℝ, 0 < u → 0 < q → 0 < alpha →
    lo + 100*alpha*phi (u/q) ≤ hi →
    let e := (hi-lo)/(100*alpha)
    |log u - log q| ≤ e + √(2*e)

theorem allocation_width : allocation_width_stmt := by
  intro u q a lo hi hu hq ha hh
  have he : phi (u/q) ≤ (hi-lo)/(100*a) := by
    rw [le_div_iff₀ (by positivity : 0 < 100*a)]
    linarith
  have hx := phi_nonneg (div_pos hu hq)
  have ht := sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  obtain ⟨h1,h2⟩ := log_displacement (u/q) (div_pos hu hq)
  rw [log_div hu.ne' hq.ne'] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The published subtraction bound suffices at the precision quoted. -/
def eightieth_bit_bracket_stmt : Prop :=
  ∀ best trial penalty : ℝ,
    0.0064099048932 < trial → trial < 0.0064099048933 →
    penalty < 353 / 1000000000000 →
    trial - penalty ≤ best → best ≤ trial →
    0.0064099045 < best ∧ best < 0.0064099050

theorem eightieth_bit_bracket : eightieth_bit_bracket_stmt := by
  intro best trial penalty h1 h2 h3 h4 h5
  constructor <;> linarith

/-! ## A globally optimal Gaussian controller can miss the relaxed target -/

/-- A feasible relaxation may leave slack in the first entropy budget.
Move to its boundary, preserving a sufficient directional comparison in
the uncapped case. At the cap the second benchmark uses precision at most
the upper limit supplied by the first channel. -/
def recover_split_stmt : Prop :=
  ∀ rho d e H u v g cap : ℝ,
    0 < rho → 0 < d → d ≤ 1 → 0 < e → e ≤ 1 → rho ≤ d*e →
    0 ≤ H → 0 < v → v*H ≤ u →
    rho*g ≤ e*(1+H*d) → cap ≤ 1/rho + H →
    let y := min 1 (e+H*(d*e-rho))
    let x := rho/y
    0 < x ∧ x ≤ d ∧ e ≤ y ∧ y ≤ 1 ∧ x*y = rho ∧
    u*x + v*y ≤ u*d + v*e ∧
    (if y = 1 then cap else g) ≤ 1/x+H

theorem recover_split : recover_split_stmt := by
  intro rho d e H u v g cap hr hd _ he he1 hdet hH hv hu hg hc
  let y := min 1 (e+H*(d*e-rho))
  let x := rho/y
  have h1 : e ≤ y := le_min he1
    (le_add_of_nonneg_right (mul_nonneg hH (sub_nonneg.mpr hdet)))
  have h2 : y ≤ 1 := min_le_left _ _
  have hy := he.trans_le h1
  have hx : 0 < x := div_pos hr hy
  have hxy : x*y = rho := div_mul_cancel₀ _ hy.ne'
  have hxd : x ≤ d := (div_le_iff₀ hy).mpr
    (hdet.trans (mul_le_mul_of_nonneg_left h1 hd.le))
  refine ⟨hx, hxd, h1, h2, hxy, ?_, ?_⟩
  · have h3 : y-e ≤ H*(d*e-rho) :=
      sub_le_iff_le_add'.mpr (min_le_right _ _)
    have h4 : d*e-rho ≤ d-x := by
      nlinarith only [hxy, mul_nonneg (sub_nonneg.mpr hxd) (sub_nonneg.mpr he1),
        mul_le_mul_of_nonneg_left h1 hx.le]
    have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 hH)
    nlinarith only [mul_le_mul_of_nonneg_left h5 hv.le,
      mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hxd)]
  · change (if y = 1 then cap else g) ≤ 1/x + H
    split
    · rename_i h
      rw [h, mul_one] at hxy
      rwa [hxy]
    · rename_i h
      have h3 : y = e+H*(d*e-rho) := min_eq_right (by
        by_contra! hh
        exact h (min_eq_left hh.le))
      have h4 : rho * (1/x) = y := by
        rw [← hxy]
        field_simp
      apply le_of_mul_le_mul_left _ hr
      linarith only [h4,h3,hg]

def active_test (y : ℝ) : ℝ :=
  if y ≤ √(72/13) then (8/13)*(y^2-1)
  else ((24/13)^2 / √(72/13))*y-8/13

/-- At every positive rate the transferred precision exceeds the current
one, yet it fits within the rate of a channel dedicated to the first mode. -/
def invertible_failure_stmt : Prop :=
  ∀ y : ℝ, 1 < y → y-1 < active_test y ∧ active_test y ≤ y^2-1

theorem invertible_failure : invertible_failure_stmt := by
  intro y hy
  unfold active_test
  split
  · constructor <;> nlinarith [sq_nonneg (y-1)]
  · rename_i h
    push Not at h
    let t := √(72/13)
    have ht : 0 < t := Real.sqrt_pos_of_pos (by norm_num)
    have hs : t^2 = 72/13 := Real.sq_sqrt (by norm_num)
    have hq : (24/13)^2/t = (8/13)*t := by
      rw [div_eq_iff ht.ne']
      linarith
    change y-1 < (24/13)^2/t*y-8/13 ∧ (24/13)^2/t*y-8/13 ≤ y^2-1
    rw [hq]
    have h1 : 2 < t := by nlinarith
    have h2 : t < y := h
    constructor
    · nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < y by linarith)]
    · nlinarith [mul_lt_mul_of_pos_right h2 (show 0 < y by linarith)]

/-! ## Control and action revelation -/

/-- Entropies condition on past actions. The one-step inequalities include
the covariance-dependent entropy gain and current information budget. -/
def entropy_telescope_stmt : Prop :=
  ∀ (Q H D I : ℕ → ℝ) (B : ℝ) (n : ℕ),
    (∀ t < n, Q (t+1) ≥ H t + D t / 2) →
    (∀ t < n, Q t - H t ≤ B - I t) →
    (∑ t ∈ range n, D t) + 2*(∑ t ∈ range n, I t) ≤
      2*(n:ℝ)*B + 2*(Q n - Q 0)

theorem entropy_telescope : entropy_telescope_stmt := by
  intro Q H D I B n
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro hstep hbudget
    have hp := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
      (fun t ht => hbudget t (Nat.lt_succ_of_lt ht))
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
    linarith [hstep n (Nat.lt_succ_self n), hbudget n (Nat.lt_succ_self n)]

def variance_envelope_stmt : Prop :=
  ∀ (a q z : ℝ) (v : ℕ → ℝ), 0 ≤ z → a^2*z < 1 →
    (∀ t, z*(a^2*v t + q) ≤ v (t+1)) →
    let D := z*q/(1-a^2*z)
    ∀ t : ℕ, D + (a^2*z)^t * (v 0 - D) ≤ v t

theorem variance_envelope : variance_envelope_stmt := by
  intro a q z v hz hs hu D t
  have hD : D*(1-a^2*z) = z*q := div_mul_cancel₀ _ (sub_pos.mpr hs).ne'
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ]
    nlinarith only [hD, hu t, mul_le_mul_of_nonneg_left ih (mul_nonneg (sq_nonneg a) hz)]

/-- At and beyond the marginal rate the additive innovation produces
at least linear growth, including the threshold itself. -/
def unstable_envelope_stmt : Prop :=
  ∀ (a q z : ℝ) (v : ℕ → ℝ), 0 < z → 0 < q → 1 ≤ a^2*z →
    0 ≤ v 0 → (∀ t, z*(a^2*v t + q) ≤ v (t+1)) →
    ∀ t : ℕ, v 0 + t*z*q ≤ v t

theorem unstable_envelope : unstable_envelope_stmt := by
  intro a q z v hz hq hs hv hu t
  induction t with
  | zero => simp
  | succ t ih =>
    have h0 : 0 ≤ v t := le_trans (by positivity) ih
    rw [Nat.cast_succ]
    nlinarith only [hu t, ih, mul_le_mul_of_nonneg_right hs h0]

/-- Scalar Riccati square, expressed in terms of centered second moments.
m is the second moment of the posterior mean, e that of the residual,
c the mixed moment of the action and the posterior mean. -/
def control_square_stmt : Prop :=
  ∀ a p r k q m e v c : ℝ,
    (p-1)*(p+r) = a^2*p*r → k*(p+r) = a*p → 0 < p+r →
    let next := a^2*(m+e)+2*a*c+v+q
    (m+e) + r*v = p*q + p*((m+e)-next) +
      (p+r)*((v+2*k*c+k^2*m)+k^2*e)

theorem control_square : control_square_stmt := by
  intro a p r k q m e v c hp hk h
  have h1 : (p+r)*k^2 = a^2*p-(p-1) := by
    apply mul_right_cancel₀ h.ne'
    nlinarith only [hp, congrArg (fun v => v^2) hk]
  dsimp only
  linarith only [congrArg (fun x => x*(m+e)) h1, congrArg (fun x => x*c) hk]

def priced_gain_stmt : Prop :=
  ∀ a p r k : ℝ, a ≠ 0 → 0 < p → 0 < r →
    (p-1)*(p+r) = a^2*p*r → k*(p+r) = a*p →
    k ≠ 0 ∧ a-k ≠ 0 ∧ (a-k)^2 < 1

theorem priced_gain : priced_gain_stmt := by
  intro a p r k ha hp hr he hk
  have ht := add_pos hp hr
  have hn : k ≠ 0 := by
    intro h
    rw [h,zero_mul] at hk
    exact mul_ne_zero ha hp.ne' hk.symm
  have ha' : a-k ≠ 0 := by
    intro h
    have hm : a*r = 0 := by rw [← sub_eq_zero.mp h] at hk; linarith
    exact mul_ne_zero ha hr.ne' hm
  have hs : p = 1+r*k^2+(a-k)^2*p := by
    have hv := control_square a p r k 0 1 0 (k^2) (-k) he hk ht
    linarith
  exact ⟨hn, ha', lt_of_mul_lt_mul_right (by
    show (a-k)^2*p < 1*p
    nlinarith only [hs,mul_nonneg hr.le (sq_nonneg k)]) hp.le⟩

/-- In the limiting centered L2 space, two transitions of the state
and the indicated orthogonalities force dependence of consecutive
posterior means. This step uses no continuity of moments under weak limits. -/
def price_obstruction_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m₀ m₁ m₂ e₀ e₁ e₂ w₀ w₁ : E) (a k z D Q : ℝ),
    a-k ≠ 0 → 0 < D → 0 < z → z < 1 → D = z*(a^2*D+Q) →
    ‖e₀‖^2 = D → ‖e₁‖^2 = D → ‖w₀‖^2 = Q →
    ⟪m₀,e₀⟫ = 0 → ⟪m₀,w₀⟫ = 0 → ⟪e₀,w₀⟫ = 0 →
    ⟪m₁,e₁⟫ = 0 → ⟪m₁,w₁⟫ = 0 → ⟪m₁,e₂⟫ = 0 →
    m₁+e₁ = (a-k) • m₀ + a • e₀ + w₀ →
    m₂+e₂ = (a-k) • m₁ + a • e₁ + w₁ →
    ⟪m₁,m₂⟫ ≠ 0

theorem price_obstruction : price_obstruction_stmt := by
  intro E _ _ m₀ m₁ m₂ e₀ e₁ e₂ w₀ w₁ a k z D Q
    hak hD hz hz1 hfix h0 h1 hw ho0 ho1 ho2 hm1 hm2 hm3 hrec hrec' he
  have hu := congrArg (fun x => ⟪m₁,x⟫) hrec'
  dsimp only at hu
  rw [inner_add_right, he, hm3, inner_add_right, hm2, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, hm1, real_inner_self_eq_norm_sq] at hu
  have hm := (mul_eq_zero.mp (show (a-k)*‖m₁‖^2 = 0 by linarith only [hu])).resolve_left hak
  have hzero : m₁ = 0 := norm_eq_zero.mp (by nlinarith only [hm])
  rw [hzero, zero_add] at hrec
  have hh : ‖e₁‖^2 = (a-k)^2*‖m₀‖^2 + a^2*‖e₀‖^2 + ‖w₀‖^2 := by
    rw [hrec, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ho0, ho1, ho2, real_inner_comm m₀ e₀, real_inner_comm m₀ w₀, real_inner_comm e₀ w₀,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [h1, h0, hw] at hh
  have hl : a^2*D+Q ≤ D := by
    linarith only [hh, mul_nonneg (sq_nonneg (a-k)) (sq_nonneg ‖m₀‖)]
  nlinarith only [hfix, mul_le_mul_of_nonneg_left hl hz.le, mul_lt_mul_of_pos_right hz1 hD]

/-! ## Finite-channel data processing -/

/-- The log-sum inequality in a form compatible with zero channel entries. -/
def log_sum_tangent_stmt : Prop :=
  ∀ p q a b : ℝ, 0 < p → 0 < q → 0 < a → 0 < b →
    p*(log a - log b) + p - (a/b)*q ≤ p*(log p-log q)

theorem log_sum_tangent : log_sum_tangent_stmt := by
  intro p q a b hp hq ha hb
  have h := log_le_sub_one_of_pos (div_pos (mul_pos (div_pos ha hb) hq) hp)
  rw [log_div (mul_pos (div_pos ha hb) hq).ne' hp.ne',
      log_mul (div_pos ha hb).ne' hq.ne', log_div ha.ne' hb.ne'] at h
  have hx := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul _ 1, div_mul_cancel₀ _ hp.ne'] at hx
  linarith

def finite_processing_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (p q : X → ℝ) (K : X → Y → ℝ), stochastic K →
    (∀ x, 0 < p x) → (∀ x, 0 < q x) →
    (∀ y, 0 < outputLaw p K y) → (∀ y, 0 < outputLaw q K y) →
    kl (outputLaw p K) (outputLaw q K) ≤ kl p q

theorem finite_processing : finite_processing_stmt := by
  intro X Y _ _ p q K hk hp hq ha hb
  have row : ∀ y : Y,
      outputLaw p K y * (log (outputLaw p K y) - log (outputLaw q K y)) ≤
      ∑ x, p x * (log (p x) - log (q x)) * K x y := by
    intro y
    let a := outputLaw p K y
    let b := outputLaw q K y
    have h1 : a*(log a-log b) = (∑ x, (p x*(log a-log b)+p x-a/b*q x)*K x y) := by
      simp_rw [sub_mul, add_mul, mul_right_comm (p _) (log a-log b),
        mul_assoc (a/b), sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum]
      change a*(log a-log b) = a*(log a-log b)+a-a/b*b
      rw [div_mul_cancel₀ a (show b ≠ 0 from (hb y).ne'), add_sub_cancel_right]
    rw [show outputLaw p K y * (log (outputLaw p K y) - log (outputLaw q K y)) =
        _ from h1]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
      (log_sum_tangent _ _ _ _ (hp x) (hq x) (ha y) (hb y)) (hk.1 x y)
  have h := sum_le_sum (s := univ) fun y _ => row y
  rw [sum_comm] at h
  simp_rw [← mul_sum, hk.2, mul_one] at h
  exact h

end

end Retained

-- Public statement comparisons and dependency reports.
example : Retained.support_factor_stmt := Retained.support_factor
#print axioms Retained.support_factor
example : Retained.scaled_noise_stmt := Retained.scaled_noise
#print axioms Retained.scaled_noise
example : Retained.trace_comparison_stmt := Retained.trace_comparison
#print axioms Retained.trace_comparison
example : Retained.left_tail_stmt := Retained.left_tail
#print axioms Retained.left_tail
example : Retained.log_displacement_stmt := Retained.log_displacement
#print axioms Retained.log_displacement
example : Retained.aggregate_logs_stmt := Retained.aggregate_logs
#print axioms Retained.aggregate_logs
example : Retained.invert_volume_stmt := Retained.invert_volume
#print axioms Retained.invert_volume
example : Retained.two_time_gap_stmt := Retained.two_time_gap
#print axioms Retained.two_time_gap
example : Retained.strict_defect_stmt := Retained.strict_defect
#print axioms Retained.strict_defect
example : Retained.early_storage_stmt := Retained.early_storage
#print axioms Retained.early_storage
example : Retained.disintegrate_stmt := Retained.disintegrate
#print axioms Retained.disintegrate
example : Retained.implement_compression_stmt := Retained.implement_compression
#print axioms Retained.implement_compression
example : Retained.bin_resampling_stmt := Retained.bin_resampling
#print axioms Retained.bin_resampling
example : Retained.erase_after_observation_stmt := Retained.erase_after_observation
#print axioms Retained.erase_after_observation
example : Retained.gibbs_stmt := Retained.gibbs
#print axioms Retained.gibbs
example : Retained.trial_marginal_stmt := Retained.trial_marginal
#print axioms Retained.trial_marginal
example : Retained.change_input_stmt := Retained.change_input
#print axioms Retained.change_input
example : Retained.phase_budget_stmt := Retained.phase_budget
#print axioms Retained.phase_budget
example : Retained.all_paired_stmt := Retained.all_paired
#print axioms Retained.all_paired
example : Retained.some_scalar_stmt := Retained.some_scalar
#print axioms Retained.some_scalar
example : Retained.schur_two_stmt := Retained.schur_two
#print axioms Retained.schur_two
example : Retained.stein_determinant_stmt := Retained.stein_determinant
#print axioms Retained.stein_determinant
example : Retained.critical_root_stmt := Retained.critical_root
#print axioms Retained.critical_root
example : Retained.stein_threshold_stmt := Retained.stein_threshold
#print axioms Retained.stein_threshold
example : Retained.level_threshold_stmt := Retained.level_threshold
#print axioms Retained.level_threshold
example : Retained.tangent_correction_stmt := Retained.tangent_correction
#print axioms Retained.tangent_correction
example : Retained.scalar_tangent_stmt := Retained.scalar_tangent
#print axioms Retained.scalar_tangent
example : Retained.two_multiplier_bound_stmt := Retained.two_multiplier_bound
#print axioms Retained.two_multiplier_bound
example : Retained.allocation_width_stmt := Retained.allocation_width
#print axioms Retained.allocation_width
example : Retained.eightieth_bit_bracket_stmt := Retained.eightieth_bit_bracket
#print axioms Retained.eightieth_bit_bracket
example : Retained.recover_split_stmt := Retained.recover_split
#print axioms Retained.recover_split
example : Retained.invertible_failure_stmt := Retained.invertible_failure
#print axioms Retained.invertible_failure
example : Retained.entropy_telescope_stmt := Retained.entropy_telescope
#print axioms Retained.entropy_telescope
example : Retained.variance_envelope_stmt := Retained.variance_envelope
#print axioms Retained.variance_envelope
example : Retained.unstable_envelope_stmt := Retained.unstable_envelope
#print axioms Retained.unstable_envelope
example : Retained.control_square_stmt := Retained.control_square
#print axioms Retained.control_square
example : Retained.priced_gain_stmt := Retained.priced_gain
#print axioms Retained.priced_gain
example : Retained.price_obstruction_stmt := Retained.price_obstruction
#print axioms Retained.price_obstruction
example : Retained.log_sum_tangent_stmt := Retained.log_sum_tangent
#print axioms Retained.log_sum_tangent
example : Retained.finite_processing_stmt := Retained.finite_processing
#print axioms Retained.finite_processing

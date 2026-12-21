import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring

set_option autoImplicit false

namespace FrontierRL.RateGap
open Finset

noncomputable def expectation {Ω : Type} [Fintype Ω]
    (probability observable : Ω → ℝ) : ℝ :=
  ∑ ω, probability ω * observable ω

-- Known at time i means constant on each atom of the observed history at i.
def Known {Ω : Type} (history : ℕ → Ω → Ω) (i : ℕ) (observable : Ω → ℝ) : Prop :=
  ∀ ω ω', history i ω = history i ω' → observable ω = observable ω'

-- The two moment identities are the finite-space conditional moment assumptions.
structure FreshProcess (Ω : Type) [Fintype Ω] (t : ℕ) (q : ℝ) where
  probability : Ω → ℝ
  history : ℕ → Ω → Ω
  sample : ℕ → Ω → ℝ
  probability_nonnegative : ∀ ω, 0 ≤ probability ω
  probability_total : ∑ ω, probability ω = 1
  history_refines : ∀ i, i < t → ∀ ω ω',
    history (i+1) ω = history (i+1) ω' → history i ω = history i ω'
  sample_known : ∀ i, i < t → Known history (i+1) (sample i)
  sample_bounded : ∀ i, i < t → ∀ ω, |sample i ω| ≤ 1
  moment_one : ∀ i, i < t → ∀ observable, Known history i observable →
    expectation probability (fun ω => observable ω * sample i ω) = 0
  moment_two : ∀ i, i < t → ∀ observable, Known history i observable →
    expectation probability (fun ω => observable ω * sample i ω ^ 2) =
      2 * q * expectation probability observable

noncomputable def active (u : ℕ) (h : ℝ) (i : ℕ) (position : ℝ) : ℝ :=
  if u ≤ i ∧ |position| < h then 1 else 0

noncomputable def stopped {Ω : Type} (u : ℕ) (h : ℝ)
    (sample : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | i+1 => fun ω =>
      stopped u h sample i ω + active u h i (stopped u h sample i ω) * sample i ω

noncomputable def gap {Ω : Type} (γ : ℝ) (rate : ℕ → ℝ)
    (value sample : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | i+1 => fun ω =>
      (1 - rate i) * gap γ rate value sample i ω + γ * rate i * value i ω * sample i ω

noncomputable def cumulativeMass (u : ℕ) (rate : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ range t, if u ≤ i then rate i else 0

-- This equals the sum of the unrolled gap weights with indices in the interval.
noncomputable def weightMass (u : ℕ) (rate : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => (1 - rate i) * weightMass u rate i + if u ≤ i then rate i else 0

-- Zero-based rounds, with a warm terminal interval of rounds u through t-1.
def stoppedGap : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (u t : ℕ) (D q γ : ℝ)
    (process : FreshProcess Ω t q) (rate : ℕ → ℝ) (value : ℕ → Ω → ℝ),
    u ≤ t → 0 < D → 0 ≤ q → 1/4 ≤ q * D → q * D ≤ 1/2 → 3/4 ≤ γ →
    (∀ i, i < t → 0 ≤ rate i ∧ rate i ≤ 1) →
    (∀ i, i < t → Known process.history i (value i)) →
    (∀ i, i < t → ∀ ω, 0 ≤ value i ω ∧ value i ω ≤ D) →
    1 ≤ cumulativeMass u rate t →
    (∀ i, u ≤ i → i < t → D/2 ≤ expectation process.probability (value i)) →
    let n := t - u
    let h := 1 + Real.sqrt (8 * q * (n : ℝ))
    let H := stopped u h process.sample
    let d := gap γ rate value process.sample t
    (∀ i, i ≤ t → ∀ ω, |H i ω| ≤ h+1) ∧
    (∀ i, i ≤ t → expectation process.probability (fun ω => H i ω ^ 2) ≤ 2*q*(n : ℝ)) ∧
    (∀ i, u ≤ i → i < t → D/4 ≤ expectation process.probability
      (fun ω => value i ω * active u h i (H i ω))) ∧
    γ*q*D/2 * weightMass u rate t ≤ expectation process.probability (fun ω => d ω * H t ω) ∧
    expectation process.probability (fun ω => d ω * H t ω) ≤
      (h+1) * expectation process.probability (fun ω => |d ω|) ∧
    1/2 ≤ weightMass u rate t ∧
    1 / (64 * (1 + Real.sqrt ((n : ℝ) / D))) ≤ expectation process.probability (fun ω => |d ω|)

end FrontierRL.RateGap
namespace FrontierRL.RateGap
open Finset

private theorem expectation_ext {Ω : Type} [Fintype Ω]
    (p f g : Ω → ℝ) (h : ∀ ω, f ω = g ω) :
    expectation p f = expectation p g := by
  rw [show f = g from funext h]

private theorem expectation_le {Ω : Type} [Fintype Ω]
    (p f g : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (h : ∀ ω, f ω ≤ g ω) :
    expectation p f ≤ expectation p g := by
  unfold expectation
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hp ω)

private theorem expectation_add {Ω : Type} [Fintype Ω] (p f g : Ω → ℝ) :
    expectation p (fun ω => f ω + g ω) = expectation p f + expectation p g := by
  simp only [expectation, mul_add, sum_add_distrib]

private theorem expectation_scale {Ω : Type} [Fintype Ω] (p f : Ω → ℝ) (a : ℝ) :
    expectation p (fun ω => a * f ω) = a * expectation p f := by
  unfold expectation
  rw [mul_sum]
  apply sum_congr rfl
  intro ω _
  ring

private theorem expectation_zero {Ω : Type} [Fintype Ω] (p : Ω → ℝ) :
    expectation p (fun _ => 0) = 0 := by
  simp [expectation]

private theorem expectation_one {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∑ ω, p ω = 1) : expectation p (fun _ => 1) = 1 := by
  simpa [expectation] using hp

private theorem stopped_known {Ω : Type} [Fintype Ω] {t : ℕ} {q : ℝ}
    (p : FreshProcess Ω t q) (u : ℕ) (h : ℝ) :
    ∀ i, i ≤ t → Known p.history i (stopped u h p.sample i) := by
  intro i
  induction i with
  | zero =>
    intro _ ω ω' _
    rfl
  | succ i ih =>
    intro hi ω ω' hh
    have hit : i < t := by omega
    have hp := ih (by omega) ω ω' (p.history_refines i hit ω ω' hh)
    have hz := p.sample_known i hit ω ω' hh
    simp only [stopped]
    rw [hp, hz]

private theorem gap_known {Ω : Type} [Fintype Ω] {t : ℕ} {q : ℝ}
    (p : FreshProcess Ω t q) (γ : ℝ) (rate : ℕ → ℝ) (value : ℕ → Ω → ℝ)
    (hv : ∀ i, i < t → Known p.history i (value i)) :
    ∀ i, i ≤ t → Known p.history i (gap γ rate value p.sample i) := by
  intro i
  induction i with
  | zero =>
    intro _ ω ω' _
    rfl
  | succ i ih =>
    intro hi ω ω' hh
    have hit : i < t := by omega
    have hprev := p.history_refines i hit ω ω' hh
    have hp := ih (by omega) ω ω' hprev
    have hz := p.sample_known i hit ω ω' hh
    have hvalue := hv i hit ω ω' hprev
    simp only [gap]
    rw [hp, hz, hvalue]

private theorem stopped_bound {Ω : Type} [Fintype Ω] {t : ℕ} {q : ℝ}
    (p : FreshProcess Ω t q) (u : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    ∀ i, i ≤ t → ∀ ω, |stopped u h p.sample i ω| ≤ h+1 := by
  intro i
  induction i with
  | zero =>
    intro _ ω
    simp only [stopped, abs_zero]
    linarith
  | succ i ih =>
    intro hi ω
    have hit : i < t := by omega
    by_cases ha : u ≤ i ∧ |stopped u h p.sample i ω| < h
    · simp only [stopped, active, if_pos ha, one_mul]
      exact (abs_add_le _ _).trans (by linarith [ha.2, p.sample_bounded i hit ω])
    · simpa only [stopped, active, if_neg ha, zero_mul, add_zero] using ih (by omega) ω

private theorem active_le_one (u : ℕ) (h : ℝ) (i : ℕ) (position : ℝ) :
    active u h i position ≤ 1 := by
  unfold active
  split <;> norm_num

private theorem active_nonnegative (u : ℕ) (h : ℝ) (i : ℕ) (position : ℝ) :
    0 ≤ active u h i position := by
  unfold active
  split <;> norm_num

private theorem active_known {Ω : Type} [Fintype Ω] {t : ℕ} {q : ℝ}
    (p : FreshProcess Ω t q) (u : ℕ) (h : ℝ) {i : ℕ} (hi : i ≤ t) :
    Known p.history i (fun ω => active u h i (stopped u h p.sample i ω)) := by
  intro ω ω' he
  change active u h i (stopped u h p.sample i ω) = active u h i (stopped u h p.sample i ω')
  rw [stopped_known p u h i hi ω ω' he]

-- Squaring the stopped update leaves only the previous square and the conditional variance.
private theorem square_step {Ω : Type} [Fintype Ω] {t : ℕ} {q : ℝ}
    (p : FreshProcess Ω t q) (u : ℕ) (h : ℝ) {i : ℕ} (hi : i < t) :
    let H := stopped u h p.sample
    let A := fun ω => active u h i (H i ω)
    expectation p.probability (fun ω => H (i+1) ω ^ 2) =
      expectation p.probability (fun ω => H i ω ^ 2) + 2*q*expectation p.probability A := by
  dsimp only
  let H := stopped u h p.sample
  let A := fun ω => active u h i (H i ω)
  have hH : Known p.history i (H i) := stopped_known p u h i (Nat.le_of_lt hi)
  have hA : Known p.history i A := active_known p u h (Nat.le_of_lt hi)
  have hc := p.moment_one i hi (fun ω => H i ω * A ω) (by
    intro ω ω' e
    change H i ω * A ω = H i ω' * A ω'
    rw [hH ω ω' e, hA ω ω' e])
  have hv := p.moment_two i hi A hA
  change expectation p.probability (fun ω => (H i ω + A ω * p.sample i ω)^2) = _
  calc
    _ = expectation p.probability (fun ω =>
        H i ω ^ 2 + 2 * ((H i ω * A ω) * p.sample i ω) + A ω * p.sample i ω ^ 2) := by
      apply expectation_ext
      intro ω
      by_cases ha : u ≤ i ∧ |H i ω| < h
      · simp only [A, active, if_pos ha]
        ring
      · simp [A, active, ha]
    _ = _ := by
      rw [expectation_add, expectation_add, expectation_scale, hc, hv]
      ring

private theorem stopped_square_bound {Ω : Type} [Fintype Ω] {t : ℕ} {q : ℝ}
    (p : FreshProcess Ω t q) (u : ℕ) (h : ℝ) (hq : 0 ≤ q) :
    ∀ i, i ≤ t → expectation p.probability (fun ω => stopped u h p.sample i ω ^ 2) ≤
      2*q*((i-u : ℕ) : ℝ) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [stopped, expectation_zero]
  | succ i ih =>
    intro hi
    have hit : i < t := by omega
    have hstep := square_step p u h hit
    dsimp only at hstep
    rw [hstep]
    have hprev := ih (by omega)
    by_cases hu : u ≤ i
    · have hA : expectation p.probability (fun ω => active u h i (stopped u h p.sample i ω)) ≤ 1 := by
        calc
          _ ≤ expectation p.probability (fun _ => 1) :=
            expectation_le _ _ _ p.probability_nonnegative (fun ω => active_le_one _ _ _ _)
          _ = 1 := expectation_one _ p.probability_total
      have hnat : i+1-u = (i-u)+1 := by omega
      rw [hnat, Nat.cast_add, Nat.cast_one]
      have hgain := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2*q by positivity)
      linarith
    · have hA : expectation p.probability (fun ω => active u h i (stopped u h p.sample i ω)) = 0 := by
        simp [active, hu, expectation_zero]
      have hnat : i+1-u = 0 := by omega
      have hprevnat : i-u = 0 := by omega
      rw [hA, hnat, Nat.cast_zero]
      rw [hprevnat, Nat.cast_zero] at hprev
      linarith

-- Markov's inequality applied to the stopped square bounds the probability of inactivity.
private theorem warm_stopped {Ω : Type} [Fintype Ω] {t : ℕ} {q : ℝ}
    (p : FreshProcess Ω t q) (u : ℕ) (D h : ℝ) (hD : 0 < D) (hh : 0 < h)
    (hq : 0 ≤ q) (hsize : 8*q*((t-u : ℕ) : ℝ) ≤ h^2)
    (value : ℕ → Ω → ℝ) {i : ℕ} (hu : u ≤ i) (hi : i < t)
    (hvalue : ∀ ω, value i ω ≤ D)
    (hwarm : D/2 ≤ expectation p.probability (value i)) :
    D/4 ≤ expectation p.probability (fun ω => value i ω * active u h i (stopped u h p.sample i ω)) := by
  let H := stopped u h p.sample
  let A := fun ω => active u h i (H i ω)
  have hc : ∀ ω, h^2*(1-A ω) ≤ H i ω ^ 2 := by
    intro ω
    by_cases hb : |H i ω| < h
    · simp [A, active, hu, hb, sq_nonneg]
    · have habs : h ≤ |H i ω| := le_of_not_gt hb
      have hsq := mul_self_le_mul_self hh.le habs
      have habssq : |H i ω|^2 = H i ω ^ 2 := sq_abs _
      simp only [A, active, hu, hb, and_false, if_false, sub_zero, mul_one]
      calc
        h^2 = h*h := by ring
        _ ≤ |H i ω| * |H i ω| := hsq
        _ = H i ω ^ 2 := by rw [← habssq]; ring
  have hm := expectation_le p.probability _ _ p.probability_nonnegative hc
  rw [expectation_scale] at hm
  have hsq := stopped_square_bound p u h hq i (Nat.le_of_lt hi)
  have hn : ((i-u : ℕ) : ℝ) ≤ ((t-u : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right (Nat.le_of_lt hi) u
  have hsq' : expectation p.probability (fun ω => H i ω ^ 2) ≤ 2*q*((t-u : ℕ) : ℝ) :=
    hsq.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have hh2 : 0 < h^2 := by positivity
  have hprob : expectation p.probability (fun ω => 1-A ω) ≤ 1/4 := by
    calc
      _ ≤ (2*q*((t-u : ℕ) : ℝ)) / h^2 := (le_div_iff₀ hh2).2 (by nlinarith)
      _ ≤ 1/4 := (div_le_iff₀ hh2).2 (by linarith)
  have hval := expectation_le p.probability (value i)
    (fun ω => value i ω * A ω + D*(1-A ω)) p.probability_nonnegative (by
      intro ω
      by_cases hb : |H i ω| < h
      · simp [A, active, hu, hb]
      · simpa [A, active, hu, hb] using hvalue ω)
  rw [expectation_add, expectation_scale] at hval
  have hloss := mul_le_mul_of_nonneg_left hprob hD.le
  change D/4 ≤ expectation p.probability (fun ω => value i ω * A ω)
  linarith

-- Both old-process cross terms have zero conditional expectation. The same-round term
-- contributes exactly the conditional second moment of the fresh signed sample.
private theorem covariance_step {Ω : Type} [Fintype Ω] {t : ℕ} {q : ℝ}
    (p : FreshProcess Ω t q) (u : ℕ) (h γ : ℝ) (rate : ℕ → ℝ) (value : ℕ → Ω → ℝ)
    (hv : ∀ i, i < t → Known p.history i (value i)) {i : ℕ} (hi : i < t) :
    let H := stopped u h p.sample
    let d := gap γ rate value p.sample
    let A := fun ω => active u h i (H i ω)
    expectation p.probability (fun ω => d (i+1) ω * H (i+1) ω) =
      (1-rate i) * expectation p.probability (fun ω => d i ω * H i ω) +
      γ * rate i * (2*q) * expectation p.probability (fun ω => value i ω * A ω) := by
  dsimp only
  let H := stopped u h p.sample
  let d := gap γ rate value p.sample
  let A := fun ω => active u h i (H i ω)
  have hH : Known p.history i (H i) := stopped_known p u h i (Nat.le_of_lt hi)
  have hd : Known p.history i (d i) := gap_known p γ rate value hv i (Nat.le_of_lt hi)
  have hA : Known p.history i A := active_known p u h (Nat.le_of_lt hi)
  have hleft := p.moment_one i hi (fun ω => d i ω * A ω) (by
    intro ω ω' e
    change d i ω * A ω = d i ω' * A ω'
    rw [hd ω ω' e, hA ω ω' e])
  have hright := p.moment_one i hi (fun ω => value i ω * H i ω) (by
    intro ω ω' e
    change value i ω * H i ω = value i ω' * H i ω'
    rw [hv i hi ω ω' e, hH ω ω' e])
  have hvariance := p.moment_two i hi (fun ω => value i ω * A ω) (by
    intro ω ω' e
    change value i ω * A ω = value i ω' * A ω'
    rw [hv i hi ω ω' e, hA ω ω' e])
  change expectation p.probability (fun ω =>
    ((1-rate i)*d i ω + γ*rate i*value i ω*p.sample i ω) *
      (H i ω + A ω*p.sample i ω)) = _
  calc
    _ = expectation p.probability (fun ω =>
        (1-rate i)*(d i ω * H i ω) + (1-rate i)*((d i ω * A ω)*p.sample i ω) +
        (γ*rate i)*((value i ω * H i ω)*p.sample i ω) +
        (γ*rate i)*((value i ω * A ω)*p.sample i ω^2)) := by
      apply expectation_ext
      intro ω
      ring
    _ = _ := by
      simp only [expectation_add, expectation_scale, hleft, hright, hvariance]
      ring

private theorem covariance_lower {Ω : Type} [Fintype Ω] {t : ℕ} {q : ℝ}
    (p : FreshProcess Ω t q) (u : ℕ) (D h γ : ℝ) (hq : 0 ≤ q) (hγ : 0 ≤ γ)
    (rate : ℕ → ℝ) (value : ℕ → Ω → ℝ)
    (hr : ∀ i, i < t → 0 ≤ rate i ∧ rate i ≤ 1)
    (hv : ∀ i, i < t → Known p.history i (value i))
    (hwarm : ∀ i, u ≤ i → i < t → D/4 ≤ expectation p.probability
      (fun ω => value i ω * active u h i (stopped u h p.sample i ω))) :
    ∀ i, i ≤ t →
      γ*q*D/2 * weightMass u rate i ≤
        expectation p.probability (fun ω => gap γ rate value p.sample i ω * stopped u h p.sample i ω) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [weightMass, gap, stopped, expectation_zero]
  | succ i ih =>
    intro hi
    have hit : i < t := by omega
    have ha : 0 ≤ 1-rate i := by linarith [(hr i hit).2]
    have hrpos := (hr i hit).1
    have hb : 0 ≤ γ*rate i*(2*q) := by positivity
    have hstep := covariance_step p u h γ rate value hv hit
    dsimp only at hstep
    rw [hstep, weightMass]
    have hprev := mul_le_mul_of_nonneg_left (ih (by omega)) ha
    by_cases hu : u ≤ i
    · rw [if_pos hu]
      have hgain := mul_le_mul_of_nonneg_left (hwarm i hu hit) hb
      nlinarith only [hprev, hgain]
    · rw [if_neg hu]
      have hz : expectation p.probability (fun ω =>
          value i ω * active u h i (stopped u h p.sample i ω)) = 0 := by
        simp [active, hu, expectation_zero]
      rw [hz, mul_zero, add_zero, add_zero]
      calc
        _ = (1-rate i)*(γ*q*D/2 * weightMass u rate i) := by ring
        _ ≤ _ := hprev

private theorem covariance_upper {Ω : Type} [Fintype Ω] {t : ℕ} {q : ℝ}
    (p : FreshProcess Ω t q) (d H : Ω → ℝ) (h : ℝ)
    (hH : ∀ ω, |H ω| ≤ h+1) :
    expectation p.probability (fun ω => d ω * H ω) ≤
      (h+1)*expectation p.probability (fun ω => |d ω|) := by
  calc
    _ ≤ expectation p.probability (fun ω => (h+1)*|d ω|) := by
      apply expectation_le _ _ _ p.probability_nonnegative
      intro ω
      calc
        d ω * H ω ≤ |d ω * H ω| := le_abs_self _
        _ = |d ω| * |H ω| := abs_mul _ _
        _ ≤ |d ω| * (h+1) := mul_le_mul_of_nonneg_left (hH ω) (abs_nonneg _)
        _ = (h+1)*|d ω| := mul_comm _ _
    _ = _ := expectation_scale _ _ _

private theorem weight_zero_before (u : ℕ) (rate : ℕ → ℝ) :
    ∀ i, i ≤ u → weightMass u rate i = 0 := by
  intro i
  induction i with
  | zero =>
    intro _
    rfl
  | succ i ih =>
    intro hi
    have hu : ¬ u ≤ i := by omega
    rw [weightMass, ih (by omega), if_neg hu, mul_zero, add_zero]

private theorem weight_step (u : ℕ) (rate : ℕ → ℝ) (i : ℕ) :
    let current := if u ≤ i then rate i else 0
    weightMass u rate (i+1) = (1-current)*weightMass u rate i + current := by
  dsimp only
  by_cases hu : u ≤ i
  · simp [weightMass, hu]
  · have hz := weight_zero_before u rate i (by omega)
    simp [weightMass, hu, hz]

private theorem cumulative_step (u : ℕ) (rate : ℕ → ℝ) (i : ℕ) :
    cumulativeMass u rate (i+1) = cumulativeMass u rate i + if u ≤ i then rate i else 0 := by
  simp [cumulativeMass, sum_range_succ]

private theorem weight_exponential (u t : ℕ) (rate : ℕ → ℝ)
    (hr : ∀ i, i < t → 0 ≤ rate i ∧ rate i ≤ 1) :
    ∀ i, i ≤ t → 1-weightMass u rate i ≤ Real.exp (-(cumulativeMass u rate i)) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [weightMass, cumulativeMass]
  | succ i ih =>
    intro hi
    have hit : i < t := by omega
    let current := if u ≤ i then rate i else 0
    have hc : 0 ≤ current ∧ current ≤ 1 := by
      by_cases hu : u ≤ i
      · simpa [current, hu] using hr i hit
      · simp [current, hu]
    have hfactor : 1-current ≤ Real.exp (-current) := by
      linarith [Real.add_one_le_exp (-current)]
    have hprev := ih (by omega)
    calc
      _ = (1-current)*(1-weightMass u rate i) := by
        rw [weight_step]
        change 1 - ((1-current)*weightMass u rate i + current) = _
        ring
      _ ≤ (1-current)*Real.exp (-(cumulativeMass u rate i)) :=
        mul_le_mul_of_nonneg_left hprev (by linarith [hc.2])
      _ ≤ Real.exp (-current) * Real.exp (-(cumulativeMass u rate i)) :=
        mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add, cumulative_step]
        change Real.exp (-current + -(cumulativeMass u rate i)) = Real.exp (-(cumulativeMass u rate i + current))
        congr 1
        ring

private theorem weight_half (u t : ℕ) (rate : ℕ → ℝ)
    (hr : ∀ i, i < t → 0 ≤ rate i ∧ rate i ≤ 1)
    (hs : 1 ≤ cumulativeMass u rate t) : 1/2 ≤ weightMass u rate t := by
  have hprev := weight_exponential u t rate hr t (le_refl t)
  have hexp : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have hpos := Real.exp_pos (1 : ℝ)
    apply (div_le_iff₀ hpos).2
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hle := Real.exp_le_exp.mpr (show -(cumulativeMass u rate t) ≤ -1 by linarith)
  linarith

private theorem height_properties (u t : ℕ) (D q : ℝ) (hD : 0 < D) (hq : 0 ≤ q)
    (hqD : q*D ≤ 1/2) :
    let n := ((t-u : ℕ) : ℝ)
    let h := 1 + Real.sqrt (8*q*n)
    0 < h ∧ 8*q*n ≤ h^2 ∧ h+1 ≤ 2*(1+Real.sqrt (n/D)) := by
  dsimp only
  let n := ((t-u : ℕ) : ℝ)
  let h := 1 + Real.sqrt (8*q*n)
  change 0 < h ∧ 8*q*n ≤ h^2 ∧ h+1 ≤ 2*(1+Real.sqrt (n/D))
  have hn : 0 ≤ n := by positivity
  have hs := Real.sqrt_nonneg (8*q*n)
  have hsq := Real.sq_sqrt (show 0 ≤ 8*q*n by positivity)
  have hpos : 0 < h := by dsimp [h]; linarith
  have hsize : 8*q*n ≤ h^2 := by dsimp [h]; nlinarith
  have hrad : 8*q*n ≤ 4*(n/D) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hD).2
    have hm := mul_le_mul_of_nonneg_right hqD (show 0 ≤ 8*n by positivity)
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hrad
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at hsqrt
  have hfour : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [hfour] at hsqrt
  refine ⟨hpos, hsize, ?_⟩
  dsimp [h]
  linarith

theorem checkedStoppedGap : stoppedGap := by
  intro Ω _ u t D q γ p rate value hut hD hq hqDlower hqDupper hγ hr hv hbounded hmass hwarm
  dsimp only
  let n := ((t-u : ℕ) : ℝ)
  let h := 1 + Real.sqrt (8*q*n)
  let H := stopped u h p.sample
  let d := gap γ rate value p.sample t
  have hproperties := height_properties u t D q hD hq hqDupper
  dsimp only at hproperties
  have hh : 0 < h := hproperties.1
  have hsize : 8*q*n ≤ h^2 := hproperties.2.1
  have hupper : h+1 ≤ 2*(1+Real.sqrt (n/D)) := hproperties.2.2
  have hH := stopped_bound p u h hh.le
  have hmoment : ∀ i, i ≤ t → expectation p.probability (fun ω => H i ω ^ 2) ≤ 2*q*n := by
    intro i hi
    have hm := stopped_square_bound p u h hq i hi
    have hn : ((i-u : ℕ) : ℝ) ≤ n := by
      change ((i-u : ℕ) : ℝ) ≤ ((t-u : ℕ) : ℝ)
      exact_mod_cast Nat.sub_le_sub_right hi u
    exact hm.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have hV : ∀ i, u ≤ i → i < t → D/4 ≤ expectation p.probability
      (fun ω => value i ω * active u h i (H i ω)) := by
    intro i hu hi
    exact warm_stopped p u D h hD hh hq hsize value hu hi
      (fun ω => (hbounded i hi ω).2) (hwarm i hu hi)
  have hγpos : 0 ≤ γ := by linarith
  have hcovLower := covariance_lower p u D h γ hq hγpos rate value hr hv hV t (le_refl t)
  have hcovUpper := covariance_upper p d (H t) h (hH t (le_refl t))
  have hweight := weight_half u t rate hr hmass
  refine ⟨hH, hmoment, hV, hcovLower, hcovUpper, hweight, ?_⟩
  have hconstants : (3:ℝ)/16 ≤ γ*(q*D) := by
    calc
      _ = (3/4)*(1/4) := by norm_num
      _ ≤ _ := mul_le_mul hγ hqDlower (by norm_num) hγpos
  have hproduct : (3:ℝ)/64 ≤ γ*q*D/2 * weightMass u rate t := by
    calc
      _ = ((3/16)/2)*(1/2) := by norm_num
      _ ≤ _ := mul_le_mul (show (3:ℝ)/16/2 ≤ γ*q*D/2 by nlinarith)
        hweight (by norm_num) (by positivity)
  have habs : 0 ≤ expectation p.probability (fun ω => |d ω|) := by
    rw [← expectation_zero p.probability]
    exact expectation_le _ _ _ p.probability_nonnegative (fun ω => abs_nonneg _)
  have hlast := mul_le_mul_of_nonneg_right hupper habs
  have hbound := hproduct.trans (hcovLower.trans (hcovUpper.trans hlast))
  change 1 / (64 * (1 + Real.sqrt (n/D))) ≤ expectation p.probability (fun ω => |d ω|)
  apply (div_le_iff₀ (by positivity)).2
  nlinarith

end FrontierRL.RateGap
set_option autoImplicit false

namespace FrontierRL.RateModel
open Finset
open RateGap (expectation Known)

noncomputable def gamma (D : ℝ) : ℝ := 1 - 1/D
noncomputable def selfLoopProbability (D : ℝ) : ℝ := 1 - (1/D)/(3*gamma D)
noncomputable def alpha (D : ℝ) : ℝ := 4/(3*D)
noncomputable def q (D : ℝ) : ℝ := selfLoopProbability D * (1-selfLoopProbability D)

inductive State where
  | zero
  | informative
  | rewardOne
deriving DecidableEq

def reward : State → ℝ
  | .zero => 0
  | .informative => 1
  | .rewardOne => 1

def successor : State → Bool → State
  | .zero, _ => .zero
  | .informative, true => .informative
  | .informative, false => .zero
  | .rewardOne, _ => .rewardOne

def indicator : Bool → ℝ
  | false => 0
  | true => 1

-- For Boolean indicators these three identities determine the conditional joint law.
structure BernoulliProcess (Ω : Type) [Fintype Ω] (T : ℕ) (p : ℝ) where
  probability : Ω → ℝ
  history : ℕ → Ω → Ω
  selfLoop : ℕ → Bool → Ω → Bool
  probability_nonnegative : ∀ ω, 0 ≤ probability ω
  probability_total : ∑ ω, probability ω = 1
  history_refines : ∀ i, i < T → ∀ ω ω',
    history (i+1) ω = history (i+1) ω' → history i ω = history i ω'
  indicator_known : ∀ i, i < T → ∀ a ω ω',
    history (i+1) ω = history (i+1) ω' → selfLoop i a ω = selfLoop i a ω'
  moment_first : ∀ i, i < T → ∀ a observable, Known history i observable →
    expectation probability (fun ω => observable ω * indicator (selfLoop i a ω)) =
      p * expectation probability observable
  moment_both : ∀ i, i < T → ∀ observable, Known history i observable →
    expectation probability (fun ω =>
      observable ω * (indicator (selfLoop i false ω) * indicator (selfLoop i true ω))) =
      p^2 * expectation probability observable

structure Run (Ω : Type) [Fintype Ω] (T : ℕ) (D : ℝ) where
  process : BernoulliProcess Ω T (selfLoopProbability D)
  rate : ℕ → ℝ
  rate_bounds : ∀ i, i < T → 0 ≤ rate i ∧ rate i ≤ 1

-- Both actions of every state are updated synchronously from the preceding table.
noncomputable def table {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) : ℕ → Ω → State → Bool → ℝ
  | 0 => fun _ _ _ => 0
  | i+1 => fun ω s a =>
      let previous := table run i ω
      let sampled := successor s (run.process.selfLoop i a ω)
      (1-run.rate i) * previous s a +
        run.rate i * (reward s + gamma D * max (previous sampled false) (previous sampled true))

noncomputable def value {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (i : ℕ) (ω : Ω) (s : State) : ℝ :=
  max (table run i ω s false) (table run i ω s true)

noncomputable def sample {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (i : ℕ) (ω : Ω) : ℝ :=
  indicator (run.process.selfLoop i false ω) - indicator (run.process.selfLoop i true ω)

noncomputable def difference {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (i : ℕ) (ω : Ω) : ℝ :=
  table run i ω .informative false - table run i ω .informative true

noncomputable def m {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (i : ℕ) : ℝ :=
  expectation run.process.probability (fun ω =>
    (table run i ω .informative false + table run i ω .informative true)/2)

noncomputable def g {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (i : ℕ) : ℝ :=
  expectation run.process.probability (fun ω => |difference run i ω|)

noncomputable def v {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (i : ℕ) : ℝ :=
  expectation run.process.probability (fun ω => value run i ω .informative)

noncomputable def b {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) : ℕ → ℝ
  | 0 => 0
  | i+1 => (1-1/D*run.rate i)*b run i + run.rate i

noncomputable def bellman (D : ℝ) (f : State → ℝ) : State → ℝ
  | .zero => gamma D * f .zero
  | .informative =>
      1 + gamma D * (selfLoopProbability D * f .informative +
        (1-selfLoopProbability D) * f .zero)
  | .rewardOne => 1 + gamma D * f .rewardOne

noncomputable def optimalValue (D : ℝ) : State → ℝ
  | .zero => 0
  | .informative => 3*D/4
  | .rewardOne => D

noncomputable def stateRisk {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (s : State) : ℝ :=
  expectation run.process.probability (fun ω => (value run T ω s - optimalValue D s)^2)

noncomputable def risk {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) : ℝ :=
  max (stateRisk run .zero) (max (stateRisk run .informative) (stateRisk run .rewardOne))

def constants : Prop :=
  ∀ D : ℝ, 4 ≤ D →
    3/4 ≤ gamma D ∧ gamma D < 1 ∧
    8/9 ≤ selfLoopProbability D ∧ selfLoopProbability D < 1 ∧
    0 ≤ q D ∧ 1/4 ≤ q D * D ∧ q D * D ≤ 1/2 ∧
    alpha D ≤ 1/3 ∧ gamma D * selfLoopProbability D = 1-alpha D

def optimalValues : Prop :=
  ∀ D : ℝ, 4 ≤ D →
    bellman D (optimalValue D) = optimalValue D ∧
    ∀ f : State → ℝ, bellman D f = f → f = optimalValue D

def exactTable : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (T : ℕ) (D : ℝ) (run : Run Ω T D), 4 ≤ D →
    (∀ i, i ≤ T → ∀ s a, Known run.process.history i (fun ω => table run i ω s a)) ∧
    (∀ i, i ≤ T → ∀ ω s a, 0 ≤ table run i ω s a ∧ table run i ω s a ≤ D) ∧
    (∀ i, i ≤ T → ∀ ω a, table run i ω .zero a = 0 ∧ table run i ω .rewardOne a = b run i) ∧
    (∀ i, i < T → ∀ ω a, table run (i+1) ω .informative a =
      (1-run.rate i)*table run i ω .informative a +
        run.rate i*(1+gamma D*indicator (run.process.selfLoop i a ω)*value run i ω .informative)) ∧
    (∀ i, i ≤ T → ∀ ω, difference run i ω =
      RateGap.gap (gamma D) run.rate (fun j ω => value run j ω .informative) (sample run) i ω)

def expectedRecurrences : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (T : ℕ) (D : ℝ) (run : Run Ω T D), 4 ≤ D →
    m run 0 = 0 ∧ b run 0 = 0 ∧
    (∀ i, i ≤ T → v run i = m run i + g run i / 2 ∧ 0 ≤ g run i) ∧
    (∀ i, i < T →
      m run (i+1) = (1-alpha D*run.rate i)*m run i + run.rate i +
        (1-alpha D)/2*run.rate i*g run i ∧
      b run (i+1) = (1-1/D*run.rate i)*b run i + run.rate i)

def warmGap : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (T : ℕ) (D : ℝ) (run : Run Ω T D), 4 ≤ D →
    ∀ u t : ℕ, u ≤ t → t ≤ T →
    1 ≤ ∑ i ∈ Ico u t, run.rate i →
    (∀ i, u ≤ i → i < t → D/2 ≤ v run i) →
    1/(64*(1+Real.sqrt (((t-u : ℕ) : ℝ)/D))) ≤ g run t

def riskComparison : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (T : ℕ) (D : ℝ) (run : Run Ω T D), 4 ≤ D →
    max ((b run T-D)^2) ((v run T-3*D/4)^2) ≤ risk run

end FrontierRL.RateModel
namespace FrontierRL.RateModel
open Finset
open RateGap (expectation Known)

private theorem gamma_mul_D (D : ℝ) (hD : 0 < D) : gamma D*D = D-1 := by
  unfold gamma
  field_simp

private theorem alpha_mul_optimal (D : ℝ) (hD : 0 < D) : alpha D*(3*D/4) = 1 := by
  unfold alpha
  field_simp

theorem checkedConstants : constants := by
  intro D hD
  have hDpos : 0 < D := by linarith
  have hδpos : 0 < 1/D := by positivity
  have hδle : 1/D ≤ (1:ℝ)/4 := by
    apply (div_le_iff₀ hDpos).2
    linarith
  have hγlo : 3/4 ≤ gamma D := by
    unfold gamma
    linarith
  have hγhi : gamma D < 1 := by
    unfold gamma
    linarith
  have hγpos : 0 < gamma D := by linarith
  have hden : 0 < 3*gamma D := by positivity
  have hpcomp : (1/D)/(3*gamma D) ≤ (1:ℝ)/9 := by
    apply (div_le_iff₀ hden).2
    linarith
  have hposcomp : 0 < (1/D)/(3*gamma D) := by positivity
  have hplo : 8/9 ≤ selfLoopProbability D := by
    unfold selfLoopProbability
    linarith
  have hphi : selfLoopProbability D < 1 := by
    unfold selfLoopProbability
    linarith
  have hqnonneg : 0 ≤ q D := by
    unfold q
    exact mul_nonneg (by linarith) (by linarith)
  have hqD : q D * D = selfLoopProbability D / (3*gamma D) := by
    unfold q
    have he : 1-selfLoopProbability D = (1/D)/(3*gamma D) := by
      unfold selfLoopProbability
      ring
    rw [he]
    field_simp
  have hqlo : 1/4 ≤ q D * D := by
    rw [hqD]
    apply (le_div_iff₀ hden).2
    linarith
  have hqhi : q D * D ≤ 1/2 := by
    rw [hqD]
    apply (div_le_iff₀ hden).2
    linarith
  have hαle : alpha D ≤ 1/3 := by
    unfold alpha
    apply (div_le_iff₀ (by positivity : 0 < 3*D)).2
    linarith
  have hαmul : gamma D*selfLoopProbability D = 1-alpha D := by
    unfold selfLoopProbability
    have hcancel : gamma D * ((1/D)/(3*gamma D)) = 1/(3*D) := by
      field_simp
    rw [mul_sub, mul_one, hcancel]
    unfold gamma alpha
    field_simp
    ring
  exact ⟨hγlo, hγhi, hplo, hphi, hqnonneg, hqlo, hqhi, hαle, hαmul⟩

theorem checkedOptimalValues : optimalValues := by
  intro D hD
  have hDpos : 0 < D := by linarith
  have hδ : 0 < 1/D := by positivity
  have hα : 0 < alpha D := by unfold alpha; positivity
  have hc := checkedConstants D hD
  have hγp := hc.2.2.2.2.2.2.2.2
  have hfix : bellman D (optimalValue D) = optimalValue D := by
    funext s
    cases s with
    | zero => simp [bellman, optimalValue]
    | informative =>
      simp only [bellman, optimalValue, mul_zero, add_zero]
      rw [← mul_assoc, hγp]
      linarith [alpha_mul_optimal D hDpos]
    | rewardOne =>
      simp only [bellman, optimalValue]
      linarith [gamma_mul_D D hDpos]
  refine ⟨hfix, ?_⟩
  intro f hf
  have hz := congrFun hf State.zero
  change gamma D * f .zero = f .zero at hz
  have hzfactor : (1-gamma D)*f .zero = 0 := by linarith
  have hzcoeff : 1-gamma D ≠ 0 := by unfold gamma; linarith
  have hzvalue := (mul_eq_zero.mp hzfactor).resolve_left hzcoeff
  have hi := congrFun hf State.informative
  change 1 + gamma D*(selfLoopProbability D*f .informative +
    (1-selfLoopProbability D)*f .zero) = f .informative at hi
  rw [hzvalue, mul_zero, add_zero, ← mul_assoc, hγp] at hi
  have hifactor : alpha D * (f .informative - 3*D/4) = 0 := by
    nlinarith [alpha_mul_optimal D hDpos]
  have hivalue := (mul_eq_zero.mp hifactor).resolve_left hα.ne'
  have hr := congrFun hf State.rewardOne
  change 1+gamma D*f .rewardOne = f .rewardOne at hr
  have hrfactor : (1-gamma D)*(f .rewardOne-D) = 0 := by
    nlinarith [gamma_mul_D D hDpos]
  have hrvalue := (mul_eq_zero.mp hrfactor).resolve_left hzcoeff
  funext s
  cases s with
  | zero => exact hzvalue
  | informative => change f .informative = 3*D/4; linarith
  | rewardOne => change f .rewardOne = D; linarith

private theorem expectation_ext {Ω : Type} [Fintype Ω]
    (p f h : Ω → ℝ) (he : ∀ ω, f ω = h ω) : expectation p f = expectation p h := by
  rw [show f = h from funext he]

private theorem expectation_add {Ω : Type} [Fintype Ω] (p f h : Ω → ℝ) :
    expectation p (fun ω => f ω+h ω) = expectation p f+expectation p h := by
  simp only [expectation, mul_add, sum_add_distrib]

private theorem expectation_sub {Ω : Type} [Fintype Ω] (p f h : Ω → ℝ) :
    expectation p (fun ω => f ω-h ω) = expectation p f-expectation p h := by
  simp only [expectation, mul_sub, sum_sub_distrib]

private theorem expectation_scale {Ω : Type} [Fintype Ω] (p f : Ω → ℝ) (c : ℝ) :
    expectation p (fun ω => c*f ω) = c*expectation p f := by
  unfold expectation
  rw [mul_sum]
  apply sum_congr rfl
  intro ω _
  ring

private theorem expectation_const {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (htotal : ∑ ω, p ω = 1) (c : ℝ) : expectation p (fun _ => c) = c := by
  unfold expectation
  rw [← sum_mul, htotal, one_mul]

private theorem expectation_nonnegative {Ω : Type} [Fintype Ω] (p f : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ expectation p f := by
  unfold expectation
  exact sum_nonneg fun ω _ => mul_nonneg (hp ω) (hf ω)

private theorem table_known {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ} (run : Run Ω T D) :
    ∀ i, i ≤ T → ∀ s a, Known run.process.history i (fun ω => table run i ω s a) := by
  intro i
  induction i with
  | zero => intro _ _ _ _ _ _; rfl
  | succ i ih =>
    intro hi s a ω ω' hh
    have hit : i < T := by omega
    have hp := run.process.history_refines i hit ω ω' hh
    have hs := run.process.indicator_known i hit a ω ω' hh
    simp only [table]
    let sampled := successor s (run.process.selfLoop i a ω')
    have hcurrent : table run i ω s a = table run i ω' s a :=
      ih (by omega) s a ω ω' hp
    have hf : table run i ω sampled false = table run i ω' sampled false :=
      ih (by omega) sampled false ω ω' hp
    have ht : table run i ω sampled true = table run i ω' sampled true :=
      ih (by omega) sampled true ω ω' hp
    rw [hs, hcurrent, hf, ht]

private theorem table_bounded {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (hD : 4 ≤ D) :
    ∀ i, i ≤ T → ∀ ω s a, 0 ≤ table run i ω s a ∧ table run i ω s a ≤ D := by
  have hDpos : 0 < D := by linarith
  have hγ : 0 ≤ gamma D := by linarith [(checkedConstants D hD).1]
  intro i
  induction i with
  | zero =>
    intro _ _ _ _
    simp only [table, le_refl, true_and]
    linarith
  | succ i ih =>
    intro hi ω s a
    have hit : i < T := by omega
    have hrate := run.rate_bounds i hit
    have hremain : 0 ≤ 1-run.rate i := by linarith [hrate.2]
    let sampled := successor s (run.process.selfLoop i a ω)
    let current := table run i ω s a
    let sampledValue := value run i ω sampled
    have hcurrent := ih (by omega) ω s a
    have hf := ih (by omega) ω sampled false
    have ht := ih (by omega) ω sampled true
    have hmaxlo : 0 ≤ sampledValue := hf.1.trans (le_max_left _ _)
    have hmaxhi : sampledValue ≤ D := max_le hf.2 ht.2
    have hreward : 0 ≤ reward s ∧ reward s ≤ 1 := by cases s <;> norm_num [reward]
    have htargetlo : 0 ≤ reward s+gamma D*sampledValue :=
      add_nonneg hreward.1 (mul_nonneg hγ hmaxlo)
    have htargethi : reward s+gamma D*sampledValue ≤ D := by
      have hh := mul_le_mul_of_nonneg_left hmaxhi hγ
      linarith [hreward.2, gamma_mul_D D hDpos]
    change 0 ≤ (1-run.rate i)*current+run.rate i*(reward s+gamma D*sampledValue) ∧
      (1-run.rate i)*current+run.rate i*(reward s+gamma D*sampledValue) ≤ D
    refine ⟨add_nonneg (mul_nonneg hremain hcurrent.1) (mul_nonneg hrate.1 htargetlo), ?_⟩
    calc
      _ ≤ (1-run.rate i)*D+run.rate i*D := add_le_add
        (mul_le_mul_of_nonneg_left hcurrent.2 hremain)
        (mul_le_mul_of_nonneg_left htargethi hrate.1)
      _ = D := by ring

private theorem deterministic_states {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) :
    ∀ i, i ≤ T → ∀ ω a, table run i ω .zero a = 0 ∧ table run i ω .rewardOne a = b run i := by
  intro i
  induction i with
  | zero => intro _ _ _; exact ⟨rfl, rfl⟩
  | succ i ih =>
    intro hi ω a
    have hz := fun action => (ih (by omega) ω action).1
    have hr := fun action => (ih (by omega) ω action).2
    constructor
    · simp [table, successor, reward, hz]
    · simp only [table, successor, reward, hr, max_self, b]
      unfold gamma
      ring

private theorem informative_step {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (i : ℕ) (hi : i < T) (ω : Ω) (a : Bool) :
    table run (i+1) ω .informative a =
      (1-run.rate i)*table run i ω .informative a +
        run.rate i*(1+gamma D*indicator (run.process.selfLoop i a ω)*value run i ω .informative) := by
  have hz := fun action => (deterministic_states run i (Nat.le_of_lt hi) ω action).1
  cases hs : run.process.selfLoop i a ω with
  | false => simp [table, reward, successor, hs, hz, indicator]
  | true => simp [table, reward, successor, hs, indicator, value]

private theorem difference_gap {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) :
    ∀ i, i ≤ T → ∀ ω, difference run i ω =
      RateGap.gap (gamma D) run.rate (fun j ω => value run j ω .informative) (sample run) i ω := by
  intro i
  induction i with
  | zero => intro _ _; simp [difference, table, RateGap.gap]
  | succ i ih =>
    intro hi ω
    have hit : i < T := by omega
    simp only [difference, RateGap.gap]
    rw [informative_step run i hit ω false, informative_step run i hit ω true, ← ih (by omega) ω]
    unfold sample difference
    ring

theorem checkedExactTable : exactTable := by
  intro Ω _ T D run hD
  exact ⟨table_known run, table_bounded run hD, deterministic_states run,
    fun i hi => informative_step run i hi, difference_gap run⟩

private theorem value_known {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (i : ℕ) (hi : i ≤ T) (s : State) :
    Known run.process.history i (fun ω => value run i ω s) := by
  intro ω ω' hh
  have hf : table run i ω s false = table run i ω' s false :=
    table_known run i hi s false ω ω' hh
  have ht : table run i ω s true = table run i ω' s true :=
    table_known run i hi s true ω ω' hh
  change max (table run i ω s false) (table run i ω s true) =
    max (table run i ω' s false) (table run i ω' s true)
  rw [hf, ht]

private theorem max_identity (x y : ℝ) : max x y = (x+y)/2+|x-y|/2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem v_identity {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (i : ℕ) : v run i = m run i+g run i/2 := by
  let p := run.process.probability
  let avg := fun ω => (table run i ω .informative false+table run i ω .informative true)/2
  let gapAbs := fun ω => |difference run i ω|
  calc
    v run i = expectation p (fun ω => avg ω+(1/2)*gapAbs ω) := by
      apply expectation_ext
      intro ω
      unfold avg gapAbs value difference
      rw [max_identity]
      ring
    _ = expectation p avg+(1/2)*expectation p gapAbs := by
      rw [expectation_add, expectation_scale]
    _ = m run i+g run i/2 := by
      change m run i+(1/2)*g run i = _
      ring

private theorem mean_step {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (hD : 4 ≤ D) (i : ℕ) (hi : i < T) :
    m run (i+1) = (1-alpha D*run.rate i)*m run i + run.rate i +
      (1-alpha D)/2*run.rate i*g run i := by
  let p := run.process.probability
  let avg := fun ω => (table run i ω .informative false+table run i ω .informative true)/2
  let obs := fun ω => value run i ω .informative
  let f := fun ω => obs ω*indicator (run.process.selfLoop i false ω)
  let h := fun ω => obs ω*indicator (run.process.selfLoop i true ω)
  have hknown := value_known run i (Nat.le_of_lt hi) .informative
  have hfirst : expectation p f = selfLoopProbability D*v run i :=
    run.process.moment_first i hi false obs hknown
  have hsecond : expectation p h = selfLoopProbability D*v run i :=
    run.process.moment_first i hi true obs hknown
  have hγp := (checkedConstants D hD).2.2.2.2.2.2.2.2
  calc
    m run (i+1) = expectation p (fun ω =>
        (1-run.rate i)*avg ω + (run.rate i+gamma D*run.rate i/2*(f ω+h ω))) := by
      apply expectation_ext
      intro ω
      dsimp only [avg, f, h, obs]
      rw [informative_step run i hi ω false, informative_step run i hi ω true]
      ring
    _ = (1-run.rate i)*m run i +
        (run.rate i+gamma D*run.rate i/2*(expectation p f+expectation p h)) := by
      rw [expectation_add, expectation_scale, expectation_add, expectation_scale, expectation_add,
        expectation_const p run.process.probability_total]
      rfl
    _ = (1-alpha D*run.rate i)*m run i+run.rate i+(1-alpha D)/2*run.rate i*g run i := by
      rw [hfirst, hsecond, v_identity]
      calc
        _ = (1-run.rate i)*m run i + (run.rate i+
            (gamma D*selfLoopProbability D)*run.rate i*(m run i+g run i/2)) := by ring
        _ = _ := by rw [hγp]; ring

theorem checkedExpectedRecurrences : expectedRecurrences := by
  intro Ω _ T D run hD
  constructor
  · simp [m, table, expectation]
  refine ⟨rfl, ?_, ?_⟩
  · intro i _
    exact ⟨v_identity run i, expectation_nonnegative _ _ run.process.probability_nonnegative
      (fun ω => abs_nonneg _)⟩
  · intro i hi
    exact ⟨mean_step run hD i hi, rfl⟩

private theorem signed_moment_one {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (i : ℕ) (hi : i < T) (obs : Ω → ℝ)
    (hknown : Known run.process.history i obs) :
    expectation run.process.probability (fun ω => obs ω * sample run i ω) = 0 := by
  let p := run.process.probability
  let f := fun ω => obs ω * indicator (run.process.selfLoop i false ω)
  let h := fun ω => obs ω * indicator (run.process.selfLoop i true ω)
  calc
    _ = expectation p (fun ω => f ω-h ω) := by
      apply expectation_ext
      intro ω
      unfold f h sample
      ring
    _ = expectation p f-expectation p h := expectation_sub _ _ _
    _ = 0 := by
      rw [show expectation p f = selfLoopProbability D*expectation p obs from
        run.process.moment_first i hi false obs hknown]
      rw [show expectation p h = selfLoopProbability D*expectation p obs from
        run.process.moment_first i hi true obs hknown]
      ring

private theorem signed_moment_two {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (i : ℕ) (hi : i < T) (obs : Ω → ℝ)
    (hknown : Known run.process.history i obs) :
    expectation run.process.probability (fun ω => obs ω * sample run i ω ^ 2) =
      2*q D*expectation run.process.probability obs := by
  let p := run.process.probability
  let f := fun ω => obs ω * indicator (run.process.selfLoop i false ω)
  let h := fun ω => obs ω * indicator (run.process.selfLoop i true ω)
  let cross := fun ω => obs ω * (indicator (run.process.selfLoop i false ω) *
    indicator (run.process.selfLoop i true ω))
  calc
    _ = expectation p (fun ω => f ω+h ω-2*cross ω) := by
      apply expectation_ext
      intro ω
      unfold f h cross sample
      cases run.process.selfLoop i false ω <;> cases run.process.selfLoop i true ω <;>
        norm_num [indicator]
      ring
    _ = expectation p f+expectation p h-2*expectation p cross := by
      rw [expectation_sub, expectation_add, expectation_scale]
    _ = _ := by
      rw [show expectation p f = selfLoopProbability D*expectation p obs from
        run.process.moment_first i hi false obs hknown]
      rw [show expectation p h = selfLoopProbability D*expectation p obs from
        run.process.moment_first i hi true obs hknown]
      rw [show expectation p cross = selfLoopProbability D^2*expectation p obs from
        run.process.moment_both i hi obs hknown]
      unfold q
      ring

private noncomputable def fresh_process {Ω : Type} [Fintype Ω] {T : ℕ} {D : ℝ}
    (run : Run Ω T D) (t : ℕ) (ht : t ≤ T) : RateGap.FreshProcess Ω t (q D) where
  probability := run.process.probability
  history := run.process.history
  sample := sample run
  probability_nonnegative := run.process.probability_nonnegative
  probability_total := run.process.probability_total
  history_refines := by
    intro i hi
    exact run.process.history_refines i (lt_of_lt_of_le hi ht)
  sample_known := by
    intro i hi ω ω' hh
    have hit := lt_of_lt_of_le hi ht
    unfold sample
    rw [run.process.indicator_known i hit false ω ω' hh,
      run.process.indicator_known i hit true ω ω' hh]
  sample_bounded := by
    intro i _ ω
    unfold sample
    cases run.process.selfLoop i false ω <;> cases run.process.selfLoop i true ω <;>
      norm_num [indicator]
  moment_one := by
    intro i hi obs hobs
    exact signed_moment_one run i (lt_of_lt_of_le hi ht) obs hobs
  moment_two := by
    intro i hi obs hobs
    exact signed_moment_two run i (lt_of_lt_of_le hi ht) obs hobs

private theorem cumulative_Ico (u t : ℕ) (rate : ℕ → ℝ) :
    RateGap.cumulativeMass u rate t = ∑ i ∈ Ico u t, rate i := by
  unfold RateGap.cumulativeMass
  rw [← sum_filter]
  congr 1
  ext i
  simp [mem_Ico, and_comm]

theorem checkedWarmGap : warmGap := by
  intro Ω _ T D run hD u t hut ht hmass hwarm
  obtain ⟨hγlo, _, _, _, hq, hql, hqh, _, _⟩ := checkedConstants D hD
  have hDpos : 0 < D := by linarith
  let process := fresh_process run t ht
  let obs := fun i ω => value run i ω .informative
  have hpredict : ∀ i, i < t → Known process.history i (obs i) := by
    intro i hi
    exact value_known run i (le_trans (Nat.le_of_lt hi) ht) .informative
  have hbounded : ∀ i, i < t → ∀ ω, 0 ≤ obs i ω ∧ obs i ω ≤ D := by
    intro i hi ω
    have hit := le_trans (Nat.le_of_lt hi) ht
    have hf := table_bounded run hD i hit ω .informative false
    have ha := table_bounded run hD i hit ω .informative true
    exact ⟨hf.1.trans (le_max_left _ _), max_le hf.2 ha.2⟩
  have hcum : 1 ≤ RateGap.cumulativeMass u run.rate t := by
    rw [cumulative_Ico]
    exact hmass
  have hresult := RateGap.checkedStoppedGap Ω u t D (q D) (gamma D) process
    run.rate obs hut hDpos hq hql hqh hγlo
    (fun i hi => run.rate_bounds i (lt_of_lt_of_le hi ht)) hpredict hbounded hcum hwarm
  have hg := hresult.2.2.2.2.2.2
  change 1/(64*(1+Real.sqrt (((t-u : ℕ):ℝ)/D))) ≤ expectation run.process.probability
    (fun ω => |RateGap.gap (gamma D) run.rate obs (sample run) t ω|) at hg
  unfold g
  have he : (fun ω => |difference run t ω|) =
      (fun ω => |RateGap.gap (gamma D) run.rate obs (sample run) t ω|) := by
    funext ω
    rw [difference_gap run t ht ω]
  rw [he]
  exact hg

private theorem variance_nonnegative {Ω : Type} [Fintype Ω] (p f : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (htotal : ∑ ω, p ω = 1) :
    (expectation p f)^2 ≤ expectation p (fun ω => f ω^2) := by
  let mean := expectation p f
  have hnonneg := expectation_nonnegative p (fun ω => (f ω-mean)^2) hp
    (fun ω => sq_nonneg _)
  have hvar : expectation p (fun ω => (f ω-mean)^2) =
      expectation p (fun ω => f ω^2)-mean^2 := by
    calc
      _ = expectation p (fun ω => f ω^2+((-2*mean)*f ω+mean^2)) := by
        apply expectation_ext
        intro ω
        ring
      _ = expectation p (fun ω => f ω^2)+((-2*mean)*mean+mean^2) := by
        rw [expectation_add, expectation_add, expectation_scale, expectation_const p htotal]
      _ = _ := by ring
  rw [hvar] at hnonneg
  linarith

theorem checkedRiskComparison : riskComparison := by
  intro Ω _ T D run _
  let p := run.process.probability
  have hb : (b run T-D)^2 = stateRisk run .rewardOne := by
    unfold stateRisk
    rw [show (fun ω => (value run T ω .rewardOne-optimalValue D .rewardOne)^2) =
        (fun _ => (b run T-D)^2) from by
      funext ω
      simp only [value, optimalValue, (deterministic_states run T le_rfl ω false).2,
        (deterministic_states run T le_rfl ω true).2, max_self]]
    exact (expectation_const p run.process.probability_total _).symm
  let error := fun ω => value run T ω .informative-3*D/4
  have hmean : v run T-3*D/4 = expectation p error := by
    unfold error
    rw [expectation_sub, expectation_const p run.process.probability_total]
    rfl
  have hv : (v run T-3*D/4)^2 ≤ stateRisk run .informative := by
    rw [hmean]
    exact variance_nonnegative p error run.process.probability_nonnegative run.process.probability_total
  unfold risk
  rw [hb]
  exact max_le ((le_max_right _ _).trans (le_max_right _ _))
    (hv.trans ((le_max_left _ _).trans (le_max_right _ _)))

end FrontierRL.RateModel
set_option autoImplicit false

namespace FrontierRL.RateProduct
open Finset

-- A complete path contains exactly two Boolean draws for each round.
abbrev Outcome (T : ℕ) := Fin T → Bool × Bool

noncomputable def bitWeight (p : ℝ) : Bool → ℝ
  | false => 1-p
  | true => p

noncomputable def pairWeight (p : ℝ) (pair : Bool × Bool) : ℝ :=
  bitWeight p pair.1 * bitWeight p pair.2

noncomputable def probability (T : ℕ) (p : ℝ) (path : Outcome T) : ℝ :=
  ∏ i, pairWeight p (path i)

-- The history at i exposes precisely the draws of rounds strictly before i.
def history (T : ℕ) (i : ℕ) (path : Outcome T) : Outcome T :=
  fun j => if j.val < i then path j else (false, false)

def selfLoop (T : ℕ) (i : ℕ) (action : Bool) (path : Outcome T) : Bool :=
  if h : i < T then
    if action then (path ⟨i,h⟩).2 else (path ⟨i,h⟩).1
  else false

def productProcess : Prop :=
  ∀ (T : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    ∃ process : RateModel.BernoulliProcess (Outcome T) T p,
      process.probability = probability T p ∧
      process.history = history T ∧ process.selfLoop = selfLoop T

def realized : Prop :=
  ∀ (T : ℕ) (D : ℝ) (rate : ℕ → ℝ), 4 ≤ D →
    (∀ i, i < T → 0 ≤ rate i ∧ rate i ≤ 1) →
    ∃ (Ω : Type) (finite : Fintype Ω),
      ∃ run : @RateModel.Run Ω finite T D, @RateModel.Run.rate Ω finite T D run = rate

end FrontierRL.RateProduct
namespace FrontierRL.RateProduct
open Finset
open RateModel (BernoulliProcess Run indicator)
open RateGap (expectation Known)

private theorem pair_nonnegative (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (pair : Bool × Bool) : 0 ≤ pairWeight p pair := by
  have hbit : ∀ bit, 0 ≤ bitWeight p bit := by
    intro bit
    cases bit <;> simp [bitWeight, hp, sub_nonneg.mpr hp']
  exact mul_nonneg (hbit pair.1) (hbit pair.2)

private theorem pair_total (p : ℝ) : ∑ pair, pairWeight p pair = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairWeight, bitWeight]
  ring

private theorem pair_first (p : ℝ) (action : Bool) :
    (∑ pair : Bool × Bool, pairWeight p pair *
      indicator (if action then pair.2 else pair.1)) = p := by
  cases action <;> rw [Fintype.sum_prod_type] <;>
    simp only [Fintype.sum_bool, pairWeight, bitWeight, indicator, Bool.false_eq_true,
      if_false, if_true] <;> ring

private theorem pair_both (p : ℝ) :
    (∑ pair : Bool × Bool, pairWeight p pair *
      (indicator pair.1 * indicator pair.2)) = p^2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairWeight, bitWeight, indicator]
  ring

private theorem probability_nonnegative (T : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (path : Outcome T) : 0 ≤ probability T p path := by
  unfold probability
  exact prod_nonneg fun i _ => pair_nonnegative p hp hp' (path i)

private theorem probability_total (T : ℕ) (p : ℝ) : ∑ path, probability T p path = 1 := by
  unfold probability
  rw [← Fintype.prod_sum (fun _ : Fin T => pairWeight p)]
  simp only [pair_total, prod_const_one]

private theorem history_refines (T i : ℕ) (path path' : Outcome T)
    (he : history T (i+1) path = history T (i+1) path') :
    history T i path = history T i path' := by
  funext j
  by_cases hj : j.val < i
  · have hjs : j.val < i+1 := by omega
    have hcoord := congrFun he j
    simpa [history, hj, hjs] using hcoord
  · simp [history, hj]

private theorem indicator_known (T i : ℕ) (hi : i < T) (action : Bool)
    (path path' : Outcome T) (he : history T (i+1) path = history T (i+1) path') :
    selfLoop T i action path = selfLoop T i action path' := by
  let j : Fin T := ⟨i,hi⟩
  have hcoord : path j = path' j := by
    have h := congrFun he j
    have hjs : j.val < i+1 := by dsimp [j]; omega
    simpa [history, hjs] using h
  unfold selfLoop
  simp only [dif_pos hi]
  change (if action then (path j).2 else (path j).1) =
    (if action then (path' j).2 else (path' j).1)
  rw [hcoord]

-- Splitting at a round leaves the probability as the product of that pair's
-- probability and the product of the weights at all other rounds.
private theorem factor_probability {T : ℕ} (p : ℝ) (i : Fin T) (path : Outcome T) :
    probability T p path =
      pairWeight p (path i) * ∏ j : {j : Fin T // j ≠ i}, pairWeight p (path j.val) := by
  unfold probability
  rw [← mul_prod_erase univ (fun j => pairWeight p (path j)) (mem_univ i)]
  rw [prod_subtype (p := fun j : Fin T => j ≠ i) (univ.erase i)
    (by intro j; simp) (fun j => pairWeight p (path j))]

-- A pre-round observable is unchanged by replacing that round's pair.
private theorem replace_pair {T : ℕ} (i : Fin T) (path : Outcome T) :
    history T i.val path =
      history T i.val ((Equiv.piSplitAt i (fun _ => Bool × Bool)).symm
        ((false,false), fun j => path j.val)) := by
  funext j
  by_cases hj : j.val < i.val
  · have hne : j ≠ i := by
      intro he
      rw [he] at hj
      exact (Nat.lt_irrefl _ hj)
    simp [history, hj, Equiv.piSplitAt_symm_apply, hne]
  · simp [history, hj]

private theorem separated_sum {T : ℕ} (p : ℝ) (i : Fin T)
    (obs : Outcome T → ℝ) (hknown : Known (history T) i.val obs)
    (factor : Bool × Bool → ℝ) :
    expectation (probability T p) (fun path => obs path * factor (path i)) =
      (∑ pair, pairWeight p pair * factor pair) *
        (∑ rest : {j : Fin T // j ≠ i} → Bool × Bool,
          (∏ j, pairWeight p (rest j)) *
          obs ((Equiv.piSplitAt i (fun _ => Bool × Bool)).symm ((false,false), rest))) := by
  let Rest := {j : Fin T // j ≠ i} → Bool × Bool
  let split := Equiv.piSplitAt i (fun _ => Bool × Bool)
  let other : Rest → ℝ := fun rest =>
    (∏ j, pairWeight p (rest j))*obs (split.symm ((false,false),rest))
  unfold expectation
  calc
    _ = ∑ elem : (Bool × Bool) × Rest, (pairWeight p elem.1 * factor elem.1) * other elem.2 := by
      apply Fintype.sum_equiv split
      intro path
      have hreplace := hknown path _ (replace_pair i path)
      rw [factor_probability p i path]
      change _ = (pairWeight p (path i)*factor (path i)) *
        ((∏ j : {j : Fin T // j ≠ i}, pairWeight p (path j.val)) *
          obs (split.symm ((false,false), fun j => path j.val)))
      rw [← show obs path = obs (split.symm ((false,false),fun j => path j.val)) from hreplace]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]

private theorem expectation_factor {T : ℕ} (p : ℝ) (i : Fin T)
    (obs : Outcome T → ℝ) (hknown : Known (history T) i.val obs)
    (factor : Bool × Bool → ℝ) :
    expectation (probability T p) (fun path => obs path * factor (path i)) =
      (∑ pair, pairWeight p pair * factor pair) * expectation (probability T p) obs := by
  have hbase := separated_sum p i obs hknown (fun _ => 1)
  simp only [mul_one, pair_total, one_mul] at hbase
  rw [separated_sum p i obs hknown factor, ← hbase]

theorem checkedProductProcess : productProcess := by
  intro T p hp hp'
  let process : BernoulliProcess (Outcome T) T p := {
    probability := probability T p
    history := history T
    selfLoop := selfLoop T
    probability_nonnegative := probability_nonnegative T p hp hp'
    probability_total := probability_total T p
    history_refines := fun i _ => history_refines T i
    indicator_known := indicator_known T
    moment_first := by
      intro i hi action obs hknown
      let pivot : Fin T := ⟨i,hi⟩
      let factor := fun pair : Bool × Bool => indicator (if action then pair.2 else pair.1)
      change expectation (probability T p) (fun path => obs path * indicator
        (selfLoop T i action path)) = p * expectation (probability T p) obs
      unfold selfLoop
      simp only [dif_pos hi]
      change expectation (probability T p) (fun path => obs path * factor (path pivot)) = _
      rw [expectation_factor p pivot obs hknown factor]
      rw [show (∑ pair, pairWeight p pair * factor pair) = p from pair_first p action]
    moment_both := by
      intro i hi obs hknown
      let pivot : Fin T := ⟨i,hi⟩
      let factor := fun pair : Bool × Bool => indicator pair.1*indicator pair.2
      change expectation (probability T p) (fun path => obs path *
        (indicator (selfLoop T i false path)*indicator (selfLoop T i true path))) =
        p^2 * expectation (probability T p) obs
      unfold selfLoop
      simp only [dif_pos hi, Bool.false_eq_true, if_false, if_true]
      change expectation (probability T p) (fun path => obs path * factor (path pivot)) = _
      rw [expectation_factor p pivot obs hknown factor]
      rw [show (∑ pair, pairWeight p pair * factor pair) = p^2 from pair_both p]
  }
  exact ⟨process, rfl, rfl, rfl⟩

theorem checkedRealized : realized := by
  intro T D rate hD hrate
  let p := RateModel.selfLoopProbability D
  obtain ⟨_, _, hplo, hphi, _, _, _, _, _⟩ := RateModel.checkedConstants D hD
  obtain ⟨process, _, _, _⟩ := checkedProductProcess T p (by linarith) (by linarith)
  let run : Run (Outcome T) T D := ⟨process, rate, hrate⟩
  exact ⟨Outcome T, inferInstance, run, rfl⟩

end FrontierRL.RateProduct


set_option autoImplicit false

namespace FrontierRL.RateBlocks
open Finset

-- All sums range over zero-based rounds of the terminal interval.
def counting : Prop :=
  ∀ (u T : ℕ) (D : ℝ) (rate g : ℕ → ℝ),
    u ≤ T → 4 ≤ D → D ^ 2 ≤ (T : ℝ) →
    (∀ i, i < T → 0 ≤ rate i ∧ rate i ≤ 1 ∧ 0 ≤ g i) →
    D ≤ ∑ i ∈ Ico u T, rate i →
    (∀ a i, u ≤ a → a ≤ i → i < T →
      1 ≤ ∑ j ∈ Ico a i, rate j →
      1 / (64 * (1 + Real.sqrt ((↑(i - a) : ℝ) / D))) ≤ g i) →
    D ^ 2 / (7168 * Real.sqrt (T : ℝ)) ≤ ∑ i ∈ Ico u T, rate i * g i

end FrontierRL.RateBlocks
namespace FrontierRL.RateBlocks
open Finset

-- The small-gap rates in a short interval total at most two. The last small
-- gap can contribute one, and all preceding rates together contribute at most one.
private theorem interval_bad_mass (rate g : ℕ → ℝ) (β : ℝ) (a b : ℕ)
    (hab : a ≤ b)
    (hr : ∀ i, a ≤ i → i < b → 0 ≤ rate i ∧ rate i ≤ 1)
    (hprior : ∀ i, a ≤ i → i < b → g i < β →
      (∑ j ∈ Ico a i, rate j) < 1) :
    (∑ i ∈ Ico a b, if g i < β then rate i else 0) ≤ 2 := by
  classical
  have hprefix (n : ℕ) : a ≤ n → n ≤ b →
      (∑ i ∈ Ico a n, if g i < β then rate i else 0) ≤ 2 := by
    induction n with
    | zero =>
      intro _ _
      simp
    | succ n ih =>
      intro han hnb
      by_cases hn : a ≤ n
      · rw [sum_Ico_succ_top hn]
        by_cases hsmall : g n < β
        · rw [if_pos hsmall]
          have hsum : (∑ i ∈ Ico a n, if g i < β then rate i else 0) ≤
              ∑ i ∈ Ico a n, rate i := by
            apply sum_le_sum
            intro i hi
            have bounds := mem_Ico.mp hi
            split
            · exact le_rfl
            · exact (hr i bounds.1 (by omega)).1
          linarith [hprior n hn (by omega) hsmall, (hr n hn (by omega)).2]
        · rw [if_neg hsmall, add_zero]
          exact ih hn (by omega)
      · have heq : a = n + 1 := by omega
        simp [heq]
  exact hprefix b hab le_rfl

-- A fixed-length partition bounds the total small-gap mass.
private theorem partition_bad_mass (u T L N : ℕ) (rate g : ℕ → ℝ) (β : ℝ)
    (huT : u ≤ T) (hcover : T ≤ u + N * L)
    (hr : ∀ i, i < T → 0 ≤ rate i ∧ rate i ≤ 1)
    (hprior : ∀ a i, u ≤ a → a ≤ i → i < T → i - a ≤ L → g i < β →
      (∑ j ∈ Ico a i, rate j) < 1) :
    (∑ i ∈ Ico u T, if g i < β then rate i else 0) ≤ 2 * (N : ℝ) := by
  classical
  let endpoint (k : ℕ) := min T (u + k * L)
  have he0 : endpoint 0 = u := by simp [endpoint, min_eq_right huT]
  have heN : endpoint N = T := by exact min_eq_left hcover
  have he_lower (k : ℕ) : u ≤ endpoint k := by
    exact le_min huT (by omega : u ≤ u + k * L)
  have he_upper (k : ℕ) : endpoint k ≤ T := min_le_left _ _
  have he_step (k : ℕ) : endpoint k ≤ endpoint (k + 1) := by
    dsimp [endpoint]
    rw [Nat.add_mul]
    omega
  have he_width (k : ℕ) : endpoint (k + 1) ≤ endpoint k + L := by
    dsimp [endpoint]
    rw [Nat.add_mul, one_mul]
    omega
  have hbuckets (k : ℕ) :
      (∑ i ∈ Ico u (endpoint k), if g i < β then rate i else 0) ≤ 2 * (k : ℝ) := by
    induction k with
    | zero => simp [he0]
    | succ k ih =>
      have hlocal : (∑ i ∈ Ico (endpoint k) (endpoint (k + 1)),
          if g i < β then rate i else 0) ≤ 2 := by
        apply interval_bad_mass rate g β _ _ (he_step k)
        · intro i _ hi
          exact hr i (hi.trans_le (he_upper _))
        · intro i ha hi hg
          have hw := he_width k
          exact hprior (endpoint k) i (he_lower _) ha
            (hi.trans_le (he_upper _)) (by omega) hg
      rw [← sum_Ico_consecutive _ (he_lower k) (he_step k)]
      push_cast
      linarith
  rw [← heN]
  exact hbuckets N

theorem checkedCounting : counting := by
  classical
  intro u T D rate g huT hD hT hr hmass hgap
  have hd0 : 0 < D := by linarith
  have hT0 : 0 < (T : ℝ) := by nlinarith
  have hs0 : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT0
  have hsquare : (Real.sqrt (T : ℝ)) ^ 2 = (T : ℝ) := Real.sq_sqrt hT0.le
  have hDs : D ≤ Real.sqrt (T : ℝ) := (Real.le_sqrt hd0.le hT0.le).mpr hT
  let L := ⌈8 * (T : ℝ) / D⌉₊
  let N := T / L + 1
  let β := D / (256 * Real.sqrt (T : ℝ))
  have hβ0 : 0 < β := by positivity
  have hL0 : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hLlower : 8 * (T : ℝ) / D ≤ (L : ℝ) := Nat.le_ceil _
  have hLupper : (L : ℝ) ≤ 9 * (T : ℝ) / D := by
    have hceil : (L : ℝ) < 8 * (T : ℝ) / D + 1 := Nat.ceil_lt_add_one (by positivity)
    have hone : 1 ≤ (T : ℝ) / D := (le_div_iff₀ hd0).mpr (by nlinarith)
    rw [mul_div_assoc] at hceil ⊢
    linarith
  have hNcover : T ≤ u + N * L := by
    have h := Nat.lt_mul_div_succ T hL0
    dsimp [N]
    rw [Nat.mul_comm L] at h
    omega
  have hNupper : (N : ℝ) ≤ D / 8 + 1 := by
    have hquot : ((T / L : ℕ) : ℝ) * (L : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self T L
    have hmul : ((T / L : ℕ) : ℝ) * (8 * (T : ℝ) / D) ≤ (T : ℝ) :=
      (mul_le_mul_of_nonneg_left hLlower (by positivity)).trans hquot
    have hmul' : ((T / L : ℕ) : ℝ) * (8 * (T : ℝ)) ≤ (T : ℝ) * D := by
      apply (div_le_iff₀ hd0).mp
      simpa only [mul_div_assoc] using hmul
    have hquot' : ((T / L : ℕ) : ℝ) * 8 ≤ D := by
      apply (mul_le_mul_iff_right₀ hT0).mp
      calc
        (T : ℝ) * (((T / L : ℕ) : ℝ) * 8) = ((T / L : ℕ) : ℝ) * (8 * (T : ℝ)) := by ring
        _ ≤ (T : ℝ) * D := hmul'
    dsimp [N]
    push_cast
    linarith
  have hshort (a i : ℕ) (hlen : i - a ≤ L) :
      β ≤ 1 / (64 * (1 + Real.sqrt ((↑(i - a) : ℝ) / D))) := by
    have hlen' : (↑(i - a) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlen
    have hin : (↑(i - a) : ℝ) / D ≤ 9 * (T : ℝ) / D ^ 2 := by
      have h := div_le_div_of_nonneg_right (hlen'.trans hLupper) hd0.le
      simpa only [div_div, pow_two] using h
    have hroot : Real.sqrt ((↑(i - a) : ℝ) / D) ≤ 3 * Real.sqrt (T : ℝ) / D := by
      have htarget : 0 ≤ 3 * Real.sqrt (T : ℝ) / D := by positivity
      have hbound : 9 * (T : ℝ) / D ^ 2 = (3 * Real.sqrt (T : ℝ) / D) ^ 2 := by
        rw [div_pow, mul_pow, hsquare]
        norm_num
      rw [hbound] at hin
      rw [← Real.sqrt_sq htarget]
      exact Real.sqrt_le_sqrt hin
    have hden : 64 * (1 + Real.sqrt ((↑(i - a) : ℝ) / D)) ≤
        (256 * Real.sqrt (T : ℝ)) / D := by
      have hone : 1 ≤ Real.sqrt (T : ℝ) / D := (le_div_iff₀ hd0).mpr (by simpa using hDs)
      rw [mul_div_assoc] at hroot ⊢
      linarith
    have hp : 0 < 64 * (1 + Real.sqrt ((↑(i - a) : ℝ) / D)) := by positivity
    have hbound := one_div_le_one_div_of_le hp hden
    simpa only [one_div, inv_div] using hbound
  have hbad : (∑ i ∈ Ico u T, if g i < β then rate i else 0) ≤ 2 * (N : ℝ) := by
    apply partition_bad_mass u T L N rate g β huT hNcover
    · intro i hi
      exact ⟨(hr i hi).1, (hr i hi).2.1⟩
    · intro a i ha hai hi hlen hb
      by_contra! hprefix
      exact (not_lt_of_ge ((hshort a i hlen).trans (hgap a i ha hai hi hprefix))) hb
  let goodRate (i : ℕ) := rate i - if g i < β then rate i else 0
  have hgood : D / 4 ≤ ∑ i ∈ Ico u T, goodRate i := by
    dsimp [goodRate]
    rw [sum_sub_distrib]
    linarith
  have hweighted : β * (∑ i ∈ Ico u T, goodRate i) ≤
      ∑ i ∈ Ico u T, rate i * g i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hit : i < T := (mem_Ico.mp hi).2
    dsimp [goodRate]
    by_cases hb : g i < β
    · rw [if_pos hb, sub_self, mul_zero]
      exact mul_nonneg (hr i hit).1 (hr i hit).2.2
    · rw [if_neg hb, sub_zero, mul_comm β]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hb) (hr i hit).1
  calc
    D ^ 2 / (7168 * Real.sqrt (T : ℝ)) ≤ β * (D / 4) := by
      calc
        D ^ 2 / (7168 * Real.sqrt (T : ℝ)) ≤ D ^ 2 / (1024 * Real.sqrt (T : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg D) (by positivity) (by linarith)
        _ = β * (D / 4) := by
          dsimp [β]
          ring
    _ ≤ β * (∑ i ∈ Ico u T, goodRate i) := mul_le_mul_of_nonneg_left hgood hβ0.le
    _ ≤ ∑ i ∈ Ico u T, rate i * g i := hweighted

end FrontierRL.RateBlocks

set_option autoImplicit false

namespace FrontierRL.RateEnd
open Finset

-- The rates concern rounds 0 through T-1. g is the mean absolute action gap.
def terminal : Prop :=
  ∀ (D : ℝ) (T : ℕ) (rate g m b : ℕ → ℝ),
    4 ≤ D → D ^ 2 ≤ (T : ℝ) →
    (∀ i, i < T → 0 ≤ rate i ∧ rate i ≤ 1) →
    (∀ i, i ≤ T → 0 ≤ g i) → m 0 = 0 → b 0 = 0 →
    let α := 4 / (3 * D)
    let v := fun i => m i + g i / 2
    (∀ i, i < T → m (i+1) = (1-α*rate i)*m i + rate i + (1-α)/2*rate i*g i) →
    (∀ i, i < T → b (i+1) = (1-1/D*rate i)*b i + rate i) →
    (∀ u, u ≤ T → D ≤ ∑ i ∈ Ico u T, rate i →
      (∀ i, u ≤ i → i < T → D/2 ≤ v i) →
      D ^ 2 / (7168 * Real.sqrt (T : ℝ)) ≤ ∑ i ∈ Ico u T, rate i*g i) →
    0 < (Real.exp (-6) / 43008) ^ 2 ∧
    (Real.exp (-6) / 43008) ^ 2 * D ^ 4 / (T : ℝ) ≤
      max ((b T-D)^2) ((v T-3*D/4)^2)

end FrontierRL.RateEnd
namespace FrontierRL.RateEnd
open Finset

private noncomputable def mass (rate : ℕ → ℝ) (a t : ℕ) : ℝ :=
  ∑ i ∈ Ico a t, rate i

private noncomputable def contract (coefficient : ℝ) (rate : ℕ → ℝ) (a t : ℕ) : ℝ :=
  ∏ i ∈ Ico a t, (1 - coefficient * rate i)

private noncomputable def injected (coefficient : ℝ) (rate input : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Ico 0 t, input i * contract coefficient rate (i+1) t

private theorem mass_mono (rate : ℕ → ℝ) {a b t u : ℕ}
    (hrate : ∀ i, i < u → 0 ≤ rate i) (ht : t ≤ u) (ha : b ≤ a) :
    mass rate a t ≤ mass rate b u := by
  apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ha ht)
  intro i hi _
  exact hrate i (mem_Ico.mp hi).2

private theorem factor_nonneg {coefficient x : ℝ} (hl : 0 ≤ coefficient) (hu : coefficient ≤ 1/3)
    (_hx : 0 ≤ x) (hxu : x ≤ 1) : 0 ≤ 1 - coefficient*x := by
  have h := mul_le_mul_of_nonneg_left hxu hl
  nlinarith

private theorem exp_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/3) :
    Real.exp (-(3/2)*x) ≤ 1-x := by
  have hp : 0 ≤ 1-x := by linarith
  have he := Real.add_one_le_exp (3/2*x)
  have hp1 : 1 ≤ (1-x)*(3/2*x+1) := by
    nlinarith [mul_nonneg hx (show 0 ≤ 1/3-x by linarith)]
  have hp2 := hp1.trans (mul_le_mul_of_nonneg_left he hp)
  rw [show -(3/2)*x = -(3/2*x) by ring, Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).2
  simpa [mul_comm] using hp2

private theorem contract_bounds (coefficient : ℝ) (rate : ℕ → ℝ) {a t : ℕ}
    (hl : 0 ≤ coefficient) (hu : coefficient ≤ 1/3)
    (hrate : ∀ i, i < t → 0 ≤ rate i ∧ rate i ≤ 1) :
    Real.exp (-(3/2)*coefficient*mass rate a t) ≤ contract coefficient rate a t ∧
    contract coefficient rate a t ≤ Real.exp (-coefficient*mass rate a t) := by
  have lower (i : ℕ) (hi : i ∈ Ico a t) :
      Real.exp (-(3/2)*coefficient*rate i) ≤ 1-coefficient*rate i := by
    have hr := hrate i (mem_Ico.mp hi).2
    have hla : coefficient*rate i ≤ 1/3 := by
      calc
        coefficient*rate i ≤ coefficient*1 := mul_le_mul_of_nonneg_left hr.2 hl
        _ ≤ 1/3 := by simpa using hu
    rw [mul_assoc]
    exact exp_lower (mul_nonneg hl hr.1) hla
  have upper (i : ℕ) (hi : i ∈ Ico a t) :
      1-coefficient*rate i ≤ Real.exp (-coefficient*rate i) := by
    have h := Real.add_one_le_exp (-coefficient*rate i)
    linarith
  constructor
  · simp only [contract, mass, mul_sum, Real.exp_sum]
    exact prod_le_prod (fun _ _ => (Real.exp_pos _).le) lower
  · simp only [contract, mass, mul_sum, Real.exp_sum]
    apply prod_le_prod _ upper
    intro i hi
    exact factor_nonneg hl hu (hrate i (mem_Ico.mp hi).2).1 (hrate i (mem_Ico.mp hi).2).2

private theorem contract_compare (coefficient μ : ℝ) (rate : ℕ → ℝ) (t : ℕ)
    (hl : 0 ≤ coefficient) (hu : coefficient ≤ 1/3) (hμ : μ ≤ coefficient)
    (hrate : ∀ i, i < t → 0 ≤ rate i ∧ rate i ≤ 1) :
    contract coefficient rate 0 t ≤ contract μ rate 0 t := by
  apply prod_le_prod
  · intro i hi
    exact factor_nonneg hl hu (hrate i (mem_Ico.mp hi).2).1 (hrate i (mem_Ico.mp hi).2).2
  · intro i hi
    have h := mul_le_mul_of_nonneg_right hμ (hrate i (mem_Ico.mp hi).2).1
    linarith

private theorem contract_succ (coefficient : ℝ) (rate : ℕ → ℝ) {a t : ℕ} (h : a ≤ t) :
    contract coefficient rate a (t+1) = contract coefficient rate a t * (1 - coefficient*rate t) := by
  unfold contract
  exact prod_Ico_succ_top h _

private theorem injected_succ (coefficient : ℝ) (rate input : ℕ → ℝ) (t : ℕ) :
    injected coefficient rate input (t+1) = (1-coefficient*rate t)*injected coefficient rate input t + input t := by
  unfold injected
  rw [sum_Ico_succ_top (Nat.zero_le t)]
  have he : contract coefficient rate (t+1) (t+1) = 1 := by simp [contract]
  rw [he, mul_one, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [contract_succ coefficient rate (Nat.succ_le_of_lt (mem_Ico.mp hi).2)]
  ring

-- The exact affine solution includes both the surviving initial deficit and all injections.
private theorem affine_solution (coefficient center : ℝ) (rate input value : ℕ → ℝ) (T : ℕ)
    (hcenter : coefficient*center = 1) (hzero : value 0 = 0)
    (hstep : ∀ i, i < T → value (i+1) = (1-coefficient*rate i)*value i + rate i + input i) :
    ∀ t, t ≤ T → value t = center*(1-contract coefficient rate 0 t) + injected coefficient rate input t := by
  intro t
  induction t with
  | zero => intro _; simp [hzero, contract, injected]
  | succ t ih =>
    intro ht
    have ht' : t < T := by omega
    rw [hstep t ht', ih (by omega), contract_succ coefficient rate (Nat.zero_le t), injected_succ]
    have hone : rate t = coefficient*center*rate t := by rw [hcenter, one_mul]
    calc
      _ = (1-coefficient*rate t)*(center*(1-contract coefficient rate 0 t)+injected coefficient rate input t)
          + coefficient*center*rate t + input t := by rw [← hone]
      _ = _ := by ring

private theorem injected_nonneg (coefficient : ℝ) (rate input : ℕ → ℝ) {t : ℕ}
    (hl : 0 ≤ coefficient) (hu : coefficient ≤ 1/3)
    (hrate : ∀ i, i < t → 0 ≤ rate i ∧ rate i ≤ 1)
    (hinput : ∀ i, i < t → 0 ≤ input i) :
    0 ≤ injected coefficient rate input t := by
  apply sum_nonneg
  intro i hi
  exact mul_nonneg (hinput i (mem_Ico.mp hi).2)
    ((Real.exp_pos _).le.trans (contract_bounds coefficient rate hl hu hrate).1)

-- The largest feasible starting point traps the terminal mass within one round of D.
private theorem choose_terminal (D : ℝ) (T : ℕ) (rate : ℕ → ℝ)
    (hD : 4 ≤ D) (hrate : ∀ i, i < T → 0 ≤ rate i ∧ rate i ≤ 1)
    (hS : 4*D ≤ mass rate 0 T) :
    ∃ u, u ≤ T ∧ D ≤ mass rate u T ∧ mass rate u T ≤ D+1 ∧ 2*D ≤ mass rate 0 u := by
  classical
  let candidates := (range (T+1)).filter (fun u => D ≤ mass rate u T)
  have h0 : 0 ∈ candidates := by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by omega), by linarith⟩
  have hn : candidates.Nonempty := ⟨0, h0⟩
  let u := candidates.max' hn
  have humem := mem_filter.mp (max'_mem candidates hn)
  have hu : u ≤ T := by have h := mem_range.mp humem.1; omega
  have hmass : D ≤ mass rate u T := humem.2
  have hult : u < T := by
    by_contra! h
    have he : u = T := by omega
    rw [he, mass] at hmass
    simp at hmass
    linarith
  have hnext : mass rate (u+1) T < D := by
    by_contra! h
    have hmember : u+1 ∈ candidates := mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
    have hmax := le_max' candidates _ hmember
    change u+1 ≤ u at hmax
    omega
  have hsum : rate u + mass rate (u+1) T = mass rate u T := by
    have h := sum_Ico_consecutive rate (show u ≤ u+1 by omega) (show u+1 ≤ T by omega)
    rw [sum_Ico_succ_top (Nat.le_refl u)] at h
    simpa [mass] using h
  have hupper : mass rate u T ≤ D+1 := by linarith [(hrate u hult).2]
  have hsplit : mass rate 0 u + mass rate u T = mass rate 0 T :=
    sum_Ico_consecutive rate (Nat.zero_le u) hu
  exact ⟨u, hu, hmass, hupper, by linarith⟩

-- The deterministic endgame combines the two state errors before taking squares.
set_option maxHeartbeats 600000 in
theorem checkedTerminal : terminal := by
  unfold terminal
  intro D T rate g m b hD hDT hrate hg hm0 hb0
  let α : ℝ := 4 / (3*D)
  let δ : ℝ := 1/D
  let center : ℝ := 3*D/4
  let v : ℕ → ℝ := fun i => m i + g i/2
  let input : ℕ → ℝ := fun i => (1-α)/2*rate i*g i
  change (∀ i, i < T → m (i+1) = (1-α*rate i)*m i + rate i + input i) →
    (∀ i, i < T → b (i+1) = (1-δ*rate i)*b i + rate i) →
    (∀ u, u ≤ T → D ≤ mass rate u T →
      (∀ i, u ≤ i → i < T → D/2 ≤ v i) →
      D^2/(7168*Real.sqrt (T : ℝ)) ≤ ∑ i ∈ Ico u T, rate i*g i) →
    0 < (Real.exp (-6)/43008)^2 ∧
    (Real.exp (-6)/43008)^2*D^4/(T : ℝ) ≤ max ((b T-D)^2) ((v T-center)^2)
  intro hm hb hcount
  have Dpos : 0 < D := by linarith
  have hαpos : 0 < α := by dsimp [α]; positivity
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hαupper : α ≤ 1/3 := by
    dsimp [α]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hδupper : δ ≤ 1/3 := by
    dsimp [δ]
    rw [div_le_iff₀ Dpos]
    linarith
  have hδα : δ ≤ α := by
    dsimp [δ, α]
    rw [div_le_div_iff₀ Dpos (by positivity)]
    linarith
  have hcenter : α*center = 1 := by dsimp [α, center]; field_simp
  have hδD : δ*D = 1 := by dsimp [δ]; field_simp
  have hαD : α*D = 4/3 := by dsimp [α]; field_simp
  have hcenternonneg : 0 ≤ center := by dsimp [center]; positivity
  have hcenterupper : center ≤ D := by dsimp [center]; linarith
  have hcoef : 1/3 ≤ (1-α)/2 := by linarith
  have hinput : ∀ i, i < T → 0 ≤ input i := by
    intro i hi
    dsimp [input]
    exact mul_nonneg (mul_nonneg (by linarith) (hrate i hi).1) (hg i (by omega))
  have hrate' : ∀ i, i < T → 0 ≤ rate i := fun i hi => (hrate i hi).1
  have hmsol := affine_solution α center rate input m T hcenter hm0 hm
  have hbsol : b T = D*(1-contract δ rate 0 T) := by
    have h := affine_solution δ D rate (fun _ => 0) b T hδD hb0
      (by intro i hi; simpa using hb i hi) T le_rfl
    simpa [injected] using h
  have hberror : D-b T = D*contract δ rate 0 T := by rw [hbsol]; ring
  have hPδ := (contract_bounds δ rate (a := 0) hδpos.le hδupper hrate).1
  have hPδpos : 0 ≤ contract δ rate 0 T := (Real.exp_pos _).le.trans hPδ
  have hPcompare := contract_compare α δ rate T hαpos.le hαupper hδα hrate
  have hinit : center*contract α rate 0 T ≤ D-b T := by
    rw [hberror]
    exact (mul_le_mul_of_nonneg_left hPcompare hcenternonneg).trans
      (mul_le_mul_of_nonneg_right hcenterupper hPδpos)
  let K := max (D-b T) |v T-center|
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (le_max_right _ _)
  have hKb : D-b T ≤ K := le_max_left _ _
  have hKv : v T-center ≤ K := (le_abs_self _).trans (le_max_right _ _)
  have hBias : injected α rate input T ≤ 2*K := by
    have h := hmsol T le_rfl
    have hvg : v T = m T + g T/2 := rfl
    linarith only [h, hvg, hinit, hKb, hKv, hg T le_rfl]
  have hTnonneg : 0 ≤ (T : ℝ) := by positivity
  have hsqrt : D ≤ Real.sqrt (T : ℝ) := Real.le_sqrt_of_sq_le hDT
  have hsqrtpos : 0 < Real.sqrt (T : ℝ) := Dpos.trans_le hsqrt
  have hscale : D^2/Real.sqrt (T : ℝ) ≤ D := by
    rw [div_le_iff₀ hsqrtpos, pow_two]
    exact mul_le_mul_of_nonneg_left hsqrt Dpos.le
  have hconstant : 0 < Real.exp (-6)/43008 := by positivity
  have hgoal : Real.exp (-6)/43008 * D^2/Real.sqrt (T : ℝ) ≤ K := by
    by_cases hS : mass rate 0 T < 4*D
    · have hexponent : -6 ≤ -(3/2)*δ*mass rate 0 T := by
        have h := mul_le_mul_of_nonpos_left hS.le (show -(3/2)*δ ≤ 0 by linarith only [hδpos])
        have he : -(3/2)*δ*(4*D) = -6 := by linarith only [hδD]
        linarith only [h, he]
      have hp : Real.exp (-6) ≤ contract δ rate 0 T :=
        (Real.exp_le_exp.mpr hexponent).trans hPδ
      calc
        Real.exp (-6)/43008 * D^2/Real.sqrt (T : ℝ) =
            (Real.exp (-6)/43008)*(D^2/Real.sqrt (T : ℝ)) := by ring
        _ ≤ (Real.exp (-6)/43008)*D := mul_le_mul_of_nonneg_left hscale hconstant.le
        _ ≤ D*Real.exp (-6) := by linarith only [mul_nonneg Dpos.le (Real.exp_pos (-6)).le]
        _ ≤ D*contract δ rate 0 T := mul_le_mul_of_nonneg_left hp Dpos.le
        _ = D-b T := hberror.symm
        _ ≤ K := hKb
    · obtain ⟨u, hu, humass, huupper, hprefix⟩ := choose_terminal D T rate hD hrate (le_of_not_gt hS)
      have hwarm : ∀ i, u ≤ i → i < T → D/2 ≤ v i := by
        intro i hui hiT
        have hrates : ∀ j, j < i → 0 ≤ rate j ∧ rate j ≤ 1 := fun j hj => hrate j (by omega)
        have hpre : 2*D ≤ mass rate 0 i := hprefix.trans
          (mass_mono rate (fun j hj => (hrates j hj).1) hui (Nat.le_refl 0))
        have hexponent : -α*mass rate 0 i ≤ -(8/3) := by
          have h := mul_le_mul_of_nonpos_left hpre (show -α ≤ 0 by linarith only [hαpos])
          linarith only [h, hαD]
        have hexp : Real.exp (-(8/3)) ≤ 1/3 := by
          rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
          have h := Real.add_one_le_exp (8/3)
          linarith only [h]
        have hp : contract α rate 0 i ≤ 1/3 := calc
          _ ≤ Real.exp (-α*mass rate 0 i) := (contract_bounds α rate hαpos.le hαupper hrates).2
          _ ≤ Real.exp (-(8/3)) := Real.exp_le_exp.mpr hexponent
          _ ≤ _ := hexp
        have hI := injected_nonneg α rate input hαpos.le hαupper hrates
          (fun j hj => hinput j (by omega))
        have hmi := hmsol i (by omega)
        have hc : center*(1-1/3) ≤ center*(1-contract α rate 0 i) :=
          mul_le_mul_of_nonneg_left (by linarith only [hp]) hcenternonneg
        have hv : v i = m i + g i/2 := rfl
        have hcenterTwo : center*(1-1/3) = D/2 := by dsimp [center]; ring
        linarith only [hI, hmi, hc, hv, hcenterTwo, hg i (by omega)]
      have hfuture : ∀ i, i ∈ Ico u T → Real.exp (-(5/2)) ≤ contract α rate (i+1) T := by
        intro i hi
        have hm : mass rate (i+1) T ≤ D+1 :=
          (mass_mono rate hrate' (Nat.le_refl T) (by have h := (mem_Ico.mp hi).1; omega)).trans huupper
        have hexponent : -(5/2) ≤ -(3/2)*α*mass rate (i+1) T := by
          have h := mul_le_mul_of_nonpos_left hm (show -(3/2)*α ≤ 0 by linarith only [hαpos])
          have h2 : -(5/2) ≤ -(3/2)*α*(D+1) := by linarith only [hαD, hαupper]
          exact h2.trans h
        exact (Real.exp_le_exp.mpr hexponent).trans
          (contract_bounds α rate hαpos.le hαupper hrate).1
      have hterm : ∀ i, i < T → 0 ≤ input i * contract α rate (i+1) T := by
        intro i hi
        exact mul_nonneg (hinput i hi)
          ((Real.exp_pos _).le.trans (contract_bounds α rate hαpos.le hαupper hrate).1)
      have hbias_lower : Real.exp (-6)/3 * (∑ i ∈ Ico u T, rate i*g i) ≤
          injected α rate input T := calc
        _ = ∑ i ∈ Ico u T, Real.exp (-6)/3*(rate i*g i) := by rw [mul_sum]
        _ ≤ ∑ i ∈ Ico u T, input i * contract α rate (i+1) T := by
          apply sum_le_sum
          intro i hi
          have hir := (mem_Ico.mp hi).2
          have hrg : 0 ≤ rate i*g i := mul_nonneg (hrate i hir).1 (hg i (by omega))
          have hprod := (Real.exp_le_exp.mpr (by norm_num : (-6:ℝ) ≤ -(5/2))).trans (hfuture i hi)
          calc
            _ = (1/3*(rate i*g i))*Real.exp (-6) := by ring
            _ ≤ ((1-α)/2*(rate i*g i))*contract α rate (i+1) T :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcoef hrg) hprod (Real.exp_pos _).le (by positivity)
            _ = _ := by dsimp [input]; ring
        _ ≤ injected α rate input T := by
          apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (Nat.zero_le u) (Nat.le_refl T))
          intro i hi _
          exact hterm i (mem_Ico.mp hi).2
      have hgap := hcount u hu humass hwarm
      have hscaled := mul_le_mul_of_nonneg_left hgap (show 0 ≤ Real.exp (-6)/3 by positivity)
      have hcombine := hscaled.trans (hbias_lower.trans hBias)
      have heq : Real.exp (-6)/3*(D^2/(7168*Real.sqrt (T : ℝ))) =
          2*(Real.exp (-6)/43008*D^2/Real.sqrt (T : ℝ)) := by
        field_simp [ne_of_gt hsqrtpos]
        ring
      rw [heq] at hcombine
      linarith only [hcombine]
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ Real.exp (-6)/43008 * D^2/Real.sqrt (T : ℝ)) hK0).2 hgoal
  have hKsq : K^2 ≤ max ((b T-D)^2) ((v T-center)^2) := by
    rcases le_total (D-b T) |v T-center| with h | h
    · dsimp [K]
      rw [max_eq_right h, sq_abs]
      exact le_max_right _ _
    · dsimp [K]
      rw [max_eq_left h, show D-b T = -(b T-D) by ring, neg_sq]
      exact le_max_left _ _
  constructor
  · positivity
  · calc
      (Real.exp (-6)/43008)^2*D^4/(T : ℝ) =
          (Real.exp (-6)/43008 * D^2/Real.sqrt (T : ℝ))^2 := by
        rw [show (Real.exp (-6)/43008 * D^2/Real.sqrt (T : ℝ))^2 =
          (Real.exp (-6)/43008 * D^2)^2/(Real.sqrt (T : ℝ))^2 from div_pow _ _ _,
          Real.sq_sqrt hTnonneg]
        ring
      _ ≤ K^2 := hsq
      _ ≤ _ := hKsq

end FrontierRL.RateEnd
set_option autoImplicit false

namespace FrontierRL.Rate
open RateModel

noncomputable def constant : ℝ := (Real.exp (-6) / 43008) ^ 2

-- Largest mean squared state-value error for the sampled three-state table.
def lowerBound : Prop :=
  0 < constant ∧
  ∀ (Ω : Type) [Fintype Ω] (T : ℕ) (D : ℝ) (run : Run Ω T D),
    4 ≤ D → D ^ 2 ≤ (T : ℝ) →
    constant * D ^ 4 / (T : ℝ) ≤ risk run

-- Exact finite product space and schedule, for each discount in the source question.
def independentSamples : Prop :=
  0 < constant ∧
  ∀ (discount : ℝ) (T : ℕ) (rate : ℕ → ℝ),
    3/4 ≤ discount → discount < 1 →
    let D := 1/(1-discount)
    D ^ 2 ≤ (T : ℝ) →
    (∀ i, i < T → 0 ≤ rate i ∧ rate i ≤ 1) →
    gamma D = discount ∧
    bellman D (optimalValue D) = optimalValue D ∧
    (∀ f, bellman D f = f → f = optimalValue D) ∧
    ∃ run : Run (RateProduct.Outcome T) T D,
      run.rate = rate ∧
      run.process.probability = RateProduct.probability T (selfLoopProbability D) ∧
      run.process.history = RateProduct.history T ∧
      run.process.selfLoop = RateProduct.selfLoop T ∧
      constant * D ^ 4 / (T : ℝ) ≤ risk run

end FrontierRL.Rate
namespace FrontierRL.Rate
open RateModel

theorem checkedLowerBound : lowerBound := by
  constructor
  · unfold constant
    positivity
  intro Ω inst T D run hD hT
  obtain ⟨hm, hb, hvalues, hrec⟩ := checkedExpectedRecurrences Ω T D run hD
  have terminal := RateEnd.checkedTerminal D T run.rate (g run) (m run) (b run) hD hT
    run.rate_bounds (fun i hi => (hvalues i hi).2) hm hb
    (fun i hi => (hrec i hi).1) (fun i hi => (hrec i hi).2)
  have endgame :
      constant * D ^ 4 / (T : ℝ) ≤ max ((b run T-D)^2) ((v run T-3*D/4)^2) := by
    rw [(hvalues T (le_refl T)).1]
    apply And.right (a := 0 < constant)
    apply terminal
    intro u hu hmass warm
    apply RateBlocks.checkedCounting u T D run.rate (g run) hu hD hT
    · intro i hi
      exact ⟨(run.rate_bounds i hi).1, (run.rate_bounds i hi).2, (hvalues i hi.le).2⟩
    · exact hmass
    intro a i hua hai hi mass
    apply checkedWarmGap Ω T D run hD a i hai hi.le mass
    intro j haj hji
    rw [(hvalues j (hji.trans hi).le).1]
    exact warm j (hua.trans haj) (hji.trans hi)
  exact endgame.trans (checkedRiskComparison Ω T D run hD)

theorem checkedIndependentSamples : independentSamples := by
  refine ⟨checkedLowerBound.1, ?_⟩
  intro discount T rate hlo hhi D hT rateBounds
  have hpos : 0 < 1-discount := by linarith
  have hD : 4 ≤ D := by
    change 4 ≤ 1/(1-discount)
    apply (le_div_iff₀ hpos).2
    linarith
  have hg : gamma D = discount := by
    change 1-1/(1/(1-discount)) = discount
    simp
  obtain ⟨hbell, hunique⟩ := checkedOptimalValues D hD
  obtain ⟨_, _, hp, hpl, _⟩ := checkedConstants D hD
  have hp0 : 0 ≤ selfLoopProbability D := by linarith
  obtain ⟨process, hprob, hhistory, hsample⟩ :=
    RateProduct.checkedProductProcess T (selfLoopProbability D) hp0 hpl.le
  let run : Run (RateProduct.Outcome T) T D := ⟨process, rate, rateBounds⟩
  exact ⟨hg, hbell, hunique, run, rfl, hprob, hhistory, hsample,
    checkedLowerBound.2 (RateProduct.Outcome T) T D run hD hT⟩

end FrontierRL.Rate

-- Public target comparisons and axiom reports.
example : FrontierRL.RateGap.stoppedGap := FrontierRL.RateGap.checkedStoppedGap
#print axioms FrontierRL.RateGap.checkedStoppedGap
example : FrontierRL.RateModel.constants := FrontierRL.RateModel.checkedConstants
#print axioms FrontierRL.RateModel.checkedConstants
example : FrontierRL.RateModel.optimalValues := FrontierRL.RateModel.checkedOptimalValues
#print axioms FrontierRL.RateModel.checkedOptimalValues
example : FrontierRL.RateModel.exactTable := FrontierRL.RateModel.checkedExactTable
#print axioms FrontierRL.RateModel.checkedExactTable
example : FrontierRL.RateModel.expectedRecurrences := FrontierRL.RateModel.checkedExpectedRecurrences
#print axioms FrontierRL.RateModel.checkedExpectedRecurrences
example : FrontierRL.RateModel.warmGap := FrontierRL.RateModel.checkedWarmGap
#print axioms FrontierRL.RateModel.checkedWarmGap
example : FrontierRL.RateModel.riskComparison := FrontierRL.RateModel.checkedRiskComparison
#print axioms FrontierRL.RateModel.checkedRiskComparison
example : FrontierRL.RateProduct.productProcess := FrontierRL.RateProduct.checkedProductProcess
#print axioms FrontierRL.RateProduct.checkedProductProcess
example : FrontierRL.RateProduct.realized := FrontierRL.RateProduct.checkedRealized
#print axioms FrontierRL.RateProduct.checkedRealized
example : FrontierRL.RateBlocks.counting := FrontierRL.RateBlocks.checkedCounting
#print axioms FrontierRL.RateBlocks.checkedCounting
example : FrontierRL.RateEnd.terminal := FrontierRL.RateEnd.checkedTerminal
#print axioms FrontierRL.RateEnd.checkedTerminal
example : FrontierRL.Rate.lowerBound := FrontierRL.Rate.checkedLowerBound
#print axioms FrontierRL.Rate.checkedLowerBound
example : FrontierRL.Rate.independentSamples := FrontierRL.Rate.checkedIndependentSamples
#print axioms FrontierRL.Rate.checkedIndependentSamples

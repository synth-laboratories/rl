import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false

-- A phase transition in greedy QV-learning. The principal results are checkedThreshold and checkedPaired.
namespace FrontierRL.VisitClock

open Filter Finset
open scoped Topology
noncomputable section

abbrev Tape := ℕ → Option Bool

def chance (p : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-p) / 2

def mass (p : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, chance p j

def taken (u : Tape) (b : Bool) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, if u j = some b then (1 : ℝ) else 0

def goodTape (p : ℝ) (u : Tape) : Prop :=
  ∀ b : Bool, Tendsto (fun n => taken u b n / mass p n) atTop (𝓝 1)

def rateFacts (p : ℝ) : Prop :=
  Tendsto (mass p) atTop atTop ∧
  Tendsto (fun n : ℕ => mass p n / (n : ℝ)) atTop (𝓝 0) ∧
  Tendsto (fun n : ℕ => (∑ j ∈ range n, mass p (j+1)) / ((n : ℝ) * mass p n))
    atTop (𝓝 (1 / (2 - p)))

def profile (p : ℝ) : Prop := 0 < p ∧ p ≤ 1

end
end FrontierRL.VisitClock

-- Local update rules and visit counters.
namespace FrontierRL.VisitClock
open Filter Finset
open scoped Topology
noncomputable section

abbrev Actions := ℕ → Bool

-- Clock n counts the first n samples. Sample n is the next observation.
def visits (a : Actions) (b : Bool) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, if a j = b then 1 else 0

def gain (a : Actions) (n : ℕ) : ℝ :=
  1 / ((visits a (a n) n : ℝ) + 1)

def masked (a : Actions) (b : Bool) (n : ℕ) : ℝ :=
  if a n = b then gain a n else 0

def avg (α z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1 - α n) * avg α z n + α n * z n

def vEntry (a : Actions) (z : ℕ → ℝ) : ℕ → ℝ := avg (gain a) z

def qEntry (a : Actions) (z : ℕ → ℝ) (b : Bool) : ℕ → ℝ :=
  avg (masked a b) z

def weight (a : Actions) (b : Bool) : ℕ → ℝ :=
  vEntry a (fun n => if a n = b then 1 else 0)

def fair (a : Actions) : Prop := ∀ b : Bool, Tendsto (visits a b) atTop atTop

def stepSums (α : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ α n ∧ α n ≤ 1) ∧
  Tendsto (fun n => ∑ j ∈ range n, α j) atTop atTop ∧
  Summable (fun n => α n ^ 2)

theorem visits_zero (a : Actions) (b : Bool) : visits a b 0 = 0 := by simp [visits]

theorem visits_succ (a : Actions) (b : Bool) (n : ℕ) :
    visits a b (n+1) = visits a b n + if a n = b then 1 else 0 := by
  unfold visits
  rw [sum_range_succ]

theorem gain_bounds (a : Actions) (n : ℕ) : 0 < gain a n ∧ gain a n ≤ 1 := by
  unfold gain
  exact ⟨by positivity, (div_le_self (by norm_num) (by simp))⟩

theorem visits_both (a : Actions) (b : Bool) (n : ℕ) :
    visits a b n + visits a (!b) n = n := by
  induction n with
  | zero => simp [visits_zero]
  | succ n ih =>
    rw [visits_succ, visits_succ]
    cases b <;> cases h : a n <;> simp at * <;> omega

end
end FrontierRL.VisitClock

-- The three-state process. Played records the order of observations and updates.
namespace FrontierRL.VisitClock
open Filter Finset
open scoped Topology
noncomputable section

-- Time at a state is its local visit index, starting at zero.
structure Cell where
  a : Actions
  z : ℕ → ℝ

def Cell.v (c : Cell) := vEntry c.a c.z
def Cell.q (c : Cell) (b : Bool) := qEntry c.a c.z b
def Cell.n (c : Cell) (b : Bool) := visits c.a b

def pick (coin : Option Bool) (yes no : ℝ) : Bool :=
  match coin with
  | some b => b
  | none => decide (no ≤ yes)

def follows (c : Cell) (u : Tape) : Prop :=
  ∀ n, c.a n = pick (u n) (c.q true n) (c.q false n)

-- At the root true means left. On the left true pays one and false pays zero.
-- On the right either action pays r. Both branches return to the root.
def prize (r : ℝ) (i b : Bool) : ℝ :=
  if i then (if b then 1 else 0) else r

structure Coins where
  root : Tape
  side : Bool → Tape

structure Play where
  root : Cell
  side : Bool → Cell

structure Played (γ r : ℝ) (u : Coins) (w : Play) : Prop where
  atRoot : follows w.root u.root
  atSide : ∀ i, follows (w.side i) (u.side i)
  rootTarget : ∀ n, w.root.z n =
    γ * (w.side (w.root.a n)).v (w.root.n (w.root.a n) n)
  sideTarget : ∀ n i, w.root.a n = i →
    (w.side i).z (w.root.n i n) =
      prize r i ((w.side i).a (w.root.n i n)) + γ * w.root.v (n+1)

def regular (p : ℝ) (u : Coins) : Prop :=
  goodTape p u.root ∧ ∀ i, goodTape p (u.side i)

def within (γ r : ℝ) : Prop := 0 < γ ∧ γ < 1/2 ∧ 1/2 < r ∧ r < 1

end
end FrontierRL.VisitClock

-- Step sums and scalar tracking of an interval.
namespace FrontierRL.VisitClock

open Filter Finset
open scoped Topology
noncomputable section

def reciprocalStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem harmonic_log_lower (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ j ∈ range n, reciprocalStep j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hq : 0 < (n : ℝ) + 2 := by positivity
    have hlog : Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤
        ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at hlog
    have heq : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = reciprocalStep n := by
      unfold reciprocalStep
      field_simp
      ring
    rw [heq] at hlog
    rw [sum_range_succ, Nat.cast_succ]
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith

theorem harmonic_diverges :
    Tendsto (fun n : ℕ => ∑ j ∈ range n, reciprocalStep j) atTop atTop := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro r
    obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.1
      (tendsto_natCast_atTop_atTop (R := ℝ))) r
    exact ⟨m, fun n hn => le_trans (hm n hn) (by linarith)⟩
  have hlog := Real.tendsto_log_atTop.comp hcast
  rw [tendsto_atTop_atTop] at hlog ⊢
  intro r
  obtain ⟨m, hm⟩ := hlog r
  exact ⟨m, fun n hn => le_trans (hm n hn) (harmonic_log_lower n)⟩

theorem reciprocal_square_step (n : ℕ) :
    reciprocalStep n ^ 2 ≤ 2 * (reciprocalStep n - reciprocalStep (n+1)) := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hq : 0 < (n : ℝ) + 2 := by positivity
  have hnext : (↑(n+1) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  unfold reciprocalStep
  rw [hnext]
  calc
    (1 / ((n : ℝ) + 1)) ^ 2 = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
      field_simp
    _ ≤ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      apply (div_le_div_iff₀ (mul_pos hp hp) (mul_pos hp hq)).2
      have hn : 0 ≤ (n : ℝ) := by positivity
      nlinarith
    _ = 2 * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
      field_simp
      ring

theorem harmonic_square_bound (n : ℕ) :
    ∑ j ∈ range n, reciprocalStep j ^ 2 ≤ 2 - 2 * reciprocalStep n := by
  induction n with
  | zero => norm_num [reciprocalStep]
  | succ n ih =>
    rw [sum_range_succ]
    have hs := reciprocal_square_step n
    linarith

theorem masked_visit_sum (a : Actions) (b : Bool) (f : ℝ → ℝ) (hf : f 0 = 0)
    (n : ℕ) :
    ∑ j ∈ range n, f (masked a b j) =
      ∑ k ∈ range (visits a b n), f (reciprocalStep k) := by
  induction n with
  | zero => simp [visits_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, visits_succ]
    by_cases hb : a n = b
    · simp [hb, masked, gain, reciprocalStep, sum_range_succ]
    · simp [hb, masked, hf]

theorem masked_bounds (a : Actions) (b : Bool) (n : ℕ) :
    0 ≤ masked a b n ∧ masked a b n ≤ 1 := by
  by_cases hb : a n = b
  · simpa [masked, hb] using ⟨(gain_bounds a n).1.le, (gain_bounds a n).2⟩
  · simp [masked, hb]

theorem masked_step_sums (a : Actions) (b : Bool) (ha : fair a) :
    stepSums (masked a b) := by
  refine ⟨masked_bounds a b, ?_, ?_⟩
  · have h := harmonic_diverges.comp (ha b)
    convert h using 1
    funext n
    exact masked_visit_sum a b id rfl n
  · apply summable_of_sum_range_le (c := 2) (fun _ => sq_nonneg _)
    intro n
    rw [masked_visit_sum a b (fun x => x ^ 2) (by norm_num) n]
    have hb := harmonic_square_bound (visits a b n)
    have hp : 0 ≤ reciprocalStep (visits a b n) := by unfold reciprocalStep; positivity
    linarith

theorem fair_steps (a : Actions) (ha : fair a) :
    stepSums (gain a) ∧ ∀ b : Bool, stepSums (masked a b) := by
  have hm (b : Bool) := masked_step_sums a b ha
  refine ⟨⟨fun n => ⟨(gain_bounds a n).1.le, (gain_bounds a n).2⟩, ?_, ?_⟩, hm⟩
  · rw [tendsto_atTop_atTop]
    intro r
    obtain ⟨m, hm'⟩ := (tendsto_atTop_atTop.1 (hm false).2.1) r
    refine ⟨m, fun n hn => le_trans (hm' n hn) ?_⟩
    apply sum_le_sum
    intro j hj
    by_cases h : a j = false <;> simp [masked, h, (gain_bounds a j).1.le]
  · have hp : (fun n => gain a n ^ 2) =
        (fun n => masked a false n ^ 2 + masked a true n ^ 2) := by
      funext n
      cases h : a n <;> simp [masked, h]
    rw [hp]
    exact (hm false).2.2.add (hm true).2.2

theorem avg_forgets (α z : ℕ → ℝ) (hα : stepSums α) (c : ℝ)
    (h : ∀ᶠ n in atTop, 0 < α n → z n ≤ c) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, avg α z n ≤ c + ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hstay (n : ℕ) (hn : N ≤ n) (hv : avg α z n ≤ c + ε) :
      avg α z (n+1) ≤ c + ε := by
    have hnon := (hα.1 n).1
    have hunit := (hα.1 n).2
    by_cases hz : α n = 0
    · simpa [avg, hz] using hv
    · have hzn := hN n hn (lt_of_le_of_ne hnon (Ne.symm hz))
      have h1 := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1 - α n by linarith)
      have h2 := mul_le_mul_of_nonneg_left (show z n ≤ c + ε by linarith) hnon
      rw [avg]
      nlinarith
  have hhit : ∃ m, N ≤ m ∧ avg α z m ≤ c + ε := by
    by_contra hnone
    push_neg at hnone
    have hdrop (n : ℕ) (hn : N ≤ n) :
        avg α z (n+1) ≤ avg α z n - ε * α n := by
      have hnon := (hα.1 n).1
      by_cases hz : α n = 0
      · simp [avg, hz]
      · have hzn := hN n hn (lt_of_le_of_ne hnon (Ne.symm hz))
        have hv := hnone n hn
        have hsub : z n ≤ avg α z n - ε := by linarith
        have hm := mul_le_mul_of_nonneg_left hsub hnon
        rw [avg]
        nlinarith
    have hbudget (n : ℕ) (hn : N ≤ n) :
        avg α z n + ε * (∑ j ∈ range n, α j) ≤
          avg α z N + ε * (∑ j ∈ range N, α j) := by
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih =>
        rw [sum_range_succ]
        have hd := hdrop n hn
        nlinarith
    let B : ℝ := avg α z N + ε * (∑ j ∈ range N, α j)
    obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.1 hα.2.1) ((B-c)/ε+1)
    let m := max N M
    have hNm : N ≤ m := le_max_left _ _
    have hMm : M ≤ m := le_max_right _ _
    have hbig := hM m hMm
    have hbelow := hbudget m hNm
    have habove := hnone m hNm
    have hh := (div_le_iff₀ hε).1 (show (B - c)/ε ≤ ∑ j ∈ range m, α j by linarith)
    change avg α z m + ε * (∑ j ∈ range m, α j) ≤ B at hbelow
    nlinarith
  obtain ⟨m, hmN, hm⟩ := hhit
  refine eventually_atTop.2 ⟨m, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hm
  | succ n hn ih => exact hstay n (hmN.trans hn) ih

theorem avg_neg (α z : ℕ → ℝ) (n : ℕ) :
    avg α (fun j => -z j) n = -avg α z n := by
  induction n with
  | zero => simp [avg]
  | succ n ih => simp only [avg, ih]; ring

theorem avg_forgets_lower (α z : ℕ → ℝ) (hα : stepSums α) (c : ℝ)
    (h : ∀ᶠ n in atTop, 0 < α n → c ≤ z n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, c - ε ≤ avg α z n := by
  intro ε hε
  have hneg : ∀ᶠ n in atTop, 0 < α n → -z n ≤ -c := by
    filter_upwards [h] with n hn hp
    exact neg_le_neg (hn hp)
  filter_upwards [avg_forgets α (fun n => -z n) hα (-c) hneg ε hε] with n hn
  rw [avg_neg] at hn
  linarith

end
end FrontierRL.VisitClock

-- Tail bounds for samples on different clocks.
namespace FrontierRL.VisitClock
open Filter Finset
open scoped Topology
noncomputable section

-- A tail enclosure. This avoids assuming that either the policy or the
-- iterates have limits while the ordering of the two actions is unknown.
def Band (x : ℕ → ℝ) (l u : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, l - ε ≤ x n ∧ x n ≤ u + ε

variable {x y : ℕ → ℝ} {l u c d : ℝ}

theorem band_of_limit (h : Tendsto x atTop (𝓝 c)) : Band x c c := by
  intro ε he
  filter_upwards [h.eventually (lt_mem_nhds (show c - ε < c by linarith)),
    h.eventually (gt_mem_nhds (show c < c + ε by linarith))] with n hl hu
  exact ⟨le_of_lt hl, le_of_lt hu⟩

theorem Band.limit (h : Band x c c) : Tendsto x atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.2
  intro ε he
  filter_upwards [h (ε/2) (by linarith)] with n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hn.1, hn.2]

theorem Band.add (hx : Band x l u) (hy : Band y c d) :
    Band (fun n => x n + y n) (l+c) (u+d) := by
  intro ε he
  filter_upwards [hx (ε/2) (by linarith), hy (ε/2) (by linarith)] with n hx' hy'
  constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]

theorem Band.gap (hx : Band x l u) (hy : Band y c d) (h : u < c) :
    ∀ᶠ n in atTop, x n < y n := by
  have he : 0 < (c-u)/3 := by linarith
  filter_upwards [hx _ he, hy _ he] with n hx' hy'
  linarith [hx'.2, hy'.1]

theorem band_avg (α z : ℕ → ℝ) (hα : stepSums α)
    (h : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, 0 < α n → l - ε ≤ z n ∧ z n ≤ u + ε) :
    Band (avg α z) l u := by
  intro ε he
  have hε : 0 < ε/2 := by linarith
  have h' := h _ hε
  have hl := avg_forgets_lower α z hα (l - ε/2)
    (h'.mono fun _ hn hp => (hn hp).1) _ hε
  have hu := avg_forgets α z hα (u + ε/2)
    (h'.mono fun _ hn hp => (hn hp).2) _ hε
  filter_upwards [hl, hu] with n ha hb
  constructor <;> linarith

theorem Band.avg (h : Band x l u) {α : ℕ → ℝ} (hα : stepSums α) :
    Band (avg α x) l u := by
  apply band_avg α x hα
  intro ε he
  exact (h ε he).mono (fun _ h' _ => h')

theorem avg_split (α z t : ℕ → ℝ) :
    avg α z = fun n => avg α t n + avg α (fun j => z j - t j) n := by
  funext n
  induction n with
  | zero => simp [avg]
  | succ n ih => simp only [avg, ih]; ring

theorem avg_constant (α : ℕ → ℝ) (hα : stepSums α) (b : ℝ) :
    Tendsto (avg α (fun _ => b)) atTop (𝓝 b) :=
  ((band_of_limit tendsto_const_nhds).avg hα).limit

-- Contract the two ends of the interval, without imposing any monotonicity
-- or synchronization requirement on the sample paths.
theorem band_contract (x : ℕ → ℝ) (h0 : ∀ n, 0 ≤ x n ∧ x n ≤ 2)
    (a b k : ℝ) (hk : 0 ≤ k) (hk' : k < 1)
    (step : ∀ l u, Band x l u → Band x (a+k*l) (b+k*u)) :
    Band x (a/(1-k)) (b/(1-k)) := by
  let L := a/(1-k)
  let U := b/(1-k)
  let M := 2 + |L| + |U|
  have hL : a + k * L = L := by
    dsimp [L]
    have : 0 < 1-k := by linarith
    field_simp
    ring
  have hU : b + k * U = U := by
    dsimp [U]
    have : 0 < 1-k := by linarith
    field_simp
    ring
  have hb (m : ℕ) : Band x (L - M*k^m) (U + M*k^m) := by
    induction m with
    | zero =>
      simp only [pow_zero, mul_one]
      intro ε he
      apply Eventually.of_forall
      intro n
      dsimp [M]
      constructor <;> linarith [(h0 n).1, (h0 n).2, le_abs_self L, neg_le_abs U,
        abs_nonneg L, abs_nonneg U]
    | succ m ih =>
      convert step _ _ ih using 1
      · rw [pow_succ]; linarith
      · rw [pow_succ]; linarith
  have hz : Tendsto (fun n : ℕ => M*k^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk hk').const_mul M
  intro ε he
  obtain ⟨m, hm⟩ := (hz.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by linarith))).exists
  change M*k^m < ε/2 at hm
  filter_upwards [hb m (ε/2) (by linarith)] with n hn
  change L - ε ≤ x n ∧ x n ≤ U + ε
  constructor <;> linarith [hn.1, hn.2]

end
end FrontierRL.VisitClock

-- Forced exploration covers every pair and the entries stay bounded.
namespace FrontierRL.VisitClock

open Filter Finset
open scoped Topology
noncomputable section

namespace BoundsProof

theorem forced_le_visits (u : Tape) (c : Cell) (hc : follows c u)
    (b : Bool) (n : ℕ) : taken u b n ≤ (visits c.a b n : ℝ) := by
  unfold taken visits
  push_cast
  apply sum_le_sum
  intro j hj
  by_cases h : u j = some b
  · have ha := hc j
    rw [h] at ha
    change c.a j = b at ha
    simp [h, ha]
  · simp [h]
    split_ifs <;> norm_num

theorem nat_visit_le_time (a : Actions) (b : Bool) (n : ℕ) : visits a b n ≤ n := by
  have h := visits_both a b n
  omega

theorem weighted_bounds (α v z : ℝ) (hα : 0 ≤ α ∧ α ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 2) (hz : 0 ≤ z ∧ z ≤ 2) :
    0 ≤ (1-α)*v+α*z ∧ (1-α)*v+α*z ≤ 2 := by
  have hremain : 0 ≤ 1-α := by linarith [hα.2]
  have h1 := mul_le_mul_of_nonneg_left hv.2 hremain
  have h2 := mul_le_mul_of_nonneg_left hz.2 hα.1
  constructor
  · exact add_nonneg (mul_nonneg hremain hv.1) (mul_nonneg hα.1 hz.1)
  · linarith

theorem cell_bounds_step (c : Cell) (n : ℕ)
    (hv : 0 ≤ c.v n ∧ c.v n ≤ 2) (hz : 0 ≤ c.z n ∧ c.z n ≤ 2) :
    0 ≤ c.v (n+1) ∧ c.v (n+1) ≤ 2 :=
  weighted_bounds (gain c.a n) (c.v n) (c.z n)
    ⟨(gain_bounds c.a n).1.le, (gain_bounds c.a n).2⟩ hv hz

theorem prize_bounds (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (i b : Bool) :
    0 ≤ prize r i b ∧ prize r i b ≤ 1 := by
  cases i <;> cases b <;> simp [prize, hr.1, hr.2]

theorem discounted_bound (γ v : ℝ) (hγ : 0 < γ ∧ γ < 1/2)
    (hv : 0 ≤ v ∧ v ≤ 2) : 0 ≤ γ*v ∧ γ*v ≤ 1 := by
  refine ⟨mul_nonneg hγ.1.le hv.1, ?_⟩
  calc γ*v ≤ γ*2 := mul_le_mul_of_nonneg_left hv.2 hγ.1.le
    _ ≤ 1 := by linarith [hγ.2]

end BoundsProof

theorem follows_fair (p : ℝ) (u : Tape) (c : Cell) (hr : rateFacts p)
    (hu : goodTape p u) (hc : follows c u) : fair c.a := by
  intro b
  have hevent : ∀ᶠ n in atTop, (1/2 : ℝ) < taken u b n / mass p n :=
    (tendsto_order.1 (hu b)).1 _ (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  rw [tendsto_atTop_atTop]
  intro k
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.1 hr.1) (2 * (k : ℝ) + 1)
  refine ⟨max N M, fun n hn => ?_⟩
  have hm := hM n ((le_max_right N M).trans hn)
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hp : 0 < mass p n := by linarith
  have ht := (lt_div_iff₀ hp).1 (hN n ((le_max_left N M).trans hn))
  have hf := BoundsProof.forced_le_visits u c hc b n
  have hreal : (k : ℝ) ≤ (visits c.a b n : ℝ) := by linarith
  exact_mod_cast hreal

theorem side_time (w : Play) (hf : fair w.root.a) (i : Bool) (k : ℕ) :
    ∃ n, k ≤ n ∧ w.root.a n = i ∧ w.root.n i n = k := by
  obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.1 (hf i)) (k+1)
  have hex : ∃ n, k+1 ≤ visits w.root.a i n := ⟨m, hm m le_rfl⟩
  have hspec := Nat.find_spec hex
  cases hfind : Nat.find hex with
  | zero =>
    rw [hfind, visits_zero] at hspec
    omega
  | succ n =>
    rw [hfind, visits_succ] at hspec
    have hprev := Nat.find_min hex (show n < Nat.find hex by rw [hfind]; omega)
    have haction : w.root.a n = i := by
      by_contra hno
      simp [hno] at hspec
      exact hprev hspec
    rw [if_pos haction] at hspec
    have hcount : visits w.root.a i n = k := by omega
    have hn := BoundsProof.nat_visit_le_time w.root.a i n
    exact ⟨n, by omega, haction, hcount⟩

theorem root_bounds (γ r : ℝ) (u : Coins) (w : Play)
    (hc : within γ r) (hw : Played γ r u w) :
    ∀ n, 0 ≤ w.root.v n ∧ w.root.v n ≤ 2 := by
  have hγ : 0 < γ ∧ γ < 1/2 := ⟨hc.1, hc.2.1⟩
  have hr : 0 ≤ r ∧ r ≤ 1 := ⟨by linarith [hc.2.2.1], hc.2.2.2.le⟩
  have invariant (n : ℕ) :
      (0 ≤ w.root.v n ∧ w.root.v n ≤ 2) ∧
        ∀ i : Bool, 0 ≤ (w.side i).v (w.root.n i n) ∧
          (w.side i).v (w.root.n i n) ≤ 2 := by
    induction n with
    | zero => norm_num [Cell.v, Cell.n, vEntry, avg, visits_zero]
    | succ n ih =>
      have hzRoot : 0 ≤ w.root.z n ∧ w.root.z n ≤ 2 := by
        rw [hw.rootTarget]
        have h := BoundsProof.discounted_bound γ _ hγ (ih.2 (w.root.a n))
        exact ⟨h.1, h.2.trans (by norm_num)⟩
      have hroot := BoundsProof.cell_bounds_step w.root n ih.1 hzRoot
      refine ⟨hroot, fun i => ?_⟩
      have hn : w.root.n i (n+1) = w.root.n i n + if w.root.a n = i then 1 else 0 :=
        visits_succ w.root.a i n
      rw [hn]
      by_cases hi : w.root.a n = i
      · rw [if_pos hi]
        have hzSide : 0 ≤ (w.side i).z (w.root.n i n) ∧
            (w.side i).z (w.root.n i n) ≤ 2 := by
          rw [hw.sideTarget n i hi]
          have hp := BoundsProof.prize_bounds r hr i ((w.side i).a (w.root.n i n))
          have hd := BoundsProof.discounted_bound γ _ hγ hroot
          exact ⟨add_nonneg hp.1 hd.1, by linarith [hp.2, hd.2]⟩
        exact BoundsProof.cell_bounds_step (w.side i) (w.root.n i n) (ih.2 i) hzSide
      · simpa [hi] using ih.2 i
  exact fun n => (invariant n).1

end
end FrontierRL.VisitClock

-- An exact product formula for the weight assigned to each action.
namespace FrontierRL.VisitClock

open Filter Finset
open scoped Topology
noncomputable section

namespace WeightProof

def count (a : Actions) (b : Bool) (n : ℕ) : ℝ := visits a b n

def frequentSum (a : Actions) (b : Bool) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, if a j = b then count a (!b) (j+1) else 0

theorem count_succ (a : Actions) (b : Bool) (n : ℕ) :
    count a b (n+1) = count a b n + if a n = b then 1 else 0 := by
  unfold count
  rw [visits_succ, Nat.cast_add]
  split <;> simp_all

theorem count_both (a : Actions) (b : Bool) (n : ℕ) :
    count a b n + count a (!b) n = (n : ℝ) := by
  simp only [count, ← Nat.cast_add, visits_both]

theorem count_nonneg (a : Actions) (b : Bool) (n : ℕ) : 0 ≤ count a b n := by
  unfold count
  positivity

theorem count_mono (a : Actions) (b : Bool) : Monotone (count a b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [count_succ]
  split <;> linarith

theorem taken_succ (u : Tape) (b : Bool) (n : ℕ) :
    taken u b (n+1) = taken u b n + if u n = some b then 1 else 0 := by
  simp only [taken, sum_range_succ]

theorem weight_succ (a : Actions) (b : Bool) (n : ℕ) :
    weight a b (n+1) = (1 - gain a n) * weight a b n +
      gain a n * (if a n = b then 1 else 0) := rfl

theorem pair_weight_identity (a : Actions) (b : Bool) (n : ℕ) :
    count a b n * count a (!b) n * weight a b n = frequentSum a b n := by
  induction n with
  | zero => simp [count, visits_zero, frequentSum]
  | succ n ih =>
    rw [frequentSum, sum_range_succ, ← frequentSum, ← ih, weight_succ,
      count_succ, count_succ (a := a) (b := !b)]
    by_cases h : a n = b
    · have h' : a n ≠ !b := by cases b <;> simp_all
      have hden : count a b n + 1 ≠ 0 := by have := count_nonneg a b n; positivity
      have hg : gain a n = 1 / (count a b n + 1) := by unfold gain; rw [h]; rfl
      simp only [hg, if_pos h, if_neg h', add_zero, mul_one]
      field_simp [hden]
      ring
    · have h' : a n = !b := by cases b <;> cases ha : a n <;> simp_all
      have hden : count a (!b) n + 1 ≠ 0 := by have := count_nonneg a (!b) n; positivity
      have hg : gain a n = 1 / (count a (!b) n + 1) := by unfold gain; rw [h']; rfl
      simp only [hg, if_neg h, if_pos h', add_zero, mul_zero]
      field_simp [hden]
      ring

theorem mass_mono (p : ℝ) : Monotone (mass p) := by
  apply monotone_nat_of_le_succ
  intro n
  change mass p n ≤ ∑ j ∈ range (n+1), chance p j
  rw [sum_range_succ]
  change mass p n ≤ mass p n + chance p n
  have : 0 ≤ chance p n := by unfold chance; positivity
  linarith

theorem mass_nonnegative (p : ℝ) (n : ℕ) : 0 ≤ mass p n := by
  have h := mass_mono p (Nat.zero_le n)
  simpa [mass] using h

theorem count_tape_bound (a : Actions) (b : Bool) (u : Tape)
    (ev : ∀ᶠ n in atTop, (a n = b ↔ u n = some b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |count a b n - taken u b n| ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  refine ⟨N, by positivity, fun n => ?_⟩
  have hbound (k : ℕ) : |count a b k - taken u b k| ≤ (min k N : ℕ) := by
    induction k with
    | zero => simp [count, visits_zero, taken]
    | succ k ih =>
      rw [count_succ, taken_succ]
      by_cases h : N ≤ k
      · have heq : (if a k = b then (1 : ℝ) else 0) = if u k = some b then 1 else 0 := by
          simp only [hN k h]
        rw [heq, add_sub_add_right_eq_sub, min_eq_right h, min_eq_right (by omega : N ≤ k+1)] at *
        exact ih
      · have hk : k ≤ N := by omega
        have hk' : k+1 ≤ N := by omega
        rw [min_eq_left hk] at ih
        rw [min_eq_left hk', Nat.cast_add, Nat.cast_one]
        have hstep : |(if a k = b then (1 : ℝ) else 0) -
            (if u k = some b then 1 else 0)| ≤ 1 := by
          split <;> split <;> norm_num
        calc
          _ = |(count a b k - taken u b k) +
              ((if a k = b then (1 : ℝ) else 0) - (if u k = some b then 1 else 0))| := by ring_nf
          _ ≤ |count a b k - taken u b k| +
              |(if a k = b then (1 : ℝ) else 0) - (if u k = some b then 1 else 0)| := abs_add_le _ _
          _ ≤ _ := add_le_add ih hstep
  exact (hbound n).trans (by exact_mod_cast min_le_right n N)

theorem count_mass_limit (p : ℝ) (a : Actions) (b : Bool) (u : Tape)
    (hr : rateFacts p) (hu : goodTape p u)
    (ev : ∀ᶠ n in atTop, (a n = b ↔ u n = some b)) :
    Tendsto (fun n => count a b n / mass p n) atTop (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := count_tape_bound a b u ev
  have hm : ∀ᶠ n in atTop, 0 < mass p n := by
    filter_upwards [tendsto_atTop.mp hr.1 1] with n hn
    linarith
  have hdiff : Tendsto (fun n => (count a b n - taken u b n) / mass p n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hr.1.const_div_atTop (-C)) (hr.1.const_div_atTop C) ?_ ?_
    · filter_upwards [hm] with n hn
      apply (div_le_div_iff_of_pos_right hn).2
      exact (abs_le.mp (hC n)).1
    · filter_upwards [hm] with n hn
      apply (div_le_div_iff_of_pos_right hn).2
      exact (abs_le.mp (hC n)).2
  have h := hdiff.add (hu b)
  simp only [zero_add] at h
  apply h.congr'
  exact Filter.Eventually.of_forall (fun n => by
    change (count a b n - taken u b n) / mass p n + taken u b n / mass p n = _
    rw [← add_div, sub_add_cancel])

theorem mass_eventually_pos (p : ℝ) (hr : rateFacts p) :
    ∀ᶠ n in atTop, 0 < mass p n := by
  filter_upwards [tendsto_atTop.mp hr.1 1] with n hn
  linarith

theorem count_sum_error_limit (p : ℝ) (r : ℕ → ℝ) (hr : rateFacts p)
    (hlimit : Tendsto (fun n => r n / mass p n) atTop (𝓝 1)) :
    Tendsto (fun n => (∑ j ∈ range n, (r (j+1) - mass p (j+1))) /
      ((n : ℝ) * mass p n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlimit (ε/2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (mass_eventually_pos p hr)
  let N := max N₀ N₁
  let C : ℝ := ∑ j ∈ range N, |r j - mass p j|
  have hC : 0 ≤ C := by unfold C; positivity
  have hcount (k : ℕ) : |r k - mass p k| ≤ C + (ε/2) * mass p k := by
    by_cases hk : N ≤ k
    · have hk₀ : N₀ ≤ k := (le_max_left _ _).trans hk
      have hk₁ : N₁ ≤ k := (le_max_right _ _).trans hk
      have hpos := hN₁ k hk₁
      have he := hN₀ k hk₀
      rw [Real.dist_eq, ← div_self (ne_of_gt hpos), ← sub_div, abs_div,
        abs_of_pos hpos] at he
      have he' := (div_lt_iff₀ hpos).mp he
      linarith
    · have hk' : k ∈ range N := mem_range.mpr (by omega)
      have hsum : |r k - mass p k| ≤ C := by
        unfold C
        exact single_le_sum (fun i _ => abs_nonneg (r i - mass p i)) hk'
      have product_nonneg : 0 ≤ (ε/2) * mass p k :=
        mul_nonneg (by linarith) (mass_nonnegative p k)
      linarith
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hr.1.const_div_atTop C) (ε/2) (by linarith)
  refine ⟨max 1 (max N₁ M), fun n hn => ?_⟩
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmpos : 0 < mass p n := hN₁ n (by omega)
  have hsmall := hM n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC hmpos.le)] at hsmall
  have hsum : |∑ j ∈ range n, (r (j+1) - mass p (j+1))| ≤
      (n : ℝ) * (C + (ε/2) * mass p n) := by
    calc
      _ ≤ ∑ j ∈ range n, |r (j+1) - mass p (j+1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range n, (C + (ε/2) * mass p n) := by
        apply sum_le_sum
        intro j hj
        apply (hcount (j+1)).trans
        have hmono := mass_mono p (by have := mem_range.mp hj; omega : j+1 ≤ n)
        have hm := mul_le_mul_of_nonneg_left hmono (by linarith : 0 ≤ ε/2)
        linarith
      _ = _ := by simp [nsmul_eq_mul, mul_add]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (mul_pos hnpos hmpos)]
  calc
    _ ≤ ((n : ℝ) * (C + (ε/2) * mass p n)) / ((n : ℝ) * mass p n) :=
      (div_le_div_iff_of_pos_right (mul_pos hnpos hmpos)).mpr hsum
    _ = C / mass p n + ε/2 := by field_simp [ne_of_gt hnpos, ne_of_gt hmpos]
    _ < ε := by linarith

theorem count_sum_limit (p : ℝ) (r : ℕ → ℝ) (hr : rateFacts p)
    (hlimit : Tendsto (fun n => r n / mass p n) atTop (𝓝 1)) :
    Tendsto (fun n => (∑ j ∈ range n, r (j+1)) / ((n : ℝ) * mass p n))
      atTop (𝓝 (1 / (2 - p))) := by
  have h := (count_sum_error_limit p r hr hlimit).add hr.2.2
  simp only [zero_add] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  change (∑ j ∈ range n, (r (j+1) - mass p (j+1))) / ((n : ℝ) * mass p n) +
    (∑ j ∈ range n, mass p (j+1)) / ((n : ℝ) * mass p n) = _
  rw [sum_sub_distrib, ← add_div, sub_add_cancel]

theorem frequent_omission (a : Actions) (b : Bool) (n : ℕ) :
    0 ≤ (∑ j ∈ range n, count a (!b) (j+1)) - frequentSum a b n ∧
    (∑ j ∈ range n, count a (!b) (j+1)) - frequentSum a b n ≤ count a (!b) n ^ 2 := by
  have heq : (∑ j ∈ range n, count a (!b) (j+1)) - frequentSum a b n =
      ∑ j ∈ range n, if a j = !b then count a (!b) (j+1) else 0 := by
    unfold frequentSum
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    cases b <;> cases a j <;> simp
  rw [heq]
  constructor
  · apply sum_nonneg
    intro j _
    split
    · exact count_nonneg a _ _
    · exact le_rfl
  · calc
      _ ≤ ∑ j ∈ range n, if a j = !b then count a (!b) n else 0 := by
        apply sum_le_sum
        intro j hj
        split
        · apply count_mono
          have := mem_range.mp hj
          omega
        · rfl
      _ = (∑ j ∈ range n, if a j = !b then (1 : ℝ) else 0) * count a (!b) n := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        split <;> simp
      _ = count a (!b) n ^ 2 := by
        have hcount : (∑ j ∈ range n, if a j = !b then (1 : ℝ) else 0) = count a (!b) n := by
          unfold count visits
          rw [Nat.cast_sum]
          apply sum_congr rfl
          intro j _
          split <;> simp
        rw [hcount, pow_two]

end WeightProof

open WeightProof in
theorem weight_limit (p : ℝ) (a : Actions) (b : Bool) (u : Tape)
    (_hp : profile p) (hr : rateFacts p) (hu : goodTape p u)
    (ev : ∀ᶠ n in atTop, (a n = (!b) ↔ u n = some (!b))) :
    Tendsto (weight a b) atTop (𝓝 (1 / (2 - p))) := by
  have hm := mass_eventually_pos p hr
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    exact_mod_cast (by omega : 0 < n)
  have hrare := count_mass_limit p a (!b) u hr hu ev
  have hrarefraction : Tendsto (fun n => count a (!b) n / n) atTop (𝓝 0) := by
    have h := hrare.mul hr.2.1
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [hm] with n hmpos
    rw [div_mul_div_comm, mul_comm (mass p n) (n : ℝ), mul_div_mul_right _ _ hmpos.ne']
  have hfrequentfraction : Tendsto (fun n => count a b n / n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hrarefraction
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards [hn] with n hnpos
    have hb := count_both a b n
    change 1 - count a (!b) n / (n : ℝ) = count a b n / n
    field_simp [hnpos.ne']
    linarith
  have hratio : Tendsto (fun n => count a b n / n * (count a (!b) n / mass p n))
      atTop (𝓝 1) := by simpa using hfrequentfraction.mul hrare
  have himplied : Tendsto (fun n => (count a (!b) n ^ 2) / ((n : ℝ) * mass p n))
      atTop (𝓝 0) := by
    have h := hrarefraction.mul hrare
    simp only [zero_mul] at h
    apply h.congr'
    exact Eventually.of_forall (fun n => by
      change count a (!b) n / (n : ℝ) * (count a (!b) n / mass p n) =
        count a (!b) n ^ 2 / ((n : ℝ) * mass p n)
      rw [div_mul_div_comm, pow_two])
  have homit : Tendsto (fun n => ((∑ j ∈ range n, count a (!b) (j+1)) -
      frequentSum a b n) / ((n : ℝ) * mass p n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds himplied ?_ ?_
    · filter_upwards [hm, hn] with n hmpos hnpos
      exact div_nonneg (frequent_omission a b n).1 (mul_nonneg hnpos.le hmpos.le)
    · filter_upwards [hm, hn] with n hmpos hnpos
      exact (div_le_div_iff_of_pos_right (mul_pos hnpos hmpos)).mpr (frequent_omission a b n).2
  have hsum := count_sum_limit p (count a (!b)) hr hrare
  have hfreqsum : Tendsto (fun n => frequentSum a b n / ((n : ℝ) * mass p n))
      atTop (𝓝 (1 / (2 - p))) := by
    have h := hsum.sub homit
    simp only [sub_zero] at h
    apply h.congr'
    exact Eventually.of_forall (fun n => by
      change (∑ j ∈ range n, count a (!b) (j+1)) / ((n : ℝ) * mass p n) -
         ((∑ j ∈ range n, count a (!b) (j+1)) - frequentSum a b n) / ((n : ℝ) * mass p n) = _
      rw [← sub_div, sub_sub_cancel])
  have h := hfreqsum.div hratio (one_ne_zero : (1 : ℝ) ≠ 0)
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [hratio.eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)] with n hd
  change (frequentSum a b n / ((n : ℝ) * mass p n)) /
      (count a b n / n * (count a (!b) n / mass p n)) = weight a b n
  rw [← pair_weight_identity]
  have hd' : count a b n / n * (count a (!b) n / mass p n) ≠ 0 := hd
  apply (div_eq_iff hd').mpr
  rw [div_mul_div_comm]
  rw [← mul_div_assoc]
  ring

end
end FrontierRL.VisitClock

-- Limits of the immediate rewards and bounds for the continuation.
namespace FrontierRL.VisitClock
open Filter Finset
open scoped Topology
noncomputable section

def share (p : ℝ) : ℝ := 1 / (2-p)

def level (p r : ℝ) (i : Bool) : ℝ := if i then share p else r

def prefers (c : Cell) (i : Bool) : Prop :=
  ∀ᶠ n in atTop, c.q (!i) n < c.q i n

theorem prefers.weight {p : ℝ} {c : Cell} {u : Tape} {i : Bool}
    (h : prefers c i) (hp : profile p) (hr : rateFacts p) (hg : goodTape p u)
    (hf : follows c u) : Tendsto (weight c.a i) atTop (𝓝 (share p)) := by
  apply weight_limit p c.a i u hp hr hg
  filter_upwards [h] with n hn
  rw [hf n]
  cases hx : u n with
  | some b => simp [pick]
  | none =>
    cases i with
    | false =>
      change c.q true n < c.q false n at hn
      simp [pick, not_le.mpr hn]
    | true =>
      change c.q false n < c.q true n at hn
      simp [pick, hn.le]

structure Trial (γ r p : ℝ) (u : Coins) (w : Play) : Prop where
  params : within γ r
  exponent : profile p
  rates : rateFacts p
  coins : regular p u
  moves : Played γ r u w

namespace Trial
variable {γ r p : ℝ} {u : Coins} {w : Play} (t : Trial γ r p u w)
include t

theorem rootFair : fair w.root.a :=
  follows_fair _ _ _ t.rates t.coins.1 t.moves.atRoot

theorem sideFair (i : Bool) : fair (w.side i).a :=
  follows_fair _ _ _ t.rates (t.coins.2 i) (t.moves.atSide i)

theorem bounds : ∀ n, 0 ≤ w.root.v n ∧ w.root.v n ≤ 2 :=
  root_bounds _ _ _ _ t.params t.moves

-- The root was just updated when the branch takes its action. Its new
-- state value is therefore already available in the branch's target.
theorem continuation {l h : ℝ} (hv : Band w.root.v l h) (i : Bool) :
    Band (fun k => (w.side i).z k - prize r i ((w.side i).a k)) (γ*l) (γ*h) := by
  intro ε he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv ε he)
  refine eventually_atTop.2 ⟨N, fun k hk => ?_⟩
  obtain ⟨n, hn, ha, htime⟩ := side_time w t.rootFair i k
  have hz := t.moves.sideTarget _ _ ha
  rw [htime] at hz
  dsimp only
  rw [hz, add_sub_cancel_left]
  have hroot := hN (n+1) (by omega)
  have hδ := mul_le_mul_of_nonneg_right (show γ ≤ 1 by linarith [t.params.2.1]) he.le
  constructor
  · linarith [mul_le_mul_of_nonneg_left hroot.1 t.params.1.le]
  · linarith [mul_le_mul_of_nonneg_left hroot.2 t.params.1.le]

theorem sideQ {l h : ℝ} (hv : Band w.root.v l h) (i b : Bool) :
    Band ((w.side i).q b) (prize r i b + γ*l) (prize r i b + γ*h) := by
  apply band_avg _ _ ((fair_steps _ (t.sideFair i)).2 b)
  intro ε he
  filter_upwards [t.continuation hv i ε he] with n hn hp
  have ha : (w.side i).a n = b := by
    by_contra h
    simp [masked, h] at hp
  rw [ha] at hn
  constructor <;> linarith [hn.1, hn.2]

theorem prefersHigh : prefers (w.side true) true := by
  have hv : Band w.root.v 0 2 := by
    intro ε he
    exact Eventually.of_forall fun n => by
      constructor <;> linarith [(t.bounds n).1, (t.bounds n).2]
  apply (t.sideQ hv true false).gap (t.sideQ hv true true)
  simp only [prize, if_true, Bool.false_eq_true, if_false]
  linarith [t.params.2.1]

theorem immediate (i : Bool) :
    Tendsto (vEntry (w.side i).a (fun n => prize r i ((w.side i).a n)))
      atTop (𝓝 (level p r i)) := by
  cases i with
  | false =>
    exact avg_constant _ (fair_steps _ (t.sideFair false)).1 r
  | true =>
    exact t.prefersHigh.weight t.exponent t.rates (t.coins.2 true) (t.moves.atSide true)

theorem sideV {l h : ℝ} (hv : Band w.root.v l h) (i : Bool) :
    Band (w.side i).v (level p r i + γ*l) (level p r i + γ*h) := by
  unfold Cell.v vEntry
  rw [avg_split _ _ (fun n => prize r i ((w.side i).a n))]
  exact (band_of_limit (t.immediate i)).add
    ((t.continuation hv i).avg (fair_steps _ (t.sideFair i)).1)

end Trial

end
end FrontierRL.VisitClock

-- Separation of the two action values and contraction to a single root value.
namespace FrontierRL.VisitClock
open Filter Finset
open scoped Topology
noncomputable section

def base (γ p r : ℝ) (i : Bool) : ℝ := γ * level p r i

def mix (p r : ℝ) : ℝ :=
  share p * max (share p) r + (1-share p) * min (share p) r

def home (γ p r : ℝ) : ℝ := γ * mix p r / (1-γ^2)

private theorem interval_strict {k a b : ℝ} (hk : k < 1/2) (hab : a < b) :
    a + k * (b/(1-k)) < b + k * (a/(1-k)) := by
  have h : 0 < 1-k := by linarith
  have hp := mul_pos (show 0 < 1-2*k by linarith) (sub_pos.mpr hab)
  field_simp
  linarith

private theorem affine_coin (a : Actions) (i : Bool) (f : Bool → ℝ) (n : ℕ) :
    vEntry a (fun j => f (a j)) n =
      (f i - f (!i)) * weight a i n + vEntry a (fun _ => f (!i)) n := by
  unfold weight vEntry
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    simp only [avg, ih]
    by_cases h : a n = i
    · simp only [h, if_true]; ring
    · have h' : a n = (!i) := by cases i <;> cases ha : a n <;> simp_all
      rw [if_neg h, h']
      ring

namespace Trial
variable {γ r p : ℝ} {u : Coins} {w : Play} (t : Trial γ r p u w)
include t

-- Intersect two eventual statements *before* selecting the branch. This
-- works even when the next selection is a function of the current tables.
theorem residual {l h : ℝ} (hv : Band w.root.v l h) :
    Band (fun n => w.root.z n - base γ p r (w.root.a n)) (γ^2*l) (γ^2*h) := by
  intro ε he
  have hy (i : Bool) : ∀ᶠ n in atTop,
      level p r i + γ*l - ε ≤ (w.side i).v (w.root.n i n) ∧
      (w.side i).v (w.root.n i n) ≤ level p r i + γ*h + ε :=
    (t.rootFair i).eventually (t.sideV hv i ε he)
  filter_upwards [hy false, hy true] with n h0 h1
  have hy' : ∀ i : Bool,
      level p r i + γ*l - ε ≤ (w.side i).v (w.root.n i n) ∧
      (w.side i).v (w.root.n i n) ≤ level p r i + γ*h + ε := by
    intro i
    cases i <;> assumption
  have q := hy' (w.root.a n)
  have hδ := mul_le_mul_of_nonneg_right (show γ ≤ 1 by linarith [t.params.2.1]) he.le
  rw [t.moves.rootTarget]
  unfold base
  constructor
  · linarith [mul_le_mul_of_nonneg_left q.1 t.params.1.le]
  · linarith [mul_le_mul_of_nonneg_left q.2 t.params.1.le]

theorem rootQ {l h : ℝ} (hv : Band w.root.v l h) (i : Bool) :
    Band (w.root.q i) (base γ p r i + γ^2*l) (base γ p r i + γ^2*h) := by
  apply band_avg _ _ ((fair_steps _ t.rootFair).2 i)
  intro ε he
  filter_upwards [t.residual hv ε he] with n hn hp
  have ha : w.root.a n = i := by
    by_contra h
    simp [masked, h] at hp
  rw [ha] at hn
  constructor <;> linarith [hn.1, hn.2]

theorem small : γ^2 < 1/2 := by nlinarith [t.params.1, t.params.2.1]

theorem rootHull (i : Bool) (hi : level p r (!i) < level p r i) :
    Band w.root.v (base γ p r (!i) / (1-γ^2)) (base γ p r i / (1-γ^2)) := by
  refine band_contract _ t.bounds _ _ _ (sq_nonneg γ) (by linarith [t.small]) ?_
  intro l h hv
  apply band_avg _ _ (fair_steps _ t.rootFair).1
  intro ε he
  filter_upwards [t.residual hv ε he] with n hn _
  have hab : base γ p r (!i) < base γ p r i := mul_lt_mul_of_pos_left hi t.params.1
  have ch : w.root.a n = i ∨ w.root.a n = (!i) := by
    cases i <;> cases w.root.a n <;> simp
  rcases ch with ha | ha <;> rw [ha] at hn <;>
    constructor <;> linarith [hn.1, hn.2]

-- The strict order is proved without assuming the root policy has a limit.
theorem rootPrefers (i : Bool) (hi : level p r (!i) < level p r i) :
    prefers w.root i := by
  have hv := t.rootHull i hi
  apply (t.rootQ hv (!i)).gap (t.rootQ hv i)
  exact interval_strict t.small (mul_lt_mul_of_pos_left hi t.params.1)

theorem base_limit :
    Tendsto (vEntry w.root.a (fun n => base γ p r (w.root.a n))) atTop
      (𝓝 (γ * mix p r)) := by
  have aux (i : Bool) (hi : level p r (!i) < level p r i) :
      Tendsto (vEntry w.root.a (fun n => base γ p r (w.root.a n))) atTop
        (𝓝 ((base γ p r i - base γ p r (!i)) * share p + base γ p r (!i))) := by
    have hw := (t.rootPrefers i hi).weight t.exponent t.rates t.coins.1 t.moves.atRoot
    have hc := avg_constant _ (fair_steps _ t.rootFair).1 (base γ p r (!i))
    refine ((hw.const_mul (base γ p r i - base γ p r (!i))).add hc).congr' ?_
    exact Eventually.of_forall fun n => (affine_coin w.root.a i (base γ p r) n).symm
  rcases lt_trichotomy (share p) r with h | h | h
  · convert aux false h using 2
    simp [base, level, mix, max_eq_right h.le, min_eq_left h.le]
    ring
  · have hm : mix p r = r := by simp [mix, h]; ring
    have hb (i : Bool) : base γ p r i = γ*r := by cases i <;> simp [base, level, h]
    simp only [hm, hb]
    exact avg_constant _ (fair_steps _ t.rootFair).1 _
  · convert aux true h using 2
    simp [base, level, mix, max_eq_left h.le, min_eq_right h.le]
    ring

theorem rootV : Tendsto w.root.v atTop (𝓝 (home γ p r)) := by
  apply Band.limit
  refine band_contract _ t.bounds _ _ _ (sq_nonneg γ) (by linarith [t.small]) ?_
  intro l h hv
  unfold Cell.v vEntry
  rw [avg_split _ _ (fun n => base γ p r (w.root.a n))]
  exact (band_of_limit t.base_limit).add
    ((t.residual hv).avg (fair_steps _ t.rootFair).1)

end Trial

end
end FrontierRL.VisitClock

-- Optimal returns over arbitrary sequences of actions.
namespace FrontierRL.VisitClock

noncomputable section

def returnValue (γ r : ℝ) (i b : Actions) : ℝ :=
  ∑' n : ℕ, (γ^2)^n * γ * prize r (i n) (b n)

def firstBest (γ r : ℝ) (j : Bool) : ℝ :=
  γ * ((if j then 1 else r) + γ * (γ/(1-γ^2)))

namespace OptimumProof

theorem discountSquare_lt_one {γ r : ℝ} (hc : within γ r) : γ ^ 2 < 1 := by
  have hγ := hc.1
  have hhalf := hc.2.1
  nlinarith

theorem prize_bounds {γ r : ℝ} (hc : within γ r) (i b : Bool) :
    0 ≤ prize r i b ∧ prize r i b ≤ 1 := by
  have hr := hc.2.2.1
  have hr1 := hc.2.2.2
  cases i <;> cases b
  · exact ⟨by change 0 ≤ r; linarith, by change r ≤ 1; linarith⟩
  · exact ⟨by change 0 ≤ r; linarith, by change r ≤ 1; linarith⟩
  · norm_num [prize]
  · norm_num [prize]

theorem first_prize_le (r : ℝ) (j b : Bool) : prize r j b ≤ if j then 1 else r := by
  cases j <;> cases b <;> simp [prize]

theorem discounted_summable {γ r : ℝ} (hc : within γ r) :
    Summable (fun n : ℕ => (γ^2)^n * γ) :=
  (summable_geometric_of_lt_one (sq_nonneg γ) (discountSquare_lt_one hc)).mul_right γ

theorem return_summable {γ r : ℝ} (hc : within γ r) (i b : Actions) :
    Summable (fun n : ℕ => (γ^2)^n * γ * prize r (i n) (b n)) := by
  have hγ := hc.1
  apply Summable.of_nonneg_of_le _ _ (discounted_summable hc)
  · intro n
    exact mul_nonneg (by positivity) (prize_bounds hc _ _).1
  · intro n
    exact mul_le_of_le_one_right (by positivity) (prize_bounds hc _ _).2

theorem discounted_tail {γ r : ℝ} (hc : within γ r) :
    (∑' n : ℕ, (γ^2)^(n+1) * γ) = γ * (γ * (γ/(1-γ^2))) := by
  calc
    _ = ∑' n : ℕ, (γ^2)^n * (γ^2 * γ) := by
      apply tsum_congr
      intro n
      rw [pow_succ, mul_assoc]
    _ = (∑' n : ℕ, (γ^2)^n) * (γ^2 * γ) := tsum_mul_right
    _ = _ := by
      rw [tsum_geometric_of_lt_one (sq_nonneg γ) (discountSquare_lt_one hc)]
      rw [div_eq_mul_inv]
      ring

theorem tail_le {γ r : ℝ} (hc : within γ r) (i b : Actions) :
    (∑' n : ℕ, (γ^2)^(n+1) * γ * prize r (i (n+1)) (b (n+1))) ≤
      ∑' n : ℕ, (γ^2)^(n+1) * γ := by
  have hγ := hc.1
  apply Summable.tsum_le_tsum
  · intro n
    exact mul_le_of_le_one_right (by positivity) (prize_bounds hc _ _).2
  · exact (summable_nat_add_iff (f := fun n : ℕ =>
      (γ^2)^n * γ * prize r (i n) (b n)) 1).2 (return_summable hc i b)
  · exact (summable_nat_add_iff (f := fun n : ℕ => (γ^2)^n * γ) 1).2 (discounted_summable hc)

end OptimumProof

open OptimumProof

theorem first_optimum (γ r : ℝ) (hc : within γ r) (j : Bool) :
    (∀ i b : Actions, i 0 = j → returnValue γ r i b ≤ firstBest γ r j) ∧
    (∃ i b : Actions, i 0 = j ∧ returnValue γ r i b = firstBest γ r j) := by
  constructor
  · intro i b hi
    unfold returnValue
    rw [(return_summable hc i b).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, hi]
    calc
      _ ≤ γ * (if j then 1 else r) + ∑' n : ℕ, (γ^2)^(n+1) * γ :=
        add_le_add (mul_le_mul_of_nonneg_left (first_prize_le r j (b 0)) hc.1.le)
          (tail_le hc i b)
      _ = firstBest γ r j := by
        rw [discounted_tail hc]
        unfold firstBest
        ring
  · let i : Actions := fun n => if n = 0 then j else true
    let b : Actions := fun _ => true
    refine ⟨i, b, by simp [i], ?_⟩
    unfold returnValue
    rw [(return_summable hc i b).tsum_eq_zero_add]
    have eqTail : (∑' n : ℕ, (γ^2)^(n+1) * γ * prize r (i (n+1)) (b (n+1))) =
        ∑' n : ℕ, (γ^2)^(n+1) * γ := by
      apply tsum_congr
      intro n
      simp [i, b, prize]
    rw [eqTail, discounted_tail hc]
    cases j <;> simp [i, b, prize, firstBest] <;> ring

theorem first_gap (γ r : ℝ) (hc : within γ r) :
    firstBest γ r true = γ/(1-γ^2) ∧
      firstBest γ r true - firstBest γ r false = γ*(1-r) ∧ 0 < γ*(1-r) := by
  have hne : 1 - γ ^ 2 ≠ 0 := by
    have hsq := discountSquare_lt_one hc
    linarith
  constructor
  · simp [firstBest]
    field_simp
    ring
  constructor
  · simp [firstBest]
    ring
  · exact mul_pos hc.1 (sub_pos.mpr hc.2.2.2)

end
end FrontierRL.VisitClock


-- One-step conditional action probabilities under a fresh draw.
namespace FrontierRL.VisitClock
open Filter Finset
open scoped Topology
noncomputable section

-- Mass of one exploration coin, with the residual assigned to greedy choice.
def coinMass (p : ℝ) (n : ℕ) (coin : Option Bool) : ℝ :=
  match coin with
  | some _ => chance p n
  | none => 1 - 2 * chance p n

-- Strict score loss counts as a miss; tied actions are both greedy.
def miss (p : ℝ) (n : ℕ) (yes no : ℝ) : ℝ :=
  ∑ coin : Option Bool,
    if (if pick coin yes no then yes < no else no < yes) then coinMass p n coin else 0

namespace PolicyProof

private theorem chance_nonnegative (p : ℝ) (n : ℕ) : 0 ≤ chance p n := by
  unfold chance
  positivity

private theorem two_chance_le_one (p : ℝ) (hp : profile p) (n : ℕ) :
    2 * chance p n ≤ 1 := by
  have h := Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)) (neg_nonpos.mpr hp.1.le)
  unfold chance
  linarith

private theorem coins : (univ : Finset (Option Bool)) = {none, some false, some true} := by
  decide

private theorem loss_eq (p : ℝ) (n : ℕ) (yes no : ℝ) :
    miss p n yes no = if yes = no then 0 else chance p n := by
  rcases lt_trichotomy yes no with h | h | h
  · simp [miss, coins, coinMass, pick, h, h.ne, not_le.mpr h,
      not_lt_of_ge h.le]
  · subst no
    simp [miss, coins, pick]
  · simp [miss, coins, coinMass, pick, h, h.ne.symm, h.le, not_lt_of_ge h.le]

private theorem chance_tends_zero (p : ℝ) (hp : profile p) :
    Tendsto (chance p) atTop (𝓝 0) := by
  have hb : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_neg_atTop hp.1).comp hb
  simpa [chance, Function.comp_def] using h.div_const (2 : ℝ)

end PolicyProof

theorem coinMass_probability (p : ℝ) (hp : profile p) (n : ℕ) :
    (∀ coin, 0 ≤ coinMass p n coin) ∧ (∑ coin, coinMass p n coin) = 1 := by
  constructor
  · intro coin
    cases coin with
    | none => exact sub_nonneg.mpr (PolicyProof.two_chance_le_one p hp n)
    | some _ => exact PolicyProof.chance_nonnegative p n
  · simp [PolicyProof.coins, coinMass]
    ring

theorem miss_bound (p : ℝ) (hp : profile p) (n : ℕ) (yes no : ℝ) :
    0 ≤ miss p n yes no ∧ miss p n yes no ≤ 2 * chance p n := by
  have h := (coinMass_probability p hp n).1 (some true)
  change 0 ≤ chance p n at h
  rw [PolicyProof.loss_eq]
  split <;> exact ⟨by linarith, by linarith⟩

theorem glie_limit (p : ℝ) (hp : profile p) (c : Cell) :
    Tendsto (fun n => miss p n (c.q true n) (c.q false n)) atTop (𝓝 0) := by
  have h := (PolicyProof.chance_tends_zero p hp).const_mul (2 : ℝ)
  refine squeeze_zero (fun n => (miss_bound p hp n _ _).1)
    (fun n => (miss_bound p hp n _ _).2) ?_
  simpa only [mul_zero] using h

end
end FrontierRL.VisitClock

-- Convergence of both tables and the policy threshold.
namespace FrontierRL.VisitClock
open Filter Finset
open scoped Topology
noncomputable section

def critical (r : ℝ) : ℝ := 2 - 1/r

def trainedGap (γ p r : ℝ) : ℝ := γ * (share p - r)

def stateOK (p : ℝ) (c : Cell) : Prop :=
  fair c.a ∧ stepSums (gain c.a) ∧ (∀ b, stepSums (masked c.a b)) ∧
    Tendsto (fun n => miss p n (c.q true n) (c.q false n)) atTop (𝓝 0)

-- Both Q estimates on each branch have the same continuation term.
-- The branch V, in contrast, need not weight the two rewards greedily.
structure Forecast (γ r p : ℝ) (w : Play) : Prop where
  rootSteps : stateOK p w.root
  sideSteps : ∀ i, stateOK p (w.side i)
  high : prefers (w.side true) true
  rootValue : Tendsto w.root.v atTop (𝓝 (home γ p r))
  sideValue : ∀ i, Tendsto (w.side i).v atTop (𝓝 (level p r i + γ*home γ p r))
  rootAction : ∀ i, Tendsto (w.root.q i) atTop (𝓝 (base γ p r i + γ^2*home γ p r))
  sideAction : ∀ i b, Tendsto ((w.side i).q b) atTop (𝓝 (prize r i b + γ*home γ p r))
  difference : Tendsto (fun n => w.root.q true n - w.root.q false n)
    atTop (𝓝 (trainedGap γ p r))
  below : p < critical r → prefers w.root false
  above : critical r < p → prefers w.root true

theorem threshold_comparison (γ r p : ℝ) (hc : within γ r) (hp : profile p) :
    (p < critical r ↔ share p < r) ∧ (critical r < p ↔ r < share p) ∧
    (p = critical r ↔ share p = r) := by
  have hr : 0 < r := by linarith [hc.2.2.1]
  have hq : 0 < 2-p := by linarith [hp.2]
  unfold critical share
  rw [div_lt_iff₀ hq, lt_div_iff₀ hq, div_eq_iff hq.ne']
  have h : 1/r * r = 1 := div_mul_cancel₀ _ hr.ne'
  constructor
  · rw [← mul_lt_mul_iff_left₀ hr]
    constructor <;> intro <;> linarith
  constructor
  · rw [← mul_lt_mul_iff_left₀ hr]
    constructor <;> intro <;> linarith
  · rw [← mul_left_inj' hr.ne']
    constructor <;> intro <;> linarith

theorem value_bias (γ r p : ℝ) (hc : within γ r) (_hp : profile p) (h : p < 1) :
    home γ p r < firstBest γ r true := by
  have hg : 0 < 1-γ^2 := sub_pos.mpr (OptimumProof.discountSquare_lt_one hc)
  have hdiv : 0 < 2-p := by linarith
  have ha : share p < 1 := (div_lt_iff₀ hdiv).mpr (by linarith)
  have ha' : 0 < share p := by unfold share; positivity
  have hm : mix p r < 1 := by
    have he : max (share p) r < 1 := max_lt ha hc.2.2.2
    have hf : min (share p) r < 1 := lt_of_le_of_lt (min_le_left _ _) ha
    unfold mix
    linarith [mul_lt_mul_of_pos_left he ha', mul_lt_mul_of_pos_left hf (sub_pos.mpr ha)]
  rw [(first_gap γ r hc).1]
  exact (div_lt_div_iff_of_pos_right hg).mpr (by
    simpa using mul_lt_mul_of_pos_left hm hc.1)

theorem endpoint_optimal (γ r : ℝ) (hc : within γ r) :
    home γ 1 r = firstBest γ r true ∧
    (∀ i, level 1 r i = if i then 1 else r) ∧
    (∀ i, base γ 1 r i + γ^2*home γ 1 r = firstBest γ r i) := by
  have ha : share 1 = 1 := by norm_num [share]
  have hm : mix 1 r = 1 := by simp [mix, ha, max_eq_left hc.2.2.2.le]
  refine ⟨by rw [home, hm, mul_one, (first_gap γ r hc).1], ?_, ?_⟩
  · intro i; simp [level, ha]
  · intro i
    simp only [base, level, ha, firstBest, home, hm]
    ring

theorem Trial.forecast {γ r p : ℝ} {u : Coins} {w : Play}
    (t : Trial γ r p u w) : Forecast γ r p w := by
  have hx (c : Cell) (hf : fair c.a) : stateOK p c :=
    ⟨hf, (fair_steps _ hf).1, (fair_steps _ hf).2, glie_limit p t.exponent c⟩
  have hv := band_of_limit t.rootV
  have hq (i : Bool) := (t.rootQ hv i).limit
  have ht := threshold_comparison γ r p t.params t.exponent
  refine ⟨hx _ t.rootFair, fun i => hx _ (t.sideFair i), t.prefersHigh, t.rootV,
    fun i => (t.sideV hv i).limit, hq, fun i b => (t.sideQ hv i b).limit, ?_,
    fun h => t.rootPrefers false (ht.1.mp h), fun h => t.rootPrefers true (ht.2.1.mp h)⟩
  convert (hq true).sub (hq false) using 2
  simp [base, trainedGap, level]
  ring

end
end FrontierRL.VisitClock


-- The two power-sum limits, including the logarithmic endpoint.
namespace FrontierRL.VisitClock

open Filter Finset
open scoped Topology

noncomputable section

-- Telescoping a strict increment bound controls the ratio against a divergent denominator.
private theorem increment_ratio_upper {a b : ℕ → ℝ} {c d : ℝ}
    (hb : Tendsto b atTop atTop)
    (hinc : ∀ n, b n < b (n + 1))
    (h : ∀ᶠ n in atTop, (a (n + 1) - a n) / (b (n + 1) - b n) < c)
    (hcd : c < d) :
    ∀ᶠ n in atTop, a n / b n < d := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hbound : ∀ n ≥ N, a n ≤ c * b n + (a N - c * b N) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih =>
      have hstep := (div_lt_iff₀ (sub_pos.mpr (hinc n))).mp (hN n hn)
      linarith
  have htail : Tendsto (fun n => (a N - c * b N) / b n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hb
  filter_upwards [eventually_ge_atTop N, hb.eventually_gt_atTop 0,
    htail.eventually_lt_const (sub_pos.mpr hcd)] with n hn hpos ht
  have ht' := (div_lt_iff₀ hpos).mp ht
  apply (div_lt_iff₀ hpos).2
  linarith [hbound n hn]

private theorem increment_ratio_limit {a b : ℕ → ℝ} {c : ℝ}
    (hb : Tendsto b atTop atTop)
    (hinc : ∀ n, b n < b (n + 1))
    (h : Tendsto (fun n => (a (n + 1) - a n) / (b (n + 1) - b n))
      atTop (𝓝 c)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 c) := by
  rw [tendsto_order]
  constructor
  · intro d hd
    have hn : Tendsto (fun n => ((-a (n + 1)) - (-a n)) /
        (b (n + 1) - b n)) atTop (𝓝 (-c)) := by
      convert h.neg using 1
      ext n
      rw [← neg_div]
      congr 1
      ring_nf
    have hleft := increment_ratio_upper (a := fun n => -a n) (b := b)
      (c := -(d + c) / 2) (d := -d) hb hinc
      (hn.eventually_lt_const (show -c < -(d + c) / 2 by linarith))
      (show -(d + c) / 2 < -d by linarith)
    filter_upwards [hleft] with n hn
    change (-a n) / b n < -d at hn
    rw [neg_div] at hn
    linarith
  · intro d hd
    exact increment_ratio_upper (a := a) (b := b)
      (c := (c + d) / 2) (d := d) hb hinc
      (h.eventually_lt_const (show c < (c + d) / 2 by linarith))
      (show (c + d) / 2 < d by linarith)

private theorem step_mass (p : ℝ) (n : ℕ) :
    mass p (n + 1) = mass p n + chance p n := by
  exact sum_range_succ _ _

private theorem chance_positive (p : ℝ) (n : ℕ) : 0 < chance p n := by
  unfold chance
  positivity

private theorem mass_nonnegative (p : ℝ) (n : ℕ) : 0 ≤ mass p n :=
  sum_nonneg fun j _ => (chance_positive p j).le

private theorem base_tends_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

-- The logarithmic lower bound also covers the endpoint p = 1.
private theorem mass_dominates_log (p : ℝ) (hp : p ≤ 1) (n : ℕ) :
    Real.log ((n : ℝ) + 1) / 2 ≤ mass p n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have hbase : 0 < (n : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos
      (show 0 < ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) by positivity)
    rw [Real.log_div (by positivity) hbase.ne'] at hlog
    have hdiv : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) - 1 =
        ((n : ℝ) + 1)⁻¹ := by
      field_simp
      ring_nf
    rw [hdiv] at hlog
    have hpow : ((n : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1) ^ (-p) := by
      rw [← Real.rpow_neg_one]
      have hcast : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [step_mass]
    push_cast
    unfold chance
    linarith

private theorem mass_tends_atTop (p : ℝ) (hp : p ≤ 1) :
    Tendsto (mass p) atTop atTop := by
  have h := (Real.tendsto_log_atTop.comp base_tends_atTop).const_mul_atTop
    (show 0 < (1 / 2 : ℝ) by norm_num)
  refine tendsto_atTop_mono (fun n => ?_) h
  change (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) ≤ mass p n
  linarith [mass_dominates_log p hp n]

private theorem chance_tends_zero (p : ℝ) (hp : 0 < p) :
    Tendsto (chance p) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop hp).comp base_tends_atTop
  simpa [chance, Function.comp_def] using h.div_const (2 : ℝ)

private def rateLead (p : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1 - p) / 2

private theorem lead_eq_chance (p : ℝ) (n : ℕ) :
    rateLead p n = ((n : ℝ) + 1) * chance p n := by
  unfold rateLead chance
  rw [sub_eq_add_neg, Real.rpow_add (by positivity) 1 (-p), Real.rpow_one]
  ring_nf

private theorem lead_increment (p : ℝ) (n : ℕ) :
    (rateLead p (n + 1) - rateLead p n) / chance p n =
      ((n : ℝ) + 1) * ((1 + ((n : ℝ) + 1)⁻¹) ^ (1 - p) - 1) := by
  have hx : 0 < (n : ℝ) + 1 := by positivity
  have hs : (n : ℝ) + 1 + 1 = ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)⁻¹) := by
    field_simp
  have hpw : ((n : ℝ) + 1) ^ (1 - p) =
      ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-p) := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
  unfold rateLead chance
  push_cast
  rw [hs, Real.mul_rpow hx.le (by positivity), hpw]
  have hne : ((n : ℝ) + 1) ^ (-p) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  field_simp

-- The slope at one determines the limit of successive differences.
private theorem lead_increment_limit (p : ℝ) :
    Tendsto (fun n => (rateLead p (n + 1) - rateLead p n) / chance p n)
      atTop (𝓝 (1 - p)) := by
  have hderiv : HasDerivAt (fun x : ℝ => x ^ (1 - p)) (1 - p) 1 := by
    simpa only [Real.one_rpow, mul_one] using
      (Real.hasDerivAt_rpow_const (x := 1) (p := 1 - p) (Or.inl one_ne_zero))
  have hrecip : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨base_tends_atTop.inv_tendsto_atTop, ?_⟩
    filter_upwards with n
    exact inv_ne_zero (by positivity)
  have h := hderiv.tendsto_slope_zero.comp hrecip
  refine h.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, Real.one_rpow, inv_inv, smul_eq_mul]
  exact (lead_increment p n).symm

theorem rate_law (p : ℝ) (h : profile p) : rateFacts p := by
  have hpos : 0 < p := h.1
  have hmass := mass_tends_atTop p h.2
  have hinc : ∀ n, mass p n < mass p (n + 1) := by
    intro n
    rw [step_mass]
    linarith [chance_positive p n]
  have hchance := chance_tends_zero p hpos
  have hsub : Tendsto (fun n : ℕ => mass p n / (n : ℝ)) atTop (𝓝 0) := by
    apply increment_ratio_limit (b := fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop
    · exact fun n => Nat.cast_lt.mpr (Nat.lt_succ_self n)
    · refine hchance.congr' ?_
      filter_upwards with n
      rw [step_mass, Nat.cast_add, Nat.cast_one]
      ring_nf
  have hlead : Tendsto (fun n => rateLead p n / mass p n) atTop (𝓝 (1 - p)) := by
    apply increment_ratio_limit hmass hinc
    refine (lead_increment_limit p).congr' ?_
    filter_upwards with n
    rw [step_mass, add_sub_cancel_left]
  have hsmall : Tendsto (fun n => chance p n / mass p n) atTop (𝓝 0) :=
    hchance.div_atTop hmass
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) * chance p n / mass p (n + 1))
      atTop (𝓝 (1 - p)) := by
    have ht := (hlead.sub hsmall).div (tendsto_const_nhds.add hsmall)
      (show (1 + 0 : ℝ) ≠ 0 by norm_num)
    have ht' : Tendsto (fun n => (rateLead p n / mass p n - chance p n / mass p n) /
        (1 + chance p n / mass p n)) atTop (𝓝 (1 - p)) := by
      simpa only [sub_zero, add_zero, div_one, Pi.sub_apply, Pi.div_apply, Pi.add_apply] using ht
    refine ht'.congr' ?_
    filter_upwards [hmass.eventually_gt_atTop 0] with n hn
    rw [lead_eq_chance, step_mass]
    have hs : 0 < mass p n + chance p n := add_pos hn (chance_positive p n)
    field_simp [hn.ne', hs.ne']
    ring_nf
  let a : ℕ → ℝ := fun n => ∑ j ∈ range n, mass p (j+1)
  let b : ℕ → ℝ := fun n => (n : ℝ) * mass p n
  have hbinc : ∀ n : ℕ, b (n + 1) - b n = mass p (n + 1) + (n : ℝ) * chance p n := by
    intro n
    dsimp [b]
    push_cast
    rw [step_mass]
    ring_nf
  have hbpos : ∀ n, 0 < mass p (n + 1) := by
    intro n
    rw [step_mass]
    exact add_pos_of_nonneg_of_pos (mass_nonnegative p n) (chance_positive p n)
  have hbinc' : ∀ n, b n < b (n + 1) := by
    intro n
    apply sub_pos.mp
    rw [hbinc]
    exact add_pos_of_pos_of_nonneg (hbpos n) (mul_nonneg (Nat.cast_nonneg _) (chance_positive p n).le)
  have hb : Tendsto b atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [hmass.eventually_ge_atTop x, eventually_ge_atTop 1] with n hn hn'
    exact hn.trans (by
      dsimp [b]
      have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn'
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hnreal (mass_nonnegative p n))
  refine ⟨hmass, hsub, ?_⟩
  change Tendsto (fun n => a n / b n) atTop (𝓝 (1 / (2 - p)))
  apply increment_ratio_limit hb hbinc'
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add hratio)
    (show (1 + (1 - p) : ℝ) ≠ 0 by linarith [h.2])
  have ht' : Tendsto (fun n : ℕ => 1 / (1 + (n : ℝ) * chance p n / mass p (n + 1)))
      atTop (𝓝 (1 / (2 - p))) := by
    convert ht using 1
    · ring_nf
  refine ht'.congr' ?_
  filter_upwards with n
  rw [hbinc]
  dsimp [a]
  rw [sum_range_succ, add_sub_cancel_left]
  have hn := hbpos n
  have hs : 0 < mass p (n + 1) + (n : ℝ) * chance p n :=
    add_pos_of_pos_of_nonneg hn (mul_nonneg (Nat.cast_nonneg _) (chance_positive p n).le)
  field_simp

end
end FrontierRL.VisitClock


-- Almost sure frequency control from second moments and interpolation.
namespace FrontierRL.VisitClock
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section

structure TapeLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ) (u : Ω → Tape) : Prop where
  measurable : ∀ (n : ℕ) (b : Bool), MeasurableSet {ω | u ω n = some b}
  single : ∀ n b, μ.real {ω | u ω n = some b} = chance p n
  pair : ∀ (i j : ℕ) (b : Bool), i ≠ j →
    μ.real ({ω | u ω i = some b} ∩ {ω | u ω j = some b}) = chance p i * chance p j

private theorem chance_pos (p : ℝ) (n : ℕ) : 0 < chance p n := by
  unfold chance
  positivity

private theorem chance_le_one (p : ℝ) (hp : profile p) (n : ℕ) : chance p n ≤ 1 := by
  unfold chance
  have h : ((n : ℝ) + 1) ^ (-p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by have := hp.1; linarith)
  linarith

private theorem mass_mono (p : ℝ) : Monotone (mass p) := by
  intro i j hij
  unfold mass
  exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono hij)
    (fun k _ _ => (chance_pos p k).le)

private theorem taken_mono (u : Tape) (b : Bool) : Monotone (taken u b) := by
  intro i j hij
  unfold taken
  exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun k _ _ => by positivity)

private theorem mass_nonneg (p : ℝ) (n : ℕ) : 0 ≤ mass p n := by
  unfold mass
  exact sum_nonneg (fun k _ => (chance_pos p k).le)

private def indicator {Ω : Type} (u : Ω → Tape) (b : Bool) (i : ℕ) : Ω → ℝ :=
  Set.indicator {ω | u ω i = some b} 1

private def centered {Ω : Type} (u : Ω → Tape) (p : ℝ) (b : Bool) (i : ℕ) :
    Ω → ℝ :=
  fun ω => indicator u b i ω - chance p i

private theorem center_sum {Ω : Type} (u : Ω → Tape) (p : ℝ) (b : Bool) (n : ℕ) (ω : Ω) :
    (∑ i ∈ range n, centered u p b i ω) = taken (u ω) b n - mass p n := by
  simp [centered, Finset.sum_sub_distrib, taken, mass, indicator, Set.indicator, Set.mem_setOf_eq]

private theorem indicator_product {Ω : Type} (u : Ω → Tape) (b : Bool) (i j : ℕ) (ω : Ω) :
    indicator u b i ω * indicator u b j ω =
      Set.indicator ({x | u x i = some b} ∩ {x | u x j = some b}) (1 : Ω → ℝ) ω := by
  by_cases hi : u ω i = some b <;> by_cases hj : u ω j = some b <;>
    simp [indicator, Set.indicator, hi, hj]

private theorem moment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (u : Ω → Tape) (law : TapeLaw μ p u)
    (b : Bool) (i j : ℕ) :
    Integrable (fun ω => centered u p b i ω * centered u p b j ω) μ ∧
    (∫ ω, centered u p b i ω * centered u p b j ω ∂μ) =
      if i = j then chance p i - chance p i ^ 2 else 0 := by
  let I := indicator u b i
  let J := indicator u b j
  let E : Set Ω := {ω | u ω i = some b} ∩ {ω | u ω j = some b}
  let K : Ω → ℝ := E.indicator 1
  have hI : Integrable I μ := (integrable_const 1).indicator (law.measurable i b)
  have hJ : Integrable J μ := (integrable_const 1).indicator (law.measurable j b)
  have hK : Integrable K μ :=
    (integrable_const 1).indicator ((law.measurable i b).inter (law.measurable j b))
  have hIc : Integrable (fun ω => I ω * chance p j) μ := hI.mul_const _
  have hJc : Integrable (fun ω => J ω * chance p i) μ := hJ.mul_const _
  have hC : Integrable (fun _ : Ω => chance p i * chance p j) μ := integrable_const _
  have hEq : (fun ω => centered u p b i ω * centered u p b j ω) =
      fun ω => K ω - I ω * chance p j - J ω * chance p i + chance p i * chance p j := by
    funext ω
    change (I ω - chance p i) * (J ω - chance p j) = _
    have hprod : I ω * J ω = K ω := indicator_product u b i j ω
    rw [← hprod]
    ring
  rw [hEq]
  refine ⟨((hK.sub hIc).sub hJc).add hC, ?_⟩
  have hs1 : Integrable (fun ω => K ω - I ω * chance p j) μ := hK.sub hIc
  have hs2 : Integrable (fun ω => K ω - I ω * chance p j - J ω * chance p i) μ :=
    hs1.sub hJc
  rw [integral_add hs2 hC, integral_sub hs1 hJc,
    integral_sub hK hIc, integral_mul_const, integral_mul_const, integral_const]
  have hi : (∫ ω, I ω ∂μ) = chance p i := by
    change (∫ ω, Set.indicator {x | u x i = some b} 1 ω ∂μ) = _
    rw [integral_indicator_one (law.measurable i b), law.single]
  have hj : (∫ ω, J ω ∂μ) = chance p j := by
    change (∫ ω, Set.indicator {x | u x j = some b} 1 ω ∂μ) = _
    rw [integral_indicator_one (law.measurable j b), law.single]
  rw [hi, hj]
  change (∫ ω, K ω ∂μ) - chance p i * chance p j - chance p j * chance p i +
      μ.real Set.univ • (chance p i * chance p j) = _
  have hKint : (∫ ω, K ω ∂μ) = μ.real E :=
    integral_indicator_one ((law.measurable i b).inter (law.measurable j b))
  rw [hKint]
  simp only [measureReal_univ_eq_one, one_smul]
  by_cases hij : i = j
  · subst j
    simp [E, law.single]
    ring
  · rw [if_neg hij]
    change μ.real ({ω | u ω i = some b} ∩ {ω | u ω j = some b}) - _ - _ + _ = _
    rw [law.pair i j b hij]
    ring

private theorem variance_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (u : Ω → Tape) (law : TapeLaw μ p u)
    (b : Bool) (n : ℕ) :
    Integrable (fun ω => (taken (u ω) b n - mass p n)^2) μ ∧
    (∫ ω, (taken (u ω) b n - mass p n)^2 ∂μ) ≤ mass p n := by
  have hEq : (fun ω => (taken (u ω) b n - mass p n)^2) =
      fun ω => ∑ i ∈ range n, ∑ j ∈ range n,
        centered u p b i ω * centered u p b j ω := by
    funext ω
    rw [← center_sum, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hInt : ∀ i : ℕ, Integrable (fun ω => ∑ j ∈ range n,
      centered u p b i ω * centered u p b j ω) μ := by
    intro i
    exact integrable_finset_sum _ (fun j _ => (moment μ p u law b i j).1)
  rw [hEq]
  refine ⟨integrable_finset_sum _ (fun i _ => hInt i), ?_⟩
  rw [integral_finset_sum _ (fun i _ => hInt i)]
  simp_rw [integral_finset_sum _ (fun j _ => (moment μ p u law b _ j).1),
    (moment μ p u law b _ _).2]
  unfold mass
  apply sum_le_sum
  intro i hi
  rw [Finset.sum_ite_eq, if_pos hi]
  nlinarith [sq_nonneg (chance p i)]

private theorem deviation_measurable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ) (u : Ω → Tape) (law : TapeLaw μ p u) (b : Bool) (n : ℕ) :
    Measurable (fun ω => taken (u ω) b n - mass p n) := by
  have h : Measurable (fun ω => ∑ i ∈ range n, indicator u b i ω) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.indicator (law.measurable i b))
  have hEq : (fun ω => ∑ i ∈ range n, indicator u b i ω) = fun ω => taken (u ω) b n := by
    funext ω
    simp [indicator, taken, Set.indicator]
  rw [hEq] at h
  exact h.sub measurable_const

private def bad {Ω : Type} (p : ℝ) (u : Ω → Tape) (b : Bool) (n : ℕ) (ε : ℝ) : Set Ω :=
  {ω | ε * mass p n ≤ |taken (u ω) b n - mass p n|}

private theorem chebyshev {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (u : Ω → Tape) (law : TapeLaw μ p u)
    (b : Bool) (n : ℕ) (ε : ℝ) (hε : 0 < ε) (hm : 0 < mass p n) :
    μ.real (bad p u b n ε) ≤ 1 / (ε^2 * mass p n) := by
  let δ := ε * mass p n
  have hδ : 0 < δ := mul_pos hε hm
  have hB : MeasurableSet (bad p u b n ε) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (deviation_measurable μ p u law b n))
  have hBInt : Integrable ((bad p u b n ε).indicator (fun _ : Ω => δ^2)) μ :=
    (integrable_const _).indicator hB
  have hVar := variance_bound μ p u law b n
  have hpoint : ∀ ω : Ω, (bad p u b n ε).indicator (fun _ : Ω => δ^2) ω ≤
      (taken (u ω) b n - mass p n)^2 := by
    intro ω
    by_cases h : ω ∈ bad p u b n ε
    · rw [Set.indicator_of_mem h, ← sq_abs (taken (u ω) b n - mass p n)]
      gcongr
      exact h
    · rw [Set.indicator_of_notMem h]
      positivity
  have hb := (integral_mono hBInt hVar.1 hpoint).trans hVar.2
  rw [integral_indicator_const (δ^2) hB, smul_eq_mul] at hb
  calc
    μ.real (bad p u b n ε) ≤ mass p n / δ^2 := (le_div_iff₀ (sq_pos_of_pos hδ)).2 hb
    _ = 1 / (ε^2 * mass p n) := by
      dsimp [δ]
      field_simp [ne_of_gt hm, ne_of_gt hε]

private theorem threshold_exists (p : ℝ) (hr : rateFacts p) (j : ℕ) :
    ∃ n : ℕ, ((j : ℝ) + 1)^2 ≤ mass p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hr.1 (((j : ℝ) + 1)^2))
  exact ⟨N, hN N le_rfl⟩

private def crossing (p : ℝ) (hr : rateFacts p) (j : ℕ) : ℕ :=
  Nat.find (threshold_exists p hr j)

private theorem crossing_lower (p : ℝ) (hr : rateFacts p) (j : ℕ) :
    ((j : ℝ) + 1)^2 ≤ mass p (crossing p hr j) :=
  Nat.find_spec (threshold_exists p hr j)

private theorem crossing_upper (p : ℝ) (hp : profile p) (hr : rateFacts p) (j : ℕ) :
    mass p (crossing p hr j) ≤ ((j : ℝ) + 1)^2 + 1 := by
  cases h : crossing p hr j with
  | zero => simp [mass]; positivity
  | succ n =>
    have hn : n < crossing p hr j := by rw [h]; exact Nat.lt_succ_self _
    have hlt : mass p n < ((j : ℝ) + 1)^2 :=
      lt_of_not_ge (Nat.find_min (threshold_exists p hr j) hn)
    have hadd : mass p (n + 1) = mass p n + chance p n := by
      simp [mass, sum_range_succ]
    rw [hadd]
    linarith [chance_le_one p hp n]

private theorem tsum_inverse_square_finite (C : ℝ) (hC : 0 ≤ C) :
    (∑' j : ℕ, ENNReal.ofReal (C / ((j : ℝ) + 1)^2)) ≠ ∞ := by
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2*C))
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  let f (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hf : ∀ i : ℕ, 0 ≤ f i - f (i+1) := by
    intro i
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one]
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hle : ∀ i : ℕ, C / ((i : ℝ) + 1)^2 ≤ 2*C * (f i - f (i+1)) := by
    intro i
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one]
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h1 : 0 < (i : ℝ) + 1 := by positivity
    have h2 : 0 < (i : ℝ) + 1 + 1 := by positivity
    field_simp
    nlinarith [mul_nonneg hC hi]
  calc
    ∑ i ∈ range n, ENNReal.ofReal (C / ((i : ℝ) + 1)^2) ≤
        ∑ i ∈ range n, ENNReal.ofReal (2*C * (f i - f (i+1))) :=
      sum_le_sum (fun i _ => ENNReal.ofReal_le_ofReal (hle i))
    _ = ENNReal.ofReal (∑ i ∈ range n, 2*C * (f i - f (i+1))) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by positivity) (hf i))]
    _ ≤ ENNReal.ofReal (2*C) := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Finset.mul_sum, Finset.sum_range_sub']
      have hn : 0 ≤ f n := by dsimp [f]; positivity
      have hzero : f 0 = 1 := by norm_num [f]
      rw [hzero]
      nlinarith [mul_nonneg hC hn]

private theorem eventually_good_crossings {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (u : Ω → Tape) (law : TapeLaw μ p u)
    (hr : rateFacts p) (b : Bool) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop,
      |taken (u ω) b (crossing p hr j) - mass p (crossing p hr j)| <
        ε * mass p (crossing p hr j) := by
  let B (j : ℕ) := bad p u b (crossing p hr j) ε
  have hbound : ∀ j, μ (B j) ≤ ENNReal.ofReal ((1/ε^2) / (((j : ℝ) + 1)^2)) := by
    intro j
    have hj := crossing_lower p hr j
    have hsq : 0 < ((j : ℝ) + 1)^2 := by positivity
    have hm : 0 < mass p (crossing p hr j) := hsq.trans_le hj
    rw [← ofReal_measureReal (measure_ne_top μ (B j))]
    apply ENNReal.ofReal_le_ofReal
    calc
      μ.real (B j) ≤ 1 / (ε^2 * mass p (crossing p hr j)) :=
        chebyshev μ p u law b _ ε hε hm
      _ ≤ 1 / (ε^2 * (((j : ℝ) + 1)^2)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hj (by positivity))
      _ = (1/ε^2) / (((j : ℝ) + 1)^2) := by rw [div_div]
  have hsum : (∑' j, μ (B j)) ≠ ∞ :=
    ne_top_of_le_ne_top (tsum_inverse_square_finite (1/ε^2) (by positivity))
      (ENNReal.tsum_le_tsum hbound)
  have h := ae_eventually_notMem hsum
  filter_upwards [h] with ω hω
  filter_upwards [hω] with j hj
  exact lt_of_not_ge hj

private theorem bracket_crossings (p : ℝ) (hr : rateFacts p) (n J : ℕ)
    (hN : ((J : ℝ) + 1)^2 ≤ mass p n) :
    ∃ j ≥ J, crossing p hr j ≤ n ∧ n < crossing p hr (j+1) := by
  have hex : ∃ k : ℕ, mass p n < ((k : ℝ) + 1)^2 := by
    obtain ⟨k, hk⟩ := exists_nat_gt (mass p n)
    exact ⟨k, by nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]⟩
  let k := Nat.find hex
  have hk : mass p n < ((k : ℝ) + 1)^2 := Nat.find_spec hex
  have hkJ : J < k := by
    by_contra! h
    have hc : (k : ℝ) ≤ J := by exact_mod_cast h
    have hl : ((k : ℝ) + 1)^2 ≤ ((J : ℝ) + 1)^2 := by gcongr
    exact (not_lt_of_ge (hl.trans hN)) hk
  have hkpos : k ≠ 0 := by omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
  have hjJ : J ≤ j := by omega
  have hjk : j < k := by omega
  have hl : ((j : ℝ) + 1)^2 ≤ mass p n :=
    le_of_not_gt (Nat.find_min hex hjk)
  have hu : mass p n < (((j+1 : ℕ) : ℝ) + 1)^2 := by
    rw [hj] at hk
    simpa only [Nat.succ_eq_add_one] using hk
  refine ⟨j, hjJ, Nat.find_min' (threshold_exists p hr j) hl, ?_⟩
  by_contra! h
  have he := (crossing_lower p hr (j+1)).trans ((mass_mono p) h)
  exact (not_lt_of_ge he) hu

private theorem extend_crossings (p : ℝ) (hp : profile p) (hr : rateFacts p)
    (u : Tape) (b : Bool)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |taken u b (crossing p hr j) - mass p (crossing p hr j)| <
        ε * mass p (crossing p hr j)) :
    Tendsto (fun n => taken u b n / mass p n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min (ε/8) (1/4 : ℝ)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hdε : δ ≤ ε/8 := min_le_left _ _
  have hd1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 (h δ hd)
  obtain ⟨J₁, hJ₁⟩ := exists_nat_gt (4/δ)
  let J := max J₀ J₁
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hr.1 (((J : ℝ) + 1)^2))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨j, hjJ, hjl, hju⟩ := bracket_crossings p hr n J (hN n hn)
  have hj0 : J₀ ≤ j := (le_max_left _ _).trans hjJ
  have hj1 : J₁ ≤ j := (le_max_right _ _).trans hjJ
  have h1 : 4/δ < (j : ℝ) + 1 := by
    have hjcast : (J₁ : ℝ) ≤ j := by exact_mod_cast hj1
    linarith
  have h4 : 4 ≤ δ * ((j : ℝ) + 1) := by
    have hh := (div_lt_iff₀ hd).1 h1
    linarith
  have hgapSq : 4 * ((j : ℝ) + 1) ≤ δ * ((j : ℝ) + 1)^2 := by
    have hh := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (j : ℝ) + 1)
    nlinarith
  let l := crossing p hr j
  let r := crossing p hr (j+1)
  let L := mass p l
  let U := mass p r
  let M := mass p n
  let A := taken u b l
  let B := taken u b r
  let T := taken u b n
  have hLM : L ≤ M := (mass_mono p) hjl
  have hMU : M ≤ U := (mass_mono p) hju.le
  have hAT : A ≤ T := (taken_mono u b) hjl
  have hTB : T ≤ B := (taken_mono u b) hju.le
  have hL := crossing_lower p hr j
  change ((j : ℝ) + 1)^2 ≤ L at hL
  have hU := crossing_upper p hp hr (j+1)
  change U ≤ (((j+1 : ℕ) : ℝ) + 1)^2 + 1 at hU
  rw [Nat.cast_add, Nat.cast_one] at hU
  have hMp : 0 < M := (by positivity : 0 < ((j : ℝ) + 1)^2).trans_le (hL.trans hLM)
  have hgap : U - L ≤ δ * M := by
    have hstep : U-L ≤ 4*((j : ℝ)+1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact (hstep.trans hgapSq).trans (mul_le_mul_of_nonneg_left (hL.trans hLM) hd.le)
  have hUL : U ≤ 2*M := by
    have hh := mul_le_mul_of_nonneg_right hd1 hMp.le
    linarith
  have hdU : δ * U ≤ 2*δ*M := by
    have hh := mul_le_mul_of_nonneg_left hUL hd.le
    nlinarith
  have hdL : δ * L ≤ δ * M := mul_le_mul_of_nonneg_left hLM hd.le
  have ha : - (δ*L) < A-L ∧ A-L < δ*L := abs_lt.1 (hJ₀ j hj0)
  have hb : - (δ*U) < B-U ∧ B-U < δ*U :=
    abs_lt.1 (hJ₀ (j+1) (hj0.trans (Nat.le_succ j)))
  have herrL : -(2*δ*M) < T-M := by linarith [ha.1]
  have herrU : T-M < 3*δ*M := by linarith [hb.2]
  have herr : 3*δ*M < ε*M := by
    have hh : 3*δ < ε := by linarith
    nlinarith [mul_lt_mul_of_pos_right hh hMp]
  change dist (T/M) 1 < ε
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hlt : (1-ε)*M < T := by linarith
    have hdiv := (lt_div_iff₀ hMp).2 hlt
    linarith
  · have hlt : T < (1+ε)*M := by linarith
    have hdiv := (div_lt_iff₀ hMp).2 hlt
    linarith

theorem goodTape_ae {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (u : Ω → Tape) (hp : profile p)
    (hr : rateFacts p) (law : TapeLaw μ p u) :
    ∀ᵐ ω ∂μ, goodTape p (u ω) := by
  have hcount : ∀ᵐ ω ∂μ, ∀ (b : Bool) (k : ℕ), ∀ᶠ j in atTop,
      |taken (u ω) b (crossing p hr j) - mass p (crossing p hr j)| <
        (1/((k : ℝ)+1)) * mass p (crossing p hr j) := by
    rw [ae_all_iff]
    intro b
    rw [ae_all_iff]
    intro k
    exact eventually_good_crossings μ p u law hr b _ (by positivity)
  filter_upwards [hcount] with ω hω
  intro b
  apply extend_crossings p hp hr (u ω) b
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
  have hkpos : 0 < (k : ℝ)+1 := by positivity
  have hsmall : 1/((k : ℝ)+1) ≤ ε := by
    have h := (div_lt_iff₀ hε).1 hk
    apply (div_le_iff₀ hkpos).2
    nlinarith
  filter_upwards [hω b k] with j hj
  exact hj.trans_le (mul_le_mul_of_nonneg_right hsmall (mass_nonneg p _))

end
end FrontierRL.VisitClock

-- Construction of a trajectory from chronological prefixes.
namespace FrontierRL.VisitClock

open Filter Finset
open scoped Topology
noncomputable section

-- A finite prefix of a cell fixes the actions and targets of all completed visits.
def Cell.playAgrees (c d : Cell) (n : ℕ) : Prop :=
  ∀ j, j < n → c.a j = d.a j ∧ c.z j = d.z j

def Cell.playWrite (c : Cell) (n : ℕ) (b : Bool) (target : ℝ) : Cell :=
  ⟨Function.update c.a n b, Function.update c.z n target⟩

namespace Realization

theorem cellAgrees_refl (c : Cell) (n : ℕ) : c.playAgrees c n :=
  fun _ _ => ⟨rfl, rfl⟩

theorem cellAgrees_mono {c d : Cell} {m n : ℕ}
    (h : c.playAgrees d n) (bound : m ≤ n) : c.playAgrees d m :=
  fun j hj => h j (lt_of_lt_of_le hj bound)

theorem cellAgrees_trans {c d e : Cell} {n : ℕ}
    (h : c.playAgrees d n) (g : d.playAgrees e n) : c.playAgrees e n := by
  intro j hj
  exact ⟨(h j hj).1.trans (g j hj).1, (h j hj).2.trans (g j hj).2⟩

theorem cellAgrees_count {c d : Cell} {n : ℕ} (h : c.playAgrees d n) (b : Bool) :
    c.n b n = d.n b n := by
  unfold Cell.n visits
  apply sum_congr rfl
  intro j hj
  rw [(h j (mem_range.mp hj)).1]

theorem cellAgrees_gain {c d : Cell} {n : ℕ} (h : c.playAgrees d (n+1)) :
    gain c.a n = gain d.a n := by
  unfold gain
  rw [(h n (Nat.lt_succ_self n)).1]
  have count := cellAgrees_count (cellAgrees_mono h (Nat.le_succ n)) (d.a n)
  exact congrArg (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) count

theorem cellAgrees_value {c d : Cell} {n : ℕ} (h : c.playAgrees d n) :
    c.v n = d.v n ∧ ∀ b, c.q b n = d.q b n := by
  induction n with
  | zero => simp [Cell.v, Cell.q, vEntry, qEntry, avg]
  | succ n ih =>
    have prior := ih (cellAgrees_mono h (Nat.le_succ n))
    have eg := cellAgrees_gain h
    obtain ⟨ea, ez⟩ := h n (Nat.lt_succ_self n)
    constructor
    · change (1 - gain c.a n) * c.v n + gain c.a n * c.z n =
        (1 - gain d.a n) * d.v n + gain d.a n * d.z n
      rw [eg, prior.1, ez]
    · intro b
      have em : masked c.a b n = masked d.a b n := by
        simp only [masked, ea, eg]
      change (1 - masked c.a b n) * c.q b n + masked c.a b n * c.z n =
        (1 - masked d.a b n) * d.q b n + masked d.a b n * d.z n
      rw [em, prior.2 b, ez]

theorem cellWrite_agrees (c : Cell) (n : ℕ) (b : Bool) (target : ℝ) :
    c.playAgrees (c.playWrite n b target) n := by
  intro j hj
  have hne : j ≠ n := ne_of_lt hj
  simp [Cell.playWrite, Function.update_of_ne hne]

def emptyCell : Cell := ⟨fun _ => false, fun _ => 0⟩

def extendPlay (γ r : ℝ) (u : Coins) (w : Play) (n : ℕ) : Play :=
  let i := pick (u.root n) (w.root.q true n) (w.root.q false n)
  let k := w.root.n i n
  let branch := w.side i
  let root := w.root.playWrite n i (γ * branch.v k)
  let b := pick (u.side i k) (branch.q true k) (branch.q false k)
  let nextBranch := branch.playWrite k b (prize r i b + γ * root.v (n+1))
  ⟨root, Function.update w.side i nextBranch⟩

def prefixPlay (γ r : ℝ) (u : Coins) : ℕ → Play
  | 0 => ⟨emptyCell, fun _ => emptyCell⟩
  | n+1 => extendPlay γ r u (prefixPlay γ r u n) n

theorem prefixRoot_step (γ r : ℝ) (u : Coins) (n : ℕ) :
    (prefixPlay γ r u n).root.playAgrees (prefixPlay γ r u (n+1)).root n := by
  simp only [prefixPlay, extendPlay]
  exact cellWrite_agrees _ _ _ _

theorem prefixSide_step (γ r : ℝ) (u : Coins) (n : ℕ) (i : Bool) :
    ((prefixPlay γ r u n).side i).playAgrees ((prefixPlay γ r u (n+1)).side i)
      ((prefixPlay γ r u n).root.n i n) := by
  simp only [prefixPlay, extendPlay]
  by_cases h : i = pick (u.root n) ((prefixPlay γ r u n).root.q true n)
      ((prefixPlay γ r u n).root.q false n)
  · rw [h, Function.update_self]
    exact cellWrite_agrees _ _ _ _
  · rw [Function.update_of_ne h]
    exact cellAgrees_refl _ _

theorem prefixRoot_stable (γ r : ℝ) (u : Coins) {n m : ℕ} (h : n ≤ m) :
    (prefixPlay γ r u n).root.playAgrees (prefixPlay γ r u m).root n := by
  induction h with
  | refl => exact cellAgrees_refl _ _
  | @step m hm ih =>
    exact cellAgrees_trans ih (cellAgrees_mono (prefixRoot_step γ r u m) hm)

def realizedRoot (γ r : ℝ) (u : Coins) : Cell :=
  ⟨fun n => (prefixPlay γ r u (n+1)).root.a n,
    fun n => (prefixPlay γ r u (n+1)).root.z n⟩

theorem prefixRoot_agrees (γ r : ℝ) (u : Coins) (n : ℕ) :
    (prefixPlay γ r u n).root.playAgrees (realizedRoot γ r u) n := by
  intro j hj
  obtain ⟨ea, ez⟩ := prefixRoot_stable γ r u (Nat.succ_le_of_lt hj) j
    (Nat.lt_succ_self j)
  exact ⟨ea.symm, ez.symm⟩

theorem realizedRoot_action (γ r : ℝ) (u : Coins) (n : ℕ) :
    (realizedRoot γ r u).a n =
      pick (u.root n) ((prefixPlay γ r u n).root.q true n)
        ((prefixPlay γ r u n).root.q false n) := by
  simp [realizedRoot, prefixPlay, extendPlay, Cell.playWrite]

theorem realizedRoot_follows (γ r : ℝ) (u : Coins) :
    follows (realizedRoot γ r u) u.root := by
  intro n
  have eq := (cellAgrees_value (prefixRoot_agrees γ r u n)).2
  rw [realizedRoot_action, eq true, eq false]

theorem visits_monotone (a : Actions) (b : Bool) : Monotone (visits a b) := by
  intro n m h
  induction h with
  | refl => rfl
  | @step m hm ih =>
    rw [visits_succ]
    omega

theorem forced_count_le (c : Cell) (u : Tape) (h : follows c u) (b : Bool) (n : ℕ) :
    taken u b n ≤ (c.n b n : ℝ) := by
  unfold taken Cell.n visits
  push_cast
  apply sum_le_sum
  intro j _
  by_cases hu : u j = some b
  · have ha := h j
    rw [hu] at ha
    change c.a j = b at ha
    simp [hu, ha]
  · simp [hu]
    split <;> norm_num

theorem forced_visits (p : ℝ) (c : Cell) (u : Tape) (hr : rateFacts p)
    (hu : goodTape p u) (hf : follows c u) (b : Bool) (k : ℕ) :
    ∃ n, k < c.n b n := by
  have hm := (tendsto_atTop.1 hr.1) (2 * (k : ℝ) + 2)
  have hratio : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / 2 < taken u b n / mass p n :=
    (hu b).eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨n, hmass, hrat⟩ := (hm.and hratio).exists
  have pos : 0 < mass p n := by linarith
  have htake := (lt_div_iff₀ pos).mp hrat
  have hc := forced_count_le c u hf b n
  refine ⟨n, ?_⟩
  exact_mod_cast (show (k : ℝ) < (c.n b n : ℝ) by linarith)

theorem prefixSide_stable (γ r : ℝ) (u : Coins) {n m : ℕ} (h : n ≤ m) (i : Bool) :
    ((prefixPlay γ r u n).side i).playAgrees ((prefixPlay γ r u m).side i)
      ((realizedRoot γ r u).n i n) := by
  induction h with
  | refl => exact cellAgrees_refl _ _
  | @step m hm ih =>
    have step := prefixSide_step γ r u m i
    rw [cellAgrees_count (prefixRoot_agrees γ r u m) i] at step
    exact cellAgrees_trans ih
      (cellAgrees_mono step (visits_monotone (realizedRoot γ r u).a i hm))

-- Every side-clock entry is read only after the root has visited that branch.
def realizedSide (γ r : ℝ) (u : Coins)
    (coverage : ∀ i k, ∃ n, k < (realizedRoot γ r u).n i n) (i : Bool) : Cell :=
  ⟨fun k => ((prefixPlay γ r u (Classical.choose (coverage i k))).side i).a k,
    fun k => ((prefixPlay γ r u (Classical.choose (coverage i k))).side i).z k⟩

theorem prefixSide_agrees (γ r : ℝ) (u : Coins)
    (coverage : ∀ i k, ∃ n, k < (realizedRoot γ r u).n i n) (n : ℕ) (i : Bool) :
    ((prefixPlay γ r u n).side i).playAgrees (realizedSide γ r u coverage i)
      ((realizedRoot γ r u).n i n) := by
  intro k hk
  let m := Classical.choose (coverage i k)
  have hm : k < (realizedRoot γ r u).n i m := Classical.choose_spec (coverage i k)
  change ((prefixPlay γ r u n).side i).a k = ((prefixPlay γ r u m).side i).a k ∧
    ((prefixPlay γ r u n).side i).z k = ((prefixPlay γ r u m).side i).z k
  rcases le_total n m with h | h
  · exact prefixSide_stable γ r u h i k hk
  · obtain ⟨ea, ez⟩ := prefixSide_stable γ r u h i k hm
    exact ⟨ea.symm, ez.symm⟩

theorem occurs_at_count (a : Actions) (i : Bool) (k : ℕ)
    (h : ∃ n, k < visits a i n) :
    ∃ n, a n = i ∧ visits a i n = k := by
  obtain ⟨n, hn⟩ := h
  induction n with
  | zero => simp [visits_zero] at hn
  | succ n ih =>
    by_cases hb : k < visits a i n
    · exact ih hb
    · rw [visits_succ] at hn
      by_cases ha : a n = i
      · simp [ha] at hn
        exact ⟨n, ha, by omega⟩
      · simp [ha] at hn
        omega

theorem realizedRoot_target (γ r : ℝ) (u : Coins)
    (coverage : ∀ i k, ∃ n, k < (realizedRoot γ r u).n i n) (n : ℕ) :
    (realizedRoot γ r u).z n =
      γ * (realizedSide γ r u coverage ((realizedRoot γ r u).a n)).v
        ((realizedRoot γ r u).n ((realizedRoot γ r u).a n) n) := by
  let i := (realizedRoot γ r u).a n
  have data : (realizedRoot γ r u).z n =
      γ * ((prefixPlay γ r u n).side i).v ((prefixPlay γ r u n).root.n i n) := by
    simp [i, realizedRoot, prefixPlay, extendPlay, Cell.playWrite]
  rw [data, cellAgrees_count (prefixRoot_agrees γ r u n) i,
    (cellAgrees_value (prefixSide_agrees γ r u coverage n i)).1]

theorem prefixSide_action_after (γ r : ℝ) (u : Coins) (n : ℕ) (i : Bool)
    (hi : (realizedRoot γ r u).a n = i) :
    let k := (prefixPlay γ r u n).root.n i n
    ((prefixPlay γ r u (n+1)).side i).a k =
      pick (u.side i k) (((prefixPlay γ r u n).side i).q true k)
        (((prefixPlay γ r u n).side i).q false k) := by
  have hc := (realizedRoot_action γ r u n).symm.trans hi
  simp [prefixPlay, extendPlay, Cell.playWrite, hc]

theorem prefixSide_target_after (γ r : ℝ) (u : Coins) (n : ℕ) (i : Bool)
    (hi : (realizedRoot γ r u).a n = i) :
    let k := (prefixPlay γ r u n).root.n i n
    ((prefixPlay γ r u (n+1)).side i).z k =
      prize r i (((prefixPlay γ r u (n+1)).side i).a k) +
        γ * (prefixPlay γ r u (n+1)).root.v (n+1) := by
  have hc := (realizedRoot_action γ r u n).symm.trans hi
  simp [prefixPlay, extendPlay, Cell.playWrite, hc]

theorem realizedSide_step (γ r : ℝ) (u : Coins)
    (coverage : ∀ i k, ∃ n, k < (realizedRoot γ r u).n i n)
    (n : ℕ) (i : Bool) (hi : (realizedRoot γ r u).a n = i) :
    let k := (realizedRoot γ r u).n i n
    let c := realizedSide γ r u coverage i
    c.a k = pick (u.side i k) (c.q true k) (c.q false k) ∧
      c.z k = prize r i (c.a k) + γ * (realizedRoot γ r u).v (n+1) := by
  let k := (realizedRoot γ r u).n i n
  have hcount : k < (realizedRoot γ r u).n i (n+1) := by
    change visits (realizedRoot γ r u).a i n < visits (realizedRoot γ r u).a i (n+1)
    rw [visits_succ, hi]
    simp
  have ec := cellAgrees_count (prefixRoot_agrees γ r u n) i
  obtain ⟨ea, ez⟩ := prefixSide_agrees γ r u coverage (n+1) i k hcount
  have eq := (cellAgrees_value (prefixSide_agrees γ r u coverage n i)).2
  have ev := (cellAgrees_value (prefixRoot_agrees γ r u (n+1))).1
  have action := prefixSide_action_after γ r u n i hi
  have target := prefixSide_target_after γ r u n i hi
  dsimp only at action target
  rw [ec, ea, eq true, eq false] at action
  rw [ec, ez, ea, ev] at target
  exact ⟨action, target⟩

end Realization

open Realization

theorem play_exists (γ r p : ℝ) (u : Coins) (_hp : profile p) (hr : rateFacts p)
    (hu : regular p u) : ∃ w : Play, Played γ r u w := by
  have coverage : ∀ i k, ∃ n, k < (realizedRoot γ r u).n i n :=
    forced_visits p (realizedRoot γ r u) u.root hr hu.1 (realizedRoot_follows γ r u)
  refine ⟨⟨realizedRoot γ r u, realizedSide γ r u coverage⟩, ?_⟩
  constructor
  · exact realizedRoot_follows γ r u
  · intro i k
    obtain ⟨n, hi, hk⟩ := occurs_at_count (realizedRoot γ r u).a i k (coverage i k)
    have step := (realizedSide_step γ r u coverage n i hi).1
    change (realizedSide γ r u coverage i).a ((realizedRoot γ r u).n i n) =
      pick (u.side i ((realizedRoot γ r u).n i n))
        ((realizedSide γ r u coverage i).q true ((realizedRoot γ r u).n i n))
        ((realizedSide γ r u coverage i).q false ((realizedRoot γ r u).n i n)) at step
    rw [show (realizedRoot γ r u).n i n = k from hk] at step
    exact step
  · exact realizedRoot_target γ r u coverage
  · intro n i hi
    exact (realizedSide_step γ r u coverage n i hi).2

end
end FrontierRL.VisitClock

-- Pathwise conclusions and their almost sure form.
namespace FrontierRL.VisitClock
open Filter Finset
open scoped Topology
noncomputable section

open MeasureTheory

-- Only the indicated within-stream moments are used for the pathwise
-- frequency theorem. Fresh categorical draws are one way to realize them.
structure Draws {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ)
    (u : Ω → Coins) : Prop where
  root : TapeLaw μ p (fun ω => (u ω).root)
  side : ∀ i, TapeLaw μ p (fun ω => (u ω).side i)

def prediction (γ r p : ℝ) (u : Coins) : Prop :=
  (∃ w, Played γ r u w) ∧ ∀ w, Played γ r u w → Forecast γ r p w

theorem regular_prediction (γ r p : ℝ) (u : Coins) (hc : within γ r)
    (hp : profile p) (hu : regular p u) : prediction γ r p u := by
  have hr := rate_law p hp
  exact ⟨play_exists γ r p u hp hr hu, fun _ hw =>
    (Trial.mk hc hp hr hu hw).forecast⟩

theorem prediction_ae {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (γ r p : ℝ) (u : Ω → Coins)
    (hc : within γ r) (hp : profile p) (law : Draws μ p u) :
    ∀ᵐ ω ∂μ, prediction γ r p (u ω) := by
  have hr := rate_law p hp
  have hside : ∀ᵐ ω ∂μ, ∀ i, goodTape p ((u ω).side i) :=
    ae_all_iff.mpr fun i => goodTape_ae μ p _ hp hr (law.side i)
  filter_upwards [goodTape_ae μ p _ hp hr law.root, hside] with ω h0 h1
  exact regular_prediction γ r p _ hc hp ⟨h0,h1⟩

-- A complete specification of a pair of interventions. There is no
-- independence requirement between the two experiments.
def outcomes (p : ℝ) (u : Coins) (i : Bool) (gap : ℝ) : Prop :=
  (∃ w, Played (1/10) (3/4) u w) ∧ ∀ w, Played (1/10) (3/4) u w →
    Forecast (1/10) (3/4) p w ∧ prefers w.root i ∧
    Tendsto (fun n => w.root.q true n - w.root.q false n) atTop (𝓝 gap)

def intervention : Prop :=
  firstBest (1/10) (3/4) true - firstBest (1/10) (3/4) false = 1/40 ∧
  critical (3/4) = 2/3 ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Coins), Draws μ (1/2) u → Draws μ (4/5) v →
    ∀ᵐ ω ∂μ, outcomes (1/2) (u ω) false (-1/120) ∧ outcomes (4/5) (v ω) true (1/120)

theorem checkedIntervention : intervention := by
  refine ⟨by norm_num [firstBest], by norm_num [critical], ?_⟩
  intro Ω _ μ _ u v hu hv
  have hc : within (1/10) (3/4) := by norm_num [within]
  filter_upwards [prediction_ae μ _ _ _ u hc (by norm_num [profile]) hu,
    prediction_ae μ _ _ _ v hc (by norm_num [profile]) hv] with ω ha hb
  refine ⟨⟨ha.1, ?_⟩, ⟨hb.1, ?_⟩⟩
  · intro w hw
    have hf := ha.2 w hw
    refine ⟨hf, hf.below (by norm_num [critical]), ?_⟩
    rw [show -1/120 = trainedGap (1/10) (1/2) (3/4) by norm_num [trainedGap, share]]
    exact hf.difference
  · intro w hw
    have hf := hb.2 w hw
    refine ⟨hf, hf.above (by norm_num [critical]), ?_⟩
    rw [show 1/120 = trainedGap (1/10) (4/5) (3/4) by norm_num [trainedGap, share]]
    exact hf.difference

end
end FrontierRL.VisitClock


-- Realization of the fresh draws by interval subdivision.
namespace FrontierRL.VisitClock
open Filter Finset
open scoped Topology
noncomputable section

open MeasureTheory
open scoped ENNReal

-- Construct the exploration tapes from one uniform real by successively
-- partitioning an interval. A zero probability symbol has an empty interval.
def seedLaw : Measure ℝ := volume.restrict (Set.Ico 0 1)

theorem seed_probability : IsProbabilityMeasure seedLaw := by
  constructor
  simp [seedLaw, Real.volume_Ico]

namespace Decoder

def letter (q x : ℝ) : Option Bool :=
  if x < q then some false else if x < 2*q then some true else none

def start (q : ℝ) (b : Option Bool) : ℝ :=
  match b with
  | some false => 0
  | some true => q
  | none => 2*q

def advance (q x : ℝ) : ℝ :=
  if x < q then x/q else if x < 2*q then (x-q)/q else (x-2*q)/(1-2*q)

theorem advance_measurable (q : ℝ) : Measurable (advance q) := by
  unfold advance
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.div_const _) (Measurable.ite
      (measurableSet_lt measurable_id measurable_const)
      ((measurable_id.sub measurable_const).div_const _)
      ((measurable_id.sub measurable_const).div_const _))

theorem letter_measurable (q : ℝ) (b : Option Bool) :
    MeasurableSet {x | letter q x = b} := by
  have h1 : MeasurableSet {x : ℝ | x < q} :=
    measurableSet_lt measurable_id measurable_const
  have h2 : MeasurableSet {x : ℝ | x < 2*q} :=
    measurableSet_lt measurable_id measurable_const
  have he : {x | letter q x = b} =
      ({x | x < q} ∩ {x : ℝ | some false = b}) ∪
      ({x | x < q}ᶜ ∩ (({x | x < 2*q} ∩ {x : ℝ | some true = b}) ∪
        ({x | x < 2*q}ᶜ ∩ {x : ℝ | none = b}))) := by
    ext x
    by_cases a : x < q <;> by_cases d : x < 2*q <;> simp [letter, a, d]
  have hm (k : Option Bool) : MeasurableSet {x : ℝ | k = b} := by
    by_cases h : k = b <;> simp [h]
  rw [he]
  exact (h1.inter (hm _)).union (h1.compl.inter
    ((h2.inter (hm _)).union (h2.compl.inter (hm _))))

private theorem interval (p : ℝ) (hp : profile p) (n : ℕ) (b : Option Bool) (x : ℝ) :
    (letter (chance p n) x = b ∧ x ∈ Set.Ico (0 : ℝ) 1) ↔
    x ∈ Set.Ico (start (chance p n) b) (start (chance p n) b + coinMass p n b) := by
  have hq : 0 ≤ chance p n := (coinMass_probability p hp n).1 (some true)
  have hu : 0 ≤ 1-2*chance p n := (coinMass_probability p hp n).1 none
  simp only [Set.mem_Ico, letter]
  constructor
  · rintro ⟨hx,ha,hb⟩
    subst b
    split_ifs <;> simp only [start, coinMass] <;> constructor <;> linarith
  · rintro ⟨ha,hb⟩
    split_ifs <;> cases b with
    | none => simp only [start, coinMass] at ha hb; first | exfalso; linarith | exact ⟨rfl, by linarith, by linarith⟩
    | some b =>
      cases b <;> simp only [start, coinMass] at ha hb <;>
        first | exfalso; linarith | exact ⟨rfl, by linarith, by linarith⟩

private theorem affine (p : ℝ) (n : ℕ) (x : ℝ) :
    advance (chance p n) x =
    (x - start (chance p n) (letter (chance p n) x)) / coinMass p n (letter (chance p n) x) := by
  unfold advance letter
  split_ifs <;> simp [start, coinMass]

private theorem scale (a c : ℝ) (hc : 0 ≤ c) (s : Set ℝ) :
    volume.real {x | (x-a)/c ∈ s ∧ x ∈ Set.Ico a (a+c)} =
      c * seedLaw.real s := by
  rcases hc.eq_or_lt with h | h
  · subst c
    simp
  have he : {x | (x-a)/c ∈ s ∧ x ∈ Set.Ico a (a+c)} =
      (fun x => x + -a) ⁻¹' ((c⁻¹ * ·) ⁻¹' (s ∩ Set.Ico 0 1)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico]
    rw [← sub_eq_add_neg, ← div_eq_inv_mul]
    rw [le_div_iff₀ h, div_lt_iff₀ h]
    constructor
    · rintro ⟨hx,ha,hb⟩
      exact ⟨hx, by linarith, by linarith⟩
    · rintro ⟨hx,ha,hb⟩
      exact ⟨hx, by linarith, by linarith⟩
  rw [he]
  unfold Measure.real seedLaw
  rw [measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero h.ne'),
    Measure.restrict_apply' measurableSet_Ico, ENNReal.toReal_mul, inv_inv, abs_of_pos h,
    ENNReal.toReal_ofReal h.le]

theorem split_seed (p : ℝ) (hp : profile p) (n : ℕ) (b : Option Bool) (s : Set ℝ) :
    seedLaw.real ({x | letter (chance p n) x = b} ∩ advance (chance p n) ⁻¹' s) =
      coinMass p n b * seedLaw.real s := by
  let a := start (chance p n) b
  let c := coinMass p n b
  have he : ({x | letter (chance p n) x = b} ∩ advance (chance p n) ⁻¹' s) ∩
      Set.Ico (0 : ℝ) 1 = {x | (x-a)/c ∈ s ∧ x ∈ Set.Ico a (a+c)} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hx,hs⟩,hy⟩
      rw [affine, hx] at hs
      exact ⟨hs, (interval p hp n b x).mp ⟨hx,hy⟩⟩
    · rintro ⟨hs,hy⟩
      obtain ⟨hx,hz⟩ := (interval p hp n b x).mpr hy
      refine ⟨⟨hx,?_⟩,hz⟩
      rw [affine, hx]
      exact hs
  have hh (t : Set ℝ) : seedLaw.real t = volume.real (t ∩ Set.Ico 0 1) := by
    unfold Measure.real seedLaw
    rw [Measure.restrict_apply' measurableSet_Ico]
  rw [hh, he]
  exact scale a c ((coinMass_probability p hp n).1 b) s

end Decoder

end
end FrontierRL.VisitClock

-- Independence of the digits, including a proof for arbitrary finite index sets.
namespace FrontierRL.VisitClock
open Filter Finset
open scoped Topology
noncomputable section

open MeasureTheory

namespace Decoder

-- Reading no symbol still leaves a uniform seed.
theorem advance_law (p : ℝ) (hp : profile p) (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    seedLaw.real (advance (chance p n) ⁻¹' s) = seedLaw.real s := by
  letI := seed_probability
  let F (b : Option Bool) := {x | letter (chance p n) x = b} ∩ advance (chance p n) ⁻¹' s
  have he : advance (chance p n) ⁻¹' s = ⋃ b, F b := by
    ext x
    simp [F]
  have hd : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro x h1 h2
    exact h (h1.1.symm.trans h2.1)
  have hm (i) : MeasurableSet (F i) :=
    (letter_measurable _ _).inter ((advance_measurable _) hs)
  rw [he, measureReal_iUnion_fintype hd hm]
  simp only [F, split_seed p hp, ← sum_mul, (coinMass_probability p hp n).2, one_mul]

-- The physical address 3k labels the root's kth draw. 3k+1 and 3k+2
-- label the two branch draws. They can be revealed in any order.
def digit (p : ℝ) (t : ℕ) (x : ℝ) : ℕ → Option Bool
  | 0 => letter (chance p (t/3)) x
  | j+1 => digit p (t+1) (advance (chance p (t/3)) x) j


def cylinder (p : ℝ) (t : ℕ) (s : Finset ℕ) (v : Tape) : Set ℝ :=
  {x | ∀ i ∈ s, digit p t x i = v i}

theorem digit_measurable (p : ℝ) (t j : ℕ) (b : Option Bool) :
    MeasurableSet {x | digit p t x j = b} := by
  induction j generalizing t with
  | zero => simpa only [digit] using letter_measurable (chance p (t/3)) b
  | succ j ih =>
    have hm := (advance_measurable (chance p (t/3))) (ih (t+1))
    simpa only [digit, Set.preimage_setOf_eq] using hm

theorem cylinder_measurable (p : ℝ) (t : ℕ) (s : Finset ℕ) (v : Tape) :
    MeasurableSet (cylinder p t s v) := by
  have he : cylinder p t s v = ⋂ j ∈ s, {x | digit p t x j = v j} := by
    ext x
    simp [cylinder]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    digit_measurable p t j (v j)

theorem cylinders (p : ℝ) (hp : profile p) (t : ℕ) (s : Finset ℕ) (v : Tape)
    (n : ℕ) (hs : ∀ j ∈ s, j < n) :
    seedLaw.real (cylinder p t s v) = ∏ j ∈ s, coinMass p ((t+j)/3) (v j) := by
  letI := seed_probability
  induction n generalizing s v t with
  | zero =>
    have h : s = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => Nat.not_lt_zero _ (hs _ hj)
    simp [h, cylinder]
  | succ n ih =>
    let u := (range n).filter fun j => j+1 ∈ s
    let f : Tape := fun j => v (j+1)
    have hu (j : ℕ) : j ∈ u ↔ j+1 ∈ s := by
      simp only [u, mem_filter, mem_range]
      exact ⟨And.right, fun hj => ⟨Nat.lt_of_succ_lt_succ (hs _ hj), hj⟩⟩
    have hu' : ∀ j ∈ u, j < n :=
      fun _ hj => Nat.lt_of_succ_lt_succ (hs _ ((hu _).mp hj))
    have hr : s.erase 0 = u.image Nat.succ := by
      ext j
      cases j with
      | zero => simp
      | succ j => simp [hu]
    have htail : seedLaw.real (cylinder p (t+1) u f) =
        ∏ j ∈ s.erase 0, coinMass p ((t+j)/3) (v j) := by
      rw [ih _ _ _ hu', hr, prod_image Nat.succ_injective.injOn]
      apply prod_congr rfl
      intro j _
      rw [show t+1+j = t+j.succ by omega]
    have he (x : ℝ) : x ∈ cylinder p t s v ↔
        (0 ∈ s → letter (chance p (t/3)) x = v 0) ∧
          advance (chance p (t/3)) x ∈ cylinder p (t+1) u f := by
      constructor
      · intro h
        constructor
        · intro h0; simpa only [digit] using h _ h0
        · intro j hj; simpa only [digit, f] using h _ ((hu j).mp hj)
      · rintro ⟨h0,h1⟩ j hj
        cases j with
        | zero => simpa only [digit] using h0 hj
        | succ j => simpa only [digit, f] using h1 _ ((hu j).mpr hj)
    by_cases hz : 0 ∈ s
    · have hs' : cylinder p t s v = {x | letter (chance p (t/3)) x = v 0} ∩
          advance (chance p (t/3)) ⁻¹' cylinder p (t+1) u f := by
        ext x; simp only [he, hz, true_implies, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
      rw [hs', split_seed p hp, htail, ← mul_prod_erase s _ hz, Nat.add_zero]
    · have hs' : cylinder p t s v =
          advance (chance p (t/3)) ⁻¹' cylinder p (t+1) u f := by
        ext x; simp only [he, hz, false_implies, true_and, Set.mem_preimage]
      rw [hs', advance_law p hp _ (cylinder_measurable _ _ _ _), htail, erase_eq_of_notMem hz]

end Decoder

end
end FrontierRL.VisitClock

-- One probability space for the two schedules.
namespace FrontierRL.VisitClock
open Filter Finset
open scoped Topology
noncomputable section

open MeasureTheory Decoder

def sample (p x : ℝ) : Coins where
  root n := digit p 0 x (3*n)
  side i n := digit p 0 x (3*n + if i then 1 else 2)

def independent_draws : Prop :=
  ∀ p, profile p → ∀ (s : Finset ℕ) (v : Tape),
    MeasurableSet {x | ∀ j ∈ s, digit p 0 x j = v j} ∧
    seedLaw.real {x | ∀ j ∈ s, digit p 0 x j = v j} =
      ∏ j ∈ s, coinMass p (j/3) (v j)

theorem checkedIndependence : independent_draws := by
  intro p hp s v
  refine ⟨cylinder_measurable _ _ _ _, ?_⟩
  have hm (j) (hj : j ∈ s) : j < s.sup id + 1 :=
    Nat.lt_succ_of_le (le_sup (f := id) hj)
  simpa only [Nat.zero_add, cylinder] using cylinders p hp 0 s v _ hm

theorem sample_law (p : ℝ) (hp : profile p) : Draws seedLaw p (sample p) := by
  have h (g : ℕ → ℕ) (hg : ∀ n, g n / 3 = n) :
      TapeLaw seedLaw p (fun x n => digit p 0 x (g n)) := by
    have hinj : Function.Injective g :=
      fun i j eq => by rw [← hg i, ← hg j, eq]
    refine ⟨fun j b => digit_measurable p 0 (g j) (some b), ?_, ?_⟩
    · intro n b
      simpa [coinMass, hg] using
        (checkedIndependence p hp {g n} (fun _ => some b)).2
    · intro i j b hij
      have hne : g i ≠ g j := fun e => hij (hinj e)
      have he : {x | digit p 0 x (g i) = some b} ∩ {x | digit p 0 x (g j) = some b} =
          {x | ∀ k ∈ ({g i,g j} : Finset ℕ), digit p 0 x k = some b} := by
        ext x; simp
      rw [he]
      simpa only [prod_insert (show g i ∉ ({g j} : Finset ℕ) by simp [hne]),
        prod_singleton, hg, coinMass] using
        (checkedIndependence p hp {g i,g j} (fun _ => some b)).2
  constructor
  · exact h (fun n => 3*n) (by intro n; dsimp; omega)
  · intro i
    exact h (fun n => 3*n + if i then 1 else 2) (by intro n; dsimp; split <;> omega)

-- The two runs may use the same seed. Each has its own fresh conditional
-- draw probabilities. All assertions are simultaneously almost sure.
def threshold_law : Prop :=
  IsProbabilityMeasure seedLaw ∧
  ∀ γ r p : ℝ, within γ r → profile p →
    Draws seedLaw p (sample p) ∧
    (∀ᵐ x ∂seedLaw, prediction γ r p (sample p x))

theorem checkedThreshold : threshold_law := by
  letI := seed_probability
  constructor
  · exact seed_probability
  · intro γ r p hc hp
    exact ⟨sample_law p hp, prediction_ae _ _ _ _ _ hc hp (sample_law p hp)⟩

def paired : Prop :=
  firstBest (1/10) (3/4) true - firstBest (1/10) (3/4) false = 1/40 ∧
  critical (3/4) = 2/3 ∧
  ∀ᵐ x ∂seedLaw,
    outcomes (1/2) (sample (1/2) x) false (-1/120) ∧
    outcomes (4/5) (sample (4/5) x) true (1/120)

theorem checkedPaired : paired := by
  letI := seed_probability
  exact ⟨checkedIntervention.1, checkedIntervention.2.1,
    checkedIntervention.2.2 seedLaw _ _ (sample_law _ (by norm_num [profile]))
      (sample_law _ (by norm_num [profile]))⟩

end
end FrontierRL.VisitClock

-- Further public comparisons with explicit propositions.
namespace FrontierRL.VisitClock
open Filter Finset
open scoped Topology
noncomputable section

open MeasureTheory Decoder

-- Conditioning on a finite record of queried addresses leaves every
-- unqueried address fresh, even when revealed out of their natural order.
def fresh : Prop :=
  ∀ p, profile p → ∀ (s : Finset ℕ) (v : Tape) (j : ℕ), j ∉ s → ∀ b,
    seedLaw.real (cylinder p 0 s v ∩ {x | digit p 0 x j = b}) =
      seedLaw.real (cylinder p 0 s v) * coinMass p (j/3) b

theorem checkedFresh : fresh := by
  intro p hp s v j hj b
  let f : Tape := fun i => if i = j then b else v i
  have hne (i) (hi : i ∈ s) : i ≠ j := fun he => hj (he ▸ hi)
  have he : cylinder p 0 s v ∩ {x | digit p 0 x j = b} =
      cylinder p 0 (insert j s) f := by
    ext x
    constructor
    · rintro ⟨h,h'⟩ i hi
      rcases mem_insert.mp hi with rfl | hs
      · exact (show digit p 0 x i = b from h').trans (by simp [f])
      · simpa only [f, if_neg (hne i hs)] using h i hs
    · intro h
      constructor
      · intro i hi
        simpa only [f, if_neg (hne i hi)] using h i (mem_insert_of_mem hi)
      · simpa only [f, if_pos rfl, Set.mem_setOf_eq] using h j (mem_insert_self j s)
  have hc (u : Finset ℕ) (k : Tape) : seedLaw.real (cylinder p 0 u k) =
      ∏ i ∈ u, coinMass p (i/3) (k i) := (checkedIndependence p hp u k).2
  rw [he, hc, hc, prod_insert hj, mul_comm]
  congr 1
  · apply prod_congr rfl
    intro i hi
    simp [f, hne i hi]
  · simp [f]

def glie : Prop :=
  ∀ p, profile p → (∀ n, (∀ b, 0 ≤ coinMass p n b) ∧ (∑ b, coinMass p n b) = 1) ∧
    (∀ n y z, 0 ≤ miss p n y z ∧ miss p n y z ≤ 2 * chance p n) ∧
    ∀ c : Cell, Tendsto (fun n => miss p n (c.q true n) (c.q false n)) atTop (𝓝 0)

theorem checkedGLIE : glie := fun p hp =>
  ⟨coinMass_probability p hp, miss_bound p hp, glie_limit p hp⟩

def steps : Prop :=
  ∀ a : Actions, fair a → stepSums (gain a) ∧ ∀ b, stepSums (masked a b)

theorem checkedSteps : steps := fair_steps

def frequency : Prop :=
  ∀ p, profile p → rateFacts p ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (u : Ω → Tape), TapeLaw μ p u → ∀ᵐ ω ∂μ, goodTape p (u ω)

theorem checkedFrequency : frequency := fun p hp =>
  ⟨rate_law p hp, fun μ _ u => goodTape_ae μ p u hp (rate_law p hp)⟩

def product : Prop :=
  ∀ (a : Actions) (i : Bool) (n : ℕ),
    WeightProof.count a i n * WeightProof.count a (!i) n * weight a i n =
      WeightProof.frequentSum a i n

theorem checkedProduct : product := WeightProof.pair_weight_identity

def weight_law : Prop :=
  ∀ p, profile p → ∀ (u : Tape), goodTape p u → ∀ (a : Actions) (b : Bool),
    (∀ᶠ n in atTop, (a n = (!b) ↔ u n = some (!b))) →
      Tendsto (weight a b) atTop (𝓝 (share p))

theorem checkedWeight : weight_law :=
  fun p hp u hu a b => weight_limit p a b u hp (rate_law p hp) hu

def pathwise : Prop :=
  ∀ γ r p u, within γ r → profile p → regular p u → prediction γ r p u

theorem checkedPathwise : pathwise := regular_prediction

def measured : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ r p : ℝ) (u : Ω → Coins), within γ r → profile p → Draws μ p u →
      ∀ᵐ ω ∂μ, prediction γ r p (u ω)

theorem checkedMeasured : measured := @prediction_ae

def optimum : Prop :=
  ∀ γ r, within γ r →
    (∀ j, (∀ i b : Actions, i 0 = j → returnValue γ r i b ≤ firstBest γ r j) ∧
          (∃ i b : Actions, i 0 = j ∧ returnValue γ r i b = firstBest γ r j)) ∧
    firstBest γ r true = γ/(1-γ^2) ∧
    firstBest γ r true - firstBest γ r false = γ*(1-r) ∧ 0 < γ*(1-r)

theorem checkedOptimum : optimum :=
  fun γ r h => ⟨first_optimum γ r h, first_gap γ r h⟩

def phase : Prop :=
  ∀ γ r p, within γ r → profile p →
    0 < critical r ∧ critical r < 1 ∧
    (p < critical r ↔ share p < r) ∧ (critical r < p ↔ r < share p) ∧
    (p = critical r ↔ share p = r)

theorem checkedPhase : phase := by
  intro γ r p h hp
  have hr : 0 < r := by linarith [h.2.2.1]
  have ha : 1/r * r = 1 := div_mul_cancel₀ _ hr.ne'
  refine ⟨?_, ?_, threshold_comparison γ r p h hp⟩ <;>
    rw [critical, ← mul_lt_mul_iff_left₀ hr] <;> linarith [h.2.2.1, h.2.2.2]

def bias : Prop :=
  ∀ γ r, within γ r →
    (∀ p, profile p → p < 1 → home γ p r < firstBest γ r true) ∧
    home γ 1 r = firstBest γ r true ∧
    (∀ i, level 1 r i = if i then 1 else r) ∧
    (∀ i, base γ 1 r i + γ^2*home γ 1 r = firstBest γ r i)

theorem checkedBias : bias := fun γ r h =>
  ⟨fun p => value_bias γ r p h, endpoint_optimal γ r h⟩

end
end FrontierRL.VisitClock

-- Public target comparisons and axiom reports.
example : FrontierRL.VisitClock.intervention := FrontierRL.VisitClock.checkedIntervention
#print axioms FrontierRL.VisitClock.checkedIntervention
example : FrontierRL.VisitClock.independent_draws := FrontierRL.VisitClock.checkedIndependence
#print axioms FrontierRL.VisitClock.checkedIndependence
example : FrontierRL.VisitClock.threshold_law := FrontierRL.VisitClock.checkedThreshold
#print axioms FrontierRL.VisitClock.checkedThreshold
example : FrontierRL.VisitClock.paired := FrontierRL.VisitClock.checkedPaired
#print axioms FrontierRL.VisitClock.checkedPaired
example : FrontierRL.VisitClock.fresh := FrontierRL.VisitClock.checkedFresh
#print axioms FrontierRL.VisitClock.checkedFresh
example : FrontierRL.VisitClock.glie := FrontierRL.VisitClock.checkedGLIE
#print axioms FrontierRL.VisitClock.checkedGLIE
example : FrontierRL.VisitClock.steps := FrontierRL.VisitClock.checkedSteps
#print axioms FrontierRL.VisitClock.checkedSteps
example : FrontierRL.VisitClock.frequency := FrontierRL.VisitClock.checkedFrequency
#print axioms FrontierRL.VisitClock.checkedFrequency
example : FrontierRL.VisitClock.product := FrontierRL.VisitClock.checkedProduct
#print axioms FrontierRL.VisitClock.checkedProduct
example : FrontierRL.VisitClock.weight_law := FrontierRL.VisitClock.checkedWeight
#print axioms FrontierRL.VisitClock.checkedWeight
example : FrontierRL.VisitClock.pathwise := FrontierRL.VisitClock.checkedPathwise
#print axioms FrontierRL.VisitClock.checkedPathwise
example : FrontierRL.VisitClock.measured := FrontierRL.VisitClock.checkedMeasured
#print axioms FrontierRL.VisitClock.checkedMeasured
example : FrontierRL.VisitClock.optimum := FrontierRL.VisitClock.checkedOptimum
#print axioms FrontierRL.VisitClock.checkedOptimum
example : FrontierRL.VisitClock.phase := FrontierRL.VisitClock.checkedPhase
#print axioms FrontierRL.VisitClock.checkedPhase
example : FrontierRL.VisitClock.bias := FrontierRL.VisitClock.checkedBias
#print axioms FrontierRL.VisitClock.checkedBias

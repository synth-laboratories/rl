import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

namespace FrontierRL.Contrast453

open Finset Filter Topology

noncomputable section

-- The two states are false and true, in that order. There is just one action.
abbrev Critic := Bool → Bool → ℝ

def rho (s : Bool) : ℝ := if s then 2 / 3 else 1 / 3

def trans (s y : Bool) : ℝ :=
  if s then (if y then 5 / 6 else 1 / 6)
  else (if y then 1 / 3 else 2 / 3)

def weight (s y : Bool) : ℝ :=
  if s then (if y then 11 else 6)
  else (if y then 5 else 12)

def star (s y : Bool) : ℝ := Real.log (weight s y)

def score (f : Critic) (s a b : Bool) : ℝ :=
  Real.exp (f s a) / (Real.exp (f s a) + Real.exp (f s b))

def classifier (f : Critic) (s y : Bool) : ℝ :=
  rho y * Real.exp (f s y) / (∑ b : Bool, rho b * Real.exp (f s b))

def rowValue (old f : Critic) (s : Bool) : ℝ :=
  (1 / 2 : ℝ) * (∑ a : Bool, ∑ b : Bool,
    trans s a * rho b * Real.log (score f s a b)) +
  (1 / 2 : ℝ) * (∑ t : Bool, ∑ a : Bool, ∑ b : Bool,
    trans s t * rho a * rho b * (2 * score old t a b) * Real.log (score f s a b))

def value (old f : Critic) : ℝ := ∑ s : Bool, rho s * rowValue old f s

def fits (old f : Critic) : Prop := ∀ g : Critic, value old g ≤ value old f

-- Normalized probabilities for an ordered pair of distinct candidates.
def ratio (s : Bool) : ℝ := if s then 6 / 17 else 12 / 17

def mass (s : Bool) : ℝ := if s then 5 / 12 else 1 / 2

def cross (p z : ℝ) : ℝ := p * Real.log z + (1 - p) * Real.log (1 - z)

def truth (s y : Bool) : ℝ :=
  if s then (if y then 7 / 9 else 2 / 9)
  else (if y then 4 / 9 else 5 / 9)

-- Probability of state y at time n+1 given the fixed initial state s.
def step : ℕ → Bool → Bool → ℝ
  | 0, s, y => trans s y
  | n + 1, s, y => ∑ t : Bool, trans s t * step n t y

def occupancy (s y : Bool) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * step n s y

def error (f : Critic) : ℝ :=
  max (∑ y : Bool, |classifier f false y - occupancy false y|)
      (∑ y : Bool, |classifier f true y - occupancy true y|)

end

end FrontierRL.Contrast453
namespace FrontierRL.Contrast453

noncomputable section

-- The coefficients below come from the original shared tuple expectation.
def backup (f : Critic) (s : Bool) : ℝ :=
  if s then 2/15 + (4/45)*score f false false true + (4/9)*score f true false true
  else 4/9 + (8/27)*score f false false true + (4/27)*score f true false true

end

end FrontierRL.Contrast453
namespace FrontierRL.Contrast453

noncomputable section

theorem score_pos (f : Critic) (s a b : Bool) : 0 < score f s a b := by
  unfold score
  positivity

theorem score_swap (f : Critic) (s a b : Bool) :
    score f s b a = 1 - score f s a b := by
  unfold score
  have h : 0 < Real.exp (f s a) + Real.exp (f s b) := by positivity
  rw [add_comm (Real.exp (f s b)) (Real.exp (f s a))]
  field_simp [ne_of_gt h]
  ring

theorem score_self (f : Critic) (s a : Bool) : score f s a a = 1/2 := by
  unfold score
  have h : 0 < Real.exp (f s a) := Real.exp_pos _
  field_simp [ne_of_gt h]
  ring

theorem score_lt_one (f : Critic) (s a b : Bool) : score f s a b < 1 := by
  have h := score_pos f s b a
  rw [score_swap] at h
  linarith

theorem star_score (s : Bool) : score star s false true = ratio s := by
  cases s <;> norm_num [score, star, weight, ratio, Real.exp_log]

theorem ratio_pos (s : Bool) : 0 < ratio s := by
  cases s <;> norm_num [ratio]

theorem ratio_lt_one (s : Bool) : ratio s < 1 := by
  cases s <;> norm_num [ratio]

end

end FrontierRL.Contrast453
namespace FrontierRL.Contrast453

noncomputable section

-- The two logarithmic ratios have a weighted linear upper bound of zero.
-- Strictness of the first logarithmic inequality suffices away from p.
private theorem cross_lt {p z : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hz : 0 < z) (hz1 : z < 1)
    (hne : z ≠ p) : cross p z < cross p p := by
  have hp' : 0 < 1 - p := sub_pos.mpr hp1
  have hz' : 0 < 1 - z := sub_pos.mpr hz1
  have hratio : z / p ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq hp.ne').mp h)
  have hfirst := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hz hp) hratio) hp
  have hsecond := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hz' hp')) hp'.le
  have hbound :
      p * (z / p - 1) + (1 - p) * ((1 - z) / (1 - p) - 1) = 0 := by
    field_simp [hp.ne', hp'.ne']
    ring
  rw [Real.log_div hz.ne' hp.ne'] at hfirst
  rw [Real.log_div hz'.ne' hp'.ne'] at hsecond
  unfold cross
  linarith only [hfirst, hsecond, hbound]

theorem cross_le {p z : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hz : 0 < z) (hz1 : z < 1) :
    cross p z ≤ cross p p := by
  by_cases h : z = p
  · rw [h]
  · exact (cross_lt hp hp1 hz hz1 h).le

theorem cross_eq_iff {p z : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hz : 0 < z) (hz1 : z < 1) :
    cross p z = cross p p ↔ z = p := by
  constructor
  · intro h
    by_contra hne
    exact (cross_lt hp hp1 hz hz1 hne).ne h
  · rintro rfl
    rfl

end

end FrontierRL.Contrast453
namespace FrontierRL.Contrast453

noncomputable section

-- Equal candidate pairs have the same log score for both critics.
-- Group the two distinct orders to obtain a binary cross-entropy.
theorem row_diff (old f g : Critic) (s : Bool) :
    rowValue old f s - rowValue old g s =
      mass s * (cross (backup old s) (score f s false true) -
        cross (backup old s) (score g s false true)) := by
  cases s <;>
    simp only [rowValue, Fintype.sum_bool, score_self,
      score_swap old false false true, score_swap old true false true,
      score_swap f false false true, score_swap f true false true,
      score_swap g false false true, score_swap g true false true] <;>
    norm_num [rho, trans, mass, backup, cross] <;> ring

end

end FrontierRL.Contrast453
namespace FrontierRL.Contrast453

noncomputable section

theorem compatible :
    (∀ s, 0 < rho s) ∧ (∑ s : Bool, rho s) = 1 ∧
    (∀ s y, 0 < trans s y) ∧ (∀ s, (∑ y : Bool, trans s y) = 1) ∧
    (∀ y, (∑ s : Bool, rho s * trans s y) = rho y) := by
  norm_num [Bool.forall_bool, Fintype.sum_bool, rho, trans]

theorem backup_range (f : Critic) (s : Bool) :
    0 < backup f s ∧ backup f s < 1 := by
  have h0 := score_pos f false false true
  have h1 := score_pos f true false true
  have l0 := score_lt_one f false false true
  have l1 := score_lt_one f true false true
  cases s <;> simp only [backup, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> linarith

-- A finite pair of logits realizes both slot probabilities exactly.
def nextTable (f : Critic) (s y : Bool) : ℝ :=
  Real.log (if y then 1 - backup f s else backup f s)

theorem next_score (f : Critic) (s : Bool) :
    score (nextTable f) s false true = backup f s := by
  obtain ⟨h, h'⟩ := backup_range f s
  simp only [score, nextTable, Bool.false_eq_true, if_false, if_true,
    Real.exp_log h, Real.exp_log (sub_pos.mpr h')]
  rw [add_sub_cancel, div_one]

theorem best_row (old f : Critic) (s : Bool) :
    rowValue old f s ≤ rowValue old (nextTable old) s := by
  have hd := row_diff old f (nextTable old) s
  rw [next_score] at hd
  obtain ⟨h, h'⟩ := backup_range old s
  have hc := cross_le h h' (score_pos f s false true) (score_lt_one f s false true)
  have hm : 0 ≤ mass s := by cases s <;> norm_num [mass]
  exact sub_nonpos.mp (hd.trans_le
    (mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr hc)))

theorem row_optimum (old f : Critic) (s : Bool) :
    rowValue old f s = rowValue old (nextTable old) s ↔
      score f s false true = backup old s := by
  obtain ⟨h, h'⟩ := backup_range old s
  have hm : mass s ≠ 0 := by cases s <;> norm_num [mass]
  rw [← sub_eq_zero, row_diff, next_score, mul_eq_zero, or_iff_right hm, sub_eq_zero]
  exact cross_eq_iff h h' (score_pos f s false true) (score_lt_one f s false true)

theorem next_fits (old : Critic) : fits old (nextTable old) := by
  intro g
  exact Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (best_row old g s) (compatible.1 s).le

-- Every row has positive replay mass. A loss on one row cannot be made up on another.
theorem fits_iff (old f : Critic) :
    fits old f ↔ ∀ s, score f s false true = backup old s := by
  constructor
  · intro h s
    have ha := h (nextTable old)
    norm_num [value, Fintype.sum_bool, rho] at ha
    apply (row_optimum old f s).mp
    cases s <;> linarith [best_row old f false, best_row old f true]
  · intro h g
    apply Finset.sum_le_sum
    intro s _
    rw [(row_optimum old f s).mpr (h s)]
    exact mul_le_mul_of_nonneg_left (best_row old g s) (compatible.1 s).le

theorem star_fixed : fits star star := by
  rw [fits_iff]
  intro s
  cases s <;> norm_num [backup, star_score, ratio]

end

end FrontierRL.Contrast453

set_option autoImplicit false

namespace FrontierRL.Contrast453

open Finset Filter Topology

noncomputable section

lemma step_closed (n : ℕ) (s y : Bool) :
    step n s y = rho y + (1 / 2 : ℝ) ^ (n + 1) * ((if s = y then 1 else 0) - rho y) := by
  induction n generalizing s y with
  | zero =>
    cases s <;> cases y <;> norm_num [step, trans, rho]
  | succ n ih =>
    rw [step]
    simp only [Fintype.sum_bool, ih]
    cases s <;> cases y <;>
      norm_num [trans, rho, pow_succ] <;> ring

theorem occupancy_hasSum (s y : Bool) :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * step n s y) (truth s y) := by
  have hHalf := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hQuarter := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hSum := (hHalf.mul_left (rho y * (1 / 2 : ℝ))).add
    (hQuarter.mul_left (((if s = y then 1 else 0) - rho y) * (1 / 4 : ℝ)))
  convert hSum using 1
  · funext n
    have hPower : (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow]
      norm_num
    rw [step_closed]
    simp only [pow_succ, hPower]
    ring
  · cases s <;> cases y <;> norm_num [truth, rho]

theorem occupancy_eq (s y : Bool) : occupancy s y = truth s y := by
  exact (occupancy_hasSum s y).tsum_eq

end

end FrontierRL.Contrast453
namespace FrontierRL.Contrast453

open Filter Topology

noncomputable section

-- The return law uses the reference distribution. The optimizer's score
-- is a conditional slot probability and has a different normalization.
theorem class_false (f : Critic) (s : Bool) :
    classifier f s false =
      score f s false true / (2 - score f s false true) := by
  have h : 0 < 2 - score f s false true := by linarith [score_lt_one f s false true]
  apply (eq_div_iff h.ne').mpr
  norm_num [classifier, Fintype.sum_bool, rho, score]
  have a := Real.exp_pos (f s false)
  have b := Real.exp_pos (f s true)
  field_simp
  ring

theorem class_true (f : Critic) (s : Bool) :
    classifier f s true = 1 - classifier f s false := by
  norm_num [classifier, Fintype.sum_bool, rho]
  have a := Real.exp_pos (f s false)
  have b := Real.exp_pos (f s true)
  field_simp
  ring

theorem star_values :
    classifier star false false = 6/11 ∧ classifier star true false = 3/14 := by
  norm_num [class_false, star_score, ratio]

theorem star_error : error star = 2/99 := by
  norm_num [error, Fintype.sum_bool, class_true, star_values.1, star_values.2,
    occupancy_eq, truth, max_def]

-- A constant sequence of finite global maximizers disproves recovery.
theorem exact_failure :
    ∃ f : ℕ → Critic, (∀ n, fits (f n) (f (n + 1))) ∧
      (∀ n, error (f n) = 2/99) ∧
      ¬ Tendsto (fun n => error (f n)) atTop (𝓝 0) := by
  refine ⟨fun _ => star, fun _ => star_fixed, fun _ => star_error, ?_⟩
  intro h
  have bad : error star = 0 := tendsto_nhds_unique tendsto_const_nhds h
  rw [star_error] at bad
  norm_num at bad

end

end FrontierRL.Contrast453

namespace FrontierRL.Contrast453

open Filter Topology

noncomputable section

theorem backup_error_bound (f : ℕ → Critic)
    (h : ∀ n s, score (f (n+1)) s false true = backup (f n) s)
    (n : ℕ) (s : Bool) :
    |score (f n) s false true - ratio s| ≤ (8/15 : ℝ)^n := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero, abs_le]
    have hpos := score_pos (f 0) s false true
    have hlt := score_lt_one (f 0) s false true
    have hrpos := ratio_pos s
    have hrlt := ratio_lt_one s
    constructor <;> linarith
  | succ n ih =>
    have hfalse := abs_le.mp (ih false)
    have htrue := abs_le.mp (ih true)
    have hnonneg : 0 ≤ (8/15 : ℝ)^n := by positivity
    rw [h n s, pow_succ, abs_le]
    cases s <;> norm_num [backup, ratio] at hfalse htrue ⊢
    all_goals constructor <;> linarith [hfalse.1, hfalse.2, htrue.1, htrue.2]

theorem backup_limit (f : ℕ → Critic)
    (h : ∀ n s, score (f (n+1)) s false true = backup (f n) s)
    (s : Bool) :
    Tendsto (fun n => score (f n) s false true) atTop (𝓝 (ratio s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun n => abs_nonneg _)
    (fun n => backup_error_bound f h n s)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end

end FrontierRL.Contrast453
namespace FrontierRL.Contrast453

open Filter Topology

noncomputable section

theorem pair_limit (f : ℕ → Critic) (h : ∀ n, fits (f n) (f (n+1))) (s : Bool) :
    Tendsto (fun n => score (f n) s false true) atTop (𝓝 (ratio s)) :=
  backup_limit f (fun n => (fits_iff _ _).mp (h n)) s

theorem classifier_limit (f : ℕ → Critic) (h : ∀ n, fits (f n) (f (n+1))) (s y : Bool) :
    Tendsto (fun n => classifier (f n) s y) atTop (𝓝 (classifier star s y)) := by
  have hp := pair_limit f h s
  have hn : 2 - ratio s ≠ 0 := by linarith [ratio_lt_one s]
  have base : Tendsto (fun n => classifier (f n) s false) atTop
      (𝓝 (classifier star s false)) := by
    simp only [class_false, star_score]
    exact hp.div (tendsto_const_nhds.sub hp) hn
  cases y
  · exact base
  · simp only [class_true]
    exact tendsto_const_nhds.sub base

theorem asymptotic_error (f : ℕ → Critic) (h : ∀ n, fits (f n) (f (n+1))) :
    Tendsto (fun n => error (f n)) atTop (𝓝 (2/99)) := by
  have term (s y : Bool) : Tendsto (fun n => |classifier (f n) s y - occupancy s y|)
      atTop (𝓝 |classifier star s y - occupancy s y|) :=
    ((classifier_limit f h s y).sub tendsto_const_nhds).abs
  rw [← star_error]
  simp only [error, Fintype.sum_bool]
  exact ((term false true).add (term false false)).max
    ((term true true).add (term true false))

def iterate (f : Critic) : ℕ → Critic
  | 0 => f
  | n + 1 => nextTable (iterate f n)

theorem existence (g : Critic) :
    ∃ f : ℕ → Critic, f 0 = g ∧ ∀ n, fits (f n) (f (n+1)) :=
  ⟨iterate g, rfl, fun n => next_fits (iterate g n)⟩

end

end FrontierRL.Contrast453
namespace FrontierRL.Contrast453.Certificate

open Filter Topology

def stationaryExample : Prop :=
  (∀ s, 0 < rho s) ∧ (∑ s : Bool, rho s) = 1 ∧
  (∀ s y, 0 < trans s y) ∧ (∀ s, (∑ y : Bool, trans s y) = 1) ∧
  (∀ y, (∑ s : Bool, rho s * trans s y) = rho y)

theorem checkedStationary : stationaryExample := compatible

def expectation : Prop :=
  ∀ old f g s, rowValue old f s - rowValue old g s =
    mass s * (cross (backup old s) (score f s false true) -
      cross (backup old s) (score g s false true))

theorem checkedExpectation : expectation := row_diff

def optimum : Prop :=
  ∀ old f, fits old f ↔ ∀ s, score f s false true = backup old s

theorem checkedOptimum : optimum := fits_iff

def exactSequence : Prop :=
  ∀ g : Critic, ∃ f : ℕ → Critic, f 0 = g ∧ ∀ n, fits (f n) (f (n+1))

theorem checkedExistence : exactSequence := existence

def discountedLaw : Prop :=
  ∀ s y, HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * step n s y) (truth s y)

theorem checkedLaw : discountedLaw := occupancy_hasSum

def fixedCritic : Prop :=
  fits star star ∧ classifier star false false = 6/11 ∧
  classifier star true false = 3/14 ∧ error star = 2/99

theorem checkedFixed : fixedCritic :=
  ⟨star_fixed, star_values.1, star_values.2, star_error⟩

def counterexample : Prop :=
  ∃ f : ℕ → Critic, (∀ n, fits (f n) (f (n+1))) ∧
    (∀ n, error (f n) = 2/99) ∧ ¬ Tendsto (fun n => error (f n)) atTop (𝓝 0)

theorem checkedCounterexample : counterexample := exact_failure

def quantitative : Prop :=
  ∀ f : ℕ → Critic, (∀ n, fits (f n) (f (n+1))) →
    ∀ n s, |score (f n) s false true - ratio s| ≤ (8/15 : ℝ)^n

theorem checkedQuantitative : quantitative :=
  fun f h => backup_error_bound f (fun n => (fits_iff _ _).mp (h n))

def allLimits : Prop :=
  ∀ f : ℕ → Critic, (∀ n, fits (f n) (f (n+1))) →
    ∀ s y, Tendsto (fun n => classifier (f n) s y) atTop (𝓝 (classifier star s y))

theorem checkedLimits : allLimits := classifier_limit

def finalError : Prop :=
  ∀ f : ℕ → Critic, (∀ n, fits (f n) (f (n+1))) →
    Tendsto (fun n => error (f n)) atTop (𝓝 (2/99))

theorem checkedError : finalError := asymptotic_error

end FrontierRL.Contrast453.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Contrast453.Certificate.stationaryExample := FrontierRL.Contrast453.Certificate.checkedStationary
#print axioms FrontierRL.Contrast453.Certificate.checkedStationary
example : FrontierRL.Contrast453.Certificate.expectation := FrontierRL.Contrast453.Certificate.checkedExpectation
#print axioms FrontierRL.Contrast453.Certificate.checkedExpectation
example : FrontierRL.Contrast453.Certificate.optimum := FrontierRL.Contrast453.Certificate.checkedOptimum
#print axioms FrontierRL.Contrast453.Certificate.checkedOptimum
example : FrontierRL.Contrast453.Certificate.exactSequence := FrontierRL.Contrast453.Certificate.checkedExistence
#print axioms FrontierRL.Contrast453.Certificate.checkedExistence
example : FrontierRL.Contrast453.Certificate.discountedLaw := FrontierRL.Contrast453.Certificate.checkedLaw
#print axioms FrontierRL.Contrast453.Certificate.checkedLaw
example : FrontierRL.Contrast453.Certificate.fixedCritic := FrontierRL.Contrast453.Certificate.checkedFixed
#print axioms FrontierRL.Contrast453.Certificate.checkedFixed
example : FrontierRL.Contrast453.Certificate.counterexample := FrontierRL.Contrast453.Certificate.checkedCounterexample
#print axioms FrontierRL.Contrast453.Certificate.checkedCounterexample
example : FrontierRL.Contrast453.Certificate.quantitative := FrontierRL.Contrast453.Certificate.checkedQuantitative
#print axioms FrontierRL.Contrast453.Certificate.checkedQuantitative
example : FrontierRL.Contrast453.Certificate.allLimits := FrontierRL.Contrast453.Certificate.checkedLimits
#print axioms FrontierRL.Contrast453.Certificate.checkedLimits
example : FrontierRL.Contrast453.Certificate.finalError := FrontierRL.Contrast453.Certificate.checkedError
#print axioms FrontierRL.Contrast453.Certificate.checkedError

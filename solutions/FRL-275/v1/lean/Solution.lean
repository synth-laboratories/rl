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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.DeriveFintype

set_option autoImplicit false

namespace FrontierRL.Hindsight
open Filter
open scoped Topology
noncomputable section

-- The two actions are encoded by the Boolean indicating action zero.
-- Each table entry gives the probability of that action. The two
-- Boolean command fields indicate horizon two and goal G respectively.
inductive State
  | start
  | room
  | sink
  deriving DecidableEq, Fintype

abbrev Policy := State → Bool → Bool → ℝ

def Valid (π : Policy) : Prop := ∀ s l g, π s l g ∈ Set.Icc (0 : ℝ) 1

def root (π : Policy) : ℝ := π .start true true
def good (π : Policy) : ℝ := π .room false true
def other (π : Policy) : ℝ := π .room false false

def branch (e p : ℝ) : ℝ := e + (1 - e) * p
def odds (q : ℝ) : ℝ := q / (1 - q)

-- These conditions will be derived from the full segment update.
structure Orbit (e r : ℝ) (q p b : ℕ → ℝ) : Prop where
  e0 : 0 ≤ e
  e1 : e < 1
  r0 : 0 < r
  q0 : q 0 = 1 / 2
  p0 : p 0 = 1 / 2
  b0 : b 0 = 1 / 2
  q_mem : ∀ n, 0 < q n ∧ q n < 1
  p_mem : ∀ n, 0 < p n ∧ p n ≤ 1
  b_step : ∀ n, b (n+1) = 0
  q_step : ∀ n, q (n+1) = q n * branch e (p n) / (1 - q n + q n * branch e (p n))
  p_step : ∀ n, p (n+1) = (q n * p n + r * b n) /
    (q n * branch e (p n) + r * branch e (b n))

end
end FrontierRL.Hindsight
namespace FrontierRL.Hindsight
open Filter State
open scoped Topology
noncomputable section

def goal : State → Bool
  | .sink => true
  | _ => false

-- A transition is written as expectation of a test function of the next state.
abbrev Dynamics := State → Bool → (State → ℝ) → ℝ

def world (e : ℝ) : Dynamics
  | .start, true, f => f room
  | .start, false, f => f sink
  | .room, true, f => f sink
  | .room, false, f => e * f sink + (1 - e) * f room
  | .sink, _, f => f sink

def row (K : Dynamics) (s : State) (a : Bool) (z : State) : ℝ :=
  K s a (fun y => if y = z then 1 else 0)

def kernel (K : Dynamics) : Prop :=
  ∀ s a, (∀ z, 0 ≤ row K s a z) ∧ (∑ z, row K s a z) = 1 ∧
    ∀ f, K s a f = ∑ z, row K s a z * f z

def rowChange (K L : Dynamics) (s : State) (a : Bool) : ℝ :=
  ∑ z, |row K s a z - row L s a z|

def certain (K : Dynamics) : Prop := ∀ s a, ∃ z, row K s a z = 1

theorem state_sum (f : State → ℝ) :
    ∑ z, f z = f start + f room + f sink := by
  have all : (Finset.univ : Finset State) = {start, room, sink} := by
    ext z
    cases z <;> simp
  rw [all]
  simp [add_assoc]

theorem world_kernel {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) : kernel (world e) := by
  have hc : 0 ≤ 1 - e := sub_nonneg.mpr he'
  intro s a
  refine ⟨?_, ?_, ?_⟩
  · intro z
    cases s <;> cases a <;> cases z <;> simp [row, world, he, hc]
  · rw [state_sum]
    cases s <;> cases a <;> simp [row, world]
  · intro f
    rw [state_sum]
    cases s <;> cases a <;> simp [row, world, add_comm]

theorem baseline : certain (world 0) := by
  intro s a
  cases s <;> cases a
  · exact ⟨sink, by norm_num [row, world]⟩
  · exact ⟨room, by norm_num [row, world]⟩
  · exact ⟨room, by norm_num [row, world]⟩
  · exact ⟨sink, by norm_num [row, world]⟩
  · exact ⟨sink, by norm_num [row, world]⟩
  · exact ⟨sink, by norm_num [row, world]⟩

theorem distance {e : ℝ} (he : 0 ≤ e) (s : State) (a : Bool) :
    rowChange (world e) (world 0) s a =
      if s = room ∧ a = false then 2 * e else 0 := by
  unfold rowChange
  rw [state_sum]
  cases s <;> cases a <;> simp [row, world, abs_of_nonneg he, two_mul]

def fair : Policy := fun _ _ _ => 1 / 2

def act (p : ℝ) (f : Bool → ℝ) : ℝ :=
  p * f true + (1 - p) * f false

-- A test of segment start, length, final label and first action.
abbrev Mark := State → Bool → Bool → Bool → ℝ

-- Multiply expected counts by 1 + r to cancel the common reset denominator.
-- In particular the length-two episode contributes exactly three segments.
def segments (K : Dynamics) (r : ℝ) (π : Policy) (m : Mark) : ℝ :=
  act (root π) (fun a =>
    K start a (fun y => act (π y false true) (fun b =>
        K y b (fun z =>
          m start true (goal z) a +
          m start false (goal y) a +
          m y false (goal z) b)))) +
  r * act (other π) (fun b => K room b (fun z => m room false (goal z) b))

def event (s : State) (l g a : Bool) : Mark :=
  fun x h y b => if x = s ∧ h = l ∧ y = g ∧ b = a then 1 else 0

def mass (K : Dynamics) (r : ℝ) (π : Policy) (s : State) (l g a : Bool) : ℝ :=
  segments K r π (event s l g a)

def condition (yes no : ℝ) : ℝ := if 0 < yes + no then yes / (yes + no) else 1 / 2

def fit (K : Dynamics) (r : ℝ) (π : Policy) : Policy :=
  fun s l g => condition (mass K r π s l g true) (mass K r π s l g false)

def train (K : Dynamics) (r : ℝ) : ℕ → Policy
  | 0 => fair
  | n+1 => fit K r (train K r n)

end
end FrontierRL.Hindsight
namespace FrontierRL.Hindsight
open Filter State
open scoped Topology
noncomputable section

theorem normalize_segments (e r : ℝ) (π : Policy) :
    segments (world e) r π (fun _ _ _ _ => 1) = 3 + r := by
  simp only [segments, act, world]
  ring

theorem act_nonneg {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (f : Bool → ℝ) (h : ∀ a, 0 ≤ f a) : 0 ≤ act v f :=
  add_nonneg (mul_nonneg hv.1 (h true)) (mul_nonneg (sub_nonneg.mpr hv.2) (h false))

theorem trans_nonneg {K : Dynamics} (hk : kernel K)
    (s : State) (a : Bool) (f : State → ℝ) (h : ∀ y, 0 ≤ f y) : 0 ≤ K s a f := by
  rw [(hk s a).2.2]
  exact Finset.sum_nonneg fun i _ => mul_nonneg ((hk s a).1 i) (h i)

theorem segments_nonneg {K : Dynamics} (hk : kernel K)
    {r : ℝ} (hr : 0 ≤ r) {π : Policy} (hπ : Valid π) {m : Mark}
    (hm : ∀ s l g a, 0 ≤ m s l g a) : 0 ≤ segments K r π m := by
  refine add_nonneg (act_nonneg (hπ start true true) _ ?_)
    (mul_nonneg hr (act_nonneg (hπ room false false) _ ?_))
  · intro a
    refine trans_nonneg hk _ _ _ fun y => act_nonneg (hπ y false true) _ fun b => ?_
    exact trans_nonneg hk _ _ _ fun z =>
      add_nonneg (add_nonneg (hm _ _ _ _) (hm _ _ _ _)) (hm _ _ _ _)
  · exact fun b => trans_nonneg hk _ _ _ fun z => hm _ _ _ _

theorem cond_mem {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    condition x y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold condition
  split_ifs with h
  · exact ⟨div_nonneg hx h.le, (div_le_one h).mpr (le_add_of_nonneg_right hy)⟩
  · norm_num

theorem fit_valid {K : Dynamics} (hk : kernel K)
    {r : ℝ} (hr : 0 ≤ r) {π : Policy} (hπ : Valid π) : Valid (fit K r π) := by
  intro s l g
  have h (a : Bool) : 0 ≤ mass K r π s l g a := by
    apply segments_nonneg hk hr hπ
    intro x y z b
    unfold event
    split <;> norm_num
  exact cond_mem (h true) (h false)

theorem train_valid {K : Dynamics} (hk : kernel K)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : Valid (train K r n) := by
  induction n with
  | zero => intro s l g; norm_num [train, fair]
  | succ n ih => exact fit_valid hk hr ih

end
end FrontierRL.Hindsight
namespace FrontierRL.Hindsight
open Filter State
open scoped Topology
noncomputable section

-- All occurrences of the command in all contiguous segment positions count.
def weights_ok (e r : ℝ) (π : Policy) : Prop :=
  let f := mass (world e) r π
  f start true true true = root π * branch e (good π) ∧
  f start true true false = 1 - root π ∧
  f room false true true = root π * good π + r * other π ∧
  f room false true false = e * (root π * (1 - good π) + r * (1 - other π)) ∧
  f room false false true = 0 ∧
  f room false false false =
    (1 - e) * (root π * (1 - good π) + r * (1 - other π))

theorem expand_events (e r : ℝ) (π : Policy) : weights_ok e r π := by
  unfold weights_ok
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [mass, segments, act, world, event, goal, good, branch] <;> ring_nf
  all_goals simp

def interior (π : Policy) : Prop :=
  (0 < root π ∧ root π < 1) ∧
  (0 < good π ∧ good π ≤ 1) ∧ 0 ≤ other π ∧ other π < 1

theorem denom {e r : ℝ} (he : 0 ≤ e) (he' : e < 1) (hr : 0 < r)
    {π : Policy} (hp : interior π) :
    0 < root π * branch e (good π) ∧
    0 < root π * good π + r * other π ∧
    0 < root π * branch e (good π) + r * branch e (other π) ∧
    0 < (1 - e) * (root π * (1 - good π) + r * (1 - other π)) := by
  obtain ⟨⟨hq, _⟩, ⟨hg, hg'⟩, hb, hb'⟩ := hp
  have hec := sub_pos.mpr he'
  have hgc := sub_nonneg.mpr hg'
  have hbc := sub_pos.mpr hb'
  unfold branch
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem reduce {e r : ℝ} (he : 0 ≤ e) (he' : e < 1) (hr : 0 < r)
    {π : Policy} (hp : interior π) :
    let next := fit (world e) r π
    root next = root π * branch e (good π) / (1 - root π + root π * branch e (good π)) ∧
    good next = (root π * good π + r * other π) /
      (root π * branch e (good π) + r * branch e (other π)) ∧
    other next = 0 := by
  obtain ⟨ha, hx, hy, hz⟩ := denom he he' hr hp
  obtain ⟨a, b, c, d, f, g⟩ := expand_events e r π
  have hq := sub_pos.mpr hp.1.2
  have sum : (root π * good π + r * other π) +
      e * (root π * (1 - good π) + r * (1 - other π)) =
        root π * branch e (good π) + r * branch e (other π) := by
    unfold branch
    ring
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change condition _ _ = _
    rw [a, b, condition, if_pos (add_pos ha hq), add_comm]
  · change condition _ _ = _
    rw [c, d, condition, sum, if_pos hy]
  · change condition _ _ = _
    rw [f, g, condition, zero_add, if_pos hz, zero_div]

end
end FrontierRL.Hindsight
namespace FrontierRL.Hindsight
open Filter State
open scoped Topology
noncomputable section

theorem fit_interior {e r : ℝ} (he : 0 ≤ e) (he' : e < 1) (hr : 0 < r)
    {π : Policy} (hp : interior π) (hv : Valid π) :
    interior (fit (world e) r π) := by
  obtain ⟨a, b, c, _⟩ := denom he he' hr hp
  obtain ⟨h, i, j⟩ := reduce he he' hr hp
  have hq := sub_pos.mpr hp.1.2
  have hx := add_pos hq a
  have hu := (fit_valid (world_kernel he he'.le) hr.le hv room false true).2
  unfold interior
  refine ⟨?_, ⟨?_, hu⟩, ?_⟩
  · rw [h]
    exact ⟨div_pos a hx, (div_lt_one hx).mpr (lt_add_of_pos_left _ hq)⟩
  · rw [i]
    exact div_pos b c
  · rw [j]
    norm_num

theorem train_interior {e r : ℝ} (he : 0 ≤ e) (he' : e < 1) (hr : 0 < r)
    (n : ℕ) : interior (train (world e) r n) := by
  induction n with
  | zero => norm_num [train, fair, interior, root, good, other]
  | succ n ih =>
    exact fit_interior he he' hr ih (train_valid (world_kernel he he'.le) hr.le n)

def qPath (e r : ℝ) (n : ℕ) : ℝ := root (train (world e) r n)
def pPath (e r : ℝ) (n : ℕ) : ℝ := good (train (world e) r n)
def bPath (e r : ℝ) (n : ℕ) : ℝ := other (train (world e) r n)

theorem route {e r : ℝ} (he : 0 ≤ e) (he' : e < 1) (hr : 0 < r) :
    Orbit e r (qPath e r) (pPath e r) (bPath e r) := by
  have h := train_interior he he' hr
  have hf (n : ℕ) := reduce he he' hr (h n)
  exact ⟨he, he', hr, rfl, rfl, rfl, fun n => (h n).1, fun n => (h n).2.1,
    fun n => (hf n).2.2, fun n => (hf n).1, fun n => (hf n).2.1⟩

end
end FrontierRL.Hindsight
namespace FrontierRL.Hindsight
open Filter State
open scoped Topology
noncomputable section

-- The initial law is a mixture of the two commands, in the ratio 1:r.
def initial (r : ℝ) (s : State) (l g : Bool) : ℝ :=
  ((if s = start ∧ l = true ∧ g = true then 1 else 0) +
   (if s = room ∧ l = false ∧ g = false then r else 0)) / (1+r)

-- Normalized visit counts at positive remaining horizons and normalized
-- all-segment counts have different totals, (2+r)/(1+r) and (3+r)/(1+r).
def visitation (K : Dynamics) (r : ℝ) (π : Policy) (s : State) (l g : Bool) : ℝ :=
  ((1+r) * initial r s l g +
    if l = false ∧ g = true then act (root π) (fun a => row K start a s) else 0) / (2+r)

def labelMass (K : Dynamics) (r : ℝ) (π : Policy) (s : State) (l g : Bool) : ℝ :=
  (mass K r π s l g true + mass K r π s l g false) / (3+r)

def critical (K : Dynamics) (r : ℝ) (s : State) (l g : Bool) : Prop :=
  0 < visitation K r fair s l g ∧ 0 < labelMass K r fair s l g

theorem full_initialization : ∀ s l g, 0 < fair s l g ∧ fair s l g < 1 := by
  intro s l g
  norm_num [fair]

theorem total_segments {K : Dynamics} (hk : kernel K) (r : ℝ) (π : Policy) :
    segments K r π (fun _ _ _ _ => 1) = 3+r := by
  have kw (x : State) (a : Bool) (c : ℝ) : K x a (fun _ => c) = c := by
    rw [(hk x a).2.2, ← Finset.sum_mul, (hk x a).2.1, one_mul]
  have aw (p c : ℝ) : act p (fun _ => c) = c := by unfold act; ring
  simp only [segments, kw, aw]
  ring

theorem support {r : ℝ} (hr : 0 < r) :
    initial r room false true = 0 ∧ critical (world 0) r room false true ∧
    critical (world 0) r start true true := by
  have hroot : 0 < visitation (world 0) r fair start true true := by
    simp [visitation, initial, ne_of_gt (show 0 < 1+r by positivity)]
    positivity
  have hx : 0 < visitation (world 0) r fair room false true := by
    simp [visitation, initial, act, root, fair, row, world]
    positivity
  obtain ⟨a, b, c, d, _, _⟩ := expand_events 0 r fair
  refine ⟨by simp [initial], ⟨hx, ?_⟩, ⟨hroot, ?_⟩⟩
  · rw [labelMass, c, d]
    norm_num [root, good, other, fair]
    positivity
  · rw [labelMass, a, b]
    norm_num [root, good, branch, fair]
    positivity

def terminal (g : Bool) (z : State) : ℝ := if goal z = g then 1 else 0

-- Force the first action, then follow π until the requested horizon.
def after (K : Dynamics) (s : State) (l g a : Bool) (π : Policy) : ℝ :=
  if l then
    K s a (fun y => act (π y false g) (fun b => K y b (terminal g)))
  else K s a (terminal g)

def best (K : Dynamics) (s : State) (l g : Bool) : Set Bool :=
  {a | ∃ π : Policy, Valid π ∧ ∀ b σ, Valid σ → after K s l g b σ ≤ after K s l g a π}

open scoped Classical in
def optimalMass (K : Dynamics) (s : State) (l g : Bool) (π : Policy) : ℝ :=
  act (π s l g) (fun a => if a ∈ best K s l g then 1 else 0)

theorem all_one : Valid (1 : Policy) := fun _ _ _ => ⟨zero_le_one, le_rfl⟩

theorem best_room : best (world 0) room false true = {true} := by
  ext a
  cases a with
  | false =>
    simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
    rintro ⟨π, _, h⟩
    have hf := h true 1 all_one
    norm_num [after, world, goal, terminal] at hf
  | true =>
    refine iff_of_true ⟨1, all_one, ?_⟩ (by simp)
    intro b σ _
    cases b <;> norm_num [after, world, goal, terminal]

theorem best_start : best (world 0) start true true = Set.univ := by
  ext a
  refine iff_of_true ⟨1, all_one, ?_⟩ (Set.mem_univ a)
  intro b σ hσ
  have h := (hσ room false true).2
  cases a <;> cases b <;> norm_num [after, world, goal, terminal, act, h]

theorem mass_optimal (π : Policy) : optimalMass (world 0) room false true π = good π := by
  simp [optimalMass, best_room, act, good]

end
end FrontierRL.Hindsight
namespace FrontierRL.Hindsight
open Filter
open scoped Topology

namespace Orbit
variable {e r : ℝ} {q p b : ℕ → ℝ} (h : Orbit e r q p b)
include h

private theorem branch_positive (n : ℕ) : 0 < branch e (p n) := by
  unfold branch
  have positive : 0 < (1 - e) * p n := mul_pos (by linarith [h.e1]) (h.p_mem n).1
  linarith [h.e0]

private theorem branch_ge_p (n : ℕ) : p n ≤ branch e (p n) := by
  unfold branch
  nlinarith [mul_nonneg h.e0 (sub_nonneg.mpr (h.p_mem n).2)]

private theorem odds_update (n : ℕ) : odds (q (n+1)) = odds (q n) * branch e (p n) := by
  have hgap : 0 < 1 - q n := by linarith [(h.q_mem n).2]
  have hden : 0 < 1 - q n + q n * branch e (p n) :=
    add_pos hgap (mul_pos (h.q_mem n).1 (h.branch_positive n))
  have hrest : 1 - q n * branch e (p n) / (1 - q n + q n * branch e (p n)) =
      (1 - q n) / (1 - q n + q n * branch e (p n)) := by
    field_simp [hden.ne']; ring
  unfold odds
  rw [h.q_step, hrest]
  field_simp [hgap.ne', hden.ne']

private theorem q_le_odds (n : ℕ) : q n ≤ odds (q n) := by
  unfold odds
  have hgap : 0 < 1 - q n := by linarith [(h.q_mem n).2]
  apply (le_div_iff₀ hgap).2
  nlinarith [sq_nonneg (q n)]

private theorem late_p_bound (he : 0 < e) (n : ℕ) :
    p (n+1+1) ≤ 1 / (1 + r * e) := by
  have hproduct : q (n+1) * p (n+1) ≤ 1 := calc
    q (n+1) * p (n+1) ≤ q (n+1) * 1 :=
      mul_le_mul_of_nonneg_left (h.p_mem (n+1)).2 (h.q_mem (n+1)).1.le
    _ ≤ 1 := by simpa using (h.q_mem (n+1)).2.le
  have hpositive : 0 < r * e := mul_pos h.r0 he
  have hden : 0 < q (n+1) * branch e (p (n+1)) + r * e :=
    add_pos (mul_pos (h.q_mem (n+1)).1 (h.branch_positive (n+1))) hpositive
  rw [h.p_step, h.b_step]
  simp only [branch, mul_zero, add_zero]
  change q (n+1) * p (n+1) / (q (n+1) * branch e (p (n+1)) + r * e) ≤ _
  apply (div_le_div_iff₀ hden (by linarith : 0 < 1 + r * e)).2
  have hlarge : q (n+1) * p (n+1) ≤ q (n+1) * branch e (p (n+1)) :=
    mul_le_mul_of_nonneg_left (h.branch_ge_p (n+1)) (h.q_mem (n+1)).1.le
  calc
    q (n+1) * p (n+1) * (1 + r * e) ≤ q (n+1) * p (n+1) + r * e := by
      have hc := mul_le_mul_of_nonneg_right hproduct hpositive.le
      linarith only [hc, show q (n+1) * p (n+1) * (1 + r*e) =
        q (n+1) * p (n+1) + q (n+1) * p (n+1) * (r * e) by ring]
    _ ≤ 1 * (q (n+1) * branch e (p (n+1)) + r * e) := by linarith

private theorem p_le_q_div (he : 0 < e) (n : ℕ) :
    p (n+1+1) ≤ q (n+1) / (r * e) := by
  have hpositive : 0 < r * e := mul_pos h.r0 he
  have hterm : 0 < q (n+1) * branch e (p (n+1)) :=
    mul_pos (h.q_mem (n+1)).1 (h.branch_positive (n+1))
  rw [h.p_step, h.b_step]
  simp only [branch, mul_zero, add_zero]
  change q (n+1) * p (n+1) / (q (n+1) * branch e (p (n+1)) + r * e) ≤ _
  apply (div_le_div_iff₀ (add_pos hterm hpositive) hpositive).2
  calc
    q (n+1) * p (n+1) * (r * e) ≤ q (n+1) * 1 * (r * e) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.p_mem (n+1)).2 (h.q_mem (n+1)).1.le) hpositive.le
    _ ≤ q (n+1) * (q (n+1) * branch e (p (n+1)) + r * e) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (by linarith) (h.q_mem (n+1)).1.le

theorem positive_noise (he : 0 < e) : Tendsto q atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) := by
  let c := branch e (1 / (1 + r * e))
  have hre : 0 < r * e := mul_pos h.r0 he
  have hc_nonneg : 0 ≤ c := by
    unfold c branch
    exact add_nonneg h.e0 (mul_nonneg (by linarith [h.e1]) (by positivity))
  have hc_lt : c < 1 := by
    have hreciprocal : 1 / (1 + r * e) < 1 := (div_lt_iff₀ (by linarith)).2 (by linarith)
    unfold c branch
    nlinarith [mul_pos (sub_pos.mpr h.e1) (sub_pos.mpr hreciprocal)]
  have hc_bound (n : ℕ) : branch e (p (n+2)) ≤ c := by
    unfold c branch
    exact add_le_add_left (mul_le_mul_of_nonneg_left (h.late_p_bound he n)
      (sub_nonneg.mpr h.e1.le)) e
  have hgeo (n : ℕ) : odds (q (n+2)) ≤ odds (q 2) * c^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hu : 0 ≤ odds (q (n+2)) := by
        exact (h.q_mem (n+2)).1.le.trans (h.q_le_odds (n+2))
      calc
        odds (q (n+1+2)) = odds (q (n+2)) * branch e (p (n+2)) := h.odds_update (n+2)
        _ ≤ odds (q (n+2)) * c := mul_le_mul_of_nonneg_left (hc_bound n) hu
        _ ≤ odds (q 2) * c^n * c := mul_le_mul_of_nonneg_right ih hc_nonneg
        _ = odds (q 2) * c^(n+1) := by rw [pow_succ, mul_assoc]
  have hpower := tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt
  have hgeotend : Tendsto (fun n => odds (q 2) * c^n) atTop (𝓝 0) := by
    simpa using hpower.const_mul (odds (q 2))
  have hqtend : Tendsto q atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 2).1 <|
    squeeze_zero (fun n => (h.q_mem (n+2)).1.le)
      (fun n => (h.q_le_odds (n+2)).trans (hgeo n)) hgeotend
  refine ⟨hqtend, (tendsto_add_atTop_iff_nat 2).1 ?_⟩
  have hshift := (tendsto_add_atTop_iff_nat 1).2 hqtend
  have hupper : Tendsto (fun n => q (n+1) / (r * e)) atTop (𝓝 0) := by
    simpa using hshift.div (tendsto_const_nhds (x := r * e)) hre.ne'
  exact squeeze_zero (fun n => (h.p_mem (n+2)).1.le) (h.p_le_q_div he) hupper

theorem no_noise (he : e = 0) (n : ℕ) : q (n+1) = 1/3 ∧ p (n+1) = 1 := by
  subst e
  induction n with
  | zero =>
    constructor
    · rw [h.q_step, h.q0, h.p0]
      norm_num [branch]
    · rw [h.p_step, h.q0, h.p0, h.b0]
      simp only [branch, zero_add, sub_zero, one_mul]
      have hr := h.r0
      exact div_self (by positivity)
  | succ n ih =>
    constructor
    · rw [h.q_step, ih.1, ih.2]
      norm_num [branch]
    · rw [h.p_step, ih.1, ih.2, h.b_step]
      norm_num [branch]

omit h

private theorem branch_tendsto {es f : ℕ → ℝ} {a : ℝ}
    (he : Tendsto es atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun i => branch (es i) (f i)) atTop (𝓝 a) := by
  simpa [branch] using he.add ((he.const_sub 1).mul hf)

private theorem step_tendsto {es : ℕ → ℝ} {qs ps bs : ℕ → ℕ → ℝ} {r x y z : ℝ}
    (orbits : ∀ i, Orbit (es i) r (qs i) (ps i) (bs i))
    (he : Tendsto es atTop (𝓝 0)) (n : ℕ)
    (hq : Tendsto (fun i => qs i n) atTop (𝓝 x))
    (hp : Tendsto (fun i => ps i n) atTop (𝓝 y))
    (hb : Tendsto (fun i => bs i n) atTop (𝓝 z))
    (hdenq : 1 - x + x*y ≠ 0) (hdenp : x*y + r*z ≠ 0) :
    Tendsto (fun i => qs i (n+1)) atTop (𝓝 (x*y/(1-x+x*y))) ∧
      Tendsto (fun i => ps i (n+1)) atTop (𝓝 1) := by
  have ht := branch_tendsto he hp
  have htb := branch_tendsto he hb
  have hq' := (hq.mul ht).div ((hq.const_sub 1).add (hq.mul ht)) hdenq
  have hp' := ((hq.mul hp).add (hb.const_mul r)).div
    ((hq.mul ht).add (htb.const_mul r)) hdenp
  constructor
  · refine hq'.congr' (Eventually.of_forall fun i => ?_)
    exact (orbits i).q_step n |>.symm
  · rw [div_self hdenp] at hp'
    refine hp'.congr' (Eventually.of_forall fun i => ?_)
    exact (orbits i).p_step n |>.symm

theorem fixed_iteration {es : ℕ → ℝ} {qs ps bs : ℕ → ℕ → ℝ} {r : ℝ}
    (orbits : ∀ i, Orbit (es i) r (qs i) (ps i) (bs i))
    (he : Tendsto es atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun i => qs i (n+1)) atTop (𝓝 (1/3)) ∧
      Tendsto (fun i => ps i (n+1)) atTop (𝓝 1) := by
  induction n with
  | zero =>
    have hq : Tendsto (fun i => qs i 0) atTop (𝓝 (1/2)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun i => (orbits i).q0.symm)
    have hp : Tendsto (fun i => ps i 0) atTop (𝓝 (1/2)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun i => (orbits i).p0.symm)
    have hb : Tendsto (fun i => bs i 0) atTop (𝓝 (1/2)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun i => (orbits i).b0.symm)
    have hden : (1/2 : ℝ)*(1/2) + r*(1/2) ≠ 0 := by
      have hr := (orbits 0).r0
      positivity
    convert step_tendsto orbits he 0 hq hp hb (by norm_num) hden using 1; norm_num
  | succ n ih =>
    have hb : Tendsto (fun i => bs i (n+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun i => ((orbits i).b_step n).symm)
    convert step_tendsto orbits he (n+1) ih.1 ih.2 hb (by norm_num) (by norm_num) using 1; norm_num

end Orbit
end FrontierRL.Hindsight
namespace FrontierRL.Hindsight
open Filter State
open scoped Topology
noncomputable section

-- Full-policy subsequential limits, including every unused command.
def cluster (K : Dynamics) (r : ℝ) (π : Policy) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (train K r ∘ φ) atTop (𝓝 π)

def limitMasses (K : Dynamics) (r : ℝ) : Set ℝ :=
  {x | ∃ π, cluster K r π ∧ optimalMass (world 0) room false true π = x}

theorem cluster_exists {K : Dynamics} (hk : kernel K) {r : ℝ} (hr : 0 < r) :
    ∃ π, Valid π ∧ cluster K r π := by
  have h (n : ℕ) : train K r n ∈ Set.Icc (0 : Policy) 1 :=
    ⟨fun s l g => (train_valid hk hr.le n s l g).1,
     fun s l g => (train_valid hk hr.le n s l g).2⟩
  obtain ⟨π, hp, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq h
  exact ⟨π, fun s l g => ⟨hp.1 s l g, hp.2 s l g⟩, φ, hφ, hlim⟩

theorem singleton_limits {e r x : ℝ} (he : 0 ≤ e) (he' : e < 1) (hr : 0 < r)
    (hx : Tendsto (pPath e r) atTop (𝓝 x)) :
    limitMasses (world e) r = {x} := by
  have unique (π : Policy) (hp : cluster (world e) r π) :
      optimalMass (world 0) room false true π = x := by
    obtain ⟨φ, hφ, h⟩ := hp
    rw [mass_optimal]
    have hroom := tendsto_pi_nhds.mp h room
    have hcmd := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hroom false) true
    exact tendsto_nhds_unique hcmd (hx.comp hφ.tendsto_atTop)
  ext z
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨π, hπ, rfl⟩
    exact unique π hπ
  · rintro rfl
    obtain ⟨π, _, hπ⟩ := cluster_exists (world_kernel he he'.le) hr
    exact ⟨π, hπ, unique π hπ⟩

theorem limits_zero {e r : ℝ} (he : 0 < e) (he' : e < 1) (hr : 0 < r) :
    limitMasses (world e) r = {0} :=
  singleton_limits he.le he' hr ((route he.le he' hr).positive_noise he).2

theorem limits_one {r : ℝ} (hr : 0 < r) : limitMasses (world 0) r = {1} := by
  apply singleton_limits le_rfl zero_lt_one hr
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact ((route le_rfl zero_lt_one hr).no_noise rfl m).2.symm

-- A finite maximum of the row one-norms is below δ exactly when
-- all rows are below δ. Require a strictly positive change as well.
def nearby (δ : ℝ) (K : Dynamics) : Prop := kernel K ∧
    (∀ s a, rowChange K (world 0) s a < δ) ∧ (∃ s a, 0 < rowChange K (world 0) s a)

def stable (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ K : Dynamics, nearby δ K →
    |sInf (limitMasses K r) - 1| < ε

theorem arbitrarily_close {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ) :
    ∃ K, nearby δ K ∧ limitMasses K r = {0} ∧ sInf (limitMasses K r) = 0 := by
  let e := min (δ / 4) (1 / 2)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have he' : e < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ : 2*e < δ := by linarith [show e ≤ δ/4 from min_le_left _ _]
  have hs := limits_zero he he' hr
  refine ⟨world e, ⟨world_kernel he.le he'.le, ?_, ?_⟩, hs, by rw [hs, csInf_singleton]⟩
  · intro s a
    rw [distance he.le]
    split <;> assumption
  · exact ⟨room, false, by rw [distance he.le, if_pos ⟨rfl, rfl⟩]; positivity⟩

theorem unstable {r : ℝ} (hr : 0 < r) : ¬ stable r := by
  intro h
  obtain ⟨δ, hd, hδ⟩ := h (1/2) (by norm_num)
  obtain ⟨K, hk, _, hz⟩ := arbitrarily_close hr hd
  have hbad := hδ K hk
  rw [hz] at hbad
  norm_num at hbad

end
end FrontierRL.Hindsight
namespace FrontierRL.Hindsight
open Filter State
open scoped Topology
noncomputable section

-- Evaluate goals under the original reset distribution, without relabeling.
def score (K : Dynamics) (r : ℝ) (π : Policy) : ℝ :=
  (act (root π) (fun a => after K start true true a π) +
   r * act (other π) (fun b => after K room false false b π)) / (1+r)

def optimum (e r : ℝ) : ℝ := (1 + r * (1 - e)) / (1 + r)

theorem score_gap (e r : ℝ) (π : Policy) :
    optimum e r - score (world e) r π =
    ((1-e) * (root π * (1 - good π) + r * other π)) / (1+r) := by
  unfold optimum score
  rw [← sub_div]
  congr 1
  simp [after, act, world, terminal, goal, good]
  ring

theorem optimal_score {e r : ℝ} (he : e < 1) (hr : 0 < r) :
    IsGreatest {x | ∃ π, Valid π ∧ score (world e) r π = x} (optimum e r) := by
  constructor
  · refine ⟨0, fun _ _ _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    have h := score_gap e r 0
    simp [root, other] at h
    exact (sub_eq_zero.mp h).symm
  · rintro x ⟨π, hp, rfl⟩
    apply sub_nonneg.mp
    rw [score_gap]
    have hq : 0 ≤ root π := (hp start true true).1
    have hb : 0 ≤ other π := (hp room false false).1
    have hg : 0 ≤ 1 - good π := sub_nonneg.mpr (hp room false true).2
    have h := sub_pos.mpr he
    positivity

theorem trained_score {e r : ℝ} (he : 0 ≤ e) (he' : e < 1) (hr : 0 < r) :
    Tendsto (fun n => score (world e) r (train (world e) r n)) atTop (𝓝 (optimum e r)) := by
  have h := route he he' hr
  have hb : Tendsto (bPath e r) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (h.b_step m).symm
  have hz : Tendsto (fun n => qPath e r n * (1 - pPath e r n)) atTop (𝓝 0) := by
    rcases he.eq_or_lt with h0 | h0
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [(h.no_noise h0.symm m).2, sub_self, mul_zero]
    · obtain ⟨hq, hp⟩ := h.positive_noise h0
      simpa using hq.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hp)
  have hgap := ((hz.add (hb.const_mul r)).const_mul (1-e)).div_const (1+r)
  have hscore := (tendsto_const_nhds (x := optimum e r)).sub hgap
  simp only [mul_zero, add_zero, zero_div, sub_zero] at hscore
  apply hscore.congr'
  filter_upwards with n
  unfold qPath pPath bPath
  rw [← score_gap, sub_sub_cancel]

end
end FrontierRL.Hindsight
namespace FrontierRL.Hindsight.Timing

noncomputable section

variable {e r : ℝ} {q p b : ℕ → ℝ}

def u (q : ℕ → ℝ) (n : ℕ) : ℝ := odds (q n)
def d (q : ℕ → ℝ) (n : ℕ) : ℝ := u q n - u q (n+1)

private theorem branch_le (h : Orbit e r q p b) (n : ℕ) : branch e (p n) ≤ 1 := by
  unfold branch
  nlinarith [mul_nonneg (sub_nonneg.mpr h.e1.le) (sub_nonneg.mpr (h.p_mem n).2)]

private theorem branch_pos (h : Orbit e r q p b) (n : ℕ) : 0 < branch e (p n) := by
  unfold branch
  exact add_pos_of_nonneg_of_pos h.e0 (mul_pos (sub_pos.mpr h.e1) (h.p_mem n).1)

theorem u_pos (h : Orbit e r q p b) (n : ℕ) : 0 < u q n :=
  div_pos (h.q_mem n).1 (sub_pos.mpr (h.q_mem n).2)

theorem u_step (h : Orbit e r q p b) (n : ℕ) :
    u q (n+1) = u q n * branch e (p n) := by
  have hden : 0 < 1 - q n + q n * branch e (p n) :=
    add_pos (sub_pos.mpr (h.q_mem n).2) (mul_pos (h.q_mem n).1 (branch_pos h n))
  have hsub : 1 - q n ≠ 0 := (sub_pos.mpr (h.q_mem n).2).ne'
  have hsub' : 1 - q n * branch e (p n) / (1 - q n + q n * branch e (p n)) ≠ 0 := by
    rw [← h.q_step n]
    exact (sub_pos.mpr (h.q_mem (n+1)).2).ne'
  unfold u odds
  rw [h.q_step n]
  field_simp [hden.ne', hsub, hsub']
  ring

theorem u_one (h : Orbit e r q p b) : u q 1 = (1+e)/2 := by
  rw [u_step h 0]
  unfold u odds branch
  rw [h.q0, h.p0]
  norm_num
  ring

private theorem p_one (h : Orbit e r q p b) : p 1 = 1 / (1+e) := by
  have hpos : 0 < 1+e := by linarith [h.e0]
  have hsum : 0 < (1/2 : ℝ) + r := by linarith [h.r0]
  rw [h.p_step 0, h.q0, h.p0, h.b0]
  unfold branch
  have hd : 0 < (1/2 : ℝ) * (e + (1-e)*(1/2)) + r * (e + (1-e)*(1/2)) := by
    have he : 0 < e + (1-e)*(1/2 : ℝ) := by linarith [h.e0]
    exact add_pos (mul_pos (by norm_num) he) (mul_pos h.r0 he)
  rw [div_eq_div_iff hd.ne' hpos.ne']
  ring

theorem u_antitone (h : Orbit e r q p b) : Antitone (u q) :=
  antitone_nat_of_succ_le fun n => by
    rw [u_step h n]
    nlinarith [mul_nonneg (u_pos h n).le (sub_nonneg.mpr (branch_le h n))]

theorem u_le_one (h : Orbit e r q p b) (n : ℕ) (hn : 1 ≤ n) : u q n ≤ 1 := by
  have hm := u_antitone h hn
  rw [u_one h] at hm
  linarith [h.e1]

theorem d_eq (h : Orbit e r q p b) (n : ℕ) :
    d q n = (1-e) * u q n * (1-p n) := by
  unfold d
  rw [u_step h n]
  unfold branch
  ring

theorem d_one (h : Orbit e r q p b) : d q 1 = e*(1-e)/2 := by
  have hpos : 0 < 1+e := by linarith [h.e0]
  rw [d_eq h 1, u_one h, p_one h]
  field_simp [hpos.ne']
  ring

theorem d_nonneg (h : Orbit e r q p b) (n : ℕ) : 0 ≤ d q n :=
  sub_nonneg.mpr (u_antitone h (Nat.le_succ n))

private theorem b_zero (h : Orbit e r q p b) (n : ℕ) (hn : 1 ≤ n) : b n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact h.b_step k

private theorem p_formula (h : Orbit e r q p b) (he : 0 < e) (n : ℕ) (hn : 1 ≤ n) :
    p (n+1) = u q n * p n / (u q (n+1)+r*e*(1+u q n)) := by
  have hq : 0 < 1 - q n := sub_pos.mpr (h.q_mem n).2
  have hden : 0 < q n * branch e (p n) + r*e :=
    add_pos (mul_pos (h.q_mem n).1 (branch_pos h n)) (mul_pos h.r0 he)
  have hu : 0 < u q (n+1)+r*e*(1+u q n) := by
    have up := u_pos h n
    exact add_pos (u_pos h (n+1)) (mul_pos (mul_pos h.r0 he) (by linarith))
  rw [h.p_step n, b_zero h n hn]
  simp only [mul_zero, add_zero, branch]
  rw [u_step h n]
  unfold u odds branch
  field_simp [hq.ne']
  ring

theorem d_rec (h : Orbit e r q p b) (he : 0 < e) (n : ℕ) (hn : 1 ≤ n) :
    d q (n+1) = e*(d q n + r*(1-e)*(1+u q n))*u q (n+1)/
      (u q (n+1)+r*e*(1+u q n)) := by
  have hpos : 0 < u q (n+1)+r*e*(1+u q n) := by
    have up := u_pos h n
    exact add_pos (u_pos h (n+1)) (mul_pos (mul_pos h.r0 he) (by linarith))
  rw [d_eq h (n+1), p_formula h he n hn]
  apply (eq_div_iff hpos.ne').mpr
  have hinner : (1 - u q n * p n / (u q (n+1)+r*e*(1+u q n))) *
      (u q (n+1)+r*e*(1+u q n)) = (u q (n+1)+r*e*(1+u q n))-u q n*p n := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
  rw [mul_assoc ((1-e)*u q (n+1)), hinner]
  have hs := u_step h n
  unfold branch at hs
  have hd := d_eq h n
  -- Only the one-step equation and the representation of the current decrement are needed.
  linear_combination (1-e)*u q (n+1)*(hs) - e*u q (n+1)*(hd)

theorem d_le (h : Orbit e r q p b) (he : 0 < e) (n : ℕ) (hn : 1 ≤ n) :
    d q n ≤ (1+2*r)*e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  cases k with
  | zero =>
    change d q 1 ≤ (1+2*r)*e
    rw [d_one h]
    nlinarith [sq_nonneg e, mul_nonneg h.r0.le h.e0]
  | succ k =>
    have hk : 1 ≤ k+1 := by omega
    have hu := u_pos h (k+1+1)
    have hw := u_pos h (k+1)
    have hw1 := u_le_one h (k+1) hk
    have hd : d q (k+1) ≤ 1 := by
      unfold d
      linarith
    have hd0 := d_nonneg h (k+1)
    have hr := h.r0
    have he1 := h.e1
    have hepos : 0 < 1-e := sub_pos.mpr he1
    have hA : 0 ≤ r*e*(1+u q (k+1)) := by positivity
    have hB : 0 ≤ r*(1-e)*(1+u q (k+1)) := by positivity
    have hB1 : r*(1-e)*(1+u q (k+1)) ≤ 2*r := by
      calc
        r*(1-e)*(1+u q (k+1)) ≤ r*1*(1+u q (k+1)) := by gcongr; linarith
        _ ≤ 2*r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hw1)]
    rw [d_rec h he (k+1) hk]
    calc
      _ ≤ e*(d q (k+1) + r*(1-e)*(1+u q (k+1))) := by
        apply (div_le_iff₀ (by linarith : 0 < u q (k+1+1)+r*e*(1+u q (k+1)))).mpr
        nlinarith [mul_nonneg (mul_nonneg he.le (add_nonneg hd0 hB)) hA]
      _ ≤ (1+2*r)*e := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr (add_le_add hd hB1))]

theorem d_lower (h : Orbit e r q p b) (he : 0 < e) (n : ℕ) (hn : 2 ≤ n) :
    e*r*(1-e)*u q n/(u q n+r*e) ≤ d q n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk : 1 ≤ k := by omega
  have hu := u_pos h (k+1)
  have hw := u_pos h k
  have hr := h.r0
  have he1 := h.e1
  have hepos : 0 < 1-e := sub_pos.mpr he1
  have hd := d_nonneg h k
  have ha : 0 ≤ e*r*(1-e)*u q (k+1) := by positivity
  have hb : 0 < u q (k+1)+r*e := by positivity
  have hc : 0 < u q (k+1)+r*e*(1+u q k) := by positivity
  rw [d_rec h he k hk]
  calc
    _ ≤ e*r*(1-e)*(1+u q k)*u q (k+1)/(u q (k+1)+r*e*(1+u q k)) := by
      apply (div_le_div_iff₀ hb hc).mpr
      have hprod := mul_nonneg ha (mul_nonneg hw.le hu.le)
      nlinarith [hprod]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hc hc).mpr
      have hprod := mul_nonneg (mul_nonneg he.le hd) (mul_nonneg hu.le hc.le)
      nlinarith [hprod]

theorem p_upper (h : Orbit e r q p b) (he : 0 < e) (n : ℕ) (hn : 1 ≤ n) :
    p (n+1) ≤ u q n/(r*e) := by
  have hw := u_pos h n
  have hu := u_pos h (n+1)
  have hr := h.r0
  have hp := h.p_mem n
  have hre : 0 < r*e := mul_pos hr he
  have hd : 0 < u q (n+1)+r*e*(1+u q n) := by positivity
  rw [p_formula h he n hn]
  calc
    _ ≤ u q n/(u q (n+1)+r*e*(1+u q n)) := by
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hw.le (sub_nonneg.mpr hp.2)]) hd.le
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left hw.le hre
      nlinarith [mul_nonneg hre.le hw.le]

theorem d_error (h : Orbit e r q p b) (he : 0 < e) (n : ℕ) (hn : 2 ≤ n)
    (η : ℝ) (hη : 0 < η) (hu : η ≤ u q n) :
    |d q n-r*e*(1+u q n)| ≤ ((1+r)*(1+2*r)+2*r+4*r*r/η)*e^2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk : 1 ≤ k := by omega
  have hw := u_pos h k
  have hw1 := u_le_one h k hk
  have hv := u_pos h (k+1)
  have hr := h.r0
  have hd0 := d_nonneg h k
  have hd := d_le h he k hk
  let D := u q (k+1)+r*e*(1+u q k)
  let A := u q (k+1)/D
  let B := r*e*(1+u q k)/D
  have hD : 0 < D := by dsimp [D]; positivity
  have hηD : η ≤ D := by
    have hn' : 0 ≤ r*e*(1+u q k) := by positivity
    dsimp [D]
    linarith
  have hA0 : 0 ≤ A := div_nonneg hv.le hD.le
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hsum : A+B = 1 := by
    dsimp only [A, B]
    rw [← add_div]
    change D/D = 1
    exact div_self hD.ne'
  have hA1 : A ≤ 1 := by linarith
  have hB1 : B ≤ 2*r*e/η := by
    calc
      B ≤ 2*r*e/D := by
        dsimp only [B]
        apply div_le_div_of_nonneg_right _ hD.le
        have hm := mul_le_mul_of_nonneg_left (show 1+u q k ≤ 2 by linarith) (mul_nonneg hr.le he.le)
        nlinarith
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hη hηD
  have hfirst : d q (k+1) = e*(d q k+r*(1-e)*(1+u q k))*A := by
    rw [d_rec h he k hk]
    dsimp only [A, D]
    ring
  have hdiff : d q k = u q k - u q (k+1) := rfl
  have hidentity : d q (k+1)-r*e*(1+u q (k+1)) =
      e*d q k*A + r*e*d q k-r*e^2*(1+u q k)*A-r*e*(1+u q k)*B := by
    rw [hfirst]
    linear_combination r*e*(1+u q k)*hsum-r*e*hdiff
  have ht10 : 0 ≤ e*d q k*A := by positivity
  have ht20 : 0 ≤ r*e*d q k := by positivity
  have ht30 : 0 ≤ r*e^2*(1+u q k)*A := by positivity
  have ht40 : 0 ≤ r*e*(1+u q k)*B := by positivity
  have ht1 : e*d q k*A ≤ (1+2*r)*e^2 := calc
    _ ≤ e*d q k*1 := mul_le_mul_of_nonneg_left hA1 (mul_nonneg he.le hd0)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hd he.le]
  have ht2 : r*e*d q k ≤ r*(1+2*r)*e^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hr.le he.le)]
  have ht3 : r*e^2*(1+u q k)*A ≤ 2*r*e^2 := calc
    _ ≤ r*e^2*(1+u q k)*1 := mul_le_mul_of_nonneg_left hA1 (by positivity)
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left (show 1+u q k ≤ 2 by linarith)
        (mul_nonneg hr.le (sq_nonneg e))
      nlinarith only [hm]
  have ht4 : r*e*(1+u q k)*B ≤ (4*r*r/η)*e^2 := calc
    _ ≤ (r*e*2)*(2*r*e/η) := by
      gcongr
      linarith
    _ = _ := by ring
  have hs1 : 0 ≤ (1+r)*(1+2*r)*e^2 := by positivity
  have hs2 : 0 ≤ 2*r*e^2 := by positivity
  have hs3 : 0 ≤ (4*r*r/η)*e^2 := by positivity
  rw [hidentity, abs_le]
  constructor <;> nlinarith only [ht10, ht20, ht30, ht40, ht1, ht2, ht3, ht4, hs1, hs2, hs3]

end
end FrontierRL.Hindsight.Timing
namespace FrontierRL.Hindsight
open Filter State
open scoped Topology
noncomputable section

open Timing

-- Every post-update reset score is within 2e of optimal, uniformly
-- over the update count, even when the local error is nearly one.
theorem uniformly_near {e r : ℝ} (he : 0 < e) (he' : e < 1) (hr : 0 < r)
    (n : ℕ) (hn : 1 ≤ n) :
    optimum e r - score (world e) r (train (world e) r n) ≤ (1+2*r)*e / (1+r) := by
  have h := route he.le he' hr
  have hb : bPath e r n = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact h.b_step m
  have hq : qPath e r n ≤ u (qPath e r) n :=
    (le_div_iff₀ (sub_pos.mpr (h.q_mem n).2)).2 (by nlinarith [sq_nonneg (qPath e r n)])
  rw [score_gap]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change (1-e) * (qPath e r n * (1-pPath e r n) + r * bPath e r n) ≤ _
  rw [hb, mul_zero, add_zero, ← mul_assoc]
  refine le_trans ?_ (d_le h he n hn)
  rw [d_eq h n]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr he'.le))
    (sub_nonneg.mpr (h.p_mem n).2)

def localSuccess (e : ℝ) (π : Policy) : ℝ :=
  act (good π) (fun b => after (world e) room false true b π)

theorem success_formula (e : ℝ) (π : Policy) :
    localSuccess e π = branch e (good π) := by
  simp [localSuccess, act, after, world, goal, terminal, branch]
  ring

theorem local_optimum {e : ℝ} (he : e < 1) :
    IsGreatest {x | ∃ π, Valid π ∧ localSuccess e π = x} 1 := by
  refine ⟨⟨1, all_one, ?_⟩, ?_⟩
  · simp [success_formula, branch, good]
  · rintro x ⟨π, hp, rfl⟩
    rw [success_formula, branch]
    have h : good π ≤ 1 := (hp room false true).2
    nlinarith [mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr h)]

theorem local_limit {e r : ℝ} (he : 0 < e) (he' : e < 1) (hr : 0 < r) :
    Tendsto (fun n => localSuccess e (train (world e) r n)) atTop (𝓝 e) := by
  have h := ((route he.le he' hr).positive_noise he).2
  simp only [success_formula, branch]
  simpa [pPath] using (tendsto_const_nhds (x := e)).add (h.const_mul (1-e))

end
end FrontierRL.Hindsight
namespace FrontierRL.Hindsight.Approx
open Filter
open scoped Topology
noncomputable section

private theorem clip_lipschitz (x y η : ℝ) :
    |max x η - max y η| ≤ |x-y| := by
  rcases le_total x η with hx | hx <;> rcases le_total y η with hy | hy
  · rw [max_eq_right hx, max_eq_right hy, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right hx, max_eq_left hy]
    rw [abs_of_nonpos (by linarith : η-y ≤ 0), abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy]
    rw [abs_of_nonneg (by linarith : 0 ≤ x-η), abs_of_nonneg (by linarith : 0 ≤ x-y)]
    linarith
  · rw [max_eq_left hx, max_eq_left hy]

private theorem clip_comm (a η x : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hη : 0 ≤ η) :
    max (a*(1+max x η)-1) η = max (a*(1+x)-1) η := by
  rcases le_total η x with hx | hx
  · rw [max_eq_left hx]
  · have hb : a*(1+η) ≤ 1+η := by
      simpa using mul_le_mul_of_nonneg_right ha1 (show 0 ≤ 1+η by linarith)
    have hc : a*(1+x) ≤ a*(1+η) := mul_le_mul_of_nonneg_left (by linarith) ha
    rw [max_eq_right hx, max_eq_right (show a*(1+η)-1 ≤ η by linarith),
      max_eq_right (show a*(1+x)-1 ≤ η by linarith)]

private theorem clip_contract (a η x y : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    |max (a*(1+x)-1) η - max (a*(1+y)-1) η| ≤ |x-y| := by
  calc
    _ ≤ |(a*(1+x)-1)-(a*(1+y)-1)| := clip_lipschitz _ _ _
    _ = a*|x-y| := by
      rw [show (a*(1+x)-1)-(a*(1+y)-1) = a*(x-y) by ring, abs_mul, abs_of_nonneg ha]
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_right ha1 (abs_nonneg (x-y))

private theorem clipped_step (r e η C : ℝ) (v w : ℝ) (hr : 0 ≤ r*e)
    (hη : 0 ≤ η) (hE : 0 ≤ C*e^2) (hmono : w ≤ v)
    (hstep : η ≤ v → |(v-w)-r*e*(1+v)| ≤ C*e^2) :
    |max w η - max ((1-r*e)*(1+max v η)-1) η| ≤ C*e^2 := by
  rcases le_total η v with hv | hv
  · rw [max_eq_left hv]
    calc
      _ ≤ |w-((1-r*e)*(1+v)-1)| := clip_lipschitz _ _ _
      _ = |(v-w)-r*e*(1+v)| := by
        rw [show w-((1-r*e)*(1+v)-1) = -((v-w)-r*e*(1+v)) by ring, abs_neg]
      _ ≤ _ := hstep hv
  · have hb : (1-r*e)*(1+η) ≤ 1+η := by
      have h : 1-r*e ≤ 1 := by linarith
      simpa using mul_le_mul_of_nonneg_right h (show 0 ≤ 1+η by linarith)
    rw [max_eq_right (hmono.trans hv), max_eq_right hv,
      max_eq_right (show (1-r*e)*(1+η)-1 ≤ η by linarith), sub_self, abs_zero]
    exact hE

private theorem approximation (r e η C : ℝ) (u : ℕ → ℝ) (hr : 0 ≤ r*e)
    (ha : 0 ≤ 1-r*e) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hmono : ∀ n, 2 ≤ n → u (n+1) ≤ u n)
    (hstep : ∀ n, 2 ≤ n → η ≤ u n →
      |(u n-u (n+1))-r*e*(1+u n)| ≤ C*e^2) :
    ∀ k : ℕ, |max (u (k+2)) η - max ((1+u 2)*(1-r*e)^k-1) η| ≤ (k:ℝ)*(C*e^2) := by
  let a := 1-r*e
  have ha0 : 0 ≤ a := ha
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hE : 0 ≤ C*e^2 := mul_nonneg hC (sq_nonneg e)
  intro k
  change |max (u (k+2)) η - max ((1+u 2)*a^k-1) η| ≤ (k:ℝ)*(C*e^2)
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : 2 ≤ k+2 := by omega
    have h1 := clipped_step r e η C (u (k+2)) (u (k+2+1)) hr hη hE
      (hmono _ hn) (hstep _ hn)
    change |max (u (k+2+1)) η - max (a*(1+max (u (k+2)) η)-1) η| ≤ C*e^2 at h1
    have h2 := clip_contract a η (max (u (k+2)) η)
      (max ((1+u 2)*a^k-1) η) ha0 ha1
    rw [clip_comm a η ((1+u 2)*a^k-1) ha0 ha1 hη] at h2
    have hv : a*(1+((1+u 2)*a^k-1))-1 = (1+u 2)*a^(k+1)-1 := by
      rw [pow_succ]
      ring
    rw [hv] at h2
    have h3 := abs_sub_le (max (u (k+2+1)) η)
      (max (a*(1+max (u (k+2)) η)-1) η)
      (max ((1+u 2)*a^(k+1)-1) η)
    have h4 : |max (u (k+2+1)) η - max ((1+u 2)*a^(k+1)-1) η| ≤
        C*e^2 + (k:ℝ)*(C*e^2) := h3.trans (add_le_add h1 (h2.trans ih))
    have hn' : k+1+2 = k+2+1 := by omega
    rw [Nat.cast_succ]
    change |max (u (k+1+2)) η - max ((1+u 2)*a^(k+1)-1) η| ≤ _
    rw [hn']
    linarith

private theorem geometric_limit (e : ℕ → ℝ) (r t : ℝ) (K : ℕ → ℕ)
    (hpos : ∀ i, 0 < e i) (he : Tendsto e atTop (𝓝 0)) (hr : 0 < r)
    (hk : Tendsto (fun i => e i * (K i : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun i => (1-r*e i)^(K i)) atTop (𝓝 (Real.exp (-r*t))) := by
  have hf : Tendsto (fun i => -(r*e i)) atTop (𝓝 (0:ℝ)) := by
    simpa using (he.const_mul r).neg
  have hf' : Tendsto (fun i => -(r*e i)) atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf ?_
    refine Eventually.of_forall fun i => ?_
    simp [ne_of_gt (mul_pos hr (hpos i))]
  have hlog : Tendsto (fun i => (-(r*e i))⁻¹ * Real.log (1-r*e i)) atTop (𝓝 (1:ℝ)) := by
    simpa [Function.comp_def, smul_eq_mul, sub_eq_add_neg] using
      (Real.hasDerivAt_log (x := 1) one_ne_zero).tendsto_slope_zero.comp hf'
  have hm : Tendsto (fun i => (-r)*(e i*(K i:ℝ))) atTop (𝓝 (-r*t)) := hk.const_mul (-r)
  have ha : Tendsto (fun i => (K i:ℝ)*Real.log (1-r*e i)) atTop (𝓝 (-r*t)) := by
    have hbase : Tendsto (fun i => (-(r*e i))⁻¹ * Real.log (1-r*e i) *
        ((-r)*(e i*(K i:ℝ)))) atTop (𝓝 (-r*t)) := by
      simpa only [one_mul] using hlog.mul hm
    refine hbase.congr' (Eventually.of_forall fun i => ?_)
    have hne : r*e i ≠ 0 := ne_of_gt (mul_pos hr (hpos i))
    field_simp [hne, ne_of_gt hr, ne_of_gt (hpos i)]
  have ha' : Tendsto (fun i => Real.exp ((K i:ℝ)*Real.log (1-r*e i))) atTop
      (𝓝 (Real.exp (-r*t))) := Real.continuous_exp.continuousAt.tendsto.comp ha
  have hsmall : ∀ᶠ i in atTop, r*e i < 1 := by
    apply (he.const_mul r).eventually_lt_const
    norm_num
  refine ha'.congr' ?_
  filter_upwards [hsmall] with i hi
  rw [Real.exp_nat_mul, Real.exp_log (show 0 < 1-r*e i by linarith)]

private theorem clip_outer (x η : ℝ) (hη : 0 ≤ η) :
    |max x η - max x 0| ≤ η := by
  rw [max_comm x η, max_comm x 0]
  calc
    _ ≤ |η-(0:ℝ)| := clip_lipschitz _ _ _
    _ = η := by rw [sub_zero, abs_of_nonneg hη]

theorem odds_limit (e : ℕ → ℝ) (r : ℝ) (u : ℕ → ℕ → ℝ) (t : ℝ) (N : ℕ → ℕ)
    (hpos : ∀ i, 0 < e i ∧ e i < 1) (he : Tendsto e atTop (𝓝 0)) (hr : 0 < r)
    (hu : ∀ i n, 0 ≤ u i n)
    (hmono : ∀ i n, 2 ≤ n → u i (n+1) ≤ u i n)
    (hstart : Tendsto (fun i => u i 2) atTop (𝓝 (1/2 : ℝ)))
    (hstep : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ i n, 2 ≤ n → η ≤ u i n →
      |(u i n - u i (n+1)) - r*e i*(1+u i n)| ≤ C*(e i)^2)
    (ht : 0 < t) (hN : Tendsto (fun i => e i * (N i : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun i => u i (N i)) atTop (𝓝 (max ((3/2 : ℝ)*Real.exp (-r*t)-1) 0)) := by
  let K := fun i => N i - 2
  have hlarge : ∀ᶠ i in atTop, 2 ≤ N i := by
    have h1 : ∀ᶠ i in atTop, e i < t/2 := he.eventually_lt_const (by linarith)
    have h2 : ∀ᶠ i in atTop, t/2 < e i*(N i:ℝ) :=
      (tendsto_const_nhds (x := t/2)).eventually_lt hN (by linarith)
    filter_upwards [h1, h2] with i hi hj
    by_contra hn
    have hb : (N i:ℝ) ≤ 1 := by exact_mod_cast (show N i ≤ 1 by omega)
    have hc := mul_le_mul_of_nonneg_left hb (hpos i).1.le
    linarith
  have hk : Tendsto (fun i => e i * (K i:ℝ)) atTop (𝓝 t) := by
    have hb : Tendsto (fun i => e i*(N i:ℝ)-e i*2) atTop (𝓝 t) := by
      simpa using hN.sub (he.mul_const 2)
    refine hb.congr' ?_
    filter_upwards [hlarge] with i hi
    dsimp [K]
    rw [Nat.cast_sub hi]
    push_cast
    ring
  have hA : ∀ᶠ i in atTop, r*e i < 1 := by
    apply (he.const_mul r).eventually_lt_const
    norm_num
  let z := fun i => (1+u i 2)*(1-r*e i)^(K i)-1
  have hz : Tendsto z atTop (𝓝 ((3/2:ℝ)*Real.exp (-r*t)-1)) := by
    have hs : Tendsto (fun i => 1+u i 2) atTop (𝓝 (3/2:ℝ)) := by
      convert (tendsto_const_nhds (x := (1:ℝ))).add hstart using 1; norm_num
    exact (hs.mul (geometric_limit e r t K (fun i => (hpos i).1) he hr hk)).sub tendsto_const_nhds
  have hz' := hz.max (tendsto_const_nhds (x := (0:ℝ)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C, hC, hstepη⟩ := hstep η hη
  have hErr : Tendsto (fun i => (K i:ℝ)*(C*(e i)^2)) atTop (𝓝 (0:ℝ)) := by
    have hb : Tendsto (fun i => (e i*(K i:ℝ))*(C*e i)) atTop (𝓝 (0:ℝ)) := by
      simpa using hk.mul (he.const_mul C)
    refine hb.congr' (Eventually.of_forall fun i => ?_)
    ring
  have herr := hErr.eventually_lt_const (show 0 < ε/4 by positivity)
  have hclose := Metric.tendsto_nhds.mp hz' (ε/4) (by positivity)
  filter_upwards [hlarge, hA, herr, hclose] with i hi hAi hEi hzi
  have hcompare := approximation r (e i) η C (u i) (mul_nonneg hr.le (hpos i).1.le)
    (by linarith) hη.le hC.le (hmono i) (hstepη i) (K i)
  have hki : K i+2 = N i := Nat.sub_add_cancel hi
  rw [hki] at hcompare
  change |max (u i (N i)) η - max (z i) η| ≤ _ at hcompare
  have hclipu := clip_outer (u i (N i)) η hη.le
  rw [max_eq_left (hu i (N i)), abs_sub_comm] at hclipu
  have hclipz := clip_outer (z i) η hη.le
  rw [Real.dist_eq] at hzi ⊢
  have hduz := abs_sub_le (u i (N i)) (max (u i (N i)) η) (max (z i) η)
  have hdup := abs_sub_le (u i (N i)) (max (z i) η) (max (z i) 0)
  have hfinal := abs_sub_le (u i (N i)) (max (z i) 0)
    (max ((3/2:ℝ)*Real.exp (-r*t)-1) 0)
  dsimp [η] at hclipu hclipz
  linarith

end
end FrontierRL.Hindsight.Approx
namespace FrontierRL.Hindsight.Timing

open Filter
open scoped Topology
noncomputable section

def Curve (e : ℕ → ℝ) (r : ℝ) (q : ℕ → ℕ → ℝ) : Prop :=
  ∀ (t : ℝ) (N : ℕ → ℕ), 0 < t →
    Tendsto (fun i => e i * (N i : ℝ)) atTop (𝓝 t) →
    Tendsto (fun i => u (q i) (N i)) atTop (𝓝 (max ((3/2 : ℝ) * Real.exp (-r*t)-1) 0))

private theorem shape_pos {r t : ℝ} (hr : 0 < r) (ht : t < Real.log (3/2) / r) :
    0 < (3/2 : ℝ) * Real.exp (-r*t)-1 := by
  have h : r*t < Real.log (3/2) := by
    simpa [mul_comm] using (lt_div_iff₀ hr).mp ht
  have hx := Real.exp_lt_exp.mpr h
  rw [Real.exp_log (by norm_num)] at hx
  rw [show -r*t = -(r*t) by ring, Real.exp_neg]
  change 0 < (3/2)/Real.exp (r*t)-1
  exact sub_pos.mpr ((lt_div_iff₀ (Real.exp_pos _)).mpr (by simpa using hx))

private theorem shape_zero {r t : ℝ} (hr : 0 < r) (ht : Real.log (3/2) / r < t) :
    max ((3/2 : ℝ) * Real.exp (-r*t)-1) 0 = 0 := by
  have h : Real.log (3/2) < r*t := by
    simpa [mul_comm] using (div_lt_iff₀ hr).mp ht
  have hx := Real.exp_lt_exp.mpr h
  rw [Real.exp_log (by norm_num)] at hx
  apply max_eq_right
  rw [show -r*t = -(r*t) by ring, Real.exp_neg]
  change (3/2)/Real.exp (r*t)-1 ≤ 0
  exact sub_nonpos.mpr ((div_le_iff₀ (Real.exp_pos _)).mpr (by simpa using hx.le))

private theorem eventually_large_index {e : ℕ → ℝ} {N : ℕ → ℕ} {t : ℝ}
    (he : ∀ i, 0 < e i) (h0 : Tendsto e atTop (𝓝 0)) (ht : 0 < t)
    (hN : Tendsto (fun i => e i * (N i : ℝ)) atTop (𝓝 t)) (k : ℕ) :
    ∀ᶠ i in atTop, k ≤ N i := by
  have hconst : Tendsto (fun i => e i * (k : ℝ)) atTop (𝓝 0) := by
    simpa using h0.mul (tendsto_const_nhds (x := (k : ℝ)))
  have hm := hconst.eventually_lt_const (by linarith : (0 : ℝ) < t/2)
  have hn := hN.eventually_const_lt (by linarith : t/2 < t)
  filter_upwards [hm, hn] with i hmi hni
  by_contra! hc
  have hcast : (N i : ℝ) ≤ k := by exact_mod_cast hc.le
  have hmul := mul_le_mul_of_nonneg_left hcast (he i).le
  linarith

private theorem floor_time {e : ℕ → ℝ} {s : ℝ} (he : ∀ i, 0 < e i)
    (h0 : Tendsto e atTop (𝓝 0)) (hs : 0 < s) :
    Tendsto (fun i => e i * (⌊s/e i⌋₊ : ℝ)) atTop (𝓝 s) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h0.eventually_lt_const hε] with i hi
  have hdiv : 0 ≤ s/e i := (div_pos hs (he i)).le
  have hle := Nat.floor_le hdiv
  have hlt := Nat.lt_floor_add_one (s/e i)
  have hle' := mul_le_mul_of_nonneg_left hle (he i).le
  have hlt' := mul_lt_mul_of_pos_left hlt (he i)
  have heq : e i * (s/e i) = s := by field_simp [(he i).ne']
  rw [heq] at hle' hlt'
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle')]
  linarith

private theorem interval_bound (q : ℕ → ℝ) (m k : ℕ) (l : ℝ)
    (h : ∀ n, m ≤ n → n < m+k → l ≤ d q n) :
    (k : ℝ)*l ≤ u q m - u q (m+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun n hn hnk => h n hn (by omega))
    have hlast := h (m+k) (by omega) (by omega)
    unfold d at hlast
    rw [Nat.cast_succ, ← Nat.add_assoc]
    nlinarith only [hprev, hlast]

variable {e : ℕ → ℝ} {r : ℝ} {q p b : ℕ → ℕ → ℝ}

theorem p_before_cutoff (hr : 0 < r) (h : ∀ i, Orbit (e i) r (q i) (p i) (b i))
    (he : ∀ i, 0 < e i) (h0 : Tendsto e atTop (𝓝 0)) (hc : Curve e r q)
    (t : ℝ) (N M : ℕ → ℕ) (ht : 0 < t) (hb : t < Real.log (3/2)/r)
    (hN : Tendsto (fun i => e i*(N i : ℝ)) atTop (𝓝 t))
    (hM : ∀ᶠ i in atTop, 1 ≤ M i ∧ M i ≤ N i) :
    Tendsto (fun i => p i (M i)) atTop (𝓝 1) := by
  let c := ((3/2 : ℝ)*Real.exp (-r*t)-1)/2
  have hcpos : 0 < c := by dsimp [c]; linarith [shape_pos hr hb]
  have hcu : Tendsto (fun i => u (q i) (N i)) atTop (𝓝 (2*c)) := by
    have hshape := shape_pos hr hb
    have hlim := hc t N ht hN
    rw [max_eq_left hshape.le] at hlim
    have heq : 2*c = ((3/2 : ℝ)*Real.exp (-r*t)-1) := by dsimp [c]; ring
    rwa [heq]
  have hUev := hcu.eventually_const_lt (by linarith : c < 2*c)
  have hEev := h0.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hK : 0 < 1+2*r := by linarith
  have hEsmall := h0.eventually_lt_const (div_pos (mul_pos (by linarith : 0 < c/2) hε) hK)
  filter_upwards [hM, hUev, hEev, hEsmall] with i hi hUi hEi hSi
  have hU := u_antitone (h i) hi.2
  have hp := (h i).p_mem (M i)
  have hprod : c/2 ≤ (1-e i)*u (q i) (M i) := by
    calc
      c/2 = (1/2)*c := by ring
      _ ≤ (1-e i)*u (q i) (M i) :=
        mul_le_mul (by linarith only [hEi]) (hUi.le.trans hU) hcpos.le
          (by linarith only [hEi])
  have hz := mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hp.2)
  have hd := d_le (h i) (he i) (M i) hi.1
  rw [d_eq (h i) (M i)] at hd
  have hes := (lt_div_iff₀ hK).mp hSi
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hp.2)]
  nlinarith only [hz, hd, hes, hcpos]

theorem p_after_cutoff (hr : 0 < r) (h : ∀ i, Orbit (e i) r (q i) (p i) (b i))
    (he : ∀ i, 0 < e i) (h0 : Tendsto e atTop (𝓝 0)) (hc : Curve e r q)
    (t : ℝ) (N : ℕ → ℕ) (ht : 0 < t) (hb : Real.log (3/2)/r < t)
    (hN : Tendsto (fun i => e i*(N i : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun i => p i (N i)) atTop (𝓝 0) := by
  let s := (Real.log (3/2)/r+t)/2
  have hcut : 0 < Real.log (3/2)/r := div_pos (Real.log_pos (by norm_num)) hr
  have hs : 0 < s := by dsimp [s]; linarith only [hcut, ht]
  have hcs : Real.log (3/2)/r < s := by dsimp [s]; linarith
  have hst : s < t := by dsimp [s]; linarith
  let M : ℕ → ℕ := fun i => ⌊s/e i⌋₊
  have hM : Tendsto (fun i => e i*(M i : ℝ)) atTop (𝓝 s) := floor_time he h0 hs
  have hUm : Tendsto (fun i => u (q i) (M i)) atTop (𝓝 0) := by
    simpa only [shape_zero hr hcs] using hc s M hs hM
  have hMi := eventually_large_index he h0 hs hM 2
  have hgap : Tendsto (fun i => e i*(N i : ℝ)-e i*(M i : ℝ)-e i) atTop (𝓝 (t-s)) := by
    simpa only [sub_zero] using (hN.sub hM).sub h0
  have hGi := hgap.eventually_const_lt (by linarith : (t-s)/2 < t-s)
  have hEi := h0.eventually_lt_const (by norm_num : (0 : ℝ)<1/2)
  apply Metric.tendsto_nhds.mpr
  intro a ha
  let L := (r*(1/2))*(a/(a+1))
  have hLp : 0 < L := by dsimp [L]; positivity
  have hsmall : 0 < ((t-s)/2)*L := mul_pos (by linarith) hLp
  have hUi := hUm.eventually_lt_const hsmall
  filter_upwards [hMi, hGi, hEi, hUi] with i hiM hiG hiE hiU
  have hp := (h i).p_mem (N i)
  rw [Real.dist_eq, sub_zero, abs_of_pos hp.1]
  by_contra! hlarge
  have hNM : M i+1 ≤ N i := by
    by_contra! hh
    have hnat : N i ≤ M i := by omega
    have hcast : (N i : ℝ) ≤ (M i : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hcast (he i).le
    linarith [he i]
  have hpred : M i ≤ N i-1 := by omega
  have hsucc : N i-1+1 = N i := by omega
  have htape := p_upper (h i) (he i) (N i-1) (by omega)
  rw [hsucc] at htape
  have hRE : 0 < r*e i := mul_pos hr (he i)
  have hulast : a*r*e i ≤ u (q i) (N i-1) := by
    have hval := (le_div_iff₀ hRE).mp (le_trans hlarge htape)
    nlinarith only [hval]
  have hdec : ∀ n, M i ≤ n → n < M i+(N i-1-M i) → e i*L ≤ d (q i) n := by
    intro n hmn hnk
    have hu := u_pos (h i) n
    have hn : n ≤ N i-1 := by omega
    have hmono := u_antitone (h i) hn
    have humin : a*r*e i ≤ u (q i) n := hulast.trans hmono
    have hf : a/(a+1) ≤ u (q i) n/(u (q i) n+r*e i) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [humin]
    have hei' : 0 < 1-e i := sub_pos.mpr (h i).e1
    calc
      e i*L = (e i*r*(1/2))*(a/(a+1)) := by dsimp [L]; ring
      _ ≤ (e i*r*(1-e i))*(a/(a+1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hiE]) (mul_nonneg (he i).le hr.le))
          (div_nonneg ha.le (by positivity))
      _ ≤ (e i*r*(1-e i))*(u (q i) n/(u (q i) n+r*e i)) :=
        mul_le_mul_of_nonneg_left hf (mul_nonneg (mul_nonneg (he i).le hr.le) hei'.le)
      _ = e i*r*(1-e i)*u (q i) n/(u (q i) n+r*e i) := by ring
      _ ≤ d (q i) n := d_lower (h i) (he i) n (by omega)
  have htotal := interval_bound (q i) (M i) (N i-1-M i) (e i*L) hdec
  have huend := u_pos (h i) (M i+(N i-1-M i))
  have hcast : ((N i-1-M i : ℕ) : ℝ) = (N i : ℝ)-1-(M i : ℝ) := by
    rw [Nat.cast_sub hpred, Nat.cast_sub (by omega : 1 ≤ N i)]
    norm_num
  have hlen : (t-s)/2 < e i*((N i-1-M i : ℕ) : ℝ) := by
    rw [hcast]
    linarith only [hiG]
  have hmul := mul_lt_mul_of_pos_right hlen hLp
  linarith only [hmul, htotal, huend, hiU]

end
end FrontierRL.Hindsight.Timing
namespace FrontierRL.Hindsight
open Filter State
open scoped Topology
noncomputable section

open Timing

theorem trajectory_limit {e : ℕ → ℝ} {r : ℝ} {q p b : ℕ → ℕ → ℝ}
    (h : ∀ i, Orbit (e i) r (q i) (p i) (b i)) (he : ∀ i, 0 < e i)
    (h0 : Tendsto e atTop (𝓝 0)) : Curve e r q := by
  have hr := (h 0).r0
  have hstart : Tendsto (fun i => u (q i) 2) atTop (𝓝 (1 / 2)) := by
    have hq := (Orbit.fixed_iteration h h0 1).1
    have hf := hq.div (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hq)
      (by norm_num : (1 : ℝ) - 1/3 ≠ 0)
    norm_num at hf
    exact hf
  intro t N ht hN
  refine Approx.odds_limit e r (fun i => u (q i)) t N (fun i => ⟨he i, (h i).e1⟩)
    h0 hr (fun i n => (u_pos (h i) n).le)
    (fun i n _ => u_antitone (h i) (Nat.le_succ n)) hstart ?_ ht hN
  intro η hη
  exact ⟨(1+r)*(1+2*r)+2*r+4*r*r/η, by positivity,
    fun i n hn hu => d_error (h i) (he i) n hn η hη hu⟩

end
end FrontierRL.Hindsight
namespace FrontierRL.Hindsight.Timing

open Filter
open scoped Topology
noncomputable section

def first_threshold (p : ℕ → ℝ) (a : ℝ) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ p n ≤ a}

theorem first_threshold_le {p : ℕ → ℝ} {a : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hp : p n ≤ a) : first_threshold p a ≤ n :=
  Nat.sInf_le (show n ∈ {k : ℕ | 1 ≤ k ∧ p k ≤ a} from ⟨hn, hp⟩)

theorem first_threshold_spec {e r : ℝ} {q p b : ℕ → ℝ} (h : Orbit e r q p b)
    (he : 0 < e) (a : ℝ) (ha : 0 < a) :
    1 ≤ first_threshold p a ∧ p (first_threshold p a) ≤ a ∧
      ∀ n, 1 ≤ n → n < first_threshold p a → a < p n := by
  have hp := (h.positive_noise he).2
  obtain ⟨n, hn, hpa⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (hp.eventually_lt_const ha)).exists
  have hne : {k : ℕ | 1 ≤ k ∧ p k ≤ a}.Nonempty := ⟨n, hn, hpa.le⟩
  have hm : 1 ≤ first_threshold p a ∧ p (first_threshold p a) ≤ a :=
    Nat.sInf_mem hne
  refine ⟨hm.1, hm.2, ?_⟩
  intro n hn hnt
  by_contra! hle
  exact (not_le_of_gt hnt) (first_threshold_le hn hle)

theorem first_threshold_limit {e : ℕ → ℝ} {r : ℝ} {q p b : ℕ → ℕ → ℝ}
    (hr : 0 < r) (h : ∀ i, Orbit (e i) r (q i) (p i) (b i))
    (he : ∀ i, 0 < e i) (h0 : Tendsto e atTop (𝓝 0)) (hc : Curve e r q)
    (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun i => e i * (first_threshold (p i) a : ℝ)) atTop
      (𝓝 (Real.log (3/2)/r)) := by
  let c := Real.log (3/2)/r
  let T : ℕ → ℕ := fun i => first_threshold (p i) a
  have hcp : 0 < c := div_pos (Real.log_pos (by norm_num)) hr
  have hT (i : ℕ) : 1 ≤ T i ∧ p i (T i) ≤ a := by
    have hs := first_threshold_spec (h i) (he i) a ha
    exact ⟨hs.1, hs.2.1⟩
  change Tendsto (fun i => e i * (T i : ℝ)) atTop (𝓝 c)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    let t := (max x 0+c)/2
    have hxc : max x 0 < c := max_lt hx hcp
    have hx0 : 0 ≤ max x 0 := le_max_right _ _
    have hxm : x ≤ max x 0 := le_max_left _ _
    have ht : 0 < t := by dsimp [t]; linarith
    have hxt : x < t := by dsimp [t]; linarith
    have htc : t < c := by dsimp [t]; linarith
    let N : ℕ → ℕ := fun i => ⌊t/e i⌋₊
    let M : ℕ → ℕ := fun i => min (T i) (N i)
    have hN : Tendsto (fun i => e i*(N i : ℝ)) atTop (𝓝 t) := floor_time he h0 ht
    have hNi := eventually_large_index he h0 ht hN 1
    have hM : ∀ᶠ i in atTop, 1 ≤ M i ∧ M i ≤ N i := hNi.mono fun i hi =>
      ⟨le_min (hT i).1 hi, min_le_right _ _⟩
    have hgood := p_before_cutoff hr h he h0 hc t N M ht htc hN hM
    have hgi := hgood.eventually_const_lt ha1
    have htime := hN.eventually_const_lt hxt
    filter_upwards [hgi, htime] with i hpi hti
    have hnt : N i < T i := by
      by_contra! hh
      have hmin : M i = T i := min_eq_left hh
      rw [hmin] at hpi
      exact (not_le_of_gt hpi) (hT i).2
    have hcst : (N i : ℝ) ≤ T i := by exact_mod_cast hnt.le
    exact hti.trans_le (mul_le_mul_of_nonneg_left hcst (he i).le)
  · intro x hx
    let t := (c+x)/2
    have ht : 0 < t := by dsimp [t]; linarith
    have hct : c < t := by dsimp [t]; linarith
    have htx : t < x := by dsimp [t]; linarith
    let N : ℕ → ℕ := fun i => ⌊t/e i⌋₊
    have hN : Tendsto (fun i => e i*(N i : ℝ)) atTop (𝓝 t) := floor_time he h0 ht
    have hNi := eventually_large_index he h0 ht hN 1
    have hbad := p_after_cutoff hr h he h0 hc t N ht hct hN
    have hbi := hbad.eventually_lt_const ha
    have htime := hN.eventually_lt_const htx
    filter_upwards [hNi, hbi, htime] with i hni hpi hti
    have htn : T i ≤ N i := first_threshold_le hni hpi.le
    have hcst : (T i : ℝ) ≤ N i := by exact_mod_cast htn
    exact (mul_le_mul_of_nonneg_left hcst (he i).le).trans_lt hti

end
end FrontierRL.Hindsight.Timing
namespace FrontierRL.Hindsight.Injection
open Filter
open scoped Topology
noncomputable section

-- One additional reset command has relative weight s.
def target (e r s : ℝ) : ℝ := max (1 - r * e / (s * (1-e))) 0

structure Data (e r s : ℝ) (q p : ℕ → ℝ) : Prop where
  e0 : 0 < e
  e1 : e < 1
  r0 : 0 < r
  s0 : 0 < s
  q_mem : ∀ n, 0 < q n ∧ q n < 1
  p_mem : ∀ n, 0 < p n ∧ p n ≤ 1
  q_step : ∀ n, q (n+1) = q n * branch e (p n) / (1 - q n + q n * branch e (p n))
  p_step : ∀ n, 1 ≤ n → p (n+1) =
    (q n + s) * p n / ((q n + s) * branch e (p n) + r * e)

end
end FrontierRL.Hindsight.Injection
namespace FrontierRL.Hindsight
open Filter State
open scoped Topology
noncomputable section

namespace Injection

-- Add a third reset at the previously neglected command. Relative weights
-- of (S,2,G), (X,1,B), (X,1,G) are now 1, r, s.
def counts (e r s : ℝ) (π : Policy) (m : Mark) : ℝ :=
  segments (world e) r π m +
  s * act (good π) (fun a => world e room a (fun y => m room false (goal y) a))

def step (e r s : ℝ) (π : Policy) : Policy :=
  fun x l g => condition (counts e r s π (event x l g true))
    (counts e r s π (event x l g false))

def run (e r s : ℝ) : ℕ → Policy
  | 0 => fair
  | n+1 => step e r s (run e r s n)

theorem total (e r s : ℝ) (π : Policy) :
    counts e r s π (fun _ _ _ _ => 1) = 3 + r + s := by
  rw [counts, normalize_segments]
  simp only [act, world]
  ring

theorem admissible {e r s : ℝ} (he : 0 < e) (he' : e < 1) (hr : 0 < r) (hs : 0 < s)
    {π : Policy} (hp : Valid π) : Valid (step e r s π) := by
  have hk := world_kernel he.le he'.le
  have hm (m : Mark) (h : ∀ x l g a, 0 ≤ m x l g a) : 0 ≤ counts e r s π m :=
    add_nonneg (segments_nonneg hk hr.le hp h)
      (mul_nonneg hs.le (act_nonneg (hp room false true) _ fun a =>
        trans_nonneg hk room a _ fun y => h _ _ _ _))
  have h (x : State) (l g a : Bool) : 0 ≤ counts e r s π (event x l g a) := by
    apply hm
    intro i j k f
    unfold event
    split <;> norm_num
  exact fun x l g => cond_mem (h x l g true) (h x l g false)

theorem split_step {e r s : ℝ} (he : 0 < e) (he' : e < 1) (hr : 0 < r) (hs : 0 < s)
    {π : Policy} (hp : interior π) :
    let next := step e r s π
    root next = root π * branch e (good π) / (1 - root π + root π * branch e (good π)) ∧
    good next = ((root π + s) * good π + r * other π) /
      ((root π + s) * branch e (good π) + r * branch e (other π)) ∧
    other next = 0 := by
  obtain ⟨ha, _, _, _⟩ := denom he.le he' hr hp
  obtain ⟨a, b, c, d, f, g⟩ := expand_events e r π
  have hq := sub_pos.mpr hp.1.2
  have h₀ := hp.1.1
  have hg := hp.2.1.1
  have hg' := sub_nonneg.mpr hp.2.1.2
  have hb := hp.2.2.1
  have hb' := sub_pos.mpr hp.2.2.2
  have hy : 0 < (root π + s) * branch e (good π) + r * branch e (other π) := by
    have ha' := sub_pos.mpr he'
    unfold branch
    positivity
  have hz : 0 < (1-e) * ((root π+s) * (1-good π) + r * (1-other π)) := by
    have ha' := sub_pos.mpr he'
    positivity
  have more (l t u : Bool) (x : State) :
      counts e r s π (event x l t u) =
        mass (world e) r π x l t u +
        s * act (good π) (fun i => world e room i (fun y => event x l t u room false (goal y) i)) :=
    rfl
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change condition _ _ = _
    rw [more, more, a, b]
    simp only [act, world, event, goal]
    simp
    rw [condition, if_pos (add_pos ha hq), add_comm]
  · change condition _ _ = _
    rw [more, more, c, d]
    simp only [act, world, event, goal]
    simp
    unfold condition
    split
    · congr 1
      · ring
      · unfold branch; ring
    · exfalso
      unfold branch at hy
      linarith
  · change condition _ _ = _
    rw [more, more, f, g]
    simp only [act, world, event, goal]
    simp
    unfold condition
    split
    · exact zero_div _
    · exfalso
      linarith

theorem invariant {e r s : ℝ} (he : 0 < e) (he' : e < 1) (hr : 0 < r) (hs : 0 < s)
    (n : ℕ) : Valid (run e r s n) ∧ interior (run e r s n) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ _ => by norm_num [run, fair],
      by norm_num [run, fair, interior, root, good, other]⟩
  | succ n ih =>
    let π := run e r s n
    have hv : Valid (step e r s π) := admissible he he' hr hs ih.1
    have hp : interior π := ih.2
    obtain ⟨a, b, c⟩ := split_step he he' hr hs hp
    have ht := sub_pos.mpr he'
    have hq := hp.1.1
    have hc := sub_pos.mpr hp.1.2
    have hg := hp.2.1.1
    have hb := hp.2.2.1
    refine ⟨hv, ?_⟩
    change interior (step e r s π)
    unfold interior
    refine ⟨?_, ⟨?_, (hv room false true).2⟩, ?_⟩
    · rw [a]
      have hu : 0 < root π * branch e (good π) := by unfold branch; positivity
      exact ⟨div_pos hu (add_pos hc hu),
        (div_lt_one (add_pos hc hu)).mpr (lt_add_of_pos_left _ hc)⟩
    · rw [b]
      unfold branch
      positivity
    · rw [c]
      norm_num

def rootSeq (e r s : ℝ) (n : ℕ) : ℝ := root (run e r s n)
def goodSeq (e r s : ℝ) (n : ℕ) : ℝ := good (run e r s n)

theorem trajectory {e r s : ℝ} (he : 0 < e) (he' : e < 1) (hr : 0 < r) (hs : 0 < s) :
    Data e r s (rootSeq e r s) (goodSeq e r s) := by
  have hi (n : ℕ) := (invariant he he' hr hs n).2
  have hf (n : ℕ) := split_step he he' hr hs (hi n)
  refine ⟨he, he', hr, hs, fun n => (hi n).1, fun n => (hi n).2.1,
    fun n => (hf n).1, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hb : other (run e r s (m+1)) = 0 := (hf m).2.2
  have hp := (hf (m+1)).2.1
  rw [hb] at hp
  simpa only [goodSeq, rootSeq, run, branch, mul_zero, add_zero] using hp

end Injection

end
end FrontierRL.Hindsight
namespace FrontierRL.Hindsight.Injection
open Filter
open scoped Topology
noncomputable section

private theorem antitone_q {e r s : ℝ} {q p : ℕ → ℝ} (h : Data e r s q p) : Antitone q := by
  apply antitone_nat_of_succ_le
  intro n
  have hb : 0 < branch e (p n) := by
    unfold branch
    exact add_pos h.e0 (mul_pos (sub_pos.mpr h.e1) (h.p_mem n).1)
  have hbu : branch e (p n) ≤ 1 := by
    unfold branch
    nlinarith [mul_nonneg (sub_nonneg.mpr h.e1.le) (sub_nonneg.mpr (h.p_mem n).2)]
  have hd : 0 < 1 - q n + q n * branch e (p n) := by
    exact add_pos (sub_pos.mpr (h.q_mem n).2) (mul_pos (h.q_mem n).1 hb)
  rw [h.q_step n, div_le_iff₀ hd]
  have hmul := mul_nonneg (mul_nonneg (h.q_mem n).1.le (sub_nonneg.mpr (h.q_mem n).2.le))
    (sub_nonneg.mpr hbu)
  nlinarith only [hmul]

-- The update after the first episode is a ratio with a nondecreasing offset.
private theorem p_ratio {e r s : ℝ} {q p : ℕ → ℝ} (h : Data e r s q p) (n : ℕ) :
    p (n+1+1) = p (n+1) / (e + r*e/(q (n+1)+s) + (1-e)*p (n+1)) := by
  rw [h.p_step (n+1) (by omega)]
  have hs : 0 < q (n+1) + s := add_pos (h.q_mem (n+1)).1 h.s0
  have hb : 0 < branch e (p (n+1)) := by
    unfold branch
    exact add_pos h.e0 (mul_pos (sub_pos.mpr h.e1) (h.p_mem (n+1)).1)
  have h₁ : 0 < (q (n+1) + s) * branch e (p (n+1)) + r * e :=
    add_pos (mul_pos hs hb) (mul_pos h.r0 h.e0)
  have h₂ : 0 < e + r*e/(q (n+1)+s) + (1-e)*p (n+1) := by
    exact add_pos (add_pos h.e0 (div_pos (mul_pos h.r0 h.e0) hs))
      (mul_pos (sub_pos.mpr h.e1) (h.p_mem (n+1)).1)
  unfold branch at *
  field_simp [hs.ne', h₁.ne', h₂.ne']
  ring

private theorem converge_p {e r s : ℝ} {q p : ℕ → ℝ} (h : Data e r s q p) :
    ∃ P : ℝ, Tendsto p atTop (𝓝 P) := by
  let A (n : ℕ) := e + r*e/(q (n+1)+s)
  let u (n : ℕ) := p (n+1)
  have hA (n : ℕ) : 0 < A n := by
    dsimp [A]
    exact add_pos h.e0 (div_pos (mul_pos h.r0 h.e0) (add_pos (h.q_mem (n+1)).1 h.s0))
  have hAm : Monotone A := by
    intro n m hnm
    dsimp [A]
    have hx := antitone_q h (show n+1 ≤ m+1 by omega)
    have hh : 0 < q (m+1)+s := add_pos (h.q_mem (m+1)).1 h.s0
    have hh' : 0 < q (n+1)+s := add_pos (h.q_mem (n+1)).1 h.s0
    have hh'' : q (m+1)+s ≤ q (n+1)+s := by linarith
    exact add_le_add_left (div_le_div_of_nonneg_left (mul_pos h.r0 h.e0).le hh hh'') e
  have hu (n : ℕ) : 0 < u n ∧ u n ≤ 1 := h.p_mem (n+1)
  have hden (n : ℕ) : 0 < A n + (1-e)*u n := by
    exact add_pos (hA n) (mul_pos (sub_pos.mpr h.e1) (hu n).1)
  have hstep (n : ℕ) : u (n+1) = u n / (A n+(1-e)*u n) := p_ratio h n
  have persist (n : ℕ) (hn : u (n+1) ≤ u n) : u (n+1+1) ≤ u (n+1) := by
    have hmul : u (n+1) * A n ≤ u n * A (n+1) :=
      mul_le_mul hn (hAm (Nat.le_succ n)) (hA n).le (hu n).1.le
    calc
      u (n+1+1) = u (n+1) / (A (n+1)+(1-e)*u (n+1)) := hstep (n+1)
      _ ≤ u n / (A n+(1-e)*u n) := by
        rw [div_le_div_iff₀ (hden (n+1)) (hden n)]
        nlinarith only [hmul]
      _ = u (n+1) := (hstep n).symm
  by_cases hex : ∃ k : ℕ, u (k+1) ≤ u k
  · obtain ⟨k, hk⟩ := hex
    have htail (n : ℕ) : u (n+k+1) ≤ u (n+k) := by
      induction n with
      | zero => simpa using hk
      | succ n ih => simpa only [Nat.succ_eq_add_one, Nat.add_right_comm] using persist (n+k) ih
    have hanti : Antitone (fun n : ℕ => u (n+k)) := antitone_nat_of_succ_le (by
      intro n
      simpa only [Nat.add_right_comm] using htail n)
    have hbdd : BddBelow (Set.range (fun n : ℕ => u (n+k))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (hu (n+k)).1.le
    refine ⟨⨅ n : ℕ, u (n+k), ?_⟩
    have hlim := (tendsto_add_atTop_iff_nat k).mp (tendsto_atTop_ciInf hanti hbdd)
    exact (tendsto_add_atTop_iff_nat 1).mp hlim
  · have hmono : Monotone u := monotone_nat_of_le_succ (by
      intro n
      exact le_of_lt (lt_of_not_ge (fun H => hex ⟨n, H⟩)))
    have hbdd : BddAbove (Set.range u) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (hu n).2
    exact ⟨⨆ n : ℕ, u n, (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciSup hmono hbdd)⟩

-- A positive limiting target imposes a positive uniform lower bound from the first step on.
private theorem lower_p {e r s : ℝ} {q p : ℕ → ℝ} (h : Data e r s q p)
    (ht : 0 < 1 - r*e/(s*(1-e))) :
    ∀ n : ℕ, min (p 1) (1 - r*e/(s*(1-e))) ≤ p (n+1) := by
  let m := min (p 1) (1 - r*e/(s*(1-e)))
  have hm : 0 < m := lt_min (h.p_mem 1).1 ht
  have hgap : 0 < 1-e := sub_pos.mpr h.e1
  have hbound : e+r*e/s+(1-e)*m ≤ 1 := by
    have heq : e+r*e/s+(1-e)*(1-r*e/(s*(1-e))) = 1 := by
      field_simp [h.s0.ne', hgap.ne']
      ring
    have hh := mul_le_mul_of_nonneg_left (min_le_right (p 1) (1-r*e/(s*(1-e)))) hgap.le
    change (1-e)*m ≤ (1-e)*(1-r*e/(s*(1-e))) at hh
    linarith
  change ∀ n : ℕ, m ≤ p (n+1)
  intro n
  induction n with
  | zero => exact min_le_left _ _
  | succ n ih =>
    let A := e+r*e/(q (n+1)+s)
    have hA : 0 < A := by
      dsimp [A]
      exact add_pos h.e0 (div_pos (mul_pos h.r0 h.e0) (add_pos (h.q_mem (n+1)).1 h.s0))
    have ha : A ≤ e+r*e/s := by
      dsimp [A]
      exact add_le_add_left (div_le_div_of_nonneg_left (mul_pos h.r0 h.e0).le h.s0
        (by linarith [(h.q_mem (n+1)).1])) e
    have hd : A+(1-e)*m ≤ 1 := by linarith
    have hh : 0 < A+(1-e)*p (n+1) := by
      exact add_pos hA (mul_pos hgap (h.p_mem (n+1)).1)
    rw [p_ratio h n]
    change m ≤ p (n+1) / (A+(1-e)*p (n+1))
    apply (le_div_iff₀ hh).2
    have hmA := mul_le_mul_of_nonneg_left (show A ≤ 1-(1-e)*m by linarith) hm.le
    have hmP := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-(1-e)*m by linarith)
    nlinarith only [hmA, hmP]

theorem limit {e r s : ℝ} {q p : ℕ → ℝ} (h : Data e r s q p) :
    Tendsto q atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 (target e r s)) := by
  let Q := ⨅ n : ℕ, q n
  have hqbd : BddBelow (Set.range q) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (h.q_mem n).1.le
  have hq : Tendsto q atTop (𝓝 Q) := tendsto_atTop_ciInf (antitone_q h) hqbd
  have hQ1 : Q < 1 := lt_of_le_of_lt (ciInf_le hqbd 0) (h.q_mem 0).2
  obtain ⟨P, hp⟩ := converge_p h
  have hP0 : 0 ≤ P := ge_of_tendsto hp (.of_forall (fun n => (h.p_mem n).1.le))
  have hP1 : P ≤ 1 := le_of_tendsto hp (.of_forall (fun n => (h.p_mem n).2))
  have hb : Tendsto (fun n => branch e (p n)) atTop (𝓝 (branch e P)) :=
    (hp.const_mul (1-e)).const_add e
  have hqs : Tendsto (fun n => q (n+1)) atTop (𝓝 Q) :=
    (tendsto_add_atTop_iff_nat 1).mpr hq
  have hps : Tendsto (fun n => p (n+1)) atTop (𝓝 P) :=
    (tendsto_add_atTop_iff_nat 1).mpr hp
  have hqeq : Q * (1-Q+Q*branch e P) = Q*branch e P := by
    have heq (n : ℕ) : q (n+1)*(1-q n+q n*branch e (p n)) = q n*branch e (p n) := by
      have hb0 : 0 < branch e (p n) := by
        unfold branch
        exact add_pos h.e0 (mul_pos (sub_pos.mpr h.e1) (h.p_mem n).1)
      have hd : 0 < 1-q n+q n*branch e (p n) := by
        exact add_pos (sub_pos.mpr (h.q_mem n).2) (mul_pos (h.q_mem n).1 hb0)
      exact (eq_div_iff hd.ne').mp (h.q_step n)
    have hl := hqs.mul ((hq.const_sub 1).add (hq.mul hb))
    exact tendsto_nhds_unique (hl.congr' (.of_forall heq)) (hq.mul hb)
  have hpeq : P * ((Q+s)*branch e P+r*e) = (Q+s)*P := by
    have heq : ∀ᶠ n : ℕ in atTop, p (n+1)*((q n+s)*branch e (p n)+r*e) = (q n+s)*p n := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hb0 : 0 < branch e (p n) := by
        unfold branch
        exact add_pos h.e0 (mul_pos (sub_pos.mpr h.e1) (h.p_mem n).1)
      have hd : 0 < (q n+s)*branch e (p n)+r*e := by
        exact add_pos (mul_pos (add_pos (h.q_mem n).1 h.s0) hb0) (mul_pos h.r0 h.e0)
      exact (eq_div_iff hd.ne').mp (h.p_step n hn)
    have hl := hps.mul (((hq.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => s) atTop (𝓝 s))).mul hb).add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => r*e) atTop (𝓝 (r*e))))
    have hr := (hq.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => s) atTop (𝓝 s))).mul hp
    exact tendsto_nhds_unique (hl.congr' heq) hr
  have hPstrict : P < 1 := by
    by_contra hn
    have heq : P = 1 := le_antisymm hP1 (le_of_not_gt hn)
    rw [heq] at hpeq
    unfold branch at hpeq
    nlinarith [mul_pos h.r0 h.e0]
  have hbr : branch e P < 1 := by
    unfold branch
    nlinarith [mul_pos (sub_pos.mpr h.e1) (sub_pos.mpr hPstrict)]
  have hprod : Q * ((1-Q)*(1-branch e P)) = 0 := by nlinarith only [hqeq]
  have hzero : Q = 0 := (mul_eq_zero.mp hprod).resolve_right
    (mul_pos (sub_pos.mpr hQ1) (sub_pos.mpr hbr)).ne'
  have hvalue : P = target e r s := by
    rw [hzero, zero_add] at hpeq
    have hprod' : P * (s*branch e P+r*e-s) = 0 := by nlinarith only [hpeq]
    by_cases hPzero : P = 0
    · have hraw : 1-r*e/(s*(1-e)) ≤ 0 := by
        by_contra hn
        have ht : 0 < 1-r*e/(s*(1-e)) := lt_of_not_ge hn
        have hlb : min (p 1) (1-r*e/(s*(1-e))) ≤ P := ge_of_tendsto hps
          (.of_forall (lower_p h ht))
        have hm := lt_min (h.p_mem 1).1 ht
        linarith
      simpa [target, max_eq_right hraw] using hPzero
    · have hrel := (mul_eq_zero.mp hprod').resolve_left hPzero
      unfold branch at hrel
      have hd : 0 < s*(1-e) := mul_pos h.s0 (sub_pos.mpr h.e1)
      have hh0 : 1-P = r*e/(s*(1-e)) := by
        apply (eq_div_iff hd.ne').2
        nlinarith only [hrel]
      have hh : P = 1-r*e/(s*(1-e)) := by linarith
      have hraw : 0 ≤ 1-r*e/(s*(1-e)) := hh ▸ hP0
      simpa [target, max_eq_left hraw] using hh
  exact ⟨hzero ▸ hq, hvalue ▸ hp⟩

end
end FrontierRL.Hindsight.Injection
namespace FrontierRL.Hindsight
open Filter State
open scoped Topology
noncomputable section

open Injection

-- A design rule for the relative frequency of direct G commands in X.
theorem dose {e r s a : ℝ} (he' : e < 1)
    (hs : 0 < s) (ha : 0 < a) (ha' : a < 1) :
    a ≤ target e r s ↔ r*e / ((1-e)*(1-a)) ≤ s := by
  have ht := sub_pos.mpr he'
  have hv := sub_pos.mpr ha'
  rw [target, le_max_iff, or_iff_left (not_le_of_gt ha)]
  rw [le_sub_comm, div_le_iff₀ (mul_pos hs ht), div_le_iff₀ (mul_pos ht hv)]
  constructor <;> intro h <;> linarith only [h]

theorem dose_zero {e r s : ℝ} (he' : e < 1)
    (hs : 0 < s) : target e r s = 0 ↔ s ≤ r*e / (1-e) := by
  have ht := sub_pos.mpr he'
  rw [target, max_eq_right_iff, sub_nonpos, le_div_iff₀ (mul_pos hs ht),
    le_div_iff₀ ht, one_mul]

theorem joint_limit {e : ℕ → ℝ} {r k : ℝ} (he : ∀ i, 0 < e i ∧ e i < 1)
    (h0 : Tendsto e atTop (𝓝 0)) (hk : 0 < k) :
    Tendsto (fun i => target (e i) r (k * e i)) atTop (𝓝 (max (1-r/k) 0)) := by
  have h (i : ℕ) : r * e i / (k * e i * (1-e i)) = r / (k * (1-e i)) := by
    have hi := (he i).1
    have hc := sub_pos.mpr (he i).2
    field_simp
  simp only [target, h]
  have hden : Tendsto (fun i => k * (1-e i)) atTop (𝓝 k) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub h0).const_mul k
  exact ((tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := r)).div hden hk.ne')).max tendsto_const_nhds

end
end FrontierRL.Hindsight
namespace FrontierRL.Hindsight
open Filter State
open scoped Topology
noncomputable section

open Timing

def family : Prop :=
  kernel (world 0) ∧ certain (world 0) ∧
  (∀ s l g, 0 < fair s l g ∧ fair s l g < 1) ∧
  ∀ e : ℝ, 0 ≤ e → e < 1 → kernel (world e) ∧
    ∀ s a, rowChange (world e) (world 0) s a =
      if s = room ∧ a = false then 2 * e else 0

theorem checkedFamily : family :=
  ⟨world_kernel le_rfl zero_le_one, baseline, full_initialization,
    fun _ he he' => ⟨world_kernel he he'.le, distance he⟩⟩

def commands : Prop :=
  best (world 0) room false true = {true} ∧ best (world 0) start true true = Set.univ ∧
  ∀ r : ℝ, 0 < r → initial r room false true = 0 ∧
    critical (world 0) r room false true ∧ critical (world 0) r start true true

theorem checkedCommands : commands :=
  ⟨best_room, best_start, fun _ hr => support hr⟩

def population : Prop :=
  (∀ K : Dynamics, kernel K → ∀ r π, segments K r π (fun _ _ _ _ => 1) = 3 + r) ∧
  (∀ e r π, weights_ok e r π) ∧
  ∀ e r : ℝ, 0 ≤ e → e < 1 → 0 < r →
    (∀ n, Valid (train (world e) r n) ∧ interior (train (world e) r n)) ∧
    Orbit e r (qPath e r) (pPath e r) (bPath e r)

theorem checkedPopulation : population :=
  ⟨fun _ hk => total_segments hk, expand_events, fun _ _ he he' hr =>
    ⟨fun n => ⟨train_valid (world_kernel he he'.le) hr.le n, train_interior he he' hr n⟩,
      route he he' hr⟩⟩

def reference : Prop :=
  ∀ r : ℝ, 0 < r → limitMasses (world 0) r = {1} ∧
    ∀ n : ℕ, qPath 0 r (n+1) = 1/3 ∧ pPath 0 r (n+1) = 1 ∧ bPath 0 r (n+1) = 0

theorem checkedReference : reference := by
  intro r hr
  refine ⟨limits_one hr, ?_⟩
  intro n
  have h := route le_rfl zero_lt_one hr
  exact ⟨(h.no_noise rfl n).1, (h.no_noise rfl n).2, h.b_step n⟩

def fixed_updates : Prop :=
  ∀ (r : ℝ) (e : ℕ → ℝ), 0 < r → (∀ i, 0 ≤ e i ∧ e i < 1) →
    Tendsto e atTop (𝓝 0) → ∀ n : ℕ,
      Tendsto (fun i => qPath (e i) r (n+1)) atTop (𝓝 (1/3)) ∧
      Tendsto (fun i => pPath (e i) r (n+1)) atTop (𝓝 1)

theorem checkedFixed : fixed_updates :=
  fun _ _ hr he h0 n => Orbit.fixed_iteration (fun i => route (he i).1 (he i).2 hr) h0 n

def fixed_noise : Prop :=
  ∀ e r : ℝ, 0 < e → e < 1 → 0 < r →
    (Tendsto (qPath e r) atTop (𝓝 0) ∧ Tendsto (pPath e r) atTop (𝓝 0)) ∧
    (∃ π, Valid π ∧ cluster (world e) r π) ∧
    limitMasses (world e) r = {0}

theorem checkedNoise : fixed_noise :=
  fun _ _ he he' hr => ⟨(route he.le he' hr).positive_noise he,
    cluster_exists (world_kernel he.le he'.le) hr, limits_zero he he' hr⟩

def failure : Prop :=
  family ∧ commands ∧ population ∧ reference ∧ fixed_noise ∧
  ∀ r : ℝ, 0 < r → ¬ stable r ∧
    ∀ δ : ℝ, 0 < δ → ∃ K, nearby δ K ∧ limitMasses K r = {0} ∧ sInf (limitMasses K r) = 0

theorem checkedFailure : failure :=
  ⟨checkedFamily, checkedCommands, checkedPopulation, checkedReference, checkedNoise,
    fun _ hr => ⟨unstable hr, fun _ hd => arbitrarily_close hr hd⟩⟩

def reset_evaluation : Prop :=
  ∀ e r : ℝ, 0 ≤ e → e < 1 → 0 < r →
    IsGreatest {x | ∃ π, Valid π ∧ score (world e) r π = x} (optimum e r) ∧
    Tendsto (fun n => score (world e) r (train (world e) r n)) atTop (𝓝 (optimum e r))

theorem checkedReset : reset_evaluation :=
  fun _ _ he he' hr => ⟨optimal_score he' hr, trained_score he he' hr⟩

def masked_error : Prop :=
  ∀ e r : ℝ, 0 < e → e < 1 → 0 < r →
    (∀ n : ℕ, 1 ≤ n →
      optimum e r - score (world e) r (train (world e) r n) ≤ (1+2*r)*e / (1+r)) ∧
    IsGreatest {x | ∃ π, Valid π ∧ localSuccess e π = x} 1 ∧
    Tendsto (fun n => localSuccess e (train (world e) r n)) atTop (𝓝 e)

theorem checkedLocal : masked_error :=
  fun _ _ he he' hr =>
    ⟨uniformly_near he he' hr, local_optimum he', local_limit he he' hr⟩

def odds_curve : Prop :=
  ∀ (r : ℝ) (e : ℕ → ℝ), 0 < r → (∀ i, 0 < e i ∧ e i < 1) →
    Tendsto e atTop (𝓝 0) → Curve e r (fun i => qPath (e i) r)

theorem checkedCurve : odds_curve :=
  fun _ _ hr he h0 =>
    trajectory_limit (fun i => route (he i).1.le (he i).2 hr) (fun i => (he i).1) h0

def training_window : Prop :=
  ∀ (r : ℝ) (e : ℕ → ℝ), 0 < r → (∀ i, 0 < e i ∧ e i < 1) →
    Tendsto e atTop (𝓝 0) →
    ∀ (t : ℝ) (N : ℕ → ℕ), 0 < t → Tendsto (fun i => e i * (N i : ℝ)) atTop (𝓝 t) →
      (t < Real.log (3/2)/r → ∀ M : ℕ → ℕ, (∀ᶠ i in atTop, 1 ≤ M i ∧ M i ≤ N i) →
        Tendsto (fun i => pPath (e i) r (M i)) atTop (𝓝 1)) ∧
      (Real.log (3/2)/r < t → Tendsto (fun i => pPath (e i) r (N i)) atTop (𝓝 0))

theorem checkedWindow : training_window := by
  intro r e hr he h0 t N ht hN
  have h (i : ℕ) := route (he i).1.le (he i).2 hr
  have hp (i : ℕ) := (he i).1
  have hc := checkedCurve r e hr he h0
  exact ⟨fun hb M hM => p_before_cutoff hr h hp h0 hc t N M ht hb hN hM,
    fun hb => p_after_cutoff hr h hp h0 hc t N ht hb hN⟩

def crossing : Prop :=
  ∀ (r a : ℝ) (e : ℕ → ℝ), 0 < r → 0 < a → a < 1 →
    (∀ i, 0 < e i ∧ e i < 1) → Tendsto e atTop (𝓝 0) →
    let T := fun i => first_threshold (pPath (e i) r) a
    (∀ i, 1 ≤ T i ∧ pPath (e i) r (T i) ≤ a ∧
      ∀ n, 1 ≤ n → n < T i → a < pPath (e i) r n) ∧
    Tendsto (fun i => e i * (T i : ℝ)) atTop (𝓝 (Real.log (3/2)/r))

theorem checkedCrossing : crossing := by
  intro r a e hr ha ha' he h0
  have h (i : ℕ) := route (he i).1.le (he i).2 hr
  exact ⟨fun i => first_threshold_spec (h i) (he i).1 a ha,
    first_threshold_limit hr h (fun i => (he i).1) h0 (checkedCurve r e hr he h0) a ha ha'⟩

open Injection

def intervention : Prop :=
  ∀ e r s : ℝ, 0 < e → e < 1 → 0 < r → 0 < s →
    (∀ π, counts e r s π (fun _ _ _ _ => 1) = 3+r+s) ∧
    (∀ n, Valid (run e r s n)) ∧
    Tendsto (rootSeq e r s) atTop (𝓝 0) ∧
    Tendsto (goodSeq e r s) atTop (𝓝 (target e r s))

theorem checkedIntervention : intervention :=
  fun e r s he he' hr hs => ⟨total e r s, fun n => (invariant he he' hr hs n).1,
    Injection.limit (trajectory he he' hr hs)⟩

def design_rule : Prop :=
  intervention ∧
  (∀ e r s : ℝ, e < 1 → 0 < s →
    (target e r s = 0 ↔ s ≤ r*e / (1-e)) ∧
    ∀ a : ℝ, 0 < a → a < 1 →
      (a ≤ target e r s ↔ r*e / ((1-e)*(1-a)) ≤ s)) ∧
  ∀ (e : ℕ → ℝ) (r k : ℝ), (∀ i, 0 < e i ∧ e i < 1) →
    Tendsto e atTop (𝓝 0) → 0 < k →
    Tendsto (fun i => target (e i) r (k * e i)) atTop (𝓝 (max (1-r/k) 0))

theorem checkedDesign : design_rule :=
  ⟨checkedIntervention, fun _ _ _ he' hs =>
    ⟨dose_zero he' hs, fun _ ha ha' => dose he' hs ha ha'⟩,
    fun _ _ _ he h0 hk => joint_limit he h0 hk⟩

end
end FrontierRL.Hindsight

-- Public target comparisons and axiom reports.
example : FrontierRL.Hindsight.family := FrontierRL.Hindsight.checkedFamily
#print axioms FrontierRL.Hindsight.checkedFamily
example : FrontierRL.Hindsight.commands := FrontierRL.Hindsight.checkedCommands
#print axioms FrontierRL.Hindsight.checkedCommands
example : FrontierRL.Hindsight.population := FrontierRL.Hindsight.checkedPopulation
#print axioms FrontierRL.Hindsight.checkedPopulation
example : FrontierRL.Hindsight.reference := FrontierRL.Hindsight.checkedReference
#print axioms FrontierRL.Hindsight.checkedReference
example : FrontierRL.Hindsight.fixed_updates := FrontierRL.Hindsight.checkedFixed
#print axioms FrontierRL.Hindsight.checkedFixed
example : FrontierRL.Hindsight.fixed_noise := FrontierRL.Hindsight.checkedNoise
#print axioms FrontierRL.Hindsight.checkedNoise
example : FrontierRL.Hindsight.failure := FrontierRL.Hindsight.checkedFailure
#print axioms FrontierRL.Hindsight.checkedFailure
example : FrontierRL.Hindsight.reset_evaluation := FrontierRL.Hindsight.checkedReset
#print axioms FrontierRL.Hindsight.checkedReset
example : FrontierRL.Hindsight.masked_error := FrontierRL.Hindsight.checkedLocal
#print axioms FrontierRL.Hindsight.checkedLocal
example : FrontierRL.Hindsight.odds_curve := FrontierRL.Hindsight.checkedCurve
#print axioms FrontierRL.Hindsight.checkedCurve
example : FrontierRL.Hindsight.training_window := FrontierRL.Hindsight.checkedWindow
#print axioms FrontierRL.Hindsight.checkedWindow
example : FrontierRL.Hindsight.crossing := FrontierRL.Hindsight.checkedCrossing
#print axioms FrontierRL.Hindsight.checkedCrossing
example : FrontierRL.Hindsight.intervention := FrontierRL.Hindsight.checkedIntervention
#print axioms FrontierRL.Hindsight.checkedIntervention
example : FrontierRL.Hindsight.design_rule := FrontierRL.Hindsight.checkedDesign
#print axioms FrontierRL.Hindsight.checkedDesign

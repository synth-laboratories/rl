import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace FrontierRL.Replan
noncomputable section

-- H = 3, gamma = 1/2, d = 1. The task set is {-1, 1}. The true weight,
-- ridge parameter, feature bound and weight bound equal one. Noise is zero.
inductive State where
  | root | left | right | x | y | top | low | dead

structure World where
  next : State → Bool → State
  feature : State → ℝ
  policy : Bool → State → Bool

def task (z : Bool) : ℝ := if z then 1 else -1

-- The first action can vary. The policy indexed by z supplies the continuation.
def sf (m : World) (s : State) (a z : Bool) : ℝ :=
  let t := m.next s a
  let u := m.next t (m.policy z t)
  m.feature s + m.feature t / 2 + m.feature u / 4

def predicted (m : World) (s : State) (z : Bool) : ℝ :=
  sf m s (m.policy z s) z

def Greedy (m : World) : Prop :=
  ∀ s a z, task z * sf m s a z ≤ task z * predicted m s z

-- With true weight one and no noise, the design sum of squares is also
-- the sum of feature times reward. The ellipsoid has squared radius one.
def Feasible (b w : ℝ) : Prop :=
  (1+b) * (w - b/(1+b))^2 ≤ 1

-- An episode index, step, past sufficient statistic and observed state can
-- all affect the choice. Optimize the task and the confidence weight separately.
abbrev Select := ℕ → ℕ → ℝ → State → Bool

def Exact (m : World) (f : Select) : Prop :=
  ∀ k i b s, 0 ≤ b → ∃ w, Feasible b w ∧
    ∀ z r, Feasible b r → r * predicted m s z ≤ w * predicted m s (f k i b s)

abbrev Log := State × ℝ

def move (m : World) (f : Select) (k i : ℕ) (p : Log) : Log :=
  let z := f k i p.2 p.1
  (m.next p.1 (m.policy z p.1), p.2 + (m.feature p.1)^2)

def episode (m : World) (f : Select) (k : ℕ) (b : ℝ) : ℝ × ℝ :=
  let p := move m f k 0 (.root,b)
  let q := move m f k 1 p
  let r := move m f k 2 q
  (r.2, m.feature .root + m.feature p.1 / 2 + m.feature q.1 / 4)

-- Each reset starts at root without discarding the reward observations.
def run (m : World) (f : Select) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | k+1 =>
    let prev := run m f k
    let now := episode m f k prev.1
    (now.1, prev.2 + now.2)

def counterexample : Prop :=
  ∃ m : World,
    (∀ s, 0 ≤ m.feature s ∧ m.feature s ≤ 1) ∧ Greedy m ∧
    (∃ f, Exact m f) ∧
    (∀ b, 0 ≤ b → Feasible b 1) ∧
    ∀ f, Exact m f → ∀ n : ℕ,
      (run m f n).1 = (n:ℝ) ∧
      (n:ℝ) * predicted m .root true - (run m f n).2 = (n:ℝ) / 32

end
end FrontierRL.Replan
namespace FrontierRL.Replan
noncomputable section
open State

private def feature : State → ℝ
  | root => 1
  | left => 1/16
  | right => 0
  | x => 0
  | y => 1/4
  | top => 1
  | low => 3/4
  | dead => 0

-- At states with one outgoing edge the two action labels are interchangeable.
private def trans : State → Bool → State
  | root, a => if a then left else right
  | left, a => if a then x else y
  | right, a => if a then x else y
  | x, a => if a then top else low
  | y, _ => dead
  | top, _ => dead
  | low, _ => dead
  | dead, _ => dead

private def witness : World := ⟨trans, feature, fun z _ => z⟩

private theorem bounded (s) : 0 ≤ witness.feature s ∧ witness.feature s ≤ 1 := by
  cases s <;> norm_num [witness,feature]

private theorem greedy : Greedy witness := by
  intro s a z
  cases s <;> cases a <;> cases z <;> norm_num [task,predicted,sf,witness,feature,trans]

private theorem confidence (b : ℝ) (h : 0 ≤ b) : Feasible b 1 := by
  have hp : 0 < 1+b := by linarith
  have eq : (1+b) * (1-b/(1+b))^2 = 1/(1+b) := by
    field_simp
    ring
  unfold Feasible
  rw [eq]
  exact (div_le_iff₀ hp).mpr (by linarith)

private theorem endpoint (b : ℝ) (h : 0 ≤ b) :
    ∃ w, Feasible b w ∧ 1 ≤ w ∧ ∀ r, Feasible b r → r ≤ w := by
  let c := b/(1+b)
  let a := Real.sqrt (1/(1+b))
  have hp : 0 < 1+b := by linarith
  have aa : a^2 = 1/(1+b) := Real.sq_sqrt (by positivity)
  have pos : 0 ≤ a := Real.sqrt_nonneg _
  have upper (r) (hr : Feasible b r) : r ≤ c+a := by
    have hr' : (r-c)^2 ≤ a^2 := by
      rw [aa]
      exact (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le hr)
    by_contra! high
    nlinarith only [hr',mul_pos (show 0 < r-c-a by linarith) (show 0 < r-c+a by linarith)]
  refine ⟨c+a, ?_, upper 1 (confidence b h), upper⟩
  change (1+b) * (c+a-c)^2 ≤ 1
  rw [show c+a-c = a by ring,aa]
  exact le_of_eq (by field_simp)

private def best (_ _ : ℕ) (_ : ℝ) (s : State) : Bool :=
  match s with
  | root => false
  | _ => true

private theorem attainable : Exact witness best := by
  intro k i b s hb
  obtain ⟨w, hw, one, up⟩ := endpoint b hb
  refine ⟨w, hw, ?_⟩
  intro z r hr
  have nn : 0 ≤ predicted witness s z := by
    cases s <;> cases z <;> norm_num [predicted,sf,witness,feature,trans]
  have mx : predicted witness s z ≤ predicted witness s (best k i b s) := by
    cases s <;> cases z <;> norm_num [predicted,sf,witness,feature,trans,best]
  exact le_trans (mul_le_mul_of_nonneg_right (up r hr) nn)
    (mul_le_mul_of_nonneg_left mx (by linarith only [one]))

-- Even if a selector varies with time, the two choices affecting the score
-- are forced by strict inequalities and a strictly positive upper endpoint.
private theorem uniqueOnPath {f} (ex : Exact witness f) (k i : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    f k i b root = false ∧ f k i b right = true := by
  obtain ⟨w, hw, one, up⟩ := endpoint b hb
  constructor
  · obtain ⟨r,hr,hr'⟩ := ex k i b root hb
    have comp := hr' false w hw
    have small := up r hr
    cases v : f k i b root with
    | false => rfl
    | true =>
      rw [v] at comp
      norm_num [predicted,sf,witness,feature,trans] at comp
      linarith only [comp,small,one]
  · obtain ⟨r,hr,hr'⟩ := ex k i b right hb
    have comp := hr' true w hw
    have small := up r hr
    cases v : f k i b right with
    | false =>
      rw [v] at comp
      norm_num [predicted,sf,witness,feature,trans] at comp
      linarith only [comp,small,one]
    | true => rfl

private theorem once {f} (ex : Exact witness f) (k : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    episode witness f k b = (b+1,1) := by
  have first := (uniqueOnPath ex k 0 b hb).1
  have second := (uniqueOnPath ex k 1 (b+1) (by linarith)).2
  norm_num [episode,move,witness,feature,trans,first,second]

private theorem accumulated {f} (ex : Exact witness f) (n : ℕ) :
    run witness f n = ((n:ℝ),(n:ℝ)) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run,ih]
    simp [once ex n (n:ℝ) (by positivity)]

theorem checkedCounterexample : counterexample := by
  refine ⟨witness,bounded,greedy,⟨best,attainable⟩,confidence,?_⟩
  intro f ex n
  rw [accumulated ex n]
  constructor
  · rfl
  · norm_num [predicted,sf,witness,feature,trans]
    ring

end
end FrontierRL.Replan

-- Public target comparisons and axiom reports.
example : FrontierRL.Replan.counterexample := FrontierRL.Replan.checkedCounterexample
#print axioms FrontierRL.Replan.checkedCounterexample

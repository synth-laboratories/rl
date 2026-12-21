import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace FrontierRL.Rolling
noncomputable section

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Arcs (n : ℕ) := Finset (Edge n)
abbrev Terminal (n : ℕ) := Option (Fin n)
abbrev Scores (n : ℕ) := Terminal n → ℝ

variable {n : ℕ}

-- A nonempty directed path from a vertex to itself is a cycle.
def acyclic (A : Arcs n) : Prop :=
  ∀ x : Fin n, ¬ Relation.TransGen (fun i j => (i, j) ∈ A) x x

def contains (E : Arcs n) (k : ℕ) : Prop :=
  ∃ A : Arcs n, A ⊆ E ∧ acyclic A ∧ k ≤ A.card

-- Three decisions with two available actions. The reward at the root is zero.
-- A root observation consists of a comparison or a check for a sampled edge.
inductive Middle (n : ℕ)
  | direct (j : Fin n) (bonus : Bool)
  | flexible (i : Fin n)
  | safe

def next (e : Edge n) (test move : Bool) : Middle n :=
  if test then (if move then .safe else .direct e.2 false)
  else (if move then .flexible e.1 else .direct e.2 true)

def fee (n : ℕ) : ℝ := 1 / (16 * ((n : ℝ) + 1))

def middleReward : Middle n → ℝ
  | .direct _ true => fee n
  | _ => 0

def last : Middle n → Bool → Terminal n
  | .direct j _, _ => some j
  | .flexible i, a => if a then none else some i
  | .safe, _ => none

-- At the last decision the two actions agree. The fair bit is independent
-- of the first observation and is visible only after leaving the root.
def payoff (bit : Bool) : Terminal n → ℝ
  | some _ => if bit then 1 else 0
  | none => 1 / 4

def best (w : Scores n) (s : Middle n) : ℝ :=
  middleReward s + max (w (last s false)) (w (last s true))

-- Only the first action of an optimal visible plan is committed.
-- Allow ties to depend on the sampled edge even when the check hides its tail.
abbrev Play (n : ℕ) := Edge n → Bool → Bool

def follows (w : Scores n) (p : Play n) : Prop :=
  ∀ e test move, best w (next e test move) ≤ best w (next e test (p e test))

-- After the window slides, maximize the actual two remaining rewards.
def actual (s : Middle n) : ℝ :=
  (best (payoff false) s + best (payoff true) s) / 2

def pairReturn (p : Play n) (e : Edge n) : ℝ :=
  actual (next e false (p e false)) + actual (next e true (p e true))

-- Each of the two observations per edge has mass 1 / (2 * |E|).
def value (E : Arcs n) (p : Play n) : ℝ :=
  (∑ e ∈ E, pairReturn p e) / (2 * (E.card : ℝ))

def threshold (E : Arcs n) (k : ℕ) : ℝ :=
  ((E.card : ℝ) * (1 + fee n) + (k : ℝ) * (1 / 8 - fee n)) / (2 * (E.card : ℝ))

def kept (E : Arcs n) (w : Scores n) : Arcs n :=
  E.filter fun e => w (some e.2) < w (some e.1)

def grid (rank : Fin n → Fin n) : Scores n
  | none => 0
  | some i => ((rank i).val + (1 : ℝ)) / ((n : ℝ) + 1)

-- A score table and every compatible first action produce an acyclic certificate.
def extraction : Prop :=
  ∀ (n : ℕ) (E : Arcs n) (w : Scores n) (p : Play n), E.Nonempty → follows w p →
    kept E w ⊆ E ∧ acyclic (kept E w) ∧ value E p ≤ threshold E (kept E w).card

-- Every acyclic set has one bounded rational table that works for every tie rule.
def synthesis : Prop :=
  ∀ (n : ℕ) (E A : Arcs n), E.Nonempty → A ⊆ E → acyclic A →
    ∃ rank : Fin n → Fin n, (∀ t, 0 ≤ grid rank t ∧ grid rank t ≤ 1) ∧
      ∀ p, follows (grid rank) p → threshold E A.card ≤ value E p

-- A concrete choice rule establishes that the universal statement is inhabited.
def directTies (w : Scores n) : Play n :=
  fun e test => decide (best w (next e test false) < best w (next e test true))

def feasible : Prop := ∀ (n : ℕ) (w : Scores n), follows w (directTies w)

def reduction : Prop :=
  ∀ (n : ℕ) (E : Arcs n) (k : ℕ) (rule : Scores n → Play n), E.Nonempty →
    (∀ w, follows w (rule w)) →
    (contains E k ↔ ∃ w, threshold E k ≤ value E (rule w))

end
end FrontierRL.Rolling
set_option autoImplicit false
namespace FrontierRL.Rolling
noncomputable section
variable {n : ℕ}

-- Strict descent forbids a directed return path.
theorem noCycle (E : Arcs n) (w : Scores n) : acyclic (kept E w) := by
  have down : ∀ {x y : Fin n},
      Relation.TransGen (fun i j => (i, j) ∈ kept E w) x y →
        w (some y) < w (some x) := by
    intro x y path
    induction path with
    | single edge => exact (Finset.mem_filter.mp edge).2
    | tail _ edge ih => exact lt_trans (Finset.mem_filter.mp edge).2 ih
  intro x path
  exact (lt_irrefl _) (down path)

-- The number of reachable descendants is a bounded topological rank.
theorem ranks {A : Arcs n} (acy : acyclic A) :
    ∃ r : Fin n → Fin n, ∀ e ∈ A, (r e.2).val < (r e.1).val := by
  classical
  let descendants := fun x : Fin n =>
    Finset.univ.filter fun y => Relation.TransGen (fun i j => (i, j) ∈ A) x y
  have miss (x : Fin n) : x ∉ descendants x := by
    intro hx
    exact acy x (Finset.mem_filter.mp hx).2
  have small (x : Fin n) : (descendants x).card < n := by
    simpa using Finset.card_lt_univ_of_notMem (miss x)
  refine ⟨fun i => ⟨_, small i⟩, ?_⟩
  rintro ⟨i, j⟩ he
  change (descendants j).card < (descendants i).card
  apply Finset.card_lt_card
  constructor
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .head he (Finset.mem_filter.mp hy).2⟩
  · intro rev
    exact miss j (rev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single he⟩))

theorem feeBounds (n : ℕ) : 0 < fee n ∧ fee n < 1 / 8 := by
  unfold fee
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem gridPos (r : Fin n → Fin n) (i : Fin n) : 0 < grid r (some i) := by
  simp only [grid]
  positivity

theorem gridBounds (r : Fin n → Fin n) (t : Terminal n) :
    0 ≤ grid r t ∧ grid r t ≤ 1 := by
  cases t with
  | none => norm_num [grid]
  | some i =>
    refine ⟨(gridPos r i).le, ?_⟩
    rw [grid, div_le_one (by positivity)]
    have smaller : ((r i).val : ℝ) < (n : ℝ) := by exact_mod_cast (r i).isLt
    linarith

theorem spacing (r : Fin n → Fin n) {i j : Fin n} (h : (r j).val < (r i).val) :
    fee n + grid r (some j) < grid r (some i) := by
  have step : ((r j).val : ℝ) + 1 ≤ (r i).val := by
    exact_mod_cast h
  simp only [fee, grid]
  field_simp
  linarith

end
end FrontierRL.Rolling
set_option autoImplicit false
namespace FrontierRL.Rolling
noncomputable section
variable {n : ℕ}

-- A deterministic selector exists for every table, including ties.
theorem checkedFeasible : feasible := by
  intro n w e test move
  simp only [directTies]
  by_cases cmp : best w (next e test false) < best w (next e test true)
  · rw [decide_eq_true cmp]
    cases move
    · exact cmp.le
    · exact le_rfl
  · rw [decide_eq_false cmp]
    cases move
    · exact le_rfl
    · exact le_of_not_gt cmp

-- A flexible first move is evaluated at the updated preview.
theorem actualFlexible (i : Fin n) : actual (.flexible i) = 5 / 8 := by
  norm_num [actual, best, middleReward, last, payoff, max_def]

theorem pairLaw (p : Play n) (e : Edge n) :
    pairReturn p e = 1 + fee n + (if p e false then 1 / 8 - fee n else 0)
      - (if p e true then 1 / 4 else 0) := by
  unfold pairReturn
  cases p e false <;> cases p e true <;>
    norm_num [next, actual, best, middleReward, last, payoff, max_def] <;> ring

-- Taking the flexible move without losing the check forces strict score descent.
theorem selected {w : Scores n} {p : Play n} (h : follows w p) (e : Edge n)
    (move : p e false = true) (test : p e true = false) :
    w (some e.2) < w (some e.1) := by
  have edge := h e false false
  have check := h e true true
  simp [move, next, best, middleReward, last] at edge
  simp [test, next, best, middleReward, last] at check
  have larger : w (some e.2) < max (w (some e.1)) (w none) :=
    lt_of_lt_of_le (lt_add_of_pos_left _ (feeBounds n).1) (le_max_iff.mpr edge)
  exact (lt_max_iff.mp larger).resolve_right (not_lt.mpr check)

def pairBound (n : ℕ) (S : Arcs n) (e : Edge n) : ℝ :=
  1 + fee n + (if e ∈ S then 1 else 0) * (1 / 8 - fee n)

theorem pairUpper {E : Arcs n} {w : Scores n} {p : Play n} (h : follows w p)
    {e : Edge n} (he : e ∈ E) : pairReturn p e ≤ pairBound n (kept E w) e := by
  rw [pairLaw, pairBound]
  have lo := (feeBounds n).1
  have hi := (feeBounds n).2
  by_cases keptEdge : e ∈ kept E w
  · rw [if_pos keptEdge]
    split_ifs <;> linarith
  · rw [if_neg keptEdge]
    cases move : p e false <;> cases test : p e true
    · norm_num
    · norm_num
    · exact False.elim (keptEdge (Finset.mem_filter.mpr ⟨he, selected h e move test⟩))
    · norm_num
      linarith

-- A grid table never selects the safe branch on a check.
theorem avoidsSafe {r : Fin n → Fin n} {p : Play n} (h : follows (grid r) p) (e : Edge n) :
    p e true = false := by
  cases t : p e true with
  | false => rfl
  | true =>
    have c := h e true false
    simp [t, next, best, middleReward, last] at c
    exact False.elim ((gridPos r e.2).not_ge c)

theorem takesFlexible {r : Fin n → Fin n} {p : Play n} (h : follows (grid r) p)
    (e : Edge n) (lt : (r e.2).val < (r e.1).val) : p e false = true := by
  cases m : p e false with
  | true => rfl
  | false =>
    have c := h e false true
    simp [m, next, best, middleReward, last] at c
    exact False.elim ((spacing r lt).not_ge c.1)

theorem pairLower {r : Fin n → Fin n} {p : Play n} (h : follows (grid r) p)
    (A : Arcs n) (ranked : ∀ e ∈ A, (r e.2).val < (r e.1).val) (e : Edge n) :
    pairBound n A e ≤ pairReturn p e := by
  rw [pairBound, pairLaw, avoidsSafe h e]
  by_cases ha : e ∈ A
  · rw [if_pos ha, takesFlexible h e (ranked e ha)]
    simp
  · rw [if_neg ha]
    cases p e false <;> simp
    simpa using (feeBounds n).2.le

end
end FrontierRL.Rolling
set_option autoImplicit false
namespace FrontierRL.Rolling
noncomputable section
variable {n : ℕ}

theorem denominator {E : Arcs n} (he : E.Nonempty) :
    0 < 2 * (E.card : ℝ) := by
  have hc : 0 < E.card := Finset.card_pos.mpr he
  positivity

theorem countIdentity {E A : Arcs n} (sub : A ⊆ E) :
    threshold E A.card = (∑ e ∈ E, pairBound n A e) / (2 * (E.card : ℝ)) := by
  have counted : (∑ e ∈ E, if e ∈ A then (1 : ℝ) else 0) = A.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr sub, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [threshold, pairBound, Finset.sum_add_distrib, ← Finset.sum_mul, counted,
    Finset.sum_const, nsmul_eq_mul, mul_add]

theorem checkedExtraction : extraction := by
  intro n E w p he hp
  have sub : kept E w ⊆ E := Finset.filter_subset _ _
  refine ⟨sub, noCycle E w, ?_⟩
  rw [value, countIdentity sub, div_le_div_iff_of_pos_right (denominator he)]
  exact Finset.sum_le_sum fun _ h => pairUpper hp h

theorem checkedSynthesis : synthesis := by
  intro n E A he sub ha
  obtain ⟨r, rank⟩ := ranks ha
  refine ⟨r, gridBounds r, fun p hp => ?_⟩
  rw [value, countIdentity sub, div_le_div_iff_of_pos_right (denominator he)]
  exact Finset.sum_le_sum fun e _ => pairLower hp A rank e

theorem thresholdOrder {E : Arcs n} (he : E.Nonempty) (i j : ℕ) :
    threshold E i ≤ threshold E j ↔ i ≤ j := by
  have pos : (0 : ℝ) < 1 / 8 - fee n := sub_pos.mpr (feeBounds n).2
  rw [threshold, threshold, div_le_div_iff_of_pos_right (denominator he),
    add_le_add_iff_left, mul_le_mul_iff_left₀ pos]
  exact Nat.cast_le

theorem checkedReduction : reduction := by
  intro n E k rule he ok
  constructor
  · rintro ⟨A, sub, acy, enough⟩
    obtain ⟨r, _, guarantee⟩ := checkedSynthesis n E A he sub acy
    exact ⟨grid r, ((thresholdOrder he _ _).mpr enough).trans (guarantee _ (ok _))⟩
  · rintro ⟨w, high⟩
    obtain ⟨sub, acy, bound⟩ := checkedExtraction n E w _ he (ok w)
    exact ⟨kept E w, sub, acy, (thresholdOrder he _ _).mp (high.trans bound)⟩

end
end FrontierRL.Rolling

-- Public target comparisons and axiom reports.
example : FrontierRL.Rolling.feasible := FrontierRL.Rolling.checkedFeasible
#print axioms FrontierRL.Rolling.checkedFeasible
example : FrontierRL.Rolling.extraction := FrontierRL.Rolling.checkedExtraction
#print axioms FrontierRL.Rolling.checkedExtraction
example : FrontierRL.Rolling.synthesis := FrontierRL.Rolling.checkedSynthesis
#print axioms FrontierRL.Rolling.checkedSynthesis
example : FrontierRL.Rolling.reduction := FrontierRL.Rolling.checkedReduction
#print axioms FrontierRL.Rolling.checkedReduction

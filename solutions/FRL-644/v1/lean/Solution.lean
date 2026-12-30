import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Imitating distributions of state paths

Each branch carries two probability laws and two error charges. A charge
can be large on paths of little probability under the law paying for it.
The recursion caps charges at each leaf before averaging and allows a
different split after every history. The proof keeps a reserve for earlier
charges to handle branches that reach the cap.
-/

namespace BlindImitation
noncomputable section
open Finset

variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ

structure Law (n : ℕ) where
  prob : Vec n
  nn : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1

def sqd (p q : ℝ) := (Real.sqrt p-Real.sqrt q)^2
def affinity (p q : ℝ) := Real.sqrt p * Real.sqrt q
def hell (P Q : Law n) := ∑ i, sqd (P.prob i) (Q.prob i)

def sqd_nn_stmt : Prop := ∀ p q, 0 ≤ sqd p q

theorem sqd_nn : sqd_nn_stmt := by
  intro p q
  exact sq_nonneg _

def positive_affinity_stmt : Prop := ∀ p q, 0 ≤ affinity p q

theorem positive_affinity : positive_affinity_stmt := by
  intro p q
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

def sqd_expand_stmt : Prop :=
  ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → sqd p q = p+q-2*affinity p q

theorem sqd_expand : sqd_expand_stmt := by
  intro p q hp hq
  unfold sqd affinity
  rw [sub_sq,Real.sq_sqrt hp,Real.sq_sqrt hq]
  ring

def sqd_upper_stmt : Prop :=
  ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → sqd p q ≤ p+q

theorem sqd_upper : sqd_upper_stmt := by
  intro p q hp hq
  rw [sqd_expand hp hq]
  linarith only [positive_affinity p q]

def scaled_sum_stmt : Prop :=
  ∀ {n} (P : Law n) (p : ℝ), (∑ i, p*P.prob i) = p

theorem scaled_sum : scaled_sum_stmt := by
  intro n P p
  rw [← mul_sum,P.total,mul_one]

def hell_nn_stmt : Prop := ∀ {n} (P Q : Law n), 0 ≤ hell P Q

theorem hell_nn : hell_nn_stmt := by
  intro n P Q
  exact sum_nonneg fun _ _ => sqd_nn _ _

def expand_hell_stmt : Prop :=
  ∀ {n} (P Q : Law n), hell P Q =
    2-2*(∑ i, affinity (P.prob i) (Q.prob i))

theorem expand_hell : expand_hell_stmt := by
  intro n P Q
  calc
    _ = ∑ i, (P.prob i+Q.prob i-2*affinity (P.prob i) (Q.prob i)) :=
      sum_congr rfl fun i _ => sqd_expand (P.nn i) (Q.nn i)
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,P.total,Q.total,← mul_sum]
      ring

def branch_hell_stmt : Prop :=
  ∀ {n} (P Q : Law n) {p q : ℝ}, 0 ≤ p → 0 ≤ q →
    ∑ i, sqd (p*P.prob i) (q*Q.prob i) = sqd p q + affinity p q * hell P Q

theorem branch_hell : branch_hell_stmt := by
  intro n P Q p q hp hq
  calc
    _ = ∑ i, (p*P.prob i+q*Q.prob i-
        (2*affinity p q)*affinity (P.prob i) (Q.prob i)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sqd_expand (mul_nonneg hp (P.nn i)) (mul_nonneg hq (Q.nn i))]
      unfold affinity
      rw [Real.sqrt_mul hp,Real.sqrt_mul hq]
      ring
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,scaled_sum,scaled_sum,← mul_sum,
        sqd_expand hp hq,expand_hell]
      ring

/-! ## Local comparisons between the two incoming masses -/

def closeMass (p q : ℝ) := Real.sqrt p ≤ 2*Real.sqrt q ∧ Real.sqrt q ≤ 2*Real.sqrt p

def close_bounds_stmt : Prop :=
  ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → closeMass p q →
    affinity p q ≤ 2*p ∧ affinity p q ≤ 2*q ∧
      p ≤ 2*affinity p q ∧ q ≤ 2*affinity p q

theorem close_bounds : close_bounds_stmt := by
  rintro p q hp hq ⟨ha,hb⟩
  have ha₁ := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg p)
  have ha₂ := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg q)
  have hb₁ := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg p)
  have hb₂ := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg q)
  unfold affinity
  have hu := Real.sq_sqrt hp
  have hv := Real.sq_sqrt hq
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

def far_scalar_stmt : Prop :=
  ∀ {x y : ℝ}, 0 ≤ y → 2*y ≤ x →
    x^2+y^2 ≤ 5*(x-y)^2 ∧ x^2 ≤ 4*(x-y)^2 ∧ y^2 ≤ 4*(x-y)^2

theorem far_scalar : far_scalar_stmt := by
  intro x y hy h
  have ht := sub_nonneg.mpr h
  have hu := sq_nonneg (x-2*y)
  have hv := mul_nonneg ht hy
  refine ⟨?_,?_,?_⟩ <;> linarith only [hu,hv,sq_nonneg y]

def far_bounds_stmt : Prop :=
  ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → ¬ closeMass p q →
    p+q ≤ 5*sqd p q ∧ p ≤ 4*sqd p q ∧ q ≤ 4*sqd p q

theorem far_bounds : far_bounds_stmt := by
  intro p q hp hq h
  unfold closeMass at h
  unfold sqd
  rcases not_and_or.mp h with h|h
  · have ht := far_scalar (Real.sqrt_nonneg q) (le_of_not_ge h)
    rwa [Real.sq_sqrt hp,Real.sq_sqrt hq] at ht
  have ht := far_scalar (Real.sqrt_nonneg p) (le_of_not_ge h)
  rw [Real.sq_sqrt hq,Real.sq_sqrt hp] at ht
  rw [add_comm p q,sub_sq_comm (Real.sqrt p) (Real.sqrt q)]
  exact ⟨ht.1,ht.2.2,ht.2.1⟩

def spend_stmt : Prop :=
  ∀ {p q a b h : ℝ}, 0 ≤ p → 0 ≤ q → closeMass p q →
    0 ≤ a → 0 ≤ b → h ≤ a+b →
    5*affinity p q*h ≤ 10*(p*a + q*b)

theorem spend : spend_stmt := by
  intro p q a b h hp hq hc ha hb hh
  have he := close_bounds hp hq hc
  linarith only [mul_le_mul_of_nonneg_left hh (positive_affinity p q),
    mul_le_mul_of_nonneg_right he.1 ha,mul_le_mul_of_nonneg_right he.2.1 hb]

/-! ## Finite trees and the two probability flows -/

structure Node (n : ℕ) where
  P : Law n
  Q : Law n
  a : ℝ
  b : ℝ
  left : 0 ≤ a
  right : 0 ≤ b
  covers : hell P Q ≤ a+b

inductive Tree (n : ℕ) where
  | leaf
  | fork (z : Node n) (next : Fin n → Tree n)

def divergence : Tree n → ℝ → ℝ → ℝ
  | .leaf,p,q => sqd p q
  | .fork z k,p,q => ∑ i, divergence (k i) (p*z.P.prob i) (q*z.Q.prob i)

def absGap : Tree n → ℝ → ℝ → ℝ
  | .leaf,p,q => |p-q|
  | .fork z k,p,q => ∑ i, absGap (k i) (p*z.P.prob i) (q*z.Q.prob i)

def costs (L : Node n → Law n) (f : Node n → ℝ) : Tree n → ℝ → ℝ → ℝ
  | .leaf,p,s => p*min 1 s
  | .fork z k,p,s => ∑ i, costs L f (k i) (p*(L z).prob i) (s+f z)

def localGap (z : Node n) := hell z.P z.Q

def bounds_stmt : Prop :=
  ∀ {n} (T : Tree n) {p q : ℝ}, 0 ≤ p → 0 ≤ q →
    sqd p q ≤ divergence T p q ∧ divergence T p q ≤ p+q

theorem bounds : bounds_stmt := by
  intro n T
  induction T with
  | leaf => exact fun hp hq => ⟨le_rfl,sqd_upper hp hq⟩
  | fork z k ih =>
    intro p q hp hq
    have hs (i : Fin n) := ih i (mul_nonneg hp (z.P.nn i)) (mul_nonneg hq (z.Q.nn i))
    rw [divergence]
    constructor
    · have hsum := sum_le_sum (s := univ) (fun i _ => (hs i).1)
      rw [branch_hell z.P z.Q hp hq] at hsum
      exact (le_add_of_nonneg_right
        (mul_nonneg (positive_affinity p q) (hell_nn z.P z.Q))).trans hsum
    · have hsum := sum_le_sum (s := univ) (fun i _ => (hs i).2)
      rwa [sum_add_distrib,scaled_sum,scaled_sum] at hsum

def min_next_stmt : Prop :=
  ∀ {x z : ℝ}, 0 ≤ z → min 1 x ≤ min 1 (x+z) ∧ min 1 (x+z) ≤ min 1 x + z

theorem min_next : min_next_stmt := by
  intro x z hz
  refine ⟨min_le_min_left _ (le_add_of_nonneg_right hz),?_⟩
  rcases le_total 1 x with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hz)
  rw [min_eq_right h]
  exact min_le_right _ _

def cost_bounds_stmt : Prop :=
  ∀ {n} (L : Node n → Law n) (f : Node n → ℝ), (∀ z, 0 ≤ f z) →
    ∀ (T : Tree n) {p : ℝ} (s : ℝ), 0 ≤ p →
      p*min 1 s ≤ costs L f T p s ∧ costs L f T p s ≤ p

theorem cost_bounds : cost_bounds_stmt := by
  intro n L f hf T
  induction T with
  | leaf =>
    intro p s hp
    exact ⟨le_rfl,mul_le_of_le_one_right hp (min_le_left _ _)⟩
  | fork z k ih =>
    intro p s hp
    have hg (i : Fin n) := ih i (s+f z) (mul_nonneg hp ((L z).nn i))
    rw [costs]
    constructor
    · have hs := sum_le_sum (s := univ) (fun i _ => (hg i).1)
      rw [← sum_mul,scaled_sum] at hs
      exact (mul_le_mul_of_nonneg_left (min_next (x := s) (hf z)).1 hp).trans hs
    · have hs := sum_le_sum (s := univ) (fun i _ => (hg i).2)
      rwa [scaled_sum] at hs

def cost_full_stmt : Prop :=
  ∀ {n} (L : Node n → Law n) (f : Node n → ℝ), (∀ z, 0 ≤ f z) →
    ∀ (z : Node n) (k : Fin n → Tree n) {p s : ℝ},
      0 ≤ p → 1 ≤ s+f z → costs L f (.fork z k) p s = p

theorem cost_full : cost_full_stmt := by
  intro n L f hf z k p s hp h
  refine le_antisymm (cost_bounds L f hf _ _ hp).2 ?_
  have hg (i : Fin n) :=
    (cost_bounds L f hf (k i) (s+f z) (mul_nonneg hp ((L z).nn i))).1
  have hs := sum_le_sum (s := univ) (fun i _ => hg i)
  rw [min_eq_left h,← sum_mul,scaled_sum,mul_one] at hs
  rw [costs]
  exact hs

/-! ## Accounting for a saturated budget or an imbalance -/

def bill (T : Tree n) (p q s t : ℝ) :=
  costs Node.P Node.a T p s + costs Node.Q Node.b T q t

def statement (T : Tree n) (p q s t : ℝ) :=
  divergence T p q + 10*(p*s+q*t) ≤ 5*sqd p q + 14*bill T p q s t

def light_stmt : Prop :=
  ∀ {n} (T : Tree n) {p q s t : ℝ},
    0 ≤ p → 0 ≤ q → s ≤ 1 → t ≤ 1 → p*s+q*t ≤ bill T p q s t

theorem light : light_stmt := by
  intro n T p q s t hp hq hs ht
  have ha := (cost_bounds Node.P Node.a Node.left T s hp).1
  have hb := (cost_bounds Node.Q Node.b Node.right T t hq).1
  rw [min_eq_right hs] at ha
  rw [min_eq_right ht] at hb
  exact add_le_add ha hb

def discharge_stmt : Prop :=
  ∀ {n} (T : Tree n) {p q s t : ℝ},
    0 ≤ p → 0 ≤ q → 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
    divergence T p q ≤ 5*sqd p q + 4*bill T p q s t → statement T p q s t

theorem discharge : discharge_stmt := by
  intro n T p q s t hp hq _ hs _ ht h
  unfold statement
  linarith only [h,light T hp hq hs ht]

def spill_stmt : Prop :=
  ∀ {n} (z : Node n) (k : Fin n → Tree n) {p q s t : ℝ},
    0 ≤ p → 0 ≤ q → 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
    (¬ closeMass p q ∨ 1 ≤ s+z.a ∨ 1 ≤ t+z.b) →
    statement (.fork z k) p q s t

theorem spill : spill_stmt := by
  intro n z k p q s t hp hq hs hs' ht ht' h
  refine discharge _ hp hq hs hs' ht ht' ?_
  have hu := (bounds (.fork z k) hp hq).2
  have hd := sqd_nn p q
  have he := sqd_expand hp hq
  have hl := (add_nonneg (mul_nonneg hp hs) (mul_nonneg hq ht)).trans
    (light (.fork z k) hp hq hs' ht')
  by_cases hc : closeMass p q
  · have hb := close_bounds hp hq hc
    rcases h.resolve_left (not_not.mpr hc) with h|h
    · have h₀ : 0 ≤ costs Node.Q Node.b (.fork z k) q t :=
        (mul_nonneg hq (le_min zero_le_one ht)).trans
          (cost_bounds Node.Q Node.b Node.right _ _ hq).1
      unfold bill
      rw [cost_full Node.P Node.a Node.left z k hp h]
      linarith only [hu,hb.1,he,hd,h₀]
    · have h₀ : 0 ≤ costs Node.P Node.a (.fork z k) p s :=
        (mul_nonneg hp (le_min zero_le_one hs)).trans
          (cost_bounds Node.P Node.a Node.left _ _ hp).1
      unfold bill
      rw [cost_full Node.Q Node.b Node.right z k hq h]
      linarith only [hu,hb.2.1,he,hd,h₀]
  linarith only [hu,(far_bounds hp hq hc).1,hl]

def bill_fork_stmt : Prop :=
  ∀ {n} (z : Node n) (k : Fin n → Tree n) (p q s t : ℝ),
    bill (.fork z k) p q s t =
    ∑ i, bill (k i) (p*z.P.prob i) (q*z.Q.prob i) (s+z.a) (t+z.b)

theorem bill_fork : bill_fork_stmt := by
  intro n z k p q s t
  unfold bill
  rw [costs,costs,sum_add_distrib]

def small_fork_stmt : Prop :=
  ∀ {n} (z : Node n) (k : Fin n → Tree n) {p q s t : ℝ},
    0 ≤ p → 0 ≤ q → closeMass p q →
    (∀ i, statement (k i) (p*z.P.prob i) (q*z.Q.prob i) (s+z.a) (t+z.b)) →
      statement (.fork z k) p q s t

theorem small_fork : small_fork_stmt := by
  intro n z k p q s t hp hq hc h
  unfold statement at h ⊢
  have hg := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← sum_mul,← sum_mul,
    scaled_sum,scaled_sum,sum_add_distrib,← mul_sum,← mul_sum,
    branch_hell z.P z.Q hp hq] at hg
  rw [divergence,bill_fork]
  linarith only [hg,spend hp hq hc z.left z.right z.covers]

def path_bound_stmt : Prop :=
  ∀ {n} (T : Tree n) {p q s t : ℝ},
    0 ≤ p → 0 ≤ q → 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
    statement T p q s t

theorem path_bound : path_bound_stmt := by
  intro n T
  induction T with
  | leaf =>
    intro p q s t hp hq hs hs' ht ht'
    refine discharge .leaf hp hq hs hs' ht ht' ?_
    have hb := (add_nonneg (mul_nonneg hp hs) (mul_nonneg hq ht)).trans
      (light (Tree.leaf (n := n)) hp hq hs' ht')
    rw [divergence]
    linarith only [sqd_nn p q,hb]
  | fork z k ih =>
    intro p q s t hp hq hs hs' ht ht'
    by_cases h : ¬ closeMass p q ∨ 1 ≤ s+z.a ∨ 1 ≤ t+z.b
    · exact spill z k hp hq hs hs' ht ht' h
    push_neg at h
    exact small_fork z k hp hq h.1 fun i =>
      ih i (mul_nonneg hp (z.P.nn i)) (mul_nonneg hq (z.Q.nn i))
        (add_nonneg hs z.left) h.2.1.le (add_nonneg ht z.right) h.2.2.le

def two_costs_stmt : Prop :=
  ∀ {n} (T : Tree n),
    divergence T 1 1 ≤ 14*(costs Node.P Node.a T 1 0 + costs Node.Q Node.b T 1 0)

theorem two_costs : two_costs_stmt := by
  intro n T
  have h := path_bound T zero_le_one zero_le_one (le_refl 0) zero_le_one
    (le_refl 0) zero_le_one
  simpa [statement,sqd,bill] using h

/-! ## The capped sum of the full local discrepancies on either side -/

def side (b : Bool) (p q : ℝ) := if b then p else q
def chooseLaw (b : Bool) (z : Node n) := if b then z.P else z.Q

def one_flow_stmt : Prop :=
  ∀ {n} (z : Node n) (b : Bool) (p q : ℝ) (i : Fin n),
    side b (p*z.P.prob i) (q*z.Q.prob i) = side b p q * (chooseLaw b z).prob i

theorem one_flow : one_flow_stmt := by
  intro n z b p q i
  cases b <;> rfl

def reverse_step_stmt : Prop :=
  ∀ {n} (z : Node n) (k : Fin n → Tree n) (b : Bool) {p q s : ℝ},
    0 ≤ p → 0 ≤ q → closeMass p q →
    (∀ i, costs (chooseLaw b) localGap (k i)
        (side b (p*z.P.prob i) (q*z.Q.prob i)) (s+localGap z) +
        2*sqd (p*z.P.prob i) (q*z.Q.prob i) ≤
      6*divergence (k i) (p*z.P.prob i) (q*z.Q.prob i) +
        side b (p*z.P.prob i) (q*z.Q.prob i)*(s+localGap z)) →
    costs (chooseLaw b) localGap (.fork z k) (side b p q) s + 2*sqd p q ≤
      6*divergence (.fork z k) p q + side b p q * s

theorem reverse_step : reverse_step_stmt := by
  intro n z k b p q s hp hq hc h
  have he := close_bounds hp hq hc
  have hv : side b p q ≤ 2*affinity p q := by
    cases b
    · exact he.2.2.2
    · exact he.2.2.1
  have hu := mul_le_mul_of_nonneg_right hv (hell_nn z.P z.Q)
  have hf (i : Fin n) := one_flow z b p q i
  simp only [hf] at h
  have hg := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib,← mul_sum,branch_hell z.P z.Q hp hq,
    sum_add_distrib,← mul_sum,← sum_mul,scaled_sum] at hg
  rw [costs,divergence]
  unfold localGap at hg ⊢
  linarith only [hu,hg]

def reverse_path_stmt : Prop :=
  ∀ {n} (T : Tree n) (b : Bool) {p q s : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ s →
    costs (chooseLaw b) localGap T (side b p q) s + 2*sqd p q ≤
      6*divergence T p q + side b p q*s

theorem reverse_path : reverse_path_stmt := by
  intro n T b
  induction T with
  | leaf =>
    intro p q s hp hq _
    have hr : 0 ≤ side b p q := by cases b <;> assumption
    rw [costs,divergence]
    linarith only [mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) s) hr,sqd_nn p q]
  | fork z k ih =>
    intro p q s hp hq hs
    by_cases hc : closeMass p q
    · exact reverse_step z k b hp hq hc fun i =>
        ih i (mul_nonneg hp (z.P.nn i)) (mul_nonneg hq (z.Q.nn i))
          (add_nonneg hs (hell_nn z.P z.Q))
    have hm := far_bounds hp hq hc
    have hr : 0 ≤ side b p q := by cases b <;> assumption
    have hu : side b p q ≤ 4*sqd p q := by
      cases b
      · exact hm.2.2
      · exact hm.2.1
    have ht := (cost_bounds (chooseLaw b) localGap (fun _ => hell_nn _ _)
      (.fork z k) s hr).2
    linarith only [ht,hu,(bounds (.fork z k) hp hq).1,mul_nonneg hr hs]

def reverse_costs_stmt : Prop :=
  ∀ {n} (T : Tree n),
    costs Node.P localGap T 1 0 ≤ 6*divergence T 1 1 ∧
    costs Node.Q localGap T 1 0 ≤ 6*divergence T 1 1

theorem reverse_costs : reverse_costs_stmt := by
  intro n T
  have hg (b : Bool) := reverse_path T b zero_le_one zero_le_one (le_refl 0)
  constructor
  · simpa [sqd,side,chooseLaw] using hg true
  · simpa [sqd,side,chooseLaw] using hg false

/-! ## A value bound for an arbitrary reward on the terminal paths -/

def gap_scalar_stmt : Prop :=
  ∀ {p q u : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ u →
    u*|p-q| ≤ sqd p q + (u^2/2)*(p+q)

theorem gap_scalar : gap_scalar_stmt := by
  intro p q u hp hq _
  have h₁ := Real.sq_sqrt hp
  have h₂ := Real.sq_sqrt hq
  have h₃ : (Real.sqrt p + Real.sqrt q)^2 ≤ 2*(p+q) := by
    linarith only [h₁,h₂,sq_nonneg (Real.sqrt p-Real.sqrt q)]
  have hb := mul_le_mul_of_nonneg_left h₃ (sq_nonneg u)
  have hc : (Real.sqrt p-Real.sqrt q)*(Real.sqrt p+Real.sqrt q) = p-q := by
    linarith only [h₁,h₂]
  have hd := congrArg (fun x => u*x) hc
  unfold sqd
  rcases le_total p q with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hd,hb,sq_nonneg (2*(Real.sqrt p-Real.sqrt q) + u*(Real.sqrt p+Real.sqrt q))]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [hd,hb,sq_nonneg (2*(Real.sqrt p-Real.sqrt q) - u*(Real.sqrt p+Real.sqrt q))]

def gap_tree_stmt : Prop :=
  ∀ {n} (T : Tree n) {p q u : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ u →
    u*absGap T p q ≤ divergence T p q + (u^2/2)*(p+q)

theorem gap_tree : gap_tree_stmt := by
  intro n T
  induction T with
  | leaf => exact fun hp hq hu => gap_scalar hp hq hu
  | fork z k ih =>
    intro p q u hp hq hu
    have hg := sum_le_sum (s := univ) (fun i _ => ih i
      (mul_nonneg hp (z.P.nn i)) (mul_nonneg hq (z.Q.nn i)) hu)
    rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,scaled_sum,scaled_sum] at hg
    rw [absGap,divergence]
    exact hg

def gap_nn_stmt : Prop := ∀ {n} (T : Tree n) (p q : ℝ), 0 ≤ absGap T p q

theorem gap_nn : gap_nn_stmt := by
  intro n T
  induction T with
  | leaf => exact fun _ _ => abs_nonneg _
  | fork z k ih =>
    intro p q
    rw [absGap]
    exact sum_nonneg fun i _ => ih i _ _

def tv (T : Tree n) := absGap T 1 1/2

def tv_sq_stmt : Prop := ∀ {n} (T : Tree n), tv T ^ 2 ≤ divergence T 1 1

theorem tv_sq : tv_sq_stmt := by
  intro n T
  unfold tv
  have hg := gap_tree T zero_le_one zero_le_one
    (div_nonneg (gap_nn T 1 1) (by norm_num : (0:ℝ) ≤ 2))
  linarith only [hg]

def tv_costs_stmt : Prop :=
  ∀ {n} (T : Tree n), tv T ^ 2 ≤ 14*bill T 1 1 0 0

theorem tv_costs : tv_costs_stmt := by
  intro n T
  exact (tv_sq T).trans (two_costs T)

inductive Reward {n : ℕ} : Tree n → Type where
  | finish (r : ℝ) (low : 0 ≤ r) (high : r ≤ 1) : Reward .leaf
  | step {z : Node n} {k : Fin n → Tree n} (r : ∀ i, Reward (k i)) : Reward (.fork z k)

def diff : {T : Tree n} → Reward T → ℝ → ℝ → ℝ
  | .leaf,.finish r _ _,p,q => (p-q)*r
  | .fork z _,.step r,p,q => ∑ i, diff (r i) (p*z.P.prob i) (q*z.Q.prob i)

def bounded_reward_stmt : Prop :=
  ∀ {n} {T : Tree n} (r : Reward T) (p q : ℝ), 2*diff r p q ≤ absGap T p q+p-q

theorem bounded_reward : bounded_reward_stmt := by
  intro n T r
  induction r with
  | finish r hl hu =>
    intro p q
    rw [diff,absGap]
    rcases le_total p q with h|h
    · linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hl,neg_le_abs (p-q)]
    linarith only [mul_le_of_le_one_right (sub_nonneg.mpr h) hu,le_abs_self (p-q)]
  | @step z k r ih =>
    intro p q
    have h := sum_le_sum (s := univ) (fun i _ =>
      ih i (p*z.P.prob i) (q*z.Q.prob i))
    rw [← mul_sum,sum_sub_distrib,sum_add_distrib,scaled_sum,scaled_sum] at h
    rw [diff,absGap]
    exact h

def return_bound_stmt : Prop :=
  ∀ {n} {T : Tree n} (r : Reward T),
    diff r 1 1 ≤ Real.sqrt (14*bill T 1 1 0 0)

theorem return_bound : return_bound_stmt := by
  intro n T r
  have hg : diff r 1 1 ≤ tv T := by
    unfold tv
    linarith only [bounded_reward r 1 1]
  exact hg.trans ((le_abs_self (tv T)).trans
    ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (tv_costs T))))

/-! ## A tree with a fully separating rare branch and a noisy common branch -/

def coin (x : ℝ) (h : 0 ≤ x) (g : x ≤ 1) : Law 2 where
  prob i := if i=0 then x else 1-x
  nn i := by split <;> linarith
  total := by norm_num [Fin.sum_univ_two]

def rare : Law 2 := coin (1/100) (by norm_num) (by norm_num)

def pointL : Law 2 := coin 1 (by norm_num) (by norm_num)
def pointR : Law 2 := coin 0 (by norm_num) (by norm_num)

def noisyL : Law 2 := coin (400/841) (by norm_num) (by norm_num)
def noisyR : Law 2 := coin (441/841) (by norm_num) (by norm_num)

def noisy_hell_stmt : Prop := hell noisyL noisyR = 2/841

theorem noisy_hell : noisy_hell_stmt := by
  have hl : Real.sqrt (400/841) = 20/29 := by
    rw [show (400:ℝ)/841 = (20/29)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hr : Real.sqrt (441/841) = 21/29 := by
    rw [show (441:ℝ)/841 = (21/29)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  unfold noisy_hell_stmt hell
  rw [Fin.sum_univ_two]
  change (Real.sqrt (400/841)-Real.sqrt (441/841))^2 +
    (Real.sqrt (1-400/841)-Real.sqrt (1-441/841))^2 = 2/841
  rw [show (1:ℝ)-400/841 = 441/841 by norm_num,
    show (1:ℝ)-441/841 = 400/841 by norm_num,hl,hr]
  norm_num

def separated : Node 2 where
  P := pointL
  Q := pointR
  a := 4
  b := 0
  left := by norm_num
  right := by norm_num
  covers := by norm_num [hell,pointL,pointR,coin,sqd,Fin.sum_univ_two]

def noisy : Node 2 where
  P := noisyL
  Q := noisyR
  a := 0
  b := 2/841
  left := by norm_num
  right := by norm_num
  covers := by rw [noisy_hell,zero_add]

def common : Node 2 where
  P := rare
  Q := rare
  a := 0
  b := 0
  left := by norm_num
  right := by norm_num
  covers := by simp [hell,sqd]

def binary : Tree 2 := .fork common
  (fun i => .fork (if i=0 then separated else noisy) (fun _ => .leaf))

def witness_stmt : Prop :=
  costs Node.P Node.a binary 1 0 = 1/100 ∧
    costs Node.Q Node.b binary 1 0 = 99/100*(2/841) ∧
    tv binary = 1/100+99/100*(41/841)

theorem witness : witness_stmt := by
  norm_num [witness_stmt,binary,costs,tv,absGap,common,noisy,separated,rare,
    noisyL,noisyR,pointL,pointR,coin,Fin.sum_univ_two,min_def,abs_of_nonneg,abs_of_nonpos]

def nontrivial_stmt : Prop :=
  0 < tv binary ∧ tv binary ^ 2 ≤ 14*bill binary 1 1 0 0 ∧ 14*bill binary 1 1 0 0 < 1/5

theorem nontrivial : nontrivial_stmt := by
  refine ⟨?_,tv_costs binary,?_⟩
  · rw [witness.2.2]
    norm_num
  unfold bill
  rw [witness.1,witness.2.1]
  norm_num

/-! ## Repeated visits from independent episodes

The deterministic leave-one-out inequality also covers a block with
no visits. A random designation of the test episode then costs at
most twice the reciprocal of the number of episodes in the block.
-/

def clipped (x m : ℝ) := min 1 (x/(max m 1))

def small_visit_stmt : Prop :=
  ∀ {x m : ℝ}, 0 ≤ x → 0 ≤ m → clipped x m * (m+x) ≤ 2*x

theorem small_visit : small_visit_stmt := by
  intro x m hx hm
  rcases le_total m x with h|h
  · have hq := mul_le_mul_of_nonneg_right
      (min_le_left (1:ℝ) (x / max m 1)) (add_nonneg hm hx)
    unfold clipped
    linarith
  have hd : 0 < max m 1 := zero_lt_one.trans_le (le_max_right _ _)
  unfold clipped
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (add_nonneg hm hx)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left h hx,
    mul_le_mul_of_nonneg_left (le_max_left m 1) hx]

def leave_one_out_stmt : Prop :=
  ∀ {n} (x : Vec n), (∀ i, 0 ≤ x i) →
    (∑ i, clipped (x i) ((∑ j, x j)-x i)) ≤ 2

theorem leave_one_out : leave_one_out_stmt := by
  intro n x hx
  have hm (i : Fin n) : x i ≤ ∑ j, x j :=
    single_le_sum (fun j _ => hx j) (mem_univ i)
  rcases (sum_nonneg (s := univ) (fun j _ => hx j)).eq_or_lt with h|h
  · have hz (i : Fin n) := le_antisymm ((hm i).trans_eq h.symm) (hx i)
    norm_num [clipped,hz]
  apply le_of_mul_le_mul_right _ h
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hb := small_visit (hx i) (sub_nonneg.mpr (hm i))
  rwa [sub_add_cancel] at hb

def repeated_rare_stmt : Prop :=
  ∀ {x : ℝ}, 1 ≤ x → clipped x 0 = 1 ∧ clipped 0 x = 0

theorem repeated_rare : repeated_rare_stmt := by
  intro x hx
  simp [clipped,min_eq_left hx]

/-! ## Policy localization by a single successor indicator -/

def dot (x y : Vec n) := ∑ i, x i * y i

def total (x : Vec n) := ∑ i, x i
def mix (x : Vec n) (i : Fin n) := x i / total x

def ratio_limit_stmt : Prop :=
  ∀ {d c x s t : ℝ}, 1 ≤ d → 0 < c → 0 ≤ x → x ≤ (1+4*d)*c →
    1/2 ≤ s → 0 < t → t ≤ 2 →
    (x/s)/(c/t) ≤ 20*d

theorem ratio_limit : ratio_limit_stmt := by
  intro d c x s t hd hc hx h hs ht ht'
  have h0 : 0 < s := by linarith
  rw [div_le_iff₀ (div_pos hc ht),← mul_div_assoc,div_le_div_iff₀ h0 ht]
  have he : 0 ≤ d := by linarith
  linarith only [mul_le_mul_of_nonneg_left ht' hx,h,
    mul_le_mul_of_nonneg_right hd hc.le,mul_le_mul_of_nonneg_left hs (mul_nonneg he hc.le)]

def linear_test (g w u : Vec n) := dot g u - dot g w * total u

def central_stmt : Prop :=
  ∀ {n} (g c : Vec n), 0 < total c → linear_test g (mix c) c = 0

theorem central : central_stmt := by
  intro n g c hc
  unfold linear_test dot mix
  simp only [div_eq_mul_inv,← mul_assoc,← sum_mul]
  rw [mul_assoc,inv_mul_cancel₀ hc.ne',mul_one,sub_self]

def test_identity_stmt : Prop :=
  ∀ {n} (g w u : Vec n), 0 < total u →
    linear_test g w u = (dot g (mix u) - dot g w)*total u

theorem test_identity : test_identity_stmt := by
  intro n g w u hu
  unfold linear_test dot mix
  simp only [sub_mul,div_eq_mul_inv,← mul_assoc,← sum_mul]
  rw [mul_assoc _ (total u)⁻¹,inv_mul_cancel₀ hu.ne',mul_one]

def strict_sign_stmt : Prop :=
  ∀ {n} (g w u : Vec n) {x y r R : ℝ}, 0 < total u →
    0 ≤ R →
    |Real.sqrt (dot g w)-x| ≤ 2*R → |Real.sqrt (dot g (mix u))-y| ≤ r+3*R →
    r+8*R < |x-y| → (x-y)*linear_test g w u < 0

theorem strict_sign : strict_sign_stmt := by
  intro n g w u x y r R hu hR h₁ h₂ h₃
  rw [test_identity g w u hu,mul_left_comm,← mul_assoc]
  have ha := abs_le.mp h₁
  have hb := abs_le.mp h₂
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₃
    have he : Real.sqrt (dot g w) < Real.sqrt (dot g (mix u)) := by
      linarith only [ha.2,hb.1,hR,h₃]
    have hd := lt_of_not_ge fun z => he.not_ge (Real.sqrt_le_sqrt z)
    have hx : x-y < 0 := by linarith only [h₂,abs_nonneg (Real.sqrt (dot g (mix u))-y),h₃,hR]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hd) hx) hu
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₃
  have he : Real.sqrt (dot g (mix u)) < Real.sqrt (dot g w) := by
    linarith only [ha.1,hb.2,hR,h₃]
  have hd := lt_of_not_ge fun z => he.not_ge (Real.sqrt_le_sqrt z)
  have hx : 0 < x-y := by linarith only [h₂,abs_nonneg (Real.sqrt (dot g (mix u))-y),h₃,hR]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hd) hx) hu

def capShape (d t v : ℝ) :=
  (t+(1-d*(1/(4*d)))/(d+1))^2 / (d*(1+1/(4*d))/(d+1))^2 +
    v / (d^2*(1-(1/(4*d))^2)/(d^2-1))

def enclosure_identity_stmt : Prop :=
  ∀ {d : ℝ} (t : ℝ), 2 ≤ d →
    1-capShape d t (1-t^2) = 24*(d+1)*(t+1)*(1-4*d*t)/((4*d-1)*(4*d+1)^2)

theorem enclosure_identity : enclosure_identity_stmt := by
  intro d t hd
  have hd' : 0 < d := by linarith
  have hq : 0 < d^2-1 := by nlinarith
  have hp : 0 < 4*d-1 := by linarith
  have hm : d^2*(1-(1/(4*d))^2) = ((4*d-1)*(4*d+1))/16 := by
    field_simp
    ring
  have hr : d*(1+1/(4*d)) = (4*d+1)/4 := by
    field_simp
  have hs : 1-d*(1/(4*d)) = 3/4 := by
    field_simp
    ring
  unfold capShape
  rw [hm,hr,hs]
  field_simp [hp.ne',hq.ne']
  ring

def enclosure_stmt : Prop :=
  ∀ {d t v : ℝ}, 2 ≤ d → -1 ≤ t → t ≤ 1/(4*d) → t^2+v ≤ 1 →
    capShape d t v ≤ 1

theorem enclosure : enclosure_stmt := by
  intro d t v hd ht ht' hv
  have hd' : 0 < d := by linarith
  have hq : 0 < d^2-1 := by nlinarith
  have hp : 0 < 4*d-1 := by linarith
  have he : 0 < 1-(1/(4*d))^2 := by
    have hx : 1/(4*d) < 1 := by
      rw [div_lt_iff₀ (by positivity : 0 < 4*d)]
      linarith
    nlinarith only [hx,show 0 < 1/(4*d) by positivity]
  have hs : capShape d t v ≤ capShape d t (1-t^2) := by
    unfold capShape
    gcongr
    linarith
  refine hs.trans (sub_nonneg.mp ?_)
  rw [enclosure_identity t hd]
  have ha : 0 ≤ t+1 := by linarith
  have hb : 0 ≤ 1-4*d*t := by
    rw [le_div_iff₀ (by positivity : 0 < 4*d)] at ht'
    linarith
  positivity

end

end BlindImitation

-- Public statement comparisons and dependency reports.
example : BlindImitation.sqd_nn_stmt := BlindImitation.sqd_nn
#print axioms BlindImitation.sqd_nn
example : BlindImitation.positive_affinity_stmt := BlindImitation.positive_affinity
#print axioms BlindImitation.positive_affinity
example : BlindImitation.sqd_expand_stmt := BlindImitation.sqd_expand
#print axioms BlindImitation.sqd_expand
example : BlindImitation.sqd_upper_stmt := BlindImitation.sqd_upper
#print axioms BlindImitation.sqd_upper
example : BlindImitation.scaled_sum_stmt := BlindImitation.scaled_sum
#print axioms BlindImitation.scaled_sum
example : BlindImitation.hell_nn_stmt := BlindImitation.hell_nn
#print axioms BlindImitation.hell_nn
example : BlindImitation.expand_hell_stmt := BlindImitation.expand_hell
#print axioms BlindImitation.expand_hell
example : BlindImitation.branch_hell_stmt := BlindImitation.branch_hell
#print axioms BlindImitation.branch_hell
example : BlindImitation.close_bounds_stmt := BlindImitation.close_bounds
#print axioms BlindImitation.close_bounds
example : BlindImitation.far_scalar_stmt := BlindImitation.far_scalar
#print axioms BlindImitation.far_scalar
example : BlindImitation.far_bounds_stmt := BlindImitation.far_bounds
#print axioms BlindImitation.far_bounds
example : BlindImitation.spend_stmt := BlindImitation.spend
#print axioms BlindImitation.spend
example : BlindImitation.bounds_stmt := BlindImitation.bounds
#print axioms BlindImitation.bounds
example : BlindImitation.min_next_stmt := BlindImitation.min_next
#print axioms BlindImitation.min_next
example : BlindImitation.cost_bounds_stmt := BlindImitation.cost_bounds
#print axioms BlindImitation.cost_bounds
example : BlindImitation.cost_full_stmt := BlindImitation.cost_full
#print axioms BlindImitation.cost_full
example : BlindImitation.light_stmt := BlindImitation.light
#print axioms BlindImitation.light
example : BlindImitation.discharge_stmt := BlindImitation.discharge
#print axioms BlindImitation.discharge
example : BlindImitation.spill_stmt := BlindImitation.spill
#print axioms BlindImitation.spill
example : BlindImitation.bill_fork_stmt := BlindImitation.bill_fork
#print axioms BlindImitation.bill_fork
example : BlindImitation.small_fork_stmt := BlindImitation.small_fork
#print axioms BlindImitation.small_fork
example : BlindImitation.path_bound_stmt := BlindImitation.path_bound
#print axioms BlindImitation.path_bound
example : BlindImitation.two_costs_stmt := BlindImitation.two_costs
#print axioms BlindImitation.two_costs
example : BlindImitation.one_flow_stmt := BlindImitation.one_flow
#print axioms BlindImitation.one_flow
example : BlindImitation.reverse_step_stmt := BlindImitation.reverse_step
#print axioms BlindImitation.reverse_step
example : BlindImitation.reverse_path_stmt := BlindImitation.reverse_path
#print axioms BlindImitation.reverse_path
example : BlindImitation.reverse_costs_stmt := BlindImitation.reverse_costs
#print axioms BlindImitation.reverse_costs
example : BlindImitation.gap_scalar_stmt := BlindImitation.gap_scalar
#print axioms BlindImitation.gap_scalar
example : BlindImitation.gap_tree_stmt := BlindImitation.gap_tree
#print axioms BlindImitation.gap_tree
example : BlindImitation.gap_nn_stmt := BlindImitation.gap_nn
#print axioms BlindImitation.gap_nn
example : BlindImitation.tv_sq_stmt := BlindImitation.tv_sq
#print axioms BlindImitation.tv_sq
example : BlindImitation.tv_costs_stmt := BlindImitation.tv_costs
#print axioms BlindImitation.tv_costs
example : BlindImitation.bounded_reward_stmt := BlindImitation.bounded_reward
#print axioms BlindImitation.bounded_reward
example : BlindImitation.return_bound_stmt := BlindImitation.return_bound
#print axioms BlindImitation.return_bound
example : BlindImitation.noisy_hell_stmt := BlindImitation.noisy_hell
#print axioms BlindImitation.noisy_hell
example : BlindImitation.witness_stmt := BlindImitation.witness
#print axioms BlindImitation.witness
example : BlindImitation.nontrivial_stmt := BlindImitation.nontrivial
#print axioms BlindImitation.nontrivial
example : BlindImitation.small_visit_stmt := BlindImitation.small_visit
#print axioms BlindImitation.small_visit
example : BlindImitation.leave_one_out_stmt := BlindImitation.leave_one_out
#print axioms BlindImitation.leave_one_out
example : BlindImitation.repeated_rare_stmt := BlindImitation.repeated_rare
#print axioms BlindImitation.repeated_rare
example : BlindImitation.ratio_limit_stmt := BlindImitation.ratio_limit
#print axioms BlindImitation.ratio_limit
example : BlindImitation.central_stmt := BlindImitation.central
#print axioms BlindImitation.central
example : BlindImitation.test_identity_stmt := BlindImitation.test_identity
#print axioms BlindImitation.test_identity
example : BlindImitation.strict_sign_stmt := BlindImitation.strict_sign
#print axioms BlindImitation.strict_sign
example : BlindImitation.enclosure_identity_stmt := BlindImitation.enclosure_identity
#print axioms BlindImitation.enclosure_identity
example : BlindImitation.enclosure_stmt := BlindImitation.enclosure
#print axioms BlindImitation.enclosure

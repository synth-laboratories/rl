import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Abel
import Mathlib.Topology.MetricSpace.Contracting

/-! Full-simplex robust planning. The guessed state is a destination
common to all rows. Its mass and the residual capacities vary by row. -/

open Finset
open scoped Classical

namespace RobustPayment
noncomputable section

def mass {S : Type} [Fintype S] (v : S → ℝ) : ℝ := ∑ i, v i
def cost {S : Type} [Fintype S] (p x : S → ℝ) : ℝ := ∑ i, p i * x i
def unitAt {S : Type} (b : S) (r : ℝ) (i : S) : ℝ := if i = b then r else 0

def prob {S : Type} [Fintype S] (p : S → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ mass p = 1

def fits {S : Type} [Fintype S] (h : S → ℝ) (B : ℝ) (z : S → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ z ≤ h ∧ mass z = B

def leastAt {S : Type} (b : S) (x : S → ℝ) : Prop := ∀ i, x b ≤ x i

def fair {S : Type} (h z x : S → ℝ) : Prop :=
  ∀ i j, 0 < z i → z j < h j → x i ≤ x j

section Row
variable {S : Type} [Fintype S]

lemma mass_add (p q : S → ℝ) : mass (p + q) = mass p + mass q := by
  simp [mass, sum_add_distrib]

lemma mass_sub (p q : S → ℝ) : mass (p - q) = mass p - mass q := by
  simp [mass, sum_sub_distrib]

lemma mass_le {p q : S → ℝ} (h : p ≤ q) : mass p ≤ mass q :=
  sum_le_sum fun i _ => h i

lemma mass_pos {p : S → ℝ} (h : ∀ i, 0 ≤ p i) : 0 ≤ mass p :=
  sum_nonneg fun i _ => h i

lemma mass_ge {p : S → ℝ} (h : ∀ i, 0 ≤ p i) (i : S) : p i ≤ mass p :=
  single_le_sum (f := p) (fun j _ => h j) (mem_univ i)

lemma cost_add (p q x : S → ℝ) : cost (p + q) x = cost p x + cost q x := by
  simp [cost, add_mul, sum_add_distrib]

lemma cost_sub (p q x : S → ℝ) : cost (p - q) x = cost p x - cost q x := by
  simp [cost, sub_mul, sum_sub_distrib]

lemma mass_unit (b : S) (r : ℝ) : mass (unitAt b r) = r := by
  simp [mass, unitAt]

lemma cost_unit (b : S) (r : ℝ) (x : S → ℝ) : cost (unitAt b r) x = r * x b := by
  simp [cost, unitAt, ite_mul]

def choose_mass_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (w : S → ℝ) (B : ℝ),
    (∀ i, 0 ≤ w i) → 0 ≤ B → B ≤ mass w → ∃ z, fits w B z

theorem choose_mass : choose_mass_stmt := by
  intro S _ w B hw hB hb
  rcases hB.eq_or_lt with he | hp
  · exact ⟨0, fun _ => le_rfl, hw, by simp [mass, he.symm]⟩
  have he := hp.trans_le hb
  refine ⟨fun i => B / mass w * w i, fun i => mul_nonneg (div_nonneg hB he.le) (hw i),
    fun i => mul_le_of_le_one_left (hw i) ((div_le_one he).mpr hb), ?_⟩
  change (∑ i, B / mass w * w i) = B
  rw [← mul_sum]
  exact div_mul_cancel₀ B he.ne'

def cheapest_residue_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (b : S) (p q x : S → ℝ) (r : ℝ),
    leastAt b x → p ≤ q → mass q - mass p = r → cost p x + r * x b ≤ cost q x

theorem cheapest_residue : cheapest_residue_stmt := by
  intro S _ b p q x r hx h hr
  have h1 : mass (q - p) * x b ≤ cost (q - p) x := by
    unfold mass cost
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr (h i))
  rw [mass_sub, hr, cost_sub] at h1
  linarith

def linear_error_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p x y : S → ℝ) (D : ℝ),
    (∀ i, 0 ≤ p i) → (∀ i, x i - y i ≤ D) →
    cost p x - cost p y ≤ mass p * D

theorem linear_error : linear_error_stmt := by
  intro S _ p x y D hp h
  unfold cost mass
  rw [← sum_sub_distrib, sum_mul]
  exact sum_le_sum fun i _ => by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (h i) (hp i)

def exchange_bound_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (h z w x : S → ℝ) (B D : ℝ),
    fits h B z → fits h B w → 0 ≤ D →
    (∀ i j, w i < z i → z j < w j → x i - x j ≤ D) →
    cost z x - cost w x ≤ B * D

theorem exchange_bound : exchange_bound_stmt := by
  intro S _ h z w x B D hz hw hd gap
  let P := univ.filter fun i => w i < z i
  have massEq : mass (z - w) = 0 := by rw [mass_sub, hz.2.2, hw.2.2, sub_self]
  have upper : ∃ a, ∀ i, (z i - w i) * x i ≤ (z i - w i) * a + z i * D := by
    by_cases has : P.Nonempty
    · obtain ⟨k, hk, hmax⟩ := exists_max_image P x has
      have pos : w k < z k := (mem_filter.mp hk).2
      refine ⟨x k - D, fun i => ?_⟩
      rcases lt_trichotomy (w i) (z i) with hp | he | hn
      · have hi := hmax i (mem_filter.mpr ⟨mem_univ _, hp⟩)
        nlinarith [mul_nonneg (hw.1 i) hd,
          mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hp.le)]
      · rw [he, sub_self, zero_mul, zero_mul, zero_add]
        exact mul_nonneg (hz.1 i) hd
      · have hi : x k - D ≤ x i := by linarith [gap k i pos hn]
        nlinarith [mul_nonneg (hz.1 i) hd,
          mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hn.le)]
    · have all : ∀ i, z i ≤ w i := fun i => le_of_not_gt fun hi =>
        has ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      have eq : z = w := by
        have he := (sum_eq_sum_iff_of_le (s := univ) (f := z) (g := w)
          (fun i _ => all i)).mp (hz.2.2.trans hw.2.2.symm)
        exact funext fun i => he i (mem_univ i)
      subst w
      exact ⟨0, fun i => by simpa using mul_nonneg (hz.1 i) hd⟩
  obtain ⟨a, ha⟩ := upper
  have t : cost (z - w) x ≤ mass (z - w) * a + mass z * D := by
    unfold cost mass
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun i _ => ha i
  rwa [cost_sub, massEq, zero_mul, zero_add, hz.2.2] at t

def sorted_fill_minimizes_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (h z w x : S → ℝ) (B : ℝ),
    fits h B z → fits h B w → fair h z x → cost z x ≤ cost w x

theorem sorted_fill_minimizes : sorted_fill_minimizes_stmt := by
  intro S _ h z w x B hz hw hf
  have t := exchange_bound h z w x B 0 hz hw le_rfl fun i j hi hj =>
    sub_nonpos.mpr (hf i j ((hw.1 i).trans_lt hi) (hj.trans_le (hw.2.1 j)))
  linarith

end Row

/-! Trimming a nominal probability vector. -/

def trim {S : Type} (p : S → ℝ) (a : ℝ) (i : S) : ℝ := min (p i) a
def baseRow {S : Type} (p : S → ℝ) (a : ℝ) := p - trim p a
def reserve {S : Type} [Fintype S] (p : S → ℝ) (a : ℝ) := mass (trim p a)
def removed {S : Type} (p q : S → ℝ) (i : S) : ℝ := max 0 (p i - q i)
def TV {S : Type} [Fintype S] (p q : S → ℝ) : ℝ := mass (removed p q)
def tvBall {S : Type} [Fintype S] (p : S → ℝ) (a : ℝ) (q : S → ℝ) :=
  prob q ∧ TV p q ≤ a
def infBall {S : Type} [Fintype S] (p : S → ℝ) (k : ℝ) (q : S → ℝ) :=
  prob q ∧ ∀ i, |q i - p i| ≤ k

section Trimming
variable {S : Type} [Fintype S]

lemma trim_pos {p : S → ℝ} {a : ℝ} (hp : prob p) (ha : 0 ≤ a) (i : S) :
    0 ≤ trim p a i := le_min (hp.1 i) ha

omit [Fintype S] in
lemma base_pos (p : S → ℝ) (a : ℝ) (i : S) : 0 ≤ baseRow p a i :=
  sub_nonneg.mpr (min_le_left _ _)

lemma base_mass {p : S → ℝ} (hp : prob p) (a : ℝ) :
    mass (baseRow p a) = 1 - reserve p a := by
  rw [baseRow, mass_sub, hp.2]; rfl

omit [Fintype S] in
lemma unit_pos (b : S) {r : ℝ} (hr : 0 ≤ r) (i : S) : 0 ≤ unitAt b r i := by
  unfold unitAt
  split
  · exact hr
  · exact le_rfl

def tv_formula_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p q : S → ℝ),
    prob p → prob q → ∑ i, |p i - q i| = 2 * TV p q

theorem tv_formula : tv_formula_stmt := by
  intro S _ p q hp hq
  have h : ∑ i, |p i - q i| = ∑ i, (2 * removed p q i - (p i - q i)) := by
    refine sum_congr rfl fun i _ => ?_
    unfold removed
    rcases le_total 0 (p i - q i) with h | h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  rw [h, sum_sub_distrib, ← mul_sum, sum_sub_distrib]
  unfold TV mass
  have m := hp.2
  have n := hq.2
  unfold mass at m n
  rw [m, n]; ring

def trim_bounds_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p : S → ℝ) (a : ℝ),
    prob p → 0 ≤ a → min a 1 ≤ reserve p a ∧ reserve p a ≤ 1 ∧
      reserve p a ≤ (Fintype.card S : ℝ) * a

theorem trim_bounds : trim_bounds_stmt := by
  intro S _ p a hp ha
  have upper : reserve p a ≤ 1 := (mass_le (p := trim p a) (q := p)
    (fun _ => min_le_left _ _)).trans hp.2.le
  refine ⟨?_, upper, ?_⟩
  · by_cases big : ∃ i, a ≤ p i
    · obtain ⟨i, hi⟩ := big
      have h := mass_ge (trim_pos hp ha) i
      rw [show trim p a i = a from min_eq_right hi] at h
      exact (min_le_left _ _).trans h
    · push_neg at big
      have same : trim p a = p := funext fun i => min_eq_left (big i).le
      rw [reserve, same, hp.2]
      exact min_le_right _ _
  · calc
      _ ≤ ∑ _i : S, a := sum_le_sum fun _ _ => min_le_right _ _
      _ = _ := by simp

def capped_mass_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (p : S → ℝ) (a : ℝ),
    prob p → 0 ≤ a →
    0 ≤ min a (reserve p a) ∧ min a (reserve p a) ≤ reserve p a ∧
    reserve p a ≤ (Fintype.card S : ℝ) * min a (reserve p a)

theorem capped_mass : capped_mass_stmt := by
  intro S _ _ p a hp ha
  have hr : 0 ≤ reserve p a := mass_pos (trim_pos hp ha)
  refine ⟨le_min ha hr, min_le_right _ _, ?_⟩
  rcases le_total a (reserve p a) with e | e
  · rw [min_eq_left e]; exact (trim_bounds p a hp ha).2.2
  · rw [min_eq_right e]
    have h : (1:ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
    exact le_mul_of_one_le_left hr h

def tv_support_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p q : S → ℝ) (a : ℝ),
    prob p → 0 ≤ a → a ≤ 1 → tvBall p a q →
    ∃ z, fits (trim p a) (reserve p a - a) z ∧ baseRow p a + z ≤ q

theorem tv_support : tv_support_stmt := by
  intro S _ p q a hp ha hb hq
  have r := (trim_bounds p a hp ha).1
  rw [min_eq_left hb] at r
  have hd : removed p q ≤ trim p a := by
    intro i
    refine le_min (max_le (hp.1 i) (sub_le_self _ (hq.1.1 i))) ?_
    exact (mass_ge (p := removed p q) (fun j => le_max_left _ _) i).trans hq.2
  let w := trim p a - removed p q
  have hw : ∀ i, 0 ≤ w i := fun i => sub_nonneg.mpr (hd i)
  have hmw : reserve p a - a ≤ mass w := by
    rw [show w = trim p a - removed p q from rfl, mass_sub]
    exact sub_le_sub_left hq.2 _
  obtain ⟨z, hz⟩ := choose_mass w _ hw (sub_nonneg.mpr r) hmw
  refine ⟨z, ⟨hz.1, fun i => (hz.2.1 i).trans (sub_le_self _ (le_max_left _ _)), hz.2.2⟩, ?_⟩
  intro i
  have hi : z i ≤ trim p a i - max 0 (p i - q i) := hz.2.1 i
  change p i - trim p a i + z i ≤ q i
  linarith [le_max_right (0:ℝ) (p i - q i)]

def tv_feasible_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (b : S) (p z : S → ℝ) (a : ℝ),
    prob p → 0 ≤ a → fits (trim p a) (reserve p a - a) z →
    tvBall p a (baseRow p a + z + unitAt b a)

theorem tv_feasible : tv_feasible_stmt := by
  intro S _ b p z a hp ha hz
  refine ⟨⟨fun i => add_nonneg (add_nonneg (base_pos p a i) (hz.1 i)) (unit_pos b ha i),
    ?_⟩, ?_⟩
  · rw [mass_add, mass_add, mass_unit, base_mass hp, hz.2.2]; ring
  · have h : removed p (baseRow p a + z + unitAt b a) ≤ trim p a - z := by
      intro i
      refine max_le (sub_nonneg.mpr (hz.2.1 i)) ?_
      change p i - (p i - trim p a i + z i + unitAt b a i) ≤ trim p a i - z i
      linarith [unit_pos b ha i]
    apply (mass_le h).trans
    rw [mass_sub, hz.2.2, reserve]
    linarith

end Trimming

def boxShare {S : Type} [Fintype S] (p : S → ℝ) (k : ℝ) := min k (reserve p k)
def boxCaps {S : Type} [Fintype S] (b : S) (p : S → ℝ) (k : ℝ) (i : S) :=
  trim p k i + k - unitAt b (boxShare p k) i

section Box
variable {S : Type} [Fintype S]

lemma box_stake {p : S → ℝ} {k : ℝ} (hp : prob p) (hk : 0 ≤ k) :
    0 ≤ boxShare p k := le_min hk (mass_pos (trim_pos hp hk))

lemma box_room {p : S → ℝ} {k : ℝ} (b : S) (hk : 0 ≤ k) (i : S) :
    trim p k i ≤ boxCaps b p k i := by
  have hi : unitAt b (boxShare p k) i ≤ k := by
    unfold unitAt
    split
    · exact min_le_left _ _
    · exact hk
  unfold boxCaps
  linarith

def box_support_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (b : S) (p q : S → ℝ) (k : ℝ),
    prob p → 0 ≤ k → infBall p k q →
    ∃ z, fits (boxCaps b p k) (reserve p k - boxShare p k) z ∧ baseRow p k + z ≤ q

theorem box_support : box_support_stmt := by
  intro S _ b p q k hp hk hq
  let r := q - baseRow p k
  let a := unitAt b (boxShare p k)
  have hr : ∀ i, 0 ≤ r i := by
    intro i
    change 0 ≤ q i - (p i - min (p i) k)
    rcases le_total (p i) k with hi | hi
    · rw [min_eq_left hi, sub_self, sub_zero]
      exact hq.1.1 i
    · rw [min_eq_right hi]
      linarith [(abs_le.mp (hq.2 i)).1]
  have hk' : ∀ i, r i - a i ≤ boxCaps b p k i := by
    intro i
    change q i - (p i - trim p k i) - a i ≤ trim p k i + k - a i
    linarith [(abs_le.mp (hq.2 i)).2]
  let w := fun i => min (r i) (boxCaps b p k i)
  have hw : ∀ i, 0 ≤ w i := fun i =>
    le_min (hr i) ((trim_pos hp hk i).trans (box_room b hk i))
  have hm : mass (r - a) = reserve p k - boxShare p k := by
    rw [mass_sub, show mass a = boxShare p k from mass_unit b _, show r = q - baseRow p k from rfl,
      mass_sub, hq.1.2, base_mass hp]
    ring
  have enough : reserve p k - boxShare p k ≤ mass w := by
    rw [← hm]
    exact mass_le fun i =>
      le_min (sub_le_self _ (unit_pos b (box_stake hp hk) i)) (hk' i)
  obtain ⟨z, hz⟩ := choose_mass w _ hw (sub_nonneg.mpr (min_le_right _ _)) enough
  refine ⟨z, ⟨hz.1, fun i => (hz.2.1 i).trans (min_le_right _ _), hz.2.2⟩, ?_⟩
  intro i
  have hi : z i ≤ q i - baseRow p k i := (hz.2.1 i).trans (min_le_left _ _)
  change baseRow p k i + z i ≤ q i
  linarith

def box_feasible_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (b : S) (p z : S → ℝ) (k : ℝ),
    prob p → 0 ≤ k → fits (boxCaps b p k) (reserve p k - boxShare p k) z →
    infBall p k (baseRow p k + z + unitAt b (boxShare p k))

theorem box_feasible : box_feasible_stmt := by
  intro S _ b p z k hp hk hz
  have ha := unit_pos b (box_stake hp hk)
  refine ⟨⟨fun i => add_nonneg (add_nonneg (base_pos p k i) (hz.1 i)) (ha i), ?_⟩, ?_⟩
  · rw [mass_add, mass_add, mass_unit, base_mass hp, hz.2.2]; ring
  intro i
  change |p i - trim p k i + z i + unitAt b (boxShare p k) i - p i| ≤ k
  have hh := hz.2.1 i
  unfold boxCaps at hh
  have low : trim p k i ≤ k := min_le_right _ _
  exact abs_le.mpr ⟨by linarith [hz.1 i, ha i], by linarith⟩

end Box

structure Block (S : Type) [Fintype S] where
  l : S → ℝ
  h : S → ℝ
  β : ℝ
  B : ℝ
  pos : ∀ i, 0 ≤ l i
  stake : 0 ≤ β
  free : 0 ≤ B
  total : mass l + B + β = 1
  ratio : B + β ≤ Fintype.card S * β
  room : ∃ z, fits h B z

def embeds {S : Type} [Fintype S] (b : S) (P : Block S) (U : (S → ℝ) → Prop) : Prop :=
  (∀ z, fits P.h P.B z → U (P.l + z + unitAt b P.β)) ∧
  ∀ q, U q → ∃ z, fits P.h P.B z ∧ P.l + z ≤ q

def tv_block_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (b : S) (p : S → ℝ) (a : ℝ),
    prob p → 0 ≤ a → a ≤ 1 →
    ∃ P : Block S, embeds b P (tvBall p a) ∧ P.β = a ∧ P.h = trim p a

theorem tv_block : tv_block_stmt := by
  intro S _ b p a hp ha hb
  obtain ⟨hr, _, hn⟩ := trim_bounds p a hp ha
  rw [min_eq_left hb] at hr
  let P : Block S := {
    l := baseRow p a
    h := trim p a
    β := a
    B := reserve p a - a
    pos := base_pos p a
    stake := ha
    free := sub_nonneg.mpr hr
    total := by rw [base_mass hp]; ring
    ratio := by linarith
    room := choose_mass _ _ (trim_pos hp ha) (sub_nonneg.mpr hr) (sub_le_self _ ha) }
  exact ⟨P, ⟨fun z hz => tv_feasible b p z a hp ha hz,
    fun q hq => tv_support p q a hp ha hb hq⟩, rfl, rfl⟩

def box_block_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (b : S) (p : S → ℝ) (k : ℝ),
    prob p → 0 ≤ k →
    ∃ P : Block S, embeds b P (infBall p k) ∧ P.β = boxShare p k ∧ P.h = boxCaps b p k

theorem box_block : box_block_stmt := by
  intro S _ b p k hp hk
  letI : Nonempty S := ⟨b⟩
  obtain ⟨ha, hr, hn⟩ := capped_mass p k hp hk
  have hself : infBall p k p := ⟨hp, fun i => by simpa using hk⟩
  obtain ⟨z, hz, _⟩ := box_support b p p k hp hk hself
  let P : Block S := {
    l := baseRow p k
    h := boxCaps b p k
    β := boxShare p k
    B := reserve p k - boxShare p k
    pos := base_pos p k
    stake := ha
    free := sub_nonneg.mpr hr
    total := by rw [base_mass hp]; ring
    ratio := by rw [sub_add_cancel]; exact hn
    room := ⟨z, hz⟩ }
  exact ⟨P, ⟨fun w hw => box_feasible b p w k hp hk hw,
    fun q hq => box_support b p q k hp hk hq⟩, rfl, rfl⟩

def row_minimum_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (b : S) (P : Block S) (U : (S → ℝ) → Prop)
    (z x : S → ℝ), embeds b P U → (∀ q, U q → prob q) → fits P.h P.B z → fair P.h z x → leastAt b x →
    U (P.l + z + unitAt b P.β) ∧
    ∀ q, U q → cost P.l x + cost z x + P.β * x b ≤ cost q x

theorem row_minimum : row_minimum_stmt := by
  intro S _ b P U z x he hu hz hf hx
  refine ⟨he.1 z hz, fun q hq => ?_⟩
  obtain ⟨w, hw, hle⟩ := he.2 q hq
  have hq1 : mass q = 1 := by
    exact (hu q hq).2
  have hm : mass q - mass (P.l + w) = P.β := by
    rw [hq1, mass_add, hw.2.2]; linarith [P.total]
  have hc := cheapest_residue b _ q x _ hx hle hm
  rw [cost_add] at hc
  linarith [sorted_fill_minimizes _ _ _ _ _ hz hw hf]

section Greedy
variable {S : Type} [Fintype S]

/- Allocate a finite budget, removing one cheapest allowed state at a time. -/
omit [Fintype S] in
lemma fill_finite (h x : S → ℝ) (hh : ∀ i, 0 ≤ h i) (U : Finset S) :
    ∀ B : ℝ, 0 ≤ B → B ≤ ∑ i ∈ U, h i →
      ∃ z : S → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ h i) ∧ (∀ i ∉ U, z i = 0) ∧
        (∑ i ∈ U, z i) = B ∧
        ∀ i ∈ U, ∀ j ∈ U, 0 < z i → z j < h j → x i ≤ x j := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro B hB hm
    rcases U.eq_empty_or_nonempty with e | ne
    · subst U
      have he : B = 0 := le_antisymm (by simpa using hm) hB
      refine ⟨fun _ => 0, fun _ => le_rfl, hh, fun _ _ => rfl, by simp [he], ?_⟩
      simp
    obtain ⟨b, hb, hmin⟩ := exists_min_image U x ne
    let q := min (h b) B
    have hq : 0 ≤ q := le_min (hh b) hB
    have cap : q ≤ h b := min_le_left _ _
    have left : 0 ≤ B - q := sub_nonneg.mpr (min_le_right _ _)
    have enough : B - q ≤ ∑ i ∈ U.erase b, h i := by
      rcases le_total (h b) B with h' | h'
      · have eq := add_sum_erase U h hb
        rw [show q = h b from min_eq_left h']
        linarith
      · rw [show q = B from min_eq_right h', sub_self]
        exact sum_nonneg fun i _ => hh i
    obtain ⟨w, hw, hwc, hwz, hwm, hfair⟩ :=
      ih (U.erase b) (erase_ssubset hb) (B - q) left enough
    let z := fun i => if i = b then q else w i
    have zb : z b = q := if_pos rfl
    have zw : ∀ i, i ≠ b → z i = w i := fun _ he => if_neg he
    refine ⟨z, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = b
      · rw [hi, zb]; exact hq
      · rw [zw _ hi]; exact hw i
    · intro i
      by_cases hi : i = b
      · rw [hi, zb]; exact cap
      · rw [zw _ hi]; exact hwc i
    · intro i hi
      have hi' : i ≠ b := fun hi' => hi (hi'.symm ▸ hb)
      rw [zw _ hi']
      exact hwz i fun he => hi (mem_erase.mp he).2
    · have he : (∑ i ∈ U.erase b, z i) = ∑ i ∈ U.erase b, w i :=
        sum_congr rfl fun i hi => zw _ (mem_erase.mp hi).1
      rw [← add_sum_erase U z hb, zb, he, hwm]; ring
    · intro i hi j hj hp hn
      by_cases h1 : i = b
      · rw [h1]; exact hmin j hj
      rw [zw i h1] at hp
      have hi' := mem_erase.mpr ⟨h1, hi⟩
      by_cases h2 : j = b
      · rw [h2, zb] at hn
        have he : q = B := min_eq_right (le_of_not_ge fun le =>
          hn.ne (min_eq_left le))
        have hpos := single_le_sum (f := w) (fun k _ => hw k) hi'
        linarith
      rw [zw _ h2] at hn
      exact hfair i hi' j (mem_erase.mpr ⟨h2, hj⟩) hp hn

def greedy_exists_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (P : Block S) (x : S → ℝ),
    ∃ z, fits P.h P.B z ∧ fair P.h z x

theorem greedy_exists : greedy_exists_stmt := by
  intro S _ P x
  obtain ⟨w, hw⟩ := P.room
  have hh : ∀ i, 0 ≤ P.h i := fun i => (hw.1 i).trans (hw.2.1 i)
  have enough : P.B ≤ mass P.h := hw.2.2.symm.le.trans (mass_le hw.2.1)
  obtain ⟨z, hz, hc, _, hm, hf⟩ := fill_finite P.h x hh univ _ P.free enough
  exact ⟨z, ⟨hz, hc, hm⟩, fun i j => hf i (mem_univ i) j (mem_univ j)⟩

def greedy (P : Block S) (x : S → ℝ) :=
  Classical.choose (greedy_exists P x)

lemma greedy_fits (P : Block S) (x : S → ℝ) : fits P.h P.B (greedy P x) :=
  (Classical.choose_spec (greedy_exists P x)).1

lemma greedy_fair (P : Block S) (x : S → ℝ) : fair P.h (greedy P x) x :=
  (Classical.choose_spec (greedy_exists P x)).2

def tailCost (P : Block S) (x : S → ℝ) := cost (greedy P x) x

lemma tail_le (P : Block S) (z x : S → ℝ) (hz : fits P.h P.B z) :
    tailCost P x ≤ cost z x :=
  sorted_fill_minimizes _ _ _ _ _ (greedy_fits P x) hz (greedy_fair P x)

def tail_error_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (P : Block S) (x y : S → ℝ) (D : ℝ),
    (∀ i, x i - y i ≤ D) → tailCost P x - tailCost P y ≤ P.B * D

theorem tail_error : tail_error_stmt := by
  intro S _ P x y D h
  have hz := greedy_fits P y
  have t := linear_error _ x y D hz.1 h
  rw [hz.2.2] at t
  have hi : cost (greedy P x) x ≤ cost (greedy P y) x := tail_le P _ x hz
  unfold tailCost
  linarith

def exact_row_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (P : Block S) (U : (S → ℝ) → Prop) (b : S) (x : S → ℝ),
    embeds b P U → (∀ q, U q → prob q) → leastAt b x →
    IsLeast ((fun p => cost p x) '' {q | U q}) (cost P.l x + tailCost P x + P.β * x b)

theorem exact_row : exact_row_stmt := by
  intro S _ P U b x he hu hx
  obtain ⟨hq, h⟩ := row_minimum b P U _ x he hu (greedy_fits P x) (greedy_fair P x) hx
  refine ⟨⟨_, hq, ?_⟩, ?_⟩
  · simp only [cost_add, cost_unit, tailCost]
  · rintro _ ⟨q, tq, rfl⟩
    exact h q tq

end Greedy

/-! Bellman maps. All residual minimizations have explicit witnesses. -/
structure Game (S A : Type) [Fintype S] where
  row : S → A → Block S
  r : S → A → ℝ
  γ : ℝ
  disc : 0 ≤ γ
  sub : γ < 1

section Maps
variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]

def offer (M : Game S A) (t : ℝ) (R : S → A → ℝ) (y : S → ℝ) (i : S) (a : A) :=
  M.r i a + M.γ * (cost (M.row i a).l y + (M.row i a).β * t + R i a)

def bell (M : Game S A) (t : ℝ) (R : S → A → ℝ) (y : S → ℝ) (i : S) :=
  univ.sup' univ_nonempty (offer M t R y i)

def tailPay (M : Game S A) (x : S → ℝ) (i : S) (a : A) :=
  tailCost (M.row i a) x

def rankPay (M : Game S A) (s x : S → ℝ) (i : S) (a : A) :=
  cost (greedy (M.row i a) s) x

def exactPay (M : Game S A) (t : ℝ) (x : S → ℝ) :=
  bell M t (tailPay M x) x

def anchor (M : Game S A) (b : S) (x : S → ℝ) :=
  exactPay M (x b) x

lemma below_bell (M : Game S A) (t : ℝ) (R : S → A → ℝ) (y : S → ℝ) (i : S) (a : A) :
    offer M t R y i a ≤ bell M t R y i :=
  le_sup' _ (mem_univ a)

lemma attain_bell (M : Game S A) (t : ℝ) (R : S → A → ℝ) (y : S → ℝ) (i : S) :
    ∃ a, bell M t R y i = offer M t R y i a := by
  obtain ⟨a, _, ha⟩ := exists_max_image univ (offer M t R y i) univ_nonempty
  exact ⟨a, le_antisymm (sup'_le _ _ ha) (below_bell M t R y i a)⟩

omit [Fintype A] [Nonempty A] in
lemma side_dist (x y : S → ℝ) (i : S) : x i - y i ≤ dist x y := by
  have hd := dist_le_pi_dist x y i
  rw [Real.dist_eq] at hd
  exact (le_abs_self _).trans hd

def bell_error_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : Game S A)
    (t u : ℝ) (R Q : S → A → ℝ) (x y : S → ℝ) (i : S),
    ∃ a, bell M t R x i - bell M u Q y i ≤
      M.γ * (mass (M.row i a).l * dist x y + (M.row i a).β * (t-u) + (R i a-Q i a))

theorem bell_error : bell_error_stmt := by
  intro S A _ _ _ M t u R Q x y i
  obtain ⟨a, he⟩ := attain_bell M t R x i
  refine ⟨a, ?_⟩
  rw [he]
  have h := linear_error (M.row i a).l x y _ (M.row i a).pos (side_dist x y)
  apply (sub_le_sub_left (below_bell M u Q y i a) _).trans
  unfold offer
  linarith only [mul_le_mul_of_nonneg_left h M.disc]

def BellInputs (M : Game S A) (T : (S → ℝ) → ℝ) (R : (S → ℝ) → S → A → ℝ) :=
  (∀ x y, T x - T y ≤ dist x y) ∧
  ∀ x y i a, R x i a - R y i a ≤ (M.row i a).B * dist x y

omit [Fintype A] [Nonempty A] in
lemma inputs_tail (M : Game S A) (T : (S → ℝ) → ℝ)
    (ht : ∀ x y, T x - T y ≤ dist x y) : BellInputs M T (tailPay M) :=
  ⟨ht, fun x y i a => tail_error (M.row i a) x y _ (side_dist x y)⟩

omit [Fintype A] [Nonempty A] in
lemma inputs_fixed (M : Game S A) (t : ℝ) (x : S → ℝ) :
    BellInputs M (fun _ => t) (fun _ => tailPay M x) := by
  constructor
  · intro a b; rw [sub_self]; exact dist_nonneg
  · intro a b i j
    rw [sub_self]
    exact mul_nonneg (M.row i j).free dist_nonneg

omit [Fintype A] [Nonempty A] in
lemma inputs_rank (M : Game S A) (t : ℝ) (s : S → ℝ) :
    BellInputs M (fun _ => t) (rankPay M s) := by
  refine ⟨fun _ _ => by rw [sub_self]; exact dist_nonneg, ?_⟩
  intro x y i a
  have h := greedy_fits (M.row i a) s
  have e := linear_error _ x y _ h.1 (side_dist x y)
  rw [h.2.2] at e
  exact e

def joint_contraction_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : Game S A)
    (T : (S → ℝ) → ℝ) (R : (S → ℝ) → S → A → ℝ), BellInputs M T R →
    ContractingWith ⟨M.γ, M.disc⟩ (fun x => bell M (T x) (R x) x)

theorem joint_contraction : joint_contraction_stmt := by
  intro S A _ _ _ M T R h
  have one : ∀ x y i, bell M (T x) (R x) x i - bell M (T y) (R y) y i ≤
      M.γ * dist x y := by
    intro x y i
    obtain ⟨a, ha⟩ := bell_error M (T x) (T y) (R x) (R y) x y i
    apply ha.trans
    apply mul_le_mul_of_nonneg_left _ M.disc
    have e := (M.row i a).total
    linarith only [congrArg (fun c => c * dist x y) e,
      mul_le_mul_of_nonneg_left (h.1 x y) (M.row i a).stake, h.2 x y i a]
  refine ⟨NNReal.coe_lt_coe.mp M.sub, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  change dist (bell M (T x) (R x) x) (bell M (T y) (R y) y) ≤ M.γ * dist x y
  apply (dist_pi_le_iff (mul_nonneg M.disc dist_nonneg)).mpr
  intro i
  rw [Real.dist_eq, abs_le]
  have hr := one y x i
  rw [dist_comm y x] at hr
  exact ⟨by linarith only [hr], one x y i⟩

def joint_unique_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : Game S A)
    (T : (S → ℝ) → ℝ) (R : (S → ℝ) → S → A → ℝ), BellInputs M T R →
    ∃! x, bell M (T x) (R x) x = x

theorem joint_unique : joint_unique_stmt := by
  intro S A _ _ _ M T R h
  have c := joint_contraction M T R h
  exact ⟨c.fixedPoint _, c.fixedPoint_isFixedPt, fun _ hy => c.fixedPoint_unique hy⟩

lemma pay_solution (M : Game S A) (t : ℝ) : ∃! x, exactPay M t x = x :=
  joint_unique M (fun _ => t) _ (inputs_tail M _ (fun _ _ => by
    rw [sub_self]; exact dist_nonneg))

def solution (M : Game S A) (t : ℝ) := Classical.choose (pay_solution M t).exists

lemma solution_fixed (M : Game S A) (t : ℝ) : exactPay M t (solution M t) = solution M t :=
  Classical.choose_spec (pay_solution M t).exists

def frozen (M : Game S A) (t : ℝ) (s : S → ℝ) :=
  Classical.choose (joint_unique M _ _ (inputs_rank M t s)).exists

lemma frozen_eq (M : Game S A) (t : ℝ) (s : S → ℝ) :
    bell M t (rankPay M s (frozen M t s)) (frozen M t s) = frozen M t s :=
  Classical.choose_spec (joint_unique M _ _ (inputs_rank M t s)).exists

def sweep (M : Game S A) (t : ℝ) (x : S → ℝ) :=
  Classical.choose (joint_unique M _ _ (inputs_fixed M t x)).exists

lemma sweep_eq (M : Game S A) (t : ℝ) (x : S → ℝ) :
    bell M t (tailPay M x) (sweep M t x) = sweep M t x :=
  Classical.choose_spec (joint_unique M _ _ (inputs_fixed M t x)).exists

def sweep_fix_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : Game S A) (t : ℝ),
    sweep M t (solution M t) = solution M t

theorem sweep_fix : sweep_fix_stmt := by
  intro S A _ _ _ M t
  exact (joint_unique M _ _ (inputs_fixed M t (solution M t))).unique
    (sweep_eq M t _) (solution_fixed M t)

def anchor_unique_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : Game S A) (b : S),
    ∃! x, anchor M b x = x

theorem anchor_unique : anchor_unique_stmt := by
  intro S A _ _ _ M b
  exact joint_unique M (fun x => x b) _ (inputs_tail M _ (fun x y => side_dist x y b))

end Maps

section Stability
variable {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

omit [Fintype A] [Nonempty A] in
lemma peak (x y : S → ℝ) : ∃ i, dist x y = |x i - y i| := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |x i - y i|) univ_nonempty
  have hr := dist_le_pi_dist x y i
  rw [Real.dist_eq] at hr
  exact ⟨i, le_antisymm ((dist_pi_le_iff (abs_nonneg _)).mpr fun j =>
    by rw [Real.dist_eq]; exact hi j (mem_univ _)) hr⟩

def block_bound_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] (M : Game S A)
    (x y : S → ℝ) (t u : ℝ) (R Q : S → A → ℝ) (D : ℝ),
    bell M t R x = x → bell M u Q y = y →
    (∀ i a, |R i a - Q i a| ≤ (M.row i a).B * D) →
    ∃ P : Block S, dist x y ≤ M.γ *
      (mass P.l * dist x y + P.β * |t-u| + P.B * D)

theorem block_bound : block_bound_stmt := by
  intro S A _ _ _ _ M x y t u R Q D hx hy hd
  obtain ⟨i, hi⟩ := peak x y
  rcases le_total (y i) (x i) with h | h
  · obtain ⟨a, ha⟩ := bell_error M t u R Q x y i
    refine ⟨M.row i a, ?_⟩
    rw [hx, hy] at ha
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hi
    rw [← hi] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self _) (M.row i a).stake))
      ((le_abs_self _).trans (hd i a))) M.disc)
  · obtain ⟨a, ha⟩ := bell_error M u t Q R y x i
    refine ⟨M.row i a, ?_⟩
    rw [hy, hx, dist_comm y x] at ha
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hi
    rw [← hi] at ha
    have he := hd i a
    rw [abs_sub_comm] at he
    rw [abs_sub_comm t]
    exact ha.trans (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self _) (M.row i a).stake))
      ((le_abs_self _).trans he)) M.disc)

omit [Nonempty S] [Fintype A] [Nonempty A] in
lemma tail_dist (M : Game S A) (x y : S → ℝ) (i : S) (a : A) :
    |tailPay M x i a - tailPay M y i a| ≤ (M.row i a).B * dist x y := by
  have hr := tail_error (M.row i a) y x _ (side_dist y x)
  rw [dist_comm y x] at hr
  unfold tailPay
  exact abs_le.mpr ⟨by linarith only [hr], tail_error _ x y _ (side_dist x y)⟩

def payment_lipschitz_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] (M : Game S A)
    (t u : ℝ), dist (solution M t) (solution M u) ≤ M.γ * |t-u|

theorem payment_lipschitz : payment_lipschitz_stmt := by
  intro S A _ _ _ _ M t u
  let x := solution M t
  let y := solution M u
  obtain ⟨P, h⟩ := block_bound M x y t u _ _ _ (solution_fixed M t) (solution_fixed M u)
    (tail_dist M x y)
  have hd : dist x y ≤ |t-u| := by
    by_contra! bad
    have he : 0 < dist x y := lt_of_le_of_lt (abs_nonneg _) bad
    have hh : dist x y ≤ M.γ * dist x y := by
      apply h.trans
      apply mul_le_mul_of_nonneg_left _ M.disc
      linarith only [congrArg (fun z => z * dist x y) P.total,
        mul_le_mul_of_nonneg_left bad.le P.stake]
    exact (mul_lt_of_lt_one_left he M.sub).not_ge hh
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ M.disc
  linarith only [congrArg (fun z => z * |t-u|) P.total,
    mul_le_mul_of_nonneg_left hd P.free, mul_le_mul_of_nonneg_left hd (mass_pos P.pos)]

def payment_strict_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (M : Game S A) (b : S) (t u : ℝ), t < u → solution M u b - u < solution M t b - t

theorem payment_strict : payment_strict_stmt := by
  intro S A _ _ _ _ M b t u h
  have e := (side_dist (solution M u) (solution M t) b).trans (payment_lipschitz M u t)
  rw [abs_of_pos (sub_pos.mpr h)] at e
  linarith [mul_lt_of_lt_one_left (sub_pos.mpr h) M.sub]

def root_test_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (M : Game S A) (b : S) (v : S → ℝ), anchor M b v = v →
    solution M (v b) = v ∧ ∀ t, (t < v b ↔ t < solution M t b) ∧
      (v b < t ↔ solution M t b < t) ∧ (t = v b ↔ solution M t b = t)

theorem root_test : root_test_stmt := by
  intro S A _ _ _ _ M b v hv
  have he := (pay_solution M (v b)).unique (solution_fixed M _) hv
  refine ⟨he, fun t => ?_⟩
  rcases lt_trichotomy t (v b) with h | h | h
  · have hr := payment_strict M b t (v b) h
    rw [he] at hr
    constructor
    · constructor <;> intro <;> linarith
    · constructor <;> constructor <;> intro <;> linarith
  · subst t; simp [he]
  · have hr := payment_strict M b (v b) t h
    rw [he] at hr
    constructor
    · constructor <;> intro <;> linarith
    · constructor <;> constructor <;> intro <;> linarith

def decay (S : Type) [Fintype S] : ℝ := 1 - 1 / (Fintype.card S : ℝ)

lemma decay_nonnegative (S : Type) [Fintype S] [Nonempty S] : 0 ≤ decay S := by
  have hn : (1:ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < Fintype.card S)).mpr hn)

def ratio_free_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (P : Block S),
    P.B ≤ decay S * (P.B + P.β)

theorem ratio_free : ratio_free_stmt := by
  intro S _ _ P
  have hn : (0:ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have he : (P.B + P.β) / Fintype.card S ≤ P.β :=
    (div_le_iff₀ hn).mpr (by linarith only [P.ratio])
  unfold decay
  rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
  linarith

def sweep_rate_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (M : Game S A) (t : ℝ) (x y : S → ℝ),
    dist (sweep M t x) (sweep M t y) ≤ decay S * dist x y

theorem sweep_rate : sweep_rate_stmt := by
  intro S A _ _ _ _ M t x y
  obtain ⟨P,h⟩ := block_bound M _ _ t t _ _ _ (sweep_eq M t x) (sweep_eq M t y)
    (tail_dist M x y)
  rw [sub_self, abs_zero, mul_zero, add_zero] at h
  let d := dist (sweep M t x) (sweep M t y)
  by_contra! bad
  have hg : 0 < d := lt_of_le_of_lt (mul_nonneg (decay_nonnegative S) dist_nonneg) bad
  have upper : P.B * dist x y ≤ (P.B + P.β) * d := by
    calc
      _ ≤ decay S * (P.B + P.β) * dist x y :=
        mul_le_mul_of_nonneg_right (ratio_free P) dist_nonneg
      _ = (P.B + P.β) * (decay S * dist x y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bad.le (add_nonneg P.free P.stake)
  have hd : d ≤ M.γ * d := by
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ M.disc
    change mass P.l * d + P.B * dist x y ≤ d
    linarith only [upper, congrArg (fun z => z * d) P.total]
  exact (mul_lt_of_lt_one_left hg M.sub).not_ge hd

end Stability

def respects {S : Type} (s u : S → ℝ) (D : ℝ) : Prop :=
  ∀ i j, D < u i - u j → s j < s i

def rounds (S : Type) [Fintype S] := 4 * (Fintype.card S)^2

section Start
variable {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

def freeze_gap_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (P : Block S) (s u : S → ℝ) (D : ℝ),
    0 ≤ D → respects s u D →
    cost (greedy P s) u - tailCost P u ≤ P.B * D

theorem freeze_gap : freeze_gap_stmt := by
  intro S _ P s u D hD hs
  apply exchange_bound _ _ _ _ _ D (greedy_fits P s) (greedy_fits P u) hD
  intro i j hi hj
  have h := greedy_fits P u
  have he := greedy_fair P s i j ((h.1 i).trans_lt hi) (hj.trans_le (h.2.1 j))
  exact le_of_not_gt fun h' => he.not_gt (hs i j h')

def frozen_start_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] (M : Game S A)
    (t : ℝ) (s : S → ℝ) (D : ℝ), 0 ≤ D → respects s (solution M t) D →
    dist (frozen M t s) (solution M t) ≤ (Fintype.card S - 1 : ℝ) * D

theorem frozen_start : frozen_start_stmt := by
  intro S A _ _ _ _ M t s D hd hs
  let w := frozen M t s
  let u := solution M t
  let E := dist w u
  have herr : ∀ i a, |rankPay M s w i a - tailPay M u i a| ≤ (M.row i a).B * (E + D) := by
    intro i a
    let P := M.row i a
    have hg := greedy_fits P s
    have hf := freeze_gap P s u D hd hs
    have h1 := linear_error _ w u E hg.1 (side_dist w u)
    have h2 := linear_error _ u w _ hg.1 (side_dist u w)
    rw [hg.2.2] at h1
    rw [hg.2.2, dist_comm u w] at h2
    change |cost (greedy P s) w - tailCost P u| ≤ P.B * (E + D)
    apply abs_le.mpr
    constructor
    · have hr : cost (greedy P s) u - cost (greedy P s) w ≤ P.B * E := h2
      linarith only [hr, tail_le P _ u hg, mul_nonneg P.free hd]
    · linarith only [h1, hf]
  obtain ⟨P, h⟩ := block_bound M w u t t _ _ _ (frozen_eq M t s) (solution_fixed M t) herr
  rw [sub_self, abs_zero, mul_zero, add_zero] at h
  have hn : (1:ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  by_contra! bad
  have he : (Fintype.card S - 1 : ℝ) * D < E := bad
  have hp : 0 < E := lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hn) hd) he
  have hb : P.B * D ≤ P.β * E := by
    have h0 := mul_le_mul_of_nonneg_right P.ratio hd
    have h1 := mul_le_mul_of_nonneg_left he.le P.stake
    linarith only [h0, h1]
  have h0 : E ≤ M.γ * E := by
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ M.disc
    change mass P.l * E + P.B * (E + D) ≤ E
    linarith only [hb, congrArg (fun z => z * E) P.total]
  exact (mul_lt_of_lt_one_left hp M.sub).not_ge h0

def sweep_power_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] (M : Game S A)
    (t : ℝ) (x : S → ℝ) (m : ℕ),
    dist ((sweep M t)^[m] x) (solution M t) ≤ decay S ^ m * dist x (solution M t)

theorem sweep_power : sweep_power_stmt := by
  intro S A _ _ _ _ M t x m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have h := sweep_rate M t ((sweep M t)^[m] x) (solution M t)
    rw [sweep_fix] at h
    exact h.trans (mul_le_mul_of_nonneg_left ih (decay_nonnegative S))

def batch_decay_stmt : Prop :=
  ∀ (S : Type) [Fintype S] [Nonempty S], decay S ^ Fintype.card S ≤ 1/2

theorem batch_decay : batch_decay_stmt := by
  intro S _ _
  let n := Fintype.card S
  have hn : (0:ℝ) < n := by exact_mod_cast Fintype.card_pos (α := S)
  let a := 1 / (n:ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have h1 : (2:ℝ) ≤ (1+a)^n := by
    have e : (n:ℝ) * a = 1 := by unfold a; field_simp
    have hh := one_add_mul_le_pow (show -2 ≤ a by linarith) n
    rw [e] at hh
    linarith
  have hm : 0 ≤ 1-a := decay_nonnegative S
  have h2 : (1-a)*(1+a) ≤ 1 := by nlinarith [sq_nonneg a]
  have h3 := pow_le_pow_left₀ (mul_nonneg hm (by linarith : 0 ≤ 1+a)) h2 n
  rw [mul_pow, one_pow] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hm n)
  change (1-a)^n ≤ 1/2
  linarith

def round_decay_stmt : Prop :=
  ∀ (S : Type) [Fintype S] [Nonempty S],
    decay S ^ rounds S * (Fintype.card S : ℝ) ≤ 1/8

theorem round_decay : round_decay_stmt := by
  intro S _ _
  let n := Fintype.card S
  have hn : 0 < n := Fintype.card_pos
  have powBound : 8 * (n:ℝ) ≤ (2:ℝ) ^ (4*n) := by
    have small : (n:ℝ) < 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
      (show 3+n ≤ 4*n by omega)
    rw [pow_add] at h
    norm_num at h
    linarith
  have e : rounds S = n * (4*n) := by unfold rounds n; ring
  rw [e, pow_mul]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg (decay_nonnegative S) n) (batch_decay S) (4*n))
    (Nat.cast_nonneg (α := ℝ) n)).trans
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

def estimate (M : Game S A) (t : ℝ) (s : S → ℝ) :=
  (sweep M t)^[rounds S] (frozen M t s)

def phase_error_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] (M : Game S A)
    (t : ℝ) (s : S → ℝ) (D : ℝ), 0 ≤ D → respects s (solution M t) D →
    dist (estimate M t s) (solution M t) ≤ D/8

theorem phase_error : phase_error_stmt := by
  intro S A _ _ _ _ M t s D hd hs
  apply (sweep_power M t (frozen M t s) (rounds S)).trans
  have hbound : dist (frozen M t s) (solution M t) ≤ (Fintype.card S:ℝ) * D := by
    linarith only [frozen_start M t s D hd hs, hd]
  apply (mul_le_mul_of_nonneg_left hbound
    (pow_nonneg (decay_nonnegative S) (rounds S))).trans
  rw [← mul_assoc]
  linarith only [mul_le_mul_of_nonneg_right (round_decay S) hd]

end Start

/-! A certificate for the finite comparison loop. The extension routine may use
any ranking consistent with the previously certified strict inequalities. -/
def obeys {S : Type} (K : Finset (S × S)) (u : S → ℝ) :=
  ∀ q ∈ K, u q.1 < u q.2

def openPair {S : Type} (K : Finset (S × S)) (q : S × S) :=
  q ∉ K ∧ q.swap ∉ K

def largest {S : Type} (K : Finset (S × S)) (x : S → ℝ) (q : S × S) :=
  openPair K q ∧ ∀ p, openPair K p → x p.2 - x p.1 ≤ x q.2 - x q.1

def extension {S : Type} (K : Finset (S × S)) :=
  Classical.epsilon (obeys K)

def pick {S : Type} [Nonempty S] (K : Finset (S × S)) (x : S → ℝ) :=
  Classical.epsilon (largest K x)

section Selection
variable {S : Type} [Fintype S] [Nonempty S]

def comparison_budget_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (K : Finset (S × S)) (u : S → ℝ),
    obeys K u → K.card ≤ (Fintype.card S).choose 2

theorem comparison_budget : comparison_budget_stmt := by
  intro S _ K u h
  let P := K.image Prod.swap
  let T := (univ : Finset S).image fun i => (i,i)
  have rev : ∀ p ∈ P, u p.2 < u p.1 := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact h q hq
  have notsame : Disjoint K P := disjoint_left.mpr fun p hk hp =>
    (h p hk).not_gt (rev p hp)
  have diag : Disjoint (K ∪ P) T := by
    apply disjoint_left.mpr
    intro p hp ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rcases mem_union.mp hp with hm | hm
    · exact lt_irrefl _ (h _ hm)
    · exact lt_irrefl _ (rev _ hm)
  have nc : P.card = K.card := card_image_of_injective K Prod.swap_injective
  have nt : T.card = Fintype.card S := by
    unfold T
    rw [card_image_of_injective _ (by intro i j he; exact congrArg Prod.fst he), card_univ]
  have size := card_le_univ (K ∪ P ∪ T)
  rw [card_union_of_disjoint diag, card_union_of_disjoint notsame, nt, nc, Fintype.card_prod] at size
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2), Nat.mul_sub, Nat.mul_one]
  omega

omit [Fintype S] [Nonempty S] in
lemma extension_spec (K : Finset (S × S)) (u : S → ℝ) (h : obeys K u) :
    obeys K (extension K) :=
  Classical.epsilon_spec (show ∃ x, obeys K x from ⟨u,h⟩)

lemma pick_spec (K : Finset (S × S)) (x u : S → ℝ) (h : obeys K u) :
    largest K x (pick K x) := by
  apply Classical.epsilon_spec
  let P := univ.filter (openPair K)
  obtain ⟨i⟩ := ‹Nonempty S›
  have ht : (i,i) ∉ K := fun he => lt_irrefl _ (h _ he)
  have hp : P.Nonempty := ⟨(i,i), mem_filter.mpr ⟨mem_univ _, ht, ht⟩⟩
  obtain ⟨q,hq,hmax⟩ := exists_max_image P (fun p => x p.2 - x p.1) hp
  exact ⟨q,(mem_filter.mp hq).2,fun p he => hmax p (mem_filter.mpr ⟨mem_univ p, he⟩)⟩

def spread (K : Finset (S × S)) (u : S → ℝ) :=
  u (pick K u).2 - u (pick K u).1

def spread_valid_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (K : Finset (S × S)) (u s : S → ℝ),
    obeys K u → obeys K s → 0 ≤ spread K u ∧ respects s u (spread K u)

theorem spread_valid : spread_valid_stmt := by
  intro S _ _ K u s hu hs
  have p := pick_spec K u u hu
  have hn : 0 ≤ spread K u := by
    obtain ⟨i⟩ := ‹Nonempty S›
    have ht : (i,i) ∉ K := fun he => lt_irrefl _ (hu _ he)
    simpa [spread] using p.2 (i,i) ⟨ht,ht⟩
  refine ⟨hn, fun i j h => ?_⟩
  by_cases h1 : (j,i) ∈ K
  · exact hs _ h1
  have h2 : (i,j) ∉ K := by
    intro h'
    have he : u i < u j := hu _ h'
    linarith
  exact False.elim (h.not_ge (p.2 (j,i) ⟨h1,h2⟩))

def strict_or_exact_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (K : Finset (S × S)) (u x : S → ℝ),
    obeys K u → dist x u ≤ spread K u / 8 →
    (x (pick K x).1 < x (pick K x).2 ∧ u (pick K x).1 < u (pick K x).2 ∧
      openPair K (pick K x)) ∨ (x = u ∧ x (pick K x).1 = x (pick K x).2)

theorem strict_or_exact : strict_or_exact_stmt := by
  intro S _ _ K u x h he
  have hp := pick_spec K u u h
  have q := pick_spec K x u h
  have hn := (spread_valid K u u h h).1
  rcases hn.eq_or_lt with hz | hd
  · right
    have h0 : x = u := dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
    refine ⟨h0, ?_⟩
    rw [h0]
    unfold spread at hz
    linarith
  left
  have e : ∀ i, x i - u i ≤ spread K u / 8 := fun i => (side_dist x u i).trans he
  have e' : ∀ i, u i - x i ≤ spread K u / 8 := fun i => by
    have hi := side_dist u x i
    rw [dist_comm] at hi
    exact hi.trans he
  have large : 3 * spread K u / 4 ≤ x (pick K x).2 - x (pick K x).1 := by
    have h0 : spread K u = u (pick K u).2 - u (pick K u).1 := rfl
    linarith only [e (pick K u).1, e' (pick K u).2, q.2 _ hp.1, h0]
  refine ⟨by linarith, ?_, q.1⟩
  linarith only [e (pick K x).2, e' (pick K x).1, large, hd]

end Selection

section Loop
variable {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

def phase (M : Game S A) (t : ℝ) (K : Finset (S × S)) :=
  estimate M t (extension K)

def advance (M : Game S A) (t : ℝ) (K : Finset (S × S)) :=
  let x := phase M t K
  let q := pick K x
  if x q.1 < x q.2 then insert q K else K

def progress_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] (M : Game S A)
    (t : ℝ) (K : Finset (S × S)), obeys K (solution M t) →
    obeys (advance M t K) (solution M t) ∧
    ((advance M t K).card = K.card + 1 ∨
      (advance M t K = K ∧ phase M t K = solution M t))

theorem progress : progress_stmt := by
  intro S A _ _ _ _ M t K h
  let u := solution M t
  let x := phase M t K
  obtain ⟨hd, hs⟩ := spread_valid K u (extension K) h (extension_spec K u h)
  have he : dist x u ≤ spread K u / 8 := phase_error M t _ _ hd hs
  rcases strict_or_exact K u x h he with ⟨h1,h2,h3⟩ | ⟨h1,h2⟩
  · have eq : advance M t K = insert (pick K x) K := if_pos h1
    rw [eq]
    constructor
    · intro p hp
      rcases mem_insert.mp hp with h' | h'
      · rw [h']; exact h2
      · exact h _ h'
    · exact Or.inl (card_insert_of_notMem h3.1)
  · have eq : advance M t K = K := if_neg (not_lt.mpr h2.ge)
    rw [eq]
    exact ⟨h,Or.inr ⟨rfl,h1⟩⟩

def historyK (M : Game S A) (t : ℝ) (m : ℕ) : Finset (S × S) :=
  (advance M t)^[m] ∅

def iteration_invariant_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] (M : Game S A)
    (t : ℝ) (m : ℕ), obeys (historyK M t m) (solution M t) ∧
    ((historyK M t m).card = m ∨ advance M t (historyK M t m) = historyK M t m)

theorem iteration_invariant : iteration_invariant_stmt := by
  intro S A _ _ _ _ M t m
  induction m with
  | zero => simp [historyK, obeys]
  | succ m ih =>
    have eq : historyK M t (m+1) = advance M t (historyK M t m) :=
      Function.iterate_succ_apply' _ _ _
    rw [eq]
    obtain ⟨hv,hg⟩ := progress M t _ ih.1
    refine ⟨hv, ?_⟩
    rcases ih.2 with hi | hi
    · rcases hg with he | he
      · exact Or.inl (by rw [he,hi])
      · right
        rw [he.1]
        exact he.1
    · right
      rw [hi]
      exact hi

def runFixed (M : Game S A) (t : ℝ) :=
  phase M t (historyK M t ((Fintype.card S).choose 2))

def exact_after_comparisons_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (M : Game S A) (t : ℝ), runFixed M t = solution M t

theorem exact_after_comparisons : exact_after_comparisons_stmt := by
  intro S A _ _ _ _ M t
  let k := (Fintype.card S).choose 2
  let K := historyK M t k
  obtain ⟨h,hc⟩ := iteration_invariant M t k
  obtain ⟨hh, hn⟩ := progress M t K h
  rcases hn with inc | done
  · exfalso
    have bd : (advance M t K).card ≤ k := comparison_budget _ _ hh
    rcases hc with hc | hc
    · change K.card = k at hc
      omega
    · change advance M t K = K at hc
      rw [hc] at inc
      omega
  · exact done.2

def implicit_test_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] (M : Game S A)
    (b : S) (v : S → ℝ), anchor M b v = v →
    runFixed M (v b) = v ∧ ∀ t : ℝ,
      (runFixed M t b < t ↔ v b < t) ∧ (runFixed M t b = t ↔ t = v b) ∧
      (t < runFixed M t b ↔ t < v b)

theorem implicit_test : implicit_test_stmt := by
  intro S A _ _ _ _ M b v h
  obtain ⟨hr,ht⟩ := root_test M b v h
  refine ⟨(exact_after_comparisons M _).trans hr, fun t => ?_⟩
  rw [exact_after_comparisons]
  exact ⟨(ht t).2.1.symm,(ht t).2.2.symm,(ht t).1.symm⟩

end Loop

/-! Constructing and checking the initial destination guess. -/
def richRow {S : Type} [Fintype S] (U : (S → ℝ) → Prop) : Prop :=
  ∃ (p : S → ℝ) (k : ℝ), prob p ∧ 0 ≤ k ∧ (U = infBall p k ∨ U = tvBall p k)

section Original
variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]

def originalUpper (r : S → A → ℝ) (g : ℝ) (U : S → A → (S → ℝ) → Prop) (x : S → ℝ) :=
  ∀ i a, ∃ q, U i a q ∧ r i a + g * cost q x ≤ x i

def originalLower (r : S → A → ℝ) (g : ℝ) (U : S → A → (S → ℝ) → Prop) (x : S → ℝ) :=
  ∀ i, ∃ a, ∀ q, U i a q → x i ≤ r i a + g * cost q x

def optimalPair (r : S → A → ℝ) (g : ℝ) (U : S → A → (S → ℝ) → Prop)
    (v : S → ℝ) (π : S → A) (q : S → A → S → ℝ) : Prop :=
  (∀ i a, U i a (q i a) ∧
    (∀ p, U i a p → cost (q i a) v ≤ cost p v) ∧
    r i a + g * cost (q i a) v ≤ v i) ∧
  ∀ i, v i = r i (π i) + g * cost (q i (π i)) v

def cap_tv_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p : S → ℝ) (a : ℝ), prob p →
    tvBall p a = tvBall p (min a 1)

theorem cap_tv : cap_tv_stmt := by
  intro S _ p a hp
  funext q
  apply propext
  constructor
  · rintro ⟨hq,ha⟩
    have h : removed p q ≤ p := fun i => max_le (hp.1 i) (sub_le_self _ (hq.1 i))
    exact ⟨hq, le_min ha ((mass_le h).trans hp.2.le)⟩
  · exact fun h => ⟨h.1,h.2.trans (min_le_left _ _)⟩

def realize_all_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (r : S → A → ℝ) (g : ℝ) (U : S → A → (S → ℝ) → Prop),
    0 ≤ g → g < 1 → (∀ i a, richRow (U i a)) →
    (∀ i a q, U i a q → prob q) ∧
    ∃ M : S → Game S A, ∀ b, (M b).r = r ∧ (M b).γ = g ∧
      ∀ i a, embeds b ((M b).row i a) (U i a)

theorem realize_all : realize_all_stmt := by
  intro S A _ r g U hg hl hu
  constructor
  · intro i a q
    obtain ⟨p,k,_,_,h | h⟩ := hu i a <;> rw [h] <;> exact fun he => he.1
  have h : ∀ b i a, ∃ P : Block S, embeds b P (U i a) := by
    intro b i a
    obtain ⟨p,k,hp,hk,h | h⟩ := hu i a
    · rw [h]
      obtain ⟨P,he,_⟩ := box_block b p k hp hk
      exact ⟨P,he⟩
    · rw [h, cap_tv p k hp]
      obtain ⟨P,he,_⟩ := tv_block b p (min k 1) hp (le_min hk zero_le_one) (min_le_right _ _)
      exact ⟨P,he⟩
  choose P he using h
  exact ⟨fun b => ⟨P b,r,g,hg,hl⟩, fun b => ⟨rfl,rfl,he b⟩⟩

def original_comparison_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (r : S → A → ℝ) (g : ℝ) (U : S → A → (S → ℝ) → Prop),
    0 ≤ g → g < 1 → (∀ i a q, U i a q → prob q) →
    ∀ v w, originalLower r g U v → originalUpper r g U w → v ≤ w

theorem original_comparison : original_comparison_stmt := by
  intro S A _ r g U hg hl hu v w hv hw i
  by_contra! h
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => v j - w j) ⟨i,mem_univ _⟩
  obtain ⟨a,ha⟩ := hv j
  obtain ⟨q,hq,hb⟩ := hw j a
  have hp := hu j a q hq
  have ht := linear_error q v w (v j - w j) hp.1 (fun k => hj k (mem_univ _))
  rw [hp.2, one_mul] at ht
  have hd := (sub_pos.mpr h).trans_le (hj i (mem_univ _))
  linarith only [hb, ha _ hq, mul_le_mul_of_nonneg_left ht hg,
    mul_lt_of_lt_one_left hd hl]

def cheapestRow (M : Game S A) (b : S) (x : S → ℝ) (i : S) (a : A) :=
  let P := M.row i a
  P.l + greedy P x + unitAt b P.β

omit [Fintype A] [Nonempty A] in
lemma as_offer (M : Game S A) (b : S) (x : S → ℝ) (i : S) (a : A) :
    offer M (x b) (tailPay M x) x i a =
      M.r i a + M.γ * cost (cheapestRow M b x i a) x := by
  simp only [offer, tailPay, tailCost, cheapestRow, cost_add, cost_unit]
  ring

def upper_any_guess_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (M : Game S A) (b : S) (U : S → A → (S → ℝ) → Prop) (x : S → ℝ),
    (∀ i a, embeds b (M.row i a) (U i a)) → anchor M b x ≤ x →
    originalUpper M.r M.γ U x

theorem upper_any_guess : upper_any_guess_stmt := by
  intro S A _ _ _ M b U x he hx i a
  refine ⟨cheapestRow M b x i a,(he i a).1 _ (greedy_fits _ _),?_⟩
  rw [← as_offer]
  exact (below_bell _ _ _ _ _ _).trans (hx i)

def valid_guess_upper_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (M : Game S A) (b : S) (U : S → A → (S → ℝ) → Prop) (x : S → ℝ),
    (∀ i a, embeds b (M.row i a) (U i a)) → (∀ i a q, U i a q → prob q) →
    leastAt b x → originalUpper M.r M.γ U x → anchor M b x ≤ x

theorem valid_guess_upper : valid_guess_upper_stmt := by
  intro S A _ _ _ M b U x he hu hx h i
  obtain ⟨a,ha⟩ := attain_bell M (x b) (tailPay M x) x i
  obtain ⟨q,hq,hb⟩ := h i a
  have hm := (exact_row (M.row i a) _ b x (he i a) (hu i a) hx).2
    (show cost q x ∈ (fun p => cost p x) '' {p | U i a p} from ⟨q,hq,rfl⟩)
  unfold anchor exactPay
  rw [ha]
  unfold offer tailPay
  linarith only [hb,mul_le_mul_of_nonneg_left hm M.disc]

def valid_guess_optimal_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (M : Game S A) (b : S) (U : S → A → (S → ℝ) → Prop) (x : S → ℝ),
    (∀ i a, embeds b (M.row i a) (U i a)) → (∀ i a q, U i a q → prob q) →
    leastAt b x → anchor M b x = x →
    originalLower M.r M.γ U x ∧ ∃ π, optimalPair M.r M.γ U x π (cheapestRow M b x)

theorem valid_guess_optimal : valid_guess_optimal_stmt := by
  intro S A _ _ _ M b U x he hu hx h
  have best : ∀ i a, U i a (cheapestRow M b x i a) ∧
      (∀ q, U i a q → cost (cheapestRow M b x i a) x ≤ cost q x) ∧
      M.r i a + M.γ * cost (cheapestRow M b x i a) x ≤ x i := by
    intro i a
    have ht := row_minimum b _ _ _ x (he i a) (hu i a)
      (greedy_fits (M.row i a) x) (greedy_fair _ _) hx
    refine ⟨ht.1, ?_, ?_⟩
    · simp only [cheapestRow, cost_add, cost_unit]
      exact ht.2
    · rw [← as_offer]
      exact (below_bell _ _ _ _ _ _).trans (congrFun h i).le
  have witness : ∀ i, ∃ a, x i = M.r i a + M.γ * cost (cheapestRow M b x i a) x := by
    intro i
    obtain ⟨a,ha⟩ := attain_bell M (x b) (tailPay M x) x i
    exact ⟨a,(congrFun h i).symm.trans (ha.trans (as_offer M b x i a))⟩
  choose π hw using witness
  refine ⟨fun i => ⟨π i, fun q hq => ?_⟩,π,best,hw⟩
  exact (hw i).le.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((best i (π i)).2.1 q hq) M.disc))

end Original

section Certification

def anchor_comparison_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (M : Game S A) (b : S) (v w : S → ℝ),
    v ≤ anchor M b v → anchor M b w ≤ w → v ≤ w

theorem anchor_comparison : anchor_comparison_stmt := by
  intro S A _ _ _ M b v w hv hw i
  by_contra! bad
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => v j - w j) ⟨i,mem_univ _⟩
  obtain ⟨a,ha⟩ := attain_bell M (v b) (tailPay M v) v j
  have he : v j ≤ offer M (v b) (tailPay M v) v j a := (hv j).trans ha.le
  have hf : offer M (w b) (tailPay M w) w j a ≤ w j :=
    (below_bell _ _ _ _ _ _).trans (hw j)
  let P := M.row j a
  let D := v j - w j
  have pos : 0 < D := (sub_pos.mpr bad).trans_le (hj i (mem_univ _))
  have hl := linear_error P.l v w D P.pos (fun k => hj k (mem_univ _))
  have ht := tail_error P v w D (fun k => hj k (mem_univ _))
  have hb := mul_le_mul_of_nonneg_left (hj b (mem_univ _)) P.stake
  have hcap : cost P.l v + P.β * v b + tailCost P v -
      (cost P.l w + P.β * w b + tailCost P w) ≤ D := by
    change P.β * (v b - w b) ≤ P.β * D at hb
    linarith only [hl,ht,hb,congrArg (fun z => z * D) P.total]
  have hdiff : offer M (v b) (tailPay M v) v j a - offer M (w b) (tailPay M w) w j a ≤
      M.γ * D := by
    unfold offer tailPay
    unfold P at hcap
    linarith only [mul_le_mul_of_nonneg_left hcap M.disc]
  exact (mul_lt_of_lt_one_left pos M.sub).not_ge
    ((sub_le_sub he hf).trans hdiff)

def best_destination_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (r : S → A → ℝ) (g : ℝ)
    (U : S → A → (S → ℝ) → Prop) (M : S → Game S A) (v : S → S → ℝ),
    (∀ b, (M b).r = r ∧ (M b).γ = g ∧ ∀ i a, embeds b ((M b).row i a) (U i a)) →
    (∀ i a q, U i a q → prob q) → (∀ b, anchor (M b) b (v b) = v b) →
    ∀ b, (∀ c, v b b ≤ v c c) → leastAt b (v b)

theorem best_destination : best_destination_stmt := by
  intro S A _ _ _ r g U M v h hu hv b hb
  obtain ⟨c,_,hc⟩ := exists_min_image univ (v b) ⟨b,mem_univ _⟩
  have hmin : leastAt c (v b) := fun i => hc i (mem_univ _)
  have upper := upper_any_guess (M b) b U (v b) (h b).2.2 (hv b).le
  rw [(h b).1,(h b).2.1, ← (h c).1, ← (h c).2.1] at upper
  have valid := valid_guess_upper (M c) c U (v b) (h c).2.2 hu hmin upper
  have hle := anchor_comparison (M c) c (v c) (v b) (hv c).ge valid
  exact fun i => (hb c).trans ((hle c).trans (hmin i))

def robust_planning_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (r : S → A → ℝ) (g : ℝ) (U : S → A → (S → ℝ) → Prop),
    0 ≤ g → g < 1 → (∀ i a, richRow (U i a)) →
    ∃ (M : S → Game S A) (v : S → S → ℝ),
      (∀ b, (M b).r = r ∧ (M b).γ = g ∧ ∀ i a, embeds b ((M b).row i a) (U i a)) ∧
      (∀ b, runFixed (M b) (v b b) = v b ∧ ∀ t,
        (runFixed (M b) t b < t ↔ v b b < t) ∧ (runFixed (M b) t b = t ↔ t = v b b) ∧
        (t < runFixed (M b) t b ↔ t < v b b)) ∧
      ∃ b, leastAt b (v b) ∧ (∀ c, v b b ≤ v c c) ∧
        (∃ π, optimalPair r g U (v b) π (cheapestRow (M b) b (v b))) ∧
        (∀ w, originalUpper r g U w ∧ originalLower r g U w ↔ w = v b)

theorem robust_planning : robust_planning_stmt := by
  intro S A _ _ _ _ r g U hg hl hu
  obtain ⟨hp,M,h⟩ := realize_all r g U hg hl hu
  have ha : ∀ b, ∃ x, anchor (M b) b x = x := fun b => (anchor_unique (M b) b).exists
  choose v hv using ha
  refine ⟨M,v,h,fun b => implicit_test (M b) b (v b) (hv b), ?_⟩
  obtain ⟨b,_,hmin⟩ := exists_min_image univ (fun b => v b b) univ_nonempty
  have hb : ∀ c, v b b ≤ v c c := fun c => hmin c (mem_univ _)
  have least := best_destination r g U M v h hp hv b hb
  have cert := valid_guess_optimal (M b) b U (v b) (h b).2.2 hp least (hv b)
  have upper := upper_any_guess (M b) b U (v b) (h b).2.2 (hv b).le
  rw [(h b).1,(h b).2.1] at cert upper
  refine ⟨b,least,hb,cert.2, fun w => ?_⟩
  constructor
  · rintro ⟨hs,hi⟩
    exact le_antisymm (original_comparison r g U hg hl hp w (v b) hi upper)
      (original_comparison r g U hg hl hp (v b) w cert.1 hs)
  · rintro rfl
    exact ⟨upper,cert.1⟩

end Certification

/-! A matrix justification of the affine factor property. The last row and
last column may be at arbitrary indices. Rows and columns of the primal
part need not be aligned. -/

section Minors
open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

lemma det_kernel (A : Matrix I I ℝ) (h : A.det = 0) :
    ∃ v, v ≠ 0 ∧ A.mulVec v = 0 := by
  have hn : ¬ Function.Injective A.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, h]
    simp
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨x,y,he,hne⟩ := hn
  exact ⟨x-y,sub_ne_zero.mpr hne, by rw [mulVec_sub, he, sub_self]⟩

lemma det_regular (A : Matrix I I ℝ) (h : A.det ≠ 0) (v : I → ℝ)
    (hv : A.mulVec v = 0) : v = 0 := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)
  exact Matrix.mulVec_injective_of_isUnit hu (hv.trans A.mulVec_zero.symm)

def kernel_partition_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (K N : Matrix I I ℝ)
    (P X : I → Prop) (j : I),
    K.det ≠ 0 → X j → (∀ i, P i → N i = K i) →
    (∀ i k, P i → ¬ X k → K i k = 0) →
    (∀ i k, ¬ P i → X k → K i k = 0) →
    ∀ v, N.mulVec v = 0 → v j = 0

theorem kernel_partition : kernel_partition_stmt := by
  intro I _ _ K N P X j hk hx hn h1 h2 v hv
  let w := fun k => if X k then v k else 0
  have hw : K.mulVec w = 0 := by
    funext i
    by_cases hi : P i
    · have he : K.mulVec w i = N.mulVec v i := by
        change (∑ k, K i k * w k) = (∑ k, N i k * v k)
        rw [hn i hi]
        refine sum_congr rfl fun k _ => ?_
        by_cases hk' : X k
        · simp [w,hk']
        · rw [h1 i k hi hk',zero_mul,zero_mul]
      rw [he, hv]
    · change (∑ k, K i k * w k) = 0
      refine sum_eq_zero fun k _ => ?_
      by_cases hk' : X k
      · rw [h2 i k hi hk',zero_mul]
      · simp [w,hk']
  have he := congrFun (det_regular K hk w hw) j
  simpa [w,hx] using he

def transfer_singular_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (K N M : Matrix I I ℝ)
    (P X : I → Prop) (j : I),
    K.det ≠ 0 → X j → (∀ i, P i → N i = K i) →
    (∀ i k, P i → ¬ X k → K i k = 0) →
    (∀ i k, ¬ P i → X k → K i k = 0) →
    (∀ i k, k ≠ j → M i k = N i k) →
    N.det = 0 → M.det = 0

theorem transfer_singular : transfer_singular_stmt := by
  intro I _ _ K N M P X j hk hx hn h1 h2 hm h
  obtain ⟨v,hv,he⟩ := det_kernel N h
  have hz := kernel_partition K N P X j hk hx hn h1 h2 v he
  have eq : M.mulVec v = N.mulVec v := by
    funext i
    change (∑ k, M i k * v k) = ∑ k, N i k * v k
    refine sum_congr rfl fun k _ => ?_
    by_cases hj : k = j
    · simp [hj,hz]
    · rw [hm i k hj]
  exact by_contra fun h' => hv (det_regular M h' v (eq.trans he))

def border (A : Matrix I I ℝ) (i j : I) (r c : I → ℝ) :=
  (A.updateRow i r).updateCol j c

omit [Fintype I] in
lemma swap_border (A : Matrix I I ℝ) (i j : I) (r c : I → ℝ)
    (h : r j = c i) : border A i j r c = (A.updateCol j c).updateRow i r := by
  ext k m
  by_cases he : k = i <;> by_cases hf : m = j <;>
    simp [border,updateRow_apply,he,hf,h]

lemma split_row (A : Matrix I I ℝ) (i j : I) (r y c : I → ℝ) (t : ℝ)
    (hr : r j = 0) (hy : y j = 0) (hc : c i = 0) :
    (border A i j (r + t • y) c).det =
      (border A i j r c).det + t * (border A i j y c).det := by
  rw [swap_border A i j _ c (by simp [hr,hy,hc]),
    swap_border A i j r c (hr.trans hc.symm), swap_border A i j y c (hy.trans hc.symm),
    det_updateRow_add,det_updateRow_smul]

def bilinear_minor_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) (i j : I)
    (r y c z : I → ℝ), r j = 0 → y j = 0 → c i = 0 → z i = 0 →
    ∀ t u : ℝ, (border A i j (r + t • y) (c + u • z)).det =
      (border A i j r c).det + t * (border A i j y c).det +
      u * ((border A i j r z).det + t * (border A i j y z).det)

theorem bilinear_minor : bilinear_minor_stmt := by
  intro I _ _ A i j r y c z hr hy hc hz t u
  rw [← split_row A i j r y c t hr hy hc, ← split_row A i j r y z t hr hy hz]
  unfold border
  rw [det_updateCol_add,det_updateCol_smul]

def factor_minor_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) (i j : I)
    (r y c z : I → ℝ) (P X : I → Prop),
    r j = 0 → y j = 0 → c i = 0 → z i = 0 → ¬ P i → X j →
    (∀ k m, P k → ¬ X m → border A i j y z k m = 0) →
    (∀ k m, ¬ P k → X m → border A i j y z k m = 0) →
    ∃ a b d e : ℝ, ∀ t : ℝ, (border A i j (r + t • y) (c + t • z)).det =
      (a + b * t) * (d + e * t)

theorem factor_minor : factor_minor_stmt := by
  intro I _ _ A i j r y c z P X hr hy hc hz hi hj h1 h2
  let K := border A i j y z
  let a := (border A i j r c).det
  let b := (border A i j y c).det
  let d := (border A i j r z).det
  have f : ∀ t : ℝ, (border A i j (r + t • y) (c + t • z)).det =
      a + t * b + t * (d + t * K.det) :=
    fun t => bilinear_minor A i j r y c z hr hy hc hz t t
  by_cases hk : K.det = 0
  · exact ⟨a,b+d,1,0,fun t => by rw [f,hk]; ring⟩
  let v := -d / K.det
  have eq : d + v * K.det = 0 := by
    unfold v
    rw [div_mul_cancel₀ _ hk]
    ring
  let N := border A i j (r + v • y) z
  have hn : N.det = 0 := (split_row A i j r y z v hr hy hz).trans eq
  have same : ∀ k, P k → N k = K k := by
    intro k hp
    have hki : k ≠ i := fun he => hi (he ▸ hp)
    funext m
    simp only [N,K,border,updateCol_apply,updateRow_ne hki]
  have changeCol : ∀ k m, m ≠ j → border A i j (r + v • y) c k m = N k m :=
    fun k m hm => by simp [N,border,updateCol_ne hm]
  have hm := transfer_singular K N _ P X j hk hj same h1 h2 changeCol hn
  have root : a + v * b = 0 := (split_row A i j r y c v hr hy hc).symm.trans hm
  refine ⟨-v,1,b,K.det,fun t => ?_⟩
  rw [f]
  linear_combination root + t * eq

end Minors

/-! One-coordinate projection for a finite family of affine comparisons. -/
def sameSign (x y : ℝ) := (x ≤ 0 ↔ y ≤ 0) ∧ (0 ≤ x ↔ 0 ≤ y)

def sign_scale_stmt : Prop :=
  ∀ x y a : ℝ, sameSign x y → sameSign (a*x) (a*y)

theorem sign_scale : sign_scale_stmt := by
  intro x y a h
  simp only [sameSign,mul_nonpos_iff,mul_nonneg_iff,h.1,h.2,and_self,iff_self]

def cut_lift_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (U : Finset I) (f g : I → ℝ),
    (∀ i ∈ U, ∀ j ∈ U, f i ≤ f j ↔ g i ≤ g j) →
    ∀ z : ℝ, ∃ w : ℝ, ∀ i ∈ U, sameSign (z - f i) (w - g i)

theorem cut_lift : cut_lift_stmt := by
  intro I _ U f g hord z
  by_cases hit : ∃ i ∈ U, z = f i
  · obtain ⟨i,hi,rfl⟩ := hit
    exact ⟨g i,fun j hj => by
      simpa only [sameSign, sub_nonpos,sub_nonneg] using
        And.intro (hord i hi j hj) (hord j hj i hi)⟩
  let L := U.filter fun i => f i < z
  let R := U.filter fun i => z < f i
  have cover : ∀ i ∈ U, i ∈ L ∨ i ∈ R := by
    intro i hi
    rcases lt_or_gt_of_ne (show z ≠ f i from fun e => hit ⟨i,hi,e⟩) with h | h
    · exact Or.inr (mem_filter.mpr ⟨hi,h⟩)
    · exact Or.inl (mem_filter.mpr ⟨hi,h⟩)
  have sep : ∀ i ∈ L, ∀ j ∈ R, g i < g j := by
    intro i hi j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    obtain ⟨h3,h4⟩ := mem_filter.mp hj
    exact lt_of_not_ge fun h => (lt_trans h2 h4).not_ge ((hord j h3 i h1).mpr h)
  have mid : ∃ w, (∀ i ∈ L, g i < w) ∧ (∀ j ∈ R, w < g j) := by
    by_cases hl : L.Nonempty
    · obtain ⟨i,hi,hmax⟩ := exists_max_image L g hl
      by_cases hr : R.Nonempty
      · obtain ⟨j,hj,hmin⟩ := exists_min_image R g hr
        obtain ⟨w,ha,hb⟩ := exists_between (sep i hi j hj)
        exact ⟨w,fun k hk => (hmax k hk).trans_lt ha,fun k hk => hb.trans_le (hmin k hk)⟩
      exact ⟨g i + 1, fun k hk => by linarith [hmax k hk],
        fun k hk => False.elim (hr ⟨k,hk⟩)⟩
    by_cases hr : R.Nonempty
    · obtain ⟨j,hj,hmin⟩ := exists_min_image R g hr
      exact ⟨g j - 1, fun k hk => False.elim (hl ⟨k,hk⟩), fun k hk => by linarith [hmin k hk]⟩
    exact ⟨0,fun k hk => False.elim (hl ⟨k,hk⟩), fun k hk => False.elim (hr ⟨k,hk⟩)⟩
  obtain ⟨w,hl,hr⟩ := mid
  refine ⟨w,fun i hi => ?_⟩
  rcases cover i hi with h | h
  · have hx : f i < z := (mem_filter.mp h).2
    have hy := hl i h
    simp [sameSign,sub_nonneg,hx.le,hy.le,hx.not_ge,hy.not_ge]
  · have hx : z < f i := (mem_filter.mp h).2
    have hy := hr i h
    simp [sameSign,sub_nonneg,hx.le,hy.le,hx.not_ge,hy.not_ge]

def projected_sign_stmt : Prop :=
  ∀ a b x y u v : ℝ, a ≠ 0 → b ≠ 0 → sameSign (a*y-b*x) (a*v-b*u) →
    (-x/a ≤ -y/b ↔ -u/a ≤ -v/b)

theorem projected_sign : projected_sign_stmt := by
  intro a b x y u v ha hb h
  have ht := (sign_scale _ _ (1/(a*b)) h).1
  rw [← sub_nonpos, ← sub_nonpos (a := -u / a) (b := -v / b)]
  have h1 : -x/a - -y/b = 1/(a*b)*(a*y-b*x) := by field_simp; ring
  have h2 : -u/a - -v/b = 1/(a*b)*(a*v-b*u) := by field_simp; ring
  rw [h1,h2]
  exact ht

def affine_lift_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (a f g : I → ℝ),
    (∀ i, sameSign (f i) (g i)) →
    (∀ i j, sameSign (a i*f j - a j*f i) (a i*g j - a j*g i)) →
    ∀ z : ℝ, ∃ w : ℝ, ∀ i, sameSign (f i + a i*z) (g i + a i*w)

theorem affine_lift : affine_lift_stmt := by
  intro I _ a f g h hc z
  let U := univ.filter fun i => a i ≠ 0
  let p := fun i => -f i / a i
  let q := fun i => -g i / a i
  have hu : ∀ i ∈ U, a i ≠ 0 := fun i hi => (mem_filter.mp hi).2
  obtain ⟨w,hw⟩ := cut_lift U p q (fun i hi j hj =>
    projected_sign _ _ _ _ _ _ (hu i hi) (hu j hj) (hc i j)) z
  refine ⟨w,fun i => ?_⟩
  by_cases hi : a i = 0
  · simpa [hi] using h i
  have hs := sign_scale _ _ (a i) (hw i (mem_filter.mpr ⟨mem_univ _,hi⟩))
  have he : a i * (z - p i) = f i + a i*z := by unfold p; field_simp; ring
  have hf : a i * (w - q i) = g i + a i*w := by unfold q; field_simp; ring
  rwa [he,hf] at hs

/-! Integer linear types and the coefficient cost of projection and
substitution. Heights include the constant coordinate. -/
section LinearTypes

variable {I J : Type} [Fintype I] [Fintype J]

def lin (c : ℤ) (a : I → ℤ) (x : I → ℝ) : ℝ := (c:ℝ) + ∑ i, (a i:ℝ) * x i
def weight (c : ℤ) (a : I → ℤ) : ℝ := |(c:ℝ)| + ∑ i, |(a i:ℝ)|
def agrees (R : ℝ) (f g : I → ℝ) :=
  ∀ c a, weight c a ≤ R → sameSign (lin c a f) (lin c a g)

def cross_weight_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (c d s t : ℤ) (a b : I → ℤ),
    weight (s*d-t*c) (fun i => s*b i-t*a i) ≤
      |(s:ℝ)| * weight d b + |(t:ℝ)| * weight c a

theorem cross_weight : cross_weight_stmt := by
  intro I _ c d s t a b
  have h : ∀ u v : ℝ, |(s:ℝ)*v - (t:ℝ)*u| ≤ |(s:ℝ)| * |v| + |(t:ℝ)| * |u| :=
    fun u v => by simpa only [abs_mul] using abs_sub ((s:ℝ)*v) ((t:ℝ)*u)
  unfold weight
  simp only [Int.cast_sub, Int.cast_mul]
  have he := sum_le_sum (s := univ) (fun i _ => h (a i) (b i))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at he
  linarith only [he,h c d]

lemma cross_eval (c d s t : ℤ) (a b : I → ℤ) (f : I → ℝ) :
    lin (s*d-t*c) (fun i => s*b i-t*a i) f =
      (s:ℝ)*lin d b f - (t:ℝ)*lin c a f := by
  simp only [lin,Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  ring

def type_lift_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (B : ℝ) (f g : I → ℝ)
    (a : J → I → ℤ) (c s : J → ℤ), 1 ≤ B → agrees (2 * B^2) f g →
    (∀ j, weight (c j) (a j) ≤ B) → (∀ j, |(s j:ℝ)| ≤ B) →
    ∀ z : ℝ, ∃ w : ℝ, ∀ j,
      sameSign (lin (c j) (a j) f + (s j:ℝ)*z) (lin (c j) (a j) g + (s j:ℝ)*w)

theorem type_lift : type_lift_stmt := by
  intro I J _ _ B f g a c s hb ht hc hs z
  apply affine_lift (fun j => (s j:ℝ)) (fun j => lin (c j) (a j) f)
    (fun j => lin (c j) (a j) g) _ _ z
  · exact fun j => ht _ _ ((hc j).trans (by nlinarith))
  intro j k
  rw [← cross_eval, ← cross_eval]
  apply ht
  apply (cross_weight _ _ _ _ _ _).trans
  have h1 := (mul_le_mul_of_nonneg_left (hc k) (abs_nonneg (s j:ℝ))).trans
    (mul_le_mul_of_nonneg_right (hs j) (by linarith : 0 ≤ B))
  have h2 := (mul_le_mul_of_nonneg_left (hc j) (abs_nonneg (s k:ℝ))).trans
    (mul_le_mul_of_nonneg_right (hs k) (by linarith : 0 ≤ B))
  linarith

def compositeC (m t : ℤ) (b c : J → ℤ) : ℤ := m * t + ∑ j, b j * c j
def compositeA (b : J → ℤ) (a : J → I → ℤ) (i : I) : ℤ := ∑ j, b j * a j i

def composite_weight_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (m t : ℤ) (b c : J → ℤ)
    (a : J → I → ℤ) (L : ℝ), |(m:ℝ)| ≤ L → (∀ j, weight (c j) (a j) ≤ L) →
    weight (compositeC m t b c) (compositeA b a) ≤ weight t b * L

theorem composite_weight : composite_weight_stmt := by
  intro I J _ _ m t b c a L hm h
  have u : |(compositeC m t b c:ℝ)| ≤
      |(m:ℝ)| * |(t:ℝ)| + ∑ j, |(b j:ℝ)| * |(c j:ℝ)| := by
    simp only [compositeC,Int.cast_add,Int.cast_mul,Int.cast_sum]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    apply add_le_add le_rfl
    simpa only [abs_mul] using abs_sum_le_sum_abs (fun j => (b j:ℝ)*(c j:ℝ)) univ
  have v : ∑ i, |(compositeA b a i:ℝ)| ≤ ∑ i, ∑ j, |(b j:ℝ)| * |(a j i:ℝ)| := by
    refine sum_le_sum fun i _ => ?_
    simp only [compositeA,Int.cast_sum,Int.cast_mul]
    simpa only [abs_mul] using abs_sum_le_sum_abs (fun j => (b j:ℝ)*(a j i:ℝ)) univ
  rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))] at v
  have e := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j)
    (abs_nonneg (b j:ℝ))
  simp only [weight,mul_add,mul_sum,sum_add_distrib] at e
  unfold weight
  rw [add_mul, sum_mul]
  linarith only [u,v,e,mul_le_mul_of_nonneg_right hm (abs_nonneg (t:ℝ))]

def composite_eval_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (m t : ℤ) (b c : J → ℤ)
    (a : J → I → ℤ) (x : I → ℝ) (y : J → ℝ),
    (∀ j, lin (c j) (a j) x = (m:ℝ) * y j) →
    lin (compositeC m t b c) (compositeA b a) x = (m:ℝ) * lin t b y

theorem composite_eval : composite_eval_stmt := by
  intro I J _ _ m t b c a x y h
  have e := sum_congr (s₁ := univ) rfl fun j _ => congrArg (fun z => (b j:ℝ) * z) (h j)
  change (∑ j, (b j:ℝ) * lin (c j) (a j) x) = ∑ j, (b j:ℝ) * ((m:ℝ) * y j) at e
  simp only [lin,mul_add,mul_sum,sum_add_distrib] at e
  have hr : (∑ j, (b j:ℝ) * ((m:ℝ) * y j)) = (m:ℝ) * ∑ j, (b j:ℝ)*y j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [hr] at e
  simp only [lin,compositeC,compositeA,Int.cast_add,Int.cast_sum,Int.cast_mul,sum_mul,mul_assoc]
  rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))]
  linarith only [e]

def type_substitution_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (B L : ℝ) (m : ℤ) (c : J → ℤ)
    (a : J → I → ℤ) (f g : I → ℝ) (u v : J → ℝ),
    0 < (m:ℝ) → |(m:ℝ)| ≤ L → (∀ j, weight (c j) (a j) ≤ L) →
    (∀ j, lin (c j) (a j) f = (m:ℝ) * u j) →
    (∀ j, lin (c j) (a j) g = (m:ℝ) * v j) →
    agrees (B*L) f g → agrees B u v

theorem type_substitution : type_substitution_stmt := by
  intro I J _ _ B L m c a f g u v hm hl hw hf hg ht t b h
  have hL : 0 ≤ L := (abs_nonneg _).trans hl
  have e := ht _ _ ((composite_weight m t b c a L hl hw).trans
    (mul_le_mul_of_nonneg_right h hL))
  rw [composite_eval m t b c a f u hf, composite_eval m t b c a g v hg] at e
  have he := sign_scale _ _ (m:ℝ)⁻¹ e
  rwa [inv_mul_cancel_left₀ hm.ne',inv_mul_cancel_left₀ hm.ne'] at he

end LinearTypes

/-! Avoiding the exceptional roots and controlling logarithmic cancellation. -/

def separated_lift_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (points : I → ℝ) (z δ η : ℝ),
    0 < δ → 2 * Fintype.card I * δ ≤ η →
    ∃ w : ℝ, |w-z| ≤ η ∧ ∀ i, δ ≤ |w-points i|

theorem separated_lift : separated_lift_stmt := by
  intro I _ p z δ η hd hb
  let n := Fintype.card I
  let t := fun k : Fin (n+1) => z + 2 * (k.val:ℝ) * δ
  have close : ∀ k, |t k - z| ≤ η := by
    intro k
    have h : (k.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    unfold t
    rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
    change 2 * (n:ℝ) * δ ≤ η at hb
    linarith only [hb,mul_le_mul_of_nonneg_right h hd.le]
  by_contra! bad
  have h : ∀ k, ∃ i, |t k - p i| < δ := fun k => bad (t k) (close k)
  choose f hf using h
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have hi := abs_lt.mp (hf i)
  have hj := abs_lt.mp (hf j)
  rw [he] at hi
  have sep : ∀ a b : Fin (n+1), a < b → t a + 2 * δ ≤ t b := by
    intro a b hab
    have e : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt hab
    unfold t
    linarith only [mul_le_mul_of_nonneg_right e hd.le]
  rcases lt_or_gt_of_ne hne with h1 | h1
  · linarith [sep i j h1]
  · linarith [sep j i h1]

def lg (x : ℝ) := Real.log x / Real.log 2
def ep (z : ℝ) := (2:ℝ)^z

lemma log_two_lower : 1/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

lemma log_two_positive : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma ep_pos (z : ℝ) : 0 < ep z := Real.rpow_pos_of_pos (by norm_num) _
lemma lg_ep (z : ℝ) : lg (ep z) = z := by
  unfold lg ep
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2),mul_div_cancel_right₀ _ log_two_positive.ne']

lemma lg_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : lg (x*y) = lg x + lg y := by
  simp only [lg, Real.log_mul hx hy,add_div]

lemma lg_abs (x : ℝ) : lg |x| = lg x := by simp [lg]

lemma lg_strict {x y : ℝ} (hx : 0 < x) (h : x < y) : lg x < lg y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx h) log_two_positive

lemma lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  (div_le_div_of_nonneg_right (Real.log_le_log hx h) log_two_positive.le)

lemma lt_of_lg {x y : ℝ} (hy : 0 < y) (h : lg x < lg y) : x < y :=
  lt_of_not_ge fun he => h.not_ge (lg_mono hy he)

def logarithm_error_stmt : Prop :=
  ∀ v η : ℝ, 0 ≤ η → η ≤ 1/2 → |v-1| ≤ η → |lg v| ≤ 4*η

theorem logarithm_error : logarithm_error_stmt := by
  intro v η he hb hv
  obtain ⟨hl, hu⟩ := abs_le.mp hv
  have hp : 0 < v := by linarith
  have hi : v⁻¹ ≤ 1 + 2*η := by
    apply (inv_le_iff_one_le_mul₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_right (show 1-η ≤ v by linarith)
      (by linarith : 0 ≤ 1+2*η)]
  have ha := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at ha
  have hw := Real.log_le_sub_one_of_pos hp
  have hm := mul_le_mul_of_nonneg_left log_two_lower he
  unfold lg
  rw [abs_le, le_div_iff₀ log_two_positive, div_le_iff₀ log_two_positive]
  constructor <;> linarith

def dominant_term_stmt : Prop :=
  ∀ a b η : ℝ, a ≠ 0 → 0 ≤ η → η ≤ 1/2 → |b| ≤ η * |a| →
    sameSign (a+b) a ∧ a+b ≠ 0 ∧ |lg (a+b) - lg a| ≤ 4*η

theorem dominant_term : dominant_term_stmt := by
  intro a b η ha hp he hb
  let q := (a+b)/a
  have hq : |q-1| ≤ η := by
    have e : q-1 = b/a := by unfold q; field_simp; ring
    rw [e,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr ha)).mpr hb
  have pos : 0 < q := by linarith [(abs_le.mp hq).1]
  have eq : a+b = q*a := (div_mul_cancel₀ _ ha).symm
  have sn : sameSign (a+b) a := by
    rw [eq]
    have ht := sign_scale _ _ a (show sameSign q 1 by
      exact ⟨iff_of_false pos.not_ge (by norm_num), iff_of_true pos.le zero_le_one⟩)
    rwa [mul_comm a q,mul_one] at ht
  rw [eq,lg_mul pos.ne' ha,add_sub_cancel_right]
  exact ⟨eq ▸ sn,mul_ne_zero pos.ne' ha,logarithm_error q η hp he hq⟩

def far_terms_stmt : Prop :=
  ∀ a b D : ℝ, a ≠ 0 → b ≠ 0 → 2 ≤ D → D-1 ≤ lg a - lg b →
    sameSign (a+b) a ∧ a+b ≠ 0 ∧ |lg (a+b) - lg a| ≤ 8 * ep (-D)

theorem far_terms : far_terms_stmt := by
  intro a b D ha hb hd h
  have he : 2 * ep (-D) ≤ 1/2 := by
    have hc : ep (-D) ≤ ep (-2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h0 : ep (-2) = 1/4 := by
      unfold ep
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    linarith
  have hp := ep_pos (-D)
  have hr : |b| ≤ 2 * ep (-D) * |a| := by
    by_contra! bad
    have v := lg_strict (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hp) (abs_pos.mpr ha)) bad
    rw [lg_mul (by positivity) (abs_pos.mpr ha).ne',lg_mul (by norm_num) hp.ne',
      lg_ep,lg_abs,lg_abs] at v
    have l2 : lg 2 = 1 := div_self log_two_positive.ne'
    linarith
  obtain ⟨hs,hn,he'⟩ := dominant_term a b _ ha (by positivity) he hr
  exact ⟨hs,hn,by linarith⟩

section Cancellation

def relative_separation_stmt : Prop :=
  ∀ a b δ : ℝ, a ≠ 0 → b ≠ 0 → 0 < δ → δ ≤ 1 → δ ≤ lg a - lg b →
    δ/4 * |a| ≤ |a+b| ∧ |a+b| ≤ 2 * |a|

theorem relative_separation : relative_separation_stmt := by
  intro a b δ ha hb hd hd1 h
  have hp := abs_pos.mpr ha
  have hq := abs_pos.mpr hb
  have hr := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne', Real.log_abs, Real.log_abs] at hr
  unfold lg at h
  rw [← sub_div] at h
  have h1 := (le_div_iff₀ log_two_positive).mp h
  have h2 : 1 + δ/2 ≤ |a|/|b| := by
    linarith [mul_le_mul_of_nonneg_left log_two_lower hd.le]
  have h3 := (le_div_iff₀ hq).mp h2
  have h4 : (1+δ/2) * (1-δ/4) ≥ 1 := by nlinarith
  have h5 : |b| ≤ |a| * (1-δ/4) := by
    calc
      _ ≤ |b| * ((1+δ/2)*(1-δ/4)) := le_mul_of_one_le_right hq.le h4
      _ = (1+δ/2) * |b| * (1-δ/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by linarith)
  have h6 : |a| ≤ |a+b| + |b| := by
    simpa using abs_sub (a+b) b
  have lt : |b| ≤ |a| := by nlinarith [mul_nonneg hp.le hd.le]
  exact ⟨by linarith,(abs_add_le a b).trans (by linarith)⟩

def log_cancellation_stmt : Prop :=
  ∀ a b T : ℝ, a ≠ 0 → b ≠ 0 → 0 ≤ T → ep (-T) ≤ lg a - lg b →
    a+b ≠ 0 ∧ lg a - T - 2 ≤ lg (a+b) ∧ lg (a+b) ≤ lg a + 1

theorem log_cancellation : log_cancellation_stmt := by
  intro a b T ha hb ht h
  have h1 : ep (-T) ≤ 1 := by
    unfold ep
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hp := ep_pos (-T)
  obtain ⟨hl,hu⟩ := relative_separation a b _ ha hb hp h1 h
  have pos := mul_pos (show 0 < ep (-T)/4 by positivity) (abs_pos.mpr ha)
  have good := pos.trans_le hl
  have low := lg_mono pos hl
  have high := lg_mono good hu
  have e : ep (-T) / 4 = ep (-T-2) := by
    unfold ep
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [e, lg_mul (ep_pos _).ne' (abs_pos.mpr ha).ne', lg_ep,lg_abs,lg_abs] at low
  rw [lg_mul (by norm_num) (abs_pos.mpr ha).ne',lg_abs,lg_abs] at high
  have l2 : lg 2 = 1 := div_self log_two_positive.ne'
  exact ⟨abs_pos.mp good,by linarith,by linarith⟩

def near_correction_stmt : Prop :=
  ∀ a b G H D J η : ℝ, a ≠ 0 → b ≠ 0 → 2 ≤ D → 0 ≤ J → 0 < η → η ≤ 1/4 →
    |lg a - G| ≤ η → |lg b - H| ≤ η → |G-H| ≤ D →
    ep (-(D+J+2)) ≤ |lg a-lg b| →
    a+b ≠ 0 ∧ ∃ m : ℤ, |η*m| ≤ 3*D+J+10 ∧ |lg (a+b) - (G + η*m)| ≤ η

theorem near_correction : near_correction_stmt := by
  intro a b G H D J η ha hb hd hj he he1 hga hgb hh hsep
  obtain ⟨hl,hr⟩ := abs_le.mp hga
  obtain ⟨hl',hr'⟩ := abs_le.mp hgb
  obtain ⟨hl'',hr''⟩ := abs_le.mp hh
  have ht : 0 ≤ D+J+2 := by linarith
  have bounds : a+b ≠ 0 ∧ |lg (a+b) - G| ≤ 3*D+J+9 := by
    rcases le_total (lg b) (lg a) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hsep
      obtain ⟨hn,lo,hi⟩ := log_cancellation a b _ ha hb ht hsep
      exact ⟨hn,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hsep
      obtain ⟨hn,lo,hi⟩ := log_cancellation b a _ hb ha ht hsep
      rw [add_comm]
      exact ⟨hn,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  let t := (lg (a+b)-G) / η
  have h1 : (⌊t⌋:ℝ) * η ≤ lg (a+b)-G := (le_div_iff₀ he).mp (Int.floor_le t)
  have h2 : lg (a+b)-G < ((⌊t⌋:ℝ)+1) * η := (div_lt_iff₀ he).mp (Int.lt_floor_add_one t)
  obtain ⟨lo,hi⟩ := abs_le.mp bounds.2
  refine ⟨bounds.1,⌊t⌋,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

def far_proxy_stmt : Prop :=
  ∀ a b G H D η : ℝ, a ≠ 0 → b ≠ 0 → 2 ≤ D → η = ep (-D) → η ≤ 1/2 →
    |lg a - G| ≤ η → |lg b - H| ≤ η → D < G-H →
    sameSign (a+b) a ∧ a+b ≠ 0 ∧ |lg (a+b) - G| ≤ 9*η

theorem far_proxy : far_proxy_stmt := by
  intro a b G H D η ha hb hd he hp hga hgb hh
  have gap : D-1 ≤ lg a - lg b := by
    linarith [(abs_le.mp hga).1,(abs_le.mp hgb).2]
  obtain ⟨hs,hn,hc⟩ := far_terms a b D ha hb hd gap
  rw [← he] at hc
  obtain ⟨hl,hr⟩ := abs_le.mp hc
  obtain ⟨hl',hr'⟩ := abs_le.mp hga
  exact ⟨hs,hn,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Cancellation

/-! Turning two very different scalar comparisons into a single approximate
threshold oracle. The additive tolerance is in the compressed coordinates. -/

def answers (X z η v : ℝ) : Prop :=
  (z + 16*η < X → 0 < v) ∧ (X < z - 16*η → v < 0)

def far_decision_stmt : Prop :=
  ∀ X z T Z a w η : ℝ, 0 < η → |a-T| ≤ η → |w-Z| ≤ η →
    sameSign (X-z-16*η) (T-Z-16*η) → sameSign (X-z+16*η) (T-Z+16*η) →
    answers X z η (a-w)

theorem far_decision : far_decision_stmt := by
  intro X z T Z a w η hp ha hw hf hg
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  obtain ⟨h3,h4⟩ := abs_le.mp hw
  constructor
  · intro h
    have he : 0 < T-Z-16*η := lt_of_not_ge fun he => by linarith [hf.1.mpr he]
    linarith
  · intro h
    have he : T-Z+16*η < 0 := lt_of_not_ge fun he => by linarith [hg.2.mpr he]
    linarith

def near_decision_stmt : Prop :=
  ∀ X z Y T G a b q w η : ℝ, 0 < η → |a-T| ≤ η → |b-G| ≤ η →
    |z-Y-q| ≤ η → |w-q| ≤ η →
    sameSign (X-Y-q-14*η) (T-G-q-14*η) →
    sameSign (X-Y-q+14*η) (T-G-q+14*η) →
    answers X z η (a-(b+w))

theorem near_decision : near_decision_stmt := by
  intro X z Y T G a b q w η hp ha hb hq hw hf hg
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  obtain ⟨h3,h4⟩ := abs_le.mp hb
  obtain ⟨h5,h6⟩ := abs_le.mp hq
  obtain ⟨h7,h8⟩ := abs_le.mp hw
  constructor
  · intro h
    have he : 0 < T-G-q-14*η := lt_of_not_ge fun he => by linarith [hf.1.mpr he]
    linarith
  · intro h
    have he : T-G-q+14*η < 0 := lt_of_not_ge fun he => by linarith [hg.2.mpr he]
    linarith

def directed_test_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (M : Game S A) (b : S) (v : S → ℝ) (a s d X z η : ℝ),
    anchor M b v = v → (s = 1 ∨ s = -1) → 0 < s * (v b - a) → 0 < d →
    answers X z η (lg (s * (v b - a)) - lg d) →
    answers X z η (s * (runFixed M (a+s*d) b - (a+s*d)))

theorem directed_test : directed_test_stmt := by
  intro S A _ _ _ _ M b v a s d X z η hv hs hp hd h
  obtain ⟨hl,_,hr⟩ := (implicit_test M b v hv).2 (a+s*d)
  have p : z+16*η < X → d < s * (v b - a) := fun hz =>
    lt_of_lg hp (sub_pos.mp (h.1 hz))
  have n : X < z-16*η → s * (v b - a) < d := fun hz =>
    lt_of_lg hd (sub_neg.mp (h.2 hz))
  rcases hs with he | he
  · subst s
    constructor
    · intro hz
      have hi := hr.mpr (by linarith [p hz])
      linarith
    · intro hz
      have hi := hl.mpr (by linarith [n hz])
      linarith
  · subst s
    constructor
    · intro hz
      have hi := hl.mpr (by linarith [p hz])
      linarith
    · intro hz
      have hi := hr.mpr (by linarith [n hz])
      linarith

def lifted_oracle_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (M : Game S A) (b : S) (v : S → ℝ) (a s X z T Z w η : ℝ),
    anchor M b v = v → (s = 1 ∨ s = -1) → 0 < s * (v b - a) →
    0 < η → |lg (s * (v b - a)) - T| ≤ η → |w-Z| ≤ η →
    sameSign (X-z-16*η) (T-Z-16*η) → sameSign (X-z+16*η) (T-Z+16*η) →
    answers X z η (s * (runFixed M (a+s*ep w) b - (a+s*ep w)))

theorem lifted_oracle : lifted_oracle_stmt := by
  intro S A _ _ _ _ M b v a s X z T Z w η hv hs hp hη ha hw hf hg
  apply directed_test M b v a s _ X z η hv hs hp (ep_pos w)
  rw [lg_ep]
  exact far_decision X z T Z _ w η hη ha hw hf hg

def explicit_oracle_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (M : Game S A) (b : S) (v : S → ℝ) (a s d X z Y T G q w η : ℝ),
    anchor M b v = v → (s = 1 ∨ s = -1) → 0 < s * (v b - a) →
    d ≠ a → 0 < w → 0 < η → |lg (s * (v b - a)) - T| ≤ η → |lg (d-a)-G| ≤ η →
    |z-Y-q| ≤ η → |lg w-q| ≤ η →
    sameSign (X-Y-q-14*η) (T-G-q-14*η) → sameSign (X-Y-q+14*η) (T-G-q+14*η) →
    answers X z η (s * (runFixed M (a+s*(|d-a| * w)) b - (a+s*(|d-a| * w))))

theorem explicit_oracle : explicit_oracle_stmt := by
  intro S A _ _ _ _ M b v a s d X z Y T G q w η hv hs hp hd hw hη ha hb hq hh hf hg
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hd)
  apply directed_test M b v a s _ X z η hv hs hp (mul_pos hpos hw)
  rw [lg_mul hpos.ne' hw.ne',lg_abs]
  exact near_decision X z Y T G _ _ q _ η hη ha hb hq hh hf hg

def bracket (X η : ℝ) (u : ℕ → ℝ) (l r : ℕ → ℝ) :=
  l 0 ≤ X ∧ X ≤ r 0 ∧
  ∀ k, let z := (l k + r k) / 2
       answers X z η (u k) ∧
       ((0 ≤ u k ∧ l (k+1) = max (l k) (z - 16*η) ∧ r (k+1) = r k) ∨
        (u k ≤ 0 ∧ r (k+1) = min (r k) (z + 16*η) ∧ l (k+1) = l k))

def threshold_search_stmt : Prop :=
  ∀ (X η : ℝ) (u l r : ℕ → ℝ), 0 ≤ η → bracket X η u l r →
    ∀ k, l k ≤ X ∧ X ≤ r k ∧ r k - l k ≤ (1/2:ℝ)^k * (r 0 - l 0) + 32*η

theorem threshold_search : threshold_search_stmt := by
  intro X η u l r hη hb k
  induction k with
  | zero =>
    exact ⟨hb.1,hb.2.1,by rw [pow_zero]; linarith⟩
  | succ k ih =>
    obtain ⟨hl,hr,hw⟩ := ih
    rw [pow_succ]
    obtain ⟨h,hd⟩ := hb.2.2 k
    rcases hd with ⟨hu,leq,req⟩ | ⟨hu,req,leq⟩
    · rw [leq,req]
      have hc := le_of_not_gt fun he => hu.not_gt (h.2 he)
      refine ⟨max_le hl hc,hr,?_⟩
      linarith only [hw,le_max_right (l k) ((l k + r k)/2 - 16*η)]
    · rw [leq,req]
      have hc := le_of_not_gt fun he => hu.not_gt (h.1 he)
      refine ⟨hl,le_min hr hc,?_⟩
      linarith only [hw,min_le_right (r k) ((l k + r k)/2 + 16*η)]

def estimate_log_stmt : Prop :=
  ∀ (X η : ℝ) (u l r : ℕ → ℝ) (k : ℕ), 0 ≤ η → bracket X η u l r →
    (1/2:ℝ)^k * (r 0 - l 0) ≤ 32*η → |(l k + r k)/2 - X| ≤ 32*η

theorem estimate_log : estimate_log_stmt := by
  intro X η u l r k he hb hs
  obtain ⟨hl,hr,hw⟩ := threshold_search X η u l r he hb k
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-! Grid tolerance for cofactor calibration. Projection of the complete
linear system in the price variables uses the cited LP projection lemma. -/

def grid (e E w v : ℝ) : Prop :=
  if -E ≤ w then e * ⌊w/e⌋ - e ≤ v ∧ v ≤ e * ⌈w/e⌉ + e else v ≤ -E + e

def grid_feasible_stmt : Prop :=
  ∀ e E w v : ℝ, 0 < e → |v-w| ≤ e/4 → grid e E w v

theorem grid_feasible : grid_feasible_stmt := by
  intro e E w v he h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold grid
  split
  · have h1 := (le_div_iff₀ he).mp (Int.floor_le (w/e))
    have h2 := (div_le_iff₀ he).mp (Int.le_ceil (w/e))
    constructor <;> linarith
  · linarith

def grid_lift_stmt : Prop :=
  ∀ e E w v d : ℝ, 0 < e → grid e E w v → |d-v| ≤ e/4 →
    (-E ≤ w → |d-w| ≤ 3*e) ∧ (w < -E → d ≤ -E+2*e)

theorem grid_lift : grid_lift_stmt := by
  intro e E w v d he h hv
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  unfold grid at h
  constructor
  · intro hw
    rw [if_pos hw] at h
    have h1 := (div_lt_iff₀ he).mp (Int.lt_floor_add_one (w/e))
    have h2 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (w/e)) he
    rw [add_mul,div_mul_cancel₀ _ he.ne'] at h2
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  · intro hw
    rw [if_neg hw.not_ge] at h
    linarith

lemma ep_mono {a b : ℝ} (h : a ≤ b) : ep a ≤ ep b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma ep_add (a b : ℝ) : ep (a+b) = ep a * ep b :=
  Real.rpow_add (by norm_num) _ _

lemma ep_zero : ep 0 = 1 := by simp [ep]

lemma ep_small {e x : ℝ} (he : 0 < e) (hb : e ≤ 1/12) (hx : |x| ≤ 3*e) :
    |ep x - 1| ≤ 6*e := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 : Real.log 2 * x ≤ 3*e := by
    nlinarith [mul_le_mul_of_nonneg_left hu log_two_positive.le]
  have h2 : -3*e ≤ Real.log 2 * x := by
    nlinarith [mul_le_mul_of_nonneg_left hl log_two_positive.le]
  unfold ep
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have h3 := (Real.exp_le_exp.mpr h1).trans
    (Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith))
  have h4 : 1/(1 - 3*e) ≤ 1 + 6*e := by
    apply (div_le_iff₀ (by linarith : 0 < 1-3*e)).mpr
    nlinarith
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp (Real.log 2 * x)],by linarith⟩

def magnitude_error_stmt : Prop :=
  ∀ e E w v d : ℝ, 0 < e → e ≤ 1/12 → ep (-E) = e → w ≤ 0 →
    grid e E w v → |d-v| ≤ e/4 → |ep d - ep w| ≤ 8*e

theorem magnitude_error : magnitude_error_stmt := by
  intro e E w v d he hb hE hw hv hd
  obtain ⟨h,h'⟩ := grid_lift e E w v d he hv hd
  rcases le_or_gt (-E) w with hm | hm
  · have h1 : ep w ≤ 1 := (ep_mono hw).trans_eq ep_zero
    have h2 : ep d - ep w = ep w * (ep (d-w) - 1) := by
      rw [mul_sub,← ep_add,add_sub_cancel, mul_one]
    rw [h2,abs_mul,abs_of_pos (ep_pos w)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans
      ((ep_small he hb (h hm)).trans (by linarith))
  have hp := ep_mono (h' hm)
  rw [ep_add,hE] at hp
  have h1 : |2*e| ≤ 3*e := by rw [abs_of_pos (by positivity)]; linarith
  have h2 : ep (2*e) ≤ 2 := by linarith [(abs_le.mp (ep_small he hb h1)).2]
  have h3 := hp.trans (mul_le_mul_of_nonneg_left h2 he.le)
  have h4 := (ep_mono hm.le).trans_eq hE
  exact abs_le.mpr ⟨by linarith [ep_pos d],by linarith [ep_pos w]⟩

def circuit_maximum_stmt : Prop :=
  ∀ e E w v d r : ℝ, 0 < e → e ≤ 1/24 → 1 ≤ E → -1 < w → w ≤ 0 →
    grid e E w v → |d-v| ≤ e/4 → r ≤ 3*e → ep r ≤ 3 * ep d

theorem circuit_maximum : circuit_maximum_stmt := by
  intro e E w v d r he hb hE hl _ hv hd hr
  have h := (grid_lift e E w v d he hv hd).1 (by linarith)
  have h1 : r ≤ d+1+3*e+3*e := by linarith [(abs_le.mp h).1]
  have h2 : ep (6*e) ≤ 3/2 := by
    have hh := ep_small (show 0 < 2*e by linarith) (by linarith)
      (show |6*e| ≤ 3*(2*e) by rw [abs_of_pos (by positivity)]; linarith)
    linarith [(abs_le.mp hh).2]
  have h3 := ep_mono (show r ≤ d+(1+6*e) by linarith)
  have h4 : ep 1 = 2 := by norm_num [ep]
  rw [ep_add,ep_add,h4] at h3
  linarith only [h3,mul_le_mul_of_nonneg_left h2 (ep_pos d).le]

def surplus_rounding_stmt : Prop :=
  ∀ u v x y : ℝ, (⌊v⌋:ℝ)-y ≤ (⌊u⌋:ℝ)-x →
    -1 < (u-x)-(v-y)

theorem surplus_rounding : surplus_rounding_stmt := by
  intro u v x y h
  linarith [Int.floor_le u,Int.lt_floor_add_one v]

/-! The slack support test and exact policy evaluation. -/
section Recovery
open Matrix

def normalized_support_stmt : Prop :=
  ∀ {I : Type} (C : Submodule ℝ (I → ℝ)) (q i : I) (v : I → ℝ),
    v ∈ C → (∀ j, 0 ≤ v j) → v q = 1 →
    (∀ w ∈ C, (∀ j, 0 ≤ w j) → w q = 1 → w i = v i) →
    ((∃ y ∈ C, (∀ j, 0 ≤ y j) ∧ 0 < y i) ↔ 0 < v i)

theorem normalized_support : normalized_support_stmt := by
  intro I C q i v hv hp hq hu
  constructor
  · rintro ⟨y,hy,hr,hi⟩
    have hpos : 0 < v q + y q := by rw [hq]; linarith [hr q]
    let w := (v q + y q)⁻¹ • (v + y)
    have hw : w ∈ C := C.smul_mem _ (C.add_mem hv hy)
    have hw0 : ∀ j, 0 ≤ w j := fun j =>
      mul_nonneg (inv_pos.mpr hpos).le (add_nonneg (hp j) (hr j))
    have hwq : w q = 1 := inv_mul_cancel₀ hpos.ne'
    rw [← hu w hw hw0 hwq]
    exact mul_pos (inv_pos.mpr hpos) (add_pos_of_nonneg_of_pos (hp i) hi)
  · exact fun h => ⟨v,hv,hp,h⟩

def discountedMatrix {S : Type} [DecidableEq S] (L : S → S → ℝ) (g : ℝ) : Matrix S S ℝ :=
  1 - Matrix.of (fun i j => g * L i j)

variable {S : Type} [Fintype S] [DecidableEq S]

lemma linear_system (L : S → S → ℝ) (g : ℝ) (x : S → ℝ) (i : S) :
    (discountedMatrix L g).mulVec x i = x i - g * cost (L i) x := by
  rw [discountedMatrix,sub_mulVec,one_mulVec]
  simp only [Pi.sub_apply, mulVec, dotProduct, of_apply, cost,mul_sum,mul_assoc]

def resolve_det_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (L : S → S → ℝ) (g : ℝ),
    (∀ i j, 0 ≤ L i j) → (∀ i, mass (L i) ≤ 1) → 0 ≤ g → g < 1 →
    (discountedMatrix L g).det ≠ 0

theorem resolve_det : resolve_det_stmt := by
  intro S _ _ L g hl hm hg ht bad
  obtain ⟨v,hv,he⟩ := det_kernel _ bad
  have ha : ∀ i, v i = g * cost (L i) v := by
    intro i
    have eq := congrFun he i
    rw [linear_system] at eq
    exact sub_eq_zero.mp eq
  have hbound : ∀ i, |v i| ≤ 0 := by
    intro i
    obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => |v i|) ⟨i,mem_univ i⟩
    apply (hk i (mem_univ i)).trans
    by_contra! hpos
    have hc : |cost (L k) v| ≤ |v k| := by
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ j, L k j * |v k| := sum_le_sum fun j hj => by
          rw [abs_mul,abs_of_nonneg (hl k j)]
          exact mul_le_mul_of_nonneg_left (hk j hj) (hl k j)
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_of_le_one_left hpos.le (hm k)
    have h : |v k| ≤ g * |v k| := by
      calc
        _ = g * |cost (L k) v| := by rw [ha k,abs_mul,abs_of_nonneg hg]
        _ ≤ _ := mul_le_mul_of_nonneg_left hc hg
    exact (mul_lt_of_lt_one_left hpos ht).not_ge h
  exact hv (funext fun i => abs_nonpos_iff.mp (hbound i))

def affine_recovery_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (L : S → S → ℝ) (g : ℝ)
    (a b x : S → ℝ) (t : ℝ),
    (∀ i j, 0 ≤ L i j) → (∀ i, mass (L i) ≤ 1) → 0 ≤ g → g < 1 →
    (∀ i, x i = a i + t*b i + g * cost (L i) x) →
    x = ((discountedMatrix L g)⁻¹).mulVec a + t • ((discountedMatrix L g)⁻¹).mulVec b

theorem affine_recovery : affine_recovery_stmt := by
  intro S _ _ L g a b x t hl hm hg ht hx
  let D := discountedMatrix L g
  have he : D.mulVec x = a + t • b := by
    funext i
    unfold D
    rw [linear_system]
    change x i - g * cost (L i) x = a i + t*b i
    linarith only [hx i]
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr (resolve_det L g hl hm hg ht)
  have h := congrArg (fun y => (D⁻¹).mulVec y) he
  change (D⁻¹).mulVec (D.mulVec x) = (D⁻¹).mulVec (a + t • b) at h
  rw [mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec,mulVec_add,mulVec_smul] at h
  exact h

def recover_full_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [DecidableEq S] (r : S → A → ℝ) (g : ℝ)
    (U : S → A → (S → ℝ) → Prop) (v : S → ℝ) (π : S → A) (q : S → A → S → ℝ),
    0 ≤ g → g < 1 → (∀ i a p, U i a p → prob p) → optimalPair r g U v π q →
    v = ((discountedMatrix (fun i => q i (π i)) g)⁻¹).mulVec (fun i => r i (π i))

theorem recover_full : recover_full_stmt := by
  intro S A _ _ r g U v π q hg ht hu hp
  have he : ∀ i, prob (q i (π i)) := fun i => hu _ _ _ (hp.1 i (π i)).1
  have h := affine_recovery (fun i => q i (π i)) g (fun i => r i (π i)) 0 v 0
    (fun i => (he i).1) (fun i => (he i).2.le) hg ht (fun i => by simpa using hp.2 i)
  simpa using h

end Recovery

end

end RobustPayment

-- Public statement comparisons and dependency reports.
example : RobustPayment.choose_mass_stmt := RobustPayment.choose_mass
#print axioms RobustPayment.choose_mass
example : RobustPayment.cheapest_residue_stmt := RobustPayment.cheapest_residue
#print axioms RobustPayment.cheapest_residue
example : RobustPayment.linear_error_stmt := RobustPayment.linear_error
#print axioms RobustPayment.linear_error
example : RobustPayment.exchange_bound_stmt := RobustPayment.exchange_bound
#print axioms RobustPayment.exchange_bound
example : RobustPayment.sorted_fill_minimizes_stmt := RobustPayment.sorted_fill_minimizes
#print axioms RobustPayment.sorted_fill_minimizes
example : RobustPayment.tv_formula_stmt := RobustPayment.tv_formula
#print axioms RobustPayment.tv_formula
example : RobustPayment.trim_bounds_stmt := RobustPayment.trim_bounds
#print axioms RobustPayment.trim_bounds
example : RobustPayment.capped_mass_stmt := RobustPayment.capped_mass
#print axioms RobustPayment.capped_mass
example : RobustPayment.tv_support_stmt := RobustPayment.tv_support
#print axioms RobustPayment.tv_support
example : RobustPayment.tv_feasible_stmt := RobustPayment.tv_feasible
#print axioms RobustPayment.tv_feasible
example : RobustPayment.box_support_stmt := RobustPayment.box_support
#print axioms RobustPayment.box_support
example : RobustPayment.box_feasible_stmt := RobustPayment.box_feasible
#print axioms RobustPayment.box_feasible
example : RobustPayment.tv_block_stmt := RobustPayment.tv_block
#print axioms RobustPayment.tv_block
example : RobustPayment.box_block_stmt := RobustPayment.box_block
#print axioms RobustPayment.box_block
example : RobustPayment.row_minimum_stmt := RobustPayment.row_minimum
#print axioms RobustPayment.row_minimum
example : RobustPayment.greedy_exists_stmt := RobustPayment.greedy_exists
#print axioms RobustPayment.greedy_exists
example : RobustPayment.tail_error_stmt := RobustPayment.tail_error
#print axioms RobustPayment.tail_error
example : RobustPayment.exact_row_stmt := RobustPayment.exact_row
#print axioms RobustPayment.exact_row
example : RobustPayment.bell_error_stmt := RobustPayment.bell_error
#print axioms RobustPayment.bell_error
example : RobustPayment.joint_contraction_stmt := RobustPayment.joint_contraction
#print axioms RobustPayment.joint_contraction
example : RobustPayment.joint_unique_stmt := RobustPayment.joint_unique
#print axioms RobustPayment.joint_unique
example : RobustPayment.sweep_fix_stmt := RobustPayment.sweep_fix
#print axioms RobustPayment.sweep_fix
example : RobustPayment.anchor_unique_stmt := RobustPayment.anchor_unique
#print axioms RobustPayment.anchor_unique
example : RobustPayment.block_bound_stmt := RobustPayment.block_bound
#print axioms RobustPayment.block_bound
example : RobustPayment.payment_lipschitz_stmt := RobustPayment.payment_lipschitz
#print axioms RobustPayment.payment_lipschitz
example : RobustPayment.payment_strict_stmt := RobustPayment.payment_strict
#print axioms RobustPayment.payment_strict
example : RobustPayment.root_test_stmt := RobustPayment.root_test
#print axioms RobustPayment.root_test
example : RobustPayment.ratio_free_stmt := RobustPayment.ratio_free
#print axioms RobustPayment.ratio_free
example : RobustPayment.sweep_rate_stmt := RobustPayment.sweep_rate
#print axioms RobustPayment.sweep_rate
example : RobustPayment.freeze_gap_stmt := RobustPayment.freeze_gap
#print axioms RobustPayment.freeze_gap
example : RobustPayment.frozen_start_stmt := RobustPayment.frozen_start
#print axioms RobustPayment.frozen_start
example : RobustPayment.sweep_power_stmt := RobustPayment.sweep_power
#print axioms RobustPayment.sweep_power
example : RobustPayment.batch_decay_stmt := RobustPayment.batch_decay
#print axioms RobustPayment.batch_decay
example : RobustPayment.round_decay_stmt := RobustPayment.round_decay
#print axioms RobustPayment.round_decay
example : RobustPayment.phase_error_stmt := RobustPayment.phase_error
#print axioms RobustPayment.phase_error
example : RobustPayment.comparison_budget_stmt := RobustPayment.comparison_budget
#print axioms RobustPayment.comparison_budget
example : RobustPayment.spread_valid_stmt := RobustPayment.spread_valid
#print axioms RobustPayment.spread_valid
example : RobustPayment.strict_or_exact_stmt := RobustPayment.strict_or_exact
#print axioms RobustPayment.strict_or_exact
example : RobustPayment.progress_stmt := RobustPayment.progress
#print axioms RobustPayment.progress
example : RobustPayment.iteration_invariant_stmt := RobustPayment.iteration_invariant
#print axioms RobustPayment.iteration_invariant
example : RobustPayment.exact_after_comparisons_stmt := RobustPayment.exact_after_comparisons
#print axioms RobustPayment.exact_after_comparisons
example : RobustPayment.implicit_test_stmt := RobustPayment.implicit_test
#print axioms RobustPayment.implicit_test
example : RobustPayment.cap_tv_stmt := RobustPayment.cap_tv
#print axioms RobustPayment.cap_tv
example : RobustPayment.realize_all_stmt := RobustPayment.realize_all
#print axioms RobustPayment.realize_all
example : RobustPayment.original_comparison_stmt := RobustPayment.original_comparison
#print axioms RobustPayment.original_comparison
example : RobustPayment.upper_any_guess_stmt := RobustPayment.upper_any_guess
#print axioms RobustPayment.upper_any_guess
example : RobustPayment.valid_guess_upper_stmt := RobustPayment.valid_guess_upper
#print axioms RobustPayment.valid_guess_upper
example : RobustPayment.valid_guess_optimal_stmt := RobustPayment.valid_guess_optimal
#print axioms RobustPayment.valid_guess_optimal
example : RobustPayment.anchor_comparison_stmt := RobustPayment.anchor_comparison
#print axioms RobustPayment.anchor_comparison
example : RobustPayment.best_destination_stmt := RobustPayment.best_destination
#print axioms RobustPayment.best_destination
example : RobustPayment.robust_planning_stmt := RobustPayment.robust_planning
#print axioms RobustPayment.robust_planning
example : RobustPayment.kernel_partition_stmt := RobustPayment.kernel_partition
#print axioms RobustPayment.kernel_partition
example : RobustPayment.transfer_singular_stmt := RobustPayment.transfer_singular
#print axioms RobustPayment.transfer_singular
example : RobustPayment.bilinear_minor_stmt := RobustPayment.bilinear_minor
#print axioms RobustPayment.bilinear_minor
example : RobustPayment.factor_minor_stmt := RobustPayment.factor_minor
#print axioms RobustPayment.factor_minor
example : RobustPayment.sign_scale_stmt := RobustPayment.sign_scale
#print axioms RobustPayment.sign_scale
example : RobustPayment.cut_lift_stmt := RobustPayment.cut_lift
#print axioms RobustPayment.cut_lift
example : RobustPayment.projected_sign_stmt := RobustPayment.projected_sign
#print axioms RobustPayment.projected_sign
example : RobustPayment.affine_lift_stmt := RobustPayment.affine_lift
#print axioms RobustPayment.affine_lift
example : RobustPayment.cross_weight_stmt := RobustPayment.cross_weight
#print axioms RobustPayment.cross_weight
example : RobustPayment.type_lift_stmt := RobustPayment.type_lift
#print axioms RobustPayment.type_lift
example : RobustPayment.composite_weight_stmt := RobustPayment.composite_weight
#print axioms RobustPayment.composite_weight
example : RobustPayment.composite_eval_stmt := RobustPayment.composite_eval
#print axioms RobustPayment.composite_eval
example : RobustPayment.type_substitution_stmt := RobustPayment.type_substitution
#print axioms RobustPayment.type_substitution
example : RobustPayment.separated_lift_stmt := RobustPayment.separated_lift
#print axioms RobustPayment.separated_lift
example : RobustPayment.logarithm_error_stmt := RobustPayment.logarithm_error
#print axioms RobustPayment.logarithm_error
example : RobustPayment.dominant_term_stmt := RobustPayment.dominant_term
#print axioms RobustPayment.dominant_term
example : RobustPayment.far_terms_stmt := RobustPayment.far_terms
#print axioms RobustPayment.far_terms
example : RobustPayment.relative_separation_stmt := RobustPayment.relative_separation
#print axioms RobustPayment.relative_separation
example : RobustPayment.log_cancellation_stmt := RobustPayment.log_cancellation
#print axioms RobustPayment.log_cancellation
example : RobustPayment.near_correction_stmt := RobustPayment.near_correction
#print axioms RobustPayment.near_correction
example : RobustPayment.far_proxy_stmt := RobustPayment.far_proxy
#print axioms RobustPayment.far_proxy
example : RobustPayment.far_decision_stmt := RobustPayment.far_decision
#print axioms RobustPayment.far_decision
example : RobustPayment.near_decision_stmt := RobustPayment.near_decision
#print axioms RobustPayment.near_decision
example : RobustPayment.directed_test_stmt := RobustPayment.directed_test
#print axioms RobustPayment.directed_test
example : RobustPayment.lifted_oracle_stmt := RobustPayment.lifted_oracle
#print axioms RobustPayment.lifted_oracle
example : RobustPayment.explicit_oracle_stmt := RobustPayment.explicit_oracle
#print axioms RobustPayment.explicit_oracle
example : RobustPayment.threshold_search_stmt := RobustPayment.threshold_search
#print axioms RobustPayment.threshold_search
example : RobustPayment.estimate_log_stmt := RobustPayment.estimate_log
#print axioms RobustPayment.estimate_log
example : RobustPayment.grid_feasible_stmt := RobustPayment.grid_feasible
#print axioms RobustPayment.grid_feasible
example : RobustPayment.grid_lift_stmt := RobustPayment.grid_lift
#print axioms RobustPayment.grid_lift
example : RobustPayment.magnitude_error_stmt := RobustPayment.magnitude_error
#print axioms RobustPayment.magnitude_error
example : RobustPayment.circuit_maximum_stmt := RobustPayment.circuit_maximum
#print axioms RobustPayment.circuit_maximum
example : RobustPayment.surplus_rounding_stmt := RobustPayment.surplus_rounding
#print axioms RobustPayment.surplus_rounding
example : RobustPayment.normalized_support_stmt := RobustPayment.normalized_support
#print axioms RobustPayment.normalized_support
example : RobustPayment.resolve_det_stmt := RobustPayment.resolve_det
#print axioms RobustPayment.resolve_det
example : RobustPayment.affine_recovery_stmt := RobustPayment.affine_recovery
#print axioms RobustPayment.affine_recovery
example : RobustPayment.recover_full_stmt := RobustPayment.recover_full
#print axioms RobustPayment.recover_full

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# What the two domination numbers miss

The finite experiment uses a distribution over actual actions. The algorithm
receives the observation vector with unobserved entries replaced by zero. Its
expected regret is defined recursively on an arbitrary list of loss vectors.
In particular neither a stochastic environment nor independent observations
within one round are assumptions of the regret theorem.
-/

open Finset
open scoped Classical
open Filter Topology

namespace WeakCover
noncomputable section

structure Law (V : Type) [Fintype V] where
  p : V → ℝ
  pos : ∀ i, 0 ≤ p i
  mass : (∑ i, p i) = 1

def flag (P : Prop) : ℝ := if P then 1 else 0

lemma flag_range (P : Prop) : 0 ≤ flag P ∧ flag P ≤ 1 := by
  unfold flag
  split <;> norm_num

lemma flag_imp {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases p : P
  · simp [flag, p, h p]
  · simpa [flag, p] using (flag_range Q).1

lemma flags_card {V : Type} [Fintype V] (P : V → Prop) :
    ∑ i, flag (P i) = ((univ.filter P).card : ℝ) := by
  simp [flag]

section Basic
variable {V : Type} [Fintype V]

def E (d : Law V) (x : V → ℝ) := ∑ i, d.p i * x i

lemma entry_le (d : Law V) (i : V) : d.p i ≤ 1 := by
  rw [← d.mass]
  exact single_le_sum (f := d.p) (fun j _ => d.pos j) (mem_univ i)

lemma E_const (d : Law V) (c : ℝ) : E d (fun _ => c) = c := by
  rw [E, ← sum_mul, d.mass, one_mul]

lemma E_mono (d : Law V) {x y : V → ℝ} (h : ∀ i, x i ≤ y i) : E d x ≤ E d y :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (d.pos i))

lemma E_add (d : Law V) (x y : V → ℝ) :
    E d (fun i => x i + y i) = E d x + E d y := by
  simp only [E, mul_add, sum_add_distrib]

lemma E_sub (d : Law V) (x y : V → ℝ) :
    E d (fun i => x i - y i) = E d x - E d y := by
  simp only [E, mul_sub, sum_sub_distrib]

lemma E_mul (d : Law V) (c : ℝ) (x : V → ℝ) :
    E d (fun i => c * x i) = c * E d x := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)

lemma E_sum {I : Type} [Fintype I] (d : Law V) (x : I → V → ℝ) :
    E d (fun i => ∑ j, x j i) = ∑ j, E d (x j) := by
  simp only [E, mul_sum]
  exact sum_comm

def point (i : V) : Law V where
  p j := if j = i then 1 else 0
  pos j := by split <;> norm_num
  mass := by simp

lemma E_point (i : V) (x : V → ℝ) : E (point i) x = x i := by
  simp [E, point]

def mix (d e : Law V) (u : ℝ) (h : 0 ≤ u) (g : u ≤ 1) : Law V where
  p i := (1-u)*d.p i+u*e.p i
  pos i := add_nonneg (mul_nonneg (sub_nonneg.mpr g) (d.pos i)) (mul_nonneg h (e.pos i))
  mass := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, d.mass, e.mass]; ring

lemma E_mix (d e : Law V) (u : ℝ) (h : 0 ≤ u) (g : u ≤ 1) (x : V → ℝ) :
    E (mix d e u h g) x = (1-u)*E d x+u*E e x := by
  simp only [E, mix, add_mul, sum_add_distrib, mul_assoc, mul_sum]

def size (V : Type) [Fintype V] : ℝ := Fintype.card V

lemma size_bound (V : Type) [Fintype V] [Nonempty V] : 1 ≤ size V := by
  unfold size
  exact_mod_cast Nat.succ_le_iff.mpr (Fintype.card_pos (α := V))

def uniform (V : Type) [Fintype V] [Nonempty V] : Law V where
  p _ := 1/size V
  pos _ := by unfold size; positivity
  mass := by
    have h : 0 < size V := lt_of_lt_of_le zero_lt_one (size_bound V)
    rw [sum_const, card_univ, nsmul_eq_mul]
    change size V * (1 / size V) = 1
    field_simp

def Visible (G : V → V → Prop) := ∀ i, ∃ j, G j i
def Weak (G : V → V → Prop) :=
  Visible G ∧ ∃ i j, j ≠ i ∧ ¬ G i i ∧ ¬ G j i

def obs (G : V → V → Prop) (d : Law V) (i : V) := E d (fun j => flag (G j i))

lemma observed (G : V → V → Prop) (d : Law V) {i j : V} (h : G j i) :
    d.p j ≤ obs G d i := by
  have u := single_le_sum (s := univ) (f := fun a => d.p a * flag (G a i))
    (fun a _ => mul_nonneg (d.pos _) (flag_range _).1) (mem_univ j)
  simpa [obs, E, flag, h] using u

lemma obs_pos (G : V → V → Prop) (d : Law V) (i : V) : 0 ≤ obs G d i :=
  sum_nonneg (fun j _ => mul_nonneg (d.pos j) (flag_range _).1)

def price (G : V → V → Prop) (y : V → ℝ) (i : V) :=
  ∑ j, y j * flag (G j i)

def Cover (G : V → V → Prop) (y : V → ℝ) :=
  (∀ j, 0 ≤ y j) ∧ ∀ i, ¬ G i i → 1 ≤ price G y i

def Packing (G : V → V → Prop) (z : V → ℝ) :=
  (∀ i, 0 ≤ z i) ∧ (∀ i, G i i → z i = 0) ∧
    ∀ j, ∑ i, z i * flag (G j i) ≤ 1

def mark (S : Finset V) (i : V) := flag (i ∈ S)

lemma mark_mass (S : Finset V) : ∑ i, mark S i = (S.card : ℝ) := by
  unfold mark
  rw [flags_card]
  congr 2
  ext i
  simp

end Basic

def dual_bound_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (y z : V → ℝ),
    Cover G y → Packing G z → ∑ i, z i ≤ ∑ j, y j

theorem dual_bound : dual_bound_stmt := by
  intro V inst G y z cover pack
  calc
    _ ≤ ∑ i, z i * price G y i := by
      apply sum_le_sum
      intro i _
      by_cases h : G i i
      · simp [pack.2.1 i h]
      exact le_mul_of_one_le_right (pack.1 i) (cover.2 i h)
    _ = ∑ j, y j * ∑ i, z i * flag (G j i) := by
      simp only [price, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)
    _ ≤ _ := sum_le_sum (fun j _ => mul_le_of_le_one_right (cover.1 j) (pack.2.2 j))

def row_cap_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (S : Finset V)
    (h : ℝ), 0 < h → (∀ i ∈ S, ¬G i i) →
    (∀ j, ∑ i ∈ S, flag (G j i) ≤ h) →
    Packing G (fun i => mark S i / h)

theorem row_cap : row_cap_stmt := by
  intro V inst G S h hp hl hc
  refine ⟨fun i => div_nonneg (flag_range _).1 hp.le, ?_, ?_⟩
  · intro i hi
    have t : i ∉ S := fun u => hl i u hi
    simp [mark, flag, t]
  intro j
  calc
    _ = (∑ i ∈ S, flag (G j i))/h := by
      rw [sum_div]
      rw [show ∑ i ∈ S, flag (G j i)/h =
        ∑ i, if i ∈ S then flag (G j i)/h else 0 by simp]
      apply sum_congr rfl
      intro i _
      by_cases a : i ∈ S <;> by_cases b : G j i <;> simp [mark, flag, a,b]
    _ ≤ 1 := (div_le_one hp).mpr (hc j)

def Costs (V : Type) [Fintype V] (G : V → V → Prop) (x : ℝ) : Prop :=
  (∃ S : Finset V, Cover G (mark S) ∧ (S.card : ℝ) = x) ∧
  (∃ z, Packing G z ∧ ∑ i, z i = x) ∧
  (∀ y, Cover G y → x ≤ ∑ j, y j) ∧
  (∀ z, Packing G z → ∑ i, z i ≤ x) ∧
  (∀ S : Finset V, Cover G (mark S) → x ≤ (S.card : ℝ))

def tight_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (S : Finset V) (z : V → ℝ)
    (x : ℝ), Cover G (mark S) → Packing G z → (S.card : ℝ) = x →
    ∑ i, z i = x → Costs V G x

theorem tight : tight_stmt := by
  intro V inst G S z x hy hz hyx hzx
  have hh : ∀ y, Cover G y → x ≤ ∑ j, y j := by
    intro y h
    rw [← hzx]
    exact dual_bound V G y z h hz
  refine ⟨⟨S,hy,hyx⟩,⟨z,hz,hzx⟩,hh,?_,?_⟩
  · intro w hw
    rw [← hyx, ← mark_mass]
    exact dual_bound V G _ w hy hw
  intro T hT
  rw [← mark_mass]
  exact hh _ hT

abbrev Group (s : ℕ) := Fin s × Fin s
abbrev Target (s : ℕ) := Group s × Fin s
abbrev Probe (s : ℕ) := Fin s → Target s
abbrev Act (s : ℕ) := Target s ⊕ Probe s

def panel (s : ℕ) : Act s → Act s → Prop
  | .inl j, .inl i => j.1 = i.1 ∧ j ≠ i
  | .inl _, .inr _ => False
  | .inr f, .inl i => ∃ k, f k = i
  | .inr f, .inr g => f = g

def panel_size_stmt : Prop :=
  ∀ s, Fintype.card (Act s) = s^3+(s^3)^s

theorem panel_size : panel_size_stmt := by
  intro s
  have t : Fintype.card (Target s) = s^3 := by
    simp [Target, Group]; ring
  rw [Fintype.card_sum, Fintype.card_fun, t, Fintype.card_fin]

def panel_weak_stmt : Prop := ∀ s, 2 ≤ s → Weak (panel s)

theorem panel_weak : panel_weak_stmt := by
  intro s h
  let u : Fin s := ⟨0,by omega⟩
  let v : Fin s := ⟨1,by omega⟩
  have huv : v ≠ u := by simp [v, u]
  constructor
  · rintro (i|f)
    · exact ⟨.inr (fun _ => i),u,rfl⟩
    exact ⟨.inr f,rfl⟩
  exact ⟨.inl ((u,u),u),.inr (fun _ => ((u,u),v)),by simp,
    fun H => H.2 rfl,fun ⟨_,e⟩ => huv (congrArg Prod.snd e)⟩

section Panel
variable {s : ℕ}

def targets (s : ℕ) : Finset (Act s) :=
  (univ : Finset (Target s)).image Sum.inl

lemma mem_targets (i : Target s) : (Sum.inl i : Act s) ∈ targets s := by
  simp [targets]

def slots : Act s → Probe s
  | .inl u => fun j => (u.1,j)
  | .inr f => f

lemma hits_slots (j : Act s) (i : Target s) (h : panel s j (.inl i)) :
    ∃ t, slots j t = i := by
  cases j with
  | inl u => exact ⟨i.2,Prod.ext h.1 rfl⟩
  | inr f => exact h

def capacity_stmt : Prop :=
  ∀ (m : ℕ) (j : Act m), ∑ i ∈ targets m, flag (panel m j i) ≤ (m : ℝ)

theorem capacity : capacity_stmt := by
  intro m j
  rw [targets, sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
  change ∑ i : Target m, flag (panel m j (.inl i)) ≤ (m : ℝ)
  rw [flags_card]
  have sub : (univ.filter fun i : Target m => panel m j (.inl i)) ⊆ univ.image (slots j) := by
    intro i hi
    obtain ⟨t,ht⟩ := hits_slots j i (mem_filter.mp hi).2
    exact mem_image.mpr ⟨t,mem_univ _,ht⟩
  have le : (univ.filter fun i : Target m => panel m j (.inl i)).card ≤ m := by
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  exact_mod_cast le

def tile (u : Group s) : Act s := .inr (fun j => ((u.1,j),u.2))

def grid (s : ℕ) : Finset (Act s) := (univ : Finset (Group s)).image tile

def grid_cover_stmt : Prop :=
  ∀ m, Cover (panel m) (mark (grid m)) ∧ (grid m).card = m^2

theorem grid_cover : grid_cover_stmt := by
  intro m
  constructor
  · refine ⟨fun _ => (flag_range _).1,?_⟩
    rintro (⟨⟨a,b⟩,c⟩|f) h
    · have t : tile (a,c) ∈ grid m := mem_image_of_mem _ (mem_univ _)
      have o : panel m (tile (a,c)) (.inl ((a,b),c)) := ⟨b,rfl⟩
      have u := single_le_sum (s := univ) (f := fun j : Act m =>
          mark (grid m) j * flag (panel m j (.inl ((a,b),c))))
        (fun _ _ => mul_nonneg (flag_range _).1 (flag_range _).1) (mem_univ (tile (a,c)))
      unfold price
      exact (show (1:ℝ) ≤ mark (grid m) (tile (a,c)) * flag (panel m (tile (a,c)) (.inl ((a,b),c)))
        by simp [mark,flag,t,o]).trans u
    exact False.elim (h rfl)
  have inj : Function.Injective (@tile m) := by
    rintro ⟨a,c⟩ ⟨b,d⟩ e
    have he := congrFun (Sum.inr.inj e) a
    simpa using he
  rw [grid, card_image_of_injective _ inj]
  simp [Group, pow_two]

def panel_costs_stmt : Prop :=
  ∀ s : ℕ, 0 < s → Costs (Act s) (panel s) ((s:ℝ)^2)

theorem panel_costs : panel_costs_stmt := by
  intro m h
  have pos : 0 < (m:ℝ) := by exact_mod_cast h
  have hl : ∀ i ∈ targets m, ¬panel m i i := by
    intro i hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact fun a => a.2 rfl
  have hc := row_cap (Act m) (panel m) (targets m) m pos hl (capacity m)
  apply tight _ _ _ _ _ (grid_cover m).1 hc
  · exact_mod_cast (grid_cover m).2
  rw [← sum_div, mark_mass, targets, card_image_of_injective _ Sum.inl_injective, card_univ]
  simp only [Target, Group, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  field_simp

lemma pair_row (h : 2 ≤ s) (i j : Target s) :
    ∃ w : Act s, panel s w (.inl i) ∧ panel s w (.inl j) := by
  let a : Fin s := ⟨0,by omega⟩
  let b : Fin s := ⟨1,by omega⟩
  have e : b ≠ a := by simp [a,b]
  refine ⟨.inr (fun k => if k = a then i else j),⟨a,?_⟩,⟨b,?_⟩⟩ <;> simp [e]

def pack_one_stmt : Prop :=
  ∀ m, 2 ≤ m → ∀ S : Finset (Act m), Packing (panel m) (mark S) → S.card ≤ 1

theorem pack_one : pack_one_stmt := by
  intro m h S p
  have unlooped : ∀ i ∈ S, ∃ t, i = Sum.inl t := by
    rintro (i|f) hi
    · exact ⟨i,rfl⟩
    have u := p.2.1 (.inr f) rfl
    simp [mark, flag, hi] at u
  apply card_le_one.mpr
  intro i hi j hj
  by_contra ne
  obtain ⟨x,rfl⟩ := unlooped i hi
  obtain ⟨y,rfl⟩ := unlooped j hj
  obtain ⟨w,a,b⟩ := pair_row h x y
  have z : (∑ i ∈ ({Sum.inl x,Sum.inl y} : Finset (Act m)), mark S i * flag (panel m w i)) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      mul_nonneg (flag_range _).1 (flag_range _).1)).trans (p.2.2 w)
  rw [sum_pair ne] at z
  norm_num [mark,flag,hi,hj,a,b] at z

end Panel

/-! A finite second-difference estimate, also valid at a zero prediction. -/

def rootGap (x y : ℝ) :=
  2 * Real.sqrt ((x+y)/2) - Real.sqrt x - Real.sqrt y

def root_gap_identity_stmt : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y →
    rootGap x y * (2 * Real.sqrt ((x+y)/2)+Real.sqrt x+Real.sqrt y) =
      (Real.sqrt x-Real.sqrt y)^2

theorem root_gap_identity : root_gap_identity_stmt := by
  intro x y hx hy
  unfold rootGap
  have t := Real.sq_sqrt (show 0 ≤ (x+y)/2 by positivity)
  linear_combination 4*t - 2*Real.sq_sqrt hx - 2*Real.sq_sqrt hy

lemma gap_nn {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ rootGap x y := by
  have h := root_gap_identity x y hx.le hy.le
  exact nonneg_of_mul_nonneg_left (h.symm ▸ sq_nonneg (Real.sqrt x-Real.sqrt y))
    (by positivity)

def root_gap_bound_stmt : Prop :=
  ∀ x y, 0 < y → y ≤ x →
    (x-y)^2 ≤ 16*(Real.sqrt x)^3*rootGap x y

theorem root_gap_bound : root_gap_bound_stmt := by
  intro x y hy le
  have hx := hy.trans_le le
  have a := Real.sqrt_le_sqrt le
  have b := Real.sqrt_le_sqrt (show (x+y)/2 ≤ x by linarith)
  have e : x-y = (Real.sqrt x-Real.sqrt y)*(Real.sqrt x+Real.sqrt y) := by
    nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  have g := gap_nn hx hy
  calc
    _ = (Real.sqrt x-Real.sqrt y)^2*(Real.sqrt x+Real.sqrt y)^2 := by
      rw [e, mul_pow]
    _ = rootGap x y * (2*Real.sqrt ((x+y)/2)+Real.sqrt x+Real.sqrt y) *
          (Real.sqrt x+Real.sqrt y)^2 := by
      rw [root_gap_identity x y hx.le hy.le]
    _ ≤ rootGap x y * (4*Real.sqrt x) * (2*Real.sqrt x)^2 := by
      have m : 2*Real.sqrt ((x+y)/2)+Real.sqrt x+Real.sqrt y ≤ 4*Real.sqrt x := by
        linarith
      have n : Real.sqrt x+Real.sqrt y ≤ 2*Real.sqrt x := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left m g)
        (pow_le_pow_left₀ (by positivity) n 2) (by positivity) (by positivity)
    _ = _ := by ring

structure Shape where
  a : ℝ
  t : ℝ
  c : ℝ
  ha : 0 < a
  ht : 0 < t
  hc : 0 < c

def penalty (r : Shape) (p : ℝ) := -Real.sqrt (p+r.a) - r.c*Real.sqrt (p+r.t)
def invCurv (r : Shape) (p : ℝ) :=
  min ((Real.sqrt (p+r.a))^3) ((Real.sqrt (p+r.t))^3/r.c)
def midGap (r : Shape) (p q : ℝ) := penalty r p+penalty r q-2*penalty r ((p+q)/2)

lemma weight_pos (r : Shape) {p : ℝ} (hp : 0 ≤ p) : 0 < invCurv r p := by
  have := r.ha
  have ht := r.ht
  have hc := r.hc
  unfold invCurv
  exact lt_min (by positivity) (by positivity)

lemma gap_split (r : Shape) (p q : ℝ) :
    midGap r p q = rootGap (p+r.a) (q+r.a) + r.c*rootGap (p+r.t) (q+r.t) := by
  unfold midGap penalty rootGap
  rw [show (p+r.a+(q+r.a))/2 = (p+q)/2+r.a by ring,
    show (p+r.t+(q+r.t))/2 = (p+q)/2+r.t by ring]
  ring

lemma gap_bounds (r : Shape) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    rootGap (p+r.a) (q+r.a) ≤ midGap r p q ∧
    r.c*rootGap (p+r.t) (q+r.t) ≤ midGap r p q ∧
    0 ≤ midGap r p q := by
  have a := gap_nn (add_pos_of_nonneg_of_pos hp r.ha) (add_pos_of_nonneg_of_pos hq r.ha)
  have t := mul_nonneg r.hc.le
    (gap_nn (add_pos_of_nonneg_of_pos hp r.ht) (add_pos_of_nonneg_of_pos hq r.ht))
  rw [gap_split]
  exact ⟨le_add_of_nonneg_right t, le_add_of_nonneg_left a, add_nonneg a t⟩

def penalty_gap_stmt : Prop :=
  ∀ r : Shape, ∀ p q, 0 ≤ q → q ≤ p → (p-q)^2 ≤ 16*invCurv r p * midGap r p q

theorem penalty_gap : penalty_gap_stmt := by
  intro r p q hq le
  have h := gap_bounds r (hq.trans le) hq
  unfold invCurv
  rcases le_total (Real.sqrt (p+r.a)^3) (Real.sqrt (p+r.t)^3/r.c) with ha|ht
  · rw [min_eq_left ha]
    have k := root_gap_bound _ _ (add_pos_of_nonneg_of_pos hq r.ha)
      (show q+r.a ≤ p+r.a by linarith)
    rw [add_sub_add_right_eq_sub] at k
    exact k.trans (mul_le_mul_of_nonneg_left h.1 (by positivity))
  rw [min_eq_right ht]
  have k := root_gap_bound _ _ (add_pos_of_nonneg_of_pos hq r.ht)
    (show q+r.t ≤ p+r.t by linarith)
  rw [add_sub_add_right_eq_sub] at k
  have hc := r.hc
  apply k.trans
  calc
    _ = 16*(Real.sqrt (p+r.t)^3/r.c) * (r.c * rootGap (p+r.t) (q+r.t)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h.2.1 (by positivity)

def charge_stmt : Prop :=
  ∀ r : Shape, ∀ p q z, 0 ≤ p → 0 ≤ q → 0 ≤ z →
    z*(p-q) ≤ midGap r p q + 4 * invCurv r p * z^2

theorem charge : charge_stmt := by
  intro r p q z hp hq hz
  have w := weight_pos r hp
  rcases le_total q p with h|h
  · apply le_of_mul_le_mul_left _ (show 0 < 16*invCurv r p by positivity)
    linear_combination penalty_gap r p q hq h + sq_nonneg (p-q-8*invCurv r p*z)
  exact (mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr h)).trans
    (add_nonneg (gap_bounds r hp hq).2.2 (by positivity))


/-- The proofs below use only continuity and one finite-difference
inequality. Later constructions supply both facts explicitly. -/
structure Regularizer where
  pot : ℝ → ℝ
  weight : ℝ → ℝ
  cont : Continuous pot
  pos : ∀ p, 0 ≤ p → 0 < weight p
  cost : ∀ p q z, 0 ≤ p → 0 ≤ q → 0 ≤ z →
    z*(p-q) ≤ pot p+pot q-2*pot ((p+q)/2) + 4 * weight p * z^2

def regGap (r : Regularizer) (p q : ℝ) := r.pot p+r.pot q-2*r.pot ((p+q)/2)

lemma regCost (r : Regularizer) (p q z : ℝ) (a : 0 ≤ p) (b : 0 ≤ q) (c : 0 ≤ z) :
    z*(p-q) ≤ regGap r p q + 4 * r.weight p * z^2 :=
  r.cost p q z a b c

def twoRoots (r : Shape) : Regularizer where
  pot := penalty r
  weight := invCurv r
  cont := by unfold penalty; fun_prop
  pos _ := weight_pos r
  cost := charge r

section Potential
variable {V : Type} [Fintype V]

def simplex (V : Type) [Fintype V] : Set (V → ℝ) :=
  Set.Icc (fun _ => 0) (fun _ => 1) ∩ {p | ∑ i, p i = 1}

lemma in_simplex (d : Law V) : d.p ∈ simplex V :=
  ⟨⟨d.pos,entry_le d⟩,d.mass⟩

def lossScore (r : Regularizer) (L p : V → ℝ) :=
  ∑ i, (L i * p i + r.pot (p i))

def existence_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (r : Regularizer) (L : A → ℝ),
    ∃ d : Law A, ∀ e : Law A, lossScore r L d.p ≤ lossScore r L e.p

theorem existence : existence_stmt := by
  intro A fin ne r L
  have c : Continuous (fun p : A → ℝ => ∑ i, p i) := by fun_prop
  have k : IsCompact (simplex A) :=
    isCompact_Icc.inter_right (isClosed_eq c continuous_const)
  have t : Continuous (lossScore r L) := by
    have cr := r.cont
    unfold lossScore
    fun_prop
  obtain ⟨x,hx,p⟩ := k.exists_isMinOn ⟨_,in_simplex (uniform A)⟩ t.continuousOn
  exact ⟨⟨x,hx.1.1,hx.2⟩,fun e => p (in_simplex e)⟩

variable [Nonempty V]

def leader (r : Regularizer) (L : V → ℝ) : Law V :=
  Classical.choose (existence V r L)

def phi (r : Regularizer) (L : V → ℝ) := lossScore r L (leader r L).p

lemma minimizes (r : Regularizer) (L : V → ℝ) (d : Law V) : phi r L ≤ lossScore r L d.p :=
  Classical.choose_spec (existence V r L) d

def average (d e : Law V) : Law V where
  p i := (d.p i+e.p i)/2
  pos i := div_nonneg (add_nonneg (d.pos i) (e.pos i)) (by norm_num)
  mass := by rw [← sum_div, sum_add_distrib, d.mass, e.mass]; norm_num

def midpoint_loss_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (r : Regularizer) (L : A → ℝ) (e : Law A),
    phi r L + ∑ i, regGap r ((leader r L).p i) (e.p i) ≤ lossScore r L e.p

theorem midpoint_loss : midpoint_loss_stmt := by
  intro A fin ne r L e
  let d := leader r L
  have eq : (∑ i, regGap r (d.p i) (e.p i)) =
      phi r L + lossScore r L e.p - 2 * lossScore r L (average d e).p := by
    unfold phi lossScore
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    change regGap r (d.p i) (e.p i) =
      L i*d.p i+r.pot (d.p i) + (L i*e.p i+r.pot (e.p i)) -
      2*(L i*((d.p i+e.p i)/2)+r.pot ((d.p i+e.p i)/2))
    unfold regGap
    ring
  change phi r L + (∑ i, regGap r (d.p i) (e.p i)) ≤ _
  linarith only [eq,minimizes r L (average d e)]

def step_cost_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (r : Regularizer) (L z : A → ℝ),
    (∀ i, 0 ≤ z i) →
    E (leader r L) z ≤ phi r (L+z)-phi r L+
       4*(∑ i, r.weight ((leader r L).p i)*z i^2)

theorem step_cost : step_cost_stmt := by
  intro A fin ne r L z hz
  let d := leader r L
  let e := leader r (L+z)
  have eq : phi r (L+z) = lossScore r L e.p + E e z := by
    unfold phi lossScore E
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change (L i+z i)*e.p i+r.pot (e.p i) = _
    ring
  have g : E d z - E e z ≤ (∑ i, regGap r (d.p i) (e.p i)) +
      4*(∑ i, r.weight (d.p i)*z i^2) := by
    unfold E
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [regCost r _ _ _ (d.pos i) (e.pos i) (hz i)]
  have a : phi r L + ∑ i, regGap r (d.p i) (e.p i) ≤ lossScore r L e.p :=
    midpoint_loss A r L e
  change E d z ≤ phi r (L+z)-phi r L+4*(∑ i, r.weight (d.p i)*z i^2)
  linarith only [a,eq,g]

end Potential

/-! The two shifts that keep the range independent of the number of probes. -/

def tuned (s k : ℝ) (a : 0 < s) (b : 0 < k) : Shape where
  a := (1/s)^2
  t := (1/k)^2
  c := 1/k
  ha := by positivity
  ht := by positivity
  hc := by positivity

lemma root_slope {p x : ℝ} (h : 0 ≤ p) (g : 0 < x) :
    0 ≤ Real.sqrt (p+(1/x)^2)-Real.sqrt ((1/x)^2) ∧
    Real.sqrt (p+(1/x)^2)-Real.sqrt ((1/x)^2) ≤ x*p := by
  have a := sub_nonneg.mpr (Real.sqrt_le_sqrt (show (1/x)^2 ≤ p+(1/x)^2 by linarith))
  refine ⟨a,?_⟩
  rw [Real.sqrt_sq (by positivity : 0 ≤ 1/x)] at a ⊢
  have e := Real.sq_sqrt (show 0 ≤ p+(1/x)^2 by positivity)
  have j := mul_nonneg a (Real.sqrt_nonneg (p+(1/x)^2))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1/x by positivity)
  rw [show 1/x*(x*p) = p by field_simp]
  nlinarith only [e,j]

def range_cost_stmt : Prop :=
  ∀ s k (a : 0 < s) (b : 0 < k), ∀ p, 0 ≤ p →
    let r := tuned s k a b
    0 ≤ penalty r 0 - penalty r p ∧ penalty r 0 - penalty r p ≤ (s+1)*p

theorem range_cost : range_cost_stmt := by
  intro s k a b p h
  have x := root_slope h a
  have y := root_slope h b
  have z := mul_le_mul_of_nonneg_left y.2 (show 0 ≤ 1/k by positivity)
  rw [show (1:ℝ)/k*(k*p) = p by field_simp] at z
  have t := mul_nonneg (show 0 ≤ 1/k by positivity) y.1
  dsimp [penalty, tuned]
  rw [zero_add,zero_add]
  constructor <;> linarith only [x.1,x.2,z,t]

def diameter (r : Regularizer) (V : Type) [Fintype V] (B : ℝ) : Prop :=
  ∀ p q : Law V, (∑ i, r.pot (p.p i)) ≤ (∑ i, r.pot (q.p i))+B

def diameter_bound_stmt : Prop :=
  ∀ (V : Type) [Fintype V] s k (a : 0 < s) (b : 0 < k),
    diameter (twoRoots (tuned s k a b)) V (s+1)

theorem diameter_bound : diameter_bound_stmt := by
  intro V inst s k a b p q
  dsimp only [twoRoots]
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  calc
    _ ≤ ∑ i, (s+1)*q.p i := by
      apply sum_le_sum
      intro i _
      linarith only [(range_cost s k a b _ (p.pos i)).1, (range_cost s k a b _ (q.pos i)).2]
    _ = _ := by rw [← mul_sum,q.mass,mul_one]

section Experiment
variable {V : Type} [Fintype V]

def Legal (x : V → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def mask (G : V → V → Prop) (j : V) (x : V → ℝ) : V → ℝ :=
  fun i => flag (G j i) * x i

def estimate (G : V → V → Prop) (d : Law V) (η : ℝ) (y : V → ℝ) : V → ℝ :=
  fun i => η*y i / obs G d i

def increment (G : V → V → Prop) (d : Law V) (η : ℝ) (x : V → ℝ) (j : V) :=
  estimate G d η (mask G j x)

lemma inc_nn {G : V → V → Prop} {d : Law V} {η : ℝ} {x : V → ℝ} (he : 0 ≤ η)
    (hx : Legal x) (j i : V) : 0 ≤ increment G d η x j i :=
  div_nonneg (mul_nonneg he (mul_nonneg (flag_range _).1 (hx i).1)) (obs_pos G d i)

def unbias_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) (d : Law A) (η : ℝ) (x : A → ℝ) (i : A),
    0 < obs G d i → E d (fun j => increment G d η x j i) = η*x i

theorem unbias : unbias_stmt := by
  intro A inst G d η x i h
  calc
    _ = (η*x i/obs G d i) * obs G d i := by
      conv_rhs => rhs; unfold obs
      rw [← E_mul]
      apply congrArg (E d)
      funext j
      unfold increment estimate mask
      ring
    _ = _ := div_mul_cancel₀ _ h.ne'

def second_cost_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) (d : Law A) (η : ℝ) (x : A → ℝ) (i : A),
    0 < obs G d i → E d (fun j => increment G d η x j i ^ 2) = η^2*x i^2/obs G d i

theorem second_cost : second_cost_stmt := by
  intro A inst G d η x i h
  calc
    _ = ((η*x i/obs G d i)^2) * obs G d i := by
      conv_rhs => rhs; unfold obs
      rw [← E_mul]
      apply congrArg (E d)
      funext j
      unfold increment estimate mask flag
      split <;> ring
    _ = _ := by field_simp

def bill (r : Regularizer) (G : V → V → Prop) (p d : Law V) :=
  ∑ i, r.weight (p.p i)/obs G d i

def stable_design (G : V → V → Prop) (r : Regularizer) (d : Law V → Law V) (g B : ℝ) : Prop :=
  ∀ p, (∀ i, 0 < obs G (d p) i) ∧
    (∀ x, Legal x → E (d p) x ≤ E p x+g) ∧ bill r G p (d p) ≤ B

end Experiment

section Estimates
variable {V : Type} [Fintype V]

def weighted_second_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (r : Regularizer) (G : A → A → Prop) (p d : Law A)
    (η : ℝ) (x : A → ℝ), Legal x → (∀ i, 0 < obs G d i) →
    E d (fun j => ∑ i, r.weight (p.p i) * (increment G d η x j i)^2) ≤
      η^2 * bill r G p d

theorem weighted_second : weighted_second_stmt := by
  intro A inst r G p d η x hx ho
  rw [E_sum d (fun i j => r.weight (p.p i) * (increment G d η x j i)^2),bill,mul_sum]
  apply sum_le_sum
  intro i _
  rw [E_mul, second_cost A G d η x i (ho i)]
  have g := r.pos _ (p.pos i)
  have h := ho i
  have t : x i^2 ≤ 1 := by nlinarith [(hx i).1,(hx i).2]
  calc
    _ ≤ r.weight (p.p i) * (η^2 * 1 / obs G d i) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left t (sq_nonneg η)) h.le) g.le
    _ = _ := by ring

lemma estimate_mean (G : V → V → Prop) (p d : Law V)
    (η : ℝ) (x : V → ℝ) (ho : ∀ i, 0 < obs G d i) :
    E d (fun j => E p (increment G d η x j)) = η* E p x := by
  simp only [E, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_left_comm (d.p _) (p.p i), ← mul_sum]
  have e := unbias V G d η x i (ho i)
  unfold E at e
  rw [e]
  ring

def expected_step_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (r : Regularizer) (G : A → A → Prop)
    (p d : Law A) (η : ℝ) (x L : A → ℝ),
    0 ≤ η → Legal x → (∀ i, 0 < obs G d i) → p = leader r L →
    η * E p x ≤ E d (fun j => phi r (L+increment G d η x j)) - phi r L +
        4*η^2*bill r G p d

theorem expected_step : expected_step_stmt := by
  intro A inst ne r G p d η x L he hx ho hp
  subst p
  have step : E d (fun j => E (leader r L) (increment G d η x j)) ≤
      E d (fun j => phi r (L+increment G d η x j) - phi r L +
        4*(∑ i, r.weight ((leader r L).p i) * (increment G d η x j i)^2)) :=
    E_mono d (fun j => step_cost A r L _ (inc_nn he hx j))
  rw [estimate_mean G _ d η x ho, E_add, E_sub, E_const, E_mul] at step
  linarith only [step, weighted_second A r G (leader r L) d η x hx ho]

/-- Constant state dimension. The update argument is an observed vector.
No learner has access to the loss list, future displays, or comparator. -/
structure Strategy (A : Type) [Fintype A] where
  play : (A → ℝ) → Law A
  update : (A → ℝ) → A → (A → ℝ) → (A → ℝ)

def regret (G : V → V → Prop) (π : Strategy V) (i : V) :
    List (V → ℝ) → (V → ℝ) → ℝ
  | [], _ => 0
  | x :: xs, L =>
    E (π.play L) (fun j => x j - x i + regret G π i xs (π.update L j (mask G j x)))

def learner [Nonempty V] (r : Regularizer) (G : V → V → Prop) (d : Law V → Law V) (η : ℝ) :
    Strategy V where
  play L := d (leader r L)
  update L _ y := L + estimate G (d (leader r L)) η y

def residual [Nonempty V] (r : Regularizer) (i : V) (L : V → ℝ) :=
  L i + (∑ j, r.pot ((point i).p j)) - phi r L

lemma residual_nn [Nonempty V] (r : Regularizer) (i : V) (L : V → ℝ) :
    0 ≤ residual r i L := by
  have h := minimizes r L (point i)
  unfold lossScore at h
  rw [sum_add_distrib] at h
  have eq : ∑ j, L j * (point i).p j = L i := by
    simpa only [E,mul_comm] using E_point i L
  rw [eq] at h
  exact sub_nonneg.mpr h

lemma residual_initial [Nonempty V] {r : Regularizer} {B : ℝ} (h : diameter r V B) (i : V) :
    residual r i 0 ≤ B := by
  have c := h (point i) (leader r 0)
  simp only [residual, Pi.zero_apply, zero_add, phi, lossScore, zero_mul]
  linarith only [c]

end Estimates

def insured_step_stmt : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : Regularizer) (G : V → V → Prop)
    (d : Law V → Law V) (η g B : ℝ),
    0 ≤ η → stable_design G r d g B → ∀ (i : V) (x L : V → ℝ), Legal x →
    let P := learner r G d η
    E (P.play L) (fun j => η*(x j-x i) + residual r i (P.update L j (mask G j x))) ≤
        residual r i L + (η*g+4*η^2*B)

theorem insured_step : insured_step_stmt := by
  intro V fin ne r G d η g B he hed i x L hx
  let p := leader r L
  let u := d p
  obtain ⟨ho,hxg,hb⟩ := hed p
  have a := expected_step V r G p u η x L he hx ho rfl
  have c := unbias V G u η x i (ho i)
  have b : η * E u x ≤ η * (E p x+g) := mul_le_mul_of_nonneg_left (hxg x hx) he
  have e : 4*η^2*bill r G p u ≤ 4*η^2*B := mul_le_mul_of_nonneg_left hb (by positivity)
  change E u (fun j => η*(x j-x i)+residual r i (L+increment G u η x j)) ≤ _
  rw [E_add,E_mul,E_sub,E_const]
  simp only [residual, Pi.add_apply]
  rw [E_sub,E_add,E_add,E_const,E_const,c]
  linarith only [a,b,e]

def residual_path_stmt : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : Regularizer) (G : V → V → Prop)
    (d : Law V → Law V) (η g B : ℝ),
    0 ≤ η → stable_design G r d g B → ∀ (i : V) (xs : List (V → ℝ)) (L : V → ℝ),
    (∀ x ∈ xs, Legal x) →
    η * regret G (learner r G d η) i xs L ≤
      residual r i L + xs.length * (η*g+4*η^2*B)

theorem residual_path : residual_path_stmt := by
  intro V fin ne r G d η g B he hd i xs
  let P := learner r G d η
  let b := η*g+4*η^2*B
  induction xs with
  | nil =>
    intro L _
    simp only [regret, List.length_nil, Nat.cast_zero, mul_zero,zero_mul,add_zero]
    exact residual_nn r i L
  | cons x xs ih =>
    intro L legal
    have hx : Legal x := legal _ (by simp)
    have ht : ∀ y ∈ xs, Legal y := fun y hy => legal y (List.mem_cons_of_mem _ hy)
    let next := fun j => P.update L j (mask G j x)
    change η*regret G P i (x::xs) L ≤ _
    rw [regret, ← E_mul]
    calc
      _ ≤ E (P.play L) (fun j => η*(x j-x i)+residual r i (next j)+xs.length*b) := by
        apply E_mono
        intro j
        have h : η*regret G P i xs (next j) ≤ residual r i (next j)+xs.length*b :=
          ih _ ht
        change η*(x j-x i+regret G P i xs (next j)) ≤ _
        linarith only [h]
      _ ≤ _ := by
        rw [E_add,E_const,List.length_cons,Nat.cast_add,Nat.cast_one]
        have h : E (P.play L) (fun j => η*(x j-x i)+residual r i (next j)) ≤
            residual r i L+b := insured_step V r G d η g B he hd i x L hx
        change _ ≤ residual r i L+(↑xs.length+1)*b
        linarith only [h]

def strategy_bound_stmt : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : Regularizer) (G : V → V → Prop)
    (d : Law V → Law V) (η g B D : ℝ),
    0 ≤ η → stable_design G r d g B → diameter r V D →
    ∀ (i : V) (xs : List (V → ℝ)), (∀ x ∈ xs, Legal x) →
    η * regret G (learner r G d η) i xs 0 ≤ D + xs.length * (η*g+4*η^2*B)

theorem strategy_bound : strategy_bound_stmt := by
  intro V fin ne r G d η g B D he hd hg i xs legal
  exact (residual_path V r G d η g B he hd i xs 0 legal).trans
    (add_le_add (residual_initial hg i) le_rfl)

/-! Explicit sampling of simultaneous observations. -/

section Sampling
variable {A B : Type} [Fintype A] [Fintype B]

def imageLaw (d : Law A) (f : A → B) : Law B where
  p i := ∑ j, if f j = i then d.p j else 0
  pos i := by
    apply sum_nonneg
    intro j _
    split
    · exact d.pos j
    exact le_rfl
  mass := by
    rw [sum_comm]
    simp [d.mass]

lemma push_image (d : Law A) (f : A → B) (x : B → ℝ) :
    E (imageLaw d f) x = E d (fun i => x (f i)) := by
  simp only [E, imageLaw, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul]

def draws (d : Law A) (s : ℕ) : Law (Fin s → A) where
  p f := ∏ j, d.p (f j)
  pos f := prod_nonneg (fun j _ => d.pos _)
  mass := by rw [← Fintype.sum_pow,d.mass,one_pow]

def no_hit_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (p : Law V) (s : ℕ) (v : V),
    E (draws p s) (fun f => flag (¬∃ j, f j = v)) = (1-p.p v)^s

theorem no_hit : no_hit_stmt := by
  intro V inst p s v
  let a (i : V) := if i = v then 0 else p.p i
  have mass : ∑ i, a i = 1-p.p v := by
    have e : ∀ i, a i = p.p i - if i = v then p.p i else 0 := by
      intro i
      by_cases h : i = v <;> simp [a,h]
    simp_rw [e]
    rw [sum_sub_distrib,p.mass]
    simp
  rw [← mass,Fintype.sum_pow,E]
  apply sum_congr rfl
  intro f _
  by_cases hit : ∃ j, f j = v
  · rw [show flag (¬∃ j, f j = v) = 0 by simp [flag,hit],mul_zero]
    obtain ⟨j,hj⟩ := hit
    exact (prod_eq_zero (mem_univ j) (by simp [a,hj])).symm
  rw [show flag (¬∃ j, f j = v) = 1 by simp [flag,hit],mul_one]
  change (∏ i, p.p (f i)) = _
  apply prod_congr rfl
  intro j _
  have h : f j ≠ v := fun x => hit ⟨j,x⟩
  simp [a,h]

def at_least_one_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (p : Law V) (s : ℕ) (v : V),
    E (draws p s) (fun f => flag (∃ j, f j = v)) = 1-(1-p.p v)^s

theorem at_least_one : at_least_one_stmt := by
  intro V inst p s v
  have a : E (draws p s) (fun f => flag (∃ j, f j = v) + flag (¬∃ j, f j = v)) = 1 := by
    rw [← E_const (draws p s) 1]
    apply congrArg (E _)
    funext f
    by_cases h : ∃ j, f j = v <;> simp [flag,h]
  rw [E_add, no_hit V p s v] at a
  linarith only [a]

def power_bound_stmt : Prop :=
  ∀ (x : ℝ), 0 ≤ x → x ≤ 1 → ∀ s : ℕ, (1-x)^s * (1+s*x) ≤ 1

theorem power_bound : power_bound_stmt := by
  intro x hx le n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr le) n)) ih
    have nn : 0 ≤ (n:ℝ) := by positivity
    nlinarith [mul_nonneg nn (sq_nonneg x)]

def draw_bound_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (p : Law V) (s : ℕ) (v : V) (u : ℝ),
    u ≤ 2 → u ≤ 2*s*p.p v → u/4 ≤ E (draws p s) (fun f => flag (∃ j, f j = v))

theorem draw_bound : draw_bound_stmt := by
  intro V inst p s v u h e
  rw [at_least_one V p s v]
  have pos := p.pos v
  have g := power_bound _ pos (entry_le p v) s
  apply le_of_mul_le_mul_right _ (show 0 < 1+(s:ℝ)*p.p v by positivity)
  linarith only [g,e,mul_le_mul_of_nonneg_right h (show 0 ≤ (s:ℝ)*p.p v by positivity)]

def enlarge (a : A) (m : A → ℝ) (hm : ∀ i, 0 ≤ m i) (h : ∑ i, m i ≤ 1) : Law A where
  p i := m i + if i = a then (1-∑ k, m k) else 0
  pos i := by
    refine add_nonneg (hm i) ?_
    split
    · exact sub_nonneg.mpr h
    exact le_rfl
  mass := by
    rw [sum_add_distrib]
    simp

lemma enlarge_ge (a : A) (m : A → ℝ) (hm : ∀ i, 0 ≤ m i) (h : ∑ i, m i ≤ 1) (i : A) :
    m i ≤ (enlarge a m hm h).p i := by
  apply le_add_of_nonneg_right
  split
  · exact sub_nonneg.mpr h
  exact le_rfl

end Sampling

def active {V : Type} [Fintype V] (G : V → V → Prop) (p : Law V) (t : ℝ) (i : V) :=
  t < p.p i ∧ ∀ j, G j i → p.p j ≤ t

def unseen_pair_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (p : Law V) (t : ℝ) (i j : V),
    active G p t i → active G p t j → ¬G i j

theorem unseen_pair : unseen_pair_stmt := by
  intro V inst G p t i j a b h
  exact (not_lt.mpr (b.2 i h)) a.1

def active_size_stmt : Prop :=
  ∀ (m : ℕ) (p : Law (Act m)) (t : ℝ), (univ.filter (active (panel m) p t)).card ≤ m^2

theorem active_size : active_size_stmt := by
  intro m p t
  let A := univ.filter (active (panel m) p t)
  let B := univ.filter fun i : Target m => active (panel m) p t (.inl i)
  have e : A = B.image Sum.inl := by
    ext v
    cases v with
    | inl i => simp [A,B]
    | inr f =>
      have n : ¬active (panel m) p t (.inr f) :=
        fun h => unseen_pair _ _ _ _ _ _ h h rfl
      simp [A,n]
  have h : Set.InjOn Prod.fst (B : Set (Target m)) := by
    intro i hi j hj he
    by_contra ne
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    exact unseen_pair _ _ _ _ _ _ a b ⟨he,ne⟩
  have count : B.card ≤ m^2 := by
    rw [← card_image_of_injOn h]
    exact (card_le_univ _).trans (by simp [Group,pow_two])
  change A.card ≤ m^2
  rw [e]
  exact card_image_le.trans count

section Budget
variable {V : Type} [Fintype V]

lemma submass (p : Law V) (A : Finset V) : ∑ i ∈ A, p.p i ≤ 1 := by
  rw [← p.mass]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => p.pos i)

def mass_budget_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (p : Law A) (S : Finset A) (s : ℝ),
    0 < s → (S.card : ℝ) ≤ s^2 → ∑ i ∈ S, (p.p i+(1/s)^2) ≤ 2

theorem mass_budget : mass_budget_stmt := by
  intro A inst p S s pos count
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_right count (sq_nonneg (1/s))
  rw [show s^2*(1/s)^2 = 1 by field_simp] at h
  linarith only [h,submass p S]

def root_budget_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (p : Law A) (S : Finset A) (s : ℝ),
    0 < s → (S.card : ℝ) ≤ s^2 → ∑ i ∈ S, Real.sqrt (p.p i+(1/s)^2) ≤ 2*s

theorem root_budget : root_budget_stmt := by
  intro A inst p S s pos count
  have b := mass_budget A p S s pos count
  have h : ∑ i ∈ S, (2*s)*Real.sqrt (p.p i+(1/s)^2) ≤
      ∑ i ∈ S, (s^2*(p.p i+(1/s)^2)+1) := by
    apply sum_le_sum
    intro i _
    have q := p.pos i
    have sq := Real.sq_sqrt (show 0 ≤ p.p i+(1/s)^2 by positivity)
    linear_combination sq_nonneg (s*Real.sqrt (p.p i+(1/s)^2)-1) + s^2*sq
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
  linarith only [h,count,mul_le_mul_of_nonneg_left b (sq_nonneg s),sq_nonneg s]

lemma root_two {x s : ℝ} (h : x ≤ 1) (a : 1 ≤ s) :
    Real.sqrt (x+(1/s)^2) ≤ 2 := by
  have h0 := zero_lt_one.trans_le a
  have u : 1/s ≤ 1 := (div_le_one h0).mpr a
  apply (Real.sqrt_le_iff).mpr
  constructor
  · norm_num
  nlinarith [show 0 ≤ 1/s by positivity]

end Budget

section Select
variable {s : ℕ}

def quota (p : Law (Act s)) (t : ℝ) (i : Target s) :=
  if active (panel s) p t (.inl i) then Real.sqrt (p.p (.inl i)+(1/(s:ℝ))^2)/(2*s) else 0

lemma quota_nn (p : Law (Act s)) (t : ℝ) (i : Target s) : 0 ≤ quota p t i := by
  unfold quota
  split
  · positivity
  exact le_rfl

def quota_sum_stmt : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ p : Law (Act m), ∀ t, ∑ i, quota p t i ≤ 1

theorem quota_sum : quota_sum_stmt := by
  intro m hm p t
  have a : 0 < (m:ℝ) := by exact_mod_cast hm
  let S := univ.filter (active (panel m) p t)
  have b : (S.card : ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast active_size m p t
  let f (i : Act m) := if active (panel m) p t i then
    Real.sqrt (p.p i+(1/(m:ℝ))^2)/(2*m) else 0
  have nn (i) : 0 ≤ f i := by
    unfold f
    split
    · positivity
    exact le_rfl
  calc
    _ = ∑ i ∈ (univ : Finset (Target m)).image Sum.inl, f i := by
      rw [sum_image (fun _ _ _ _ e => Sum.inl.inj e)]
      rfl
    _ ≤ ∑ i, f i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)
    _ ≤ 1 := by
      unfold f
      rw [← sum_filter,← sum_div]
      apply (div_le_one (show (0:ℝ)<2*m by positivity)).mpr
      exact root_budget _ p S m a b

def probe_plan (p : Law (Act s)) (t : ℝ) (h : 0 < s) : Law (Act s) :=
  let z : Fin s := ⟨0,h⟩
  let u := enlarge ((z,z),z) (quota p t) (quota_nn p t) (quota_sum s h p t)
  imageLaw (draws u s) Sum.inr

def probe_hit_stmt : Prop :=
  ∀ (m : ℕ) (h : 0 < m) (p : Law (Act m)) (t : ℝ) (i : Act m),
    active (panel m) p t i →
    Real.sqrt (p.p i+(1/(m:ℝ))^2)/4 ≤ obs (panel m) (probe_plan p t h) i

theorem probe_hit : probe_hit_stmt := by
  intro m h p t i hi
  have a : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
  have b := zero_lt_one.trans_le a
  cases i with
  | inr f => exact False.elim (unseen_pair _ _ _ _ _ _ hi hi rfl)
  | inl i =>
    let z : Fin m := ⟨0,h⟩
    let u := enlarge ((z,z),z) (quota p t) (quota_nn p t) (quota_sum m h p t)
    have lb : quota p t i ≤ u.p i := enlarge_ge _ _ _ _ _
    unfold quota at lb
    rw [if_pos hi,div_le_iff₀ (by positivity)] at lb
    change _ ≤ E (imageLaw (draws u m) (@Sum.inr (Target m) (Probe m))) _
    rw [push_image]
    exact draw_bound (Target m) u m i _ (root_two (entry_le p _) a) (by linarith only [lb])

end Select

section Exploration
variable {V : Type} [Fintype V] [Nonempty V]

def explore (p u : Law V) (g : ℝ) (a : 0 < g) (b : g ≤ 1/2) :=
  mix p (mix (uniform V) u (1/2) (by norm_num) (by norm_num)) g a.le (by linarith)

def exploration_obs_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (G : A → A → Prop) (p u : Law A)
    (g : ℝ) (a : 0 < g) (b : g ≤ 1/2) (i : A),
    obs G (explore p u g a b) i =
      (1-g)*obs G p i+g/2*obs G (uniform A) i+g/2*obs G u i

theorem exploration_obs : exploration_obs_stmt := by
  intro A inst ne G p u g a b i
  unfold obs explore
  rw [E_mix,E_mix]
  ring

def exploration_floor_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (G : A → A → Prop) (p u : Law A)
    (g : ℝ) (a : 0 < g) (b : g ≤ 1/2) (i : A), Visible G →
    let q := obs G (explore p u g a b) i
    g/(2*size A) ≤ q ∧ g/2*obs G u i ≤ q ∧ obs G p i/2 ≤ q ∧ 0 < q

theorem exploration_floor : exploration_floor_stmt := by
  intro A inst ne G p u g a b i h
  obtain ⟨j, hj⟩ := h i
  have w : 1 / size A ≤ obs G (uniform A) i := observed G (uniform A) hj
  have m := mul_le_mul_of_nonneg_left w (show 0 ≤ g/2 by positivity)
  rw [show g/2*(1/size A) = g/(2*size A) by ring] at m
  have t := mul_nonneg (show 0 ≤ g/2 by positivity) (obs_pos G u i)
  have d := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-g by linarith) (obs_pos G p i)
  have k := zero_lt_one.trans_le (size_bound A)
  have x : 0 < g/(2*size A) := by positivity
  dsimp only
  rw [exploration_obs A G p u g a b]
  have o := obs_pos G p i
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [m,t,d,x,o]

def exploration_cost_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (p u : Law A)
    (g : ℝ) (a : 0 < g) (b : g ≤ 1/2) (x : A → ℝ), Legal x →
    E (explore p u g a b) x ≤ E p x+g

theorem exploration_cost : exploration_cost_stmt := by
  intro A inst ne p u g a b x h
  let v := mix (uniform A) u (1/2) (by norm_num) (by norm_num)
  have l : 0 ≤ E p x := by
    rw [← E_const p 0]
    exact E_mono p (fun i => (h i).1)
  have r : E v x ≤ 1 := by
    rw [← E_const v 1]
    exact E_mono v (fun i => (h i).2)
  unfold explore
  rw [E_mix]
  change (1-g)*E p x+g*E v x ≤ _
  nlinarith only [mul_nonneg a.le l,mul_le_mul_of_nonneg_left r a.le]

end Exploration

def small_weight_stmt : Prop :=
  ∀ (s k : ℝ) (a : 0 < s) (b : 0 < k) (x : ℝ), x ≤ (1/k)^2 →
    invCurv (tuned s k a b) x ≤ 4/k^2

theorem small_weight : small_weight_stmt := by
  intro s k a b x h
  have u : Real.sqrt (x+(1/k)^2) ≤ (3/2)/k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ 2*(1/k)^2 := by linarith
      _ ≤ _ := by field_simp; norm_num
  apply (min_le_right _ _).trans
  change Real.sqrt (x+(1/k)^2)^3/(1/k) ≤ _
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) u 3)
    (show 0 ≤ 1/k by positivity)).trans
  field_simp
  norm_num

def nonactive_cost_stmt : Prop :=
  ∀ (s k : ℝ) (a : 0 < s) (b : 0 < k) (x g q : ℝ),
    1 ≤ s → x ≤ 1 → 0 < g → g*k^3 ≤ 1 →
    g/(2*k) ≤ q → (x ≤ (1/k)^2 ∨ (1/k)^2/2 ≤ q) →
    invCurv (tuned s k a b) x/q ≤ 8/(k*g)

theorem nonactive_cost : nonactive_cost_stmt := by
  intro s k a b x g q sa x1 hg ht hq hx
  rcases hx with hl | hl
  · apply (div_le_div₀ (show 0 ≤ 4/k^2 by positivity) (small_weight s k a b x hl) (by positivity) hq).trans
    field_simp
    norm_num
  have rt : Real.sqrt (x+(1/s)^2) ≤ 3/2 := by
    apply Real.sqrt_le_iff.mpr
    have t := (div_le_one a).mpr sa
    constructor
    · norm_num
    nlinarith [show 0 ≤ 1/s by positivity]
  have hw : invCurv (tuned s k a b) x ≤ 4 := by
    apply (min_le_left _ _).trans
    exact (pow_le_pow_left₀ (by positivity) rt 3).trans (by norm_num)
  apply (div_le_div₀ (show (0:ℝ) ≤ 4 by norm_num) hw (by positivity) hl).trans
  field_simp
  nlinarith only [ht]

def active_cost_stmt : Prop :=
  ∀ (s k : ℝ) (a : 0 < s) (b : 0 < k) (x g q : ℝ),
    0 ≤ x → 0 < g → g/2*(Real.sqrt (x+(1/s)^2)/4) ≤ q →
    invCurv (tuned s k a b) x/q ≤ 8*(x+(1/s)^2)/g

theorem active_cost : active_cost_stmt := by
  intro s k a b x g q hx hg h
  let w := Real.sqrt (x+(1/s)^2)
  have z : 0 < w := by unfold w; positivity
  have eq : w^2 = x+(1/s)^2 := Real.sq_sqrt (by positivity)
  have l : invCurv (tuned s k a b) x ≤ w^3 := min_le_left _ _
  apply (div_le_div₀ (show 0 ≤ w^3 by positivity) l (by positivity) h).trans
  change w^3/(g/2*(w/4)) ≤ 8*(x+(1/s)^2)/g
  rw [← eq]
  field_simp
  norm_num

def observation_bill_stmt : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : V → V → Prop) (s g : ℝ)
    (a : 0 < s) (b : 0 < size V) (u : 0 < g) (v : g ≤ 1/2) (p d : Law V),
    Visible G → 1 ≤ s → g*(size V)^3 ≤ 1 →
    let S := univ.filter (active G p ((1/size V)^2))
    (S.card : ℝ) ≤ s^2 →
    (∀ i ∈ S, Real.sqrt (p.p i+(1/s)^2)/4 ≤ obs G d i) →
    bill (twoRoots (tuned s (size V) a b)) G p (explore p d g u v) ≤ 24/g

theorem observation_bill : observation_bill_stmt := by
  intro V fin ne G s g a b u v p d visible h hg S hc hid
  let k := size V
  let t := (1/k)^2
  let q := obs G (explore p d g u v)
  let w := fun i => p.p i+(1/s)^2
  let f := fun i => if i ∈ S then 8*w i/g else 0
  have hf : ∑ i, f i ≤ 16/g := by
    unfold f
    rw [← sum_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp,← sum_div,← mul_sum]
    exact div_le_div_of_nonneg_right
      (show 8*∑ i ∈ S, w i ≤ 16 by
        change 8*(∑ i ∈ S, (p.p i+(1/s)^2)) ≤ 16
        linarith only [mass_budget V p S s a hc]) u.le
  have hk : ∑ _ : V, 8/(k*g) = 8/g := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    change k * (8/(k*g)) = _
    have kpos : 0 < k := b
    field_simp
  calc
    _ ≤ ∑ i, (f i+8/(k*g)) := by
      apply sum_le_sum
      intro i _
      have r := exploration_floor V G p d g u v i visible
      by_cases hi : i ∈ S
      · have top : g/2 * (Real.sqrt (p.p i+(1/s)^2)/4) ≤ q i :=
          (mul_le_mul_of_nonneg_left (hid i hi) (by positivity)).trans r.2.1
        have e : f i = 8*w i/g := if_pos hi
        rw [e]
        have kpos : 0 < k := b
        exact (active_cost s k a b _ _ _ (p.pos i) u top).trans
          (le_add_of_nonneg_right (by positivity))
      have fe : f i = 0 := if_neg hi
      rw [fe,zero_add]
      apply nonactive_cost s k a b (p.p i) _ _ h (entry_le p i) u hg r.1
      by_cases low : p.p i ≤ t
      · exact Or.inl low
      right
      have exists_high : ∃ j, G j i ∧ t < p.p j := by
        by_contra! bad
        exact hi (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge low,bad⟩)
      obtain ⟨j,edge,high⟩ := exists_high
      exact (div_le_div_of_nonneg_right (high.le.trans (observed G p edge))
        (by norm_num : (0:ℝ) ≤ 2)).trans r.2.2.1
    _ ≤ _ := by
      rw [sum_add_distrib,hk]
      calc
        _ ≤ 16/g + 8/g := add_le_add hf le_rfl
        _ = _ := by ring

def design_stmt : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ [Nonempty (Act m)] (g : ℝ)
    (a : 0 < (m:ℝ)) (b : 0 < size (Act m)), 0 < g → g ≤ 1/2 →
    g * size (Act m)^3 ≤ 1 →
    ∃ d, stable_design (panel m) (twoRoots (tuned m _ a b)) d g (24/g)

theorem design : design_stmt := by
  intro m hm ne g a b u v hg
  have hp : 0 < m := by omega
  let t := (1/size (Act m))^2
  let z := fun p => probe_plan p t hp
  refine ⟨fun p => explore p (z p) g u v,?_⟩
  intro p
  have visible := (panel_weak m hm).1
  refine ⟨fun i => (exploration_floor _ _ p (z p) g u v i visible).2.2.2,
    exploration_cost _ _ _ _ _ _,?_⟩
  have one : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hp
  refine observation_bill _ _ _ _ a b u v _ _ visible one hg ?_ ?_
  · exact_mod_cast active_size m p t
  · intro i hi
    exact probe_hit m hp p t i (mem_filter.mp hi).2

def horizon_choice_stmt : Prop :=
  ∀ s k T : ℝ, 0 < s → 2 ≤ k → s*k^9 ≤ T →
    ∃ g : ℝ, 0 < g ∧ g ≤ 1/2 ∧ g*k^3 ≤ 1 ∧ g^3*T = s

theorem horizon_choice : horizon_choice_stmt := by
  intro s k T hs hk ht
  have hp : 0 < k := by linarith
  have hT := lt_of_lt_of_le (show 0 < s*k^9 by positivity) ht
  let g := (s/T)^((↑(3:ℕ) : ℝ)⁻¹)
  have ge : 0 < g := Real.rpow_pos_of_pos (by positivity) _
  have eq : g^3*T = s := by
    unfold g
    rw [Real.rpow_inv_natCast_pow (by positivity) (by decide : (3:ℕ) ≠ 0),div_mul_cancel₀ _ hT.ne']
  have a : g*k^3 ≤ 1 := by
    have h : (g*k^3)^3 ≤ 1 := by
      apply le_of_mul_le_mul_right _ hT
      calc
        _ = (g^3*T)*k^9 := by ring
        _ ≤ _ := by rw [eq,one_mul]; exact ht
    by_contra! j
    nlinarith only [h, mul_pos (sub_pos.mpr j)
      (show 0 < (g*k^3)^2+g*k^3+1 by positivity)]
  have bound := pow_le_pow_left₀ (by norm_num) hk 3
  refine ⟨g,ge,?_,a,eq⟩
  nlinarith only [a,mul_le_mul_of_nonneg_left bound ge.le]

def tuned_cost_stmt : Prop :=
  ∀ g s T R : ℝ, 0 < g → 1 ≤ s → g^3*T = s →
    g^2*R ≤ (s+1) + T*(g^2*g+4*(g^2)^2*(24/g)) → R ≤ 99*g*T

theorem tuned_cost : tuned_cost_stmt := by
  intro g s T R h hs e r
  rw [show g^2*g+4*(g^2)^2*(24/g) = 97*g^3 by field_simp; ring] at r
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
  linarith only [r,hs,e]

def Performance {V : Type} [Fintype V] (G : V → V → Prop) (T : ℕ) (cost : ℝ) : Prop :=
  ∃ (π : Strategy V) (R : ℝ), 0 ≤ R ∧ R^3 ≤ cost*(T:ℝ)^2 ∧
    ∀ (xs : List (V → ℝ)), xs.length = T → (∀ x ∈ xs, Legal x) →
      ∀ i, regret G π i xs 0 ≤ R

def finite_family_stmt : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∀ T : ℕ, s*(Fintype.card (Act s))^9 ≤ T →
    Performance (panel s) T (99^3*(s:ℝ))

theorem finite_family : finite_family_stmt := by
  intro s hs T ht
  have hp : 0 < s := by omega
  letI : NeZero s := ⟨hp.ne'⟩
  let k := size (Act s)
  have a : 0 < (s:ℝ) := by exact_mod_cast hp
  have sa : 1 ≤ (s:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hp
  have hK : 2 ≤ k := by
    change (2:ℝ) ≤ (Fintype.card (Act s):ℝ)
    rw [panel_size]
    have u : (2:ℕ) ≤ s^3+(s^3)^s := by
      exact le_trans (show 2 ≤ s^3 by
        exact (show (2:ℕ) ≤ 2^3 by decide).trans (Nat.pow_le_pow_left hs 3)) (Nat.le_add_right _ _)
    exact_mod_cast u
  have b : 0 < k := by linarith
  have high : (s:ℝ)*k^9 ≤ T := by unfold k size; exact_mod_cast ht
  obtain ⟨g,hg,le,hgk,e⟩ := horizon_choice _ _ _ a hK high
  obtain ⟨d,hd⟩ := design s hs g a b hg le hgk
  let r := twoRoots (tuned s k a b)
  refine ⟨learner r (panel s) d (g^2),99*g*T,by positivity,?_,?_⟩
  · exact le_of_eq (by
      calc
        (99*g*(T:ℝ))^3 = 99^3 * (g^3*(T:ℝ)) * T^2 := by ring
        _ = _ := by rw [e])
  intro xs len legal i
  have q := strategy_bound (Act s) r (panel s) d (g^2) g (24/g) (s+1) (sq_nonneg _) hd
    (diameter_bound _ _ _ a b) i xs legal
  rw [len] at q
  exact tuned_cost g s T _ hg sa e q

/-- Even with integer cover equal to fractional cover, the ratio of
the cubed worst-case regret to the cover times T squared has no
positive universal lower bound. All quantifiers here have witnesses. -/
def no_primal_lower_stmt : Prop :=
  ∀ c : ℝ, 0 < c → ∃ s : ℕ, 2 ≤ s ∧ Weak (panel s) ∧
    Costs (Act s) (panel s) ((s:ℝ)^2) ∧
    (∀ S : Finset (Act s), Packing (panel s) (mark S) → S.card ≤ 1) ∧
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∃ x : ℝ, x < c*(s:ℝ)^2 ∧ Performance (panel s) T x

theorem no_primal_lower : no_primal_lower_stmt := by
  intro c pos
  obtain ⟨s,h⟩ := exists_nat_gt (max 2 (99^3/c))
  have a : (2:ℝ) < s := (le_max_left _ _).trans_lt h
  have b : 99^3/c < s := (le_max_right _ _).trans_lt h
  have hs : 2 ≤ s := by exact_mod_cast a.le
  refine ⟨s,hs,panel_weak s hs,panel_costs s (by omega),pack_one s hs,
    s*Fintype.card (Act s)^9,?_⟩
  intro T hT
  refine ⟨_,?_,finite_family s hs T hT⟩
  have sp : 0 < (s:ℝ) := by linarith
  nlinarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ pos).mp b) sp]

/-! A second learner for arbitrary directed graphs. The logarithmic
regularizer is shifted by 1/K to allow boundary minimizers. We prove
its finite differences directly, without a differentiability assumption. -/

def divergence (x y : ℝ) := x * (Real.log x - Real.log y) - x + y

def hellinger_floor_stmt : Prop :=
  ∀ x y, 0 < x → 0 < y →
    (Real.sqrt x - Real.sqrt y)^2 ≤ divergence x y

theorem hellinger_floor : hellinger_floor_stmt := by
  intro x y hx hy
  have a := Real.sqrt_pos.2 hx
  have b := Real.sqrt_pos.2 hy
  have e := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt y / Real.sqrt x by positivity)
  rw [Real.log_div b.ne' a.ne',Real.log_sqrt hy.le,Real.log_sqrt hx.le] at e
  have h := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*x by positivity)
  have eq : 2*x*(Real.sqrt y/Real.sqrt x-1) = 2*Real.sqrt x*Real.sqrt y-2*x := by
    rw [mul_sub,mul_one]
    congr 1
    calc
      _ = 2*(Real.sqrt x)^2*(Real.sqrt y/Real.sqrt x) := by rw [Real.sq_sqrt hx.le]
      _ = _ := by field_simp
  rw [eq] at h
  unfold divergence
  linarith only [h,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]

lemma divergence_nn {x y : ℝ} (a : 0 < x) (b : 0 < y) : 0 ≤ divergence x y :=
  (sq_nonneg _).trans (hellinger_floor x y a b)

def divergence_floor_stmt : Prop :=
  ∀ x y M, 0 < x → 0 < y → x ≤ M → y ≤ M →
    (x-y)^2 ≤ 4*M*divergence x y

theorem divergence_floor : divergence_floor_stmt := by
  intro x y M hx hy a b
  have c := hx.trans_le a
  have g : (Real.sqrt x + Real.sqrt y)^2 ≤ 4*M := by
    linarith only [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le,a,b,
      sq_nonneg (Real.sqrt x-Real.sqrt y)]
  calc
    _ = ((Real.sqrt x + Real.sqrt y)*(Real.sqrt x - Real.sqrt y))^2 := by
      rw [← sq_sub_sq,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul g (hellinger_floor x y hx hy) (sq_nonneg _) (by positivity)

def curve (b x : ℝ) := x*Real.log x - (x+b)*Real.log (x+b)
def tangent (b x y : ℝ) :=
  curve b x - curve b y - (x-y)*(Real.log y-Real.log (y+b))

def split_tangent_stmt : Prop :=
  ∀ b x y, 0 < b → 0 < x → 0 < y →
    let r := (x+b)/(y+b)
    tangent b x y = divergence x (r*y) + divergence b (r*b)

theorem split_tangent : split_tangent_stmt := by
  intro b x y hb hx hy
  let r := (x+b)/(y+b)
  have hr : 0 < r := by unfold r; positivity
  have e : r*(y+b) = x+b := div_mul_cancel₀ _ (by positivity)
  have l : Real.log r = Real.log (x+b)-Real.log (y+b) :=
    Real.log_div (by positivity) (by positivity)
  change tangent b x y = divergence x (r*y) + divergence b (r*b)
  unfold tangent curve divergence
  rw [Real.log_mul hr.ne' hy.ne',Real.log_mul hr.ne' hb.ne',l]
  linear_combination -e

lemma tangent_nn {b x y : ℝ} (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ tangent b x y := by
  rw [split_tangent b x y hb hx hy]
  exact add_nonneg (divergence_nn hx (by positivity)) (divergence_nn hb (by positivity))

def tangent_floor_stmt : Prop :=
  ∀ b x y, 0 < b → 0 < y → y ≤ x →
    b*(x-y)^2 ≤ 4*x*(x+b)*tangent b x y

theorem tangent_floor : tangent_floor_stmt := by
  intro b x y hb hy le
  have hx := hy.trans_le le
  let r := (x+b)/(y+b)
  have r1 : 1 ≤ r := (one_le_div (by positivity)).2 (by linarith)
  have hr := zero_lt_one.trans_le r1
  have re : r*(y+b) = x+b := div_mul_cancel₀ _ (by positivity)
  have lo : b ≤ r*b := by linarith only [mul_le_mul_of_nonneg_right r1 hb.le]
  have hi : r*y ≤ x := by linarith only [re,lo]
  have e : (x-r*y)*(y+b) = b*(x-y) := by linear_combination -y*re
  have f : (b-r*b)*(y+b) = -(b*(x-y)) := by linear_combination -b*re
  have d := divergence_floor x (r*y) x hx (by positivity) le_rfl hi
  have t := divergence_floor b (r*b) (r*b) hb (by positivity) lo le_rfl
  have uy : 0 < y+b := by positivity
  have first : (b*(x-y))^2 ≤ 4*x*(x+b)^2 * divergence x (r*y) := by
    calc
      _ = (x-r*y)^2*(y+b)^2 := by rw [← mul_pow,e]
      _ ≤ 4*x*divergence x (r*y)*(x+b)^2 :=
        mul_le_mul d (pow_le_pow_left₀ uy.le (by linarith only [le]) 2)
          (sq_nonneg _) ((sq_nonneg _).trans d)
      _ = _ := by ring
  have second : (b*(x-y))^2 ≤ 4*b*(x+b)^2 * divergence b (r*b) := by
    calc
      _ = (b-r*b)^2*(y+b)^2 := by rw [← mul_pow,f,neg_sq]
      _ ≤ 4*(r*b)*divergence b (r*b)*(y+b)^2 :=
        mul_le_mul_of_nonneg_right t (sq_nonneg _)
      _ = 4*b*(r*(y+b))*(y+b)*divergence b (r*b) := by ring
      _ ≤ 4*b*(x+b)*(x+b)*divergence b (r*b) := by
        rw [re]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [le]) (by positivity))
          (divergence_nn hb (by positivity))
      _ = _ := by ring
  rw [split_tangent b x y hb hx hy]
  change _ ≤ 4*x*(x+b)*(divergence x (r*y)+divergence b (r*b))
  apply le_of_mul_le_mul_left _ (show 0 < b*(x+b) by positivity)
  linear_combination b*first + x*second

def logGap (b x y : ℝ) := curve b x + curve b y - 2*curve b ((x+y)/2)

lemma gap_tangents (b x y : ℝ) :
    logGap b x y = tangent b x ((x+y)/2) + tangent b y ((x+y)/2) := by
  unfold logGap tangent
  ring

lemma log_gap_nn {b x y : ℝ} (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ logGap b x y := by
  rw [gap_tangents]
  exact add_nonneg (tangent_nn hb hx (by positivity)) (tangent_nn hb hy (by positivity))

def log_floor_stmt : Prop :=
  ∀ b x y, 0 < b → 0 < y → y ≤ x →
    b*(x-y)^2 ≤ 16*x*(x+b)*logGap b x y

theorem log_floor : log_floor_stmt := by
  intro b x y hb hy le
  have hx := hy.trans_le le
  have m : 0 < (x+y)/2 := by positivity
  have h := tangent_floor b x ((x+y)/2) hb m (by linarith)
  have z := tangent_nn hb hy m
  rw [gap_tangents]
  linear_combination 4*h + 16*x*(x+b)*z

def curve_range_stmt : Prop :=
  ∀ b c p, 0 < b → 0 < c → 0 ≤ p →
    0 ≤ curve b c - curve b (p+c) ∧
      curve b c - curve b (p+c) ≤ p * Real.log (1+b/c)

theorem curve_range : curve_range_stmt := by
  intro b c p hb hc hp
  have u : 0 < p+c := by positivity
  have r := tangent_nn hb hc u
  have l := tangent_nn hb u hc
  have t := mul_le_mul_of_nonneg_left
    (Real.log_le_log u (le_add_of_nonneg_right hb.le)) hp
  have e : Real.log (1+b/c) = Real.log (c+b)-Real.log c := by
    rw [← Real.log_div (by positivity) hc.ne']
    congr 1
    field_simp
  rw [e]
  unfold tangent at l r
  constructor <;> linarith only [l,r,t]

structure Hybrid where
  b : ℝ
  c : ℝ
  t : ℝ
  w : ℝ
  hb : 0 < b
  hc : 0 < c
  ht : 0 < t
  hw : 0 < w

def hybridPot (r : Hybrid) (p : ℝ) :=
  curve r.b (p+r.c) / r.b - r.w * Real.sqrt (p+r.t)

def hybridWeight (r : Hybrid) (p : ℝ) :=
  min ((p+r.c)*(p+r.c+r.b)) (Real.sqrt (p+r.t)^3/r.w)

def hybridGap (r : Hybrid) (p q : ℝ) :=
  hybridPot r p + hybridPot r q - 2*hybridPot r ((p+q)/2)

lemma hybrid_pos (r : Hybrid) {p : ℝ} (hp : 0 ≤ p) : 0 < hybridWeight r p := by
  have a := r.hb
  have b := r.hc
  have c := r.ht
  have d := r.hw
  exact lt_min (by positivity) (by positivity)

def hybrid_parts_stmt : Prop :=
  ∀ (r : Hybrid) p q, 0 ≤ p → 0 ≤ q →
    logGap r.b (p+r.c) (q+r.c)/r.b ≤ hybridGap r p q ∧
    r.w*rootGap (p+r.t) (q+r.t) ≤ hybridGap r p q ∧
    0 ≤ hybridGap r p q

theorem hybrid_parts : hybrid_parts_stmt := by
  intro r p q hp hq
  have u := div_nonneg (log_gap_nn r.hb (add_pos_of_nonneg_of_pos hp r.hc)
    (add_pos_of_nonneg_of_pos hq r.hc)) r.hb.le
  have v := mul_nonneg r.hw.le (gap_nn (add_pos_of_nonneg_of_pos hp r.ht)
    (add_pos_of_nonneg_of_pos hq r.ht))
  have e : hybridGap r p q =
      logGap r.b (p+r.c) (q+r.c)/r.b + r.w*rootGap (p+r.t) (q+r.t) := by
    unfold hybridGap hybridPot logGap rootGap
    rw [show (p+r.c+(q+r.c))/2 = (p+q)/2+r.c by ring,
        show (p+r.t+(q+r.t))/2 = (p+q)/2+r.t by ring]
    ring
  rw [e]
  exact ⟨le_add_of_nonneg_right v,le_add_of_nonneg_left u,add_nonneg u v⟩

def hybrid_floor_stmt : Prop :=
  ∀ (r : Hybrid) p q, 0 ≤ q → q ≤ p →
    (p-q)^2 ≤ 16*hybridWeight r p*hybridGap r p q

theorem hybrid_floor : hybrid_floor_stmt := by
  intro r p q hq le
  have hp := hq.trans le
  have h := hybrid_parts r p q hp hq
  have hb := r.hb
  have hc := r.hc
  have hw := r.hw
  unfold hybridWeight
  rcases le_total ((p+r.c)*(p+r.c+r.b)) (Real.sqrt (p+r.t)^3/r.w) with u|v
  · rw [min_eq_left u]
    have e := log_floor r.b (p+r.c) (q+r.c) hb (by positivity) (by linarith)
    rw [add_sub_add_right_eq_sub] at e
    apply le_of_mul_le_mul_left _ hb
    have j := (div_le_iff₀ hb).mp h.1
    linear_combination e + 16*(p+r.c)*(p+r.c+r.b)*j
  rw [min_eq_right v]
  have e := root_gap_bound _ _ (add_pos_of_nonneg_of_pos hq r.ht)
    (show q+r.t ≤ p+r.t by linarith)
  rw [add_sub_add_right_eq_sub] at e
  apply e.trans
  calc
    _ = 16*(Real.sqrt (p+r.t)^3/r.w) * (r.w * rootGap (p+r.t) (q+r.t)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h.2.1 (by positivity)

def hybrid_cost_stmt : Prop :=
  ∀ (r : Hybrid) p q z, 0 ≤ p → 0 ≤ q → 0 ≤ z →
    z*(p-q) ≤ hybridGap r p q + 4 * hybridWeight r p * z^2

theorem hybrid_cost : hybrid_cost_stmt := by
  intro r p q z hp hq hz
  have w := hybrid_pos r hp
  rcases le_total q p with h|h
  · apply le_of_mul_le_mul_left _ (show 0 < 16*hybridWeight r p by positivity)
    linear_combination hybrid_floor r p q hq h + sq_nonneg (p-q-8*hybridWeight r p*z)
  exact (mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr h)).trans
    (add_nonneg (hybrid_parts r p q hp hq).2.2 (by positivity))

def hybridReg (r : Hybrid) : Regularizer where
  pot := hybridPot r
  weight := hybridWeight r
  cont := by unfold hybridPot curve; fun_prop
  pos _ := hybrid_pos r
  cost := hybrid_cost r

def logBudget (k m : ℝ) := m * (1 + Real.log (k/m))

def budget_controls_stmt : Prop :=
  ∀ k m : ℝ, 0 < m → m ≤ k →
    m ≤ logBudget k m ∧ Real.log (1+(1/m)/(1/k))/(1/m) ≤ logBudget k m

theorem budget_controls : budget_controls_stmt := by
  intro k m hm mk
  have hk := hm.trans_le mk
  have ratio := (one_le_div hm).mpr mk
  have pos := zero_lt_one.trans_le ratio
  have small : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h := Real.log_le_log (show 0 < 1+k/m by positivity)
    (show 1+k/m ≤ 2*(k/m) by linarith)
  rw [Real.log_mul (by norm_num) pos.ne'] at h
  unfold logBudget
  refine ⟨?_,?_⟩
  · linarith only [mul_nonneg hm.le (Real.log_nonneg ratio)]
  rw [show (1/m)/(1/k) = k/m by field_simp,
    show Real.log (1+k/m)/(1/m) = m*Real.log (1+k/m) by field_simp]
  exact mul_le_mul_of_nonneg_left (by linarith only [small,h]) hm.le

def baseReg (k m g w : ℝ) (hk : 0 < k) (hm : 0 < m) (hg : 0 < g) (hw : 0 < w) :
    Hybrid where
  b := 1/m
  c := 1/k
  t := g/k
  w := w
  hb := by positivity
  hc := by positivity
  ht := by positivity
  hw := hw

def universal_roots_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (p : Law A) g, g ≤ 1 →
    ∑ i, Real.sqrt (p.p i+g/size A) ≤ 2*Real.sqrt (size A)

theorem universal_roots : universal_roots_stmt := by
  intro A inst ne p g hg
  have hk := zero_lt_one.trans_le (size_bound A)
  have b : ((univ : Finset A).card:ℝ) ≤ Real.sqrt (size A)^2 := by
    rw [card_univ,Real.sq_sqrt hk.le]
    exact le_rfl
  refine le_trans ?_ (root_budget A p univ _ (Real.sqrt_pos.2 hk) b)
  apply sum_le_sum
  intro i _
  apply Real.sqrt_le_sqrt
  rw [div_pow,one_pow,Real.sq_sqrt hk.le]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hg hk.le)

def hybrid_range_stmt : Prop :=
  ∀ (r : Hybrid) p q, 0 ≤ p → 0 ≤ q →
    hybridPot r p - hybridPot r q ≤
      q*(Real.log (1+r.b/r.c)/r.b) + r.w*Real.sqrt (q+r.t)

theorem hybrid_range : hybrid_range_stmt := by
  intro r p q hp hq
  have u := (curve_range r.b r.c p r.hb r.hc hp).1
  have v := (curve_range r.b r.c q r.hb r.hc hq).2
  have l := div_le_div_of_nonneg_right
    (show curve r.b (p+r.c)-curve r.b (q+r.c) ≤ q*Real.log (1+r.b/r.c) by
      linarith only [u,v]) r.hb.le
  rw [sub_div,mul_div_assoc] at l
  unfold hybridPot
  linarith only [l,mul_nonneg r.hw.le (Real.sqrt_nonneg (p+r.t))]

def universal_diameter_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] m g w
    (hk : 0 < size A) (hm : 0 < m) (hg : 0 < g) (hw : 0 < w),
    m ≤ size A → g ≤ 1 →
    diameter (hybridReg (baseReg (size A) m g w hk hm hg hw)) A
      (logBudget (size A) m+2*w*Real.sqrt (size A))

theorem universal_diameter : universal_diameter_stmt := by
  intro A inst ne m g w hk hm hg hw mk ge p q
  let r := baseReg (size A) m g w hk hm hg hw
  let f := Real.log (1+r.b/r.c)/r.b
  change (∑ i, hybridPot r (p.p i)) ≤ (∑ i, hybridPot r (q.p i)) + _
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  calc
    _ ≤ ∑ i, (q.p i*f+w*Real.sqrt (q.p i+g/size A)) :=
      sum_le_sum (fun i _ => hybrid_range r _ _ (p.pos i) (q.pos i))
    _ = f+w*(∑ i, Real.sqrt (q.p i+g/size A)) := by
      rw [sum_add_distrib,← sum_mul,q.mass,one_mul,← mul_sum]
    _ ≤ _ := by
      have x : f ≤ logBudget (size A) m := (budget_controls _ _ hm mk).2
      linarith only [x,mul_le_mul_of_nonneg_left (universal_roots A q g ge) hw.le]

section JointObservations
variable {V : Type} [Fintype V]

def normalized (G : V → V → Prop) (y : V → ℝ) (m : ℝ)
    (c : Cover G y) (e : ∑ j, y j = m) (hm : 0 < m) : Law V where
  p i := y i / m
  pos i := div_nonneg (c.1 i) hm.le
  mass := by rw [← sum_div,e,div_self hm.ne']

def norm_observes_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) y m
    (c : Cover G y) (e : ∑ j, y j = m) (hm : 0 < m) i, ¬ G i i →
    1/m ≤ obs G (normalized G y m c e hm) i

theorem norm_observes : norm_observes_stmt := by
  intro A inst G y m c e hm i hi
  change 1/m ≤ ∑ j, y j / m * flag (G j i)
  calc
    _ ≤ price G y i / m := div_le_div_of_nonneg_right (c.2 i hi) hm.le
    _ = _ := by
      unfold price
      rw [sum_div]
      exact sum_congr rfl fun j _ => by ring

def sendTo (G : V → V → Prop) (h : Visible G) (i : V) : V :=
  Classical.choose (h i)

def observer_mass_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) (h : Visible G)
    (p : Law A) (i : A),
    p.p i ≤ obs G (imageLaw p (sendTo G h)) i

theorem observer_mass : observer_mass_stmt := by
  intro A inst G h p i
  rw [obs,push_image]
  have hit : G (sendTo G h i) i := Classical.choose_spec (h i)
  have b := single_le_sum (s := univ) (f := fun j => p.p j * flag (G (sendTo G h j) i))
    (fun j _ => mul_nonneg (p.pos j) (flag_range _).1) (mem_univ i)
  simpa only [flag,if_pos hit,mul_one,E] using b

def routeCover (G : V → V → Prop) (h : Visible G) (d p : Law V) :=
  mix d (imageLaw p (sendTo G h)) (1/2) (by norm_num) (by norm_num)

def route_mass_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) (h : Visible G)
    (d p : Law A) (i : A),
    (obs G d i+p.p i)/2 ≤ obs G (routeCover G h d p) i

theorem route_mass : route_mass_stmt := by
  intro A inst G h d p i
  have e := observer_mass A G h p i
  unfold obs at e ⊢
  rw [routeCover,E_mix]
  linarith only [e]

variable [Nonempty V]

def joint (G : V → V → Prop) (h : Visible G) (d : Law V)
    (g : ℝ) (u : 0 < g) (v : g ≤ 1/2) (p : Law V) :=
  explore p (routeCover G h d p) g u v

def joint_floor_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (G : A → A → Prop) (h : Visible G)
    (d p : Law A) (g : ℝ) (u : 0 < g) (v : g ≤ 1/2) (i : A),
    let q := obs G (joint G h d g u v p) i
    0 < q ∧ g*(p.p i+obs G d i)/4 ≤ q ∧
      (G i i → (p.p i+g/size A)/4 ≤ q)

theorem joint_floor : joint_floor_stmt := by
  intro A inst ne G h d p g u v i q
  have r := exploration_floor A G p (routeCover G h d p) g u v i h
  change g/(2*size A) ≤ q ∧ g/2*obs G (routeCover G h d p) i ≤ q ∧
      obs G p i/2 ≤ q ∧ 0 < q at r
  refine ⟨r.2.2.2,?_,?_⟩
  · linarith only [r.2.1,mul_le_mul_of_nonneg_left (route_mass A G h d p i) u.le]
  intro t
  have e := observed G p t
  have k : g/(2*size A) = (g/size A)/2 := by ring
  linarith only [e,k,r.1,r.2.2.1]

end JointObservations

def free_observer_stmt : Prop :=
  ∀ (r : Hybrid) x q g, 0 ≤ x → 0 < q → 0 < g → r.c ≤ r.b →
    g*(x+r.b)/4 ≤ q →
    hybridWeight r x/q ≤ 8*(x+r.c)/g

theorem free_observer : free_observer_stmt := by
  intro r x q g hx hq hg h floor
  have hb := r.hb
  have hc := r.hc
  apply (div_le_iff₀ hq).mpr
  calc
    _ ≤ (x+r.c)*(x+r.c+r.b) := min_le_left _ _
    _ ≤ (x+r.c)*(2*(x+r.b)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h,hx]) (by positivity)
    _ = 8*(x+r.c)*(x+r.b)/4 := by ring
    _ = 8*(x+r.c)/g*(g*(x+r.b)/4) := by
      rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ hg.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left floor (by positivity)

def loop_observer_stmt : Prop :=
  ∀ (r : Hybrid) x q, 0 ≤ x → 0 < q → (x+r.t)/4 ≤ q →
    hybridWeight r x/q ≤ 4*Real.sqrt (x+r.t)/r.w

theorem loop_observer : loop_observer_stmt := by
  intro r x q hx hq floor
  have ht := r.ht
  have hw := r.hw
  let f := Real.sqrt (x+r.t)
  have e : f^2 = x+r.t := Real.sq_sqrt (by positivity)
  have z : 0 ≤ f := Real.sqrt_nonneg _
  apply (div_le_iff₀ hq).mpr
  calc
    _ ≤ f^3/r.w := min_le_right _ _
    _ = 4*f/r.w*((x+r.t)/4) := by rw [← e]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left floor (by positivity)

def joint_weight_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (G : A → A → Prop) (h : Visible G)
    (d p : Law A) (g : ℝ) (u : 0 < g) (v : g ≤ 1/2)
    (r : Hybrid) (i : A), r.c ≤ r.b → r.t = g/size A →
    (¬G i i → r.b ≤ obs G d i) →
    hybridWeight r (p.p i)/obs G (joint G h d g u v p) i ≤
      8*(p.p i+r.c)/g + 4*Real.sqrt (p.p i+r.t)/r.w

theorem joint_weight : joint_weight_stmt := by
  intro A inst ne G h d p g u v r i hc et hi
  have z := joint_floor A G h d p g u v i
  have a := p.pos i
  have c := r.hc
  have w := r.hw
  by_cases loop : G i i
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine loop_observer r (p.p i) _ a z.1 ?_
    rw [et]
    exact z.2.2 loop
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  refine free_observer r (p.p i) _ g a z.1 u hc ?_
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hi loop)) u.le) (by norm_num)) z.2.1

def joint_bill_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (G : A → A → Prop) (h : Visible G)
    (d p : Law A) m g w (hk : 0 < size A) (hm : 0 < m)
    (u : 0 < g) (v : g ≤ 1/2) (hw : 0 < w),
    m ≤ size A → (∀ i, ¬G i i → 1/m ≤ obs G d i) →
    bill (hybridReg (baseReg (size A) m g w hk hm u hw)) G p (joint G h d g u v p) ≤
      16/g + 8*Real.sqrt (size A)/w

theorem joint_bill : joint_bill_stmt := by
  intro A inst ne G h d p m g w hk hm u v hw mk cov
  let k := size A
  let r := baseReg (size A) m g w hk hm u hw
  have hc : r.c ≤ r.b := div_le_div_of_nonneg_left zero_le_one hm mk
  have mass : ∑ i, (p.p i+1/k) = 2 := by
    rw [sum_add_distrib,p.mass,sum_const,card_univ,nsmul_eq_mul]
    have kpos : 0 < k := hk
    change 1+k*(1/k) = 2
    rw [show k*(1/k) = 1 by field_simp]
    norm_num
  calc
    _ ≤ ∑ i, (8*(p.p i+1/k)/g + 4*Real.sqrt (p.p i+g/k)/w) :=
      sum_le_sum (fun i _ => joint_weight A G h d p g u v r i hc rfl (cov i))
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_div,← sum_div,← mul_sum,← mul_sum,mass]
      have b : ∑ i, Real.sqrt (p.p i+g/k) ≤ 2*Real.sqrt k :=
        universal_roots A p g (by linarith)
      apply add_le_add
      · norm_num
      exact div_le_div_of_nonneg_right
        (by change 4*(∑ i, Real.sqrt (p.p i+g/k)) ≤ 8*Real.sqrt k; linarith only [b]) hw.le

def universal_design_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (G : A → A → Prop)
    y m g w (hk : 0 < size A) (hm : 0 < m) (u : 0 < g) (hw : 0 < w),
    Visible G → Cover G y → ∑ j, y j = m → m ≤ size A → g ≤ 1/2 →
    ∃ d, stable_design G (hybridReg (baseReg (size A) m g w hk hm u hw)) d g
      (16/g + 8*Real.sqrt (size A)/w)

theorem universal_design : universal_design_stmt := by
  intro A inst ne G y m g w hk hm u hw h c e mk v
  let d := normalized G y m c e hm
  refine ⟨joint G h d g u v,?_⟩
  intro p
  refine ⟨fun i => (joint_floor A G h d p g u v i).1,?_,?_⟩
  · exact exploration_cost A p (routeCover G h d p) g u v
  exact joint_bill A G h d p m g w hk hm u v hw mk
    (norm_observes A G y m c e hm)

def regret_ceiling_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) (π : Strategy A) (i : A)
    (xs : List (A → ℝ)) L, (∀ x ∈ xs, Legal x) → regret G π i xs L ≤ xs.length

theorem regret_ceiling : regret_ceiling_stmt := by
  intro A inst G π i xs
  induction xs with
  | nil => intro L _; simp [regret]
  | cons x xs ih =>
    intro L legal
    have hx := legal x (by simp)
    have ht : ∀ y ∈ xs, Legal y := fun y hy => legal y (List.mem_cons_of_mem _ hy)
    rw [regret,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ E (π.play L) (fun _ => (xs.length:ℝ)+1) := by
        apply E_mono
        intro j
        linarith only [(hx j).2,(hx i).1,ih (π.update L j (mask G j x)) ht]
      _ = _ := E_const _ _

def optimize_bill_stmt : Prop :=
  ∀ g D T s t R : ℝ, 0 < g → 0 < t → g^3*T = D → t^2 = T →
    g^2*R ≤ D + 2*(g^2*t)*s + T*(g^2*g+4*(g^2)^2*(16/g+8*s/(g^2*t))) →
    R ≤ 66*g*T + 34*s*t

theorem optimize_bill : optimize_bill_stmt := by
  intro g D T s t R hg ht budget e upper
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hg)
  apply upper.trans
  rw [← budget,← e]
  exact le_of_eq (by field_simp; ring)

def large_horizon_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (G : A → A → Prop) y m,
    Visible G → Cover G y → ∑ i, y i = m → 0 < m → m ≤ size A →
    ∀ (T : ℕ) (g : ℝ), 0 < T → 0 < g → g ≤ 1/2 →
    g^3 * T = logBudget (size A) m →
    ∃ π : Strategy A, ∀ xs : List (A → ℝ), xs.length = T →
      (∀ x ∈ xs, Legal x) → ∀ i, regret G π i xs 0 ≤
        66*g*T+34*Real.sqrt (size A)*Real.sqrt T

theorem large_horizon : large_horizon_stmt := by
  intro A inst ne G y m h c e hm mk T g hT u v bud
  have hk := zero_lt_one.trans_le (size_bound A)
  let w := g^2*Real.sqrt T
  have rt : 0 < Real.sqrt (T:ℝ) := by positivity
  have hw : 0 < w := by unfold w; positivity
  let r := hybridReg (baseReg (size A) m g w hk hm u hw)
  obtain ⟨d,hd⟩ := universal_design A G y m g w hk hm u hw h c e mk v
  have dia := universal_diameter A m g w hk hm u hw mk (by linarith)
  refine ⟨learner r G d (g^2),?_⟩
  intro xs len legal i
  have bound := strategy_bound A r G d (g^2) g _ _ (sq_nonneg _) hd dia i xs legal
  rw [len] at bound
  exact optimize_bill g _ _ _ _ _ u rt bud (Real.sq_sqrt (by positivity)) bound

def cubeScale (D T : ℝ) := (D*T^2)^((↑(3:ℕ):ℝ)⁻¹)

def interpolate_stmt : Prop :=
  ∀ D T : ℝ, 0 < D → 0 ≤ T →
    T ≤ 2*cubeScale D T ∨
    (0 < T ∧ ∃ g, 0 < g ∧ g ≤ 1/2 ∧ g^3*T = D ∧ g*T = cubeScale D T)

theorem interpolate : interpolate_stmt := by
  intro D T d t
  have nn : 0 ≤ cubeScale D T := by unfold cubeScale; positivity
  by_cases small : T ≤ 2*cubeScale D T
  · exact Or.inl small
  have pos : 0 < T := by linarith
  have r : 0 < cubeScale D T := Real.rpow_pos_of_pos (by positivity) _
  refine Or.inr ⟨pos,cubeScale D T/T,by positivity,
    (div_le_iff₀ pos).2 (by linarith),?_,div_mul_cancel₀ _ pos.ne'⟩
  have c : cubeScale D T ^ 3 = D*T^2 :=
    Real.rpow_inv_natCast_pow (by positivity) (by decide : (3:ℕ) ≠ 0)
  rw [div_pow,c]
  field_simp

/-- Full information is unnecessary. Every visible graph and every
positive feasible fractional cover with mass at most K yield this
finite-horizon bound, simultaneously against every fixed comparator. -/
def universal_upper_stmt : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (G : A → A → Prop) y m,
    Visible G → Cover G y → ∑ i, y i = m → 0 < m → m ≤ size A →
    ∀ T : ℕ, ∃ π : Strategy A, ∀ xs : List (A → ℝ), xs.length = T →
      (∀ x ∈ xs, Legal x) → ∀ i, regret G π i xs 0 ≤
        min (T:ℝ) (66*cubeScale (logBudget (size A) m) T +
          34*Real.sqrt (size A)*Real.sqrt T)

theorem universal_upper : universal_upper_stmt := by
  intro A inst ne G y m h c e hm mk T
  have hp := hm.trans_le (budget_controls _ _ hm mk).1
  rcases interpolate _ T hp (by positivity) with a|⟨pos,g,u,v,b,s⟩
  · let π : Strategy A := ⟨fun _ => uniform A,fun L _ _ => L⟩
    refine ⟨π,?_⟩
    intro xs len legal i
    have ceiling := regret_ceiling A G π i xs 0 legal
    rw [len] at ceiling
    refine le_min ceiling (ceiling.trans ?_)
    have z : 0 ≤ 34*Real.sqrt (size A)*Real.sqrt (T:ℝ) := by positivity
    linarith only [z,a,Nat.cast_nonneg (α := ℝ) T]
  obtain ⟨π,bound⟩ := large_horizon A G y m h c e hm mk T g (by exact_mod_cast pos) u v b
  refine ⟨π,?_⟩
  intro xs len legal i
  have ceiling := regret_ceiling A G π i xs 0 legal
  rw [len] at ceiling
  refine le_min ceiling ?_
  rw [← s,← mul_assoc]
  exact bound xs len legal i

/-! Independent thinning of any feasible fractional packing. The law
below is fully enumerated. No concentration estimate is imported. -/

section Coins
variable {V : Type} [Fintype V]

structure Rates (V : Type) where
  p : V → ℝ
  pos : ∀ i, 0 ≤ p i
  cap : ∀ i, p i ≤ 1

def coin (x : ℝ) (b : Bool) : ℝ := if b then x else 1-x

def tosses (r : Rates V) : Law (V → Bool) where
  p b := ∏ i, coin (r.p i) (b i)
  pos b := by
    apply prod_nonneg
    intro i _
    unfold coin
    split
    · exact r.pos i
    exact sub_nonneg.mpr (r.cap i)
  mass := by
    rw [← Fintype.prod_sum (fun i (b : Bool) => coin (r.p i) b)]
    have h (i : V) : ∑ b : Bool, coin (r.p i) b = 1 := by simp [coin]
    simp_rw [h]
    exact prod_const_one

def prod_average_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (r : Rates A) (f : A → Bool → ℝ),
    E (tosses r) (fun b => ∏ i, f i (b i)) =
      ∏ i, (r.p i*f i true + (1-r.p i)*f i false)

theorem prod_average : prod_average_stmt := by
  intro A inst r f
  have atom (i : A) : r.p i*f i true + (1-r.p i)*f i false =
      ∑ b : Bool, coin (r.p i) b*f i b := by
    simp [coin]
  simp_rw [atom]
  rw [Fintype.prod_sum,E]
  exact sum_congr rfl fun b _ => by
    dsimp only [tosses]
    rw [prod_mul_distrib]

def bit (b : V → Bool) (i : V) : ℝ := flag (b i = true)
def selector (i j : V) (x : Bool) := if j = i then flag (x = true) else (1:ℝ)

lemma selector_product (b : V → Bool) (i : V) : (∏ j, selector i j (b j)) = bit b i := by
  simp [selector,bit]

def coin_mean_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (r : Rates A) (i : A),
    E (tosses r) (fun b => bit b i) = r.p i

theorem coin_mean : coin_mean_stmt := by
  intro A inst r i
  have h (j : A) : r.p j * selector i j true + (1-r.p j)*selector i j false =
      if j = i then r.p j else 1 := by
    by_cases a : j = i <;> simp [selector,a,flag]
  have t := prod_average A r (selector i)
  simp_rw [selector_product,h] at t
  simpa using t

def coin_pair_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (r : Rates A) (i j : A), i ≠ j →
    E (tosses r) (fun b => bit b i * bit b j) = r.p i*r.p j

theorem coin_pair : coin_pair_stmt := by
  intro A inst r i j ne
  let f := fun k x => selector i k x * selector j k x
  have e (b : A → Bool) : (∏ k, f k (b k)) = bit b i * bit b j := by
    unfold f
    rw [prod_mul_distrib,selector_product,selector_product]
  have h (k : A) : r.p k * f k true + (1-r.p k)*f k false =
      (if k = i then r.p k else 1)*(if k = j then r.p k else 1) := by
    by_cases a : k = i
    · subst k
      simp [f,selector,flag,ne]
    by_cases b : k = j
    · subst k
      simp [f,selector,flag,ne.symm]
    simp [f,selector,a,b]
  have t := prod_average A r f
  simp_rw [e,h] at t
  rw [prod_mul_distrib] at t
  simpa using t

end Coins

section Thinning
variable {V : Type} [Fintype V]

def crowded (G : V → V → Prop) (b : V → Bool) (j : V) : ℕ :=
  (univ.filter fun i => b i = true ∧ G j i).card

def load_sum_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) b j,
    (crowded G b j : ℝ) = ∑ i, flag (G j i)*bit b i

theorem load_sum : load_sum_stmt := by
  intro A inst G b j
  have h : ∑ i, flag (G j i)*bit b i = ∑ i, flag (b i = true ∧ G j i) :=
    sum_congr rfl fun i _ => by
      by_cases e : G j i <;> simp [bit,flag,e]
  rw [h,flags_card]
  unfold crowded
  congr 2
  ext i
  simp

def load_factor_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) b j (B : ℝ),
    B ^ crowded G b j =
      ∏ i, if b i = true ∧ G j i then B else 1

theorem load_factor : load_factor_stmt := by
  intro A inst G b j B
  unfold crowded
  rw [← prod_filter,prod_const]

def load_moment_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) (r : Rates A) j (B : ℝ),
    E (tosses r) (fun b => B ^ crowded G b j) =
      ∏ i, (1+(B-1)*(r.p i*flag (G j i)))

theorem load_moment : load_moment_stmt := by
  intro A inst G r j B
  let f := fun (i : A) (x : Bool) => if x = true ∧ G j i then B else 1
  have e (b : A → Bool) : B ^ crowded G b j = ∏ i, f i (b i) :=
    load_factor _ G b j B
  simp_rw [e]
  rw [prod_average A r f]
  apply prod_congr rfl
  intro i _
  by_cases h : G j i
  · simp [f,h,flag]
    ring
  simp [f,h,flag]

def moment_bound_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) (r : Rates A) j (a : ℕ),
    2 ≤ a → (∑ i, r.p i * flag (G j i)) ≤ 1/4 →
      E (tosses r) (fun b => (2*(a:ℝ))^crowded G b j) ≤ 2^a

theorem moment_bound : moment_bound_stmt := by
  intro A inst G r j a ha row
  let B := 2*(a:ℝ)
  let f := fun i => (B-1)*(r.p i*flag (G j i))
  have ar : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  have e : 0 ≤ B-1 := by unfold B; linarith
  have lo : 1/2 ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [load_moment]
  calc
    _ ≤ ∏ i, Real.exp (f i) := by
      apply Finset.prod_le_prod
      · intro i _
        exact add_nonneg zero_le_one (mul_nonneg e (mul_nonneg (r.pos i) (flag_range _).1))
      intro i _
      change 1+f i ≤ Real.exp (f i)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (∑ i, f i) := (Real.exp_sum univ f).symm
    _ ≤ Real.exp ((a:ℝ)*Real.log 2) := by
      apply Real.exp_le_exp.mpr
      unfold f
      rw [← mul_sum]
      have k := mul_le_mul_of_nonneg_left row e
      unfold B at k ⊢
      linarith only [k,mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) a)]
    _ = _ := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]

end Thinning

def overload (a x : ℕ) : ℝ := if 4*a < x then x else 0

def tail_price_stmt : Prop :=
  ∀ a x : ℕ, 2 ≤ a → overload a x * (2*(a:ℝ))^(2*a) ≤ (2*(a:ℝ))^x

theorem tail_price : tail_price_stmt := by
  intro a x ha
  have ar : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  let B := 2*(a:ℝ)
  have big : 4 ≤ B := by unfold B; linarith
  have h : ∀ n : ℕ, 4*a ≤ n → (n:ℝ)*B^(2*a) ≤ B^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have b : 4*(a:ℝ) ≤ B^(2*a) := by
        calc
          _ ≤ B^2 := by unfold B; nlinarith
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
      push_cast
      rw [show 4*a = 2*a+2*a by omega,pow_add]
      exact mul_le_mul_of_nonneg_right b (by unfold B; positivity)
    | succ n hn ih =>
      have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have step : (n:ℝ)+1 ≤ n*B := by nlinarith
      rw [Nat.cast_succ,pow_succ]
      calc
        _ ≤ (n*B)*B^(2*a) := mul_le_mul_of_nonneg_right step (by unfold B; positivity)
        _ = n*B^(2*a)*B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)
  unfold overload
  split
  · exact h _ (by omega)
  rw [zero_mul]
  positivity

def overload_bound_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) (r : Rates A) j (a : ℕ),
    2 ≤ a → (∑ i, r.p i * flag (G j i)) ≤ 1/4 →
    E (tosses r) (fun b => overload a (crowded G b j)) * (16*(a:ℝ)^a) ≤ 1

theorem overload_bound : overload_bound_stmt := by
  intro A inst G r j a ha row
  let d := tosses r
  let u := fun b => overload a (crowded G b j)
  let B := 2*(a:ℝ)
  have ar : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  have big : 4 ≤ B := by unfold B; linarith
  have q : 16 ≤ B^a := by
    calc
      (16:ℝ) = 4^2 := by norm_num
      _ ≤ B^2 := pow_le_pow_left₀ (by norm_num) big 2
      _ ≤ _ := pow_le_pow_right₀ (by linarith) ha
  have h : B^(2*a)*E d u ≤ 2^a := by
    rw [← E_mul]
    refine le_trans (E_mono d ?_) (moment_bound A G r j a ha row)
    intro b
    rw [mul_comm]
    exact tail_price a _ ha
  have hu : 0 ≤ E d u := by
    rw [← E_const d 0]
    apply E_mono
    intro b
    unfold u overload
    split <;> positivity
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^a by positivity)
  calc
    _ = 16*B^a*E d u := by unfold B; rw [mul_pow]; ring
    _ ≤ B^a*B^a*E d u := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right q (by unfold B; positivity)) hu
    _ = B^(2*a)*E d u := by rw [← pow_add,two_mul]
    _ ≤ _ := by rw [one_mul]; exact h

section Alteration
variable {V : Type} [Fintype V]

def Independent (G : V → V → Prop) (S : Finset V) :=
  ∀ i ∈ S, ∀ j ∈ S, ¬ G i j

def survivors (G : V → V → Prop) (b : V → Bool) (a : ℕ) :=
  univ.filter fun i => b i = true ∧
    (∀ j, b j = true → ¬G i j) ∧ (∀ j, G j i → crowded G b j ≤ 4*a)

def survivors_safe_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) b a,
    Independent G (survivors G b a) ∧
    ∀ j, ∑ i ∈ survivors G b a, flag (G j i) ≤ 4*(a:ℝ)

theorem survivors_safe : survivors_safe_stmt := by
  intro A inst G b a
  let S := survivors G b a
  constructor
  · intro i hi j hj
    exact (mem_filter.mp hi).2.2.1 j (mem_filter.mp hj).2.1
  intro j
  by_cases over : 4*a < crowded G b j
  · have e : ∀ i ∈ S, flag (G j i) = 0 := by
      intro i hi
      have neg : ¬ G j i := fun edge => over.not_ge ((mem_filter.mp hi).2.2.2 j edge)
      simp [flag,neg]
    rw [sum_eq_zero e]
    positivity
  have cap : crowded G b j ≤ 4*a := le_of_not_gt over
  calc
    _ ≤ ∑ i, flag (G j i)*bit b i := by
      rw [show (∑ i ∈ S, flag (G j i)) = ∑ i, if i ∈ S then flag (G j i) else 0 by simp]
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ S
      · have yes := (mem_filter.mp hi).2.1
        simp [bit,flag,hi,yes]
      rw [if_neg hi]
      exact mul_nonneg (flag_range _).1 (flag_range _).1
    _ ≤ _ := by rw [← load_sum]; exact_mod_cast cap

def lostPair (G : V → V → Prop) (b : V → Bool) (i j : V) :=
  flag (G i j)*(bit b i*bit b j)

def lostRow (G : V → V → Prop) (b : V → Bool) (a : ℕ) (i j : V) :=
  if 4*a < crowded G b j then flag (G j i)*bit b i else 0

omit [Fintype V] in
lemma pair_nn (G : V → V → Prop) (b : V → Bool) (i j : V) :
    0 ≤ lostPair G b i j :=
  mul_nonneg (flag_range _).1 (mul_nonneg (flag_range _).1 (flag_range _).1)

lemma row_nn (G : V → V → Prop) (b : V → Bool) (a : ℕ) (i j : V) :
    0 ≤ lostRow G b a i j := by
  unfold lostRow
  split
  · exact mul_nonneg (flag_range _).1 (flag_range _).1
  exact le_rfl

def deletion_charge_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) b a i,
    bit b i ≤ mark (survivors G b a) i +
      (∑ j, lostPair G b i j) + (∑ j, lostRow G b a i j)

theorem deletion_charge : deletion_charge_stmt := by
  intro A inst G b a i
  have p : 0 ≤ ∑ j, lostPair G b i j := sum_nonneg fun j _ => pair_nn _ _ _ _
  have q : 0 ≤ ∑ j, lostRow G b a i j := sum_nonneg fun j _ => row_nn _ _ _ _ _
  have r : 0 ≤ mark (survivors G b a) i := (flag_range _).1
  by_cases bi : b i = true
  · have one : bit b i = 1 := by simp [bit,flag,bi]
    by_cases bad : ∃ j, b j = true ∧ G i j
    · obtain ⟨j,bj,ij⟩ := bad
      have u := single_le_sum (s := univ) (f := lostPair G b i)
        (fun k _ => pair_nn _ _ _ _) (mem_univ j)
      rw [show lostPair G b i j = 1 by simp [lostPair,flag,bit,bi,bj,ij]] at u
      linarith only [r,one,q,u]
    by_cases high : ∃ j, G j i ∧ 4*a < crowded G b j
    · obtain ⟨j,ji,over⟩ := high
      have u := single_le_sum (s := univ) (f := lostRow G b a i)
        (fun k _ => row_nn _ _ _ _ _) (mem_univ j)
      rw [show lostRow G b a i j = 1 by simp [lostRow,flag,bit,bi,ji,over]] at u
      linarith only [r,one,p,u]
    have ok : i ∈ survivors G b a := mem_filter.mpr ⟨mem_univ _,bi,
      fun j hj e => bad ⟨j,hj,e⟩,fun j e => le_of_not_gt fun u => high ⟨j,e,u⟩⟩
    have u : mark (survivors G b a) i = 1 := by simp [mark,flag,ok]
    linarith only [one,u,p,q]
  have z : bit b i = 0 := by simp [bit,flag,bi]
  linarith only [p,q,r,z]

end Alteration

def total_charge_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) b a,
    ∑ i, bit b i ≤ ((survivors G b a).card:ℝ) +
      (∑ i, ∑ j, lostPair G b i j) + (∑ j, overload a (crowded G b j))

theorem total_charge : total_charge_stmt := by
  intro A inst G b a
  have e (j : A) : (∑ i, lostRow G b a i j) = overload a (crowded G b j) := by
    by_cases high : 4*a < crowded G b j
    · simp only [lostRow,overload,if_pos high]
      exact (load_sum _ G b j).symm
    simp [lostRow,overload,high]
  have h := sum_le_sum (s := univ) (fun i _ => deletion_charge A G b a i)
  rw [sum_add_distrib,sum_add_distrib,mark_mass,
    sum_comm (f := fun i j => lostRow G b a i j)] at h
  simpa only [e] using h

lemma packing_entry {A : Type} [Fintype A] (G : A → A → Prop)
    {z : A → ℝ} (vis : Visible G) (pack : Packing G z) (i : A) : z i ≤ 1 := by
  obtain ⟨j,e⟩ := vis i
  have h := single_le_sum (s := univ) (f := fun k => z k*flag (G j k))
    (fun k _ => mul_nonneg (pack.1 k) (flag_range _).1) (mem_univ i)
  simpa only [flag,if_pos e,mul_one] using h.trans (pack.2.2 j)

def thin {A : Type} [Fintype A] (G : A → A → Prop) (z : A → ℝ)
    (vis : Visible G) (pack : Packing G z) : Rates A where
  p i := z i/4
  pos i := div_nonneg (pack.1 i) (by norm_num)
  cap i := by linarith only [packing_entry G vis pack i]

def thin_load_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) z (vis : Visible G)
    (pack : Packing G z) (j : A), ∑ i, (thin G z vis pack).p i * flag (G j i) ≤ 1/4

theorem thin_load : thin_load_stmt := by
  intro A inst G z vis pack j
  calc
    _ = (∑ i, z i*flag (G j i))/4 := by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      change z i/4*flag (G j i) = _
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (pack.2.2 j) (by norm_num)

def collision_mean_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) z (vis : Visible G)
    (pack : Packing G z) (i j : A),
    let r := thin G z vis pack
    E (tosses r) (fun b => lostPair G b i j) = r.p i*(r.p j*flag (G i j))

theorem collision_mean : collision_mean_stmt := by
  intro A inst G z vis pack i j r
  rw [show (fun b => lostPair G b i j) =
      fun b => flag (G i j)*(bit b i*bit b j) by rfl,E_mul]
  by_cases ne : i ≠ j
  · rw [coin_pair _ r i j ne]
    ring
  have ij : i = j := not_not.mp ne
  subst j
  by_cases loop : G i i
  · have zero : r.p i = 0 := by
      change z i/4 = 0
      rw [pack.2.1 i loop,zero_div]
    have same : (fun b => bit b i * bit b i) = (fun b => bit b i) := by
      funext b
      unfold bit flag
      split <;> norm_num
    rw [same,coin_mean,zero]
    ring
  simp [flag,loop]

def delete_pairs_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) z (vis : Visible G)
    (pack : Packing G z),
    E (tosses (thin G z vis pack)) (fun b => ∑ i, ∑ j, lostPair G b i j) ≤
      (∑ i, z i)/16

theorem delete_pairs : delete_pairs_stmt := by
  intro A inst G z vis pack
  let r := thin G z vis pack
  rw [E_sum (tosses r) (fun i b => ∑ j, lostPair G b i j),sum_div]
  apply sum_le_sum
  intro i _
  rw [E_sum (tosses r) (fun j b => lostPair G b i j)]
  calc
    _ = ∑ j, r.p i*(r.p j*flag (G i j)) :=
      sum_congr rfl fun j _ => collision_mean _ G z vis pack i j
    _ = r.p i*(∑ j, r.p j*flag (G i j)) := by rw [mul_sum]
    _ ≤ r.p i*(1/4) := mul_le_mul_of_nonneg_left (thin_load _ G z vis pack i) (r.pos i)
    _ = _ := by change z i/4*(1/4) = _; ring

def delete_overloads_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) z (vis : Visible G)
    (pack : Packing G z) (a : ℕ), 2 ≤ a → size A ≤ (∑ i, z i)*(a:ℝ)^a →
    E (tosses (thin G z vis pack)) (fun b => ∑ j, overload a (crowded G b j)) ≤
      (∑ i, z i)/16

theorem delete_overloads : delete_overloads_stmt := by
  intro A inst G z vis pack a ha ratio
  have ar : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  let r := thin G z vis pack
  rw [E_sum (tosses r) (fun j b => overload a (crowded G b j))]
  apply le_of_mul_le_mul_right _ (show 0 < 16*(a:ℝ)^a by positivity)
  rw [sum_mul]
  calc
    _ ≤ ∑ _ : A, (1:ℝ) := sum_le_sum (fun j _ =>
      overload_bound _ G r j a ha (thin_load _ G z vis pack j))
    _ = size A := by simp [size]
    _ ≤ _ := by linarith only [ratio]

def survive_mean_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) z (vis : Visible G)
    (pack : Packing G z) (a : ℕ), 2 ≤ a → size A ≤ (∑ i, z i)*(a:ℝ)^a →
    (∑ i, z i)/8 ≤ E (tosses (thin G z vis pack)) (fun b => ((survivors G b a).card:ℝ))

theorem survive_mean : survive_mean_stmt := by
  intro A inst G z vis pack a ha ratio
  let r := thin G z vis pack
  let d := tosses r
  have price := E_mono d (fun b => total_charge A G b a)
  rw [E_add,E_add,E_sum d (fun i b => bit b i)] at price
  have mass : ∑ i, E d (fun b => bit b i) = (∑ i, z i)/4 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => coin_mean _ r i
  rw [mass] at price
  have h : E d (fun b => ∑ i, ∑ j, lostPair G b i j) ≤ (∑ i, z i)/16 :=
    delete_pairs _ G z vis pack
  have t : E d (fun b => ∑ j, overload a (crowded G b j)) ≤ (∑ i, z i)/16 :=
    delete_overloads _ G z vis pack a ha ratio
  change _ ≤ E d _
  linarith only [h,t,price]

lemma extract_max {A : Type} [Fintype A] [Nonempty A] (d : Law A) (f : A → ℝ) :
    ∃ x, E d f ≤ f x := by
  obtain ⟨x,_,h⟩ := exists_max_image univ f univ_nonempty
  exact ⟨x,(E_mono d (y := fun _ => f x) (fun i => h i (mem_univ i))).trans (E_const _ _).le⟩

def thinning_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (G : A → A → Prop) z,
    Visible G → Packing G z → ∀ a : ℕ, 2 ≤ a → size A ≤ (∑ i, z i)*(a:ℝ)^a →
    ∃ S : Finset A, Independent G S ∧ (∑ i, z i)/8 ≤ S.card ∧
      (∀ j, ∑ i ∈ S, flag (G j i) ≤ 4*(a:ℝ)) ∧
      Packing G (fun i => mark S i/(4*(a:ℝ)))

theorem thinning : thinning_stmt := by
  intro A inst G z vis pack a ha ratio
  have h := survive_mean A G z vis pack a ha ratio
  obtain ⟨b,hb⟩ := extract_max (tosses (thin G z vis pack))
    (fun b => ((survivors G b a).card:ℝ))
  obtain ⟨free,cost⟩ := survivors_safe A G b a
  have ar : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  exact ⟨_,free,h.trans hb,cost,row_cap _ G _ _ (by positivity)
    (fun i h => free i h i h) cost⟩

/-! Lower bounds in the same oblivious experiment. A fresh outcome
is drawn independently in each round. A comparison will alter its
law on exactly one coordinate. -/

section Tests
variable {A Ω : Type} [Fintype A] [Fintype Ω]

lemma E_swap (d : Law A) (e : Law Ω) (f : A → Ω → ℝ) :
    E d (fun i => E e (f i)) = E e (fun j => E d (fun i => f i j)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma E_nn (d : Law A) {c : A → ℝ} (h : ∀ i, 0 ≤ c i) : 0 ≤ E d c := by
  rw [← E_const d 0]
  exact E_mono d h

omit [Fintype Ω] in
lemma E_elem (d : Law A) (S : Finset Ω) (c : Ω → A → ℝ) :
    E d (fun i => ∑ x ∈ S, c x i) = ∑ x ∈ S, E d (c x) := by
  simp only [E,mul_sum]
  exact sum_comm

def nextState (G : A → A → Prop) (π : Strategy A) (loss : Ω → A → ℝ)
    (L : A → ℝ) (j : A) (b : Ω) :=
  π.update L j (mask G j (loss b))

def tally (G : A → A → Prop) (π : Strategy A) (loss : Ω → A → ℝ)
    (d : Law Ω) (c : A → ℝ) : ℕ → (A → ℝ) → ℝ
  | 0, _ => 0
  | n+1, L => E (π.play L) (fun j =>
      c j + E d (fun b => tally G π loss d c n (nextState G π loss L j b)))

variable (G : A → A → Prop) (π : Strategy A) (loss : Ω → A → ℝ) (d : Law Ω)

lemma tally_le {c f : A → ℝ} (h : ∀ j, c j ≤ f j) (n : ℕ) (L : A → ℝ) :
    tally G π loss d c n L ≤ tally G π loss d f n L := by
  induction n generalizing L with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,tally]
    exact E_mono _ fun j => add_le_add (h j) (E_mono _ fun b => ih _)

lemma tally_const (x : ℝ) (n : ℕ) (L : A → ℝ) :
    tally G π loss d (fun _ => x) n L = n*x := by
  induction n generalizing L with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally,ih,E_const,Nat.cast_succ]
    ring

lemma tally_nn {c : A → ℝ} (h : ∀ j, 0 ≤ c j) (n : ℕ) (L : A → ℝ) :
    0 ≤ tally G π loss d c n L := by
  have z := tally_le G π loss d (c := fun _ => 0) h n L
  rwa [tally_const,mul_zero] at z

lemma tally_sub (c f : A → ℝ) (n : ℕ) (L : A → ℝ) :
    tally G π loss d (fun j => c j-f j) n L =
      tally G π loss d c n L - tally G π loss d f n L := by
  induction n generalizing L with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally,ih,E_sub,E_add]
    ring

lemma tally_mul (x : ℝ) (c : A → ℝ) (n : ℕ) (L : A → ℝ) :
    tally G π loss d (fun j => x*c j) n L = x*tally G π loss d c n L := by
  induction n generalizing L with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally,ih,E_add,E_mul]
    ring

lemma tally_sum (S : Finset A) (c : A → A → ℝ) (n : ℕ) (L : A → ℝ) :
    tally G π loss d (fun j => ∑ i ∈ S, c i j) n L =
      ∑ i ∈ S, tally G π loss d (c i) n L := by
  induction n generalizing L with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally,ih,E_add,sum_add_distrib]
    rw [E_elem _ S c]
    congr 1
    let f := fun i j b => tally G π loss d (c i) n (nextState G π loss L j b)
    have e (j : A) : E d (fun b => ∑ i ∈ S, f i j b) =
        ∑ i ∈ S, E d (f i j) := E_elem d S (fun i => f i j)
    change E (π.play L) (fun j => E d (fun b => ∑ i ∈ S, f i j b)) =
      ∑ i ∈ S, E (π.play L) (fun j => E d (f i j))
    simp_rw [e]
    exact E_elem _ S (fun i j => E d (f i j))

end Tests

section Oblivious
variable {A Ω : Type} [Fintype A] [Fintype Ω]

def stream (d : Law Ω) : ℕ → (List Ω → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => E d (fun b => stream d n (fun bs => f (b :: bs)))

lemma stream_upper (d : Law Ω) (n : ℕ) (f : List Ω → ℝ) (R : ℝ)
    (h : ∀ bs, bs.length = n → f bs ≤ R) : stream d n f ≤ R := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [stream,← E_const d R]
    apply E_mono
    intro b
    exact ih _ fun bs bslen => h _ (by simp [bslen])

lemma stream_shift (d : Law Ω) (n : ℕ) (x : ℝ) (f : List Ω → ℝ) :
    stream d n (fun bs => x + f bs) = x + stream d n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [stream,stream]
    simp_rw [ih]
    rw [E_add,E_const]

lemma stream_comm (d : Law Ω) (n : ℕ) (p : Law A) (f : A → List Ω → ℝ) :
    stream d n (fun bs => E p (fun j => f j bs)) = E p (fun j => stream d n (f j)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have e (b : Ω) := ih (fun j bs => f j (b::bs))
    rw [stream]
    simp_rw [e]
    exact E_swap d p (fun b j => stream d n (fun bs => f j (b::bs)))

def meanGap (loss : Ω → A → ℝ) (d : Law Ω) (i j : A) :=
  E d (fun b => loss b j - loss b i)

def regret_identity_stmt : Prop :=
  ∀ (V O : Type) [Fintype V] [Fintype O] (G : V → V → Prop) (π : Strategy V)
    (loss : O → V → ℝ) (d : Law O) (i : V) (T : ℕ) (L : V → ℝ),
    stream d T (fun bs => regret G π i (bs.map loss) L) =
      tally G π loss d (meanGap loss d i) T L

theorem regret_identity : regret_identity_stmt := by
  intro V O fv fo G π loss d i T
  induction T with
  | zero => intro L; rfl
  | succ n ih =>
    intro L
    let f := fun b j bs => regret G π i (List.map loss bs) (nextState G π loss L j b)
    let g := fun b j bs => loss b j-loss b i + f b j bs
    have e (b : O) : stream d n (fun bs => regret G π i ((b::bs).map loss) L) =
        E (π.play L) (fun j => loss b j-loss b i +
          tally G π loss d (meanGap loss d i) n (nextState G π loss L j b)) := by
      change stream d n (fun bs => E (π.play L) (fun j => g b j bs)) = _
      rw [stream_comm d n (π.play L) (g b)]
      apply congrArg (E (π.play L))
      funext j
      unfold g
      rw [stream_shift]
      exact congrArg (fun a => loss b j-loss b i + a) (ih _)
    rw [stream,tally]
    simp_rw [e]
    rw [E_swap d (π.play L) (fun b j => loss b j-loss b i +
      tally G π loss d (meanGap loss d i) n (nextState G π loss L j b))]
    apply congrArg (E (π.play L))
    funext j
    rw [E_add]
    rfl

def Caps (G : A → A → Prop) (π : Strategy A) (T : ℕ) (R : ℝ) :=
  ∀ xs : List (A → ℝ), xs.length = T → (∀ x ∈ xs, Legal x) →
    ∀ i, regret G π i xs 0 ≤ R

def oblivious_transfer_stmt : Prop :=
  ∀ (V O : Type) [Fintype V] [Fintype O] (G : V → V → Prop) (π : Strategy V)
    (loss : O → V → ℝ) (d : Law O) (i : V) (T : ℕ) (R : ℝ),
    Caps G π T R → (∀ b, Legal (loss b)) → tally G π loss d (meanGap loss d i) T 0 ≤ R

theorem oblivious_transfer : oblivious_transfer_stmt := by
  intro V O fv fo G π loss d i T R cap legal
  rw [← regret_identity]
  apply stream_upper
  intro bs len
  refine cap _ (by simp [len]) ?_ i
  intro x hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
  exact legal b

end Oblivious

/-! A direct change-of-law inequality for expected play counts. It is
proved round by round for a likelihood ratio on the learner's observation.
The unobserved losses can differ even when this ratio is identically one. -/

section Testing
variable {A Ω : Type} [Fintype A] [Fintype Ω]

def fee (t : ℝ) := Real.log t - 1 + 1/t

def scalar_test_stmt : Prop :=
  ∀ x t : ℝ, 0 ≤ x → 0 < t → ∀ e : Prop,
    Real.log (1+x)*flag e ≤ fee t + (x/t)*flag e

theorem scalar_test : scalar_test_stmt := by
  intro x t hx ht e
  unfold fee
  by_cases h : e
  · have z : 0 < 1+x := by positivity
    have k := Real.log_le_sub_one_of_pos (show 0 < (1+x)/t by positivity)
    rw [Real.log_div z.ne' ht.ne',add_div] at k
    rw [show flag e = 1 by simp [flag,h]]
    linarith only [k]
  have k := Real.log_le_sub_one_of_pos (show 0 < 1/t by positivity)
  rw [Real.log_div one_ne_zero ht.ne',Real.log_one] at k
  rw [show flag e = 0 by simp [flag,h]]
  linarith only [k]

def Transfer {X : Type} (d e : Law Ω) (view : Ω → X) (k : ℝ) : Prop :=
  ∃ r : Ω → ℝ, (∀ b, 0 < r b) ∧ E d (fun b => Real.log (r b)) ≤ k ∧
    ∀ f : X → ℝ, E d (fun b => f (view b)/r b) = E e (fun b => f (view b))

def fee_transfer_stmt : Prop :=
  ∀ (O X : Type) [Fintype O] (d e : Law O) (view : O → X) k,
    Transfer d e view k → ∀ (a b c : X → ℝ) n x,
    0 ≤ n → (∀ y t, 0 < t → a y ≤ n*fee t + (x/t)*b y + c y) →
    ∀ t, 0 < t → E d (fun u => a (view u)) ≤ n*(fee t+k) +
       (x/t)*E e (fun u => b (view u)) + E d (fun u => c (view u))

theorem fee_transfer : fee_transfer_stmt := by
  intro O X inst d e view k tr a b c n x hn h t ht
  obtain ⟨r,hr,bound,ratio⟩ := tr
  have cost : E d (fun u => fee (t*r u)) ≤ fee t+k := by
    have expand : (fun u => fee (t*r u)) =
        fun u => Real.log t - 1 + Real.log (r u) + (1/t)/r u := by
      funext u
      rw [fee,Real.log_mul ht.ne' (hr u).ne',div_mul_eq_div_div]
      ring
    rw [expand,E_add,E_add,E_const,ratio (fun _ => 1/t),E_const]
    unfold fee
    linarith only [bound]
  have test : E d (fun u => x/(t*r u)*b (view u)) =
      (x/t)*E e (fun u => b (view u)) := by
    have expand : (fun u => x/(t*r u)*b (view u)) =
        fun u => (x/t)*(b (view u)/r u) := by
      funext u
      rw [div_mul_eq_div_div,div_mul_eq_mul_div,mul_div_assoc]
    rw [expand,E_mul,ratio b]
  have p := E_mono d (fun u => h (view u) (t*r u) (mul_pos ht (hr u)))
  rw [E_add,E_add,E_mul,test] at p
  exact p.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left cost hn) le_rfl) le_rfl)

end Testing

def play_test_stmt : Prop :=
  ∀ (A O : Type) [Fintype A] [Fintype O] (G : A → A → Prop) (π : Strategy A)
    (loss : O → A → ℝ) (d e : Law O) (g : A → ℝ) k,
    0 ≤ k → (∀ j, 0 ≤ g j) →
    (∀ L j, Transfer d e (nextState G π loss L j) (k*g j)) →
    ∀ (event : A → Prop) x, 0 ≤ x → ∀ T L t, 0 < t →
      Real.log (1+x)*tally G π loss d (fun j => flag (event j)) T L ≤
      T*fee t + (x/t)*tally G π loss e (fun j => flag (event j)) T L +
        T*k*tally G π loss d g T L

theorem play_test : play_test_stmt := by
  intro A O fa fo G π loss d e g k hk hg tr event x hx T
  let f := fun j => flag (event j)
  let w := Real.log (1+x)
  induction T with
  | zero => intro L t _; simp [tally]
  | succ n ih =>
    intro L t ht
    let p := π.play L
    let next := nextState G π loss L
    let u := tally G π loss d f n
    let v := tally G π loss e f n
    let z := tally G π loss d g n
    have step (j : A) : w * (f j + E d (fun b => u (next j b))) ≤
        (↑n+1)*fee t + (x/t)*(f j + E e (fun b => v (next j b))) +
          (↑n+1)*k*(g j + E d (fun b => z (next j b))) := by
      have h := fee_transfer O (A → ℝ) d e (next j) (k*g j) (tr L j)
        (fun y => w*u y) v (fun y => (n:ℝ)*k*z y) n x (by positivity)
        (fun y s hs => ih y s hs) t ht
      rw [E_mul,E_mul] at h
      have paid : 0 ≤ E d (fun b => z (next j b)) :=
        E_nn _ fun _ => tally_nn G π loss d hg _ _
      have a : w*f j ≤ fee t + (x/t)*f j := scalar_test x t hx ht (event j)
      linarith only [h,a,mul_nonneg hk (hg j),mul_nonneg hk paid]
    have main := E_mono p step
    rw [E_mul,E_add p (fun j => (↑n+1)*fee t + (x/t)*(f j + E e (fun b => v (next j b)))),
      E_add p (fun _ => (↑n+1)*fee t),E_const,E_mul p (x/t),E_mul p ((↑n+1)*k)] at main
    simp only [tally,Nat.cast_succ]
    exact main

def count_test_stmt : Prop :=
  ∀ (A O : Type) [Fintype A] [Fintype O] (G : A → A → Prop) (π : Strategy A)
    (loss : O → A → ℝ) (d e : Law O) (g : A → ℝ) k,
    0 ≤ k → (∀ j, 0 ≤ g j) →
    (∀ L j, Transfer d e (nextState G π loss L j) (k*g j)) →
    ∀ (event : A → Prop) x, 0 ≤ x → ∀ T L,
      Real.log (1+x)*tally G π loss d (fun j => flag (event j)) T L ≤
      x*tally G π loss e (fun j => flag (event j)) T L +
        T*k*tally G π loss d g T L

theorem count_test : count_test_stmt := by
  intro A O fa fo G π loss d e g k hk hg tr event x hx T L
  have a := play_test A O G π loss d e g k hk hg tr event x hx T L 1 one_pos
  simpa [fee] using a

def ratio_bill_stmt : Prop :=
  ∀ u v δ : ℝ, 0 < u → 1/2 ≤ v → (u-v)^2 ≤ 16*δ^2 →
    u*Real.log (u/v) ≤ u-v+32*δ^2

theorem ratio_bill : ratio_bill_stmt := by
  intro u v δ hu hv h
  have vp : 0 < v := by linarith
  have k := Real.log_le_sub_one_of_pos (show 0 < u/v by positivity)
  have b := mul_le_mul_of_nonneg_left k hu.le
  apply b.trans
  apply le_of_mul_le_mul_right _ vp
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ vp.ne']
  linarith only [h,mul_le_mul_of_nonneg_right hv (sq_nonneg δ)]

section ChangeLaw
variable {O X : Type} [Fintype O]

structure Density (d : Law O) where
  f : O → ℝ
  pos : ∀ o, 0 < f o
  mass : E d f = 1

def tilt {d : Law O} (u : Density d) : Law O where
  p o := d.p o * u.f o
  pos o := mul_nonneg (d.pos o) (u.pos o).le
  mass := u.mass

lemma tilt_E {d : Law O} (u : Density d) (f : O → ℝ) :
    E (tilt u) f = E d (fun o => u.f o * f o) := by
  simp only [E,tilt,mul_assoc]

def full_transfer_stmt : Prop :=
  ∀ (Ω Y : Type) [Fintype Ω] (d : Law Ω) (u v : Density d) (view : Ω → Y) δ,
    (∀ b, 1/2 ≤ v.f b) → (∀ b, (u.f b-v.f b)^2 ≤ 16*δ^2) →
      Transfer (tilt u) (tilt v) view (32*δ^2)

theorem full_transfer : full_transfer_stmt := by
  intro Ω Y inst d u v view δ hv diff
  refine ⟨fun b => u.f b/v.f b,fun b => div_pos (u.pos b) (v.pos b),?_,?_⟩
  · rw [tilt_E]
    calc
      _ ≤ E d (fun b => u.f b - v.f b + 32*δ^2) :=
        E_mono d fun b => ratio_bill _ _ _ (u.pos b) (hv b) (diff b)
      _ = _ := by rw [E_add,E_sub,u.mass,v.mass,E_const]; ring
  intro f
  rw [tilt_E,tilt_E]
  apply congrArg (E d)
  funext b
  have h := u.pos b
  have p := v.pos b
  field_simp

lemma hidden_transfer (d e : Law O) (view : O → X)
    (h : ∀ f : X → ℝ, E d (fun b => f (view b)) = E e (fun b => f (view b))) :
    Transfer d e view 0 :=
  ⟨fun _ => 1,fun _ => one_pos,by simp only [Real.log_one,E_const,le_refl],
    fun f => by simpa only [div_one] using h f⟩

end ChangeLaw

section Signals
variable {A : Type} [Fintype A]

def signs (A : Type) [Fintype A] := uniform (A → Bool)

def toggle (i : A) (b : A → Bool) := fun j => if j = i then !(b j) else b j

omit [Fintype A] in
lemma toggle_twice (i : A) (b : A → Bool) : toggle i (toggle i b) = b := by
  funext j
  by_cases h : j = i <;> simp [toggle,h]

def signAt (i : A) (b : A → Bool) : ℝ := if b i then 1 else -1

omit [Fintype A] in
lemma flip_sign (i : A) (b : A → Bool) : signAt i (toggle i b) = -signAt i b := by
  cases h : b i <;> simp [signAt,toggle,h]

omit [Fintype A] in
lemma sign_square (i : A) (b : A → Bool) : signAt i b ^ 2 = 1 := by
  unfold signAt
  split <;> norm_num

def flip_average_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (i : V) f,
    E (signs V) (fun b => f (toggle i b)) = E (signs V) f

theorem flip_average : flip_average_stmt := by
  intro V inst i f
  let e : (V → Bool) ≃ (V → Bool) := ⟨toggle i,toggle i,toggle_twice i,toggle_twice i⟩
  unfold E
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

def sign_cancel_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (i : V) (f : (V → Bool) → ℝ),
    (∀ b, f (toggle i b) = f b) → E (signs V) (fun b => signAt i b*f b) = 0

theorem sign_cancel : sign_cancel_stmt := by
  intro V inst i f h
  have k := flip_average V i (fun b => signAt i b*f b)
  have eq : (fun b => signAt i (toggle i b)*f (toggle i b)) =
      fun b => (-1:ℝ) * (signAt i b*f b) := by
    funext b
    rw [flip_sign,h]
    ring
  rw [eq,E_mul] at k
  linarith only [k]

lemma sign_center (i : A) : E (signs A) (signAt i) = 0 := by
  simpa only [mul_one] using sign_cancel A i (fun _ => 1) (fun _ => rfl)

def weightAt (i : A) (x : ℝ) (b : A → Bool) := 1+2*x*signAt i b

omit [Fintype A] in
lemma weight_floor (i : A) {x : ℝ} (a : -1/4 ≤ x) (b : x ≤ 1/4) (z : A → Bool) :
    1/2 ≤ weightAt i x z := by
  unfold weightAt signAt
  split <;> linarith

def bias (i : A) (x : ℝ) (a : -1/4 ≤ x) (b : x ≤ 1/4) : Density (signs A) where
  f := weightAt i x
  pos z := lt_of_lt_of_le (by norm_num) (weight_floor i a b z)
  mass := by
    change E (signs A) (fun z => 1+2*x*signAt i z) = 1
    rw [E_add,E_const,E_mul,sign_center,mul_zero,add_zero]

def biased_mean_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (i : V) x (a : -1/4 ≤ x) (b : x ≤ 1/4),
    E (tilt (bias i x a b)) (signAt i) = 2*x

theorem biased_mean : biased_mean_stmt := by
  intro V inst i x a b
  rw [tilt_E]
  have e : (fun z => (bias i x a b).f z * signAt i z) =
      fun z => signAt i z + 2*x := by
    funext z
    change (1+2*x*signAt i z)*signAt i z = _
    linear_combination 2*x * sign_square i z
  rw [e,E_add,sign_center,E_const,zero_add]

def unchanged_mean_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (i : V) x (a : -1/4 ≤ x) (b : x ≤ 1/4)
    (f : (V → Bool) → ℝ), (∀ z, f (toggle i z) = f z) →
      E (tilt (bias i x a b)) f = E (signs V) f

theorem unchanged_mean : unchanged_mean_stmt := by
  intro V inst i x a b f h
  rw [tilt_E]
  have e : (fun z => (bias i x a b).f z * f z) =
      fun z => f z + 2*x*(signAt i z*f z) := by
    funext z
    change (1+2*x*signAt i z)*f z = _
    ring
  rw [e,E_add,E_mul,sign_cancel V i f h,mul_zero,add_zero]

end Signals

section TestWorld
variable {A : Type} [Fintype A]

def spike (i : A) (x : ℝ) : Law (A → Bool) :=
  if h : -1/4 ≤ x ∧ x ≤ 1/4 then tilt (bias i x h.1 h.2) else signs A

lemma zero_spike (i : A) : spike i 0 = signs A := by
  have h : -(1:ℝ)/4 ≤ 0 ∧ (0:ℝ) ≤ 1/4 := by norm_num
  rw [spike,dif_pos h]
  have e : (tilt (bias i 0 h.1 h.2)).p = (signs A).p := by
    funext z
    simp [tilt,bias,weightAt]
  generalize tilt (bias i 0 h.1 h.2) = d at e ⊢
  generalize signs A = r at e ⊢
  cases d
  cases r
  simp only at e
  cases e
  rfl

def challenge (S : Finset A) (z : A → Bool) (i : A) :=
  if i ∈ S then 1/2+(1/2)*signAt i z else (1:ℝ)

omit [Fintype A] in
lemma challenge_legal (S : Finset A) (z : A → Bool) : Legal (challenge S z) := by
  intro i
  unfold challenge
  split
  · unfold signAt
    split <;> norm_num
  norm_num

omit [Fintype A] in
lemma challenge_flip (S : Finset A) (z : A → Bool) {i j : A} (h : j ≠ i) :
    challenge S (toggle i z) j = challenge S z j := by
  simp [challenge,signAt,toggle,h]

def blind_next_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    (S : Finset V) (i j : V), ¬G j i → ∀ L z,
      nextState G π (challenge S) L j (toggle i z) = nextState G π (challenge S) L j z

theorem blind_next : blind_next_stmt := by
  intro V inst G π S i j h L z
  unfold nextState
  apply congrArg (π.update L j)
  funext k
  by_cases eq : k = i
  · subst k
    simp [mask,flag,h]
  unfold mask
  rw [challenge_flip _ _ eq]

def challenge_mean_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (S : Finset V) i, i ∈ S →
    ∀ x, -1/4 ≤ x → x ≤ 1/4 → ∀ j,
    E (spike i x) (fun b => challenge S b j) =
      1/2+(1/2)*flag (j ∉ S)+x*flag (j = i)

theorem challenge_mean : challenge_mean_stmt := by
  intro V inst S i hi x a b j
  rw [spike,dif_pos ⟨a,b⟩]
  by_cases m : j ∈ S
  · simp only [challenge,if_pos m,E_add,E_mul,E_const]
    by_cases eq : j = i
    · subst j
      rw [biased_mean]
      simp [flag,hi]
    have e := unchanged_mean V i x a b (signAt j) fun z => by
      simp [signAt,toggle,eq]
    rw [e,sign_center]
    simp [flag,m,eq]
  have ne : j ≠ i := fun t => m (t.symm ▸ hi)
  simp only [challenge,if_neg m,E_const]
  simp [flag,m,ne]
  norm_num

def signal_transfer_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    (S : Finset V) (i : V) x y δ,
    -1/4 ≤ x → x ≤ 1/4 → -1/4 ≤ y → y ≤ 1/4 → (x-y)^2 ≤ 4*δ^2 →
    ∀ L j, Transfer (spike i x) (spike i y)
      (nextState G π (challenge S) L j) (32*δ^2*flag (G j i))

theorem signal_transfer : signal_transfer_stmt := by
  intro V inst G π S i x y δ xa xb ya yb diff L j
  rw [spike,dif_pos ⟨xa,xb⟩,spike,dif_pos ⟨ya,yb⟩]
  by_cases e : G j i
  · rw [show flag (G j i) = 1 by simp [flag,e],mul_one]
    apply full_transfer
    · exact weight_floor i ya yb
    intro z
    change (weightAt i x z-weightAt i y z)^2 ≤ _
    calc
      _ = 4*(x-y)^2*(signAt i z)^2 := by unfold weightAt; ring
      _ ≤ _ := by rw [sign_square]; linarith only [diff]
  rw [show flag (G j i) = 0 by simp [flag,e],mul_zero]
  apply hidden_transfer
  intro f
  let u := fun z => f (nextState G π (challenge S) L j z)
  have hu : ∀ z, u (toggle i z) = u z := by
    intro z
    unfold u
    rw [blind_next V G π S i j e]
  exact (unchanged_mean V i x xa xb u hu).trans (unchanged_mean V i y ya yb u hu).symm

end TestWorld

section TestCounts
variable {A : Type} [Fintype A]

def outside (G : A → A → Prop) (π : Strategy A) (S : Finset A)
    (d : Law (A → Bool)) (T : ℕ) :=
  tally G π (challenge S) d (fun j => flag (j ∉ S)) T 0

def guesses (G : A → A → Prop) (π : Strategy A) (S : Finset A)
    (d : Law (A → Bool)) (T : ℕ) (i : A) :=
  tally G π (challenge S) d (fun j => flag (j = i)) T 0

def listens (G : A → A → Prop) (π : Strategy A) (S : Finset A)
    (d : Law (A → Bool)) (T : ℕ) (i : A) :=
  tally G π (challenge S) d (fun j => flag (G j i)) T 0

lemma complement (G : A → A → Prop) (π : Strategy A) (S : Finset A)
    (d : Law (A → Bool)) (T : ℕ) (i : A) :
    tally G π (challenge S) d (fun j => flag (j ≠ i)) T 0 =
      (T:ℝ) - guesses G π S d T i := by
  have h : (fun j => flag (j ≠ i)) = fun j => 1-flag (j = i) := by
    funext j
    by_cases e : j = i <;> simp [flag,e]
  rw [h,tally_sub,tally_const,mul_one]
  rfl

def negative_test_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V) (S : Finset V) i T R δ,
    i ∈ S → Caps G π T R → 0 ≤ δ → δ ≤ 1/4 →
    outside G π S (spike i (-δ)) T ≤ 2*R ∧
    δ*((T:ℝ)-guesses G π S (spike i (-δ)) T i) ≤ R

theorem negative_test : negative_test_stmt := by
  intro V inst G π S i T R δ m cap a b
  let d := spike i (-δ)
  let c := meanGap (challenge S) d i
  have e (j : V) : c j = (1/2)*flag (j ∉ S) + δ*flag (j ≠ i) := by
    have z := challenge_mean V S i m (-δ) (by linarith) (by linarith)
    unfold c meanGap d
    rw [E_sub,z j,z i]
    by_cases eq : j = i
    · subst j
      simp [flag,m]
    by_cases mem : j ∈ S <;> simp [flag,m,mem,eq]
  have upper : tally G π (challenge S) d c T 0 ≤ R :=
    oblivious_transfer _ _ G π (challenge S) d i T R cap (challenge_legal S)
  have h (j : V) : (1/2)*flag (j ∉ S) ≤ c j := by
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg a (flag_range _).1)
  have l (j : V) : δ*flag (j ≠ i) ≤ c j := by
    rw [e]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (flag_range _).1)
  have one := (tally_le G π (challenge S) d h T 0).trans upper
  have two := (tally_le G π (challenge S) d l T 0).trans upper
  rw [tally_mul] at one
  rw [tally_mul,complement] at two
  refine ⟨?_,two⟩
  change tally G π (challenge S) d (fun j => flag (j ∉ S)) T 0 ≤ 2*R
  linarith only [one]

def positive_test_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V) (S : Finset V)
    i j T R δ, i ∈ S → j ∈ S → j ≠ i → Caps G π T R → 0 ≤ δ → δ ≤ 1/4 →
    δ*guesses G π S (spike i δ) T i ≤ R

theorem positive_test : positive_test_stmt := by
  intro V inst G π S i j T R δ hi hj ne cap a b
  let d := spike i δ
  let c := meanGap (challenge S) d j
  have z := challenge_mean V S i hi δ (by linarith) b
  have h (k : V) : δ*flag (k = i) ≤ c k := by
    unfold c meanGap d
    rw [E_sub,z k,z j,show flag (j ∉ S) = 0 by simp [flag,hj],
      show flag (j = i) = 0 by simp [flag,ne]]
    linarith only [(flag_range (k ∉ S)).1]
  have bound : tally G π (challenge S) d c T 0 ≤ R :=
    oblivious_transfer _ _ G π (challenge S) d j T R cap (challenge_legal S)
  have out := (tally_le G π (challenge S) d h T 0).trans bound
  rw [tally_mul] at out
  exact out

end TestCounts

section Consequences
variable {A : Type} [Fintype A]

lemma guess_nonneg (G : A → A → Prop) (π : Strategy A) (S : Finset A)
    (d : Law (A → Bool)) (T : ℕ) (i : A) :
    0 ≤ guesses G π S d T i :=
  tally_nn _ _ _ _ (fun _ => (flag_range _).1) _ _

lemma guess_ceiling (G : A → A → Prop) (π : Strategy A) (S : Finset A)
    (d : Law (A → Bool)) (T : ℕ) (i : A) :
    guesses G π S d T i ≤ T := by
  have h := tally_le G π (challenge S) d (fun j => (flag_range (j=i)).2) T 0
  rw [tally_const,mul_one] at h
  exact h

lemma above_zero (G : A → A → Prop) (π : Strategy A) (i : A) (T : ℕ) (R : ℝ)
    (cap : Caps G π T R) : 0 ≤ R := by
  have h := (negative_test A G π {i} i T R 0 (by simp) cap le_rfl (by norm_num)).2
  rwa [zero_mul] at h

def guess_mass_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    (S : Finset V) d T, ∑ i ∈ S, guesses G π S d T i ≤ T

theorem guess_mass : guess_mass_stmt := by
  intro V inst G π S d T
  have h (j : V) : ∑ i ∈ S, flag (j=i) ≤ 1 := by
    by_cases hj : j ∈ S <;> simp [flag,hj]
  have z := tally_le G π (challenge S) d h T 0
  rw [tally_const,mul_one,tally_sum _ _ _ _ S (fun i j => flag (j=i))] at z
  exact z

def listen_budget_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    (S : Finset V) d T i, (∀ j ∈ S, ¬ G j i) →
    listens G π S d T i ≤ outside G π S d T

theorem listen_budget : listen_budget_stmt := by
  intro V inst G π S d T i hi
  exact tally_le G π (challenge S) d
    (fun j => flag_imp (fun e hj => hi j hj e)) T 0

def total_listens_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    (S : Finset V) d T h, Independent G S → (∀ j, ∑ i ∈ S, flag (G j i) ≤ h) →
    ∑ i ∈ S, listens G π S d T i ≤ h*outside G π S d T

theorem total_listens : total_listens_stmt := by
  intro V inst G π S d T h free rows
  have b (j : V) : ∑ i ∈ S, flag (G j i) ≤ h*flag (j ∉ S) := by
    by_cases hj : j ∈ S
    · have z : ∀ i ∈ S, flag (G j i) = 0 := fun i hi => by simp [flag,free j hj i hi]
      rw [sum_eq_zero z]
      simp [flag,hj]
    simpa [flag,hj] using rows j
  have z := tally_le G π (challenge S) d b T 0
  rw [tally_mul,tally_sum _ _ _ _ S (fun i j => flag (G j i))] at z
  exact z

lemma logtwo : (1:ℝ)/2 ≤ Real.log 2 := by
  linarith only [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]

end Consequences

def fail_test_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V) (S : Finset V) i T R δ,
    i ∈ S → Caps G π T R → 0 ≤ δ → δ ≤ 1/4 →
    δ/2*((T:ℝ)-guesses G π S (signs V) T i) ≤
      R+32*δ^3*T*listens G π S (signs V) T i

theorem fail_test : fail_test_stmt := by
  intro V inst G π S i T R δ hi cap a b
  have tr := signal_transfer V G π S i 0 (-δ) δ (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by nlinarith)
  rw [zero_spike] at tr
  have test := count_test _ _ G π (challenge S) (signs V) (spike i (-δ))
    (fun j => flag (G j i)) (32*δ^2) (by positivity) (fun _ => (flag_range _).1)
    tr (fun j => j ≠ i) 1 zero_le_one T 0
  rw [show (1:ℝ)+1=2 by norm_num,complement,complement,one_mul] at test
  have h := (negative_test V G π S i T R δ hi cap a b).2
  have z := mul_le_mul_of_nonneg_right logtwo
    (sub_nonneg.mpr (guess_ceiling G π S (signs V) T i))
  unfold listens
  linarith only [mul_le_mul_of_nonneg_left (z.trans test) a,h]

def pass_test_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V) (S : Finset V)
    i T R δ x, i ∈ S → (∀ j ∈ S, ¬ G j i) → Caps G π T R →
    0 ≤ δ → δ ≤ 1/4 → 0 ≤ x →
    Real.log (1+x)*(δ*T-R) ≤ x*δ*guesses G π S (signs V) T i + 64*δ^3*T*R

theorem pass_test : pass_test_stmt := by
  intro V inst G π S i T R δ x hi no cap a b hx
  have tr := signal_transfer V G π S i (-δ) 0 δ (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by nlinarith)
  rw [zero_spike] at tr
  have test := count_test _ _ G π (challenge S) (spike i (-δ)) (signs V)
    (fun j => flag (G j i)) (32*δ^2) (by positivity) (fun _ => (flag_range _).1)
    tr (fun j => j = i) x hx T 0
  obtain ⟨paid,err⟩ := negative_test V G π S i T R δ hi cap a b
  have h := (listen_budget V G π S _ T i no).trans paid
  have l := Real.log_nonneg (show 1 ≤ 1+x by linarith)
  have u := mul_le_mul_of_nonneg_left err l
  have v := mul_le_mul_of_nonneg_left h (show 0 ≤ 32*δ^3*T by positivity)
  unfold guesses at u ⊢
  unfold listens at v
  linarith only [u,v,mul_le_mul_of_nonneg_left test a]

def witness_lower_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V) T R (δ : ℝ),
    Weak G → Caps G π T R → 0 ≤ δ → δ ≤ 1/4 → 64*δ^3*T ≤ 1 → δ*T ≤ 5*R

theorem witness_lower : witness_lower_stmt := by
  intro V inst G π T R δ weak cap a b k
  obtain ⟨_,i,j,ne,ii,ji⟩ := weak
  let S : Finset V := {i,j}
  have hi : i ∈ S := by simp [S]
  have hj : j ∈ S := by simp [S]
  have blind (k) (hk : k ∈ S) : ¬G k i := by
    rcases (show k = i ∨ k = j by simpa [S] using hk) with rfl|rfl
    · exact ii
    exact ji
  have tr := signal_transfer V G π S i (-δ) δ δ (by linarith) (by linarith)
    (by linarith) b (by nlinarith)
  have test := count_test _ _ G π (challenge S) (spike i (-δ)) (spike i δ)
    (fun j => flag (G j i)) (32*δ^2) (by positivity) (fun _ => (flag_range _).1)
    tr (fun t => t = i) 1 zero_le_one T 0
  rw [show (1:ℝ)+1=2 by norm_num,one_mul] at test
  obtain ⟨paid,neg⟩ := negative_test V G π S i T R δ hi cap a b
  have pos := positive_test V G π S i j T R δ hi hj ne cap a b
  have z := mul_le_mul_of_nonneg_right logtwo (guess_nonneg G π S (spike i (-δ)) T i)
  have h := (listen_budget V G π S _ T i blind).trans paid
  have c := mul_le_mul_of_nonneg_left h (show 0 ≤ 32*δ^3*T by positivity)
  have p := mul_le_mul_of_nonneg_right k (above_zero G π i T R cap)
  unfold guesses at pos neg z
  unfold listens at c
  linarith only [neg,pos,c,p,mul_le_mul_of_nonneg_left (z.trans test) a]

def cap_test_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V) (S : Finset V)
    T R δ h, Independent G S → 2 ≤ S.card → 0 ≤ h →
    (∀ j, ∑ i ∈ S, flag (G j i) ≤ h) → Caps G π T R →
    0 ≤ δ → δ ≤ 1/4 → 64*δ^3*T*h ≤ S.card → δ*T ≤ 8*R

theorem cap_test : cap_test_stmt := by
  intro V inst G π S T R δ h free count hn rows cap a b small
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have z := above_zero G π i T R cap
  have paid := (negative_test V G π S i T R 0 hi cap le_rfl (by norm_num)).1
  rw [neg_zero,zero_spike] at paid
  have obsCap := (total_listens V G π S (signs V) T h free rows).trans
    (mul_le_mul_of_nonneg_left paid hn)
  have tests := sum_le_sum (s := S) fun j hj => fail_test V G π S j T R δ hj cap a b
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,← mul_sum,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at tests
  have c : 2 ≤ (S.card:ℝ) := by exact_mod_cast count
  have m : (S.card:ℝ)*T/2 ≤ (S.card:ℝ)*T - ∑ j ∈ S, guesses G π S (signs V) T j := by
    linarith only [guess_mass V G π S (signs V) T,
      mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α := ℝ) T)]
  have p := mul_le_mul_of_nonneg_left m (show 0 ≤ δ/2 by positivity)
  have q := mul_le_mul_of_nonneg_left obsCap (show 0 ≤ 32*δ^3*T by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (S.card:ℝ) by linarith)
  linarith only [p,tests,q,mul_le_mul_of_nonneg_right small z]

def entropy_test_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V) (S : Finset V)
    T R δ, Independent G S → 2 ≤ S.card → 2 ≤ Real.log (1+S.card) →
    Caps G π T R → 0 ≤ δ → δ ≤ 1/4 → 64*δ^3*T ≤ Real.log (1+S.card) → δ*T ≤ 4*R

theorem entropy_test : entropy_test_stmt := by
  intro V inst G π S T R δ free count big cap a b small
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have z := above_zero G π i T R cap
  let n := (S.card:ℝ)
  have pos : 0 < n := by unfold n; exact_mod_cast (show 0 < S.card by omega)
  have tests := sum_le_sum (s := S) fun j hj =>
    pass_test V G π S j T R δ n hj (fun k hk => free k hk j hj) cap a b pos.le
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_sum] at tests
  have total := mul_le_mul_of_nonneg_left (guess_mass V G π S (signs V) T)
    (show 0 ≤ n*δ by positivity)
  let l := Real.log (1+n)
  have lb : 2 ≤ l := big
  have s : 64*δ^3*T ≤ l := small
  have paid := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s z) pos.le
  have slack := mul_le_mul_of_nonneg_right lb (show 0 ≤ n*δ*T by positivity)
  change n*(l*(δ*T-R)) ≤ n*δ*(∑ j ∈ S, guesses G π S (signs V) T j)+n*(64*δ^3*T*R) at tests
  have lp : 0 < l := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < n*l by positivity)
  linarith only [total,paid,slack,tests]

def lowerCharge (m : ℝ) (a : ℕ) := m/(a:ℝ) + 1 + Real.log m

def charge_split_stmt : Prop :=
  ∀ (m x : ℝ) (a : ℕ), 1 ≤ m → 2 ≤ a → 64*x ≤ lowerCharge m a →
    1 < x → 16 ≤ m ∧ ∀ n : ℕ, m/8 ≤ n →
      x*(4*(a:ℝ)) ≤ n ∨ (2 ≤ Real.log (1+n) ∧ x ≤ Real.log (1+n))

theorem charge_split : charge_split_stmt := by
  intro m x a hm ha ch large
  have one : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have ap := zero_lt_one.trans_le one
  have mp := zero_lt_one.trans_le hm
  have med : m/(a:ℝ) ≤ m := (div_le_iff₀ ap).2 (by
    linarith only [mul_le_mul_of_nonneg_left one mp.le])
  unfold lowerCharge at ch
  refine ⟨by linarith only [large,med,ch,Real.log_le_sub_one_of_pos mp],?_⟩
  intro n hn
  by_cases small : x*(4*(a:ℝ)) ≤ n
  · exact Or.inl small
  have ma : m/(a:ℝ) ≤ 32*x := (div_le_iff₀ ap).2 (by linarith only [hn,small])
  have cn : 0 < 1+(n:ℝ) := by positivity
  have lm := Real.log_le_log mp (show m ≤ 8*(1+(n:ℝ)) by linarith only [hn])
  rw [Real.log_mul (by norm_num) cn.ne'] at lm
  have l8 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)
  right
  constructor <;> linarith only [lm,ma,large,l8,ch]

def weak_charge_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V) z m (a : ℕ),
    Weak G → Packing G z → ∑ i, z i = m → 1 ≤ m → 2 ≤ a → size V ≤ m*(a:ℝ)^a →
    ∀ T R δ, Caps G π T R → 0 ≤ δ → δ ≤ 1/4 →
    4096*δ^3*T ≤ lowerCharge m a → δ*T ≤ 8*R

theorem weak_charge : weak_charge_stmt := by
  intro V inst G π z m a weak pack e hm ha ratio T R δ cap lo hi cost
  by_cases small : 64*δ^3*T ≤ 1
  · have z := witness_lower V G π T R δ weak cap lo hi small
    obtain ⟨_,i,_,_⟩ := weak
    linarith only [z,above_zero G π i T R cap]
  obtain ⟨large,dichotomy⟩ := charge_split m (64*δ^3*T) a hm ha
    (by linarith only [cost]) (lt_of_not_ge small)
  obtain ⟨S,free,n,rows,_⟩ := thinning V G z weak.1 pack a ha (by rwa [e])
  rw [e] at n
  have nc : 2 ≤ S.card := by
    exact_mod_cast (show (2:ℝ) ≤ S.card by linarith only [large,n])
  rcases dichotomy S.card n with b|⟨l,b⟩
  · exact cap_test V G π S T R δ _ free nc (by positivity) rows cap lo hi b
  have t := entropy_test V G π S T R δ free nc l cap lo hi b
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < S.card by omega)
  linarith only [t,above_zero G π i T R cap]

def testing_scale_stmt : Prop :=
  ∀ D T : ℝ, 0 < D → 0 < T →
    ∃ δ, 0 < δ ∧ δ ≤ 1/4 ∧ 4096*δ^3*T ≤ D ∧
      16*δ*T = min T (cubeScale D T)

theorem testing_scale : testing_scale_stmt := by
  intro D T d t
  let w := min T (cubeScale D T)
  have p : 0 < cubeScale D T := Real.rpow_pos_of_pos (by positivity) _
  have wp : 0 < w := lt_min t p
  have h : w ≤ T := min_le_left _ _
  have c : w^3 ≤ D*T^2 := by
    apply (pow_le_pow_left₀ wp.le (min_le_right _ _) 3).trans
    exact le_of_eq (Real.rpow_inv_natCast_pow (by positivity) (by decide : (3:ℕ) ≠ 0))
  refine ⟨w/(16*T),by positivity,?_,?_,?_⟩
  · exact (div_le_iff₀ (by positivity)).2 (by linarith only [h,t])
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos t)
    calc
      _ = w^3 := by field_simp; ring
      _ ≤ _ := c
  change 16*(w/(16*T))*T = w
  field_simp

/-- The adverse loss sequence is fixed before the learner plays.
The statement takes any feasible packing of the specified mass.
The logarithmic term persists even when many observations are simultaneous. -/
def universal_lower_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) z m (a : ℕ),
    Weak G → Packing G z → ∑ i, z i = m → 1 ≤ m → 2 ≤ a → size V ≤ m*(a:ℝ)^a →
    ∀ (T : ℕ), 1 ≤ T → ∀ π : Strategy V,
    ∃ xs : List (V → ℝ), xs.length = T ∧ (∀ x ∈ xs, Legal x) ∧ ∃ i,
      min (T:ℝ) (cubeScale (lowerCharge m a) T) ≤ 256*regret G π i xs 0

theorem universal_lower : universal_lower_stmt := by
  intro V inst G z m a weak pack e hm ha ratio T hT π
  have t : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have d : 0 < lowerCharge m a := by
    have mp := zero_lt_one.trans_le hm
    have l := Real.log_nonneg hm
    unfold lowerCharge
    positivity
  obtain ⟨δ,pos,hi,bill',eq⟩ := testing_scale _ _ d t
  by_contra! no
  have cap : Caps G π T (δ*T/16) := by
    intro xs len legal i
    have h := no xs len legal i
    linarith only [h,eq]
  have low := weak_charge V G π z m a weak pack e hm ha ratio T _ δ cap pos.le hi bill'
  linarith only [low,mul_pos pos t]

/-! The fractional number itself. Compactness and a squared deficit
argument prove dual attainment, with no assumption about LP solvers. -/

section Dual
variable {A : Type} [Fintype A]

omit [Fintype A] in
lemma closed_all (f : A → (A → ℝ) → Prop)
    (h : ∀ i, IsClosed {x | f i x}) : IsClosed {x | ∀ i, f i x} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

lemma compact_packing (G : A → A → Prop) (vis : Visible G) :
    IsCompact {z | Packing G z} := by
  have c : IsClosed {z | Packing G z} := by
    unfold Packing
    rw [Set.setOf_and, Set.setOf_and]
    apply IsClosed.inter
    · exact closed_all (fun i z => 0 ≤ z i) fun _ => isClosed_le continuous_const (by fun_prop)
    apply IsClosed.inter
    · apply closed_all (fun i z => G i i → z i = 0)
      intro i
      by_cases h : G i i
      · simp only [h,true_implies]
        exact isClosed_eq (by fun_prop) continuous_const
      simp [h]
    apply closed_all (fun j z => ∑ i, z i * flag (G j i) ≤ 1)
    intro j
    exact isClosed_le (by fun_prop) continuous_const
  refine (isCompact_Icc (a := fun _ : A => (0:ℝ)) (b := fun _ : A => (1:ℝ))).of_isClosed_subset c ?_
  intro z hz
  exact ⟨hz.1,packing_entry G vis hz⟩

def best_pack_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop), Weak G →
    ∃ z, Packing G z ∧ 1 ≤ ∑ i, z i ∧ ∑ i, z i ≤ size V ∧
      ∀ w, Packing G w → ∑ i, w i ≤ ∑ i, z i

theorem best_pack : best_pack_stmt := by
  intro V inst G weak
  obtain ⟨i,_,_,hi,_⟩ := weak.2
  have base : Packing G (point i).p := by
    refine ⟨(point i).pos,?_,?_⟩
    · intro j hj
      have n : j ≠ i := fun e => hi (e ▸ hj)
      simp [point,n]
    intro j
    change E (point i) (fun k => flag (G j k)) ≤ 1
    rw [E_point]
    exact (flag_range _).2
  have c : Continuous (fun z : V → ℝ => ∑ k, z k) := by fun_prop
  obtain ⟨z,hz,h⟩ := (compact_packing G weak.1).exists_isMaxOn
    ⟨_,base⟩ c.continuousOn
  refine ⟨z,hz,?_,?_,fun w hw => h hw⟩
  · rw [← (point i).mass]
    exact h base
  calc
    _ ≤ ∑ _ : V, (1:ℝ) := sum_le_sum (fun k _ => packing_entry G weak.1 hz k)
    _ = _ := by simp [size]

def demand (G : A → A → Prop) (r : ℝ) (i : A) := if G i i then 0 else r
def gapAt (G : A → A → Prop) (r : ℝ) (x : A → ℝ) (i : A) :=
  max (demand G r i - price G x i) 0
def shortfall (G : A → A → Prop) (r : ℝ) (x : A → ℝ) :=
  ∑ i, gapAt G r x i ^ 2

lemma least_shortfall [Nonempty A] (G : A → A → Prop) (r : ℝ) :
    ∃ p : Law A, ∀ q : Law A, shortfall G r p.p ≤ shortfall G r q.p := by
  have c : Continuous (fun p : A → ℝ => ∑ i, p i) := by fun_prop
  have k : IsCompact (simplex A) :=
    isCompact_Icc.inter_right (isClosed_eq c continuous_const)
  have t : Continuous (shortfall G r) := by
    unfold shortfall gapAt price
    fun_prop
  obtain ⟨x,hx,p⟩ := k.exists_isMinOn ⟨_,in_simplex (uniform A)⟩ t.continuousOn
  exact ⟨⟨x,hx.1.1,hx.2⟩,fun e => p (in_simplex e)⟩

def short_step_stmt : Prop := ∀ x y : ℝ,
  max (x+y) 0 ^ 2 ≤ max x 0 ^ 2 + 2 * max x 0 * y + y^2

theorem short_step : short_step_stmt := by
  intro x y
  by_cases g : 0 ≤ x+y
  · rw [max_eq_left g]
    have u : x+y ≤ max x 0+y := add_le_add (le_max_left x 0) le_rfl
    exact (pow_le_pow_left₀ g u 2).trans_eq (by ring)
  rw [max_eq_right (le_of_not_ge g)]
  nlinarith only [sq_nonneg (max x 0+y)]

lemma nonneg_direction (a b : ℝ) (nb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ 2*t*a+t^2*b) : 0 ≤ a := by
  by_contra! bad
  let t := min 1 (-a/(1+b))
  have pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr bad) (by positivity))
  have small : t * (1+b) ≤ -a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have m : 2*a+t*b < 0 := by linarith only [small,pos,bad]
  linarith only [mul_neg_of_pos_of_neg pos m,h t pos.le (min_le_left _ _)]
end Dual

def supporting_row_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) r (p : Law V),
    (∀ q : Law V, shortfall G r p.p ≤ shortfall G r q.p) →
    ∀ j, (∑ i, gapAt G r p.p i * flag (G j i)) ≤
      ∑ i, gapAt G r p.p i * price G p.p i

theorem supporting_row : supporting_row_stmt := by
  intro V inst G r p opt j
  let f := gapAt G r p.p
  let a (i : V) := price G p.p i - flag (G j i)
  have h : 0 ≤ ∑ i, f i*a i := by
    apply nonneg_direction _ (∑ i, a i^2) (sum_nonneg (fun i _ => sq_nonneg _))
    intro t ht le
    let q := mix p (point j) t ht le
    have e (i : V) : price G q.p i = price G p.p i - t*a i := by
      change E (mix p (point j) t ht le) (fun k => flag (G k i)) = _
      rw [E_mix, E_point]
      unfold a price E
      ring
    have aux (i : V) :
        gapAt G r q.p i ^ 2 ≤ f i^2 + 2*t*(f i*a i) + t^2*a i^2 := by
      change max (demand G r i - price G q.p i) 0 ^ 2 ≤ _
      rw [e,show demand G r i - (price G p.p i - t*a i) =
        demand G r i - price G p.p i + t*a i by ring]
      exact (short_step _ (t*a i)).trans_eq (by unfold f gapAt; ring)
    have b := (opt q).trans (sum_le_sum (s := univ) (fun i _ => aux i))
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at b
    change (∑ i, f i^2) ≤ _ at b
    linarith only [b]
  simp only [f,a,mul_sub,sum_sub_distrib] at h
  exact sub_nonneg.mp h

def packed_by_rescaling_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (w : V → ℝ) m c,
    (∀ i, 0 ≤ w i) → (∀ i, G i i → w i = 0) →
    (∀ j, ∑ i, w i * flag (G j i) ≤ c) → 0 < m → 0 ≤ c →
    m*c < ∑ i, w i → ∃ z, Packing G z ∧ m < ∑ i, z i

theorem packed_by_rescaling : packed_by_rescaling_stmt := by
  intro V inst G w m c pos zero cap hm hc lt
  let b := (c + (∑ i, w i)/m)/2
  have cb : c < b := by
    have q := (lt_div_iff₀ hm).mpr (show c*m < ∑ i, w i by rwa [mul_comm])
    unfold b
    linarith only [q]
  have bp := hc.trans_lt cb
  refine ⟨fun i => w i / b,⟨fun i => div_nonneg (pos i) bp.le, ?_, ?_⟩, ?_⟩
  · intro i h
    change w i / b = 0
    rw [zero i h,zero_div]
  · intro j
    calc
      _ = (∑ i, w i * flag (G j i))/b := by
        rw [sum_div]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ 1 := (div_le_one bp).mpr ((cap j).trans cb.le)
  rw [← sum_div,lt_div_iff₀ bp]
  unfold b
  have H : m * ((∑ i, w i)/m) = ∑ i, w i := by field_simp
  linarith only [H,lt]

def primal_from_max_stmt : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : V → V → Prop) (m : ℝ),
    0 < m → (∀ z, Packing G z → ∑ i, z i ≤ m) →
    ∃ y, Cover G y ∧ ∑ j, y j = m

theorem primal_from_max : primal_from_max_stmt := by
  intro V inst ne G m hm maxPack
  obtain ⟨p,opt⟩ := least_shortfall G (1/m)
  let w := gapAt G (1/m) p.p
  have wp (i : V) : 0 ≤ w i := le_max_right _ _
  have qp (i : V) : 0 ≤ price G p.p i := obs_pos G p i
  have zero (i : V) (h : G i i) : w i = 0 := by
    simp only [w,gapAt,demand,if_pos h]
    exact max_eq_right (sub_nonpos.mpr (qp i))
  have good (i : V) (h : ¬ G i i) : 1/m ≤ price G p.p i := by
    by_contra! miss
    let c := ∑ k, w k * price G p.p k
    have nn : 0 ≤ c := sum_nonneg (fun k _ => mul_nonneg (wp _) (qp _))
    have bound (k : V) : m*(w k * price G p.p k) ≤ w k := by
      by_cases lo : price G p.p k < 1/m
      · have hh := (lt_div_iff₀ hm).mp lo
        linarith only [mul_le_mul_of_nonneg_left hh.le (wp k)]
      by_cases self : G k k
      · simp [zero k self]
      have e : w k = 0 := by
        simp only [w,gapAt,demand,if_neg self]
        exact max_eq_right (sub_nonpos.mpr (le_of_not_gt lo))
      simp [e]
    have wi : 0 < w i := by
      simp only [w,gapAt,demand,if_neg h]
      exact lt_of_lt_of_le (sub_pos.mpr miss) (le_max_left _ _)
    have lt : m*c < ∑ k, w k := by
      unfold c
      rw [mul_sum]
      apply sum_lt_sum (fun k _ => bound k)
      refine ⟨i,mem_univ _,?_⟩
      linarith only [mul_lt_mul_of_pos_left ((lt_div_iff₀ hm).mp miss) wi]
    obtain ⟨z,hz,t⟩ := packed_by_rescaling V G w m c wp zero
      (supporting_row V G _ p opt) hm nn lt
    exact t.not_ge (maxPack z hz)
  refine ⟨fun j => m*p.p j,⟨fun j => mul_nonneg hm.le (p.pos _), ?_⟩,?_⟩
  · intro i hi
    calc
      _ ≤ price G p.p i*m := (div_le_iff₀ hm).mp (good i hi)
      _ = _ := by
        unfold price
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring
  rw [← mul_sum,p.mass,mul_one]

def Fractional {V : Type} [Fintype V] (G : V → V → Prop) (m : ℝ) :=
  (∃ y, Cover G y ∧ ∑ j, y j = m) ∧
  (∃ z, Packing G z ∧ ∑ i, z i = m) ∧
  (∀ y, Cover G y → m ≤ ∑ j, y j) ∧
  (∀ z, Packing G z → ∑ i, z i ≤ m)

def fractional_value_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop), Weak G →
    ∃! m, 1 ≤ m ∧ m ≤ size V ∧ Fractional G m

theorem fractional_value : fractional_value_stmt := by
  intro V inst G weak
  haveI : Nonempty V := ⟨weak.2.choose⟩
  obtain ⟨z,hz,lo,hi,maxPack⟩ := best_pack V G weak
  obtain ⟨y,hy,e⟩ := primal_from_max V G _ (zero_lt_one.trans_le lo) maxPack
  refine ⟨_,⟨lo,hi,⟨y,hy,e⟩,⟨z,hz,rfl⟩,fun u hu => dual_bound V G u z hu hz,
    maxPack⟩,?_⟩
  intro n hn
  exact le_antisymm ((hn.2.2.2.2.1 y hy).trans_eq e) (hn.2.2.2.2.2 z hz)

def AttainedUpper {V : Type} [Fintype V] (G : V → V → Prop) (T : ℕ) (b : ℝ) :=
  ∃ π : Strategy V, ∀ xs : List (V → ℝ), xs.length = T →
    (∀ x ∈ xs, Legal x) → ∀ i, regret G π i xs 0 ≤ b

def AdverseLower {V : Type} [Fintype V] (G : V → V → Prop) (T : ℕ) (b : ℝ) :=
  ∀ π : Strategy V, ∃ xs : List (V → ℝ), xs.length = T ∧
    (∀ x ∈ xs, Legal x) ∧ ∃ i, b ≤ regret G π i xs 0

/-- Both estimates at the optimum of the same graph, for all horizons. -/
def universal_sandwich_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop), Weak G →
    ∃ m, Fractional G m ∧ 1 ≤ m ∧ m ≤ size V ∧
      ∀ T : ℕ, 1 ≤ T →
      AttainedUpper G T (min (T:ℝ) (66*cubeScale (logBudget (size V) m) T +
        34*Real.sqrt (size V)*Real.sqrt T)) ∧
      ∀ a : ℕ, 2 ≤ a → size V ≤ m*(a:ℝ)^a →
        AdverseLower G T (min (T:ℝ) (cubeScale (lowerCharge m a) T) / 256)

theorem universal_sandwich : universal_sandwich_stmt := by
  intro V inst G weak
  haveI : Nonempty V := ⟨weak.2.choose⟩
  obtain ⟨m,⟨lo,hi,frac⟩,_⟩ := fractional_value V G weak
  obtain ⟨y,hy,ey⟩ := frac.1
  obtain ⟨z,hz,ez⟩ := frac.2.1
  refine ⟨m,frac,lo,hi,?_⟩
  intro T ht
  refine ⟨universal_upper V G y m weak.1 hy ey (zero_lt_one.trans_le lo) hi T,?_⟩
  intro a ha ratio π
  obtain ⟨xs,e,x,i,h⟩ := universal_lower V G z m a weak hz ez lo ha ratio T ht π
  exact ⟨xs,e,x,i,by linarith only [h]⟩

/-! Convert a fractional cover into a set of observing actions. -/

section Integral
variable {A : Type} [Fintype A]

lemma cover_by_hit (G : A → A → Prop) (b : Finset A)
    (hit : ∀ i, ¬ G i i → ∃ j ∈ b, G j i) : Cover G (mark b) := by
  refine ⟨fun _ => (flag_range _).1,?_⟩
  intro i hi
  obtain ⟨j,hj,e⟩ := hit i hi
  have g := single_le_sum (s := univ) (f := fun k => mark b k*flag (G k i))
    (fun k _ => mul_nonneg (flag_range _).1 (flag_range _).1) (mem_univ j)
  simpa only [mark,flag,if_pos hj,if_pos e,mul_one] using g


def exposure (G : A → A → Prop) (y : A → ℝ) (hy : Cover G y)
    (t : ℝ) (ht : 0 ≤ t) : Rates A where
  p j := 1 - Real.exp (-t*y j)
  pos j := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ht) (hy.1 j)))
  cap _ := sub_le_self _ (Real.exp_pos _).le

def missed (G : A → A → Prop) (b : A → Bool) : Finset A :=
  univ.filter (fun i => ¬ G i i ∧ crowded (fun j k => G k j) b i = 0)

def fixedRows (G : A → A → Prop) (vis : Visible G) (b : A → Bool) : Finset A :=
  univ.filter (fun i => b i = true) ∪ (missed G b).image (sendTo G vis)

def repair_draws_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (vis : Visible G) (b : V → Bool),
    Cover G (mark (fixedRows G vis b)) ∧
    ((fixedRows G vis b).card : ℝ) ≤ (∑ j, bit b j) + ∑ i, mark (missed G b) i

theorem repair_draws : repair_draws_stmt := by
  intro V inst G vis b
  constructor
  · apply cover_by_hit
    intro i hi
    by_cases seen : ∃ k, b k = true ∧ G k i
    · obtain ⟨k,hk,e⟩ := seen
      exact ⟨k,mem_union_left _ (mem_filter.mpr ⟨mem_univ k,hk⟩),e⟩
    have m : i ∈ missed G b := by
      simp [missed,hi,crowded]
      exact fun {x} a h => seen ⟨x,a,h⟩
    exact ⟨_,mem_union_right _ (mem_image_of_mem (sendTo G vis) m),
      Classical.choose_spec (vis i)⟩
  have n : (fixedRows G vis b).card ≤
      (univ.filter fun j => b j = true).card + (missed G b).card :=
    (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)
  have hb : (∑ j, bit b j) = ((univ.filter fun j => b j = true).card : ℝ) := by
    rw [← mark_mass]
    exact sum_congr rfl (fun i _ => by simp [bit,mark])
  rw [hb,mark_mass]
  exact_mod_cast n

def miss_probability_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (y : V → ℝ)
    (hy : Cover G y) (t : ℝ) (ht : 0 ≤ t) (i : V),
    E (tosses (exposure G y hy t ht)) (fun b => mark (missed G b) i) ≤
      flag (¬ G i i) * Real.exp (-t)

theorem miss_probability : miss_probability_stmt := by
  intro V inst G y hy t ht i
  let r := exposure G y hy t ht
  let R := fun j k => G k j
  by_cases hi : G i i
  · simp [E,mark,missed,flag,hi]
  have iden (b : V → Bool) : mark (missed G b) i = (0:ℝ)^crowded R b i := by
    by_cases a : crowded R b i = 0
    · simp [mark,flag,missed,hi,show crowded (fun j k => G k j) b i = 0 from a,R]
    have off : i ∉ missed G b := fun h => a (mem_filter.mp h).2.2
    simp [mark,flag,off,zero_pow a]
  have eq (j : V) : 1 + (0-1)*(r.p j*flag (R i j)) =
      Real.exp (-t * (y j * flag (G j i))) := by
    by_cases h : G j i <;> simp [R,r,exposure,flag,h]
  simp_rw [iden]
  rw [load_moment V R r i 0]
  simp_rw [eq]
  rw [← Real.exp_sum, ← mul_sum, show flag (¬ G i i) = 1 by simp [flag,hi],one_mul]
  apply Real.exp_le_exp.mpr
  simpa using mul_le_mul_of_nonpos_left (hy.2 i hi) (neg_nonpos.mpr ht)
end Integral

def numTargets {V : Type} [Fintype V] (G : V → V → Prop) := ∑ i, flag (¬ G i i)

def repair_price_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (_vis : Visible G)
    (y : V → ℝ) (_hy : Cover G y) (t : ℝ) (_ht : 0 ≤ t),
    ∃ S : Finset V, Cover G (mark S) ∧
      (S.card : ℝ) ≤ t*(∑ j, y j) + numTargets G * Real.exp (-t)

theorem repair_price : repair_price_stmt := by
  intro V inst G vis y hy t ht
  let r := exposure G y hy t ht
  let p := tosses r
  let f (b : V → Bool) := ((fixedRows G vis b).card : ℝ)
  have priceBound : E p f ≤ t*(∑ j, y j) + numTargets G * Real.exp (-t) := by
    apply (E_mono p (fun b => (repair_draws V G vis b).2)).trans
    rw [E_add, E_sum p (fun j b => bit b j), E_sum p (fun i b => mark (missed G b) i)]
    unfold numTargets
    rw [mul_sum,sum_mul]
    refine add_le_add (sum_le_sum ?_) (sum_le_sum (fun i _ =>
      miss_probability V G y hy t ht i))
    intro j _
    rw [coin_mean V r j]
    change 1 - Real.exp (-t*y j) ≤ t*y j
    linarith only [Real.add_one_le_exp (-t*y j)]
  obtain ⟨b,_,h⟩ := exists_min_image univ f univ_nonempty
  have u := E_mono p (x := fun _ => f b) (y := f) (fun a => h a (mem_univ _))
  rw [E_const] at u
  exact ⟨_,(repair_draws V G vis b).1,u.trans priceBound⟩

def target_size_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (m : ℝ), Visible G →
    Fractional G m → m ≤ numTargets G ∧ numTargets G ≤ size V

theorem target_size : target_size_stmt := by
  intro V inst G m vis frac
  obtain ⟨z,hz,e⟩ := frac.2.1
  constructor
  · rw [← e]
    apply sum_le_sum
    intro i _
    by_cases h : G i i
    · simp [flag,h,hz.2.1 i h]
    simpa [flag,h] using packing_entry G vis hz i
  calc
    _ ≤ ∑ _ : V, (1:ℝ) := sum_le_sum (fun i _ => (flag_range _).2)
    _ = _ := by simp [size]

def exact_rounding_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (m : ℝ), Visible G →
    Fractional G m → 0 < m → ∃ S : Finset V, Cover G (mark S) ∧
      (S.card : ℝ) ≤ logBudget (numTargets G) m

theorem exact_rounding : exact_rounding_stmt := by
  intro V inst G m vis frac hm
  obtain ⟨y,hy,e⟩ := frac.1
  have mn := (target_size V G m vis frac).1
  have hp := hm.trans_le mn
  have logpos := Real.log_nonneg ((one_le_div hm).mpr mn)
  obtain ⟨S,hS,b⟩ := repair_price V G vis y hy _ logpos
  refine ⟨S,hS,b.trans_eq ?_⟩
  have val : numTargets G * (m/numTargets G) = m := by field_simp
  rw [e,Real.exp_neg,Real.exp_log (div_pos hp hm),inv_div,val]
  unfold logBudget
  ring

def IntegerCost {V : Type} [Fintype V] (G : V → V → Prop) (d : ℕ) :=
  (∃ S : Finset V, Cover G (mark S) ∧ S.card = d) ∧
  ∀ S : Finset V, Cover G (mark S) → d ≤ S.card

def integer_value_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (m : ℝ), Visible G →
    Fractional G m → 0 < m →
    ∃ d, IntegerCost G d ∧ m ≤ (d:ℝ) ∧ (d:ℝ) ≤ logBudget (numTargets G) m ∧
      (d:ℝ) ≤ size V

theorem integer_value : integer_value_stmt := by
  intro V inst G m vis frac hm
  obtain ⟨S,hS,b⟩ := exact_rounding V G m vis frac hm
  let c := univ.filter (fun a : Finset V => Cover G (mark a))
  have mem (a : Finset V) : a ∈ c ↔ Cover G (mark a) := by simp [c]
  obtain ⟨a,ha,h⟩ := exists_min_image c Finset.card ⟨S,(mem S).mpr hS⟩
  have cov := (mem a).mp ha
  refine ⟨a.card,⟨⟨a,cov,rfl⟩,fun B hb => h B ((mem B).mpr hb)⟩,?_,?_,?_⟩
  · rw [← mark_mass]
    exact frac.2.2.1 _ cov
  · exact (Nat.cast_le.mpr (h S ((mem S).mpr hS))).trans b
  unfold size
  exact_mod_cast card_le_univ a

def integerFloor (k d : ℝ) := max 1 (d/(2*(1+Real.log (k/d))))

def invert_rounding_stmt : Prop :=
  ∀ k m d : ℝ, 1 ≤ m → m ≤ d → d ≤ k → d ≤ logBudget k m →
    integerFloor k d ≤ m

theorem invert_rounding : invert_rounding_stmt := by
  intro k m d lo md dk r
  have mp := zero_lt_one.trans_le lo
  have dp := mp.trans_le md
  have kp := dp.trans_le dk
  have lp := Real.log_nonneg ((one_le_div dp).mpr dk)
  have log2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have l : Real.log (d/m) ≤ d/m/2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < d/m/2 by positivity)
    rw [Real.log_div (div_pos dp mp).ne' (by norm_num)] at h
    linarith only [h,log2]
  have eq : Real.log (k/m) = Real.log (k/d) + Real.log (d/m) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  unfold logBudget at r
  rw [eq] at r
  refine max_le lo ((div_le_iff₀ (by positivity)).mpr ?_)
  have e : m*(d/m) = d := by field_simp
  linarith only [r,mul_le_mul_of_nonneg_left l mp.le,e]

def budget_mono_stmt : Prop :=
  ∀ k m d : ℝ, 0 < m → m ≤ d → d ≤ k → logBudget k m ≤ logBudget k d

theorem budget_mono : budget_mono_stmt := by
  intro k m d mp md dk
  have dp := mp.trans_le md
  have kp := dp.trans_le dk
  have e : Real.log (k/m) = Real.log (k/d) + Real.log (d/m) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos dp mp)) mp.le
  have lp := Real.log_nonneg ((one_le_div dp).mpr dk)
  have h : m*(d/m) = d := by field_simp
  unfold logBudget
  rw [e]
  linarith only [h,u,mul_le_mul_of_nonneg_right md lp]

def cube_mono_stmt : Prop :=
  ∀ a b t : ℝ, 0 ≤ a → a ≤ b → cubeScale a t ≤ cubeScale b t

theorem cube_mono : cube_mono_stmt := by
  intro a b t ha h
  exact Real.rpow_le_rpow (mul_nonneg ha (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (by positivity)

def integer_sandwich_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop), Weak G →
    ∃ d, IntegerCost G d ∧ 1 ≤ (d:ℝ) ∧ (d:ℝ) ≤ size V ∧
    ∀ T : ℕ, 1 ≤ T →
    AttainedUpper G T (min (T:ℝ) (66*cubeScale (logBudget (size V) d) T +
      34*Real.sqrt (size V)*Real.sqrt T)) ∧
    ∀ a : ℕ, 2 ≤ a → size V ≤ integerFloor (size V) d*(a:ℝ)^a →
      AdverseLower G T (min (T:ℝ) (cubeScale (lowerCharge (integerFloor (size V) d) a) T) / 256)

theorem integer_sandwich : integer_sandwich_stmt := by
  intro V inst G weak
  obtain ⟨m,frac,lo,hi,bounds⟩ := universal_sandwich V G weak
  have mp := zero_lt_one.trans_le lo
  obtain ⟨d,cost,md,db,dk⟩ := integer_value V G m weak.1 frac mp
  obtain ⟨mn,nk⟩ := target_size V G m weak.1 frac
  have mk : (d:ℝ) ≤ logBudget (size V) m := by
    apply db.trans
    unfold logBudget
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.log_le_log (div_pos (mp.trans_le mn) mp) (div_le_div_of_nonneg_right nk mp.le))) mp.le
  have b := invert_rounding _ m d lo md dk mk
  refine ⟨d,cost,lo.trans md,dk,?_⟩
  intro T ht
  obtain ⟨⟨π,h⟩,l⟩ := bounds T ht
  constructor
  · refine ⟨π,?_⟩
    intro xs len ok i
    have c := cube_mono _ _ T (mp.le.trans (budget_controls _ _ mp hi).1)
      (budget_mono _ _ _ mp md dk)
    exact (h xs len ok i).trans (min_le_min le_rfl
      (add_le_add (mul_le_mul_of_nonneg_left c (by norm_num)) le_rfl))
  intro a ha ratio π
  obtain ⟨xs,len,ok,i,bad⟩ := l a ha
    (ratio.trans (mul_le_mul_of_nonneg_right b (by positivity))) π
  have one : 1 ≤ integerFloor (size V) d := le_max_left _ _
  have bp := zero_lt_one.trans_le one
  have n : 0 ≤ lowerCharge (integerFloor (size V) d) a := by
    have hlog := Real.log_nonneg one
    unfold lowerCharge
    positivity
  have u : lowerCharge (integerFloor (size V) d) a ≤ lowerCharge m a :=
    add_le_add (add_le_add (div_le_div_of_nonneg_right b (by positivity)) le_rfl)
      (Real.log_le_log bp b)
  exact ⟨xs,len,ok,i,(div_le_div_of_nonneg_right
    (min_le_min le_rfl (cube_mono _ _ T n u)) (by norm_num)).trans bad⟩

/-! Simultaneous tests. The actions may display just a few members of
a block and may touch many blocks at once. Use one step of a quadratic
potential for each request, with the same null observation process. -/

section BlockMoments
variable {A : Type} [Fintype A]

def massOn (B : Finset A) (x : A → ℝ) := ∑ i ∈ B, x i
def energyOn (B : Finset A) (x : A → ℝ) := ∑ i ∈ B, x i^2
def grow (x : A → ℝ) (δ : ℝ) (b : A → Bool) (i : A) := x i * weightAt i (-δ) b
def factor (δ : ℝ) := 1+4*δ^2

def pair_growth_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (x : V → ℝ) δ i j,
    E (signs V) (fun b => grow x δ b i * grow x δ b j) =
      x i*x j + if j = i then 4*δ^2*x i^2 else 0

theorem pair_growth : pair_growth_stmt := by
  intro V inst x δ i j
  have iden : (fun b => grow x δ b i * grow x δ b j) =
      fun b => x i*x j + (-2*δ*x i*x j) * signAt i b +
        (-2*δ*x i*x j) * signAt j b + (4*δ^2*x i*x j)*(signAt i b * signAt j b) := by
    funext b
    unfold grow weightAt
    ring
  rw [iden,E_add,E_add,E_add,E_const,E_mul,E_mul,E_mul,sign_center,sign_center]
  by_cases h : j = i
  · subst j
    have t : (fun b => signAt i b * signAt i b) = fun _ => (1:ℝ) := by
      funext b
      rw [← sq,sign_square]
    rw [t,E_const,if_pos rfl]
    ring
  have t := sign_cancel V i (signAt j) (fun b => by simp [signAt,toggle,h])
  rw [t,if_neg h]
  ring

def mass_growth_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (B : Finset V) (x : V → ℝ) δ,
    E (signs V) (fun b => massOn B (grow x δ b)) = massOn B x ∧
    E (signs V) (fun b => energyOn B (grow x δ b)) = factor δ * energyOn B x ∧
    E (signs V) (fun b => (massOn B (grow x δ b))^2) =
      (massOn B x)^2 + 4*δ^2*energyOn B x

theorem mass_growth : mass_growth_stmt := by
  intro V inst B x δ
  let d := signs V
  let y := grow x δ
  constructor
  · unfold massOn
    rw [E_elem d B (fun i b => y b i)]
    apply sum_congr rfl
    intro i _
    change E d (fun b => x i * (1+2*(-δ)*signAt i b)) = _
    rw [E_mul,E_add,E_const,E_mul,sign_center]
    ring
  constructor
  · unfold energyOn
    rw [E_elem d B (fun i b => y b i ^ 2),mul_sum]
    apply sum_congr rfl
    intro i _
    have t := pair_growth V x δ i i
    rw [if_pos rfl] at t
    simp only [y,d,sq,factor]
    rw [t]
    ring
  have first (b : V → Bool) :
      (massOn B (y b))^2 = ∑ i ∈ B, ∑ j ∈ B, y b i * y b j := by
    unfold massOn
    rw [sq,sum_mul]
    exact sum_congr rfl (fun _ _ => mul_sum _ _ _)
  have row (i : V) (hi : i ∈ B) :
      E d (fun b => ∑ j ∈ B, y b i * y b j) = x i * massOn B x + 4*δ^2*x i^2 := by
    rw [E_elem d B (fun j b => y b i*y b j)]
    rw [sum_congr rfl (fun j (_ : j ∈ B) => pair_growth V x δ i j),sum_add_distrib]
    simp [hi,massOn,mul_sum]
  change E d (fun b => (massOn B (y b))^2) = _
  simp_rw [first]
  rw [E_elem d B (fun i b => ∑ j ∈ B, y b i*y b j)]
  rw [sum_congr rfl row, sum_add_distrib, ← sum_mul, ← mul_sum]
  change massOn B x * massOn B x + 4*δ^2*energyOn B x = _
  rw [sq (massOn B x)]

def budget (s c δ : ℝ) (u : ℕ) (B : Finset A) (x : A → ℝ) :=
  5*s^2/4 - c*u + (massOn B x-s)^2 + (2*factor δ^u-1)*energyOn B x

def budget_step_stmt : Prop :=
  ∀ (V : Type) [Fintype V] s c δ (u : ℕ) (B : Finset V) (x : V → ℝ),
    E (signs V) (fun b => budget s c δ u B (grow x δ b)) =
      budget s c δ (u+1) B x + c

theorem budget_step : budget_step_stmt := by
  intro V inst s c δ u B x
  obtain ⟨m,v,w⟩ := mass_growth V B x δ
  have h (b : V → Bool) :
      (massOn B (grow x δ b)-s)^2 = (massOn B (grow x δ b))^2 -
        2*s*massOn B (grow x δ b) + s^2 := by ring
  unfold budget
  simp_rw [h]
  rw [E_add,E_add,E_const,E_add,E_sub,E_mul,E_const,E_mul,m,v,w,Nat.cast_succ,pow_succ]
  unfold factor
  ring

end BlockMoments

section BlockPotential
variable {A : Type} [Fintype A]

def reaches (G : A → A → Prop) (B : Finset A) (j : A) := ∃ i ∈ B, G j i

def requests (G : A → A → Prop) (π : Strategy A) (S B : Finset A) :=
  tally G π (challenge S) (signs A) (fun j => flag (reaches G B j))

def successes (G : A → A → Prop) (π : Strategy A) (S : Finset A) (δ : ℝ) (i : A) :=
  tally G π (challenge S) (spike i (-δ)) (fun j => flag (j=i))

def score (G : A → A → Prop) (π : Strategy A) (S B : Finset A)
    (δ : ℝ) (T : ℕ) (L x : A → ℝ) := ∑ i ∈ B, x i * successes G π S δ i T L

omit [Fintype A] in
lemma energy_nn (B : Finset A) (x : A → ℝ) :
    0 ≤ energyOn B x := sum_nonneg (fun _ _ => sq_nonneg _)

omit [Fintype A] in
lemma budget_min (s c δ : ℝ) (u : ℕ) (B : Finset A) (x : A → ℝ) (h : c*u ≤ s^2) :
    s^2/4 + energyOn B x ≤ budget s c δ u B x := by
  have one : 1 ≤ factor δ := by unfold factor; nlinarith
  have q : 1 ≤ 2*factor δ^u-1 := by linarith only [one_le_pow₀ one (n := u)]
  unfold budget
  linarith only [h,sq_nonneg (massOn B x-s),mul_le_mul_of_nonneg_right q (energy_nn B x)]

def score_step_bound_stmt : Prop :=
  ∀ (V : Type) (s c δ : ℝ) (u : ℕ) (B : Finset V) (x : V → ℝ), c*u ≤ s^2 →
    ∀ j, s * (∑ i ∈ B, x i * flag (j=i)) ≤ budget s c δ u B x

theorem score_step_bound : score_step_bound_stmt := by
  intro V s c δ u B x h j
  apply le_trans _ (budget_min s c δ u B x h)
  by_cases e : j ∈ B
  · have q : x j^2 ≤ energyOn B x :=
      single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) e
    have t : (∑ i ∈ B, x i*flag (j=i)) = x j := by simp [flag,e]
    rw [t]
    nlinarith only [q,sq_nonneg (s/2-x j)]
  have z : (∑ i ∈ B, x i*flag (j=i)) = 0 := by simp [flag,e]
  rw [z,mul_zero]
  exact add_nonneg (by positivity) (energy_nn _ _)

def score_ceiling_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V) (S B : Finset V)
    (s c δ : ℝ) T L x, 0 ≤ s → (∀ i, 0 ≤ x i) →
    s * score G π S B δ T L x ≤ T * budget s c δ 0 B x

theorem score_ceiling : score_ceiling_stmt := by
  intro V inst G π S B s c δ T L x hs hx
  have bound (i : V) : successes G π S δ i T L ≤ T := by
    have h := tally_le G π (challenge S) (spike i (-δ)) (fun j => (flag_range (j=i)).2) T L
    rwa [tally_const,mul_one] at h
  have m : score G π S B δ T L x ≤ massOn B x * T := by
    unfold massOn
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (hx i)
  have p : s*massOn B x ≤ budget s c δ 0 B x := by
    simp only [budget,Nat.cast_zero,mul_zero,pow_zero]
    nlinarith only [energy_nn B x,sq_nonneg (massOn B x-3*s/2)]
  exact (mul_le_mul_of_nonneg_left m hs).trans (by
    rw [← mul_assoc,mul_comm _ (T:ℝ)]
    exact mul_le_mul_of_nonneg_left p (by positivity))

def score_step_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    (S B : Finset V) δ T L x,
    score G π S B δ (T+1) L x = E (π.play L) (fun j =>
      (∑ i ∈ B, x i * flag (j=i)) +
      ∑ i ∈ B, x i * E (spike i (-δ))
        (fun b => successes G π S δ i T (nextState G π (challenge S) L j b)))

theorem score_step : score_step_stmt := by
  intro V inst G π S B δ T L x
  rw [E_add, E_elem _ B (fun i j => x i * flag (j=i)),
      E_elem _ B (fun i j => x i * E (spike i (-δ))
        (fun b => successes G π S δ i T (nextState G π (challenge S) L j b))),
      ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by simp only [successes,tally,E_add,E_mul,mul_add])

end BlockPotential

section BlockUpdates
variable {A : Type} [Fintype A]

def reweight (G : A → A → Prop) (B : Finset A) (j : A)
    (x : A → ℝ) (δ : ℝ) (b : A → Bool) : A → ℝ :=
  if reaches G B j then grow x δ b else x

omit [Fintype A] in
lemma reweight_nn (G : A → A → Prop) (B : Finset A) (j : A)
    (x : A → ℝ) (δ : ℝ) (b : A → Bool)
    (hx : ∀ i, 0 ≤ x i) (lo : 0 ≤ δ) (hi : δ ≤ 1/4) (i : A) :
    0 ≤ reweight G B j x δ b i := by
  unfold reweight
  split
  · exact mul_nonneg (hx i) (le_trans (by norm_num) (weight_floor i
      (show -1/4 ≤ -δ by linarith) (by linarith) b))
  exact hx i

def block_reweight_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    (S B : Finset V) (δ : ℝ), 0 ≤ δ → δ ≤ 1/4 → ∀ T L j x,
    (∑ i ∈ B, x i * E (spike i (-δ))
      (fun b => successes G π S δ i T (nextState G π (challenge S) L j b))) =
    E (signs V) (fun b => score G π S B δ T (nextState G π (challenge S) L j b)
      (reweight G B j x δ b))

theorem block_reweight : block_reweight_stmt := by
  intro V inst G π S B δ lo hi T L j x
  let f (i : V) (b : V → Bool) := successes G π S δ i T (nextState G π (challenge S) L j b)
  have a : -1/4 ≤ -δ := by linarith
  have z : -δ ≤ 1/4 := by linarith
  unfold score
  rw [E_elem _ B (fun i b => reweight G B j x δ b i * f i b)]
  apply sum_congr rfl
  intro i mem
  change x i * E (spike i (-δ)) (f i) = _
  rw [spike,dif_pos ⟨a,z⟩]
  by_cases h : reaches G B j
  · rw [tilt_E, ← E_mul]
    exact congrArg (E _) (funext (fun b => by simp only [reweight,if_pos h,grow,bias,mul_assoc]))
  have blind : ¬G j i := fun e => h ⟨i,mem,e⟩
  have same := unchanged_mean V i (-δ) a z (f i) fun b => by
    unfold f
    rw [blind_next V G π S i j blind]
  rw [same]
  simp only [reweight,if_neg h,E_mul]

def block_transition_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (B : Finset V) (j : V)
    s c δ (u : ℕ) x,
    let b := if reaches G B j then u else u+1
    E (signs V) (fun z => budget s c δ b B (reweight G B j x δ z)) =
      budget s c δ (u+1) B x + c * flag (reaches G B j)

theorem block_transition : block_transition_stmt := by
  intro V inst G B j s c δ u x b
  by_cases h : reaches G B j
  · simp only [b,reweight,flag,if_pos h,mul_one]
    exact budget_step V s c δ u B x
  simp only [b,reweight,flag,if_neg h,mul_zero,add_zero,E_const]

def block_next_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    (S B : Finset V) (s c δ : ℝ), 0 ≤ c → 0 ≤ δ → δ ≤ 1/4 →
    ∀ T : ℕ, (∀ L x (u : ℕ), (∀ i, 0 ≤ x i) → c*u ≤ s^2 →
      s * score G π S B δ T L x ≤
        T * (budget s c δ u B x + c * requests G π S B T L)) →
    ∀ L x (u : ℕ), (∀ i, 0 ≤ x i) → c*(u+1:ℕ) ≤ s^2 →
    ∀ j, s * (∑ i ∈ B, x i * E (spike i (-δ))
      (fun b => successes G π S δ i T (nextState G π (challenge S) L j b))) ≤
    T * (budget s c δ (u+1) B x + c * (flag (reaches G B j) +
      E (signs V) (fun b => requests G π S B T (nextState G π (challenge S) L j b))))

theorem block_next : block_next_stmt := by
  intro V inst G π S B s c δ hc lo hi T ih L x u hx hu j
  let b := if reaches G B j then u else u+1
  have q : b ≤ u+1 := by unfold b; split <;> omega
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr q) hc
  let next := nextState G π (challenge S) L j
  let w := reweight G B j x δ
  have tr := E_mono (signs V) fun z => ih (next z) (w z) b
    (reweight_nn G B j x δ z hx lo hi) (h.trans hu)
  rw [E_mul,E_mul,E_add,E_mul] at tr
  have t : E (signs V) (fun z => budget s c δ b B (w z)) =
      budget s c δ (u+1) B x + c * flag (reaches G B j) :=
    block_transition V G B j s c δ u x
  rw [t] at tr
  rw [block_reweight V G π S B δ lo hi,mul_add c,← add_assoc]
  exact tr

end BlockUpdates

def simultaneous_test_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    (S B : Finset V) (s c δ : ℝ), 0 ≤ s → 0 ≤ c → 0 ≤ δ → δ ≤ 1/4 →
    ∀ (T : ℕ) L x (u : ℕ), (∀ i, 0 ≤ x i) → c*u ≤ s^2 →
      s * score G π S B δ T L x ≤ T * (budget s c δ u B x + c * requests G π S B T L)

theorem simultaneous_test : simultaneous_test_stmt := by
  intro V inst G π S B s c δ hs hc lo hi T
  induction T with
  | zero => intro L x u _ _; simp [score,successes,tally]
  | succ T ih =>
    intro L x u hx hu
    have nn (n : ℕ) (w : V → ℝ) : 0 ≤ requests G π S B n w :=
      tally_nn _ _ _ _ (fun _ => (flag_range _).1) _ _
    cases u with
    | zero =>
      apply (score_ceiling V G π S B s c δ _ L x hs hx).trans
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hc (nn _ _))) (by positivity)
    | succ u =>
      let next := nextState G π (challenge S) L
      let H (j : V) := flag (reaches G B j) +
        E (signs V) (fun b => requests G π S B T (next j b))
      let P := budget s c δ (u+1) B x
      let f (j : V) := (∑ i ∈ B, x i * flag (j=i)) +
        ∑ i ∈ B, x i * E (spike i (-δ))
          (fun b => successes G π S δ i T (next j b))
      have pointwise (j : V) : s*f j ≤ ((T:ℝ)+1) * (P+c*H j) := by
        have h : 0 ≤ H j := add_nonneg (flag_range _).1 (E_nn _ (fun _ => nn _ _))
        have t := score_step_bound V s c δ (u+1) B x hu j
        have r := block_next V G π S B s c δ hc lo hi T ih L x u hx hu j
        change s * (∑ i ∈ B, x i * E (spike i (-δ))
          (fun b => successes G π S δ i T (next j b))) ≤ T * (P+c*H j) at r
        change s * (∑ i ∈ B, x i * flag (j=i)) ≤ P at t
        unfold f
        linarith only [r,t,mul_nonneg hc h]
      have main := E_mono (π.play L) pointwise
      rw [E_mul,E_mul,E_add (π.play L) (fun _ => P) (fun j => c*H j),E_const,E_mul _ c] at main
      rw [score_step,Nat.cast_succ]
      have e : requests G π S B (T+1) L = E (π.play L) H := by
        unfold requests
        rw [tally]
        rfl
      rw [e]
      exact main

def unit_budget_stmt : Prop :=
  ∀ (V : Type) (B : Finset V) s c δ (u : ℕ),
    (B.card:ℝ) = s → 0 ≤ s → c*u = s^2 → 8*factor δ^u ≤ s →
    budget s c δ u B (fun _ => 1) ≤ s^2/2

theorem unit_budget : unit_budget_stmt := by
  intro V B s c δ u e hs eq small
  have h : massOn B (fun _ => 1) = s := by simp [massOn,e]
  have q : energyOn B (fun _ => 1) = s := by simp [energyOn,e]
  rw [budget,h,q,eq]
  linarith only [hs,mul_le_mul_of_nonneg_right small hs]

def request_forcing_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V) (S B : Finset V)
    s (u : ℕ) (T : ℕ) R (δ : ℝ), B ⊆ S → (B.card:ℝ) = s →
    0 < s → 0 < (u:ℝ) → 8*factor δ^u ≤ s → 0 < (T:ℝ) →
    Caps G π T R → 0 < δ → δ ≤ 1/4 → 4*R ≤ δ*T →
    (u:ℝ) ≤ 4*requests G π S B T 0

theorem request_forcing : request_forcing_stmt := by
  intro V inst G π S B s u T R δ sub e hs hu small ht cap lo hi low
  let c : ℝ := s^2/u
  have cf : c*(u:ℝ) = s^2 := div_mul_cancel₀ _ hu.ne'
  have cp : 0 < c := div_pos (by positivity) hu
  have t := simultaneous_test V G π S B s c δ hs.le cp.le lo.le hi T 0
    (fun _ => 1) u (fun _ => zero_le_one) cf.le
  have h := unit_budget V B s c δ u e hs.le cf small
  have success : s*(3*(T:ℝ)/4) ≤ score G π S B δ T 0 (fun _ => 1) := by
    have l (i) (mem : i ∈ B) : 3*(T:ℝ)/4 ≤ (1:ℝ)*successes G π S δ i T 0 := by
      have g := (negative_test V G π S i T R δ (sub mem) cap lo.le hi).2
      apply le_of_mul_le_mul_left _ lo
      change δ*((T:ℝ)-successes G π S δ i T 0) ≤ R at g
      linarith only [low,g]
    have a := sum_le_sum (s := B) l
    rw [sum_const,nsmul_eq_mul,e] at a
    exact a
  apply le_of_mul_le_mul_left _ (mul_pos ht cp)
  have m := mul_le_mul_of_nonneg_left success hs.le
  linarith only [m,t,congrArg (fun k => (T:ℝ)*k) cf,mul_le_mul_of_nonneg_left h ht.le]

def request_threshold_stmt : Prop :=
  ∀ s δ : ℝ, 64 ≤ s → 0 < δ → δ ≤ 1/4 →
    ∃ u : ℕ, 0 < (u:ℝ) ∧ Real.log s ≤ 16*δ^2*u ∧ 8*factor δ^u ≤ s

theorem request_threshold : request_threshold_stmt := by
  intro s δ hs lo hi
  have sp : 0 < s := by linarith
  have le : 1 ≤ Real.log s := by
    have h := Real.log_le_log (show (0:ℝ) < 2*2 by norm_num)
      (show 2*2 ≤ s by linarith)
    rw [Real.log_mul (by norm_num) (by norm_num)] at h
    linarith only [h,logtwo]
  have lp := zero_lt_one.trans_le le
  let x := Real.log s/(16*δ^2)
  let u := ⌈x⌉₊
  have xp : 0 < x := by unfold x; positivity
  have xu : x ≤ (u:ℝ) := Nat.le_ceil x
  have ux : (u:ℝ) < x+1 := Nat.ceil_lt_add_one xp.le
  refine ⟨u,xp.trans_le xu,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp xu
  have e : x * (16*δ^2) = Real.log s := by unfold x; field_simp
  have t : 2*((u:ℝ)*(4*δ^2)) ≤ Real.log s := by
    have b : 16*δ^2 ≤ 1 := by nlinarith
    linarith only [b,le,e,mul_le_mul_of_nonneg_right ux.le (sq_nonneg δ)]
  have c : (factor δ^u)^2 ≤ s := by
    have nn : 0 ≤ factor δ := by unfold factor; positivity
    have ub : factor δ ≤ Real.exp (4*δ^2) := by
      unfold factor
      rw [add_comm]
      exact Real.add_one_le_exp _
    calc
      _ ≤ (Real.exp (4*δ^2)^u)^2 := pow_le_pow_left₀ (pow_nonneg nn _)
        (pow_le_pow_left₀ nn ub _) _
      _ = Real.exp (2*((u:ℝ)*(4*δ^2))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      _ ≤ Real.exp (Real.log s) := Real.exp_le_exp.mpr t
      _ = s := Real.exp_log sp
  by_contra! bad
  have q : 0 < 8*factor δ^u+s := by linarith
  linarith only [c,mul_le_mul_of_nonneg_right hs sp.le,mul_pos (sub_pos.mpr bad) q]

def local_block_bound_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V) (S B : Finset V)
    (T : ℕ) R (δ : ℝ), B ⊆ S → 64 ≤ B.card → 0 < (T:ℝ) →
    Caps G π T R → 0 < δ → δ ≤ 1/4 → 4*R ≤ δ*T →
    Real.log B.card ≤ 64*δ^2*requests G π S B T 0

theorem local_block_bound : local_block_bound_stmt := by
  intro V inst G π S B T R δ sub large ht cap lo hi low
  have h : (64:ℝ) ≤ B.card := by exact_mod_cast large
  obtain ⟨u,pos,price,cond⟩ := request_threshold _ δ h lo hi
  have hr := request_forcing V G π S B _ u T R δ sub rfl (by linarith only [h])
    pos cond ht cap lo hi low
  linarith only [price,mul_le_mul_of_nonneg_left hr (sq_nonneg δ)]

/-- The sets B may overlap. The fee assigned to a probe is the total
weight of the blocks it meets, not the number of displayed coordinates. -/
def FeePacking {A I : Type} [Fintype I] (G : A → A → Prop)
    (S : Finset A) (B : I → Finset A) (w : I → ℝ) :=
  Independent G S ∧ (∀ i, B i ⊆ S) ∧ (∀ i, 64 ≤ (B i).card) ∧ (∀ i, 0 ≤ w i) ∧
    ∀ j, ∑ i, w i * flag (reaches G (B i) j) ≤ 1

def blockPrice {A I : Type} [Fintype I] (B : I → Finset A) (w : I → ℝ) :=
  ∑ i, w i * Real.log (B i).card

def request_budget_stmt : Prop :=
  ∀ (V I : Type) [Fintype V] [Fintype I] (G : V → V → Prop) (π : Strategy V)
    S (B : I → Finset V) w, FeePacking G S B w → ∀ T,
    ∑ i, w i * requests G π S (B i) T 0 ≤ outside G π S (signs V) T

theorem request_budget : request_budget_stmt := by
  intro V I fv fi G π S B w pack T
  have unit (j : V) : ∑ i, w i * flag (reaches G (B i) j) ≤ flag (j ∉ S) := by
    by_cases hj : j ∈ S
    · have h (i : I) : ¬reaches G (B i) j :=
        fun ⟨k,hk,e⟩ => pack.1 j hj k (pack.2.1 i hk) e
      simp [flag,h,hj]
    simpa [flag,hj] using pack.2.2.2.2 j
  let d := signs V
  let f := fun i j => w i * flag (reaches G (B i) j)
  have e (n : ℕ) (L : V → ℝ) :
      tally G π (challenge S) d (fun j => ∑ i, f i j) n L =
        ∑ i, tally G π (challenge S) d (f i) n L := by
    induction n generalizing L with
    | zero => simp [tally]
    | succ n ih =>
      let h := fun i j b => tally G π (challenge S) d (f i) n
        (nextState G π (challenge S) L j b)
      have t (j) : E d (fun b => ∑ i, h i j b) = ∑ i, E d (h i j) :=
        E_sum d (fun i => h i j)
      simp only [tally,ih,E_add,sum_add_distrib]
      rw [E_sum _ f]
      congr 1
      change E (π.play L) (fun j => E d (fun b => ∑ i, h i j b)) =
        ∑ i, E (π.play L) (fun j => E d (h i j))
      simp_rw [t]
      exact E_sum _ (fun i j => E d (h i j))
  have h := tally_le G π (challenge S) d unit T 0
  rw [e] at h
  simp only [f,tally_mul] at h
  exact h

def block_obstruction_stmt : Prop :=
  ∀ (V I : Type) [Fintype V] [Fintype I] (G : V → V → Prop) (π : Strategy V)
    S (B : I → Finset V) w, FeePacking G S B w → 0 < blockPrice B w → ∀ (T : ℕ) R (δ : ℝ),
    0 < (T:ℝ) → Caps G π T R → 0 < δ → δ ≤ 1/4 → 4*R ≤ δ*T →
    blockPrice B w ≤ 128*δ^2*R

theorem block_obstruction : block_obstruction_stmt := by
  intro V I fv fi G π S B w pack positive T R δ ht cap lo hi low
  have g : blockPrice B w ≤ 64*δ^2*∑ i, w i*requests G π S (B i) T 0 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm (64*δ^2)]
    exact mul_le_mul_of_nonneg_left (local_block_bound V G π S _ T R δ
      (pack.2.1 i) (pack.2.2.1 i) ht cap lo hi low) (pack.2.2.2.1 i)
  have e : outside G π S (signs V) T ≤ 2*R := by
    by_cases empty : S = ∅
    · have absent (i : I) : False := by
        have b := card_le_card (pack.2.1 i)
        rw [empty,card_empty] at b
        have t := pack.2.2.1 i
        omega
      have h : blockPrice B w = 0 := sum_eq_zero (fun i _ => (absent i).elim)
      exact (positive.ne' h).elim
    obtain ⟨i,m⟩ := nonempty_iff_ne_empty.mpr empty
    have r := (negative_test V G π S i T R 0 m cap le_rfl (by norm_num)).1
    rwa [neg_zero,zero_spike] at r
  have b := (request_budget V I G π S B w pack T).trans e
  linarith only [g,mul_le_mul_of_nonneg_left b (sq_nonneg δ)]

def block_lower_stmt : Prop :=
  ∀ (V I : Type) [Fintype V] [Fintype I] (G : V → V → Prop) S
    (B : I → Finset V) w, FeePacking G S B w → 0 < blockPrice B w →
    ∀ T : ℕ, 1 ≤ T → AdverseLower G T
      (min (T:ℝ) (cubeScale (blockPrice B w) T)/64)

theorem block_lower : block_lower_stmt := by
  intro V I fv fi G S B w pack d T ht π
  have t : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  obtain ⟨δ,pos,hi,price,eq⟩ := testing_scale _ _ d t
  by_contra! no
  have cap : Caps G π T (δ*T/4) := by
    intro xs len ok i
    linarith only [no xs len ok i,eq]
  have h := block_obstruction V I G π S B w pack d T _ δ t cap pos hi (by linarith)
  linarith only [price,h,d]

/-! Individual graphs. A likelihood freezes at its own cap. The row
barrier is multilinear even after weighting a particular candidate:
remove its factor from the product before multiplying by its likelihood.
This gives a direct finite-history proof without optional stopping. -/

section CappedSigns
variable {A : Type} [Fintype A]

def tested (G : A → A → Prop) (B x : A → ℝ) (j i : A) :=
  x i < B i ∧ G j i

def evolve (G : A → A → Prop) (B x : A → ℝ) (j : A) (δ : ℝ)
    (b : A → Bool) (i : A) : ℝ :=
  if tested G B x j i then x i * weightAt i (-δ) b else x i

def lineTest (r : Finset A) (t : ℝ) (z x : A → ℝ) :=
  ∏ i ∈ r, (1+t*z i*x i)

def rowAlarm (r : Finset A) (t : ℝ) (z x : A → ℝ) (i : A) :=
  x i * lineTest (r.erase i) t z x

def alarm (R : Finset (Finset A)) (t : ℝ) (z x : A → ℝ) (i : A) :=
  Real.exp (-(2*t)) * ∑ r ∈ R, rowAlarm r t z x i

omit [Fintype A] in
lemma blind_evolve (G : A → A → Prop) B x j δ (i k : A) (h : k ≠ i) b :
    evolve G B x j δ (toggle i b) k = evolve G B x j δ b k := by
  simp [evolve,weightAt,signAt,toggle,h]

omit [Fintype A] in
lemma blind_line (G : A → A → Prop) B x j δ (r : Finset A) t z i (h : i ∉ r) b :
    lineTest r t z (evolve G B x j δ (toggle i b)) =
      lineTest r t z (evolve G B x j δ b) := by
  apply prod_congr rfl
  intro k hk
  rw [blind_evolve G B x j δ i k (by rintro rfl; exact h hk)]

def capped_average_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) B x j δ (i : V)
    (f : (V → Bool) → ℝ), (∀ b, f (toggle i b) = f b) →
    E (signs V) (fun b => evolve G B x j δ b i * f b) = x i * E (signs V) f

theorem capped_average : capped_average_stmt := by
  intro V inst G B x j δ i f h
  by_cases e : tested G B x j i
  · have eq : (fun b => evolve G B x j δ b i * f b) =
        fun b => x i * f b + (-2*δ*x i)*(signAt i b*f b) := by
      funext b
      rw [evolve,if_pos e,weightAt]
      ring
    rw [eq,E_add,E_mul,E_mul,sign_cancel V i f h,mul_zero,add_zero]
  simp only [evolve,if_neg e,E_mul]

def line_mean_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) B x j δ (r : Finset V) t z,
    E (signs V) (fun b => lineTest r t z (evolve G B x j δ b)) = lineTest r t z x

theorem line_mean : line_mean_stmt := by
  intro V inst G B x j δ r t z
  induction r using Finset.induction_on with
  | empty => simp [lineTest,E_const]
  | @insert i r h ih =>
    let y := evolve G B x j δ
    let f (b : V → Bool) := lineTest r t z (y b)
    have l (v : V → ℝ) :
        lineTest (insert i r) t z v =
          lineTest r t z v + (t*z i) * (v i * lineTest r t z v) := by
      rw [lineTest,prod_insert h]
      unfold lineTest
      ring
    have b := capped_average V G B x j δ i f (blind_line G B x j δ r t z i h)
    simp_rw [l]
    rw [E_add,E_mul,b]
    change E (signs V) f + t*z i*(x i*E (signs V) f) = _
    change E (signs V) f = _ at ih
    rw [ih]

def alarm_mean_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) B x j δ R t z i,
    E (signs V) (fun b => alarm R t z (evolve G B x j δ b) i) = alarm R t z x i

theorem alarm_mean : alarm_mean_stmt := by
  intro V inst G B x j δ R t z i
  unfold alarm
  rw [E_mul,E_elem _ R (fun r b => rowAlarm r t z (evolve G B x j δ b) i)]
  congr 1
  apply sum_congr rfl
  intro r _
  unfold rowAlarm
  rw [capped_average V G B x j δ i _
    (blind_line G B x j δ _ t z i (notMem_erase _ _)),line_mean]

end CappedSigns

section RowEstimates
variable {A : Type} [Fintype A]

def barrierMass (S : Finset A) (w : A → ℝ) := ∑ i ∈ S, w i

structure BarrierPack (G : A → A → Prop) (S : Finset A)
    (R : Finset (Finset A)) (t : ℝ) (B z w : A → ℝ) : Prop where
  free : Independent G S
  rows : ∀ j, S.filter (G j) ∈ R
  count : 16 * (R.card:ℝ) ≤ Real.exp t
  rate : 1 ≤ t
  cap : ∀ i, 1 ≤ B i
  nn : ∀ i, 0 ≤ z i
  packed : ∀ r ∈ R, (∑ i ∈ r, z i) ≤ 1
  small : ∀ i, t * z i * (3/2 * B i) ≤ 1
  weight : ∀ i ∈ S, 0 ≤ w i
  low : ∀ i ∈ S, w i * B i ≤ 1
  high : ∀ i ∈ S, w i ≤ z i * Real.log (B i)
  mass : 2 * (1 + ∑ i ∈ S, z i) ≤ barrierMass S w

def BoundedLR (B x : A → ℝ) := ∀ i, 0 < x i ∧ x i ≤ 3/2 * B i
def SafeRows (R : Finset (Finset A)) (z x : A → ℝ) :=
  ∀ r ∈ R, (∑ i ∈ r, z i*x i) ≤ 6

def capped_step_stmt : Prop :=
  ∀ (V : Type) (G : V → V → Prop) B x j δ, BoundedLR B x → 0 ≤ δ → δ ≤ 1/4 →
    ∀ b, BoundedLR B (evolve G B x j δ b)

theorem capped_step : capped_step_stmt := by
  intro V G B x j δ hx lo hi b i
  unfold evolve
  split
  · next h =>
    have a : 1/2 ≤ weightAt i (-δ) b ∧ weightAt i (-δ) b ≤ 3/2 := by
      unfold weightAt signAt
      split <;> constructor <;> linarith
    have p := (hx i).1
    have q : 0 < weightAt i (-δ) b := by linarith only [a.1]
    refine ⟨mul_pos p q,?_⟩
    rw [mul_comm]
    exact mul_le_mul a.2 h.1.le p.le (by norm_num)
  exact hx i

def short_log_stmt : Prop := ∀ a : ℝ, 0 ≤ a → a ≤ 1 → Real.exp (a/2) ≤ 1+a

theorem short_log : short_log_stmt := by
  intro a lo hi
  have p : 0 < 1+a := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at h
  rw [← Real.exp_log p]
  apply Real.exp_le_exp.mpr
  have v := mul_le_mul_of_nonneg_right h p.le
  rw [sub_mul,inv_mul_cancel₀ p.ne'] at v
  apply le_of_mul_le_mul_right _ p
  nlinarith only [v,mul_nonneg lo (sub_nonneg.mpr hi)]

def line_floor_stmt : Prop :=
  ∀ (V : Type) (r : Finset V) t (z x : V → ℝ),
    (∀ i, 0 ≤ t*z i*x i) → (∀ i, t*z i*x i ≤ 1) →
    4 ≤ (∑ i ∈ r, z i*x i) → 1 ≤ t → Real.exp (2*t) ≤ lineTest r t z x

theorem line_floor : line_floor_stmt := by
  intro V r t z x lo hi large rate
  calc
    _ ≤ Real.exp (∑ i ∈ r, t*z i*x i/2) := by
      apply Real.exp_le_exp.mpr
      simp_rw [mul_assoc t, ← sum_div, ← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left large (show 0 ≤ t by linarith)]
    _ ≤ _ := by
      rw [Real.exp_sum]
      exact prod_le_prod (fun _ _ => (Real.exp_pos _).le)
        (fun i _ => short_log _ (lo i) (hi i))

omit [Fintype A] in
lemma line_initial (r : Finset A) (t : ℝ) (z : A → ℝ) (i : A)
    (rate : 1 ≤ t) (nn : ∀ k, 0 ≤ z k) (packed : (∑ k ∈ r, z k) ≤ 1) :
    rowAlarm r t z (fun _ => 1) i ≤ Real.exp t := by
  have h : 0 ≤ t := by linarith
  simp only [rowAlarm,lineTest,one_mul,mul_one]
  calc
    _ ≤ ∏ k ∈ r.erase i, Real.exp (t*z k) := by
      apply Finset.prod_le_prod
      · exact fun k _ => add_nonneg zero_le_one (mul_nonneg h (nn k))
      intro k _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ Real.exp t := by
      rw [← Real.exp_sum, ← mul_sum]
      apply Real.exp_le_exp.mpr
      have a := sum_le_sum_of_subset_of_nonneg (erase_subset i r) (fun k _ _ => nn k)
      linarith only [mul_le_mul_of_nonneg_left (a.trans packed) h]

def alarm_initial_stmt : Prop :=
  ∀ (V : Type) (G : V → V → Prop) S R t B z w, BarrierPack G S R t B z w →
    ∀ i, alarm R t z (fun _ => 1) i ≤ 1/16

theorem alarm_initial : alarm_initial_stmt := by
  intro V G S R t B z w p i
  have s := sum_le_sum (s := R) fun r hr => line_initial r t z i p.rate p.nn (p.packed r hr)
  rw [sum_const,nsmul_eq_mul] at s
  rw [alarm,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),two_mul,Real.exp_add]
  linarith only [s,mul_le_mul_of_nonneg_right p.count (Real.exp_pos t).le]

omit [Fintype A] in
lemma safe_product {G : A → A → Prop} {S R t B z w}
    (p : BarrierPack G S R t B z w) {x} (hx : BoundedLR B x) (r : Finset A) (i : A) :
    0 ≤ rowAlarm r t z x i := by
  have a : 0 ≤ t := le_trans zero_le_one p.rate
  exact mul_nonneg (hx i).1.le (prod_nonneg (fun k _ => add_nonneg zero_le_one
    (mul_nonneg (mul_nonneg a (p.nn k)) (hx k).1.le)))

def alarm_floor_stmt : Prop :=
  ∀ (V : Type) (G : V → V → Prop) S R t B z w, BarrierPack G S R t B z w →
    ∀ x, BoundedLR B x → ¬SafeRows R z x → ∀ i, x i ≤ alarm R t z x i

theorem alarm_floor : alarm_floor_stmt := by
  intro V G S R t B z w p x hx bad i
  unfold SafeRows at bad
  push Not at bad
  obtain ⟨r,m,h⟩ := bad
  have a := le_trans zero_le_one p.rate
  have u (k : V) : 0 ≤ t*z k*x k :=
    mul_nonneg (mul_nonneg a (p.nn k)) (hx k).1.le
  have v (k : V) : t*z k*x k ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hx k).2 (mul_nonneg a (p.nn k))).trans (p.small k)
  have q : 4 ≤ ∑ k ∈ r.erase i, z k*x k := by
    by_cases hi : i ∈ r
    · have eq := sum_erase_add _ (fun k => z k*x k) hi
      have cap := mul_le_mul_of_nonneg_right p.rate (mul_nonneg (p.nn i) (hx i).1.le)
      linarith only [eq,h,cap,v i]
    rw [erase_eq_of_notMem hi]
    linarith only [h]
  rw [alarm,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _),mul_comm]
  apply le_trans _ (single_le_sum (f := fun b => rowAlarm b t z x i)
    (fun k _ => safe_product p hx k i) m)
  exact mul_le_mul_of_nonneg_left (line_floor V _ t z x u v q p.rate) (hx i).1.le

end RowEstimates

def infoCost (x : ℝ) := 1 + x * Real.log x

lemma info_nn {x : ℝ} (h : 0 < x) : 0 ≤ infoCost x := by
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at a
  have k := mul_le_mul_of_nonneg_right a h.le
  rw [sub_mul,inv_mul_cancel₀ h.ne'] at k
  unfold infoCost
  linarith only [h,k]

def scalar_info_stmt : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y →
    infoCost (x*y) ≤ infoCost x +
      (x*Real.log x+x)*(y-1) + x*(y-1)^2

theorem scalar_info : scalar_info_stmt := by
  intro x y a b
  unfold infoCost
  rw [Real.log_mul a.ne' b.ne']
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos b) (mul_pos a b).le]

def info_drift_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) B x j δ,
    0 ≤ δ → δ ≤ 1/4 → ∀ i, 0 < x i →
    E (signs V) (fun b => infoCost (evolve G B x j δ b i)) ≤
      infoCost (x i) + 4*δ^2 * (x i*flag (G j i))

theorem info_drift : info_drift_stmt := by
  intro V inst G B x j δ lo hi i h
  by_cases e : tested G B x j i
  · have m (b : V → Bool) :
        infoCost (evolve G B x j δ b i) ≤
          infoCost (x i) + (-2*δ*(x i*Real.log (x i)+x i)) * signAt i b + 4*δ^2*x i := by
      rw [evolve,if_pos e]
      apply le_trans (scalar_info _ _ h (lt_of_lt_of_le (by norm_num)
        (weight_floor i (by linarith) (by linarith) b)))
      rw [weightAt,add_sub_cancel_left,mul_pow,sign_square]
      exact le_of_eq (by ring)
    have k := E_mono (signs V) m
    rw [E_add,E_add,E_const,E_mul,sign_center,E_const] at k
    simpa only [flag,if_pos e.2,mul_zero,add_zero,mul_one] using k
  simp only [evolve,if_neg e,E_const]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg h.le (flag_range _).1))

section AlarmBill
variable {A : Type} [Fintype A]

def stake (R : Finset (Finset A)) (t : ℝ) (z w x : A → ℝ) (i : A) :=
  z i * infoCost (x i) + w i * alarm R t z x i

def insurance (S : Finset A) (R : Finset (Finset A)) (t : ℝ) (z w x : A → ℝ) :=
  1 + ∑ i ∈ S, stake R t z w x i

def inside (B x : A → ℝ) (j i : A) :=
  if x i < B i then flag (j=i) else 1

omit [Fintype A] in
lemma stake_floor {G : A → A → Prop} {S R t B z w}
    (p : BarrierPack G S R t B z w) {x} (hx : BoundedLR B x) (i : A) (m : i ∈ S) :
    z i * infoCost (x i) ≤ stake R t z w x i :=
  le_add_of_nonneg_right (mul_nonneg (p.weight i m)
    (mul_nonneg (Real.exp_pos _).le (sum_nonneg (fun r _ => safe_product p hx r i))))

def insured_now_stmt : Prop :=
  ∀ (V : Type) (G : V → V → Prop) S R t B z w, BarrierPack G S R t B z w →
    ∀ x, BoundedLR B x → ∀ j,
    (∑ i ∈ S, w i*x i*inside B x j i) ≤ insurance S R t z w x

theorem insured_now : insured_now_stmt := by
  intro V G S R t B z w p x hx j
  have term (i : V) (m : i ∈ S) :
      w i*x i*inside B x j i ≤ flag (j=i) + stake R t z w x i := by
    apply le_trans _ (add_le_add le_rfl (stake_floor p hx i m))
    rw [inside]
    split
    · next u =>
      have a := (mul_le_mul_of_nonneg_left u.le (p.weight i m)).trans (p.low i m)
      exact (mul_le_of_le_one_left (flag_range _).1 a).trans
        (le_add_of_nonneg_right (mul_nonneg (p.nn i) (info_nn (hx i).1)))
    · next u =>
      have b := Real.log_le_log (lt_of_lt_of_le zero_lt_one (p.cap i)) (not_lt.mp u)
      have h := (p.high i m).trans (mul_le_mul_of_nonneg_left b (p.nn i))
      have a := mul_le_mul_of_nonneg_right h (hx i).1.le
      unfold infoCost
      linarith only [a,p.nn i,(flag_range (j=i)).1]
  have c : (∑ i ∈ S, flag (j=i)) ≤ 1 := by
    by_cases m : j ∈ S <;> simp [flag,m]
  have k := sum_le_sum term
  rw [sum_add_distrib] at k
  exact k.trans (add_le_add c le_rfl)

def insured_failure_stmt : Prop :=
  ∀ (V : Type) (G : V → V → Prop) S R t B z w, BarrierPack G S R t B z w →
    ∀ x, BoundedLR B x → ¬SafeRows R z x → (∑ i ∈ S, w i*x i) ≤ insurance S R t z w x

theorem insured_failure : insured_failure_stmt := by
  intro V G S R t B z w p x hx bad
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply sum_le_sum
  intro i m
  have a := alarm_floor V G S R t B z w p x hx bad i
  exact (mul_le_mul_of_nonneg_left a (p.weight i m)).trans
    (le_add_of_nonneg_left (mul_nonneg (p.nn i) (info_nn (hx i).1)))

def insured_start_stmt : Prop :=
  ∀ (V : Type) (G : V → V → Prop) S R t B z w, BarrierPack G S R t B z w →
    0 < barrierMass S w ∧ insurance S R t z w (fun _ => 1) ≤ 9/16*barrierMass S w

theorem insured_start : insured_start_stmt := by
  intro V G S R t B z w p
  have h (i : V) (m : i ∈ S) :
      stake R t z w (fun _ => 1) i ≤ z i + 1/16 * w i := by
    have a := alarm_initial V G S R t B z w p i
    simp only [stake,infoCost,Real.log_one,mul_zero,add_zero,mul_one]
    rw [mul_comm (1/16:ℝ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left a (p.weight i m))
  have a := sum_le_sum h
  rw [sum_add_distrib,← mul_sum] at a
  have b := p.mass
  have nn := sum_nonneg (s := S) fun i _ => p.nn i
  unfold insurance barrierMass
  unfold barrierMass at b
  constructor <;> linarith only [a,b,nn]

def safe_row_cost_stmt : Prop :=
  ∀ (V : Type) (G : V → V → Prop) S R t B z w, BarrierPack G S R t B z w →
    ∀ x, BoundedLR B x → SafeRows R z x → ∀ j,
    (∑ i ∈ S, z i*(x i*flag (G j i))) ≤ 6*flag (j ∉ S)

theorem safe_row_cost : safe_row_cost_stmt := by
  intro V G S R t B z w p x _ safe j
  by_cases a : j ∈ S
  · have h := p.free j a
    have b : (∑ i ∈ S, z i*(x i*flag (G j i))) = 0 := by
      apply sum_eq_zero
      intro i m
      simp [flag,h i m]
    rw [b]
    exact mul_nonneg (by norm_num) (flag_range _).1
  have g := safe _ (p.rows j)
  rw [sum_filter] at g
  simpa [flag,a] using g

def insured_drift_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) S R t B z w,
    BarrierPack G S R t B z w → ∀ x j δ, BoundedLR B x → SafeRows R z x →
    0 ≤ δ → δ ≤ 1/4 →
    E (signs V) (fun b => insurance S R t z w (evolve G B x j δ b)) ≤
      insurance S R t z w x + 24*δ^2 * flag (j ∉ S)

theorem insured_drift : insured_drift_stmt := by
  intro V inst G S R t B z w p x j δ hx safe lo hi
  let y := evolve G B x j δ
  have term (i : V) :
      E (signs V) (fun b => stake R t z w (y b) i) ≤
        stake R t z w x i + 4*δ^2 * (z i*(x i*flag (G j i))) := by
    unfold stake y
    rw [E_add,E_mul,E_mul,alarm_mean]
    linarith only [mul_le_mul_of_nonneg_left
      (info_drift V G B x j δ lo hi i (hx i).1) (p.nn i)]
  have k := sum_le_sum (s := S) fun i _ => term i
  rw [sum_add_distrib,← mul_sum] at k
  have b := safe_row_cost V G S R t B z w p x hx safe j
  unfold insurance
  rw [E_add,E_const,E_elem _ S (fun i b => stake R t z w (y b) i)]
  linarith only [k,mul_le_mul_of_nonneg_left b (sq_nonneg δ)]

end AlarmBill

section CappedTest
variable {A : Type} [Fintype A]

def paidWin (G : A → A → Prop) (π : Strategy A) (S : Finset A) (δ : ℝ)
    (B x : A → ℝ) (i : A) (T : ℕ) (L : A → ℝ) : ℝ :=
  if x i < B i then successes G π S δ i T L else T

def wins (G : A → A → Prop) (π : Strategy A) (S : Finset A) (δ : ℝ)
    (B w x : A → ℝ) (T : ℕ) L :=
  ∑ i ∈ S, w i*x i*paidWin G π S δ B x i T L

def spending (G : A → A → Prop) (π : Strategy A) (S : Finset A) :=
  tally G π (challenge S) (signs A) (fun j => flag (j ∉ S))

lemma spending_nn (G : A → A → Prop) (π : Strategy A) (S : Finset A) T L :
    0 ≤ spending G π S T L := tally_nn _ _ _ _ (fun _ => (flag_range _).1) _ _

lemma win_sandwich (G : A → A → Prop) (π : Strategy A) S δ B x i T L :
    successes G π S δ i T L ≤ paidWin G π S δ B x i T L ∧
      paidWin G π S δ B x i T L ≤ T := by
  have h : successes G π S δ i T L ≤ T := by
    have k := tally_le G π (challenge S) (spike i (-δ)) (fun j => (flag_range (j=i)).2) T L
    rwa [tally_const,mul_one] at k
  unfold paidWin
  split
  · exact ⟨le_rfl,h⟩
  exact ⟨h,le_rfl⟩

def capped_reweight_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    S δ, 0 ≤ δ → δ ≤ 1/4 → ∀ (B x : V → ℝ) i T L j, x i < B i →
    let l := nextState G π (challenge S) L j
    let y := evolve G B x j δ
    x i*E (spike i (-δ)) (fun b => successes G π S δ i T (l b)) =
      E (signs V) (fun b => y b i * successes G π S δ i T (l b))

theorem capped_reweight : capped_reweight_stmt := by
  intro V inst G π S δ lo hi B x i T L j h l y
  let f (b : V → Bool) := successes G π S δ i T (l b)
  have a : -1/4 ≤ -δ := by linarith
  have z : -δ ≤ 1/4 := by linarith
  change x i * E (spike i (-δ)) f = _
  rw [spike,dif_pos ⟨a,z⟩]
  by_cases e : G j i
  · rw [tilt_E, ← E_mul]
    exact congrArg (E _) (funext (fun b => by
      simp only [f,y,evolve,if_pos (show tested G B x j i from ⟨h,e⟩),bias,mul_assoc]))
  have same := unchanged_mean V i (-δ) a z f fun b => by
    unfold f l
    rw [blind_next V G π S i j e]
  rw [same]
  have k : ¬tested G B x j i := fun q => e q.2
  simp only [f,y,evolve,if_neg k,E_mul]

def paid_win_step_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    S δ, 0 ≤ δ → δ ≤ 1/4 → ∀ B x, BoundedLR B x → ∀ i T L,
    let l := nextState G π (challenge S) L
    let y := fun j => evolve G B x j δ
    x i*paidWin G π S δ B x i (T+1) L ≤ E (π.play L) (fun j =>
      x i*inside B x j i + E (signs V) (fun b =>
        y j b i * paidWin G π S δ B (y j b) i T (l j b)))

theorem paid_win_step : paid_win_step_stmt := by
  intro V inst G π S δ lo hi B x hx i T L l y
  by_cases a : x i < B i
  · rw [paidWin,if_pos a,successes,tally,← E_mul]
    apply E_mono
    intro j
    rw [mul_add,inside,if_pos a]
    apply add_le_add le_rfl
    change x i * E (spike i (-δ)) (fun b => successes G π S δ i T (l j b)) ≤ _
    have b := capped_reweight V G π S δ lo hi B x i T L j a
    apply b.le.trans
    apply E_mono
    intro z
    exact mul_le_mul_of_nonneg_left
      (win_sandwich G π S δ B (y j z) i T (l j z)).1
      (capped_step V G B x j δ hx lo hi z i).1.le
  have h (j : V) (b : V → Bool) : y j b i = x i := by
    simp [y,evolve,tested,a]
  simp only [paidWin,inside,h,if_neg a,E_const,Nat.cast_succ]
  exact le_of_eq (by ring)

def wins_step_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    S δ, 0 ≤ δ → δ ≤ 1/4 → ∀ (B w x : V → ℝ), BoundedLR B x →
    (∀ i ∈ S, 0 ≤ w i) → ∀ T L,
    wins G π S δ B w x (T+1) L ≤ E (π.play L) (fun j =>
      (∑ i ∈ S, w i*x i*inside B x j i) + E (signs V) (fun b =>
        wins G π S δ B w (evolve G B x j δ b) T (nextState G π (challenge S) L j b)))

theorem wins_step : wins_step_stmt := by
  intro V inst G π S δ lo hi B w x hx hw T L
  let l := nextState G π (challenge S) L
  let y := fun j => evolve G B x j δ
  let a (i j : V) := w i*x i*inside B x j i
  let f (i j : V) (b : V → Bool) :=
    w i*y j b i*paidWin G π S δ B (y j b) i T (l j b)
  have e (j : V) :
      E (signs V) (fun b => wins G π S δ B w (y j b) T (l j b)) =
        ∑ i ∈ S, E (signs V) (f i j) := E_elem (signs V) S (fun i => f i j)
  change _ ≤ E (π.play L) (fun j =>
    (∑ i ∈ S, a i j) + E (signs V) (fun b => wins G π S δ B w (y j b) T (l j b)))
  simp_rw [e]
  rw [E_add,E_elem _ S a,E_elem _ S (fun i j => E (signs V) (f i j)),← sum_add_distrib]
  apply sum_le_sum
  intro i m
  have u := mul_le_mul_of_nonneg_left (paid_win_step V G π S δ lo hi B x hx i T L) (hw i m)
  simp only [E_add,E_mul,mul_add] at u
  simpa only [a,f,y,l,E_mul,mul_assoc] using u

def wins_unsafe_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    S R t B z w, BarrierPack G S R t B z w → ∀ δ x,
    BoundedLR B x → ¬SafeRows R z x → ∀ T L,
    wins G π S δ B w x T L ≤ T*(insurance S R t z w x + 24*δ^2 * spending G π S T L)

theorem wins_unsafe : wins_unsafe_stmt := by
  intro V inst G π S R t B z w p δ x hx bad T L
  have h := insured_failure V G S R t B z w p x hx bad
  have g : 0 ≤ 24*δ^2 * spending G π S T L :=
    mul_nonneg (by positivity) (spending_nn G π S T L)
  have b := mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_right g))
    (show 0 ≤ (T:ℝ) by positivity)
  apply le_trans _ b
  rw [mul_sum]
  apply sum_le_sum
  intro i m
  rw [mul_comm (T:ℝ)]
  exact mul_le_mul_of_nonneg_left (win_sandwich G π S δ B x i T L).2
    (mul_nonneg (p.weight i m) (hx i).1.le)

def capped_test_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    S R t B z w, BarrierPack G S R t B z w → ∀ δ, 0 ≤ δ → δ ≤ 1/4 →
    ∀ T L x, BoundedLR B x →
    wins G π S δ B w x T L ≤ T*(insurance S R t z w x + 24*δ^2 * spending G π S T L)

theorem capped_test : capped_test_stmt := by
  intro V inst G π S R t B z w p δ lo hi T
  induction T with
  | zero =>
    intro L x _
    simp [wins,paidWin,successes,tally]
  | succ T ih =>
    intro L x hx
    by_cases safe : SafeRows R z x
    case neg => exact wins_unsafe V G π S R t B z w p δ x hx safe _ L
    let l := nextState G π (challenge S) L
    let y := fun j => evolve G B x j δ
    let c := 24*δ^2
    let P := insurance S R t z w x
    let H (j : V) := flag (j ∉ S) + E (signs V) (fun b => spending G π S T (l j b))
    let u (j : V) := (∑ i ∈ S, w i*x i*inside B x j i) +
        E (signs V) (fun b => wins G π S δ B w (y j b) T (l j b))
    have step (j : V) : u j ≤ ((T:ℝ)+1)*(P+c*H j) := by
      have k := E_mono (signs V) fun b =>
        ih (l j b) (y j b) (capped_step V G B x j δ hx lo hi b)
      rw [E_mul,E_add,E_mul] at k
      have a := insured_now V G S R t B z w p x hx j
      have d := insured_drift V G S R t B z w p x j δ hx safe lo hi
      have f := mul_le_mul_of_nonneg_left d (show 0 ≤ (T:ℝ) by positivity)
      have q : 0 ≤ H j := add_nonneg (flag_range _).1
        (E_nn _ (fun _ => spending_nn _ _ _ _ _))
      have h : 0 ≤ c*H j := mul_nonneg (by unfold c; positivity) q
      unfold u H P c y
      unfold H c at h
      unfold y at k
      linarith only [k,a,f,h]
    have main := E_mono (π.play L) step
    rw [E_mul,E_add _ (fun _ => P) (fun j => c*H j),E_const,E_mul _ c] at main
    have e : spending G π S (T+1) L = E (π.play L) H := by
      unfold spending
      rw [tally]
      rfl
    rw [e,Nat.cast_succ]
    exact (wins_step V G π S δ lo hi B w x hx p.weight T L).trans main

end CappedTest

def barrier_charge_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    S R t B z w, BarrierPack G S R t B z w → ∀ (T : ℕ) (r δ : ℝ),
    0 < (T:ℝ) → Caps G π T r → 0 < δ → δ ≤ 1/4 →
    64*δ^3*T ≤ barrierMass S w → δ*T ≤ 8*r

theorem barrier_charge : barrier_charge_stmt := by
  intro V inst G π S R t B z w p T r δ ht cap lo hi small
  by_contra! poor
  let x : V → ℝ := fun _ => 1
  have hx : BoundedLR B x := fun i => ⟨zero_lt_one,by unfold x; linarith only [p.cap i]⟩
  have start := insured_start V G S R t B z w p
  have exists_i : S.Nonempty := by
    by_contra e
    have h := start.1
    simp [barrierMass,not_nonempty_iff_eq_empty.mp e] at h
  obtain ⟨i,m⟩ := exists_i
  have pay : spending G π S T 0 ≤ 2*r := by
    have k := (negative_test V G π S i T r 0 m cap le_rfl (by norm_num)).1
    rwa [neg_zero,zero_spike] at k
  have test := capped_test V G π S R t B z w p δ lo.le hi T 0 x hx
  have force (j : V) (mem : j ∈ S) :
      7*(T:ℝ)/8*w j ≤ w j*x j*paidWin G π S δ B x j T 0 := by
    have g := (negative_test V G π S j T r δ mem cap lo.le hi).2
    change δ*((T:ℝ)-successes G π S δ j T 0) ≤ r at g
    have q : 7*(T:ℝ)/8 ≤ paidWin G π S δ B x j T 0 := by
      apply le_trans _ (win_sandwich G π S δ B x j T 0).1
      apply le_of_mul_le_mul_left _ lo
      linarith only [g,poor]
    simp only [x,mul_one]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left q (p.weight j mem)
  have k := sum_le_sum force
  rw [← mul_sum] at k
  have b : 7/8*barrierMass S w ≤ insurance S R t z w x + 24*δ^2 * spending G π S T 0 := by
    apply le_of_mul_le_mul_left _ ht
    apply le_trans _ (k.trans test)
    unfold barrierMass
    exact le_of_eq (by ring)
  have a : insurance S R t z w x ≤ 9/16*barrierMass S w := start.2
  linarith only [a,b,small,start.1,mul_le_mul_of_nonneg_left pay (sq_nonneg δ),
    mul_lt_mul_of_pos_left poor (sq_pos_of_pos lo)]

def capped_lower_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) S R t B z w,
    BarrierPack G S R t B z w → ∀ T : ℕ, 1 ≤ T →
    AdverseLower G T (min (T:ℝ) (cubeScale (barrierMass S w) T)/256)

theorem capped_lower : capped_lower_stmt := by
  intro V inst G S R t B z w p T ht π
  have h := (insured_start V G S R t B z w p).1
  have l : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  obtain ⟨δ,lo,hi,a,eq⟩ := testing_scale _ _ h l
  by_contra! no
  have cap : Caps G π T (δ*T/16) := by
    intro xs len ok i
    linarith only [no xs len ok i,eq]
  have small : 64*δ^3*T ≤ barrierMass S w := by linarith only [h,a]
  have bad := barrier_charge V G π S R t B z w p T _ δ l cap lo hi small
  linarith only [bad,mul_pos lo l]

/-! Comparing the test price with a visible graph packing. -/

def pack_row_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) z, Packing G z →
    ∀ S : Finset V, ∀ j, (∑ i ∈ S, z i * flag (G j i)) ≤ 1

theorem pack_row : pack_row_stmt := by
  intro V inst G z pack S j
  apply le_trans _ (pack.2.2 j)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => mul_nonneg (pack.1 i) (flag_range _).1)

def weighted_listens_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V) S z T,
    Independent G S → Packing G z →
    (∑ i ∈ S, z i * listens G π S (signs V) T i) ≤ outside G π S (signs V) T

theorem weighted_listens : weighted_listens_stmt := by
  intro V inst G π S z T free pack
  have h (j : V) : (∑ i ∈ S, z i*flag (G j i)) ≤ flag (j ∉ S) := by
    by_cases hj : j ∈ S
    · have b : ∀ i ∈ S, z i*flag (G j i) = 0 := fun i m => by simp [flag,free j hj i m]
      rw [sum_eq_zero b]
      exact (flag_range _).1
    simpa [flag,hj] using pack_row V G z pack S j
  have a := tally_le G π (challenge S) (signs V) h T 0
  rw [tally_sum _ _ _ _ S (fun i j => z i * flag (G j i))] at a
  simp only [tally_mul] at a
  exact a

def pack_charge_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V)
    (S : Finset V) z, Weak G → Independent G S → Packing G z →
    ∀ T r δ, Caps G π T r → 0 ≤ δ → δ ≤ 1/4 →
      64*δ^3*T ≤ (∑ i ∈ S, z i) → δ*T ≤ 10*r

theorem pack_charge : pack_charge_stmt := by
  intro V inst G π S z weak free pack T r δ cap lo hi small
  by_cases few : 64*δ^3*T ≤ 1
  · obtain ⟨i,_⟩ := weak.2
    linarith only [witness_lower V G π T r δ weak cap lo hi few,above_zero G π i T r cap]
  have nonempty : S.Nonempty := by
    by_contra h
    apply few
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at small
    exact small.trans zero_le_one
  by_cases a : 2 ≤ ∑ i ∈ S, z i
  case neg =>
    have small' : 64*(δ/2)^3*T ≤ 1 := by linarith only [small,a]
    obtain ⟨i,_⟩ := nonempty
    have g := witness_lower V G π T r (δ/2) weak cap (by positivity) (by linarith) small'
    linarith only [g,above_zero G π i T r cap]
  obtain ⟨i,hi'⟩ := nonempty
  have nn := above_zero G π i T r cap
  have paid := (negative_test V G π S i T r 0 hi' cap le_rfl (by norm_num)).1
  rw [neg_zero,zero_spike] at paid
  let d := signs V
  let M := ∑ i ∈ S, z i
  have charge := (weighted_listens V G π S z T free pack).trans paid
  have guess : (∑ i ∈ S, z i * guesses G π S d T i) ≤ T := by
    apply le_trans _ (guess_mass V G π S d T)
    exact sum_le_sum (fun j _ => mul_le_of_le_one_left
      (guess_nonneg G π S d T j) (packing_entry G weak.1 pack j))
  have step (i : V) (m : i ∈ S) :
      δ/2*(z i*T - z i*guesses G π S d T i) ≤
        z i*r + 32*δ^3*T*(z i*listens G π S d T i) := by
    have h := mul_le_mul_of_nonneg_left (fail_test V G π S i T r δ m cap lo hi) (pack.1 i)
    unfold d
    linarith only [h]
  have tests := sum_le_sum step
  rw [← mul_sum,sum_sub_distrib,← sum_mul,sum_add_distrib,← sum_mul,← mul_sum] at tests
  have q := mul_le_mul_of_nonneg_left charge (show 0 ≤ 32*δ^3*T by positivity)
  have v := mul_le_mul_of_nonneg_left guess lo
  have w := mul_le_mul_of_nonneg_right a (show 0 ≤ δ*T by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < M by unfold M; linarith)
  unfold d at v tests
  unfold M
  linarith only [q,w,v,tests,mul_le_mul_of_nonneg_right small nn,
    mul_nonneg (zero_le_two.trans a) nn]

def clipped (t a : ℝ) := a * (1 + max 0 (Real.log (1/(t*a))))

def EntryPrice (t a B z w : ℝ) :=
    1 ≤ B ∧ 0 ≤ z ∧ z ≤ a ∧ t*z*(3/2*B) ≤ 1 ∧
    0 ≤ w ∧ w*B ≤ 1 ∧ w ≤ z*Real.log B ∧ clipped t a ≤ 2*a+2*w

def entry_price_stmt : Prop :=
  ∀ t a : ℝ, 1 ≤ t → 0 ≤ a → ∃ B z w, EntryPrice t a B z w

theorem entry_price : entry_price_stmt := by
  intro t a rate nn
  have pos : 0 < t := by linarith
  have l : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rcases nn.eq_or_lt with e|h
  · subst a
    exact ⟨1,0,0,by simp [EntryPrice,clipped]⟩
  have q : 0 < t*a := by positivity
  by_cases many : 1 ≤ 2*(t*a)
  · have k := (div_le_iff₀ q).mpr (show 1 ≤ 2*(t*a) from many)
    have r := (Real.log_le_log (by positivity) k).trans l
    have b := max_le (show (0:ℝ) ≤ 1 by norm_num) r
    refine ⟨1,0,0,le_rfl,le_rfl,nn,by simp,le_rfl,by simp,by simp,?_⟩
    unfold clipped
    linarith only [mul_le_mul_of_nonneg_left b nn]
  let u := 1/(2*(t*a))
  let B := Real.sqrt u
  have up : 0 < u := by unfold u; positivity
  have ul : 1 ≤ u := by
    unfold u
    rw [le_div_iff₀ (by positivity)]
    linarith
  have lB : 1 ≤ B := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ul
  have bp : 0 < B := by linarith
  have eq : 2*t*a*B^2 = 1 := by
    change 2*t*a*Real.sqrt u^2 = _
    rw [Real.sq_sqrt up.le]
    unfold u
    field_simp
  have sq : B ≤ B^2 := by nlinarith only [lB]
  have fix : a*B^2 ≤ 1 := by
    linarith only [eq,mul_le_mul_of_nonneg_right rate (show 0 ≤ a*B^2 by positivity)]
  refine ⟨B,a,a*Real.log B,lB,nn,le_rfl,?_,mul_nonneg nn (Real.log_nonneg lB),?_,le_rfl,?_⟩
  · linarith only [eq,mul_le_mul_of_nonneg_left sq q.le]
  · have k : Real.log B ≤ B := by linarith only [Real.log_le_sub_one_of_pos bp]
    linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ a*B by positivity),fix]
  have term : Real.log (1/(t*a)) = Real.log 2 + 2*Real.log B := by
    have e : 1/(t*a) = 2*u := by unfold u; field_simp
    rw [e,Real.log_mul (by norm_num) up.ne']
    unfold B
    rw [Real.log_sqrt up.le]
    ring
  have k : max 0 (Real.log (1/(t*a))) ≤ 1+2*Real.log B := by
    apply max_le
    · linarith only [Real.log_nonneg lB]
    linarith only [term,l]
  unfold clipped
  linarith only [mul_le_mul_of_nonneg_left k nn]

def observedRows {V : Type} [Fintype V] (G : V → V → Prop) (S : Finset V) :=
  univ.image fun j => S.filter (G j)

def pack_price_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) S a t, Independent G S → Packing G a →
    1 ≤ t → 16*((observedRows G S).card:ℝ) ≤ Real.exp t →
    (∑ i ∈ S, clipped t (a i)) ≤ 4 + 6*(∑ i ∈ S, a i) ∨
      ∃ B z w, BarrierPack G S (observedRows G S) t B z w ∧
        (∑ i ∈ S, clipped t (a i)) ≤ 3*barrierMass S w

theorem pack_price : pack_price_stmt := by
  intro V inst G S a t free pack rate count
  choose B z w h using fun i => entry_price t (a i) rate (pack.1 i)
  have small (i : V) : z i ≤ a i := (h i).2.2.1
  have s := sum_le_sum (s := S) fun i _ => (h i).2.2.2.2.2.2.2
  rw [sum_add_distrib,← mul_sum,← mul_sum] at s
  by_cases minor : (∑ i ∈ S, w i) < 2*(1+∑ i ∈ S, a i)
  · left
    linarith only [minor,s]
  right
  have hmass : 2*(1+∑ i ∈ S, z i) ≤ barrierMass S w := by
    unfold barrierMass
    linarith only [minor,sum_le_sum (s := S) (fun i _ => small i)]
  refine ⟨B,z,w,⟨free,?_,count,rate,fun i => (h i).1,
    fun i => (h i).2.1,?_,fun i => (h i).2.2.2.1,
    fun i _ => (h i).2.2.2.2.1,fun i _ => (h i).2.2.2.2.2.1,
    fun i _ => (h i).2.2.2.2.2.2.1,hmass⟩,?_⟩
  · intro j
    exact mem_image_of_mem _ (mem_univ j)
  · intro r hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    apply le_trans (sum_le_sum (s := S.filter (G j)) (fun i _ => small i))
    rw [sum_filter]
    simpa [flag] using pack_row V G a pack S j
  unfold barrierMass
  linarith only [s,minor]

def clipped_test_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (π : Strategy V) S z t,
    Weak G → Independent G S → Packing G z →
    1 ≤ t → 16*((observedRows G S).card:ℝ) ≤ Real.exp t →
    ∀ (T : ℕ) (r δ : ℝ), 0 < (T:ℝ) → Caps G π T r → 0 < δ → δ ≤ 1/4 →
    4096*δ^3*T ≤ (∑ i ∈ S, clipped t (z i)) → δ*T ≤ 10*r

theorem clipped_test : clipped_test_stmt := by
  intro V inst G π S z t weak free pack rate count T r δ ht cap lo hi small
  obtain ⟨i,_⟩ := weak.2
  have nn := above_zero G π i T r cap
  by_cases few : 64*δ^3*T ≤ 1
  · linarith only [witness_lower V G π T r δ weak cap lo.le hi few,nn]
  rcases pack_price V G S z t free pack rate count with h|⟨B,b,w,p,c⟩
  · exact pack_charge V G π S z weak free pack T r δ cap lo.le hi
      (by linarith only [h,small,few])
  have k := barrier_charge V G π S _ t B b w p T r δ ht cap lo hi
    (by linarith only [c,small,few])
  linarith only [k,nn]

def clipped_lower_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) S z t,
    Weak G → Independent G S → Packing G z →
    1 ≤ t → 16*((observedRows G S).card:ℝ) ≤ Real.exp t →
    0 < (∑ i ∈ S, clipped t (z i)) → ∀ T : ℕ, 1 ≤ T →
    AdverseLower G T (min (T:ℝ) (cubeScale (∑ i ∈ S, clipped t (z i)) T)/256)

theorem clipped_lower : clipped_lower_stmt := by
  intro V inst G S z t weak free pack rate count price T ht π
  have l : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  obtain ⟨δ,lo,hi,a,eq⟩ := testing_scale _ _ price l
  by_contra! no
  have cap : Caps G π T (δ*T/16) := by
    intro xs len ok i
    linarith only [no xs len ok i,eq]
  have b := clipped_test V G π S z t weak free pack rate count T _ δ l cap lo hi a
  linarith only [b,mul_pos lo l]

/-! Optimal weighted observation design. The weights are arbitrary
strictly positive numbers on S. Avoid a singular objective on the
simplex by cutting off each denominator below its possible value at
any optimum. -/

section RowDesign
variable {A : Type} [Fintype A]

def designLoss (G : A → A → Prop) (S : Finset A) (w : A → ℝ) (d : Law A) :=
  ∑ i ∈ S, w i / obs G d i

def eligible (G : A → A → Prop) (S : Finset A) (d : Law A) :=
  ∀ i ∈ S, 0 < obs G d i

def design_min_stmt : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : V → V → Prop) (S : Finset V) (w : V → ℝ),
    Visible G → (∀ i ∈ S, 0 < w i) →
    ∃ p : Law V, eligible G S p ∧
      ∀ q : Law V, eligible G S q → designLoss G S w p ≤ designLoss G S w q

theorem design_min : design_min_stmt := by
  intro V inst ne G S w vis pos
  let u := uniform V
  have ok : eligible G S u := by
    intro i _
    obtain ⟨j,e⟩ := vis i
    have a : 0 < size V := lt_of_lt_of_le zero_lt_one (size_bound V)
    exact lt_of_lt_of_le (show 0 < 1/size V by positivity)
      (show 1 / size V ≤ obs G u i from observed G u e)
  let M := designLoss G S w u
  have m : 0 ≤ M := sum_nonneg fun i h => div_nonneg (pos i h).le (ok i h).le
  let b (i : V) := if i ∈ S then w i/(1+M) else 1
  have bp (i : V) : 0 < b i := by
    unfold b
    split
    · next h => exact div_pos (pos i h) (by positivity)
    exact zero_lt_one
  let f (x : V → ℝ) i := w i / max (b i) (price G x i)
  let F := fun x => ∑ i ∈ S, f x i
  have c : Continuous (fun x : V → ℝ => ∑ i, x i) := by fun_prop
  have k : IsCompact (simplex V) :=
    isCompact_Icc.inter_right (isClosed_eq c continuous_const)
  have cf : Continuous F := by
    apply continuous_finset_sum (f := fun i x => f x i) S
    intro i _
    exact continuous_const.div
      (show Continuous (fun x => max (b i) (price G x i)) by unfold price; fun_prop)
      (fun x => (lt_of_lt_of_le (bp i) (le_max_left _ _)).ne')
  obtain ⟨x,hx,opt⟩ := k.exists_isMinOn ⟨_,in_simplex u⟩ cf.continuousOn
  let p : Law V := ⟨x,hx.1.1,hx.2⟩
  have best (q : Law V) (e : eligible G S q) : F x ≤ designLoss G S w q := by
    apply le_trans (opt (in_simplex q))
    exact sum_le_sum fun i hi => div_le_div_of_nonneg_left (pos i hi).le (e i hi)
      (show obs G q i ≤ max (b i) (price G q.p i) from le_max_right _ _)
  have bound (i : V) (h : i ∈ S) : b i < price G x i := by
    by_contra! no
    have single : f x i ≤ M := (single_le_sum (s := S) (f := f x)
      (fun j m => div_nonneg (pos j m).le ((bp j).le.trans (le_max_left _ _))) h).trans (best u ok)
    have hi := pos i h
    have a : f x i = 1+M := by
      unfold f
      rw [max_eq_left no,show b i = w i/(1+M) by simp [b,h]]
      field_simp
    linarith only [single,a]
  refine ⟨p,fun i h => (bp i).trans (bound i h),?_⟩
  intro q e
  apply le_trans _ (best q e)
  exact le_of_eq (sum_congr rfl fun i h => by
    change w i/price G x i = w i/max (b i) (price G x i)
    rw [max_eq_right (bound i h).le])

def reciprocal_step_stmt : Prop :=
  ∀ w q a d : ℝ, 0 < w → 0 < q → q/2 ≤ q-d*a →
    w/(q-d*a) ≤ w/q + d*(w*a/q^2) + d^2*(2*w*a^2/q^3)

theorem reciprocal_step : reciprocal_step_stmt := by
  intro w q a d hw hq e
  have p : 0 < q-d*a := by linarith
  have eq : w/(q-d*a) =
      w/q + d*(w*a/q^2) + d^2*(w*a^2/(q^2*(q-d*a))) := by
    field_simp
    ring
  rw [eq]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ w*a^2*q^2 by positivity)]

def design_direction_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (S : Finset V)
    (w : V → ℝ) (p : Law V), (∀ i ∈ S, 0 < w i) → eligible G S p →
    (∀ q : Law V, eligible G S q → designLoss G S w p ≤ designLoss G S w q) →
    ∀ j, (∑ i ∈ S, w i/(obs G p i)^2 * flag (G j i)) ≤ designLoss G S w p

theorem design_direction : design_direction_stmt := by
  intro V inst G S w p pos ok opt j
  let r := obs G p
  let a (i : V) := r i - flag (G j i)
  let y (i : V) := w i*a i/r i^2
  let b (i : V) := 2*w i*a i^2/r i^3
  have nn : 0 ≤ ∑ i ∈ S, b i := by
    apply sum_nonneg
    intro i h
    have hw := pos i h
    have hr : 0 < r i := ok i h
    unfold b
    positivity
  have g : 0 ≤ ∑ i ∈ S, y i := by
    apply nonneg_direction _ (∑ i ∈ S, b i) nn
    intro t ht tl
    let q := mix p (point j) (t/2) (by positivity) (by linarith)
    have step (i : V) : obs G q i = r i - t/2*a i := by
      unfold q obs
      rw [E_mix,E_point]
      unfold a r obs
      ring
    have lower (i : V) (h : i ∈ S) : r i/2 ≤ r i - t/2*a i := by
      unfold a
      have k : 0 < r i := ok i h
      linarith only [mul_le_mul_of_nonneg_right tl k.le,mul_nonneg ht (flag_range (G j i)).1]
    have qo : eligible G S q := by
      intro i h
      have k : 0 < r i := ok i h
      rw [step]
      exact lt_of_lt_of_le (half_pos k) (lower i h)
    have e (i : V) (h : i ∈ S) :
        w i / obs G q i ≤ w i / r i + t/2*y i + (t/2)^2*b i := by
      rw [step]
      exact reciprocal_step _ _ _ _ (pos i h) (ok i h) (lower i h)
    have u := (opt q qo).trans (sum_le_sum e)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at u
    change (∑ i ∈ S, w i/r i) ≤ _ at u
    linarith only [u]
  have eq (i : V) (h : i ∈ S) :
      y i = w i / obs G p i - w i/(obs G p i)^2 * flag (G j i) := by
    have hp := ok i h
    unfold y a r
    field_simp
  rw [sum_congr rfl eq,sum_sub_distrib] at g
  exact sub_nonneg.mp g

def testSupport (S : Finset A) (z w : A → ℝ) :=
  ∑ i ∈ S, Real.sqrt (z i*w i)

def support_cost_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (S : Finset V) (z w : V → ℝ) (p : Law V),
    (∀ i ∈ S, 0 < w i) → eligible G S p → Packing G z →
    (testSupport S z w)^2 ≤ designLoss G S w p

theorem support_cost : support_cost_stmt := by
  intro V inst G S z w p pos ok pack
  have u : (∑ i ∈ S, z i * obs G p i) ≤ 1 := by
    calc
      _ = ∑ j, p.p j * ∑ i ∈ S, z i * flag (G j i) := by
        simp only [obs,E,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)
      _ ≤ ∑ j, p.p j := sum_le_sum (fun j _ => mul_le_of_le_one_right (p.pos j)
          (pack_row V G z pack S j))
      _ = 1 := p.mass
  let L := testSupport S z w
  have h (i : V) (m : i ∈ S) :
      2*L*Real.sqrt (z i*w i) ≤ w i/obs G p i + L^2*(z i*obs G p i) := by
    have e := ok i m
    apply le_of_mul_le_mul_right _ e
    have b := Real.sq_sqrt (mul_nonneg (pack.1 i) (pos i m).le)
    rw [add_mul,div_mul_cancel₀ _ e.ne']
    have a := sq_nonneg (Real.sqrt (z i*w i)-L*z i*obs G p i)
    by_cases j : z i = 0
    · simp [j,(pos i m).le]
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (pack.1 i) (Ne.symm j))
    linarith only [a,b]
  have a := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,← mul_sum] at a
  change 2*L*L ≤ designLoss G S w p + _ at a
  change L^2 ≤ _
  linarith only [a,mul_le_mul_of_nonneg_left u (sq_nonneg L)]

def design_dual_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (S : Finset V) (w : V → ℝ),
    Visible G → Independent G S → S.Nonempty → (∀ i ∈ S, 0 < w i) →
    ∃ (p : Law V) (z : V → ℝ), eligible G S p ∧ Packing G z ∧
      (∀ i, i ∉ S → z i = 0) ∧ designLoss G S w p = (testSupport S z w)^2 ∧
      (∀ q, eligible G S q → designLoss G S w p ≤ designLoss G S w q) ∧
      (∀ y, Packing G y → (testSupport S y w)^2 ≤ (testSupport S z w)^2)

theorem design_dual : design_dual_stmt := by
  intro V inst G S w vis free non pos
  haveI : Nonempty V := ⟨non.choose⟩
  obtain ⟨p,ok,opt⟩ := design_min V G S w vis pos
  let r := obs G p
  let C := designLoss G S w p
  have cp : 0 < C := sum_pos (fun i h => div_pos (pos i h) (ok i h)) non
  let z := fun i => if i ∈ S then w i/(r i)^2/C else 0
  have pack : Packing G z := by
    refine ⟨?_,?_,?_⟩
    · intro i
      by_cases h : i ∈ S
      · simp only [z,if_pos h]
        exact div_nonneg (div_nonneg (pos i h).le (sq_nonneg _)) cp.le
      simp [z,h]
    · intro i h
      have k : i ∉ S := fun hi => free i hi i hi h
      simp [z,k]
    intro j
    have d := design_direction V G S w p pos ok opt j
    calc
      _ = (∑ i ∈ S, w i/(r i)^2 * flag (G j i))/C := by
        rw [sum_div,show ∑ i ∈ S, w i / r i ^ 2 * flag (G j i) / C =
          ∑ i, if i ∈ S then w i / r i ^ 2 * flag (G j i) / C else 0 by simp]
        apply sum_congr rfl
        intro i _
        by_cases h : i ∈ S
        · simp only [z,if_pos h]
          ring
        simp [z,h]
      _ ≤ 1 := (div_le_one cp).mpr d
  have hit : C = (testSupport S z w)^2 := by
    have eq (i : V) (h : i ∈ S) :
        Real.sqrt C * Real.sqrt (z i*w i) = w i / r i := by
      have e : 0 < r i := ok i h
      rw [← Real.sqrt_mul cp.le, show C*(z i*w i) = (w i / r i)^2 by
        simp only [z,if_pos h]; field_simp]
      exact Real.sqrt_sq (div_pos (pos i h) e).le
    have s := sum_congr rfl eq
    rw [← mul_sum] at s
    change Real.sqrt C * testSupport S z w = C at s
    apply mul_left_cancel₀ cp.ne'
    have a := congrArg (fun q : ℝ => q^2) s
    simp only [mul_pow,Real.sq_sqrt cp.le] at a
    linarith only [a]
  refine ⟨p,z,ok,pack,fun i h => by simp [z,h],hit,opt,?_⟩
  intro y hy
  exact (support_cost V G S y w p pos ok hy).trans_eq hit

end RowDesign

def rateWeight (t D x : ℝ) := x/D*(1+max 0 (Real.log (1/(t*D*x)))+D*x)

def one_support_stmt : Prop :=
  ∀ t D x z : ℝ, 0 < t → 0 < D → 0 < x → 0 ≤ z → z ≤ 1 →
    Real.sqrt (z*rateWeight t D x) ≤ x + clipped t z/D

theorem one_support : one_support_stmt := by
  intro t D x z ht hd hx hn h1
  rcases hn.eq_or_lt with h|hz
  · subst z
    simpa [clipped] using hx.le
  let a := max 0 (Real.log (1/(t*z)))
  let b := max 0 (Real.log (1/(t*D*x)))
  have a0 : 0 ≤ a := le_max_left _ _
  have k : b ≤ a + z/(D*x) := by
    unfold b
    apply max_le
    · exact add_nonneg a0 (by positivity)
    have e : 1/(t*D*x) = 1/(t*z) * (z/(D*x)) := by field_simp
    rw [e,Real.log_mul (by positivity) (by positivity)]
    have m : Real.log (1/(t*z)) ≤ a := le_max_right _ _
    linarith only [m,Real.log_le_sub_one_of_pos (show 0 < z/(D*x) by positivity)]
  have t1 : z*x/D*(1+b) ≤ x*(clipped t z/D) + (z/D)^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl k)
      (show 0 ≤ z*x/D by positivity))
    change z*x/D*(1+(a+z/(D*x))) ≤ x*(z*(1+a)/D)+(z/D)^2
    exact le_of_eq (by field_simp; ring)
  have m : z/D ≤ clipped t z/D := by
    apply div_le_div_of_nonneg_right _ hd.le
    change z ≤ z*(1+a)
    linarith only [mul_nonneg hz.le a0]
  have p := (show 0 ≤ z/D by positivity).trans m
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg hx.le p,?_⟩
  have e : z*rateWeight t D x = z*x/D*(1+b)+z*x^2 := by
    unfold rateWeight b
    field_simp
  rw [e]
  linarith only [t1,pow_le_pow_left₀ (show 0 ≤ z/D by positivity) m 2,
    mul_le_mul_of_nonneg_right h1 (sq_nonneg x),mul_nonneg hx.le p]

def clipped_design_stmt : Prop :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop) (S : Finset V)
    (t D : ℝ) (x : V → ℝ), Visible G → Independent G S → S.Nonempty →
    0 < t → 0 < D → (∀ i ∈ S, 0 < x i) → (∑ i ∈ S, x i) ≤ 2 →
    (∀ z, Packing G z → (∀ i, i ∉ S → z i = 0) → (∑ i ∈ S, clipped t (z i)) ≤ D) →
      ∃ p : Law V, eligible G S p ∧ designLoss G S (fun i => rateWeight t D (x i)) p ≤ 9

theorem clipped_design : clipped_design_stmt := by
  intro V inst G S t D x vis free non ht hd xp mass large
  let w (i : V) := rateWeight t D (x i)
  have pos (i : V) (h : i ∈ S) : 0 < w i := by
    have a := xp i h
    unfold w rateWeight
    exact mul_pos (div_pos a hd)
      (add_pos (add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)) (mul_pos hd a))
  obtain ⟨p,z,op,pack,sub,e,_⟩ := design_dual V G S w vis free non pos
  have b := sum_le_sum (s := S) fun i h =>
    one_support t D (x i) (z i) ht hd (xp i h) (pack.1 i) (packing_entry G vis pack i)
  rw [sum_add_distrib,← sum_div] at b
  have c : testSupport S z w ≤ 3 := by
    change testSupport S z w ≤ _ at b
    linarith only [b,mass,(div_le_one hd).mpr (large z pack sub)]
  have a : 0 ≤ testSupport S z w := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  exact ⟨p,op,e.le.trans ((pow_le_pow_left₀ a c 2).trans (by norm_num))⟩

end

end WeakCover

-- Public statement comparisons and dependency reports.
example : WeakCover.dual_bound_stmt := WeakCover.dual_bound
#print axioms WeakCover.dual_bound
example : WeakCover.row_cap_stmt := WeakCover.row_cap
#print axioms WeakCover.row_cap
example : WeakCover.tight_stmt := WeakCover.tight
#print axioms WeakCover.tight
example : WeakCover.panel_size_stmt := WeakCover.panel_size
#print axioms WeakCover.panel_size
example : WeakCover.panel_weak_stmt := WeakCover.panel_weak
#print axioms WeakCover.panel_weak
example : WeakCover.capacity_stmt := WeakCover.capacity
#print axioms WeakCover.capacity
example : WeakCover.grid_cover_stmt := WeakCover.grid_cover
#print axioms WeakCover.grid_cover
example : WeakCover.panel_costs_stmt := WeakCover.panel_costs
#print axioms WeakCover.panel_costs
example : WeakCover.pack_one_stmt := WeakCover.pack_one
#print axioms WeakCover.pack_one
example : WeakCover.root_gap_identity_stmt := WeakCover.root_gap_identity
#print axioms WeakCover.root_gap_identity
example : WeakCover.root_gap_bound_stmt := WeakCover.root_gap_bound
#print axioms WeakCover.root_gap_bound
example : WeakCover.penalty_gap_stmt := WeakCover.penalty_gap
#print axioms WeakCover.penalty_gap
example : WeakCover.charge_stmt := WeakCover.charge
#print axioms WeakCover.charge
example : WeakCover.existence_stmt := WeakCover.existence
#print axioms WeakCover.existence
example : WeakCover.midpoint_loss_stmt := WeakCover.midpoint_loss
#print axioms WeakCover.midpoint_loss
example : WeakCover.step_cost_stmt := WeakCover.step_cost
#print axioms WeakCover.step_cost
example : WeakCover.range_cost_stmt := WeakCover.range_cost
#print axioms WeakCover.range_cost
example : WeakCover.diameter_bound_stmt := WeakCover.diameter_bound
#print axioms WeakCover.diameter_bound
example : WeakCover.unbias_stmt := WeakCover.unbias
#print axioms WeakCover.unbias
example : WeakCover.second_cost_stmt := WeakCover.second_cost
#print axioms WeakCover.second_cost
example : WeakCover.weighted_second_stmt := WeakCover.weighted_second
#print axioms WeakCover.weighted_second
example : WeakCover.expected_step_stmt := WeakCover.expected_step
#print axioms WeakCover.expected_step
example : WeakCover.insured_step_stmt := WeakCover.insured_step
#print axioms WeakCover.insured_step
example : WeakCover.residual_path_stmt := WeakCover.residual_path
#print axioms WeakCover.residual_path
example : WeakCover.strategy_bound_stmt := WeakCover.strategy_bound
#print axioms WeakCover.strategy_bound
example : WeakCover.no_hit_stmt := WeakCover.no_hit
#print axioms WeakCover.no_hit
example : WeakCover.at_least_one_stmt := WeakCover.at_least_one
#print axioms WeakCover.at_least_one
example : WeakCover.power_bound_stmt := WeakCover.power_bound
#print axioms WeakCover.power_bound
example : WeakCover.draw_bound_stmt := WeakCover.draw_bound
#print axioms WeakCover.draw_bound
example : WeakCover.unseen_pair_stmt := WeakCover.unseen_pair
#print axioms WeakCover.unseen_pair
example : WeakCover.active_size_stmt := WeakCover.active_size
#print axioms WeakCover.active_size
example : WeakCover.mass_budget_stmt := WeakCover.mass_budget
#print axioms WeakCover.mass_budget
example : WeakCover.root_budget_stmt := WeakCover.root_budget
#print axioms WeakCover.root_budget
example : WeakCover.quota_sum_stmt := WeakCover.quota_sum
#print axioms WeakCover.quota_sum
example : WeakCover.probe_hit_stmt := WeakCover.probe_hit
#print axioms WeakCover.probe_hit
example : WeakCover.exploration_obs_stmt := WeakCover.exploration_obs
#print axioms WeakCover.exploration_obs
example : WeakCover.exploration_floor_stmt := WeakCover.exploration_floor
#print axioms WeakCover.exploration_floor
example : WeakCover.exploration_cost_stmt := WeakCover.exploration_cost
#print axioms WeakCover.exploration_cost
example : WeakCover.small_weight_stmt := WeakCover.small_weight
#print axioms WeakCover.small_weight
example : WeakCover.nonactive_cost_stmt := WeakCover.nonactive_cost
#print axioms WeakCover.nonactive_cost
example : WeakCover.active_cost_stmt := WeakCover.active_cost
#print axioms WeakCover.active_cost
example : WeakCover.observation_bill_stmt := WeakCover.observation_bill
#print axioms WeakCover.observation_bill
example : WeakCover.design_stmt := WeakCover.design
#print axioms WeakCover.design
example : WeakCover.horizon_choice_stmt := WeakCover.horizon_choice
#print axioms WeakCover.horizon_choice
example : WeakCover.tuned_cost_stmt := WeakCover.tuned_cost
#print axioms WeakCover.tuned_cost
example : WeakCover.finite_family_stmt := WeakCover.finite_family
#print axioms WeakCover.finite_family
example : WeakCover.no_primal_lower_stmt := WeakCover.no_primal_lower
#print axioms WeakCover.no_primal_lower
example : WeakCover.hellinger_floor_stmt := WeakCover.hellinger_floor
#print axioms WeakCover.hellinger_floor
example : WeakCover.divergence_floor_stmt := WeakCover.divergence_floor
#print axioms WeakCover.divergence_floor
example : WeakCover.split_tangent_stmt := WeakCover.split_tangent
#print axioms WeakCover.split_tangent
example : WeakCover.tangent_floor_stmt := WeakCover.tangent_floor
#print axioms WeakCover.tangent_floor
example : WeakCover.log_floor_stmt := WeakCover.log_floor
#print axioms WeakCover.log_floor
example : WeakCover.curve_range_stmt := WeakCover.curve_range
#print axioms WeakCover.curve_range
example : WeakCover.hybrid_parts_stmt := WeakCover.hybrid_parts
#print axioms WeakCover.hybrid_parts
example : WeakCover.hybrid_floor_stmt := WeakCover.hybrid_floor
#print axioms WeakCover.hybrid_floor
example : WeakCover.hybrid_cost_stmt := WeakCover.hybrid_cost
#print axioms WeakCover.hybrid_cost
example : WeakCover.budget_controls_stmt := WeakCover.budget_controls
#print axioms WeakCover.budget_controls
example : WeakCover.universal_roots_stmt := WeakCover.universal_roots
#print axioms WeakCover.universal_roots
example : WeakCover.hybrid_range_stmt := WeakCover.hybrid_range
#print axioms WeakCover.hybrid_range
example : WeakCover.universal_diameter_stmt := WeakCover.universal_diameter
#print axioms WeakCover.universal_diameter
example : WeakCover.norm_observes_stmt := WeakCover.norm_observes
#print axioms WeakCover.norm_observes
example : WeakCover.observer_mass_stmt := WeakCover.observer_mass
#print axioms WeakCover.observer_mass
example : WeakCover.route_mass_stmt := WeakCover.route_mass
#print axioms WeakCover.route_mass
example : WeakCover.joint_floor_stmt := WeakCover.joint_floor
#print axioms WeakCover.joint_floor
example : WeakCover.free_observer_stmt := WeakCover.free_observer
#print axioms WeakCover.free_observer
example : WeakCover.loop_observer_stmt := WeakCover.loop_observer
#print axioms WeakCover.loop_observer
example : WeakCover.joint_weight_stmt := WeakCover.joint_weight
#print axioms WeakCover.joint_weight
example : WeakCover.joint_bill_stmt := WeakCover.joint_bill
#print axioms WeakCover.joint_bill
example : WeakCover.universal_design_stmt := WeakCover.universal_design
#print axioms WeakCover.universal_design
example : WeakCover.regret_ceiling_stmt := WeakCover.regret_ceiling
#print axioms WeakCover.regret_ceiling
example : WeakCover.optimize_bill_stmt := WeakCover.optimize_bill
#print axioms WeakCover.optimize_bill
example : WeakCover.large_horizon_stmt := WeakCover.large_horizon
#print axioms WeakCover.large_horizon
example : WeakCover.interpolate_stmt := WeakCover.interpolate
#print axioms WeakCover.interpolate
example : WeakCover.universal_upper_stmt := WeakCover.universal_upper
#print axioms WeakCover.universal_upper
example : WeakCover.prod_average_stmt := WeakCover.prod_average
#print axioms WeakCover.prod_average
example : WeakCover.coin_mean_stmt := WeakCover.coin_mean
#print axioms WeakCover.coin_mean
example : WeakCover.coin_pair_stmt := WeakCover.coin_pair
#print axioms WeakCover.coin_pair
example : WeakCover.load_sum_stmt := WeakCover.load_sum
#print axioms WeakCover.load_sum
example : WeakCover.load_factor_stmt := WeakCover.load_factor
#print axioms WeakCover.load_factor
example : WeakCover.load_moment_stmt := WeakCover.load_moment
#print axioms WeakCover.load_moment
example : WeakCover.moment_bound_stmt := WeakCover.moment_bound
#print axioms WeakCover.moment_bound
example : WeakCover.tail_price_stmt := WeakCover.tail_price
#print axioms WeakCover.tail_price
example : WeakCover.overload_bound_stmt := WeakCover.overload_bound
#print axioms WeakCover.overload_bound
example : WeakCover.survivors_safe_stmt := WeakCover.survivors_safe
#print axioms WeakCover.survivors_safe
example : WeakCover.deletion_charge_stmt := WeakCover.deletion_charge
#print axioms WeakCover.deletion_charge
example : WeakCover.total_charge_stmt := WeakCover.total_charge
#print axioms WeakCover.total_charge
example : WeakCover.thin_load_stmt := WeakCover.thin_load
#print axioms WeakCover.thin_load
example : WeakCover.collision_mean_stmt := WeakCover.collision_mean
#print axioms WeakCover.collision_mean
example : WeakCover.delete_pairs_stmt := WeakCover.delete_pairs
#print axioms WeakCover.delete_pairs
example : WeakCover.delete_overloads_stmt := WeakCover.delete_overloads
#print axioms WeakCover.delete_overloads
example : WeakCover.survive_mean_stmt := WeakCover.survive_mean
#print axioms WeakCover.survive_mean
example : WeakCover.thinning_stmt := WeakCover.thinning
#print axioms WeakCover.thinning
example : WeakCover.regret_identity_stmt := WeakCover.regret_identity
#print axioms WeakCover.regret_identity
example : WeakCover.oblivious_transfer_stmt := WeakCover.oblivious_transfer
#print axioms WeakCover.oblivious_transfer
example : WeakCover.scalar_test_stmt := WeakCover.scalar_test
#print axioms WeakCover.scalar_test
example : WeakCover.fee_transfer_stmt := WeakCover.fee_transfer
#print axioms WeakCover.fee_transfer
example : WeakCover.play_test_stmt := WeakCover.play_test
#print axioms WeakCover.play_test
example : WeakCover.count_test_stmt := WeakCover.count_test
#print axioms WeakCover.count_test
example : WeakCover.ratio_bill_stmt := WeakCover.ratio_bill
#print axioms WeakCover.ratio_bill
example : WeakCover.full_transfer_stmt := WeakCover.full_transfer
#print axioms WeakCover.full_transfer
example : WeakCover.flip_average_stmt := WeakCover.flip_average
#print axioms WeakCover.flip_average
example : WeakCover.sign_cancel_stmt := WeakCover.sign_cancel
#print axioms WeakCover.sign_cancel
example : WeakCover.biased_mean_stmt := WeakCover.biased_mean
#print axioms WeakCover.biased_mean
example : WeakCover.unchanged_mean_stmt := WeakCover.unchanged_mean
#print axioms WeakCover.unchanged_mean
example : WeakCover.blind_next_stmt := WeakCover.blind_next
#print axioms WeakCover.blind_next
example : WeakCover.challenge_mean_stmt := WeakCover.challenge_mean
#print axioms WeakCover.challenge_mean
example : WeakCover.signal_transfer_stmt := WeakCover.signal_transfer
#print axioms WeakCover.signal_transfer
example : WeakCover.negative_test_stmt := WeakCover.negative_test
#print axioms WeakCover.negative_test
example : WeakCover.positive_test_stmt := WeakCover.positive_test
#print axioms WeakCover.positive_test
example : WeakCover.guess_mass_stmt := WeakCover.guess_mass
#print axioms WeakCover.guess_mass
example : WeakCover.listen_budget_stmt := WeakCover.listen_budget
#print axioms WeakCover.listen_budget
example : WeakCover.total_listens_stmt := WeakCover.total_listens
#print axioms WeakCover.total_listens
example : WeakCover.fail_test_stmt := WeakCover.fail_test
#print axioms WeakCover.fail_test
example : WeakCover.pass_test_stmt := WeakCover.pass_test
#print axioms WeakCover.pass_test
example : WeakCover.witness_lower_stmt := WeakCover.witness_lower
#print axioms WeakCover.witness_lower
example : WeakCover.cap_test_stmt := WeakCover.cap_test
#print axioms WeakCover.cap_test
example : WeakCover.entropy_test_stmt := WeakCover.entropy_test
#print axioms WeakCover.entropy_test
example : WeakCover.charge_split_stmt := WeakCover.charge_split
#print axioms WeakCover.charge_split
example : WeakCover.weak_charge_stmt := WeakCover.weak_charge
#print axioms WeakCover.weak_charge
example : WeakCover.testing_scale_stmt := WeakCover.testing_scale
#print axioms WeakCover.testing_scale
example : WeakCover.universal_lower_stmt := WeakCover.universal_lower
#print axioms WeakCover.universal_lower
example : WeakCover.best_pack_stmt := WeakCover.best_pack
#print axioms WeakCover.best_pack
example : WeakCover.short_step_stmt := WeakCover.short_step
#print axioms WeakCover.short_step
example : WeakCover.supporting_row_stmt := WeakCover.supporting_row
#print axioms WeakCover.supporting_row
example : WeakCover.packed_by_rescaling_stmt := WeakCover.packed_by_rescaling
#print axioms WeakCover.packed_by_rescaling
example : WeakCover.primal_from_max_stmt := WeakCover.primal_from_max
#print axioms WeakCover.primal_from_max
example : WeakCover.fractional_value_stmt := WeakCover.fractional_value
#print axioms WeakCover.fractional_value
example : WeakCover.universal_sandwich_stmt := WeakCover.universal_sandwich
#print axioms WeakCover.universal_sandwich
example : WeakCover.repair_draws_stmt := WeakCover.repair_draws
#print axioms WeakCover.repair_draws
example : WeakCover.miss_probability_stmt := WeakCover.miss_probability
#print axioms WeakCover.miss_probability
example : WeakCover.repair_price_stmt := WeakCover.repair_price
#print axioms WeakCover.repair_price
example : WeakCover.target_size_stmt := WeakCover.target_size
#print axioms WeakCover.target_size
example : WeakCover.exact_rounding_stmt := WeakCover.exact_rounding
#print axioms WeakCover.exact_rounding
example : WeakCover.integer_value_stmt := WeakCover.integer_value
#print axioms WeakCover.integer_value
example : WeakCover.invert_rounding_stmt := WeakCover.invert_rounding
#print axioms WeakCover.invert_rounding
example : WeakCover.budget_mono_stmt := WeakCover.budget_mono
#print axioms WeakCover.budget_mono
example : WeakCover.cube_mono_stmt := WeakCover.cube_mono
#print axioms WeakCover.cube_mono
example : WeakCover.integer_sandwich_stmt := WeakCover.integer_sandwich
#print axioms WeakCover.integer_sandwich
example : WeakCover.pair_growth_stmt := WeakCover.pair_growth
#print axioms WeakCover.pair_growth
example : WeakCover.mass_growth_stmt := WeakCover.mass_growth
#print axioms WeakCover.mass_growth
example : WeakCover.budget_step_stmt := WeakCover.budget_step
#print axioms WeakCover.budget_step
example : WeakCover.score_step_bound_stmt := WeakCover.score_step_bound
#print axioms WeakCover.score_step_bound
example : WeakCover.score_ceiling_stmt := WeakCover.score_ceiling
#print axioms WeakCover.score_ceiling
example : WeakCover.score_step_stmt := WeakCover.score_step
#print axioms WeakCover.score_step
example : WeakCover.block_reweight_stmt := WeakCover.block_reweight
#print axioms WeakCover.block_reweight
example : WeakCover.block_transition_stmt := WeakCover.block_transition
#print axioms WeakCover.block_transition
example : WeakCover.block_next_stmt := WeakCover.block_next
#print axioms WeakCover.block_next
example : WeakCover.simultaneous_test_stmt := WeakCover.simultaneous_test
#print axioms WeakCover.simultaneous_test
example : WeakCover.unit_budget_stmt := WeakCover.unit_budget
#print axioms WeakCover.unit_budget
example : WeakCover.request_forcing_stmt := WeakCover.request_forcing
#print axioms WeakCover.request_forcing
example : WeakCover.request_threshold_stmt := WeakCover.request_threshold
#print axioms WeakCover.request_threshold
example : WeakCover.local_block_bound_stmt := WeakCover.local_block_bound
#print axioms WeakCover.local_block_bound
example : WeakCover.request_budget_stmt := WeakCover.request_budget
#print axioms WeakCover.request_budget
example : WeakCover.block_obstruction_stmt := WeakCover.block_obstruction
#print axioms WeakCover.block_obstruction
example : WeakCover.block_lower_stmt := WeakCover.block_lower
#print axioms WeakCover.block_lower
example : WeakCover.capped_average_stmt := WeakCover.capped_average
#print axioms WeakCover.capped_average
example : WeakCover.line_mean_stmt := WeakCover.line_mean
#print axioms WeakCover.line_mean
example : WeakCover.alarm_mean_stmt := WeakCover.alarm_mean
#print axioms WeakCover.alarm_mean
example : WeakCover.capped_step_stmt := WeakCover.capped_step
#print axioms WeakCover.capped_step
example : WeakCover.short_log_stmt := WeakCover.short_log
#print axioms WeakCover.short_log
example : WeakCover.line_floor_stmt := WeakCover.line_floor
#print axioms WeakCover.line_floor
example : WeakCover.alarm_initial_stmt := WeakCover.alarm_initial
#print axioms WeakCover.alarm_initial
example : WeakCover.alarm_floor_stmt := WeakCover.alarm_floor
#print axioms WeakCover.alarm_floor
example : WeakCover.scalar_info_stmt := WeakCover.scalar_info
#print axioms WeakCover.scalar_info
example : WeakCover.info_drift_stmt := WeakCover.info_drift
#print axioms WeakCover.info_drift
example : WeakCover.insured_now_stmt := WeakCover.insured_now
#print axioms WeakCover.insured_now
example : WeakCover.insured_failure_stmt := WeakCover.insured_failure
#print axioms WeakCover.insured_failure
example : WeakCover.insured_start_stmt := WeakCover.insured_start
#print axioms WeakCover.insured_start
example : WeakCover.safe_row_cost_stmt := WeakCover.safe_row_cost
#print axioms WeakCover.safe_row_cost
example : WeakCover.insured_drift_stmt := WeakCover.insured_drift
#print axioms WeakCover.insured_drift
example : WeakCover.capped_reweight_stmt := WeakCover.capped_reweight
#print axioms WeakCover.capped_reweight
example : WeakCover.paid_win_step_stmt := WeakCover.paid_win_step
#print axioms WeakCover.paid_win_step
example : WeakCover.wins_step_stmt := WeakCover.wins_step
#print axioms WeakCover.wins_step
example : WeakCover.wins_unsafe_stmt := WeakCover.wins_unsafe
#print axioms WeakCover.wins_unsafe
example : WeakCover.capped_test_stmt := WeakCover.capped_test
#print axioms WeakCover.capped_test
example : WeakCover.barrier_charge_stmt := WeakCover.barrier_charge
#print axioms WeakCover.barrier_charge
example : WeakCover.capped_lower_stmt := WeakCover.capped_lower
#print axioms WeakCover.capped_lower
example : WeakCover.pack_row_stmt := WeakCover.pack_row
#print axioms WeakCover.pack_row
example : WeakCover.weighted_listens_stmt := WeakCover.weighted_listens
#print axioms WeakCover.weighted_listens
example : WeakCover.pack_charge_stmt := WeakCover.pack_charge
#print axioms WeakCover.pack_charge
example : WeakCover.entry_price_stmt := WeakCover.entry_price
#print axioms WeakCover.entry_price
example : WeakCover.pack_price_stmt := WeakCover.pack_price
#print axioms WeakCover.pack_price
example : WeakCover.clipped_test_stmt := WeakCover.clipped_test
#print axioms WeakCover.clipped_test
example : WeakCover.clipped_lower_stmt := WeakCover.clipped_lower
#print axioms WeakCover.clipped_lower
example : WeakCover.design_min_stmt := WeakCover.design_min
#print axioms WeakCover.design_min
example : WeakCover.reciprocal_step_stmt := WeakCover.reciprocal_step
#print axioms WeakCover.reciprocal_step
example : WeakCover.design_direction_stmt := WeakCover.design_direction
#print axioms WeakCover.design_direction
example : WeakCover.support_cost_stmt := WeakCover.support_cost
#print axioms WeakCover.support_cost
example : WeakCover.design_dual_stmt := WeakCover.design_dual
#print axioms WeakCover.design_dual
example : WeakCover.one_support_stmt := WeakCover.one_support
#print axioms WeakCover.one_support
example : WeakCover.clipped_design_stmt := WeakCover.clipped_design
#print axioms WeakCover.clipped_design

import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
namespace FrontierRL.Dimensions
noncomputable section

/- Score coordinates on deterministic Boolean policies. The constant
   term cancels from all comparisons. -/

def score {V C : Type} (r : V → C → ℝ) (x : Finset V) (j : C) : ℝ :=
  ∑ i ∈ x, r i j

def proper {V C : Type} (E : Finset (Finset V)) (c : V → C) :=
  ∀ e ∈ E, ∀ j : C, ∃ i ∈ e, c i ≠ j

def paired {V : Type} [DecidableEq V] (E : Finset (Finset V)) :=
  ∀ i : V, ∃ k, i ≠ k ∧ ({i,k} : Finset V) ∈ E

def columns {V C : Type} [Fintype V] [DecidableEq C] (c : V → C) (i : V) (j : C) :=
  if c i = j then (1:ℝ) else -((Fintype.card V : ℝ)+1)

theorem negativeEdge {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]
    (E : Finset (Finset V)) (c : V → C) (hc : proper E c)
    (e : Finset V) (he : e ∈ E) (j : C) :
    score (columns c) e j < 0 := by
  obtain ⟨i,hi,hj⟩ := hc e he j
  have hb : ∑ k ∈ e.erase i, columns c k j ≤ (Fintype.card V : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ e.erase i, (1:ℝ) := Finset.sum_le_sum (fun k _ => by
        unfold columns
        split
        · exact le_rfl
        · linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)])
      _ ≤ _ := by
        simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (e.erase i))
  have h := Finset.add_sum_erase e (fun k => columns c k j) hi
  have ha : columns c i j = -((Fintype.card V : ℝ)+1) := if_neg hj
  unfold score
  linarith

def thresholds {V C : Type} (E : Finset (Finset V)) (r : V → C → ℝ) (t : C → ℝ) :=
  (∀ j, t j ≤ 0) ∧ (∀ e ∈ E, ∀ j, t j ≤ score r e j) ∧ (∀ i, ∃ j, r i j < t j)

theorem thresholdColors {V C : Type} [DecidableEq V]
    (E : Finset (Finset V)) (r : V → C → ℝ) (t : C → ℝ)
    (h : thresholds E r t) (hh : ∀ e ∈ E, e.Nonempty) :
    ∃ c : V → C, proper E c := by
  choose c hc using h.2.2
  refine ⟨c,?_⟩
  intro e he j
  by_contra! hmono
  obtain ⟨i,hi⟩ := hh e he
  have ha (k : V) (hk : k ∈ e) : r k j < t j := hmono k hk ▸ hc k
  have hl : ∑ k ∈ e.erase i, r k j ≤ 0 := Finset.sum_nonpos fun k hk =>
    ((ha k (Finset.mem_of_mem_erase hk)).trans_le (h.1 j)).le
  have hpos := h.2.1 e he j
  unfold score at hpos
  linarith [Finset.add_sum_erase e (fun k => r k j) hi,ha i hi]

theorem thresholdIff {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]
    (E : Finset (Finset V)) (hh : ∀ e ∈ E, e.Nonempty) :
    (∃ r : V → C → ℝ, ∃ t, thresholds E r t) ↔ ∃ c : V → C, proper E c := by
  constructor
  · rintro ⟨r,t,h⟩
    exact thresholdColors _ _ _ h hh
  rintro ⟨c,hc⟩
  refine ⟨fun i j => -columns c i j, fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
  · intro e he j
    have h := negativeEdge E c hc e he j
    simp only [score,Finset.sum_neg_distrib] at h ⊢
    linarith
  · exact fun i => ⟨c i, by simp [columns]⟩

def beats {V C : Type} (r : V → C → ℝ) (x y : Finset V) :=
  (∀ j, score r y j ≤ score r x j) ∧ ∃ j, score r y j < score r x j

def base {V : Type} (x : Finset V) := x = ∅ ∨ ∃ i, x = {i}

def rejected {V : Type} [DecidableEq V] (E : Finset (Finset V)) (y : Finset V) :=
  ∃ e ∈ E, y = e ∨ ∃ i ∉ e, y = insert i e

def front {V C : Type} [DecidableEq V] (E : Finset (Finset V)) (r : V → C → ℝ) :=
  ∀ x : Finset V, base x ∨ rejected E x →
    (base x ↔ ¬ ∃ y, (base y ∨ rejected E y) ∧ beats r y x)

theorem separateLists {V : Type} [DecidableEq V] (E : Finset (Finset V))
    (hh : ∀ e ∈ E, 1 < e.card) (x : Finset V) (hx : rejected E x) :
    ¬base x := by
  have hc : 1 < x.card := by
    obtain ⟨e,he,h|⟨i,hi,h⟩⟩ := hx
    · exact h.symm ▸ hh e he
    · rw [h,Finset.card_insert_of_notMem hi]
      exact (hh e he).trans_le (Nat.le_succ _)
  rintro (rfl | ⟨i,rfl⟩) <;> simp at hc

theorem beatsTrans {V C : Type} (r : V → C → ℝ) (x y z : Finset V)
    (h : beats r x y) (g : beats r y z) : beats r x z := by
  obtain ⟨j,hj⟩ := h.2
  exact ⟨fun k => (g.1 k).trans (h.1 k),j,(g.1 j).trans_lt hj⟩

theorem higherTotal {V C : Type} [Fintype C] (r : V → C → ℝ)
    (x y : Finset V) (h : beats r x y) :
    ∑ j, score r y j < ∑ j, score r x j := by
  obtain ⟨i,hi⟩ := h.2
  exact Finset.sum_lt_sum (fun j _ => h.1 j) ⟨i,Finset.mem_univ i,hi⟩

theorem topBound {V C : Type} [Fintype V] [Fintype C] [DecidableEq V]
    (E : Finset (Finset V)) (r : V → C → ℝ) (hf : front E r)
    (x : Finset V) (hx : base x ∨ rejected E x) :
    ∃ y, base y ∧ ∀ j, score r x j ≤ score r y j := by
  classical
  let D := Finset.univ.filter fun y : Finset V =>
    (base y ∨ rejected E y) ∧ ∀ j, score r x j ≤ score r y j
  have hd : x ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,fun _ => le_rfl⟩
  obtain ⟨y,hy,hm⟩ := Finset.exists_max_image D (fun z => ∑ j, score r z j) ⟨x,hd⟩
  obtain ⟨_,hy,hxy⟩ := Finset.mem_filter.mp hy
  refine ⟨y,(hf y hy).mpr ?_,hxy⟩
  rintro ⟨z,hz,h⟩
  have hdz : z ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,fun j => (hxy j).trans (h.1 j)⟩
  exact (higherTotal _ _ _ h).not_ge (hm z hdz)

theorem frontPositive {V C : Type} [DecidableEq V]
    (E : Finset (Finset V)) (r : V → C → ℝ) (hf : front E r)
    (hh : ∀ e ∈ E, 1 < e.card) (hp : paired E) (i : V) :
    ∃ j, 0 < r i j := by
  by_contra! h
  have hb : base {i} := Or.inr ⟨i,rfl⟩
  have he (j : C) : r i j = 0 := by
    refine le_antisymm (h j) (le_of_not_gt fun hj => ?_)
    apply (hf _ (.inl hb)).mp hb
    exact ⟨∅, .inl (.inl rfl), fun k => by simpa [score] using h k,
      j,by simpa [score] using hj⟩
  obtain ⟨k,hk,hd⟩ := hp i
  have hr : rejected E {i,k} := ⟨_,hd,Or.inl rfl⟩
  have hn := mt (hf _ (.inr hr)).mpr (separateLists E hh _ hr)
  obtain ⟨z,hz,hz'⟩ := not_not.mp hn
  have heq (j : C) : score r {i,k} j = score r {k} j := by
    simp [score,Finset.sum_pair hk,he]
  have hb' : base {k} := Or.inr ⟨k,rfl⟩
  apply (hf _ (.inl hb')).mp hb'
  refine ⟨z,hz,?_⟩
  simpa only [beats,heq] using hz'

theorem edgeExceedsBase {V C : Type} [DecidableEq V]
    (E : Finset (Finset V)) (r : V → C → ℝ)
    (e : Finset V) (he : e ∈ E) (hh : 1 < e.card)
    (j : C) (hs : ∀ i ∈ e, 0 < r i j)
    (x : Finset V) (hx : base x) :
    ∃ y, rejected E y ∧ score r x j < score r y j := by
  obtain ⟨a,ha,b,hb,hn⟩ := Finset.one_lt_card.mp hh
  have hp : 0 < score r e j := Finset.sum_pos hs ⟨a,ha⟩
  rcases hx with rfl | ⟨i,rfl⟩
  · exact ⟨e,⟨e,he,Or.inl rfl⟩,by simpa [score] using hp⟩
  by_cases hi : i ∈ e
  · have hrem : (e.erase i).Nonempty := by
      by_cases h : a = i
      · exact ⟨b,Finset.mem_erase.mpr ⟨by subst i; exact Ne.symm hn,hb⟩⟩
      exact ⟨a,Finset.mem_erase.mpr ⟨h,ha⟩⟩
    have hg : 0 < ∑ k ∈ e.erase i, r k j := Finset.sum_pos
      (fun k hk => hs k (Finset.mem_of_mem_erase hk)) hrem
    refine ⟨e,⟨e,he,Or.inl rfl⟩,?_⟩
    simp only [score,Finset.sum_singleton]
    linarith [Finset.add_sum_erase e (fun k => r k j) hi]
  refine ⟨insert i e,⟨e,he,Or.inr ⟨i,hi,rfl⟩⟩,?_⟩
  simpa [score,Finset.sum_insert hi] using hp

theorem frontColors {V C : Type} [Fintype V] [Fintype C] [DecidableEq V]
    (E : Finset (Finset V)) (r : V → C → ℝ) (hf : front E r)
    (hh : ∀ e ∈ E, 1 < e.card) (hp : paired E) :
    ∃ c : V → C, proper E c := by
  classical
  choose c hc using frontPositive E r hf hh hp
  refine ⟨c,?_⟩
  intro e he j
  by_contra! hmono
  have hs (i : V) (hi : i ∈ e) : 0 < r i j := hmono i hi ▸ hc i
  let D := Finset.univ.filter fun x : Finset V => base x
  have hn : ∅ ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image D (fun y => score r y j) ⟨_,hn⟩
  obtain ⟨y,hy,hg⟩ := edgeExceedsBase E r e he (hh e he) j hs x (Finset.mem_filter.mp hx).2
  obtain ⟨z,hz,hle⟩ := topBound E r hf y (Or.inr hy)
  exact hg.not_ge ((hle j).trans (hm z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)))

theorem columnSigns {V C : Type} [Fintype V] [Nontrivial C] [DecidableEq C]
    (c : V → C) (i : V) :
    (∃ j, 0 < columns c i j) ∧ ∃ j, columns c i j < 0 := by
  obtain ⟨k,hk⟩ := exists_ne (c i)
  refine ⟨⟨c i,by simp [columns]⟩,k,?_⟩
  rw [columns,if_neg (Ne.symm hk)]
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

theorem baseAntichain {V C : Type} [Fintype V] [Nontrivial C] [DecidableEq C]
    (c : V → C) (x y : Finset V) (hx : base x) (hy : base y) :
    ¬ beats (columns c) x y := by
  rintro ⟨h,j,hj⟩
  rcases hx with rfl | ⟨i,rfl⟩ <;> rcases hy with rfl | ⟨k,rfl⟩
  · exact (lt_irrefl _ hj)
  · obtain ⟨a,ha⟩ := (columnSigns c k).1
    exact ha.not_ge (by simpa [score] using h a)
  · obtain ⟨a,ha⟩ := (columnSigns c i).2
    exact ha.not_ge (by simpa [score] using h a)
  · by_cases hi : c i = c k
    · simp [score,columns,hi] at hj
    have := h (c k)
    simp [score,columns,hi] at this
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

theorem defeated {V C : Type} [Fintype V] [Nonempty C] [DecidableEq V] [DecidableEq C]
    (E : Finset (Finset V)) (c : V → C) (hc : proper E c)
    (x : Finset V) (hx : rejected E x) :
    ∃ y, base y ∧ beats (columns c) y x := by
  obtain ⟨j⟩ := ‹Nonempty C›
  obtain ⟨e,he,h|⟨i,hi,h⟩⟩ := hx
  · have hl (k : C) : score (columns c) x k < score (columns c) ∅ k := by
      simpa [score,h] using negativeEdge E c hc e he k
    exact ⟨∅,Or.inl rfl,fun k => (hl k).le,j,hl j⟩
  have hl (k : C) : score (columns c) x k < score (columns c) {i} k := by
    simpa [score,h,Finset.sum_insert hi] using negativeEdge E c hc e he k
  exact ⟨{i},Or.inr ⟨i,rfl⟩,fun k => (hl k).le,j,hl j⟩

theorem paretoIff {V C : Type} [Fintype V] [Fintype C] [Nontrivial C]
    [DecidableEq V] [DecidableEq C] (E : Finset (Finset V))
    (hh : ∀ e ∈ E, 1 < e.card) (hp : paired E) :
    (∃ r : V → C → ℝ, front E r) ↔ ∃ c : V → C, proper E c := by
  constructor
  · rintro ⟨r,hf⟩
    exact frontColors E r hf hh hp
  rintro ⟨c,hc⟩
  refine ⟨columns c,?_⟩
  intro x hx
  constructor
  · rintro hb ⟨y,hy,h⟩
    rcases hy with hy|hy
    · exact baseAntichain c _ _ hy hb h
    obtain ⟨z,hz,hzy⟩ := defeated E c hc y hy
    exact baseAntichain c _ _ hz hb (beatsTrans _ _ _ _ hzy h)
  · intro hn
    rcases hx with hx|hx
    · exact hx
    obtain ⟨y,hy,h⟩ := defeated E c hc x hx
    exact (hn ⟨y,Or.inl hy,h⟩).elim

/- Within-level comparisons after subtracting each common level tag. -/
def levelTests {V C : Type} (E : Finset (Finset V)) (r : V → C → ℝ) :=
  (∀ i : V, ¬beats r ∅ {i} ∧ ¬beats r {i} ∅) ∧ (∀ e ∈ E, beats r ∅ e)

theorem levelPositive {V C : Type} [DecidableEq V]
    (E : Finset (Finset V)) (r : V → C → ℝ) (h : levelTests E r)
    (hp : paired E) (i : V) : ∃ j, 0 < r i j := by
  by_contra! hn
  have hz (j : C) : r i j = 0 := by
    refine le_antisymm (hn j) (le_of_not_gt fun hj => ?_)
    exact (h.1 i).1 ⟨fun k => by simpa [score] using hn k, j, by simpa [score] using hj⟩
  obtain ⟨k,hk,he⟩ := hp i
  apply (h.1 k).1
  simpa [beats,score,Finset.sum_pair hk,hz] using h.2 _ he

theorem levelsIff {V C : Type} [Fintype V] [Nontrivial C]
    [DecidableEq V] [DecidableEq C] (E : Finset (Finset V))
    (hh : ∀ e ∈ E, e.Nonempty) (hp : paired E) :
    (∃ r : V → C → ℝ, levelTests E r) ↔ ∃ c : V → C, proper E c := by
  constructor
  · rintro ⟨r,h⟩
    choose c hc using levelPositive E r h hp
    refine ⟨c,?_⟩
    intro e he j
    by_contra! hmono
    have hs (i : V) (hi : i ∈ e) : 0 < r i j := hmono i hi ▸ hc i
    have hl : 0 < score r e j := Finset.sum_pos hs (hh e he)
    exact hl.not_ge (by simpa [score] using (h.2 e he).1 j)
  rintro ⟨c,hc⟩
  refine ⟨columns c,fun i => ?_,?_⟩
  · have hx : base {i} := Or.inr ⟨i,rfl⟩
    exact ⟨baseAntichain c _ _ (.inl rfl) hx,baseAntichain c _ _ hx (.inl rfl)⟩
  intro e he
  obtain ⟨j⟩ := (inferInstance : Nonempty C)
  have h (k : C) : score (columns c) e k < score (columns c) ∅ k :=
    by simpa [score] using negativeEdge E c hc e he k
  exact ⟨fun k => (h k).le,j,h j⟩

theorem tagGap (p x y : ℝ) (i j : ℕ) (hp : 0 ≤ p)
    (hx : x ≤ p*(p+1)) (hy : -(p*(p+1)) ≤ y) (h : i < j) :
    4*(p+1)^2*i+x < 4*(p+1)^2*j+y := by
  have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt h)
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (p+1))]

/- A scalar picks an exposed face. Every such face contains an entire
   vertex fiber, and each vertex fiber is independently exposable. -/
def guaranteed {P R : Type} (opt : R → P → Prop) (U : P → ℝ)
    (best gap : ℝ) := ∃ r, ∀ p, opt r p → best - U p ≤ gap

theorem vertexLoss {P V R : Type} (opt : R → P → Prop)
    (fiber : V → P → Prop) (U : P → ℝ) (floor : V → ℝ)
    (best : ℝ) (v : V) (hv : ∀ w, floor w ≤ floor v)
    (hl : ∀ w p, fiber w p → floor w ≤ U p)
    (hu : ∀ w a, (∀ p, fiber w p → a ≤ U p) → a ≤ floor w)
    (hface : ∀ r, ∃ w, ∀ p, fiber w p → opt r p)
    (hexpose : ∃ r, ∀ p, opt r p → fiber v p) :
    IsLeast {gap | guaranteed opt U best gap} (best - floor v) := by
  constructor
  · obtain ⟨r,hr⟩ := hexpose
    exact ⟨r,fun p hp => sub_le_sub_left (hl _ _ (hr p hp)) _⟩
  intro gap hg
  obtain ⟨r,hr⟩ := hg
  obtain ⟨w,hw⟩ := hface r
  have hb : best - gap ≤ floor w := by
    apply hu
    intro p hp
    linarith [hr p (hw p hp)]
  linarith [hv w]

theorem rowBound {K : Type} [Fintype K] [DecidableEq K] (z : K → ℝ)
    (b : ℝ) (h1 : ∀ i, z i ≤ 1) (hb : ∃ i, z i ≤ b) :
    ∑ i, z i ≤ (Fintype.card K:ℝ) - 1 + b := by
  obtain ⟨i,hi⟩ := hb
  have h : ∑ j ∈ Finset.univ.erase i, z j ≤ ∑ _ ∈ Finset.univ.erase i, (1:ℝ) :=
    Finset.sum_le_sum fun j _ => h1 j
  have hm := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
  have hn := Finset.add_sum_erase Finset.univ (fun _ : K => (1:ℝ)) (Finset.mem_univ i)
  have he : ∑ _ : K, (1:ℝ) = Fintype.card K := by simp
  linarith

theorem maxMinUpper {K Z : Type} [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Z] (z : Z → K → ℝ) (w : Z → ℝ)
    (b u : ℝ) (h1 : ∀ p i, z p i ≤ 1) (hb : ∀ p, ∃ i, z p i ≤ b)
    (hw : ∀ p, 0 ≤ w p) (hm : ∑ p, w p = 1)
    (hu : ∀ i, u ≤ ∑ p, w p * z p i) :
    u-b ≤ (1-1/(Fintype.card K:ℝ))*(1-b) := by
  let k := (Fintype.card K:ℝ)
  have hk : 0 < k := by unfold k; exact_mod_cast (Fintype.card_pos (α := K))
  have hc : k*u ≤ k-1+b := by
    calc
      k*u = ∑ _ : K, u := by simp [k]
      _ ≤ ∑ i, ∑ p, w p * z p i := Finset.sum_le_sum fun i _ => hu i
      _ = ∑ p, w p * ∑ i, z p i := by simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ p, w p * (k-1+b) := Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (rowBound _ _ (h1 p) (hb p)) (hw p)
      _ = k-1+b := by rw [← Finset.sum_mul,hm, one_mul]
  change u-b ≤ (1-1/k)*(1-b)
  field_simp
  nlinarith

theorem maxMinSharp {K : Type} [Fintype K] [Nonempty K] [DecidableEq K]
    (b : ℝ) (hb : b ≤ 1) :
    ∃ (z : K → K → ℝ) (w : K → ℝ),
      (∀ p i, b ≤ z p i ∧ z p i ≤ 1) ∧ (∀ p, z p p = b) ∧
      (∀ p, 0 ≤ w p) ∧ ∑ p, w p = 1 ∧
      ∀ i, (∑ p, w p * z p i) - b = (1-1/(Fintype.card K:ℝ))*(1-b) := by
  let k := (Fintype.card K:ℝ)
  have hk : 0 < k := by unfold k; exact_mod_cast (Fintype.card_pos (α := K))
  refine ⟨fun p i => 1 - if p = i then (1-b) else 0,fun _ => 1/k,
    fun p i => ?_,fun p => ?_,fun _ => by positivity,?_,?_⟩
  · by_cases hi : p = i <;> simp [hi,hb]
  · simp
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_one_div_cancel hk.ne'
  intro i
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul, mul_one]
  change 1/k * (k-(1-b))-b = (1-1/k)*(1-b)
  field_simp
  ring

theorem lowerTailUnit (α w m u : ℝ) (h1 : α ≤ 1)
    (hz : 0 ≤ u) (hw : m-(1-α)*w ≤ α*u) :
    m-u ≤ (1-α)*w := by
  nlinarith

theorem variancePenalty (w m q lam : ℝ) (hl : 0 ≤ lam) (h : q ≤ w*m) :
    lam * (q-m^2) ≤ lam*w^2/4 := by
  have hu : q-m^2 ≤ w^2/4 := by nlinarith [sq_nonneg (w-2*m)]
  linarith [mul_le_mul_of_nonneg_left hu hl]

theorem varianceBranch (w lam : ℝ) :
    (w/2-lam*(w^2*(1-3/5)/(8*(1+3/5))))-(3*w/4-lam*w^2/16)
      = lam*w^2/32-w/4 := by
  ring

theorem twoAttemptIdentity (α b p q : ℝ) (hab : b = 1-α) :
    (b-q*(b-p))*(1+q*(1-p)) = b + (q*p*α-q^2*(b-p)*(1-p)) := by
  subst b
  ring

theorem twoAttemptGap (α b p q g : ℝ) (ha : 0 < α) (hb : 0 < b)
    (hab : b = 1-α) (hp : p = b/4) (hq : q = α/4) (hg : g = α*b/128) :
    0 < p ∧ 2*p < b ∧ 0 < q ∧ q < 1 ∧ 0 < g ∧ g < 1 ∧
      2*g^2 ≤ g * ((b-q*(b-p))*(1+q*(1-p))-b) / α := by
  have hg1 : 0 < g := by rw [hg]; positivity
  have hga : g < 1 := by nlinarith [mul_lt_mul_of_pos_left (show b < 1 by linarith) ha]
  refine ⟨by linarith,by linarith,by linarith,by linarith,hg1,hga,?_⟩
  rw [le_div_iff₀ ha,twoAttemptIdentity α b p q hab]
  have hid : q*p*α-q^2*(b-p)*(1-p) = 2*g*α+3*α^2*b^2/256 := by
    rw [hg,hq,hp]
    ring
  rw [hid]
  nlinarith [show 0 ≤ g*(3*α^2*b^2/256) by positivity]

theorem strictTradeoffIff {V C : Type} [Fintype V] [Nontrivial C]
    [DecidableEq V] [DecidableEq C] (E : Finset (Finset V))
    (hh : ∀ e ∈ E, e.Nonempty) (hp : paired E) :
    (∃ r : V → C → ℝ, levelTests E r ∧
      ∀ i, (∃ j, 0 < r i j) ∧ ∃ j, r i j < 0) ↔ ∃ c : V → C, proper E c := by
  constructor
  · rintro ⟨r,h,_⟩
    exact (levelsIff E hh hp).mp ⟨r,h⟩
  rintro ⟨c,hc⟩
  refine ⟨columns c,⟨fun i => ?_,?_⟩,columnSigns c⟩
  · have hx : base {i} := Or.inr ⟨i,rfl⟩
    exact ⟨baseAntichain c _ _ (.inl rfl) hx,baseAntichain c _ _ hx (.inl rfl)⟩
  intro e he
  obtain ⟨j⟩ := (inferInstance : Nonempty C)
  have h (k : C) : score (columns c) e k < score (columns c) ∅ k :=
    by simpa [score] using negativeEdge E c hc e he k
  exact ⟨fun k => (h k).le,j,h j⟩

end

-- Target comparisons and dependency checks.
example : ∀ {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C] (E : Finset (Finset V)) (c : V → C) (_hc : proper E c) (e : Finset V) (_he : e ∈ E) (j : C), score (columns c) e j < 0 := FrontierRL.Dimensions.negativeEdge
#print axioms FrontierRL.Dimensions.negativeEdge
example : ∀ {V C : Type} [DecidableEq V] (E : Finset (Finset V)) (r : V → C → ℝ) (t : C → ℝ) (_h : thresholds E r t) (_hh : ∀ e ∈ E, e.Nonempty), ∃ c : V → C, proper E c := FrontierRL.Dimensions.thresholdColors
#print axioms FrontierRL.Dimensions.thresholdColors
example : ∀ {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C] (E : Finset (Finset V)) (_hh : ∀ e ∈ E, e.Nonempty), (∃ r : V → C → ℝ, ∃ t, thresholds E r t) ↔ ∃ c : V → C, proper E c := FrontierRL.Dimensions.thresholdIff
#print axioms FrontierRL.Dimensions.thresholdIff
example : ∀ {V : Type} [DecidableEq V] (E : Finset (Finset V)) (_hh : ∀ e ∈ E, 1 < e.card) (x : Finset V) (_hx : rejected E x), ¬base x := FrontierRL.Dimensions.separateLists
#print axioms FrontierRL.Dimensions.separateLists
example : ∀ {V C : Type} (r : V → C → ℝ) (x y z : Finset V) (_h : beats r x y) (_g : beats r y z), beats r x z := FrontierRL.Dimensions.beatsTrans
#print axioms FrontierRL.Dimensions.beatsTrans
example : ∀ {V C : Type} [Fintype C] (r : V → C → ℝ) (x y : Finset V) (_h : beats r x y), ∑ j, score r y j < ∑ j, score r x j := FrontierRL.Dimensions.higherTotal
#print axioms FrontierRL.Dimensions.higherTotal
example : ∀ {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] (E : Finset (Finset V)) (r : V → C → ℝ) (_hf : front E r) (x : Finset V) (_hx : base x ∨ rejected E x), ∃ y, base y ∧ ∀ j, score r x j ≤ score r y j := FrontierRL.Dimensions.topBound
#print axioms FrontierRL.Dimensions.topBound
example : ∀ {V C : Type} [DecidableEq V] (E : Finset (Finset V)) (r : V → C → ℝ) (_hf : front E r) (_hh : ∀ e ∈ E, 1 < e.card) (_hp : paired E) (i : V), ∃ j, 0 < r i j := FrontierRL.Dimensions.frontPositive
#print axioms FrontierRL.Dimensions.frontPositive
example : ∀ {V C : Type} [DecidableEq V] (E : Finset (Finset V)) (r : V → C → ℝ) (e : Finset V) (_he : e ∈ E) (_hh : 1 < e.card) (j : C) (_hs : ∀ i ∈ e, 0 < r i j) (x : Finset V) (_hx : base x), ∃ y, rejected E y ∧ score r x j < score r y j := FrontierRL.Dimensions.edgeExceedsBase
#print axioms FrontierRL.Dimensions.edgeExceedsBase
example : ∀ {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] (E : Finset (Finset V)) (r : V → C → ℝ) (_hf : front E r) (_hh : ∀ e ∈ E, 1 < e.card) (_hp : paired E), ∃ c : V → C, proper E c := FrontierRL.Dimensions.frontColors
#print axioms FrontierRL.Dimensions.frontColors
example : ∀ {V C : Type} [Fintype V] [Nontrivial C] [DecidableEq C] (c : V → C) (i : V), (∃ j, 0 < columns c i j) ∧ ∃ j, columns c i j < 0 := FrontierRL.Dimensions.columnSigns
#print axioms FrontierRL.Dimensions.columnSigns
example : ∀ {V C : Type} [Fintype V] [Nontrivial C] [DecidableEq C] (c : V → C) (x y : Finset V) (_hx : base x) (_hy : base y), ¬ beats (columns c) x y := FrontierRL.Dimensions.baseAntichain
#print axioms FrontierRL.Dimensions.baseAntichain
example : ∀ {V C : Type} [Fintype V] [Nonempty C] [DecidableEq V] [DecidableEq C] (E : Finset (Finset V)) (c : V → C) (_hc : proper E c) (x : Finset V) (_hx : rejected E x), ∃ y, base y ∧ beats (columns c) y x := FrontierRL.Dimensions.defeated
#print axioms FrontierRL.Dimensions.defeated
example : ∀ {V C : Type} [Fintype V] [Fintype C] [Nontrivial C] [DecidableEq V] [DecidableEq C] (E : Finset (Finset V)) (_hh : ∀ e ∈ E, 1 < e.card) (_hp : paired E), (∃ r : V → C → ℝ, front E r) ↔ ∃ c : V → C, proper E c := FrontierRL.Dimensions.paretoIff
#print axioms FrontierRL.Dimensions.paretoIff
example : ∀ {V C : Type} [DecidableEq V] (E : Finset (Finset V)) (r : V → C → ℝ) (_h : levelTests E r) (_hp : paired E) (i : V), ∃ j, 0 < r i j := FrontierRL.Dimensions.levelPositive
#print axioms FrontierRL.Dimensions.levelPositive
example : ∀ {V C : Type} [Fintype V] [Nontrivial C] [DecidableEq V] [DecidableEq C] (E : Finset (Finset V)) (_hh : ∀ e ∈ E, e.Nonempty) (_hp : paired E), (∃ r : V → C → ℝ, levelTests E r) ↔ ∃ c : V → C, proper E c := FrontierRL.Dimensions.levelsIff
#print axioms FrontierRL.Dimensions.levelsIff
example : ∀ (p x y : ℝ) (i j : ℕ) (_hp : 0 ≤ p) (_hx : x ≤ p*(p+1)) (_hy : -(p*(p+1)) ≤ y) (_h : i < j), 4*(p+1)^2*i+x < 4*(p+1)^2*j+y := FrontierRL.Dimensions.tagGap
#print axioms FrontierRL.Dimensions.tagGap
example : ∀ {P V R : Type} (opt : R → P → Prop) (fiber : V → P → Prop) (U : P → ℝ) (floor : V → ℝ) (best : ℝ) (v : V) (_hv : ∀ w, floor w ≤ floor v) (_hl : ∀ w p, fiber w p → floor w ≤ U p) (_hu : ∀ w a, (∀ p, fiber w p → a ≤ U p) → a ≤ floor w) (_hface : ∀ r, ∃ w, ∀ p, fiber w p → opt r p) (_hexpose : ∃ r, ∀ p, opt r p → fiber v p), IsLeast {gap | guaranteed opt U best gap} (best - floor v) := FrontierRL.Dimensions.vertexLoss
#print axioms FrontierRL.Dimensions.vertexLoss
example : ∀ {K : Type} [Fintype K] [DecidableEq K] (z : K → ℝ) (b : ℝ) (_h1 : ∀ i, z i ≤ 1) (_hb : ∃ i, z i ≤ b), ∑ i, z i ≤ (Fintype.card K:ℝ) - 1 + b := FrontierRL.Dimensions.rowBound
#print axioms FrontierRL.Dimensions.rowBound
example : ∀ {K Z : Type} [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Z] (z : Z → K → ℝ) (w : Z → ℝ) (b u : ℝ) (_h1 : ∀ p i, z p i ≤ 1) (_hb : ∀ p, ∃ i, z p i ≤ b) (_hw : ∀ p, 0 ≤ w p) (_hm : ∑ p, w p = 1) (_hu : ∀ i, u ≤ ∑ p, w p * z p i), u-b ≤ (1-1/(Fintype.card K:ℝ))*(1-b) := FrontierRL.Dimensions.maxMinUpper
#print axioms FrontierRL.Dimensions.maxMinUpper
example : ∀ {K : Type} [Fintype K] [Nonempty K] [DecidableEq K] (b : ℝ) (_hb : b ≤ 1), ∃ (z : K → K → ℝ) (w : K → ℝ), (∀ p i, b ≤ z p i ∧ z p i ≤ 1) ∧ (∀ p, z p p = b) ∧ (∀ p, 0 ≤ w p) ∧ ∑ p, w p = 1 ∧ ∀ i, (∑ p, w p * z p i) - b = (1-1/(Fintype.card K:ℝ))*(1-b) := FrontierRL.Dimensions.maxMinSharp
#print axioms FrontierRL.Dimensions.maxMinSharp
example : ∀ (α w m u : ℝ) (_h1 : α ≤ 1) (_hz : 0 ≤ u) (_hw : m-(1-α)*w ≤ α*u), m-u ≤ (1-α)*w := FrontierRL.Dimensions.lowerTailUnit
#print axioms FrontierRL.Dimensions.lowerTailUnit
example : ∀ (w m q lam : ℝ) (_hl : 0 ≤ lam) (_h : q ≤ w*m), lam * (q-m^2) ≤ lam*w^2/4 := FrontierRL.Dimensions.variancePenalty
#print axioms FrontierRL.Dimensions.variancePenalty
example : ∀ (w lam : ℝ), (w/2-lam*(w^2*(1-3/5)/(8*(1+3/5))))-(3*w/4-lam*w^2/16) = lam*w^2/32-w/4 := FrontierRL.Dimensions.varianceBranch
#print axioms FrontierRL.Dimensions.varianceBranch
example : ∀ (α b p q : ℝ) (_hab : b = 1-α), (b-q*(b-p))*(1+q*(1-p)) = b + (q*p*α-q^2*(b-p)*(1-p)) := FrontierRL.Dimensions.twoAttemptIdentity
#print axioms FrontierRL.Dimensions.twoAttemptIdentity
example : ∀ (α b p q g : ℝ) (_ha : 0 < α) (_hb : 0 < b) (_hab : b = 1-α) (_hp : p = b/4) (_hq : q = α/4) (_hg : g = α*b/128), 0 < p ∧ 2*p < b ∧ 0 < q ∧ q < 1 ∧ 0 < g ∧ g < 1 ∧ 2*g^2 ≤ g * ((b-q*(b-p))*(1+q*(1-p))-b) / α := FrontierRL.Dimensions.twoAttemptGap
#print axioms FrontierRL.Dimensions.twoAttemptGap
example : ∀ {V C : Type} [Fintype V] [Nontrivial C] [DecidableEq V] [DecidableEq C] (E : Finset (Finset V)) (_hh : ∀ e ∈ E, e.Nonempty) (_hp : paired E), (∃ r : V → C → ℝ, levelTests E r ∧ ∀ i, (∃ j, 0 < r i j) ∧ ∃ j, r i j < 0) ↔ ∃ c : V → C, proper E c := FrontierRL.Dimensions.strictTradeoffIff
#print axioms FrontierRL.Dimensions.strictTradeoffIff

end FrontierRL.Dimensions

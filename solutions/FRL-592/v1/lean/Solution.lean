import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.ShortlistCost592

open scoped Classical ENNReal NNReal
open MeasureTheory Finset

noncomputable section

-- Section 1: Exact Problem Model (Admissible Comparison Matrices and Gaps)

abbrev QueryPair (n : ℕ) := { q : Fin n × Fin n // q.1 ≠ q.2 }

def QueryPair.swap {n : ℕ} (q : QueryPair n) : QueryPair n :=
  ⟨(q.1.2, q.1.1), q.2.symm⟩

@[simp]
lemma QueryPair.swap_swap {n : ℕ} (q : QueryPair n) : q.swap.swap = q := by
  cases q with
  | mk p hp => cases p; rfl

structure AdmissibleMatrix (n : ℕ) where
  gt : Fin n → Fin n → Prop
  irrefl : ∀ i, ¬ gt i i
  trans : ∀ i j l, gt i j → gt j l → gt i l
  trichotomy : ∀ i j, i ≠ j → gt i j ∨ gt j i
  p : Fin n → Fin n → ℝ
  prob_mem : ∀ i j, i ≠ j → 0 ≤ p i j ∧ p i j ≤ 1
  skew : ∀ i j, i ≠ j → p i j + p j i = 1
  consistent : ∀ i j, gt i j → (1 : ℝ) / 2 < p i j
  sst : ∀ i j l, gt i j → gt j l → max (p i j) (p j l) ≤ p i l
  sti : ∀ i j l, i ≠ j → j ≠ l → i ≠ l →
    |p i l - 1 / 2| ≤ |p i j - 1 / 2| + |p j l - 1 / 2|

namespace AdmissibleMatrix

variable {n : ℕ} (P : AdmissibleMatrix n)

def ge (i j : Fin n) : Prop := P.gt i j ∨ i = j

lemma gt_ne {i j : Fin n} (h : P.gt i j) : i ≠ j := by
  intro heq
  subst heq
  exact P.irrefl i h

lemma gt_asymm {i j : Fin n} (h : P.gt i j) : ¬ P.gt j i := by
  intro h2
  exact P.irrefl i (P.trans i j i h h2)

lemma ge_refl (i : Fin n) : P.ge i i := Or.inr rfl

lemma ge_trans {i j l : Fin n} (h1 : P.ge i j) (h2 : P.ge j l) : P.ge i l := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (P.trans i j l h1 h2)
    · exact Or.inl h1
  · exact h2

lemma ge_of_gt {i j : Fin n} (h : P.gt i j) : P.ge i j := Or.inl h

lemma gt_of_gt_ge {i j l : Fin n} (h1 : P.gt i j) (h2 : P.ge j l) : P.gt i l := by
  rcases h2 with h2 | rfl
  · exact P.trans i j l h1 h2
  · exact h1

lemma gt_of_ge_gt {i j l : Fin n} (h1 : P.ge i j) (h2 : P.gt j l) : P.gt i l := by
  rcases h1 with h1 | rfl
  · exact P.trans i j l h1 h2
  · exact h2

lemma ge_total (i j : Fin n) : P.ge i j ∨ P.ge j i := by
  by_cases h : i = j
  · exact Or.inl (Or.inr h)
  · rcases P.trichotomy i j h with h1 | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h2)

lemma gt_or_ge (i j : Fin n) : P.gt i j ∨ P.ge j i := by
  by_cases h : i = j
  · exact Or.inr (Or.inr h.symm)
  · rcases P.trichotomy i j h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

lemma lt_half_of_gt_symm {i j : Fin n} (h : P.gt j i) : P.p i j < 1 / 2 := by
  have hne : i ≠ j := (P.gt_ne h).symm
  have h1 := P.skew i j hne
  have h2 := P.consistent j i h
  linarith

lemma gt_iff_half_lt {i j : Fin n} (hne : i ≠ j) : P.gt i j ↔ (1 : ℝ) / 2 < P.p i j := by
  constructor
  · exact P.consistent i j
  · intro h
    rcases P.trichotomy i j hne with h1 | h2
    · exact h1
    · exfalso
      have := P.lt_half_of_gt_symm h2
      linarith

def delta (i j : Fin n) : ℝ :=
  if i = j then 0 else |P.p i j - 1 / 2|

lemma delta_self (i : Fin n) : P.delta i i = 0 := if_pos rfl

lemma delta_of_ne {i j : Fin n} (hne : i ≠ j) : P.delta i j = |P.p i j - 1 / 2| := if_neg hne

lemma delta_nonneg (i j : Fin n) : 0 ≤ P.delta i j := by
  unfold delta
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

lemma delta_le_half (i j : Fin n) : P.delta i j ≤ 1 / 2 := by
  unfold delta
  split_ifs with h
  · norm_num
  · obtain ⟨h0, h1⟩ := P.prob_mem i j h
    rw [abs_le]
    constructor <;> linarith

lemma delta_symm (i j : Fin n) : P.delta i j = P.delta j i := by
  unfold delta
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    rw [if_neg h, if_neg h']
    have hsk := P.skew i j h
    have heq : P.p j i - 1 / 2 = -(P.p i j - 1 / 2) := by linarith
    rw [heq, abs_neg]

lemma delta_of_gt {i j : Fin n} (h : P.gt i j) : P.delta i j = P.p i j - 1 / 2 := by
  rw [P.delta_of_ne (P.gt_ne h)]
  have hlt := P.consistent i j h
  exact abs_of_pos (by linarith)

lemma delta_pos_of_ne {i j : Fin n} (hne : i ≠ j) : 0 < P.delta i j := by
  rcases P.trichotomy i j hne with h | h
  · rw [P.delta_of_gt h]
    have := P.consistent i j h
    linarith
  · rw [P.delta_symm, P.delta_of_gt h]
    have := P.consistent j i h
    linarith

lemma delta_eq_zero_iff (i j : Fin n) : P.delta i j = 0 ↔ i = j := by
  constructor
  · intro h
    by_contra hne
    linarith [P.delta_pos_of_ne hne]
  · intro h
    subst h
    exact P.delta_self i

-- Lemma 3.1(1): Metric triangle inequality for delta (all i, j, l)
lemma delta_triangle (i j l : Fin n) : P.delta i l ≤ P.delta i j + P.delta j l := by
  by_cases hij : i = j
  · subst hij; simp [P.delta_self]
  by_cases hjl : j = l
  · subst hjl; simp [P.delta_self]
  by_cases hil : i = l
  · subst hil; rw [P.delta_self]; linarith [P.delta_nonneg i j, P.delta_nonneg j i]
  rw [P.delta_of_ne hil, P.delta_of_ne hij, P.delta_of_ne hjl]
  exact P.sti i j l hij hjl hil

-- Lemma 3.1(2): Chain monotonicity of delta along gt/ge chains
lemma delta_mono_chain {a b c d : Fin n}
    (hab : P.ge a b) (hbc : P.ge b c) (hcd : P.ge c d) :
    P.delta b c ≤ P.delta a d := by
  rcases hbc with hbc | rfl
  · have hbd : P.delta b c ≤ P.delta b d := by
      rcases hcd with hcd | rfl
      · rw [P.delta_of_gt hbc, P.delta_of_gt (P.trans b c d hbc hcd)]
        have hs := P.sst b c d hbc hcd
        have := le_trans (le_max_left _ _) hs
        linarith
      · exact le_rfl
    have had : P.delta b d ≤ P.delta a d := by
      have hbd_gt : P.gt b d := P.gt_of_gt_ge hbc hcd
      rcases hab with hab | rfl
      · rw [P.delta_of_gt hbd_gt, P.delta_of_gt (P.trans a b d hab hbd_gt)]
        have hs := P.sst a b d hab hbd_gt
        have := le_trans (le_max_right _ _) hs
        linarith
      · exact le_rfl
    exact le_trans hbd had
  · rw [P.delta_self]
    exact P.delta_nonneg a d

-- Lemma 3.1(3): Outcome reversal
def rev : AdmissibleMatrix n where
  gt i j := P.gt j i
  irrefl i := P.irrefl i
  trans i j l h1 h2 := P.trans l j i h2 h1
  trichotomy i j hne := (P.trichotomy i j hne).symm
  p i j := P.p j i
  prob_mem i j hne := P.prob_mem j i hne.symm
  skew i j hne := P.skew j i hne.symm
  consistent i j h := P.consistent j i h
  sst i j l h1 h2 := by
    rw [max_comm]
    exact P.sst l j i h2 h1
  sti i j l hij hjl hil := by
    have h1 := P.sti l j i hjl.symm hij.symm hil.symm
    linarith

@[simp]
lemma rev_delta (i j : Fin n) : P.rev.delta i j = P.delta i j := by
  unfold delta rev
  dsimp only
  by_cases h : i = j
  · simp [h]
  · rw [if_neg h, if_neg h]
    have hsk := P.skew i j h
    have heq : P.p j i - 1 / 2 = -(P.p i j - 1 / 2) := by linarith
    rw [heq, abs_neg]

@[simp]
lemma rev_rev : P.rev.rev = P := by
  cases P
  rfl

-- Subset ranking, top-k', bottom-(m-k'), best and worst elements
def subRank (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  (S.filter (fun j => P.gt j i)).card

lemma subRank_lt_of_gt {S : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ S) (hgt : P.gt i j) : P.subRank S i < P.subRank S j := by
  unfold subRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, P.trans x i j hx.2 hgt⟩
  · intro heq
    have hmem : i ∈ S.filter (fun x => P.gt x j) := Finset.mem_filter.mpr ⟨hi, hgt⟩
    rw [← heq] at hmem
    exact P.irrefl i (Finset.mem_filter.mp hmem).2

lemma subRank_injOn (S : Finset (Fin n)) : Set.InjOn (P.subRank S) (S : Set (Fin n)) := by
  intro a ha b hb heq
  by_contra hne
  rcases P.trichotomy a b hne with h | h
  · exact ne_of_lt (P.subRank_lt_of_gt ha h) heq
  · exact ne_of_gt (P.subRank_lt_of_gt hb h) heq

lemma subRank_lt_card {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    P.subRank S i < S.card := by
  unfold subRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · exact Finset.filter_subset _ _
  · intro heq
    have hmem : i ∈ S.filter (fun j => P.gt j i) := by rw [heq]; exact hi
    exact P.irrefl i (Finset.mem_filter.mp hmem).2

lemma subRank_image_eq_range (S : Finset (Fin n)) :
    S.image (P.subRank S) = Finset.range S.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (P.subRank_lt_card hx)
  · rw [Finset.card_image_of_injOn (P.subRank_injOn S), Finset.card_range]

lemma exists_subRank {S : Finset (Fin n)} {r : ℕ} (hr : r < S.card) :
    ∃ x ∈ S, P.subRank S x = r := by
  have hmem : r ∈ S.image (P.subRank S) := by
    rw [P.subRank_image_eq_range]
    exact Finset.mem_range.mpr hr
  exact Finset.mem_image.mp hmem

lemma subRank_lt_iff_gt {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    P.subRank S i < P.subRank S j ↔ P.gt i j := by
  constructor
  · intro hlt
    by_cases heq : i = j
    · subst heq; omega
    · rcases P.trichotomy i j heq with h | h
      · exact h
      · exfalso
        have := P.subRank_lt_of_gt hj h
        omega
  · exact P.subRank_lt_of_gt hi

lemma subRank_rev {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    P.rev.subRank S i + P.subRank S i + 1 = S.card := by
  unfold subRank rev
  dsimp only
  have hdisj1 : Disjoint (S.filter (fun j => P.gt i j)) (S.filter (fun j => P.gt j i)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact P.gt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  have hunion : (S.filter (fun j => P.gt i j)) ∪ (S.filter (fun j => P.gt j i)) = S.erase i := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hx, hgt⟩ | ⟨hx, hgt⟩)
      · exact ⟨(P.gt_ne hgt).symm, hx⟩
      · exact ⟨P.gt_ne hgt, hx⟩
    · rintro ⟨hne, hx⟩
      rcases P.trichotomy i x hne.symm with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hcard : (S.filter (fun j => P.gt i j)).card + (S.filter (fun j => P.gt j i)).card =
      (S.erase i).card := by
    rw [← Finset.card_union_of_disjoint hdisj1, hunion]
  have herase := Finset.card_erase_add_one hi
  omega

-- Global ranking equivalence r_0 > r_1 > ... > r_{n-1}
def rankOf (i : Fin n) : ℕ := P.subRank Finset.univ i

def rankEquiv : Fin n ≃ Fin n :=
  Equiv.ofBijective
    (fun r : Fin n => Classical.choose (P.exists_subRank (S := Finset.univ) (r := r.val)
      (by simp)))
    (by
      have hspec : ∀ r : Fin n,
          P.rankOf (Classical.choose (P.exists_subRank (S := Finset.univ) (r := r.val)
            (by simp))) = r.val := fun r =>
        (Classical.choose_spec (P.exists_subRank (S := Finset.univ) (r := r.val)
          (by simp))).2
      rw [← Finite.injective_iff_bijective]
      intro a b hab
      dsimp only at hab
      have ha := hspec a
      have hb := hspec b
      rw [hab] at ha
      exact Fin.ext (ha.symm.trans hb))

lemma rankOf_rankEquiv (r : Fin n) : P.rankOf (P.rankEquiv r) = r.val :=
  (Classical.choose_spec (P.exists_subRank (S := Finset.univ) (r := r.val)
    (by simp))).2

lemma rankEquiv_symm_val (i : Fin n) : (P.rankEquiv.symm i).val = P.rankOf i := by
  have h := P.rankOf_rankEquiv (P.rankEquiv.symm i)
  simpa using h.symm

lemma gt_rankEquiv_iff (a b : Fin n) : P.gt (P.rankEquiv a) (P.rankEquiv b) ↔ a < b := by
  have h := P.subRank_lt_iff_gt (S := Finset.univ)
    (Finset.mem_univ (P.rankEquiv a)) (Finset.mem_univ (P.rankEquiv b))
  change P.rankOf (P.rankEquiv a) < P.rankOf (P.rankEquiv b) ↔ P.gt (P.rankEquiv a) (P.rankEquiv b) at h
  rw [P.rankOf_rankEquiv, P.rankOf_rankEquiv] at h
  exact h.symm

def topKSet (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => P.rankOf i < k)

lemma mem_topKSet_iff (k : ℕ) (i : Fin n) : i ∈ P.topKSet k ↔ P.rankOf i < k := by
  simp [topKSet]

lemma topKSet_eq_image (k : ℕ) :
    P.topKSet k = (Finset.univ.filter (fun r : Fin n => r.val < k)).image P.rankEquiv := by
  ext i
  simp only [topKSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hi
    refine ⟨P.rankEquiv.symm i, ?_, P.rankEquiv.apply_symm_apply i⟩
    rwa [P.rankEquiv_symm_val]
  · rintro ⟨r, hr, rfl⟩
    rwa [P.rankOf_rankEquiv]

lemma card_topKSet {k : ℕ} (hk : k ≤ n) : (P.topKSet k).card = k := by
  rw [P.topKSet_eq_image, Finset.card_image_of_injective _ P.rankEquiv.injective]
  have heq : (Finset.univ.filter (fun r : Fin n => r.val < k)).image Fin.val = Finset.range k := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hk⟩, hm, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

-- Per-item gap g_i matching question.json verbatim
def gap (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) (i : Fin n) : ℝ :=
  if i ∈ P.topKSet k then
    P.delta i (P.rankEquiv ⟨k, hkn⟩)
  else
    P.delta (P.rankEquiv ⟨k - 1, by omega⟩) i

lemma gap_pos {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (i : Fin n) :
    0 < P.gap k hk1 hkn i := by
  unfold gap
  split_ifs with hi
  · apply P.delta_pos_of_ne
    intro heq
    rw [mem_topKSet_iff, heq, P.rankOf_rankEquiv] at hi
    dsimp only at hi
    omega
  · apply P.delta_pos_of_ne
    intro heq
    rw [mem_topKSet_iff, ← heq, P.rankOf_rankEquiv] at hi
    dsimp only at hi
    omega

lemma gap_le_half {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (i : Fin n) :
    P.gap k hk1 hkn i ≤ 1 / 2 := by
  unfold gap
  split_ifs <;> exact P.delta_le_half _ _

-- Subset top and bottom sets, bestOf and worstOf
def subTop (S : Finset (Fin n)) (k' : ℕ) : Finset (Fin n) :=
  S.filter (fun i => P.subRank S i < k')

def subBot (S : Finset (Fin n)) (k' : ℕ) : Finset (Fin n) :=
  S \ P.subTop S k'

lemma subTop_subset (S : Finset (Fin n)) (k' : ℕ) : P.subTop S k' ⊆ S :=
  Finset.filter_subset _ _

lemma subBot_subset (S : Finset (Fin n)) (k' : ℕ) : P.subBot S k' ⊆ S :=
  Finset.sdiff_subset

lemma mem_subBot_iff {S : Finset (Fin n)} {k' : ℕ} {i : Fin n} :
    i ∈ P.subBot S k' ↔ i ∈ S ∧ k' ≤ P.subRank S i := by
  simp only [subBot, subTop, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩

lemma card_subTop {S : Finset (Fin n)} {k' : ℕ} (hk' : k' ≤ S.card) :
    (P.subTop S k').card = k' := by
  have himg : (P.subTop S k').image (P.subRank S) = Finset.range k' := by
    ext r
    simp only [Finset.mem_image, subTop, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨x, ⟨_, hrx⟩, rfl⟩; exact hrx
    · intro hr
      obtain ⟨x, hx, hrx⟩ := P.exists_subRank (lt_of_lt_of_le hr hk')
      exact ⟨x, ⟨hx, hrx.symm ▸ hr⟩, hrx⟩
  rw [← Finset.card_image_of_injOn ((P.subRank_injOn S).mono (P.subTop_subset S k')),
    himg, Finset.card_range]

lemma card_subBot {S : Finset (Fin n)} {k' : ℕ} (hk' : k' ≤ S.card) :
    (P.subBot S k').card = S.card - k' := by
  rw [subBot, Finset.card_sdiff, Finset.inter_eq_left.mpr (P.subTop_subset S k'), P.card_subTop hk']

lemma gt_of_subTop_subBot {S : Finset (Fin n)} {k' : ℕ} {a b : Fin n}
    (ha : a ∈ P.subTop S k') (hb : b ∈ P.subBot S k') : P.gt a b := by
  rw [subTop, Finset.mem_filter] at ha
  rw [P.mem_subBot_iff] at hb
  exact (P.subRank_lt_iff_gt ha.1 hb.1).mp (lt_of_lt_of_le ha.2 hb.2)

lemma subTop_rev {S : Finset (Fin n)} {k' : ℕ} (hk' : k' ≤ S.card) :
    P.rev.subTop S (S.card - k') = P.subBot S k' := by
  ext i
  simp only [subTop, Finset.mem_filter, P.mem_subBot_iff]
  constructor
  · rintro ⟨hi, hlt⟩
    have hsum := P.subRank_rev hi
    exact ⟨hi, by omega⟩
  · rintro ⟨hi, hle⟩
    have hsum := P.subRank_rev hi
    exact ⟨hi, by omega⟩

lemma subBot_rev {S : Finset (Fin n)} {k' : ℕ} (hk' : k' ≤ S.card) :
    P.rev.subBot S (S.card - k') = P.subTop S k' := by
  ext i
  rw [P.rev.mem_subBot_iff, subTop, Finset.mem_filter]
  constructor
  · rintro ⟨hi, hge⟩
    have hsum := P.subRank_rev hi
    exact ⟨hi, by omega⟩
  · rintro ⟨hi, hlt⟩
    have hsum := P.subRank_rev hi
    exact ⟨hi, by omega⟩

def bestOf (S : Finset (Fin n)) (hS : S.Nonempty) : Fin n :=
  Classical.choose (P.exists_subRank (Finset.card_pos.mpr hS))

lemma bestOf_mem (S : Finset (Fin n)) (hS : S.Nonempty) : P.bestOf S hS ∈ S :=
  (Classical.choose_spec (P.exists_subRank (Finset.card_pos.mpr hS))).1

lemma bestOf_subRank (S : Finset (Fin n)) (hS : S.Nonempty) :
    P.subRank S (P.bestOf S hS) = 0 :=
  (Classical.choose_spec (P.exists_subRank (Finset.card_pos.mpr hS))).2

lemma bestOf_ge (S : Finset (Fin n)) (hS : S.Nonempty) {x : Fin n} (hx : x ∈ S) :
    P.ge (P.bestOf S hS) x := by
  by_cases heq : P.bestOf S hS = x
  · exact Or.inr heq
  · left
    apply (P.subRank_lt_iff_gt (P.bestOf_mem S hS) hx).mp
    rw [P.bestOf_subRank S hS]
    have hne : P.subRank S x ≠ 0 := by
      intro hz
      apply heq
      exact P.subRank_injOn S (P.bestOf_mem S hS) hx (by rw [P.bestOf_subRank, hz])
    omega

def worstOf (S : Finset (Fin n)) (hS : S.Nonempty) : Fin n :=
  P.rev.bestOf S hS

lemma worstOf_mem (S : Finset (Fin n)) (hS : S.Nonempty) : P.worstOf S hS ∈ S :=
  P.rev.bestOf_mem S hS

lemma ge_worstOf (S : Finset (Fin n)) (hS : S.Nonempty) {x : Fin n} (hx : x ∈ S) :
    P.ge x (P.worstOf S hS) := by
  have h := P.rev.bestOf_ge S hS hx
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr h.symm

lemma worstOf_subRank (S : Finset (Fin n)) (hS : S.Nonempty) :
    P.subRank S (P.worstOf S hS) = S.card - 1 := by
  have h1 := P.rev.bestOf_subRank S hS
  have h2 := P.subRank_rev (P.worstOf_mem S hS)
  change P.rev.subRank S (P.worstOf S hS) = 0 at h1
  omega

lemma worstOf_subTop_subRank {S : Finset (Fin n)} {k' : ℕ}
    (hk1 : 1 ≤ k') (hks : k' ≤ S.card)
    (hT : (P.subTop S k').Nonempty) :
    P.subRank S (P.worstOf (P.subTop S k') hT) = k' - 1 := by
  set u := P.worstOf (P.subTop S k') hT
  have huT : u ∈ P.subTop S k' := P.worstOf_mem _ hT
  have huS : u ∈ S := P.subTop_subset S k' huT
  have hle : P.subRank S u ≤ k' - 1 := by
    have := (Finset.mem_filter.mp huT).2
    omega
  have hge : k' - 1 ≤ P.subRank S u := by
    obtain ⟨w, hwS, hwr⟩ := P.exists_subRank (show k' - 1 < S.card by omega)
    have hwT : w ∈ P.subTop S k' := Finset.mem_filter.mpr ⟨hwS, by omega⟩
    have hwu : P.ge w u := P.ge_worstOf (P.subTop S k') hT hwT
    rcases hwu with hgt | heq
    · have := P.subRank_lt_of_gt hwS hgt
      omega
    · rw [← heq, hwr]
  omega

lemma bestOf_subBot_subRank {S : Finset (Fin n)} {k' : ℕ}
    (hks : k' < S.card) (hB : (P.subBot S k').Nonempty) :
    P.subRank S (P.bestOf (P.subBot S k') hB) = k' := by
  set v := P.bestOf (P.subBot S k') hB
  have hvB : v ∈ P.subBot S k' := P.bestOf_mem _ hB
  have hvS : v ∈ S := P.subBot_subset S k' hvB
  have hge : k' ≤ P.subRank S v := (P.mem_subBot_iff.mp hvB).2
  have hle : P.subRank S v ≤ k' := by
    obtain ⟨w, hwS, hwr⟩ := P.exists_subRank hks
    have hwB : w ∈ P.subBot S k' := P.mem_subBot_iff.mpr ⟨hwS, by omega⟩
    have hvw : P.ge v w := P.bestOf_ge (P.subBot S k') hB hwB
    rcases hvw with hgt | heq
    · have := P.subRank_lt_of_gt hvS hgt
      omega
    · rw [heq, hwr]
  omega

-- Lemma 3.1(4): Subset restriction preserves gap lower bounds
lemma subset_gap_mono {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {A R : Finset (Fin n)} (hA : A ⊆ P.topKSet k)
    (hR : R ⊆ Finset.univ \ P.topKSet k) :
    let S := Finset.univ \ (A ∪ R)
    let k' := k - A.card
    ∀ (_hk'1 : 1 ≤ k') (_hk's : k' < S.card),
      P.subTop S k' = S ∩ P.topKSet k ∧
      P.subBot S k' = S \ P.topKSet k ∧
      (∀ (hT : (P.subTop S k').Nonempty) (hB : (P.subBot S k').Nonempty),
        (∀ u ∈ P.subTop S k', P.gap k hk1 hkn u ≤ P.delta u (P.bestOf (P.subBot S k') hB)) ∧
        (∀ v ∈ P.subBot S k', P.gap k hk1 hkn v ≤ P.delta (P.worstOf (P.subTop S k') hT) v)) := by
  intro S k' _hk'1 hk's
  have hdisjAR : Disjoint A R := by
    rw [Finset.disjoint_left]
    intro x hxA hxR
    have := (Finset.mem_sdiff.mp (hR hxR)).2
    exact this (hA hxA)
  have hSTop : S ∩ P.topKSet k = P.topKSet k \ A := by
    ext x
    simp only [S, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
      true_and, not_or]
    constructor
    · rintro ⟨⟨hxA, _⟩, hxT⟩; exact ⟨hxT, hxA⟩
    · rintro ⟨hxT, hxA⟩
      refine ⟨⟨hxA, ?_⟩, hxT⟩
      intro hxR
      exact (Finset.mem_sdiff.mp (hR hxR)).2 hxT
  have hcardSTop : (S ∩ P.topKSet k).card = k' := by
    rw [hSTop, Finset.card_sdiff, Finset.inter_eq_left.mpr hA, P.card_topKSet (le_of_lt hkn)]
  have hsubTop_eq : P.subTop S k' = S ∩ P.topKSet k := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hxS : x ∈ S := P.subTop_subset S k' hx
      by_contra hxnot
      have hxB : x ∉ P.topKSet k := fun h => hxnot (Finset.mem_inter.mpr ⟨hxS, h⟩)
      have hsub : S ∩ P.topKSet k ⊆ S.filter (fun j => P.gt j x) := by
        intro j hj
        rw [Finset.mem_inter] at hj
        refine Finset.mem_filter.mpr ⟨hj.1, ?_⟩
        apply (P.subRank_lt_iff_gt (Finset.mem_univ j) (Finset.mem_univ x)).mp
        have h1 : P.rankOf j < k := (P.mem_topKSet_iff k j).mp hj.2
        have h2 : ¬ P.rankOf x < k := fun h => hxB ((P.mem_topKSet_iff k x).mpr h)
        change P.rankOf j < P.rankOf x
        omega
      have hcard := Finset.card_le_card hsub
      rw [hcardSTop] at hcard
      have hlt : P.subRank S x < k' := (Finset.mem_filter.mp hx).2
      unfold subRank at hlt
      omega
    · rw [hcardSTop, P.card_subTop (le_of_lt hk's)]
  have hsubBot_eq : P.subBot S k' = S \ P.topKSet k := by
    ext x
    simp only [subBot, hsubTop_eq, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  refine ⟨hsubTop_eq, hsubBot_eq, ?_⟩
  intro hT hB
  set ustar := P.worstOf (P.subTop S k') hT
  set vstar := P.bestOf (P.subBot S k') hB
  have hu_top : ustar ∈ P.topKSet k := by
    have h : ustar ∈ P.subTop S k' := P.worstOf_mem _ hT
    rw [hsubTop_eq] at h
    exact (Finset.mem_inter.mp h).2
  have hv_bot : vstar ∉ P.topKSet k := by
    have h : vstar ∈ P.subBot S k' := P.bestOf_mem _ hB
    rw [hsubBot_eq] at h
    exact (Finset.mem_sdiff.mp h).2
  have hrk_ge : P.ge ustar (P.rankEquiv ⟨k - 1, by omega⟩) := by
    have hru : P.rankOf ustar ≤ k - 1 := by
      have := (P.mem_topKSet_iff k ustar).mp hu_top
      omega
    by_cases heq : ustar = P.rankEquiv ⟨k - 1, by omega⟩
    · exact Or.inr heq
    · left
      apply (P.subRank_lt_iff_gt (Finset.mem_univ _) (Finset.mem_univ _)).mp
      change P.rankOf ustar < P.rankOf (P.rankEquiv ⟨k - 1, by omega⟩)
      rw [P.rankOf_rankEquiv]
      have hne : P.rankOf ustar ≠ k - 1 := by
        intro h
        apply heq
        exact P.subRank_injOn Finset.univ (Finset.mem_univ _) (Finset.mem_univ _)
          (by change P.rankOf ustar = P.rankOf _; rw [h, P.rankOf_rankEquiv])
      dsimp only
      omega
  have hrk1_ge : P.ge (P.rankEquiv ⟨k, hkn⟩) vstar := by
    have hrv : k ≤ P.rankOf vstar := by
      have := mt (P.mem_topKSet_iff k vstar).mpr hv_bot
      omega
    by_cases heq : P.rankEquiv ⟨k, hkn⟩ = vstar
    · exact Or.inr heq
    · left
      apply (P.subRank_lt_iff_gt (Finset.mem_univ _) (Finset.mem_univ _)).mp
      change P.rankOf (P.rankEquiv ⟨k, hkn⟩) < P.rankOf vstar
      rw [P.rankOf_rankEquiv]
      have hne : P.rankOf vstar ≠ k := by
        intro h
        apply heq
        exact P.subRank_injOn Finset.univ (Finset.mem_univ _) (Finset.mem_univ _)
          (by change P.rankOf _ = P.rankOf vstar; rw [h, P.rankOf_rankEquiv])
      dsimp only
      omega
  constructor
  · intro u hu
    have hu_in : u ∈ P.topKSet k := by
      rw [hsubTop_eq] at hu
      exact (Finset.mem_inter.mp hu).2
    unfold gap
    rw [if_pos hu_in]
    have hgt : P.gt u (P.rankEquiv ⟨k, hkn⟩) := by
      apply (P.subRank_lt_iff_gt (Finset.mem_univ _) (Finset.mem_univ _)).mp
      change P.rankOf u < P.rankOf (P.rankEquiv ⟨k, hkn⟩)
      rw [P.rankOf_rankEquiv]
      exact (P.mem_topKSet_iff k u).mp hu_in
    exact P.delta_mono_chain (P.ge_refl u) (P.ge_of_gt hgt) hrk1_ge
  · intro v hv
    have hv_not : v ∉ P.topKSet k := by
      rw [hsubBot_eq] at hv
      exact (Finset.mem_sdiff.mp hv).2
    unfold gap
    rw [if_neg hv_not]
    have hgt : P.gt (P.rankEquiv ⟨k - 1, by omega⟩) v := by
      apply (P.subRank_lt_iff_gt (Finset.mem_univ _) (Finset.mem_univ _)).mp
      change P.rankOf (P.rankEquiv ⟨k - 1, by omega⟩) < P.rankOf v
      rw [P.rankOf_rankEquiv]
      have := mt (P.mem_topKSet_iff k v).mpr hv_not
      dsimp only
      omega
    exact P.delta_mono_chain hrk_ge (P.ge_of_gt hgt) (P.ge_refl v)

-- Section 2: Definition 3.2, Lemma 3.3, and Lemma 3.4

-- Definition 3.2: epsilon-PAC top-k' set
def IsPACTopK (S : Finset (Fin n)) (k' : ℕ) (ε : ℝ) (T : Finset (Fin n)) : Prop :=
  T ⊆ S ∧ T.card = k' ∧ ∀ a ∈ T, ∀ b ∈ S \ T, P.gt b a → P.delta b a ≤ ε

lemma isPACTopK_mono_eps {S T : Finset (Fin n)} {k' : ℕ} {ε₁ ε₂ : ℝ}
    (h : P.IsPACTopK S k' ε₁ T) (hle : ε₁ ≤ ε₂) : P.IsPACTopK S k' ε₂ T :=
  ⟨h.1, h.2.1, fun a ha b hb hgt => le_trans (h.2.2 a ha b hb hgt) hle⟩

-- Lemma 3.3: Composition of epsilon-PAC reductions
lemma isPACTopK_compose {S S' T : Finset (Fin n)} {k' : ℕ} {ε₁ ε₂ : ℝ}
    (hsub : S' ⊆ S) (hk' : k' ≤ S'.card) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hP1 : ∀ u ∈ P.subTop S' k', ∀ v ∈ S \ S', P.gt v u → P.delta v u ≤ ε₁)
    (hP2 : P.IsPACTopK S' k' ε₂ T) :
    P.IsPACTopK S k' (ε₁ + ε₂) T := by
  refine ⟨Finset.Subset.trans hP2.1 hsub, hP2.2.1, ?_⟩
  intro a ha b hb hgt
  by_cases hbS' : b ∈ S'
  · have hb_diff : b ∈ S' \ T := Finset.mem_sdiff.mpr ⟨hbS', (Finset.mem_sdiff.mp hb).2⟩
    linarith [hP2.2.2 a ha b hb_diff hgt]
  · have hb_out : b ∈ S \ S' := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1, hbS'⟩
    by_cases haTop : a ∈ P.subTop S' k'
    · linarith [hP1 a haTop b hb_out hgt]
    · have hne_sub : ¬ (P.subTop S' k' ⊆ T) := by
        intro hsubT
        have heq := Finset.eq_of_subset_of_card_le hsubT
          (by rw [hP2.2.1, P.card_subTop hk'])
        rw [← heq] at ha
        exact haTop ha
      obtain ⟨w, hwTop, hwNotT⟩ := Finset.not_subset.mp hne_sub
      have hwS' : w ∈ S' := P.subTop_subset S' k' hwTop
      have haBot : a ∈ P.subBot S' k' := Finset.mem_sdiff.mpr ⟨hP2.1 ha, haTop⟩
      have hwa : P.gt w a := P.gt_of_subTop_subBot hwTop haBot
      have hwa_delta : P.delta w a ≤ ε₂ :=
        hP2.2.2 a ha w (Finset.mem_sdiff.mpr ⟨hwS', hwNotT⟩) hwa
      rcases P.gt_or_ge b w with hbw | hwb
      · have hbw_delta : P.delta b w ≤ ε₁ := hP1 w hwTop b hb_out hbw
        have htri := P.delta_triangle b w a
        linarith
      · have hmono := P.delta_mono_chain hwb (P.ge_of_gt hgt) (P.ge_refl a)
        linarith

-- Helper for Lemma 3.4(1): worst of T is within eps of u*
lemma pac_worst_anchor_aux {S T : Finset (Fin n)} {k' : ℕ} {ε : ℝ}
    (hk1 : 1 ≤ k') (hks : k' < S.card) (hε : 0 ≤ ε)
    (hPAC : P.IsPACTopK S k' ε T)
    (hTne : T.Nonempty) (hTopNe : (P.subTop S k').Nonempty) :
    let ustar := P.worstOf (P.subTop S k') hTopNe
    let amin := P.worstOf T hTne
    P.ge ustar amin ∧ P.delta ustar amin ≤ ε := by
  intro ustar amin
  have huS : ustar ∈ S := P.subTop_subset S k' (P.worstOf_mem _ hTopNe)
  have haS : amin ∈ S := hPAC.1 (P.worstOf_mem _ hTne)
  have hru : P.subRank S ustar = k' - 1 := P.worstOf_subTop_subRank hk1 (le_of_lt hks) hTopNe
  have hge_ua : P.ge ustar amin := by
    by_contra hnot
    have hgt_au : P.gt amin ustar := by
      rcases P.gt_or_ge amin ustar with h | h
      · exact h
      · exact absurd h hnot
    have hsub : T ⊆ S.filter (fun x => P.subRank S x < k' - 1) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨hPAC.1 hx, ?_⟩
      have hgt_xu : P.gt x ustar := P.gt_of_ge_gt (P.ge_worstOf T hTne hx) hgt_au
      have := P.subRank_lt_of_gt (hPAC.1 hx) hgt_xu
      omega
    have hcard : T.card ≤ (P.subTop S (k' - 1)).card := Finset.card_le_card hsub
    rw [hPAC.2.1, P.card_subTop (by omega)] at hcard
    omega
  refine ⟨hge_ua, ?_⟩
  rcases hge_ua with hgt_ua | heq_ua
  · have ha_not_top : amin ∉ P.subTop S k' := by
      intro hmem
      have hlt := (Finset.mem_filter.mp hmem).2
      have hgt_r := P.subRank_lt_of_gt huS hgt_ua
      omega
    have hnot_sub : ¬ (P.subTop S k' ⊆ T) := by
      intro hsub
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [hPAC.2.1, P.card_subTop (le_of_lt hks)])
      rw [heq] at ha_not_top
      exact ha_not_top (P.worstOf_mem _ hTne)
    obtain ⟨b, hbTop, hbNotT⟩ := Finset.not_subset.mp hnot_sub
    have hb_ge_u : P.ge b ustar := P.ge_worstOf (P.subTop S k') hTopNe hbTop
    have hb_gt_a : P.gt b amin := P.gt_of_ge_gt hb_ge_u hgt_ua
    have hb_diff : b ∈ S \ T := Finset.mem_sdiff.mpr ⟨P.subTop_subset S k' hbTop, hbNotT⟩
    have h1 := P.delta_mono_chain hb_ge_u (P.ge_of_gt hgt_ua) (P.ge_refl amin)
    have h2 := hPAC.2.2 amin (P.worstOf_mem _ hTne) b hb_diff hb_gt_a
    exact le_trans h1 h2
  · rw [heq_ua, P.delta_self]
    exact hε

-- Reversal preserves IsPACTopK on complements
lemma isPACTopK_rev_sdiff {S T : Finset (Fin n)} {k' : ℕ} {ε : ℝ}
    (hPAC : P.IsPACTopK S k' ε T) :
    P.rev.IsPACTopK S (S.card - k') ε (S \ T) := by
  refine ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPAC.1, hPAC.2.1], ?_⟩
  intro a ha b hb hgt
  rw [Finset.sdiff_sdiff_eq_self hPAC.1] at hb
  rw [P.rev_delta, P.delta_symm]
  exact hPAC.2.2 b hb a ha hgt

-- Lemma 3.4: Anchor approximation from an epsilon-PAC top-k' set
lemma anchor_approx {S T : Finset (Fin n)} {k' : ℕ} {ε : ℝ}
    (hk1 : 1 ≤ k') (hks : k' < S.card) (hε : 0 ≤ ε)
    (hPAC : P.IsPACTopK S k' ε T)
    (hTne : T.Nonempty) (hBne : (S \ T).Nonempty)
    (hTopNe : (P.subTop S k').Nonempty) (hBotNe : (P.subBot S k').Nonempty)
    {ahat bhat : Fin n}
    (ha_mem : ahat ∈ T) (hb_mem : bhat ∈ S \ T)
    (ha_eps : P.delta ahat (P.worstOf T hTne) ≤ ε)
    (hb_eps : P.delta (P.bestOf (S \ T) hBne) bhat ≤ ε) :
    let ustar := P.worstOf (P.subTop S k') hTopNe
    let vstar := P.bestOf (P.subBot S k') hBotNe
    -- (1) Anchor gap bounds
    (P.delta ahat ustar ≤ ε ∧ P.delta bhat vstar ≤ ε) ∧
    -- (2) Safety bounds (strictly for x != bhat and y != ahat, no diagonal p_ii)
    (∀ x ∈ P.subBot S k', x ≠ bhat → P.p x bhat ≤ 1 / 2 + ε) ∧
    (∀ y ∈ P.subTop S k', y ≠ ahat → P.p ahat y ≤ 1 / 2 + ε) ∧
    -- (3) Top-item progress
    (∀ u ∈ P.subTop S k', 4 * ε ≤ P.delta u vstar →
      u ∈ T ∧ P.gt u bhat ∧ 1 / 2 + P.delta u vstar - ε ≤ P.p u bhat) ∧
    -- (4) Bottom-item progress
    (∀ v ∈ P.subBot S k', 4 * ε ≤ P.delta ustar v →
      v ∈ S \ T ∧ P.gt ahat v ∧ 1 / 2 + P.delta ustar v - ε ≤ P.p ahat v) := by
  intro ustar vstar
  have h1a := P.pac_worst_anchor_aux hk1 hks hε hPAC hTne hTopNe
  have hda : P.delta ahat ustar ≤ ε := by
    by_cases heq : ahat = ustar
    · rw [heq, P.delta_self]; exact hε
    · rcases P.trichotomy ahat ustar heq with hgt | hgt
      · have hmono := P.delta_mono_chain (P.ge_refl ahat) (P.ge_of_gt hgt) h1a.1
        exact le_trans hmono ha_eps
      · have hge_am : P.ge ahat (P.worstOf T hTne) := P.ge_worstOf T hTne ha_mem
        have hmono := P.delta_mono_chain (P.ge_refl ustar) (P.ge_of_gt hgt) hge_am
        rw [P.delta_symm]
        exact le_trans hmono h1a.2
  -- Symmetric bound for bhat via P.rev
  have hPAC_rev := P.isPACTopK_rev_sdiff hPAC
  have hBot_rev : P.rev.subTop S (S.card - k') = P.subBot S k' := P.subTop_rev (le_of_lt hks)
  have hRevTopNe : (P.rev.subTop S (S.card - k')).Nonempty := by rwa [hBot_rev]
  have h1b_raw := P.rev.pac_worst_anchor_aux (k' := S.card - k') (by omega) (by omega)
    hε hPAC_rev hBne hRevTopNe
  have hv_eq : P.rev.worstOf (P.rev.subTop S (S.card - k')) hRevTopNe = vstar := by
    set w := P.rev.worstOf (P.rev.subTop S (S.card - k')) hRevTopNe
    have hmem_rev : w ∈ P.subBot S k' := by
      have h : w ∈ P.rev.subTop S (S.card - k') := P.rev.worstOf_mem _ hRevTopNe
      rwa [hBot_rev] at h
    apply P.subRank_injOn S
    · exact P.subBot_subset S k' hmem_rev
    · exact P.subBot_subset S k' (P.bestOf_mem _ hBotNe)
    · have h1 : P.rev.subRank S w = S.card - k' - 1 :=
        P.rev.worstOf_subTop_subRank (k' := S.card - k') (by omega) (by omega) hRevTopNe
      have h2 := P.subRank_rev (P.subBot_subset S k' hmem_rev)
      have h3 : P.subRank S vstar = k' := P.bestOf_subBot_subRank hks hBotNe
      omega
  have hbmax_eq : P.rev.worstOf (S \ T) hBne = P.bestOf (S \ T) hBne := by
    unfold worstOf
    simp [rev_rev]
  have hb_ge_v : P.ge (P.bestOf (S \ T) hBne) vstar := by
    rcases h1b_raw.1 with h | h
    · exact Or.inl (by rw [← hv_eq, ← hbmax_eq]; exact h)
    · exact Or.inr (by rw [← hv_eq, ← hbmax_eq]; exact h.symm)
  have hbmax_delta : P.delta (P.bestOf (S \ T) hBne) vstar ≤ ε := by
    have h := h1b_raw.2
    rw [hv_eq, hbmax_eq, P.rev_delta, P.delta_symm] at h
    exact h
  have hdb : P.delta bhat vstar ≤ ε := by
    by_cases heq : bhat = vstar
    · rw [heq, P.delta_self]; exact hε
    · rcases P.trichotomy bhat vstar heq with hgt | hgt
      · have hge_b : P.ge (P.bestOf (S \ T) hBne) bhat := P.bestOf_ge (S \ T) hBne hb_mem
        have hmono := P.delta_mono_chain hge_b (P.ge_of_gt hgt) (P.ge_refl vstar)
        exact le_trans hmono hbmax_delta
      · have hmono := P.delta_mono_chain hb_ge_v (P.ge_of_gt hgt) (P.ge_refl bhat)
        rw [P.delta_symm]
        exact le_trans hmono hb_eps
  refine ⟨⟨hda, hdb⟩, ?_, ?_, ?_, ?_⟩
  -- Part (2a): x in subBot \ {bhat}
  · intro x hx hne
    rcases P.trichotomy x bhat hne with hgt | hgt
    · have hvx : P.ge vstar x := P.bestOf_ge (P.subBot S k') hBotNe hx
      have hmono := P.delta_mono_chain hvx (P.ge_of_gt hgt) (P.ge_refl bhat)
      rw [P.delta_of_gt hgt, P.delta_symm vstar bhat] at hmono
      linarith
    · have := P.lt_half_of_gt_symm hgt
      linarith
  -- Part (2b): y in subTop \ {ahat}
  · intro y hy hne
    rcases P.trichotomy ahat y hne.symm with hgt | hgt
    · have hyu : P.ge y ustar := P.ge_worstOf (P.subTop S k') hTopNe hy
      have hmono := P.delta_mono_chain (P.ge_refl ahat) (P.ge_of_gt hgt) hyu
      rw [P.delta_of_gt hgt] at hmono
      linarith
    · have := P.lt_half_of_gt_symm hgt
      linarith
  -- Part (3): u in subTop with delta u vstar >= 4*eps
  · intro u hu hgap
    have huv : P.gt u vstar := P.gt_of_subTop_subBot hu (P.bestOf_mem _ hBotNe)
    have hgap_pos : 0 < P.delta u vstar := P.delta_pos_of_ne (P.gt_ne huv)
    have huT : u ∈ T := by
      by_contra hnot
      have huB : u ∈ S \ T := Finset.mem_sdiff.mpr ⟨P.subTop_subset S k' hu, hnot⟩
      have hmono := P.delta_mono_chain (P.bestOf_ge (S \ T) hBne huB) (P.ge_of_gt huv) (P.ge_refl vstar)
      linarith
    have hub : P.gt u bhat := by
      by_contra hnot
      have hge : P.ge bhat u := by
        rcases P.gt_or_ge u bhat with h | h
        · exact absurd h hnot
        · exact h
      have hmono := P.delta_mono_chain hge (P.ge_of_gt huv) (P.ge_refl vstar)
      linarith
    have htri := P.delta_triangle u bhat vstar
    rw [P.delta_of_gt hub] at htri
    exact ⟨huT, hub, by linarith⟩
  -- Part (4): v in subBot with delta ustar v >= 4*eps
  · intro v hv hgap
    have huv : P.gt ustar v := P.gt_of_subTop_subBot (P.worstOf_mem _ hTopNe) hv
    have hgap_pos : 0 < P.delta ustar v := P.delta_pos_of_ne (P.gt_ne huv)
    have hvB : v ∈ S \ T := by
      refine Finset.mem_sdiff.mpr ⟨P.subBot_subset S k' hv, ?_⟩
      intro hvT
      have hmono := P.delta_mono_chain (P.ge_refl ustar) (P.ge_of_gt huv) (P.ge_worstOf T hTne hvT)
      have h1a2 : P.delta ustar (P.worstOf T hTne) ≤ ε := h1a.2
      linarith
    have hav : P.gt ahat v := by
      by_contra hnot
      have hge : P.ge v ahat := by
        rcases P.gt_or_ge ahat v with h | h
        · exact absurd h hnot
        · exact h
      have hmono := P.delta_mono_chain (P.ge_refl ustar) (P.ge_of_gt huv) hge
      rw [P.delta_symm ustar ahat] at hmono
      linarith
    have htri := P.delta_triangle ustar ahat v
    rw [P.delta_symm ustar ahat, P.delta_of_gt hav] at htri
    exact ⟨hvB, hav, by linarith⟩

end AdmissibleMatrix

-- Section 3: Exact Sequential Randomized Algorithm Framework

def oraclePMF {n : ℕ} (P : AdmissibleMatrix n) (q : QueryPair n) : PMF Bool :=
  PMF.bernoulli ⟨P.p q.1.1 q.1.2, (P.prob_mem q.1.1 q.1.2 q.2).1⟩
    (Subtype.mk_le_mk.mpr (P.prob_mem q.1.1 q.1.2 q.2).2)

@[simp]
lemma oraclePMF_true {n : ℕ} (P : AdmissibleMatrix n) (q : QueryPair n) :
    oraclePMF P q true = ENNReal.ofReal (P.p q.1.1 q.1.2) := by
  unfold oraclePMF
  rw [PMF.bernoulli_apply, Bool.cond_true]
  exact (ENNReal.ofReal_eq_coe_nnreal (P.prob_mem q.1.1 q.1.2 q.2).1).symm

@[simp]
lemma oraclePMF_false {n : ℕ} (P : AdmissibleMatrix n) (q : QueryPair n) :
    oraclePMF P q false = ENNReal.ofReal (1 - P.p q.1.1 q.1.2) := by
  unfold oraclePMF
  rw [PMF.bernoulli_apply, Bool.cond_false]
  have h0 := (P.prob_mem q.1.1 q.1.2 q.2).1
  have h1 := (P.prob_mem q.1.1 q.1.2 q.2).2
  set r : ℝ≥0 := ⟨P.p q.1.1 q.1.2, h0⟩
  have hle : r ≤ 1 := h1
  have hsub : (1 : ℝ≥0) - r = ⟨1 - P.p q.1.1 q.1.2, by linarith⟩ := by
    apply Subtype.ext
    change ((1 - r : ℝ≥0) : ℝ) = 1 - P.p q.1.1 q.1.2
    rw [NNReal.coe_sub hle]
    rfl
  change ((1 - r : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - P.p q.1.1 q.1.2)
  rw [hsub]
  exact (ENNReal.ofReal_eq_coe_nnreal (by linarith)).symm

lemma oraclePMF_swap {n : ℕ} (P : AdmissibleMatrix n) (q : QueryPair n) :
    oraclePMF P q.swap = oraclePMF P.rev q := by
  ext b
  cases b <;> simp [QueryPair.swap, AdmissibleMatrix.rev]

def uniformFinset {α : Type*} (S : Finset α) (hS : S.Nonempty) : PMF α :=
  PMF.ofFinset (fun x => if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S
    (by
      rw [Finset.sum_congr rfl (fun x hx => if_pos hx), Finset.sum_const, nsmul_eq_mul]
      have hpos : (S.card : ℝ≥0∞) ≠ 0 := by
        exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
      exact ENNReal.mul_inv_cancel hpos (ENNReal.natCast_ne_top _))
    (fun x hx => if_neg hx)

@[simp]
lemma uniformFinset_apply {α : Type*} (S : Finset α) (hS : S.Nonempty) (x : α) :
    uniformFinset S hS x = if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := rfl

-- Sequential randomized algorithm: takes no access to P or the order;
-- at each step either halts with output a : α or queries a distinct pair q : QueryPair n
-- and transitions upon observing Bool.
structure SeqAlg (n : ℕ) (α : Type) where
  State : Type
  init : PMF State
  step : State → PMF (α ⊕ (QueryPair n × (Bool → State)))

-- Productive algorithm: guaranteed to issue at least one query before halting.
structure ProdAlg (n : ℕ) (σ : Type) where
  ContState : Type
  first : PMF (QueryPair n × (Bool → ContState))
  contStep : ContState → PMF (σ ⊕ (QueryPair n × (Bool → ContState)))

def mapCont {n : ℕ} {α S₁ S₂ : Type} (φ : S₁ → S₂) :
    α ⊕ (QueryPair n × (Bool → S₁)) → α ⊕ (QueryPair n × (Bool → S₂))
  | Sum.inl a => Sum.inl a
  | Sum.inr (q, next) => Sum.inr (q, fun b => φ (next b))

def ProdAlg.toSeqAlg {n : ℕ} {σ : Type} (B : ProdAlg n σ) : SeqAlg n σ where
  State := Option B.ContState
  init := PMF.pure none
  step
    | none => B.first.map (fun ⟨q, next⟩ => Sum.inr (q, fun b => some (next b)))
    | some cs => (B.contStep cs).map (mapCont some)

-- Step-by-step operational semantics of SeqAlg under comparison matrix P
def runSteps {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) :
    ℕ → PMF (A.State ⊕ (ℕ × α))
  | 0 => A.init.map Sum.inl
  | t + 1 => (runSteps A P t).bind fun
      | Sum.inr res => PMF.pure (Sum.inr res)
      | Sum.inl s => (A.step s).bind fun
          | Sum.inl a => PMF.pure (Sum.inr (t, a))
          | Sum.inr (q, next) => (oraclePMF P q).map (fun b => Sum.inl (next b))

def haltProb {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) (t : ℕ) (a : α) : ℝ≥0∞ :=
  runSteps A P (t + 1) (Sum.inr (t, a))

def aliveProb {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) (t : ℕ) : ℝ≥0∞ :=
  ∑' s : A.State, runSteps A P t (Sum.inl s)

def nontermProb {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) : ℝ≥0∞ :=
  ⨅ t : ℕ, aliveProb A P t

lemma runSteps_zero_inr {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n)
    (k : ℕ) (a : α) :
    runSteps A P 0 (Sum.inr (k, a)) = 0 := by
  simp [runSteps]

lemma ennreal_tsum_sum {α β : Type*} (f : α ⊕ β → ℝ≥0∞) :
    (∑' x : α ⊕ β, f x) = (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) := by
  have hsplit : ∀ x : α ⊕ β, f x =
      (match x with | Sum.inl a => f (Sum.inl a) | Sum.inr _ => 0) +
      (match x with | Sum.inl _ => 0 | Sum.inr b => f (Sum.inr b)) := by
    rintro (a | b) <;> simp
  rw [tsum_congr hsplit, ENNReal.tsum_add]
  congr 1
  · refine tsum_eq_tsum_of_ne_zero_bij (fun a => Sum.inl a.1) ?_ ?_ ?_
    · rintro ⟨a₁, _⟩ ⟨a₂, _⟩ h; exact Subtype.ext (Sum.inl.inj h)
    · rintro (a | b) h
      · exact ⟨⟨a, h⟩, rfl⟩
      · exact absurd rfl h
    · rintro ⟨a, _⟩; rfl
  · refine tsum_eq_tsum_of_ne_zero_bij (fun b => Sum.inr b.1) ?_ ?_ ?_
    · rintro ⟨b₁, _⟩ ⟨b₂, _⟩ h; exact Subtype.ext (Sum.inr.inj h)
    · rintro (a | b) h
      · exact absurd rfl h
      · exact ⟨⟨b, h⟩, rfl⟩
    · rintro ⟨b, _⟩; rfl

lemma ennreal_tsum_option {α : Type*} (f : Option α → ℝ≥0∞) :
    (∑' x : Option α, f x) = f none + ∑' a : α, f (some a) := by
  let e : Option α ≃ Unit ⊕ α :=
    { toFun := fun x => match x with | none => Sum.inl () | some a => Sum.inr a
      invFun := fun y => match y with | Sum.inl () => none | Sum.inr a => some a
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun y => by rcases y with ⟨⟩ | a <;> rfl }
  have heq : (∑' x : Option α, f x) = ∑' y : Unit ⊕ α, f (e.symm y) :=
    (Equiv.tsum_eq e.symm f).symm
  rw [heq, ennreal_tsum_sum, tsum_fintype]
  simp [e]

lemma runSteps_zero_inl {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n)
    (s : A.State) :
    runSteps A P 0 (Sum.inl s) = A.init s := by
  rw [runSteps, PMF.map_apply, tsum_eq_single s]
  · simp
  · intro s' hne
    simp [hne.symm]

lemma runSteps_succ_inl {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n)
    (t : ℕ) (s' : A.State) :
    runSteps A P (t + 1) (Sum.inl s') =
      ∑' s : A.State, runSteps A P t (Sum.inl s) *
        ∑' (qn : QueryPair n × (Bool → A.State)),
          A.step s (Sum.inr qn) *
            (∑' b : Bool, if s' = qn.2 b then oraclePMF P qn.1 b else 0) := by
  rw [runSteps, PMF.bind_apply, ennreal_tsum_sum]
  have h2 : (∑' res : ℕ × α, runSteps A P t (Sum.inr res) *
      (PMF.pure (Sum.inr res) : PMF (A.State ⊕ (ℕ × α))) (Sum.inl s')) = 0 := by
    simp
  rw [h2, add_zero]
  refine tsum_congr fun s => ?_
  congr 1
  rw [PMF.bind_apply, ennreal_tsum_sum]
  have h1 : (∑' a : α, A.step s (Sum.inl a) *
      (PMF.pure (Sum.inr (t, a)) : PMF (A.State ⊕ (ℕ × α))) (Sum.inl s')) = 0 := by
    simp
  rw [h1, zero_add]
  refine tsum_congr fun qn => ?_
  congr 1
  simp [PMF.map_apply]

lemma runSteps_succ_inr {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n)
    (t k : ℕ) (a : α) :
    runSteps A P (t + 1) (Sum.inr (k, a)) =
      runSteps A P t (Sum.inr (k, a)) +
        if k = t then ∑' s : A.State, runSteps A P t (Sum.inl s) * A.step s (Sum.inl a) else 0 := by
  rw [runSteps, PMF.bind_apply, ennreal_tsum_sum, add_comm]
  congr 1
  · rw [tsum_eq_single (k, a)]
    · simp
    · intro res hne
      simp [hne.symm]
  · have hterm : ∀ s : A.State,
        runSteps A P t (Sum.inl s) *
          ((A.step s).bind fun x =>
            match x with
            | Sum.inl a => PMF.pure (Sum.inr (t, a))
            | Sum.inr (q, next) => (oraclePMF P q).map (fun b => Sum.inl (next b)))
          (Sum.inr (k, a)) =
        if k = t then runSteps A P t (Sum.inl s) * A.step s (Sum.inl a) else 0 := by
      intro s
      rw [PMF.bind_apply, ennreal_tsum_sum]
      have h2 : (∑' qn : QueryPair n × (Bool → A.State), A.step s (Sum.inr qn) *
          ((oraclePMF P qn.1).map (fun b => (Sum.inl (qn.2 b) : A.State ⊕ (ℕ × α)))) (Sum.inr (k, a))) = 0 := by
        simp [PMF.map_apply]
      rw [h2, add_zero]
      by_cases hkt : k = t
      · subst hkt
        rw [if_pos rfl, tsum_eq_single a]
        · simp
        · intro a' hne; simp [hne.symm]
      · simp [hkt]
    rw [tsum_congr hterm]
    split_ifs
    · rfl
    · simp

lemma runSteps_inr_eq_zero_of_ge {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n)
    {t k : ℕ} (h : t ≤ k) (a : α) :
    runSteps A P t (Sum.inr (k, a)) = 0 := by
  induction t with
  | zero => exact runSteps_zero_inr A P k a
  | succ t ih =>
    rw [runSteps_succ_inr, ih (by omega), if_neg (by omega), add_zero]

lemma haltProb_eq {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) (t : ℕ) (a : α) :
    haltProb A P t a = ∑' s : A.State, runSteps A P t (Sum.inl s) * A.step s (Sum.inl a) := by
  unfold haltProb
  rw [runSteps_succ_inr, runSteps_inr_eq_zero_of_ge A P le_rfl a, zero_add, if_pos rfl]

lemma runSteps_inr_eq_haltProb {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n)
    {T t : ℕ} (h : t < T) (a : α) :
    runSteps A P T (Sum.inr (t, a)) = haltProb A P t a := by
  induction T with
  | zero => omega
  | succ T ih =>
    by_cases hlt : t < T
    · rw [runSteps_succ_inr, if_neg (by omega), add_zero]
      exact ih hlt
    · have heq : t = T := by omega
      subst heq
      rfl

lemma sum_haltProb_add_aliveProb {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n)
    (T : ℕ) :
    (∑ t ∈ Finset.range T, ∑' a : α, haltProb A P t a) + aliveProb A P T = 1 := by
  have h1 := (runSteps A P T).tsum_coe
  rw [ennreal_tsum_sum, add_comm] at h1
  rw [← h1]
  congr 1
  rw [ENNReal.tsum_prod']
  rw [tsum_eq_sum (s := Finset.range T)]
  · refine Finset.sum_congr rfl fun t ht => ?_
    refine tsum_congr fun a => ?_
    exact (runSteps_inr_eq_haltProb A P (Finset.mem_range.mp ht) a).symm
  · intro t ht
    rw [Finset.mem_range, not_lt] at ht
    simp [runSteps_inr_eq_zero_of_ge A P ht]

lemma aliveProb_antitone {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) :
    Antitone (aliveProb A P) := by
  refine antitone_nat_of_succ_le fun T => ?_
  have hT := sum_haltProb_add_aliveProb A P T
  have hT1 := sum_haltProb_add_aliveProb A P (T + 1)
  rw [Finset.sum_range_succ, add_assoc] at hT1
  have hfin : (∑ t ∈ Finset.range T, ∑' a : α, haltProb A P t a) ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hT
    exact ENNReal.top_ne_one hT
  have heq : aliveProb A P T = (∑' a : α, haltProb A P T a) + aliveProb A P (T + 1) := by
    exact (ENNReal.add_right_inj hfin).mp (hT.trans hT1.symm)
  rw [heq]
  exact le_add_self

lemma aliveProb_succ_eq {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) (T : ℕ) :
    aliveProb A P T = (∑' a : α, haltProb A P T a) + aliveProb A P (T + 1) := by
  have hT := sum_haltProb_add_aliveProb A P T
  have hT1 := sum_haltProb_add_aliveProb A P (T + 1)
  rw [Finset.sum_range_succ, add_assoc] at hT1
  have hfin : (∑ t ∈ Finset.range T, ∑' a : α, haltProb A P t a) ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hT
    exact ENNReal.top_ne_one hT
  exact (ENNReal.add_right_inj hfin).mp (hT.trans hT1.symm)

lemma tsum_haltProb_add_nontermProb {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) :
    (∑' (p : ℕ × α), haltProb A P p.1 p.2) + nontermProb A P = 1 := by
  rw [ENNReal.tsum_prod']
  have hsup : (∑' t : ℕ, ∑' a : α, haltProb A P t a) =
      ⨆ T : ℕ, ∑ t ∈ Finset.range T, ∑' a : α, haltProb A P t a := by
    rw [ENNReal.tsum_eq_iSup_nat]
  have hle : (∑' t : ℕ, ∑' a : α, haltProb A P t a) + nontermProb A P ≤ 1 := by
    rw [hsup, ENNReal.iSup_add]
    refine iSup_le fun T => ?_
    have h1 := sum_haltProb_add_aliveProb A P T
    calc (∑ t ∈ Finset.range T, ∑' a : α, haltProb A P t a) + nontermProb A P
        ≤ (∑ t ∈ Finset.range T, ∑' a : α, haltProb A P t a) + aliveProb A P T :=
          add_le_add_left (iInf_le _ T) _
      _ = 1 := h1
  have hge : 1 ≤ (∑' t : ℕ, ∑' a : α, haltProb A P t a) + nontermProb A P := by
    unfold nontermProb
    rw [ENNReal.add_iInf]
    refine le_iInf fun T => ?_
    have h1 := sum_haltProb_add_aliveProb A P T
    rw [← h1]
    exact add_le_add_right (ENNReal.sum_le_tsum (Finset.range T)) _
  exact le_antisymm hle hge

-- Exact execution distribution over Option (ℕ × α):
-- some (t, a) = halted after exactly t queries with output a;
-- none = nontermination (tau = infinity).
def execDist {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) :
    PMF (Option (ℕ × α)) :=
  ⟨fun
    | some (t, a) => haltProb A P t a
    | none => nontermProb A P,
   by
     rw [ENNReal.summable.hasSum_iff, ennreal_tsum_option, add_comm]
     exact tsum_haltProb_add_nontermProb A P⟩

@[simp]
lemma execDist_some {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n)
    (t : ℕ) (a : α) :
    execDist A P (some (t, a)) = haltProb A P t a := rfl

@[simp]
lemma execDist_none {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) :
    execDist A P none = nontermProb A P := rfl

-- Query cost random variable: t on termination, infinity on nontermination
def tau {α : Type} : Option (ℕ × α) → ℝ≥0∞
  | some (t, _) => (t : ℝ≥0∞)
  | none => ⊤

-- Probability that the learner terminates and outputs exact target set S*
def successProb {n : ℕ} (A : SeqAlg n (Finset (Fin n))) (P : AdmissibleMatrix n)
    (target : Finset (Fin n)) : ℝ≥0∞ :=
  (execDist A P).toOuterMeasure { x | ∃ t : ℕ, x = some (t, target) }

lemma successProb_eq_tsum {n : ℕ} (A : SeqAlg n (Finset (Fin n))) (P : AdmissibleMatrix n)
    (target : Finset (Fin n)) :
    successProb A P target = ∑' t : ℕ, haltProb A P t target := by
  unfold successProb
  rw [PMF.toOuterMeasure_apply, ennreal_tsum_option]
  have hnone : Set.indicator { x : Option (ℕ × Finset (Fin n)) | ∃ t, x = some (t, target) }
      (execDist A P) none = 0 := by
    apply Set.indicator_of_notMem
    rintro ⟨t, ht⟩
    cases ht
  rw [hnone, zero_add, ENNReal.tsum_prod']
  refine tsum_congr fun t => ?_
  rw [tsum_eq_single target]
  · rw [Set.indicator_of_mem (show some (t, target) ∈
      { x : Option (ℕ × Finset (Fin n)) | ∃ t', x = some (t', target) } from ⟨t, rfl⟩)]
    rfl
  · intro U hne
    apply Set.indicator_of_notMem
    rintro ⟨t', ht'⟩
    have := Option.some.inj ht'
    exact hne (Prod.mk.inj this).2

-- Unconditional expected query cost E_P[tau] (with tau = infinity on nontermination)
def expectedCost {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) : ℝ≥0∞ :=
  letI : MeasurableSpace (Option (ℕ × α)) := ⊤
  ∫⁻ x, tau x ∂(execDist A P).toMeasure

lemma expectedCost_eq_tsum {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) :
    expectedCost A P =
      (∑' (p : ℕ × α), (p.1 : ℝ≥0∞) * haltProb A P p.1 p.2) + ⊤ * nontermProb A P := by
  letI : MeasurableSpace (Option (ℕ × α)) := ⊤
  have hmeas : Measurable (tau (α := α)) := fun _ _ => trivial
  unfold expectedCost
  have hsupp : (execDist A P).toMeasure =
      Measure.sum (fun x : Option (ℕ × α) => (execDist A P x) • Measure.dirac x) := by
    ext s hs
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs, PMF.toOuterMeasure_apply,
      Measure.sum_apply _ hs]
    refine tsum_congr fun x => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' x hs]
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hsupp, lintegral_sum_measure]
  rw [ennreal_tsum_option, add_comm]
  congr 1
  · refine tsum_congr fun p => ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ hmeas, smul_eq_mul, mul_comm]
    rfl
  · rw [lintegral_smul_measure, lintegral_dirac' _ hmeas, smul_eq_mul, mul_comm]
    rfl

-- Helper: two PMFs on Option agreeing on all `some` agree everywhere
lemma pmf_option_ext_some {β : Type*} {p q : PMF (Option β)}
    (h : ∀ x : β, p (some x) = q (some x)) : p = q := by
  ext y
  cases y with
  | some x => exact h x
  | none =>
    have hp := p.tsum_coe
    have hq := q.tsum_coe
    rw [ennreal_tsum_option] at hp hq
    have hsum : (∑' x : β, p (some x)) = ∑' x : β, q (some x) := tsum_congr h
    have hfin : (∑' x : β, p (some x)) ≠ ⊤ := by
      intro htop
      rw [htop, add_top] at hp
      exact ENNReal.top_ne_one hp
    rw [← hsum] at hq
    exact (ENNReal.add_left_inj hfin).mp (hp.trans hq.symm)

-- Combinators on SeqAlg

def SeqAlg.pure {n : ℕ} {α : Type} (a : α) : SeqAlg n α where
  State := Unit
  init := PMF.pure ()
  step _ := PMF.pure (Sum.inl a)

def SeqAlg.sample {n : ℕ} {α : Type} (d : PMF α) : SeqAlg n α where
  State := Unit
  init := PMF.pure ()
  step _ := d.map Sum.inl

def SeqAlg.query {n : ℕ} (q : QueryPair n) : SeqAlg n Bool where
  State := Option Bool
  init := PMF.pure none
  step
    | none => PMF.pure (Sum.inr (q, some))
    | some b => PMF.pure (Sum.inl b)

def SeqAlg.bind {n : ℕ} {α β : Type} (A : SeqAlg n α) (f : α → SeqAlg n β) : SeqAlg n β where
  State := A.State ⊕ Sigma (fun a : α => (f a).State)
  init := A.init.map Sum.inl
  step
    | Sum.inl sa => (A.step sa).bind fun
        | Sum.inl a => (f a).init.bind fun sb =>
            ((f a).step sb).map (mapCont fun r => Sum.inr ⟨a, r⟩)
        | Sum.inr (q, next) => PMF.pure (Sum.inr (q, fun r => Sum.inl (next r)))
    | Sum.inr ⟨a, sb⟩ => ((f a).step sb).map (mapCont fun r => Sum.inr ⟨a, r⟩)

def SeqAlg.map {n : ℕ} {α β : Type} (g : α → β) (A : SeqAlg n α) : SeqAlg n β :=
  A.bind (fun a => SeqAlg.pure (g a))

def SeqAlg.reverse {n : ℕ} {α : Type} (A : SeqAlg n α) : SeqAlg n α where
  State := A.State
  init := A.init
  step s := (A.step s).map fun
    | Sum.inl a => Sum.inl a
    | Sum.inr (q, next) => Sum.inr (q.swap, next)

def SeqAlg.withBudget {n : ℕ} {α : Type} (B : ℕ) (A : SeqAlg n α) : SeqAlg n (Option α) where
  State := ℕ × A.State
  init := A.init.map (fun s => (B, s))
  step
    | (rem, s) => (A.step s).map fun
        | Sum.inl a => Sum.inl (some a)
        | Sum.inr (q, next) =>
            match rem with
            | 0 => Sum.inl none
            | rem' + 1 => Sum.inr (q, fun b => (rem', next b))

def SeqAlg.whileLoop {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ) : SeqAlg n α where
  State := σ ⊕ Sigma (fun s : σ => (body s).ContState)
  init := PMF.pure (Sum.inl s₀)
  step
    | Sum.inl s =>
        match done s with
        | some a => PMF.pure (Sum.inl a)
        | none => (body s).first.map (fun ⟨q, next⟩ => Sum.inr (q, fun b => Sum.inr ⟨s, next b⟩))
    | Sum.inr ⟨s, cs⟩ => ((body s).contStep cs).bind fun
        | Sum.inl s' =>
            match done s' with
            | some a => PMF.pure (Sum.inl a)
            | none => (body s').first.map (fun ⟨q, next⟩ => Sum.inr (q, fun b => Sum.inr ⟨s', next b⟩))
        | Sum.inr (q, next) => PMF.pure (Sum.inr (q, fun b => Sum.inr ⟨s, next b⟩))

-- Productive algorithm combinators

def ProdAlg.ofSeqStep {n : ℕ} {ι σ : Type}
    (d : PMF ι) (q : ι → QueryPair n) (f : ι → Bool → SeqAlg n σ) : ProdAlg n σ where
  ContState := (ι × Bool) ⊕ Sigma (fun ib : ι × Bool => (f ib.1 ib.2).State)
  first := d.map (fun i => (q i, fun b => Sum.inl (i, b)))
  contStep
    | Sum.inl (i, b) => (f i b).init.bind fun s =>
        ((f i b).step s).map (mapCont fun r => Sum.inr ⟨(i, b), r⟩)
    | Sum.inr ⟨(i, b), s⟩ => ((f i b).step s).map (mapCont fun r => Sum.inr ⟨(i, b), r⟩)

def ProdAlg.bind {n : ℕ} {α β : Type} (B : ProdAlg n α) (f : α → SeqAlg n β) : ProdAlg n β where
  ContState := B.ContState ⊕ Sigma (fun a : α => (f a).State)
  first := B.first.map (fun ⟨q, next⟩ => (q, fun b => Sum.inl (next b)))
  contStep
    | Sum.inl cs => (B.contStep cs).bind fun
        | Sum.inl a => (f a).init.bind fun sb =>
            ((f a).step sb).map (mapCont fun r => Sum.inr ⟨a, r⟩)
        | Sum.inr (q, next) => PMF.pure (Sum.inr (q, fun r => Sum.inl (next r)))
    | Sum.inr ⟨a, sb⟩ => ((f a).step sb).map (mapCont fun r => Sum.inr ⟨a, r⟩)

def ProdAlg.map {n : ℕ} {α β : Type} (g : α → β) (B : ProdAlg n α) : ProdAlg n β :=
  B.bind (fun a => SeqAlg.pure (g a))

def ProdAlg.reverse {n : ℕ} {α : Type} (B : ProdAlg n α) : ProdAlg n α where
  ContState := B.ContState
  first := B.first.map (fun ⟨q, next⟩ => (q.swap, next))
  contStep cs := (B.contStep cs).map fun
    | Sum.inl a => Sum.inl a
    | Sum.inr (q, next) => Sum.inr (q.swap, next)

def ProdAlg.withBudgetSucc {n : ℕ} {α : Type} (B : ℕ) (A : ProdAlg n α) :
    ProdAlg n (Option α) where
  ContState := ℕ × A.ContState
  first := A.first.map (fun ⟨q, next⟩ => (q, fun b => (B, next b)))
  contStep
    | (rem, cs) => (A.contStep cs).map fun
        | Sum.inl a => Sum.inl (some a)
        | Sum.inr (q, next) =>
            match rem with
            | 0 => Sum.inl none
            | rem' + 1 => Sum.inr (q, fun b => (rem', next b))

def ProdAlg.whileLoopActive {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ) : ProdAlg n α where
  ContState := Sigma (fun s : σ => (body s).ContState)
  first := (body s₀).first.map (fun ⟨q, next⟩ => (q, fun b => ⟨s₀, next b⟩))
  contStep
    | ⟨s, cs⟩ => ((body s).contStep cs).bind fun
        | Sum.inl s' =>
            match done s' with
            | some a => PMF.pure (Sum.inl a)
            | none => (body s').first.map (fun ⟨q, next⟩ => Sum.inr (q, fun b => ⟨s', next b⟩))
        | Sum.inr (q, next) => PMF.pure (Sum.inr (q, fun b => ⟨s, next b⟩))


-- Section 4: Compact Operational Laws via stepHalt, stepNext, and State Injection

def haltProj {n : ℕ} {α S : Type} : α ⊕ (QueryPair n × (Bool → S)) → PMF (Option α)
  | Sum.inl x => PMF.pure (some x)
  | Sum.inr _ => PMF.pure none

def nextProj {n : ℕ} {α S : Type} (P : AdmissibleMatrix n) :
    α ⊕ (QueryPair n × (Bool → S)) → PMF (Option S)
  | Sum.inl _ => PMF.pure none
  | Sum.inr (q, next) => (oraclePMF P q).map (fun b => some (next b))

def stepHalt {n : ℕ} {α : Type} (A : SeqAlg n α) (s : A.State) (a : α) : ℝ≥0∞ :=
  ((A.step s).bind haltProj) (some a)

def stepNext {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) (s s' : A.State) : ℝ≥0∞ :=
  ((A.step s).bind (nextProj P)) (some s')

lemma stepHalt_eq_apply {n : ℕ} {α : Type} (A : SeqAlg n α) (s : A.State) (a : α) :
    stepHalt A s a = A.step s (Sum.inl a) := by
  unfold stepHalt
  rw [PMF.bind_apply, ennreal_tsum_sum]
  have h2 : (∑' qn : QueryPair n × (Bool → A.State),
      A.step s (Sum.inr qn) * (haltProj (Sum.inr qn) : PMF (Option α)) (some a)) = 0 := by
    simp [haltProj]
  rw [h2, add_zero, tsum_eq_single a]
  · simp [haltProj]
  · intro x hne; simp [haltProj, hne.symm]

lemma haltProb_eq_stepHalt {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n)
    (t : ℕ) (a : α) :
    haltProb A P t a = ∑' s : A.State, runSteps A P t (Sum.inl s) * stepHalt A s a := by
  rw [haltProb_eq]
  refine tsum_congr fun s => by rw [stepHalt_eq_apply]

lemma runSteps_succ_inl_stepNext {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n)
    (t : ℕ) (s' : A.State) :
    runSteps A P (t + 1) (Sum.inl s') =
      ∑' s : A.State, runSteps A P t (Sum.inl s) * stepNext A P s s' := by
  rw [runSteps_succ_inl]
  refine tsum_congr fun s => ?_
  congr 1
  unfold stepNext
  rw [PMF.bind_apply, ennreal_tsum_sum]
  have h1 : (∑' a : α, A.step s (Sum.inl a) *
      (nextProj P (Sum.inl a : α ⊕ (QueryPair n × (Bool → A.State)))) (some s')) = 0 := by
    simp [nextProj]
  rw [h1, zero_add]
  refine tsum_congr fun qn => ?_
  congr 1
  simp [nextProj, PMF.map_apply]

lemma ennreal_tsum_finsetSum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑' a : α, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a : α, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ENNReal.tsum_add, ih]

lemma runSteps_eq_of_stateInj {n : ℕ} {α : Type} (A B : SeqAlg n α) (P : AdmissibleMatrix n)
    (φ : A.State → B.State) (hφ : Function.Injective φ)
    (hinit : ∀ s, A.init s = B.init (φ s))
    (hinit0 : ∀ s', (∀ s, φ s ≠ s') → B.init s' = 0)
    (hnext : ∀ s₁ s₂, stepNext A P s₁ s₂ = stepNext B P (φ s₁) (φ s₂))
    (hnext0 : ∀ s₁ s', (∀ s₂, φ s₂ ≠ s') → stepNext B P (φ s₁) s' = 0) :
    ∀ t : ℕ,
      (∀ s, runSteps A P t (Sum.inl s) = runSteps B P t (Sum.inl (φ s))) ∧
      (∀ s', (∀ s, φ s ≠ s') → runSteps B P t (Sum.inl s') = 0) := by
  have htsum : ∀ (f : B.State → ℝ≥0∞),
      (∀ s', (∀ s, φ s ≠ s') → f s' = 0) → (∑' s' : B.State, f s') = ∑' s : A.State, f (φ s) := by
    intro f hf0
    refine tsum_eq_tsum_of_ne_zero_bij (fun s => φ s.1) ?_ ?_ ?_
    · rintro ⟨a, _⟩ ⟨b, _⟩ hab; exact Subtype.ext (hφ hab)
    · intro s' hs'
      by_contra hnot
      apply hs'
      exact hf0 s' (fun s h => hnot ⟨⟨s, by simpa [h] using hs'⟩, h⟩)
    · rintro ⟨a, _⟩; rfl
  intro t
  induction t with
  | zero =>
    constructor
    · intro s; rw [runSteps_zero_inl, runSteps_zero_inl, hinit]
    · intro s' hs'; rw [runSteps_zero_inl, hinit0 s' hs']
  | succ t ih =>
    obtain ⟨ih1, ih0⟩ := ih
    constructor
    · intro s₂
      rw [runSteps_succ_inl_stepNext, runSteps_succ_inl_stepNext]
      rw [htsum (fun s' => runSteps B P t (Sum.inl s') * stepNext B P s' (φ s₂))
        (fun s' hs' => by dsimp only; rw [ih0 s' hs', zero_mul])]
      refine tsum_congr fun s₁ => by rw [ih1 s₁, hnext s₁ s₂]
    · intro s' hs'
      rw [runSteps_succ_inl_stepNext]
      rw [htsum (fun sb => runSteps B P t (Sum.inl sb) * stepNext B P sb s')
        (fun sb hsb => by dsimp only; rw [ih0 sb hsb, zero_mul])]
      refine ENNReal.tsum_eq_zero.mpr fun s₁ => by rw [hnext0 s₁ s' hs', mul_zero]

lemma haltProb_of_stateInj {n : ℕ} {α : Type} (A B : SeqAlg n α) (P : AdmissibleMatrix n)
    (φ : A.State → B.State) (hφ : Function.Injective φ)
    (hinit : ∀ s, A.init s = B.init (φ s))
    (hinit0 : ∀ s', (∀ s, φ s ≠ s') → B.init s' = 0)
    (hnext : ∀ s₁ s₂, stepNext A P s₁ s₂ = stepNext B P (φ s₁) (φ s₂))
    (hnext0 : ∀ s₁ s', (∀ s₂, φ s₂ ≠ s') → stepNext B P (φ s₁) s' = 0)
    (hhalt : ∀ s a, stepHalt A s a = stepHalt B (φ s) a) :
    ∀ t a, haltProb A P t a = haltProb B P t a := by
  intro t a
  obtain ⟨h1, h0⟩ := runSteps_eq_of_stateInj A B P φ hφ hinit hinit0 hnext hnext0 t
  rw [haltProb_eq_stepHalt, haltProb_eq_stepHalt]
  have htsum : (∑' s' : B.State, runSteps B P t (Sum.inl s') * stepHalt B s' a) =
      ∑' s : A.State, runSteps B P t (Sum.inl (φ s)) * stepHalt B (φ s) a := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun s => φ s.1) ?_ ?_ ?_
    · rintro ⟨x, _⟩ ⟨y, _⟩ hxy; exact Subtype.ext (hφ hxy)
    · intro s' hs'
      by_contra hnot
      apply hs'
      dsimp only
      rw [h0 s' (fun s h => hnot ⟨⟨s, by simpa [h] using hs'⟩, h⟩), zero_mul]
    · rintro ⟨s, _⟩; rfl
  rw [htsum]
  refine tsum_congr fun s => by rw [h1 s, hhalt s a]

lemma haltProb_pure {n : ℕ} {α : Type} (a : α) (P : AdmissibleMatrix n) (t : ℕ) (a' : α) :
    haltProb (SeqAlg.pure a) P t a' = if t = 0 ∧ a' = a then 1 else 0 := by
  have hnext : ∀ s s' : Unit, stepNext (SeqAlg.pure (n := n) a) P s s' = 0 := by
    intro s s'; simp [stepNext, SeqAlg.pure, nextProj]
  cases t with
  | zero =>
    rw [haltProb_eq_stepHalt]
    change (∑' s : Unit, runSteps (SeqAlg.pure a) P 0 (Sum.inl s) * stepHalt (SeqAlg.pure a) s a') = _
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, runSteps_zero_inl]
    simp [SeqAlg.pure, stepHalt, haltProj]
  | succ t =>
    rw [haltProb_eq_stepHalt, if_neg (by omega)]
    refine ENNReal.tsum_eq_zero.mpr fun s => ?_
    rw [runSteps_succ_inl_stepNext]
    have hz : (∑' s' : (SeqAlg.pure (n := n) a).State,
        runSteps (SeqAlg.pure a) P t (Sum.inl s') * stepNext (SeqAlg.pure a) P s' s) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun s' => by rw [hnext s' s, mul_zero]
    rw [hz, zero_mul]

lemma haltProb_sample {n : ℕ} {α : Type} (d : PMF α) (P : AdmissibleMatrix n) (t : ℕ) (a : α) :
    haltProb (SeqAlg.sample d) P t a = if t = 0 then d a else 0 := by
  have hnext : ∀ s s' : Unit, stepNext (SeqAlg.sample (n := n) d) P s s' = 0 := by
    intro s s'; simp [stepNext, SeqAlg.sample, PMF.bind_map, nextProj]
  cases t with
  | zero =>
    rw [haltProb_eq_stepHalt, if_pos rfl]
    change (∑' s : Unit, runSteps (SeqAlg.sample d) P 0 (Sum.inl s) * stepHalt (SeqAlg.sample d) s a) = _
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, runSteps_zero_inl]
    have hinit : (SeqAlg.sample (n := n) d).init () = 1 := by simp [SeqAlg.sample]
    rw [hinit, one_mul]
    unfold stepHalt
    change ((d.map Sum.inl).bind haltProj) (some a) = d a
    rw [PMF.bind_map, PMF.bind_apply, tsum_eq_single a]
    · simp [haltProj]
    · intro x hne; simp [haltProj, hne.symm]
  | succ t =>
    rw [haltProb_eq_stepHalt, if_neg (Nat.succ_ne_zero t)]
    refine ENNReal.tsum_eq_zero.mpr fun s => ?_
    rw [runSteps_succ_inl_stepNext]
    have hz : (∑' s' : (SeqAlg.sample (n := n) d).State,
        runSteps (SeqAlg.sample d) P t (Sum.inl s') * stepNext (SeqAlg.sample d) P s' s) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun s' => by rw [hnext s' s, mul_zero]
    rw [hz, zero_mul]

lemma haltProb_query {n : ℕ} (q : QueryPair n) (P : AdmissibleMatrix n) (t : ℕ) (b : Bool) :
    haltProb (SeqAlg.query q) P t b = if t = 1 then oraclePMF P q b else 0 := by
  have hnext_none : ∀ s' : Option Bool,
      stepNext (SeqAlg.query q) P none s' = match s' with | none => 0 | some r => oraclePMF P q r := by
    intro s'
    simp only [stepNext, SeqAlg.query, PMF.pure_bind, nextProj, PMF.map_apply]
    cases s' with
    | none => simp
    | some r =>
      rw [tsum_eq_single r]
      · simp
      · intro x hne; simp [hne.symm]
  have hnext_some : ∀ (r : Bool) (s' : Option Bool), stepNext (SeqAlg.query q) P (some r) s' = 0 := by
    intro r s'; simp [stepNext, SeqAlg.query, nextProj]
  have h1 : ∀ s' : Option Bool,
      runSteps (SeqAlg.query q) P 1 (Sum.inl s') = match s' with | none => 0 | some r => oraclePMF P q r := by
    intro s'
    rw [runSteps_succ_inl_stepNext]
    change (∑' s : Option Bool, runSteps (SeqAlg.query q) P 0 (Sum.inl s) * stepNext (SeqAlg.query q) P s s') = _
    rw [ennreal_tsum_option, runSteps_zero_inl]
    have h0 : (SeqAlg.query q).init none = 1 := by simp [SeqAlg.query]
    have hs : ∀ r : Bool, stepNext (SeqAlg.query q) P (some r) s' = 0 := fun r => hnext_some r s'
    simp [h0, hs, hnext_none]
  have h2 : ∀ (k : ℕ) (s' : Option Bool), runSteps (SeqAlg.query q) P (k + 2) (Sum.inl s') = 0 := by
    intro k
    induction k with
    | zero =>
      intro s'
      rw [runSteps_succ_inl_stepNext]
      change (∑' s : Option Bool, runSteps (SeqAlg.query q) P 1 (Sum.inl s) * stepNext (SeqAlg.query q) P s s') = 0
      rw [ennreal_tsum_option, h1 none, zero_mul, zero_add]
      refine ENNReal.tsum_eq_zero.mpr fun r => by rw [hnext_some r s', mul_zero]
    | succ k ih =>
      intro s'
      rw [runSteps_succ_inl_stepNext]
      refine ENNReal.tsum_eq_zero.mpr fun s => by rw [ih s, zero_mul]
  cases t with
  | zero =>
    rw [if_neg (by omega), haltProb_eq_stepHalt]
    change (∑' s : Option Bool, runSteps (SeqAlg.query q) P 0 (Sum.inl s) * stepHalt (SeqAlg.query q) s b) = 0
    rw [ennreal_tsum_option]
    have h0 : stepHalt (SeqAlg.query q) none b = 0 := by simp [stepHalt, SeqAlg.query, haltProj]
    have hs : ∀ r, runSteps (SeqAlg.query q) P 0 (Sum.inl (some r)) = 0 := by
      intro r; rw [runSteps_zero_inl]; simp [SeqAlg.query]
    simp [h0, hs]
  | succ t =>
    cases t with
    | zero =>
      rw [if_pos rfl, haltProb_eq_stepHalt]
      change (∑' s : Option Bool, runSteps (SeqAlg.query q) P 1 (Sum.inl s) * stepHalt (SeqAlg.query q) s b) = _
      rw [ennreal_tsum_option, h1 none, zero_mul, zero_add, tsum_eq_single b]
      · rw [h1 (some b)]
        have hst : stepHalt (SeqAlg.query q) (some b) b = 1 := by simp [stepHalt, SeqAlg.query, haltProj]
        rw [hst, mul_one]
      · intro r hne
        have hst : stepHalt (SeqAlg.query q) (some r) b = 0 := by simp [stepHalt, SeqAlg.query, haltProj, hne.symm]
        rw [hst, mul_zero]
    | succ t =>
      rw [if_neg (by omega), haltProb_eq_stepHalt]
      refine ENNReal.tsum_eq_zero.mpr fun s => by rw [h2 t s, zero_mul]

-- Helper lemmas for haltProj / nextProj with mapped continuations
lemma bind_map_haltProj {n : ℕ} {α S₁ S₂ : Type}
    (μ : PMF (α ⊕ (QueryPair n × (Bool → S₁)))) (φ : S₁ → S₂) :
    (μ.map (mapCont φ)).bind haltProj = μ.bind haltProj := by
  rw [PMF.bind_map]
  congr 1; funext x; rcases x with a | ⟨q, next⟩ <;> rfl

lemma bind_map_nextProj {n : ℕ} {α S₁ S₂ : Type} (P : AdmissibleMatrix n)
    (μ : PMF (α ⊕ (QueryPair n × (Bool → S₁)))) (φ : S₁ → S₂) :
    (μ.map (mapCont φ)).bind (nextProj P) = (μ.bind (nextProj P)).map (Option.map φ) := by
  rw [PMF.bind_map, PMF.map_bind]
  congr 1; funext x
  rcases x with a | ⟨q, next⟩
  · simp [mapCont, nextProj, PMF.pure_map]
  · simp [mapCont, nextProj, PMF.map_comp, Function.comp_def]

-- Exactness of SeqAlg.bind
lemma stepHalt_bind_inl {n : ℕ} {α β : Type} (A : SeqAlg n α) (f : α → SeqAlg n β)
    (sa : A.State) (b : β) :
    stepHalt (A.bind f) (Sum.inl sa) b =
      ∑' a : α, stepHalt A sa a * ∑' sb : (f a).State, (f a).init sb * stepHalt (f a) sb b := by
  unfold stepHalt
  change (((A.step sa).bind _).bind haltProj) (some b) = _
  rw [PMF.bind_bind, PMF.bind_apply, ennreal_tsum_sum]
  have h2 : (∑' qn : QueryPair n × (Bool → A.State),
      A.step sa (Sum.inr qn) *
        ((PMF.pure (Sum.inr (qn.1, fun r => (Sum.inl (qn.2 r) : (A.bind f).State))) :
          PMF (β ⊕ (QueryPair n × (Bool → (A.bind f).State)))).bind haltProj) (some b)) = 0 := by
    simp [haltProj]
  rw [h2, add_zero]
  refine tsum_congr fun a => ?_
  rw [← stepHalt_eq_apply A sa a]
  congr 1
  rw [PMF.bind_bind, PMF.bind_apply]
  refine tsum_congr fun sb => ?_
  congr 1
  rw [bind_map_haltProj]

lemma stepHalt_bind_inr {n : ℕ} {α β : Type} (A : SeqAlg n α) (f : α → SeqAlg n β)
    (a : α) (sb : (f a).State) (b : β) :
    stepHalt (A.bind f) (Sum.inr ⟨a, sb⟩) b = stepHalt (f a) sb b := by
  unfold stepHalt
  dsimp only [SeqAlg.bind]
  rw [bind_map_haltProj]

lemma stepNext_bind_inl_inl {n : ℕ} {α β : Type} (A : SeqAlg n α) (f : α → SeqAlg n β)
    (P : AdmissibleMatrix n) (sa sa' : A.State) :
    stepNext (A.bind f) P (Sum.inl sa) (Sum.inl sa') = stepNext A P sa sa' := by
  unfold stepNext
  change (((A.step sa).bind _).bind (nextProj P)) (some (Sum.inl sa')) = _
  rw [PMF.bind_bind, PMF.bind_apply, PMF.bind_apply, ennreal_tsum_sum, ennreal_tsum_sum]
  have hL1 : (∑' a : α, A.step sa (Sum.inl a) *
      (((f a).init.bind fun sb =>
        ((f a).step sb).map (mapCont (fun r => (Sum.inr ⟨a, r⟩ : (A.bind f).State)))).bind
        (nextProj P)) (some (Sum.inl sa'))) = 0 := by
    refine ENNReal.tsum_eq_zero.mpr fun a => ?_
    rw [PMF.bind_bind, PMF.bind_apply]
    have hz : (∑' sb : (f a).State, (f a).init sb *
        ((((f a).step sb).map (mapCont (fun r => (Sum.inr ⟨a, r⟩ : (A.bind f).State)))).bind
          (nextProj P)) (some (Sum.inl sa'))) = 0 := by
      refine ENNReal.tsum_eq_zero.mpr fun sb => ?_
      rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
      simp
    rw [hz, mul_zero]
  have hR1 : (∑' a : α, A.step sa (Sum.inl a) *
      (nextProj P (Sum.inl a : α ⊕ (QueryPair n × (Bool → A.State)))) (some sa')) = 0 := by
    simp [nextProj]
  rw [hL1, hR1, zero_add, zero_add]
  refine tsum_congr fun qn => ?_
  simp [PMF.pure_bind, nextProj, PMF.map_apply]

lemma stepNext_bind_inl_inr {n : ℕ} {α β : Type} (A : SeqAlg n α) (f : α → SeqAlg n β)
    (P : AdmissibleMatrix n) (sa : A.State) (a : α) (sb' : (f a).State) :
    stepNext (A.bind f) P (Sum.inl sa) (Sum.inr ⟨a, sb'⟩) =
      stepHalt A sa a * ∑' sb : (f a).State, (f a).init sb * stepNext (f a) P sb sb' := by
  unfold stepNext
  dsimp only [SeqAlg.bind]
  rw [PMF.bind_bind, PMF.bind_apply, ennreal_tsum_sum]
  dsimp only
  rw [add_comm, ENNReal.tsum_eq_zero.mpr (fun qn => by simp [PMF.pure_bind, nextProj, PMF.map_apply]),
    zero_add, tsum_eq_single a]
  · rw [← stepHalt_eq_apply A sa a]
    congr 1
    rw [PMF.bind_bind, PMF.bind_apply]
    refine tsum_congr fun sb => ?_
    congr 1
    rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
    simp only [Option.map_none, reduceCtorEq, ↓reduceIte, zero_add, Option.map_some,
      Option.some.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
    rw [tsum_eq_single sb']
    · simp
    · intro s hne; simp [hne.symm]
  · intro a' hne
    rw [PMF.bind_bind, PMF.bind_apply]
    have hz : (∑' sb : (f a').State, (f a').init sb *
        ((((f a').step sb).map (mapCont (fun r => (Sum.inr ⟨a', r⟩ : (A.bind f).State)))).bind
          (nextProj P)) (some (Sum.inr ⟨a, sb'⟩))) = 0 := by
      refine ENNReal.tsum_eq_zero.mpr fun sb => ?_
      rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
      have hne' : ∀ s : (f a').State, (some (Sum.inr ⟨a, sb'⟩) : Option (A.bind f).State) ≠
          some (Sum.inr ⟨a', s⟩) := fun s heq =>
        hne.symm (congrArg Sigma.fst (Sum.inr.inj (Option.some.inj heq)))
      simp [hne']
    rw [hz, mul_zero]

lemma stepNext_bind_inr_inl {n : ℕ} {α β : Type} (A : SeqAlg n α) (f : α → SeqAlg n β)
    (P : AdmissibleMatrix n) (p : Sigma (fun a : α => (f a).State)) (sa' : A.State) :
    stepNext (A.bind f) P (Sum.inr p) (Sum.inl sa') = 0 := by
  rcases p with ⟨a, sb⟩
  unfold stepNext
  dsimp only [SeqAlg.bind]
  rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
  simp

lemma stepNext_bind_inr_inr {n : ℕ} {α β : Type} (A : SeqAlg n α) (f : α → SeqAlg n β)
    (P : AdmissibleMatrix n) (a a' : α) (sb : (f a).State) (sb' : (f a').State) :
    stepNext (A.bind f) P (Sum.inr ⟨a, sb⟩) (Sum.inr ⟨a', sb'⟩) =
      if h : a = a' then stepNext (f a) P sb (by cases h; exact sb') else 0 := by
  unfold stepNext
  dsimp only [SeqAlg.bind]
  rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
  by_cases ha : a = a'
  · subst ha
    rw [dif_pos rfl]
    simp only [Option.map_none, reduceCtorEq, ↓reduceIte, zero_add, Option.map_some,
      Option.some.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
    rw [tsum_eq_single sb']
    · simp
    · intro s hne; simp [hne.symm]
  · rw [dif_neg ha]
    have hne' : ∀ s : (f a).State, (some (Sum.inr ⟨a', sb'⟩) : Option (A.bind f).State) ≠
        some (Sum.inr ⟨a, s⟩) := fun s heq =>
      ha (congrArg Sigma.fst (Sum.inr.inj (Option.some.inj heq))).symm
    simp [hne']

lemma runSteps_bind_invariant {n : ℕ} {α β : Type} (A : SeqAlg n α) (f : α → SeqAlg n β)
    (P : AdmissibleMatrix n) (t : ℕ) :
    (∀ sa : A.State, runSteps (A.bind f) P t (Sum.inl (Sum.inl sa)) = runSteps A P t (Sum.inl sa)) ∧
    (∀ (a : α) (sb : (f a).State),
      runSteps (A.bind f) P t (Sum.inl (Sum.inr ⟨a, sb⟩)) =
        ∑ t₁ ∈ Finset.range t, haltProb A P t₁ a * runSteps (f a) P (t - t₁) (Sum.inl sb)) := by
  induction t with
  | zero =>
    constructor
    · intro sa
      rw [runSteps_zero_inl, runSteps_zero_inl]
      change (A.init.map Sum.inl) (Sum.inl sa) = A.init sa
      rw [PMF.map_apply, tsum_eq_single sa]
      · simp
      · intro s' hne; simp [hne.symm]
    · intro a sb
      rw [runSteps_zero_inl, Finset.range_zero, Finset.sum_empty]
      dsimp only [SeqAlg.bind]
      simp [PMF.map_apply]
  | succ t ih =>
    obtain ⟨ihL, ihR⟩ := ih
    constructor
    · intro sa'
      rw [runSteps_succ_inl_stepNext, runSteps_succ_inl_stepNext]
      change (∑' s : A.State ⊕ Sigma (fun a : α => (f a).State),
        runSteps (A.bind f) P t (Sum.inl s) * stepNext (A.bind f) P s (Sum.inl sa')) = _
      rw [ennreal_tsum_sum]
      have hR0 : (∑' p : Sigma (fun a : α => (f a).State),
          runSteps (A.bind f) P t (Sum.inl (Sum.inr p)) *
            stepNext (A.bind f) P (Sum.inr p) (Sum.inl sa')) = 0 :=
        ENNReal.tsum_eq_zero.mpr fun p => by rw [stepNext_bind_inr_inl, mul_zero]
      rw [hR0, add_zero]
      refine tsum_congr fun sa => by rw [ihL sa, stepNext_bind_inl_inl]
    · intro a sb'
      rw [runSteps_succ_inl_stepNext, Finset.sum_range_succ, add_comm]
      change (∑' s : A.State ⊕ Sigma (fun a : α => (f a).State),
        runSteps (A.bind f) P t (Sum.inl s) * stepNext (A.bind f) P s (Sum.inr ⟨a, sb'⟩)) = _
      rw [ennreal_tsum_sum]
      congr 1
      · have hsub1 : t + 1 - t = 1 := by omega
        rw [hsub1, haltProb_eq_stepHalt, runSteps_succ_inl_stepNext, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun sa => ?_
        rw [ihL sa, stepNext_bind_inl_inr, mul_assoc]
        congr 2
        refine tsum_congr fun sb => by rw [runSteps_zero_inl]
      · rw [ENNReal.tsum_sigma', tsum_eq_single a]
        · have hterm : ∀ sb : (f a).State,
              runSteps (A.bind f) P t (Sum.inl (Sum.inr ⟨a, sb⟩)) *
                stepNext (A.bind f) P (Sum.inr ⟨a, sb⟩) (Sum.inr ⟨a, sb'⟩) =
              ∑ t₁ ∈ Finset.range t,
                haltProb A P t₁ a * (runSteps (f a) P (t - t₁) (Sum.inl sb) * stepNext (f a) P sb sb') := by
            intro sb
            rw [ihR a sb, stepNext_bind_inr_inr, dif_pos rfl, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t₁ _ => mul_assoc _ _ _
          rw [tsum_congr hterm, ennreal_tsum_finsetSum]
          refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
          rw [ENNReal.tsum_mul_left]
          congr 1
          have hsub : t + 1 - t₁ = (t - t₁) + 1 := by have := Finset.mem_range.mp ht₁; omega
          rw [hsub, runSteps_succ_inl_stepNext]
        · intro a' hne
          refine ENNReal.tsum_eq_zero.mpr fun sb => by rw [stepNext_bind_inr_inr, dif_neg hne, mul_zero]

lemma haltProb_bind {n : ℕ} {α β : Type} (A : SeqAlg n α) (f : α → SeqAlg n β)
    (P : AdmissibleMatrix n) (t : ℕ) (b : β) :
    haltProb (A.bind f) P t b =
      ∑ t₁ ∈ Finset.range (t + 1), ∑' a : α, haltProb A P t₁ a * haltProb (f a) P (t - t₁) b := by
  rw [haltProb_eq_stepHalt, Finset.sum_range_succ, add_comm]
  change (∑' s : A.State ⊕ Sigma (fun a : α => (f a).State),
    runSteps (A.bind f) P t (Sum.inl s) * stepHalt (A.bind f) s b) = _
  rw [ennreal_tsum_sum]
  obtain ⟨hL, hR⟩ := runSteps_bind_invariant A f P t
  congr 1
  · rw [Nat.sub_self]
    have h1 : ∀ sa : A.State,
        runSteps (A.bind f) P t (Sum.inl (Sum.inl sa)) * stepHalt (A.bind f) (Sum.inl sa) b =
        ∑' a : α, (runSteps A P t (Sum.inl sa) * stepHalt A sa a) * haltProb (f a) P 0 b := by
      intro sa
      rw [hL sa, stepHalt_bind_inl, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun a => ?_
      rw [mul_assoc, haltProb_eq_stepHalt]
      congr 2
      refine tsum_congr fun sb => by rw [runSteps_zero_inl]
    rw [tsum_congr h1, ENNReal.tsum_comm]
    refine tsum_congr fun a => by rw [ENNReal.tsum_mul_right, ← haltProb_eq_stepHalt]
  · rw [ENNReal.tsum_sigma']
    have hterm : ∀ a : α,
        (∑' sb : (f a).State,
          runSteps (A.bind f) P t (Sum.inl (Sum.inr ⟨a, sb⟩)) * stepHalt (A.bind f) (Sum.inr ⟨a, sb⟩) b) =
        ∑ t₁ ∈ Finset.range t, haltProb A P t₁ a * haltProb (f a) P (t - t₁) b := by
      intro a
      have h1 : ∀ sb : (f a).State,
          runSteps (A.bind f) P t (Sum.inl (Sum.inr ⟨a, sb⟩)) * stepHalt (A.bind f) (Sum.inr ⟨a, sb⟩) b =
          ∑ t₁ ∈ Finset.range t,
            haltProb A P t₁ a * (runSteps (f a) P (t - t₁) (Sum.inl sb) * stepHalt (f a) sb b) := by
        intro sb
        rw [hR a sb, stepHalt_bind_inr, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t₁ _ => mul_assoc _ _ _
      rw [tsum_congr h1, ennreal_tsum_finsetSum]
      refine Finset.sum_congr rfl fun t₁ _ => by rw [ENNReal.tsum_mul_left, ← haltProb_eq_stepHalt]
    rw [tsum_congr hterm, ennreal_tsum_finsetSum]

lemma haltProb_map {n : ℕ} {α β : Type} (g : α → β) (A : SeqAlg n α)
    (P : AdmissibleMatrix n) (t : ℕ) (b : β) :
    haltProb (A.map g) P t b = ∑' a : α, if b = g a then haltProb A P t a else 0 := by
  unfold SeqAlg.map
  rw [haltProb_bind, Finset.sum_eq_single t]
  · refine tsum_congr fun a => ?_
    rw [Nat.sub_self, haltProb_pure]
    by_cases h : b = g a <;> simp [h]
  · intro t₁ ht₁ hne
    refine ENNReal.tsum_eq_zero.mpr fun a => ?_
    rw [haltProb_pure, if_neg (by intro ⟨h, _⟩; have := Finset.mem_range.mp ht₁; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) h

-- Exactness of SeqAlg.reverse
lemma runSteps_reverse {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) (t : ℕ) :
    ∀ s : A.State, runSteps A.reverse P t (Sum.inl s) = runSteps A P.rev t (Sum.inl s) := by
  have hnext : ∀ s s' : A.State, stepNext A.reverse P s s' = stepNext A P.rev s s' := by
    intro s s'; unfold stepNext
    change (((A.step s).map _).bind (nextProj P)) (some s') = _
    rw [PMF.bind_map]
    congr 1; congr 1; funext x
    rcases x with a | ⟨q, next⟩
    · rfl
    · simp [nextProj, oraclePMF_swap]
  induction t with
  | zero => intro s; rw [runSteps_zero_inl, runSteps_zero_inl]; rfl
  | succ t ih =>
    intro s'
    rw [runSteps_succ_inl_stepNext, runSteps_succ_inl_stepNext]
    refine tsum_congr fun s => by rw [ih s, hnext]

lemma haltProb_reverse {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n)
    (t : ℕ) (a : α) :
    haltProb A.reverse P t a = haltProb A P.rev t a := by
  rw [haltProb_eq_stepHalt, haltProb_eq_stepHalt]
  refine tsum_congr fun s => ?_
  rw [runSteps_reverse]
  congr 1
  unfold stepHalt
  change (((A.step s).map _).bind haltProj) (some a) = _
  rw [PMF.bind_map]
  congr 1; congr 1; funext x; rcases x with a' | ⟨q, next⟩ <;> rfl

lemma execDist_reverse {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) :
    execDist A.reverse P = execDist A P.rev :=
  pmf_option_ext_some fun ⟨t, a⟩ => haltProb_reverse A P t a

-- Exactness of SeqAlg.withBudget
lemma runSteps_withBudget_invariant {n : ℕ} {α : Type} (B : ℕ) (A : SeqAlg n α)
    (P : AdmissibleMatrix n) (t : ℕ) :
    ∀ (rem : ℕ) (s : A.State),
      runSteps (A.withBudget B) P t (Sum.inl (rem, s)) =
        if t + rem = B then runSteps A P t (Sum.inl s) else 0 := by
  have hnext0 : ∀ (s : A.State) (rs' : ℕ × A.State), stepNext (A.withBudget B) P (0, s) rs' = 0 := by
    intro s rs'; unfold stepNext
    change (((A.step s).map _).bind (nextProj P)) (some rs') = 0
    rw [PMF.bind_map, PMF.bind_apply, ennreal_tsum_sum]; simp [nextProj]
  have hnextS : ∀ (r : ℕ) (s : A.State) (rem' : ℕ) (s' : A.State),
      stepNext (A.withBudget B) P (r + 1, s) (rem', s') =
        if rem' = r then stepNext A P s s' else 0 := by
    intro r s rem' s'; unfold stepNext
    dsimp only [SeqAlg.withBudget]
    rw [PMF.bind_map, PMF.bind_apply, ennreal_tsum_sum]
    dsimp only [Function.comp_def]
    have h1 : (∑' a : α, A.step s (Sum.inl a) *
        (nextProj P (Sum.inl (some a) : Option α ⊕ (QueryPair n × (Bool → ℕ × A.State))))
          (some (rem', s'))) = 0 := by simp [nextProj]
    rw [h1, zero_add]
    by_cases hrem : rem' = r
    · subst hrem
      rw [if_pos rfl, PMF.bind_apply, ennreal_tsum_sum]
      have h1' : (∑' a : α, A.step s (Sum.inl a) *
          (nextProj P (Sum.inl a : α ⊕ (QueryPair n × (Bool → A.State)))) (some s')) = 0 := by
        simp [nextProj]
      rw [h1', zero_add]
      refine tsum_congr fun qn => by simp [nextProj, PMF.map_apply]
    · rw [if_neg hrem]
      refine ENNReal.tsum_eq_zero.mpr fun qn => by simp [nextProj, PMF.map_apply, hrem]
  induction t with
  | zero =>
    intro rem s
    rw [runSteps_zero_inl, runSteps_zero_inl, zero_add]
    change (A.init.map (fun s => (B, s))) (rem, s) = if rem = B then A.init s else 0
    rw [PMF.map_apply]
    by_cases h : rem = B
    · subst h; rw [if_pos rfl, tsum_eq_single s]
      · simp
      · intro s' hne; simp [hne.symm]
    · rw [if_neg h]; refine ENNReal.tsum_eq_zero.mpr fun s' => by simp [h]
  | succ t ih =>
    intro rem' s'
    rw [runSteps_succ_inl_stepNext]
    change (∑' rs : ℕ × A.State,
      runSteps (A.withBudget B) P t (Sum.inl rs) * stepNext (A.withBudget B) P rs (rem', s')) = _
    rw [ENNReal.tsum_prod', tsum_eq_single (rem' + 1)]
    · by_cases hB : t + 1 + rem' = B
      · rw [if_pos hB, runSteps_succ_inl_stepNext]
        refine tsum_congr fun s => by rw [ih (rem' + 1) s, if_pos (by omega), hnextS, if_pos rfl]
      · rw [if_neg hB]
        refine ENNReal.tsum_eq_zero.mpr fun s => by rw [ih (rem' + 1) s, if_neg (by omega), zero_mul]
    · intro rem hne
      cases rem with
      | zero => refine ENNReal.tsum_eq_zero.mpr fun s => by rw [hnext0, mul_zero]
      | succ r => refine ENNReal.tsum_eq_zero.mpr fun s => by rw [hnextS, if_neg (by omega), mul_zero]

lemma stepHalt_withBudget_some_aux {n : ℕ} {α : Type} (B : ℕ) (A : SeqAlg n α)
    (rem : ℕ) (s : A.State) (a : α) :
    stepHalt (A.withBudget B) (rem, s) (some a) = stepHalt A s a := by
  unfold stepHalt
  dsimp only [SeqAlg.withBudget]
  rw [PMF.bind_map, PMF.bind_apply, PMF.bind_apply, ennreal_tsum_sum, ennreal_tsum_sum]
  dsimp only [Function.comp_def]
  have h2 : (∑' qn : QueryPair n × (Bool → A.State), A.step s (Sum.inr qn) *
      (haltProj (match rem with
        | 0 => (Sum.inl none : Option α ⊕ (QueryPair n × (Bool → ℕ × A.State)))
        | rem' + 1 => Sum.inr (qn.1, fun b => (rem', qn.2 b)))) (some (some a))) = 0 := by
    cases rem <;> simp [haltProj]
  have h2' : (∑' qn : QueryPair n × (Bool → A.State), A.step s (Sum.inr qn) *
      (haltProj (Sum.inr qn : α ⊕ (QueryPair n × (Bool → A.State)))) (some a)) = 0 := by
    simp [haltProj]
  rw [h2, h2', add_zero, add_zero]
  refine tsum_congr fun x => by simp [haltProj]

lemma haltProb_withBudget_some {n : ℕ} {α : Type} (B : ℕ) (A : SeqAlg n α)
    (P : AdmissibleMatrix n) (t : ℕ) (a : α) :
    haltProb (A.withBudget B) P t (some a) = if t ≤ B then haltProb A P t a else 0 := by
  rw [haltProb_eq_stepHalt]
  change (∑' rs : ℕ × A.State,
    runSteps (A.withBudget B) P t (Sum.inl rs) * stepHalt (A.withBudget B) rs (some a)) = _
  rw [ENNReal.tsum_prod']
  by_cases hle : t ≤ B
  · rw [if_pos hle, haltProb_eq_stepHalt, tsum_eq_single (B - t)]
    · refine tsum_congr fun s => by
        rw [runSteps_withBudget_invariant, if_pos (by omega), stepHalt_withBudget_some_aux]
    · intro rem hne
      refine ENNReal.tsum_eq_zero.mpr fun s => by rw [runSteps_withBudget_invariant, if_neg (by omega), zero_mul]
  · rw [if_neg hle]
    refine ENNReal.tsum_eq_zero.mpr fun rem => ENNReal.tsum_eq_zero.mpr fun s => by
      rw [runSteps_withBudget_invariant, if_neg (by omega), zero_mul]

lemma aliveProb_withBudget_gt {n : ℕ} {α : Type} (B : ℕ) (A : SeqAlg n α)
    (P : AdmissibleMatrix n) {t : ℕ} (ht : B < t) :
    aliveProb (A.withBudget B) P t = 0 := by
  unfold aliveProb
  change (∑' rs : ℕ × A.State, runSteps (A.withBudget B) P t (Sum.inl rs)) = 0
  rw [ENNReal.tsum_prod']
  refine ENNReal.tsum_eq_zero.mpr fun rem => ENNReal.tsum_eq_zero.mpr fun s => by
    rw [runSteps_withBudget_invariant, if_neg (by omega)]

lemma nontermProb_withBudget {n : ℕ} {α : Type} (B : ℕ) (A : SeqAlg n α)
    (P : AdmissibleMatrix n) :
    nontermProb (A.withBudget B) P = 0 :=
  le_antisymm (le_trans (iInf_le _ (B + 1)) (le_of_eq (aliveProb_withBudget_gt B A P (Nat.lt_succ_self B)))) (zero_le _)

lemma haltProb_withBudget_none {n : ℕ} {α : Type} (B : ℕ) (A : SeqAlg n α)
    (P : AdmissibleMatrix n) (t : ℕ) :
    haltProb (A.withBudget B) P t none = if t = B then aliveProb A P (B + 1) else 0 := by
  have hstep_pos : ∀ (r : ℕ) (s : A.State), stepHalt (A.withBudget B) (r + 1, s) none = 0 := by
    intro r s; unfold stepHalt
    change (((A.step s).map _).bind haltProj) (some none) = 0
    rw [PMF.bind_map, PMF.bind_apply, ennreal_tsum_sum]; simp [haltProj]
  have hzero_ne : ∀ k, k ≠ B → haltProb (A.withBudget B) P k none = 0 := by
    intro k hk
    rw [haltProb_eq_stepHalt]
    change (∑' rs : ℕ × A.State,
      runSteps (A.withBudget B) P k (Sum.inl rs) * stepHalt (A.withBudget B) rs none) = 0
    rw [ENNReal.tsum_prod', tsum_eq_single 0]
    · refine ENNReal.tsum_eq_zero.mpr fun s => by
        rw [runSteps_withBudget_invariant, if_neg (by omega), zero_mul]
    · intro r hr
      cases r with
      | zero => exact absurd rfl hr
      | succ r => refine ENNReal.tsum_eq_zero.mpr fun s => by rw [hstep_pos, mul_zero]
  by_cases ht : t = B
  · subst t
    rw [if_pos rfl]
    have hsum := sum_haltProb_add_aliveProb (A.withBudget B) P (B + 1)
    have hA := sum_haltProb_add_aliveProb A P (B + 1)
    rw [aliveProb_withBudget_gt B A P (Nat.lt_succ_self B), add_zero] at hsum
    have hsplit : ∀ k ∈ Finset.range (B + 1),
        (∑' x : Option α, haltProb (A.withBudget B) P k x) =
          haltProb (A.withBudget B) P k none + ∑' a : α, haltProb A P k a := by
      intro k hk
      rw [ennreal_tsum_option]
      congr 1
      refine tsum_congr fun a => by
        rw [haltProb_withBudget_some, if_pos (by have := Finset.mem_range.mp hk; omega)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun k hk => hzero_ne k (by have := Finset.mem_range.mp hk; omega)),
      zero_add, add_comm] at hsum
    have hfin : (∑ k ∈ Finset.range (B + 1), ∑' a : α, haltProb A P k a) ≠ ⊤ := by
      intro htop; rw [htop, top_add] at hA; exact ENNReal.top_ne_one hA
    exact (ENNReal.add_right_inj hfin).mp (hsum.trans hA.symm)
  · rw [if_neg ht]
    exact hzero_ne t ht

lemma aliveProb_eq_tail_add_nonterm {n : ℕ} {α : Type} (A : SeqAlg n α)
    (P : AdmissibleMatrix n) (T : ℕ) :
    aliveProb A P T =
      (∑' (p : ℕ × α), if T ≤ p.1 then haltProb A P p.1 p.2 else 0) + nontermProb A P := by
  have h1 := sum_haltProb_add_aliveProb A P T
  have h2 := tsum_haltProb_add_nontermProb A P
  have hsplit : (∑' (p : ℕ × α), haltProb A P p.1 p.2) =
      (∑ t ∈ Finset.range T, ∑' a : α, haltProb A P t a) +
      (∑' (p : ℕ × α), if T ≤ p.1 then haltProb A P p.1 p.2 else 0) := by
    have hp : ∀ p : ℕ × α, haltProb A P p.1 p.2 =
        (if p.1 < T then haltProb A P p.1 p.2 else 0) +
        (if T ≤ p.1 then haltProb A P p.1 p.2 else 0) := by
      intro p
      by_cases h : p.1 < T
      · rw [if_pos h, if_neg (by omega), add_zero]
      · rw [if_neg h, if_pos (by omega), zero_add]
    rw [tsum_congr hp, ENNReal.tsum_add]
    congr 1
    rw [ENNReal.tsum_prod', tsum_eq_sum (s := Finset.range T)]
    · refine Finset.sum_congr rfl fun t ht => tsum_congr fun a => if_pos (Finset.mem_range.mp ht)
    · intro t ht; rw [Finset.mem_range] at ht; simp [ht]
  rw [hsplit, add_assoc] at h2
  have hfin : (∑ t ∈ Finset.range T, ∑' a : α, haltProb A P t a) ≠ ⊤ := by
    intro htop; rw [htop, top_add] at h1; exact ENNReal.top_ne_one h1
  exact (ENNReal.add_right_inj hfin).mp (h1.trans h2.symm)

-- Compact ProdAlg lemmas via haltProb_of_stateInj

def prodFirstNext {n : ℕ} {σ : Type} (B : ProdAlg n σ) (P : AdmissibleMatrix n)
    (cs : B.ContState) : ℝ≥0∞ :=
  (B.first.bind fun ⟨q, next⟩ => (oraclePMF P q).map next) cs

def prodContNext {n : ℕ} {σ : Type} (B : ProdAlg n σ) (P : AdmissibleMatrix n)
    (cs cs' : B.ContState) : ℝ≥0∞ :=
  ((B.contStep cs).bind (nextProj P)) (some cs')

def prodContHalt {n : ℕ} {σ : Type} (B : ProdAlg n σ) (cs : B.ContState) (s : σ) : ℝ≥0∞ :=
  ((B.contStep cs).bind haltProj) (some s)

lemma prodContHalt_eq_apply {n : ℕ} {σ : Type} (B : ProdAlg n σ) (cs : B.ContState) (s : σ) :
    prodContHalt B cs s = B.contStep cs (Sum.inl s) := by
  unfold prodContHalt
  rw [PMF.bind_apply, ennreal_tsum_sum]
  have h2 : (∑' qn : QueryPair n × (Bool → B.ContState),
      B.contStep cs (Sum.inr qn) * (haltProj (Sum.inr qn) : PMF (Option σ)) (some s)) = 0 := by
    simp [haltProj]
  rw [h2, add_zero, tsum_eq_single s]
  · simp [haltProj]
  · intro x hne; simp [haltProj, hne.symm]

lemma stepNext_prodAlg_none {n : ℕ} {σ : Type} (B : ProdAlg n σ) (P : AdmissibleMatrix n)
    (s' : Option B.ContState) :
    stepNext B.toSeqAlg P none s' = match s' with | none => 0 | some cs => prodFirstNext B P cs := by
  unfold stepNext prodFirstNext
  change ((B.first.map _).bind (nextProj P)) (some s') = _
  rw [PMF.bind_map, PMF.bind_apply]
  cases s' with
  | none => simp [nextProj, PMF.map_apply]
  | some cs =>
    dsimp only
    rw [PMF.bind_apply]
    refine tsum_congr fun qn => by simp [nextProj, PMF.map_apply]

lemma stepNext_prodAlg_some {n : ℕ} {σ : Type} (B : ProdAlg n σ) (P : AdmissibleMatrix n)
    (cs : B.ContState) (s' : Option B.ContState) :
    stepNext B.toSeqAlg P (some cs) s' = match s' with | none => 0 | some cs' => prodContNext B P cs cs' := by
  unfold stepNext prodContNext
  change (((B.contStep cs).map (mapCont some)).bind (nextProj P)) (some s') = _
  rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
  cases s' with
  | none => simp
  | some cs' =>
    simp only [Option.map_none, reduceCtorEq, ↓reduceIte, zero_add, Option.map_some, Option.some.injEq]
    rw [tsum_eq_single cs']
    · simp
    · intro x hne; simp [hne.symm]

lemma stepHalt_prodAlg_none {n : ℕ} {σ : Type} (B : ProdAlg n σ) (s : σ) :
    stepHalt B.toSeqAlg none s = 0 := by
  unfold stepHalt
  change ((B.first.map _).bind haltProj) (some s) = 0
  rw [PMF.bind_map, PMF.bind_apply]; simp [haltProj]

lemma stepHalt_prodAlg_some {n : ℕ} {σ : Type} (B : ProdAlg n σ) (cs : B.ContState) (s : σ) :
    stepHalt B.toSeqAlg (some cs) s = prodContHalt B cs s := by
  unfold stepHalt prodContHalt
  change (((B.contStep cs).map (mapCont some)).bind haltProj) (some s) = _
  rw [bind_map_haltProj]

lemma haltProb_prodAlg_zero {n : ℕ} {σ : Type} (B : ProdAlg n σ) (P : AdmissibleMatrix n) (s : σ) :
    haltProb B.toSeqAlg P 0 s = 0 := by
  rw [haltProb_eq_stepHalt]
  change (∑' x : Option B.ContState, runSteps B.toSeqAlg P 0 (Sum.inl x) * stepHalt B.toSeqAlg x s) = 0
  rw [ennreal_tsum_option, stepHalt_prodAlg_none, mul_zero, zero_add]
  refine ENNReal.tsum_eq_zero.mpr fun cs => by rw [runSteps_zero_inl]; simp [ProdAlg.toSeqAlg]

lemma runSteps_prodAlg_succ_none {n : ℕ} {σ : Type} (B : ProdAlg n σ) (P : AdmissibleMatrix n) (t : ℕ) :
    runSteps B.toSeqAlg P (t + 1) (Sum.inl none) = 0 := by
  rw [runSteps_succ_inl_stepNext]
  change (∑' x : Option B.ContState, runSteps B.toSeqAlg P t (Sum.inl x) * stepNext B.toSeqAlg P x none) = 0
  rw [ennreal_tsum_option, stepNext_prodAlg_none, mul_zero, zero_add]
  refine ENNReal.tsum_eq_zero.mpr fun cs => by rw [stepNext_prodAlg_some, mul_zero]

lemma runSteps_prodAlg_one_some {n : ℕ} {σ : Type} (B : ProdAlg n σ) (P : AdmissibleMatrix n)
    (cs : B.ContState) :
    runSteps B.toSeqAlg P 1 (Sum.inl (some cs)) = prodFirstNext B P cs := by
  rw [runSteps_succ_inl_stepNext]
  change (∑' x : Option B.ContState, runSteps B.toSeqAlg P 0 (Sum.inl x) * stepNext B.toSeqAlg P x (some cs)) = _
  rw [ennreal_tsum_option, runSteps_zero_inl]
  have h0 : B.toSeqAlg.init none = 1 := by simp [ProdAlg.toSeqAlg]
  have hs : ∀ cs', runSteps B.toSeqAlg P 0 (Sum.inl (some cs')) = 0 := by
    intro cs'; rw [runSteps_zero_inl]; simp [ProdAlg.toSeqAlg]
  simp [h0, hs, stepNext_prodAlg_none]

lemma runSteps_prodAlg_succ_succ_some {n : ℕ} {σ : Type} (B : ProdAlg n σ) (P : AdmissibleMatrix n)
    (t : ℕ) (cs' : B.ContState) :
    runSteps B.toSeqAlg P (t + 2) (Sum.inl (some cs')) =
      ∑' cs : B.ContState, runSteps B.toSeqAlg P (t + 1) (Sum.inl (some cs)) * prodContNext B P cs cs' := by
  rw [runSteps_succ_inl_stepNext]
  change (∑' x : Option B.ContState,
    runSteps B.toSeqAlg P (t + 1) (Sum.inl x) * stepNext B.toSeqAlg P x (some cs')) = _
  rw [ennreal_tsum_option, runSteps_prodAlg_succ_none, zero_mul, zero_add]
  refine tsum_congr fun cs => by rw [stepNext_prodAlg_some]

lemma haltProb_prodAlg_succ {n : ℕ} {σ : Type} (B : ProdAlg n σ) (P : AdmissibleMatrix n)
    (t : ℕ) (s : σ) :
    haltProb B.toSeqAlg P (t + 1) s =
      ∑' cs : B.ContState, runSteps B.toSeqAlg P (t + 1) (Sum.inl (some cs)) * prodContHalt B cs s := by
  rw [haltProb_eq_stepHalt]
  change (∑' x : Option B.ContState,
    runSteps B.toSeqAlg P (t + 1) (Sum.inl x) * stepHalt B.toSeqAlg x s) = _
  rw [ennreal_tsum_option, runSteps_prodAlg_succ_none, zero_mul, zero_add]
  refine tsum_congr fun cs => by rw [stepHalt_prodAlg_some]

lemma haltProb_prodAlg_reverse {n : ℕ} {α : Type} (B : ProdAlg n α) (P : AdmissibleMatrix n)
    (t : ℕ) (a : α) :
    haltProb B.reverse.toSeqAlg P t a = haltProb B.toSeqAlg P.rev t a := by
  have heq : B.reverse.toSeqAlg = B.toSeqAlg.reverse := by
    cases B with
    | mk CS first contStep =>
      unfold ProdAlg.reverse ProdAlg.toSeqAlg SeqAlg.reverse
      dsimp only; congr 1; funext s
      cases s with
      | none =>
        dsimp only
        rw [PMF.map_comp, PMF.map_comp]
        congr 1
      | some cs =>
        dsimp only
        rw [PMF.map_comp, PMF.map_comp]
        congr 1; funext x; rcases x with a' | ⟨q, next⟩ <;> rfl
  rw [heq]; exact haltProb_reverse B.toSeqAlg P t a

-- 35-line proof of haltProb_prodAlg_ofSeqStep via haltProb_of_stateInj
lemma haltProb_prodAlg_ofSeqStep {n : ℕ} {ι σ : Type}
    (d : PMF ι) (q : ι → QueryPair n) (f : ι → Bool → SeqAlg n σ)
    (P : AdmissibleMatrix n) (t : ℕ) (out : σ) :
    haltProb (ProdAlg.ofSeqStep d q f).toSeqAlg P t out =
      haltProb ((SeqAlg.sample d).bind fun i => (SeqAlg.query (q i)).bind (f i)) P t out := by
  set A := (ProdAlg.ofSeqStep d q f).toSeqAlg
  set B := (SeqAlg.sample d).bind fun i => (SeqAlg.query (q i)).bind (f i)
  let φ : A.State → B.State
    | none => Sum.inl ()
    | some (Sum.inl (i, b)) => Sum.inr ⟨i, Sum.inl (some b)⟩
    | some (Sum.inr ⟨(i, b), s⟩) => Sum.inr ⟨i, Sum.inr ⟨b, s⟩⟩
  have hφ : Function.Injective φ := by
    rintro (_ | ⟨i₁, b₁⟩ | ⟨⟨i₁, b₁⟩, s₁⟩) (_ | ⟨i₂, b₂⟩ | ⟨⟨i₂, b₂⟩, s₂⟩) h <;>
      dsimp only [φ] at h <;> cases h <;> rfl
  apply haltProb_of_stateInj A B P φ hφ
  · rintro (_ | ⟨i, b⟩ | ⟨⟨i, b⟩, s⟩)
    · dsimp only [φ, A, B, ProdAlg.toSeqAlg, SeqAlg.bind, SeqAlg.sample]
      rw [PMF.pure_map]; simp
    · dsimp only [φ, A, B, ProdAlg.toSeqAlg, SeqAlg.bind, SeqAlg.sample]
      rw [PMF.pure_map]; simp
    · dsimp only [φ, A, B, ProdAlg.toSeqAlg, SeqAlg.bind, SeqAlg.sample]
      rw [PMF.pure_map]; simp
  · rintro (_ | ⟨i, (_ | b) | ⟨b, s⟩⟩) hnot
    · exact absurd rfl (hnot none)
    · dsimp only [B, SeqAlg.bind, SeqAlg.sample]; rw [PMF.pure_map]; simp
    · exact absurd rfl (hnot (some (Sum.inl (i, b))))
    · exact absurd rfl (hnot (some (Sum.inr ⟨(i, b), s⟩)))
  · rintro (_ | ⟨i₁, b₁⟩ | ⟨⟨i₁, b₁⟩, s₁⟩) (_ | ⟨i₂, b₂⟩ | ⟨⟨i₂, b₂⟩, s₂⟩)
    · rw [stepNext_prodAlg_none, stepNext_bind_inl_inl]; simp [stepNext, SeqAlg.sample, PMF.bind_map, nextProj]
    · rw [stepNext_prodAlg_none, stepNext_bind_inl_inr]
      have hs : stepHalt (SeqAlg.sample (n := n) d) () i₂ = d i₂ := by
        unfold stepHalt; dsimp only [SeqAlg.sample]
        rw [PMF.bind_map, PMF.bind_apply, tsum_eq_single i₂]
        · simp [haltProj]
        · intro j hne; simp [haltProj, hne.symm]
      rw [hs]
      have hinit_q : (∑' sb : ((SeqAlg.query (q i₂)).bind (f i₂)).State,
          ((SeqAlg.query (q i₂)).bind (f i₂)).init sb *
            stepNext ((SeqAlg.query (q i₂)).bind (f i₂)) P sb (Sum.inl (some b₂))) = oraclePMF P (q i₂) b₂ := by
        change (∑' sb : Option Bool ⊕ Sigma (fun b : Bool => (f i₂ b).State), _) = _
        rw [ennreal_tsum_sum]
        have hR : (∑' p : Sigma (fun b : Bool => (f i₂ b).State),
            ((SeqAlg.query (q i₂)).bind (f i₂)).init (Sum.inr p) *
              stepNext ((SeqAlg.query (q i₂)).bind (f i₂)) P (Sum.inr p) (Sum.inl (some b₂))) = 0 := by
          refine ENNReal.tsum_eq_zero.mpr fun p => by rw [stepNext_bind_inr_inl, mul_zero]
        rw [hR, add_zero, ennreal_tsum_option]
        have hS : ∀ r : Bool, ((SeqAlg.query (q i₂)).bind (f i₂)).init (Sum.inl (some r)) = 0 := by
          intro r; dsimp only [SeqAlg.bind, SeqAlg.query]; rw [PMF.pure_map]; simp
        have h0 : ((SeqAlg.query (q i₂)).bind (f i₂)).init (Sum.inl none) = 1 := by
          dsimp only [SeqAlg.bind, SeqAlg.query]; rw [PMF.pure_map]; simp
        simp only [hS, zero_mul, tsum_zero, add_zero, h0, one_mul]
        rw [stepNext_bind_inl_inl (SeqAlg.query (q i₂)) (f i₂)]
        simp only [stepNext, SeqAlg.query, PMF.pure_bind, nextProj, PMF.map_apply]
        rw [tsum_eq_single b₂]
        · simp
        · intro r hne; simp [hne.symm]
      rw [hinit_q]
      unfold prodFirstNext
      dsimp only [ProdAlg.ofSeqStep]
      rw [PMF.bind_map, PMF.bind_apply, tsum_eq_single i₂]
      · dsimp only [Function.comp_def]
        rw [PMF.map_apply, tsum_eq_single b₂]
        · simp
        · intro r hne; simp [hne.symm]
      · intro j hne
        dsimp only [Function.comp_def]
        have hz : ((oraclePMF P (q j)).map (fun b => (Sum.inl (j, b) : (ProdAlg.ofSeqStep d q f).ContState)))
            (Sum.inl (i₂, b₂)) = 0 := by simp [PMF.map_apply, hne.symm]
        rw [hz, mul_zero]
    · rw [stepNext_prodAlg_none, stepNext_bind_inl_inr]
      have hz : (∑' sb : ((SeqAlg.query (q i₂)).bind (f i₂)).State,
          ((SeqAlg.query (q i₂)).bind (f i₂)).init sb *
            stepNext ((SeqAlg.query (q i₂)).bind (f i₂)) P sb (Sum.inr ⟨b₂, s₂⟩)) = 0 := by
        change (∑' sb : Option Bool ⊕ Sigma (fun b : Bool => (f i₂ b).State), _) = 0
        rw [ennreal_tsum_sum]
        have hR : (∑' p : Sigma (fun b : Bool => (f i₂ b).State),
            ((SeqAlg.query (q i₂)).bind (f i₂)).init (Sum.inr p) *
              stepNext ((SeqAlg.query (q i₂)).bind (f i₂)) P (Sum.inr p) (Sum.inr ⟨b₂, s₂⟩)) = 0 := by
          refine ENNReal.tsum_eq_zero.mpr fun p => by
            dsimp only [SeqAlg.bind, SeqAlg.query]; rw [PMF.pure_map]; simp
        rw [hR, add_zero, ennreal_tsum_option]
        have hS : ∀ r : Bool, ((SeqAlg.query (q i₂)).bind (f i₂)).init (Sum.inl (some r)) = 0 := by
          intro r; dsimp only [SeqAlg.bind, SeqAlg.query]; rw [PMF.pure_map]; simp
        simp only [hS, zero_mul, tsum_zero, add_zero]
        rw [stepNext_bind_inl_inr (SeqAlg.query (q i₂)) (f i₂)]
        have h0 : stepHalt (SeqAlg.query (q i₂)) none b₂ = 0 := by simp [stepHalt, SeqAlg.query, haltProj]
        rw [h0, zero_mul, mul_zero]
      rw [hz, mul_zero]
      unfold prodFirstNext
      dsimp only [ProdAlg.ofSeqStep]
      rw [PMF.bind_map, PMF.bind_apply]; simp [PMF.map_apply]
    · rw [stepNext_prodAlg_some, stepNext_bind_inr_inl]
    · rw [stepNext_prodAlg_some, stepNext_bind_inr_inr]
      dsimp only
      have hL : prodContNext (ProdAlg.ofSeqStep d q f) P (Sum.inl (i₁, b₁)) (Sum.inl (i₂, b₂)) = 0 := by
        unfold prodContNext
        dsimp only [ProdAlg.ofSeqStep]
        rw [PMF.bind_bind, PMF.bind_apply]
        refine ENNReal.tsum_eq_zero.mpr fun s => ?_
        rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]; simp
      rw [hL]
      split_ifs with hi
      · subst hi; rw [stepNext_bind_inl_inl]; simp [stepNext, SeqAlg.query, nextProj]
      · rfl
    · rw [stepNext_prodAlg_some, stepNext_bind_inr_inr]
      unfold prodContNext
      dsimp only [ProdAlg.ofSeqStep]
      rw [PMF.bind_bind, PMF.bind_apply]
      by_cases hi : i₁ = i₂
      · subst hi
        rw [dif_pos rfl, stepNext_bind_inl_inr]
        by_cases hb : b₁ = b₂
        · subst hb
          have hq : stepHalt (SeqAlg.query (q i₁)) (some b₁) b₁ = 1 := by simp [stepHalt, SeqAlg.query, haltProj]
          rw [hq, one_mul]
          refine tsum_congr fun s => ?_
          congr 1
          rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
          simp only [Option.map_none, reduceCtorEq, ↓reduceIte, zero_add, Option.map_some,
            Option.some.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
          rw [tsum_eq_single s₂]
          · simp [stepNext]
          · intro s' hne; simp [hne.symm]
        · have hq : stepHalt (SeqAlg.query (q i₁)) (some b₁) b₂ = 0 := by simp [stepHalt, SeqAlg.query, haltProj, Ne.symm hb]
          rw [hq, zero_mul]
          refine ENNReal.tsum_eq_zero.mpr fun s => ?_
          rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
          have hne' : ∀ s', (some (Sum.inr ⟨(i₁, b₂), s₂⟩) : Option (ProdAlg.ofSeqStep d q f).ContState) ≠
              some (Sum.inr ⟨(i₁, b₁), s'⟩) := fun s' heq => hb (Prod.mk.inj (congrArg Sigma.fst (Sum.inr.inj (Option.some.inj heq)))).2.symm
          simp [hne']
      · rw [dif_neg hi]
        refine ENNReal.tsum_eq_zero.mpr fun s => ?_
        rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
        have hne' : ∀ s', (some (Sum.inr ⟨(i₂, b₂), s₂⟩) : Option (ProdAlg.ofSeqStep d q f).ContState) ≠
            some (Sum.inr ⟨(i₁, b₁), s'⟩) := fun s' heq => hi (Prod.mk.inj (congrArg Sigma.fst (Sum.inr.inj (Option.some.inj heq)))).1.symm
        simp [hne']
    · rw [stepNext_prodAlg_some, stepNext_bind_inr_inl]
    · rw [stepNext_prodAlg_some, stepNext_bind_inr_inr]
      dsimp only
      have hL : prodContNext (ProdAlg.ofSeqStep d q f) P (Sum.inr ⟨(i₁, b₁), s₁⟩) (Sum.inl (i₂, b₂)) = 0 := by
        unfold prodContNext
        dsimp only [ProdAlg.ofSeqStep]
        rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]; simp
      rw [hL]
      split_ifs with hi
      · subst hi; rw [stepNext_bind_inr_inl]
      · rfl
    · rw [stepNext_prodAlg_some, stepNext_bind_inr_inr]
      unfold prodContNext
      dsimp only [ProdAlg.ofSeqStep]
      rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
      by_cases hi : i₁ = i₂
      · subst hi
        rw [dif_pos rfl, stepNext_bind_inr_inr]
        by_cases hb : b₁ = b₂
        · subst hb
          rw [dif_pos rfl]
          simp only [Option.map_none, reduceCtorEq, ↓reduceIte, zero_add, Option.map_some,
            Option.some.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
          rw [tsum_eq_single s₂]
          · simp [stepNext]
          · intro s' hne; simp [hne.symm]
        · rw [dif_neg hb]
          have hne' : ∀ s', (some (Sum.inr ⟨(i₁, b₂), s₂⟩) : Option (ProdAlg.ofSeqStep d q f).ContState) ≠
              some (Sum.inr ⟨(i₁, b₁), s'⟩) := fun s' heq => hb (Prod.mk.inj (congrArg Sigma.fst (Sum.inr.inj (Option.some.inj heq)))).2.symm
          simp [hne']
      · rw [dif_neg hi]
        have hne' : ∀ s', (some (Sum.inr ⟨(i₂, b₂), s₂⟩) : Option (ProdAlg.ofSeqStep d q f).ContState) ≠
            some (Sum.inr ⟨(i₁, b₁), s'⟩) := fun s' heq => hi (Prod.mk.inj (congrArg Sigma.fst (Sum.inr.inj (Option.some.inj heq)))).1.symm
        simp [hne']
  · rintro (_ | ⟨i₁, b₁⟩ | ⟨⟨i₁, b₁⟩, s₁⟩) (_ | ⟨i₂, (_ | b₂) | ⟨b₂, s₂⟩⟩) hnot
    · exact absurd rfl (hnot none)
    · rw [stepNext_bind_inl_inr]
      have hz : (∑' sb : ((SeqAlg.query (q i₂)).bind (f i₂)).State,
          ((SeqAlg.query (q i₂)).bind (f i₂)).init sb *
            stepNext ((SeqAlg.query (q i₂)).bind (f i₂)) P sb (Sum.inl none)) = 0 := by
        change (∑' sb : Option Bool ⊕ Sigma (fun b : Bool => (f i₂ b).State), _) = 0
        rw [ennreal_tsum_sum]
        have hR : (∑' p : Sigma (fun b : Bool => (f i₂ b).State),
            ((SeqAlg.query (q i₂)).bind (f i₂)).init (Sum.inr p) *
              stepNext ((SeqAlg.query (q i₂)).bind (f i₂)) P (Sum.inr p) (Sum.inl none)) = 0 :=
          ENNReal.tsum_eq_zero.mpr fun p => by rw [stepNext_bind_inr_inl, mul_zero]
        rw [hR, add_zero, ennreal_tsum_option]
        have hS : ∀ r : Bool, stepNext ((SeqAlg.query (q i₂)).bind (f i₂)) P (Sum.inl (some r)) (Sum.inl none) = 0 := by
          intro r; rw [stepNext_bind_inl_inl]; simp [stepNext, SeqAlg.query, nextProj]
        have h0 : stepNext ((SeqAlg.query (q i₂)).bind (f i₂)) P (Sum.inl none) (Sum.inl none) = 0 := by
          rw [stepNext_bind_inl_inl]; simp [stepNext, SeqAlg.query, nextProj, PMF.map_apply]
        simp [hS, h0]
      rw [hz, mul_zero]
    · exact absurd rfl (hnot (some (Sum.inl (i₂, b₂))))
    · exact absurd rfl (hnot (some (Sum.inr ⟨(i₂, b₂), s₂⟩)))
    · exact absurd rfl (hnot none)
    · rw [stepNext_bind_inr_inr]
      split_ifs with hi
      · subst hi; rw [stepNext_bind_inl_inl]; simp [stepNext, SeqAlg.query, nextProj]
      · rfl
    · exact absurd rfl (hnot (some (Sum.inl (i₂, b₂))))
    · exact absurd rfl (hnot (some (Sum.inr ⟨(i₂, b₂), s₂⟩)))
    · exact absurd rfl (hnot none)
    · rw [stepNext_bind_inr_inr]
      split_ifs with hi
      · subst hi; rw [stepNext_bind_inr_inl]
      · rfl
    · exact absurd rfl (hnot (some (Sum.inl (i₂, b₂))))
    · exact absurd rfl (hnot (some (Sum.inr ⟨(i₂, b₂), s₂⟩)))
  · rintro (_ | ⟨i, b⟩ | ⟨⟨i, b⟩, s⟩) a
    · rw [stepHalt_prodAlg_none, stepHalt_bind_inl]
      refine (ENNReal.tsum_eq_zero.mpr fun i => ?_).symm
      have hz : (∑' sb : ((SeqAlg.query (q i)).bind (f i)).State,
          ((SeqAlg.query (q i)).bind (f i)).init sb *
            stepHalt ((SeqAlg.query (q i)).bind (f i)) sb a) = 0 := by
        change (∑' sb : Option Bool ⊕ Sigma (fun b : Bool => (f i b).State), _) = 0
        rw [ennreal_tsum_sum]
        have hR : (∑' p : Sigma (fun b : Bool => (f i b).State),
            ((SeqAlg.query (q i)).bind (f i)).init (Sum.inr p) *
              stepHalt ((SeqAlg.query (q i)).bind (f i)) (Sum.inr p) a) = 0 :=
          ENNReal.tsum_eq_zero.mpr fun p => by
            have hi0 : ((SeqAlg.query (q i)).bind (f i)).init (Sum.inr p) = 0 := by
              dsimp only [SeqAlg.bind, SeqAlg.query]; rw [PMF.pure_map]; simp
            rw [hi0, zero_mul]
        rw [hR, add_zero, ennreal_tsum_option]
        have hS : ∀ r : Bool, ((SeqAlg.query (q i)).bind (f i)).init (Sum.inl (some r)) = 0 := by
          intro r; dsimp only [SeqAlg.bind, SeqAlg.query]; rw [PMF.pure_map]; simp
        simp only [hS, zero_mul, tsum_zero, add_zero]
        rw [stepHalt_bind_inl (SeqAlg.query (q i)) (f i)]
        have hq0 : ∀ r, stepHalt (SeqAlg.query (q i)) none r = 0 := fun r => by simp [stepHalt, SeqAlg.query, haltProj]
        simp [hq0]
      rw [hz, mul_zero]
    · rw [stepHalt_prodAlg_some, stepHalt_bind_inr, stepHalt_bind_inl]
      rw [tsum_eq_single b]
      · have hq : stepHalt (SeqAlg.query (q i)) (some b) b = 1 := by simp [stepHalt, SeqAlg.query, haltProj]
        rw [hq, one_mul]
        unfold prodContHalt
        dsimp only [ProdAlg.ofSeqStep]
        rw [PMF.bind_bind, PMF.bind_apply]
        refine tsum_congr fun s => by rw [bind_map_haltProj]; rfl
      · intro r hne
        have hq : stepHalt (SeqAlg.query (q i)) (some b) r = 0 := by simp [stepHalt, SeqAlg.query, haltProj, hne]
        rw [hq, zero_mul]
    · rw [stepHalt_prodAlg_some, stepHalt_bind_inr, stepHalt_bind_inr]
      unfold prodContHalt
      dsimp only [ProdAlg.ofSeqStep]
      rw [bind_map_haltProj]; rfl

-- 30-line proof of haltProb_prodAlg_bind via haltProb_of_stateInj
lemma haltProb_prodAlg_bind {n : ℕ} {α β : Type} (B : ProdAlg n α) (f : α → SeqAlg n β)
    (P : AdmissibleMatrix n) (t : ℕ) (b : β) :
    haltProb (B.bind f).toSeqAlg P t b = haltProb (B.toSeqAlg.bind f) P t b := by
  let φ : (B.bind f).toSeqAlg.State → (B.toSeqAlg.bind f).State
    | none => Sum.inl none
    | some (Sum.inl cs) => Sum.inl (some cs)
    | some (Sum.inr p) => Sum.inr p
  have hφ : Function.Injective φ := by
    rintro (_ | cs₁ | p₁) (_ | cs₂ | p₂) h <;> dsimp only [φ] at h <;> cases h <;> rfl
  have hsurj : ∀ y : (B.toSeqAlg.bind f).State, ∃ x, φ x = y := by
    rintro ((_ | cs) | p)
    · exact ⟨none, rfl⟩
    · exact ⟨some (Sum.inl cs), rfl⟩
    · exact ⟨some (Sum.inr p), rfl⟩
  apply haltProb_of_stateInj (B.bind f).toSeqAlg (B.toSeqAlg.bind f) P φ hφ
  · rintro (_ | cs | p)
    · dsimp only [φ, ProdAlg.toSeqAlg, SeqAlg.bind]; rw [PMF.pure_map]; simp
    · dsimp only [φ, ProdAlg.toSeqAlg, SeqAlg.bind]; rw [PMF.pure_map]; simp
    · dsimp only [φ, ProdAlg.toSeqAlg, SeqAlg.bind]; rw [PMF.pure_map]; simp
  · intro s' hnot; rcases hsurj s' with ⟨x, hx⟩; exact absurd hx (hnot x)
  · rintro (_ | cs₁ | ⟨a₁, sb₁⟩) (_ | cs₂ | ⟨a₂, sb₂⟩)
    · rw [stepNext_prodAlg_none, stepNext_bind_inl_inl, stepNext_prodAlg_none]
    · rw [stepNext_prodAlg_none, stepNext_bind_inl_inl, stepNext_prodAlg_none]
      unfold prodFirstNext
      dsimp only [ProdAlg.bind]
      rw [PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun qn => by simp [PMF.map_apply]
    · rw [stepNext_prodAlg_none, stepNext_bind_inl_inr, stepHalt_prodAlg_none, zero_mul]
      unfold prodFirstNext
      dsimp only [ProdAlg.bind]
      rw [PMF.bind_map, PMF.bind_apply]; simp [PMF.map_apply]
    · rw [stepNext_prodAlg_some, stepNext_bind_inl_inl, stepNext_prodAlg_some]
    · rw [stepNext_prodAlg_some, stepNext_bind_inl_inl, stepNext_prodAlg_some]
      unfold prodContNext
      dsimp only [ProdAlg.bind]
      rw [PMF.bind_bind, PMF.bind_apply, PMF.bind_apply, ennreal_tsum_sum, ennreal_tsum_sum]
      have h1 : (∑' a : α, B.contStep cs₁ (Sum.inl a) *
          (((f a).init.bind fun sb =>
            ((f a).step sb).map (mapCont (fun r => (Sum.inr ⟨a, r⟩ : (B.bind f).ContState)))).bind
            (nextProj P)) (some (Sum.inl cs₂))) = 0 := by
        refine ENNReal.tsum_eq_zero.mpr fun a => ?_
        rw [PMF.bind_bind, PMF.bind_apply]
        have hz : (∑' sb : (f a).State, (f a).init sb *
            ((((f a).step sb).map (mapCont (fun r => (Sum.inr ⟨a, r⟩ : (B.bind f).ContState)))).bind
              (nextProj P)) (some (Sum.inl cs₂))) = 0 :=
          ENNReal.tsum_eq_zero.mpr fun sb => by rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]; simp
        rw [hz, mul_zero]
      have h1' : (∑' a : α, B.contStep cs₁ (Sum.inl a) *
          (nextProj P (Sum.inl a : α ⊕ (QueryPair n × (Bool → B.ContState)))) (some cs₂)) = 0 := by simp [nextProj]
      rw [h1, h1', zero_add, zero_add]
      refine tsum_congr fun qn => by simp [PMF.pure_bind, nextProj, PMF.map_apply]
    · rw [stepNext_prodAlg_some, stepNext_bind_inl_inr, stepHalt_prodAlg_some]
      unfold prodContNext
      dsimp only [ProdAlg.bind]
      rw [PMF.bind_bind, PMF.bind_apply, ennreal_tsum_sum]
      dsimp only
      rw [add_comm, ENNReal.tsum_eq_zero.mpr (fun qn => by simp [PMF.pure_bind, nextProj, PMF.map_apply]),
        zero_add, tsum_eq_single a₂]
      · rw [← prodContHalt_eq_apply B cs₁ a₂]; congr 1
        rw [PMF.bind_bind, PMF.bind_apply]
        refine tsum_congr fun sb => ?_
        congr 1
        rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
        simp only [Option.map_none, reduceCtorEq, ↓reduceIte, zero_add, Option.map_some,
          Option.some.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
        rw [tsum_eq_single sb₂]
        · simp [stepNext]
        · intro sb' hne; simp [hne.symm]
      · intro a' hne
        rw [PMF.bind_bind, PMF.bind_apply]
        have hz : (∑' sb : (f a').State, (f a').init sb *
            ((((f a').step sb).map (mapCont (fun r => (Sum.inr ⟨a', r⟩ : (B.bind f).ContState)))).bind
              (nextProj P)) (some (Sum.inr ⟨a₂, sb₂⟩))) = 0 := by
          refine ENNReal.tsum_eq_zero.mpr fun sb => ?_
          rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
          have hne' : ∀ s : (f a').State, (some (Sum.inr ⟨a₂, sb₂⟩) : Option (B.bind f).ContState) ≠
              some (Sum.inr ⟨a', s⟩) := fun s heq => hne.symm (congrArg Sigma.fst (Sum.inr.inj (Option.some.inj heq)))
          simp [hne']
        rw [hz, mul_zero]
    · rw [stepNext_prodAlg_some, stepNext_bind_inr_inl]
    · rw [stepNext_prodAlg_some, stepNext_bind_inr_inl]
      unfold prodContNext
      dsimp only [ProdAlg.bind]
      rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]; simp
    · rw [stepNext_prodAlg_some, stepNext_bind_inr_inr]
      unfold prodContNext
      dsimp only [ProdAlg.bind]
      rw [bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
      by_cases ha : a₁ = a₂
      · subst ha
        rw [dif_pos rfl]
        simp only [Option.map_none, reduceCtorEq, ↓reduceIte, zero_add, Option.map_some,
          Option.some.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
        rw [tsum_eq_single sb₂]
        · simp [stepNext]
        · intro sb' hne; simp [hne.symm]
      · rw [dif_neg ha]
        have hne' : ∀ s : (f a₁).State, (some (Sum.inr ⟨a₂, sb₂⟩) : Option (B.bind f).ContState) ≠
            some (Sum.inr ⟨a₁, s⟩) := fun s heq => ha (congrArg Sigma.fst (Sum.inr.inj (Option.some.inj heq))).symm
        simp [hne']
  · intro _ s' hnot; rcases hsurj s' with ⟨x, hx⟩; exact absurd hx (hnot x)
  · rintro (_ | cs | ⟨a₁, sb₁⟩) a
    · rw [stepHalt_prodAlg_none, stepHalt_bind_inl]
      simp [stepHalt_prodAlg_none]
    · rw [stepHalt_prodAlg_some, stepHalt_bind_inl]
      unfold prodContHalt
      dsimp only [ProdAlg.bind]
      rw [PMF.bind_bind, PMF.bind_apply, ennreal_tsum_sum]
      have h2 : (∑' qn : QueryPair n × (Bool → B.ContState), B.contStep cs (Sum.inr qn) *
          ((PMF.pure (Sum.inr (qn.1, fun r => (Sum.inl (qn.2 r) : (B.bind f).ContState))) :
            PMF (β ⊕ (QueryPair n × (Bool → (B.bind f).ContState)))).bind haltProj) (some a)) = 0 := by simp [haltProj]
      rw [h2, add_zero]
      refine tsum_congr fun x => ?_
      rw [stepHalt_prodAlg_some, ← prodContHalt_eq_apply B cs x]; congr 1
      rw [PMF.bind_bind, PMF.bind_apply]
      refine tsum_congr fun sb => by rw [bind_map_haltProj]; rfl
    · rw [stepHalt_prodAlg_some, stepHalt_bind_inr]
      unfold prodContHalt
      dsimp only [ProdAlg.bind]
      rw [bind_map_haltProj]; rfl

-- 25-line proof of haltProb_prodAlg_withBudgetSucc via haltProb_of_stateInj
lemma haltProb_prodAlg_withBudgetSucc {n : ℕ} {α : Type} (B : ℕ) (A : ProdAlg n α)
    (P : AdmissibleMatrix n) (t : ℕ) (x : Option α) :
    haltProb (A.withBudgetSucc B).toSeqAlg P t x =
      haltProb (A.toSeqAlg.withBudget (B + 1)) P t x := by
  let φ : (A.withBudgetSucc B).toSeqAlg.State → (A.toSeqAlg.withBudget (B + 1)).State
    | none => (B + 1, none)
    | some (rem, cs) => (rem, some cs)
  have hφ : Function.Injective φ := by
    rintro (_ | ⟨r₁, c₁⟩) (_ | ⟨r₂, c₂⟩) h <;> dsimp only [φ] at h <;> cases h <;> rfl
  apply haltProb_of_stateInj (A.withBudgetSucc B).toSeqAlg (A.toSeqAlg.withBudget (B + 1)) P φ hφ
  · rintro (_ | ⟨r, c⟩)
    · dsimp only [φ, ProdAlg.toSeqAlg, SeqAlg.withBudget]; rw [PMF.pure_map]; simp
    · dsimp only [φ, ProdAlg.toSeqAlg, SeqAlg.withBudget]; rw [PMF.pure_map]; simp
  · rintro ⟨r, _ | c⟩ hnot
    · have hr : r ≠ B + 1 := fun heq => hnot none (by simp [φ, heq])
      dsimp only [ProdAlg.toSeqAlg, SeqAlg.withBudget]; rw [PMF.pure_map]; simp [hr]
    · exact absurd rfl (hnot (some (r, c)))
  · rintro (_ | ⟨r₁, c₁⟩) (_ | ⟨r₂, c₂⟩)
    · rw [stepNext_prodAlg_none]
      dsimp only [φ, stepNext, SeqAlg.withBudget, ProdAlg.toSeqAlg]
      rw [PMF.bind_map, PMF.bind_map, PMF.bind_apply]; simp [nextProj, PMF.map_apply]
    · rw [stepNext_prodAlg_none]
      dsimp only [φ, prodFirstNext, stepNext, ProdAlg.withBudgetSucc, SeqAlg.withBudget, ProdAlg.toSeqAlg]
      rw [PMF.bind_map, PMF.bind_map, PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun qn => by simp [nextProj, PMF.map_apply]
    · rw [stepNext_prodAlg_some]
      dsimp only [φ, stepNext, SeqAlg.withBudget, ProdAlg.toSeqAlg]
      rw [PMF.bind_map, PMF.bind_map, PMF.bind_apply, ennreal_tsum_sum]
      cases r₁ <;> simp [mapCont, nextProj, PMF.map_apply]
    · rw [stepNext_prodAlg_some]
      dsimp only [φ, prodContNext, stepNext, ProdAlg.withBudgetSucc, SeqAlg.withBudget, ProdAlg.toSeqAlg]
      rw [PMF.bind_map, PMF.bind_map, PMF.bind_map, PMF.bind_apply, PMF.bind_apply,
        ennreal_tsum_sum, ennreal_tsum_sum]
      cases r₁ <;> simp [mapCont, nextProj, PMF.map_apply]
  · rintro (_ | ⟨r₁, c₁⟩) ⟨r₂, _ | c₂⟩ hnot
    · dsimp only [φ, stepNext, SeqAlg.withBudget, ProdAlg.toSeqAlg]
      rw [PMF.bind_map, PMF.bind_map, PMF.bind_apply]; simp [nextProj, PMF.map_apply]
    · exact absurd rfl (hnot (some (r₂, c₂)))
    · dsimp only [φ, stepNext, SeqAlg.withBudget, ProdAlg.toSeqAlg]
      rw [PMF.bind_map, PMF.bind_map, PMF.bind_apply, ennreal_tsum_sum]
      cases r₁ <;> simp [mapCont, nextProj, PMF.map_apply]
    · exact absurd rfl (hnot (some (r₂, c₂)))
  · rintro (_ | ⟨r, c⟩) y
    · rw [stepHalt_prodAlg_none]
      dsimp only [φ, stepHalt, SeqAlg.withBudget, ProdAlg.toSeqAlg]
      rw [PMF.bind_map, PMF.bind_map, PMF.bind_apply]; simp [haltProj]
    · rw [stepHalt_prodAlg_some]
      dsimp only [φ, prodContHalt, stepHalt, ProdAlg.withBudgetSucc, SeqAlg.withBudget, ProdAlg.toSeqAlg]
      rw [PMF.bind_map, PMF.bind_map, PMF.bind_map]
      congr 1; congr 1; funext z; rcases z with a | ⟨q, next⟩ <;> cases r <;> rfl

-- Exactness of SeqAlg.whileLoop and ProdAlg.whileLoopActive

def loopRun {n : ℕ} {σ α : Type} (done : σ → Option α) (body : (s : σ) → ProdAlg n σ)
    (P : AdmissibleMatrix n) : ℕ → ℕ → σ → σ → ℝ≥0∞
  | 0, t, s₀, s => if t = 0 ∧ s = s₀ then 1 else 0
  | k + 1, t, s₀, s' =>
      ∑ t₁ ∈ Finset.range t, ∑' s : σ,
        if done s = none then
          loopRun done body P k t₁ s₀ s * haltProb (body s).toSeqAlg P (t - t₁) s'
        else 0

lemma loopRun_eq_zero_of_lt {n : ℕ} {σ α : Type} (done : σ → Option α)
    (body : (s : σ) → ProdAlg n σ) (P : AdmissibleMatrix n) (k t : ℕ) (s₀ s : σ)
    (h : t < k) : loopRun done body P k t s₀ s = 0 := by
  induction k generalizing t s with
  | zero => omega
  | succ k ih =>
    unfold loopRun
    refine Finset.sum_eq_zero fun t₁ ht₁ => ENNReal.tsum_eq_zero.mpr fun s' => ?_
    split_ifs
    · rw [ih t₁ s' (by have := Finset.mem_range.mp ht₁; omega), zero_mul]
    · rfl

def loopArrive {n : ℕ} {σ α : Type} (done : σ → Option α) (body : (s : σ) → ProdAlg n σ)
    (P : AdmissibleMatrix n) (t : ℕ) (s₀ s : σ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (t + 1), loopRun done body P k t s₀ s

lemma loopArrive_zero {n : ℕ} {σ α : Type} (done : σ → Option α)
    (body : (s : σ) → ProdAlg n σ) (P : AdmissibleMatrix n) (s₀ s : σ) :
    loopArrive done body P 0 s₀ s = if s = s₀ then 1 else 0 := by
  simp [loopArrive, loopRun]

lemma loopArrive_succ {n : ℕ} {σ α : Type} (done : σ → Option α)
    (body : (s : σ) → ProdAlg n σ) (P : AdmissibleMatrix n) (t : ℕ) (s₀ s' : σ) :
    loopArrive done body P (t + 1) s₀ s' =
      ∑ t₁ ∈ Finset.range (t + 1), ∑' s : σ,
        if done s = none then
          loopArrive done body P t₁ s₀ s * haltProb (body s).toSeqAlg P (t + 1 - t₁) s'
        else 0 := by
  unfold loopArrive
  rw [Finset.sum_range_succ']
  have h0 : loopRun done body P 0 (t + 1) s₀ s' = 0 := by simp [loopRun]
  rw [h0, add_zero]
  simp only [loopRun]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
  rw [← ennreal_tsum_finsetSum]
  refine tsum_congr fun s => ?_
  by_cases hd : done s = none
  · simp only [hd, if_true, ← Finset.sum_mul]
    congr 1
    refine (Finset.sum_subset
      (Finset.range_mono (show t₁ + 1 ≤ t + 1 by have := Finset.mem_range.mp ht₁; omega)) ?_).symm
    intro k hk hnot
    rw [Finset.mem_range] at hk hnot
    exact loopRun_eq_zero_of_lt done body P k t₁ s₀ s (by omega)
  · simp [hd]

lemma runSteps_whileLoop_invariant {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    (P : AdmissibleMatrix n) (t : ℕ) :
    (∀ s : σ, runSteps (SeqAlg.whileLoop done body s₀) P t (Sum.inl (Sum.inl s)) =
        if t = 0 ∧ s = s₀ then 1 else 0) ∧
    (∀ (s : σ) (cs : (body s).ContState),
      runSteps (SeqAlg.whileLoop done body s₀) P t (Sum.inl (Sum.inr ⟨s, cs⟩)) =
        if done s = none then
          ∑ t₁ ∈ Finset.range t,
            loopArrive done body P t₁ s₀ s *
              runSteps (body s).toSeqAlg P (t - t₁) (Sum.inl (some cs))
        else 0) := by
  set W := SeqAlg.whileLoop done body s₀
  have hnext_ll : ∀ s s' : σ, stepNext W P (Sum.inl s) (Sum.inl s') = 0 := by
    intro s s'; unfold stepNext
    change ((match done s with
      | some a => PMF.pure (Sum.inl a)
      | none => (body s).first.map _).bind (nextProj P)) (some (Sum.inl s')) = 0
    cases done s with
    | some a => simp [nextProj]
    | none => rw [PMF.bind_map, PMF.bind_apply]; simp [nextProj, PMF.map_apply]
  have hnext_rl : ∀ (p : Sigma (fun s : σ => (body s).ContState)) (s' : σ),
      stepNext W P (Sum.inr p) (Sum.inl s') = 0 := by
    intro ⟨s, cs⟩ s'; unfold stepNext
    change ((((body s).contStep cs).bind _).bind (nextProj P)) (some (Sum.inl s')) = 0
    rw [PMF.bind_bind, PMF.bind_apply, ennreal_tsum_sum]
    dsimp only
    rw [ENNReal.tsum_eq_zero.mpr (fun s'' => by
      cases done s'' with
      | some a => simp [nextProj]
      | none => rw [PMF.bind_map, PMF.bind_apply]; simp [nextProj, PMF.map_apply]),
      ENNReal.tsum_eq_zero.mpr (fun qn => by simp [PMF.pure_bind, nextProj, PMF.map_apply]),
      add_zero]
  have hnext_lr : ∀ (s s' : σ) (cs' : (body s').ContState),
      stepNext W P (Sum.inl s) (Sum.inr ⟨s', cs'⟩) =
        if s = s' ∧ done s' = none then prodFirstNext (body s') P cs' else 0 := by
    intro s s' cs'; unfold stepNext
    dsimp only [W, SeqAlg.whileLoop]
    by_cases hs : s = s'
    · subst hs
      cases hd : done s with
      | some a => simp [nextProj]
      | none =>
        rw [if_pos ⟨rfl, rfl⟩, PMF.bind_map, PMF.bind_apply]
        unfold prodFirstNext; rw [PMF.bind_apply]
        refine tsum_congr fun qn => by simp [nextProj, PMF.map_apply]
    · rw [if_neg (by tauto)]
      cases done s with
      | some a => simp [nextProj]
      | none =>
        rw [PMF.bind_map, PMF.bind_apply]
        refine ENNReal.tsum_eq_zero.mpr fun qn => ?_
        have hne' : ∀ r, (some (Sum.inr ⟨s', cs'⟩) : Option W.State) ≠ some (Sum.inr ⟨s, qn.2 r⟩) := by
          intro r heq; exact hs (congrArg Sigma.fst (Sum.inr.inj (Option.some.inj heq))).symm
        simp [nextProj, PMF.map_apply, hne']
  have hnext_rr : ∀ (s s' : σ) (cs : (body s).ContState) (cs' : (body s').ContState),
      stepNext W P (Sum.inr ⟨s, cs⟩) (Sum.inr ⟨s', cs'⟩) =
        (if done s' = none then prodContHalt (body s) cs s' * prodFirstNext (body s') P cs' else 0) +
        (if h : s = s' then prodContNext (body s) P cs (by cases h; exact cs') else 0) := by
    intro s s' cs cs'; unfold stepNext
    dsimp only [W, SeqAlg.whileLoop]
    rw [PMF.bind_bind, PMF.bind_apply, ennreal_tsum_sum]
    dsimp only
    congr 1
    · rw [tsum_eq_single s']
      · rw [← prodContHalt_eq_apply (body s) cs s']
        cases hd : done s' with
        | some a => simp [nextProj]
        | none =>
          rw [if_pos rfl, PMF.bind_map, PMF.bind_apply]
          unfold prodFirstNext; rw [PMF.bind_apply]
          congr 1; refine tsum_congr fun qn => by simp [nextProj, PMF.map_apply]
      · intro s'' hne
        cases done s'' with
        | some a => simp [nextProj]
        | none =>
          rw [PMF.bind_map, PMF.bind_apply]
          dsimp only [Function.comp_def]
          rw [ENNReal.tsum_eq_zero.mpr fun qn => ?_, mul_zero]
          have hne' : ∀ b, (some (Sum.inr ⟨s', cs'⟩) : Option W.State) ≠ some (Sum.inr ⟨s'', qn.2 b⟩) := by
            intro b heq; exact hne.symm (congrArg Sigma.fst (Sum.inr.inj (Option.some.inj heq)))
          simp [nextProj, PMF.map_apply, hne']
    · by_cases hs : s = s'
      · subst hs
        rw [dif_pos rfl]
        unfold prodContNext
        rw [PMF.bind_apply, ennreal_tsum_sum]
        have h1 : (∑' x : σ, (body s).contStep cs (Sum.inl x) *
            (nextProj P (Sum.inl x : σ ⊕ (QueryPair n × (Bool → (body s).ContState)))) (some cs')) = 0 := by
          simp [nextProj]
        rw [h1, zero_add]
        refine tsum_congr fun qn => by simp [PMF.pure_bind, nextProj, PMF.map_apply]
      · rw [dif_neg hs]
        refine ENNReal.tsum_eq_zero.mpr fun qn => ?_
        have hne' : ∀ b, (some (Sum.inr ⟨s', cs'⟩) : Option W.State) ≠ some (Sum.inr ⟨s, qn.2 b⟩) := by
          intro b heq; exact hs (congrArg Sigma.fst (Sum.inr.inj (Option.some.inj heq))).symm
        simp [PMF.pure_bind, nextProj, PMF.map_apply, hne']
  induction t with
  | zero =>
    constructor
    · intro s; rw [runSteps_zero_inl]; dsimp only [W, SeqAlg.whileLoop]; by_cases h : s = s₀ <;> simp [h, Ne.symm]
    · intro s cs; rw [runSteps_zero_inl]; dsimp only [W, SeqAlg.whileLoop]; simp
  | succ t ih =>
    obtain ⟨ihL, ihR⟩ := ih
    constructor
    · intro s'
      rw [if_neg (by omega), runSteps_succ_inl_stepNext]
      change (∑' x : σ ⊕ Sigma (fun s : σ => (body s).ContState),
        runSteps W P t (Sum.inl x) * stepNext W P x (Sum.inl s')) = 0
      rw [ennreal_tsum_sum,
        ENNReal.tsum_eq_zero.mpr (fun s => by rw [hnext_ll, mul_zero]),
        ENNReal.tsum_eq_zero.mpr (fun p => by rw [hnext_rl, mul_zero]), add_zero]
    · intro s' cs'
      rw [runSteps_succ_inl_stepNext]
      change (∑' x : σ ⊕ Sigma (fun s : σ => (body s).ContState),
        runSteps W P t (Sum.inl x) * stepNext W P x (Sum.inr ⟨s', cs'⟩)) = _
      rw [ennreal_tsum_sum]
      have hLpart : (∑' s : σ, runSteps W P t (Sum.inl (Sum.inl s)) * stepNext W P (Sum.inl s) (Sum.inr ⟨s', cs'⟩)) =
          if t = 0 ∧ s' = s₀ ∧ done s' = none then prodFirstNext (body s') P cs' else 0 := by
        rw [tsum_eq_single s']
        · rw [ihL s', hnext_lr]
          by_cases h : t = 0 ∧ s' = s₀ ∧ done s' = none
          · rcases h with ⟨rfl, rfl, hd⟩; simp [hd]
          · split_ifs <;> simp_all
        · intro s hne; rw [hnext_lr, if_neg (by tauto), mul_zero]
      have hRpart : (∑' p : Sigma (fun s : σ => (body s).ContState),
          runSteps W P t (Sum.inl (Sum.inr p)) * stepNext W P (Sum.inr p) (Sum.inr ⟨s', cs'⟩)) =
          if done s' = none then
            (if t = 0 then 0 else loopArrive done body P t s₀ s' * prodFirstNext (body s') P cs') +
            ∑ t₁ ∈ Finset.range t, loopArrive done body P t₁ s₀ s' *
              runSteps (body s').toSeqAlg P (t + 1 - t₁) (Sum.inl (some cs'))
          else 0 := by
        rw [ENNReal.tsum_sigma']
        have hsum_s : ∀ s : σ,
            (∑' cs : (body s).ContState,
              runSteps W P t (Sum.inl (Sum.inr ⟨s, cs⟩)) * stepNext W P (Sum.inr ⟨s, cs⟩) (Sum.inr ⟨s', cs'⟩)) =
            (if done s' = none then
              if done s = none then
                (∑ t₁ ∈ Finset.range t, loopArrive done body P t₁ s₀ s * haltProb (body s).toSeqAlg P (t - t₁) s') *
                  prodFirstNext (body s') P cs'
              else 0
            else 0) +
            (if s = s' then
              if done s' = none then
                ∑ t₁ ∈ Finset.range t, loopArrive done body P t₁ s₀ s' *
                  runSteps (body s').toSeqAlg P (t + 1 - t₁) (Sum.inl (some cs'))
              else 0
            else 0) := by
          intro s
          rw [tsum_congr (fun cs => by rw [hnext_rr s s' cs cs', mul_add]), ENNReal.tsum_add]
          congr 1
          · split_ifs with hd' hd
            · have h1 : ∀ cs : (body s).ContState,
                  runSteps W P t (Sum.inl (Sum.inr ⟨s, cs⟩)) *
                    (prodContHalt (body s) cs s' * prodFirstNext (body s') P cs') =
                  (∑ t₁ ∈ Finset.range t, loopArrive done body P t₁ s₀ s *
                    (runSteps (body s).toSeqAlg P (t - t₁) (Sum.inl (some cs)) * prodContHalt (body s) cs s')) *
                    prodFirstNext (body s') P cs' := by
                intro cs; rw [ihR s cs, if_pos hd, ← mul_assoc, Finset.sum_mul]
                congr 1; refine Finset.sum_congr rfl fun t₁ _ => mul_assoc _ _ _
              rw [tsum_congr h1, ENNReal.tsum_mul_right, ennreal_tsum_finsetSum]
              congr 1
              refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
              rw [ENNReal.tsum_mul_left]
              congr 1
              have hpos : ∃ m, t - t₁ = m + 1 := ⟨t - t₁ - 1, by have := Finset.mem_range.mp ht₁; omega⟩
              rcases hpos with ⟨m, hm⟩
              rw [hm, haltProb_prodAlg_succ]
            · refine ENNReal.tsum_eq_zero.mpr fun cs => by rw [ihR s cs, if_neg hd, zero_mul]
            · simp
          · by_cases hs : s = s'
            · subst hs
              rw [if_pos rfl]
              by_cases hd' : done s = none
              · rw [if_pos hd']
                have h1 : ∀ cs : (body s).ContState,
                    runSteps W P t (Sum.inl (Sum.inr ⟨s, cs⟩)) *
                      (if h : s = s then prodContNext (body s) P cs (by cases h; exact cs') else 0) =
                    ∑ t₁ ∈ Finset.range t, loopArrive done body P t₁ s₀ s *
                      (runSteps (body s).toSeqAlg P (t - t₁) (Sum.inl (some cs)) * prodContNext (body s) P cs cs') := by
                  intro cs; rw [dif_pos rfl, ihR s cs, if_pos hd', Finset.sum_mul]
                  refine Finset.sum_congr rfl fun t₁ _ => mul_assoc _ _ _
                rw [tsum_congr h1, ennreal_tsum_finsetSum]
                refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
                rw [ENNReal.tsum_mul_left]
                congr 1
                have hpos : ∃ m, t - t₁ = m + 1 := ⟨t - t₁ - 1, by have := Finset.mem_range.mp ht₁; omega⟩
                rcases hpos with ⟨m, hm⟩
                have hsub : t + 1 - t₁ = m + 2 := by have := Finset.mem_range.mp ht₁; omega
                rw [hsub, hm, runSteps_prodAlg_succ_succ_some]
              · rw [if_neg hd']
                refine ENNReal.tsum_eq_zero.mpr fun cs => by rw [ihR s cs, if_neg hd', zero_mul]
            · rw [if_neg hs]
              refine ENNReal.tsum_eq_zero.mpr fun cs => by rw [dif_neg hs, mul_zero]
        rw [tsum_congr hsum_s, ENNReal.tsum_add]
        have hpart2 : (∑' s : σ, if s = s' then
              if done s' = none then ∑ t₁ ∈ Finset.range t, loopArrive done body P t₁ s₀ s' *
                runSteps (body s').toSeqAlg P (t + 1 - t₁) (Sum.inl (some cs')) else 0 else 0) =
            if done s' = none then ∑ t₁ ∈ Finset.range t, loopArrive done body P t₁ s₀ s' *
              runSteps (body s').toSeqAlg P (t + 1 - t₁) (Sum.inl (some cs')) else 0 := by
          rw [tsum_eq_single s']
          · rw [if_pos rfl]
          · intro s hne; rw [if_neg hne]
        rw [hpart2]
        by_cases hd' : done s' = none
        · rw [if_pos hd', if_pos hd']
          congr 1
          simp only [hd', if_true]
          cases t with
          | zero => simp
          | succ t =>
            rw [if_neg (Nat.succ_ne_zero t), loopArrive_succ, ← ennreal_tsum_finsetSum,
              ← ENNReal.tsum_mul_right]
            refine tsum_congr fun s => ?_
            by_cases hd : done s = none
            · simp [hd]
            · simp [hd]
        · rw [if_neg hd', if_neg hd', ENNReal.tsum_eq_zero.mpr (fun _ => if_neg hd'), add_zero]
      rw [hLpart, hRpart]
      by_cases hd' : done s' = none
      · rw [if_pos hd', if_pos hd', Finset.sum_range_succ, add_comm]
        have hsub1 : t + 1 - t = 1 := by omega
        rw [hsub1, runSteps_prodAlg_one_some]
        cases t with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, if_true, zero_add, add_zero, loopArrive_zero]
          by_cases hs : s' = s₀
          · subst hs; simp [hd']
          · simp [hs]
        | succ t =>
          simp only [Nat.succ_ne_zero, false_and, ↓reduceIte]
          rw [add_zero, add_comm]
      · rw [if_neg hd', if_neg (by tauto), if_neg hd', add_zero]

lemma haltProb_whileLoop {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    (P : AdmissibleMatrix n) (t : ℕ) (a : α) :
    haltProb (SeqAlg.whileLoop done body s₀) P t a =
      ∑' s : σ, if done s = some a then loopArrive done body P t s₀ s else 0 := by
  set W := SeqAlg.whileLoop done body s₀
  obtain ⟨hL, hR⟩ := runSteps_whileLoop_invariant done body s₀ P t
  rw [haltProb_eq_stepHalt]
  change (∑' x : σ ⊕ Sigma (fun s : σ => (body s).ContState),
    runSteps W P t (Sum.inl x) * stepHalt W x a) = _
  rw [ennreal_tsum_sum]
  cases t with
  | zero =>
    have hR0 : (∑' p : Sigma (fun s : σ => (body s).ContState),
        runSteps W P 0 (Sum.inl (Sum.inr p)) * stepHalt W (Sum.inr p) a) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun ⟨s, cs⟩ => by rw [hR s cs]; simp
    rw [hR0, add_zero, tsum_eq_single s₀]
    · rw [hL s₀, if_pos ⟨rfl, rfl⟩, one_mul, tsum_eq_single s₀]
      · rw [loopArrive_zero, if_pos rfl]
        unfold stepHalt
        change ((match done s₀ with
          | some a' => PMF.pure (Sum.inl a')
          | none => (body s₀).first.map _).bind haltProj) (some a) = _
        cases hd : done s₀ with
        | none => rw [PMF.bind_map, PMF.bind_apply]; simp [haltProj]
        | some a' => by_cases heq : a' = a <;> simp [haltProj, heq, Ne.symm]
      · intro s hne; rw [loopArrive_zero, if_neg hne]; simp
    · intro s hne; rw [hL s, if_neg (by tauto), zero_mul]
  | succ t =>
    have hL0 : (∑' s : σ, runSteps W P (t + 1) (Sum.inl (Sum.inl s)) * stepHalt W (Sum.inl s) a) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun s => by rw [hL s, if_neg (by omega), zero_mul]
    rw [hL0, zero_add, ENNReal.tsum_sigma']
    have hstep : ∀ (s : σ) (cs : (body s).ContState),
        stepHalt W (Sum.inr ⟨s, cs⟩) a =
          ∑' s' : σ, if done s' = some a then prodContHalt (body s) cs s' else 0 := by
      intro s cs; unfold stepHalt
      change ((((body s).contStep cs).bind _).bind haltProj) (some a) = _
      rw [PMF.bind_bind, PMF.bind_apply, ennreal_tsum_sum]
      have h2 : (∑' qn : QueryPair n × (Bool → (body s).ContState), (body s).contStep cs (Sum.inr qn) *
          ((PMF.pure (Sum.inr (qn.1, fun b => (Sum.inr ⟨s, qn.2 b⟩ : W.State))) :
            PMF (α ⊕ (QueryPair n × (Bool → W.State)))).bind haltProj) (some a)) = 0 := by
        simp [haltProj]
      rw [h2, add_zero]
      refine tsum_congr fun s' => ?_
      dsimp only
      rw [← prodContHalt_eq_apply (body s) cs s']
      cases hd : done s' with
      | none => rw [PMF.bind_map, PMF.bind_apply]; simp [haltProj]
      | some a' =>
        by_cases heq : a' = a
        · subst heq; simp [haltProj]
        · rw [if_neg (fun h => heq (Option.some.inj h))]
          simp [haltProj, Ne.symm heq]
    have hsum_s : ∀ s : σ,
        (∑' cs : (body s).ContState,
          runSteps W P (t + 1) (Sum.inl (Sum.inr ⟨s, cs⟩)) * stepHalt W (Sum.inr ⟨s, cs⟩) a) =
        ∑' s' : σ, if done s' = some a then
          if done s = none then
            ∑ t₁ ∈ Finset.range (t + 1),
              loopArrive done body P t₁ s₀ s * haltProb (body s).toSeqAlg P (t + 1 - t₁) s'
          else 0
        else 0 := by
      intro s
      have h1 : ∀ cs : (body s).ContState,
          runSteps W P (t + 1) (Sum.inl (Sum.inr ⟨s, cs⟩)) * stepHalt W (Sum.inr ⟨s, cs⟩) a =
          ∑' s' : σ, if done s' = some a then
            if done s = none then
              ∑ t₁ ∈ Finset.range (t + 1),
                loopArrive done body P t₁ s₀ s *
                  (runSteps (body s).toSeqAlg P (t + 1 - t₁) (Sum.inl (some cs)) * prodContHalt (body s) cs s')
            else 0
          else 0 := by
        intro cs
        rw [hstep s cs, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun s' => ?_
        split_ifs with hd' hd
        · rw [hR s cs, if_pos hd, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t₁ _ => mul_assoc _ _ _
        · rw [hR s cs, if_neg hd, zero_mul]
        · rw [mul_zero]
      rw [tsum_congr h1, ENNReal.tsum_comm]
      refine tsum_congr fun s' => ?_
      split_ifs with hd' hd
      · rw [ennreal_tsum_finsetSum]
        refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        have hpos : ∃ m, t + 1 - t₁ = m + 1 := ⟨t - t₁, by have := Finset.mem_range.mp ht₁; omega⟩
        rcases hpos with ⟨m, hm⟩
        rw [hm, haltProb_prodAlg_succ]
      · simp
      · simp
    rw [tsum_congr hsum_s, ENNReal.tsum_comm]
    refine tsum_congr fun s' => ?_
    split_ifs with hd'
    · rw [loopArrive_succ, ← ennreal_tsum_finsetSum]
      refine tsum_congr fun s => ?_
      by_cases hd : done s = none <;> simp [hd]
    · simp

-- 25-line proof of haltProb_prodAlg_whileLoopActive via haltProb_of_stateInj
lemma haltProb_prodAlg_whileLoopActive {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    (hactive : done s₀ = none) (P : AdmissibleMatrix n) (t : ℕ) (a : α) :
    haltProb (ProdAlg.whileLoopActive done body s₀).toSeqAlg P t a =
      haltProb (SeqAlg.whileLoop done body s₀) P t a := by
  set B := ProdAlg.whileLoopActive done body s₀
  set W := SeqAlg.whileLoop done body s₀
  let φ : B.toSeqAlg.State → W.State
    | none => Sum.inl s₀
    | some p => Sum.inr p
  have hφ : Function.Injective φ := by
    rintro (_ | p₁) (_ | p₂) h <;> dsimp only [φ] at h <;> cases h <;> rfl
  have hstep_map : ∀ p : B.ContState,
      W.step (Sum.inr p) = (B.contStep p).map (mapCont Sum.inr) := by
    rintro ⟨s, cs⟩
    change ((body s).contStep cs).bind _ = (((body s).contStep cs).bind _).map (mapCont Sum.inr)
    rw [PMF.map_bind]
    congr 1; funext x
    rcases x with s'' | ⟨q, next⟩
    · dsimp only
      cases done s'' with
      | some a' => rw [PMF.pure_map]; rfl
      | none => rw [PMF.map_comp]; rfl
    · dsimp only; rw [PMF.pure_map]; rfl
  apply haltProb_of_stateInj B.toSeqAlg W P φ hφ
  · rintro (_ | p) <;> simp [φ, B, W, ProdAlg.toSeqAlg, SeqAlg.whileLoop]
  · rintro (s | p) hnot
    · have hs : s ≠ s₀ := fun heq => hnot none (by simp [φ, heq])
      simp [W, SeqAlg.whileLoop, hs]
    · exact absurd rfl (hnot (some p))
  · rintro (_ | p₁) (_ | p₂)
    · rw [stepNext_prodAlg_none]
      unfold stepNext
      change 0 = ((match done s₀ with
        | some a => PMF.pure (Sum.inl a)
        | none => (body s₀).first.map _).bind (nextProj P)) (some (Sum.inl s₀))
      rw [hactive, PMF.bind_map, PMF.bind_apply]; simp [nextProj, PMF.map_apply]
    · rw [stepNext_prodAlg_none]
      unfold prodFirstNext stepNext
      change (((body s₀).first.map _).bind _) p₂ =
        ((match done s₀ with
          | some a => PMF.pure (Sum.inl a)
          | none => (body s₀).first.map _).bind (nextProj P)) (some (Sum.inr p₂))
      rw [hactive, PMF.bind_map, PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun qn => by simp [nextProj, PMF.map_apply]
    · rw [stepNext_prodAlg_some]
      unfold stepNext
      change 0 = ((W.step (Sum.inr p₁)).bind (nextProj P)) (some (Sum.inl s₀))
      rw [hstep_map p₁, bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]; simp
    · rw [stepNext_prodAlg_some]
      unfold prodContNext stepNext
      change ((B.contStep p₁).bind (nextProj P)) (some p₂) =
        ((W.step (Sum.inr p₁)).bind (nextProj P)) (some (Sum.inr p₂))
      rw [hstep_map p₁, bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]
      simp only [Option.map_none, reduceCtorEq, ↓reduceIte, zero_add, Option.map_some,
        Option.some.injEq]
      rw [tsum_eq_single p₂]
      · simp
      · intro p' hne
        have hne' : (Sum.inr p₂ : W.State) ≠ Sum.inr p' := fun heq => hne (Sum.inr.inj heq).symm
        rw [if_neg hne']
  · rintro (_ | p₁) (s | p₂) hnot
    · unfold stepNext
      change ((match done s₀ with
        | some a => PMF.pure (Sum.inl a)
        | none => (body s₀).first.map _).bind (nextProj P)) (some (Sum.inl s)) = 0
      rw [hactive, PMF.bind_map, PMF.bind_apply]; simp [nextProj, PMF.map_apply]
    · exact absurd rfl (hnot (some p₂))
    · unfold stepNext
      change ((W.step (Sum.inr p₁)).bind (nextProj P)) (some (Sum.inl s)) = 0
      rw [hstep_map p₁, bind_map_nextProj, PMF.map_apply, ennreal_tsum_option]; simp
    · exact absurd rfl (hnot (some p₂))
  · rintro (_ | p) y
    · rw [stepHalt_prodAlg_none]
      unfold stepHalt
      change 0 = ((match done s₀ with
        | some a => PMF.pure (Sum.inl a)
        | none => (body s₀).first.map _).bind haltProj) (some y)
      rw [hactive, PMF.bind_map, PMF.bind_apply]; simp [haltProj]
    · rw [stepHalt_prodAlg_some]
      unfold prodContHalt stepHalt
      change ((B.contStep p).bind haltProj) (some y) = ((W.step (Sum.inr p)).bind haltProj) (some y)
      rw [hstep_map p, bind_map_haltProj]

end

end FrontierRL.ShortlistCost592

namespace FrontierRL.ShortlistCost592

open scoped Classical ENNReal NNReal
open MeasureTheory Finset

noncomputable section

-- Section 5A: ENNReal Summation Helpers

lemma ennreal_tsum_antidiag (f : ℕ → ℕ → ℝ≥0∞) :
    (∑' t : ℕ, ∑ t₁ ∈ Finset.range (t + 1), f t₁ (t - t₁)) =
      ∑' t₁ : ℕ, ∑' t₂ : ℕ, f t₁ t₂ := by
  have h1 : ∀ t : ℕ, (∑ t₁ ∈ Finset.range (t + 1), f t₁ (t - t₁)) =
      ∑' t₁ : ℕ, if t₁ ≤ t then f t₁ (t - t₁) else 0 := by
    intro t
    rw [tsum_eq_sum (s := Finset.range (t + 1))]
    · refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
      rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁))]
    · intro t₁ ht₁
      rw [if_neg]
      intro hle
      exact ht₁ (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun t₁ => ?_
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun ⟨t, _⟩ => t - t₁) ?_ ?_ ?_
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [Function.mem_support, ne_eq] at ha hb
    have hle_a : t₁ ≤ a := by by_contra h; exact ha (if_neg h)
    have hle_b : t₁ ≤ b := by by_contra h; exact hb (if_neg h)
    ext
    change a = b
    dsimp only at hab
    omega
  · intro t₂ ht₂
    simp only [Function.mem_support, ne_eq] at ht₂
    refine ⟨⟨t₁ + t₂, ?_⟩, by simp⟩
    simp only [Function.mem_support, ne_eq]
    rw [if_pos (Nat.le_add_right t₁ t₂), Nat.add_sub_cancel_left]
    exact ht₂
  · rintro ⟨t, ht⟩
    simp only [Function.mem_support, ne_eq] at ht
    have hle : t₁ ≤ t := by by_contra h; exact ht (if_neg h)
    rw [if_pos hle]

lemma tsum_tsum_haltProb_add_nontermProb {n : ℕ} {α : Type}
    (A : SeqAlg n α) (P : AdmissibleMatrix n) :
    (∑' t : ℕ, ∑' a : α, haltProb A P t a) + nontermProb A P = 1 := by
  have h := tsum_haltProb_add_nontermProb A P
  rw [ENNReal.tsum_prod'] at h
  exact h

lemma tsum_haltProb_le_one {n : ℕ} {α : Type}
    (A : SeqAlg n α) (P : AdmissibleMatrix n) :
    (∑' t : ℕ, ∑' a : α, haltProb A P t a) ≤ 1 := by
  have h := tsum_tsum_haltProb_add_nontermProb A P
  exact le_trans le_self_add (le_of_eq h)

lemma ennreal_le_of_mul_le_const {a b C : ℝ≥0∞} {u : ℕ → ℝ≥0∞}
    (hC : C ≠ ⊤) (hu : ∀ K : ℕ, (K : ℝ≥0∞) * u K ≤ C) (hle : ∀ K : ℕ, a ≤ b + u K) :
    a ≤ b := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  obtain ⟨K, hK⟩ := exists_nat_gt (C.toReal / (ε : ℝ))
  have hKpos : 0 < K := by
    have h0 : 0 ≤ C.toReal / (ε : ℝ) := div_nonneg ENNReal.toReal_nonneg hε_pos.le
    exact_mod_cast lt_of_le_of_lt h0 hK
  have hK_ne0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hKpos.ne'
  have hK_netop : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  have hC_le : C ≤ (K : ℝ≥0∞) * (ε : ℝ≥0∞) := by
    have hreal : C.toReal ≤ (K : ℝ) * (ε : ℝ) := by
      have := (div_lt_iff₀ hε_pos).mp hK
      linarith
    calc C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC).symm
      _ ≤ ENNReal.ofReal ((K : ℝ) * (ε : ℝ)) := ENNReal.ofReal_le_ofReal hreal
      _ = (K : ℝ≥0∞) * (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast,
            ENNReal.ofReal_coe_nnreal]
  have huK : u K ≤ (ε : ℝ≥0∞) := by
    have hmul : (K : ℝ≥0∞) * u K ≤ (K : ℝ≥0∞) * (ε : ℝ≥0∞) := (hu K).trans hC_le
    exact (ENNReal.mul_le_mul_left hK_ne0 hK_netop).mp hmul
  exact (hle K).trans (add_le_add_left huK b)

lemma ennreal_tsum_le_of_finset_range_le {f : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ K : ℕ, (∑ k ∈ Finset.range K, f k) ≤ B) :
    (∑' k : ℕ, f k) ≤ B := by
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le h

-- Section 5B: GoodSub Sub-Distribution Calculus

structure GoodSub {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) where
  val : ℕ × α → ℝ≥0∞
  dom : ∀ t a, val (t, a) ≤ haltProb A P t a

namespace GoodSub

def mass {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P) : ℝ≥0∞ :=
  ∑' p : ℕ × α, G.val p

def cost {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P) : ℝ≥0∞ :=
  ∑' p : ℕ × α, (p.1 : ℝ≥0∞) * G.val p

lemma mass_eq_tsum {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P) : G.mass = ∑' t : ℕ, ∑' a : α, G.val (t, a) :=
  ENNReal.tsum_prod'

lemma cost_eq_tsum {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P) : G.cost = ∑' t : ℕ, ∑' a : α, (t : ℝ≥0∞) * G.val (t, a) :=
  ENNReal.tsum_prod'

lemma mass_le_one {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P) : G.mass ≤ 1 := by
  rw [mass_eq_tsum]
  calc (∑' t, ∑' a, G.val (t, a))
      ≤ ∑' t, ∑' a, haltProb A P t a := ENNReal.tsum_le_tsum fun t => ENNReal.tsum_le_tsum (G.dom t)
    _ ≤ 1 := tsum_haltProb_le_one A P

lemma cost_le_expectedCost {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P) : G.cost ≤ expectedCost A P := by
  rw [cost_eq_tsum, expectedCost_eq_tsum, ENNReal.tsum_prod']
  refine le_trans ?_ le_self_add
  exact ENNReal.tsum_le_tsum fun t => ENNReal.tsum_le_tsum fun a =>
    mul_le_mul_left' (G.dom t a) (t : ℝ≥0∞)

def full {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) : GoodSub A P where
  val p := haltProb A P p.1 p.2
  dom _ _ := le_rfl

lemma full_mass_add_nonterm {n : ℕ} {α : Type} (A : SeqAlg n α) (P : AdmissibleMatrix n) :
    (full A P).mass + nontermProb A P = 1 := by
  rw [mass_eq_tsum]
  exact tsum_tsum_haltProb_add_nontermProb A P

lemma full_cost_eq_expectedCost_of_nonterm_zero {n : ℕ} {α : Type}
    (A : SeqAlg n α) (P : AdmissibleMatrix n) (h0 : nontermProb A P = 0) :
    expectedCost A P = (full A P).cost := by
  rw [expectedCost_eq_tsum, h0, mul_zero, add_zero]
  rfl

def ofHaltEq {n : ℕ} {α : Type} {A B : SeqAlg n α} {P : AdmissibleMatrix n}
    (h : ∀ t a, haltProb A P t a = haltProb B P t a) (G : GoodSub A P) : GoodSub B P where
  val := G.val
  dom t a := by rw [← h t a]; exact G.dom t a

@[simp] lemma ofHaltEq_val {n : ℕ} {α : Type} {A B : SeqAlg n α} {P : AdmissibleMatrix n}
    (h : ∀ t a, haltProb A P t a = haltProb B P t a) (G : GoodSub A P) (p : ℕ × α) :
    (G.ofHaltEq h).val p = G.val p := rfl

@[simp] lemma ofHaltEq_mass {n : ℕ} {α : Type} {A B : SeqAlg n α} {P : AdmissibleMatrix n}
    (h : ∀ t a, haltProb A P t a = haltProb B P t a) (G : GoodSub A P) :
    (G.ofHaltEq h).mass = G.mass := rfl

@[simp] lemma ofHaltEq_cost {n : ℕ} {α : Type} {A B : SeqAlg n α} {P : AdmissibleMatrix n}
    (h : ∀ t a, haltProb A P t a = haltProb B P t a) (G : GoodSub A P) :
    (G.ofHaltEq h).cost = G.cost := rfl

def filter {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P) (Q : ℕ × α → Prop) : GoodSub A P where
  val p := if Q p then G.val p else 0
  dom t a := by split_ifs <;> [exact G.dom t a; exact zero_le _]

lemma filter_cost_le {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P) (Q : ℕ × α → Prop) : (G.filter Q).cost ≤ G.cost := by
  refine ENNReal.tsum_le_tsum fun p => ?_
  dsimp only [filter]
  split_ifs
  · exact le_rfl
  · simp

lemma bad_add_nonterm_le {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P) {Q : α → Prop} {δ : ℝ≥0∞}
    (hmass : 1 ≤ G.mass + δ) (hsupp : ∀ t a, G.val (t, a) ≠ 0 → Q a) :
    (∑' t : ℕ, ∑' a : α, if ¬ Q a then haltProb A P t a else 0) + nontermProb A P ≤ δ := by
  set goodSum : ℝ≥0∞ := ∑' t : ℕ, ∑' a : α, if Q a then haltProb A P t a else 0
  set badSum : ℝ≥0∞ := ∑' t : ℕ, ∑' a : α, if ¬ Q a then haltProb A P t a else 0
  have hsplit : goodSum + badSum = ∑' t : ℕ, ∑' a : α, haltProb A P t a := by
    simp only [goodSum, badSum, ← ENNReal.tsum_add]
    refine tsum_congr fun t => tsum_congr fun a => ?_
    by_cases hq : Q a <;> simp [hq]
  have hG_le : G.mass ≤ goodSum := by
    rw [mass_eq_tsum]
    refine ENNReal.tsum_le_tsum fun t => ENNReal.tsum_le_tsum fun a => ?_
    by_cases hq : Q a
    · rw [if_pos hq]; exact G.dom t a
    · have h0 : G.val (t, a) = 0 := by
        by_contra hne; exact hq (hsupp t a hne)
      rw [h0, if_neg hq]
  have htot : goodSum + (badSum + nontermProb A P) = 1 := by
    rw [← add_assoc, hsplit]
    exact tsum_tsum_haltProb_add_nontermProb A P
  have hgood_fin : goodSum ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at htot
    exact ENNReal.top_ne_one htot
  have hineq : goodSum + (badSum + nontermProb A P) ≤ goodSum + δ := by
    rw [htot]
    exact hmass.trans (add_le_add_right hG_le δ)
  exact (ENNReal.add_le_add_iff_left hgood_fin).mp hineq

lemma successProb_ge {n : ℕ} {A : SeqAlg n (Finset (Fin n))} {P : AdmissibleMatrix n}
    (G : GoodSub A P) {aStar : Finset (Fin n)} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmass : 1 ≤ G.mass + ENNReal.ofReal δ)
    (hsupp : ∀ t a, G.val (t, a) ≠ 0 → a = aStar) :
    ENNReal.ofReal (1 - δ) ≤ successProb A P aStar := by
  have hG_le : G.mass ≤ successProb A P aStar := by
    rw [mass_eq_tsum, successProb_eq_tsum]
    refine ENNReal.tsum_le_tsum fun t => ?_
    rw [tsum_eq_single aStar]
    · exact G.dom t aStar
    · intro a hne
      by_contra hne0
      exact hne (hsupp t a hne0)
  have hsum : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ0, sub_add_cancel, ENNReal.ofReal_one]
  have hle : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ ≤
      successProb A P aStar + ENNReal.ofReal δ := by
    rw [hsum]
    exact hmass.trans (add_le_add_right hG_le _)
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle

lemma withBudget_none_le {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P) {B : ℕ} (hB : 0 < B) {δ T : ℝ≥0∞}
    (hmass : 1 ≤ G.mass + δ) (hcost : G.cost ≤ T) :
    haltProb (A.withBudget B) P B none ≤ δ + T / (B : ℝ≥0∞) := by
  rw [haltProb_withBudget_none, if_pos rfl, aliveProb_eq_tail_add_nonterm, ENNReal.tsum_prod']
  set headHalt : ℝ≥0∞ := ∑' t : ℕ, if t < B + 1 then ∑' a : α, haltProb A P t a else 0
  set tailHalt : ℝ≥0∞ := ∑' t : ℕ, if B + 1 ≤ t then ∑' a : α, haltProb A P t a else 0
  have htail_eq : (∑' t : ℕ, ∑' a : α, if B + 1 ≤ t then haltProb A P t a else 0) = tailHalt := by
    refine tsum_congr fun t => ?_
    by_cases h : B + 1 ≤ t <;> simp [h]
  rw [htail_eq]
  have hsplit : headHalt + tailHalt = ∑' t : ℕ, ∑' a : α, haltProb A P t a := by
    simp only [headHalt, tailHalt, ← ENNReal.tsum_add]
    refine tsum_congr fun t => ?_
    by_cases h : t < B + 1
    · have h2 : ¬ (B + 1 ≤ t) := by omega
      simp [h, h2]
    · have h2 : B + 1 ≤ t := by omega
      simp [h, h2]
  have htot : headHalt + (tailHalt + nontermProb A P) = 1 := by
    rw [← add_assoc, hsplit]
    exact tsum_tsum_haltProb_add_nontermProb A P
  have hhead_fin : headHalt ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at htot
    exact ENNReal.top_ne_one htot
  set headG : ℝ≥0∞ := ∑' t : ℕ, if t < B + 1 then ∑' a : α, G.val (t, a) else 0
  set tailG : ℝ≥0∞ := ∑' t : ℕ, if B + 1 ≤ t then ∑' a : α, G.val (t, a) else 0
  have hGsplit : G.mass = headG + tailG := by
    rw [mass_eq_tsum]
    simp only [headG, tailG, ← ENNReal.tsum_add]
    refine tsum_congr fun t => ?_
    by_cases h : t < B + 1
    · have h2 : ¬ (B + 1 ≤ t) := by omega
      simp [h, h2]
    · have h2 : B + 1 ≤ t := by omega
      simp [h, h2]
  have hhead_le : headG ≤ headHalt := by
    refine ENNReal.tsum_le_tsum fun t => ?_
    split_ifs
    · exact ENNReal.tsum_le_tsum (G.dom t)
    · exact le_rfl
  have htail_le : tailG ≤ T / (B : ℝ≥0∞) := by
    have hB0 : (B : ℝ≥0∞) ≠ 0 := by exact_mod_cast hB.ne'
    have hBtop : (B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top B
    rw [ENNReal.le_div_iff_mul_le (Or.inl hB0) (Or.inl hBtop), mul_comm]
    calc (B : ℝ≥0∞) * tailG
        = ∑' t : ℕ, (B : ℝ≥0∞) * (if B + 1 ≤ t then ∑' a : α, G.val (t, a) else 0) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ ∑' t : ℕ, ∑' a : α, (t : ℝ≥0∞) * G.val (t, a) := by
          refine ENNReal.tsum_le_tsum fun t => ?_
          split_ifs with hle
          · rw [← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum fun a => ?_
            have hBt : (B : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by exact_mod_cast (show B ≤ t by omega)
            exact mul_le_mul_right' hBt (G.val (t, a))
          · simp
      _ = G.cost := G.cost_eq_tsum.symm
      _ ≤ T := hcost
  have hineq : headHalt + (tailHalt + nontermProb A P) ≤ headHalt + (δ + T / (B : ℝ≥0∞)) := by
    rw [htot]
    calc (1 : ℝ≥0∞) ≤ G.mass + δ := hmass
      _ = headG + tailG + δ := by rw [hGsplit]
      _ = headG + (δ + tailG) := by ac_rfl
      _ ≤ headHalt + (δ + T / (B : ℝ≥0∞)) := add_le_add hhead_le (add_le_add_left htail_le δ)
  exact (ENNReal.add_le_add_iff_left hhead_fin).mp hineq

def pure {n : ℕ} {α : Type} (a : α) (P : AdmissibleMatrix n) : GoodSub (SeqAlg.pure a) P where
  val p := if p = (0, a) then 1 else 0
  dom t a' := by
    rw [haltProb_pure]
    by_cases ht : t = 0 <;> by_cases ha : a' = a <;> simp [ht, ha]

lemma pure_mass {n : ℕ} {α : Type} (a : α) (P : AdmissibleMatrix n) :
    (pure a P).mass = 1 := by
  unfold mass pure
  rw [tsum_eq_single (0, a)]
  · simp
  · intro p hne; simp [hne]

lemma pure_cost {n : ℕ} {α : Type} (a : α) (P : AdmissibleMatrix n) :
    (pure a P).cost = 0 := by
  unfold cost pure
  refine ENNReal.tsum_eq_zero.mpr fun p => ?_
  by_cases hp : p = (0, a)
  · subst hp; simp
  · simp [hp]

def sample {n : ℕ} {α : Type} (d : PMF α) (P : AdmissibleMatrix n) :
    GoodSub (SeqAlg.sample d) P where
  val p := if p.1 = 0 then d p.2 else 0
  dom t a := by rw [haltProb_sample]

lemma sample_mass {n : ℕ} {α : Type} (d : PMF α) (P : AdmissibleMatrix n) :
    (sample d P).mass = 1 := by
  rw [mass_eq_tsum, tsum_eq_single 0]
  · simp [sample, d.tsum_coe]
  · intro t ht; simp [sample, ht]

lemma sample_cost {n : ℕ} {α : Type} (d : PMF α) (P : AdmissibleMatrix n) :
    (sample d P).cost = 0 := by
  rw [cost_eq_tsum]
  refine ENNReal.tsum_eq_zero.mpr fun t => ?_
  cases t with
  | zero => simp [sample]
  | succ t => simp [sample]

def bind {n : ℕ} {α β : Type} {A : SeqAlg n α} {f : α → SeqAlg n β}
    {P : AdmissibleMatrix n}
    (G : GoodSub A P) (F : ∀ a : α, GoodSub (f a) P) : GoodSub (A.bind f) P where
  val p := ∑ t₁ ∈ Finset.range (p.1 + 1), ∑' a : α, G.val (t₁, a) * (F a).val (p.1 - t₁, p.2)
  dom t b := by
    rw [haltProb_bind]
    refine Finset.sum_le_sum fun t₁ _ => ENNReal.tsum_le_tsum fun a => ?_
    exact mul_le_mul' (G.dom t₁ a) ((F a).dom (t - t₁) b)

lemma bind_mass {n : ℕ} {α β : Type} {A : SeqAlg n α} {f : α → SeqAlg n β}
    {P : AdmissibleMatrix n}
    (G : GoodSub A P) (F : ∀ a : α, GoodSub (f a) P) :
    (G.bind F).mass = ∑' p : ℕ × α, G.val p * (F p.2).mass := by
  rw [mass_eq_tsum, ENNReal.tsum_prod']
  calc (∑' t : ℕ, ∑' b : β, ∑ t₁ ∈ Finset.range (t + 1), ∑' a : α,
          G.val (t₁, a) * (F a).val (t - t₁, b))
      = ∑' t : ℕ, ∑ t₁ ∈ Finset.range (t + 1), ∑' b : β, ∑' a : α,
          G.val (t₁, a) * (F a).val (t - t₁, b) := by
          refine tsum_congr fun t => ennreal_tsum_finsetSum _ _
    _ = ∑' t₁ : ℕ, ∑' t₂ : ℕ, ∑' b : β, ∑' a : α,
          G.val (t₁, a) * (F a).val (t₂, b) :=
          ennreal_tsum_antidiag (fun t₁ t₂ => ∑' b : β, ∑' a : α, G.val (t₁, a) * (F a).val (t₂, b))
    _ = ∑' t₁ : ℕ, ∑' a : α, G.val (t₁, a) * (F a).mass := by
          refine tsum_congr fun t₁ => ?_
          have hswap : (∑' t₂ : ℕ, ∑' b : β, ∑' a : α, G.val (t₁, a) * (F a).val (t₂, b)) =
              ∑' a : α, ∑' t₂ : ℕ, ∑' b : β, G.val (t₁, a) * (F a).val (t₂, b) := by
            conv_lhs => arg 1; ext t₂; rw [ENNReal.tsum_comm]
            rw [ENNReal.tsum_comm]
          rw [hswap]
          refine tsum_congr fun a => ?_
          rw [mass_eq_tsum, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun t₂ => ENNReal.tsum_mul_left

lemma bind_cost_eq {n : ℕ} {α β : Type} {A : SeqAlg n α} {f : α → SeqAlg n β}
    {P : AdmissibleMatrix n}
    (G : GoodSub A P) (F : ∀ a : α, GoodSub (f a) P) :
    (G.bind F).cost =
      (∑' p : ℕ × α, (p.1 : ℝ≥0∞) * G.val p * (F p.2).mass) +
        (∑' p : ℕ × α, G.val p * (F p.2).cost) := by
  rw [cost_eq_tsum, ENNReal.tsum_prod', ENNReal.tsum_prod']
  calc (∑' t : ℕ, ∑' b : β, (t : ℝ≥0∞) *
          ∑ t₁ ∈ Finset.range (t + 1), ∑' a : α, G.val (t₁, a) * (F a).val (t - t₁, b))
      = ∑' t : ℕ, ∑ t₁ ∈ Finset.range (t + 1), ∑' b : β, ∑' a : α,
          ((t₁ + (t - t₁) : ℕ) : ℝ≥0∞) * (G.val (t₁, a) * (F a).val (t - t₁, b)) := by
          refine tsum_congr fun t => ?_
          have h1 : ∀ b : β, (t : ℝ≥0∞) *
              (∑ t₁ ∈ Finset.range (t + 1), ∑' a : α, G.val (t₁, a) * (F a).val (t - t₁, b)) =
              ∑ t₁ ∈ Finset.range (t + 1), ∑' a : α,
                ((t₁ + (t - t₁) : ℕ) : ℝ≥0∞) * (G.val (t₁, a) * (F a).val (t - t₁, b)) := by
            intro b
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
            have hle : t₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
            rw [Nat.add_sub_of_le hle, ENNReal.tsum_mul_left]
          simp_rw [h1]
          exact ennreal_tsum_finsetSum _ _
    _ = ∑' t₁ : ℕ, ∑' t₂ : ℕ, ∑' b : β, ∑' a : α,
          ((t₁ + t₂ : ℕ) : ℝ≥0∞) * (G.val (t₁, a) * (F a).val (t₂, b)) :=
          ennreal_tsum_antidiag (fun t₁ t₂ => ∑' b : β, ∑' a : α,
            ((t₁ + t₂ : ℕ) : ℝ≥0∞) * (G.val (t₁, a) * (F a).val (t₂, b)))
    _ = ∑' t₁ : ℕ, ∑' a : α,
          ((t₁ : ℝ≥0∞) * G.val (t₁, a) * (F a).mass + G.val (t₁, a) * (F a).cost) := by
          refine tsum_congr fun t₁ => ?_
          have hswap : (∑' t₂ : ℕ, ∑' b : β, ∑' a : α,
              ((t₁ + t₂ : ℕ) : ℝ≥0∞) * (G.val (t₁, a) * (F a).val (t₂, b))) =
              ∑' a : α, ∑' t₂ : ℕ, ∑' b : β,
                ((t₁ + t₂ : ℕ) : ℝ≥0∞) * (G.val (t₁, a) * (F a).val (t₂, b)) := by
            conv_lhs => arg 1; ext t₂; rw [ENNReal.tsum_comm]
            rw [ENNReal.tsum_comm]
          rw [hswap]
          refine tsum_congr fun a => ?_
          have hsplit : ∀ t₂ : ℕ, ∀ b : β,
              ((t₁ + t₂ : ℕ) : ℝ≥0∞) * (G.val (t₁, a) * (F a).val (t₂, b)) =
              ((t₁ : ℝ≥0∞) * G.val (t₁, a)) * (F a).val (t₂, b) +
                G.val (t₁, a) * ((t₂ : ℝ≥0∞) * (F a).val (t₂, b)) := by
            intro t₂ b
            rw [Nat.cast_add, add_mul]
            ring
          simp_rw [hsplit, ENNReal.tsum_add, ENNReal.tsum_mul_left]
          rw [mass_eq_tsum, cost_eq_tsum]
          congr 2
          refine tsum_congr fun t₂ => ENNReal.tsum_mul_left.symm
    _ = _ := by simp_rw [ENNReal.tsum_add]

lemma bind_cost_le {n : ℕ} {α β : Type} {A : SeqAlg n α} {f : α → SeqAlg n β}
    {P : AdmissibleMatrix n}
    (G : GoodSub A P) (F : ∀ a : α, GoodSub (f a) P) :
    (G.bind F).cost ≤ G.cost + ∑' p : ℕ × α, G.val p * (F p.2).cost := by
  rw [bind_cost_eq]
  refine add_le_add_right ?_ _
  unfold cost
  refine ENNReal.tsum_le_tsum fun p => ?_
  calc (p.1 : ℝ≥0∞) * G.val p * (F p.2).mass
      ≤ (p.1 : ℝ≥0∞) * G.val p * 1 := mul_le_mul_left' (F p.2).mass_le_one _
    _ = (p.1 : ℝ≥0∞) * G.val p := mul_one _

lemma bind_cost_le_const {n : ℕ} {α β : Type} {A : SeqAlg n α} {f : α → SeqAlg n β}
    {P : AdmissibleMatrix n}
    (G : GoodSub A P) (F : ∀ a : α, GoodSub (f a) P) {E₂ : ℝ≥0∞}
    (hE₂ : ∀ t a, G.val (t, a) ≠ 0 → (F a).cost ≤ E₂) :
    (G.bind F).cost ≤ G.cost + E₂ := by
  refine (bind_cost_le G F).trans (add_le_add_left ?_ G.cost)
  calc (∑' p : ℕ × α, G.val p * (F p.2).cost)
      ≤ ∑' p : ℕ × α, G.val p * E₂ := by
        refine ENNReal.tsum_le_tsum fun ⟨t, a⟩ => ?_
        by_cases h0 : G.val (t, a) = 0
        · simp [h0]
        · exact mul_le_mul_left' (hE₂ t a h0) _
    _ = G.mass * E₂ := ENNReal.tsum_mul_right
    _ ≤ 1 * E₂ := mul_le_mul_right' G.mass_le_one E₂
    _ = E₂ := one_mul E₂

lemma bind_weighted_mass_ge {n : ℕ} {α β : Type} {A : SeqAlg n α} {f : α → SeqAlg n β}
    {P : AdmissibleMatrix n}
    (G : GoodSub A P) (F : ∀ a : α, GoodSub (f a) P) {δ₁ : ℝ≥0∞} {δ₂ : α → ℝ≥0∞}
    (h1 : 1 ≤ G.mass + δ₁)
    (h2 : ∀ t a, G.val (t, a) ≠ 0 → 1 ≤ (F a).mass + δ₂ a) :
    1 ≤ (G.bind F).mass + (δ₁ + ∑' p : ℕ × α, G.val p * δ₂ p.2) := by
  have hG : G.mass ≤ (G.bind F).mass + ∑' p : ℕ × α, G.val p * δ₂ p.2 := by
    rw [bind_mass, ← ENNReal.tsum_add]
    unfold mass
    refine ENNReal.tsum_le_tsum fun ⟨t, a⟩ => ?_
    by_cases h0 : G.val (t, a) = 0
    · simp [h0]
    · rw [← mul_add]
      calc G.val (t, a) = G.val (t, a) * 1 := (mul_one _).symm
        _ ≤ G.val (t, a) * ((F a).mass + δ₂ a) := mul_le_mul_left' (h2 t a h0) _
  calc (1 : ℝ≥0∞) ≤ G.mass + δ₁ := h1
    _ ≤ ((G.bind F).mass + ∑' p, G.val p * δ₂ p.2) + δ₁ := add_le_add_right hG δ₁
    _ = (G.bind F).mass + (δ₁ + ∑' p, G.val p * δ₂ p.2) := by ac_rfl

lemma bind_mass_ge {n : ℕ} {α β : Type} {A : SeqAlg n α} {f : α → SeqAlg n β}
    {P : AdmissibleMatrix n}
    (G : GoodSub A P) (F : ∀ a : α, GoodSub (f a) P) {δ₁ δ₂ : ℝ≥0∞}
    (h1 : 1 ≤ G.mass + δ₁)
    (h2 : ∀ t a, G.val (t, a) ≠ 0 → 1 ≤ (F a).mass + δ₂) :
    1 ≤ (G.bind F).mass + (δ₁ + δ₂) := by
  refine (bind_weighted_mass_ge G F h1 h2).trans ?_
  refine add_le_add_left (add_le_add_left ?_ δ₁) _
  calc (∑' p : ℕ × α, G.val p * δ₂) = G.mass * δ₂ := ENNReal.tsum_mul_right
    _ ≤ 1 * δ₂ := mul_le_mul_right' G.mass_le_one δ₂
    _ = δ₂ := one_mul δ₂

lemma bind_support {n : ℕ} {α β : Type} {A : SeqAlg n α} {f : α → SeqAlg n β}
    {P : AdmissibleMatrix n}
    (G : GoodSub A P) (F : ∀ a : α, GoodSub (f a) P) {t : ℕ} {b : β}
    (h : (G.bind F).val (t, b) ≠ 0) :
    ∃ t₁ a, t₁ ≤ t ∧ G.val (t₁, a) ≠ 0 ∧ (F a).val (t - t₁, b) ≠ 0 := by
  dsimp only [bind] at h
  by_contra hall
  push_neg at hall
  apply h
  refine Finset.sum_eq_zero fun t₁ ht₁ => ENNReal.tsum_eq_zero.mpr fun a => ?_
  have hle : t₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
  by_cases hG : G.val (t₁, a) = 0
  · simp [hG]
  · simp [hall t₁ a hle hG]

def map {n : ℕ} {α β : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (g : α → β) (G : GoodSub A P) : GoodSub (A.map g) P :=
  G.bind (fun a => GoodSub.pure (g a) P)

lemma map_mass {n : ℕ} {α β : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (g : α → β) (G : GoodSub A P) : (G.map g).mass = G.mass := by
  unfold map
  rw [bind_mass]
  simp_rw [pure_mass, mul_one]
  rfl

lemma map_cost {n : ℕ} {α β : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (g : α → β) (G : GoodSub A P) : (G.map g).cost = G.cost := by
  unfold map
  rw [bind_cost_eq]
  simp_rw [pure_mass, pure_cost, mul_one, mul_zero, tsum_zero, add_zero]
  rfl

lemma map_support {n : ℕ} {α β : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (g : α → β) (G : GoodSub A P) {t : ℕ} {b : β}
    (h : (G.map g).val (t, b) ≠ 0) :
    ∃ a, G.val (t, a) ≠ 0 ∧ g a = b := by
  obtain ⟨t₁, a, hle, hG, hp⟩ := bind_support G (fun a => GoodSub.pure (g a) P) h
  dsimp only [pure] at hp
  by_cases heq : (t - t₁, b) = (0, g a)
  · rcases Prod.mk.inj heq with ⟨ht, hb⟩
    have ht1 : t₁ = t := by omega
    subst ht1
    exact ⟨a, hG, hb.symm⟩
  · exfalso; exact hp (if_neg heq)

def reverse {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P.rev) : GoodSub A.reverse P where
  val := G.val
  dom t a := by rw [haltProb_reverse]; exact G.dom t a

@[simp] lemma reverse_val {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P.rev) (p : ℕ × α) : (G.reverse).val p = G.val p := rfl

@[simp] lemma reverse_mass {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P.rev) : (G.reverse).mass = G.mass := rfl

@[simp] lemma reverse_cost {n : ℕ} {α : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (G : GoodSub A P.rev) : (G.reverse).cost = G.cost := rfl

-- Section 5C: GoodSub for whileLoop (Unifies Reduce, BaseAlgo, and Wrapper)

def goodLoopRun {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P) :
    ℕ → ℕ → σ → ℝ≥0∞
  | 0, t, s => if t = 0 ∧ s = s₀ then 1 else 0
  | k + 1, t, s' =>
      ∑ t₁ ∈ Finset.range (t + 1), ∑' s : σ,
        if done s = none then goodLoopRun done body s₀ stepG k t₁ s * (stepG s).val (t - t₁, s')
        else 0

lemma goodLoopRun_le_loopRun {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P) :
    ∀ k t s, goodLoopRun done body s₀ stepG k t s ≤ loopRun done body P k t s₀ s
  | 0, t, s => le_rfl
  | k + 1, t, s' => by
      dsimp only [goodLoopRun, loopRun]
      rw [Finset.sum_range_succ]
      have hlast : (∑' s : σ,
          if done s = none then goodLoopRun done body s₀ stepG k t s * (stepG s).val (t - t, s')
          else 0) = 0 := by
        refine ENNReal.tsum_eq_zero.mpr fun s => ?_
        split_ifs
        · have hv0 : (stepG s).val (0, s') = 0 :=
            le_antisymm (((stepG s).dom 0 s').trans (le_of_eq (haltProb_prodAlg_zero (body s) P s')))
              (zero_le _)
          rw [Nat.sub_self, hv0, mul_zero]
        · rfl
      rw [hlast, add_zero]
      refine Finset.sum_le_sum fun t₁ _ => ENNReal.tsum_le_tsum fun s => ?_
      split_ifs
      · exact mul_le_mul' (goodLoopRun_le_loopRun done body s₀ stepG k t₁ s) ((stepG s).dom _ _)
      · exact le_rfl

lemma goodLoopRun_full {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    (P : AdmissibleMatrix n) :
    ∀ k t s, goodLoopRun done body s₀ (fun s => GoodSub.full (body s).toSeqAlg P) k t s =
      loopRun done body P k t s₀ s
  | 0, _, _ => rfl
  | k + 1, t, s' => by
      dsimp only [goodLoopRun, loopRun]
      rw [Finset.sum_range_succ]
      have hlast : (∑' s : σ,
          if done s = none then
            goodLoopRun done body s₀ (fun s => GoodSub.full (body s).toSeqAlg P) k t s *
              (GoodSub.full (body s).toSeqAlg P).val (t - t, s')
          else 0) = 0 := by
        refine ENNReal.tsum_eq_zero.mpr fun s => ?_
        split_ifs
        · change _ * haltProb (body s).toSeqAlg P (t - t) s' = 0
          rw [Nat.sub_self, haltProb_prodAlg_zero, mul_zero]
        · rfl
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun t₁ _ => tsum_congr fun s => ?_
      split_ifs
      · rw [goodLoopRun_full done body s₀ P k t₁ s]; rfl
      · rfl

lemma goodLoopRun_eq_zero_of_lt {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P)
    {k t : ℕ} (hlt : t < k) (s : σ) :
    goodLoopRun done body s₀ stepG k t s = 0 :=
  le_antisymm
    ((goodLoopRun_le_loopRun done body s₀ stepG k t s).trans
      (le_of_eq (loopRun_eq_zero_of_lt done body P k t s₀ s hlt)))
    (zero_le _)

def goodLoopArrive {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P)
    (t : ℕ) (s : σ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (t + 1), goodLoopRun done body s₀ stepG k t s

lemma goodLoopArrive_eq_tsum {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P)
    (t : ℕ) (s : σ) :
    goodLoopArrive done body s₀ stepG t s = ∑' k : ℕ, goodLoopRun done body s₀ stepG k t s := by
  unfold goodLoopArrive
  symm
  refine tsum_eq_sum fun k hk => ?_
  have hlt : t < k := by
    have := Finset.mem_range.not.mp hk
    omega
  exact goodLoopRun_eq_zero_of_lt done body s₀ stepG hlt s

lemma goodLoopArrive_le_loopArrive {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P)
    (t : ℕ) (s : σ) :
    goodLoopArrive done body s₀ stepG t s ≤ loopArrive done body P t s₀ s :=
  Finset.sum_le_sum fun k _ => goodLoopRun_le_loopRun done body s₀ stepG k t s

def whileLoop {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P) :
    GoodSub (SeqAlg.whileLoop done body s₀) P where
  val p := ∑' s : σ, if done s = some p.2 then goodLoopArrive done body s₀ stepG p.1 s else 0
  dom t a := by
    rw [haltProb_whileLoop]
    refine ENNReal.tsum_le_tsum fun s => ?_
    split_ifs
    · exact goodLoopArrive_le_loopArrive done body s₀ stepG t s
    · exact le_rfl

lemma whileLoop_full_val {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    (P : AdmissibleMatrix n) (t : ℕ) (a : α) :
    (whileLoop done body s₀ (fun s => GoodSub.full (body s).toSeqAlg P)).val (t, a) =
      haltProb (SeqAlg.whileLoop done body s₀) P t a := by
  dsimp only [whileLoop]
  rw [haltProb_whileLoop]
  refine tsum_congr fun s => ?_
  split_ifs
  · unfold goodLoopArrive loopArrive
    exact Finset.sum_congr rfl fun k _ => goodLoopRun_full done body s₀ P k t s
  · rfl

lemma goodLoopRun_support_inv {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P)
    {Inv : σ → Prop} (h0 : Inv s₀)
    (hstep : ∀ s t s', Inv s → done s = none → (stepG s).val (t, s') ≠ 0 → Inv s') :
    ∀ k t s, goodLoopRun done body s₀ stepG k t s ≠ 0 → Inv s
  | 0, t, s, h => by
      dsimp only [goodLoopRun] at h
      by_cases hcond : t = 0 ∧ s = s₀
      · rw [hcond.2]; exact h0
      · exact absurd (if_neg hcond) h
  | k + 1, t, s', h => by
      dsimp only [goodLoopRun] at h
      by_contra hnot
      apply h
      refine Finset.sum_eq_zero fun t₁ _ => ENNReal.tsum_eq_zero.mpr fun s => ?_
      split_ifs with hd
      · by_cases hr : goodLoopRun done body s₀ stepG k t₁ s = 0
        · simp [hr]
        · have hInv : Inv s := goodLoopRun_support_inv done body s₀ stepG h0 hstep k t₁ s hr
          have hv : (stepG s).val (t - t₁, s') = 0 := by
            by_contra hne; exact hnot (hstep s (t - t₁) s' hInv hd hne)
          simp [hv]
      · rfl

lemma whileLoop_support_inv {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P)
    {Inv : σ → Prop} (h0 : Inv s₀)
    (hstep : ∀ s t s', Inv s → done s = none → (stepG s).val (t, s') ≠ 0 → Inv s')
    {t : ℕ} {a : α} (h : (whileLoop done body s₀ stepG).val (t, a) ≠ 0) :
    ∃ s, Inv s ∧ done s = some a := by
  dsimp only [whileLoop] at h
  by_contra hnone
  push_neg at hnone
  apply h
  refine ENNReal.tsum_eq_zero.mpr fun s => ?_
  split_ifs with hd
  · rw [goodLoopArrive_eq_tsum]
    refine ENNReal.tsum_eq_zero.mpr fun k => ?_
    by_contra hne
    have hInv := goodLoopRun_support_inv done body s₀ stepG h0 hstep k t s hne
    exact hnone s hInv hd
  · rfl

private lemma tsum_done_some_eq {σ α : Type} {f : σ → ℝ≥0∞} (done : σ → Option α) :
    (∑' a : α, ∑' s : σ, if done s = some a then f s else 0) =
      ∑' s : σ, if (done s).isSome then f s else 0 := by
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun s => ?_
  cases h : done s with
  | none => simp
  | some a₀ =>
      rw [Option.isSome_some, if_pos rfl, tsum_eq_single a₀]
      · simp
      · intro a hne; simp [Ne.symm hne]

lemma whileLoop_mass_eq {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P) :
    (whileLoop done body s₀ stepG).mass =
      ∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
        if (done s).isSome then goodLoopRun done body s₀ stepG k t s else 0 := by
  rw [mass_eq_tsum]
  dsimp only [whileLoop]
  have h1 : ∀ t : ℕ, (∑' a : α, ∑' s : σ,
      if done s = some a then goodLoopArrive done body s₀ stepG t s else 0) =
      ∑' s : σ, if (done s).isSome then goodLoopArrive done body s₀ stepG t s else 0 :=
    fun t => tsum_done_some_eq done
  simp_rw [h1, goodLoopArrive_eq_tsum]
  have h3 : ∀ t : ℕ, (∑' s : σ, if (done s).isSome then
      ∑' k : ℕ, goodLoopRun done body s₀ stepG k t s else 0) =
      ∑' s : σ, ∑' k : ℕ, if (done s).isSome then goodLoopRun done body s₀ stepG k t s else 0 := by
    intro t
    refine tsum_congr fun s => ?_
    split_ifs <;> simp
  simp_rw [h3]
  conv_lhs => arg 1; ext t; rw [ENNReal.tsum_comm]
  rw [ENNReal.tsum_comm]

lemma whileLoop_cost_eq {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P) :
    (whileLoop done body s₀ stepG).cost =
      ∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
        if (done s).isSome then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG k t s else 0 := by
  rw [cost_eq_tsum]
  dsimp only [whileLoop]
  have h1 : ∀ t : ℕ, (∑' a : α, (t : ℝ≥0∞) * ∑' s : σ,
      if done s = some a then goodLoopArrive done body s₀ stepG t s else 0) =
      ∑' s : σ, if (done s).isSome then (t : ℝ≥0∞) * goodLoopArrive done body s₀ stepG t s else 0 := by
    intro t
    have hmul : ∀ a : α, (t : ℝ≥0∞) * (∑' s : σ,
        if done s = some a then goodLoopArrive done body s₀ stepG t s else 0) =
        ∑' s : σ, if done s = some a then (t : ℝ≥0∞) * goodLoopArrive done body s₀ stepG t s else 0 := by
      intro a
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun s => by split_ifs <;> simp
    simp_rw [hmul]
    exact tsum_done_some_eq done
  simp_rw [h1, goodLoopArrive_eq_tsum]
  have h2 : ∀ t : ℕ, (∑' s : σ, if (done s).isSome then
      (t : ℝ≥0∞) * ∑' k : ℕ, goodLoopRun done body s₀ stepG k t s else 0) =
      ∑' s : σ, ∑' k : ℕ,
        if (done s).isSome then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG k t s else 0 := by
    intro t
    refine tsum_congr fun s => ?_
    split_ifs
    · rw [ENNReal.tsum_mul_left]
    · simp
  simp_rw [h2]
  conv_lhs => arg 1; ext t; rw [ENNReal.tsum_comm]
  rw [ENNReal.tsum_comm]

lemma whileLoop_time_balance {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), ∑' t : ℕ, ∑' s : σ,
        if (done s).isSome then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG k t s else 0) +
      (∑' t : ℕ, ∑' s : σ,
        if done s = none then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG K t s else 0) ≤
      ∑ k ∈ Finset.range K, ∑' t : ℕ, ∑' s : σ,
        if done s = none then goodLoopRun done body s₀ stepG k t s * (stepG s).cost else 0 := by
  induction K with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, nonpos_iff_eq_zero, add_eq_zero]
      rw [Finset.sum_range_one]
      constructor
      · refine ENNReal.tsum_eq_zero.mpr fun t => ENNReal.tsum_eq_zero.mpr fun s => ?_
        cases t with
        | zero => simp [goodLoopRun]
        | succ t => simp [goodLoopRun]
      · refine ENNReal.tsum_eq_zero.mpr fun t => ENNReal.tsum_eq_zero.mpr fun s => ?_
        cases t with
        | zero => simp [goodLoopRun]
        | succ t => simp [goodLoopRun]
  | succ K ih =>
      have hnext : (∑' t : ℕ, ∑' s' : σ,
            if (done s').isSome then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG (K + 1) t s' else 0) +
          (∑' t : ℕ, ∑' s' : σ,
            if done s' = none then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG (K + 1) t s' else 0) ≤
          (∑' t : ℕ, ∑' s : σ,
            if done s = none then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG K t s else 0) +
          (∑' t : ℕ, ∑' s : σ,
            if done s = none then goodLoopRun done body s₀ stepG K t s * (stepG s).cost else 0) := by
        have htot : (∑' t : ℕ, ∑' s' : σ,
              if (done s').isSome then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG (K + 1) t s' else 0) +
            (∑' t : ℕ, ∑' s' : σ,
              if done s' = none then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG (K + 1) t s' else 0) =
            ∑' t : ℕ, ∑' s' : σ, (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG (K + 1) t s' := by
          simp only [← ENNReal.tsum_add]
          refine tsum_congr fun t => tsum_congr fun s' => ?_
          cases h : done s' <;> simp
        rw [htot]
        dsimp only [goodLoopRun]
        calc (∑' t : ℕ, ∑' s' : σ, (t : ℝ≥0∞) *
                ∑ t₁ ∈ Finset.range (t + 1), ∑' s : σ,
                  if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t - t₁, s')
                  else 0)
            = ∑' t : ℕ, ∑ t₁ ∈ Finset.range (t + 1), ∑' s' : σ, ∑' s : σ,
                ((t₁ + (t - t₁) : ℕ) : ℝ≥0∞) *
                  (if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t - t₁, s')
                   else 0) := by
                refine tsum_congr fun t => ?_
                have h1 : ∀ s' : σ, (t : ℝ≥0∞) *
                    (∑ t₁ ∈ Finset.range (t + 1), ∑' s : σ,
                      if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t - t₁, s')
                      else 0) =
                    ∑ t₁ ∈ Finset.range (t + 1), ∑' s : σ,
                      ((t₁ + (t - t₁) : ℕ) : ℝ≥0∞) *
                        (if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t - t₁, s')
                         else 0) := by
                  intro s'
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
                  have hle : t₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
                  rw [Nat.add_sub_of_le hle, ENNReal.tsum_mul_left]
                simp_rw [h1]
                exact ennreal_tsum_finsetSum _ _
          _ = ∑' t₁ : ℕ, ∑' t₂ : ℕ, ∑' s' : σ, ∑' s : σ,
                ((t₁ + t₂ : ℕ) : ℝ≥0∞) *
                  (if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t₂, s')
                   else 0) :=
                ennreal_tsum_antidiag (fun t₁ t₂ => ∑' s' : σ, ∑' s : σ,
                  ((t₁ + t₂ : ℕ) : ℝ≥0∞) *
                    (if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t₂, s')
                     else 0))
          _ = ∑' t₁ : ℕ, ∑' s : σ,
                if done s = none then
                  (t₁ : ℝ≥0∞) * goodLoopRun done body s₀ stepG K t₁ s * (stepG s).mass +
                    goodLoopRun done body s₀ stepG K t₁ s * (stepG s).cost
                else 0 := by
                refine tsum_congr fun t₁ => ?_
                have hswap : (∑' t₂ : ℕ, ∑' s' : σ, ∑' s : σ,
                    ((t₁ + t₂ : ℕ) : ℝ≥0∞) *
                      (if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t₂, s')
                       else 0)) =
                    ∑' s : σ, ∑' t₂ : ℕ, ∑' s' : σ,
                      ((t₁ + t₂ : ℕ) : ℝ≥0∞) *
                        (if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t₂, s')
                         else 0) := by
                  conv_lhs => arg 1; ext t₂; rw [ENNReal.tsum_comm]
                  rw [ENNReal.tsum_comm]
                rw [hswap]
                refine tsum_congr fun s => ?_
                split_ifs with hd
                · have hsplit : ∀ t₂ s', ((t₁ + t₂ : ℕ) : ℝ≥0∞) *
                      (goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t₂, s')) =
                      ((t₁ : ℝ≥0∞) * goodLoopRun done body s₀ stepG K t₁ s) * (stepG s).val (t₂, s') +
                        goodLoopRun done body s₀ stepG K t₁ s * ((t₂ : ℝ≥0∞) * (stepG s).val (t₂, s')) := by
                    intro t₂ s'; rw [Nat.cast_add, add_mul]; ring
                  simp_rw [hsplit, ENNReal.tsum_add, ENNReal.tsum_mul_left]
                  rw [mass_eq_tsum, cost_eq_tsum]
                  congr 2
                  refine tsum_congr fun t₂ => ENNReal.tsum_mul_left.symm
                · simp
          _ ≤ (∑' t₁ : ℕ, ∑' s : σ,
                if done s = none then (t₁ : ℝ≥0∞) * goodLoopRun done body s₀ stepG K t₁ s else 0) +
              (∑' t₁ : ℕ, ∑' s : σ,
                if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).cost else 0) := by
                simp only [← ENNReal.tsum_add]
                refine ENNReal.tsum_le_tsum fun t₁ => ENNReal.tsum_le_tsum fun s => ?_
                split_ifs with hd
                · refine add_le_add_right ?_ _
                  calc (t₁ : ℝ≥0∞) * goodLoopRun done body s₀ stepG K t₁ s * (stepG s).mass
                      ≤ (t₁ : ℝ≥0∞) * goodLoopRun done body s₀ stepG K t₁ s * 1 :=
                        mul_le_mul_left' (stepG s).mass_le_one _
                    _ = _ := mul_one _
                · simp
      conv_lhs => rw [Finset.sum_range_succ, add_assoc]
      conv_rhs => rw [Finset.sum_range_succ]
      calc _ ≤ (∑ k ∈ Finset.range (K + 1), ∑' t : ℕ, ∑' s : σ,
                  if (done s).isSome then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG k t s else 0) +
                ((∑' t : ℕ, ∑' s : σ,
                  if done s = none then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG K t s else 0) +
                 (∑' t : ℕ, ∑' s : σ,
                  if done s = none then goodLoopRun done body s₀ stepG K t s * (stepG s).cost else 0)) :=
              add_le_add_left hnext _
        _ = ((∑ k ∈ Finset.range (K + 1), ∑' t : ℕ, ∑' s : σ,
                if (done s).isSome then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG k t s else 0) +
              (∑' t : ℕ, ∑' s : σ,
                if done s = none then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG K t s else 0)) +
              (∑' t : ℕ, ∑' s : σ,
                if done s = none then goodLoopRun done body s₀ stepG K t s * (stepG s).cost else 0) := by
              rw [add_assoc]
        _ ≤ _ := add_le_add_right ih _

lemma whileLoop_cost_le {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P) :
    (whileLoop done body s₀ stepG).cost ≤
      ∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
        if done s = none then goodLoopRun done body s₀ stepG k t s * (stepG s).cost else 0 := by
  rw [whileLoop_cost_eq]
  refine ennreal_tsum_le_of_finset_range_le fun K => ?_
  calc (∑ k ∈ Finset.range K, ∑' t : ℕ, ∑' s : σ,
          if (done s).isSome then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG k t s else 0)
      ≤ ∑ k ∈ Finset.range (K + 1), ∑' t : ℕ, ∑' s : σ,
          if (done s).isSome then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG k t s else 0 := by
          rw [Finset.sum_range_succ]; exact le_self_add
    _ ≤ (∑ k ∈ Finset.range (K + 1), ∑' t : ℕ, ∑' s : σ,
          if (done s).isSome then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG k t s else 0) +
        (∑' t : ℕ, ∑' s : σ,
          if done s = none then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG K t s else 0) := le_self_add
    _ ≤ ∑ k ∈ Finset.range K, ∑' t : ℕ, ∑' s : σ,
          if done s = none then goodLoopRun done body s₀ stepG k t s * (stepG s).cost else 0 :=
          whileLoop_time_balance done body s₀ stepG K
    _ ≤ _ := ENNReal.sum_le_tsum (Finset.range K)

lemma whileLoop_mass_balance {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P)
    (fail : σ → ℝ≥0∞)
    (hfail : ∀ k t s, goodLoopRun done body s₀ stepG k t s ≠ 0 →
      done s = none → 1 ≤ (stepG s).mass + fail s)
    (K : ℕ) :
    1 ≤ (∑ k ∈ Finset.range (K + 1), ∑' t : ℕ, ∑' s : σ,
          if (done s).isSome then goodLoopRun done body s₀ stepG k t s else 0) +
        (∑' t : ℕ, ∑' s : σ,
          if done s = none then goodLoopRun done body s₀ stepG K t s else 0) +
        (∑ k ∈ Finset.range K, ∑' t : ℕ, ∑' s : σ,
          if done s = none then goodLoopRun done body s₀ stepG k t s * fail s else 0) := by
  induction K with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      rw [Finset.sum_range_one]
      have hsum : (∑' t : ℕ, ∑' s : σ,
            if (done s).isSome then goodLoopRun done body s₀ stepG 0 t s else 0) +
          (∑' t : ℕ, ∑' s : σ,
            if done s = none then goodLoopRun done body s₀ stepG 0 t s else 0) =
          ∑' t : ℕ, ∑' s : σ, goodLoopRun done body s₀ stepG 0 t s := by
        simp only [← ENNReal.tsum_add]
        refine tsum_congr fun t => tsum_congr fun s => ?_
        cases h : done s <;> simp
      rw [hsum, tsum_eq_single 0]
      · rw [tsum_eq_single s₀]
        · simp [goodLoopRun]
        · intro s hne; simp [goodLoopRun, hne]
      · intro t ht; refine ENNReal.tsum_eq_zero.mpr fun s => by simp [goodLoopRun, ht]
  | succ K ih =>
      have hstep : (∑' t : ℕ, ∑' s : σ,
            if done s = none then goodLoopRun done body s₀ stepG K t s else 0) ≤
          (∑' t : ℕ, ∑' s' : σ,
            if (done s').isSome then goodLoopRun done body s₀ stepG (K + 1) t s' else 0) +
          (∑' t : ℕ, ∑' s' : σ,
            if done s' = none then goodLoopRun done body s₀ stepG (K + 1) t s' else 0) +
          (∑' t : ℕ, ∑' s : σ,
            if done s = none then goodLoopRun done body s₀ stepG K t s * fail s else 0) := by
        have htot : (∑' t : ℕ, ∑' s' : σ,
              if (done s').isSome then goodLoopRun done body s₀ stepG (K + 1) t s' else 0) +
            (∑' t : ℕ, ∑' s' : σ,
              if done s' = none then goodLoopRun done body s₀ stepG (K + 1) t s' else 0) =
            ∑' t : ℕ, ∑' s' : σ, goodLoopRun done body s₀ stepG (K + 1) t s' := by
          simp only [← ENNReal.tsum_add]
          refine tsum_congr fun t => tsum_congr fun s' => ?_
          cases h : done s' <;> simp
        rw [htot]
        have hnext_eq : (∑' t : ℕ, ∑' s' : σ, goodLoopRun done body s₀ stepG (K + 1) t s') =
            ∑' t₁ : ℕ, ∑' s : σ,
              if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).mass else 0 := by
          dsimp only [goodLoopRun]
          calc (∑' t : ℕ, ∑' s' : σ, ∑ t₁ ∈ Finset.range (t + 1), ∑' s : σ,
                  if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t - t₁, s')
                  else 0)
              = ∑' t : ℕ, ∑ t₁ ∈ Finset.range (t + 1), ∑' s' : σ, ∑' s : σ,
                  if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t - t₁, s')
                  else 0 := by refine tsum_congr fun t => ennreal_tsum_finsetSum _ _
            _ = ∑' t₁ : ℕ, ∑' t₂ : ℕ, ∑' s' : σ, ∑' s : σ,
                  if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t₂, s')
                  else 0 :=
                  ennreal_tsum_antidiag (fun t₁ t₂ => ∑' s' : σ, ∑' s : σ,
                    if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t₂, s')
                    else 0)
            _ = ∑' t₁ : ℕ, ∑' s : σ,
                  if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).mass else 0 := by
                  refine tsum_congr fun t₁ => ?_
                  have hswap : (∑' t₂ : ℕ, ∑' s' : σ, ∑' s : σ,
                      if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t₂, s')
                      else 0) =
                      ∑' s : σ, ∑' t₂ : ℕ, ∑' s' : σ,
                        if done s = none then goodLoopRun done body s₀ stepG K t₁ s * (stepG s).val (t₂, s')
                        else 0 := by
                    conv_lhs => arg 1; ext t₂; rw [ENNReal.tsum_comm]
                    rw [ENNReal.tsum_comm]
                  rw [hswap]
                  refine tsum_congr fun s => ?_
                  split_ifs with hd
                  · rw [mass_eq_tsum, ← ENNReal.tsum_mul_left]
                    refine tsum_congr fun t₂ => ENNReal.tsum_mul_left
                  · simp
        rw [hnext_eq]
        simp only [← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun t₁ => ENNReal.tsum_le_tsum fun s => ?_
        split_ifs with hd
        · by_cases hr : goodLoopRun done body s₀ stepG K t₁ s = 0
          · simp [hr]
          · rw [← mul_add]
            calc goodLoopRun done body s₀ stepG K t₁ s
                = goodLoopRun done body s₀ stepG K t₁ s * 1 := (mul_one _).symm
              _ ≤ goodLoopRun done body s₀ stepG K t₁ s * ((stepG s).mass + fail s) :=
                  mul_le_mul_left' (hfail K t₁ s hr hd) _
        · simp
      conv_rhs => rw [Finset.sum_range_succ]; arg 2; rw [Finset.sum_range_succ]
      calc (1 : ℝ≥0∞)
          ≤ (∑ k ∈ Finset.range (K + 1), ∑' t : ℕ, ∑' s : σ,
              if (done s).isSome then goodLoopRun done body s₀ stepG k t s else 0) +
            (∑' t : ℕ, ∑' s : σ,
              if done s = none then goodLoopRun done body s₀ stepG K t s else 0) +
            (∑ k ∈ Finset.range K, ∑' t : ℕ, ∑' s : σ,
              if done s = none then goodLoopRun done body s₀ stepG k t s * fail s else 0) := ih
        _ ≤ (∑ k ∈ Finset.range (K + 1), ∑' t : ℕ, ∑' s : σ,
              if (done s).isSome then goodLoopRun done body s₀ stepG k t s else 0) +
            ((∑' t : ℕ, ∑' s' : σ,
              if (done s').isSome then goodLoopRun done body s₀ stepG (K + 1) t s' else 0) +
             (∑' t : ℕ, ∑' s' : σ,
              if done s' = none then goodLoopRun done body s₀ stepG (K + 1) t s' else 0) +
             (∑' t : ℕ, ∑' s : σ,
              if done s = none then goodLoopRun done body s₀ stepG K t s * fail s else 0)) +
            (∑ k ∈ Finset.range K, ∑' t : ℕ, ∑' s : σ,
              if done s = none then goodLoopRun done body s₀ stepG k t s * fail s else 0) :=
            add_le_add_right (add_le_add_left hstep _) _
        _ = _ := by ac_rfl

lemma whileLoop_mass_ge {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P)
    (fail : σ → ℝ≥0∞)
    (hfail : ∀ k t s, goodLoopRun done body s₀ stepG k t s ≠ 0 →
      done s = none → 1 ≤ (stepG s).mass + fail s)
    (hfin : (∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
      if done s = none then goodLoopRun done body s₀ stepG k t s * (stepG s).cost else 0) ≠ ⊤) :
    1 ≤ (whileLoop done body s₀ stepG).mass +
      ∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
        if done s = none then goodLoopRun done body s₀ stepG k t s * fail s else 0 := by
  set C := ∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
    if done s = none then goodLoopRun done body s₀ stepG k t s * (stepG s).cost else 0
  set u : ℕ → ℝ≥0∞ := fun K => ∑' t : ℕ, ∑' s : σ,
    if done s = none then goodLoopRun done body s₀ stepG K t s else 0
  refine ennreal_le_of_mul_le_const (C := C) (u := u) hfin ?_ ?_
  · intro K
    calc (K : ℝ≥0∞) * u K
        = ∑' t : ℕ, ∑' s : σ,
            if done s = none then (K : ℝ≥0∞) * goodLoopRun done body s₀ stepG K t s else 0 := by
          simp only [u, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun t => tsum_congr fun s => by split_ifs <;> simp
      _ ≤ ∑' t : ℕ, ∑' s : σ,
            if done s = none then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG K t s else 0 := by
          refine ENNReal.tsum_le_tsum fun t => ENNReal.tsum_le_tsum fun s => ?_
          split_ifs
          · by_cases hlt : t < K
            · rw [goodLoopRun_eq_zero_of_lt done body s₀ stepG hlt s, mul_zero, mul_zero]
            · have hle : (K : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by exact_mod_cast (show K ≤ t by omega)
              exact mul_le_mul_right' hle _
          · exact le_rfl
      _ ≤ (∑ k ∈ Finset.range (K + 1), ∑' t : ℕ, ∑' s : σ,
            if (done s).isSome then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG k t s else 0) +
          (∑' t : ℕ, ∑' s : σ,
            if done s = none then (t : ℝ≥0∞) * goodLoopRun done body s₀ stepG K t s else 0) :=
          le_add_self
      _ ≤ ∑ k ∈ Finset.range K, ∑' t : ℕ, ∑' s : σ,
            if done s = none then goodLoopRun done body s₀ stepG k t s * (stepG s).cost else 0 :=
          whileLoop_time_balance done body s₀ stepG K
      _ ≤ C := ENNReal.sum_le_tsum (Finset.range K)
  · intro K
    have hb := whileLoop_mass_balance done body s₀ stepG fail hfail K
    have h1 : (∑ k ∈ Finset.range (K + 1), ∑' t : ℕ, ∑' s : σ,
        if (done s).isSome then goodLoopRun done body s₀ stepG k t s else 0) ≤
        (whileLoop done body s₀ stepG).mass := by
      rw [whileLoop_mass_eq]
      exact ENNReal.sum_le_tsum (Finset.range (K + 1))
    have h2 : (∑ k ∈ Finset.range K, ∑' t : ℕ, ∑' s : σ,
        if done s = none then goodLoopRun done body s₀ stepG k t s * fail s else 0) ≤
        ∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
          if done s = none then goodLoopRun done body s₀ stepG k t s * fail s else 0 :=
      ENNReal.sum_le_tsum (Finset.range K)
    calc (1 : ℝ≥0∞)
        ≤ (∑ k ∈ Finset.range (K + 1), ∑' t : ℕ, ∑' s : σ,
            if (done s).isSome then goodLoopRun done body s₀ stepG k t s else 0) +
          u K +
          (∑ k ∈ Finset.range K, ∑' t : ℕ, ∑' s : σ,
            if done s = none then goodLoopRun done body s₀ stepG k t s * fail s else 0) := hb
      _ = ((∑ k ∈ Finset.range (K + 1), ∑' t : ℕ, ∑' s : σ,
            if (done s).isSome then goodLoopRun done body s₀ stepG k t s else 0) +
          (∑ k ∈ Finset.range K, ∑' t : ℕ, ∑' s : σ,
            if done s = none then goodLoopRun done body s₀ stepG k t s * fail s else 0)) + u K := by ac_rfl
      _ ≤ ((whileLoop done body s₀ stepG).mass +
          ∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
            if done s = none then goodLoopRun done body s₀ stepG k t s * fail s else 0) + u K :=
          add_le_add_right (add_le_add h1 h2) (u K)

lemma whileLoop_full_nonterm_and_cost {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    (P : AdmissibleMatrix n)
    (hnonterm : ∀ s : σ, done s = none → nontermProb (body s).toSeqAlg P = 0)
    (hfin : (∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
      if done s = none then loopRun done body P k t s₀ s * expectedCost (body s).toSeqAlg P else 0) ≠ ⊤) :
    nontermProb (SeqAlg.whileLoop done body s₀) P = 0 ∧
      expectedCost (SeqAlg.whileLoop done body s₀) P ≤
        ∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
          if done s = none then loopRun done body P k t s₀ s * expectedCost (body s).toSeqAlg P else 0 := by
  let stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P := fun s => GoodSub.full (body s).toSeqAlg P
  have hstep_eq : ∀ k t s,
      (if done s = none then goodLoopRun done body s₀ stepG k t s * (stepG s).cost else 0) =
      (if done s = none then loopRun done body P k t s₀ s * expectedCost (body s).toSeqAlg P else 0) := by
    intro k t s
    split_ifs with hd
    · rw [goodLoopRun_full, full_cost_eq_expectedCost_of_nonterm_zero _ _ (hnonterm s hd)]
    · rfl
  have hsum_eq : (∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
      if done s = none then goodLoopRun done body s₀ stepG k t s * (stepG s).cost else 0) =
      ∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
        if done s = none then loopRun done body P k t s₀ s * expectedCost (body s).toSeqAlg P else 0 := by
    simp_rw [hstep_eq]
  have hmass : 1 ≤ (whileLoop done body s₀ stepG).mass +
      ∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
        if done s = none then goodLoopRun done body s₀ stepG k t s * (0 : ℝ≥0∞) else 0 := by
    refine whileLoop_mass_ge done body s₀ stepG (fun _ => 0) ?_ (by rwa [hsum_eq])
    intro k t s _ hd
    have hm := full_mass_add_nonterm (body s).toSeqAlg P
    rw [hnonterm s hd, add_zero] at hm
    simp [stepG, hm]
  have hzero_fail : (∑' k : ℕ, ∑' t : ℕ, ∑' s : σ,
      if done s = none then goodLoopRun done body s₀ stepG k t s * (0 : ℝ≥0∞) else 0) = 0 := by
    simp
  rw [hzero_fail, add_zero] at hmass
  have hval : ∀ t a, (whileLoop done body s₀ stepG).val (t, a) =
      haltProb (SeqAlg.whileLoop done body s₀) P t a :=
    whileLoop_full_val done body s₀ P
  have hmass_eq : (whileLoop done body s₀ stepG).mass =
      ∑' t : ℕ, ∑' a : α, haltProb (SeqAlg.whileLoop done body s₀) P t a := by
    rw [mass_eq_tsum]
    refine tsum_congr fun t => tsum_congr fun a => hval t a
  have hnt : nontermProb (SeqAlg.whileLoop done body s₀) P = 0 := by
    have htot := tsum_tsum_haltProb_add_nontermProb (SeqAlg.whileLoop done body s₀) P
    have hle1 : (∑' t : ℕ, ∑' a : α, haltProb (SeqAlg.whileLoop done body s₀) P t a) ≤ 1 :=
      tsum_haltProb_le_one _ P
    have heq1 : (∑' t : ℕ, ∑' a : α, haltProb (SeqAlg.whileLoop done body s₀) P t a) = 1 :=
      le_antisymm hle1 (hmass_eq ▸ hmass)
    rw [heq1] at htot
    have h1fin : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
    have : 1 + nontermProb (SeqAlg.whileLoop done body s₀) P = 1 + 0 := by rw [add_zero]; exact htot
    exact (ENNReal.add_right_inj h1fin).mp this
  refine ⟨hnt, ?_⟩
  have hcost_eq : expectedCost (SeqAlg.whileLoop done body s₀) P = (whileLoop done body s₀ stepG).cost := by
    rw [full_cost_eq_expectedCost_of_nonterm_zero _ _ hnt, cost_eq_tsum, cost_eq_tsum]
    refine tsum_congr fun t => tsum_congr fun a => by dsimp only [full]; rw [hval t a]
  rw [hcost_eq, ← hsum_eq]
  exact whileLoop_cost_le done body s₀ stepG

end GoodSub

-- Section 5D: queryMany, binomPMF, and Elementary Hoeffding's Inequality

def bernPMF (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) : PMF Bool :=
  PMF.bernoulli (⟨p, hp.1⟩ : ℝ≥0) (by exact_mod_cast hp.2)

@[simp] lemma bernPMF_true (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    bernPMF p hp true = ENNReal.ofReal p := by
  simp [bernPMF, ENNReal.ofReal_eq_coe_nnreal hp.1]

@[simp] lemma bernPMF_false (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    bernPMF p hp false = ENNReal.ofReal (1 - p) := by
  simp [bernPMF]
  rw [ENNReal.ofReal_sub 1 hp.1, ENNReal.ofReal_one, ENNReal.ofReal_eq_coe_nnreal hp.1]

lemma oraclePMF_eq_bernPMF {n : ℕ} (P : AdmissibleMatrix n) (q : QueryPair n) :
    oraclePMF P q = bernPMF (P.p q.1.1 q.1.2) (P.prob_mem q.1.1 q.1.2 q.2) := rfl

def binomPMF (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | m + 1 => (bernPMF p hp).bind fun b =>
      (binomPMF p hp m).map fun c => c + if b then 1 else 0

lemma binomPMF_eq_zero_of_gt (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    ∀ m c, m < c → binomPMF p hp m c = 0
  | 0, c, hlt => by
      dsimp only [binomPMF]
      have hne : c ≠ 0 := by omega
      simp [hne]
  | m + 1, c, hlt => by
      dsimp only [binomPMF]
      rw [PMF.bind_apply]
      refine ENNReal.tsum_eq_zero.mpr fun b => ?_
      have hz : ((binomPMF p hp m).map fun k => k + if b then 1 else 0) c = 0 := by
        rw [PMF.map_apply]
        refine ENNReal.tsum_eq_zero.mpr fun k => ?_
        by_cases heq : c = k + if b then 1 else 0
        · have hk : m < k := by cases b <;> simp at heq <;> omega
          rw [if_pos heq, binomPMF_eq_zero_of_gt p hp m k hk]
        · rw [if_neg heq]
      rw [hz, mul_zero]

lemma binomPMF_succ_apply (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (m c : ℕ) :
    binomPMF p hp (m + 1) c =
      ENNReal.ofReal p * (if 1 ≤ c then binomPMF p hp m (c - 1) else 0) +
        ENNReal.ofReal (1 - p) * binomPMF p hp m c := by
  dsimp only [binomPMF]
  rw [PMF.bind_apply, tsum_bool, add_comm, bernPMF_true, bernPMF_false]
  congr 1
  · congr 1
    rw [PMF.map_apply]
    by_cases hc : 1 ≤ c
    · rw [if_pos hc, tsum_eq_single (c - 1)]
      · have h1 : c = c - 1 + 1 := by omega
        simp [← h1]
      · intro k hne
        have hne' : c ≠ k + 1 := by omega
        simp [hne']
    · rw [if_neg hc]
      refine ENNReal.tsum_eq_zero.mpr fun k => ?_
      have hne' : c ≠ k + 1 := by omega
      simp [hne']
  · congr 1
    rw [PMF.map_apply, tsum_eq_single c]
    · simp
    · intro k hne; simp [Ne.symm hne]

lemma binomPMF_complement (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    ∀ m c, c ≤ m →
      binomPMF (1 - p) ⟨by linarith, by linarith⟩ m (m - c) = binomPMF p hp m c
  | 0, c, hle => by
      have hc : c = 0 := by omega
      subst hc; rfl
  | m + 1, c, hle => by
      rw [binomPMF_succ_apply, binomPMF_succ_apply]
      have hof : ENNReal.ofReal (1 - (1 - p)) = ENNReal.ofReal p := by congr 1; ring
      rw [hof]
      by_cases hc0 : c = 0
      · subst hc0
        have hsub : m + 1 - 0 = m + 1 := rfl
        have h1le : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
        have hm0 : binomPMF (1 - p) ⟨by linarith, by linarith⟩ m (m + 1) = 0 :=
          binomPMF_eq_zero_of_gt _ _ m (m + 1) (Nat.lt_succ_self m)
        rw [hsub, if_pos h1le, Nat.add_sub_cancel, hm0, mul_zero, add_zero, if_neg (by omega),
          mul_zero, zero_add]
        have := binomPMF_complement p hp m 0 (Nat.zero_le m)
        simpa using congrArg (ENNReal.ofReal (1 - p) * ·) this
      · by_cases hcm : c = m + 1
        · subst hcm
          have hsub : m + 1 - (m + 1) = 0 := Nat.sub_self _
          have hm0 : binomPMF p hp m (m + 1) = 0 :=
            binomPMF_eq_zero_of_gt _ _ m (m + 1) (Nat.lt_succ_self m)
          have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          simp only [hsub, Nat.not_le.mpr (Nat.zero_lt_one), ↓reduceIte, mul_zero, zero_add, hm0,
            add_zero, Nat.succ_le_succ (Nat.zero_le m), hsub1]
          have := binomPMF_complement p hp m m le_rfl
          simpa using congrArg (ENNReal.ofReal p * ·) this
        · have h1c : 1 ≤ c := by omega
          have hcm' : c ≤ m := by omega
          have h1sub : 1 ≤ m + 1 - c := by omega
          have hsub1 : m + 1 - c - 1 = m - c := by omega
          have hsub2 : m + 1 - c = m - (c - 1) := by omega
          rw [if_pos h1sub, if_pos h1c, hsub1, hsub2, add_comm]
          rw [binomPMF_complement p hp m c hcm', binomPMF_complement p hp m (c - 1) (by omega)]

def queryMany {n : ℕ} (q : QueryPair n) : ℕ → SeqAlg n ℕ
  | 0 => SeqAlg.pure 0
  | m + 1 => (SeqAlg.query q).bind fun b =>
      (queryMany q m).map fun c => c + if b then 1 else 0

lemma haltProb_queryMany {n : ℕ} (q : QueryPair n) (P : AdmissibleMatrix n) :
    ∀ m t c, haltProb (queryMany q m) P t c =
      if t = m then binomPMF (P.p q.1.1 q.1.2) (P.prob_mem q.1.1 q.1.2 q.2) m c else 0
  | 0, t, c => by
      dsimp only [queryMany, binomPMF]
      rw [haltProb_pure]
      by_cases ht : t = 0 <;> by_cases hc : c = 0 <;> simp [ht, hc]
  | m + 1, t, c => by
      dsimp only [queryMany, binomPMF]
      rw [haltProb_bind]
      have hq : ∀ t₁ ∈ Finset.range (t + 1),
          (∑' b : Bool, haltProb (SeqAlg.query q) P t₁ b *
            haltProb ((queryMany q m).map fun k => k + if b then 1 else 0) P (t - t₁) c) =
          if t₁ = 1 then
            ∑' b : Bool, oraclePMF P q b *
              haltProb ((queryMany q m).map fun k => k + if b then 1 else 0) P (t - 1) c
          else 0 := by
        intro t₁ _
        by_cases ht1 : t₁ = 1
        · subst ht1
          rw [if_pos rfl]
          refine tsum_congr fun b => by rw [haltProb_query, if_pos rfl]
        · rw [if_neg ht1]
          refine ENNReal.tsum_eq_zero.mpr fun b => by rw [haltProb_query, if_neg ht1, zero_mul]
      rw [Finset.sum_congr rfl hq]
      cases t with
      | zero =>
          simp
      | succ t =>
          rw [Finset.sum_ite_eq' (Finset.range (t + 2)) 1]
          rw [if_pos (Finset.mem_range.mpr (by omega)), Nat.add_sub_cancel]
          rw [PMF.bind_apply]
          by_cases htm : t = m
          · subst htm
            rw [if_pos rfl]
            refine tsum_congr fun b => ?_
            rw [oraclePMF_eq_bernPMF]
            congr 1
            rw [haltProb_map, PMF.map_apply]
            refine tsum_congr fun k => ?_
            rw [haltProb_queryMany q P t t k, if_pos rfl]
          · have hne : t + 1 ≠ m + 1 := by omega
            rw [if_neg hne]
            refine ENNReal.tsum_eq_zero.mpr fun b => ?_
            have hz : haltProb ((queryMany q m).map fun k => k + if b then 1 else 0) P t c = 0 := by
              rw [haltProb_map]
              refine ENNReal.tsum_eq_zero.mpr fun k => ?_
              rw [haltProb_queryMany q P m t k, if_neg htm]
              simp
            rw [hz, mul_zero]

-- Elementary Hoeffding's Inequality for Binomial(m, p)

lemma bernoulli_mgf_le {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp only [zero_mul, sub_zero, mul_zero, Real.exp_zero, one_mul, zero_add]
    exact Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · simp only [sub_self, mul_zero, Real.exp_zero, one_mul, zero_mul, add_zero]
    exact Real.one_le_exp (by positivity)
  let D : ℝ → ℝ := fun x => 1 - p + p * Real.exp x
  have hD_pos : ∀ x : ℝ, 0 < D x := fun x => by
    have : 0 < p * Real.exp x := mul_pos hp_pos (Real.exp_pos x)
    linarith
  let g : ℝ → ℝ := fun x => x ^ 2 / 8 + x * p - Real.log (D x)
  let g' : ℝ → ℝ := fun x => x / 4 + p - (p * Real.exp x) / D x
  have hD_deriv : ∀ x : ℝ, HasDerivAt D (p * Real.exp x) x := fun x => by
    have h1 : HasDerivAt (fun y => p * Real.exp y) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    simpa [D] using h1.const_add (1 - p)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x => by
    have h1 : HasDerivAt (fun y => y ^ 2 / 8) (x / 4) x := by
      have := (hasDerivAt_pow 2 x).div_const 8
      convert this using 1; ring
    have h2 : HasDerivAt (fun y => y * p) p x := by
      simpa using (hasDerivAt_id x).mul_const p
    have h3 : HasDerivAt (fun y => Real.log (D y)) ((p * Real.exp x) / D x) x :=
      (hD_deriv x).log (hD_pos x).ne'
    exact (h1.add h2).sub h3
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g'
      (1 / 4 - ((p * Real.exp x) / D x) * (1 - (p * Real.exp x) / D x)) x := fun x => by
    have h1 : HasDerivAt (fun y => y / 4 + p) (1 / 4) x := by
      have := ((hasDerivAt_id x).div_const 4).add_const p
      simpa using this
    have hnum : HasDerivAt (fun y => p * Real.exp y) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hq : HasDerivAt (fun y => (p * Real.exp y) / D y)
        (((p * Real.exp x) * D x - (p * Real.exp x) * (p * Real.exp x)) / (D x) ^ 2) x :=
      hnum.div (hD_deriv x) (hD_pos x).ne'
    have heq : ((p * Real.exp x) * D x - (p * Real.exp x) * (p * Real.exp x)) / (D x) ^ 2 =
        ((p * Real.exp x) / D x) * (1 - (p * Real.exp x) / D x) := by
      have hne := (hD_pos x).ne'
      field_simp [hne]
    rw [heq] at hq
    exact h1.sub hq
  have hg'_mono : Monotone g' := by
    refine monotone_of_deriv_nonneg (fun x => (hg'_deriv x).differentiableAt) fun x => ?_
    rw [(hg'_deriv x).deriv]
    set u := (p * Real.exp x) / D x
    nlinarith [sq_nonneg (u - 1 / 2)]
  have hg'_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g' x := fun x hx => by
    have h0 : g' 0 = 0 := by simp [g', D]
    rw [← h0]
    exact hg'_mono hx
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hg_deriv x).differentiableAt.continuousAt).continuousOn
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hg_deriv x).deriv]
    exact hg'_nonneg x (interior_subset hx)
  have hg0 : g 0 = 0 := by simp [g, D]
  have hgt : 0 ≤ g t := by
    rw [← hg0]
    exact hg_mono (Set.left_mem_Ici) ht ht
  have hlog_le : Real.log (D t) ≤ t ^ 2 / 8 + t * p := by
    dsimp only [g] at hgt; linarith
  have hexp_le : D t ≤ Real.exp (t ^ 2 / 8 + t * p) := by
    rw [← Real.exp_log (hD_pos t)]
    exact Real.exp_le_exp.mpr hlog_le
  have hmul := mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos (-t * p)).le
  calc p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p)
      = Real.exp (-t * p) * D t := by
        dsimp only [D]
        rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-t * p)) p, mul_assoc, ← Real.exp_add]
        have h1 : -t * p + t = t * (1 - p) := by ring
        rw [h1, mul_comm (Real.exp (-t * p)) (1 - p), add_comm]
    _ ≤ Real.exp (-t * p) * Real.exp (t ^ 2 / 8 + t * p) := hmul
    _ = Real.exp (t ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring

lemma binom_mgf_le (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∀ m : ℕ, (∑ c ∈ Finset.range (m + 1),
        (binomPMF p hp m c).toReal * Real.exp (t * ((c : ℝ) - (m : ℝ) * p))) ≤
      Real.exp ((m : ℝ) * t ^ 2 / 8)
  | 0 => by simp [binomPMF]
  | m + 1 => by
      have hterm : ∀ c ∈ Finset.range (m + 2),
          (binomPMF p hp (m + 1) c).toReal * Real.exp (t * ((c : ℝ) - ((m + 1 : ℕ) : ℝ) * p)) =
          p * Real.exp (t * (1 - p)) *
            (if 1 ≤ c then (binomPMF p hp m (c - 1)).toReal * Real.exp (t * (((c - 1 : ℕ) : ℝ) - (m : ℝ) * p))
             else 0) +
          (1 - p) * Real.exp (-t * p) *
            ((binomPMF p hp m c).toReal * Real.exp (t * ((c : ℝ) - (m : ℝ) * p))) := by
        intro c _
        rw [binomPMF_succ_apply]
        have hfin1 : ENNReal.ofReal p * (if 1 ≤ c then binomPMF p hp m (c - 1) else 0) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])
        have hfin2 : ENNReal.ofReal (1 - p) * binomPMF p hp m c ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)
        rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), add_mul]
        congr 1
        · split_ifs with hc
          · have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by rw [Nat.cast_sub hc, Nat.cast_one]
            rw [hcast]
            have hexp : Real.exp (t * ((c : ℝ) - ((m + 1 : ℕ) : ℝ) * p)) =
                Real.exp (t * (1 - p)) * Real.exp (t * ((c : ℝ) - 1 - (m : ℝ) * p)) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            rw [hexp]; ring
          · simp
        · have hexp : Real.exp (t * ((c : ℝ) - ((m + 1 : ℕ) : ℝ) * p)) =
              Real.exp (-t * p) * Real.exp (t * ((c : ℝ) - (m : ℝ) * p)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [hexp]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hshift : (∑ c ∈ Finset.range (m + 2),
          if 1 ≤ c then (binomPMF p hp m (c - 1)).toReal *
            Real.exp (t * (((c - 1 : ℕ) : ℝ) - (m : ℝ) * p)) else 0) =
          ∑ c ∈ Finset.range (m + 1),
            (binomPMF p hp m c).toReal * Real.exp (t * ((c : ℝ) - (m : ℝ) * p)) := by
        rw [Finset.sum_range_succ']
        simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k _ => by simp
      have hdrop : (∑ c ∈ Finset.range (m + 2),
          (binomPMF p hp m c).toReal * Real.exp (t * ((c : ℝ) - (m : ℝ) * p))) =
          ∑ c ∈ Finset.range (m + 1),
            (binomPMF p hp m c).toReal * Real.exp (t * ((c : ℝ) - (m : ℝ) * p)) := by
        rw [Finset.sum_range_succ, binomPMF_eq_zero_of_gt p hp m (m + 1) (Nat.lt_succ_self m)]
        simp
      rw [hshift, hdrop, ← add_mul]
      have ih := binom_mgf_le p hp ht m
      have hsum_nonneg : 0 ≤ ∑ c ∈ Finset.range (m + 1),
          (binomPMF p hp m c).toReal * Real.exp (t * ((c : ℝ) - (m : ℝ) * p)) :=
        Finset.sum_nonneg fun c _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
      have hbern := bernoulli_mgf_le hp.1 hp.2 ht
      have hbern_nonneg : 0 ≤ p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) :=
        add_nonneg (mul_nonneg hp.1 (Real.exp_pos _).le) (mul_nonneg (sub_nonneg.mpr hp.2) (Real.exp_pos _).le)
      calc (p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p)) *
              (∑ c ∈ Finset.range (m + 1),
                (binomPMF p hp m c).toReal * Real.exp (t * ((c : ℝ) - (m : ℝ) * p)))
          ≤ Real.exp (t ^ 2 / 8) * Real.exp ((m : ℝ) * t ^ 2 / 8) :=
            mul_le_mul hbern ih hsum_nonneg (Real.exp_pos _).le
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * t ^ 2 / 8) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring

lemma binom_upper_hoeffding (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (m : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (∑' c : ℕ, if (m : ℝ) * (p + η) ≤ (c : ℝ) then binomPMF p hp m c else 0) ≤
      ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * η ^ 2)) := by
  have hsum_eq : (∑' c : ℕ, if (m : ℝ) * (p + η) ≤ (c : ℝ) then binomPMF p hp m c else 0) =
      ∑ c ∈ Finset.range (m + 1), if (m : ℝ) * (p + η) ≤ (c : ℝ) then binomPMF p hp m c else 0 := by
    refine tsum_eq_sum fun c hc => ?_
    have hgt : m < c := by have := Finset.mem_range.not.mp hc; omega
    simp [binomPMF_eq_zero_of_gt p hp m c hgt]
  rw [hsum_eq]
  have hreal : (∑ c ∈ Finset.range (m + 1),
      if (m : ℝ) * (p + η) ≤ (c : ℝ) then (binomPMF p hp m c).toReal else 0) ≤
      Real.exp (-2 * (m : ℝ) * η ^ 2) := by
    set t : ℝ := 4 * η
    have ht : 0 ≤ t := by linarith
    have hmarkov : Real.exp (4 * (m : ℝ) * η ^ 2) *
        (∑ c ∈ Finset.range (m + 1),
          if (m : ℝ) * (p + η) ≤ (c : ℝ) then (binomPMF p hp m c).toReal else 0) ≤
        ∑ c ∈ Finset.range (m + 1),
          (binomPMF p hp m c).toReal * Real.exp (t * ((c : ℝ) - (m : ℝ) * p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      split_ifs with hle
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
        have : (m : ℝ) * η ≤ (c : ℝ) - (m : ℝ) * p := by linarith
        nlinarith
      · rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
    have hmgf := binom_mgf_le p hp ht m
    have hcomb : Real.exp (4 * (m : ℝ) * η ^ 2) *
        (∑ c ∈ Finset.range (m + 1),
          if (m : ℝ) * (p + η) ≤ (c : ℝ) then (binomPMF p hp m c).toReal else 0) ≤
        Real.exp (2 * (m : ℝ) * η ^ 2) := by
      calc _ ≤ Real.exp ((m : ℝ) * t ^ 2 / 8) := hmarkov.trans hmgf
        _ = Real.exp (2 * (m : ℝ) * η ^ 2) := by congr 1; dsimp only [t]; ring
    have hpos := Real.exp_pos (4 * (m : ℝ) * η ^ 2)
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-4 * (m : ℝ) * η ^ 2)).le
    calc (∑ c ∈ Finset.range (m + 1),
            if (m : ℝ) * (p + η) ≤ (c : ℝ) then (binomPMF p hp m c).toReal else 0)
        = Real.exp (-4 * (m : ℝ) * η ^ 2) * (Real.exp (4 * (m : ℝ) * η ^ 2) *
            ∑ c ∈ Finset.range (m + 1),
              if (m : ℝ) * (p + η) ≤ (c : ℝ) then (binomPMF p hp m c).toReal else 0) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-4 * (m : ℝ) * η ^ 2) * Real.exp (2 * (m : ℝ) * η ^ 2) := hmul
      _ = Real.exp (-2 * (m : ℝ) * η ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hcast : (∑ c ∈ Finset.range (m + 1),
      if (m : ℝ) * (p + η) ≤ (c : ℝ) then binomPMF p hp m c else 0) =
      ENNReal.ofReal (∑ c ∈ Finset.range (m + 1),
        if (m : ℝ) * (p + η) ≤ (c : ℝ) then (binomPMF p hp m c).toReal else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
      · simp
    · intro c _; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  rw [hcast]
  exact ENNReal.ofReal_le_ofReal hreal

lemma binom_lower_hoeffding (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (m : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (∑' c : ℕ, if (c : ℝ) ≤ (m : ℝ) * (p - η) then binomPMF p hp m c else 0) ≤
      ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * η ^ 2)) := by
  have hp' : 0 ≤ 1 - p ∧ 1 - p ≤ 1 := ⟨by linarith, by linarith⟩
  have hup := binom_upper_hoeffding (1 - p) hp' m hη
  have heq : (∑' c : ℕ, if (c : ℝ) ≤ (m : ℝ) * (p - η) then binomPMF p hp m c else 0) =
      ∑' d : ℕ, if (m : ℝ) * ((1 - p) + η) ≤ (d : ℝ) then binomPMF (1 - p) hp' m d else 0 := by
    rw [tsum_eq_sum (s := Finset.range (m + 1)), tsum_eq_sum (s := Finset.range (m + 1))]
    · refine Finset.sum_bij (fun c _ => m - c) ?_ ?_ ?_ ?_
      · intro c hc; dsimp only; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hc; omega)
      · intro c₁ hc₁ c₂ hc₂ heq
        dsimp only at heq
        have h1 := Finset.mem_range.mp hc₁
        have h2 := Finset.mem_range.mp hc₂
        omega
      · intro d hd
        have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        exact ⟨m - d, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro c hc
        have hcm : c ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
        have hcast : ((m - c : ℕ) : ℝ) = (m : ℝ) - (c : ℝ) := Nat.cast_sub hcm
        rw [← binomPMF_complement p hp m c hcm, hcast]
        have hiff : (c : ℝ) ≤ (m : ℝ) * (p - η) ↔ (m : ℝ) * ((1 - p) + η) ≤ (m : ℝ) - (c : ℝ) := by
          constructor <;> intro h <;> linarith
        by_cases h : (c : ℝ) ≤ (m : ℝ) * (p - η)
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    · intro d hd
      have hgt : m < d := by have := Finset.mem_range.not.mp hd; omega
      simp [binomPMF_eq_zero_of_gt _ _ m d hgt]
    · intro c hc
      have hgt : m < c := by have := Finset.mem_range.not.mp hc; omega
      simp [binomPMF_eq_zero_of_gt _ _ m c hgt]
  rw [heq]
  exact hup

lemma binom_twosided_hoeffding (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (m : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (∑' c : ℕ, if (m : ℝ) * η ≤ |(c : ℝ) - (m : ℝ) * p| then binomPMF p hp m c else 0) ≤
      ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * η ^ 2)) := by
  have hle : (∑' c : ℕ, if (m : ℝ) * η ≤ |(c : ℝ) - (m : ℝ) * p| then binomPMF p hp m c else 0) ≤
      (∑' c : ℕ, if (m : ℝ) * (p + η) ≤ (c : ℝ) then binomPMF p hp m c else 0) +
      (∑' c : ℕ, if (c : ℝ) ≤ (m : ℝ) * (p - η) then binomPMF p hp m c else 0) := by
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun c => ?_
    by_cases habs : (m : ℝ) * η ≤ |(c : ℝ) - (m : ℝ) * p|
    · rw [if_pos habs]
      rcases le_abs.mp habs with h1 | h2
      · have hup : (m : ℝ) * (p + η) ≤ (c : ℝ) := by linarith
        rw [if_pos hup]; exact le_self_add
      · have hlo : (c : ℝ) ≤ (m : ℝ) * (p - η) := by linarith
        rw [if_pos hlo]; exact le_add_self
    · rw [if_neg habs]; exact zero_le _
  calc _ ≤ ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * η ^ 2)) +
            ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * η ^ 2)) :=
          hle.trans (add_le_add (binom_upper_hoeffding p hp m hη) (binom_lower_hoeffding p hp m hη))
    _ = ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * η ^ 2)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

-- Section 5E: queryList, queryListPMF, Union Bound, Markov Bound, and sampleAndQueryListProd

def queryList {n : ℕ} {α : Type} [DecidableEq α]
    (q : α → QueryPair n) (m : ℕ) : List α → SeqAlg n (α → ℕ)
  | [] => SeqAlg.pure (fun _ => 0)
  | x :: xs => (queryMany (q x) m).bind fun c =>
      (queryList q m xs).map fun f y => if y = x then c else f y

def queryListPMF {n : ℕ} {α : Type} [DecidableEq α]
    (P : AdmissibleMatrix n) (q : α → QueryPair n) (m : ℕ) : List α → PMF (α → ℕ)
  | [] => PMF.pure (fun _ => 0)
  | x :: xs => (binomPMF (P.p (q x).1.1 (q x).1.2) (P.prob_mem _ _ (q x).2) m).bind fun c =>
      (queryListPMF P q m xs).map fun f y => if y = x then c else f y

lemma haltProb_queryList {n : ℕ} {α : Type} [DecidableEq α]
    (q : α → QueryPair n) (m : ℕ) (P : AdmissibleMatrix n) :
    ∀ (L : List α) (t : ℕ) (f : α → ℕ),
      haltProb (queryList q m L) P t f =
        if t = L.length * m then queryListPMF P q m L f else 0
  | [], t, f => by
      dsimp only [queryList, queryListPMF, List.length_nil]
      rw [haltProb_pure, zero_mul]
      by_cases ht : t = 0 <;> by_cases hf : f = (fun _ => 0) <;> simp [ht, hf]
  | x :: xs, t, f => by
      dsimp only [queryList, queryListPMF, List.length_cons]
      rw [haltProb_bind]
      have hterm : ∀ t₁ ∈ Finset.range (t + 1),
          (∑' c : ℕ, haltProb (queryMany (q x) m) P t₁ c *
            haltProb ((queryList q m xs).map fun g y => if y = x then c else g y) P (t - t₁) f) =
          if t₁ = m then
            ∑' c : ℕ, binomPMF (P.p (q x).1.1 (q x).1.2) (P.prob_mem _ _ (q x).2) m c *
              haltProb ((queryList q m xs).map fun g y => if y = x then c else g y) P (t - m) f
          else 0 := by
        intro t₁ _
        by_cases ht1 : t₁ = m
        · subst ht1; rw [if_pos rfl]
          refine tsum_congr fun c => by rw [haltProb_queryMany, if_pos rfl]
        · rw [if_neg ht1]
          refine ENNReal.tsum_eq_zero.mpr fun c => by rw [haltProb_queryMany, if_neg ht1, zero_mul]
      rw [Finset.sum_congr rfl hterm]
      by_cases hm_le : m ≤ t
      · rw [Finset.sum_ite_eq' (Finset.range (t + 1)) m, if_pos (Finset.mem_range.mpr (by omega))]
        by_cases ht : t = (xs.length + 1) * m
        · rw [if_pos ht, PMF.bind_apply]
          have hsub : t - m = xs.length * m := by
            have : (xs.length + 1) * m = xs.length * m + m := by ring
            omega
          refine tsum_congr fun c => ?_
          congr 1
          rw [haltProb_map, PMF.map_apply]
          refine tsum_congr fun g => ?_
          rw [haltProb_queryList q m P xs (t - m) g, if_pos hsub]
        · rw [if_neg ht]
          have hsub : t - m ≠ xs.length * m := by
            have : (xs.length + 1) * m = xs.length * m + m := by ring
            omega
          refine ENNReal.tsum_eq_zero.mpr fun c => ?_
          have hz : haltProb ((queryList q m xs).map fun g y => if y = x then c else g y) P (t - m) f = 0 := by
            rw [haltProb_map]
            refine ENNReal.tsum_eq_zero.mpr fun g => ?_
            rw [haltProb_queryList q m P xs (t - m) g, if_neg hsub]
            simp
          rw [hz, mul_zero]
      · have hne : t ≠ (xs.length + 1) * m := by
          have : m ≤ (xs.length + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos _)
          omega
        rw [Finset.sum_ite_eq' (Finset.range (t + 1)) m, if_neg (by simp; omega), if_neg hne]

lemma queryListPMF_marginal {n : ℕ} {α : Type} [DecidableEq α]
    (P : AdmissibleMatrix n) (q : α → QueryPair n) (m : ℕ)
    (Bad : ℕ → Prop) :
    ∀ (L : List α), L.Nodup → ∀ x ∈ L,
      (∑' f : α → ℕ, if Bad (f x) then queryListPMF P q m L f else 0) =
        ∑' c : ℕ, if Bad c then binomPMF (P.p (q x).1.1 (q x).1.2) (P.prob_mem _ _ (q x).2) m c else 0
  | [], _, x, hx => absurd hx List.not_mem_nil
  | y :: ys, hnd, x, hx => by
      rw [List.nodup_cons] at hnd
      dsimp only [queryListPMF]
      have hbind : ∀ f : α → ℕ,
          (if Bad (f x) then
            ((binomPMF (P.p (q y).1.1 (q y).1.2) (P.prob_mem _ _ (q y).2) m).bind fun c =>
              (queryListPMF P q m ys).map fun g z => if z = y then c else g z) f
           else 0) =
          ∑' c : ℕ, binomPMF (P.p (q y).1.1 (q y).1.2) (P.prob_mem _ _ (q y).2) m c *
            ∑' g : α → ℕ, if f = (fun z => if z = y then c else g z) ∧ Bad (f x) then
              queryListPMF P q m ys g else 0 := by
        intro f
        rw [PMF.bind_apply]
        by_cases hB : Bad (f x)
        · rw [if_pos hB]
          refine tsum_congr fun c => ?_
          congr 1
          rw [PMF.map_apply]
          refine tsum_congr fun g => by simp [hB]
        · rw [if_neg hB]
          symm
          refine ENNReal.tsum_eq_zero.mpr fun c => ?_
          simp [hB]
      simp_rw [hbind]
      rw [ENNReal.tsum_comm]
      have hinner : ∀ c : ℕ, (∑' f : α → ℕ,
          binomPMF (P.p (q y).1.1 (q y).1.2) (P.prob_mem _ _ (q y).2) m c *
            ∑' g : α → ℕ, if f = (fun z => if z = y then c else g z) ∧ Bad (f x) then
              queryListPMF P q m ys g else 0) =
          binomPMF (P.p (q y).1.1 (q y).1.2) (P.prob_mem _ _ (q y).2) m c *
            ∑' g : α → ℕ, if Bad (if x = y then c else g x) then queryListPMF P q m ys g else 0 := by
        intro c
        rw [ENNReal.tsum_mul_left]
        congr 1
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun g => ?_
        rw [tsum_eq_single (fun z => if z = y then c else g z)]
        · simp
        · intro f hne; simp [hne]
      simp_rw [hinner]
      rcases List.mem_cons.mp hx with rfl | hxs
      · refine tsum_congr fun c => ?_
        simp only [↓reduceIte]
        by_cases hB : Bad c
        · simp only [if_pos hB, (queryListPMF P q m ys).tsum_coe, mul_one]
        · simp [hB]
      · have hxy : x ≠ y := fun heq => hnd.1 (heq ▸ hxs)
        simp only [if_neg hxy]
        rw [ENNReal.tsum_mul_right, (binomPMF _ _ m).tsum_coe, one_mul]
        exact queryListPMF_marginal P q m Bad ys hnd.2 x hxs

lemma queryListPMF_union_bound {n : ℕ} {α : Type} [DecidableEq α]
    (P : AdmissibleMatrix n) (q : α → QueryPair n) (m : ℕ)
    (L : List α) (hnd : L.Nodup) (T : Finset α) (hTL : ∀ x ∈ T, x ∈ L)
    (Bad : α → ℕ → Prop) :
    (∑' f : α → ℕ, if ∃ x ∈ T, Bad x (f x) then queryListPMF P q m L f else 0) ≤
      ∑ x ∈ T, ∑' c : ℕ,
        if Bad x c then binomPMF (P.p (q x).1.1 (q x).1.2) (P.prob_mem _ _ (q x).2) m c else 0 := by
  calc (∑' f : α → ℕ, if ∃ x ∈ T, Bad x (f x) then queryListPMF P q m L f else 0)
      ≤ ∑' f : α → ℕ, ∑ x ∈ T, if Bad x (f x) then queryListPMF P q m L f else 0 := by
        refine ENNReal.tsum_le_tsum fun f => ?_
        split_ifs with hex
        · rcases hex with ⟨x₀, hx₀, hB⟩
          calc queryListPMF P q m L f
              = (if Bad x₀ (f x₀) then queryListPMF P q m L f else 0) := by rw [if_pos hB]
            _ ≤ ∑ x ∈ T, if Bad x (f x) then queryListPMF P q m L f else 0 :=
                Finset.single_le_sum (f := fun x => if Bad x (f x) then queryListPMF P q m L f else 0)
                  (fun _ _ => zero_le _) hx₀
        · exact zero_le _
    _ = ∑ x ∈ T, ∑' f : α → ℕ, if Bad x (f x) then queryListPMF P q m L f else 0 :=
        ennreal_tsum_finsetSum T _
    _ = _ := Finset.sum_congr rfl fun x hx => queryListPMF_marginal P q m (Bad x) L hnd x (hTL x hx)

lemma queryListPMF_markov_bound {n : ℕ} {α : Type} [DecidableEq α]
    (P : AdmissibleMatrix n) (q : α → QueryPair n) (m : ℕ)
    (L : List α) (hnd : L.Nodup) (T : Finset α) (hTL : ∀ x ∈ T, x ∈ L)
    (Bad : α → ℕ → Prop) (K : ℝ) :
    ENNReal.ofReal K *
        (∑' f : α → ℕ,
          if K ≤ ((T.filter (fun x => Bad x (f x))).card : ℝ) then queryListPMF P q m L f else 0) ≤
      ∑ x ∈ T, ∑' c : ℕ,
        if Bad x c then binomPMF (P.p (q x).1.1 (q x).1.2) (P.prob_mem _ _ (q x).2) m c else 0 := by
  rw [← ENNReal.tsum_mul_left]
  calc (∑' f : α → ℕ, ENNReal.ofReal K *
          (if K ≤ ((T.filter (fun x => Bad x (f x))).card : ℝ) then queryListPMF P q m L f else 0))
      ≤ ∑' f : α → ℕ, ∑ x ∈ T, if Bad x (f x) then queryListPMF P q m L f else 0 := by
        refine ENNReal.tsum_le_tsum fun f => ?_
        split_ifs with hle
        · have hcard : ENNReal.ofReal K ≤ ((T.filter (fun x => Bad x (f x))).card : ℝ≥0∞) := by
            calc ENNReal.ofReal K ≤ ENNReal.ofReal ((T.filter (fun x => Bad x (f x))).card : ℝ) :=
                  ENNReal.ofReal_le_ofReal hle
              _ = ((T.filter (fun x => Bad x (f x))).card : ℝ≥0∞) := ENNReal.ofReal_natCast _
          calc ENNReal.ofReal K * queryListPMF P q m L f
              ≤ ((T.filter (fun x => Bad x (f x))).card : ℝ≥0∞) * queryListPMF P q m L f :=
                mul_le_mul_right' hcard _
            _ = ∑ x ∈ T, if Bad x (f x) then queryListPMF P q m L f else 0 := by
                rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        · simp
    _ = ∑ x ∈ T, ∑' f : α → ℕ, if Bad x (f x) then queryListPMF P q m L f else 0 :=
        ennreal_tsum_finsetSum T _
    _ = _ := Finset.sum_congr rfl fun x hx => queryListPMF_marginal P q m (Bad x) L hnd x (hTL x hx)

def GoodSub.ofQueryList {n : ℕ} {α : Type} [DecidableEq α]
    (q : α → QueryPair n) (m : ℕ) (L : List α) (P : AdmissibleMatrix n)
    (Good : (α → ℕ) → Prop) : GoodSub (queryList q m L) P where
  val p := if p.1 = L.length * m ∧ Good p.2 then queryListPMF P q m L p.2 else 0
  dom t f := by
    rw [haltProb_queryList]
    by_cases ht : t = L.length * m
    · by_cases hG : Good f <;> simp [ht, hG]
    · simp [ht]

lemma GoodSub.ofQueryList_mass_ge {n : ℕ} {α : Type} [DecidableEq α]
    (q : α → QueryPair n) (m : ℕ) (L : List α) (P : AdmissibleMatrix n)
    (Good : (α → ℕ) → Prop) {δ : ℝ≥0∞}
    (hbad : (∑' f : α → ℕ, if ¬ Good f then queryListPMF P q m L f else 0) ≤ δ) :
    1 ≤ (GoodSub.ofQueryList q m L P Good).mass + δ := by
  have hm : (GoodSub.ofQueryList q m L P Good).mass =
      ∑' f : α → ℕ, if Good f then queryListPMF P q m L f else 0 := by
    rw [GoodSub.mass_eq_tsum, tsum_eq_single (L.length * m)]
    · refine tsum_congr fun f => by simp [GoodSub.ofQueryList]
    · intro t ht; refine ENNReal.tsum_eq_zero.mpr fun f => by simp [GoodSub.ofQueryList, ht]
  rw [hm]
  have h1 : (∑' f : α → ℕ, if Good f then queryListPMF P q m L f else 0) +
      (∑' f : α → ℕ, if ¬ Good f then queryListPMF P q m L f else 0) = 1 := by
    rw [← ENNReal.tsum_add]
    have hsplit : (∑' f : α → ℕ,
        ((if Good f then queryListPMF P q m L f else 0) +
         (if ¬ Good f then queryListPMF P q m L f else 0))) =
        ∑' f : α → ℕ, queryListPMF P q m L f :=
      tsum_congr fun f => by by_cases hG : Good f <;> simp [hG]
    rw [hsplit]
    exact (queryListPMF P q m L).tsum_coe
  rw [← h1]
  exact add_le_add_left hbad _

lemma GoodSub.ofQueryList_cost_le {n : ℕ} {α : Type} [DecidableEq α]
    (q : α → QueryPair n) (m : ℕ) (L : List α) (P : AdmissibleMatrix n)
    (Good : (α → ℕ) → Prop) :
    (GoodSub.ofQueryList q m L P Good).cost ≤ ((L.length * m : ℕ) : ℝ≥0∞) := by
  rw [GoodSub.cost_eq_tsum, tsum_eq_single (L.length * m)]
  · calc (∑' f : α → ℕ, ((L.length * m : ℕ) : ℝ≥0∞) *
            (GoodSub.ofQueryList q m L P Good).val (L.length * m, f))
        = ((L.length * m : ℕ) : ℝ≥0∞) *
            ∑' f : α → ℕ, (GoodSub.ofQueryList q m L P Good).val (L.length * m, f) :=
          ENNReal.tsum_mul_left
      _ ≤ ((L.length * m : ℕ) : ℝ≥0∞) * ∑' f : α → ℕ, queryListPMF P q m L f := by
          refine mul_le_mul_left' (ENNReal.tsum_le_tsum fun f => ?_) _
          dsimp only [GoodSub.ofQueryList]
          split_ifs <;> [exact le_rfl; exact zero_le _]
      _ = ((L.length * m : ℕ) : ℝ≥0∞) := by rw [(queryListPMF P q m L).tsum_coe, mul_one]
  · intro t ht
    refine ENNReal.tsum_eq_zero.mpr fun f => by simp [GoodSub.ofQueryList, ht]

-- Productive algorithm combining pivot sampling + non-empty queryList

def sampleAndQueryListProd {n : ℕ} {ι α : Type} [DecidableEq α]
    (d : PMF ι) (L : ι → List α) (hL : ∀ i, L i ≠ [])
    (q : ι → α → QueryPair n) (m : ℕ) (_hm : 1 ≤ m) : ProdAlg n (ι × (α → ℕ)) :=
  ProdAlg.ofSeqStep d (fun i => q i ((L i).head (hL i))) fun i b =>
    (queryMany (q i ((L i).head (hL i))) (m - 1)).bind fun c =>
      (queryList (q i) m (L i).tail).map fun f =>
        (i, fun y => if y = (L i).head (hL i) then c + (if b then 1 else 0) else f y)

lemma haltProb_sampleAndQueryListProd {n : ℕ} {ι α : Type} [DecidableEq α]
    (d : PMF ι) (L : ι → List α) (hL : ∀ i, L i ≠ [])
    (q : ι → α → QueryPair n) (m : ℕ) (hm : 1 ≤ m)
    (P : AdmissibleMatrix n) (t : ℕ) (out : ι × (α → ℕ)) :
    haltProb (sampleAndQueryListProd d L hL q m hm).toSeqAlg P t out =
      if t = (L out.1).length * m then d out.1 * queryListPMF P (q out.1) m (L out.1) out.2 else 0 := by
  rcases out with ⟨i₀, f₀⟩
  dsimp only [sampleAndQueryListProd]
  rw [haltProb_prodAlg_ofSeqStep, haltProb_bind]
  have h1 : ∀ t₁ ∈ Finset.range (t + 1),
      (∑' i : ι, haltProb (SeqAlg.sample d) P t₁ i *
        haltProb ((SeqAlg.query (q i ((L i).head (hL i)))).bind fun b =>
          (queryMany (q i ((L i).head (hL i))) (m - 1)).bind fun c =>
            (queryList (q i) m (L i).tail).map fun f =>
              (i, fun y => if y = (L i).head (hL i) then c + (if b then 1 else 0) else f y))
          P (t - t₁) (i₀, f₀)) =
      if t₁ = 0 then
        d i₀ * haltProb ((SeqAlg.query (q i₀ ((L i₀).head (hL i₀)))).bind fun b =>
          (queryMany (q i₀ ((L i₀).head (hL i₀))) (m - 1)).bind fun c =>
            (queryList (q i₀) m (L i₀).tail).map fun f =>
              (i₀, fun y => if y = (L i₀).head (hL i₀) then c + (if b then 1 else 0) else f y))
          P t (i₀, f₀)
      else 0 := by
    intro t₁ _
    by_cases ht1 : t₁ = 0
    · subst ht1
      rw [if_pos rfl, Nat.sub_zero, tsum_eq_single i₀]
      · rw [haltProb_sample, if_pos rfl]
      · intro i hne
        have hz : haltProb ((SeqAlg.query (q i ((L i).head (hL i)))).bind fun b =>
            (queryMany (q i ((L i).head (hL i))) (m - 1)).bind fun c =>
              (queryList (q i) m (L i).tail).map fun f =>
                (i, fun y => if y = (L i).head (hL i) then c + (if b then 1 else 0) else f y))
            P t (i₀, f₀) = 0 := by
          rw [haltProb_bind]
          refine Finset.sum_eq_zero fun t₂ _ => ENNReal.tsum_eq_zero.mpr fun b => ?_
          rw [haltProb_bind]
          have hz2 : (∑ t₃ ∈ Finset.range (t - t₂ + 1), ∑' c : ℕ,
              haltProb (queryMany (q i ((L i).head (hL i))) (m - 1)) P t₃ c *
                haltProb ((queryList (q i) m (L i).tail).map fun f =>
                  (i, fun y => if y = (L i).head (hL i) then c + (if b then 1 else 0) else f y))
                  P (t - t₂ - t₃) (i₀, f₀)) = 0 := by
            refine Finset.sum_eq_zero fun t₃ _ => ENNReal.tsum_eq_zero.mpr fun c => ?_
            rw [haltProb_map]
            refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun f => ?_)
            have hne' : (i₀, f₀) ≠ (i, fun y => if y = (L i).head (hL i) then c + (if b then 1 else 0) else f y) :=
              fun heq => hne (Prod.mk.inj heq).1.symm
            rw [if_neg hne']
          rw [hz2, mul_zero]
        rw [hz, mul_zero]
    · rw [if_neg ht1]
      refine ENNReal.tsum_eq_zero.mpr fun i => by rw [haltProb_sample, if_neg ht1, zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range (t + 1)) 0,
    if_pos (Finset.mem_range.mpr (Nat.succ_pos t))]
  -- Now match the remaining inner execution to queryListPMF P (q i₀) m (L i₀) f₀
  obtain ⟨x, xs, hLi⟩ := List.exists_cons_of_ne_nil (hL i₀)
  have hhead : (L i₀).head (hL i₀) = x := by simp [hLi]
  have htail : (L i₀).tail = xs := by simp [hLi]
  have hlen : (L i₀).length = xs.length + 1 := by simp [hLi]
  have hpmf : queryListPMF P (q i₀) m (L i₀) = queryListPMF P (q i₀) m (x :: xs) := by rw [hLi]
  simp only [hhead, htail, hlen, hpmf]
  have hm_eq : m = (m - 1) + 1 := by omega
  have hinner : haltProb ((SeqAlg.query (q i₀ x)).bind fun b =>
      (queryMany (q i₀ x) (m - 1)).bind fun c =>
        (queryList (q i₀) m xs).map fun f =>
          (i₀, fun y => if y = x then c + (if b then 1 else 0) else f y)) P t (i₀, f₀) =
      if t = (xs.length + 1) * m then queryListPMF P (q i₀) m (x :: xs) f₀ else 0 := by
    rw [haltProb_bind]
    have hq : ∀ t₁ ∈ Finset.range (t + 1),
        (∑' b : Bool, haltProb (SeqAlg.query (q i₀ x)) P t₁ b *
          haltProb ((queryMany (q i₀ x) (m - 1)).bind fun c =>
            (queryList (q i₀) m xs).map fun f =>
              (i₀, fun y => if y = x then c + (if b then 1 else 0) else f y)) P (t - t₁) (i₀, f₀)) =
        if t₁ = 1 then
          ∑' b : Bool, oraclePMF P (q i₀ x) b *
            haltProb ((queryMany (q i₀ x) (m - 1)).bind fun c =>
              (queryList (q i₀) m xs).map fun f =>
                (i₀, fun y => if y = x then c + (if b then 1 else 0) else f y)) P (t - 1) (i₀, f₀)
        else 0 := by
      intro t₁ _
      by_cases ht1 : t₁ = 1
      · subst ht1; rw [if_pos rfl]
        refine tsum_congr fun b => by rw [haltProb_query, if_pos rfl]
      · rw [if_neg ht1]
        refine ENNReal.tsum_eq_zero.mpr fun b => by rw [haltProb_query, if_neg ht1, zero_mul]
    rw [Finset.sum_congr rfl hq]
    by_cases ht_ge : 1 ≤ t
    · rw [Finset.sum_ite_eq' (Finset.range (t + 1)) 1, if_pos (Finset.mem_range.mpr (by omega))]
      have hmid : ∀ b : Bool,
          haltProb ((queryMany (q i₀ x) (m - 1)).bind fun c =>
            (queryList (q i₀) m xs).map fun f =>
              (i₀, fun y => if y = x then c + (if b then 1 else 0) else f y)) P (t - 1) (i₀, f₀) =
          if t = (xs.length + 1) * m then
            ∑' c : ℕ, binomPMF (P.p (q i₀ x).1.1 (q i₀ x).1.2) (P.prob_mem _ _ (q i₀ x).2) (m - 1) c *
              ((queryListPMF P (q i₀) m xs).map fun f y =>
                if y = x then c + (if b then 1 else 0) else f y) f₀
          else 0 := by
        intro b
        rw [haltProb_bind]
        have hm1 : ∀ t₂ ∈ Finset.range (t - 1 + 1),
            (∑' c : ℕ, haltProb (queryMany (q i₀ x) (m - 1)) P t₂ c *
              haltProb ((queryList (q i₀) m xs).map fun f =>
                (i₀, fun y => if y = x then c + (if b then 1 else 0) else f y)) P (t - 1 - t₂) (i₀, f₀)) =
            if t₂ = m - 1 then
              ∑' c : ℕ, binomPMF (P.p (q i₀ x).1.1 (q i₀ x).1.2) (P.prob_mem _ _ (q i₀ x).2) (m - 1) c *
                haltProb ((queryList (q i₀) m xs).map fun f =>
                  (i₀, fun y => if y = x then c + (if b then 1 else 0) else f y)) P (t - 1 - (m - 1)) (i₀, f₀)
            else 0 := by
          intro t₂ _
          by_cases ht2 : t₂ = m - 1
          · subst ht2; rw [if_pos rfl]
            refine tsum_congr fun c => by rw [haltProb_queryMany, if_pos rfl]
          · rw [if_neg ht2]
            refine ENNReal.tsum_eq_zero.mpr fun c => by rw [haltProb_queryMany, if_neg ht2, zero_mul]
        rw [Finset.sum_congr rfl hm1]
        by_cases hm_le : m - 1 ≤ t - 1
        · rw [Finset.sum_ite_eq' (Finset.range (t - 1 + 1)) (m - 1),
            if_pos (Finset.mem_range.mpr (by omega))]
          by_cases hteq : t = (xs.length + 1) * m
          · rw [if_pos hteq]
            have hrem : t - 1 - (m - 1) = xs.length * m := by
              have : (xs.length + 1) * m = xs.length * m + m := by ring
              omega
            refine tsum_congr fun c => ?_
            congr 1
            rw [haltProb_map, PMF.map_apply]
            refine tsum_congr fun f => ?_
            rw [haltProb_queryList, if_pos hrem]
            have hiff : (i₀, f₀) = (i₀, fun y => if y = x then c + (if b then 1 else 0) else f y) ↔
                f₀ = (fun y => if y = x then c + (if b then 1 else 0) else f y) := by simp
            by_cases h : f₀ = (fun y => if y = x then c + (if b then 1 else 0) else f y)
            · rw [if_pos (hiff.mpr h), if_pos h]
            · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
          · rw [if_neg hteq]
            have hrem : t - 1 - (m - 1) ≠ xs.length * m := by
              have : (xs.length + 1) * m = xs.length * m + m := by ring
              omega
            refine ENNReal.tsum_eq_zero.mpr fun c => ?_
            have hz : haltProb ((queryList (q i₀) m xs).map fun f =>
                (i₀, fun y => if y = x then c + (if b then 1 else 0) else f y))
                P (t - 1 - (m - 1)) (i₀, f₀) = 0 := by
              rw [haltProb_map]
              refine ENNReal.tsum_eq_zero.mpr fun f => ?_
              rw [haltProb_queryList, if_neg hrem]; simp
            rw [hz, mul_zero]
        · have hne : t ≠ (xs.length + 1) * m := by
            have : m ≤ (xs.length + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos _)
            omega
          rw [Finset.sum_ite_eq' (Finset.range (t - 1 + 1)) (m - 1),
            if_neg (by simp; omega), if_neg hne]
      simp_rw [hmid]
      by_cases hteq : t = (xs.length + 1) * m
      · rw [if_pos hteq]
        simp only [if_pos hteq]
        dsimp only [queryListPMF]
        conv_rhs => rw [hm_eq]
        dsimp only [binomPMF]
        rw [PMF.bind_bind, PMF.bind_apply]
        refine tsum_congr fun b => ?_
        rw [oraclePMF_eq_bernPMF]
        congr 1
        rw [PMF.bind_map, PMF.bind_apply]
        refine tsum_congr fun c => ?_
        dsimp only [Function.comp_def]
        congr 1
        rw [← hm_eq]
      · rw [if_neg hteq]
        simp [if_neg hteq]
    · have hne : t ≠ (xs.length + 1) * m := by
        have : 1 ≤ (xs.length + 1) * m := Nat.mul_pos (Nat.succ_pos _) hm
        omega
      rw [Finset.sum_ite_eq' (Finset.range (t + 1)) 1, if_neg (by simp; omega), if_neg hne]
  rw [hinner]
  split_ifs <;> simp

-- Section 5F: Elementary Series and Analytic Inequalities

lemma exp_one_gt_256 : (256 : ℝ) / 100 < Real.exp 1 := by
  have h1 : (9 : ℝ) / 8 ≤ Real.exp (1 / 8) := by
    have := Real.add_one_le_exp ((1 : ℝ) / 8)
    linarith
  have h2 : ((9 : ℝ) / 8) ^ 8 ≤ (Real.exp (1 / 8)) ^ 8 :=
    pow_le_pow_left₀ (by positivity) h1 8
  have h3 : (Real.exp (1 / 8)) ^ 8 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h3] at h2
  have h4 : (256 : ℝ) / 100 < ((9 : ℝ) / 8) ^ 8 := by norm_num
  linarith

lemma exp_one_lt_281 : Real.exp 1 < (281 : ℝ) / 100 := by
  have h1 : (15 : ℝ) / 16 ≤ Real.exp (-(1 : ℝ) / 16) := by
    have := Real.add_one_le_exp (-(1 : ℝ) / 16)
    linarith
  have h2 : Real.exp ((1 : ℝ) / 16) ≤ 16 / 15 := by
    have hinv : Real.exp ((1 : ℝ) / 16) = (Real.exp (-(1 : ℝ) / 16))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 15 / 16) h1
    linarith
  have h3 : (Real.exp ((1 : ℝ) / 16)) ^ 16 ≤ ((16 : ℝ) / 15) ^ 16 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 16
  have h4 : (Real.exp ((1 : ℝ) / 16)) ^ 16 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h4] at h3
  have h5 : ((16 : ℝ) / 15) ^ 16 < (281 : ℝ) / 100 := by norm_num
  linarith

lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have h2 := exp_one_lt_281
  have h0 := (Real.exp_pos 1).le
  nlinarith

lemma log_two_gt_two_thirds : (2 : ℝ) / 3 < Real.log 2 := by
  have h : Real.exp (2 / 3) < 2 := by
    have hpow : (Real.exp (2 / 3)) ^ 3 < (2 : ℝ) ^ 3 := by
      have heq : (Real.exp (2 / 3)) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [heq]; norm_num; exact exp_two_lt_eight
    nlinarith [Real.exp_pos (2 / 3), sq_nonneg (Real.exp (2 / 3) - 2)]
  calc (2 : ℝ) / 3 = Real.log (Real.exp (2 / 3)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) h

lemma log_two_lt_one : Real.log 2 < 1 := by
  have h : (2 : ℝ) < Real.exp 1 := by linarith [exp_one_gt_256]
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h
    _ = 1 := Real.log_exp 1

lemma exp_three_lt_32 : Real.exp 3 < 32 := by
  have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have hlt : (Real.exp 1) ^ 3 < ((281 : ℝ) / 100) ^ 3 :=
    pow_lt_pow_left₀ exp_one_lt_281 (Real.exp_pos 1).le (by norm_num)
  linarith [show ((281 : ℝ) / 100) ^ 3 < 32 by norm_num]

lemma exp_five_lt_256 : Real.exp 5 < 256 := by
  have h1 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have hlt : (Real.exp 1) ^ 5 < ((281 : ℝ) / 100) ^ 5 :=
    pow_lt_pow_left₀ exp_one_lt_281 (Real.exp_pos 1).le (by norm_num)
  linarith [show ((281 : ℝ) / 100) ^ 5 < 256 by norm_num]

lemma exp_six_lt_2048 : Real.exp 6 < 2048 := by
  have h1 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have hlt : (Real.exp 1) ^ 6 < ((281 : ℝ) / 100) ^ 6 :=
    pow_lt_pow_left₀ exp_one_lt_281 (Real.exp_pos 1).le (by norm_num)
  linarith [show ((281 : ℝ) / 100) ^ 6 < 2048 by norm_num]

lemma hundred_lt_exp_five : (100 : ℝ) < Real.exp 5 := by
  have h1 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have hgt : ((256 : ℝ) / 100) ^ 5 < (Real.exp 1) ^ 5 :=
    pow_lt_pow_left₀ exp_one_gt_256 (by norm_num) (by norm_num)
  linarith [show (100 : ℝ) < ((256 : ℝ) / 100) ^ 5 by norm_num]

lemma log_le_div_exp_one {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
  rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

lemma log_lt_sqrt {u : ℝ} (hu : 0 < u) : Real.log u < Real.sqrt u := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h1 := Real.log_le_sub_one_of_pos (div_pos hs (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div hs.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_sqrt hu.le] at h1
  linarith [log_two_lt_one]

lemma nat_ceil_mul_lt {a y : ℝ} (ha : 0 ≤ a) (hy : 1 < y) :
    ((Nat.ceil (a * y) : ℕ) : ℝ) < (a + 1) * y := by
  have h1 : ((Nat.ceil (a * y) : ℕ) : ℝ) < a * y + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg ha (by linarith))
  linarith

lemma tsum_inv_sq_succ_le :
    (∑' k : ℕ, ((((k + 1 : ℕ) : ℝ≥0∞) ^ 2)⁻¹)) ≤ (7 : ℝ≥0∞) / 4 := by
  refine ennreal_tsum_le_of_finset_range_le fun K => ?_
  have hreal : (∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 7 / 4 := by
    have htele : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 2), (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤
        7 / 4 - ((m + 2 : ℕ) : ℝ)⁻¹ := by
      intro m
      induction m with
      | zero =>
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          norm_num
      | succ m ih =>
          rw [Finset.sum_range_succ]
          have hstep : (((m + 3 : ℕ) : ℝ) ^ 2)⁻¹ ≤
              ((m + 2 : ℕ) : ℝ)⁻¹ - ((m + 3 : ℕ) : ℝ)⁻¹ := by
            have h2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
            have h3 : (0 : ℝ) < (m + 3 : ℕ) := by positivity
            rw [inv_sub_inv h2.ne' h3.ne']
            have hdiff : ((m + 3 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) = 1 := by push_cast; ring
            rw [hdiff, one_div]
            refine inv_anti₀ (mul_pos h2 h3) ?_
            have hle : ((m + 2 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ m + 3)
            nlinarith
          have hcast : (m + 1 + 2 : ℕ) = m + 3 := by omega
          rw [hcast]
          have hcast2 : (m + 2 + 1 : ℕ) = m + 3 := by omega
          rw [hcast2]
          linarith
    rcases K with _ | _ | m
    · simp; norm_num
    · simp; norm_num
    · have := htele m
      have hpos : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
  have hconv : (∑ k ∈ Finset.range K, ((((k + 1 : ℕ) : ℝ≥0∞) ^ 2)⁻¹)) =
      ENNReal.ofReal (∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hconv]
  calc ENNReal.ofReal (∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)
      ≤ ENNReal.ofReal (7 / 4) := ENNReal.ofReal_le_ofReal hreal
    _ = (7 : ℝ≥0∞) / 4 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

lemma ennreal_tsum_nat_succ (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k) = f 0 + ∑' k : ℕ, f (k + 1) := by
  apply le_antisymm
  · refine ennreal_tsum_le_of_finset_range_le fun K => ?_
    cases K with
    | zero => simp
    | succ K =>
        rw [Finset.sum_range_succ', add_comm]
        exact add_le_add_left (ENNReal.sum_le_tsum (Finset.range K)) (f 0)
  · rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
    refine iSup_le fun K => ?_
    rw [add_comm, ← Finset.sum_range_succ']
    exact ENNReal.sum_le_tsum (Finset.range (K + 1))

lemma ennreal_tsum_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ENNReal.ofReal (r ^ k)) = ENNReal.ofReal ((1 - r)⁻¹) := by
  have h1r_pos : 0 < 1 - r := by linarith
  have hle : (∑' k : ℕ, ENNReal.ofReal (r ^ k)) ≤ ENNReal.ofReal ((1 - r)⁻¹) := by
    refine ennreal_tsum_le_of_finset_range_le fun K => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => pow_nonneg hr0 k)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum : (∑ k ∈ Finset.range K, r ^ k) = (1 - r ^ K) / (1 - r) := by
      have hne : r - 1 ≠ 0 := by linarith
      have := geom_sum_eq (by linarith : r ≠ 1) K
      rw [this]; field_simp [hne, h1r_pos.ne']; ring
    rw [hsum, div_eq_mul_inv]
    have h1 : 1 - r ^ K ≤ 1 := by linarith [pow_nonneg hr0 K]
    have hpos : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr h1r_pos.le
    nlinarith
  have hge : ENNReal.ofReal ((1 - r)⁻¹) ≤ ∑' k : ℕ, ENNReal.ofReal (r ^ k) := by
    have hne : (∑' k : ℕ, ENNReal.ofReal (r ^ k)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hshift : (∑' k : ℕ, ENNReal.ofReal (r ^ k)) =
        1 + ENNReal.ofReal r * (∑' k : ℕ, ENNReal.ofReal (r ^ k)) := by
      conv_lhs => rw [ennreal_tsum_nat_succ]
      simp only [pow_zero, ENNReal.ofReal_one]
      congr 1
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun k => by
        rw [pow_succ', ENNReal.ofReal_mul hr0]
    have htoReal : (∑' k : ℕ, ENNReal.ofReal (r ^ k)).toReal = (1 - r)⁻¹ := by
      have hmul_fin : ENNReal.ofReal r * (∑' k : ℕ, ENNReal.ofReal (r ^ k)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne
      have htr := congrArg ENNReal.toReal hshift
      rw [ENNReal.toReal_add ENNReal.one_ne_top hmul_fin, ENNReal.toReal_one,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0] at htr
      field_simp [h1r_pos.ne']
      linarith
    rw [← htoReal, ENNReal.ofReal_toReal hne]
  exact le_antisymm hle hge

lemma ennreal_tsum_succ_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * r ^ k)) = ENNReal.ofReal (((1 - r) ^ 2)⁻¹) := by
  have h1r_pos : 0 < 1 - r := by linarith
  have hsq : (∑' t₁ : ℕ, ∑' t₂ : ℕ, ENNReal.ofReal (r ^ (t₁ + t₂))) =
      ENNReal.ofReal (((1 - r) ^ 2)⁻¹) := by
    have hfact : (∑' t₁ : ℕ, ∑' t₂ : ℕ, ENNReal.ofReal (r ^ (t₁ + t₂))) =
        (∑' t₁ : ℕ, ENNReal.ofReal (r ^ t₁)) * (∑' t₂ : ℕ, ENNReal.ofReal (r ^ t₂)) := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun t₁ => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun t₂ => by rw [pow_add, ENNReal.ofReal_mul (pow_nonneg hr0 t₁)]
    rw [hfact, ennreal_tsum_geom hr0 hr1, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1r_pos.le)]
    congr 1
    field_simp [h1r_pos.ne']
  rw [← hsq, ← ennreal_tsum_antidiag (fun t₁ t₂ => ENNReal.ofReal (r ^ (t₁ + t₂)))]
  refine tsum_congr fun k => ?_
  have hconst : ∀ t₁ ∈ Finset.range (k + 1), ENNReal.ofReal (r ^ (t₁ + (k - t₁))) = ENNReal.ofReal (r ^ k) := by
    intro t₁ ht₁
    rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁))]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end

end FrontierRL.ShortlistCost592

namespace FrontierRL.ShortlistCost592

open scoped Classical ENNReal NNReal
open MeasureTheory Finset

noncomputable section

-- Section 6: Layer 1 - PACBest1 and PACWorst1 (Lemma 4.1)

def C_best1 : ℕ := 391

def pacBest1Eps (ε : ℝ) (t : ℕ) : ℝ :=
  (ε / 5) * ((4 : ℝ) / 5) ^ (t - 1)

def pacBest1Delta (δ : ℝ) (t : ℕ) : ℝ :=
  δ / (2 : ℝ) ^ t

def pacBest1M (ε δ : ℝ) (t : ℕ) : ℕ :=
  Nat.ceil ((1 / (2 * (pacBest1Eps ε t) ^ 2)) * Real.log (2 / pacBest1Delta δ t))

def pairUpQ {n : ℕ} : (L : List (Fin n)) → L.Nodup → List (QueryPair n) × Option (Fin n)
  | [], _ => ([], none)
  | [x], _ => ([], some x)
  | x :: y :: rest, hnd =>
      let hxy : x ≠ y := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      let hrest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      let res := pairUpQ rest hrest
      (⟨(x, y), hxy⟩ :: res.1, res.2)

lemma pairUpQ_length {n : ℕ} :
    ∀ (L : List (Fin n)) (hnd : L.Nodup), (pairUpQ L hnd).1.length = L.length / 2
  | [], _ => by simp [pairUpQ]
  | [_], _ => by simp [pairUpQ]
  | _ :: _ :: rest, hnd => by
      dsimp only [pairUpQ, List.length_cons]
      have hrest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      rw [pairUpQ_length rest hrest]
      omega

lemma pairUpQ_size_next {n : ℕ} :
    ∀ (L : List (Fin n)) (hnd : L.Nodup),
      (pairUpQ L hnd).1.length + (if (pairUpQ L hnd).2.isSome then 1 else 0) = (L.length + 1) / 2
  | [], _ => by simp [pairUpQ]
  | [_], _ => by simp [pairUpQ]
  | _ :: _ :: rest, hnd => by
      dsimp only [pairUpQ, List.length_cons]
      have hrest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      have ih := pairUpQ_size_next rest hrest
      omega

lemma pairUpQ_mem_pairs {n : ℕ} :
    ∀ (L : List (Fin n)) (hnd : L.Nodup) (q : QueryPair n),
      q ∈ (pairUpQ L hnd).1 → q.1.1 ∈ L ∧ q.1.2 ∈ L
  | [], _, _, hq => nomatch hq
  | [_], _, _, hq => nomatch hq
  | x :: y :: rest, hnd, q, hq => by
      dsimp only [pairUpQ] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem x List.mem_cons_self⟩
      · have hrest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
        obtain ⟨h1, h2⟩ := pairUpQ_mem_pairs rest hrest q hq'
        exact ⟨List.mem_cons_of_mem x (List.mem_cons_of_mem y h1),
          List.mem_cons_of_mem x (List.mem_cons_of_mem y h2)⟩

lemma pairUpQ_bye_mem {n : ℕ} :
    ∀ (L : List (Fin n)) (hnd : L.Nodup) (z : Fin n),
      (pairUpQ L hnd).2 = some z → z ∈ L
  | [], _, _, hz => nomatch hz
  | [x], _, z, hz => by
      dsimp only [pairUpQ] at hz
      have hzx : x = z := Option.some.inj hz
      subst hzx
      exact List.mem_cons_self
  | x :: y :: rest, hnd, z, hz => by
      dsimp only [pairUpQ] at hz
      have hrest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      exact List.mem_cons_of_mem x (List.mem_cons_of_mem y (pairUpQ_bye_mem rest hrest z hz))

lemma pairUpQ_nodup {n : ℕ} :
    ∀ (L : List (Fin n)) (hnd : L.Nodup), (pairUpQ L hnd).1.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_nil
  | x :: y :: rest, hnd => by
      dsimp only [pairUpQ]
      have hx : x ∉ y :: rest := (List.nodup_cons.mp hnd).1
      have hrest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      refine List.nodup_cons.mpr ⟨?_, pairUpQ_nodup rest hrest⟩
      intro hmem
      have h1 := (pairUpQ_mem_pairs rest hrest _ hmem).1
      exact hx (List.mem_cons_of_mem y h1)

lemma pairUpQ_cover {n : ℕ} :
    ∀ (L : List (Fin n)) (hnd : L.Nodup) (z : Fin n), z ∈ L →
      (∃ q ∈ (pairUpQ L hnd).1, q.1.1 = z ∨ q.1.2 = z) ∨ (pairUpQ L hnd).2 = some z
  | [], _, _, hz => nomatch hz
  | [x], _, z, hz => by
      have hzx : z = x := List.mem_singleton.mp hz
      subst hzx
      exact Or.inr rfl
  | x :: y :: rest, hnd, z, hz => by
      dsimp only [pairUpQ]
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inl ⟨⟨(z, y), _⟩, List.mem_cons_self, Or.inl rfl⟩
      · rcases List.mem_cons.mp hz' with rfl | hz''
        · exact Or.inl ⟨⟨(x, z), _⟩, List.mem_cons_self, Or.inr rfl⟩
        · have hrest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
          rcases pairUpQ_cover rest hrest z hz'' with ⟨q, hq, hor⟩ | hbye
          · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hor⟩
          · exact Or.inr hbye

def optToFinset {α : Type} : Option α → Finset α
  | none => ∅
  | some a => {a}

lemma optToFinset_card {α : Type} (o : Option α) :
    (optToFinset o).card = if o.isSome then 1 else 0 := by
  cases o <;> simp [optToFinset]

def pacBest1NextSet {n : ℕ} (ps : List (QueryPair n)) (bye : Option (Fin n))
    (m : ℕ) (f : QueryPair n → ℕ) : Finset (Fin n) :=
  ps.toFinset.image (fun q => if m < 2 * f q then q.1.1 else q.1.2) ∪ optToFinset bye

def pacBest1Round {n : ℕ} (S : Finset (Fin n)) (m : ℕ) : SeqAlg n (Finset (Fin n)) :=
  let L := S.sort (· ≤ ·)
  let res := pairUpQ L (S.sort_nodup (· ≤ ·))
  (queryList id m res.1).map (pacBest1NextSet res.1 res.2 m)

lemma pacBest1NextSet_subset {n : ℕ} (S : Finset (Fin n)) (m : ℕ) (f : QueryPair n → ℕ) :
    let res := pairUpQ (S.sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))
    pacBest1NextSet res.1 res.2 m f ⊆ S := by
  dsimp only
  set L := S.sort (· ≤ ·)
  set hnd := S.sort_nodup (· ≤ ·)
  intro z hz
  dsimp only [pacBest1NextSet] at hz
  rcases Finset.mem_union.mp hz with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨q, hq, rfl⟩
    have hq' : q ∈ (pairUpQ L hnd).1 := List.mem_toFinset.mp hq
    obtain ⟨hmem1, hmem2⟩ := pairUpQ_mem_pairs L hnd q hq'
    split_ifs
    · exact (Finset.mem_sort (· ≤ ·)).mp hmem1
    · exact (Finset.mem_sort (· ≤ ·)).mp hmem2
  · cases hbye : (pairUpQ L hnd).2 with
    | none => rw [hbye] at h2; simp [optToFinset] at h2
    | some w =>
        rw [hbye] at h2
        have hzw : z = w := Finset.mem_singleton.mp h2
        subst hzw
        exact (Finset.mem_sort (· ≤ ·)).mp (pairUpQ_bye_mem L hnd z hbye)

lemma pacBest1NextSet_card_le {n : ℕ} (S : Finset (Fin n)) (m : ℕ) (f : QueryPair n → ℕ) :
    let res := pairUpQ (S.sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))
    (pacBest1NextSet res.1 res.2 m f).card ≤ (S.card + 1) / 2 := by
  dsimp only
  set L := S.sort (· ≤ ·)
  set hnd := S.sort_nodup (· ≤ ·)
  dsimp only [pacBest1NextSet]
  calc ((pairUpQ L hnd).1.toFinset.image (fun q => if m < 2 * f q then q.1.1 else q.1.2) ∪
          optToFinset (pairUpQ L hnd).2).card
      ≤ ((pairUpQ L hnd).1.toFinset.image (fun q => if m < 2 * f q then q.1.1 else q.1.2)).card +
          (optToFinset (pairUpQ L hnd).2).card := Finset.card_union_le _ _
    _ ≤ (pairUpQ L hnd).1.toFinset.card + (if (pairUpQ L hnd).2.isSome then 1 else 0) := by
          rw [optToFinset_card]
          exact add_le_add_right Finset.card_image_le _
    _ ≤ (pairUpQ L hnd).1.length + (if (pairUpQ L hnd).2.isSome then 1 else 0) :=
          add_le_add_right (List.toFinset_card_le _) _
    _ = (L.length + 1) / 2 := pairUpQ_size_next L hnd
    _ = (S.card + 1) / 2 := by rw [Finset.length_sort]

lemma pacBest1NextSet_nonempty {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (m : ℕ) (f : QueryPair n → ℕ) :
    let res := pairUpQ (S.sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))
    (pacBest1NextSet res.1 res.2 m f).Nonempty := by
  dsimp only
  set L := S.sort (· ≤ ·)
  set hnd := S.sort_nodup (· ≤ ·)
  obtain ⟨z, hz⟩ := hS
  have hzL : z ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hz
  rcases pairUpQ_cover L hnd z hzL with ⟨q, hq, _⟩ | hbye
  · refine ⟨if m < 2 * f q then q.1.1 else q.1.2, Finset.mem_union_left _ ?_⟩
    exact Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr hq, rfl⟩
  · refine ⟨z, Finset.mem_union_right _ ?_⟩
    rw [hbye]; simp [optToFinset]

lemma pacBest1M_props {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {t : ℕ} (ht : 1 ≤ t) :
    0 < pacBest1Eps ε t ∧
      Real.exp (-2 * (pacBest1M ε δ t : ℝ) * (pacBest1Eps ε t) ^ 2) ≤ pacBest1Delta δ t / 2 ∧
      ((pacBest1M ε δ t : ℕ) : ℝ) <
        13 * ε⁻¹ ^ 2 * ((25 : ℝ) / 16) ^ (t - 1) * ((t + 2 : ℕ) : ℝ) * Real.log (1 / δ) := by
  have heps_pos : 0 < pacBest1Eps ε t := by
    unfold pacBest1Eps; positivity
  have heps_le : pacBest1Eps ε t ≤ 1 / 10 := by
    unfold pacBest1Eps
    have hpow : ((4 : ℝ) / 5) ^ (t - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hdel_pos : 0 < pacBest1Delta δ t := by
    unfold pacBest1Delta; positivity
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
  have harg_gt : 8 < 2 / pacBest1Delta δ t := by
    unfold pacBest1Delta
    rw [div_div_eq_mul_div, lt_div_iff₀ hδ0]
    nlinarith
  have hlog_gt : 2 < Real.log (2 / pacBest1Delta δ t) := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < Real.log (2 / pacBest1Delta δ t) :=
          Real.log_lt_log (Real.exp_pos 2) (exp_two_lt_eight.trans harg_gt)
  have hinv_ge : 100 ≤ (pacBest1Eps ε t)⁻¹ ^ 2 := by
    have h1 : (10 : ℝ) ≤ (pacBest1Eps ε t)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) heps_pos]; linarith
    nlinarith
  have hprod_gt : 200 < (pacBest1Eps ε t)⁻¹ ^ 2 * Real.log (2 / pacBest1Delta δ t) := by
    nlinarith
  have hexp_le : Real.exp (-2 * (pacBest1M ε δ t : ℝ) * (pacBest1Eps ε t) ^ 2) ≤ pacBest1Delta δ t / 2 := by
    have hceil : (1 / (2 * (pacBest1Eps ε t) ^ 2)) * Real.log (2 / pacBest1Delta δ t) ≤ (pacBest1M ε δ t : ℝ) :=
      Nat.le_ceil _
    have hmul : -2 * (pacBest1M ε δ t : ℝ) * (pacBest1Eps ε t) ^ 2 ≤ -Real.log (2 / pacBest1Delta δ t) := by
      have hsq : 0 < (pacBest1Eps ε t) ^ 2 := sq_pos_of_pos heps_pos
      have h1 := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ 2 * (pacBest1Eps ε t) ^ 2)
      have hsimp : 2 * (pacBest1Eps ε t) ^ 2 * ((1 / (2 * (pacBest1Eps ε t) ^ 2)) * Real.log (2 / pacBest1Delta δ t)) =
          Real.log (2 / pacBest1Delta δ t) := by
        field_simp [hsq.ne']
      linarith
    calc Real.exp (-2 * (pacBest1M ε δ t : ℝ) * (pacBest1Eps ε t) ^ 2)
        ≤ Real.exp (-Real.log (2 / pacBest1Delta δ t)) := Real.exp_le_exp.mpr hmul
      _ = (Real.exp (Real.log (2 / pacBest1Delta δ t)))⁻¹ := Real.exp_neg _
      _ = (2 / pacBest1Delta δ t)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = pacBest1Delta δ t / 2 := by field_simp [hdel_pos.ne']
  have hlog_inv_gt : Real.log 2 < Real.log (1 / δ) := by
    refine Real.log_lt_log (by norm_num) ?_
    rw [lt_div_iff₀ hδ0]; linarith
  have hlog_bd : Real.log (2 / pacBest1Delta δ t) < ((t + 2 : ℕ) : ℝ) * Real.log (1 / δ) := by
    have hrew : 2 / pacBest1Delta δ t = (2 : ℝ) ^ (t + 1) * (1 / δ) := by
      unfold pacBest1Delta
      rw [pow_succ]; field_simp [hδ0.ne']
    rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hm_lt : ((pacBest1M ε δ t : ℕ) : ℝ) <
      13 * ε⁻¹ ^ 2 * ((25 : ℝ) / 16) ^ (t - 1) * ((t + 2 : ℕ) : ℝ) * Real.log (1 / δ) := by
    have hceil_lt : ((pacBest1M ε δ t : ℕ) : ℝ) <
        (1 / (2 * (pacBest1Eps ε t) ^ 2)) * Real.log (2 / pacBest1Delta δ t) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 / (2 * (pacBest1Eps ε t) ^ 2)) * Real.log (2 / pacBest1Delta δ t) + 1 <
        ((101 : ℝ) / 200) * (pacBest1Eps ε t)⁻¹ ^ 2 * Real.log (2 / pacBest1Delta δ t) := by
      have heq : 1 / (2 * (pacBest1Eps ε t) ^ 2) = (1 / 2) * (pacBest1Eps ε t)⁻¹ ^ 2 := by
        field_simp [heps_pos.ne']
      rw [heq]
      linarith
    have heps_inv : (pacBest1Eps ε t)⁻¹ ^ 2 = 25 * ε⁻¹ ^ 2 * ((25 : ℝ) / 16) ^ (t - 1) := by
      unfold pacBest1Eps
      rw [mul_inv, mul_pow, ← inv_pow, ← pow_mul, mul_comm (t - 1) 2, pow_mul]
      have h1' : (ε / 5)⁻¹ ^ 2 = 25 * ε⁻¹ ^ 2 := by field_simp [hε0.ne']; ring
      have h2' : (((4 : ℝ) / 5)⁻¹ ^ 2) = (25 : ℝ) / 16 := by norm_num
      rw [h1', h2']
    have h2 : ((101 : ℝ) / 200) * (pacBest1Eps ε t)⁻¹ ^ 2 * Real.log (2 / pacBest1Delta δ t) ≤
        13 * ε⁻¹ ^ 2 * ((25 : ℝ) / 16) ^ (t - 1) * Real.log (2 / pacBest1Delta δ t) := by
      rw [heps_inv]
      have hpos : 0 ≤ ε⁻¹ ^ 2 * ((25 : ℝ) / 16) ^ (t - 1) * Real.log (2 / pacBest1Delta δ t) := by
        have : 0 ≤ Real.log (2 / pacBest1Delta δ t) := by linarith
        positivity
      nlinarith
    have h3 : 13 * ε⁻¹ ^ 2 * ((25 : ℝ) / 16) ^ (t - 1) * Real.log (2 / pacBest1Delta δ t) <
        13 * ε⁻¹ ^ 2 * ((25 : ℝ) / 16) ^ (t - 1) * (((t + 2 : ℕ) : ℝ) * Real.log (1 / δ)) := by
      refine mul_lt_mul_of_pos_left hlog_bd (by positivity)
    linarith
  exact ⟨heps_pos, hexp_le, hm_lt⟩

lemma pacBest1Round_goodSub {n : ℕ} (P : AdmissibleMatrix n)
    (S : Finset (Fin n)) (hS : S.Nonempty) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ G : GoodSub (pacBest1Round S (pacBest1M ε δ t)) P,
      1 ≤ G.mass + ENNReal.ofReal (pacBest1Delta δ t) ∧
      (∀ q S', G.val (q, S') ≠ 0 →
        ∃ hS' : S'.Nonempty, S' ⊆ S ∧ S'.card ≤ (S.card + 1) / 2 ∧
          P.delta (P.bestOf S hS) (P.bestOf S' hS') ≤ pacBest1Eps ε t) ∧
      (∀ q S', haltProb (pacBest1Round S (pacBest1M ε δ t)) P q S' ≠ 0 →
        q = (S.card / 2) * pacBest1M ε δ t ∧ S' ⊆ S ∧ S'.Nonempty ∧ S'.card ≤ (S.card + 1) / 2) := by
  set m := pacBest1M ε δ t
  set εt := pacBest1Eps ε t
  set δt := pacBest1Delta δ t
  set L := S.sort (· ≤ ·)
  set hnd := S.sort_nodup (· ≤ ·)
  set res := pairUpQ L hnd
  obtain ⟨heps_pos, hexp_le, _⟩ := pacBest1M_props hε0 hε1 hδ0 hδ1 ht
  have hdet : ∀ q S', haltProb (pacBest1Round S m) P q S' ≠ 0 →
      q = (S.card / 2) * m ∧ S' ⊆ S ∧ S'.Nonempty ∧ S'.card ≤ (S.card + 1) / 2 := by
    intro q S' hne
    dsimp only [pacBest1Round] at hne
    rw [haltProb_map] at hne
    by_contra hnot
    apply hne
    refine ENNReal.tsum_eq_zero.mpr fun f => ?_
    split_ifs with heq
    · rw [haltProb_queryList]
      split_ifs with hq
      · exfalso
        apply hnot
        subst heq
        refine ⟨?_, pacBest1NextSet_subset S m f, pacBest1NextSet_nonempty S hS m f,
          pacBest1NextSet_card_le S m f⟩
        rw [hq, pairUpQ_length, Finset.length_sort]
      · rfl
    · rfl
  let b := P.bestOf S hS
  have hbL : b ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (P.bestOf_mem S hS)
  let GoodF : (QueryPair n → ℕ) → Prop := fun f =>
    P.delta b (P.bestOf (pacBest1NextSet res.1 res.2 m f) (pacBest1NextSet_nonempty S hS m f)) ≤ εt
  have hbad : (∑' f : QueryPair n → ℕ, if ¬ GoodF f then queryListPMF P id m res.1 f else 0) ≤
      ENNReal.ofReal δt := by
    rcases pairUpQ_cover L hnd b hbL with ⟨q₀, hq₀, hq₀_mem⟩ | hbye
    · -- b is paired in q₀
      have hq₀_in := pairUpQ_mem_pairs L hnd q₀ hq₀
      rcases hq₀_mem with hfst | hsnd
      · -- q₀.1.1 = b, opponent y = q₀.1.2
        set y := q₀.1.2
        have hyS : y ∈ S := (Finset.mem_sort (· ≤ ·)).mp hq₀_in.2
        have hby_ne : b ≠ y := hfst ▸ q₀.2
        have hby_gt : P.gt b y := by
          rcases P.bestOf_ge S hS hyS with hgt | heq
          · exact hgt
          · exact absurd heq hby_ne
        by_cases hclose : P.delta b y ≤ εt
        · -- Deterministic!
          have hall : ∀ f, GoodF f := by
            intro f
            set S' := pacBest1NextSet res.1 res.2 m f
            set hS' := pacBest1NextSet_nonempty S hS m f
            set w := if m < 2 * f q₀ then q₀.1.1 else q₀.1.2
            have hw : w ∈ S' := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q₀, List.mem_toFinset.mpr hq₀, rfl⟩)
            have hge1 : P.ge b (P.bestOf S' hS') :=
              P.bestOf_ge S hS (pacBest1NextSet_subset S m f (P.bestOf_mem S' hS'))
            have hge2 : P.ge (P.bestOf S' hS') w := P.bestOf_ge S' hS' hw
            have hge3 : P.ge w y := by
              dsimp only [w]; split_ifs
              · rw [hfst]; exact P.ge_of_gt hby_gt
              · exact P.ge_refl y
            exact (P.delta_mono_chain (P.ge_refl b) hge1 (P.ge_trans hge2 hge3)).trans hclose
          have hz : (∑' f, if ¬ GoodF f then queryListPMF P id m res.1 f else 0) = 0 :=
            ENNReal.tsum_eq_zero.mpr fun f => by simp [hall f]
          rw [hz]; exact zero_le _
        · -- εt < P.delta b y, so p_{b, y} > 1/2 + εt
          push_neg at hclose
          have hprob : P.p q₀.1.1 q₀.1.2 = 1 / 2 + P.delta b y := by
            rw [hfst, P.delta_of_gt hby_gt]; ring
          have himp : ∀ f, ¬ GoodF f → (f q₀ : ℝ) ≤ (m : ℝ) * (P.p q₀.1.1 q₀.1.2 - εt) := by
            intro f hng
            by_contra hlt
            push_neg at hlt
            have hwin : m < 2 * f q₀ := by
              have : (m : ℝ) / 2 < (f q₀ : ℝ) := by
                have h2 : (1 : ℝ) / 2 < P.p q₀.1.1 q₀.1.2 - εt := by linarith
                have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                nlinarith
              have : (m : ℝ) < 2 * (f q₀ : ℝ) := by linarith
              exact_mod_cast this
            have hbS' : b ∈ pacBest1NextSet res.1 res.2 m f := by
              refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q₀, List.mem_toFinset.mpr hq₀, ?_⟩)
              rw [if_pos hwin, hfst]
            have hbest : P.bestOf (pacBest1NextSet res.1 res.2 m f) (pacBest1NextSet_nonempty S hS m f) = b := by
              have hne' := pacBest1NextSet_nonempty S hS m f
              have hge1 := P.bestOf_ge S hS (pacBest1NextSet_subset S m f (P.bestOf_mem _ hne'))
              have hge2 := P.bestOf_ge _ hne' hbS'
              rcases hge1 with h1 | h1
              · rcases hge2 with h2 | h2
                · exact absurd (P.trans _ _ _ h1 h2) (P.irrefl _)
                · exact h2
              · exact h1.symm
            apply hng
            dsimp only [GoodF]
            rw [hbest, P.delta_self]
            exact heps_pos.le
          calc (∑' f, if ¬ GoodF f then queryListPMF P id m res.1 f else 0)
              ≤ ∑' f, if (f q₀ : ℝ) ≤ (m : ℝ) * (P.p q₀.1.1 q₀.1.2 - εt) then queryListPMF P id m res.1 f else 0 := by
                refine ENNReal.tsum_le_tsum fun f => ?_
                by_cases hng : ¬ GoodF f
                · rw [if_pos hng, if_pos (himp f hng)]
                · rw [if_neg hng]; exact zero_le _
            _ = ∑' c : ℕ, if (c : ℝ) ≤ (m : ℝ) * (P.p q₀.1.1 q₀.1.2 - εt) then
                  binomPMF (P.p q₀.1.1 q₀.1.2) (P.prob_mem _ _ q₀.2) m c else 0 :=
                queryListPMF_marginal P id m (fun c => (c : ℝ) ≤ (m : ℝ) * (P.p q₀.1.1 q₀.1.2 - εt))
                  res.1 (pairUpQ_nodup L hnd) q₀ hq₀
            _ ≤ ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * εt ^ 2)) :=
                binom_lower_hoeffding _ _ m heps_pos.le
            _ ≤ ENNReal.ofReal δt := by
                have hδt_pos : 0 < δt := by unfold δt pacBest1Delta; positivity
                exact ENNReal.ofReal_le_ofReal (by dsimp only [m, εt, δt] at *; linarith)
      · -- q₀.1.2 = b, opponent y = q₀.1.1
        set y := q₀.1.1
        have hyS : y ∈ S := (Finset.mem_sort (· ≤ ·)).mp hq₀_in.1
        have hby_ne : b ≠ y := (hsnd ▸ q₀.2).symm
        have hby_gt : P.gt b y := by
          rcases P.bestOf_ge S hS hyS with hgt | heq
          · exact hgt
          · exact absurd heq hby_ne
        by_cases hclose : P.delta b y ≤ εt
        · have hall : ∀ f, GoodF f := by
            intro f
            set S' := pacBest1NextSet res.1 res.2 m f
            set hS' := pacBest1NextSet_nonempty S hS m f
            set w := if m < 2 * f q₀ then q₀.1.1 else q₀.1.2
            have hw : w ∈ S' := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q₀, List.mem_toFinset.mpr hq₀, rfl⟩)
            have hge1 : P.ge b (P.bestOf S' hS') :=
              P.bestOf_ge S hS (pacBest1NextSet_subset S m f (P.bestOf_mem S' hS'))
            have hge2 : P.ge (P.bestOf S' hS') w := P.bestOf_ge S' hS' hw
            have hge3 : P.ge w y := by
              dsimp only [w]; split_ifs
              · exact P.ge_refl y
              · rw [hsnd]; exact P.ge_of_gt hby_gt
            exact (P.delta_mono_chain (P.ge_refl b) hge1 (P.ge_trans hge2 hge3)).trans hclose
          have hz : (∑' f, if ¬ GoodF f then queryListPMF P id m res.1 f else 0) = 0 :=
            ENNReal.tsum_eq_zero.mpr fun f => by simp [hall f]
          rw [hz]; exact zero_le _
        · push_neg at hclose
          have hprob : P.p q₀.1.1 q₀.1.2 = 1 / 2 - P.delta b y := by
            have hsk := P.skew b y hby_ne
            have hdel := P.delta_of_gt hby_gt
            rw [hsnd]; linarith
          have himp : ∀ f, ¬ GoodF f → (m : ℝ) * (P.p q₀.1.1 q₀.1.2 + εt) ≤ (f q₀ : ℝ) := by
            intro f hng
            by_contra hlt
            push_neg at hlt
            have hnowin : ¬ (m < 2 * f q₀) := by
              intro hwin
              have hwinR : (m : ℝ) < 2 * (f q₀ : ℝ) := by exact_mod_cast hwin
              have h2 : P.p q₀.1.1 q₀.1.2 + εt < 1 / 2 := by linarith
              have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              nlinarith
            have hbS' : b ∈ pacBest1NextSet res.1 res.2 m f := by
              refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q₀, List.mem_toFinset.mpr hq₀, ?_⟩)
              rw [if_neg hnowin, hsnd]
            have hbest : P.bestOf (pacBest1NextSet res.1 res.2 m f) (pacBest1NextSet_nonempty S hS m f) = b := by
              have hne' := pacBest1NextSet_nonempty S hS m f
              have hge1 := P.bestOf_ge S hS (pacBest1NextSet_subset S m f (P.bestOf_mem _ hne'))
              have hge2 := P.bestOf_ge _ hne' hbS'
              rcases hge1 with h1 | h1
              · rcases hge2 with h2 | h2
                · exact absurd (P.trans _ _ _ h1 h2) (P.irrefl _)
                · exact h2
              · exact h1.symm
            apply hng
            dsimp only [GoodF]
            rw [hbest, P.delta_self]
            exact heps_pos.le
          calc (∑' f, if ¬ GoodF f then queryListPMF P id m res.1 f else 0)
              ≤ ∑' f, if (m : ℝ) * (P.p q₀.1.1 q₀.1.2 + εt) ≤ (f q₀ : ℝ) then queryListPMF P id m res.1 f else 0 := by
                refine ENNReal.tsum_le_tsum fun f => ?_
                by_cases hng : ¬ GoodF f
                · rw [if_pos hng, if_pos (himp f hng)]
                · rw [if_neg hng]; exact zero_le _
            _ = ∑' c : ℕ, if (m : ℝ) * (P.p q₀.1.1 q₀.1.2 + εt) ≤ (c : ℝ) then
                  binomPMF (P.p q₀.1.1 q₀.1.2) (P.prob_mem _ _ q₀.2) m c else 0 :=
                queryListPMF_marginal P id m (fun c => (m : ℝ) * (P.p q₀.1.1 q₀.1.2 + εt) ≤ (c : ℝ))
                  res.1 (pairUpQ_nodup L hnd) q₀ hq₀
            _ ≤ ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * εt ^ 2)) :=
                binom_upper_hoeffding _ _ m heps_pos.le
            _ ≤ ENNReal.ofReal δt := by
                have hδt_pos : 0 < δt := by unfold δt pacBest1Delta; positivity
                exact ENNReal.ofReal_le_ofReal (by dsimp only [m, εt, δt] at *; linarith)
    · -- b gets a bye!
      have hall : ∀ f, GoodF f := by
        intro f
        have hbS' : b ∈ pacBest1NextSet res.1 res.2 m f := by
          refine Finset.mem_union_right _ ?_
          rw [hbye]; simp [optToFinset]
        have hbest : P.bestOf (pacBest1NextSet res.1 res.2 m f) (pacBest1NextSet_nonempty S hS m f) = b := by
          have hne' := pacBest1NextSet_nonempty S hS m f
          have hge1 := P.bestOf_ge S hS (pacBest1NextSet_subset S m f (P.bestOf_mem _ hne'))
          have hge2 := P.bestOf_ge _ hne' hbS'
          rcases hge1 with h1 | h1
          · rcases hge2 with h2 | h2
            · exact absurd (P.trans _ _ _ h1 h2) (P.irrefl _)
            · exact h2
          · exact h1.symm
        dsimp only [GoodF]
        rw [hbest, P.delta_self]
        exact heps_pos.le
      have hz : (∑' f, if ¬ GoodF f then queryListPMF P id m res.1 f else 0) = 0 :=
        ENNReal.tsum_eq_zero.mpr fun f => by simp [hall f]
      rw [hz]; exact zero_le _
  let G0 := GoodSub.ofQueryList id m res.1 P GoodF
  refine ⟨G0.map (pacBest1NextSet res.1 res.2 m), ?_, ?_, hdet⟩
  · rw [GoodSub.map_mass]
    exact GoodSub.ofQueryList_mass_ge id m res.1 P GoodF hbad
  · intro q S' hne
    obtain ⟨f, hG0, rfl⟩ := GoodSub.map_support (pacBest1NextSet res.1 res.2 m) G0 hne
    have hGf : GoodF f := by
      dsimp only [G0, GoodSub.ofQueryList] at hG0
      by_contra hnot
      exact hG0 (if_neg (fun h => hnot h.2))
    exact ⟨pacBest1NextSet_nonempty S hS m f, pacBest1NextSet_subset S m f,
      pacBest1NextSet_card_le S m f, hGf⟩

def pacBest1Aux {n : ℕ} (ε δ : ℝ) (dflt : Fin n) :
    (fuel : ℕ) → (t : ℕ) → (S : Finset (Fin n)) → SeqAlg n (Fin n)
  | 0, _, S => if hS : S.Nonempty then SeqAlg.pure (S.min' hS) else SeqAlg.pure dflt
  | fuel + 1, t, S =>
      if S.card ≤ 1 then
        if hS : S.Nonempty then SeqAlg.pure (S.min' hS) else SeqAlg.pure dflt
      else (pacBest1Round S (pacBest1M ε δ t)).bind fun S' =>
        pacBest1Aux ε δ dflt fuel (t + 1) S'

def pacBest1 {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) (ε δ : ℝ) : SeqAlg n (Fin n) :=
  pacBest1Aux ε δ (S.min' hS) S.card 1 S

def pacWorst1 {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) (ε δ : ℝ) : SeqAlg n (Fin n) :=
  (pacBest1 S hS ε δ).reverse

def pacBest1Phi (t : ℕ) : ℝ :=
  ((25 : ℝ) / 16) ^ (t - 1) * ((32 : ℝ) / 7 * (t : ℝ) + 1248 / 49)

lemma pacBest1Phi_step {t : ℕ} (ht : 1 ≤ t) :
    ((25 : ℝ) / 16) ^ (t - 1) * ((t + 2 : ℕ) : ℝ) + (1 / 2) * pacBest1Phi (t + 1) = pacBest1Phi t := by
  unfold pacBest1Phi
  have hsub : t + 1 - 1 = (t - 1) + 1 := by omega
  rw [hsub, pow_succ]
  push_cast
  ring

lemma pacBest1Aux_guarantee {n : ℕ} (P : AdmissibleMatrix n) (dflt : Fin n)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ (fuel t : ℕ) (S : Finset (Fin n)) (hS : S.Nonempty),
      1 ≤ t → S.card ≤ fuel + 1 →
      ∃ G : GoodSub (pacBest1Aux ε δ dflt fuel t S) P,
        1 ≤ G.mass + ENNReal.ofReal (δ / (2 : ℝ) ^ (t - 1)) ∧
        (∀ q b, G.val (q, b) ≠ 0 →
          b ∈ S ∧ P.delta (P.bestOf S hS) b ≤ ε * ((4 : ℝ) / 5) ^ (t - 1)) ∧
        (∀ q b, haltProb (pacBest1Aux ε δ dflt fuel t S) P q b ≠ 0 →
          b ∈ S ∧ (q : ℝ) ≤ 13 * ((S.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / δ) * pacBest1Phi t)
  | 0, t, S, hS, ht, hcard => by
      have hc1 : S.card = 1 := by have := hS.card_pos; omega
      have heq_alg : pacBest1Aux ε δ dflt 0 t S = SeqAlg.pure (S.min' hS) := by
        dsimp only [pacBest1Aux]; rw [dif_pos hS]
      rw [heq_alg]
      refine ⟨GoodSub.pure (S.min' hS) P, ?_, ?_, ?_⟩
      · rw [GoodSub.pure_mass]; exact le_self_add
      · intro q b hne
        dsimp only [GoodSub.pure] at hne
        by_cases hp : (q, b) = (0, S.min' hS)
        · rcases Prod.mk.inj hp with ⟨_, rfl⟩
          have hmem := Finset.min'_mem S hS
          have hbest : P.bestOf S hS = S.min' hS := by
            rcases Finset.card_eq_one.mp hc1 with ⟨x, hx⟩
            have h1 : P.bestOf S hS = x := Finset.mem_singleton.mp (hx ▸ P.bestOf_mem S hS)
            have h2 : S.min' hS = x := Finset.mem_singleton.mp (hx ▸ hmem)
            rw [h1, h2]
          rw [hbest, P.delta_self]
          exact ⟨hmem, by positivity⟩
        · exact absurd (if_neg hp) hne
      · intro q b hne
        rw [haltProb_pure] at hne
        by_cases hp : q = 0 ∧ b = S.min' hS
        · rcases hp with ⟨rfl, rfl⟩
          simp [hc1, Finset.min'_mem S hS]
        · exact absurd (if_neg hp) hne
  | fuel + 1, t, S, hS, ht, hcard => by
      by_cases hc1 : S.card ≤ 1
      · have hceq : S.card = 1 := by have := hS.card_pos; omega
        have heq_alg : pacBest1Aux ε δ dflt (fuel + 1) t S = SeqAlg.pure (S.min' hS) := by
          dsimp only [pacBest1Aux]; rw [if_pos hc1, dif_pos hS]
        rw [heq_alg]
        refine ⟨GoodSub.pure (S.min' hS) P, ?_, ?_, ?_⟩
        · rw [GoodSub.pure_mass]; exact le_self_add
        · intro q b hne
          dsimp only [GoodSub.pure] at hne
          by_cases hp : (q, b) = (0, S.min' hS)
          · rcases Prod.mk.inj hp with ⟨_, rfl⟩
            have hmem := Finset.min'_mem S hS
            have hbest : P.bestOf S hS = S.min' hS := by
              rcases Finset.card_eq_one.mp hceq with ⟨x, hx⟩
              have h1 : P.bestOf S hS = x := Finset.mem_singleton.mp (hx ▸ P.bestOf_mem S hS)
              have h2 : S.min' hS = x := Finset.mem_singleton.mp (hx ▸ hmem)
              rw [h1, h2]
            rw [hbest, P.delta_self]
            exact ⟨hmem, by positivity⟩
          · exact absurd (if_neg hp) hne
        · intro q b hne
          rw [haltProb_pure] at hne
          by_cases hp : q = 0 ∧ b = S.min' hS
          · rcases hp with ⟨rfl, rfl⟩
            simp [hceq, Finset.min'_mem S hS]
          · exact absurd (if_neg hp) hne
      · have hc2 : 2 ≤ S.card := by omega
        have heq_alg : pacBest1Aux ε δ dflt (fuel + 1) t S =
            (pacBest1Round S (pacBest1M ε δ t)).bind fun S' =>
              pacBest1Aux ε δ dflt fuel (t + 1) S' := by
          dsimp only [pacBest1Aux]; rw [if_neg hc1]
        rw [heq_alg]
        obtain ⟨Gr, hGr_mass, hGr_supp, hGr_det⟩ := pacBest1Round_goodSub P S hS hε0 hε1 hδ0 hδ1 ht
        let F : ∀ S' : Finset (Fin n), GoodSub (pacBest1Aux ε δ dflt fuel (t + 1) S') P := fun S' =>
          if hcond : S'.Nonempty ∧ S'.card ≤ fuel + 1 then
            (pacBest1Aux_guarantee P dflt hε0 hε1 hδ0 hδ1 fuel (t + 1) S' hcond.1 (by omega) hcond.2).choose
          else GoodSub.full _ P
        have hF_spec : ∀ q₁ S', Gr.val (q₁, S') ≠ 0 →
            ∃ hS' : S'.Nonempty,
              1 ≤ (F S').mass + ENNReal.ofReal (δ / (2 : ℝ) ^ t) ∧
              (∀ q₂ b, (F S').val (q₂, b) ≠ 0 →
                b ∈ S' ∧ P.delta (P.bestOf S' hS') b ≤ ε * ((4 : ℝ) / 5) ^ t) := by
          intro q₁ S' hne
          obtain ⟨hS', _, hcard', _⟩ := hGr_supp q₁ S' hne
          have hcond : S'.Nonempty ∧ S'.card ≤ fuel + 1 := ⟨hS', by omega⟩
          refine ⟨hS', ?_⟩
          set G' := (pacBest1Aux_guarantee P dflt hε0 hε1 hδ0 hδ1 fuel (t + 1) S' hcond.1 (by omega) hcond.2).choose
          obtain ⟨hsp1, hsp2, _⟩ := (pacBest1Aux_guarantee P dflt hε0 hε1 hδ0 hδ1 fuel (t + 1) S' hcond.1 (by omega) hcond.2).choose_spec
          have hG' : F S' = G' := by dsimp only [F, G']; rw [dif_pos hcond]
          have hsub1 : δ / (2 : ℝ) ^ (t + 1 - 1) = δ / (2 : ℝ) ^ t := by rw [Nat.add_sub_cancel]
          have hsub2 : ε * ((4 : ℝ) / 5) ^ (t + 1 - 1) = ε * ((4 : ℝ) / 5) ^ t := by rw [Nat.add_sub_cancel]
          rw [hG']
          refine ⟨?_, ?_⟩
          · rw [← hsub1]; exact hsp1
          · intro q₂ b hne2
            obtain ⟨hb1, hb2⟩ := hsp2 q₂ b hne2
            exact ⟨hb1, by rw [← hsub2]; exact hb2⟩
        refine ⟨Gr.bind F, ?_, ?_, ?_⟩
        · have hstep := GoodSub.bind_mass_ge Gr F hGr_mass (δ₂ := ENNReal.ofReal (δ / (2 : ℝ) ^ t))
            (fun q₁ S' hne => (hF_spec q₁ S' hne).choose_spec.1)
          have hadd : ENNReal.ofReal (pacBest1Delta δ t) + ENNReal.ofReal (δ / (2 : ℝ) ^ t) =
              ENNReal.ofReal (δ / (2 : ℝ) ^ (t - 1)) := by
            rw [← ENNReal.ofReal_add (by unfold pacBest1Delta; positivity) (by positivity)]
            congr 1
            unfold pacBest1Delta
            have hpow : (2 : ℝ) ^ t = (2 : ℝ) ^ (t - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel ht]
            rw [hpow]; ring
          rwa [hadd] at hstep
        · intro q b hne
          obtain ⟨q₁, S', _, hGr1, hF1⟩ := GoodSub.bind_support Gr F hne
          obtain ⟨hS', hsub', _, hdel1⟩ := hGr_supp q₁ S' hGr1
          obtain ⟨hS'', _, hsupp2⟩ := hF_spec q₁ S' hGr1
          obtain ⟨hbS', hdel2⟩ := hsupp2 (q - q₁) b hF1
          refine ⟨hsub' hbS', ?_⟩
          have htri := P.delta_triangle (P.bestOf S hS) (P.bestOf S' hS') b
          have hsum : pacBest1Eps ε t + ε * ((4 : ℝ) / 5) ^ t = ε * ((4 : ℝ) / 5) ^ (t - 1) := by
            unfold pacBest1Eps
            have hpow : ((4 : ℝ) / 5) ^ t = ((4 : ℝ) / 5) ^ (t - 1) * (4 / 5) := by
              rw [← pow_succ, Nat.sub_add_cancel ht]
            rw [hpow]; ring
          linarith
        · intro q b hne
          rw [haltProb_bind] at hne
          have hex : ∃ q₁ ∈ Finset.range (q + 1), ∃ S' : Finset (Fin n),
              haltProb (pacBest1Round S (pacBest1M ε δ t)) P q₁ S' ≠ 0 ∧
              haltProb (pacBest1Aux ε δ dflt fuel (t + 1) S') P (q - q₁) b ≠ 0 := by
            by_contra hall
            push_neg at hall
            apply hne
            refine Finset.sum_eq_zero fun q₁ hq₁ => ENNReal.tsum_eq_zero.mpr fun S' => ?_
            by_cases h1 : haltProb (pacBest1Round S (pacBest1M ε δ t)) P q₁ S' = 0
            · simp [h1]
            · simp [hall q₁ hq₁ S' h1]
          obtain ⟨q₁, hq₁, S', h1, h2⟩ := hex
          have hq1_le : q₁ ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq₁)
          obtain ⟨hq1_eq, hsub', hS', hcard'⟩ := hGr_det q₁ S' h1
          have hle : S'.card ≤ fuel + 1 := by omega
          have hspec2 := (pacBest1Aux_guarantee P dflt hε0 hε1 hδ0 hδ1 fuel (t + 1) S' hS' (by omega) hle).choose_spec.2.2 (q - q₁) b h2
          obtain ⟨hbS', hq2_le⟩ := hspec2
          refine ⟨hsub' hbS', ?_⟩
          obtain ⟨_, _, hm_lt⟩ := pacBest1M_props hε0 hε1 hδ0 hδ1 ht
          have hq_eq : (q : ℝ) = (q₁ : ℝ) + ((q - q₁ : ℕ) : ℝ) := by
            exact_mod_cast (Nat.add_sub_of_le hq1_le).symm
          have hdiv_le : ((S.card / 2 : ℕ) : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show S.card / 2 ≤ S.card - 1 by omega)
          have hnext_le : ((S'.card - 1 : ℕ) : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) / 2 := by
            have hnat : 2 * (S'.card - 1) ≤ S.card - 1 := by omega
            have hR : (2 : ℝ) * ((S'.card - 1 : ℕ) : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have hlog_pos : 0 < Real.log (1 / δ) := by
            refine Real.log_pos ?_; rw [lt_div_iff₀ hδ0]; linarith
          have hphi_pos : 0 ≤ pacBest1Phi (t + 1) := by
            unfold pacBest1Phi; positivity
          have hq1_bd : (q₁ : ℝ) ≤ 13 * ((S.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / δ) *
              (((25 : ℝ) / 16) ^ (t - 1) * ((t + 2 : ℕ) : ℝ)) := by
            rw [hq1_eq, Nat.cast_mul]
            have hm_nonneg : (0 : ℝ) ≤ (pacBest1M ε δ t : ℝ) := Nat.cast_nonneg _
            have h1' : ((S.card / 2 : ℕ) : ℝ) * (pacBest1M ε δ t : ℝ) ≤
                ((S.card - 1 : ℕ) : ℝ) * (pacBest1M ε δ t : ℝ) :=
              mul_le_mul_of_nonneg_right hdiv_le hm_nonneg
            have h2' : ((S.card - 1 : ℕ) : ℝ) * (pacBest1M ε δ t : ℝ) ≤
                ((S.card - 1 : ℕ) : ℝ) * (13 * ε⁻¹ ^ 2 * ((25 : ℝ) / 16) ^ (t - 1) * ((t + 2 : ℕ) : ℝ) * Real.log (1 / δ)) :=
              mul_le_mul_of_nonneg_left hm_lt.le (Nat.cast_nonneg _)
            linarith
          have hq2_bd : ((q - q₁ : ℕ) : ℝ) ≤ 13 * ((S.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / δ) *
              ((1 / 2) * pacBest1Phi (t + 1)) := by
            have hcoef_nonneg : 0 ≤ 13 * ε⁻¹ ^ 2 * Real.log (1 / δ) * pacBest1Phi (t + 1) := by positivity
            have h1' : 13 * ((S'.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / δ) * pacBest1Phi (t + 1) ≤
                13 * (((S.card - 1 : ℕ) : ℝ) / 2) * ε⁻¹ ^ 2 * Real.log (1 / δ) * pacBest1Phi (t + 1) := by
              nlinarith
            linarith
          have hstep := pacBest1Phi_step ht
          set A : ℝ := 13 * ((S.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / δ)
          calc (q : ℝ) = (q₁ : ℝ) + ((q - q₁ : ℕ) : ℝ) := hq_eq
            _ ≤ A * (((25 : ℝ) / 16) ^ (t - 1) * ((t + 2 : ℕ) : ℝ)) + A * ((1 / 2) * pacBest1Phi (t + 1)) := by linarith
            _ = A * (((25 : ℝ) / 16) ^ (t - 1) * ((t + 2 : ℕ) : ℝ) + (1 / 2) * pacBest1Phi (t + 1)) := by ring
            _ = A * pacBest1Phi t := by rw [hstep]

-- Lemma 4.1 for PACBest1 and PACWorst1

theorem pacBest1_guarantee {n : ℕ} (P : AdmissibleMatrix n)
    (S : Finset (Fin n)) (hS : S.Nonempty) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ G : GoodSub (pacBest1 S hS ε δ) P,
      1 ≤ G.mass + ENNReal.ofReal δ ∧
      (∀ q b, G.val (q, b) ≠ 0 → b ∈ S ∧ P.delta (P.bestOf S hS) b ≤ ε) ∧
      (∀ q b, haltProb (pacBest1 S hS ε δ) P q b ≠ 0 →
        b ∈ S ∧ (q : ℝ) ≤ (C_best1 : ℝ) * ((S.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / δ)) ∧
      G.cost ≤ ENNReal.ofReal ((C_best1 : ℝ) * ((S.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / δ)) := by
  obtain ⟨G, hmass, hsupp, hdet⟩ :=
    pacBest1Aux_guarantee P (S.min' hS) hε0 hε1 hδ0 hδ1 S.card 1 S hS le_rfl (Nat.le_succ _)
  have hphi1 : 13 * pacBest1Phi 1 ≤ (C_best1 : ℝ) := by
    unfold pacBest1Phi C_best1; norm_num
  have hlog_pos : 0 < Real.log (1 / δ) := by
    refine Real.log_pos ?_; rw [lt_div_iff₀ hδ0]; linarith
  have hdet' : ∀ q b, haltProb (pacBest1 S hS ε δ) P q b ≠ 0 →
      b ∈ S ∧ (q : ℝ) ≤ (C_best1 : ℝ) * ((S.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / δ) := by
    intro q b hne
    obtain ⟨hbS, hq⟩ := hdet q b hne
    refine ⟨hbS, ?_⟩
    have hnn : 0 ≤ ((S.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / δ) := by positivity
    nlinarith
  refine ⟨G, by simpa using hmass, by simpa using hsupp, hdet', ?_⟩
  set B : ℝ := (C_best1 : ℝ) * ((S.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / δ)
  rw [GoodSub.cost_eq_tsum]
  calc (∑' q : ℕ, ∑' b : Fin n, (q : ℝ≥0∞) * G.val (q, b))
      ≤ ∑' q : ℕ, ∑' b : Fin n, ENNReal.ofReal B * G.val (q, b) := by
        refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun b => ?_
        by_cases h0 : G.val (q, b) = 0
        · simp [h0]
        · have hh : haltProb (pacBest1 S hS ε δ) P q b ≠ 0 :=
            ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr h0) (G.dom q b))
          have hqB : (q : ℝ≥0∞) ≤ ENNReal.ofReal B := by
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (hdet' q b hh).2
          exact mul_le_mul_right' hqB _
    _ = ENNReal.ofReal B * G.mass := by
        rw [GoodSub.mass_eq_tsum, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun q => ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal B * 1 := mul_le_mul_left' G.mass_le_one _
    _ = ENNReal.ofReal B := mul_one _

theorem pacWorst1_guarantee {n : ℕ} (P : AdmissibleMatrix n)
    (S : Finset (Fin n)) (hS : S.Nonempty) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ G : GoodSub (pacWorst1 S hS ε δ) P,
      1 ≤ G.mass + ENNReal.ofReal δ ∧
      (∀ q a, G.val (q, a) ≠ 0 → a ∈ S ∧ P.delta a (P.worstOf S hS) ≤ ε) ∧
      (∀ q a, haltProb (pacWorst1 S hS ε δ) P q a ≠ 0 →
        a ∈ S ∧ (q : ℝ) ≤ (C_best1 : ℝ) * ((S.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / δ)) ∧
      G.cost ≤ ENNReal.ofReal ((C_best1 : ℝ) * ((S.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / δ)) := by
  obtain ⟨G, hmass, hsupp, hdet, hcost⟩ := pacBest1_guarantee P.rev S hS hε0 hε1 hδ0 hδ1
  refine ⟨G.reverse, hmass, ?_, ?_, hcost⟩
  · intro q a hne
    obtain ⟨haS, hdel⟩ := hsupp q a hne
    refine ⟨haS, ?_⟩
    rw [P.rev_delta, P.delta_symm] at hdel
    exact hdel
  · intro q a hne
    dsimp only [pacWorst1] at hne
    rw [haltProb_reverse] at hne
    exact hdet q a hne

-- Section 7: Layer 2 Phase A - Reduce (Lemmas 5.1 and 5.2)

def C_A : ℕ := 98342890

def reduceEps (ε : ℝ) (t : ℕ) : ℝ :=
  (ε / 40) * ((19 : ℝ) / 20) ^ (t - 1)

def reduceEta (ε : ℝ) (t : ℕ) : ℝ :=
  reduceEps ε t / 4

def reduceDeltaT (δ : ℝ) (t : ℕ) : ℝ :=
  δ / (4 * (2 : ℝ) ^ t)

def reduceDeltaTJ (δ : ℝ) (t j : ℕ) : ℝ :=
  reduceDeltaT δ t / (2 : ℝ) ^ j

def reduceM (k' : ℕ) (ε δ : ℝ) (t j : ℕ) : ℕ :=
  Nat.ceil (8 * (reduceEps ε t)⁻¹ ^ 2 * Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j))

def reduceH {n : ℕ} (S_cur : Finset (Fin n)) (p : Fin n) (f : Fin n → ℕ) (m : ℕ) (η : ℝ) :
    Finset (Fin n) :=
  (S_cur.erase p).filter (fun x => (m : ℝ) * (1 / 2 + η) < (f x : ℝ))

def reduceL {n : ℕ} (S_cur : Finset (Fin n)) (p : Fin n) (f : Fin n → ℕ) (m : ℕ) (η : ℝ) :
    Finset (Fin n) :=
  (S_cur.erase p).filter (fun x => (f x : ℝ) < (m : ℝ) * (1 / 2 - η))

def reduceMset {n : ℕ} (S_cur : Finset (Fin n)) (p : Fin n) (f : Fin n → ℕ) (m : ℕ) (η : ℝ) :
    Finset (Fin n) :=
  S_cur \ (reduceH S_cur p f m η ∪ reduceL S_cur p f m η)

def reduceBranch {n : ℕ} (S_cur : Finset (Fin n)) (p : Fin n) (f : Fin n → ℕ) (m : ℕ) (η : ℝ) :
    Option (Finset (Fin n)) :=
  let H := reduceH S_cur p f m η
  let M := reduceMset S_cur p f m η
  let mc := S_cur.card
  if mc ≤ 4 * H.card ∧ 4 * H.card ≤ 3 * mc then some H
  else if 4 * H.card < mc ∧ mc ≤ 4 * (H ∪ M).card ∧ 4 * (H ∪ M).card ≤ 3 * mc then some (H ∪ M)
  else if 4 * H.card < mc ∧ 3 * mc < 4 * (H ∪ M).card then
    let M' := ((M.sort (· ≤ ·)).take ((M.card + 1) / 2)).toFinset
    some (H ∪ M')
  else none

-- Helper order lemmas for Lemma 5.1(2)

lemma subTop_disjoint_bad {n : ℕ} (P : AdmissibleMatrix n)
    {S' BadSet : Finset (Fin n)} {k' : ℕ}
    (hcard : k' < (S' \ BadSet).card)
    (hgt : ∀ x ∈ S' \ BadSet, ∀ y ∈ BadSet, P.gt x y) :
    ∀ a ∈ P.subTop S' k', a ∉ BadSet := by
  intro a ha hBad
  have hsub : S' \ BadSet ⊆ S'.filter (fun x => P.gt x a) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hgt x hx a hBad⟩
  have hle : (S' \ BadSet).card ≤ P.subRank S' a := Finset.card_le_card hsub
  have hlt : P.subRank S' a < k' := (Finset.mem_filter.mp ha).2
  omega

lemma subTop_eq_of_subset {n : ℕ} (P : AdmissibleMatrix n)
    {S' S_cur : Finset (Fin n)} {k' : ℕ}
    (hS' : S' ⊆ S_cur) (hk' : k' ≤ S'.card) (hT : P.subTop S_cur k' ⊆ S') :
    P.subTop S' k' = P.subTop S_cur k' := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro u hu
    refine Finset.mem_filter.mpr ⟨hT hu, ?_⟩
    have hle : P.subRank S' u ≤ P.subRank S_cur u :=
      Finset.card_le_card (Finset.filter_subset_filter _ hS')
    exact lt_of_le_of_lt hle (Finset.mem_filter.mp hu).2
  · rw [P.card_subTop hk', P.card_subTop (hk'.trans (Finset.card_le_card hS'))]

-- Lemma 5.1(1), (2), (3): Deterministic size shrinkage, reduction invariant, central pivot non-retry

def ReduceGoodEvent {n : ℕ} (P : AdmissibleMatrix n) (S_cur : Finset (Fin n)) (k' : ℕ)
    (p : Fin n) (m : ℕ) (η : ℝ) (f : Fin n → ℕ) : Prop :=
  let Tstar := P.subTop S_cur k'
  let Wp := (S_cur.erase p).filter (fun x => P.gt x p)
  let Wm := (S_cur.erase p).filter (fun x => P.gt p x)
  let Afar := Wp.filter (fun x => 2 * η < P.delta x p)
  let Bfar := Wm.filter (fun x => 2 * η < P.delta p x)
  let H := reduceH S_cur p f m η
  let Lset := reduceL S_cur p f m η
  let M := reduceMset S_cur p f m η
  (∀ u ∈ Tstar ∩ Wp, u ∉ Lset) ∧
  (∀ u ∈ Tstar ∩ Afar, u ∈ H) ∧
  (((H ∩ Wm).card : ℝ) < (S_cur.card : ℝ) / 8) ∧
  (((Lset ∩ Wp).card : ℝ) < (S_cur.card : ℝ) / 8) ∧
  ((((H ∪ M) ∩ Bfar).card : ℝ) < (S_cur.card : ℝ) / 8) ∧
  (((M ∩ (Afar ∪ Bfar)).card : ℝ) < (S_cur.card : ℝ) / 8)

lemma reduce_partition_props {n : ℕ} (S_cur : Finset (Fin n)) (p : Fin n) (hp : p ∈ S_cur)
    (f : Fin n → ℕ) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    let H := reduceH S_cur p f m η
    let Lset := reduceL S_cur p f m η
    let M := reduceMset S_cur p f m η
    H ⊆ S_cur.erase p ∧ Lset ⊆ S_cur.erase p ∧ M ⊆ S_cur ∧ p ∈ M ∧
    Disjoint H Lset ∧ Disjoint H M ∧ Disjoint Lset M ∧
    H ∪ M = S_cur \ Lset ∧ (H ∪ M).card + Lset.card = S_cur.card ∧
    (H ∪ M).card = H.card + M.card := by
  dsimp only
  set H := reduceH S_cur p f m η
  set Lset := reduceL S_cur p f m η
  set M := reduceMset S_cur p f m η
  have hHs : H ⊆ S_cur.erase p := Finset.filter_subset _ _
  have hLs : Lset ⊆ S_cur.erase p := Finset.filter_subset _ _
  have hMs : M ⊆ S_cur := Finset.sdiff_subset
  have hpH : p ∉ H := fun h => (Finset.mem_erase.mp (hHs h)).1 rfl
  have hpL : p ∉ Lset := fun h => (Finset.mem_erase.mp (hLs h)).1 rfl
  have hpM : p ∈ M := Finset.mem_sdiff.mpr ⟨hp, Finset.notMem_union.mpr ⟨hpH, hpL⟩⟩
  have hdisjHL : Disjoint H Lset := by
    rw [Finset.disjoint_left]
    intro x hxH hxL
    have h1 := (Finset.mem_filter.mp hxH).2
    have h2 := (Finset.mem_filter.mp hxL).2
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hdisjHM : Disjoint H M := by
    rw [Finset.disjoint_left]
    intro x hxH hxM
    exact (Finset.mem_sdiff.mp hxM).2 (Finset.mem_union_left _ hxH)
  have hdisjLM : Disjoint Lset M := by
    rw [Finset.disjoint_left]
    intro x hxL hxM
    exact (Finset.mem_sdiff.mp hxM).2 (Finset.mem_union_right _ hxL)
  have hHM_eq : H ∪ M = S_cur \ Lset := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, M, reduceMset]
    constructor
    · rintro (hxH | ⟨hxS, hnot⟩)
      · exact ⟨Finset.mem_of_mem_erase (hHs hxH), Finset.disjoint_left.mp hdisjHL hxH⟩
      · exact ⟨hxS, fun hxL => hnot (Or.inr hxL)⟩
    · rintro ⟨hxS, hxL⟩
      by_cases hxH : x ∈ H
      · exact Or.inl hxH
      · exact Or.inr ⟨hxS, not_or.mpr ⟨hxH, hxL⟩⟩
  have hLsub : Lset ⊆ S_cur := hLs.trans (Finset.erase_subset _ _)
  have hcard1 : (H ∪ M).card + Lset.card = S_cur.card := by
    rw [hHM_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hLsub]
    have := Finset.card_le_card hLsub
    omega
  have hcard2 : (H ∪ M).card = H.card + M.card := Finset.card_union_of_disjoint hdisjHM
  exact ⟨hHs, hLs, hMs, hpM, hdisjHL, hdisjHM, hdisjLM, hHM_eq, hcard1, hcard2⟩

lemma reduceBranch_size_det {n : ℕ} (S_cur : Finset (Fin n)) (k' : ℕ)
    (hk1 : 1 ≤ k') (hbig : 16 * k' < S_cur.card)
    (p : Fin n) (hp : p ∈ S_cur) (f : Fin n → ℕ) (m : ℕ) {η : ℝ} (hη : 0 < η)
    {S' : Finset (Fin n)} (hbr : reduceBranch S_cur p f m η = some S') :
    S' ⊆ S_cur ∧ k' < S'.card ∧ 8 * S'.card ≤ 7 * S_cur.card := by
  obtain ⟨hHs, _, hMs, hpM, _, hdisjHM, _, _, _, hcardHM⟩ := reduce_partition_props S_cur p hp f m hη
  set H := reduceH S_cur p f m η
  set M := reduceMset S_cur p f m η
  set mc := S_cur.card
  dsimp only [reduceBranch] at hbr
  split_ifs at hbr with h1 h2 h3
  · have heq := Option.some.inj hbr; subst heq
    refine ⟨hHs.trans (Finset.erase_subset _ _), by omega, by omega⟩
  · have heq := Option.some.inj hbr; subst heq
    refine ⟨Finset.union_subset (hHs.trans (Finset.erase_subset _ _)) hMs, by omega, by omega⟩
  · have heq := Option.some.inj hbr; subst heq
    set M' := ((M.sort (· ≤ ·)).take ((M.card + 1) / 2)).toFinset
    have hM'_sub : M' ⊆ M := by
      intro x hx
      exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨p, hpM⟩
    have hM'_card : M'.card = (M.card + 1) / 2 := by
      rw [List.toFinset_card_of_nodup (M.sort_nodup (· ≤ ·)).take, List.length_take,
        Finset.length_sort]
      omega
    have hdisjHM' : Disjoint H M' := Finset.disjoint_of_subset_right hM'_sub hdisjHM
    have hS'_card : (H ∪ M').card = H.card + M'.card := Finset.card_union_of_disjoint hdisjHM'
    have hHM_le : (H ∪ M).card ≤ mc :=
      Finset.card_le_card (Finset.union_subset (hHs.trans (Finset.erase_subset _ _)) hMs)
    change H ∪ M' ⊆ S_cur ∧ k' < (H ∪ M').card ∧ 8 * (H ∪ M').card ≤ 7 * mc
    dsimp only [H, M, mc] at h1 h2 h3 hHM_le hcardHM hS'_card hM'_card hMpos hbig ⊢
    exact ⟨Finset.union_subset (hHs.trans (Finset.erase_subset _ _)) (hM'_sub.trans hMs),
      by omega, by omega⟩

lemma reduceBranch_invariant {n : ℕ} (P : AdmissibleMatrix n)
    (S_cur : Finset (Fin n)) (k' : ℕ) (hk1 : 1 ≤ k') (hbig : 16 * k' < S_cur.card)
    (p : Fin n) (hp : p ∈ S_cur) (f : Fin n → ℕ) (m : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hgood : ReduceGoodEvent P S_cur k' p m (γ / 4) f)
    {S' : Finset (Fin n)} (hbr : reduceBranch S_cur p f m (γ / 4) = some S') :
    ∀ a ∈ P.subTop S' k', ∀ b ∈ S_cur \ S', P.gt b a → P.delta b a ≤ γ := by
  set η := γ / 4
  have hη : 0 < η := by positivity
  obtain ⟨hHs, hLs, hMs, hpM, hdisjHL, hdisjHM, hdisjLM, hHM_eq, _, hcardHM⟩ :=
    reduce_partition_props S_cur p hp f m hη
  obtain ⟨hS'_sub, hk'_lt, _⟩ := reduceBranch_size_det S_cur k' hk1 hbig p hp f m hη hbr
  set Tstar := P.subTop S_cur k'
  set Wp := (S_cur.erase p).filter (fun x => P.gt x p)
  set Wm := (S_cur.erase p).filter (fun x => P.gt p x)
  set Afar := Wp.filter (fun x => 2 * η < P.delta x p)
  set Bfar := Wm.filter (fun x => 2 * η < P.delta p x)
  set H := reduceH S_cur p f m η
  set Lset := reduceL S_cur p f m η
  set M := reduceMset S_cur p f m η
  set mc := S_cur.card
  rcases hgood with ⟨hE1, hE2, hE3, hE4, hE5a, hE5b⟩
  -- Helper: any x ∈ S_cur \ Bfar is strictly better than any y ∈ Bfar
  have hBfar_order : ∀ x ∈ S_cur, x ∉ Bfar → ∀ y ∈ Bfar, P.gt x y := by
    intro x hxS hxnot y hyB
    have hyW : y ∈ Wm := (Finset.mem_filter.mp hyB).1
    have hy_lt : P.gt p y := (Finset.mem_filter.mp hyW).2
    have hy_far : 2 * η < P.delta p y := (Finset.mem_filter.mp hyB).2
    rcases P.gt_or_ge x y with hgt | hge
    · exact hgt
    · exfalso
      apply hxnot
      have hpx : P.gt p x := P.gt_of_gt_ge hy_lt hge
      have hxne : x ≠ p := (P.gt_ne hpx).symm
      have hdel : P.delta p y ≤ P.delta p x :=
        P.delta_mono_chain (P.ge_refl p) (P.ge_of_gt hy_lt) hge
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxne, hxS⟩, hpx⟩,
        lt_of_lt_of_le hy_far hdel⟩
  have hη_eq : η = γ / 4 := rfl
  dsimp only [reduceBranch] at hbr
  split_ifs at hbr with h1 h2 h3
  · -- Case 1: S' = H
    have heq := Option.some.inj hbr; subst heq
    have hH_gt : k' < (H \ Wm).card := by
      have hsub_eq : (H \ Wm).card + (H ∩ Wm).card = H.card := Finset.card_sdiff_add_card_inter H Wm
      have hE3' : 8 * (H ∩ Wm).card < mc := by
        have hR : ((8 * (H ∩ Wm).card : ℕ) : ℝ) < (mc : ℝ) := by
          push_cast; linarith
        exact_mod_cast hR
      change mc ≤ 4 * H.card ∧ 4 * H.card ≤ 3 * mc at h1
      omega
    have hWm_ord : ∀ x ∈ H \ Wm, ∀ y ∈ Wm, P.gt x y := by
      intro x hx y hy
      have hxH : x ∈ H := (Finset.mem_sdiff.mp hx).1
      have hxE : x ∈ S_cur.erase p := hHs hxH
      have hxne : x ≠ p := (Finset.mem_erase.mp hxE).1
      have hxp : P.gt x p := by
        rcases P.trichotomy x p hxne with hgt | hlt
        · exact hgt
        · exfalso; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxE, hlt⟩)
      exact P.trans x p y hxp (Finset.mem_filter.mp hy).2
    intro a ha b hb hba
    have haNotWm : a ∉ Wm := subTop_disjoint_bad P hH_gt hWm_ord a ha
    have haE : a ∈ S_cur.erase p := hHs (P.subTop_subset H k' ha)
    have hap : P.gt a p := by
      rcases P.trichotomy a p (Finset.mem_erase.mp haE).1 with hgt | hlt
      · exact hgt
      · exfalso; exact haNotWm (Finset.mem_filter.mpr ⟨haE, hlt⟩)
    have hbp : P.gt b p := P.trans b a p hba hap
    have hbS : b ∈ S_cur := (Finset.mem_sdiff.mp hb).1
    have hbNotH : b ∉ H := (Finset.mem_sdiff.mp hb).2
    have hbWp : b ∈ Wp := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨P.gt_ne hbp, hbS⟩, hbp⟩
    by_cases hbT : b ∈ Tstar
    · have hbNotFar : b ∉ Afar := fun hfar => hbNotH (hE2 b (Finset.mem_inter.mpr ⟨hbT, hfar⟩))
      have hdel_bp : P.delta b p ≤ 2 * η := by
        by_contra hlt; push_neg at hlt
        exact hbNotFar (Finset.mem_filter.mpr ⟨hbWp, hlt⟩)
      have hmono := P.delta_mono_chain (P.ge_refl b) (P.ge_of_gt hba) (P.ge_of_gt hap)
      linarith
    · have hexU : ∃ u ∈ Tstar, u ∉ H := by
        by_contra hall
        push_neg at hall
        have heqT : P.subTop H k' = Tstar := subTop_eq_of_subset P hS'_sub (le_of_lt hk'_lt) hall
        have haT : a ∈ Tstar := heqT ▸ ha
        have hgt_ab : P.gt a b := P.gt_of_subTop_subBot haT (Finset.mem_sdiff.mpr ⟨hbS, hbT⟩)
        exact P.gt_asymm hba hgt_ab
      obtain ⟨u, huT, huNotH⟩ := hexU
      have hub : P.gt u b := P.gt_of_subTop_subBot huT (Finset.mem_sdiff.mpr ⟨hbS, hbT⟩)
      have hup : P.gt u p := P.trans u b p hub hbp
      have huWp : u ∈ Wp := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨P.gt_ne hup, P.subTop_subset S_cur k' huT⟩, hup⟩
      have huNotFar : u ∉ Afar := fun hfar => huNotH (hE2 u (Finset.mem_inter.mpr ⟨huT, hfar⟩))
      have hdel_up : P.delta u p ≤ 2 * η := by
        by_contra hlt; push_neg at hlt
        exact huNotFar (Finset.mem_filter.mpr ⟨huWp, hlt⟩)
      have hmono := P.delta_mono_chain (P.ge_of_gt hub) (P.ge_of_gt hba) (P.ge_of_gt hap)
      linarith
  · -- Case 2: S' = H ∪ M
    have heq := Option.some.inj hbr; subst heq
    have hHM_gt : k' < ((H ∪ M) \ Bfar).card := by
      have hsub_eq : ((H ∪ M) \ Bfar).card + ((H ∪ M) ∩ Bfar).card = (H ∪ M).card :=
        Finset.card_sdiff_add_card_inter _ _
      have hE5a' : 8 * ((H ∪ M) ∩ Bfar).card < mc := by
        have hR : ((8 * ((H ∪ M) ∩ Bfar).card : ℕ) : ℝ) < (mc : ℝ) := by
          push_cast; linarith
        exact_mod_cast hR
      change 4 * H.card < mc ∧ mc ≤ 4 * (H ∪ M).card ∧ 4 * (H ∪ M).card ≤ 3 * mc at h2
      omega
    intro a ha b hb hba
    have haNotBfar : a ∉ Bfar :=
      subTop_disjoint_bad P hHM_gt (fun x hx y hy => hBfar_order x (hS'_sub (Finset.mem_sdiff.mp hx).1) (Finset.mem_sdiff.mp hx).2 y hy) a ha
    have hbS : b ∈ S_cur := (Finset.mem_sdiff.mp hb).1
    have hbL : b ∈ Lset := by
      have hbnot : b ∉ H ∪ M := (Finset.mem_sdiff.mp hb).2
      rw [hHM_eq] at hbnot
      by_contra hnotL; exact hbnot (Finset.mem_sdiff.mpr ⟨hbS, hnotL⟩)
    have hbne : b ≠ p := (Finset.mem_erase.mp (hLs hbL)).1
    have hpb : P.gt p b := by
      rcases P.trichotomy b p hbne with hbp | hpb
      · exfalso
        have hbWp : b ∈ Wp := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbne, hbS⟩, hbp⟩
        by_cases hbT : b ∈ Tstar
        · exact hE1 b (Finset.mem_inter.mpr ⟨hbT, hbWp⟩) hbL
        · have hTsub : Tstar ⊆ H ∪ M := by
            intro u huT
            have hub : P.gt u b := P.gt_of_subTop_subBot huT (Finset.mem_sdiff.mpr ⟨hbS, hbT⟩)
            have hup : P.gt u p := P.trans u b p hub hbp
            have huS : u ∈ S_cur := P.subTop_subset S_cur k' huT
            have huWp : u ∈ Wp := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨P.gt_ne hup, huS⟩, hup⟩
            have huNotL : u ∉ Lset := hE1 u (Finset.mem_inter.mpr ⟨huT, huWp⟩)
            rw [hHM_eq]; exact Finset.mem_sdiff.mpr ⟨huS, huNotL⟩
          have heqT : P.subTop (H ∪ M) k' = Tstar := subTop_eq_of_subset P hS'_sub (le_of_lt hk'_lt) hTsub
          have haT : a ∈ Tstar := heqT ▸ ha
          exact P.gt_asymm hba (P.gt_of_subTop_subBot haT (Finset.mem_sdiff.mpr ⟨hbS, hbT⟩))
      · exact hpb
    have hpa : P.gt p a := P.trans p b a hpb hba
    have haWm : a ∈ Wm := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(P.gt_ne hpa).symm, hS'_sub (P.subTop_subset _ k' ha)⟩, hpa⟩
    have hdel_pa : P.delta p a ≤ 2 * η := by
      by_contra hlt; push_neg at hlt
      exact haNotBfar (Finset.mem_filter.mpr ⟨haWm, hlt⟩)
    have hmono := P.delta_mono_chain (P.ge_of_gt hpb) (P.ge_of_gt hba) (P.ge_refl a)
    linarith
  · -- Case 3: S' = H ∪ M'
    have heq := Option.some.inj hbr; subst heq
    set M' := ((M.sort (· ≤ ·)).take ((M.card + 1) / 2)).toFinset
    have hM'_sub : M' ⊆ M := fun x hx =>
      (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨p, hpM⟩
    have hM'_card : M'.card = (M.card + 1) / 2 := by
      rw [List.toFinset_card_of_nodup (M.sort_nodup (· ≤ ·)).take, List.length_take,
        Finset.length_sort]
      omega
    have hS'_gt : k' < ((H ∪ M') \ Bfar).card := by
      have h1' : (M' \ Bfar).card ≤ ((H ∪ M') \ Bfar).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.subset_union_right (Finset.Subset.refl _))
      have h2' : (M' \ Bfar).card + (M' ∩ Bfar).card = M'.card := Finset.card_sdiff_add_card_inter M' Bfar
      have h3' : (M' ∩ Bfar).card ≤ (M ∩ (Afar ∪ Bfar)).card :=
        Finset.card_le_card (Finset.inter_subset_inter hM'_sub Finset.subset_union_right)
      have hE5b' : 8 * (M ∩ (Afar ∪ Bfar)).card < mc := by
        have hR : ((8 * (M ∩ (Afar ∪ Bfar)).card : ℕ) : ℝ) < (mc : ℝ) := by
          push_cast; linarith
        exact_mod_cast hR
      change 4 * H.card < mc ∧ 3 * mc < 4 * (H ∪ M).card at h3
      omega
    intro a ha b hb hba
    have haS : a ∈ S_cur := hS'_sub (P.subTop_subset _ k' ha)
    have haNotBfar : a ∉ Bfar :=
      subTop_disjoint_bad P hS'_gt (fun x hx y hy => hBfar_order x (hS'_sub (Finset.mem_sdiff.mp hx).1) (Finset.mem_sdiff.mp hx).2 y hy) a ha
    have hbS : b ∈ S_cur := (Finset.mem_sdiff.mp hb).1
    have hbNotH : b ∉ H := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ h)
    have hbNotAfar : b ∉ Afar := by
      intro hbA
      have hbWp : b ∈ Wp := (Finset.mem_filter.mp hbA).1
      have hbp : P.gt b p := (Finset.mem_filter.mp hbWp).2
      have hdel_bp : 2 * η < P.delta b p := (Finset.mem_filter.mp hbA).2
      by_cases hbT : b ∈ Tstar
      · exact hbNotH (hE2 b (Finset.mem_inter.mpr ⟨hbT, hbA⟩))
      · have hTsub : Tstar ⊆ H ∪ M' := by
          intro u huT
          have hub : P.gt u b := P.gt_of_subTop_subBot huT (Finset.mem_sdiff.mpr ⟨hbS, hbT⟩)
          have hup : P.gt u p := P.trans u b p hub hbp
          have huS : u ∈ S_cur := P.subTop_subset S_cur k' huT
          have huWp : u ∈ Wp := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨P.gt_ne hup, huS⟩, hup⟩
          have hdel_up : 2 * η < P.delta u p :=
            lt_of_lt_of_le hdel_bp (P.delta_mono_chain (P.ge_of_gt hub) (P.ge_of_gt hbp) (P.ge_refl p))
          have huA : u ∈ Afar := Finset.mem_filter.mpr ⟨huWp, hdel_up⟩
          exact Finset.mem_union_left _ (hE2 u (Finset.mem_inter.mpr ⟨huT, huA⟩))
        have heqT : P.subTop (H ∪ M') k' = Tstar := subTop_eq_of_subset P hS'_sub (le_of_lt hk'_lt) hTsub
        have haT : a ∈ Tstar := heqT ▸ ha
        exact P.gt_asymm hba (P.gt_of_subTop_subBot haT (Finset.mem_sdiff.mpr ⟨hbS, hbT⟩))
    rcases P.gt_or_ge p b with hpb | hbp
    · have hpa : P.gt p a := P.trans p b a hpb hba
      have haWm : a ∈ Wm := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(P.gt_ne hpa).symm, haS⟩, hpa⟩
      have hdel_pa : P.delta p a ≤ 2 * η := by
        by_contra hlt; push_neg at hlt; exact haNotBfar (Finset.mem_filter.mpr ⟨haWm, hlt⟩)
      have hmono := P.delta_mono_chain (P.ge_of_gt hpb) (P.ge_of_gt hba) (P.ge_refl a)
      linarith
    · rcases P.gt_or_ge p a with hpa | hap
      · have haWm : a ∈ Wm := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(P.gt_ne hpa).symm, haS⟩, hpa⟩
        have hdel_pa : P.delta p a ≤ 2 * η := by
          by_contra hlt; push_neg at hlt; exact haNotBfar (Finset.mem_filter.mpr ⟨haWm, hlt⟩)
        have hdel_bp : P.delta b p ≤ 2 * η := by
          rcases hbp with hgt | rfl
          · have hbWp : b ∈ Wp := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨P.gt_ne hgt, hbS⟩, hgt⟩
            by_contra hlt; push_neg at hlt; exact hbNotAfar (Finset.mem_filter.mpr ⟨hbWp, hlt⟩)
          · rw [P.delta_self]; linarith
        have htri := P.delta_triangle b p a
        linarith
      · have hbp' : P.gt b p := P.gt_of_gt_ge hba hap
        have hbWp : b ∈ Wp := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨P.gt_ne hbp', hbS⟩, hbp'⟩
        have hdel_bp : P.delta b p ≤ 2 * η := by
          by_contra hlt; push_neg at hlt; exact hbNotAfar (Finset.mem_filter.mpr ⟨hbWp, hlt⟩)
        have hmono := P.delta_mono_chain (P.ge_refl b) (P.ge_of_gt hba) hap
        linarith

lemma reduceBranch_central_nonretry {n : ℕ} (P : AdmissibleMatrix n)
    (S_cur : Finset (Fin n)) (k' : ℕ)
    (p : Fin n) (hp : p ∈ S_cur) (f : Fin n → ℕ) (m : ℕ) {η : ℝ} (hη : 0 < η)
    (hgood : ReduceGoodEvent P S_cur k' p m η f)
    (hlo : 3 * S_cur.card ≤ 8 * (P.subRank S_cur p + 1))
    (hhi : 8 * (P.subRank S_cur p + 1) ≤ 5 * S_cur.card) :
    (reduceBranch S_cur p f m η).isSome := by
  obtain ⟨hHs, hLs, _, _, _, _, _, _, hcard_tot, _⟩ := reduce_partition_props S_cur p hp f m hη
  rcases hgood with ⟨_, _, hE3, hE4, _, _⟩
  set Wp := (S_cur.erase p).filter (fun x => P.gt x p)
  set Wm := (S_cur.erase p).filter (fun x => P.gt p x)
  set H := reduceH S_cur p f m η
  set Lset := reduceL S_cur p f m η
  set M := reduceMset S_cur p f m η
  set mc := S_cur.card
  have hWp_card : Wp.card = P.subRank S_cur p := by
    unfold AdmissibleMatrix.subRank
    congr 1; ext x
    simp only [Wp, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hxS⟩, hgt⟩; exact ⟨hxS, hgt⟩
    · rintro ⟨hxS, hgt⟩; exact ⟨⟨P.gt_ne hgt, hxS⟩, hgt⟩
  have hWm_card : Wm.card = mc - (P.subRank S_cur p + 1) := by
    have hdisj : Disjoint Wp Wm := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact P.gt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    have hunion : Wp ∪ Wm = S_cur.erase p := by
      ext x
      simp only [Wp, Wm, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ⟨hne, hxS⟩
        rcases P.trichotomy x p hne with h1 | h2
        · exact Or.inl ⟨⟨hne, hxS⟩, h1⟩
        · exact Or.inr ⟨⟨hne, hxS⟩, h2⟩
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem hp, hWp_card] at htot
    have hlt := P.subRank_lt_card hp
    omega
  have hH_le : H.card ≤ Wp.card + (H ∩ Wm).card := by
    have hsub : H ⊆ Wp ∪ (H ∩ Wm) := by
      intro x hxH
      have hxE := hHs hxH
      rcases P.trichotomy x p (Finset.mem_erase.mp hxE).1 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxE, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxH, Finset.mem_filter.mpr ⟨hxE, h2⟩⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hL_le : Lset.card ≤ Wm.card + (Lset ∩ Wp).card := by
    have hsub : Lset ⊆ Wm ∪ (Lset ∩ Wp) := by
      intro x hxL
      have hxE := hLs hxL
      rcases P.trichotomy x p (Finset.mem_erase.mp hxE).1 with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxL, Finset.mem_filter.mpr ⟨hxE, h1⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxE, h2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hE3' : 8 * (H ∩ Wm).card < mc := by
    have hR : ((8 * (H ∩ Wm).card : ℕ) : ℝ) < (mc : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  have hE4' : 8 * (Lset ∩ Wp).card < mc := by
    have hR : ((8 * (Lset ∩ Wp).card : ℕ) : ℝ) < (mc : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  have hH_ub : 4 * H.card ≤ 3 * mc := by omega
  have hHM_lb : mc ≤ 4 * (H ∪ M).card := by omega
  dsimp only [reduceBranch]
  change (if mc ≤ 4 * H.card ∧ 4 * H.card ≤ 3 * mc then some H
    else if 4 * H.card < mc ∧ mc ≤ 4 * (H ∪ M).card ∧ 4 * (H ∪ M).card ≤ 3 * mc then some (H ∪ M)
    else if 4 * H.card < mc ∧ 3 * mc < 4 * (H ∪ M).card then
      some (H ∪ ((M.sort (· ≤ ·)).take ((M.card + 1) / 2)).toFinset)
    else none).isSome
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rfl
  · omega

-- Lemma 5.1 failure probability bound conditioned on pivot p

lemma reduceGoodEvent_fail_le {n : ℕ} (P : AdmissibleMatrix n)
    (S_cur : Finset (Fin n)) (k' : ℕ) (hk1 : 1 ≤ k') (hbig : 16 * k' < S_cur.card)
    (p : Fin n) (hp : p ∈ S_cur)
    (q : Fin n → QueryPair n) (hq : ∀ x (hx : x ∈ S_cur.erase p), q x = ⟨(x, p), (Finset.mem_erase.mp hx).1⟩)
    (m : ℕ) {η β : ℝ} (hη : 0 < η) (hβ : 0 < β)
    (hm_exp : Real.exp (-2 * (m : ℝ) * η ^ 2) ≤ β / (64 * (k' : ℝ))) :
    (∑' f : Fin n → ℕ, if ¬ ReduceGoodEvent P S_cur k' p m η f then
      queryListPMF P q m ((S_cur.erase p).sort (· ≤ ·)) f else 0) ≤ ENNReal.ofReal β := by
  set L := (S_cur.erase p).sort (· ≤ ·)
  set hnd := (S_cur.erase p).sort_nodup (· ≤ ·)
  set Tstar := P.subTop S_cur k'
  set Wp := (S_cur.erase p).filter (fun x => P.gt x p)
  set Wm := (S_cur.erase p).filter (fun x => P.gt p x)
  set Afar := Wp.filter (fun x => 2 * η < P.delta x p)
  set Bfar := Wm.filter (fun x => 2 * η < P.delta p x)
  set mc := S_cur.card
  have hmc_pos : (0 : ℝ) < (mc : ℝ) := by exact_mod_cast (show 0 < mc by omega)
  have hk_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk1
  have hk_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk1
  have hmemL : ∀ x ∈ S_cur.erase p, x ∈ L := fun x hx => (Finset.mem_sort (· ≤ ·)).mpr hx
  have hq_prob : ∀ x (hx : x ∈ S_cur.erase p), P.p (q x).1.1 (q x).1.2 = P.p x p := fun x hx => by
    rw [hq x hx]
  let B1 : (Fin n → ℕ) → Prop := fun f => ∃ u ∈ Tstar ∩ Wp, (f u : ℝ) < (m : ℝ) * (1 / 2 - η)
  let B2 : (Fin n → ℕ) → Prop := fun f => ∃ u ∈ Tstar ∩ Afar, (f u : ℝ) ≤ (m : ℝ) * (1 / 2 + η)
  let B3 : (Fin n → ℕ) → Prop := fun f => (mc : ℝ) / 8 ≤ (((Wm.filter (fun x => (m : ℝ) * (1 / 2 + η) < (f x : ℝ))).card) : ℝ)
  let B4 : (Fin n → ℕ) → Prop := fun f => (mc : ℝ) / 8 ≤ (((Wp.filter (fun x => (f x : ℝ) < (m : ℝ) * (1 / 2 - η))).card) : ℝ)
  let B5a : (Fin n → ℕ) → Prop := fun f => (mc : ℝ) / 8 ≤ (((Bfar.filter (fun x => (m : ℝ) * (1 / 2 - η) ≤ (f x : ℝ))).card) : ℝ)
  let B5b : (Fin n → ℕ) → Prop := fun f => (mc : ℝ) / 8 ≤ ((((Afar ∪ Bfar).filter (fun x =>
    (f x : ℝ) ≤ (m : ℝ) * (1 / 2 + η) ∧ (m : ℝ) * (1 / 2 - η) ≤ (f x : ℝ))).card) : ℝ)
  have hcover : ∀ f, ¬ ReduceGoodEvent P S_cur k' p m η f →
      B1 f ∨ B2 f ∨ B3 f ∨ B4 f ∨ B5a f ∨ B5b f := by
    intro f hnot
    dsimp only [ReduceGoodEvent] at hnot
    by_contra hall
    dsimp only [B1, B2, B3, B4, B5a, B5b] at hall
    push_neg at hall
    rcases hall with ⟨h1, h2, h3, h4, h5a, h5b⟩
    apply hnot
    obtain ⟨_, _, _, _, _, _, _, hHM_eq, _, _⟩ := reduce_partition_props S_cur p hp f m hη
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu hL
      exact not_lt.mpr (h1 u hu) (Finset.mem_filter.mp hL).2
    · intro u hu
      have huE : u ∈ S_cur.erase p := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).1).1
      exact Finset.mem_filter.mpr ⟨huE, h2 u hu⟩
    · have heq : reduceH S_cur p f m η ∩ Wm = Wm.filter (fun x => (m : ℝ) * (1 / 2 + η) < (f x : ℝ)) := by
        ext x; constructor
        · intro hx; obtain ⟨hxH, hxW⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_filter.mpr ⟨hxW, (Finset.mem_filter.mp hxH).2⟩
        · intro hx; obtain ⟨hxW, hlt⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxW).1, hlt⟩, hxW⟩
      rw [heq]; exact h3
    · have heq : reduceL S_cur p f m η ∩ Wp = Wp.filter (fun x => (f x : ℝ) < (m : ℝ) * (1 / 2 - η)) := by
        ext x; constructor
        · intro hx; obtain ⟨hxL, hxW⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_filter.mpr ⟨hxW, (Finset.mem_filter.mp hxL).2⟩
        · intro hx; obtain ⟨hxW, hlt⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxW).1, hlt⟩, hxW⟩
      rw [heq]; exact h4
    · have heq : (reduceH S_cur p f m η ∪ reduceMset S_cur p f m η) ∩ Bfar =
          Bfar.filter (fun x => (m : ℝ) * (1 / 2 - η) ≤ (f x : ℝ)) := by
        rw [hHM_eq]
        ext x; constructor
        · intro hx; obtain ⟨hxs, hxB⟩ := Finset.mem_inter.mp hx
          have hnotL : x ∉ reduceL S_cur p f m η := (Finset.mem_sdiff.mp hxs).2
          have hxE : x ∈ S_cur.erase p := (Finset.mem_filter.mp (Finset.mem_filter.mp hxB).1).1
          exact Finset.mem_filter.mpr ⟨hxB, not_lt.mp fun hlt => hnotL (Finset.mem_filter.mpr ⟨hxE, hlt⟩)⟩
        · intro hx; obtain ⟨hxB, hle⟩ := Finset.mem_filter.mp hx
          have hxE : x ∈ S_cur.erase p := (Finset.mem_filter.mp (Finset.mem_filter.mp hxB).1).1
          exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hxE,
            fun hL => not_lt.mpr hle (Finset.mem_filter.mp hL).2⟩, hxB⟩
      rw [heq]; exact h5a
    · have heq : reduceMset S_cur p f m η ∩ (Afar ∪ Bfar) =
          (Afar ∪ Bfar).filter (fun x => (f x : ℝ) ≤ (m : ℝ) * (1 / 2 + η) ∧ (m : ℝ) * (1 / 2 - η) ≤ (f x : ℝ)) := by
        ext x; constructor
        · intro hx; obtain ⟨hxM, hxAB⟩ := Finset.mem_inter.mp hx
          have hnotHL : x ∉ reduceH S_cur p f m η ∪ reduceL S_cur p f m η := (Finset.mem_sdiff.mp hxM).2
          have hxE : x ∈ S_cur.erase p := by
            rcases Finset.mem_union.mp hxAB with hxA | hxB
            · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hxA).1).1
            · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hxB).1).1
          exact Finset.mem_filter.mpr ⟨hxAB,
            ⟨not_lt.mp fun h => hnotHL (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxE, h⟩)),
             not_lt.mp fun h => hnotHL (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxE, h⟩))⟩⟩
        · intro hx; obtain ⟨hxAB, h1', h2'⟩ := Finset.mem_filter.mp hx
          have hxS : x ∈ S_cur := by
            rcases Finset.mem_union.mp hxAB with hxA | hxB
            · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hxA).1).1
            · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hxB).1).1
          refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, fun hHL => ?_⟩, hxAB⟩
          rcases Finset.mem_union.mp hHL with hH | hL
          · exact not_lt.mpr h1' (Finset.mem_filter.mp hH).2
          · exact not_lt.mpr h2' (Finset.mem_filter.mp hL).2
      rw [heq]; exact h5b
  -- Bound each of the 6 events
  have hB1 : (∑' f, if B1 f then queryListPMF P q m L f else 0) ≤ ENNReal.ofReal (β / 64) := by
    have hTL : ∀ u ∈ Tstar ∩ Wp, u ∈ L := fun u hu => hmemL u (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).1
    have hdec1 : (∑' f, if B1 f then queryListPMF P q m L f else 0) =
        ∑' f, @ite ℝ≥0∞ (∃ u ∈ Tstar ∩ Wp, (f u : ℝ) < (m : ℝ) * (1 / 2 - η))
          decidableExistsAndFinset (queryListPMF P q m L f) 0 :=
      tsum_congr fun f => by by_cases h : B1 f <;> simp [B1]
    rw [hdec1]
    calc (∑' f, @ite ℝ≥0∞ (∃ u ∈ Tstar ∩ Wp, (f u : ℝ) < (m : ℝ) * (1 / 2 - η))
            decidableExistsAndFinset (queryListPMF P q m L f) 0)
        ≤ ∑ u ∈ Tstar ∩ Wp, ∑' c : ℕ, if (c : ℝ) < (m : ℝ) * (1 / 2 - η) then
            binomPMF (P.p (q u).1.1 (q u).1.2) (P.prob_mem _ _ (q u).2) m c else 0 :=
          queryListPMF_union_bound P q m L hnd (Tstar ∩ Wp) hTL (fun _ c => (c : ℝ) < (m : ℝ) * (1 / 2 - η))
      _ ≤ ∑ _u ∈ Tstar ∩ Wp, ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huWp : u ∈ Wp := (Finset.mem_inter.mp hu).2
          have huE : u ∈ S_cur.erase p := (Finset.mem_filter.mp huWp).1
          have hup : P.gt u p := (Finset.mem_filter.mp huWp).2
          have hp_gt : (1 : ℝ) / 2 < P.p (q u).1.1 (q u).1.2 := by
            rw [hq_prob u huE]; exact P.consistent u p hup
          calc (∑' c : ℕ, if (c : ℝ) < (m : ℝ) * (1 / 2 - η) then
                  binomPMF (P.p (q u).1.1 (q u).1.2) (P.prob_mem _ _ (q u).2) m c else 0)
              ≤ ∑' c : ℕ, if (c : ℝ) ≤ (m : ℝ) * (P.p (q u).1.1 (q u).1.2 - η) then
                  binomPMF (P.p (q u).1.1 (q u).1.2) (P.prob_mem _ _ (q u).2) m c else 0 := by
                refine ENNReal.tsum_le_tsum fun c => ?_
                by_cases hlt : (c : ℝ) < (m : ℝ) * (1 / 2 - η)
                · have hle : (c : ℝ) ≤ (m : ℝ) * (P.p (q u).1.1 (q u).1.2 - η) := by
                    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
                  rw [if_pos hlt, if_pos hle]
                · rw [if_neg hlt]; exact zero_le _
            _ ≤ ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * η ^ 2)) := binom_lower_hoeffding _ _ m hη.le
            _ ≤ ENNReal.ofReal (β / (64 * (k' : ℝ))) := ENNReal.ofReal_le_ofReal hm_exp
      _ = ((Tstar ∩ Wp).card : ℝ≥0∞) * ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k' : ℝ≥0∞) * ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          have hle : (Tstar ∩ Wp).card ≤ k' :=
            (Finset.card_le_card Finset.inter_subset_left).trans
              (le_of_eq (P.card_subTop (by omega)))
          exact mul_le_mul_right' (by exact_mod_cast hle) _
      _ = ENNReal.ofReal (β / 64) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k')]
          congr 1; field_simp [hk_pos.ne']
  have hB2 : (∑' f, if B2 f then queryListPMF P q m L f else 0) ≤ ENNReal.ofReal (β / 64) := by
    have hTL : ∀ u ∈ Tstar ∩ Afar, u ∈ L := fun u hu =>
      hmemL u (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).1).1
    have hdec2 : (∑' f, if B2 f then queryListPMF P q m L f else 0) =
        ∑' f, @ite ℝ≥0∞ (∃ u ∈ Tstar ∩ Afar, (f u : ℝ) ≤ (m : ℝ) * (1 / 2 + η))
          decidableExistsAndFinset (queryListPMF P q m L f) 0 :=
      tsum_congr fun f => by by_cases h : B2 f <;> simp [B2]
    rw [hdec2]
    calc (∑' f, @ite ℝ≥0∞ (∃ u ∈ Tstar ∩ Afar, (f u : ℝ) ≤ (m : ℝ) * (1 / 2 + η))
            decidableExistsAndFinset (queryListPMF P q m L f) 0)
        ≤ ∑ u ∈ Tstar ∩ Afar, ∑' c : ℕ, if (c : ℝ) ≤ (m : ℝ) * (1 / 2 + η) then
            binomPMF (P.p (q u).1.1 (q u).1.2) (P.prob_mem _ _ (q u).2) m c else 0 :=
          queryListPMF_union_bound P q m L hnd (Tstar ∩ Afar) hTL (fun _ c => (c : ℝ) ≤ (m : ℝ) * (1 / 2 + η))
      _ ≤ ∑ _u ∈ Tstar ∩ Afar, ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huA : u ∈ Afar := (Finset.mem_inter.mp hu).2
          have huWp : u ∈ Wp := (Finset.mem_filter.mp huA).1
          have huE : u ∈ S_cur.erase p := (Finset.mem_filter.mp huWp).1
          have hup : P.gt u p := (Finset.mem_filter.mp huWp).2
          have hfar : 2 * η < P.delta u p := (Finset.mem_filter.mp huA).2
          have hp_gt : 1 / 2 + 2 * η < P.p (q u).1.1 (q u).1.2 := by
            rw [hq_prob u huE]; have := P.delta_of_gt hup; linarith
          calc (∑' c : ℕ, if (c : ℝ) ≤ (m : ℝ) * (1 / 2 + η) then
                  binomPMF (P.p (q u).1.1 (q u).1.2) (P.prob_mem _ _ (q u).2) m c else 0)
              ≤ ∑' c : ℕ, if (c : ℝ) ≤ (m : ℝ) * (P.p (q u).1.1 (q u).1.2 - η) then
                  binomPMF (P.p (q u).1.1 (q u).1.2) (P.prob_mem _ _ (q u).2) m c else 0 := by
                refine ENNReal.tsum_le_tsum fun c => ?_
                by_cases hnot : (c : ℝ) ≤ (m : ℝ) * (1 / 2 + η)
                · have hle : (c : ℝ) ≤ (m : ℝ) * (P.p (q u).1.1 (q u).1.2 - η) := by
                    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
                  rw [if_pos hnot, if_pos hle]
                · rw [if_neg hnot]; exact zero_le _
            _ ≤ ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * η ^ 2)) := binom_lower_hoeffding _ _ m hη.le
            _ ≤ ENNReal.ofReal (β / (64 * (k' : ℝ))) := ENNReal.ofReal_le_ofReal hm_exp
      _ = ((Tstar ∩ Afar).card : ℝ≥0∞) * ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k' : ℝ≥0∞) * ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          have hle : (Tstar ∩ Afar).card ≤ k' :=
            (Finset.card_le_card Finset.inter_subset_left).trans
              (le_of_eq (P.card_subTop (by omega)))
          exact mul_le_mul_right' (by exact_mod_cast hle) _
      _ = ENNReal.ofReal (β / 64) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k')]
          congr 1; field_simp [hk_pos.ne']
  -- Helper for Markov cancellation by ENNReal.ofReal (mc / 8)
  have hmc8_ne0 : ENNReal.ofReal ((mc : ℝ) / 8) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hmc8_netop : ENNReal.ofReal ((mc : ℝ) / 8) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hB3 : (∑' f, if B3 f then queryListPMF P q m L f else 0) ≤ ENNReal.ofReal (β / 8) := by
    refine (ENNReal.mul_le_mul_left hmc8_ne0 hmc8_netop).mp ?_
    have hTL : ∀ x ∈ Wm, x ∈ L := fun x hx => hmemL x (Finset.mem_filter.mp hx).1
    calc ENNReal.ofReal ((mc : ℝ) / 8) * (∑' f, if B3 f then queryListPMF P q m L f else 0)
        ≤ ∑ x ∈ Wm, ∑' c : ℕ, if (m : ℝ) * (1 / 2 + η) < (c : ℝ) then
            binomPMF (P.p (q x).1.1 (q x).1.2) (P.prob_mem _ _ (q x).2) m c else 0 :=
          queryListPMF_markov_bound P q m L hnd Wm hTL (fun _ c => (m : ℝ) * (1 / 2 + η) < (c : ℝ)) ((mc : ℝ) / 8)
      _ ≤ ∑ _x ∈ Wm, ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxE : x ∈ S_cur.erase p := (Finset.mem_filter.mp hx).1
          have hpx : P.gt p x := (Finset.mem_filter.mp hx).2
          have hp_lt : P.p (q x).1.1 (q x).1.2 < 1 / 2 := by
            rw [hq_prob x hxE]; exact P.lt_half_of_gt_symm hpx
          calc _ ≤ ∑' c : ℕ, if (m : ℝ) * (P.p (q x).1.1 (q x).1.2 + η) ≤ (c : ℝ) then
                  binomPMF (P.p (q x).1.1 (q x).1.2) (P.prob_mem _ _ (q x).2) m c else 0 := by
                refine ENNReal.tsum_le_tsum fun c => ?_
                by_cases hgt : (m : ℝ) * (1 / 2 + η) < (c : ℝ)
                · have hle : (m : ℝ) * (P.p (q x).1.1 (q x).1.2 + η) ≤ (c : ℝ) := by
                    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
                  rw [if_pos hgt, if_pos hle]
                · rw [if_neg hgt]; exact zero_le _
            _ ≤ ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * η ^ 2)) := binom_upper_hoeffding _ _ m hη.le
            _ ≤ ENNReal.ofReal (β / (64 * (k' : ℝ))) := ENNReal.ofReal_le_ofReal hm_exp
      _ = (Wm.card : ℝ≥0∞) * ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (mc : ℝ≥0∞) * ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          have hle : Wm.card ≤ mc :=
            Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
          exact mul_le_mul_right' (by exact_mod_cast hle) _
      _ ≤ ENNReal.ofReal ((mc : ℝ) / 8) * ENNReal.ofReal (β / 8) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg mc),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (mc : ℝ) * (β / (64 * (k' : ℝ))) ≤ (mc : ℝ) * (β / 64) := by
            refine mul_le_mul_of_nonneg_left ?_ hmc_pos.le
            exact div_le_div_of_nonneg_left hβ.le (by positivity) (by nlinarith)
          linarith
  have hB4 : (∑' f, if B4 f then queryListPMF P q m L f else 0) ≤ ENNReal.ofReal (β / 8) := by
    refine (ENNReal.mul_le_mul_left hmc8_ne0 hmc8_netop).mp ?_
    have hTL : ∀ x ∈ Wp, x ∈ L := fun x hx => hmemL x (Finset.mem_filter.mp hx).1
    calc ENNReal.ofReal ((mc : ℝ) / 8) * (∑' f, if B4 f then queryListPMF P q m L f else 0)
        ≤ ∑ x ∈ Wp, ∑' c : ℕ, if (c : ℝ) < (m : ℝ) * (1 / 2 - η) then
            binomPMF (P.p (q x).1.1 (q x).1.2) (P.prob_mem _ _ (q x).2) m c else 0 :=
          queryListPMF_markov_bound P q m L hnd Wp hTL (fun _ c => (c : ℝ) < (m : ℝ) * (1 / 2 - η)) ((mc : ℝ) / 8)
      _ ≤ ∑ _x ∈ Wp, ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxE : x ∈ S_cur.erase p := (Finset.mem_filter.mp hx).1
          have hxp : P.gt x p := (Finset.mem_filter.mp hx).2
          have hp_gt : 1 / 2 < P.p (q x).1.1 (q x).1.2 := by
            rw [hq_prob x hxE]; exact P.consistent x p hxp
          calc _ ≤ ∑' c : ℕ, if (c : ℝ) ≤ (m : ℝ) * (P.p (q x).1.1 (q x).1.2 - η) then
                  binomPMF (P.p (q x).1.1 (q x).1.2) (P.prob_mem _ _ (q x).2) m c else 0 := by
                refine ENNReal.tsum_le_tsum fun c => ?_
                by_cases hlt : (c : ℝ) < (m : ℝ) * (1 / 2 - η)
                · have hle : (c : ℝ) ≤ (m : ℝ) * (P.p (q x).1.1 (q x).1.2 - η) := by
                    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
                  rw [if_pos hlt, if_pos hle]
                · rw [if_neg hlt]; exact zero_le _
            _ ≤ ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * η ^ 2)) := binom_lower_hoeffding _ _ m hη.le
            _ ≤ ENNReal.ofReal (β / (64 * (k' : ℝ))) := ENNReal.ofReal_le_ofReal hm_exp
      _ = (Wp.card : ℝ≥0∞) * ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (mc : ℝ≥0∞) * ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          have hle : Wp.card ≤ mc :=
            Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
          exact mul_le_mul_right' (by exact_mod_cast hle) _
      _ ≤ ENNReal.ofReal ((mc : ℝ) / 8) * ENNReal.ofReal (β / 8) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg mc),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (mc : ℝ) * (β / (64 * (k' : ℝ))) ≤ (mc : ℝ) * (β / 64) := by
            refine mul_le_mul_of_nonneg_left ?_ hmc_pos.le
            exact div_le_div_of_nonneg_left hβ.le (by positivity) (by nlinarith)
          linarith
  have hB5a : (∑' f, if B5a f then queryListPMF P q m L f else 0) ≤ ENNReal.ofReal (β / 8) := by
    refine (ENNReal.mul_le_mul_left hmc8_ne0 hmc8_netop).mp ?_
    have hTL : ∀ x ∈ Bfar, x ∈ L := fun x hx => hmemL x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    calc ENNReal.ofReal ((mc : ℝ) / 8) * (∑' f, if B5a f then queryListPMF P q m L f else 0)
        ≤ ∑ x ∈ Bfar, ∑' c : ℕ, if (m : ℝ) * (1 / 2 - η) ≤ (c : ℝ) then
            binomPMF (P.p (q x).1.1 (q x).1.2) (P.prob_mem _ _ (q x).2) m c else 0 :=
          queryListPMF_markov_bound P q m L hnd Bfar hTL (fun _ c => (m : ℝ) * (1 / 2 - η) ≤ (c : ℝ)) ((mc : ℝ) / 8)
      _ ≤ ∑ _x ∈ Bfar, ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxWm : x ∈ Wm := (Finset.mem_filter.mp hx).1
          have hxE : x ∈ S_cur.erase p := (Finset.mem_filter.mp hxWm).1
          have hpx : P.gt p x := (Finset.mem_filter.mp hxWm).2
          have hfar : 2 * η < P.delta p x := (Finset.mem_filter.mp hx).2
          have hp_lt : P.p (q x).1.1 (q x).1.2 < 1 / 2 - 2 * η := by
            rw [hq_prob x hxE]
            have hsk := P.skew p x (P.gt_ne hpx)
            have hdel := P.delta_of_gt hpx
            linarith
          calc _ ≤ ∑' c : ℕ, if (m : ℝ) * (P.p (q x).1.1 (q x).1.2 + η) ≤ (c : ℝ) then
                  binomPMF (P.p (q x).1.1 (q x).1.2) (P.prob_mem _ _ (q x).2) m c else 0 := by
                refine ENNReal.tsum_le_tsum fun c => ?_
                by_cases hnot : (m : ℝ) * (1 / 2 - η) ≤ (c : ℝ)
                · have hle : (m : ℝ) * (P.p (q x).1.1 (q x).1.2 + η) ≤ (c : ℝ) := by
                    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
                  rw [if_pos hnot, if_pos hle]
                · rw [if_neg hnot]; exact zero_le _
            _ ≤ ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * η ^ 2)) := binom_upper_hoeffding _ _ m hη.le
            _ ≤ ENNReal.ofReal (β / (64 * (k' : ℝ))) := ENNReal.ofReal_le_ofReal hm_exp
      _ = (Bfar.card : ℝ≥0∞) * ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (mc : ℝ≥0∞) * ENNReal.ofReal (β / (64 * (k' : ℝ))) := by
          have hle : Bfar.card ≤ mc :=
            Finset.card_le_card (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans (Finset.erase_subset _ _))
          exact mul_le_mul_right' (by exact_mod_cast hle) _
      _ ≤ ENNReal.ofReal ((mc : ℝ) / 8) * ENNReal.ofReal (β / 8) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg mc),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (mc : ℝ) * (β / (64 * (k' : ℝ))) ≤ (mc : ℝ) * (β / 64) := by
            refine mul_le_mul_of_nonneg_left ?_ hmc_pos.le
            exact div_le_div_of_nonneg_left hβ.le (by norm_num) (by linarith)
          linarith
  have hB5b : (∑' f, if B5b f then queryListPMF P q m L f else 0) ≤ ENNReal.ofReal (β / 4) := by
    refine (ENNReal.mul_le_mul_left hmc8_ne0 hmc8_netop).mp ?_
    have hTL : ∀ x ∈ Afar ∪ Bfar, x ∈ L := fun x hx => by
      rcases Finset.mem_union.mp hx with hA | hB
      · exact hmemL x (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
      · exact hmemL x (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
    have hdec5b : (∑' f, if B5b f then queryListPMF P q m L f else 0) =
        ∑' f, if (mc : ℝ) / 8 ≤ ((((@Finset.filter _ (fun x =>
          (f x : ℝ) ≤ (m : ℝ) * (1 / 2 + η) ∧ (m : ℝ) * (1 / 2 - η) ≤ (f x : ℝ))
          (fun _ => Classical.propDecidable _) (Afar ∪ Bfar)).card) : ℝ))
          then queryListPMF P q m L f else 0 :=
      tsum_congr fun f => by
        dsimp only [B5b]
        have heq : (Afar ∪ Bfar).filter (fun x => (f x : ℝ) ≤ (m : ℝ) * (1 / 2 + η) ∧ (m : ℝ) * (1 / 2 - η) ≤ (f x : ℝ)) =
            @Finset.filter _ (fun x => (f x : ℝ) ≤ (m : ℝ) * (1 / 2 + η) ∧ (m : ℝ) * (1 / 2 - η) ≤ (f x : ℝ))
              (fun _ => Classical.propDecidable _) (Afar ∪ Bfar) := by
          ext x; simp
        rw [heq]
    rw [hdec5b]
    calc ENNReal.ofReal ((mc : ℝ) / 8) * (∑' f, if (mc : ℝ) / 8 ≤ ((((@Finset.filter _ (fun x =>
          (f x : ℝ) ≤ (m : ℝ) * (1 / 2 + η) ∧ (m : ℝ) * (1 / 2 - η) ≤ (f x : ℝ))
          (fun _ => Classical.propDecidable _) (Afar ∪ Bfar)).card) : ℝ))
          then queryListPMF P q m L f else 0)
        ≤ ∑ x ∈ Afar ∪ Bfar, ∑' c : ℕ,
            @ite ℝ≥0∞ ((c : ℝ) ≤ (m : ℝ) * (1 / 2 + η) ∧ (m : ℝ) * (1 / 2 - η) ≤ (c : ℝ))
              (Classical.propDecidable _)
              (binomPMF (P.p (q x).1.1 (q x).1.2) (P.prob_mem _ _ (q x).2) m c) 0 :=
          queryListPMF_markov_bound P q m L hnd (Afar ∪ Bfar) hTL
            (fun _ c => (c : ℝ) ≤ (m : ℝ) * (1 / 2 + η) ∧ (m : ℝ) * (1 / 2 - η) ≤ (c : ℝ)) ((mc : ℝ) / 8)
      _ ≤ ∑ _x ∈ Afar ∪ Bfar, ENNReal.ofReal (2 * (β / (64 * (k' : ℝ)))) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hfar_abs : 2 * η < |P.p (q x).1.1 (q x).1.2 - 1 / 2| := by
            rcases Finset.mem_union.mp hx with hA | hB
            · have hxWp := (Finset.mem_filter.mp hA).1
              have hxE := (Finset.mem_filter.mp hxWp).1
              have hxp := (Finset.mem_filter.mp hxWp).2
              rw [hq_prob x hxE, ← P.delta_of_ne (P.gt_ne hxp)]
              exact (Finset.mem_filter.mp hA).2
            · have hxWm := (Finset.mem_filter.mp hB).1
              have hxE := (Finset.mem_filter.mp hxWm).1
              have hpx := (Finset.mem_filter.mp hxWm).2
              rw [hq_prob x hxE, ← P.delta_of_ne (P.gt_ne hpx).symm, P.delta_symm]
              exact (Finset.mem_filter.mp hB).2
          calc _ ≤ ∑' c : ℕ, if (m : ℝ) * η ≤ |(c : ℝ) - (m : ℝ) * P.p (q x).1.1 (q x).1.2| then
                  binomPMF (P.p (q x).1.1 (q x).1.2) (P.prob_mem _ _ (q x).2) m c else 0 := by
                refine ENNReal.tsum_le_tsum fun c => ?_
                by_cases hmid : (c : ℝ) ≤ (m : ℝ) * (1 / 2 + η) ∧ (m : ℝ) * (1 / 2 - η) ≤ (c : ℝ)
                · have h1 : (c : ℝ) ≤ (m : ℝ) * (1 / 2 + η) := hmid.1
                  have h2 : (m : ℝ) * (1 / 2 - η) ≤ (c : ℝ) := hmid.2
                  have hle : (m : ℝ) * η ≤ |(c : ℝ) - (m : ℝ) * P.p (q x).1.1 (q x).1.2| := by
                    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                    rcases lt_abs.mp hfar_abs with hpos | hneg
                    · rw [le_abs]; right; nlinarith
                    · rw [le_abs]; left; nlinarith
                  rw [if_pos hmid, if_pos hle]
                · rw [if_neg hmid]; exact zero_le _
            _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * η ^ 2)) :=
                binom_twosided_hoeffding _ _ m hη.le
            _ ≤ ENNReal.ofReal (2 * (β / (64 * (k' : ℝ)))) :=
                ENNReal.ofReal_le_ofReal (by linarith)
      _ = ((Afar ∪ Bfar).card : ℝ≥0∞) * ENNReal.ofReal (2 * (β / (64 * (k' : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (mc : ℝ≥0∞) * ENNReal.ofReal (2 * (β / (64 * (k' : ℝ)))) := by
          have hsub : Afar ∪ Bfar ⊆ S_cur := Finset.union_subset
            (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans (Finset.erase_subset _ _))
            (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans (Finset.erase_subset _ _))
          exact mul_le_mul_right' (by exact_mod_cast Finset.card_le_card hsub) _
      _ ≤ ENNReal.ofReal ((mc : ℝ) / 8) * ENNReal.ofReal (β / 4) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg mc),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (mc : ℝ) * (2 * (β / (64 * (k' : ℝ)))) ≤ (mc : ℝ) * (2 * (β / 64)) := by
            refine mul_le_mul_of_nonneg_left ?_ hmc_pos.le
            have hdiv : β / (64 * (k' : ℝ)) ≤ β / 64 :=
              div_le_div_of_nonneg_left hβ.le (by norm_num) (by linarith)
            linarith
          linarith
  -- Sum the 6 bounds
  have hunion : (∑' f, if ¬ ReduceGoodEvent P S_cur k' p m η f then queryListPMF P q m L f else 0) ≤
      (∑' f, if B1 f then queryListPMF P q m L f else 0) +
      (∑' f, if B2 f then queryListPMF P q m L f else 0) +
      (∑' f, if B3 f then queryListPMF P q m L f else 0) +
      (∑' f, if B4 f then queryListPMF P q m L f else 0) +
      (∑' f, if B5a f then queryListPMF P q m L f else 0) +
      (∑' f, if B5b f then queryListPMF P q m L f else 0) := by
    simp only [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun f => ?_
    by_cases hnot : ¬ ReduceGoodEvent P S_cur k' p m η f
    · rw [if_pos hnot]
      rcases hcover f hnot with h | h | h | h | h | h
      · rw [if_pos h]; exact le_trans le_self_add (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add le_self_add)))
      · rw [if_pos h]; exact le_trans le_add_self (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add le_self_add)))
      · rw [if_pos h]; exact le_trans le_add_self (le_trans le_self_add (le_trans le_self_add le_self_add))
      · rw [if_pos h]; exact le_trans le_add_self (le_trans le_self_add le_self_add)
      · rw [if_pos h]; exact le_trans le_add_self le_self_add
      · rw [if_pos h]; exact le_add_self
    · rw [if_neg hnot]; exact zero_le _
  calc _ ≤ ENNReal.ofReal (β / 64) + ENNReal.ofReal (β / 64) + ENNReal.ofReal (β / 8) +
            ENNReal.ofReal (β / 8) + ENNReal.ofReal (β / 8) + ENNReal.ofReal (β / 4) :=
          hunion.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4) hB5a) hB5b)
    _ = ENNReal.ofReal (β / 64 + β / 64 + β / 8 + β / 8 + β / 8 + β / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal β := ENNReal.ofReal_le_ofReal (by linarith)

-- Helper: fallback distinct pair from a Finset of card ≥ 2

def fallbackPairOfCardGe2 {n : ℕ} (S : Finset (Fin n)) (h2 : 2 ≤ S.card) : QueryPair n :=
  have h1 : 1 < S.card := by omega
  let a := S.min' (Finset.card_pos.mp (by omega))
  let S' := S.erase a
  have hS' : S'.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.min'_mem S _)]; omega)
  let b := S'.min' hS'
  ⟨(b, a), (Finset.mem_erase.mp (Finset.min'_mem S' hS')).1⟩

lemma reduceM_props {k' : ℕ} {ε δ : ℝ} (hk1 : 1 ≤ k')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) :
    1 ≤ reduceM k' ε δ t j ∧
      Real.exp (-2 * (reduceM k' ε δ t j : ℝ) * (reduceEta ε t) ^ 2) ≤ reduceDeltaTJ δ t j / (64 * (k' : ℝ)) ∧
      ((reduceM k' ε δ t j : ℕ) : ℝ) <
        12801 * ε⁻¹ ^ 2 * ((400 : ℝ) / 361) ^ (t - 1) * ((9 + t + j : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ) := by
  have heps_pos : 0 < reduceEps ε t := by unfold reduceEps; positivity
  have heta_pos : 0 < reduceEta ε t := by unfold reduceEta; positivity
  have hdel_pos : 0 < reduceDeltaTJ δ t j := by unfold reduceDeltaTJ reduceDeltaT; positivity
  have hk_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk1
  have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (t + j) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (t + j) := pow_le_pow_right₀ (by norm_num) (by omega)
  have harg_eq : 64 * (k' : ℝ) / reduceDeltaTJ δ t j = 256 * (2 : ℝ) ^ (t + j) * ((k' : ℝ) / δ) := by
    unfold reduceDeltaTJ reduceDeltaT
    rw [pow_add]; field_simp [hδ0.ne']; ring
  have harg_gt : 2048 < 64 * (k' : ℝ) / reduceDeltaTJ δ t j := by
    rw [harg_eq]
    have hkd : (2 : ℝ) < (k' : ℝ) / δ := by rw [lt_div_iff₀ hδ0]; linarith
    nlinarith
  have hlog_gt : 6 < Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j) := by
    calc (6 : ℝ) = Real.log (Real.exp 6) := (Real.log_exp 6).symm
      _ < Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j) :=
          Real.log_lt_log (Real.exp_pos 6) (exp_six_lt_2048.trans harg_gt)
  have heps_inv : (reduceEps ε t)⁻¹ ^ 2 = 1600 * ε⁻¹ ^ 2 * ((400 : ℝ) / 361) ^ (t - 1) := by
    unfold reduceEps
    rw [mul_inv, mul_pow, ← inv_pow, ← pow_mul, mul_comm (t - 1) 2, pow_mul]
    have h1' : (ε / 40)⁻¹ ^ 2 = 1600 * ε⁻¹ ^ 2 := by field_simp [hε0.ne']; ring
    have h2' : (((19 : ℝ) / 20)⁻¹ ^ 2) = (400 : ℝ) / 361 := by norm_num
    rw [h1', h2']
  have hY_gt : 1 < ε⁻¹ ^ 2 * ((400 : ℝ) / 361) ^ (t - 1) * Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j) := by
    have h1 : (4 : ℝ) ≤ ε⁻¹ ^ 2 := by
      have : (2 : ℝ) ≤ ε⁻¹ := by rw [le_inv_comm₀ (by norm_num) hε0]; linarith
      nlinarith
    have h2 : (1 : ℝ) ≤ ((400 : ℝ) / 361) ^ (t - 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have h1le : 1 ≤ reduceM k' ε δ t j := by
    unfold reduceM
    refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne'
    have hpos_log : 0 < Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j) := by linarith
    positivity
  have hexp : Real.exp (-2 * (reduceM k' ε δ t j : ℝ) * (reduceEta ε t) ^ 2) ≤ reduceDeltaTJ δ t j / (64 * (k' : ℝ)) := by
    have hceil : 8 * (reduceEps ε t)⁻¹ ^ 2 * Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j) ≤ (reduceM k' ε δ t j : ℝ) :=
      Nat.le_ceil _
    have hmul : -2 * (reduceM k' ε δ t j : ℝ) * (reduceEta ε t) ^ 2 ≤
        -Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j) := by
      unfold reduceEta
      have hsq : 0 < (reduceEps ε t) ^ 2 := sq_pos_of_pos heps_pos
      have h1 := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ 2 * (reduceEps ε t / 4) ^ 2)
      have hsimp : 2 * (reduceEps ε t / 4) ^ 2 * (8 * (reduceEps ε t)⁻¹ ^ 2 * Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j)) =
          Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j) := by
        field_simp [heps_pos.ne']; ring
      linarith
    have hk_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk1
    calc Real.exp (-2 * (reduceM k' ε δ t j : ℝ) * (reduceEta ε t) ^ 2)
        ≤ Real.exp (-Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j)) := Real.exp_le_exp.mpr hmul
      _ = (Real.exp (Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j)))⁻¹ := Real.exp_neg _
      _ = (64 * (k' : ℝ) / reduceDeltaTJ δ t j)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = reduceDeltaTJ δ t j / (64 * (k' : ℝ)) := by field_simp [hdel_pos.ne', hk_pos.ne']
  have hlog_kd : Real.log 2 < Real.log ((k' : ℝ) / δ) := by
    refine Real.log_lt_log (by norm_num) ?_
    rw [lt_div_iff₀ hδ0]; linarith
  have hlog_bd : Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j) < ((9 + t + j : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ) := by
    rw [harg_eq]
    have h256 : (256 : ℝ) * (2 : ℝ) ^ (t + j) = (2 : ℝ) ^ (8 + t + j) := by
      have : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      rw [this, ← pow_add]; congr 1; omega
    rw [h256, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hm_lt : ((reduceM k' ε δ t j : ℕ) : ℝ) <
      12801 * ε⁻¹ ^ 2 * ((400 : ℝ) / 361) ^ (t - 1) * ((9 + t + j : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ) := by
    set Y := ε⁻¹ ^ 2 * ((400 : ℝ) / 361) ^ (t - 1) * Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j)
    have hrew : 8 * (reduceEps ε t)⁻¹ ^ 2 * Real.log (64 * (k' : ℝ) / reduceDeltaTJ δ t j) = 12800 * Y := by
      rw [heps_inv]; dsimp only [Y]; ring
    have h1 : ((reduceM k' ε δ t j : ℕ) : ℝ) < 12801 * Y := by
      unfold reduceM; rw [hrew]
      have := nat_ceil_mul_lt (a := 12800) (by norm_num) hY_gt
      linarith
    have h2 : 12801 * Y < 12801 * (ε⁻¹ ^ 2 * ((400 : ℝ) / 361) ^ (t - 1) * (((9 + t + j : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ))) := by
      dsimp only [Y]
      refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlog_bd (by positivity)) (by norm_num)
    linarith
  exact ⟨h1le, hexp, hm_lt⟩

-- Single Reduce Trial as a Productive Algorithm

def reduceTrialProd {n : ℕ} (S_cur : Finset (Fin n)) (h2 : 2 ≤ S_cur.card)
    (k' : ℕ) (ε δ : ℝ) (t j : ℕ) (hm : 1 ≤ reduceM k' ε δ t j) :
    ProdAlg n (Option (Finset (Fin n)) × ℕ) :=
  let hS : S_cur.Nonempty := Finset.card_pos.mp (by omega)
  let fallback := fallbackPairOfCardGe2 S_cur h2
  let L : Fin n → List (Fin n) := fun p => (S_cur.erase p).sort (· ≤ ·)
  have hL : ∀ p, L p ≠ [] := fun p => by
    intro hemp
    have hlen : (L p).length = 0 := by rw [hemp]; rfl
    rw [Finset.length_sort] at hlen
    by_cases hp : p ∈ S_cur
    · rw [Finset.card_erase_of_mem hp] at hlen; omega
    · rw [Finset.erase_eq_of_notMem hp] at hlen; omega
  let q : Fin n → Fin n → QueryPair n := fun p x => if h : x ≠ p then ⟨(x, p), h⟩ else fallback
  (sampleAndQueryListProd (uniformFinset S_cur hS) L hL q (reduceM k' ε δ t j) hm).map
    fun ⟨p, f⟩ => (reduceBranch S_cur p f (reduceM k' ε δ t j) (reduceEta ε t), j + 1)

-- Central pivot count bound: at least 1/5 of S_cur are central when S_cur.card ≥ 17

lemma central_pivot_fraction_le {n : ℕ} (P : AdmissibleMatrix n)
    (S_cur : Finset (Fin n)) (h17 : 17 ≤ S_cur.card) :
    let NonCentral := S_cur.filter (fun p => ¬ (3 * S_cur.card ≤ 8 * (P.subRank S_cur p + 1) ∧
      8 * (P.subRank S_cur p + 1) ≤ 5 * S_cur.card))
    5 * NonCentral.card ≤ 4 * S_cur.card := by
  dsimp only
  set mc := S_cur.card
  set Central := S_cur.filter (fun p => 3 * mc ≤ 8 * (P.subRank S_cur p + 1) ∧
    8 * (P.subRank S_cur p + 1) ≤ 5 * mc)
  set NonCentral := S_cur.filter (fun p => ¬ (3 * mc ≤ 8 * (P.subRank S_cur p + 1) ∧
    8 * (P.subRank S_cur p + 1) ≤ 5 * mc))
  have hpart : Central.card + NonCentral.card = mc := Finset.filter_card_add_filter_neg_card_eq_card _
  -- Central maps bijectively via subRank onto the integer interval [(3*mc + 7)/8 - 1, (5*mc)/8 - 1]
  let lo : ℕ := (3 * mc + 7) / 8 - 1
  let hi : ℕ := (5 * mc) / 8
  have hIco_sub : Finset.Ico lo hi ⊆ Central.image (P.subRank S_cur) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hrmc : r < mc := by omega
    obtain ⟨p, hpS, hpr⟩ := P.exists_subRank hrmc
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, ?_⟩, hpr⟩
    rw [hpr]
    omega
  have hcard_ge : hi - lo ≤ Central.card := by
    calc hi - lo = (Finset.Ico lo hi).card := (Nat.card_Ico lo hi).symm
      _ ≤ (Central.image (P.subRank S_cur)).card := Finset.card_le_card hIco_sub
      _ ≤ Central.card := Finset.card_image_le
  have h5 : mc ≤ 5 * (hi - lo) := by omega
  omega

-- Single-trial GoodSub for reduceTrialProd

lemma reduceTrialProd_goodSub {n : ℕ} (P : AdmissibleMatrix n)
    (S_cur : Finset (Fin n)) (k' : ℕ) (hk1 : 1 ≤ k') (hbig : 16 * k' < S_cur.card)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) :
    let h2 : 2 ≤ S_cur.card := by omega
    let hm := (reduceM_props hk1 hε0 hε1 hδ0 hδ1 ht hj).1
    ∃ G : GoodSub (reduceTrialProd S_cur h2 k' ε δ t j hm).toSeqAlg P,
      1 ≤ G.mass + ENNReal.ofReal (reduceDeltaTJ δ t j) ∧
      G.cost ≤ (((S_cur.card - 1) * reduceM k' ε δ t j : ℕ) : ℝ≥0∞) ∧
      (∑' q : ℕ, G.val (q, (none, j + 1))) ≤ ENNReal.ofReal ((4 : ℝ) / 5) ∧
      (∀ q S', G.val (q, (some S', j + 1)) ≠ 0 →
        S' ⊆ S_cur ∧ k' < S'.card ∧ 8 * S'.card ≤ 7 * S_cur.card ∧
        (∀ a ∈ P.subTop S' k', ∀ b ∈ S_cur \ S', P.gt b a → P.delta b a ≤ reduceEps ε t)) ∧
      (∀ q res j', G.val (q, (res, j')) ≠ 0 → j' = j + 1) := by
  have h2 : 2 ≤ S_cur.card := by omega
  have h17 : 17 ≤ S_cur.card := by omega
  have hS : S_cur.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hm, hm_exp, _⟩ := reduceM_props hk1 hε0 hε1 hδ0 hδ1 ht hj
  dsimp only
  set m := reduceM k' ε δ t j
  set η := reduceEta ε t
  set β := reduceDeltaTJ δ t j
  have hγ : 0 < reduceEps ε t := by unfold reduceEps; positivity
  have hη : 0 < η := by unfold η reduceEta; positivity
  have hβ : 0 < β := by unfold β reduceDeltaTJ reduceDeltaT; positivity
  let fallback := fallbackPairOfCardGe2 S_cur h2
  let L : Fin n → List (Fin n) := fun p => (S_cur.erase p).sort (· ≤ ·)
  have hL : ∀ p, L p ≠ [] := fun p => by
    intro hemp
    have hlen : (L p).length = 0 := by rw [hemp]; rfl
    rw [Finset.length_sort] at hlen
    by_cases hp : p ∈ S_cur
    · rw [Finset.card_erase_of_mem hp] at hlen; omega
    · rw [Finset.erase_eq_of_notMem hp] at hlen; omega
  let qf : Fin n → Fin n → QueryPair n := fun p x => if h : x ≠ p then ⟨(x, p), h⟩ else fallback
  -- Build GoodSub on sampleAndQueryListProd first, then map
  let A0 := sampleAndQueryListProd (uniformFinset S_cur hS) L hL qf m hm
  let GoodPF : Fin n × (Fin n → ℕ) → Prop := fun pf =>
    pf.1 ∈ S_cur ∧ ReduceGoodEvent P S_cur k' pf.1 m η pf.2
  let G0 : GoodSub A0.toSeqAlg P := {
    val := fun x => if x.1 = (S_cur.card - 1) * m ∧ GoodPF x.2 then
        uniformFinset S_cur hS x.2.1 * queryListPMF P (qf x.2.1) m (L x.2.1) x.2.2
      else 0
    dom := fun q pf => by
      rw [haltProb_sampleAndQueryListProd]
      by_cases hcond : q = (S_cur.card - 1) * m ∧ GoodPF pf
      · rw [if_pos hcond]
        have hlen : (L pf.1).length = S_cur.card - 1 := by
          dsimp only [L]; rw [Finset.length_sort, Finset.card_erase_of_mem hcond.2.1]
        rw [hlen, if_pos hcond.1]
      · rw [if_neg hcond]; exact zero_le _
  }
  have hG0_mass : 1 ≤ G0.mass + ENNReal.ofReal β := by
    rw [GoodSub.mass_eq_tsum, tsum_eq_single ((S_cur.card - 1) * m)]
    · have hinner : (∑' pf : Fin n × (Fin n → ℕ), G0.val ((S_cur.card - 1) * m, pf)) =
          ∑ p ∈ S_cur, uniformFinset S_cur hS p *
            ∑' f : Fin n → ℕ, if ReduceGoodEvent P S_cur k' p m η f then
              queryListPMF P (qf p) m (L p) f else 0 := by
        rw [ENNReal.tsum_prod', tsum_eq_sum (s := S_cur)]
        · refine Finset.sum_congr rfl fun p hp => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun f => by simp [G0, GoodPF, hp]
        · intro p hp
          refine ENNReal.tsum_eq_zero.mpr fun f => by simp [G0, GoodPF, hp]
      rw [hinner]
      have htot_u : (∑ p ∈ S_cur, uniformFinset S_cur hS p) = 1 := by
        have hsum := (uniformFinset S_cur hS).tsum_coe
        rw [tsum_eq_sum (s := S_cur)] at hsum
        · exact hsum
        · intro p hp; simp [uniformFinset, hp]
      have h1 : (1 : ℝ≥0∞) = ∑ p ∈ S_cur, uniformFinset S_cur hS p * 1 := by
        simp_rw [mul_one]; exact htot_u.symm
      have hβ_sum : ENNReal.ofReal β = ∑ p ∈ S_cur, uniformFinset S_cur hS p * ENNReal.ofReal β := by
        rw [← Finset.sum_mul, htot_u, one_mul]
      rw [h1, hβ_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [← mul_add]
      refine mul_le_mul_left' ?_ _
      have hfail := reduceGoodEvent_fail_le P S_cur k' hk1 hbig p hp (qf p)
        (fun x hx => dif_pos (Finset.mem_erase.mp hx).1) m hη hβ hm_exp
      have hsplit : (∑' f, if ReduceGoodEvent P S_cur k' p m η f then queryListPMF P (qf p) m (L p) f else 0) +
          (∑' f, if ¬ ReduceGoodEvent P S_cur k' p m η f then queryListPMF P (qf p) m (L p) f else 0) = 1 := by
        rw [← ENNReal.tsum_add]
        have heq : (∑' f, ((if ReduceGoodEvent P S_cur k' p m η f then queryListPMF P (qf p) m (L p) f else 0) +
            (if ¬ ReduceGoodEvent P S_cur k' p m η f then queryListPMF P (qf p) m (L p) f else 0))) =
            ∑' f, queryListPMF P (qf p) m (L p) f :=
          tsum_congr fun f => by by_cases h : ReduceGoodEvent P S_cur k' p m η f <;> simp [h]
        rw [heq]; exact (queryListPMF P (qf p) m (L p)).tsum_coe
      rw [← hsplit]
      exact add_le_add_left hfail _
    · intro q hne
      refine ENNReal.tsum_eq_zero.mpr fun pf => by simp [G0, hne]
  have hG0_cost : G0.cost ≤ (((S_cur.card - 1) * m : ℕ) : ℝ≥0∞) := by
    rw [GoodSub.cost_eq_tsum, tsum_eq_single ((S_cur.card - 1) * m)]
    · calc (∑' pf, (((S_cur.card - 1) * m : ℕ) : ℝ≥0∞) * G0.val ((S_cur.card - 1) * m, pf))
          = (((S_cur.card - 1) * m : ℕ) : ℝ≥0∞) * ∑' pf, G0.val ((S_cur.card - 1) * m, pf) :=
            ENNReal.tsum_mul_left
        _ ≤ (((S_cur.card - 1) * m : ℕ) : ℝ≥0∞) * G0.mass := by
            refine mul_le_mul_left' ?_ _
            rw [GoodSub.mass_eq_tsum]; exact ENNReal.le_tsum ((S_cur.card - 1) * m)
        _ ≤ (((S_cur.card - 1) * m : ℕ) : ℝ≥0∞) * 1 := mul_le_mul_left' G0.mass_le_one _
        _ = _ := mul_one _
    · intro q hne; refine ENNReal.tsum_eq_zero.mpr fun pf => by simp [G0, hne]
  let gmap : Fin n × (Fin n → ℕ) → Option (Finset (Fin n)) × ℕ :=
    fun pf => (reduceBranch S_cur pf.1 pf.2 m η, j + 1)
  have hEqHalt : ∀ q out, haltProb (A0.toSeqAlg.map gmap) P q out =
      haltProb (reduceTrialProd S_cur h2 k' ε δ t j hm).toSeqAlg P q out := by
    intro q out
    dsimp only [reduceTrialProd, ProdAlg.map, SeqAlg.map]
    exact (haltProb_prodAlg_bind A0 (fun a => SeqAlg.pure (gmap a)) P q out).symm
  let G := (G0.map gmap).ofHaltEq hEqHalt
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · rw [GoodSub.ofHaltEq_mass, GoodSub.map_mass]; exact hG0_mass
  · rw [GoodSub.ofHaltEq_cost, GoodSub.map_cost]; exact hG0_cost
  · -- Bound retry mass (none, j + 1) ≤ 4/5
    have hmap_val : ∀ q, G.val (q, (none, j + 1)) =
        ∑' pf : Fin n × (Fin n → ℕ), if gmap pf = (none, j + 1) then G0.val (q, pf) else 0 := by
      intro q
      dsimp only [G, GoodSub.ofHaltEq, GoodSub.map, GoodSub.bind, GoodSub.pure]
      rw [Finset.sum_range_succ]
      refine (congrArg (· + _) (Finset.sum_eq_zero fun t₁ ht₁ => ENNReal.tsum_eq_zero.mpr fun pf => ?_)).trans ?_
      · have hne0 : q - t₁ ≠ 0 := by have := Finset.mem_range.mp ht₁; omega
        have hne' : (q - t₁, (none, j + 1)) ≠ (0, gmap pf) := fun h => hne0 (Prod.mk.inj h).1
        rw [if_neg hne', mul_zero]
      · rw [zero_add]
        refine tsum_congr fun pf => ?_
        rw [Nat.sub_self]
        by_cases heq : gmap pf = (none, j + 1)
        · rw [if_pos heq, if_pos (by rw [heq]), mul_one]
        · have hne' : (0, (none, j + 1)) ≠ (0, gmap pf) := fun h => heq (Prod.mk.inj h).2.symm
          rw [if_neg heq, if_neg hne', mul_zero]
    simp_rw [hmap_val]
    rw [tsum_eq_single ((S_cur.card - 1) * m)]
    · set NonCentral := S_cur.filter (fun p => ¬ (3 * S_cur.card ≤ 8 * (P.subRank S_cur p + 1) ∧
        8 * (P.subRank S_cur p + 1) ≤ 5 * S_cur.card))
      rw [ENNReal.tsum_prod', tsum_eq_sum (s := NonCentral)]
      · calc (∑ p ∈ NonCentral, ∑' f : Fin n → ℕ,
                if gmap (p, f) = (none, j + 1) then G0.val ((S_cur.card - 1) * m, (p, f)) else 0)
            ≤ ∑ p ∈ NonCentral, uniformFinset S_cur hS p := by
              refine Finset.sum_le_sum fun p _ => ?_
              calc (∑' f, if gmap (p, f) = (none, j + 1) then G0.val ((S_cur.card - 1) * m, (p, f)) else 0)
                  ≤ ∑' f, uniformFinset S_cur hS p * queryListPMF P (qf p) m (L p) f := by
                    refine ENNReal.tsum_le_tsum fun f => ?_
                    dsimp only [G0]; split_ifs <;> [exact le_rfl; exact zero_le _; exact zero_le _]
                _ = uniformFinset S_cur hS p := by
                    rw [ENNReal.tsum_mul_left, (queryListPMF P (qf p) m (L p)).tsum_coe, mul_one]
          _ = (NonCentral.card : ℝ≥0∞) * (S_cur.card : ℝ≥0∞)⁻¹ := by
              have hconst : ∀ p ∈ NonCentral, uniformFinset S_cur hS p = (S_cur.card : ℝ≥0∞)⁻¹ := fun p hp => by
                have hpS : p ∈ S_cur := (Finset.mem_filter.mp hp).1
                simp [uniformFinset, hpS]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal ((4 : ℝ) / 5) := by
              have hfrac := central_pivot_fraction_le P S_cur h17
              have hSc_pos : (0 : ℝ) < (S_cur.card : ℝ) := by exact_mod_cast (show 0 < S_cur.card by omega)
              rw [← ENNReal.ofReal_natCast NonCentral.card, ← ENNReal.ofReal_natCast S_cur.card,
                ← ENNReal.ofReal_inv_of_pos hSc_pos, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← div_eq_mul_inv, div_le_iff₀ hSc_pos]
              have hR : (5 : ℝ) * (NonCentral.card : ℝ) ≤ 4 * (S_cur.card : ℝ) := by exact_mod_cast hfrac
              linarith
      · intro p hpNC
        refine ENNReal.tsum_eq_zero.mpr fun f => ?_
        by_cases hbr : gmap (p, f) = (none, j + 1)
        · rw [if_pos hbr]
          dsimp only [G0]
          by_cases hcond : (S_cur.card - 1) * m = (S_cur.card - 1) * m ∧ GoodPF (p, f)
          · exfalso
            rcases hcond.2 with ⟨hpS, hgood⟩
            have hcent : 3 * S_cur.card ≤ 8 * (P.subRank S_cur p + 1) ∧
                8 * (P.subRank S_cur p + 1) ≤ 5 * S_cur.card := by
              by_contra hnot
              exact hpNC (Finset.mem_filter.mpr ⟨hpS, hnot⟩)
            have hisSome := reduceBranch_central_nonretry P S_cur k' p hpS f m hη hgood hcent.1 hcent.2
            have hnone : reduceBranch S_cur p f m η = none := (Prod.mk.inj hbr).1
            rw [hnone] at hisSome
            exact Bool.false_ne_true hisSome
          · rw [if_neg hcond]
        · rw [if_neg hbr]
    · intro q hne
      refine ENNReal.tsum_eq_zero.mpr fun pf => by simp [G0, hne]
  · intro q S' hne
    obtain ⟨⟨p, f⟩, hG0, hmap⟩ := GoodSub.map_support gmap G0 hne
    have hcond : GoodPF (p, f) := by
      dsimp only [G0] at hG0
      by_contra hnot; exact hG0 (if_neg (fun h => hnot h.2))
    have hbr : reduceBranch S_cur p f m η = some S' := (Prod.mk.inj hmap).1
    obtain ⟨hsub, hklt, hshrink⟩ := reduceBranch_size_det S_cur k' hk1 hbig p hcond.1 f m hη hbr
    refine ⟨hsub, hklt, hshrink, reduceBranch_invariant P S_cur k' hk1 hbig p hcond.1 f m hγ hcond.2 hbr⟩
  · intro q res j' hne
    obtain ⟨⟨p, f⟩, _, hmap⟩ := GoodSub.map_support gmap G0 hne
    exact (Prod.mk.inj hmap).2.symm

-- Inner retry loop for a single shrinking phase t (ProdAlg via whileLoopActive)

def reducePhaseDone {n : ℕ} : Option (Finset (Fin n)) × ℕ → Option (Finset (Fin n))
  | (some S', _) => some S'
  | (none, _) => none

def reducePhaseBody {n : ℕ} (S_cur : Finset (Fin n)) (h2 : 2 ≤ S_cur.card)
    (k' : ℕ) (ε δ : ℝ) (t : ℕ)
    (hm_all : ∀ j, 1 ≤ j → 1 ≤ reduceM k' ε δ t j) :
    Option (Finset (Fin n)) × ℕ → ProdAlg n (Option (Finset (Fin n)) × ℕ)
  | (_, j) =>
      if hj : 1 ≤ j then reduceTrialProd S_cur h2 k' ε δ t j (hm_all j hj)
      else reduceTrialProd S_cur h2 k' ε δ t 1 (hm_all 1 le_rfl)

def reducePhaseProd {n : ℕ} (S_cur : Finset (Fin n)) (h2 : 2 ≤ S_cur.card)
    (k' : ℕ) (ε δ : ℝ) (t : ℕ)
    (hm_all : ∀ j, 1 ≤ j → 1 ≤ reduceM k' ε δ t j) : ProdAlg n (Finset (Fin n)) :=
  ProdAlg.whileLoopActive reducePhaseDone (reducePhaseBody S_cur h2 k' ε δ t hm_all) (none, 1)

lemma reducePhaseProd_goodSub {n : ℕ} (P : AdmissibleMatrix n)
    (S_cur : Finset (Fin n)) (k' : ℕ) (hk1 : 1 ≤ k') (hbig : 16 * k' < S_cur.card)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {t : ℕ} (ht : 1 ≤ t) :
    let h2 : 2 ≤ S_cur.card := by omega
    let hm_all : ∀ j, 1 ≤ j → 1 ≤ reduceM k' ε δ t j := fun j hj =>
      (reduceM_props hk1 hε0 hε1 hδ0 hδ1 ht hj).1
    ∃ G : GoodSub (reducePhaseProd S_cur h2 k' ε δ t hm_all).toSeqAlg P,
      1 ≤ G.mass + ENNReal.ofReal (reduceDeltaT δ t) ∧
      G.cost ≤ ENNReal.ofReal (12801 * (S_cur.card : ℝ) * ε⁻¹ ^ 2 *
        ((400 : ℝ) / 361) ^ (t - 1) * ((70 + 5 * t : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ)) ∧
      (∀ q S', G.val (q, S') ≠ 0 →
        S' ⊆ S_cur ∧ k' < S'.card ∧ 8 * S'.card ≤ 7 * S_cur.card ∧
        (∀ a ∈ P.subTop S' k', ∀ b ∈ S_cur \ S', P.gt b a → P.delta b a ≤ reduceEps ε t)) := by
  have h2 : 2 ≤ S_cur.card := by omega
  let hm_all : ∀ j, 1 ≤ j → 1 ≤ reduceM k' ε δ t j := fun j hj =>
    (reduceM_props hk1 hε0 hε1 hδ0 hδ1 ht hj).1
  dsimp only
  let body := reducePhaseBody S_cur h2 k' ε δ t hm_all
  let stepG : ∀ s : Option (Finset (Fin n)) × ℕ, GoodSub (body s).toSeqAlg P
    | (o, j) =>
        if hj : 1 ≤ j then
          (reduceTrialProd_goodSub P S_cur k' hk1 hbig hε0 hε1 hδ0 hδ1 ht hj).choose.ofHaltEq
            (fun q s' => by dsimp only [body, reducePhaseBody]; rw [dif_pos hj])
        else GoodSub.full (body (o, j)).toSeqAlg P
  have hstep_spec : ∀ j (hj : 1 ≤ j),
      1 ≤ (stepG (none, j)).mass + ENNReal.ofReal (reduceDeltaTJ δ t j) ∧
      (stepG (none, j)).cost ≤ (((S_cur.card - 1) * reduceM k' ε δ t j : ℕ) : ℝ≥0∞) ∧
      (∑' q : ℕ, (stepG (none, j)).val (q, (none, j + 1))) ≤ ENNReal.ofReal ((4 : ℝ) / 5) ∧
      (∀ q S', (stepG (none, j)).val (q, (some S', j + 1)) ≠ 0 →
        S' ⊆ S_cur ∧ k' < S'.card ∧ 8 * S'.card ≤ 7 * S_cur.card ∧
        (∀ a ∈ P.subTop S' k', ∀ b ∈ S_cur \ S', P.gt b a → P.delta b a ≤ reduceEps ε t)) ∧
      (∀ q res j', (stepG (none, j)).val (q, (res, j')) ≠ 0 → j' = j + 1) := by
    intro j hj
    have hsp := (reduceTrialProd_goodSub P S_cur k' hk1 hbig hε0 hε1 hδ0 hδ1 ht hj).choose_spec
    dsimp only [stepG]
    rw [dif_pos hj]
    exact hsp
  let GW := GoodSub.whileLoop reducePhaseDone body (none, 1) stepG
  -- Invariant: at iteration k, active state is ONLY (none, k + 1), with total weight ≤ (4/5)^k
  have hactive_only : ∀ k q s,
      GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k q s ≠ 0 → s.2 = k + 1 := by
    intro k
    induction k with
    | zero =>
        intro q s hne
        dsimp only [GoodSub.goodLoopRun] at hne
        by_cases h : q = 0 ∧ s = (none, 1)
        · rw [h.2]
        · exact absurd (if_neg h) hne
    | succ k ih =>
        intro q s' hne
        dsimp only [GoodSub.goodLoopRun] at hne
        by_contra hnot
        apply hne
        refine Finset.sum_eq_zero fun t₁ _ => ENNReal.tsum_eq_zero.mpr fun s => ?_
        split_ifs with hd
        · by_cases hr : GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k t₁ s = 0
          · simp [hr]
          · have hs2 : s.2 = k + 1 := ih t₁ s hr
            rcases s with ⟨_ | S', j⟩
            · dsimp only at hs2; subst hs2
              have hv0 : (stepG (none, k + 1)).val (q - t₁, s') = 0 := by
                by_contra hv; exact hnot ((hstep_spec (k + 1) (Nat.succ_pos k)).2.2.2.2 (q - t₁) s'.1 s'.2 hv)
              rw [hv0, mul_zero]
            · cases hd
        · rfl
  have hactive_mass : ∀ k : ℕ,
      (∑' q : ℕ, GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k q (none, k + 1)) ≤
        ENNReal.ofReal (((4 : ℝ) / 5) ^ k) := by
    intro k
    induction k with
    | zero =>
        rw [pow_zero, ENNReal.ofReal_one, tsum_eq_single 0]
        · simp [GoodSub.goodLoopRun]
        · intro q hq; simp [GoodSub.goodLoopRun, hq]
    | succ k ih =>
        dsimp only [GoodSub.goodLoopRun]
        have hant := ennreal_tsum_antidiag (fun t₁ t₂ => ∑' s : Option (Finset (Fin n)) × ℕ,
          @ite ℝ≥0∞ (reducePhaseDone s = none)
            (@Option.instDecidableEq (Finset (Fin n)) (fun a b => Classical.propDecidable (a = b)) _ _)
            (GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k t₁ s *
              (stepG s).val (t₂, (none, k + 1 + 1))) 0)
        rw [hant]
        have hinner : ∀ t₁ : ℕ, (∑' t₂ : ℕ, ∑' s : Option (Finset (Fin n)) × ℕ,
            @ite ℝ≥0∞ (reducePhaseDone s = none)
              (@Option.instDecidableEq (Finset (Fin n)) (fun a b => Classical.propDecidable (a = b)) _ _)
              (GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k t₁ s *
                (stepG s).val (t₂, (none, k + 1 + 1))) 0) =
            GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k t₁ (none, k + 1) *
              ∑' t₂ : ℕ, (stepG (none, k + 1)).val (t₂, (none, k + 1 + 1)) := by
          intro t₁
          rw [ENNReal.tsum_comm, tsum_eq_single (none, k + 1)]
          · simp only [reducePhaseDone, ↓reduceIte, ENNReal.tsum_mul_left]
          · intro s hne
            refine ENNReal.tsum_eq_zero.mpr fun t₂ => ?_
            split_ifs with hd
            · rcases s with ⟨_ | S', j⟩
              · have hj : j ≠ k + 1 := fun h => hne (by simp [h])
                have hr0 : GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k t₁ (none, j) = 0 := by
                  by_contra hr; exact hj (hactive_only k t₁ (none, j) hr)
                rw [hr0, zero_mul]
              · cases hd
            · rfl
        simp_rw [hinner]
        rw [ENNReal.tsum_mul_right, pow_succ, ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' ih (hstep_spec (k + 1) (Nat.succ_pos k)).2.2.1
  -- Compute stepCost bound
  set C_t : ℝ := 12801 * (S_cur.card : ℝ) * ε⁻¹ ^ 2 * ((400 : ℝ) / 361) ^ (t - 1) * Real.log ((k' : ℝ) / δ)
  have hlog_pos : 0 < Real.log ((k' : ℝ) / δ) := by
    refine Real.log_pos ((one_lt_div hδ0).mpr ?_)
    have : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk1
    linarith
  have hCt_nonneg : 0 ≤ C_t := by dsimp only [C_t]; positivity
  have hstepCost_le : (∑' k : ℕ, ∑' q : ℕ, ∑' s : Option (Finset (Fin n)) × ℕ,
      @ite ℝ≥0∞ (reducePhaseDone s = none)
        (@Option.instDecidableEq (Finset (Fin n)) (fun a b => Classical.propDecidable (a = b)) _ _)
        (GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k q s * (stepG s).cost) 0) ≤
      ENNReal.ofReal (C_t * ((70 + 5 * t : ℕ) : ℝ)) := by
    have hterm : ∀ k : ℕ, (∑' q : ℕ, ∑' s : Option (Finset (Fin n)) × ℕ,
        @ite ℝ≥0∞ (reducePhaseDone s = none)
          (@Option.instDecidableEq (Finset (Fin n)) (fun a b => Classical.propDecidable (a = b)) _ _)
          (GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k q s * (stepG s).cost) 0) ≤
        ENNReal.ofReal (C_t * (((9 + t : ℕ) : ℝ) * ((4 : ℝ) / 5) ^ k +
          ((k + 1 : ℕ) : ℝ) * ((4 : ℝ) / 5) ^ k)) := by
      intro k
      have hsingle : ∀ q : ℕ, (∑' s : Option (Finset (Fin n)) × ℕ,
          @ite ℝ≥0∞ (reducePhaseDone s = none)
            (@Option.instDecidableEq (Finset (Fin n)) (fun a b => Classical.propDecidable (a = b)) _ _)
            (GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k q s * (stepG s).cost) 0) =
          GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k q (none, k + 1) *
            (stepG (none, k + 1)).cost := by
        intro q
        rw [tsum_eq_single (none, k + 1)]
        · simp [reducePhaseDone]
        · intro s hne
          split_ifs with hd
          · rcases s with ⟨_ | S', j⟩
            · have hj : j ≠ k + 1 := fun h => hne (by simp [h])
              have hr0 : GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k q (none, j) = 0 := by
                by_contra hr; exact hj (hactive_only k q (none, j) hr)
              rw [hr0, zero_mul]
            · cases hd
          · rfl
      simp_rw [hsingle]
      rw [ENNReal.tsum_mul_right]
      have hm_lt := (reduceM_props hk1 hε0 hε1 hδ0 hδ1 ht (Nat.succ_pos k)).2.2
      have hcost_k : (stepG (none, k + 1)).cost ≤
          ENNReal.ofReal (C_t * ((9 + t + (k + 1) : ℕ) : ℝ)) := by
        calc (stepG (none, k + 1)).cost
            ≤ (((S_cur.card - 1) * reduceM k' ε δ t (k + 1) : ℕ) : ℝ≥0∞) :=
              (hstep_spec (k + 1) (Nat.succ_pos k)).2.1
          _ = ENNReal.ofReal (((S_cur.card - 1 : ℕ) : ℝ) * (reduceM k' ε δ t (k + 1) : ℝ)) := by
              rw [Nat.cast_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (C_t * ((9 + t + (k + 1) : ℕ) : ℝ)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hS1 : ((S_cur.card - 1 : ℕ) : ℝ) ≤ (S_cur.card : ℝ) := by exact_mod_cast Nat.sub_le S_cur.card 1
              have h1 : ((S_cur.card - 1 : ℕ) : ℝ) * (reduceM k' ε δ t (k + 1) : ℝ) ≤
                  (S_cur.card : ℝ) * (reduceM k' ε δ t (k + 1) : ℝ) :=
                mul_le_mul_of_nonneg_right hS1 (Nat.cast_nonneg _)
              have h2 : (S_cur.card : ℝ) * (reduceM k' ε δ t (k + 1) : ℝ) ≤
                  (S_cur.card : ℝ) * (12801 * ε⁻¹ ^ 2 * ((400 : ℝ) / 361) ^ (t - 1) *
                    ((9 + t + (k + 1) : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ)) :=
                mul_le_mul_of_nonneg_left hm_lt.le (Nat.cast_nonneg _)
              dsimp only [C_t]; linarith
      calc _ ≤ ENNReal.ofReal (((4 : ℝ) / 5) ^ k) * ENNReal.ofReal (C_t * ((9 + t + (k + 1) : ℕ) : ℝ)) :=
            mul_le_mul' (hactive_mass k) hcost_k
        _ = ENNReal.ofReal (C_t * (((9 + t : ℕ) : ℝ) * ((4 : ℝ) / 5) ^ k +
              ((k + 1 : ℕ) : ℝ) * ((4 : ℝ) / 5) ^ k)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; push_cast; ring
    calc _ ≤ ∑' k : ℕ, ENNReal.ofReal (C_t * (((9 + t : ℕ) : ℝ) * ((4 : ℝ) / 5) ^ k +
              ((k + 1 : ℕ) : ℝ) * ((4 : ℝ) / 5) ^ k)) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal C_t * (ENNReal.ofReal ((9 + t : ℕ) : ℝ) * (∑' k : ℕ, ENNReal.ofReal (((4 : ℝ) / 5) ^ k)) +
            ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * ((4 : ℝ) / 5) ^ k)) := by
          rw [mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
            ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine tsum_congr fun k => ?_
          have h1 : 0 ≤ C_t * (((9 + t : ℕ) : ℝ) * ((4 : ℝ) / 5) ^ k) :=
            mul_nonneg hCt_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) k))
          have h2 : 0 ≤ C_t * (((k + 1 : ℕ) : ℝ) * ((4 : ℝ) / 5) ^ k) :=
            mul_nonneg hCt_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) k))
          rw [mul_add, ENNReal.ofReal_add h1 h2,
            ENNReal.ofReal_mul hCt_nonneg, ENNReal.ofReal_mul hCt_nonneg,
            ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ENNReal.ofReal (C_t * ((70 + 5 * t : ℕ) : ℝ)) := by
          rw [ennreal_tsum_geom (by norm_num) (by norm_num),
            ennreal_tsum_succ_mul_geom (by norm_num) (by norm_num),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (by norm_num),
            ← ENNReal.ofReal_mul hCt_nonneg]
          congr 1; push_cast; ring
  have hfin : (∑' k : ℕ, ∑' q : ℕ, ∑' s : Option (Finset (Fin n)) × ℕ,
      @ite ℝ≥0∞ (reducePhaseDone s = none)
        (@Option.instDecidableEq (Finset (Fin n)) (fun a b => Classical.propDecidable (a = b)) _ _)
        (GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k q s * (stepG s).cost) 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hstepCost_le
  -- Mass union bound
  let failFn : Option (Finset (Fin n)) × ℕ → ℝ≥0∞ := fun s => ENNReal.ofReal (reduceDeltaTJ δ t s.2)
  have hGW_mass : 1 ≤ GW.mass + ENNReal.ofReal (reduceDeltaT δ t) := by
    have hstep := GoodSub.whileLoop_mass_ge reducePhaseDone body (none, 1) stepG failFn (fun k q s hr hd => by
      have hs2 := hactive_only k q s hr
      rcases s with ⟨_ | S', j⟩
      · dsimp only at hs2; subst hs2
        exact (hstep_spec (k + 1) (Nat.succ_pos k)).1
      · cases hd) hfin
    refine hstep.trans (add_le_add_left ?_ GW.mass)
    calc (∑' k : ℕ, ∑' q : ℕ, ∑' s : Option (Finset (Fin n)) × ℕ,
            @ite ℝ≥0∞ (reducePhaseDone s = none)
              (@Option.instDecidableEq (Finset (Fin n)) (fun a b => Classical.propDecidable (a = b)) _ _)
              (GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k q s * failFn s) 0)
        ≤ ∑' k : ℕ, ENNReal.ofReal (reduceDeltaT δ t / 2 * ((1 : ℝ) / 2) ^ k) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          have hsingle : ∀ q : ℕ, (∑' s : Option (Finset (Fin n)) × ℕ,
              @ite ℝ≥0∞ (reducePhaseDone s = none)
                (@Option.instDecidableEq (Finset (Fin n)) (fun a b => Classical.propDecidable (a = b)) _ _)
                (GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k q s * failFn s) 0) =
              GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k q (none, k + 1) *
                ENNReal.ofReal (reduceDeltaTJ δ t (k + 1)) := by
            intro q
            rw [tsum_eq_single (none, k + 1)]
            · simp [reducePhaseDone, failFn]
            · intro s hne
              split_ifs with hd
              · rcases s with ⟨_ | S', j⟩
                · have hj : j ≠ k + 1 := fun h => hne (by simp [h])
                  have hr0 : GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k q (none, j) = 0 := by
                    by_contra hr; exact hj (hactive_only k q (none, j) hr)
                  rw [hr0, zero_mul]
                · cases hd
              · rfl
          simp_rw [hsingle]
          rw [ENNReal.tsum_mul_right]
          have hle1 : (∑' q : ℕ, GoodSub.goodLoopRun reducePhaseDone body (none, 1) stepG k q (none, k + 1)) ≤ 1 :=
            (hactive_mass k).trans (by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by norm_num) (by norm_num)))
          calc _ ≤ 1 * ENNReal.ofReal (reduceDeltaTJ δ t (k + 1)) := mul_le_mul_right' hle1 _
            _ = ENNReal.ofReal (reduceDeltaT δ t / 2 * ((1 : ℝ) / 2) ^ k) := by
                rw [one_mul]; congr 1; unfold reduceDeltaTJ
                rw [pow_succ, show ((1 : ℝ) / 2) ^ k = 1 / (2 : ℝ) ^ k by rw [one_div_pow]]; ring
      _ = ENNReal.ofReal (reduceDeltaT δ t) := by
          have hdt_pos : 0 ≤ reduceDeltaT δ t / 2 := by unfold reduceDeltaT; positivity
          have hpull : (∑' k : ℕ, ENNReal.ofReal (reduceDeltaT δ t / 2 * ((1 : ℝ) / 2) ^ k)) =
              ENNReal.ofReal (reduceDeltaT δ t / 2) * ∑' k : ℕ, ENNReal.ofReal (((1 : ℝ) / 2) ^ k) := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun k => ENNReal.ofReal_mul hdt_pos
          rw [hpull, ennreal_tsum_geom (by norm_num) (by norm_num), ← ENNReal.ofReal_mul hdt_pos]
          congr 1; ring
  have hEqHalt : ∀ q S', haltProb (SeqAlg.whileLoop reducePhaseDone body (none, 1)) P q S' =
      haltProb (reducePhaseProd S_cur h2 k' ε δ t hm_all).toSeqAlg P q S' :=
    fun q S' => (haltProb_prodAlg_whileLoopActive reducePhaseDone body (none, 1) rfl P q S').symm
  refine ⟨GW.ofHaltEq hEqHalt, hGW_mass, ?_, ?_⟩
  · rw [GoodSub.ofHaltEq_cost]
    calc GW.cost ≤ ENNReal.ofReal (C_t * ((70 + 5 * t : ℕ) : ℝ)) :=
          (GoodSub.whileLoop_cost_le reducePhaseDone body (none, 1) stepG).trans hstepCost_le
      _ = _ := by dsimp only [C_t]; congr 1; ring
  · intro q S' hne
    let Inv : Option (Finset (Fin n)) × ℕ → Prop := fun s =>
      1 ≤ s.2 ∧ match s.1 with
      | none => True
      | some S'' => S'' ⊆ S_cur ∧ k' < S''.card ∧ 8 * S''.card ≤ 7 * S_cur.card ∧
          (∀ a ∈ P.subTop S'' k', ∀ b ∈ S_cur \ S'', P.gt b a → P.delta b a ≤ reduceEps ε t)
    obtain ⟨s, hInv, hdone⟩ := GoodSub.whileLoop_support_inv reducePhaseDone body (none, 1) stepG
      (Inv := Inv) ⟨le_rfl, trivial⟩ (fun s q' s' hIs hd hstep => by
        rcases s with ⟨_ | S'', j⟩
        · have hj : 1 ≤ j := hIs.1
          have hj' : s'.2 = j + 1 := (hstep_spec j hj).2.2.2.2 q' s'.1 s'.2 hstep
          rcases s' with ⟨_ | S''', j'⟩
          · dsimp only at hj'; exact ⟨by omega, trivial⟩
          · dsimp only at hj'; subst hj'
            exact ⟨by omega, (hstep_spec j hj).2.2.2.1 q' S''' hstep⟩
        · cases hd) hne
    rcases s with ⟨_ | S'', j⟩
    · cases hdone
    · have heq := Option.some.inj hdone; subst heq; exact hInv.2

-- Outer recursion of Reduce (fuel = S.card)

def reduceAux {n : ℕ} (k' : ℕ) (ε δ : ℝ)
    (hm_all : ∀ t j, 1 ≤ t → 1 ≤ j → 1 ≤ reduceM k' ε δ t j) :
    (fuel : ℕ) → (t : ℕ) → (S : Finset (Fin n)) → SeqAlg n (Finset (Fin n))
  | 0, _, S => SeqAlg.pure S
  | fuel + 1, t, S =>
      if _hbig : 16 * k' < S.card then
        if ht : 1 ≤ t then
          if h2 : 2 ≤ S.card then
            (reducePhaseProd S h2 k' ε δ t (fun j hj => hm_all t j ht hj)).toSeqAlg.bind
              (fun S' => reduceAux k' ε δ hm_all fuel (t + 1) S')
          else SeqAlg.pure S
        else SeqAlg.pure S
      else SeqAlg.pure S

def reduceAlg {n : ℕ} (S : Finset (Fin n)) (k' : ℕ) (ε δ : ℝ)
    (hk1 : 1 ≤ k') (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    SeqAlg n (Finset (Fin n)) :=
  reduceAux k' ε δ (fun _ _ ht hj => (reduceM_props hk1 hε0 hε1 hδ0 hδ1 ht hj).1) S.card 1 S

def reducePsi (t : ℕ) : ℝ :=
  ((400 : ℝ) / 361) ^ (t - 1) * ((1805 : ℝ) / 11 * (t : ℝ) + 909720 / 121)

lemma reducePsi_step {t : ℕ} (ht : 1 ≤ t) :
    ((400 : ℝ) / 361) ^ (t - 1) * ((70 + 5 * t : ℕ) : ℝ) + (7 / 8) * reducePsi (t + 1) = reducePsi t := by
  unfold reducePsi
  have hsub : t + 1 - 1 = (t - 1) + 1 := by omega
  rw [hsub, pow_succ]
  push_cast
  ring

lemma reduceAux_guarantee {n : ℕ} (P : AdmissibleMatrix n)
    (k' : ℕ) (hk1 : 1 ≤ k') {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let hm_all : ∀ t j, 1 ≤ t → 1 ≤ j → 1 ≤ reduceM k' ε δ t j :=
      fun _ _ ht hj => (reduceM_props hk1 hε0 hε1 hδ0 hδ1 ht hj).1
    ∀ (fuel t : ℕ) (S : Finset (Fin n)),
      1 ≤ t → k' < S.card → S.card ≤ fuel + 16 * k' →
      ∃ G : GoodSub (reduceAux k' ε δ hm_all fuel t S) P,
        1 ≤ G.mass + ENNReal.ofReal (δ / (4 * (2 : ℝ) ^ (t - 1))) ∧
        G.cost ≤ ENNReal.ofReal (12801 * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ) * reducePsi t) ∧
        (∀ q SL, G.val (q, SL) ≠ 0 →
          SL ⊆ S ∧ k' < SL.card ∧ SL.card ≤ min S.card (16 * k') ∧
          (∀ T : Finset (Fin n), ∀ γ : ℝ, 0 ≤ γ →
            P.IsPACTopK SL k' γ T → P.IsPACTopK S k' (γ + (ε / 2) * ((19 : ℝ) / 20) ^ (t - 1)) T)) := by
  intro hm_all fuel
  induction fuel with
  | zero =>
      intro t S ht hkS hcard
      have halg : reduceAux k' ε δ hm_all 0 t S = SeqAlg.pure S := rfl
      rw [halg]
      refine ⟨GoodSub.pure S P, ?_, ?_, ?_⟩
      · rw [GoodSub.pure_mass]; exact le_self_add
      · rw [GoodSub.pure_cost]; exact zero_le _
      · intro q SL hne
        dsimp only [GoodSub.pure] at hne
        by_cases hp : (q, SL) = (0, S)
        · rcases Prod.mk.inj hp with ⟨_, rfl⟩
          refine ⟨Finset.Subset.refl _, hkS, by omega, fun T γ _ hT => ?_⟩
          refine ⟨hT.1, hT.2.1, fun a ha b hb hba => ?_⟩
          have hnn : 0 ≤ (ε / 2) * ((19 : ℝ) / 20) ^ (t - 1) := by positivity
          linarith [hT.2.2 a ha b hb hba]
        · exact absurd (if_neg hp) hne
  | succ fuel ih =>
      intro t S ht hkS hcard
      by_cases hbig : 16 * k' < S.card
      · have h2 : 2 ≤ S.card := by omega
        have halg : reduceAux k' ε δ hm_all (fuel + 1) t S =
            (reducePhaseProd S h2 k' ε δ t (fun j hj => hm_all t j ht hj)).toSeqAlg.bind
              (fun S' => reduceAux k' ε δ hm_all fuel (t + 1) S') := by
          dsimp only [reduceAux]; rw [dif_pos hbig, dif_pos ht, dif_pos h2]
        rw [halg]
        obtain ⟨Gp, hGp_mass, hGp_cost, hGp_supp⟩ :=
          reducePhaseProd_goodSub P S k' hk1 hbig hε0 hε1 hδ0 hδ1 ht
        let F : ∀ S' : Finset (Fin n), GoodSub (reduceAux k' ε δ hm_all fuel (t + 1) S') P := fun S' =>
          if hcond : k' < S'.card ∧ S'.card ≤ fuel + 16 * k' then
            (ih (t + 1) S' (by omega) hcond.1 hcond.2).choose
          else GoodSub.full _ P
        have hF_spec : ∀ q₁ S', Gp.val (q₁, S') ≠ 0 →
            1 ≤ (F S').mass + ENNReal.ofReal (δ / (4 * (2 : ℝ) ^ t)) ∧
            (F S').cost ≤ ENNReal.ofReal (12801 * (S'.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ) * reducePsi (t + 1)) ∧
            (∀ q₂ SL, (F S').val (q₂, SL) ≠ 0 →
              SL ⊆ S' ∧ k' < SL.card ∧ SL.card ≤ min S'.card (16 * k') ∧
              (∀ T : Finset (Fin n), ∀ γ : ℝ, 0 ≤ γ →
                P.IsPACTopK SL k' γ T → P.IsPACTopK S' k' (γ + (ε / 2) * ((19 : ℝ) / 20) ^ t) T)) := by
          intro q₁ S' hne
          obtain ⟨_, hklt, hshrink, _⟩ := hGp_supp q₁ S' hne
          have hcond : k' < S'.card ∧ S'.card ≤ fuel + 16 * k' := ⟨hklt, by omega⟩
          have hsp := (ih (t + 1) S' (by omega) hcond.1 hcond.2).choose_spec
          dsimp only [F]
          rw [dif_pos hcond]
          simpa [Nat.add_sub_cancel] using hsp
        refine ⟨Gp.bind F, ?_, ?_, ?_⟩
        · have hstep := GoodSub.bind_mass_ge Gp F hGp_mass (δ₂ := ENNReal.ofReal (δ / (4 * (2 : ℝ) ^ t)))
            (fun q₁ S' hne => (hF_spec q₁ S' hne).1)
          have hadd : ENNReal.ofReal (reduceDeltaT δ t) + ENNReal.ofReal (δ / (4 * (2 : ℝ) ^ t)) =
              ENNReal.ofReal (δ / (4 * (2 : ℝ) ^ (t - 1))) := by
            rw [← ENNReal.ofReal_add (by unfold reduceDeltaT; positivity) (by positivity)]
            congr 1
            unfold reduceDeltaT
            have ht1 : t = (t - 1) + 1 := by omega
            conv_lhs => rw [ht1, pow_succ]
            ring
          rwa [hadd] at hstep
        · have hlog_pos : 0 < Real.log ((k' : ℝ) / δ) := by
            refine Real.log_pos ((one_lt_div hδ0).mpr ?_)
            have : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk1
            linarith
          have hpsi_nonneg : 0 ≤ reducePsi (t + 1) := by unfold reducePsi; positivity
          set E₂ : ℝ := 12801 * ((7 / 8 : ℝ) * (S.card : ℝ)) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ) * reducePsi (t + 1)
          have hF_cost : ∀ q₁ S', Gp.val (q₁, S') ≠ 0 → (F S').cost ≤ ENNReal.ofReal E₂ := by
            intro q₁ S' hne
            obtain ⟨_, _, hshrink, _⟩ := hGp_supp q₁ S' hne
            refine (hF_spec q₁ S' hne).2.1.trans (ENNReal.ofReal_le_ofReal ?_)
            have hS'_le : (S'.card : ℝ) ≤ (7 / 8 : ℝ) * (S.card : ℝ) := by
              have hR : (8 : ℝ) * (S'.card : ℝ) ≤ 7 * (S.card : ℝ) := by exact_mod_cast hshrink
              linarith
            have hcoef : 0 ≤ 12801 * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ) * reducePsi (t + 1) := by positivity
            dsimp only [E₂]; nlinarith
          have hcost := (GoodSub.bind_cost_le_const Gp F hF_cost).trans (add_le_add_right hGp_cost _)
          refine hcost.trans ?_
          rw [← ENNReal.ofReal_add (by positivity) (by dsimp only [E₂]; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hstep := reducePsi_step ht
          set A : ℝ := 12801 * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ)
          have heq_cost : 12801 * (S.card : ℝ) * ε⁻¹ ^ 2 * ((400 : ℝ) / 361) ^ (t - 1) *
              ((70 + 5 * t : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ) + E₂ = A * reducePsi t := by
            calc 12801 * (S.card : ℝ) * ε⁻¹ ^ 2 * ((400 : ℝ) / 361) ^ (t - 1) * ((70 + 5 * t : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ) + E₂
                = A * (((400 : ℝ) / 361) ^ (t - 1) * ((70 + 5 * t : ℕ) : ℝ) + (7 / 8) * reducePsi (t + 1)) := by
                  dsimp only [A, E₂]; ring
              _ = A * reducePsi t := by rw [hstep]
          exact le_of_eq heq_cost
        · intro q SL hne
          obtain ⟨q₁, S', _, hGp1, hF1⟩ := GoodSub.bind_support Gp F hne
          obtain ⟨hsub1, hklt1, hshrink1, hinv1⟩ := hGp_supp q₁ S' hGp1
          obtain ⟨hsub2, hklt2, hle2, hpac2⟩ := (hF_spec q₁ S' hGp1).2.2 (q - q₁) SL hF1
          refine ⟨hsub2.trans hsub1, hklt2, ?_, fun T γ hγ hT => ?_⟩
          · have hcard1 : S'.card ≤ S.card := Finset.card_le_card hsub1
            omega
          · have hT' := hpac2 T γ hγ hT
            have hcomp := P.isPACTopK_compose hsub1 (le_of_lt hklt1)
              (by unfold reduceEps; positivity) (by positivity) hinv1 hT'
            have hsum : reduceEps ε t + (γ + (ε / 2) * ((19 : ℝ) / 20) ^ t) =
                γ + (ε / 2) * ((19 : ℝ) / 20) ^ (t - 1) := by
              unfold reduceEps
              have hpow : ((19 : ℝ) / 20) ^ t = ((19 : ℝ) / 20) ^ (t - 1) * (19 / 20) := by
                rw [← pow_succ, Nat.sub_add_cancel ht]
              rw [hpow]; ring
            rwa [hsum] at hcomp
      · have halg : reduceAux k' ε δ hm_all (fuel + 1) t S = SeqAlg.pure S := by
          dsimp only [reduceAux]; rw [dif_neg hbig]
        rw [halg]
        refine ⟨GoodSub.pure S P, ?_, ?_, ?_⟩
        · rw [GoodSub.pure_mass]; exact le_self_add
        · rw [GoodSub.pure_cost]; exact zero_le _
        · intro q SL hne
          dsimp only [GoodSub.pure] at hne
          by_cases hp : (q, SL) = (0, S)
          · rcases Prod.mk.inj hp with ⟨_, rfl⟩
            refine ⟨Finset.Subset.refl _, hkS, by omega, fun T γ _ hT => ?_⟩
            refine ⟨hT.1, hT.2.1, fun a ha b hb hba => ?_⟩
            have hnn : 0 ≤ (ε / 2) * ((19 : ℝ) / 20) ^ (t - 1) := by positivity
            linarith [hT.2.2 a ha b hb hba]
          · exact absurd (if_neg hp) hne

-- Lemma 5.2: Global Guarantee for Reduce

theorem reduceAlg_guarantee {n : ℕ} (P : AdmissibleMatrix n)
    (S : Finset (Fin n)) (k' : ℕ) (hk1 : 1 ≤ k') (h2k : 2 * k' ≤ S.card)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ G : GoodSub (reduceAlg S k' ε δ hk1 hε0 hε1 hδ0 hδ1) P,
      1 ≤ G.mass + ENNReal.ofReal (δ / 4) ∧
      G.cost ≤ ENNReal.ofReal ((C_A : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ)) ∧
      (∀ q SL, G.val (q, SL) ≠ 0 →
        SL ⊆ S ∧ k' < SL.card ∧ SL.card ≤ min S.card (16 * k') ∧
        (∀ T : Finset (Fin n), P.IsPACTopK SL k' (ε / 2) T → P.IsPACTopK S k' ε T)) := by
  obtain ⟨G, hmass, hcost, hsupp⟩ :=
    reduceAux_guarantee P k' hk1 hε0 hε1 hδ0 hδ1 S.card 1 S le_rfl (by omega) (by omega)
  refine ⟨G, by simpa using hmass, ?_, ?_⟩
  · refine hcost.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpsi1 : 12801 * reducePsi 1 ≤ (C_A : ℝ) := by
      unfold reducePsi C_A; norm_num
    have hlog_pos : 0 < Real.log ((k' : ℝ) / δ) := by
      refine Real.log_pos ((one_lt_div hδ0).mpr ?_)
      have : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk1
      linarith
    have hnn : 0 ≤ (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ) := by positivity
    nlinarith
  · intro q SL hne
    obtain ⟨hsub, hklt, hle, hpac⟩ := hsupp q SL hne
    refine ⟨hsub, hklt, hle, fun T hT => ?_⟩
    have h1 := hpac T (ε / 2) (by positivity) hT
    have heq : ε / 2 + ε / 2 * ((19 : ℝ) / 20) ^ (1 - 1) = ε := by ring
    rwa [heq] at h1

-- Productive version of Reduce when 16 * k' < S.card

def reduceProdAlg {n : ℕ} (S : Finset (Fin n)) (k' : ℕ) (ε δ : ℝ)
    (hk1 : 1 ≤ k') (hbig : 16 * k' < S.card)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ProdAlg n (Finset (Fin n)) :=
  let hm_all : ∀ t j, 1 ≤ t → 1 ≤ j → 1 ≤ reduceM k' ε δ t j :=
    fun _ _ ht hj => (reduceM_props hk1 hε0 hε1 hδ0 hδ1 ht hj).1
  (reducePhaseProd S (by omega) k' ε δ 1 (fun j hj => hm_all 1 j le_rfl hj)).bind
    (fun S' => reduceAux k' ε δ hm_all (S.card - 1) 2 S')

lemma haltProb_reduceProdAlg {n : ℕ} (S : Finset (Fin n)) (k' : ℕ) (ε δ : ℝ)
    (hk1 : 1 ≤ k') (hbig : 16 * k' < S.card)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (P : AdmissibleMatrix n) (q : ℕ) (SL : Finset (Fin n)) :
    haltProb (reduceProdAlg S k' ε δ hk1 hbig hε0 hε1 hδ0 hδ1).toSeqAlg P q SL =
      haltProb (reduceAlg S k' ε δ hk1 hε0 hε1 hδ0 hδ1) P q SL := by
  dsimp only [reduceProdAlg, reduceAlg]
  rw [haltProb_prodAlg_bind]
  have hS : S.card = (S.card - 1) + 1 := by omega
  conv_rhs => rw [hS]
  dsimp only [reduceAux]
  rw [dif_pos hbig, dif_pos le_rfl, dif_pos (by omega : 2 ≤ S.card)]

end

end FrontierRL.ShortlistCost592

namespace FrontierRL.ShortlistCost592

open scoped Classical BigOperators ENNReal
noncomputable section

-- ============================================================================
-- Section 9: Layer 2 Phase B — Three-Way Noisy QuickSelect (Lemma 5.3)
-- ============================================================================

def C_B : ℕ := 1848

def qsDelta (δ : ℝ) (s : ℕ) : ℝ := δ / (4 * ((s : ℝ) ^ 2))

def qsQ (U_card : ℕ) (ε δ : ℝ) (s : ℕ) : ℕ :=
  Nat.ceil (32 * ε⁻¹ ^ 2 * Real.log (2 * (U_card : ℝ) / qsDelta δ s))

-- Elementary integer helper: s <= 2^(s - 1) for all s >= 1
lemma nat_le_two_pow_sub_one : ∀ s : ℕ, 1 ≤ s → s ≤ 2 ^ (s - 1)
  | 0, hs => by omega
  | 1, _ => by norm_num
  | s + 2, _ => by
      have ih := nat_le_two_pow_sub_one (s + 1) (by omega)
      have hpow : 2 ^ (s + 2 - 1) = 2 * 2 ^ (s + 1 - 1) := by
        show 2 ^ (s + 1) = 2 * 2 ^ s
        rw [pow_succ, mul_comm]
      omega

-- Parameter bounds for QuickSelect (Lemma 5.3)
lemma qsQ_props {k' U_card s : ℕ} {ε δ : ℝ}
    (hk1 : 1 ≤ k') (hU2 : 2 ≤ U_card) (hU16 : U_card ≤ 16 * k') (hs1 : 1 ≤ s)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 ≤ qsQ U_card ε δ s ∧
    2 * Real.exp (-2 * (qsQ U_card ε δ s : ℝ) * (ε / 8) ^ 2) ≤ qsDelta δ s / (U_card : ℝ) ∧
    (qsQ U_card ε δ s : ℝ) < 33 * ε⁻¹ ^ 2 * ((6 + 2 * s : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ) := by
  have hk_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (show 0 < k' by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk1
  have hU_pos : (0 : ℝ) < (U_card : ℝ) := by exact_mod_cast (show 0 < U_card by omega)
  have hU_ge2 : (2 : ℝ) ≤ (U_card : ℝ) := by exact_mod_cast hU2
  have hU_le : (U_card : ℝ) ≤ 16 * (k' : ℝ) := by exact_mod_cast hU16
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hd_pos : 0 < qsDelta δ s := by
    unfold qsDelta
    exact div_pos hδ0 (mul_pos (by norm_num) (pow_pos hs_pos 2))
  have harg_eq : 2 * (U_card : ℝ) / qsDelta δ s = 8 * (U_card : ℝ) * (s : ℝ) ^ 2 / δ := by
    unfold qsDelta; field_simp [hδ0.ne', hs_pos.ne']; ring
  have harg_ge32 : 32 < 2 * (U_card : ℝ) / qsDelta δ s := by
    rw [harg_eq, lt_div_iff₀ hδ0]
    have hs2 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
    have h1 : (16 : ℝ) ≤ 8 * (U_card : ℝ) * (s : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hlog_pos : 0 < Real.log (2 * (U_card : ℝ) / qsDelta δ s) :=
    Real.log_pos (by linarith)
  have heps_inv_ge2 : 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]; linarith
  have heps_inv_sq_ge4 : 4 ≤ ε⁻¹ ^ 2 := by nlinarith
  have hq_pos_real : 0 < 32 * ε⁻¹ ^ 2 * Real.log (2 * (U_card : ℝ) / qsDelta δ s) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) hlog_pos
  have h1 : 1 ≤ qsQ U_card ε δ s := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle := Nat.le_ceil (32 * ε⁻¹ ^ 2 * Real.log (2 * (U_card : ℝ) / qsDelta δ s))
    change _ ≤ (qsQ U_card ε δ s : ℝ) at hle
    rw [h0, Nat.cast_zero] at hle
    linarith)
  have h2 : 2 * Real.exp (-2 * (qsQ U_card ε δ s : ℝ) * (ε / 8) ^ 2) ≤ qsDelta δ s / (U_card : ℝ) := by
    have hceil : 32 * ε⁻¹ ^ 2 * Real.log (2 * (U_card : ℝ) / qsDelta δ s) ≤ (qsQ U_card ε δ s : ℝ) :=
      Nat.le_ceil _
    have hexp_le : -2 * (qsQ U_card ε δ s : ℝ) * (ε / 8) ^ 2 ≤
        -Real.log (2 * (U_card : ℝ) / qsDelta δ s) := by
      have hmul : 2 * (qsQ U_card ε δ s : ℝ) * (ε / 8) ^ 2 ≥
          Real.log (2 * (U_card : ℝ) / qsDelta δ s) := by
        have hcoef : 2 * (32 * ε⁻¹ ^ 2) * (ε / 8) ^ 2 = 1 := by
          field_simp [hε0.ne']; ring
        have hnonneg : 0 ≤ 2 * (ε / 8) ^ 2 := by
          exact mul_nonneg (by norm_num) (sq_nonneg _)
        have hm := mul_le_mul_of_nonneg_left hceil hnonneg
        calc Real.log (2 * (U_card : ℝ) / qsDelta δ s)
            = (2 * (32 * ε⁻¹ ^ 2) * (ε / 8) ^ 2) * Real.log (2 * (U_card : ℝ) / qsDelta δ s) := by
              rw [hcoef, one_mul]
          _ = (2 * (ε / 8) ^ 2) * (32 * ε⁻¹ ^ 2 * Real.log (2 * (U_card : ℝ) / qsDelta δ s)) := by ring
          _ ≤ (2 * (ε / 8) ^ 2) * (qsQ U_card ε δ s : ℝ) := hm
          _ = 2 * (qsQ U_card ε δ s : ℝ) * (ε / 8) ^ 2 := by ring
      linarith
    calc 2 * Real.exp (-2 * (qsQ U_card ε δ s : ℝ) * (ε / 8) ^ 2)
        ≤ 2 * Real.exp (-Real.log (2 * (U_card : ℝ) / qsDelta δ s)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
      _ = 2 * (2 * (U_card : ℝ) / qsDelta δ s)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by linarith)]
      _ = qsDelta δ s / (U_card : ℝ) := by
          field_simp [hU_pos.ne', hd_pos.ne']
  have h3 : (qsQ U_card ε δ s : ℝ) <
      33 * ε⁻¹ ^ 2 * ((6 + 2 * s : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ) := by
    set B := 128 * (k' : ℝ) * (s : ℝ) ^ 2 / δ
    have harg_le_B : 2 * (U_card : ℝ) / qsDelta δ s ≤ B := by
      rw [harg_eq]
      dsimp only [B]
      refine div_le_div_of_nonneg_right ?_ hδ0.le
      have h8 : 8 * (U_card : ℝ) ≤ 128 * (k' : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
    have hB_gt256 : 256 < B := by
      dsimp only [B]
      rw [lt_div_iff₀ hδ0]
      have hs2 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by
        calc (1 : ℝ) = 1 ^ 2 := by norm_num
          _ ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hs_ge1 2
      have h128 : (128 : ℝ) ≤ 128 * (k' : ℝ) * (s : ℝ) ^ 2 := by
        calc (128 : ℝ) = 128 * 1 * 1 := by norm_num
          _ ≤ 128 * (k' : ℝ) * (s : ℝ) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk_ge1 (by norm_num)) hs2 (by norm_num)
              (mul_nonneg (by norm_num) hk_pos.le)
      have h256d : 256 * δ < 128 := by linarith
      linarith
    have hB_gt_exp5 : Real.exp 5 < B := lt_trans exp_five_lt_256 hB_gt256
    have hlogB_gt5 : 5 < Real.log B := by
      rw [← Real.log_exp 5]
      exact Real.log_lt_log (Real.exp_pos 5) hB_gt_exp5
    set Y := ε⁻¹ ^ 2 * Real.log B
    have hY_gt1 : 1 < Y := by
      dsimp only [Y]
      calc (1 : ℝ) < 4 * 5 := by norm_num
        _ ≤ ε⁻¹ ^ 2 * Real.log B :=
          mul_le_mul heps_inv_sq_ge4 hlogB_gt5.le (by norm_num) (sq_nonneg _)
    have hq_le_ceil : (qsQ U_card ε δ s : ℝ) ≤ (Nat.ceil (32 * Y) : ℝ) := by
      exact_mod_cast Nat.ceil_mono (by
        have hlog_le : Real.log (2 * (U_card : ℝ) / qsDelta δ s) ≤ Real.log B :=
          Real.log_le_log (by linarith) harg_le_B
        dsimp only [Y]
        have hm := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (sq_nonneg ε⁻¹))
        linarith)
    have hceil_lt : (Nat.ceil (32 * Y) : ℝ) < 33 * Y := by
      have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 32 * Y)
      linarith
    have hlog_kd_gt : Real.log 2 < Real.log ((k' : ℝ) / δ) := by
      refine Real.log_lt_log (by norm_num) ?_
      rw [lt_div_iff₀ hδ0]; linarith
    have hs_pow : (s : ℝ) ≤ (2 : ℝ) ^ (s - 1) := by
      exact_mod_cast nat_le_two_pow_sub_one s hs1
    have hlog_s : Real.log (s : ℝ) ≤ ((s - 1 : ℕ) : ℝ) * Real.log 2 := by
      calc Real.log (s : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (s - 1)) := Real.log_le_log hs_pos hs_pow
        _ = ((s - 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (s - 1)
    have hB_split : B = ((k' : ℝ) / δ) * ((2 : ℝ) ^ 7 * (s : ℝ) ^ 2) := by
      dsimp only [B]; ring
    have hlogB_le : Real.log B < ((6 + 2 * s : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ) := by
      have hkd_pos : 0 < (k' : ℝ) / δ := div_pos hk_pos hδ0
      have hs2_pos : 0 < (s : ℝ) ^ 2 := pow_pos hs_pos 2
      have hlogB_eq : Real.log B = Real.log ((k' : ℝ) / δ) + 7 * Real.log 2 + 2 * Real.log (s : ℝ) := by
        rw [hB_split, Real.log_mul hkd_pos.ne' (mul_pos (by norm_num) hs2_pos).ne',
          Real.log_mul (by norm_num) hs2_pos.ne', Real.log_pow, Real.log_pow]
        push_cast; ring
      have hsub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub hs1, Nat.cast_one]
      have hstep : Real.log B ≤ Real.log ((k' : ℝ) / δ) + (5 + 2 * (s : ℝ)) * Real.log 2 := by
        rw [hlogB_eq]
        have h1 : 2 * Real.log (s : ℝ) ≤ 2 * ((s : ℝ) - 1) * Real.log 2 := by
          rw [← hsub]; linarith
        linarith
      have hpos5 : 0 < 5 + 2 * (s : ℝ) := by linarith
      have hstrict : (5 + 2 * (s : ℝ)) * Real.log 2 < (5 + 2 * (s : ℝ)) * Real.log ((k' : ℝ) / δ) :=
        mul_lt_mul_of_pos_left hlog_kd_gt hpos5
      have hcast : ((6 + 2 * s : ℕ) : ℝ) = 1 + (5 + 2 * (s : ℝ)) := by push_cast; ring
      rw [hcast]
      linarith
    have heps_sq_pos : 0 < 33 * ε⁻¹ ^ 2 := by linarith
    have hY_lt : 33 * Y < 33 * ε⁻¹ ^ 2 * ((6 + 2 * s : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ) := by
      dsimp only [Y]
      have h := mul_lt_mul_of_pos_left hlogB_le heps_sq_pos
      linarith
    linarith
  exact ⟨h1, h2, h3⟩

-- Elementary average pivot size bound: 4 * sum_{r=0}^{m-1} max(r, m-1-r) <= 3 * m^2
lemma four_mul_sum_max_sub_le : ∀ m : ℕ,
    4 * (∑ r ∈ Finset.range m, max r (m - 1 - r)) ≤ 3 * m ^ 2
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
      have ih := four_mul_sum_max_sub_le m
      have hsplit : (∑ r ∈ Finset.range (m + 2), max r (m + 2 - 1 - r)) =
          (∑ r ∈ Finset.range m, max r (m - 1 - r)) + 3 * m + 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hlast : max (m + 1) (m + 2 - 1 - (m + 1)) = m + 1 := by omega
        have hzero : max 0 (m + 2 - 1 - 0) = m + 1 := by omega
        have hmid : (∑ k ∈ Finset.range m, max (k + 1) (m + 2 - 1 - (k + 1))) =
            ∑ k ∈ Finset.range m, (max k (m - 1 - k) + 1) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k < m := Finset.mem_range.mp hk
          omega
        rw [hlast, hzero, hmid, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        omega
      rw [hsplit]
      have hsq : 3 * (m + 2) ^ 2 = 3 * m ^ 2 + 12 * m + 12 := by ring
      omega

lemma sum_subRank_max_le {n : ℕ} (P : AdmissibleMatrix n) (U : Finset (Fin n)) :
    (∑ p ∈ U, ((max (P.subRank U p) (U.card - 1 - P.subRank U p) : ℕ) : ℝ)) ≤
      (3 / 4 : ℝ) * (U.card : ℝ) ^ 2 := by
  have hnat : 4 * (∑ p ∈ U, max (P.subRank U p) (U.card - 1 - P.subRank U p)) ≤ 3 * U.card ^ 2 := by
    have hbij : (∑ p ∈ U, max (P.subRank U p) (U.card - 1 - P.subRank U p)) =
        ∑ r ∈ Finset.range U.card, max r (U.card - 1 - r) := by
      rw [← P.subRank_image_eq_range U, Finset.sum_image]
      intro a ha b hb hab
      exact P.subRank_injOn U ha hb hab
    rw [hbij]
    exact four_mul_sum_max_sub_le U.card
  have hR : (4 : ℝ) * (∑ p ∈ U, ((max (P.subRank U p) (U.card - 1 - P.subRank U p) : ℕ) : ℝ)) ≤
      3 * (U.card : ℝ) ^ 2 := by
    have hcast : ((4 * (∑ p ∈ U, max (P.subRank U p) (U.card - 1 - P.subRank U p)) : ℕ) : ℝ) ≤
        ((3 * U.card ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_sum] using hcast
  linarith

-- Helper: weighted expectation and filter mass under GoodSub.map
lemma GoodSub.map_tsum_weight {n : ℕ} {α β : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (g : α → β) (G : GoodSub A P) (w : β → ℝ≥0∞) :
    (∑' z : ℕ × β, (G.map g).val z * w z.2) = ∑' z : ℕ × α, G.val z * w (g z.2) := by
  change (∑' z, (G.bind (fun a => GoodSub.pure (g a) P)).val z * w z.2) = _
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
  calc (∑' t : ℕ, ∑' b : β,
          (∑ t₁ ∈ Finset.range (t + 1), ∑' a : α,
            G.val (t₁, a) * (GoodSub.pure (g a) P).val (t - t₁, b)) * w b)
      = ∑' t : ℕ, ∑ t₁ ∈ Finset.range (t + 1), ∑' b : β, ∑' a : α,
          G.val (t₁, a) * (GoodSub.pure (g a) P).val (t - t₁, b) * w b := by
        refine tsum_congr fun t => ?_
        have h1 : ∀ b : β,
            (∑ t₁ ∈ Finset.range (t + 1), ∑' a : α,
              G.val (t₁, a) * (GoodSub.pure (g a) P).val (t - t₁, b)) * w b =
            ∑ t₁ ∈ Finset.range (t + 1), ∑' a : α,
              G.val (t₁, a) * (GoodSub.pure (g a) P).val (t - t₁, b) * w b := by
          intro b
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t₁ _ => ENNReal.tsum_mul_right.symm
        simp_rw [h1]
        exact ennreal_tsum_finsetSum _ _
    _ = ∑' t₁ : ℕ, ∑' t₂ : ℕ, ∑' b : β, ∑' a : α,
          G.val (t₁, a) * (GoodSub.pure (g a) P).val (t₂, b) * w b :=
        ennreal_tsum_antidiag (fun t₁ t₂ => ∑' b : β, ∑' a : α,
          G.val (t₁, a) * (GoodSub.pure (g a) P).val (t₂, b) * w b)
    _ = ∑' t₁ : ℕ, ∑' a : α, G.val (t₁, a) * w (g a) := by
        refine tsum_congr fun t₁ => ?_
        have hswap : (∑' t₂ : ℕ, ∑' b : β, ∑' a : α,
            G.val (t₁, a) * (GoodSub.pure (g a) P).val (t₂, b) * w b) =
            ∑' a : α, ∑' t₂ : ℕ, ∑' b : β,
              G.val (t₁, a) * (GoodSub.pure (g a) P).val (t₂, b) * w b := by
          conv_lhs => arg 1; ext t₂; rw [ENNReal.tsum_comm]
          rw [ENNReal.tsum_comm]
        rw [hswap]
        refine tsum_congr fun a => ?_
        rw [tsum_eq_single 0]
        · rw [tsum_eq_single (g a)]
          · simp [GoodSub.pure]
          · intro b hne; simp [GoodSub.pure, hne]
        · intro t₂ ht₂
          exact ENNReal.tsum_eq_zero.mpr fun b => by simp [GoodSub.pure, ht₂]

lemma GoodSub.map_filter_mass {n : ℕ} {α β : Type} {A : SeqAlg n α} {P : AdmissibleMatrix n}
    (g : α → β) (G : GoodSub A P) (Q : β → Prop) :
    ((G.map g).filter (fun z => Q z.2)).mass = (G.filter (fun z => Q (g z.2))).mass := by
  have h1 : ((G.map g).filter (fun z => Q z.2)).mass =
      ∑' z : ℕ × β, (G.map g).val z * (if Q z.2 then 1 else 0) := by
    unfold GoodSub.mass GoodSub.filter
    exact tsum_congr fun z => by by_cases h : Q z.2 <;> simp [h]
  have h2 : (G.filter (fun z => Q (g z.2))).mass =
      ∑' z : ℕ × α, G.val z * (if Q (g z.2) then 1 else 0) := by
    unfold GoodSub.mass GoodSub.filter
    exact tsum_congr fun z => by by_cases h : Q (g z.2) <;> simp [h]
  rw [h1, h2]
  exact GoodSub.map_tsum_weight g G (fun b => if Q b then 1 else 0)

lemma tsum_ofReal_inv_sq_succ_le :
    (∑' j : ℕ, ENNReal.ofReal ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹)) ≤ ENNReal.ofReal (7 / 4) := by
  have hconv : (∑' j : ℕ, ENNReal.ofReal ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹)) =
      ∑' j : ℕ, ((((j + 1 : ℕ) : ℝ≥0∞) ^ 2)⁻¹) := by
    refine tsum_congr fun j => ?_
    have hp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hconv]
  have h74 : (7 : ℝ≥0∞) / 4 = ENNReal.ofReal (7 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [← h74]
  exact tsum_inv_sq_succ_le

-- QuickSelect 1-step linear potential: (6 + 2s) + (3/4) * qsPhi (s + 1) = qsPhi s
def qsPhi (s : ℕ) : ℝ := 8 * (s : ℝ) + 48

lemma qsPhi_step (s : ℕ) :
    ((6 + 2 * s : ℕ) : ℝ) + (3 / 4 : ℝ) * qsPhi (s + 1) = qsPhi s := by
  unfold qsPhi; push_cast; ring

-- Partition and deterministic branching of one QuickSelect step
def qsNextSize {n : ℕ} :
    Sum (Finset (Fin n)) (Finset (Fin n) × Finset (Fin n) × ℕ) → ℕ
  | Sum.inl _ => 0
  | Sum.inr (_, U_next, _) => U_next.card

def qsBranch {n : ℕ} (U : Finset (Fin n)) (k_rem q_s : ℕ) (ε : ℝ)
    (p : Fin n) (f : Fin n → ℕ) :
    Sum (Finset (Fin n)) (Finset (Fin n) × Finset (Fin n) × ℕ) :=
  let ηB := ε / 8
  let E := U.erase p
  let H := E.filter (fun x => (q_s : ℝ) * (1 / 2 + ηB) < (f x : ℝ))
  let L := E.filter (fun x => (f x : ℝ) < (q_s : ℝ) * (1 / 2 - ηB))
  let M := insert p (E.filter (fun x =>
      (q_s : ℝ) * (1 / 2 - ηB) ≤ (f x : ℝ) ∧ (f x : ℝ) ≤ (q_s : ℝ) * (1 / 2 + ηB)))
  if k_rem ≤ H.card then
    if H.card = k_rem then Sum.inl H
    else Sum.inr (∅, H, k_rem)
  else if k_rem ≤ (H ∪ M).card then
    let Mstar := ((M.sort (· ≤ ·)).take (k_rem - H.card)).toFinset
    Sum.inl (H ∪ Mstar)
  else
    Sum.inr (H ∪ M, L, k_rem - (H ∪ M).card)

-- Structural and correctness properties of qsBranch on the concentration event
lemma qsBranch_good_props {n : ℕ} (P : AdmissibleMatrix n)
    (U : Finset (Fin n)) (k_rem q_s : ℕ) (ε : ℝ)
    (hk1 : 1 ≤ k_rem) (hklt : k_rem < U.card) (hq1 : 1 ≤ q_s) (hε0 : 0 < ε)
    {p : Fin n} (hp : p ∈ U) {f : Fin n → ℕ}
    (hgood : ∀ x ∈ U.erase p,
      |(f x : ℝ) - (q_s : ℝ) * P.p x p| < (q_s : ℝ) * (ε / 8)) :
    let res := qsBranch U k_rem q_s ε p f
    qsNextSize res ≤ max (P.subRank U p) (U.card - 1 - P.subRank U p) ∧
    match res with
    | Sum.inl T_done => P.IsPACTopK U k_rem (ε / 2) T_done
    | Sum.inr (A_add, U_next, k_next) =>
        A_add ⊆ U ∧ U_next ⊆ U ∧ Disjoint A_add U_next ∧
        U_next.card < U.card ∧ 1 ≤ k_next ∧ k_next < U_next.card ∧
        A_add.card + k_next = k_rem ∧
        (∀ T_rec : Finset (Fin n),
          P.IsPACTopK U_next k_next (ε / 2) T_rec →
          P.IsPACTopK U k_rem (ε / 2) (A_add ∪ T_rec)) := by
  set ηB := ε / 8
  set E := U.erase p
  set H := E.filter (fun x => (q_s : ℝ) * (1 / 2 + ηB) < (f x : ℝ))
  set L := E.filter (fun x => (f x : ℝ) < (q_s : ℝ) * (1 / 2 - ηB))
  set M := insert p (E.filter (fun x =>
      (q_s : ℝ) * (1 / 2 - ηB) ≤ (f x : ℝ) ∧ (f x : ℝ) ≤ (q_s : ℝ) * (1 / 2 + ηB)))
  have hq_pos : (0 : ℝ) < (q_s : ℝ) := by exact_mod_cast (show 0 < q_s by omega)
  have hH_sub : H ⊆ U := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hL_sub : L ⊆ U := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hM_sub : M ⊆ U := Finset.insert_subset hp ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
  have hp_not_H : p ∉ H := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hp_not_L : p ∉ L := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hdisj_HM : Disjoint H M := by
    rw [Finset.disjoint_left]
    intro x hxH hxM
    rcases Finset.mem_insert.mp hxM with rfl | hxM'
    · exact hp_not_H hxH
    · linarith [(Finset.mem_filter.mp hxH).2, (Finset.mem_filter.mp hxM').2.2]
  have hdisj_HL : Disjoint H L := by
    rw [Finset.disjoint_left]
    intro x hxH hxL
    have hη : 0 < ηB := by dsimp only [ηB]; linarith
    linarith [(Finset.mem_filter.mp hxH).2, (Finset.mem_filter.mp hxL).2, mul_pos hq_pos hη]
  have hdisj_ML : Disjoint M L := by
    rw [Finset.disjoint_left]
    intro x hxM hxL
    rcases Finset.mem_insert.mp hxM with rfl | hxM'
    · exact hp_not_L hxL
    · linarith [(Finset.mem_filter.mp hxM').2.1, (Finset.mem_filter.mp hxL).2]
  have hdisj_HM_L : Disjoint (H ∪ M) L := Finset.disjoint_union_left.mpr ⟨hdisj_HL, hdisj_ML⟩
  have hpart : (H ∪ M) ∪ L = U := by
    ext x
    simp only [Finset.mem_union]
    constructor
    · rintro ((hx | hx) | hx)
      · exact hH_sub hx
      · exact hM_sub hx
      · exact hL_sub hx
    · intro hxU
      by_cases hxp : x = p
      · subst hxp; exact Or.inl (Or.inr (Finset.mem_insert_self _ _))
      · have hxE : x ∈ E := Finset.mem_erase.mpr ⟨hxp, hxU⟩
        by_cases h1 : (q_s : ℝ) * (1 / 2 + ηB) < (f x : ℝ)
        · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hxE, h1⟩))
        · by_cases h2 : (f x : ℝ) < (q_s : ℝ) * (1 / 2 - ηB)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hxE, h2⟩)
          · push_neg at h1 h2
            exact Or.inl (Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxE, h2, h1⟩)))
  have hcard_part : (H ∪ M).card + L.card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisj_HM_L, hpart]
  -- Order consequences of concentration hgood
  have hH_gt : ∀ x ∈ H, P.gt x p := by
    intro x hx
    have hxE := (Finset.mem_filter.mp hx).1
    have hfx := (Finset.mem_filter.mp hx).2
    have hconc := abs_lt.mp (hgood x hxE)
    have hpx : 1 / 2 < P.p x p := by
      have hmul : (q_s : ℝ) * (1 / 2) < (q_s : ℝ) * P.p x p := by linarith
      exact lt_of_mul_lt_mul_left hmul hq_pos.le
    exact (P.gt_iff_half_lt (Finset.mem_erase.mp hxE).1).mpr hpx
  have hL_lt : ∀ x ∈ L, P.gt p x := by
    intro x hx
    have hxE := (Finset.mem_filter.mp hx).1
    have hfx := (Finset.mem_filter.mp hx).2
    have hconc := abs_lt.mp (hgood x hxE)
    have hpx : P.p x p < 1 / 2 := by
      have hmul : (q_s : ℝ) * P.p x p < (q_s : ℝ) * (1 / 2) := by linarith
      exact lt_of_mul_lt_mul_left hmul hq_pos.le
    have hne : p ≠ x := Ne.symm (Finset.mem_erase.mp hxE).1
    exact (P.gt_iff_half_lt hne).mpr (by linarith [P.skew p x hne])
  have hM_delta : ∀ x ∈ M, P.delta x p < ε / 4 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [P.delta_self]; linarith
    · have hxE := (Finset.mem_filter.mp hx').1
      have hfx := (Finset.mem_filter.mp hx').2
      have hconc := abs_lt.mp (hgood x hxE)
      have habs : |P.p x p - 1 / 2| < 2 * ηB := by
        rw [abs_lt]
        have h1 : (q_s : ℝ) * (1 / 2 - 2 * ηB) < (q_s : ℝ) * P.p x p := by linarith
        have h2 : (q_s : ℝ) * P.p x p < (q_s : ℝ) * (1 / 2 + 2 * ηB) := by linarith
        constructor
        · linarith [lt_of_mul_lt_mul_left h1 hq_pos.le]
        · linarith [lt_of_mul_lt_mul_left h2 hq_pos.le]
      rw [← P.delta_of_ne (Finset.mem_erase.mp hxE).1] at habs
      dsimp only [ηB] at habs; linarith
  -- Cardinality bounds on H and L from subRank
  have hH_le_rank : H.card ≤ P.subRank U p := by
    unfold AdmissibleMatrix.subRank
    exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨hH_sub hx, hH_gt x hx⟩
  have hL_le_rank : L.card ≤ U.card - 1 - P.subRank U p := by
    set Wp := U.filter (fun x => P.gt x p)
    set Wm := U.filter (fun x => P.gt p x)
    have hWp_card : Wp.card = P.subRank U p := rfl
    have hdisj_p : Disjoint Wp Wm := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact P.gt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    have hdisj_ins : p ∉ Wp ∪ Wm := by
      intro hp'
      rcases Finset.mem_union.mp hp' with h1 | h2
      · exact P.gt_ne (Finset.mem_filter.mp h1).2 rfl
      · exact P.gt_ne (Finset.mem_filter.mp h2).2 rfl
    have hunion : insert p (Wp ∪ Wm) = U := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Wp, Wm]
      constructor
      · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
      · intro hxU
        by_cases hxp : x = p
        · exact Or.inl hxp
        · rcases P.trichotomy x p hxp with hgt | hgt
          · exact Or.inr (Or.inl ⟨hxU, hgt⟩)
          · exact Or.inr (Or.inr ⟨hxU, hgt⟩)
    have hWm_card : Wm.card = U.card - 1 - P.subRank U p := by
      have htot : 1 + (Wp.card + Wm.card) = U.card := by
        rw [← Finset.card_union_of_disjoint hdisj_p, ← Nat.add_comm (Wp ∪ Wm).card 1,
          ← Finset.card_insert_of_notMem hdisj_ins, hunion]
      omega
    rw [← hWm_card]
    exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨hL_sub hx, hL_lt x hx⟩
  -- Universal pairwise error bound between (H ∪ M) and (M ∪ L)
  have hpair_err : ∀ a b : Fin n, a ∈ H ∪ M → b ∈ M ∪ L → P.gt b a → P.delta b a ≤ ε / 2 := by
    intro a b ha hb hba
    rcases Finset.mem_union.mp ha with haH | haM
    · have hap : P.gt a p := hH_gt a haH
      have hbp : P.gt b p := P.gt_of_gt_ge hba (P.ge_of_gt hap)
      have hbM : b ∈ M := by
        rcases Finset.mem_union.mp hb with hbM | hbL
        · exact hbM
        · exact absurd (hL_lt b hbL) (fun hpb => P.gt_asymm hbp hpb)
      have hmono := P.delta_mono_chain (P.ge_refl b) (P.ge_of_gt hba) (P.ge_of_gt hap)
      linarith [hM_delta b hbM]
    · rcases Finset.mem_union.mp hb with hbM | hbL
      · have htri := P.delta_triangle b p a
        rw [P.delta_symm p a] at htri
        linarith [hM_delta b hbM, hM_delta a haM]
      · have hpb : P.gt p b := hL_lt b hbL
        have hpa : P.gt p a := P.gt_of_gt_ge hpb (P.ge_of_gt hba)
        have hmono := P.delta_mono_chain (P.ge_of_gt hpb) (P.ge_of_gt hba) (P.ge_refl a)
        rw [P.delta_symm p a] at hmono
        linarith [hM_delta a haM]
  -- Case split on the 3 branches of qsBranch
  have hqs_eq : qsBranch U k_rem q_s ε p f =
      if k_rem ≤ H.card then
        if H.card = k_rem then Sum.inl H else Sum.inr (∅, H, k_rem)
      else if k_rem ≤ (H ∪ M).card then
        Sum.inl (H ∪ ((M.sort (· ≤ ·)).take (k_rem - H.card)).toFinset)
      else Sum.inr (H ∪ M, L, k_rem - (H ∪ M).card) := rfl
  dsimp only
  rw [hqs_eq]
  by_cases h1 : k_rem ≤ H.card
  · rw [if_pos h1]
    by_cases h2 : H.card = k_rem
    · rw [if_pos h2]
      refine ⟨by simp [qsNextSize], hH_sub, h2, fun a ha b hb hba => ?_⟩
      have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
      have hb_notH : b ∉ H := (Finset.mem_sdiff.mp hb).2
      have hbML : b ∈ M ∪ L := by
        rw [← hpart] at hbU
        rcases Finset.mem_union.mp hbU with hHM | hL
        · rcases Finset.mem_union.mp hHM with hH | hM
          · exact absurd hH hb_notH
          · exact Finset.mem_union_left _ hM
        · exact Finset.mem_union_right _ hL
      exact hpair_err a b (Finset.mem_union_left _ ha) hbML hba
    · rw [if_neg h2]
      have hH_lt_U : H.card < U.card := by
        have hH_sub_E : H ⊆ E := Finset.filter_subset _ _
        have hE_card : E.card = U.card - 1 := Finset.card_erase_of_mem hp
        have := Finset.card_le_card hH_sub_E
        omega
      refine ⟨le_trans hH_le_rank (le_max_left _ _),
        Finset.empty_subset U, hH_sub, Finset.disjoint_empty_left H, hH_lt_U,
        hk1, by omega, by simp, fun T_rec hT => ?_⟩
      rw [Finset.empty_union]
      refine ⟨hT.1.trans hH_sub, hT.2.1, fun a ha b hb hba => ?_⟩
      have haH : a ∈ H := hT.1 ha
      have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
      have hb_notT : b ∉ T_rec := (Finset.mem_sdiff.mp hb).2
      by_cases hbH : b ∈ H
      · exact hT.2.2 a ha b (Finset.mem_sdiff.mpr ⟨hbH, hb_notT⟩) hba
      · have hbML : b ∈ M ∪ L := by
          rw [← hpart] at hbU
          rcases Finset.mem_union.mp hbU with hHM | hL
          · rcases Finset.mem_union.mp hHM with hH | hM
            · exact absurd hH hbH
            · exact Finset.mem_union_left _ hM
          · exact Finset.mem_union_right _ hL
        exact hpair_err a b (Finset.mem_union_left _ haH) hbML hba
  · rw [if_neg h1]
    by_cases h3 : k_rem ≤ (H ∪ M).card
    · rw [if_pos h3]
      set Mstar := ((M.sort (· ≤ ·)).take (k_rem - H.card)).toFinset
      have hMstar_sub_M : Mstar ⊆ M := by
        intro x hx
        have hx' := List.mem_of_mem_take (List.mem_toFinset.mp hx)
        exact (Finset.mem_sort _).mp hx'
      have hMstar_card : Mstar.card = k_rem - H.card := by
        have hnd : ((M.sort (· ≤ ·)).take (k_rem - H.card)).Nodup :=
          (M.sort_nodup (· ≤ ·)).take
        rw [List.toFinset_card_of_nodup hnd, List.length_take, M.length_sort (· ≤ ·)]
        have hHM_card : (H ∪ M).card = H.card + M.card := Finset.card_union_of_disjoint hdisj_HM
        omega
      have hdisj_HMstar : Disjoint H Mstar := hdisj_HM.mono_right hMstar_sub_M
      refine ⟨by simp [qsNextSize],
        Finset.union_subset hH_sub (hMstar_sub_M.trans hM_sub),
        by rw [Finset.card_union_of_disjoint hdisj_HMstar, hMstar_card]; omega,
        fun a ha b hb hba => ?_⟩
      have haHM : a ∈ H ∪ M := (Finset.union_subset_union_right hMstar_sub_M) ha
      have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
      have hb_notH : b ∉ H := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ h)
      have hbML : b ∈ M ∪ L := by
        rw [← hpart] at hbU
        rcases Finset.mem_union.mp hbU with hHM | hL
        · rcases Finset.mem_union.mp hHM with hH | hM
          · exact absurd hH hb_notH
          · exact Finset.mem_union_left _ hM
        · exact Finset.mem_union_right _ hL
      exact hpair_err a b haHM hbML hba
    · rw [if_neg h3]
      have hL_lt_U : L.card < U.card := by
        have hL_sub_E : L ⊆ E := Finset.filter_subset _ _
        have hE_card : E.card = U.card - 1 := Finset.card_erase_of_mem hp
        have := Finset.card_le_card hL_sub_E
        omega
      refine ⟨le_trans hL_le_rank (le_max_right _ _),
        Finset.union_subset hH_sub hM_sub, hL_sub, hdisj_HM_L, hL_lt_U,
        by omega, by omega, by omega, fun T_rec hT => ?_⟩
      have hdisj_T : Disjoint (H ∪ M) T_rec := hdisj_HM_L.mono_right hT.1
      refine ⟨Finset.union_subset (Finset.union_subset hH_sub hM_sub) (hT.1.trans hL_sub),
        by rw [Finset.card_union_of_disjoint hdisj_T, hT.2.1]; omega,
        fun a ha b hb hba => ?_⟩
      have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
      have hb_not_union : b ∉ (H ∪ M) ∪ T_rec := (Finset.mem_sdiff.mp hb).2
      have hbL : b ∈ L := by
        rw [← hpart] at hbU
        rcases Finset.mem_union.mp hbU with hHM | hL
        · exact absurd (Finset.mem_union_left _ hHM) hb_not_union
        · exact hL
      rcases Finset.mem_union.mp ha with haHM | haT
      · exact hpair_err a b haHM (Finset.mem_union_right _ hbL) hba
      · exact hT.2.2 a haT b (Finset.mem_sdiff.mpr ⟨hbL, fun h => hb_not_union (Finset.mem_union_right _ h)⟩) hba

-- Productive raw pivot + queryList for one QuickSelect step
def qsStepList {n : ℕ} (U : Finset (Fin n)) (p : Fin n) : List (Fin n) :=
  if p ∈ U then (U.erase p).sort (· ≤ ·) else U.sort (· ≤ ·)

lemma qsStepList_ne_nil {n : ℕ} (U : Finset (Fin n)) (hU2 : 2 ≤ U.card) (p : Fin n) :
    qsStepList U p ≠ [] := by
  dsimp only [qsStepList]
  split_ifs with hp
  · intro hnil
    have hlen : ((U.erase p).sort (· ≤ ·)).length = 0 := by rw [hnil]; rfl
    rw [Finset.length_sort, Finset.card_erase_of_mem hp] at hlen; omega
  · intro hnil
    have hlen : (U.sort (· ≤ ·)).length = 0 := by rw [hnil]; rfl
    rw [Finset.length_sort] at hlen; omega

def qsStepPair {n : ℕ} (U : Finset (Fin n)) (hU2 : 2 ≤ U.card) (p x : Fin n) : QueryPair n :=
  let hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  let p0 : Fin n := U.min' hUne
  let p1 : Fin n := (U.erase p0).min' (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (U.min'_mem hUne)]; omega))
  have hp01 : p1 ≠ p0 := (Finset.mem_erase.mp (Finset.min'_mem _ _)).1
  if hxp : x = p then ⟨(p1, p0), hp01⟩ else ⟨(x, p), hxp⟩

def quickSelectStepRawProd {n : ℕ} (U : Finset (Fin n)) (hU2 : 2 ≤ U.card)
    (q_s : ℕ) (hq : 1 ≤ q_s) : ProdAlg n (Fin n × (Fin n → ℕ)) :=
  sampleAndQueryListProd (uniformFinset U (Finset.card_pos.mp (by omega)))
    (qsStepList U) (qsStepList_ne_nil U hU2) (qsStepPair U hU2) q_s hq

def quickSelectStepProd {n : ℕ} (U : Finset (Fin n)) (k_rem : ℕ) (hU2 : 2 ≤ U.card)
    (q_s : ℕ) (hq : 1 ≤ q_s) (ε : ℝ) :
    ProdAlg n (Sum (Finset (Fin n)) (Finset (Fin n) × Finset (Fin n) × ℕ)) :=
  (quickSelectStepRawProd U hU2 q_s hq).map (fun pf => qsBranch U k_rem q_s ε pf.1 pf.2)

-- GoodSub for the raw pivot + queryList of one QuickSelect step
lemma quickSelectStepRaw_goodSub {n : ℕ} (P : AdmissibleMatrix n)
    (U : Finset (Fin n)) (k' s : ℕ) {ε δ : ℝ}
    (hk1 : 1 ≤ k') (hU2 : 2 ≤ U.card) (hU16 : U.card ≤ 16 * k') (hs1 : 1 ≤ s)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hq1 : 1 ≤ qsQ U.card ε δ s) :
    let q_s := qsQ U.card ε δ s
    let GoodPF : Fin n × (Fin n → ℕ) → Prop := fun pf =>
      pf.1 ∈ U ∧ ∀ x ∈ U.erase pf.1,
        |(pf.2 x : ℝ) - (q_s : ℝ) * P.p x pf.1| < (q_s : ℝ) * (ε / 8)
    ∃ Graw : GoodSub (quickSelectStepRawProd U hU2 q_s hq1).toSeqAlg P,
      (∀ t pf, Graw.val (t, pf) =
        if t = (U.card - 1) * q_s ∧ GoodPF pf then
          uniformFinset U (Finset.card_pos.mp (by omega)) pf.1 *
            queryListPMF P (qsStepPair U hU2 pf.1) q_s (qsStepList U pf.1) pf.2
        else 0) ∧
      1 ≤ Graw.mass + ENNReal.ofReal (qsDelta δ s) ∧
      Graw.cost ≤ ENNReal.ofReal (((U.card - 1 : ℕ) : ℝ) * (q_s : ℝ)) := by
  intro q_s GoodPF
  let hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  let d := uniformFinset U hUne
  let L := qsStepList U
  let qPair := qsStepPair U hU2
  let Graw : GoodSub (quickSelectStepRawProd U hU2 q_s hq1).toSeqAlg P := {
    val := fun z =>
      if z.1 = (U.card - 1) * q_s ∧ GoodPF z.2 then
        d z.2.1 * queryListPMF P (qPair z.2.1) q_s (L z.2.1) z.2.2
      else 0
    dom := fun t pf => by
      dsimp only [quickSelectStepRawProd]
      rw [haltProb_sampleAndQueryListProd]
      by_cases hcond : t = (U.card - 1) * q_s ∧ GoodPF pf
      · have hpU : pf.1 ∈ U := hcond.2.1
        have hlen : (L pf.1).length = U.card - 1 := by
          dsimp only [L, qsStepList]; rw [if_pos hpU, Finset.length_sort, Finset.card_erase_of_mem hpU]
        rw [if_pos hcond, hlen, if_pos hcond.1]
      · rw [if_neg hcond]; exact zero_le _
  }
  have hnd_p : ∀ p ∈ U, (L p).Nodup := fun p hp => by
    dsimp only [L, qsStepList]; rw [if_pos hp]; exact Finset.sort_nodup _ _
  have hmem_p : ∀ p ∈ U, ∀ x ∈ U.erase p, x ∈ L p := fun p hp x hx => by
    dsimp only [L, qsStepList]; rw [if_pos hp]; exact (Finset.mem_sort _).mpr hx
  have hqPair_eq : ∀ p x, x ≠ p → (qPair p x).1 = (x, p) := fun p x hne => by
    dsimp only [qPair, qsStepPair]; rw [dif_neg hne]
  have hbad_p : ∀ p ∈ U,
      (∑' f : Fin n → ℕ, @ite ℝ≥0∞ (¬ GoodPF (p, f)) (Classical.propDecidable _)
        (queryListPMF P (qPair p) q_s (L p) f) 0) ≤ ENNReal.ofReal (qsDelta δ s) := by
    intro p hp
    have hq_hoeff := (qsQ_props hk1 hU2 hU16 hs1 hε0 hε1 hδ0 hδ1).2.1
    let Bad : Fin n → ℕ → Prop := fun x c =>
      (q_s : ℝ) * (ε / 8) ≤ |(c : ℝ) - (q_s : ℝ) * P.p x p|
    have hcover : (∑' f : Fin n → ℕ, @ite ℝ≥0∞ (¬ GoodPF (p, f)) (Classical.propDecidable _)
        (queryListPMF P (qPair p) q_s (L p) f) 0) ≤
        ∑' f : Fin n → ℕ, @ite ℝ≥0∞ (∃ x ∈ U.erase p, Bad x (f x)) Finset.decidableExistsAndFinset
          (queryListPMF P (qPair p) q_s (L p) f) 0 := by
      refine ENNReal.tsum_le_tsum fun f => ?_
      by_cases hng : ¬ GoodPF (p, f)
      · have hex : ∃ x ∈ U.erase p, Bad x (f x) := by
          dsimp only [GoodPF] at hng
          push_neg at hng
          exact hng hp
        rw [if_pos hng, if_pos hex]
      · rw [if_neg hng]; exact zero_le _
    refine hcover.trans ?_
    calc _ ≤ ∑ x ∈ U.erase p, ∑' c : ℕ,
              @ite ℝ≥0∞ (Bad x c) (Classical.propDecidable _)
                (binomPMF (P.p (qPair p x).1.1 (qPair p x).1.2) (P.prob_mem _ _ (qPair p x).2) q_s c) 0 :=
            queryListPMF_union_bound P (qPair p) q_s (L p) (hnd_p p hp) (U.erase p) (hmem_p p hp) Bad
      _ ≤ ∑ _x ∈ U.erase p, ENNReal.ofReal (qsDelta δ s / (U.card : ℝ)) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
            have hqp1 : (qPair p x).1.1 = x := congrArg Prod.fst (hqPair_eq p x hxp)
            have hqp2 : (qPair p x).1.2 = p := congrArg Prod.snd (hqPair_eq p x hxp)
            have hp_eq : P.p x p = P.p (qPair p x).1.1 (qPair p x).1.2 := by rw [hqp1, hqp2]
            have hmatch : (∑' c : ℕ, @ite ℝ≥0∞ (Bad x c) (Classical.propDecidable _)
                (binomPMF (P.p (qPair p x).1.1 (qPair p x).1.2) (P.prob_mem _ _ (qPair p x).2) q_s c) 0) =
                ∑' c : ℕ, if (q_s : ℝ) * (ε / 8) ≤ |(c : ℝ) - (q_s : ℝ) * P.p (qPair p x).1.1 (qPair p x).1.2| then
                  binomPMF (P.p (qPair p x).1.1 (qPair p x).1.2) (P.prob_mem _ _ (qPair p x).2) q_s c else 0 := by
              refine tsum_congr fun c => ?_
              dsimp only [Bad]
              by_cases hc : (q_s : ℝ) * (ε / 8) ≤ |(c : ℝ) - (q_s : ℝ) * P.p (qPair p x).1.1 (qPair p x).1.2|
              · rw [if_pos (by rwa [hp_eq]), if_pos hc]
              · rw [if_neg (by rwa [hp_eq]), if_neg hc]
            rw [hmatch]
            exact (binom_twosided_hoeffding _ _ q_s (by linarith : (0 : ℝ) ≤ ε / 8)).trans
              (ENNReal.ofReal_le_ofReal hq_hoeff)
      _ = ((U.erase p).card : ℝ≥0∞) * ENNReal.ofReal (qsDelta δ s / (U.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U.card : ℝ≥0∞) * ENNReal.ofReal (qsDelta δ s / (U.card : ℝ)) :=
            mul_le_mul_right' (by exact_mod_cast (Finset.card_erase_le : (U.erase p).card ≤ U.card)) _
      _ = ENNReal.ofReal (qsDelta δ s) := by
            have hU_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (show 0 < U.card by omega)
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hU_pos.le]
            congr 1; field_simp [hU_pos.ne']
  have hGraw_mass : 1 ≤ Graw.mass + ENNReal.ofReal (qsDelta δ s) := by
    have hsum_raw : Graw.mass = ∑ p ∈ U, d p *
        ∑' f : Fin n → ℕ, @ite ℝ≥0∞ (GoodPF (p, f)) (Classical.propDecidable _)
          (queryListPMF P (qPair p) q_s (L p) f) 0 := by
      rw [GoodSub.mass_eq_tsum, tsum_eq_single ((U.card - 1) * q_s)]
      · rw [ENNReal.tsum_prod', tsum_eq_sum (s := U)]
        · refine Finset.sum_congr rfl fun p hp => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun f => ?_
          dsimp only [Graw]
          by_cases hG : GoodPF (p, f)
          · simp [hG]
          · simp [hG]
        · intro p hp
          refine ENNReal.tsum_eq_zero.mpr fun f => ?_
          dsimp only [Graw, GoodPF]; simp [hp]
      · intro t ht
        refine ENNReal.tsum_eq_zero.mpr fun pf => ?_
        dsimp only [Graw]; simp [ht]
    have hsum_d : ∑ p ∈ U, d p = 1 := by
      have := d.tsum_coe
      rw [tsum_eq_sum (s := U)] at this
      · exact this
      · intro p hp; simp [d, uniformFinset, hp]
    rw [hsum_raw, ← hsum_d, ← one_mul (ENNReal.ofReal (qsDelta δ s)), ← hsum_d,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [← mul_add]
    calc d p = d p * 1 := (mul_one _).symm
      _ ≤ d p * ((∑' f : Fin n → ℕ, @ite ℝ≥0∞ (GoodPF (p, f)) (Classical.propDecidable _)
              (queryListPMF P (qPair p) q_s (L p) f) 0) + ENNReal.ofReal (qsDelta δ s)) := by
          refine mul_le_mul_left' ?_ (d p)
          have htot : (∑' f : Fin n → ℕ, @ite ℝ≥0∞ (GoodPF (p, f)) (Classical.propDecidable _)
                (queryListPMF P (qPair p) q_s (L p) f) 0) +
              (∑' f : Fin n → ℕ, @ite ℝ≥0∞ (¬ GoodPF (p, f)) (Classical.propDecidable _)
                (queryListPMF P (qPair p) q_s (L p) f) 0) = 1 := by
            rw [← ENNReal.tsum_add]
            have heq : (∑' f : Fin n → ℕ,
                (@ite ℝ≥0∞ (GoodPF (p, f)) (Classical.propDecidable _) (queryListPMF P (qPair p) q_s (L p) f) 0 +
                 @ite ℝ≥0∞ (¬ GoodPF (p, f)) (Classical.propDecidable _) (queryListPMF P (qPair p) q_s (L p) f) 0)) =
                ∑' f : Fin n → ℕ, queryListPMF P (qPair p) q_s (L p) f :=
              tsum_congr fun f => by by_cases hG : GoodPF (p, f) <;> simp [hG]
            rw [heq]
            exact (queryListPMF P (qPair p) q_s (L p)).tsum_coe
          rw [← htot]
          exact add_le_add_left (hbad_p p hp) _
  have hGraw_cost : Graw.cost ≤ ENNReal.ofReal (((U.card - 1 : ℕ) : ℝ) * (q_s : ℝ)) := by
    rw [GoodSub.cost_eq_tsum, tsum_eq_single ((U.card - 1) * q_s)]
    · rw [ENNReal.tsum_mul_left]
      calc (((U.card - 1) * q_s : ℕ) : ℝ≥0∞) * ∑' pf, Graw.val ((U.card - 1) * q_s, pf)
          = (((U.card - 1) * q_s : ℕ) : ℝ≥0∞) * Graw.mass := by
            congr 1; rw [GoodSub.mass_eq_tsum, tsum_eq_single ((U.card - 1) * q_s)]
            intro t ht; exact ENNReal.tsum_eq_zero.mpr fun pf => by simp [Graw, ht]
        _ ≤ (((U.card - 1) * q_s : ℕ) : ℝ≥0∞) * 1 := mul_le_mul_left' Graw.mass_le_one _
        _ = ENNReal.ofReal (((U.card - 1 : ℕ) : ℝ) * (q_s : ℝ)) := by
            rw [mul_one, ← Nat.cast_mul, ENNReal.ofReal_natCast]
    · intro t ht
      refine ENNReal.tsum_eq_zero.mpr fun pf => by simp [Graw, ht]
  exact ⟨Graw, fun t pf => rfl, hGraw_mass, hGraw_cost⟩

-- GoodSub guarantee for one QuickSelect step
lemma quickSelectStepProd_goodSub {n : ℕ} (P : AdmissibleMatrix n)
    (U : Finset (Fin n)) (k_rem k' s : ℕ) {ε δ : ℝ}
    (hk1 : 1 ≤ k') (hk_rem1 : 1 ≤ k_rem) (hk_rem_lt : k_rem < U.card)
    (hU16 : U.card ≤ 16 * k') (hs1 : 1 ≤ s)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hq1 : 1 ≤ qsQ U.card ε δ s) :
    ∃ Gs : GoodSub (quickSelectStepProd U k_rem (by omega) (qsQ U.card ε δ s) hq1 ε).toSeqAlg P,
      1 ≤ Gs.mass + ENNReal.ofReal (qsDelta δ s) ∧
      Gs.cost ≤ ENNReal.ofReal (((U.card - 1 : ℕ) : ℝ) * (qsQ U.card ε δ s : ℝ)) ∧
      (∑' z, Gs.val z * (qsNextSize z.2 : ℝ≥0∞)) ≤ ENNReal.ofReal ((3 / 4 : ℝ) * (U.card : ℝ)) ∧
      (∀ q res, Gs.val (q, res) ≠ 0 →
        match res with
        | Sum.inl T_done => P.IsPACTopK U k_rem (ε / 2) T_done
        | Sum.inr (A_add, U_next, k_next) =>
            A_add ⊆ U ∧ U_next ⊆ U ∧ Disjoint A_add U_next ∧
            U_next.card < U.card ∧ 1 ≤ k_next ∧ k_next < U_next.card ∧
            A_add.card + k_next = k_rem ∧
            (∀ T_rec : Finset (Fin n),
              P.IsPACTopK U_next k_next (ε / 2) T_rec →
              P.IsPACTopK U k_rem (ε / 2) (A_add ∪ T_rec))) := by
  set q_s := qsQ U.card ε δ s
  have hU2 : 2 ≤ U.card := by omega
  let hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  let d := uniformFinset U hUne
  let GoodPF : Fin n × (Fin n → ℕ) → Prop := fun pf =>
    pf.1 ∈ U ∧ ∀ x ∈ U.erase pf.1,
      |(pf.2 x : ℝ) - (q_s : ℝ) * P.p x pf.1| < (q_s : ℝ) * (ε / 8)
  obtain ⟨Graw, hGraw_val, hGraw_mass, hGraw_cost⟩ :=
    quickSelectStepRaw_goodSub P U k' s hk1 hU2 hU16 hs1 hε0 hε1 hδ0 hδ1 hq1
  let stepMap : Fin n × (Fin n → ℕ) → Sum (Finset (Fin n)) (Finset (Fin n) × Finset (Fin n) × ℕ) :=
    fun pf => qsBranch U k_rem q_s ε pf.1 pf.2
  let Gmap := Graw.map stepMap
  have hEqHalt : ∀ q res,
      haltProb ((quickSelectStepRawProd U hU2 q_s hq1).toSeqAlg.map stepMap) P q res =
      haltProb (quickSelectStepProd U k_rem hU2 q_s hq1 ε).toSeqAlg P q res := by
    intro q res
    dsimp only [quickSelectStepProd, ProdAlg.map, SeqAlg.map, stepMap]
    exact (haltProb_prodAlg_bind _ _ P q res).symm
  let Gs := Gmap.ofHaltEq hEqHalt
  refine ⟨Gs, by rw [GoodSub.ofHaltEq_mass, GoodSub.map_mass]; exact hGraw_mass,
    by rw [GoodSub.ofHaltEq_cost, GoodSub.map_cost]; exact hGraw_cost, ?_, ?_⟩
  · -- Expected next active set size <= (3 / 4) * U.card
    let w : Sum (Finset (Fin n)) (Finset (Fin n) × Finset (Fin n) × ℕ) → ℝ≥0∞ :=
      fun res => (qsNextSize res : ℝ≥0∞)
    have hmap_exp : (∑' z, Gs.val z * w z.2) = ∑' z, Graw.val z * w (stepMap z.2) :=
      GoodSub.map_tsum_weight stepMap Graw w
    change (∑' z, Gs.val z * w z.2) ≤ _
    rw [hmap_exp, ENNReal.tsum_prod', tsum_eq_single ((U.card - 1) * q_s)]
    · rw [ENNReal.tsum_prod', tsum_eq_sum (s := U)]
      · calc (∑ p ∈ U, ∑' f : Fin n → ℕ,
                Graw.val ((U.card - 1) * q_s, (p, f)) * w (stepMap (p, f)))
            ≤ ∑ p ∈ U, d p * ((max (P.subRank U p) (U.card - 1 - P.subRank U p) : ℕ) : ℝ≥0∞) := by
              refine Finset.sum_le_sum fun p hp => ?_
              calc (∑' f : Fin n → ℕ, Graw.val ((U.card - 1) * q_s, (p, f)) * w (stepMap (p, f)))
                  ≤ ∑' f : Fin n → ℕ, d p * queryListPMF P (qsStepPair U hU2 p) q_s (qsStepList U p) f *
                      ((max (P.subRank U p) (U.card - 1 - P.subRank U p) : ℕ) : ℝ≥0∞) := by
                    refine ENNReal.tsum_le_tsum fun f => ?_
                    rw [hGraw_val]
                    by_cases hG : GoodPF (p, f)
                    · rw [if_pos ⟨rfl, hG⟩]
                      refine mul_le_mul_left' ?_ _
                      dsimp only [w, stepMap]
                      exact_mod_cast (qsBranch_good_props P U k_rem q_s ε hk_rem1 hk_rem_lt hq1 hε0 hp hG.2).1
                    · rw [if_neg (fun h => hG h.2), zero_mul]; exact zero_le _
                _ = d p * ((max (P.subRank U p) (U.card - 1 - P.subRank U p) : ℕ) : ℝ≥0∞) *
                      ∑' f : Fin n → ℕ, queryListPMF P (qsStepPair U hU2 p) q_s (qsStepList U p) f := by
                    rw [← ENNReal.tsum_mul_left]
                    exact tsum_congr fun f => by ring
                _ = d p * ((max (P.subRank U p) (U.card - 1 - P.subRank U p) : ℕ) : ℝ≥0∞) := by
                    rw [(queryListPMF P (qsStepPair U hU2 p) q_s (qsStepList U p)).tsum_coe, mul_one]
          _ = ((U.card : ℝ≥0∞)⁻¹) *
                ∑ p ∈ U, ((max (P.subRank U p) (U.card - 1 - P.subRank U p) : ℕ) : ℝ≥0∞) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p hp => by simp [d, uniformFinset, hp]
          _ ≤ ENNReal.ofReal ((3 / 4 : ℝ) * (U.card : ℝ)) := by
              have hU_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (show 0 < U.card by omega)
              have hsum_cast : (∑ p ∈ U, ((max (P.subRank U p) (U.card - 1 - P.subRank U p) : ℕ) : ℝ≥0∞)) =
                  ENNReal.ofReal (∑ p ∈ U, ((max (P.subRank U p) (U.card - 1 - P.subRank U p) : ℕ) : ℝ)) := by
                rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => Nat.cast_nonneg _)]
                exact Finset.sum_congr rfl fun p _ => (ENNReal.ofReal_natCast _).symm
              rw [hsum_cast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hU_pos,
                ← ENNReal.ofReal_mul (inv_nonneg.mpr hU_pos.le)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hbd := sum_subRank_max_le P U
              have hmul := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hU_pos.le)
              have hsimp : (U.card : ℝ)⁻¹ * ((3 / 4 : ℝ) * (U.card : ℝ) ^ 2) = (3 / 4 : ℝ) * (U.card : ℝ) := by
                field_simp [hU_pos.ne']
              linarith
      · intro p hp
        refine ENNReal.tsum_eq_zero.mpr fun f => ?_
        rw [hGraw_val]; dsimp only [GoodPF]; simp [hp]
    · intro t ht
      refine ENNReal.tsum_eq_zero.mpr fun pf => by rw [hGraw_val, if_neg (fun h => ht h.1), zero_mul]
  · -- Support invariants
    intro q res hne
    obtain ⟨pf, hGraw, hres⟩ := GoodSub.map_support stepMap Graw hne
    rw [hGraw_val] at hGraw
    have hcond : q = (U.card - 1) * q_s ∧ GoodPF pf := by
      by_contra hc; exact hGraw (if_neg hc)
    rw [← hres]
    exact (qsBranch_good_props P U k_rem q_s ε hk_rem1 hk_rem_lt hq1 hε0 hcond.2.1 hcond.2.2).2

-- Recursive QuickSelectTopK algorithm
def quickSelectAux {n : ℕ} (ε δ : ℝ) : ℕ → ℕ → Finset (Fin n) → ℕ → SeqAlg n (Finset (Fin n))
  | 0, _, _, _ => SeqAlg.pure ∅
  | fuel + 1, s, U, k_rem =>
    if h : 1 ≤ k_rem ∧ k_rem < U.card ∧ 1 ≤ qsQ U.card ε δ s then
      (quickSelectStepProd U k_rem (by omega) (qsQ U.card ε δ s) h.2.2 ε).toSeqAlg.bind fun res =>
        match res with
        | Sum.inl T_done => SeqAlg.pure T_done
        | Sum.inr (A_add, U_next, k_next) =>
            (quickSelectAux ε δ fuel (s + 1) U_next k_next).map (fun T_rec => A_add ∪ T_rec)
    else
      SeqAlg.pure ∅

def quickSelectProd {n : ℕ} (SL : Finset (Fin n)) (k' : ℕ) (ε δ : ℝ)
    (hk1 : 1 ≤ k') (hklt : k' < SL.card) (hq1 : 1 ≤ qsQ SL.card ε δ 1) :
    ProdAlg n (Finset (Fin n)) :=
  (quickSelectStepProd SL k' (by omega) (qsQ SL.card ε δ 1) hq1 ε).bind fun res =>
    match res with
    | Sum.inl T_done => SeqAlg.pure T_done
    | Sum.inr (A_add, U_next, k_next) =>
        (quickSelectAux ε δ (SL.card - 1) 2 U_next k_next).map (fun T_rec => A_add ∪ T_rec)

lemma haltProb_quickSelectProd {n : ℕ} (SL : Finset (Fin n)) (k' : ℕ) (ε δ : ℝ)
    (hk1 : 1 ≤ k') (hklt : k' < SL.card) (hq1 : 1 ≤ qsQ SL.card ε δ 1)
    (P : AdmissibleMatrix n) (q : ℕ) (T : Finset (Fin n)) :
    haltProb (quickSelectProd SL k' ε δ hk1 hklt hq1).toSeqAlg P q T =
      haltProb (quickSelectAux ε δ SL.card 1 SL k') P q T := by
  dsimp only [quickSelectProd]
  rw [haltProb_prodAlg_bind]
  have hS : SL.card = (SL.card - 1) + 1 := by omega
  conv_rhs => rw [hS]
  dsimp only [quickSelectAux]
  rw [dif_pos ⟨hk1, hklt, hq1⟩]

-- Inductive guarantee for quickSelectAux
theorem quickSelectAux_guarantee {n : ℕ} (P : AdmissibleMatrix n)
    (k' : ℕ) (hk1 : 1 ≤ k') {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ fuel s : ℕ, ∀ U : Finset (Fin n), ∀ k_rem : ℕ,
      1 ≤ s → 1 ≤ k_rem → k_rem < U.card → U.card ≤ fuel → U.card ≤ 16 * k' →
      ∃ G : GoodSub (quickSelectAux ε δ fuel s U k_rem) P,
        1 ≤ G.mass + (∑' j : ℕ, ENNReal.ofReal (qsDelta δ (s + j))) ∧
        G.cost ≤ ENNReal.ofReal (33 * (U.card : ℝ) * ε⁻¹ ^ 2 * qsPhi s * Real.log ((k' : ℝ) / δ)) ∧
        (∀ q T, G.val (q, T) ≠ 0 → P.IsPACTopK U k_rem (ε / 2) T) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s U k_rem _ _ hklt hle _
      omega
  | succ fuel ih =>
      intro s U k_rem hs1 hk_rem1 hk_rem_lt hU_fuel hU16
      have hU2 : 2 ≤ U.card := by omega
      have hq_props := qsQ_props hk1 hU2 hU16 hs1 hε0 hε1 hδ0 hδ1
      have hq1 : 1 ≤ qsQ U.card ε δ s := hq_props.1
      have halg : quickSelectAux ε δ (fuel + 1) s U k_rem =
          (quickSelectStepProd U k_rem hU2 (qsQ U.card ε δ s) hq1 ε).toSeqAlg.bind fun res =>
            match res with
            | Sum.inl T_done => SeqAlg.pure T_done
            | Sum.inr (A_add, U_next, k_next) =>
                (quickSelectAux ε δ fuel (s + 1) U_next k_next).map (fun T_rec => A_add ∪ T_rec) := by
        dsimp only [quickSelectAux]
        rw [dif_pos ⟨hk_rem1, hk_rem_lt, hq1⟩]
      rw [halg]
      obtain ⟨Gs, hGs_mass, hGs_cost, hGs_next, hGs_supp⟩ :=
        quickSelectStepProd_goodSub P U k_rem k' s hk1 hk_rem1 hk_rem_lt hU16 hs1 hε0 hε1 hδ0 hδ1 hq1
      let tailAlg : Sum (Finset (Fin n)) (Finset (Fin n) × Finset (Fin n) × ℕ) → SeqAlg n (Finset (Fin n)) :=
        fun res => match res with
          | Sum.inl T_done => SeqAlg.pure T_done
          | Sum.inr (A_add, U_next, k_next) =>
              (quickSelectAux ε δ fuel (s + 1) U_next k_next).map (fun T_rec => A_add ∪ T_rec)
      let F : ∀ res, GoodSub (tailAlg res) P := fun res =>
        match res with
        | Sum.inl T_done => GoodSub.pure T_done P
        | Sum.inr (A_add, U_next, k_next) =>
            if hcond : 1 ≤ k_next ∧ k_next < U_next.card ∧ U_next.card ≤ fuel ∧ U_next.card ≤ 16 * k' then
              (ih (s + 1) U_next k_next (by omega) hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose.map
                (fun T_rec => A_add ∪ T_rec)
            else GoodSub.full _ P
      have hlog_pos : 0 < Real.log ((k' : ℝ) / δ) := by
        refine Real.log_pos ((one_lt_div hδ0).mpr ?_)
        have hk_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk1
        linarith
      have hphi_next_pos : 0 ≤ qsPhi (s + 1) := by
        unfold qsPhi
        have : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      set coeff : ℝ := 33 * ε⁻¹ ^ 2 * qsPhi (s + 1) * Real.log ((k' : ℝ) / δ)
      have hcoeff_nonneg : 0 ≤ coeff := by
        dsimp only [coeff]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hphi_next_pos) hlog_pos.le
      have hF_spec : ∀ q₁ res, Gs.val (q₁, res) ≠ 0 →
          1 ≤ (F res).mass + (∑' j : ℕ, ENNReal.ofReal (qsDelta δ (s + 1 + j))) ∧
          (F res).cost ≤ (qsNextSize res : ℝ≥0∞) * ENNReal.ofReal coeff ∧
          (∀ q₂ T, (F res).val (q₂, T) ≠ 0 → P.IsPACTopK U k_rem (ε / 2) T) := by
        intro q₁ res hne
        have hsp := hGs_supp q₁ res hne
        cases res with
        | inl T_done =>
            dsimp only [F, qsNextSize] at *
            refine ⟨by rw [GoodSub.pure_mass]; exact le_self_add,
              by rw [GoodSub.pure_cost]; exact zero_le _, fun q₂ T hFne => ?_⟩
            dsimp only [GoodSub.pure] at hFne
            by_cases hp : (q₂, T) = (0, T_done)
            · rcases Prod.mk.inj hp with ⟨_, rfl⟩; exact hsp
            · exact absurd (if_neg hp) hFne
        | inr triple =>
            rcases triple with ⟨A_add, U_next, k_next⟩
            obtain ⟨_, _, _, hlt_U, hk_n1, hk_nlt, _, hcomp⟩ := hsp
            have hcond : 1 ≤ k_next ∧ k_next < U_next.card ∧ U_next.card ≤ fuel ∧ U_next.card ≤ 16 * k' :=
              ⟨hk_n1, hk_nlt, by omega, by omega⟩
            have hFeq : F (Sum.inr (A_add, U_next, k_next)) =
                (ih (s + 1) U_next k_next (by omega) hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose.map
                  (fun T_rec => A_add ∪ T_rec) := by
              dsimp only [F]; rw [dif_pos hcond]
            obtain ⟨hmass2, hcost2, hsupp2⟩ :=
              (ih (s + 1) U_next k_next (by omega) hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose_spec
            rw [hFeq]
            refine ⟨by rw [GoodSub.map_mass]; exact hmass2, ?_, ?_⟩
            · rw [GoodSub.map_cost]
              refine hcost2.trans ?_
              dsimp only [qsNextSize, coeff]
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
            · intro q₂ T hFne
              obtain ⟨T_rec, hne2, rfl⟩ := GoodSub.map_support _ _ hFne
              exact hcomp T_rec (hsupp2 q₂ T_rec hne2)
      refine ⟨Gs.bind F, ?_, ?_, ?_⟩
      · -- Mass bound
        have hstep := GoodSub.bind_mass_ge Gs F hGs_mass
          (δ₂ := ∑' j : ℕ, ENNReal.ofReal (qsDelta δ (s + 1 + j)))
          (fun q₁ res hne => (hF_spec q₁ res hne).1)
        have hshift : ENNReal.ofReal (qsDelta δ s) +
            (∑' j : ℕ, ENNReal.ofReal (qsDelta δ (s + 1 + j))) =
            ∑' j : ℕ, ENNReal.ofReal (qsDelta δ (s + j)) := by
          rw [ennreal_tsum_nat_succ (fun j => ENNReal.ofReal (qsDelta δ (s + j)))]
          simp only [Nat.add_zero]
          congr 1
          refine tsum_congr fun j => ?_
          congr 2; omega
        rwa [hshift] at hstep
      · -- Cost bound via qsPhi
        have hbind := GoodSub.bind_cost_le Gs F
        have htail_cost : (∑' z, Gs.val z * (F z.2).cost) ≤
            ENNReal.ofReal ((3 / 4 : ℝ) * (U.card : ℝ) * coeff) := by
          calc (∑' z, Gs.val z * (F z.2).cost)
              ≤ ∑' z, Gs.val z * ((qsNextSize z.2 : ℝ≥0∞) * ENNReal.ofReal coeff) := by
                refine ENNReal.tsum_le_tsum fun z => ?_
                by_cases h0 : Gs.val z = 0
                · simp [h0]
                · exact mul_le_mul_left' (hF_spec z.1 z.2 h0).2.1 _
            _ = (∑' z, Gs.val z * (qsNextSize z.2 : ℝ≥0∞)) * ENNReal.ofReal coeff := by
                rw [← ENNReal.tsum_mul_right]
                exact tsum_congr fun z => (mul_assoc _ _ _).symm
            _ ≤ ENNReal.ofReal ((3 / 4 : ℝ) * (U.card : ℝ)) * ENNReal.ofReal coeff :=
                mul_le_mul_right' hGs_next _
            _ = ENNReal.ofReal ((3 / 4 : ℝ) * (U.card : ℝ) * coeff) := by
                rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Nat.cast_nonneg _))]
        have hstep_cost : Gs.cost ≤
            ENNReal.ofReal (33 * (U.card : ℝ) * ε⁻¹ ^ 2 * ((6 + 2 * s : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ)) := by
          refine hGs_cost.trans (ENNReal.ofReal_le_ofReal ?_)
          have hUm1 : ((U.card - 1 : ℕ) : ℝ) ≤ (U.card : ℝ) := by
            exact_mod_cast (Nat.sub_le U.card 1)
          have h1 : ((U.card - 1 : ℕ) : ℝ) * (qsQ U.card ε δ s : ℝ) ≤
              (U.card : ℝ) * (qsQ U.card ε δ s : ℝ) :=
            mul_le_mul_of_nonneg_right hUm1 (Nat.cast_nonneg _)
          have h2 : (U.card : ℝ) * (qsQ U.card ε δ s : ℝ) ≤
              (U.card : ℝ) * (33 * ε⁻¹ ^ 2 * ((6 + 2 * s : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ)) :=
            mul_le_mul_of_nonneg_left hq_props.2.2.le (Nat.cast_nonneg _)
          linarith
        refine hbind.trans ((add_le_add hstep_cost htail_cost).trans ?_)
        have hnn1 : 0 ≤ 33 * (U.card : ℝ) * ε⁻¹ ^ 2 * ((6 + 2 * s : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _))
            (Nat.cast_nonneg _)) hlog_pos.le
        have hnn2 : 0 ≤ (3 / 4 : ℝ) * (U.card : ℝ) * coeff :=
          mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hcoeff_nonneg
        rw [← ENNReal.ofReal_add hnn1 hnn2]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hrec := qsPhi_step s
        dsimp only [coeff]
        calc 33 * (U.card : ℝ) * ε⁻¹ ^ 2 * ((6 + 2 * s : ℕ) : ℝ) * Real.log ((k' : ℝ) / δ) +
              (3 / 4 : ℝ) * (U.card : ℝ) * (33 * ε⁻¹ ^ 2 * qsPhi (s + 1) * Real.log ((k' : ℝ) / δ))
            = 33 * (U.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ) *
                (((6 + 2 * s : ℕ) : ℝ) + (3 / 4 : ℝ) * qsPhi (s + 1)) := by ring
          _ = 33 * (U.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ) * qsPhi s := by rw [hrec]
          _ = 33 * (U.card : ℝ) * ε⁻¹ ^ 2 * qsPhi s * Real.log ((k' : ℝ) / δ) := by ring
      · -- Support PAC guarantee
        intro q T hne
        obtain ⟨q₁, res, _, hGs1, hF1⟩ := GoodSub.bind_support Gs F hne
        exact (hF_spec q₁ res hGs1).2.2 (q - q₁) T hF1

-- Lemma 5.3: Guarantee for QuickSelectTopK
theorem quickSelect_guarantee {n : ℕ} (P : AdmissibleMatrix n)
    (SL : Finset (Fin n)) (k' : ℕ) (hk1 : 1 ≤ k') (hklt : k' < SL.card)
    (h16 : SL.card ≤ 16 * k') {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ G : GoodSub (quickSelectAux ε δ SL.card 1 SL k') P,
      1 ≤ G.mass + ENNReal.ofReal (δ / 2) ∧
      G.cost ≤ ENNReal.ofReal ((C_B : ℝ) * (SL.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ)) ∧
      (∀ q T, G.val (q, T) ≠ 0 → P.IsPACTopK SL k' (ε / 2) T) := by
  obtain ⟨G, hmass, hcost, hsupp⟩ :=
    quickSelectAux_guarantee P k' hk1 hε0 hε1 hδ0 hδ1 SL.card 1 SL k' le_rfl hk1 hklt le_rfl h16
  refine ⟨G, ?_, ?_, hsupp⟩
  · refine hmass.trans (add_le_add_left ?_ G.mass)
    have hsplit : (∑' j : ℕ, ENNReal.ofReal (qsDelta δ (1 + j))) =
        ENNReal.ofReal (δ / 4) * ∑' j : ℕ, ENNReal.ofReal ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ δ / 4)]
      congr 1; unfold qsDelta
      have hj : ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hj]; ring
    rw [hsplit]
    calc ENNReal.ofReal (δ / 4) * ∑' j : ℕ, ENNReal.ofReal ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹)
        ≤ ENNReal.ofReal (δ / 4) * ENNReal.ofReal (7 / 4) :=
          mul_le_mul_left' tsum_ofReal_inv_sq_succ_le _
      _ = ENNReal.ofReal (7 / 16 * δ) := by
          rw [← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ δ / 4)]; congr 1; ring
      _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal (by linarith)
  · refine hcost.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have hcoef : (33 : ℝ) * qsPhi 1 = (C_B : ℝ) := by unfold qsPhi C_B; norm_num
    rw [← hcoef]; ring

-- ============================================================================
-- Section 10: Combined PACTopK (Proposition 5.4)
-- ============================================================================

def C_topk : ℕ := C_A + C_B

def pacTopKProd {n : ℕ} (S : Finset (Fin n)) (k' : ℕ) (ε δ : ℝ)
    (hk1 : 1 ≤ k') (h2k : 2 * k' ≤ S.card)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ProdAlg n (Finset (Fin n)) :=
  if hbig : 16 * k' < S.card then
    (reduceProdAlg S k' ε δ hk1 hbig hε0 hε1 hδ0 hδ1).bind
      (fun SL => quickSelectAux ε δ SL.card 1 SL k')
  else
    quickSelectProd S k' ε δ hk1 (by omega)
      (qsQ_props hk1 (by omega) (by omega) le_rfl hε0 hε1 hδ0 hδ1).1

-- Proposition 5.4: Combined Guarantee for PACTopK
theorem pacTopK_guarantee {n : ℕ} (P : AdmissibleMatrix n)
    (S : Finset (Fin n)) (k' : ℕ) (hk1 : 1 ≤ k') (h2k : 2 * k' ≤ S.card)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ G : GoodSub (pacTopKProd S k' ε δ hk1 h2k hε0 hε1 hδ0 hδ1).toSeqAlg P,
      1 ≤ G.mass + ENNReal.ofReal ((3 / 4 : ℝ) * δ) ∧
      G.cost ≤ ENNReal.ofReal ((C_topk : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ)) ∧
      (∀ q T, G.val (q, T) ≠ 0 → P.IsPACTopK S k' ε T) := by
  have hlog_pos : 0 < Real.log ((k' : ℝ) / δ) := by
    refine Real.log_pos ((one_lt_div hδ0).mpr ?_)
    have hk_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk1
    linarith
  by_cases hbig : 16 * k' < S.card
  · -- Phase A (Reduce) followed by Phase B (QuickSelectTopK)
    have hdef : pacTopKProd S k' ε δ hk1 h2k hε0 hε1 hδ0 hδ1 =
        (reduceProdAlg S k' ε δ hk1 hbig hε0 hε1 hδ0 hδ1).bind
          (fun SL => quickSelectAux ε δ SL.card 1 SL k') := by
      dsimp only [pacTopKProd]; rw [dif_pos hbig]
    rw [hdef]
    obtain ⟨GA_raw, hGA_mass, hGA_cost, hGA_supp⟩ :=
      reduceAlg_guarantee P S k' hk1 h2k hε0 hε1 hδ0 hδ1
    have hEqA : ∀ q SL,
        haltProb (reduceAlg S k' ε δ hk1 hε0 hε1 hδ0 hδ1) P q SL =
        haltProb (reduceProdAlg S k' ε δ hk1 hbig hε0 hε1 hδ0 hδ1).toSeqAlg P q SL :=
      fun q SL => (haltProb_reduceProdAlg S k' ε δ hk1 hbig hε0 hε1 hδ0 hδ1 P q SL).symm
    let GA := GA_raw.ofHaltEq hEqA
    let FB : ∀ SL : Finset (Fin n), GoodSub (quickSelectAux ε δ SL.card 1 SL k') P := fun SL =>
      if hcond : k' < SL.card ∧ SL.card ≤ 16 * k' then
        (quickSelect_guarantee P SL k' hk1 hcond.1 hcond.2 hε0 hε1 hδ0 hδ1).choose
      else GoodSub.full _ P
    have hFB_spec : ∀ q₁ SL, GA.val (q₁, SL) ≠ 0 →
        1 ≤ (FB SL).mass + ENNReal.ofReal (δ / 2) ∧
        (FB SL).cost ≤ ENNReal.ofReal ((C_B : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ)) ∧
        (∀ q₂ T, (FB SL).val (q₂, T) ≠ 0 → P.IsPACTopK S k' ε T) := by
      intro q₁ SL hne
      obtain ⟨hsub, hklt, hle, hpac⟩ := hGA_supp q₁ SL hne
      have hcond : k' < SL.card ∧ SL.card ≤ 16 * k' := ⟨hklt, le_trans hle (min_le_right _ _)⟩
      have hFeq : FB SL = (quickSelect_guarantee P SL k' hk1 hcond.1 hcond.2 hε0 hε1 hδ0 hδ1).choose := by
        dsimp only [FB]; rw [dif_pos hcond]
      obtain ⟨hmB, hcB, hsB⟩ := (quickSelect_guarantee P SL k' hk1 hcond.1 hcond.2 hε0 hε1 hδ0 hδ1).choose_spec
      rw [hFeq]
      refine ⟨hmB, hcB.trans (ENNReal.ofReal_le_ofReal ?_), fun q₂ T hne2 => hpac T (hsB q₂ T hne2)⟩
      have hSL_le : (SL.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (Finset.card_le_card hsub)
      have hcoef : 0 ≤ (C_B : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hlog_pos.le
      nlinarith
    let GB := GA.bind FB
    have hEqBind : ∀ q T,
        haltProb ((reduceProdAlg S k' ε δ hk1 hbig hε0 hε1 hδ0 hδ1).toSeqAlg.bind
          (fun SL => quickSelectAux ε δ SL.card 1 SL k')) P q T =
        haltProb ((reduceProdAlg S k' ε δ hk1 hbig hε0 hε1 hδ0 hδ1).bind
          (fun SL => quickSelectAux ε δ SL.card 1 SL k')).toSeqAlg P q T :=
      fun q T => (haltProb_prodAlg_bind _ _ P q T).symm
    refine ⟨GB.ofHaltEq hEqBind, ?_, ?_, ?_⟩
    · have hstep := GoodSub.bind_mass_ge GA FB hGA_mass (δ₂ := ENNReal.ofReal (δ / 2))
        (fun q₁ SL hne => (hFB_spec q₁ SL hne).1)
      have hadd : ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal ((3 / 4 : ℝ) * δ) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      rwa [hadd] at hstep
    · have hbind := GoodSub.bind_cost_le_const GA FB (fun q₁ SL hne => (hFB_spec q₁ SL hne).2.1)
      refine hbind.trans ((add_le_add_right hGA_cost _).trans ?_)
      have hnnA : 0 ≤ (C_A : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)) hlog_pos.le
      have hnnB : 0 ≤ (C_B : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)) hlog_pos.le
      rw [← ENNReal.ofReal_add hnnA hnnB]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      unfold C_topk; push_cast; ring
    · intro q T hne
      obtain ⟨q₁, SL, _, hA1, hB1⟩ := GoodSub.bind_support GA FB hne
      exact (hFB_spec q₁ SL hA1).2.2 (q - q₁) T hB1
  · -- Direct Phase B (QuickSelectTopK)
    have h16 : S.card ≤ 16 * k' := by omega
    have hq1 := (qsQ_props hk1 (by omega) h16 le_rfl hε0 hε1 hδ0 hδ1).1
    have hdef : pacTopKProd S k' ε δ hk1 h2k hε0 hε1 hδ0 hδ1 =
        quickSelectProd S k' ε δ hk1 (by omega) hq1 := by
      dsimp only [pacTopKProd]; rw [dif_neg hbig]
    rw [hdef]
    obtain ⟨G_raw, hm, hc, hs⟩ :=
      quickSelect_guarantee P S k' hk1 (by omega) h16 hε0 hε1 hδ0 hδ1
    have hEq : ∀ q T,
        haltProb (quickSelectAux ε δ S.card 1 S k') P q T =
        haltProb (quickSelectProd S k' ε δ hk1 (by omega) hq1).toSeqAlg P q T :=
      fun q T => (haltProb_quickSelectProd S k' ε δ hk1 (by omega) hq1 P q T).symm
    refine ⟨G_raw.ofHaltEq hEq, ?_, ?_, ?_⟩
    · exact hm.trans (add_le_add_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
    · refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
      have hC_le : (C_B : ℝ) ≤ (C_topk : ℝ) := by unfold C_topk; exact_mod_cast (Nat.le_add_left C_B C_A)
      have hnn : 0 ≤ (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hlog_pos.le
      nlinarith
    · intro q T hne
      have hpac := hs q T hne
      refine ⟨hpac.1, hpac.2.1, fun a ha b hb hba => by linarith [hpac.2.2 a ha b hb hba]⟩

-- ============================================================================
-- Section 11: Layer 3 — Gap-Elimination Round (Proposition 6.1)
-- ============================================================================

def C_round : ℕ := 3 * C_topk + 3 * C_best1 + 15

def elimMTest (k_tilde : ℕ) (ε δ' : ℝ) : ℕ :=
  Nat.ceil (2 * ε⁻¹ ^ 2 * Real.log (16 * (k_tilde : ℝ) / δ'))

lemma elimMTest_props {k_tilde : ℕ} {ε δ' : ℝ}
    (hk1 : 1 ≤ k_tilde) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2) :
    1 ≤ elimMTest k_tilde ε δ' ∧
    2 * ε⁻¹ ^ 2 * Real.log (16 * (k_tilde : ℝ) / δ') ≤ (elimMTest k_tilde ε δ' : ℝ) ∧
    Real.exp (-2 * (elimMTest k_tilde ε δ' : ℝ) * ε ^ 2) ≤ δ' / (16 * (k_tilde : ℝ)) ∧
    (elimMTest k_tilde ε δ' : ℝ) < 15 * ε⁻¹ ^ 2 * Real.log ((k_tilde : ℝ) / δ') := by
  have hk_pos : (0 : ℝ) < (k_tilde : ℝ) := by exact_mod_cast (show 0 < k_tilde by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k_tilde : ℝ) := by exact_mod_cast hk1
  have harg_gt32 : 32 < 16 * (k_tilde : ℝ) / δ' := by
    rw [lt_div_iff₀ hδ0]; nlinarith
  have harg_gt_exp3 : Real.exp 3 < 16 * (k_tilde : ℝ) / δ' := lt_trans exp_three_lt_32 harg_gt32
  have hlog_gt3 : 3 < Real.log (16 * (k_tilde : ℝ) / δ') := by
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (Real.exp_pos 3) harg_gt_exp3
  have heps_inv_ge4 : 4 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]; linarith
  have heps_inv_sq_ge16 : 16 ≤ ε⁻¹ ^ 2 := by nlinarith
  set Y := ε⁻¹ ^ 2 * Real.log (16 * (k_tilde : ℝ) / δ')
  have hY_gt1 : 1 < Y := by dsimp only [Y]; nlinarith
  have hle_ceil : 2 * ε⁻¹ ^ 2 * Real.log (16 * (k_tilde : ℝ) / δ') ≤ (elimMTest k_tilde ε δ' : ℝ) :=
    Nat.le_ceil _
  have h1 : 1 ≤ elimMTest k_tilde ε δ' := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have htmp := hle_ceil
    rw [h0, Nat.cast_zero] at htmp
    dsimp only [Y] at hY_gt1
    linarith)
  have h3 : Real.exp (-2 * (elimMTest k_tilde ε δ' : ℝ) * ε ^ 2) ≤ δ' / (16 * (k_tilde : ℝ)) := by
    have hmul : 4 * Real.log (16 * (k_tilde : ℝ) / δ') ≤ 2 * (elimMTest k_tilde ε δ' : ℝ) * ε ^ 2 := by
      have hcoef : 2 * (2 * ε⁻¹ ^ 2) * ε ^ 2 = 4 := by field_simp [hε0.ne']; ring
      have hm := mul_le_mul_of_nonneg_left hle_ceil (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ε))
      calc 4 * Real.log (16 * (k_tilde : ℝ) / δ')
          = (2 * (2 * ε⁻¹ ^ 2) * ε ^ 2) * Real.log (16 * (k_tilde : ℝ) / δ') := by rw [hcoef]
        _ = (2 * ε ^ 2) * (2 * ε⁻¹ ^ 2 * Real.log (16 * (k_tilde : ℝ) / δ')) := by ring
        _ ≤ (2 * ε ^ 2) * (elimMTest k_tilde ε δ' : ℝ) := hm
        _ = 2 * (elimMTest k_tilde ε δ' : ℝ) * ε ^ 2 := by ring
    have hexp_le : -2 * (elimMTest k_tilde ε δ' : ℝ) * ε ^ 2 ≤ -Real.log (16 * (k_tilde : ℝ) / δ') := by
      linarith
    calc Real.exp (-2 * (elimMTest k_tilde ε δ' : ℝ) * ε ^ 2)
        ≤ Real.exp (-Real.log (16 * (k_tilde : ℝ) / δ')) := Real.exp_le_exp.mpr hexp_le
      _ = (16 * (k_tilde : ℝ) / δ')⁻¹ := by rw [Real.exp_neg, Real.exp_log (by linarith)]
      _ = δ' / (16 * (k_tilde : ℝ)) := by field_simp [hk_pos.ne', hδ0.ne']
  have h4 : (elimMTest k_tilde ε δ' : ℝ) < 15 * ε⁻¹ ^ 2 * Real.log ((k_tilde : ℝ) / δ') := by
    have hlt_raw := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * ε⁻¹ ^ 2 * Real.log (16 * (k_tilde : ℝ) / δ') by
      dsimp only [Y] at hY_gt1; linarith)
    have hlt : (elimMTest k_tilde ε δ' : ℝ) < 2 * Y + 1 := by
      unfold elimMTest; dsimp only [Y]; linarith
    have hlog2_lt : Real.log 2 < Real.log ((k_tilde : ℝ) / δ') := by
      refine Real.log_lt_log (by norm_num) ?_
      rw [lt_div_iff₀ hδ0]; linarith
    have hsplit : Real.log (16 * (k_tilde : ℝ) / δ') = 4 * Real.log 2 + Real.log ((k_tilde : ℝ) / δ') := by
      have hkd : 0 < (k_tilde : ℝ) / δ' := div_pos hk_pos hδ0
      have heq : 16 * (k_tilde : ℝ) / δ' = (2 : ℝ) ^ 4 * ((k_tilde : ℝ) / δ') := by ring
      rw [heq, Real.log_mul (by norm_num) hkd.ne', Real.log_pow]; push_cast; ring
    have hlog_lt5 : Real.log (16 * (k_tilde : ℝ) / δ') < 5 * Real.log ((k_tilde : ℝ) / δ') := by
      linarith
    have h3Y : 3 * Y < 15 * ε⁻¹ ^ 2 * Real.log ((k_tilde : ℝ) / δ') := by
      dsimp only [Y]
      have h := mul_lt_mul_of_pos_left hlog_lt5 (show (0 : ℝ) < 3 * ε⁻¹ ^ 2 by linarith)
      linarith
    linarith
  exact ⟨h1, hle_ceil, h3, h4⟩

-- Helper: filter mass of GoodSub.bind
lemma GoodSub.bind_filter_mass_le {n : ℕ} {α β : Type} {A : SeqAlg n α} {f : α → SeqAlg n β}
    {P : AdmissibleMatrix n} (G : GoodSub A P) (F : ∀ a : α, GoodSub (f a) P)
    (Q : β → Prop) {c : ℝ≥0∞}
    (hc : ∀ q₁ a, G.val (q₁, a) ≠ 0 →
      ((F a).filter (fun z => Q z.2)).mass ≤ c) :
    ((G.bind F).filter (fun z => Q z.2)).mass ≤ c := by
  have heq : ((G.bind F).filter (fun z => Q z.2)).mass =
      (G.bind (fun a => (F a).filter (fun z => Q z.2))).mass := by
    rw [GoodSub.mass_eq_tsum, GoodSub.mass_eq_tsum]
    refine tsum_congr fun t => tsum_congr fun b => ?_
    dsimp only [GoodSub.filter, GoodSub.bind]
    by_cases hQ : Q b
    · rw [if_pos hQ]
      refine Finset.sum_congr rfl fun t₁ _ => tsum_congr fun a => by rw [if_pos hQ]
    · rw [if_neg hQ]
      symm
      refine Finset.sum_eq_zero fun t₁ _ => ENNReal.tsum_eq_zero.mpr fun a => by rw [if_neg hQ, mul_zero]
  rw [heq, GoodSub.bind_mass]
  calc (∑' p : ℕ × α, G.val p * ((F p.2).filter (fun z => Q z.2)).mass)
      ≤ ∑' p : ℕ × α, G.val p * c := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        by_cases h0 : G.val p = 0
        · simp [h0]
        · exact mul_le_mul_left' (hc p.1 p.2 h0) _
    _ = G.mass * c := by rw [ENNReal.tsum_mul_right]; rfl
    _ ≤ 1 * c := mul_le_mul_right' G.mass_le_one c
    _ = c := one_mul c

-- Active gap of an item i in S relative to split k'
def activeGap {n : ℕ} (P : AdmissibleMatrix n) (S : Finset (Fin n)) (k' : ℕ)
    (hTopNe : (P.subTop S k').Nonempty) (hBotNe : (P.subBot S k').Nonempty) (i : Fin n) : ℝ :=
  if i ∈ P.subTop S k' then P.delta i (P.bestOf (P.subBot S k') hBotNe)
  else P.delta (P.worstOf (P.subTop S k') hTopNe) i

lemma activeGap_rev {n : ℕ} (P : AdmissibleMatrix n) (S : Finset (Fin n)) (k' : ℕ)
    (hk1 : 1 ≤ k') (hklt : k' < S.card)
    (hTopNe : (P.subTop S k').Nonempty) (hBotNe : (P.subBot S k').Nonempty)
    (hRevTopNe : (P.rev.subTop S (S.card - k')).Nonempty)
    (hRevBotNe : (P.rev.subBot S (S.card - k')).Nonempty)
    {i : Fin n} (hi : i ∈ S) :
    activeGap P.rev S (S.card - k') hRevTopNe hRevBotNe i =
      activeGap P S k' hTopNe hBotNe i := by
  have hTop_rev : P.rev.subTop S (S.card - k') = P.subBot S k' := P.subTop_rev (le_of_lt hklt)
  have hBot_rev : P.rev.subBot S (S.card - k') = P.subTop S k' := P.subBot_rev (le_of_lt hklt)
  have hbest_eq : P.rev.bestOf (P.rev.subBot S (S.card - k')) hRevBotNe =
      P.worstOf (P.subTop S k') hTopNe := by
    set w := P.rev.bestOf (P.rev.subBot S (S.card - k')) hRevBotNe
    have hw_mem : w ∈ P.subTop S k' := by
      have h1 : w ∈ P.rev.subBot S (S.card - k') := P.rev.bestOf_mem _ hRevBotNe
      rwa [hBot_rev] at h1
    apply P.subRank_injOn S
    · exact P.subTop_subset S k' hw_mem
    · exact P.subTop_subset S k' (P.worstOf_mem _ hTopNe)
    · have h1 : P.rev.subRank S w = S.card - k' :=
        P.rev.bestOf_subBot_subRank (S := S) (k' := S.card - k') (by omega) hRevBotNe
      have h2 := P.subRank_rev (P.subTop_subset S k' hw_mem)
      have h3 := P.worstOf_subTop_subRank hk1 (le_of_lt hklt) hTopNe
      omega
  have hworst_eq : P.rev.worstOf (P.rev.subTop S (S.card - k')) hRevTopNe =
      P.bestOf (P.subBot S k') hBotNe := by
    set w := P.rev.worstOf (P.rev.subTop S (S.card - k')) hRevTopNe
    have hw_mem : w ∈ P.subBot S k' := by
      have h1 : w ∈ P.rev.subTop S (S.card - k') := P.rev.worstOf_mem _ hRevTopNe
      rwa [hTop_rev] at h1
    apply P.subRank_injOn S
    · exact P.subBot_subset S k' hw_mem
    · exact P.subBot_subset S k' (P.bestOf_mem _ hBotNe)
    · have h1 : P.rev.subRank S w = S.card - k' - 1 :=
        P.rev.worstOf_subTop_subRank (S := S) (k' := S.card - k') (by omega) (by omega) hRevTopNe
      have h2 := P.subRank_rev (P.subBot_subset S k' hw_mem)
      have h3 := P.bestOf_subBot_subRank hklt hBotNe
      omega
  dsimp only [activeGap]
  rw [hbest_eq, hworst_eq, P.rev_delta, P.rev_delta]
  by_cases hiT : i ∈ P.subTop S k'
  · have hi_notRevTop : i ∉ P.rev.subTop S (S.card - k') := by
      rw [hTop_rev]
      intro hiB
      have h1 := (Finset.mem_filter.mp hiT).2
      have h2 := (P.mem_subBot_iff.mp hiB).2
      omega
    rw [if_pos hiT, if_neg hi_notRevTop, P.delta_symm]
  · have hiRevTop : i ∈ P.rev.subTop S (S.card - k') := by
      rw [hTop_rev, P.mem_subBot_iff]
      refine ⟨hi, ?_⟩
      by_contra hlt
      push_neg at hlt
      exact hiT (Finset.mem_filter.mpr ⟨hi, hlt⟩)
    rw [if_neg hiT, if_pos hiRevTop, P.delta_symm]

-- Single-list Test 1 + Test 2 subroutine given (T_hat, a_hat, b_hat)
def elimTestAlg {n : ℕ} (S T_hat : Finset (Fin n)) (a_hat b_hat : Fin n)
    (hab : a_hat ≠ b_hat) (m_test : ℕ) (ε : ℝ) :
    SeqAlg n (Finset (Fin n) × Finset (Fin n)) :=
  let qTest : Fin n → QueryPair n := fun x =>
    if x ∈ T_hat then
      if hxb : x = b_hat then ⟨(a_hat, b_hat), hab⟩ else ⟨(x, b_hat), hxb⟩
    else
      if hxa : x = a_hat then ⟨(a_hat, b_hat), hab⟩ else ⟨(a_hat, x), Ne.symm hxa⟩
  (queryList qTest m_test (S.sort (· ≤ ·))).map fun f =>
    (T_hat.filter (fun x => (m_test : ℝ) * (1 / 2 + 2 * ε) ≤ (f x : ℝ)),
     (S \ T_hat).filter (fun y => (m_test : ℝ) * (1 / 2 + 2 * ε) ≤ (f y : ℝ)))

-- GoodSub guarantee for elimTestAlg given valid anchors
lemma elimTestAlg_goodSub {n : ℕ} (P : AdmissibleMatrix n)
    (S T_hat : Finset (Fin n)) (k' : ℕ) (hk1 : 1 ≤ k') (hklt : k' < S.card)
    {ε δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2)
    (hPAC : P.IsPACTopK S k' ε T_hat)
    (hTne : T_hat.Nonempty) (hBne : (S \ T_hat).Nonempty)
    (hTopNe : (P.subTop S k').Nonempty) (hBotNe : (P.subBot S k').Nonempty)
    {a_hat b_hat : Fin n} (hab : a_hat ≠ b_hat)
    (ha_mem : a_hat ∈ T_hat) (hb_mem : b_hat ∈ S \ T_hat)
    (ha_eps : P.delta a_hat (P.worstOf T_hat hTne) ≤ ε)
    (hb_eps : P.delta (P.bestOf (S \ T_hat) hBne) b_hat ≤ ε) :
    ∃ Gtest : GoodSub (elimTestAlg S T_hat a_hat b_hat hab (elimMTest k' ε δ') ε) P,
      1 ≤ Gtest.mass + ENNReal.ofReal (δ' / 8) ∧
      (∀ q out, Gtest.val (q, out) ≠ 0 → out.1 ⊆ P.subTop S k' ∧ out.2 ⊆ P.subBot S k') ∧
      Gtest.cost ≤ ENNReal.ofReal (15 * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ')) ∧
      (∀ i ∈ S, 4 * ε ≤ activeGap P S k' hTopNe hBotNe i →
        (Gtest.filter (fun z => i ∉ z.2.1 ∪ z.2.2)).mass ≤
          ENNReal.ofReal (Real.exp (-2 * (elimMTest k' ε δ' : ℝ) *
            (activeGap P S k' hTopNe hBotNe i - 3 * ε) ^ 2))) := by
  set m_test := elimMTest k' ε δ'
  have hanc := P.anchor_approx hk1 hklt hε0.le hPAC hTne hBne hTopNe hBotNe ha_mem hb_mem ha_eps hb_eps
  let qTest : Fin n → QueryPair n := fun x =>
    if x ∈ T_hat then
      if hxb : x = b_hat then ⟨(a_hat, b_hat), hab⟩ else ⟨(x, b_hat), hxb⟩
    else
      if hxa : x = a_hat then ⟨(a_hat, b_hat), hab⟩ else ⟨(a_hat, x), Ne.symm hxa⟩
  let L := S.sort (· ≤ ·)
  have hnd : L.Nodup := S.sort_nodup (· ≤ ·)
  have hlen : L.length = S.card := S.length_sort (· ≤ ·)
  have hmemL : ∀ x ∈ S, x ∈ L := fun x hx => (Finset.mem_sort _).mpr hx
  have hqTest_inT : ∀ x ∈ T_hat, (qTest x).1 = (x, b_hat) := by
    intro x hx
    have hxb : x ≠ b_hat := fun h => (Finset.mem_sdiff.mp hb_mem).2 (h ▸ hx)
    dsimp only [qTest]; rw [if_pos hx, dif_neg hxb]
  have hqTest_notT : ∀ y ∈ S \ T_hat, (qTest y).1 = (a_hat, y) := by
    intro y hy
    have hy_notT : y ∉ T_hat := (Finset.mem_sdiff.mp hy).2
    have hya : y ≠ a_hat := fun h => hy_notT (h ▸ ha_mem)
    dsimp only [qTest]; rw [if_neg hy_notT, dif_neg hya]
  let RiskSet : Finset (Fin n) := (T_hat ∩ P.subBot S k') ∪ ((S \ T_hat) ∩ P.subTop S k')
  have hRisk_sub : RiskSet ⊆ S := Finset.union_subset
    ((Finset.inter_subset_left).trans hPAC.1)
    ((Finset.inter_subset_left).trans Finset.sdiff_subset)
  have hRisk_card : RiskSet.card ≤ 2 * k' := by
    calc RiskSet.card
        ≤ (T_hat ∩ P.subBot S k').card + ((S \ T_hat) ∩ P.subTop S k').card := Finset.card_union_le _ _
      _ ≤ T_hat.card + (P.subTop S k').card :=
          Nat.add_le_add (Finset.card_le_card Finset.inter_subset_left)
            (Finset.card_le_card Finset.inter_subset_right)
      _ = 2 * k' := by rw [hPAC.2.1, P.card_subTop (le_of_lt hklt)]; omega
  let GoodTest : (Fin n → ℕ) → Prop := fun f =>
    ∀ x ∈ RiskSet, (f x : ℝ) < (m_test : ℝ) * (1 / 2 + 2 * ε)
  let Graw := GoodSub.ofQueryList qTest m_test L P GoodTest
  let mapOut : (Fin n → ℕ) → Finset (Fin n) × Finset (Fin n) := fun f =>
    (T_hat.filter (fun x => (m_test : ℝ) * (1 / 2 + 2 * ε) ≤ (f x : ℝ)),
     (S \ T_hat).filter (fun y => (m_test : ℝ) * (1 / 2 + 2 * ε) ≤ (f y : ℝ)))
  let Gtest := Graw.map mapOut
  have hm_props := elimMTest_props hk1 hε0 hε1 hδ0 hδ1
  have hbad_test : (∑' f : Fin n → ℕ, @ite ℝ≥0∞ (¬ GoodTest f) (@instDecidableNot _ (Classical.propDecidable _))
      (queryListPMF P qTest m_test L f) 0) ≤ ENNReal.ofReal (δ' / 8) := by
    let Bad : Fin n → ℕ → Prop := fun x c => (m_test : ℝ) * (1 / 2 + 2 * ε) ≤ (c : ℝ)
    have hcov : (∑' f : Fin n → ℕ, @ite ℝ≥0∞ (¬ GoodTest f) (@instDecidableNot _ (Classical.propDecidable _))
        (queryListPMF P qTest m_test L f) 0) ≤
        ∑' f : Fin n → ℕ, @ite ℝ≥0∞ (∃ x ∈ RiskSet, Bad x (f x)) Finset.decidableExistsAndFinset
          (queryListPMF P qTest m_test L f) 0 := by
      refine ENNReal.tsum_le_tsum fun f => ?_
      by_cases hng : ¬ GoodTest f
      · have hex : ∃ x ∈ RiskSet, Bad x (f x) := by
          dsimp only [GoodTest] at hng; push_neg at hng; exact hng
        rw [if_pos hng, if_pos hex]
      · rw [if_neg hng]; exact zero_le _
    refine hcov.trans ?_
    calc _ ≤ ∑ x ∈ RiskSet, ∑' c : ℕ,
              @ite ℝ≥0∞ (Bad x c) (Classical.propDecidable _)
                (binomPMF (P.p (qTest x).1.1 (qTest x).1.2) (P.prob_mem _ _ (qTest x).2) m_test c) 0 :=
            queryListPMF_union_bound P qTest m_test L hnd RiskSet (fun x hx => hmemL x (hRisk_sub hx)) Bad
      _ ≤ ∑ _x ∈ RiskSet, ENNReal.ofReal (δ' / (16 * (k' : ℝ))) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hp_le : P.p (qTest x).1.1 (qTest x).1.2 ≤ 1 / 2 + ε := by
              rcases Finset.mem_union.mp hx with hx1 | hx2
              · have hxT := (Finset.mem_inter.mp hx1).1
                have hxB := (Finset.mem_inter.mp hx1).2
                have hxb : x ≠ b_hat := fun h => (Finset.mem_sdiff.mp hb_mem).2 (h ▸ hxT)
                rw [congrArg Prod.fst (hqTest_inT x hxT), congrArg Prod.snd (hqTest_inT x hxT)]
                exact hanc.2.1 x hxB hxb
              · have hxST := (Finset.mem_inter.mp hx2).1
                have hxTop := (Finset.mem_inter.mp hx2).2
                have hxa : x ≠ a_hat := fun h => (Finset.mem_sdiff.mp hxST).2 (h ▸ ha_mem)
                rw [congrArg Prod.fst (hqTest_notT x hxST), congrArg Prod.snd (hqTest_notT x hxST)]
                exact hanc.2.2.1 x hxTop hxa
            calc (∑' c : ℕ, @ite ℝ≥0∞ (Bad x c) (Classical.propDecidable _)
                    (binomPMF (P.p (qTest x).1.1 (qTest x).1.2) (P.prob_mem _ _ (qTest x).2) m_test c) 0)
                ≤ ∑' c : ℕ, if (m_test : ℝ) * (P.p (qTest x).1.1 (qTest x).1.2 + ε) ≤ (c : ℝ) then
                    binomPMF (P.p (qTest x).1.1 (qTest x).1.2) (P.prob_mem _ _ (qTest x).2) m_test c else 0 := by
                  refine ENNReal.tsum_le_tsum fun c => ?_
                  by_cases hB : Bad x c
                  · have hge : (m_test : ℝ) * (P.p (qTest x).1.1 (qTest x).1.2 + ε) ≤ (c : ℝ) := by
                      dsimp only [Bad] at hB
                      have hm0 : (0 : ℝ) ≤ (m_test : ℝ) := Nat.cast_nonneg _
                      nlinarith
                    rw [if_pos hB, if_pos hge]
                  · rw [if_neg hB]; exact zero_le _
              _ ≤ ENNReal.ofReal (Real.exp (-2 * (m_test : ℝ) * ε ^ 2)) :=
                  binom_upper_hoeffding _ _ m_test hε0.le
              _ ≤ ENNReal.ofReal (δ' / (16 * (k' : ℝ))) :=
                  ENNReal.ofReal_le_ofReal hm_props.2.2.1
      _ = (RiskSet.card : ℝ≥0∞) * ENNReal.ofReal (δ' / (16 * (k' : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * k' : ℕ) : ℝ≥0∞) * ENNReal.ofReal (δ' / (16 * (k' : ℝ))) :=
            mul_le_mul_right' (by exact_mod_cast hRisk_card) _
      _ = ENNReal.ofReal (δ' / 8) := by
            have hk_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (show 0 < k' by omega)
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; field_simp [hk_pos.ne']; ring
  refine ⟨Gtest, ?_, ?_, ?_, ?_⟩
  · rw [GoodSub.map_mass]
    exact GoodSub.ofQueryList_mass_ge qTest m_test L P GoodTest hbad_test
  · intro q out hne
    obtain ⟨f, hGraw, rfl⟩ := GoodSub.map_support mapOut Graw hne
    dsimp only [Graw, GoodSub.ofQueryList] at hGraw
    have hG : GoodTest f := by
      by_contra hc; exact hGraw (if_neg (fun h => hc h.2))
    constructor
    · intro x hx
      have hxT := (Finset.mem_filter.mp hx).1
      have hfx := (Finset.mem_filter.mp hx).2
      have hxS : x ∈ S := hPAC.1 hxT
      by_contra hx_notTop
      have hxBot : x ∈ P.subBot S k' := by
        rw [P.mem_subBot_iff]; refine ⟨hxS, ?_⟩
        by_contra hlt; push_neg at hlt
        exact hx_notTop (Finset.mem_filter.mpr ⟨hxS, hlt⟩)
      have hlt := hG x (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxT, hxBot⟩))
      linarith
    · intro y hy
      have hyST := (Finset.mem_filter.mp hy).1
      have hfy := (Finset.mem_filter.mp hy).2
      have hyS : y ∈ S := (Finset.mem_sdiff.mp hyST).1
      rw [P.mem_subBot_iff]; refine ⟨hyS, ?_⟩
      by_contra hlt; push_neg at hlt
      have hyTop : y ∈ P.subTop S k' := Finset.mem_filter.mpr ⟨hyS, hlt⟩
      have hlt' := hG y (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyST, hyTop⟩))
      linarith
  · rw [GoodSub.map_cost]
    refine (GoodSub.ofQueryList_cost_le qTest m_test L P GoodTest).trans ?_
    rw [hlen, ← ENNReal.ofReal_natCast, Nat.cast_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul := mul_le_mul_of_nonneg_left hm_props.2.2.2.le (Nat.cast_nonneg S.card)
    linarith
  · intro i hiS hgap
    set gi := activeGap P S k' hTopNe hBotNe i
    have hprob_i : 1 / 2 + gi - ε ≤ P.p (qTest i).1.1 (qTest i).1.2 ∧
        ∀ f : Fin n → ℕ, i ∉ (mapOut f).1 ∪ (mapOut f).2 → (f i : ℝ) < (m_test : ℝ) * (1 / 2 + 2 * ε) := by
      by_cases hiTop : i ∈ P.subTop S k'
      · have hgi : gi = P.delta i (P.bestOf (P.subBot S k') hBotNe) := by
          dsimp only [gi, activeGap]; rw [if_pos hiTop]
        have hprog := hanc.2.2.2.1 i hiTop (by rwa [← hgi])
        refine ⟨?_, fun f hnot => ?_⟩
        · rw [congrArg Prod.fst (hqTest_inT i hprog.1), congrArg Prod.snd (hqTest_inT i hprog.1), hgi]
          exact hprog.2.2
        · have hnot1 : i ∉ (mapOut f).1 := fun h => hnot (Finset.mem_union_left _ h)
          dsimp only [mapOut] at hnot1
          rw [Finset.mem_filter] at hnot1
          push_neg at hnot1
          exact hnot1 hprog.1
      · have hiBot : i ∈ P.subBot S k' := by
          rw [P.mem_subBot_iff]; refine ⟨hiS, ?_⟩
          by_contra hlt; push_neg at hlt
          exact hiTop (Finset.mem_filter.mpr ⟨hiS, hlt⟩)
        have hgi : gi = P.delta (P.worstOf (P.subTop S k') hTopNe) i := by
          dsimp only [gi, activeGap]; rw [if_neg hiTop]
        have hprog := hanc.2.2.2.2 i hiBot (by rwa [← hgi])
        refine ⟨?_, fun f hnot => ?_⟩
        · rw [congrArg Prod.fst (hqTest_notT i hprog.1), congrArg Prod.snd (hqTest_notT i hprog.1), hgi]
          exact hprog.2.2
        · have hnot2 : i ∉ (mapOut f).2 := fun h => hnot (Finset.mem_union_right _ h)
          dsimp only [mapOut] at hnot2
          rw [Finset.mem_filter] at hnot2
          push_neg at hnot2
          exact hnot2 hprog.1
    have hpull : (Gtest.filter (fun z => i ∉ z.2.1 ∪ z.2.2)).mass =
        (Graw.filter (fun z => i ∉ (mapOut z.2).1 ∪ (mapOut z.2).2)).mass :=
      GoodSub.map_filter_mass mapOut Graw (fun out => i ∉ out.1 ∪ out.2)
    rw [hpull, GoodSub.mass_eq_tsum, tsum_eq_single (L.length * m_test)]
    · let BadI : ℕ → Prop := fun c => (c : ℝ) ≤ (m_test : ℝ) * (P.p (qTest i).1.1 (qTest i).1.2 - (gi - 3 * ε))
      calc (∑' f : Fin n → ℕ, (Graw.filter (fun z => i ∉ (mapOut z.2).1 ∪ (mapOut z.2).2)).val (L.length * m_test, f))
          ≤ ∑' f : Fin n → ℕ, @ite ℝ≥0∞ (BadI (f i)) (Classical.propDecidable _) (queryListPMF P qTest m_test L f) 0 := by
            refine ENNReal.tsum_le_tsum fun f => ?_
            dsimp only [GoodSub.filter, Graw, GoodSub.ofQueryList]
            by_cases h1 : i ∉ (mapOut f).1 ∪ (mapOut f).2
            · rw [if_pos h1]
              have hlt := hprob_i.2 f h1
              have hbad : BadI (f i) := by
                dsimp only [BadI]
                have hm0 : (0 : ℝ) ≤ (m_test : ℝ) := Nat.cast_nonneg _
                have hdiff : 1 / 2 + 2 * ε ≤ P.p (qTest i).1.1 (qTest i).1.2 - (gi - 3 * ε) := by
                  linarith [hprob_i.1]
                nlinarith
              rw [if_pos hbad]
              split_ifs <;> [exact le_rfl; exact zero_le _]
            · rw [if_neg h1]; exact zero_le _
        _ = ∑' c : ℕ, @ite ℝ≥0∞ (BadI c) (Classical.propDecidable _)
              (binomPMF (P.p (qTest i).1.1 (qTest i).1.2) (P.prob_mem _ _ (qTest i).2) m_test c) 0 :=
            queryListPMF_marginal P qTest m_test BadI L hnd i (hmemL i hiS)
        _ ≤ ENNReal.ofReal (Real.exp (-2 * (m_test : ℝ) * (gi - 3 * ε) ^ 2)) :=
            binom_lower_hoeffding _ _ m_test (by linarith : 0 ≤ gi - 3 * ε)
    · intro t ht
      refine ENNReal.tsum_eq_zero.mpr fun f => by simp [GoodSub.filter, Graw, GoodSub.ofQueryList, ht]

-- Core ElimRound (when 2 * k' <= S.card)
def elimRoundCoreProd {n : ℕ} (S : Finset (Fin n)) (k' : ℕ) (ε δ' : ℝ)
    (hk1 : 1 ≤ k') (h2k : 2 * k' ≤ S.card)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2) :
    ProdAlg n (Finset (Fin n) × Finset (Fin n)) :=
  let m_test := elimMTest k' ε δ'
  (pacTopKProd S k' ε (δ' / 4) hk1 h2k hε0 (by linarith) (by linarith) (by linarith)).bind fun T_hat =>
    if hTB : T_hat.Nonempty ∧ (S \ T_hat).Nonempty then
      (pacWorst1 T_hat hTB.1 ε (δ' / 4)).bind fun a_hat =>
        (pacBest1 (S \ T_hat) hTB.2 ε (δ' / 4)).bind fun b_hat =>
          if hab : a_hat ≠ b_hat then
            elimTestAlg S T_hat a_hat b_hat hab m_test ε
          else SeqAlg.pure (∅, ∅)
    else SeqAlg.pure (∅, ∅)

-- Full ElimRound with outcome-reversal symmetry (1 <= k' < S.card)
def elimRoundProd {n : ℕ} (S : Finset (Fin n)) (k' : ℕ) (ε δ' : ℝ)
    (hk1 : 1 ≤ k') (hklt : k' < S.card)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2) :
    ProdAlg n (Finset (Fin n) × Finset (Fin n)) :=
  if hhalf : 2 * k' ≤ S.card then
    elimRoundCoreProd S k' ε δ' hk1 hhalf hε0 hε1 hδ0 hδ1
  else
    ((elimRoundCoreProd S (S.card - k') ε δ' (by omega) (by omega) hε0 hε1 hδ0 hδ1).reverse).map Prod.swap

-- Core ElimRound guarantee (Proposition 6.1 when 2 * k' <= S.card)
lemma elimRoundCore_guarantee {n : ℕ} (P : AdmissibleMatrix n)
    (S : Finset (Fin n)) (k' : ℕ) (hk1 : 1 ≤ k') (h2k : 2 * k' ≤ S.card)
    {ε δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2) :
    let hTopNe : (P.subTop S k').Nonempty := Finset.card_pos.mp (by rw [P.card_subTop (by omega)]; omega)
    let hBotNe : (P.subBot S k').Nonempty := Finset.card_pos.mp (by rw [P.card_subBot (by omega)]; omega)
    ∃ G : GoodSub (elimRoundCoreProd S k' ε δ' hk1 h2k hε0 hε1 hδ0 hδ1).toSeqAlg P,
      1 ≤ G.mass + ENNReal.ofReal ((13 / 16 : ℝ) * δ') ∧
      (∀ q out, G.val (q, out) ≠ 0 → out.1 ⊆ P.subTop S k' ∧ out.2 ⊆ P.subBot S k') ∧
      G.cost ≤ ENNReal.ofReal ((C_round : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ')) ∧
      (∀ i ∈ S, 4 * ε ≤ activeGap P S k' hTopNe hBotNe i →
        (G.filter (fun z => i ∉ z.2.1 ∪ z.2.2)).mass ≤
          ENNReal.ofReal (Real.exp (-2 * (elimMTest k' ε δ' : ℝ) *
            (activeGap P S k' hTopNe hBotNe i - 3 * ε) ^ 2))) := by
  intro hTopNe hBotNe
  set m_test := elimMTest k' ε δ'
  have hklt : k' < S.card := by omega
  have hlog_pos : 0 < Real.log ((k' : ℝ) / δ') := by
    refine Real.log_pos ((one_lt_div hδ0).mpr ?_)
    have hk_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk1
    linarith
  have hlog2_lt : Real.log 2 < Real.log ((k' : ℝ) / δ') := by
    refine Real.log_lt_log (by norm_num) ?_
    rw [lt_div_iff₀ hδ0]
    have hk_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk1
    linarith
  have hlog4_lt : Real.log (4 * (k' : ℝ) / δ') ≤ 3 * Real.log ((k' : ℝ) / δ') := by
    have hkd : 0 < (k' : ℝ) / δ' := div_pos (by exact_mod_cast (show 0 < k' by omega)) hδ0
    have heq : 4 * (k' : ℝ) / δ' = (2 : ℝ) ^ 2 * ((k' : ℝ) / δ') := by ring
    rw [heq, Real.log_mul (by norm_num) hkd.ne', Real.log_pow]; push_cast; linarith
  have hlog4_1_lt : Real.log (1 / (δ' / 4)) ≤ 3 * Real.log ((k' : ℝ) / δ') := by
    have hk_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk1
    have hle : 1 / (δ' / 4) ≤ 4 * (k' : ℝ) / δ' := by
      have h1 : 1 / (δ' / 4) = 4 / δ' := by field_simp [hδ0.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) hδ0.le
    exact le_trans (Real.log_le_log (by positivity) hle) hlog4_lt
  -- Step 2: PACTopK
  obtain ⟨G2, hG2_mass, hG2_cost, hG2_supp⟩ :=
    pacTopK_guarantee P S k' hk1 h2k (ε := ε) (δ := δ' / 4) hε0 (by linarith) (by linarith) (by linarith)
  -- Continuation from T_hat (Steps 3-6)
  let contT : Finset (Fin n) → SeqAlg n (Finset (Fin n) × Finset (Fin n)) := fun T_hat =>
    if hTB : T_hat.Nonempty ∧ (S \ T_hat).Nonempty then
      (pacWorst1 T_hat hTB.1 ε (δ' / 4)).bind fun a_hat =>
        (pacBest1 (S \ T_hat) hTB.2 ε (δ' / 4)).bind fun b_hat =>
          if hab : a_hat ≠ b_hat then
            elimTestAlg S T_hat a_hat b_hat hab m_test ε
          else SeqAlg.pure (∅, ∅)
    else SeqAlg.pure (∅, ∅)
  -- Build GoodSub for Steps 3-6 given any valid PAC top-k' set T_hat
  have hcont_exists : ∀ T_hat : Finset (Fin n), P.IsPACTopK S k' ε T_hat →
      ∃ GT : GoodSub (contT T_hat) P,
        1 ≤ GT.mass + ENNReal.ofReal ((5 / 8 : ℝ) * δ') ∧
        (∀ q out, GT.val (q, out) ≠ 0 → out.1 ⊆ P.subTop S k' ∧ out.2 ⊆ P.subBot S k') ∧
        GT.cost ≤ ENNReal.ofReal (((3 * C_best1 + 15 : ℕ) : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ')) ∧
        (∀ i ∈ S, 4 * ε ≤ activeGap P S k' hTopNe hBotNe i →
          (GT.filter (fun z => i ∉ z.2.1 ∪ z.2.2)).mass ≤
            ENNReal.ofReal (Real.exp (-2 * (m_test : ℝ) *
              (activeGap P S k' hTopNe hBotNe i - 3 * ε) ^ 2))) := by
    intro T_hat hPAC
    have hTne : T_hat.Nonempty := Finset.card_pos.mp (by rw [hPAC.2.1]; omega)
    have hBcard : (S \ T_hat).card = S.card - k' := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPAC.1, hPAC.2.1]
    have hBne : (S \ T_hat).Nonempty := Finset.card_pos.mp (by omega)
    have hTB : T_hat.Nonempty ∧ (S \ T_hat).Nonempty := ⟨hTne, hBne⟩
    have hcont_eq : contT T_hat =
        (pacWorst1 T_hat hTne ε (δ' / 4)).bind fun a_hat =>
          (pacBest1 (S \ T_hat) hBne ε (δ' / 4)).bind fun b_hat =>
            if hab : a_hat ≠ b_hat then
              elimTestAlg S T_hat a_hat b_hat hab m_test ε
            else SeqAlg.pure (∅, ∅) := by
      dsimp only [contT]; rw [dif_pos hTB]
    rw [hcont_eq]
    obtain ⟨Ga, hGa_mass, hGa_supp, _, hGa_cost⟩ :=
      pacWorst1_guarantee P T_hat hTne (ε := ε) (δ := δ' / 4) hε0 (by linarith) (by linarith) (by linarith)
    obtain ⟨Gb, hGb_mass, hGb_supp, _, hGb_cost⟩ :=
      pacBest1_guarantee P (S \ T_hat) hBne (ε := ε) (δ := δ' / 4) hε0 (by linarith) (by linarith) (by linarith)
    -- Bind Ga, Gb, and elimTestAlg_goodSub
    let Fb : (a_hat b_hat : Fin n) →
        GoodSub (if hab : a_hat ≠ b_hat then elimTestAlg S T_hat a_hat b_hat hab m_test ε else SeqAlg.pure (∅, ∅)) P :=
      fun a_hat b_hat =>
        if hcond : a_hat ∈ T_hat ∧ b_hat ∈ S \ T_hat ∧
            P.delta a_hat (P.worstOf T_hat hTne) ≤ ε ∧
            P.delta (P.bestOf (S \ T_hat) hBne) b_hat ≤ ε then
          have hab : a_hat ≠ b_hat := fun h => (Finset.mem_sdiff.mp hcond.2.1).2 (h ▸ hcond.1)
          (elimTestAlg_goodSub P S T_hat k' hk1 hklt hε0 hε1 hδ0 hδ1 hPAC hTne hBne hTopNe hBotNe
            hab hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose.ofHaltEq
            (fun q out => by rw [dif_pos hab])
        else GoodSub.full _ P
    let Fa : (a_hat : Fin n) → GoodSub ((pacBest1 (S \ T_hat) hBne ε (δ' / 4)).bind fun b_hat =>
        if hab : a_hat ≠ b_hat then elimTestAlg S T_hat a_hat b_hat hab m_test ε else SeqAlg.pure (∅, ∅)) P :=
      fun a_hat => Gb.bind (Fb a_hat)
    let GT := Ga.bind Fa
    have hFb_spec : ∀ q₁ a_hat q₂ b_hat, Ga.val (q₁, a_hat) ≠ 0 → Gb.val (q₂, b_hat) ≠ 0 →
        1 ≤ (Fb a_hat b_hat).mass + ENNReal.ofReal (δ' / 8) ∧
        (∀ q out, (Fb a_hat b_hat).val (q, out) ≠ 0 → out.1 ⊆ P.subTop S k' ∧ out.2 ⊆ P.subBot S k') ∧
        (Fb a_hat b_hat).cost ≤ ENNReal.ofReal (15 * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ')) ∧
        (∀ i ∈ S, 4 * ε ≤ activeGap P S k' hTopNe hBotNe i →
          ((Fb a_hat b_hat).filter (fun z => i ∉ z.2.1 ∪ z.2.2)).mass ≤
            ENNReal.ofReal (Real.exp (-2 * (m_test : ℝ) *
              (activeGap P S k' hTopNe hBotNe i - 3 * ε) ^ 2))) := by
      intro q₁ a_hat q₂ b_hat ha_ne hb_ne
      obtain ⟨ha_mem, ha_eps⟩ := hGa_supp q₁ a_hat ha_ne
      obtain ⟨hb_mem, hb_eps⟩ := hGb_supp q₂ b_hat hb_ne
      have hcond : a_hat ∈ T_hat ∧ b_hat ∈ S \ T_hat ∧
          P.delta a_hat (P.worstOf T_hat hTne) ≤ ε ∧
          P.delta (P.bestOf (S \ T_hat) hBne) b_hat ≤ ε := ⟨ha_mem, hb_mem, ha_eps, hb_eps⟩
      have hab : a_hat ≠ b_hat := fun h => (Finset.mem_sdiff.mp hb_mem).2 (h ▸ ha_mem)
      have hFeq : Fb a_hat b_hat =
          (elimTestAlg_goodSub P S T_hat k' hk1 hklt hε0 hε1 hδ0 hδ1 hPAC hTne hBne hTopNe hBotNe
            hab ha_mem hb_mem ha_eps hb_eps).choose.ofHaltEq
            (fun q out => by rw [dif_pos hab]) := by
        dsimp only [Fb]; rw [dif_pos hcond]
      rw [hFeq]
      exact (elimTestAlg_goodSub P S T_hat k' hk1 hklt hε0 hε1 hδ0 hδ1 hPAC hTne hBne hTopNe hBotNe
        hab ha_mem hb_mem ha_eps hb_eps).choose_spec
    have hFa_spec : ∀ q₁ a_hat, Ga.val (q₁, a_hat) ≠ 0 →
        1 ≤ (Fa a_hat).mass + ENNReal.ofReal ((3 / 8 : ℝ) * δ') ∧
        (∀ q out, (Fa a_hat).val (q, out) ≠ 0 → out.1 ⊆ P.subTop S k' ∧ out.2 ⊆ P.subBot S k') ∧
        (Fa a_hat).cost ≤ ENNReal.ofReal ((C_best1 : ℝ) * (((S \ T_hat).card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 *
            Real.log (1 / (δ' / 4)) + 15 * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ')) ∧
        (∀ i ∈ S, 4 * ε ≤ activeGap P S k' hTopNe hBotNe i →
          ((Fa a_hat).filter (fun z => i ∉ z.2.1 ∪ z.2.2)).mass ≤
            ENNReal.ofReal (Real.exp (-2 * (m_test : ℝ) *
              (activeGap P S k' hTopNe hBotNe i - 3 * ε) ^ 2))) := by
      intro q₁ a_hat ha_ne
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hm := GoodSub.bind_mass_ge Gb (Fb a_hat) hGb_mass (δ₂ := ENNReal.ofReal (δ' / 8))
          (fun q₂ b_hat hb_ne => (hFb_spec q₁ a_hat q₂ b_hat ha_ne hb_ne).1)
        have hadd : ENNReal.ofReal (δ' / 4) + ENNReal.ofReal (δ' / 8) = ENNReal.ofReal ((3 / 8 : ℝ) * δ') := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
        rwa [hadd] at hm
      · intro q out hne
        obtain ⟨q₂, b_hat, _, hb_ne, hfb⟩ := GoodSub.bind_support Gb (Fb a_hat) hne
        exact (hFb_spec q₁ a_hat q₂ b_hat ha_ne hb_ne).2.1 (q - q₂) out hfb
      · have hc := GoodSub.bind_cost_le_const Gb (Fb a_hat)
          (fun q₂ b_hat hb_ne => (hFb_spec q₁ a_hat q₂ b_hat ha_ne hb_ne).2.2.1)
        refine hc.trans ((add_le_add_right hGb_cost _).trans ?_)
        have hnn1 : 0 ≤ (C_best1 : ℝ) * (((S \ T_hat).card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / (δ' / 4)) := by
          have hlp : 0 < Real.log (1 / (δ' / 4)) := Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
          exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)) hlp.le
        have hnn2 : 0 ≤ 15 * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ') :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)) hlog_pos.le
        rw [← ENNReal.ofReal_add hnn1 hnn2]
      · intro i hiS hgap
        exact GoodSub.bind_filter_mass_le Gb (Fb a_hat) (fun out => i ∉ out.1 ∪ out.2)
          (fun q₂ b_hat hb_ne => (hFb_spec q₁ a_hat q₂ b_hat ha_ne hb_ne).2.2.2 i hiS hgap)
    refine ⟨GT, ?_, ?_, ?_, ?_⟩
    · have hm := GoodSub.bind_mass_ge Ga Fa hGa_mass (δ₂ := ENNReal.ofReal ((3 / 8 : ℝ) * δ'))
        (fun q₁ a_hat ha_ne => (hFa_spec q₁ a_hat ha_ne).1)
      have hadd : ENNReal.ofReal (δ' / 4) + ENNReal.ofReal ((3 / 8 : ℝ) * δ') =
          ENNReal.ofReal ((5 / 8 : ℝ) * δ') := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      rwa [hadd] at hm
    · intro q out hne
      obtain ⟨q₁, a_hat, _, ha_ne, hfa⟩ := GoodSub.bind_support Ga Fa hne
      exact (hFa_spec q₁ a_hat ha_ne).2.1 (q - q₁) out hfa
    · have hc := GoodSub.bind_cost_le_const Ga Fa (fun q₁ a_hat ha_ne => (hFa_spec q₁ a_hat ha_ne).2.2.1)
      refine hc.trans ((add_le_add_right hGa_cost _).trans ?_)
      have hlp : 0 < Real.log (1 / (δ' / 4)) := Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
      have hnnA : 0 ≤ (C_best1 : ℝ) * ((T_hat.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / (δ' / 4)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)) hlp.le
      have hnnB : 0 ≤ (C_best1 : ℝ) * (((S \ T_hat).card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / (δ' / 4)) +
          15 * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ') :=
        add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)) hlp.le)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)) hlog_pos.le)
      rw [← ENNReal.ofReal_add hnnA hnnB]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcards : ((T_hat.card - 1 : ℕ) : ℝ) + (((S \ T_hat).card - 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by
        have hnat : (T_hat.card - 1) + ((S \ T_hat).card - 1) ≤ S.card := by
          rw [hPAC.2.1, hBcard]; omega
        exact_mod_cast hnat
      have hterm1 : (C_best1 : ℝ) * ((T_hat.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / (δ' / 4)) +
          (C_best1 : ℝ) * (((S \ T_hat).card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / (δ' / 4)) ≤
          3 * (C_best1 : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ') := by
        have hfac : (C_best1 : ℝ) * ((T_hat.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / (δ' / 4)) +
            (C_best1 : ℝ) * (((S \ T_hat).card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / (δ' / 4)) =
            (C_best1 : ℝ) * (((T_hat.card - 1 : ℕ) : ℝ) + (((S \ T_hat).card - 1 : ℕ) : ℝ)) *
              ε⁻¹ ^ 2 * Real.log (1 / (δ' / 4)) := by ring
        rw [hfac]
        have h1 : (C_best1 : ℝ) * (((T_hat.card - 1 : ℕ) : ℝ) + (((S \ T_hat).card - 1 : ℕ) : ℝ)) *
            ε⁻¹ ^ 2 * Real.log (1 / (δ' / 4)) ≤
            (C_best1 : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / (δ' / 4)) := by
          have ha1 : (C_best1 : ℝ) * (((T_hat.card - 1 : ℕ) : ℝ) + (((S \ T_hat).card - 1 : ℕ) : ℝ)) ≤
              (C_best1 : ℝ) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left hcards (Nat.cast_nonneg _)
          have ha2 := mul_le_mul_of_nonneg_right ha1 (sq_nonneg ε⁻¹)
          exact mul_le_mul_of_nonneg_right ha2 hlp.le
        have h2 : (C_best1 : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / (δ' / 4)) ≤
            (C_best1 : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * (3 * Real.log ((k' : ℝ) / δ')) :=
          mul_le_mul_of_nonneg_left hlog4_1_lt
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
        linarith
      push_cast; linarith
    · intro i hiS hgap
      exact GoodSub.bind_filter_mass_le Ga Fa (fun out => i ∉ out.1 ∪ out.2)
        (fun q₁ a_hat ha_ne => (hFa_spec q₁ a_hat ha_ne).2.2.2 i hiS hgap)
  -- Bind Step 2 (G2) with Steps 3-6 (contT)
  let Fcont : ∀ T_hat : Finset (Fin n), GoodSub (contT T_hat) P := fun T_hat =>
    if hPAC : P.IsPACTopK S k' ε T_hat then
      (hcont_exists T_hat hPAC).choose
    else GoodSub.full _ P
  have hFcont_spec : ∀ q₁ T_hat, G2.val (q₁, T_hat) ≠ 0 →
      1 ≤ (Fcont T_hat).mass + ENNReal.ofReal ((5 / 8 : ℝ) * δ') ∧
      (∀ q out, (Fcont T_hat).val (q, out) ≠ 0 → out.1 ⊆ P.subTop S k' ∧ out.2 ⊆ P.subBot S k') ∧
      (Fcont T_hat).cost ≤ ENNReal.ofReal (((3 * C_best1 + 15 : ℕ) : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 *
          Real.log ((k' : ℝ) / δ')) ∧
      (∀ i ∈ S, 4 * ε ≤ activeGap P S k' hTopNe hBotNe i →
        ((Fcont T_hat).filter (fun z => i ∉ z.2.1 ∪ z.2.2)).mass ≤
          ENNReal.ofReal (Real.exp (-2 * (m_test : ℝ) *
            (activeGap P S k' hTopNe hBotNe i - 3 * ε) ^ 2))) := by
    intro q₁ T_hat hne
    have hPAC := hG2_supp q₁ T_hat hne
    have hFeq : Fcont T_hat = (hcont_exists T_hat hPAC).choose := by
      dsimp only [Fcont]; rw [dif_pos hPAC]
    rw [hFeq]
    exact (hcont_exists T_hat hPAC).choose_spec
  let Gbind := G2.bind Fcont
  have hEqProd : ∀ q out,
      haltProb ((pacTopKProd S k' ε (δ' / 4) hk1 h2k hε0 (by linarith) (by linarith) (by linarith)).toSeqAlg.bind contT) P q out =
      haltProb (elimRoundCoreProd S k' ε δ' hk1 h2k hε0 hε1 hδ0 hδ1).toSeqAlg P q out :=
    fun q out => (haltProb_prodAlg_bind _ contT P q out).symm
  refine ⟨Gbind.ofHaltEq hEqProd, ?_, ?_, ?_, ?_⟩
  · have hm := GoodSub.bind_mass_ge G2 Fcont hG2_mass (δ₂ := ENNReal.ofReal ((5 / 8 : ℝ) * δ'))
      (fun q₁ T_hat hne => (hFcont_spec q₁ T_hat hne).1)
    have hadd : ENNReal.ofReal ((3 / 4 : ℝ) * (δ' / 4)) + ENNReal.ofReal ((5 / 8 : ℝ) * δ') =
        ENNReal.ofReal ((13 / 16 : ℝ) * δ') := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    rwa [hadd] at hm
  · intro q out hne
    obtain ⟨q₁, T_hat, _, hG2ne, hFne⟩ := GoodSub.bind_support G2 Fcont hne
    exact (hFcont_spec q₁ T_hat hG2ne).2.1 (q - q₁) out hFne
  · have hc := GoodSub.bind_cost_le_const G2 Fcont (fun q₁ T_hat hne => (hFcont_spec q₁ T_hat hne).2.2.1)
    have hG2_cost' : G2.cost ≤ ENNReal.ofReal (3 * (C_topk : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ')) := by
      refine hG2_cost.trans (ENNReal.ofReal_le_ofReal ?_)
      have hdiv : (k' : ℝ) / (δ' / 4) = 4 * (k' : ℝ) / δ' := by field_simp [hδ0.ne']
      rw [hdiv]
      have hmul := mul_le_mul_of_nonneg_left hlog4_lt
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg C_topk) (Nat.cast_nonneg S.card)) (sq_nonneg ε⁻¹))
      linarith
    refine hc.trans ((add_le_add_right hG2_cost' _).trans ?_)
    have hnn1 : 0 ≤ 3 * (C_topk : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ') :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (sq_nonneg _)) hlog_pos.le
    have hnn2 : 0 ≤ ((3 * C_best1 + 15 : ℕ) : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ') :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)) hlog_pos.le
    rw [← ENNReal.ofReal_add hnn1 hnn2]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    unfold C_round; push_cast; ring
  · intro i hiS hgap
    exact GoodSub.bind_filter_mass_le G2 Fcont (fun out => i ∉ out.1 ∪ out.2)
      (fun q₁ T_hat hne => (hFcont_spec q₁ T_hat hne).2.2.2 i hiS hgap)

-- Proposition 6.1: Full Guarantee for ElimRound (both flip = false and flip = true)
theorem elimRound_guarantee {n : ℕ} (P : AdmissibleMatrix n)
    (S : Finset (Fin n)) (k' : ℕ) (hk1 : 1 ≤ k') (hklt : k' < S.card)
    {ε δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2) :
    let k_tilde := min k' (S.card - k')
    let hTopNe : (P.subTop S k').Nonempty := Finset.card_pos.mp (by rw [P.card_subTop (by omega)]; omega)
    let hBotNe : (P.subBot S k').Nonempty := Finset.card_pos.mp (by rw [P.card_subBot (by omega)]; omega)
    ∃ G : GoodSub (elimRoundProd S k' ε δ' hk1 hklt hε0 hε1 hδ0 hδ1).toSeqAlg P,
      1 ≤ G.mass + ENNReal.ofReal ((13 / 16 : ℝ) * δ') ∧
      (∀ q out, G.val (q, out) ≠ 0 → out.1 ⊆ P.subTop S k' ∧ out.2 ⊆ P.subBot S k') ∧
      G.cost ≤ ENNReal.ofReal ((C_round : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k_tilde : ℝ) / δ')) ∧
      (∀ i ∈ S, 4 * ε ≤ activeGap P S k' hTopNe hBotNe i →
        (G.filter (fun z => i ∉ z.2.1 ∪ z.2.2)).mass ≤
          ENNReal.ofReal (Real.exp (-2 * (elimMTest k_tilde ε δ' : ℝ) *
            (activeGap P S k' hTopNe hBotNe i - 3 * ε) ^ 2))) := by
  intro k_tilde hTopNe hBotNe
  by_cases hhalf : 2 * k' ≤ S.card
  · have hdef : elimRoundProd S k' ε δ' hk1 hklt hε0 hε1 hδ0 hδ1 =
        elimRoundCoreProd S k' ε δ' hk1 hhalf hε0 hε1 hδ0 hδ1 := by
      dsimp only [elimRoundProd]; rw [dif_pos hhalf]
    rw [hdef]
    have hkt : k_tilde = k' := min_eq_left (by omega)
    simp_rw [hkt]
    exact elimRoundCore_guarantee P S k' hk1 hhalf hε0 hε1 hδ0 hδ1
  · have hdef : elimRoundProd S k' ε δ' hk1 hklt hε0 hε1 hδ0 hδ1 =
        ((elimRoundCoreProd S (S.card - k') ε δ' (by omega) (by omega) hε0 hε1 hδ0 hδ1).reverse).map Prod.swap := by
      dsimp only [elimRoundProd]; rw [dif_neg hhalf]
    rw [hdef]
    have hkt : k_tilde = S.card - k' := min_eq_right (by omega)
    simp_rw [hkt]
    have hTop_rev : P.rev.subTop S (S.card - k') = P.subBot S k' := P.subTop_rev (le_of_lt hklt)
    have hBot_rev : P.rev.subBot S (S.card - k') = P.subTop S k' := P.subBot_rev (le_of_lt hklt)
    obtain ⟨Gcore, hmass, hsupp, hcost, hprog⟩ :=
      elimRoundCore_guarantee P.rev S (S.card - k') (by omega) (by omega) hε0 hε1 hδ0 hδ1
    let Grev := Gcore.reverse
    let Gmap := Grev.map Prod.swap
    have hEq : ∀ q out,
        haltProb (((elimRoundCoreProd S (S.card - k') ε δ' (by omega) (by omega) hε0 hε1 hδ0 hδ1).toSeqAlg.reverse).map Prod.swap) P q out =
        haltProb (((elimRoundCoreProd S (S.card - k') ε δ' (by omega) (by omega) hε0 hε1 hδ0 hδ1).reverse).map Prod.swap).toSeqAlg P q out := by
      intro q out
      dsimp only [ProdAlg.map, SeqAlg.map]
      rw [haltProb_prodAlg_bind, haltProb_bind, haltProb_bind]
      refine Finset.sum_congr rfl fun t₁ _ => tsum_congr fun a => ?_
      rw [haltProb_prodAlg_reverse, haltProb_reverse]
    refine ⟨Gmap.ofHaltEq hEq, ?_, ?_, ?_, ?_⟩
    · rw [GoodSub.ofHaltEq_mass, GoodSub.map_mass, GoodSub.reverse_mass]
      exact hmass
    · intro q out hne
      obtain ⟨out0, hrev_ne, rfl⟩ := GoodSub.map_support Prod.swap Grev hne
      obtain ⟨h1, h2⟩ := hsupp q out0 hrev_ne
      rw [hTop_rev] at h1; rw [hBot_rev] at h2
      exact ⟨h2, h1⟩
    · rw [GoodSub.ofHaltEq_cost, GoodSub.map_cost, GoodSub.reverse_cost]
      exact hcost
    · intro i hiS hgap
      have hRevTopNe : (P.rev.subTop S (S.card - k')).Nonempty :=
        Finset.card_pos.mp (by rw [P.rev.card_subTop (by omega)]; omega)
      have hRevBotNe : (P.rev.subBot S (S.card - k')).Nonempty :=
        Finset.card_pos.mp (by rw [P.rev.card_subBot (by omega)]; omega)
      have hgap_eq := activeGap_rev P S k' hk1 hklt hTopNe hBotNe hRevTopNe hRevBotNe hiS
      have hfilt_eq : ((Gmap.ofHaltEq hEq).filter (fun z => i ∉ z.2.1 ∪ z.2.2)).mass =
          (Gcore.filter (fun z => i ∉ z.2.1 ∪ z.2.2)).mass := by
        change (Gmap.filter (fun z => i ∉ z.2.1 ∪ z.2.2)).mass = _
        rw [GoodSub.map_filter_mass Prod.swap Grev (fun out => i ∉ out.1 ∪ out.2)]
        unfold GoodSub.mass GoodSub.filter
        refine tsum_congr fun z => ?_
        have hiff : (i ∉ (Prod.swap z.2).1 ∪ (Prod.swap z.2).2) ↔ (i ∉ z.2.1 ∪ z.2.2) := by
          simp [Finset.union_comm]
        dsimp only [Grev, GoodSub.reverse]
        by_cases hQ : i ∉ z.2.1 ∪ z.2.2
        · rw [if_pos (hiff.mpr hQ), if_pos hQ]
        · rw [if_neg (fun h => hQ (hiff.mp h)), if_neg hQ]
      rw [hfilt_eq, ← hgap_eq]
      exact hprog i hiS (by rwa [hgap_eq])

end

end FrontierRL.ShortlistCost592

namespace FrontierRL.ShortlistCost592

open scoped Classical BigOperators ENNReal
open MeasureTheory Finset

noncomputable section

-- ============================================================================
-- Section 9: General Loop and Helper Lemmas for Stage 4
-- ============================================================================

lemma ennreal_tsum_split (f : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑' r : ℕ, f r) = (∑ r ∈ Finset.range N, f r) + ∑' t : ℕ, f (N + t) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc, ih]
    congr 1
    rw [ennreal_tsum_nat_succ (fun t => f (N + t))]
    simp only [Nat.add_zero]
    congr 1
    refine tsum_congr fun t => ?_
    congr 1
    omega

lemma haltProb_prodAlg_map {n : ℕ} {α β : Type} (g : α → β) (B : ProdAlg n α)
    (P : AdmissibleMatrix n) (t : ℕ) (b : β) :
    haltProb (B.map g).toSeqAlg P t b = haltProb (B.toSeqAlg.map g) P t b := by
  dsimp only [ProdAlg.map, SeqAlg.map]
  rw [haltProb_prodAlg_bind, haltProb_bind]

lemma goodLoopRun_succ_filter_sum {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P)
    (Q : σ → Prop) (r : ℕ) :
    (∑' t : ℕ, ∑' s' : σ, if Q s' then GoodSub.goodLoopRun done body s₀ stepG (r + 1) t s' else 0) =
      ∑' t₁ : ℕ, ∑' s : σ,
        if done s = none then
          GoodSub.goodLoopRun done body s₀ stepG r t₁ s *
            ((stepG s).filter (fun z => Q z.2)).mass
        else 0 := by
  have h1 : ∀ t : ℕ,
      (∑' s' : σ, if Q s' then GoodSub.goodLoopRun done body s₀ stepG (r + 1) t s' else 0) =
      ∑ t₁ ∈ Finset.range (t + 1), ∑' s' : σ, ∑' s : σ,
        if Q s' then
          (if done s = none then
            GoodSub.goodLoopRun done body s₀ stepG r t₁ s * (stepG s).val (t - t₁, s')
           else 0)
        else 0 := by
    intro t
    have hinner : ∀ s' : σ,
        (if Q s' then GoodSub.goodLoopRun done body s₀ stepG (r + 1) t s' else 0) =
        ∑ t₁ ∈ Finset.range (t + 1), ∑' s : σ,
          if Q s' then
            (if done s = none then
              GoodSub.goodLoopRun done body s₀ stepG r t₁ s * (stepG s).val (t - t₁, s')
             else 0)
          else 0 := by
      intro s'
      by_cases hQ : Q s'
      · simp only [hQ, ↓reduceIte, GoodSub.goodLoopRun]
      · simp [hQ]
    simp_rw [hinner]
    exact ennreal_tsum_finsetSum _ _
  simp_rw [h1]
  rw [ennreal_tsum_antidiag (fun t₁ t₂ => ∑' s' : σ, ∑' s : σ,
    if Q s' then
      (if done s = none then
        GoodSub.goodLoopRun done body s₀ stepG r t₁ s * (stepG s).val (t₂, s')
       else 0)
    else 0)]
  refine tsum_congr fun t₁ => ?_
  have hswap :
      (∑' t₂ : ℕ, ∑' s' : σ, ∑' s : σ,
        if Q s' then
          (if done s = none then
            GoodSub.goodLoopRun done body s₀ stepG r t₁ s * (stepG s).val (t₂, s')
           else 0)
        else 0) =
      ∑' s : σ, ∑' t₂ : ℕ, ∑' s' : σ,
        if Q s' then
          (if done s = none then
            GoodSub.goodLoopRun done body s₀ stepG r t₁ s * (stepG s).val (t₂, s')
           else 0)
        else 0 := by
    conv_lhs => arg 1; ext t₂; rw [ENNReal.tsum_comm]
    rw [ENNReal.tsum_comm]
  rw [hswap]
  refine tsum_congr fun s => ?_
  by_cases hd : done s = none
  · simp only [hd, ↓reduceIte, GoodSub.mass_eq_tsum, GoodSub.filter]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun t₂ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun s' => by by_cases hQ : Q s' <;> simp [hQ]
  · simp [hd]

lemma goodLoopRun_total_le_one {n : ℕ} {σ α : Type}
    (done : σ → Option α) (body : (s : σ) → ProdAlg n σ) (s₀ : σ)
    {P : AdmissibleMatrix n} (stepG : ∀ s : σ, GoodSub (body s).toSeqAlg P) :
    ∀ r : ℕ, (∑' t : ℕ, ∑' s : σ, GoodSub.goodLoopRun done body s₀ stepG r t s) ≤ 1
  | 0 => by
    rw [tsum_eq_single 0]
    · rw [tsum_eq_single s₀]
      · simp [GoodSub.goodLoopRun]
      · intro s hne; simp [GoodSub.goodLoopRun, hne]
    · intro t ht
      exact ENNReal.tsum_eq_zero.mpr fun s => by simp [GoodSub.goodLoopRun, ht]
  | r + 1 => by
    have heq := goodLoopRun_succ_filter_sum done body s₀ stepG (fun _ => True) r
    simp only [↓reduceIte] at heq
    rw [heq]
    calc (∑' t₁ : ℕ, ∑' s : σ,
            if done s = none then
              GoodSub.goodLoopRun done body s₀ stepG r t₁ s *
                ((stepG s).filter (fun _ => True)).mass
            else 0)
        ≤ ∑' t₁ : ℕ, ∑' s : σ, GoodSub.goodLoopRun done body s₀ stepG r t₁ s := by
          refine ENNReal.tsum_le_tsum fun t₁ => ENNReal.tsum_le_tsum fun s => ?_
          split_ifs
          · calc GoodSub.goodLoopRun done body s₀ stepG r t₁ s *
                    ((stepG s).filter (fun _ => True)).mass
                ≤ GoodSub.goodLoopRun done body s₀ stepG r t₁ s * 1 :=
                  mul_le_mul_left' ((stepG s).filter (fun _ => True)).mass_le_one _
              _ = GoodSub.goodLoopRun done body s₀ stepG r t₁ s := mul_one _
          · exact zero_le _
      _ ≤ 1 := goodLoopRun_total_le_one done body s₀ stepG r

-- ============================================================================
-- Section 10: Layer 4 -- Base Algorithm A and Theorem 6.2
-- ============================================================================

def C_0 : ℕ := 448 * C_round

lemma C_0_eq : C_0 = 132175860096 := by
  unfold C_0 C_round C_topk C_A C_B C_best1; norm_num

lemma C_0_ge_one : (1 : ℝ) ≤ (C_0 : ℝ) := by
  rw [C_0_eq]; norm_num

lemma C_0_pos : (0 : ℝ) < (C_0 : ℝ) := by
  linarith [C_0_ge_one]

structure BaseState (n : ℕ) where
  round : ℕ
  acc : Finset (Fin n)
  rej : Finset (Fin n)

def baseActiveSet {n : ℕ} (s : BaseState n) : Finset (Fin n) :=
  Finset.univ \ (s.acc ∪ s.rej)

def baseEps (r : ℕ) : ℝ := ((2 : ℝ) ^ (r + 2))⁻¹

def baseDelta (δ' : ℝ) (r : ℕ) : ℝ := δ' / (2 * ((r + 1 : ℕ) : ℝ) ^ 2)

lemma baseEps_pos (r : ℕ) : 0 < baseEps r := by
  unfold baseEps; positivity

lemma baseEps_le_quarter (r : ℕ) : baseEps r ≤ 1 / 4 := by
  unfold baseEps
  rw [one_div]
  refine inv_anti₀ (by norm_num : (0 : ℝ) < 4) ?_
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ (r + 2) = 4 * (2 : ℝ) ^ r := by ring
  linarith

lemma baseDelta_pos {δ' : ℝ} (hδ0 : 0 < δ') (r : ℕ) : 0 < baseDelta δ' r := by
  unfold baseDelta; positivity

lemma baseDelta_lt_quarter {δ' : ℝ} (hδ1 : δ' < 1 / 2) (r : ℕ) : baseDelta δ' r < 1 / 4 := by
  unfold baseDelta
  have hden : (2 : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 := by
    have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    nlinarith
  have hden_pos : (0 : ℝ) < 2 * ((r + 1 : ℕ) : ℝ) ^ 2 := by linarith
  rw [div_lt_iff₀ hden_pos]
  linarith

def baseDone {n : ℕ} (k : ℕ) (s : BaseState n) : Option (Finset (Fin n)) :=
  let S := baseActiveSet s
  if k < s.acc.card then
    some (Finset.univ.filter (fun i : Fin n => i.val < k))
  else if k = s.acc.card then
    some s.acc
  else if S.card < k - s.acc.card then
    some (Finset.univ.filter (fun i : Fin n => i.val < k))
  else if k - s.acc.card = S.card then
    some (s.acc ∪ S)
  else
    none

lemma baseDone_eq_none_iff {n : ℕ} (k : ℕ) (s : BaseState n) :
    baseDone k s = none ↔ s.acc.card < k ∧ k - s.acc.card < (baseActiveSet s).card := by
  unfold baseDone
  by_cases h1 : k < s.acc.card
  · simp [h1]; omega
  · by_cases h2 : k = s.acc.card
    · simp [h2]
    · by_cases h3 : (baseActiveSet s).card < k - s.acc.card
      · simp [h1, h2, h3]; omega
      · by_cases h4 : k - s.acc.card = (baseActiveSet s).card
        · simp [h1, h2, h4]
        · simp only [h1, h2, h3, h4, ↓reduceIte, true_iff]
          omega

def baseDummyProd {n : ℕ} (hn : 2 ≤ n) (s : BaseState n) : ProdAlg n (BaseState n) :=
  ProdAlg.ofSeqStep (PMF.pure ())
    (fun _ => ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by
      intro h; have := congrArg Fin.val h; norm_num at this⟩)
    (fun _ _ => SeqAlg.pure s)

def baseBody {n : ℕ} (k : ℕ) (δ' : ℝ) (hn : 2 ≤ n) (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2)
    (s : BaseState n) : ProdAlg n (BaseState n) :=
  if hactive : s.acc.card < k ∧ k - s.acc.card < (baseActiveSet s).card then
    (elimRoundProd (baseActiveSet s) (k - s.acc.card) (baseEps s.round) (baseDelta δ' s.round)
      (by omega) hactive.2
      (baseEps_pos s.round) (baseEps_le_quarter s.round)
      (baseDelta_pos hδ0 s.round) (lt_trans (baseDelta_lt_quarter hδ1 s.round) (by norm_num))).map
      (fun out => ⟨s.round + 1, s.acc ∪ out.1, s.rej ∪ out.2⟩)
  else
    baseDummyProd hn s

def baseInit (n : ℕ) : BaseState n := ⟨0, ∅, ∅⟩

lemma baseDone_init {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    baseDone k (baseInit n) = none := by
  rw [baseDone_eq_none_iff]
  have hS : baseActiveSet (baseInit n) = Finset.univ := by
    simp [baseActiveSet, baseInit]
  rw [hS, Finset.card_univ, Fintype.card_fin]
  simp [baseInit]; omega

def baseAlgoProd (n k : ℕ) (δ' : ℝ) (hn : 2 ≤ n) (_hk1 : 1 ≤ k) (_h2k : 2 * k ≤ n)
    (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2) : ProdAlg n (Finset (Fin n)) :=
  ProdAlg.whileLoopActive (baseDone k) (baseBody k δ' hn hδ0 hδ1) (baseInit n)

-- Per-item series arithmetic for Theorem 6.2(3)
lemma base_item_series_bound {k : ℕ} {g δ' : ℝ}
    (hk1 : 1 ≤ k) (hg0 : 0 < g) (hg1 : g ≤ 1 / 2) (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2)
    (q : ℕ → ℝ≥0∞)
    (hq_le1 : ∀ r : ℕ, q r ≤ 1)
    (r_i : ℕ) (hr_def : r_i = Nat.ceil (Real.log (2 / g) / Real.log 2))
    (hq_tail : ∀ t : ℕ, q (r_i + t) ≤ ENNReal.ofReal ((16 : ℝ)⁻¹ ^ (t + 1))) :
    (∑' r : ℕ, ENNReal.ofReal ((baseEps r)⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' r)) * q r) ≤
      ENNReal.ofReal (448 * g⁻¹ ^ 2 *
        (Real.log ((k : ℝ) / δ') + Real.log (Real.log (Real.exp (Real.exp 1) / g)))) := by
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D' := Real.log ((k : ℝ) / δ')
  set Li := Real.log (Real.log (Real.exp (Real.exp 1) / g))
  have hD'_gt_log2 : Real.log 2 < D' := by
    refine Real.log_lt_log (by norm_num) ?_
    rw [lt_div_iff₀ hδ0]; linarith
  have hD'_pos : 0 < D' := lt_trans hlog2_pos hD'_gt_log2
  have hlog_eg_ge : Real.exp 1 + Real.log 2 ≤ Real.log (Real.exp (Real.exp 1) / g) := by
    have h1 : 2 * Real.exp (Real.exp 1) ≤ Real.exp (Real.exp 1) / g := by
      rw [le_div_iff₀ hg0]; nlinarith [Real.exp_pos (Real.exp 1)]
    have h2 : Real.log (2 * Real.exp (Real.exp 1)) = Real.exp 1 + Real.log 2 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring
    rw [← h2]
    exact Real.log_le_log (by positivity) h1
  have hlog_eg_gt_e : Real.exp 1 < Real.log (Real.exp (Real.exp 1) / g) := by
    linarith [exp_one_gt_256, exp_one_lt_281, log_two_gt_two_thirds]
  have hlog_eg_pos : 0 < Real.log (Real.exp (Real.exp 1) / g) :=
    lt_trans (Real.exp_pos 1) hlog_eg_gt_e
  have hLi_gt1 : 1 < Li := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (Real.log (Real.exp (Real.exp 1) / g)) :=
          Real.log_lt_log (Real.exp_pos 1) hlog_eg_gt_e
  have hri_ge2 : 2 ≤ r_i := by
    have hge2 : (2 : ℝ) ≤ Real.log (2 / g) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have h4 : (2 : ℝ) ^ 2 ≤ 2 / g := by rw [le_div_iff₀ hg0]; norm_num; linarith
      have hl : Real.log ((2 : ℝ) ^ 2) ≤ Real.log (2 / g) := Real.log_le_log (by positivity) h4
      rw [Real.log_pow] at hl; push_cast at hl; linarith
    have hceil : (2 : ℝ) ≤ (r_i : ℝ) := by rw [hr_def]; exact hge2.trans (Nat.le_ceil _)
    exact_mod_cast hceil
  have hri_pos : (0 : ℝ) < (r_i : ℝ) := by exact_mod_cast (show 0 < r_i by omega)
  have hri_lt : (r_i : ℝ) < Real.log (4 / g) / Real.log 2 := by
    have hnn : 0 ≤ Real.log (2 / g) / Real.log 2 := by
      refine div_nonneg (Real.log_nonneg ?_) hlog2_pos.le
      rw [le_div_iff₀ hg0]; linarith
    have h1 : (r_i : ℝ) < Real.log (2 / g) / Real.log 2 + 1 := by
      rw [hr_def]; exact Nat.ceil_lt_add_one hnn
    have h2 : Real.log (2 / g) / Real.log 2 + 1 = Real.log (4 / g) / Real.log 2 := by
      have heq : (4 : ℝ) / g = 2 * (2 / g) := by ring
      rw [heq, Real.log_mul (by norm_num) (div_pos (by norm_num) hg0).ne']
      field_simp [hlog2_pos.ne']
      ring
    linarith
  have h4pow_lt : (4 : ℝ) ^ (r_i + 1) < 64 * g⁻¹ ^ 2 := by
    have hpow2 : (2 : ℝ) ^ r_i < 4 / g := by
      have hlog_lt : (r_i : ℝ) * Real.log 2 < Real.log (4 / g) :=
        (lt_div_iff₀ hlog2_pos).mp hri_lt
      have hexp : Real.exp ((r_i : ℝ) * Real.log 2) < Real.exp (Real.log (4 / g)) :=
        Real.exp_lt_exp.mpr hlog_lt
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (div_pos (by norm_num) hg0)] at hexp
      exact hexp
    have hsq : ((2 : ℝ) ^ r_i) ^ 2 < (4 / g) ^ 2 :=
      pow_lt_pow_left₀ hpow2 (by positivity) (by norm_num)
    have h4eq : (4 : ℝ) ^ (r_i + 1) = 4 * ((2 : ℝ) ^ r_i) ^ 2 := by
      rw [pow_succ', show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 r_i]
    rw [h4eq]
    have h16 : 4 * (4 / g) ^ 2 = 64 * g⁻¹ ^ 2 := by field_simp [hg0.ne']; ring
    linarith
  have hlog_ri_lt : Real.log (r_i : ℝ) < Real.log 2 + Li := by
    have hri_lt2 : (r_i : ℝ) < 2 * Real.log (Real.exp (Real.exp 1) / g) := by
      have hsplit4 : Real.log (4 / g) = 2 * Real.log 2 + Real.log g⁻¹ := by
        have h1 : (4 : ℝ) / g = (2 : ℝ) ^ 2 * g⁻¹ := by field_simp [hg0.ne']; norm_num
        rw [h1, Real.log_mul (by norm_num) (inv_pos.mpr hg0).ne', Real.log_pow]; push_cast; ring
      have hdiv : Real.log (4 / g) / Real.log 2 = 2 + Real.log g⁻¹ / Real.log 2 := by
        rw [hsplit4]; field_simp [hlog2_pos.ne']
      have hlogg_nn : 0 ≤ Real.log g⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hg0]; linarith)
      have hinv_lt : (Real.log 2)⁻¹ < 2 := by
        rw [inv_lt_comm₀ hlog2_pos (by norm_num)]
        linarith [log_two_gt_two_thirds]
      have hmul : Real.log g⁻¹ / Real.log 2 ≤ 2 * Real.log g⁻¹ := by
        rw [div_eq_mul_inv]
        have := mul_le_mul_of_nonneg_left hinv_lt.le hlogg_nn
        linarith
      have hlog_eg_eq : Real.log (Real.exp (Real.exp 1) / g) = Real.exp 1 + Real.log g⁻¹ := by
        rw [div_eq_mul_inv, Real.log_mul (Real.exp_pos _).ne' (inv_pos.mpr hg0).ne', Real.log_exp]
      linarith [exp_one_gt_256]
    calc Real.log (r_i : ℝ)
        < Real.log (2 * Real.log (Real.exp (Real.exp 1) / g)) :=
          Real.log_lt_log hri_pos hri_lt2
      _ = Real.log 2 + Li := Real.log_mul (by norm_num) hlog_eg_pos.ne'
  have heps_sq : ∀ r : ℕ, (baseEps r)⁻¹ ^ 2 = (4 : ℝ) ^ (r + 2) := by
    intro r
    unfold baseEps
    rw [inv_inv, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 (r + 2)]
  have hlog_delta : ∀ r : ℕ,
      Real.log ((k : ℝ) / baseDelta δ' r) = D' + Real.log 2 + 2 * Real.log ((r + 1 : ℕ) : ℝ) := by
    intro r
    unfold baseDelta
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hkd_pos : 0 < (k : ℝ) / δ' := div_pos hk_pos hδ0
    have heq : (k : ℝ) / (δ' / (2 * ((r + 1 : ℕ) : ℝ) ^ 2)) =
        ((k : ℝ) / δ') * (2 * ((r + 1 : ℕ) : ℝ) ^ 2) := by
      field_simp [hδ0.ne', hr1_pos.ne']
    rw [heq, Real.log_mul hkd_pos.ne' (by positivity),
      Real.log_mul (by norm_num) (pow_ne_zero 2 hr1_pos.ne'), Real.log_pow]
    push_cast; ring
  have hterm_nn : ∀ r : ℕ, 0 ≤ (baseEps r)⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' r) := by
    intro r
    rw [heps_sq, hlog_delta]
    have hlr : 0 ≤ Real.log ((r + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos r)
    exact mul_nonneg (by positivity) (by linarith)
  rw [ennreal_tsum_split _ r_i]
  -- Head sum: r in range r_i
  have hhead : (∑ r ∈ Finset.range r_i,
        ENNReal.ofReal ((baseEps r)⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' r)) * q r) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * (4 : ℝ) ^ (r_i + 1) * (D' + Real.log 2 + 2 * Real.log (r_i : ℝ))) := by
    calc (∑ r ∈ Finset.range r_i,
            ENNReal.ofReal ((baseEps r)⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' r)) * q r)
        ≤ ∑ r ∈ Finset.range r_i,
            ENNReal.ofReal ((baseEps r)⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' r)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          calc _ ≤ ENNReal.ofReal _ * 1 := mul_le_mul_left' (hq_le1 r) _
            _ = _ := mul_one _
      _ = ENNReal.ofReal (∑ r ∈ Finset.range r_i,
            (baseEps r)⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' r)) :=
          (ENNReal.ofReal_sum_of_nonneg (fun r _ => hterm_nn r)).symm
      _ ≤ ENNReal.ofReal ((4 / 3 : ℝ) * (4 : ℝ) ^ (r_i + 1) *
            (D' + Real.log 2 + 2 * Real.log (r_i : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hstep : ∀ r ∈ Finset.range r_i,
              (baseEps r)⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' r) ≤
              (4 : ℝ) ^ (r + 2) * (D' + Real.log 2 + 2 * Real.log (r_i : ℝ)) := by
            intro r hr
            rw [heps_sq, hlog_delta]
            have hrle : ((r + 1 : ℕ) : ℝ) ≤ (r_i : ℝ) := by
              exact_mod_cast (show r + 1 ≤ r_i by have := Finset.mem_range.mp hr; omega)
            have hlog_le := Real.log_le_log (by positivity) hrle
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hsum_le := Finset.sum_le_sum hstep
          rw [← Finset.sum_mul] at hsum_le
          have hgeom : (∑ r ∈ Finset.range r_i, (4 : ℝ) ^ (r + 2)) ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ (r_i + 1) := by
            have hfac : (∑ r ∈ Finset.range r_i, (4 : ℝ) ^ (r + 2)) =
                16 * ∑ r ∈ Finset.range r_i, (4 : ℝ) ^ r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
            rw [hfac, geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1)]
            have hpow : (4 : ℝ) ^ (r_i + 1) = 4 * (4 : ℝ) ^ r_i := by ring
            linarith
          have hC_nn : 0 ≤ D' + Real.log 2 + 2 * Real.log (r_i : ℝ) := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ (r_i : ℝ) by exact_mod_cast (by omega : 1 ≤ r_i))
            linarith
          exact hsum_le.trans (mul_le_mul_of_nonneg_right hgeom hC_nn)
  -- Tail sum: r = r_i + t
  have htail : (∑' t : ℕ,
        ENNReal.ofReal ((baseEps (r_i + t))⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' (r_i + t))) *
          q (r_i + t)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) *
        ((1 / 3 : ℝ) * (D' + Real.log 2 + 2 * Real.log (r_i : ℝ)) + 8 / 9)) := by
    set A := D' + Real.log 2 + 2 * Real.log (r_i : ℝ)
    have hA_nn : 0 ≤ A := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (r_i : ℝ) by exact_mod_cast (by omega : 1 ≤ r_i))
      dsimp only [A]; linarith
    have hpt : ∀ t : ℕ,
        ENNReal.ofReal ((baseEps (r_i + t))⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' (r_i + t))) *
          q (r_i + t) ≤
        ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) * (1 / 4 : ℝ) * A) *
          ENNReal.ofReal ((1 / 4 : ℝ) ^ t) +
        ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) * (1 / 2 : ℝ)) *
          ENNReal.ofReal (((t + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ t) := by
      intro t
      calc ENNReal.ofReal ((baseEps (r_i + t))⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' (r_i + t))) *
              q (r_i + t)
          ≤ ENNReal.ofReal ((baseEps (r_i + t))⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' (r_i + t))) *
              ENNReal.ofReal ((16 : ℝ)⁻¹ ^ (t + 1)) := mul_le_mul_left' (hq_tail t) _
        _ = ENNReal.ofReal ((baseEps (r_i + t))⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' (r_i + t)) *
              (16 : ℝ)⁻¹ ^ (t + 1)) := (ENNReal.ofReal_mul (hterm_nn (r_i + t))).symm
        _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) * (1 / 4 : ℝ) * A * (1 / 4 : ℝ) ^ t +
              (4 : ℝ) ^ (r_i + 1) * (1 / 2 : ℝ) * (((t + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ t)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [heps_sq, hlog_delta]
            have hpow_simp : (4 : ℝ) ^ (r_i + t + 2) * (16 : ℝ)⁻¹ ^ (t + 1) =
                (4 : ℝ) ^ (r_i + 1) * (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ t := by
              have h1 : (4 : ℝ) ^ (r_i + t + 2) = (4 : ℝ) ^ (r_i + 1) * (4 : ℝ) ^ (t + 1) := by
                rw [← pow_add]; congr 1; omega
              rw [h1, mul_assoc, ← mul_pow, show (4 : ℝ) * (16 : ℝ)⁻¹ = 1 / 4 by norm_num, pow_succ']
              ring
            have hlog_sum : Real.log ((r_i + t + 1 : ℕ) : ℝ) ≤
                Real.log (r_i : ℝ) + ((t + 1 : ℕ) : ℝ) := by
              have hprod : ((r_i + t + 1 : ℕ) : ℝ) ≤ (r_i : ℝ) * (1 + ((t + 1 : ℕ) : ℝ)) := by
                have hnat : r_i + t + 1 ≤ r_i * (1 + (t + 1)) := by
                  have : r_i + (t + 1) ≤ r_i + r_i * (t + 1) :=
                    Nat.add_le_add_left (Nat.le_mul_of_pos_left (t + 1) (by omega)) r_i
                  linarith
                exact_mod_cast hnat
              have h1 := Real.log_le_log (by positivity) hprod
              rw [Real.log_mul hri_pos.ne' (by positivity)] at h1
              have h2 : Real.log (1 + ((t + 1 : ℕ) : ℝ)) ≤ ((t + 1 : ℕ) : ℝ) := by
                have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((t + 1 : ℕ) : ℝ) by positivity)
                linarith
              linarith
            have hlog_bound : D' + Real.log 2 + 2 * Real.log ((r_i + t + 1 : ℕ) : ℝ) ≤
                A + 2 * ((t + 1 : ℕ) : ℝ) := by
              dsimp only [A]; linarith
            calc (4 : ℝ) ^ (r_i + t + 2) * (D' + Real.log 2 + 2 * Real.log ((r_i + t + 1 : ℕ) : ℝ)) *
                    (16 : ℝ)⁻¹ ^ (t + 1)
                = ((4 : ℝ) ^ (r_i + t + 2) * (16 : ℝ)⁻¹ ^ (t + 1)) *
                    (D' + Real.log 2 + 2 * Real.log ((r_i + t + 1 : ℕ) : ℝ)) := by ring
              _ = ((4 : ℝ) ^ (r_i + 1) * (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ t) *
                    (D' + Real.log 2 + 2 * Real.log ((r_i + t + 1 : ℕ) : ℝ)) := by rw [hpow_simp]
              _ ≤ ((4 : ℝ) ^ (r_i + 1) * (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ t) *
                    (A + 2 * ((t + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog_bound (by positivity)
              _ = (4 : ℝ) ^ (r_i + 1) * (1 / 4 : ℝ) * A * (1 / 4 : ℝ) ^ t +
                    (4 : ℝ) ^ (r_i + 1) * (1 / 2 : ℝ) * (((t + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ t) := by
                  ring
        _ = ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) * (1 / 4 : ℝ) * A) *
              ENNReal.ofReal ((1 / 4 : ℝ) ^ t) +
            ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) * (1 / 2 : ℝ)) *
              ENNReal.ofReal (((t + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ t) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            · exact ENNReal.ofReal_mul (by positivity)
            · exact ENNReal.ofReal_mul (by positivity)
    calc (∑' t : ℕ,
            ENNReal.ofReal ((baseEps (r_i + t))⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' (r_i + t))) *
              q (r_i + t))
        ≤ ∑' t : ℕ, (ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) * (1 / 4 : ℝ) * A) *
              ENNReal.ofReal ((1 / 4 : ℝ) ^ t) +
            ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) * (1 / 2 : ℝ)) *
              ENNReal.ofReal (((t + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ t)) := ENNReal.tsum_le_tsum hpt
      _ = ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) * (1 / 4 : ℝ) * A) *
            (∑' t : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) +
          ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) * (1 / 2 : ℝ)) *
            (∑' t : ℕ, ENNReal.ofReal (((t + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ t)) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) * (1 / 4 : ℝ) * A) *
            ENNReal.ofReal ((1 - (1 / 4 : ℝ))⁻¹) +
          ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) * (1 / 2 : ℝ)) *
            ENNReal.ofReal (((1 - (1 / 4 : ℝ)) ^ 2)⁻¹) := by
          rw [ennreal_tsum_geom (by norm_num) (by norm_num),
            ennreal_tsum_succ_mul_geom (by norm_num) (by norm_num)]
      _ = ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) * ((1 / 3 : ℝ) * A + 8 / 9)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  calc _ ≤ ENNReal.ofReal ((4 / 3 : ℝ) * (4 : ℝ) ^ (r_i + 1) *
              (D' + Real.log 2 + 2 * Real.log (r_i : ℝ))) +
            ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) *
              ((1 / 3 : ℝ) * (D' + Real.log 2 + 2 * Real.log (r_i : ℝ)) + 8 / 9)) :=
        add_le_add hhead htail
    _ = ENNReal.ofReal ((4 : ℝ) ^ (r_i + 1) *
          ((5 / 3 : ℝ) * (D' + Real.log 2 + 2 * Real.log (r_i : ℝ)) + 8 / 9)) := by
        have hlr_nn : 0 ≤ Real.log (r_i : ℝ) :=
          Real.log_nonneg (show (1 : ℝ) ≤ (r_i : ℝ) by exact_mod_cast (by omega : 1 ≤ r_i))
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (448 * g⁻¹ ^ 2 * (D' + Li)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hbracket : (5 / 3 : ℝ) * (D' + Real.log 2 + 2 * Real.log (r_i : ℝ)) + 8 / 9 <
            7 * (D' + Li) := by
          linarith
        have h1 : (4 : ℝ) ^ (r_i + 1) *
            ((5 / 3 : ℝ) * (D' + Real.log 2 + 2 * Real.log (r_i : ℝ)) + 8 / 9) ≤
            (4 : ℝ) ^ (r_i + 1) * (7 * (D' + Li)) :=
          mul_le_mul_of_nonneg_left hbracket.le (by positivity)
        have h2 : (4 : ℝ) ^ (r_i + 1) * (7 * (D' + Li)) ≤ (64 * g⁻¹ ^ 2) * (7 * (D' + Li)) :=
          mul_le_mul_of_nonneg_right h4pow_lt.le (by linarith)
        linarith

-- Per-step GoodSub for Base Algorithm A (extracted so kernel never unfolds it inside the loop)
private def baseStepG {n : ℕ} (P : AdmissibleMatrix n) (k : ℕ) (δ' : ℝ)
    (hn : 2 ≤ n) (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2)
    (s : BaseState n) : GoodSub (baseBody k δ' hn hδ0 hδ1 s).toSeqAlg P :=
  if hactive : s.acc.card < k ∧ k - s.acc.card < (baseActiveSet s).card then
    let Graw := (elimRound_guarantee P (baseActiveSet s) (k - s.acc.card)
      (by omega) hactive.2
      (baseEps_pos s.round) (baseEps_le_quarter s.round)
      (baseDelta_pos hδ0 s.round) (lt_trans (baseDelta_lt_quarter hδ1 s.round) (by norm_num))).choose
    let g : Finset (Fin n) × Finset (Fin n) → BaseState n :=
      fun out => ⟨s.round + 1, s.acc ∪ out.1, s.rej ∪ out.2⟩
    (Graw.map g).ofHaltEq (fun t s' => by
      dsimp only [baseBody]
      rw [dif_pos hactive, haltProb_prodAlg_map])
  else
    GoodSub.full (baseBody k δ' hn hδ0 hδ1 s).toSeqAlg P

private lemma baseStepG_spec {n : ℕ} (P : AdmissibleMatrix n) (k : ℕ) (δ' : ℝ)
    (hn : 2 ≤ n) (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2)
    (s : BaseState n) (hd : baseDone k s = none) :
    let S := baseActiveSet s
    let k' := k - s.acc.card
    let k_tilde := min k' (S.card - k')
    let hk'1 : 1 ≤ k' := by have h := (baseDone_eq_none_iff k s).mp hd; omega
    let hk'lt : k' < S.card := ((baseDone_eq_none_iff k s).mp hd).2
    let hTopNe : (P.subTop S k').Nonempty :=
      Finset.card_pos.mp (by rw [P.card_subTop (by omega)]; omega)
    let hBotNe : (P.subBot S k').Nonempty :=
      Finset.card_pos.mp (by rw [P.card_subBot (by omega)]; omega)
    let stepG := baseStepG P k δ' hn hδ0 hδ1 s
    1 ≤ stepG.mass + ENNReal.ofReal ((13 / 16 : ℝ) * baseDelta δ' s.round) ∧
    (∀ t s', stepG.val (t, s') ≠ 0 →
      ∃ out : Finset (Fin n) × Finset (Fin n),
        s' = ⟨s.round + 1, s.acc ∪ out.1, s.rej ∪ out.2⟩ ∧
        out.1 ⊆ P.subTop S k' ∧ out.2 ⊆ P.subBot S k') ∧
    stepG.cost ≤ ENNReal.ofReal ((C_round : ℝ) * (S.card : ℝ) *
      (baseEps s.round)⁻¹ ^ 2 * Real.log ((k_tilde : ℝ) / baseDelta δ' s.round)) ∧
    (∀ i : Fin n, i ∉ S →
      (stepG.filter (fun z => i ∈ baseActiveSet z.2)).mass = 0) ∧
    (∀ i ∈ S, 4 * baseEps s.round ≤ activeGap P S k' hTopNe hBotNe i →
      (stepG.filter (fun z => i ∈ baseActiveSet z.2)).mass ≤
        ENNReal.ofReal (Real.exp (-2 * (elimMTest k_tilde (baseEps s.round) (baseDelta δ' s.round) : ℝ) *
          (activeGap P S k' hTopNe hBotNe i - 3 * baseEps s.round) ^ 2))) := by
  have hactive : s.acc.card < k ∧ k - s.acc.card < (baseActiveSet s).card :=
    (baseDone_eq_none_iff k s).mp hd
  set S := baseActiveSet s
  set k' := k - s.acc.card
  set k_tilde := min k' (S.card - k')
  have hk'1 : 1 ≤ k' := by omega
  have hk'lt : k' < S.card := hactive.2
  have hTopNe : (P.subTop S k').Nonempty :=
    Finset.card_pos.mp (by rw [P.card_subTop (by omega)]; omega)
  have hBotNe : (P.subBot S k').Nonempty :=
    Finset.card_pos.mp (by rw [P.card_subBot (by omega)]; omega)
  set g : Finset (Fin n) × Finset (Fin n) → BaseState n :=
    fun out => ⟨s.round + 1, s.acc ∪ out.1, s.rej ∪ out.2⟩
  have hG_spec := (elimRound_guarantee P S k' hk'1 hk'lt
    (baseEps_pos s.round) (baseEps_le_quarter s.round)
    (baseDelta_pos hδ0 s.round) (lt_trans (baseDelta_lt_quarter hδ1 s.round) (by norm_num))).choose_spec
  set Graw := (elimRound_guarantee P S k' hk'1 hk'lt
    (baseEps_pos s.round) (baseEps_le_quarter s.round)
    (baseDelta_pos hδ0 s.round) (lt_trans (baseDelta_lt_quarter hδ1 s.round) (by norm_num))).choose
  have hstep_eq : baseStepG P k δ' hn hδ0 hδ1 s = (Graw.map g).ofHaltEq (fun t s' => by
      dsimp only [baseBody]; rw [dif_pos hactive, haltProb_prodAlg_map]) := by
    dsimp only [baseStepG]; rw [dif_pos hactive]
  dsimp only
  rw [hstep_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [GoodSub.ofHaltEq_mass, GoodSub.map_mass]
    exact hG_spec.1
  · intro t s' hne
    obtain ⟨out, hout_ne, rfl⟩ := GoodSub.map_support g Graw hne
    obtain ⟨h1, h2⟩ := hG_spec.2.1 t out hout_ne
    exact ⟨out, rfl, h1, h2⟩
  · rw [GoodSub.ofHaltEq_cost, GoodSub.map_cost]
    exact hG_spec.2.2.1
  · intro i hiNotS
    change ((Graw.map g).filter (fun z => i ∈ baseActiveSet z.2)).mass = 0
    rw [GoodSub.map_filter_mass g Graw (fun s' => i ∈ baseActiveSet s')]
    unfold GoodSub.mass GoodSub.filter
    refine ENNReal.tsum_eq_zero.mpr fun z => ?_
    have hnot : i ∉ baseActiveSet (g z.2) := by
      intro hmem
      apply hiNotS
      simp only [baseActiveSet, g, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
        true_and, not_or] at hmem ⊢
      tauto
    simp [hnot]
  · intro i hiS hgap
    change ((Graw.map g).filter (fun z => i ∈ baseActiveSet z.2)).mass ≤ _
    rw [GoodSub.map_filter_mass g Graw (fun s' => i ∈ baseActiveSet s')]
    have hfilt_eq : (Graw.filter (fun z => i ∈ baseActiveSet (g z.2))).mass =
        (Graw.filter (fun z => i ∉ z.2.1 ∪ z.2.2)).mass := by
      unfold GoodSub.mass GoodSub.filter
      refine tsum_congr fun z => ?_
      have hiff : (i ∈ baseActiveSet (g z.2)) ↔ (i ∉ z.2.1 ∪ z.2.2) := by
        simp only [baseActiveSet, g, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
          true_and, not_or] at hiS ⊢
        tauto
      dsimp only
      by_cases hQ : i ∉ z.2.1 ∪ z.2.2
      · rw [if_pos (hiff.mpr hQ), if_pos hQ]
      · rw [if_neg (fun h => hQ (hiff.mp h)), if_neg hQ]
    rw [hfilt_eq]
    exact hG_spec.2.2.2 i hiS hgap

-- Theorem 6.2: High-probability correctness and good-event expected cost of Base Algorithm A
theorem baseAlgo_guarantee {n k : ℕ} (P : AdmissibleMatrix n)
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2) :
    let hkn : k < n := by omega
    ∃ G : GoodSub (baseAlgoProd n k δ' hn hk1 h2k hδ0 hδ1).toSeqAlg P,
      1 ≤ G.mass + ENNReal.ofReal δ' ∧
      (∀ t U, G.val (t, U) ≠ 0 → U = P.topKSet k) ∧
      G.cost ≤ ENNReal.ofReal ((C_0 : ℝ) *
        ∑ i : Fin n, (P.gap k hk1 hkn i)⁻¹ ^ 2 *
          (Real.log ((k : ℝ) / δ') +
            Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i)))) := by
  intro hkn
  let done := baseDone (n := n) k
  let body := baseBody (n := n) k δ' hn hδ0 hδ1
  let s₀ := baseInit n
  let stepG : ∀ s : BaseState n, GoodSub (body s).toSeqAlg P :=
    baseStepG P k δ' hn hδ0 hδ1
  have hstep_spec := baseStepG_spec P k δ' hn hδ0 hδ1
  -- Loop invariant: acc ⊆ topKSet, rej ⊆ univ \ topKSet, and s.round = iter
  let Inv : BaseState n → Prop := fun s =>
    s.acc ⊆ P.topKSet k ∧ s.rej ⊆ Finset.univ \ P.topKSet k
  have hInv0 : Inv s₀ := ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  have hInv_step : ∀ s t s', Inv s → done s = none → (stepG s).val (t, s') ≠ 0 →
      Inv s' ∧ s'.round = s.round + 1 := by
    intro s t s' hInv hd hne
    obtain ⟨out, rfl, h1, h2⟩ := (hstep_spec s hd).2.1 t s' hne
    have hactive := (baseDone_eq_none_iff k s).mp hd
    have hsub := P.subset_gap_mono hk1 hkn hInv.1 hInv.2 (by omega) hactive.2
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · refine Finset.union_subset hInv.1 ?_
      intro x hx
      have hx' := h1 hx
      dsimp only [baseActiveSet] at hx'
      rw [hsub.1] at hx'
      exact (Finset.mem_inter.mp hx').2
    · refine Finset.union_subset hInv.2 ?_
      intro x hx
      have hx' := h2 hx
      dsimp only [baseActiveSet] at hx'
      rw [hsub.2.1] at hx'
      have hx_sdiff := Finset.mem_sdiff.mp hx'
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_sdiff.2⟩
  have hrun_inv : ∀ r t s, GoodSub.goodLoopRun done body s₀ stepG r t s ≠ 0 →
      Inv s ∧ s.round = r := by
    intro r
    induction r with
    | zero =>
      intro t s h
      dsimp only [GoodSub.goodLoopRun] at h
      by_cases hc : t = 0 ∧ s = s₀
      · rw [hc.2]; exact ⟨hInv0, rfl⟩
      · exact absurd (if_neg hc) h
    | succ r ih =>
      intro t s' h
      dsimp only [GoodSub.goodLoopRun] at h
      by_contra hnot
      apply h
      refine Finset.sum_eq_zero fun t₁ _ => ENNReal.tsum_eq_zero.mpr fun s => ?_
      split_ifs with hd
      · by_cases hr : GoodSub.goodLoopRun done body s₀ stepG r t₁ s = 0
        · simp [hr]
        · obtain ⟨hInvs, hsr⟩ := ih t₁ s hr
          by_cases hv : (stepG s).val (t - t₁, s') = 0
          · simp [hv]
          · obtain ⟨hInvs', hsr'⟩ := hInv_step s (t - t₁) s' hInvs hd hv
            exact absurd ⟨hInvs', by omega⟩ hnot
      · rfl
  -- Define qItem i r: probability of reaching round r with item i still active
  let qItem : Fin n → ℕ → ℝ≥0∞ := fun i r =>
    ∑' t : ℕ, ∑' s : BaseState n,
      if done s = none ∧ i ∈ baseActiveSet s then GoodSub.goodLoopRun done body s₀ stepG r t s else 0
  have hq_le1 : ∀ i r, qItem i r ≤ 1 := by
    intro i r
    calc qItem i r
        ≤ ∑' t : ℕ, ∑' s : BaseState n, GoodSub.goodLoopRun done body s₀ stepG r t s := by
          refine ENNReal.tsum_le_tsum fun t => ENNReal.tsum_le_tsum fun s => ?_
          split_ifs <;> [exact le_rfl; exact zero_le _]
      _ ≤ 1 := goodLoopRun_total_le_one done body s₀ stepG r
  -- Bound the per-item tail probability qItem i (r_i + t) <= 16^{-(t+1)}
  have hq_tail : ∀ (i : Fin n) (t : ℕ),
      let r_i := Nat.ceil (Real.log (2 / P.gap k hk1 hkn i) / Real.log 2)
      qItem i (r_i + t) ≤ ENNReal.ofReal ((16 : ℝ)⁻¹ ^ (t + 1)) := by
    intro i t r_i
    set g := P.gap k hk1 hkn i
    have hg0 : 0 < g := P.gap_pos hk1 hkn i
    have hg1 : g ≤ 1 / 2 := P.gap_le_half hk1 hkn i
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hri_ge2 : 2 ≤ r_i := by
      have hge2 : (2 : ℝ) ≤ Real.log (2 / g) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        have h4 : (2 : ℝ) ^ 2 ≤ 2 / g := by rw [le_div_iff₀ hg0]; norm_num; linarith
        have hl : Real.log ((2 : ℝ) ^ 2) ≤ Real.log (2 / g) := Real.log_le_log (by positivity) h4
        rw [Real.log_pow] at hl; push_cast at hl; linarith
      have hceil : (2 : ℝ) ≤ (r_i : ℝ) := hge2.trans (Nat.le_ceil _)
      exact_mod_cast hceil
    set r' := r_i + t - 1
    have hr'_succ : r' + 1 = r_i + t := by omega
    have h4eps_le_g : 4 * (2 : ℝ) ^ t * baseEps r' ≤ g := by
      have hlog_le : Real.log (2 / g) ≤ (r_i : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2_pos).mp (Nat.le_ceil _)
      have hpow : 2 / g ≤ (2 : ℝ) ^ r_i := by
        have hexp := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log (div_pos (by norm_num) hg0), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
        exact hexp
      have heq_eps : 4 * (2 : ℝ) ^ t * baseEps r' = 2 / (2 : ℝ) ^ r_i := by
        unfold baseEps
        have hr2 : r' + 2 = r_i + t + 1 := by omega
        rw [hr2]
        have hsplit : (2 : ℝ) ^ (r_i + t + 1) = 2 * (2 : ℝ) ^ r_i * (2 : ℝ) ^ t := by
          rw [pow_succ, pow_add]; ring
        rw [hsplit]
        field_simp [pow_ne_zero r_i (by norm_num : (2 : ℝ) ≠ 0), pow_ne_zero t (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      rw [heq_eps, div_le_iff₀ (by positivity)]
      have h2 := (div_le_iff₀ hg0).mp hpow
      linarith
    have hstep_sum := goodLoopRun_succ_filter_sum done body s₀ stepG (fun s' => i ∈ baseActiveSet s') r'
    calc qItem i (r_i + t)
        ≤ ∑' q_t : ℕ, ∑' s' : BaseState n,
            @ite ℝ≥0∞ (i ∈ baseActiveSet s') (Classical.propDecidable _)
              (GoodSub.goodLoopRun done body s₀ stepG (r' + 1) q_t s') 0 := by
          rw [hr'_succ]
          refine ENNReal.tsum_le_tsum fun q_t => ENNReal.tsum_le_tsum fun s' => ?_
          by_cases h1 : done s' = none ∧ i ∈ baseActiveSet s'
          · rw [if_pos h1, if_pos h1.2]
          · rw [if_neg h1]; exact zero_le _
      _ = ∑' t₁ : ℕ, ∑' s : BaseState n,
            if done s = none then
              GoodSub.goodLoopRun done body s₀ stepG r' t₁ s *
                ((stepG s).filter (fun z => i ∈ baseActiveSet z.2)).mass
            else 0 := by
          refine hstep_sum.trans (tsum_congr fun t₁ => tsum_congr fun s => ?_)
          by_cases hd : done s = none <;> simp [hd]
      _ ≤ ∑' t₁ : ℕ, ∑' s : BaseState n,
            GoodSub.goodLoopRun done body s₀ stepG r' t₁ s * ENNReal.ofReal ((16 : ℝ)⁻¹ ^ (t + 1)) := by
          refine ENNReal.tsum_le_tsum fun t₁ => ENNReal.tsum_le_tsum fun s => ?_
          by_cases hd : done s = none
          · rw [if_pos hd]
            by_cases hrun0 : GoodSub.goodLoopRun done body s₀ stepG r' t₁ s = 0
            · simp [hrun0]
            · refine mul_le_mul_left' ?_ _
              obtain ⟨hInvs, hsr⟩ := hrun_inv r' t₁ s hrun0
              by_cases hiS : i ∈ baseActiveSet s
              · have hactive := (baseDone_eq_none_iff k s).mp hd
                set S := baseActiveSet s
                set k' := k - s.acc.card
                set k_tilde := min k' (S.card - k')
                have hk'1 : 1 ≤ k' := by omega
                have hk'lt : k' < S.card := hactive.2
                have hTopNe : (P.subTop S k').Nonempty :=
                  Finset.card_pos.mp (by rw [P.card_subTop (by omega)]; omega)
                have hBotNe : (P.subBot S k').Nonempty :=
                  Finset.card_pos.mp (by rw [P.card_subBot (by omega)]; omega)
                have hsub := P.subset_gap_mono hk1 hkn hInvs.1 hInvs.2 hk'1 hk'lt
                have hgap_ge : g ≤ activeGap P S k' hTopNe hBotNe i := by
                  unfold activeGap
                  split_ifs with hiT
                  · exact (hsub.2.2 hTopNe hBotNe).1 i hiT
                  · have hiB : i ∈ P.subBot S k' := Finset.mem_sdiff.mpr ⟨hiS, hiT⟩
                    exact (hsub.2.2 hTopNe hBotNe).2 i hiB
                have h2t_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
                have h4eps_le : 4 * baseEps s.round ≤ activeGap P S k' hTopNe hBotNe i := by
                  rw [hsr]
                  have hle : 4 * baseEps r' ≤ 4 * (2 : ℝ) ^ t * baseEps r' := by
                    have := baseEps_pos r'; nlinarith
                  linarith
                have hstep_b := (hstep_spec s hd).2.2.2.2 i hiS h4eps_le
                refine hstep_b.trans (ENNReal.ofReal_le_ofReal ?_)
                rw [hsr]
                have hkt1 : 1 ≤ k_tilde := by omega
                have hm_lb := (elimMTest_props hkt1 (baseEps_pos r') (baseEps_le_quarter r')
                  (baseDelta_pos hδ0 r') (lt_trans (baseDelta_lt_quarter hδ1 r') (by norm_num))).2.1
                have hlog16 : Real.log 16 ≤ Real.log (16 * (k_tilde : ℝ) / baseDelta δ' r') := by
                  refine Real.log_le_log (by norm_num) ?_
                  have hkt_ge1 : (1 : ℝ) ≤ (k_tilde : ℝ) := by exact_mod_cast hkt1
                  have hd_pos := baseDelta_pos hδ0 r'
                  have hd_lt := baseDelta_lt_quarter hδ1 r'
                  rw [le_div_iff₀ hd_pos]; nlinarith
                have hgap3 : (2 : ℝ) ^ t * baseEps r' ≤ activeGap P S k' hTopNe hBotNe i - 3 * baseEps r' := by
                  have := baseEps_pos r'; nlinarith
                have hsq_gap : ((2 : ℝ) ^ t * baseEps r') ^ 2 ≤
                    (activeGap P S k' hTopNe hBotNe i - 3 * baseEps r') ^ 2 :=
                  pow_le_pow_left₀ (mul_nonneg (by positivity) (baseEps_pos r').le) hgap3 2
                have hm_ge : 2 * (baseEps r')⁻¹ ^ 2 * Real.log 16 ≤
                    (elimMTest k_tilde (baseEps r') (baseDelta δ' r') : ℝ) := by
                  have h1 : 2 * (baseEps r')⁻¹ ^ 2 * Real.log 16 ≤
                      2 * (baseEps r')⁻¹ ^ 2 * Real.log (16 * (k_tilde : ℝ) / baseDelta δ' r') :=
                    mul_le_mul_of_nonneg_left hlog16 (by positivity)
                  exact h1.trans hm_lb
                have hexp_ge : ((t + 1 : ℕ) : ℝ) * Real.log 16 ≤
                    2 * (elimMTest k_tilde (baseEps r') (baseDelta δ' r') : ℝ) *
                      (activeGap P S k' hTopNe hBotNe i - 3 * baseEps r') ^ 2 := by
                  have h4pow_ge : ∀ m : ℕ, m + 1 ≤ 4 ^ (m + 1) := by
                    intro m
                    induction m with
                    | zero => norm_num
                    | succ m ihm =>
                      have h4 : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by rw [pow_succ']
                      omega
                  have h4pow_r : ((t + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (t + 1) := by
                    exact_mod_cast h4pow_ge t
                  have hlog16_nn : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
                  have hcancel : 2 * (2 * (baseEps r')⁻¹ ^ 2 * Real.log 16) * ((2 : ℝ) ^ t * baseEps r') ^ 2 =
                      (4 : ℝ) ^ (t + 1) * Real.log 16 := by
                    have hne := (baseEps_pos r').ne'
                    have h4t : ((2 : ℝ) ^ t) ^ 2 = (4 : ℝ) ^ t := by
                      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 t]
                    calc 2 * (2 * (baseEps r')⁻¹ ^ 2 * Real.log 16) * ((2 : ℝ) ^ t * baseEps r') ^ 2
                        = 4 * ((2 : ℝ) ^ t) ^ 2 * ((baseEps r')⁻¹ * baseEps r') ^ 2 * Real.log 16 := by ring
                      _ = 4 * (4 : ℝ) ^ t * 1 ^ 2 * Real.log 16 := by rw [h4t, inv_mul_cancel₀ hne]
                      _ = (4 : ℝ) ^ (t + 1) * Real.log 16 := by rw [pow_succ']; ring
                  have hm1 : 2 * (2 * (baseEps r')⁻¹ ^ 2 * Real.log 16) * ((2 : ℝ) ^ t * baseEps r') ^ 2 ≤
                      2 * (elimMTest k_tilde (baseEps r') (baseDelta δ' r') : ℝ) *
                        (activeGap P S k' hTopNe hBotNe i - 3 * baseEps r') ^ 2 := by
                    have ha : 2 * (2 * (baseEps r')⁻¹ ^ 2 * Real.log 16) ≤
                        2 * (elimMTest k_tilde (baseEps r') (baseDelta δ' r') : ℝ) := by linarith
                    exact mul_le_mul ha hsq_gap (by positivity) (by positivity)
                  calc ((t + 1 : ℕ) : ℝ) * Real.log 16
                      ≤ (4 : ℝ) ^ (t + 1) * Real.log 16 := mul_le_mul_of_nonneg_right h4pow_r hlog16_nn
                    _ = 2 * (2 * (baseEps r')⁻¹ ^ 2 * Real.log 16) * ((2 : ℝ) ^ t * baseEps r') ^ 2 := hcancel.symm
                    _ ≤ _ := hm1
                calc Real.exp (-2 * (elimMTest k_tilde (baseEps r') (baseDelta δ' r') : ℝ) *
                        (activeGap P S k' hTopNe hBotNe i - 3 * baseEps r') ^ 2)
                    ≤ Real.exp (-(((t + 1 : ℕ) : ℝ) * Real.log 16)) :=
                      Real.exp_le_exp.mpr (by linarith)
                  _ = (16 : ℝ)⁻¹ ^ (t + 1) := by
                      rw [show -(((t + 1 : ℕ) : ℝ) * Real.log 16) = ((t + 1 : ℕ) : ℝ) * (-Real.log 16) by ring,
                        Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
              · rw [(hstep_spec s hd).2.2.2.1 i hiS]
                exact zero_le _
          · rw [if_neg hd]; exact zero_le _
      _ = (∑' t₁ : ℕ, ∑' s : BaseState n, GoodSub.goodLoopRun done body s₀ stepG r' t₁ s) *
            ENNReal.ofReal ((16 : ℝ)⁻¹ ^ (t + 1)) := by
          simp_rw [ENNReal.tsum_mul_right]
      _ ≤ 1 * ENNReal.ofReal ((16 : ℝ)⁻¹ ^ (t + 1)) :=
          mul_le_mul_right' (goodLoopRun_total_le_one done body s₀ stepG r') _
      _ = ENNReal.ofReal ((16 : ℝ)⁻¹ ^ (t + 1)) := one_mul _
  -- Bound the loop cost sum directly (using Classical.propDecidable to match GoodSub.whileLoop)
  set L_sum : ℝ := ∑ i : Fin n, (P.gap k hk1 hkn i)⁻¹ ^ 2 *
      (Real.log ((k : ℝ) / δ') +
        Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i)))
  have hcost_sum :
      (∑' r : ℕ, ∑' t : ℕ, ∑' s : BaseState n,
        @ite ℝ≥0∞ (done s = none) (Classical.propDecidable _)
          (GoodSub.goodLoopRun done body s₀ stepG r t s * (stepG s).cost) 0) ≤
      ENNReal.ofReal ((C_0 : ℝ) * L_sum) := by
    have hround : ∀ r : ℕ,
        (∑' t : ℕ, ∑' s : BaseState n,
          @ite ℝ≥0∞ (done s = none) (Classical.propDecidable _)
            (GoodSub.goodLoopRun done body s₀ stepG r t s * (stepG s).cost) 0) ≤
        ∑ i : Fin n, ENNReal.ofReal ((C_round : ℝ) * (baseEps r)⁻¹ ^ 2 *
          Real.log ((k : ℝ) / baseDelta δ' r)) * qItem i r := by
      intro r
      have hlog_pos : 0 < Real.log ((k : ℝ) / baseDelta δ' r) := by
        refine Real.log_pos ((one_lt_div (baseDelta_pos hδ0 r)).mpr ?_)
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith [baseDelta_lt_quarter hδ1 r]
      have hinner : ∀ (t : ℕ) (s : BaseState n),
          (@ite ℝ≥0∞ (done s = none) (Classical.propDecidable _)
            (GoodSub.goodLoopRun done body s₀ stepG r t s * (stepG s).cost) 0) ≤
          ∑ i : Fin n, ENNReal.ofReal ((C_round : ℝ) * (baseEps r)⁻¹ ^ 2 *
            Real.log ((k : ℝ) / baseDelta δ' r)) *
            (if done s = none ∧ i ∈ baseActiveSet s then GoodSub.goodLoopRun done body s₀ stepG r t s else 0) := by
        intro t s
        by_cases hd : done s = none
        · rw [if_pos hd]
          by_cases hrun0 : GoodSub.goodLoopRun done body s₀ stepG r t s = 0
          · simp [hrun0]
          · obtain ⟨_, hsr⟩ := hrun_inv r t s hrun0
            have hactive := (baseDone_eq_none_iff k s).mp hd
            set S := baseActiveSet s
            set k' := k - s.acc.card
            set k_tilde := min k' (S.card - k')
            have hkt_le_k : (k_tilde : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show k_tilde ≤ k by omega)
            have hkt_pos : (0 : ℝ) < (k_tilde : ℝ) := by exact_mod_cast (show 0 < k_tilde by omega)
            have hlog_le : Real.log ((k_tilde : ℝ) / baseDelta δ' r) ≤ Real.log ((k : ℝ) / baseDelta δ' r) :=
              Real.log_le_log (div_pos hkt_pos (baseDelta_pos hδ0 r))
                (div_le_div_of_nonneg_right hkt_le_k (baseDelta_pos hδ0 r).le)
            have hc_le : (stepG s).cost ≤
                ENNReal.ofReal ((C_round : ℝ) * (baseEps r)⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' r)) *
                  (S.card : ℝ≥0∞) := by
              have hsc := (hstep_spec s hd).2.2.1
              rw [hsr] at hsc
              refine hsc.trans ?_
              rw [← ENNReal.ofReal_natCast S.card,
                ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hlog_pos.le)]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 := mul_le_mul_of_nonneg_left hlog_le
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg C_round) (Nat.cast_nonneg S.card)) (sq_nonneg (baseEps r)⁻¹))
              linarith
            have hcard_eq : (S.card : ℝ≥0∞) = ∑ i : Fin n, if i ∈ S then (1 : ℝ≥0∞) else 0 := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
                Finset.filter_mem_eq_inter, Finset.univ_inter]
            calc GoodSub.goodLoopRun done body s₀ stepG r t s * (stepG s).cost
                ≤ GoodSub.goodLoopRun done body s₀ stepG r t s *
                    (ENNReal.ofReal ((C_round : ℝ) * (baseEps r)⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' r)) *
                      (∑ i : Fin n, if i ∈ S then (1 : ℝ≥0∞) else 0)) := by
                  rw [← hcard_eq]; exact mul_le_mul_left' hc_le _
              _ = ∑ i : Fin n, ENNReal.ofReal ((C_round : ℝ) * (baseEps r)⁻¹ ^ 2 *
                    Real.log ((k : ℝ) / baseDelta δ' r)) *
                    (if done s = none ∧ i ∈ S then GoodSub.goodLoopRun done body s₀ stepG r t s else 0) := by
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  by_cases hi : i ∈ S
                  · simp [hd, hi, mul_comm]
                  · simp [hd, hi]
        · rw [if_neg hd]; exact zero_le _
      calc (∑' t : ℕ, ∑' s : BaseState n,
              @ite ℝ≥0∞ (done s = none) (Classical.propDecidable _)
                (GoodSub.goodLoopRun done body s₀ stepG r t s * (stepG s).cost) 0)
          ≤ ∑' t : ℕ, ∑' s : BaseState n, ∑ i : Fin n,
              ENNReal.ofReal ((C_round : ℝ) * (baseEps r)⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' r)) *
                (if done s = none ∧ i ∈ baseActiveSet s then GoodSub.goodLoopRun done body s₀ stepG r t s else 0) :=
            ENNReal.tsum_le_tsum fun t => ENNReal.tsum_le_tsum fun s => hinner t s
        _ = ∑ i : Fin n, ENNReal.ofReal ((C_round : ℝ) * (baseEps r)⁻¹ ^ 2 *
              Real.log ((k : ℝ) / baseDelta δ' r)) * qItem i r := by
            simp_rw [ennreal_tsum_finsetSum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [qItem, ← ENNReal.tsum_mul_left]
    calc (∑' r : ℕ, ∑' t : ℕ, ∑' s : BaseState n,
            @ite ℝ≥0∞ (done s = none) (Classical.propDecidable _)
              (GoodSub.goodLoopRun done body s₀ stepG r t s * (stepG s).cost) 0)
        ≤ ∑' r : ℕ, ∑ i : Fin n, ENNReal.ofReal ((C_round : ℝ) * (baseEps r)⁻¹ ^ 2 *
            Real.log ((k : ℝ) / baseDelta δ' r)) * qItem i r := ENNReal.tsum_le_tsum hround
      _ = ∑ i : Fin n, ENNReal.ofReal (C_round : ℝ) *
            ∑' r : ℕ, ENNReal.ofReal ((baseEps r)⁻¹ ^ 2 * Real.log ((k : ℝ) / baseDelta δ' r)) *
              qItem i r := by
          rw [ennreal_tsum_finsetSum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun r => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg C_round)]
          congr 2; ring
      _ ≤ ∑ i : Fin n, ENNReal.ofReal (C_round : ℝ) *
            ENNReal.ofReal (448 * (P.gap k hk1 hkn i)⁻¹ ^ 2 *
              (Real.log ((k : ℝ) / δ') +
                Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i)))) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_left' ?_ _
          exact base_item_series_bound hk1 (P.gap_pos hk1 hkn i) (P.gap_le_half hk1 hkn i)
            hδ0 hδ1 (qItem i) (hq_le1 i) _ rfl (hq_tail i)
      _ = ENNReal.ofReal ((C_0 : ℝ) * L_sum) := by
          have hitem_nn : ∀ i : Fin n, 0 ≤ (C_round : ℝ) * (448 * (P.gap k hk1 hkn i)⁻¹ ^ 2 *
              (Real.log ((k : ℝ) / δ') +
                Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i)))) := by
            intro i
            have hg0 := P.gap_pos hk1 hkn i
            have hg1 := P.gap_le_half hk1 hkn i
            have hD : 0 ≤ Real.log ((k : ℝ) / δ') := Real.log_nonneg (by
              rw [one_le_div hδ0]
              have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
              linarith)
            have hL : 0 ≤ Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i)) := by
              refine Real.log_nonneg ?_
              have h1 : Real.exp (Real.exp 1) ≤ Real.exp (Real.exp 1) / P.gap k hk1 hkn i := by
                rw [le_div_iff₀ hg0]; nlinarith [Real.exp_pos (Real.exp 1)]
              have h2 := Real.log_le_log (Real.exp_pos _) h1
              rw [Real.log_exp] at h2
              linarith [exp_one_gt_256]
            positivity
          have hconv : ∀ i : Fin n,
              ENNReal.ofReal (C_round : ℝ) *
                ENNReal.ofReal (448 * (P.gap k hk1 hkn i)⁻¹ ^ 2 *
                  (Real.log ((k : ℝ) / δ') +
                    Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i)))) =
              ENNReal.ofReal ((C_round : ℝ) * (448 * (P.gap k hk1 hkn i)⁻¹ ^ 2 *
                (Real.log ((k : ℝ) / δ') +
                  Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i))))) :=
            fun i => (ENNReal.ofReal_mul (Nat.cast_nonneg C_round)).symm
          simp_rw [hconv]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hitem_nn i)]
          congr 1
          dsimp only [L_sum, C_0]; push_cast; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
  -- Assemble G_loop and transfer to ProdAlg.whileLoopActive
  let Gloop := GoodSub.whileLoop done body s₀ stepG
  have hEqLoop : ∀ t U,
      haltProb (SeqAlg.whileLoop done body s₀) P t U =
      haltProb (baseAlgoProd n k δ' hn hk1 h2k hδ0 hδ1).toSeqAlg P t U :=
    fun t U => (haltProb_prodAlg_whileLoopActive done body s₀ (baseDone_init hk1 hkn) P t U).symm
  refine ⟨Gloop.ofHaltEq hEqLoop, ?_, ?_, ?_⟩
  · rw [GoodSub.ofHaltEq_mass]
    have hfin : (∑' r : ℕ, ∑' t : ℕ, ∑' s : BaseState n,
        @ite ℝ≥0∞ (done s = none) (Classical.propDecidable _)
          (GoodSub.goodLoopRun done body s₀ stepG r t s * (stepG s).cost) 0) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcost_sum
    have hmass := GoodSub.whileLoop_mass_ge done body s₀ stepG
      (fun s => ENNReal.ofReal ((13 / 16 : ℝ) * baseDelta δ' s.round))
      (fun _ _ s _ hd => (hstep_spec s hd).1) (by
        convert hfin using 1
        refine tsum_congr fun r => tsum_congr fun t => tsum_congr fun s => ?_
        by_cases hd : done s = none <;> simp [hd])
    refine hmass.trans (add_le_add_left ?_ _)
    have hfail_bound :
        (∑' r : ℕ, ∑' t : ℕ, ∑' s : BaseState n,
          @ite ℝ≥0∞ (done s = none) (Classical.propDecidable _)
            (GoodSub.goodLoopRun done body s₀ stepG r t s *
              ENNReal.ofReal ((13 / 16 : ℝ) * baseDelta δ' s.round)) 0) ≤
        ENNReal.ofReal δ' := by
      calc _ ≤ ∑' r : ℕ, ENNReal.ofReal ((13 / 16 : ℝ) * baseDelta δ' r) := by
              refine ENNReal.tsum_le_tsum fun r => ?_
              calc (∑' t : ℕ, ∑' s : BaseState n,
                      @ite ℝ≥0∞ (done s = none) (Classical.propDecidable _)
                        (GoodSub.goodLoopRun done body s₀ stepG r t s *
                          ENNReal.ofReal ((13 / 16 : ℝ) * baseDelta δ' s.round)) 0)
                  ≤ ∑' t : ℕ, ∑' s : BaseState n,
                      GoodSub.goodLoopRun done body s₀ stepG r t s *
                        ENNReal.ofReal ((13 / 16 : ℝ) * baseDelta δ' r) := by
                    refine ENNReal.tsum_le_tsum fun t => ENNReal.tsum_le_tsum fun s => ?_
                    split_ifs
                    · by_cases h0 : GoodSub.goodLoopRun done body s₀ stepG r t s = 0
                      · simp [h0]
                      · rw [(hrun_inv r t s h0).2]
                    · exact zero_le _
                _ = (∑' t : ℕ, ∑' s : BaseState n, GoodSub.goodLoopRun done body s₀ stepG r t s) *
                      ENNReal.ofReal ((13 / 16 : ℝ) * baseDelta δ' r) := by
                    simp_rw [ENNReal.tsum_mul_right]
                _ ≤ 1 * ENNReal.ofReal ((13 / 16 : ℝ) * baseDelta δ' r) :=
                    mul_le_mul_right' (goodLoopRun_total_le_one done body s₀ stepG r) _
                _ = _ := one_mul _
        _ = ENNReal.ofReal ((13 / 32 : ℝ) * δ') *
              ∑' r : ℕ, ENNReal.ofReal ((((r + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun r => ?_
              rw [← ENNReal.ofReal_mul (by linarith)]
              congr 1; unfold baseDelta; ring
        _ ≤ ENNReal.ofReal ((13 / 32 : ℝ) * δ') * ENNReal.ofReal (7 / 4) :=
              mul_le_mul_left' tsum_ofReal_inv_sq_succ_le _
        _ = ENNReal.ofReal ((91 / 128 : ℝ) * δ') := by
              rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
        _ ≤ ENNReal.ofReal δ' := ENNReal.ofReal_le_ofReal (by linarith)
    refine (le_of_eq ?_).trans hfail_bound
    refine tsum_congr fun r => tsum_congr fun t => tsum_congr fun s => ?_
    by_cases hd : done s = none <;> simp [hd]
  · intro t U hne
    obtain ⟨s, hInvs, hds⟩ := GoodSub.whileLoop_support_inv done body s₀ stepG hInv0
      (fun s t s' hI hd h => (hInv_step s t s' hI hd h).1) hne
    have hacc_le : s.acc.card ≤ k := by
      have := Finset.card_le_card hInvs.1
      rwa [P.card_topKSet (le_of_lt hkn)] at this
    have hrem_sub : P.topKSet k \ s.acc ⊆ baseActiveSet s := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      intro hmem
      rcases Finset.mem_union.mp hmem with hA | hR
      · exact hx.2 hA
      · exact (Finset.mem_sdiff.mp (hInvs.2 hR)).2 hx.1
    have hrem_card : (P.topKSet k \ s.acc).card = k - s.acc.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hInvs.1, P.card_topKSet (le_of_lt hkn)]
    have hrem_le : k - s.acc.card ≤ (baseActiveSet s).card := by
      rw [← hrem_card]; exact Finset.card_le_card hrem_sub
    dsimp only [done, baseDone] at hds
    rw [if_neg (by omega : ¬ k < s.acc.card)] at hds
    by_cases hkeq : k = s.acc.card
    · rw [if_pos hkeq] at hds
      have hU : U = s.acc := (Option.some.inj hds).symm
      rw [hU]
      exact Finset.eq_of_subset_of_card_le hInvs.1 (by rw [P.card_topKSet (le_of_lt hkn)]; omega)
    · rw [if_neg hkeq, if_neg (by omega : ¬ (baseActiveSet s).card < k - s.acc.card)] at hds
      by_cases hSeq : k - s.acc.card = (baseActiveSet s).card
      · rw [if_pos hSeq] at hds
        have hU : U = s.acc ∪ baseActiveSet s := (Option.some.inj hds).symm
        have hSe : baseActiveSet s = P.topKSet k \ s.acc :=
          (Finset.eq_of_subset_of_card_le hrem_sub (by rw [hrem_card, hSeq])).symm
        rw [hU, hSe, Finset.union_sdiff_of_subset hInvs.1]
      · rw [if_neg hSeq] at hds; cases hds
  · rw [GoodSub.ofHaltEq_cost]
    refine (GoodSub.whileLoop_cost_le done body s₀ stepG).trans ((le_of_eq ?_).trans hcost_sum)
    refine tsum_congr fun r => tsum_congr fun t => tsum_congr fun s => ?_
    by_cases hd : done s = none <;> simp [hd]

-- ============================================================================
-- Section 11: Lemma 7.1 -- Iterated-Logarithm Convexity Bound
-- ============================================================================

private lemma convexOn_x_log_exp_add_log :
    ConvexOn ℝ (Set.Ici (1 : ℝ)) (fun z => z * Real.log (Real.exp 1 + Real.log z)) := by
  let f : ℝ → ℝ := fun z => z * Real.log (Real.exp 1 + Real.log z)
  let f' : ℝ → ℝ := fun z => Real.log (Real.exp 1 + Real.log z) + (Real.exp 1 + Real.log z)⁻¹
  let f'' : ℝ → ℝ := fun z => (Real.exp 1 + Real.log z - 1) / (z * (Real.exp 1 + Real.log z) ^ 2)
  have hden_pos : ∀ z : ℝ, 1 ≤ z → 0 < Real.exp 1 + Real.log z := by
    intro z hz
    have := Real.log_nonneg hz
    linarith [Real.exp_pos 1]
  have hcont : ContinuousOn f (Set.Ici 1) := by
    refine ContinuousOn.mul continuousOn_id ?_
    refine ContinuousOn.log (ContinuousOn.add continuousOn_const ?_) (fun z hz => (hden_pos z hz).ne')
    exact Real.continuousOn_log.mono (fun z hz => ne_of_gt (lt_of_lt_of_le zero_lt_one hz))
  have hf' : ∀ x ∈ interior (Set.Ici (1 : ℝ)), HasDerivWithinAt f (f' x) (interior (Set.Ici 1)) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
    have hdp : 0 < Real.exp 1 + Real.log x := hden_pos x hx.le
    have h1 : HasDerivAt (fun z => Real.exp 1 + Real.log z) x⁻¹ x := by
      have h := (hasDerivAt_const x (Real.exp 1)).add (Real.hasDerivAt_log hx0)
      rw [zero_add] at h
      exact h
    have h2 : HasDerivAt (fun z => Real.log (Real.exp 1 + Real.log z))
        (x⁻¹ / (Real.exp 1 + Real.log x)) x := h1.log hdp.ne'
    have h3 : HasDerivAt f
        (1 * Real.log (Real.exp 1 + Real.log x) + x * (x⁻¹ / (Real.exp 1 + Real.log x))) x :=
      (hasDerivAt_id x).mul h2
    have heq : 1 * Real.log (Real.exp 1 + Real.log x) + x * (x⁻¹ / (Real.exp 1 + Real.log x)) = f' x := by
      dsimp only [f']
      field_simp [hx0, hdp.ne']
    rw [heq] at h3
    exact h3.hasDerivWithinAt
  have hf'' : ∀ x ∈ interior (Set.Ici (1 : ℝ)), HasDerivWithinAt f' (f'' x) (interior (Set.Ici 1)) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
    have hdp : 0 < Real.exp 1 + Real.log x := hden_pos x hx.le
    have h1 : HasDerivAt (fun z => Real.exp 1 + Real.log z) x⁻¹ x := by
      have h := (hasDerivAt_const x (Real.exp 1)).add (Real.hasDerivAt_log hx0)
      rw [zero_add] at h
      exact h
    have h2 : HasDerivAt (fun z => Real.log (Real.exp 1 + Real.log z))
        (x⁻¹ / (Real.exp 1 + Real.log x)) x := h1.log hdp.ne'
    have h3 : HasDerivAt (fun z => (Real.exp 1 + Real.log z)⁻¹)
        (-(x⁻¹) / (Real.exp 1 + Real.log x) ^ 2) x := h1.inv hdp.ne'
    have h4 : HasDerivAt f'
        (x⁻¹ / (Real.exp 1 + Real.log x) + -(x⁻¹) / (Real.exp 1 + Real.log x) ^ 2) x := h2.add h3
    have heq : x⁻¹ / (Real.exp 1 + Real.log x) + -(x⁻¹) / (Real.exp 1 + Real.log x) ^ 2 = f'' x := by
      dsimp only [f'']
      field_simp [hx0, hdp.ne']; ring
    rw [heq] at h4
    exact h4.hasDerivWithinAt
  have hf''0 : ∀ x ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ f'' x := by
    intro x hx
    rw [interior_Ici] at hx
    dsimp only [f'']
    have hxpos : 0 < x := lt_trans zero_lt_one hx
    have hnum : 0 ≤ Real.exp 1 + Real.log x - 1 := by
      have := Real.log_nonneg hx.le
      linarith [exp_one_gt_256]
    exact div_nonneg hnum (mul_nonneg hxpos.le (sq_nonneg _))
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 1) hcont hf' hf'' hf''0

lemma iterated_log_convexity {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i, 4 ≤ x i) {D : ℝ} (hD : Real.log 2 ≤ D) :
    let H := ∑ i : Fin n, x i
    let L := ∑ i : Fin n, x i * (D + Real.log (Real.log (Real.exp (Real.exp 1) * Real.sqrt (x i))))
    let u := L / (4 * (n : ℝ) * D)
    1 < u ∧ H * Real.log (Real.log (Real.exp (Real.exp 1) * u)) ≤ 4 * L := by
  intro H L u
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD_pos : 0 < D := lt_of_lt_of_le hlog2_pos hD
  have hlog_ee : ∀ z : ℝ, 0 < z → Real.log (Real.exp (Real.exp 1) * z) = Real.exp 1 + Real.log z := by
    intro z hz
    rw [Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp]
  have hll_sqrt_gt1 : ∀ z : ℝ, 4 ≤ z →
      1 < Real.log (Real.log (Real.exp (Real.exp 1) * Real.sqrt z)) := by
    intro z hz
    have hsq2 : 2 ≤ Real.sqrt z := by
      have h4 : Real.sqrt 4 ≤ Real.sqrt z := Real.sqrt_le_sqrt hz
      have h4eq : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hpos : 0 < Real.sqrt z := by linarith
    rw [hlog_ee _ hpos]
    have hl2 : Real.log 2 ≤ Real.log (Real.sqrt z) := Real.log_le_log (by norm_num) hsq2
    have hgt_e : Real.exp 1 < Real.exp 1 + Real.log (Real.sqrt z) := by
      linarith [log_two_gt_two_thirds]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (Real.exp 1 + Real.log (Real.sqrt z)) :=
          Real.log_lt_log (Real.exp_pos 1) hgt_e
  have hL_gt : 4 * (n : ℝ) * (D + 1) < L := by
    have hcard : (∑ _i : Fin n, (4 : ℝ) * (D + 1)) = 4 * (n : ℝ) * (D + 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [← hcard]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    · have h1 := hll_sqrt_gt1 (x i) (hx i)
      have hxi := hx i
      nlinarith
    · have h1 := hll_sqrt_gt1 (x ⟨0, by omega⟩) (hx ⟨0, by omega⟩)
      have hxi := hx ⟨0, by omega⟩
      nlinarith
  have hu_gt1 : 1 < u := by
    dsimp only [u]
    rw [one_lt_div (by positivity)]
    nlinarith
  refine ⟨hu_gt1, ?_⟩
  have hsum_phi_le : (∑ i : Fin n, x i * Real.log (Real.log (Real.exp (Real.exp 1) * x i))) ≤ 2 * L := by
    have hpt : ∀ i : Fin n,
        x i * Real.log (Real.log (Real.exp (Real.exp 1) * x i)) ≤
        2 * (x i * (D + Real.log (Real.log (Real.exp (Real.exp 1) * Real.sqrt (x i))))) := by
      intro i
      have hxi := hx i
      have hxi_pos : 0 < x i := by linarith
      have hsq_pos : 0 < Real.sqrt (x i) := Real.sqrt_pos.mpr hxi_pos
      have h1 : Real.log (Real.exp (Real.exp 1) * x i) ≤
          2 * Real.log (Real.exp (Real.exp 1) * Real.sqrt (x i)) := by
        rw [hlog_ee _ hxi_pos, hlog_ee _ hsq_pos, Real.log_sqrt hxi_pos.le]
        linarith [Real.exp_pos 1]
      have hinner_pos : 0 < Real.log (Real.exp (Real.exp 1) * Real.sqrt (x i)) := by
        rw [hlog_ee _ hsq_pos, Real.log_sqrt hxi_pos.le]
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x i)
        linarith [Real.exp_pos 1]
      have h2 : Real.log (Real.log (Real.exp (Real.exp 1) * x i)) ≤
          Real.log 2 + Real.log (Real.log (Real.exp (Real.exp 1) * Real.sqrt (x i))) := by
        calc Real.log (Real.log (Real.exp (Real.exp 1) * x i))
            ≤ Real.log (2 * Real.log (Real.exp (Real.exp 1) * Real.sqrt (x i))) :=
              Real.log_le_log (by rw [hlog_ee _ hxi_pos]; linarith [Real.exp_pos 1, Real.log_nonneg (by linarith : (1 : ℝ) ≤ x i)]) h1
          _ = Real.log 2 + Real.log (Real.log (Real.exp (Real.exp 1) * Real.sqrt (x i))) :=
              Real.log_mul (by norm_num) hinner_pos.ne'
      have hgt1 := hll_sqrt_gt1 (x i) hxi
      have h3 : Real.log (Real.log (Real.exp (Real.exp 1) * x i)) ≤
          2 * Real.log (Real.log (Real.exp (Real.exp 1) * Real.sqrt (x i))) := by
        linarith [log_two_lt_one]
      nlinarith
    calc (∑ i : Fin n, x i * Real.log (Real.log (Real.exp (Real.exp 1) * x i)))
        ≤ ∑ i : Fin n, 2 * (x i * (D + Real.log (Real.log (Real.exp (Real.exp 1) * Real.sqrt (x i))))) :=
          Finset.sum_le_sum (fun i _ => hpt i)
      _ = 2 * L := (Finset.mul_sum _ _ _).symm
  have hH_ge : 4 * (n : ℝ) ≤ H := by
    have hcard : (∑ _i : Fin n, (4 : ℝ)) = 4 * (n : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [← hcard]
    exact Finset.sum_le_sum (fun i _ => hx i)
  have hxbar_ge4 : 4 ≤ H / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hH_ge
  have hxbar_pos : 0 < H / (n : ℝ) := by linarith
  have hH_pos : 0 < H := by linarith
  have hjensen : H * Real.log (Real.log (Real.exp (Real.exp 1) * (H / (n : ℝ)))) ≤ 2 * L := by
    have hj := convexOn_x_log_exp_add_log.map_sum_le
      (t := (Finset.univ : Finset (Fin n)))
      (w := fun _ => (n : ℝ)⁻¹)
      (p := x)
      (fun _ _ => inv_nonneg.mpr hn_pos.le)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
      (fun i _ => show (1 : ℝ) ≤ x i by linarith [hx i])
    have hcenter : (∑ i : Fin n, (n : ℝ)⁻¹ • x i) = H / (n : ℝ) := by
      simp only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]; rfl
    rw [hcenter] at hj
    have hrhs : (∑ i : Fin n, (n : ℝ)⁻¹ • (x i * Real.log (Real.exp 1 + Real.log (x i)))) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, x i * Real.log (Real.log (Real.exp (Real.exp 1) * x i)) := by
      simp only [smul_eq_mul, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hlog_ee _ (by linarith [hx i])]
    rw [hrhs] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hn_pos.le
    calc H * Real.log (Real.log (Real.exp (Real.exp 1) * (H / (n : ℝ))))
        = (n : ℝ) * (H / (n : ℝ) * Real.log (Real.exp 1 + Real.log (H / (n : ℝ)))) := by
          rw [hlog_ee _ hxbar_pos]; field_simp [hn_pos.ne']
      _ ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i * Real.log (Real.log (Real.exp (Real.exp 1) * x i))) := hmul
      _ = ∑ i : Fin n, x i * Real.log (Real.log (Real.exp (Real.exp 1) * x i)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
      _ ≤ 2 * L := hsum_phi_le
  by_cases hcase : u ≤ (H / (n : ℝ)) ^ 2
  · have h1 : Real.log (Real.exp (Real.exp 1) * u) ≤
        2 * Real.log (Real.exp (Real.exp 1) * (H / (n : ℝ))) := by
      rw [hlog_ee _ (by linarith), hlog_ee _ hxbar_pos]
      have hlu : Real.log u ≤ 2 * Real.log (H / (n : ℝ)) := by
        calc Real.log u ≤ Real.log ((H / (n : ℝ)) ^ 2) := Real.log_le_log (by linarith) hcase
          _ = 2 * Real.log (H / (n : ℝ)) := by rw [Real.log_pow]; push_cast; ring
      linarith [Real.exp_pos 1]
    have hinner_u_pos : 0 < Real.log (Real.exp (Real.exp 1) * u) := by
      rw [hlog_ee _ (by linarith)]
      linarith [Real.exp_pos 1, Real.log_nonneg hu_gt1.le]
    have hinner_xb_gt_e : Real.exp 1 < Real.log (Real.exp (Real.exp 1) * (H / (n : ℝ))) := by
      rw [hlog_ee _ hxbar_pos]
      have hl : 0 < Real.log (H / (n : ℝ)) := Real.log_pos (by linarith)
      linarith
    have hll_xb_gt1 : 1 < Real.log (Real.log (Real.exp (Real.exp 1) * (H / (n : ℝ)))) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (Real.log (Real.exp (Real.exp 1) * (H / (n : ℝ)))) :=
            Real.log_lt_log (Real.exp_pos 1) hinner_xb_gt_e
    have h2 : Real.log (Real.log (Real.exp (Real.exp 1) * u)) ≤
        2 * Real.log (Real.log (Real.exp (Real.exp 1) * (H / (n : ℝ)))) := by
      have hle := Real.log_le_log hinner_u_pos h1
      rw [Real.log_mul (by norm_num) (lt_trans (Real.exp_pos 1) hinner_xb_gt_e).ne'] at hle
      linarith [log_two_lt_one]
    have hmul := mul_le_mul_of_nonneg_left h2 hH_pos.le
    linarith
  · push_neg at hcase
    have hxb_lt : H / (n : ℝ) < Real.sqrt u := by
      have hsq := Real.sqrt_lt_sqrt (by positivity) hcase
      rwa [Real.sqrt_sq hxbar_pos.le] at hsq
    have hsqrt_gt1 : 1 < Real.sqrt u := by
      have := Real.sqrt_lt_sqrt (by norm_num) hu_gt1
      rwa [Real.sqrt_one] at this
    have hll_u_lt : Real.log (Real.log (Real.exp (Real.exp 1) * u)) < 2 * Real.sqrt u := by
      have hy_pos : 0 < Real.log (Real.exp (Real.exp 1) * u) := by
        rw [hlog_ee _ (by linarith)]
        linarith [Real.exp_pos 1, Real.log_nonneg hu_gt1.le]
      have h1 := log_le_div_exp_one hy_pos
      rw [hlog_ee _ (by linarith), add_div, div_self (Real.exp_pos 1).ne'] at h1
      have h2 := log_lt_sqrt (by linarith : 0 < u)
      have h3 : Real.log u / Real.exp 1 < Real.sqrt u / Real.exp 1 :=
        div_lt_div_of_pos_right h2 (Real.exp_pos 1)
      have h4 : Real.sqrt u / Real.exp 1 < Real.sqrt u := by
        rw [div_lt_iff₀ (Real.exp_pos 1)]
        have := exp_one_gt_256
        nlinarith
      rw [hlog_ee _ (by linarith)]
      linarith
    have hL_eq : L = 4 * (n : ℝ) * D * u := by
      dsimp only [u]; field_simp [hn_pos.ne', hD_pos.ne']
    have h2H_lt_L : 2 * H * Real.sqrt u < L := by
      have hH_lt : H < (n : ℝ) * Real.sqrt u := by
        have := (div_lt_iff₀ hn_pos).mp hxb_lt; linarith
      have hsq_sq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
      have h1 : 2 * H * Real.sqrt u < 2 * (n : ℝ) * u := by
        calc 2 * H * Real.sqrt u
            < 2 * ((n : ℝ) * Real.sqrt u) * Real.sqrt u := by nlinarith
          _ = 2 * (n : ℝ) * (Real.sqrt u * Real.sqrt u) := by ring
          _ = 2 * (n : ℝ) * u := by rw [hsq_sq]
      have h4D : 2 < 4 * D := by linarith [log_two_gt_two_thirds]
      have hnu : 0 < (n : ℝ) * u := by positivity
      have h2 : 2 * (n : ℝ) * u < 4 * (n : ℝ) * D * u := by nlinarith
      linarith
    have hfinal : H * Real.log (Real.log (Real.exp (Real.exp 1) * u)) < 2 * H * Real.sqrt u := by
      have := mul_lt_mul_of_pos_left hll_u_lt hH_pos
      linarith
    have hL_pos : 0 < L := by nlinarith
    linarith

-- ============================================================================
-- Section 12: Layer 5 -- Doubling-Budget Wrapper M and Main Theorem
-- ============================================================================

def C_main : ℕ := 3096 * C_0

lemma C_main_eq : C_main = 409216462857216 := by
  unfold C_main; rw [C_0_eq]

def wrapperB1 (n k : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (32 * (C_0 : ℝ) * (n : ℝ) * (Real.log ((k : ℝ) / δ) + 2))

def wrapperB (n k : ℕ) (δ : ℝ) (m : ℕ) : ℕ :=
  2 ^ m * wrapperB1 n k δ

def wrapperDelta (δ : ℝ) (m : ℕ) : ℝ :=
  δ / (4 * ((m + 1 : ℕ) : ℝ) ^ 2)

lemma wrapperDelta_pos {δ : ℝ} (hδ0 : 0 < δ) (m : ℕ) : 0 < wrapperDelta δ m := by
  unfold wrapperDelta; positivity

lemma wrapperDelta_lt_eighth {δ : ℝ} (hδ1 : δ < 1 / 2) (m : ℕ) : wrapperDelta δ m < 1 / 8 := by
  unfold wrapperDelta
  have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hden : (4 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  linarith

lemma wrapperB1_pos {n k : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 ≤ wrapperB1 n k δ := by
  have hlog : 0 < Real.log ((k : ℝ) / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith))
  have hC0 : (1 : ℝ) ≤ (C_0 : ℝ) := C_0_ge_one
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC0n : (2 : ℝ) ≤ (C_0 : ℝ) * (n : ℝ) := by nlinarith
  have hgt1 : (1 : ℝ) < 32 * (C_0 : ℝ) * (n : ℝ) * (Real.log ((k : ℝ) / δ) + 2) := by nlinarith
  have hceil := Nat.le_ceil (32 * (C_0 : ℝ) * (n : ℝ) * (Real.log ((k : ℝ) / δ) + 2))
  exact Nat.one_le_iff_ne_zero.mpr fun h0 => by
    unfold wrapperB1 at h0
    rw [h0, Nat.cast_zero] at hceil
    linarith

lemma wrapperB_pos {n k : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (m : ℕ) : 1 ≤ wrapperB n k δ m := by
  unfold wrapperB
  have h1 := wrapperB1_pos hn hk1 hδ0 hδ1
  have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  exact Nat.mul_pos h2 h1

-- Standalone analytic budget-threshold lemma (Steps 1 & 2 of Section 7.2)
private lemma wrapper_budget_threshold {n k : ℕ} {δ : ℝ}
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {H L : ℝ} (hH_pos : 0 < H) (hH_mul_lt_L : (1 + Real.log 2) * H < L)
    (hu_gt1 : 1 < L / (4 * (n : ℝ) * Real.log ((k : ℝ) / δ)))
    (hconv : H * Real.log (Real.log (Real.exp (Real.exp 1) * (L / (4 * (n : ℝ) * Real.log ((k : ℝ) / δ))))) ≤ 4 * L) :
    let D := Real.log ((k : ℝ) / δ)
    let u := L / (4 * (n : ℝ) * D)
    let m_0 := Nat.ceil (Real.log u / Real.log 2) + 4
    let T : ℕ → ℝ := fun m => (C_0 : ℝ) * (L + H * Real.log (4 * ((m + 1 : ℕ) : ℝ) ^ 2))
    (wrapperB n k δ m_0 : ℝ) < 1032 * (C_0 : ℝ) * L ∧
    ∀ d : ℕ, 8 * T (m_0 + d) ≤ (wrapperB n k δ (m_0 + d) : ℝ) := by
  intro D u m_0 T
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD_gt_log2 : Real.log 2 < D := by
    refine Real.log_lt_log (by norm_num) ?_
    rw [lt_div_iff₀ hδ0]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hD_pos : 0 < D := lt_trans hlog2_pos hD_gt_log2
  have hH_lt_L : H < L := by nlinarith
  have hL_pos : 0 < L := lt_trans hH_pos hH_lt_L
  have hC0_pos : (0 : ℝ) < (C_0 : ℝ) := C_0_pos
  have hB_m0_ge : 128 * (C_0 : ℝ) * L ≤ (wrapperB n k δ m_0 : ℝ) := by
    have hm0_ge : Real.log u / Real.log 2 + 4 ≤ (m_0 : ℝ) := by
      have hc := Nat.le_ceil (Real.log u / Real.log 2)
      dsimp only [m_0]; push_cast; linarith
    have hpow_ge : 16 * u ≤ (2 : ℝ) ^ m_0 := by
      have hmul : Real.log u + 4 * Real.log 2 ≤ (m_0 : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hm0_ge hlog2_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne'] at this
        exact this
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_add, Real.exp_log (by linarith), show 4 * Real.log 2 = (4 : ℕ) * Real.log 2 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
      norm_num at hexp
      linarith
    have hB1_ge : 32 * (C_0 : ℝ) * (n : ℝ) * D ≤ (wrapperB1 n k δ : ℝ) := by
      have hc := Nat.le_ceil (32 * (C_0 : ℝ) * (n : ℝ) * (D + 2))
      have h1 : 32 * (C_0 : ℝ) * (n : ℝ) * D ≤ 32 * (C_0 : ℝ) * (n : ℝ) * (D + 2) := by nlinarith
      exact h1.trans hc
    have hcast : (wrapperB n k δ m_0 : ℝ) = (2 : ℝ) ^ m_0 * (wrapperB1 n k δ : ℝ) := by
      unfold wrapperB; push_cast; rfl
    rw [hcast]
    have hprod : (16 * u) * (32 * (C_0 : ℝ) * (n : ℝ) * D) = 128 * (C_0 : ℝ) * L := by
      dsimp only [u]; field_simp [hn_pos.ne', hD_pos.ne']; ring
    rw [← hprod]
    exact mul_le_mul hpow_ge hB1_ge (by positivity) (by positivity)
  have h8T_m0_lt : 8 * T m_0 < 128 * (C_0 : ℝ) * L := by
    have hm1_lt : ((m_0 + 1 : ℕ) : ℝ) < 5 * Real.log (Real.exp (Real.exp 1) * u) := by
      have hlu_nn : 0 ≤ Real.log u / Real.log 2 := div_nonneg (Real.log_nonneg hu_gt1.le) hlog2_pos.le
      have hceil_lt := Nat.ceil_lt_add_one hlu_nn
      have hm1_lt' : ((m_0 + 1 : ℕ) : ℝ) < Real.log u / Real.log 2 + 6 := by
        dsimp only [m_0]; push_cast; linarith
      have hinv_lt : (Real.log 2)⁻¹ < 5 := by
        rw [inv_lt_comm₀ hlog2_pos (by norm_num)]
        linarith [log_two_gt_two_thirds]
      have hlu_pos : 0 < Real.log u := Real.log_pos hu_gt1
      have hdiv_lt : Real.log u / Real.log 2 < 5 * Real.log u := by
        rw [div_eq_mul_inv]
        have := mul_lt_mul_of_pos_left hinv_lt hlu_pos
        linarith
      have h6_lt : (6 : ℝ) < 5 * Real.exp 1 := by linarith [exp_one_gt_256]
      have hlog_ee : Real.log (Real.exp (Real.exp 1) * u) = Real.exp 1 + Real.log u := by
        rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
      linarith
    have hlog_ee_pos : 0 < Real.log (Real.exp (Real.exp 1) * u) := by
      rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
      linarith [Real.exp_pos 1, Real.log_nonneg hu_gt1.le]
    have hlog_m1 : Real.log ((m_0 + 1 : ℕ) : ℝ) <
        Real.log 5 + Real.log (Real.log (Real.exp (Real.exp 1) * u)) := by
      calc Real.log ((m_0 + 1 : ℕ) : ℝ)
          < Real.log (5 * Real.log (Real.exp (Real.exp 1) * u)) :=
            Real.log_lt_log (by positivity) hm1_lt
        _ = Real.log 5 + Real.log (Real.log (Real.exp (Real.exp 1) * u)) :=
            Real.log_mul (by norm_num) hlog_ee_pos.ne'
    have hlog100 : Real.log 100 < 5 := by
      calc Real.log 100 < Real.log (Real.exp 5) := Real.log_lt_log (by norm_num) hundred_lt_exp_five
        _ = 5 := Real.log_exp 5
    have hlog4m : Real.log (4 * ((m_0 + 1 : ℕ) : ℝ) ^ 2) <
        5 + 2 * Real.log (Real.log (Real.exp (Real.exp 1) * u)) := by
      have hm1_pos : (0 : ℝ) < ((m_0 + 1 : ℕ) : ℝ) := by positivity
      have hsplit : Real.log (4 * ((m_0 + 1 : ℕ) : ℝ) ^ 2) =
          Real.log 4 + 2 * Real.log ((m_0 + 1 : ℕ) : ℝ) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hm1_pos.ne'), Real.log_pow]; norm_num
      have h100 : Real.log 4 + 2 * Real.log 5 = Real.log 100 := by
        rw [show (100 : ℝ) = 4 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow]; norm_num
      linarith
    have hHlog : H * Real.log (4 * ((m_0 + 1 : ℕ) : ℝ) ^ 2) < 13 * L := by
      have h1 := mul_lt_mul_of_pos_left hlog4m hH_pos
      linarith
    dsimp only [T]
    nlinarith
  have hB_m0_lt : (wrapperB n k δ m_0 : ℝ) < 1032 * (C_0 : ℝ) * L := by
    have hlu_nn : 0 ≤ Real.log u / Real.log 2 := div_nonneg (Real.log_nonneg hu_gt1.le) hlog2_pos.le
    have hm0_lt : (m_0 : ℝ) < Real.log u / Real.log 2 + 5 := by
      have := Nat.ceil_lt_add_one hlu_nn
      dsimp only [m_0]; push_cast; linarith
    have hpow_lt : (2 : ℝ) ^ m_0 < 32 * u := by
      have hmul : (m_0 : ℝ) * Real.log 2 < Real.log u + 5 * Real.log 2 := by
        have := mul_lt_mul_of_pos_right hm0_lt hlog2_pos
        rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne'] at this
        exact this
      have hexp := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_add, Real.exp_log (by linarith), show 5 * Real.log 2 = (5 : ℕ) * Real.log 2 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
      norm_num at hexp
      linarith
    have hB1_lt : (wrapperB1 n k δ : ℝ) < 129 * (C_0 : ℝ) * (n : ℝ) * D := by
      have hceil_lt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 32 * (C_0 : ℝ) * (n : ℝ) * (D + 2) by positivity)
      have hD2 : D + 2 < 4 * D := by linarith [log_two_gt_two_thirds]
      have hC01 : (1 : ℝ) ≤ (C_0 : ℝ) := C_0_ge_one
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hC0n : (2 : ℝ) ≤ (C_0 : ℝ) * (n : ℝ) := by nlinarith
      have hD23 : (2 : ℝ) / 3 < D := lt_trans log_two_gt_two_thirds hD_gt_log2
      have h1_le : 1 < (C_0 : ℝ) * (n : ℝ) * D := by nlinarith
      have hmul : 32 * (C_0 : ℝ) * (n : ℝ) * (D + 2) < 128 * (C_0 : ℝ) * (n : ℝ) * D := by nlinarith only [hD2, hC0n]
      unfold wrapperB1
      linarith
    have hcast : (wrapperB n k δ m_0 : ℝ) = (2 : ℝ) ^ m_0 * (wrapperB1 n k δ : ℝ) := by
      unfold wrapperB; push_cast; rfl
    rw [hcast]
    have hprod : (32 * u) * (129 * (C_0 : ℝ) * (n : ℝ) * D) = 1032 * (C_0 : ℝ) * L := by
      dsimp only [u]; field_simp [hn_pos.ne', hD_pos.ne']; ring
    rw [← hprod]
    exact mul_lt_mul'' hpow_lt hB1_lt (by positivity) (by positivity)
  have hT_double : ∀ m : ℕ, T (m + 1) < 2 * T m := by
    intro m
    have hdiff_log : Real.log (4 * ((m + 2 : ℕ) : ℝ) ^ 2) - Real.log (4 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
        2 * Real.log 2 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have hratio : 4 * ((m + 2 : ℕ) : ℝ) ^ 2 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]
        have hle : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show m + 2 ≤ 2 * (m + 1) by omega)
        have hsq : ((m + 2 : ℕ) : ℝ) ^ 2 ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle 2
        linarith
      calc Real.log (4 * ((m + 2 : ℕ) : ℝ) ^ 2 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2))
          ≤ Real.log 4 := Real.log_le_log (by positivity) hratio
        _ = 2 * Real.log 2 := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlog4_ge0 : 0 ≤ Real.log (4 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      refine Real.log_nonneg ?_
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hsq : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hm1
      linarith
    have hHdiff : H * (Real.log (4 * ((m + 2 : ℕ) : ℝ) ^ 2) - Real.log (4 * ((m + 1 : ℕ) : ℝ) ^ 2)) < L := by
      have h1 := mul_le_mul_of_nonneg_left hdiff_log hH_pos.le
      have h2 : 2 * Real.log 2 < 1 + Real.log 2 := by linarith [log_two_lt_one]
      have h3 := mul_lt_mul_of_pos_left h2 hH_pos
      linarith
    have hdiff_T : T (m + 1) - T m < (C_0 : ℝ) * L := by
      have heq : T (m + 1) - T m =
          (C_0 : ℝ) * (H * (Real.log (4 * ((m + 2 : ℕ) : ℝ) ^ 2) - Real.log (4 * ((m + 1 : ℕ) : ℝ) ^ 2))) := by
        dsimp only [T]; ring
      rw [heq]
      exact mul_lt_mul_of_pos_left hHdiff hC0_pos
    have hCL_le : (C_0 : ℝ) * L ≤ T m := by
      dsimp only [T]
      have hnn : 0 ≤ H * Real.log (4 * ((m + 1 : ℕ) : ℝ) ^ 2) := mul_nonneg hH_pos.le hlog4_ge0
      exact mul_le_mul_of_nonneg_left (by linarith) hC0_pos.le
    linarith
  refine ⟨hB_m0_lt, fun d => ?_⟩
  induction d with
  | zero => simpa using le_trans h8T_m0_lt.le hB_m0_ge
  | succ d ih =>
    have hB2 : (wrapperB n k δ (m_0 + (d + 1)) : ℝ) = 2 * (wrapperB n k δ (m_0 + d) : ℝ) := by
      unfold wrapperB; rw [show m_0 + (d + 1) = (m_0 + d) + 1 by omega, pow_succ']
      push_cast; ring
    rw [hB2, show m_0 + (d + 1) = (m_0 + d) + 1 by omega]
    linarith [hT_double (m_0 + d)]

abbrev WrapperState (n : ℕ) := ℕ × Option (Finset (Fin n))

def wrapperDone {n : ℕ} (s : WrapperState n) : Option (Finset (Fin n)) := s.2

def wrapperPhaseProd (n k : ℕ) (δ : ℝ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (m : ℕ) : ProdAlg n (WrapperState n) :=
  let B := wrapperB n k δ m
  let A_m := baseAlgoProd n k (wrapperDelta δ m) hn hk1 h2k
    (wrapperDelta_pos hδ0 m) (lt_trans (wrapperDelta_lt_eighth hδ1 m) (by norm_num))
  (A_m.withBudgetSucc (B - 1)).map (fun o => (m + 1, o))

def wrapperBody (n k : ℕ) (δ : ℝ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (s : WrapperState n) : ProdAlg n (WrapperState n) :=
  wrapperPhaseProd n k δ hn hk1 h2k hδ0 hδ1 s.1

def wrapperAlg (n k : ℕ) (δ : ℝ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) : SeqAlg n (Finset (Fin n)) :=
  SeqAlg.whileLoop wrapperDone (wrapperBody n k δ hn hk1 h2k hδ0 hδ1) (0, none)

-- Exact operational characterization of one phase of wrapperAlg
lemma haltProb_wrapperPhaseProd {n k : ℕ} {δ : ℝ} (P : AdmissibleMatrix n)
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (m t : ℕ) (s' : WrapperState n) :
    let B := wrapperB n k δ m
    let A_m := baseAlgoProd n k (wrapperDelta δ m) hn hk1 h2k
      (wrapperDelta_pos hδ0 m) (lt_trans (wrapperDelta_lt_eighth hδ1 m) (by norm_num))
    haltProb (wrapperPhaseProd n k δ hn hk1 h2k hδ0 hδ1 m).toSeqAlg P t s' =
      if s'.1 = m + 1 then haltProb (A_m.toSeqAlg.withBudget B) P t s'.2 else 0 := by
  intro B A_m
  dsimp only [wrapperPhaseProd]
  rw [haltProb_prodAlg_map, haltProb_map]
  have hB : B - 1 + 1 = B := Nat.sub_add_cancel (wrapperB_pos hn hk1 hδ0 hδ1 m)
  rcases s' with ⟨m', o⟩
  by_cases hm : m' = m + 1
  · subst hm
    rw [if_pos rfl, tsum_eq_single o]
    · rw [if_pos rfl, haltProb_prodAlg_withBudgetSucc, hB]
    · intro o' hne
      rw [if_neg (fun heq => hne (Prod.mk.inj heq).2.symm)]
  · rw [if_neg hm]
    refine ENNReal.tsum_eq_zero.mpr fun o' => ?_
    rw [if_neg (fun heq => hm (Prod.mk.inj heq).1)]

lemma wrapperPhaseProd_nonterm_and_cost {n k : ℕ} {δ : ℝ} (P : AdmissibleMatrix n)
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (m : ℕ) :
    nontermProb (wrapperPhaseProd n k δ hn hk1 h2k hδ0 hδ1 m).toSeqAlg P = 0 ∧
      expectedCost (wrapperPhaseProd n k δ hn hk1 h2k hδ0 hδ1 m).toSeqAlg P ≤
        (wrapperB n k δ m : ℝ≥0∞) := by
  set B := wrapperB n k δ m
  set A_m := baseAlgoProd n k (wrapperDelta δ m) hn hk1 h2k
    (wrapperDelta_pos hδ0 m) (lt_trans (wrapperDelta_lt_eighth hδ1 m) (by norm_num))
  have htot_eq : (∑' t : ℕ, ∑' s' : WrapperState n,
      haltProb (wrapperPhaseProd n k δ hn hk1 h2k hδ0 hδ1 m).toSeqAlg P t s') = 1 := by
    have h1 : ∀ t : ℕ,
        (∑' s' : WrapperState n, haltProb (wrapperPhaseProd n k δ hn hk1 h2k hδ0 hδ1 m).toSeqAlg P t s') =
        ∑' o : Option (Finset (Fin n)), haltProb (A_m.toSeqAlg.withBudget B) P t o := by
      intro t
      rw [ENNReal.tsum_prod']
      rw [tsum_eq_single (m + 1)]
      · refine tsum_congr fun o => by rw [haltProb_wrapperPhaseProd]; simp [A_m, B]
      · intro m' hne
        exact ENNReal.tsum_eq_zero.mpr fun o => by rw [haltProb_wrapperPhaseProd]; simp [hne]
    simp_rw [h1]
    have htot := tsum_tsum_haltProb_add_nontermProb (A_m.toSeqAlg.withBudget B) P
    rwa [nontermProb_withBudget, add_zero] at htot
  have hnt : nontermProb (wrapperPhaseProd n k δ hn hk1 h2k hδ0 hδ1 m).toSeqAlg P = 0 := by
    have htot := tsum_tsum_haltProb_add_nontermProb (wrapperPhaseProd n k δ hn hk1 h2k hδ0 hδ1 m).toSeqAlg P
    rw [htot_eq] at htot
    have : (1 : ℝ≥0∞) + nontermProb (wrapperPhaseProd n k δ hn hk1 h2k hδ0 hδ1 m).toSeqAlg P = 1 + 0 := by
      rw [add_zero]; exact htot
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp this
  refine ⟨hnt, ?_⟩
  rw [expectedCost_eq_tsum, hnt, mul_zero, add_zero, ENNReal.tsum_prod']
  calc (∑' t : ℕ, ∑' s' : WrapperState n,
          (t : ℝ≥0∞) * haltProb (wrapperPhaseProd n k δ hn hk1 h2k hδ0 hδ1 m).toSeqAlg P t s')
      ≤ ∑' t : ℕ, ∑' s' : WrapperState n,
          (B : ℝ≥0∞) * haltProb (wrapperPhaseProd n k δ hn hk1 h2k hδ0 hδ1 m).toSeqAlg P t s' := by
        refine ENNReal.tsum_le_tsum fun t => ENNReal.tsum_le_tsum fun s' => ?_
        by_cases hle : t ≤ B
        · exact mul_le_mul_right' (by exact_mod_cast hle) _
        · rw [haltProb_wrapperPhaseProd]
          split_ifs
          · rcases s' with ⟨m', _ | U⟩
            · rw [haltProb_withBudget_none, if_neg (by omega), mul_zero, mul_zero]
            · rw [haltProb_withBudget_some, if_neg hle, mul_zero, mul_zero]
          · simp
    _ = (B : ℝ≥0∞) * (∑' t : ℕ, ∑' s' : WrapperState n,
          haltProb (wrapperPhaseProd n k δ hn hk1 h2k hδ0 hδ1 m).toSeqAlg P t s') := by
        simp_rw [ENNReal.tsum_mul_left]
    _ = (B : ℝ≥0∞) := by rw [htot_eq, mul_one]

-- Main Theorem for Wrapper Algorithm M
theorem wrapperAlg_guarantee {n k : ℕ} {δ : ℝ} (P : AdmissibleMatrix n)
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let hkn : k < n := by omega
    let A := wrapperAlg n k δ hn hk1 h2k hδ0 hδ1
    ENNReal.ofReal (1 - δ) ≤ successProb A P (P.topKSet k) ∧
    expectedCost A P ≤ ENNReal.ofReal ((C_main : ℝ) *
      ∑ i : Fin n, (P.gap k hk1 hkn i)⁻¹ ^ 2 *
        (Real.log ((k : ℝ) / δ) +
          Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i)))) := by
  intro hkn A
  let body := wrapperBody n k δ hn hk1 h2k hδ0 hδ1
  let s₀ : WrapperState n := (0, none)
  let A_phase : ℕ → ProdAlg n (Finset (Fin n)) := fun m =>
    baseAlgoProd n k (wrapperDelta δ m) hn hk1 h2k
      (wrapperDelta_pos hδ0 m) (lt_trans (wrapperDelta_lt_eighth hδ1 m) (by norm_num))
  let p_abort : ℕ → ℝ≥0∞ := fun m =>
    haltProb ((A_phase m).toSeqAlg.withBudget (wrapperB n k δ m)) P (wrapperB n k δ m) none
  have hp_abort_le1 : ∀ m : ℕ, p_abort m ≤ 1 := fun m => by
    calc p_abort m
        ≤ ∑' t : ℕ, ∑' o : Option (Finset (Fin n)),
            haltProb ((A_phase m).toSeqAlg.withBudget (wrapperB n k δ m)) P t o := by
          refine le_trans ?_ (ENNReal.le_tsum (wrapperB n k δ m))
          exact ENNReal.le_tsum (none : Option (Finset (Fin n)))
      _ ≤ 1 := tsum_haltProb_le_one _ P
  -- Track loopRun on active states (m, none)
  have hloop_idx : ∀ (iter t m : ℕ), m ≠ iter →
      loopRun wrapperDone body P iter t s₀ (m, none) = 0 := by
    intro iter
    induction iter with
    | zero =>
      intro t m hm
      dsimp only [loopRun, s₀]
      rw [if_neg (fun h => hm (Prod.mk.inj h.2).1)]
    | succ iter ih =>
      intro t m hm
      dsimp only [loopRun]
      refine Finset.sum_eq_zero fun t₁ _ => ENNReal.tsum_eq_zero.mpr fun s => ?_
      split_ifs with hd
      · rcases s with ⟨m0, o⟩
        dsimp only [wrapperDone] at hd; subst hd
        by_cases hm0 : m0 = iter
        · subst hm0
          dsimp only [body, wrapperBody]
          rw [haltProb_wrapperPhaseProd, if_neg hm, mul_zero]
        · rw [ih t₁ m0 hm0, zero_mul]
      · rfl
  let reachProb : ℕ → ℝ≥0∞ := fun m =>
    ∑' t : ℕ, loopRun wrapperDone body P m t s₀ (m, none)
  have hreach_zero : reachProb 0 = 1 := by
    dsimp only [reachProb]
    rw [tsum_eq_single 0]
    · simp [loopRun, s₀]
    · intro t ht; simp [loopRun, ht]
  have hreach_succ : ∀ m : ℕ, reachProb (m + 1) = reachProb m * p_abort m := by
    intro m
    dsimp only [reachProb]
    let stepFull : ∀ s : WrapperState n, GoodSub (body s).toSeqAlg P :=
      fun s => GoodSub.full (body s).toSeqAlg P
    have hfilt := goodLoopRun_succ_filter_sum wrapperDone body s₀ stepFull (fun s' => s' = (m + 1, none)) m
    have hlhs : (∑' t : ℕ, ∑' s' : WrapperState n,
        @ite ℝ≥0∞ (s' = (m + 1, none)) (Classical.propDecidable _)
          (GoodSub.goodLoopRun wrapperDone body s₀ stepFull (m + 1) t s') 0) =
        ∑' t : ℕ, loopRun wrapperDone body P (m + 1) t s₀ (m + 1, none) := by
      refine tsum_congr fun t => ?_
      rw [tsum_eq_single (m + 1, none)]
      · rw [if_pos rfl]
        exact GoodSub.goodLoopRun_full wrapperDone body s₀ P (m + 1) t (m + 1, none)
      · intro s' hne; rw [if_neg hne]
    rw [← hlhs, hfilt]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun t₁ => ?_
    rw [tsum_eq_single (m, none)]
    · dsimp only [wrapperDone]
      rw [if_pos rfl, GoodSub.goodLoopRun_full]
      congr 1
      rw [GoodSub.mass_eq_tsum]
      have hmass : ∀ t : ℕ,
          (∑' s' : WrapperState n,
            ((stepFull (m, none)).filter (fun z => z.2 = (m + 1, none))).val (t, s')) =
          haltProb ((A_phase m).toSeqAlg.withBudget (wrapperB n k δ m)) P t none := by
        intro t
        rw [tsum_eq_single (m + 1, none)]
        · dsimp only [GoodSub.filter, GoodSub.full, stepFull, body, wrapperBody]
          rw [if_pos rfl, haltProb_wrapperPhaseProd, if_pos rfl]
        · intro s' hne; dsimp only [GoodSub.filter]; rw [if_neg hne]
      simp_rw [hmass]
      rw [tsum_eq_single (wrapperB n k δ m)]
      intro t ht; rw [haltProb_withBudget_none, if_neg ht]
    · rintro ⟨m0, o⟩ hne
      split_ifs with hd
      · dsimp only [wrapperDone] at hd; subst hd
        have hm0 : m0 ≠ m := fun h => hne (by rw [h])
        rw [GoodSub.goodLoopRun_full, hloop_idx m t₁ m0 hm0, zero_mul]
      · rfl
  have hreach_le1 : ∀ m : ℕ, reachProb m ≤ 1 := by
    intro m
    induction m with
    | zero => rw [hreach_zero]
    | succ m ih =>
      rw [hreach_succ]
      calc reachProb m * p_abort m ≤ 1 * 1 := mul_le_mul' ih (hp_abort_le1 m)
        _ = 1 := one_mul 1
  -- Set up H, D, L, u and apply Lemma 7.1 + wrapper_budget_threshold
  let x : Fin n → ℝ := fun i => (P.gap k hk1 hkn i)⁻¹ ^ 2
  have hx_ge4 : ∀ i : Fin n, 4 ≤ x i := by
    intro i
    dsimp only [x]
    have hg0 := P.gap_pos hk1 hkn i
    have hg1 := P.gap_le_half hk1 hkn i
    have hinv : 2 ≤ (P.gap k hk1 hkn i)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hg0]; linarith
    nlinarith
  set D := Real.log ((k : ℝ) / δ)
  have hD_gt_log2 : Real.log 2 < D := by
    refine Real.log_lt_log (by norm_num) ?_
    rw [lt_div_iff₀ hδ0]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  set H := ∑ i : Fin n, x i
  set L := ∑ i : Fin n, (P.gap k hk1 hkn i)⁻¹ ^ 2 *
      (D + Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i)))
  have hL_eq_conv : L = ∑ i : Fin n, x i * (D + Real.log (Real.log (Real.exp (Real.exp 1) * Real.sqrt (x i)))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : Real.sqrt (x i) = (P.gap k hk1 hkn i)⁻¹ :=
      Real.sqrt_sq (inv_nonneg.mpr (P.gap_pos hk1 hkn i).le)
    rw [hsq, div_eq_mul_inv]
  obtain ⟨hu_gt1, hconv_bound⟩ := iterated_log_convexity hn x hx_ge4 hD_gt_log2.le
  rw [← hL_eq_conv] at hu_gt1 hconv_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hH_pos : 0 < H := by
    have hcard : (∑ _i : Fin n, (4 : ℝ)) = 4 * (n : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hge : 4 * (n : ℝ) ≤ H := by rw [← hcard]; exact Finset.sum_le_sum (fun i _ => hx_ge4 i)
    linarith
  have hH_mul_lt_L : (1 + Real.log 2) * H < L := by
    rw [Finset.mul_sum]
    have hpt : ∀ i : Fin n, (1 + Real.log 2) * x i <
        (P.gap k hk1 hkn i)⁻¹ ^ 2 *
          (D + Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i))) := by
      intro i
      have hg0 := P.gap_pos hk1 hkn i
      have hg1 := P.gap_le_half hk1 hkn i
      have h1 : 2 * Real.exp (Real.exp 1) ≤ Real.exp (Real.exp 1) / P.gap k hk1 hkn i := by
        rw [le_div_iff₀ hg0]; nlinarith [Real.exp_pos (Real.exp 1)]
      have h2 : Real.exp 1 < Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i) := by
        have hl := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
        linarith [log_two_gt_two_thirds]
      have hLi : 1 < Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i)) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i)) :=
              Real.log_lt_log (Real.exp_pos 1) h2
      have hxi : 0 < x i := by linarith [hx_ge4 i]
      dsimp only [x]; nlinarith
    exact Finset.sum_lt_sum (fun i _ => (hpt i).le) ⟨⟨0, by omega⟩, Finset.mem_univ _, hpt ⟨0, by omega⟩⟩
  let T : ℕ → ℝ := fun m => (C_0 : ℝ) * (L + H * Real.log (4 * ((m + 1 : ℕ) : ℝ) ^ 2))
  have hT_eq : ∀ m : ℕ,
      (C_0 : ℝ) * ∑ i : Fin n, (P.gap k hk1 hkn i)⁻¹ ^ 2 *
        (Real.log ((k : ℝ) / wrapperDelta δ m) +
          Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i))) = T m := by
    intro m
    dsimp only [T]
    congr 1
    have hlog_dm : Real.log ((k : ℝ) / wrapperDelta δ m) = D + Real.log (4 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      unfold wrapperDelta
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have heq : (k : ℝ) / (δ / (4 * ((m + 1 : ℕ) : ℝ) ^ 2)) =
          ((k : ℝ) / δ) * (4 * ((m + 1 : ℕ) : ℝ) ^ 2) := by field_simp [hδ0.ne', hm1.ne']
      rw [heq, Real.log_mul (div_pos hk_pos hδ0).ne' (by positivity)]
    simp_rw [hlog_dm]
    have hsplit : ∀ i : Fin n,
        (P.gap k hk1 hkn i)⁻¹ ^ 2 *
          (D + Real.log (4 * ((m + 1 : ℕ) : ℝ) ^ 2) +
            Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i))) =
        (P.gap k hk1 hkn i)⁻¹ ^ 2 *
          (D + Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i))) +
        x i * Real.log (4 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      intro i; dsimp only [x]; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  set m_0 : ℕ := Nat.ceil (Real.log (L / (4 * (n : ℝ) * D)) / Real.log 2) + 4
  obtain ⟨hB_m0_lt, hpersist⟩ :=
    wrapper_budget_threshold hn hk1 hδ0 hδ1 hH_pos hH_mul_lt_L hu_gt1 hconv_bound
  -- Step 3: Abort probability <= 1/4 for all m >= m_0
  have hp_abort_quarter : ∀ d : ℕ, p_abort (m_0 + d) ≤ ENNReal.ofReal (1 / 4) := by
    intro d
    set m := m_0 + d
    obtain ⟨Gm, hGm_mass, _, hGm_cost⟩ := baseAlgo_guarantee P hn hk1 h2k
      (wrapperDelta_pos hδ0 m) (lt_trans (wrapperDelta_lt_eighth hδ1 m) (by norm_num))
    rw [hT_eq m] at hGm_cost
    have hwb := GoodSub.withBudget_none_le Gm (wrapperB_pos hn hk1 hδ0 hδ1 m) hGm_mass hGm_cost
    refine hwb.trans ?_
    have hB_pos_r : (0 : ℝ) < (wrapperB n k δ m : ℝ) := by
      exact_mod_cast (wrapperB_pos hn hk1 hδ0 hδ1 m)
    have hdiv : ENNReal.ofReal (T m) / (wrapperB n k δ m : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 8) := by
      rw [← ENNReal.ofReal_natCast (wrapperB n k δ m), ← ENNReal.ofReal_div_of_pos hB_pos_r]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hB_pos_r]
      linarith [hpersist d]
    have hd_le : ENNReal.ofReal (wrapperDelta δ m) ≤ ENNReal.ofReal (1 / 8) :=
      ENNReal.ofReal_le_ofReal (wrapperDelta_lt_eighth hδ1 m).le
    calc ENNReal.ofReal (wrapperDelta δ m) + ENNReal.ofReal (T m) / (wrapperB n k δ m : ℝ≥0∞)
        ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := add_le_add hd_le hdiv
      _ = ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hreach_tail : ∀ d : ℕ, reachProb (m_0 + d) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ d) := by
    intro d
    induction d with
    | zero => simpa using hreach_le1 m_0
    | succ d ih =>
      rw [show m_0 + (d + 1) = (m_0 + d) + 1 by omega, hreach_succ, pow_succ,
        ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' ih (hp_abort_quarter d)
  -- Step 4: Bound the total expected-cost sum in whileLoop_full_nonterm_and_cost
  have hcost_total_le :
      (∑' m : ℕ, ∑' t : ℕ, ∑' s : WrapperState n,
        @ite ℝ≥0∞ (wrapperDone s = none) (Classical.propDecidable _)
          (loopRun wrapperDone body P m t s₀ s * expectedCost (body s).toSeqAlg P) 0) ≤
      ENNReal.ofReal ((C_main : ℝ) * L) := by
    have hphase_term : ∀ m : ℕ,
        (∑' t : ℕ, ∑' s : WrapperState n,
          @ite ℝ≥0∞ (wrapperDone s = none) (Classical.propDecidable _)
            (loopRun wrapperDone body P m t s₀ s * expectedCost (body s).toSeqAlg P) 0) ≤
        reachProb m * (wrapperB n k δ m : ℝ≥0∞) := by
      intro m
      have h1 : ∀ t : ℕ,
          (∑' s : WrapperState n,
            @ite ℝ≥0∞ (wrapperDone s = none) (Classical.propDecidable _)
              (loopRun wrapperDone body P m t s₀ s * expectedCost (body s).toSeqAlg P) 0) =
          loopRun wrapperDone body P m t s₀ (m, none) * expectedCost (body (m, none)).toSeqAlg P := by
        intro t
        rw [tsum_eq_single (m, none)]
        · simp [wrapperDone]
        · rintro ⟨m0, o⟩ hne
          split_ifs with hd
          · dsimp only [wrapperDone] at hd; subst hd
            have hm0 : m0 ≠ m := fun h => hne (by rw [h])
            rw [hloop_idx m t m0 hm0, zero_mul]
          · rfl
      simp_rw [h1, ENNReal.tsum_mul_right]
      exact mul_le_mul_left' (wrapperPhaseProd_nonterm_and_cost P hn hk1 h2k hδ0 hδ1 m).2 _
    calc (∑' m : ℕ, ∑' t : ℕ, ∑' s : WrapperState n,
            @ite ℝ≥0∞ (wrapperDone s = none) (Classical.propDecidable _)
              (loopRun wrapperDone body P m t s₀ s * expectedCost (body s).toSeqAlg P) 0)
        ≤ ∑' m : ℕ, reachProb m * (wrapperB n k δ m : ℝ≥0∞) := ENNReal.tsum_le_tsum hphase_term
      _ = (∑ m ∈ Finset.range (m_0 + 1), reachProb m * (wrapperB n k δ m : ℝ≥0∞)) +
          ∑' d : ℕ, reachProb (m_0 + 1 + d) * (wrapperB n k δ (m_0 + 1 + d) : ℝ≥0∞) :=
          ennreal_tsum_split _ (m_0 + 1)
      _ ≤ ENNReal.ofReal (2 * (wrapperB n k δ m_0 : ℝ)) +
          ENNReal.ofReal (wrapperB n k δ m_0 : ℝ) := by
          refine add_le_add ?_ ?_
          · calc (∑ m ∈ Finset.range (m_0 + 1), reachProb m * (wrapperB n k δ m : ℝ≥0∞))
                ≤ ∑ m ∈ Finset.range (m_0 + 1), (wrapperB n k δ m : ℝ≥0∞) := by
                  refine Finset.sum_le_sum fun m _ => ?_
                  calc reachProb m * (wrapperB n k δ m : ℝ≥0∞)
                      ≤ 1 * (wrapperB n k δ m : ℝ≥0∞) := mul_le_mul_right' (hreach_le1 m) _
                    _ = _ := one_mul _
              _ = ENNReal.ofReal (∑ m ∈ Finset.range (m_0 + 1), (wrapperB n k δ m : ℝ)) := by
                  rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => Nat.cast_nonneg _)]
                  refine Finset.sum_congr rfl fun m _ => (ENNReal.ofReal_natCast _).symm
              _ ≤ ENNReal.ofReal (2 * (wrapperB n k δ m_0 : ℝ)) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hsum : (∑ m ∈ Finset.range (m_0 + 1), (wrapperB n k δ m : ℝ)) =
                      (wrapperB1 n k δ : ℝ) * ∑ m ∈ Finset.range (m_0 + 1), (2 : ℝ) ^ m := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun m _ => by unfold wrapperB; push_cast; ring
                  rw [hsum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
                  have hB_eq : (wrapperB n k δ m_0 : ℝ) = (2 : ℝ) ^ m_0 * (wrapperB1 n k δ : ℝ) := by
                    unfold wrapperB; push_cast; rfl
                  rw [hB_eq, pow_succ]
                  have : (0 : ℝ) ≤ (wrapperB1 n k δ : ℝ) := Nat.cast_nonneg _
                  nlinarith
          · have hpt : ∀ d : ℕ,
                reachProb (m_0 + 1 + d) * (wrapperB n k δ (m_0 + 1 + d) : ℝ≥0∞) ≤
                ENNReal.ofReal ((wrapperB n k δ m_0 : ℝ) * (1 / 2 : ℝ)) *
                  ENNReal.ofReal ((1 / 2 : ℝ) ^ d) := by
              intro d
              have hB_eq : (wrapperB n k δ (m_0 + 1 + d) : ℝ≥0∞) =
                  ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * (wrapperB n k δ m_0 : ℝ)) := by
                rw [← ENNReal.ofReal_natCast]
                congr 1
                unfold wrapperB
                rw [show m_0 + 1 + d = (d + 1) + m_0 by omega, pow_add]
                push_cast; ring
              rw [hB_eq, show m_0 + 1 + d = m_0 + (d + 1) by omega]
              calc reachProb (m_0 + (d + 1)) * ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * (wrapperB n k δ m_0 : ℝ))
                  ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (d + 1)) *
                      ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * (wrapperB n k δ m_0 : ℝ)) :=
                    mul_le_mul_right' (hreach_tail (d + 1)) _
                _ = ENNReal.ofReal ((wrapperB n k δ m_0 : ℝ) * (1 / 2 : ℝ)) *
                      ENNReal.ofReal ((1 / 2 : ℝ) ^ d) := by
                    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                    congr 1
                    rw [← mul_assoc, ← mul_pow, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, pow_succ']
                    ring
            calc (∑' d : ℕ, reachProb (m_0 + 1 + d) * (wrapperB n k δ (m_0 + 1 + d) : ℝ≥0∞))
                ≤ ∑' d : ℕ, ENNReal.ofReal ((wrapperB n k δ m_0 : ℝ) * (1 / 2 : ℝ)) *
                    ENNReal.ofReal ((1 / 2 : ℝ) ^ d) := ENNReal.tsum_le_tsum hpt
              _ = ENNReal.ofReal ((wrapperB n k δ m_0 : ℝ) * (1 / 2 : ℝ)) *
                    ∑' d : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ d) := ENNReal.tsum_mul_left
              _ = ENNReal.ofReal ((wrapperB n k δ m_0 : ℝ) * (1 / 2 : ℝ)) *
                    ENNReal.ofReal ((1 - (1 / 2 : ℝ))⁻¹) := by
                  rw [ennreal_tsum_geom (by norm_num) (by norm_num)]
              _ = ENNReal.ofReal (wrapperB n k δ m_0 : ℝ) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ = ENNReal.ofReal (3 * (wrapperB n k δ m_0 : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg _)]; congr 1; ring
      _ ≤ ENNReal.ofReal ((C_main : ℝ) * L) := by
          refine ENNReal.ofReal_le_ofReal ?_
          unfold C_main; push_cast; linarith
  -- Apply GoodSub.whileLoop_full_nonterm_and_cost
  have hfin_cost :
      (∑' m : ℕ, ∑' t : ℕ, ∑' s : WrapperState n,
        @ite ℝ≥0∞ (wrapperDone s = none) (Classical.propDecidable _)
          (loopRun wrapperDone body P m t s₀ s * expectedCost (body s).toSeqAlg P) 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcost_total_le
  obtain ⟨hnt_A, hcost_A⟩ := GoodSub.whileLoop_full_nonterm_and_cost wrapperDone body s₀ P
    (fun s _ => (wrapperPhaseProd_nonterm_and_cost P hn hk1 h2k hδ0 hδ1 s.1).1)
    (by
      convert hfin_cost using 1
      refine tsum_congr fun m => tsum_congr fun t => tsum_congr fun s => ?_
      by_cases hd : wrapperDone s = none <;> simp [hd])
  refine ⟨?_, hcost_A.trans ((le_of_eq (tsum_congr fun m => tsum_congr fun t => tsum_congr fun s => by
    by_cases hd : wrapperDone s = none <;> simp [hd])).trans hcost_total_le)⟩
  -- Correctness: Pr(U_hat = topKSet k) >= 1 - delta
  have hbad_le : (∑' t : ℕ, ∑' U : Finset (Fin n),
      if U ≠ P.topKSet k then haltProb A P t U else 0) ≤ ENNReal.ofReal δ := by
    let stepFull : ∀ s : WrapperState n, GoodSub (body s).toSeqAlg P :=
      fun s => GoodSub.full (body s).toSeqAlg P
    have hsplit_bad :
        (∑' t : ℕ, ∑' U : Finset (Fin n), if U ≠ P.topKSet k then haltProb A P t U else 0) =
        ∑' m : ℕ, reachProb m *
          (∑' t₂ : ℕ, ∑' U : Finset (Fin n),
            if U ≠ P.topKSet k then
              haltProb ((A_phase m).toSeqAlg.withBudget (wrapperB n k δ m)) P t₂ (some U)
            else 0) := by
      have h1 : ∀ t : ℕ,
          (∑' U : Finset (Fin n), if U ≠ P.topKSet k then haltProb A P t U else 0) =
          ∑' s : WrapperState n,
            if (match s.2 with | some U => U ≠ P.topKSet k | none => False) then
              loopArrive wrapperDone body P t s₀ s
            else 0 := by
        intro t
        have hU : ∀ U : Finset (Fin n),
            (if U ≠ P.topKSet k then haltProb A P t U else 0) =
            ∑' s : WrapperState n,
              if s.2 = some U ∧ U ≠ P.topKSet k then loopArrive wrapperDone body P t s₀ s else 0 := by
          intro U
          by_cases hne : U ≠ P.topKSet k
          · rw [if_pos hne]
            change haltProb (SeqAlg.whileLoop wrapperDone body s₀) P t U = _
            rw [haltProb_whileLoop wrapperDone body s₀ P t U]
            refine tsum_congr fun s => ?_
            by_cases hs : s.2 = some U
            · dsimp only [wrapperDone]; rw [if_pos hs, if_pos ⟨hs, hne⟩]
            · dsimp only [wrapperDone]; rw [if_neg hs, if_neg (fun h => hs h.1)]
          · rw [if_neg hne]
            symm
            exact ENNReal.tsum_eq_zero.mpr fun s => by rw [if_neg (fun h => hne h.2)]
        simp_rw [hU]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun s => ?_
        rcases s with ⟨m, _ | U⟩
        · simp
        · by_cases hne : U ≠ P.topKSet k
          · rw [if_pos hne, tsum_eq_single U]
            · simp [hne]
            · intro U' hU'; simp [Ne.symm hU']
          · rw [if_neg hne]
            exact ENNReal.tsum_eq_zero.mpr fun U' => by
              by_cases h : U = U'
              · subst h; simp [hne]
              · simp [h]
      simp_rw [h1]
      have h2 : ∀ t s, loopArrive wrapperDone body P t s₀ s =
          ∑' m : ℕ, GoodSub.goodLoopRun wrapperDone body s₀ stepFull m t s := by
        intro t s
        have := GoodSub.goodLoopArrive_eq_tsum wrapperDone body s₀ stepFull t s
        unfold loopArrive
        have heq : (∑ m ∈ Finset.range (t + 1), loopRun wrapperDone body P m t s₀ s) =
            GoodSub.goodLoopArrive wrapperDone body s₀ stepFull t s :=
          Finset.sum_congr rfl fun m _ => (GoodSub.goodLoopRun_full wrapperDone body s₀ P m t s).symm
        rw [heq, this]
      simp_rw [h2]
      have h3 : ∀ t : ℕ,
          (∑' s : WrapperState n,
            if (match s.2 with | some U => U ≠ P.topKSet k | none => False) then
              ∑' m : ℕ, GoodSub.goodLoopRun wrapperDone body s₀ stepFull m t s
            else 0) =
          ∑' m : ℕ, ∑' s : WrapperState n,
            if (match s.2 with | some U => U ≠ P.topKSet k | none => False) then
              GoodSub.goodLoopRun wrapperDone body s₀ stepFull m t s
            else 0 := by
        intro t
        have hmove : ∀ s : WrapperState n,
            (if (match s.2 with | some U => U ≠ P.topKSet k | none => False) then
              ∑' m : ℕ, GoodSub.goodLoopRun wrapperDone body s₀ stepFull m t s
            else 0) =
            ∑' m : ℕ, if (match s.2 with | some U => U ≠ P.topKSet k | none => False) then
              GoodSub.goodLoopRun wrapperDone body s₀ stepFull m t s
            else 0 := by
          intro s; split_ifs <;> simp
        simp_rw [hmove]
        exact ENNReal.tsum_comm
      simp_rw [h3]
      rw [ENNReal.tsum_comm, ennreal_tsum_nat_succ]
      have hzero0 : (∑' t : ℕ, ∑' s : WrapperState n,
          if (match s.2 with | some U => U ≠ P.topKSet k | none => False) then
            GoodSub.goodLoopRun wrapperDone body s₀ stepFull 0 t s
          else 0) = 0 := by
        refine ENNReal.tsum_eq_zero.mpr fun t => ENNReal.tsum_eq_zero.mpr fun s => ?_
        rcases s with ⟨m, _ | U⟩
        · simp
        · simp [GoodSub.goodLoopRun, s₀]
      rw [hzero0, zero_add]
      refine tsum_congr fun m => ?_
      have hsucc := goodLoopRun_succ_filter_sum wrapperDone body s₀ stepFull
        (fun s' => match s'.2 with | some U => U ≠ P.topKSet k | none => False) m
      refine (tsum_congr fun t => tsum_congr fun s' => by
        by_cases hQ : (match s'.2 with | some U => U ≠ P.topKSet k | none => False) <;> simp [hQ]).trans
        (hsucc.trans ?_)
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun t₁ => ?_
      rw [tsum_eq_single (m, none)]
      · dsimp only [wrapperDone]
        rw [if_pos rfl, GoodSub.goodLoopRun_full]
        congr 1
        rw [GoodSub.mass_eq_tsum]
        refine tsum_congr fun t₂ => ?_
        rw [ENNReal.tsum_prod', tsum_eq_single (m + 1)]
        · rw [ennreal_tsum_option]
          have hnone : ((stepFull (m, none)).filter
              (fun z => match z.2.2 with | some U => U ≠ P.topKSet k | none => False)).val
              (t₂, (m + 1, none)) = 0 := by
            simp [GoodSub.filter]
          rw [hnone, zero_add]
          refine tsum_congr fun U => ?_
          dsimp only [GoodSub.filter, GoodSub.full, stepFull, body, wrapperBody]
          by_cases hne : U ≠ P.topKSet k
          · rw [if_pos hne, if_pos hne, haltProb_wrapperPhaseProd, if_pos rfl]
          · rw [if_neg hne, if_neg hne]
        · intro m' hne
          refine ENNReal.tsum_eq_zero.mpr fun o => ?_
          dsimp only [GoodSub.filter, GoodSub.full, stepFull, body, wrapperBody]
          split_ifs
          · rw [haltProb_wrapperPhaseProd, if_neg hne]
          · rfl
      · rintro ⟨m0, o⟩ hne
        split_ifs with hd
        · dsimp only [wrapperDone] at hd; subst hd
          have hm0 : m0 ≠ m := fun h => hne (by rw [h])
          rw [GoodSub.goodLoopRun_full, hloop_idx m t₁ m0 hm0, zero_mul]
        · rfl
    rw [hsplit_bad]
    have hphase_bad : ∀ m : ℕ,
        reachProb m *
          (∑' t₂ : ℕ, ∑' U : Finset (Fin n),
            if U ≠ P.topKSet k then
              haltProb ((A_phase m).toSeqAlg.withBudget (wrapperB n k δ m)) P t₂ (some U)
            else 0) ≤
        ENNReal.ofReal (wrapperDelta δ m) := by
      intro m
      obtain ⟨Gm, hGm_mass, hGm_supp, _⟩ := baseAlgo_guarantee P hn hk1 h2k
        (wrapperDelta_pos hδ0 m) (lt_trans (wrapperDelta_lt_eighth hδ1 m) (by norm_num))
      have hbad_m := GoodSub.bad_add_nonterm_le Gm (Q := fun U => U = P.topKSet k) hGm_mass hGm_supp
      calc reachProb m *
            (∑' t₂ : ℕ, ∑' U : Finset (Fin n),
              if U ≠ P.topKSet k then
                haltProb ((A_phase m).toSeqAlg.withBudget (wrapperB n k δ m)) P t₂ (some U)
              else 0)
          ≤ 1 * (∑' t₂ : ℕ, ∑' U : Finset (Fin n),
              if U ≠ P.topKSet k then haltProb (A_phase m).toSeqAlg P t₂ U else 0) := by
            refine mul_le_mul' (hreach_le1 m) (ENNReal.tsum_le_tsum fun t₂ => ENNReal.tsum_le_tsum fun U => ?_)
            split_ifs
            · rw [haltProb_withBudget_some]; split_ifs <;> [exact le_rfl; exact zero_le _]
            · exact le_rfl
        _ = ∑' t₂ : ℕ, ∑' U : Finset (Fin n),
              if U ≠ P.topKSet k then haltProb (A_phase m).toSeqAlg P t₂ U else 0 := one_mul _
        _ ≤ (∑' t₂ : ℕ, ∑' U : Finset (Fin n),
              if U ≠ P.topKSet k then haltProb (A_phase m).toSeqAlg P t₂ U else 0) +
            nontermProb (A_phase m).toSeqAlg P := le_self_add
        _ ≤ ENNReal.ofReal (wrapperDelta δ m) := by
            refine (le_of_eq ?_).trans hbad_m
            congr 1
            refine tsum_congr fun t₂ => tsum_congr fun U => by
              by_cases h : U = P.topKSet k
              · simp [h]
              · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]; rfl
    calc (∑' m : ℕ, reachProb m *
            (∑' t₂ : ℕ, ∑' U : Finset (Fin n),
              if U ≠ P.topKSet k then
                haltProb ((A_phase m).toSeqAlg.withBudget (wrapperB n k δ m)) P t₂ (some U)
              else 0))
        ≤ ∑' m : ℕ, ENNReal.ofReal (wrapperDelta δ m) := ENNReal.tsum_le_tsum hphase_bad
      _ = ENNReal.ofReal (δ / 4) * ∑' m : ℕ, ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun m => ?_
          rw [← ENNReal.ofReal_mul (by linarith)]
          congr 1; unfold wrapperDelta; ring
      _ ≤ ENNReal.ofReal (δ / 4) * ENNReal.ofReal (7 / 4) :=
          mul_le_mul_left' tsum_ofReal_inv_sq_succ_le _
      _ = ENNReal.ofReal ((7 / 16 : ℝ) * δ) := by
          rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)
  have htot : successProb A P (P.topKSet k) +
      (∑' t : ℕ, ∑' U : Finset (Fin n), if U ≠ P.topKSet k then haltProb A P t U else 0) = 1 := by
    rw [successProb_eq_tsum]
    have hsplit : (∑' t : ℕ, haltProb A P t (P.topKSet k)) +
        (∑' t : ℕ, ∑' U : Finset (Fin n), if U ≠ P.topKSet k then haltProb A P t U else 0) =
        ∑' t : ℕ, ∑' U : Finset (Fin n), haltProb A P t U := by
      rw [← ENNReal.tsum_add]
      refine tsum_congr fun t => ?_
      have hU : (∑' U : Finset (Fin n), haltProb A P t U) =
          (∑' U : Finset (Fin n), if U = P.topKSet k then haltProb A P t U else 0) +
          (∑' U : Finset (Fin n), if U ≠ P.topKSet k then haltProb A P t U else 0) := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun U => by by_cases h : U = P.topKSet k <;> simp [h]
      rw [hU]
      congr 1
      symm
      rw [tsum_eq_single (P.topKSet k)]
      · simp
      · intro U hne; simp [hne]
    rw [hsplit]
    have h1 := tsum_tsum_haltProb_add_nontermProb A P
    have hnt_A' : nontermProb A P = 0 := hnt_A
    rwa [hnt_A', add_zero] at h1
  have hsum_1 : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hδ0.le, sub_add_cancel, ENNReal.ofReal_one]
  have hineq : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ ≤
      successProb A P (P.topKSet k) + ENNReal.ofReal δ := by
    rw [hsum_1, ← htot]
    exact add_le_add_left hbad_le _
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hineq

-- ============================================================================
-- Section 13: Main Theorem Statement Matching question.json Verbatim
-- ============================================================================

theorem frl_592_main_theorem :
    ∃ (alg : ∀ (n k : ℕ) (δ : ℝ), 2 ≤ n → 1 ≤ k → k ≤ n / 2 → 0 < δ → δ < 1 / 2 →
          SeqAlg n (Finset (Fin n)))
      (C : ℝ), 0 < C ∧
      ∀ (n k : ℕ) (δ : ℝ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkhalf : k ≤ n / 2)
        (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (P : AdmissibleMatrix n),
        let hkn : k < n := by omega
        let A := alg n k δ hn hk1 hkhalf hδ0 hδ1
        ENNReal.ofReal (1 - δ) ≤ successProb A P (P.topKSet k) ∧
        expectedCost A P ≤ ENNReal.ofReal
          (C * ∑ i : Fin n, (P.gap k hk1 hkn i)⁻¹ ^ 2 *
            (Real.log ((k : ℝ) / δ) +
              Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i)))) := by
  refine ⟨fun n k δ hn hk1 hkhalf hδ0 hδ1 =>
      wrapperAlg n k δ hn hk1 (by omega) hδ0 hδ1,
    (C_main : ℝ), ?_, ?_⟩
  · rw [C_main_eq]; norm_num
  · intro n k δ hn hk1 hkhalf hδ0 hδ1 P
    exact wrapperAlg_guarantee P hn hk1 (by omega) hδ0 hδ1

end

end FrontierRL.ShortlistCost592

-- ============================================================================
-- Section 14: Public Certificate Targets
-- ============================================================================

namespace FrontierRL.ShortlistCost592.Certificate

open scoped Classical BigOperators ENNReal
open MeasureTheory Finset

noncomputable section

def structuralAndAnchor : Prop :=
  (∀ {n : ℕ} (P : AdmissibleMatrix n) (i j l : Fin n),
    P.delta i j = P.delta j i ∧
    (P.delta i j = 0 ↔ i = j) ∧
    P.delta i l ≤ P.delta i j + P.delta j l) ∧
  (∀ {n : ℕ} (P : AdmissibleMatrix n) (S S' T : Finset (Fin n)) (k' : ℕ) (ε₁ ε₂ : ℝ),
    S' ⊆ S → k' ≤ S'.card → 0 ≤ ε₁ → 0 ≤ ε₂ →
    (∀ u ∈ P.subTop S' k', ∀ v ∈ S \ S', P.gt v u → P.delta v u ≤ ε₁) →
    P.IsPACTopK S' k' ε₂ T →
    P.IsPACTopK S k' (ε₁ + ε₂) T) ∧
  (∀ {n : ℕ} (P : AdmissibleMatrix n) (S T : Finset (Fin n)) (k' : ℕ) (ε : ℝ)
      (_hk1 : 1 ≤ k') (_hks : k' < S.card) (_hε : 0 ≤ ε) (_hPAC : P.IsPACTopK S k' ε T)
      (hT : T.Nonempty) (hB : (S \ T).Nonempty)
      (hTop : (P.subTop S k').Nonempty) (hBot : (P.subBot S k').Nonempty)
      (a_hat b_hat : Fin n),
    a_hat ∈ T → b_hat ∈ S \ T →
    P.delta a_hat (P.worstOf T hT) ≤ ε →
    P.delta (P.bestOf (S \ T) hB) b_hat ≤ ε →
    P.delta a_hat (P.worstOf (P.subTop S k') hTop) ≤ ε ∧
    P.delta b_hat (P.bestOf (P.subBot S k') hBot) ≤ ε)

theorem checkedStructuralAndAnchor : structuralAndAnchor :=
  ⟨fun P i j l => ⟨P.delta_symm i j, P.delta_eq_zero_iff i j, P.delta_triangle i j l⟩,
   fun P _ _ _ _ _ _ hsub hks hε1 hε2 h1 h2 =>
     P.isPACTopK_compose hsub hks hε1 hε2 h1 h2,
   fun P _ _ _ _ hk1 hks hε hPAC hT hB hTop hBot _ _ ha hb hda hdb =>
     let h := P.anchor_approx hk1 hks hε hPAC hT hB hTop hBot ha hb hda hdb
     h.1⟩

def pacExtremeAndTopK : Prop :=
  (∀ {n : ℕ} (P : AdmissibleMatrix n) (S : Finset (Fin n)) (hS : S.Nonempty)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 2) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
    ∃ G : GoodSub (pacBest1 S hS ε δ) P,
      1 ≤ G.mass + ENNReal.ofReal δ ∧
      (∀ t b, G.val (t, b) ≠ 0 → b ∈ S ∧ P.delta (P.bestOf S hS) b ≤ ε) ∧
      G.cost ≤ ENNReal.ofReal ((C_best1 : ℝ) * ((S.card - 1 : ℕ) : ℝ) * ε⁻¹ ^ 2 * Real.log (1 / δ))) ∧
  (∀ {n : ℕ} (P : AdmissibleMatrix n) (S : Finset (Fin n)) (k' : ℕ)
      (hk1 : 1 ≤ k') (h2k : 2 * k' ≤ S.card)
      (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2),
    ∃ G : GoodSub (pacTopKProd S k' ε δ hk1 h2k hε0 hε1 hδ0 hδ1).toSeqAlg P,
      1 ≤ G.mass + ENNReal.ofReal ((3 / 4 : ℝ) * δ) ∧
      G.cost ≤ ENNReal.ofReal ((C_topk : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k' : ℝ) / δ)) ∧
      (∀ t T, G.val (t, T) ≠ 0 → P.IsPACTopK S k' ε T))

theorem checkedPacExtremeAndTopK : pacExtremeAndTopK :=
  ⟨fun P S hS _ _ hε0 hε1 hδ0 hδ1 =>
    let ⟨G, hm, hs, _, hc⟩ := pacBest1_guarantee P S hS hε0 hε1 hδ0 hδ1
    ⟨G, hm, hs, hc⟩,
   fun P S k' hk1 h2k _ _ hε0 hε1 hδ0 hδ1 =>
    pacTopK_guarantee P S k' hk1 h2k hε0 hε1 hδ0 hδ1⟩

def elimRoundGuarantee : Prop :=
  ∀ {n : ℕ} (P : AdmissibleMatrix n) (S : Finset (Fin n)) (k' : ℕ)
    (hk1 : 1 ≤ k') (hklt : k' < S.card)
    (ε δ' : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2),
    let k_tilde := min k' (S.card - k')
    let hTopNe : (P.subTop S k').Nonempty := Finset.card_pos.mp (by rw [P.card_subTop (by omega)]; omega)
    let hBotNe : (P.subBot S k').Nonempty := Finset.card_pos.mp (by rw [P.card_subBot (by omega)]; omega)
    ∃ G : GoodSub (elimRoundProd S k' ε δ' hk1 hklt hε0 hε1 hδ0 hδ1).toSeqAlg P,
      1 ≤ G.mass + ENNReal.ofReal ((13 / 16 : ℝ) * δ') ∧
      (∀ q out, G.val (q, out) ≠ 0 → out.1 ⊆ P.subTop S k' ∧ out.2 ⊆ P.subBot S k') ∧
      G.cost ≤ ENNReal.ofReal ((C_round : ℝ) * (S.card : ℝ) * ε⁻¹ ^ 2 * Real.log ((k_tilde : ℝ) / δ')) ∧
      (∀ i ∈ S, 4 * ε ≤ activeGap P S k' hTopNe hBotNe i →
        (G.filter (fun z => i ∉ z.2.1 ∪ z.2.2)).mass ≤
          ENNReal.ofReal (Real.exp (-2 * (elimMTest k_tilde ε δ' : ℝ) *
            (activeGap P S k' hTopNe hBotNe i - 3 * ε) ^ 2)))

theorem checkedElimRoundGuarantee : elimRoundGuarantee :=
  fun P S k' hk1 hklt _ _ hε0 hε1 hδ0 hδ1 =>
    elimRound_guarantee P S k' hk1 hklt hε0 hε1 hδ0 hδ1

def baseAlgorithmGuarantee : Prop :=
  C_0 = 132175860096 ∧
  ∀ {n k : ℕ} (P : AdmissibleMatrix n) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (δ' : ℝ) (hδ0 : 0 < δ') (hδ1 : δ' < 1 / 2),
    let hkn : k < n := by omega
    ∃ G : GoodSub (baseAlgoProd n k δ' hn hk1 h2k hδ0 hδ1).toSeqAlg P,
      1 ≤ G.mass + ENNReal.ofReal δ' ∧
      (∀ t U, G.val (t, U) ≠ 0 → U = P.topKSet k) ∧
      G.cost ≤ ENNReal.ofReal ((C_0 : ℝ) *
        ∑ i : Fin n, (P.gap k hk1 hkn i)⁻¹ ^ 2 *
          (Real.log ((k : ℝ) / δ') +
            Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i))))

theorem checkedBaseAlgorithmGuarantee : baseAlgorithmGuarantee :=
  ⟨C_0_eq,
   fun P hn hk1 h2k _ hδ0 hδ1 => baseAlgo_guarantee P hn hk1 h2k hδ0 hδ1⟩

def iteratedLogConvexity : Prop :=
  ∀ {n : ℕ} (_hn : 2 ≤ n) (x : Fin n → ℝ), (∀ i, 4 ≤ x i) →
    ∀ {D : ℝ}, Real.log 2 ≤ D →
      let H := ∑ i : Fin n, x i
      let L := ∑ i : Fin n, x i * (D + Real.log (Real.log (Real.exp (Real.exp 1) * Real.sqrt (x i))))
      let u := L / (4 * (n : ℝ) * D)
      1 < u ∧ H * Real.log (Real.log (Real.exp (Real.exp 1) * u)) ≤ 4 * L

theorem checkedIteratedLogConvexity : iteratedLogConvexity :=
  fun hn x hx _ hD => iterated_log_convexity hn x hx hD

def mainShortlistCostTheorem : Prop :=
  C_main = 409216462857216 ∧
  ∃ (alg : ∀ (n k : ℕ) (δ : ℝ), 2 ≤ n → 1 ≤ k → k ≤ n / 2 → 0 < δ → δ < 1 / 2 →
        SeqAlg n (Finset (Fin n)))
    (C : ℝ), 0 < C ∧
    ∀ (n k : ℕ) (δ : ℝ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkhalf : k ≤ n / 2)
      (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (P : AdmissibleMatrix n),
      let hkn : k < n := by omega
      let A := alg n k δ hn hk1 hkhalf hδ0 hδ1
      ENNReal.ofReal (1 - δ) ≤ successProb A P (P.topKSet k) ∧
      expectedCost A P ≤ ENNReal.ofReal
        (C * ∑ i : Fin n, (P.gap k hk1 hkn i)⁻¹ ^ 2 *
          (Real.log ((k : ℝ) / δ) +
            Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i))))

theorem checkedMainShortlistCostTheorem : mainShortlistCostTheorem :=
  ⟨C_main_eq, frl_592_main_theorem⟩

end

end FrontierRL.ShortlistCost592.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.ShortlistCost592.Certificate.structuralAndAnchor := FrontierRL.ShortlistCost592.Certificate.checkedStructuralAndAnchor
#print axioms FrontierRL.ShortlistCost592.Certificate.checkedStructuralAndAnchor
example : FrontierRL.ShortlistCost592.Certificate.pacExtremeAndTopK := FrontierRL.ShortlistCost592.Certificate.checkedPacExtremeAndTopK
#print axioms FrontierRL.ShortlistCost592.Certificate.checkedPacExtremeAndTopK
example : FrontierRL.ShortlistCost592.Certificate.elimRoundGuarantee := FrontierRL.ShortlistCost592.Certificate.checkedElimRoundGuarantee
#print axioms FrontierRL.ShortlistCost592.Certificate.checkedElimRoundGuarantee
example : FrontierRL.ShortlistCost592.Certificate.baseAlgorithmGuarantee := FrontierRL.ShortlistCost592.Certificate.checkedBaseAlgorithmGuarantee
#print axioms FrontierRL.ShortlistCost592.Certificate.checkedBaseAlgorithmGuarantee
example : FrontierRL.ShortlistCost592.Certificate.iteratedLogConvexity := FrontierRL.ShortlistCost592.Certificate.checkedIteratedLogConvexity
#print axioms FrontierRL.ShortlistCost592.Certificate.checkedIteratedLogConvexity
example : FrontierRL.ShortlistCost592.Certificate.mainShortlistCostTheorem := FrontierRL.ShortlistCost592.Certificate.checkedMainShortlistCostTheorem
#print axioms FrontierRL.ShortlistCost592.Certificate.checkedMainShortlistCostTheorem

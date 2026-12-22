import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace FrontierRL.Nested319

open Finset
open scoped BigOperators

def horizon (j : ℕ) : ℕ := 2 ^ (32*j)
def budget (j : ℕ) : ℕ := 257*j
def words (j : ℕ) : Finset (Finset ℕ) := (range (budget j)).powerset
def heads (x : Finset ℕ) (m : ℕ) : ℕ := (x.filter (fun i => i < m)).card
noncomputable def margin (x y : Finset ℕ) (m : ℕ) : ℝ := ((heads x m : ℝ) - heads y m)/4
def tilted (j : ℕ) (x y : Finset ℕ) : Prop :=
  ∀ m : ℕ, m ≤ budget j → (m : ℝ)/1028 - 65 ≤ margin x y m

noncomputable def boundary (m : ℕ) : ℝ := 4 * Real.sqrt ((m : ℝ) * Real.log m)

noncomputable def streams (x y : Finset ℕ) (a : Fin 3) (k : ℕ) : ℝ :=
  if a = 0 then 3/4 else if a = 1 then (if k ∈ x then 1/4 else 0)
  else (if k ∈ y then 1/4 else 0)

def separation (x y : Finset ℕ) (z : Fin 3 → Fin 3 → ℝ) (m : ℕ) : Prop :=
  ∀ a b : Fin 3, a < b →
    boundary m ≤ |z a b + ∑ k ∈ range m, (streams x y a k - streams x y b k)|

end FrontierRL.Nested319

namespace FrontierRL.Nested319

open Finset

private def tiltBlock (j : ℕ) : Finset (Finset ℕ) :=
  (Ico (budget j) (budget j + 256)).powersetCard 128

private theorem tiltBlockSupport {j : ℕ} {v : Finset ℕ} (hv : v ∈ tiltBlock j) :
    (∀ i ∈ v, budget j ≤ i ∧ i < budget j + 256) ∧ v.card = 128 := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hv
  exact ⟨fun i hi => mem_Ico.mp (hs hi), hc⟩

set_option maxRecDepth 4096 in
private theorem tiltBlockCapacity (j : ℕ) : 2 ^ 257 ≤ 2 ^ 10 * (tiltBlock j).card := by
  have hc : (tiltBlock j).card = (256 : ℕ).choose 128 := by
    rw [tiltBlock, card_powersetCard, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hcentral : 4 ^ 128 ≤ 257 * (tiltBlock j).card := by
    rw [hc]
    exact Nat.four_pow_le_two_mul_add_one_mul_central_binom 128
  calc
    2 ^ 257 = 2 * 4 ^ 128 := by
      rw [show (257 : ℕ) = 1 + 2*128 by decide, pow_add, pow_mul, pow_one,
        show (2 : ℕ)^2 = 4 by decide]
    _ ≤ 2 * (257 * (tiltBlock j).card) := Nat.mul_le_mul_left _ hcentral
    _ = (2 * 257) * (tiltBlock j).card := by ring
    _ ≤ 2 ^ 10 * (tiltBlock j).card := Nat.mul_le_mul_right _ (by norm_num)

private def tiltGood (j : ℕ) (p : Finset ℕ × Finset ℕ) : Prop :=
  (∀ i ∈ p.1, i < budget j) ∧
  (∀ i ∈ p.2, i < budget j) ∧
  p.1.card = p.2.card + j ∧
  ∀ u : ℕ, u ≤ budget j → u + 257 * heads p.2 u ≤ 257 * heads p.1 u + 66820

private def tiltJoin (j : ℕ)
    (a : (Finset ℕ × Finset ℕ) × (Finset ℕ × Finset ℕ)) : Finset ℕ × Finset ℕ :=
  (a.1.1 ∪ insert (budget j + 256) a.2.1, a.1.2 ∪ a.2.2)

private theorem tiltBudgetStep (j : ℕ) : budget (j+1) = budget j + 257 := by
  simp [budget, Nat.mul_add]

private theorem tiltInsertBounds {j : ℕ} {v : Finset ℕ} (hv : v ∈ tiltBlock j) :
    (∀ i ∈ insert (budget j + 256) v, budget j ≤ i ∧ i < budget (j+1)) ∧
    (insert (budget j + 256) v).card = 129 := by
  have hs := (tiltBlockSupport hv).1
  have hc := (tiltBlockSupport hv).2
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [tiltBudgetStep]
      omega
    · have hh := hs i hi
      rw [tiltBudgetStep]
      omega
  · have hn : budget j + 256 ∉ v := fun hi => by
      have hh := hs _ hi
      omega
    rw [card_insert_of_notMem hn, hc]

private theorem tiltDisjoint {x v : Finset ℕ} {start : ℕ}
    (hx : ∀ i ∈ x, i < start) (hv : ∀ i ∈ v, start ≤ i) : Disjoint x v := by
  apply disjoint_left.mpr
  intro i hi hj
  have h₁ := hx i hi
  have h₂ := hv i hj
  omega

private theorem tiltOldFilter {x v : Finset ℕ} {start : ℕ}
    (hx : ∀ i ∈ x, i < start) (hv : ∀ i ∈ v, start ≤ i) :
    (x ∪ v).filter (fun i => i < start) = x := by
  ext i
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hi | hi, hl⟩
    · exact hi
    · have hh := hv i hi
      omega
  · intro hi
    exact ⟨Or.inl hi, hx i hi⟩

private theorem tiltBlockFilter {x v : Finset ℕ} {start : ℕ}
    (hx : ∀ i ∈ x, i < start)
    (hv : ∀ i ∈ v, start ≤ i ∧ i < start+256) :
    (x ∪ v).filter (fun i => start ≤ i ∧ i < start+256) = v := by
  ext i
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hi | hi, hil, _⟩
    · have hh := hx i hi
      omega
    · exact hi
  · intro hi
    exact ⟨Or.inr hi, hv i hi⟩

private theorem tiltInsertFilter {x v : Finset ℕ} {start : ℕ}
    (hx : ∀ i ∈ x, i < start)
    (hv : ∀ i ∈ v, start ≤ i ∧ i < start+256) :
    (x ∪ insert (start+256) v).filter (fun i => start ≤ i ∧ i < start+256) = v := by
  ext i
  simp only [mem_filter, mem_union, mem_insert]
  constructor
  · rintro ⟨hi | hi | hi, hil, hu⟩
    · have hh := hx i hi
      omega
    · omega
    · exact hi
  · intro hi
    exact ⟨Or.inr (Or.inr hi), hv i hi⟩

private theorem tiltHeadsBefore {x v : Finset ℕ} {u start : ℕ}
    (hv : ∀ i ∈ v, start ≤ i) (hu : u ≤ start) :
    heads (x ∪ v) u = heads x u := by
  unfold heads
  congr 1
  ext i
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hi | hi, hiu⟩
    · exact ⟨hi, hiu⟩
    · have hh := hv i hi
      omega
  · intro hi
    exact ⟨Or.inl hi.1, hi.2⟩

private theorem tiltHeadsAfter {x v : Finset ℕ} {u start : ℕ}
    (hx : ∀ i ∈ x, i < start) (hv : ∀ i ∈ v, start ≤ i) (hu : start ≤ u) :
    heads (x ∪ v) u = x.card + heads v u := by
  have hd := tiltDisjoint hx hv
  have hfd : Disjoint (x.filter (fun i => i < u)) (v.filter (fun i => i < u)) :=
    hd.mono (filter_subset _ _) (filter_subset _ _)
  have hfx : x.filter (fun i => i < u) = x := by
    apply filter_eq_self.mpr
    intro i hi
    exact (hx i hi).trans_le hu
  unfold heads
  rw [filter_union, card_union_of_disjoint hfd, hfx]

private theorem tiltAppendGood {j : ℕ}
    {p q : Finset ℕ × Finset ℕ} (hp : tiltGood j p)
    (hq : q ∈ tiltBlock j ×ˢ tiltBlock j) : tiltGood (j+1) (tiltJoin j (p,q)) := by
  obtain ⟨hqx,hqy⟩ := mem_product.mp hq
  obtain ⟨hsx,hcx⟩ := tiltInsertBounds hqx
  obtain ⟨hsy,hcy⟩ := tiltBlockSupport hqy
  obtain ⟨hpx,hpy,hpc,hpp⟩ := hp
  have hsy' : ∀ i ∈ q.2, budget j ≤ i ∧ i < budget (j+1) := by
    intro i hi
    obtain ⟨hl,hu⟩ := hsy i hi
    rw [tiltBudgetStep]
    omega
  have hd₁ := tiltDisjoint hpx (fun i hi => (hsx i hi).1)
  have hd₂ := tiltDisjoint hpy (fun i hi => (hsy i hi).1)
  unfold tiltGood tiltJoin
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · have hh := hpx i hi
      rw [tiltBudgetStep]
      omega
    · exact (hsx i hi).2
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · have hh := hpy i hi
      rw [tiltBudgetStep]
      omega
    · exact (hsy' i hi).2
  · rw [card_union_of_disjoint hd₁, card_union_of_disjoint hd₂, hcx, hcy]
    omega
  · intro u hu
    by_cases hsmall : u ≤ budget j
    · rw [tiltHeadsBefore (fun i hi => (hsx i hi).1) hsmall,
          tiltHeadsBefore (fun i hi => (hsy i hi).1) hsmall]
      exact hpp u hsmall
    · have hlarge : budget j ≤ u := by omega
      rw [tiltHeadsAfter hpx (fun i hi => (hsx i hi).1) hlarge,
          tiltHeadsAfter hpy (fun i hi => (hsy i hi).1) hlarge]
      have hqyc : heads q.2 u ≤ 128 := by
        unfold heads
        rw [← hcy]
        exact card_filter_le _ _
      rw [tiltBudgetStep] at hu
      unfold budget at hu
      omega

private theorem tiltJoinInjective {j : ℕ} {S : Finset (Finset ℕ × Finset ℕ)}
    (hS : ∀ p ∈ S, tiltGood j p) :
    Set.InjOn (tiltJoin j) (S ×ˢ (tiltBlock j ×ˢ tiltBlock j) :
      Finset ((Finset ℕ × Finset ℕ) × (Finset ℕ × Finset ℕ))) := by
  intro a ha b hb hab
  obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
  obtain ⟨hb₁,hb₂⟩ := mem_product.mp hb
  obtain ⟨hax,hay⟩ := mem_product.mp ha₂
  obtain ⟨hbx,hby⟩ := mem_product.mp hb₂
  have hap := hS a.1 ha₁
  have hbp := hS b.1 hb₁
  have hsax := (tiltInsertBounds hax).1
  have hsbx := (tiltInsertBounds hbx).1
  have hsax' := (tiltBlockSupport hax).1
  have hsbx' := (tiltBlockSupport hbx).1
  have hsay := (tiltBlockSupport hay).1
  have hsby := (tiltBlockSupport hby).1
  have hx := congrArg Prod.fst hab
  have hy := congrArg Prod.snd hab
  change a.1.1 ∪ insert (budget j + 256) a.2.1 =
    b.1.1 ∪ insert (budget j + 256) b.2.1 at hx
  change a.1.2 ∪ a.2.2 = b.1.2 ∪ b.2.2 at hy
  apply Prod.ext
  · apply Prod.ext
    · rw [← tiltOldFilter hap.1 (fun i hi => (hsax i hi).1),
          ← tiltOldFilter hbp.1 (fun i hi => (hsbx i hi).1), hx]
    · rw [← tiltOldFilter hap.2.1 (fun i hi => (hsay i hi).1),
          ← tiltOldFilter hbp.2.1 (fun i hi => (hsby i hi).1), hy]
  · apply Prod.ext
    · rw [← tiltInsertFilter hap.1 hsax', ← tiltInsertFilter hbp.1 hsbx', hx]
    · rw [← tiltBlockFilter hap.2.1 hsay, ← tiltBlockFilter hbp.2.1 hsby, hy]

private theorem tiltPairCount (j : ℕ) : ∃ S : Finset (Finset ℕ × Finset ℕ),
    (∀ p ∈ S, tiltGood j p) ∧ (2 ^ (budget j)) ^ 2 ≤ 2 ^ (20*j) * S.card := by
  induction j with
  | zero =>
    refine ⟨{(∅,∅)}, ?_, ?_⟩
    · intro p hp
      have h : p = (∅,∅) := mem_singleton.mp hp
      subst p
      simp [tiltGood, budget, heads]
    · norm_num [budget]
  | succ j ih =>
    obtain ⟨S,hS,hcap⟩ := ih
    let G := (S ×ˢ (tiltBlock j ×ˢ tiltBlock j)).image (tiltJoin j)
    have hG : G.card = S.card * ((tiltBlock j).card * (tiltBlock j).card) := by
      dsimp [G]
      rw [card_image_iff.mpr (tiltJoinInjective hS), card_product, card_product]
    have hb := tiltBlockCapacity j
    have hb2 : (2 ^ 257 : ℕ)^2 ≤ (2 ^ 10 * (tiltBlock j).card)^2 := by gcongr
    refine ⟨G, ?_, ?_⟩
    · intro p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
      exact tiltAppendGood (hS a.1 ha₁) ha₂
    · calc
        (2 ^ budget (j+1))^2 = (2 ^ budget j)^2 * (2 ^ 257)^2 := by
          rw [tiltBudgetStep, pow_add, mul_pow]
        _ ≤ (2 ^ (20*j) * S.card) * (2 ^ 10 * (tiltBlock j).card)^2 :=
          Nat.mul_le_mul hcap hb2
        _ = 2 ^ (20*(j+1)) * G.card := by
          rw [hG, Nat.mul_add, pow_add]
          ring

-- A family of prefix pairs with positive block-by-block drift, of mass at least `2^(-20*j)`.
theorem tiltedPairs (j : ℕ) : ∃ S : Finset (Finset ℕ × Finset ℕ),
    S ⊆ (words j) ×ˢ (words j) ∧ (∀ p ∈ S, tilted j p.1 p.2) ∧
    (words j).card ^ 2 ≤ 2 ^ (20*j) * S.card := by
  obtain ⟨S,hS,hcap⟩ := tiltPairCount j
  refine ⟨S, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hx,hy,_,_⟩ := hS p hp
    exact mem_product.mpr ⟨mem_powerset.mpr (fun i hi => mem_range.mpr (hx i hi)),
      mem_powerset.mpr (fun i hi => mem_range.mpr (hy i hi))⟩
  · intro p hp u hu
    have hn := (hS p hp).2.2.2 u hu
    have hr : (u : ℝ) + 257 * (heads p.2 u : ℝ) ≤
        257 * (heads p.1 u : ℝ) + 66820 := by exact_mod_cast hn
    unfold margin
    linarith
  · simpa [words, card_powerset] using hcap

end FrontierRL.Nested319
namespace FrontierRL.Nested319

open Finset Real
open scoped BigOperators

-- A fixed (large) initial offset compensates for every early dip of the
-- duplicate test. The affine majorant will be used on all three pairs.
theorem linearBoundary (m : ℕ) :
    boundary m ≤ (m : ℝ)/1028 + 1000000 := by
  rcases m.eq_zero_or_pos with hm | hm
  · simp [hm, boundary]
  have h : (0:ℝ) < m := by exact_mod_cast hm
  have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < m / (17000000:ℝ) by positivity)
  rw [Real.log_div (ne_of_gt h) (by norm_num)] at hlog
  have hlarge : Real.log 17000000 ≤ 32 := by
    have htwo : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    calc
      _ ≤ Real.log ((2:ℝ)^32) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 32 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by linarith
  have hm' : Real.log m ≤ (m:ℝ)/17000000 + 31 := by linarith
  unfold boundary
  apply (show ∀ x y : ℝ, x ≤ y/4 → 4*x ≤ y from by intros;linarith)
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left hm' h.le, sq_nonneg (m:ℝ)]

theorem streamCap (x y : Finset ℕ) (a : Fin 3) (ha : a ≠ 0) (k : ℕ) :
    streams x y a k ≤ 1/4 := by
  simp only [streams, if_neg ha]
  split_ifs <;> norm_num

theorem countHeads (x : Finset ℕ) (m : ℕ) :
    (∑ k ∈ range m, if k ∈ x then (1:ℝ)/4 else 0) = (heads x m : ℝ)/4 := by
  have hs : (range m).filter (fun k => k ∈ x) = x.filter (fun k => k < m) := by
    ext i
    simp [and_comm]
  rw [← sum_filter, hs, sum_const, nsmul_eq_mul]
  unfold heads
  ring

theorem surviveTest {j m : ℕ} {x y : Finset ℕ} {z : Fin 3 → Fin 3 → ℝ}
    (hxy : tilted j x y) (hm : m ≤ budget j)
    (hz : ∀ a b : Fin 3, a < b → 1000065 ≤ z a b) :
    separation x y z m := by
  intro a b hlt
  refine (linearBoundary m).trans (le_trans ?_ (le_abs_self _))
  have hnoise := hz a b hlt
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by omega
    have lower : (m:ℝ) / 2 ≤ ∑ k ∈ range m, (streams x y a k - streams x y b k) := by
      calc
        _ = ∑ _k ∈ range m, (1:ℝ)/2 := by rw [sum_const,card_range,nsmul_eq_mul];ring
        _ ≤ _ := by
          apply sum_le_sum
          intro i _
          have hh : streams x y a i = 3/4 := by simp [ha, streams]
          linarith [streamCap x y b hb i]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  · have ha' : a = 1 := by omega
    have hb' : b = 2 := by omega
    have hs : (∑ k ∈ range m, (streams x y a k - streams x y b k)) = margin x y m := by
      rw [ha',hb',sum_sub_distrib]
      have hx : ∀ k, streams x y 1 k = (if k ∈ x then (1:ℝ)/4 else 0) := by
        intro k; simp [streams]
      have hy : ∀ k, streams x y 2 k = (if k ∈ y then (1:ℝ)/4 else 0) := by
        intro k; simp [streams]
      simp only [hx, hy, countHeads, margin]
      ring
    rw [hs]
    linarith [hxy m hm]

end FrontierRL.Nested319

namespace FrontierRL.Nested319.Path

open Finset
open scoped BigOperators

abbrev Tape := Fin 3 → ℕ → ℝ
abbrev Choices := ℕ → Fin 3

-- At local completed-pull count t, the source algorithm's next clock is t+1.
def count (a : Choices) (t : ℕ) (i : Fin 3) : ℕ :=
  ((range t).filter (fun k => a k = i)).card

def initialized (a : Choices) : Prop := ∀ k (hk : k < 3), a k = ⟨k,hk⟩

noncomputable def empirical (τ : Tape) (i : Fin 3) (c : ℕ) : ℝ :=
  (∑ k ∈ range c, τ i k)/(c:ℝ)

noncomputable def index (τ : Tape) (t : ℕ) (c : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  empirical τ i (c i) + Real.sqrt (2 * Real.log (t:ℝ)/(c i:ℝ))

def maximal (τ : Tape) (a : Choices) (t : ℕ) : Prop :=
  ∀ i : Fin 3, index τ t (count a t) i ≤ index τ t (count a t) (a t)

-- No condition on choices after n. In particular this is suitable for a path
-- stopped at its first attempted reset and completed arbitrarily afterwards.
def ucbPrefix (τ : Tape) (a : Choices) (n : ℕ) : Prop :=
  initialized a ∧ ∀ t : ℕ, 3 ≤ t → t < n → maximal τ a t

def minCount (a : Choices) (t : ℕ) : ℕ :=
  min (count a t 0) (min (count a t 1) (count a t 2))

def passesCheck (τ : Tape) (z : Fin 3 → Fin 3 → ℝ) (a : Choices) (t : ℕ) : Prop :=
  ∀ i k : Fin 3, i < k →
    boundary (minCount a t) ≤
      |z i k + ∑ q ∈ range (minCount a t), (τ i q - τ k q)|

-- The source updates its stored minimum by exactly one if the actual minimum
-- has risen. At completed-pull count t the next UCB clock is t+1, so log t.
def firstEpochThrough (τ : Tape) (z : Fin 3 → Fin 3 → ℝ) (a : Choices) (n : ℕ) : Prop :=
  3 ≤ n ∧ ucbPrefix τ a n ∧ minCount a 3 = 1 ∧
  (∀ t : ℕ, 3 ≤ t → t ≤ n → passesCheck τ z a t) ∧
  (∀ t : ℕ, 3 ≤ t → t < n → minCount a (t+1) =
    if minCount a t < minCount a (t+1) then minCount a t+1 else minCount a t) ∧
  (∀ t : ℕ, t ≤ n → ∑ i : Fin 3, count a t i = t)

-- Tapes can have arbitrary continuations: only the bounds and the given finite
-- prefix agreement are used. Arm zero remains the deterministic 3/4 type.
def compatible (j : ℕ) (x y : Finset ℕ) (τ : Tape) : Prop :=
  (∀ k, τ 0 k = 3/4) ∧
  (∀ i : Fin 3, i ≠ 0 → ∀ k, 0 ≤ τ i k ∧ τ i k ≤ 1/4) ∧
  (∀ i : Fin 3, ∀ k, k < budget j → τ i k = streams x y i k)

def event (j : ℕ) (x y : Finset ℕ) (z : Fin 3 → Fin 3 → ℝ) (τ : Tape) : Prop :=
  compatible j x y τ ∧ (∀ m : ℕ, m ≤ budget j → separation x y z m)

-- The caller need only verify the low-arm finite tape prefixes; the high-arm
-- agreement follows from its stated deterministic reward.
theorem compatible_of_low_prefixes (j : ℕ) (x y : Finset ℕ) (τ : Tape)
    (hHigh : ∀ k, τ 0 k = 3/4)
    (hBounds : ∀ i : Fin 3, i ≠ 0 → ∀ k, 0 ≤ τ i k ∧ τ i k ≤ 1/4)
    (hPrefix : ∀ i : Fin 3, i ≠ 0 → ∀ k, k < budget j → τ i k = streams x y i k) :
    compatible j x y τ := by
  refine ⟨hHigh,hBounds,?_⟩
  intro i k hk
  by_cases hi : i = 0
  · subst i
    simp [hHigh,streams]
  · exact hPrefix i hi k hk

theorem count_succ (a : Choices) (t : ℕ) (i : Fin 3) :
    count a (t+1) i = count a t i + if a t = i then 1 else 0 := by
  unfold count
  rw [range_add_one, filter_insert]
  by_cases h : a t = i
  · simp [h]
  · simp [h]

theorem count_mono (a : Choices) (i : Fin 3) {s t : ℕ} (hst : s ≤ t) :
    count a s i ≤ count a t i := by
  unfold count
  apply card_le_card
  intro k hk
  obtain ⟨hkr,hi⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hkr).trans_le hst),hi⟩

theorem count_init (a : Choices) (ha : initialized a) (i : Fin 3) : count a 3 i = 1 := by
  have h : (range 3).filter (fun k => a k = i) = {i.val} := by
    ext k
    simp only [mem_filter,mem_range,mem_singleton]
    constructor
    · rintro ⟨hk,hi⟩
      rw [ha k hk] at hi
      exact congrArg Fin.val hi
    · intro hk
      subst k
      exact ⟨i.isLt, ha i.val i.isLt⟩
  unfold count
  rw [h,card_singleton]

theorem count_pos (a : Choices) (ha : initialized a) (t : ℕ) (ht : 3 ≤ t) (i : Fin 3) :
    0 < count a t i := by
  have h := count_mono a i ht
  rw [count_init a ha i] at h
  omega

theorem min_init (a : Choices) (ha : initialized a) : minCount a 3 = 1 := by
  simp [minCount,count_init a ha]

theorem min_update (a : Choices) (t : ℕ) : minCount a (t+1) =
    if minCount a t < minCount a (t+1) then minCount a t+1 else minCount a t := by
  have hMono (i : Fin 3) := count_mono a i (Nat.le_succ t)
  have hStep (i : Fin 3) : count a (t+1) i ≤ count a t i + 1 := by
    rw [count_succ]
    split <;> omega
  have hlo : minCount a t ≤ minCount a (t+1) :=
    min_le_min (hMono 0) (min_le_min (hMono 1) (hMono 2))
  have hhi : minCount a (t+1) ≤ minCount a t+1 := by
    unfold minCount
    have h := min_le_min (hStep 0) (min_le_min (hStep 1) (hStep 2))
    omega
  split <;> omega

theorem count_total (a : Choices) (t : ℕ) : ∑ i : Fin 3, count a t i = t := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    simp only [count_succ, sum_add_distrib, ih]
    simp

-- Positive counts make each empirical average meaningful; the local maximum
-- has index at least 3/4 even though the other tapes continue arbitrarily.
theorem empirical_high {j : ℕ} {x y : Finset ℕ} {τ : Tape}
    (h : compatible j x y τ) (c : ℕ) (hc : 0 < c) : empirical τ 0 c = 3/4 := by
  have hcR : 0 < (c:ℝ) := by exact_mod_cast hc
  unfold empirical
  simp only [h.1, sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem empirical_low {j : ℕ} {x y : Finset ℕ} {τ : Tape}
    (h : compatible j x y τ) (i : Fin 3) (hi : i ≠ 0) (c : ℕ) (hc : 0 < c) :
    empirical τ i c ≤ 1/4 := by
  have hcR : 0 < (c:ℝ) := by exact_mod_cast hc
  unfold empirical
  apply (div_le_iff₀ hcR).mpr
  calc
    ∑ k ∈ range c, τ i k ≤ ∑ _k ∈ range c, (1/4:ℝ) :=
      sum_le_sum (fun k _ => (h.2.1 i hi k).2)
    _ = (1/4:ℝ) * (c:ℝ) := by simp [sum_const, nsmul_eq_mul, mul_comm]

theorem selected_low_count {j : ℕ} {x y : Finset ℕ} {τ : Tape}
    (h : compatible j x y τ) (a : Choices) (hinit : initialized a)
    (t : ℕ) (ht : 3 ≤ t) (hmax : maximal τ a t) (hi : a t ≠ 0) :
    (count a t (a t):ℝ) ≤ 8*Real.log (t:ℝ) := by
  have hc0 := count_pos a hinit t ht 0
  have hc := count_pos a hinit t ht (a t)
  have hcR : 0 < (count a t (a t):ℝ) := by exact_mod_cast hc
  have htR : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hLog : 0 ≤ Real.log (t:ℝ) := Real.log_nonneg htR
  have hHigh := empirical_high h _ hc0
  have hLow := empirical_low h _ hi _ hc
  have hIndex := hmax 0
  unfold index at hIndex
  rw [hHigh] at hIndex
  have hhalf : (1/2:ℝ) ≤ Real.sqrt (2 * Real.log (t:ℝ)/(count a t (a t):ℝ)) := by
    linarith [Real.sqrt_nonneg (2*Real.log (t:ℝ)/(count a t 0:ℝ))]
  have hsq := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/2) (Real.sqrt_nonneg _)).mpr hhalf
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2*Real.log (t:ℝ)/(count a t (a t):ℝ))] at hsq
  have hmul := (le_div_iff₀ hcR).mp hsq
  linarith

theorem horizon_ge_three (j : ℕ) (hj : 1 ≤ j) : 3 ≤ horizon j := by
  have h : (2:ℕ)^2 ≤ 2^(32*j) := by
    apply Nat.pow_le_pow_right (by norm_num)
    omega
  unfold horizon
  omega

theorem log_horizon_le (j : ℕ) : 8*Real.log (horizon j:ℝ) ≤ 256*(j:ℝ) := by
  have hlog : Real.log (2:ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  unfold horizon
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul]
  norm_num
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hlog)]

theorem low_bound {j : ℕ} (hj : 1 ≤ j) {x y : Finset ℕ} {τ : Tape}
    (h : compatible j x y τ) (a : Choices) (n : ℕ) (hn : 3 ≤ n) (horizonN : n ≤ horizon j)
    (hp : ucbPrefix τ a n) (i : Fin 3) (hi : i ≠ 0) : count a n i ≤ 256*j+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h3 : 3 ≤ n
    · have hprev : ucbPrefix τ a n := ⟨hp.1,fun t ht htn => hp.2 t ht (by omega)⟩
      have hprior := ih h3 (by omega) hprev
      rw [count_succ]
      by_cases hchoice : a n = i
      · have hne : a n ≠ 0 := hchoice ▸ hi
        have hc := selected_low_count h a hp.1 n h3 (hp.2 n h3 (by omega)) hne
        rw [hchoice] at hc
        have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hnhr : (n:ℝ) ≤ (horizon j:ℝ) := by exact_mod_cast (show n ≤ horizon j by omega)
        have hlog := Real.log_le_log hnr hnhr
        have hc' : (count a n i:ℝ) ≤ (256*j:ℕ) := by
          push_cast
          linarith [log_horizon_le j]
        have hb : count a n i ≤ 256*j := by exact_mod_cast hc'
        simp [hchoice]
        omega
      · simp [hchoice]
        exact hprior
    · have heq : n+1=3 := by omega
      rw [heq,count_init a hp.1]
      omega

theorem min_le_budget {j : ℕ} (hj : 1 ≤ j) {x y : Finset ℕ} {τ : Tape}
    (h : compatible j x y τ) (a : Choices) (n : ℕ) (hn : 3 ≤ n) (horizonN : n ≤ horizon j)
    (hp : ucbPrefix τ a n) : minCount a n ≤ budget j := by
  have h1 := low_bound hj h a n hn horizonN hp 1 (by decide)
  unfold minCount budget
  have hmin : min (count a n 0) (min (count a n 1) (count a n 2)) ≤ count a n 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  omega

-- Every actual first-epoch prefix has a passing check at its next local clock.
-- This rules out an earliest reset without assuming that the path continued.
theorem passes_prefix {j : ℕ} (hj : 1 ≤ j) {x y : Finset ℕ} {z : Fin 3 → Fin 3 → ℝ} {τ : Tape}
    (he : event j x y z τ) (a : Choices) (n : ℕ) (hn : 3 ≤ n) (horizonN : n ≤ horizon j)
    (hp : ucbPrefix τ a n) : passesCheck τ z a n := by
  have hm := min_le_budget hj he.1 a n hn horizonN hp
  intro i k hik
  have hsum : (∑ q ∈ range (minCount a n), (τ i q - τ k q)) =
      ∑ q ∈ range (minCount a n), (streams x y i q - streams x y k q) := by
    apply sum_congr rfl
    intro q hq
    have hqb := (mem_range.mp hq).trans_le hm
    rw [he.1.2.2 i q hqb,he.1.2.2 k q hqb]
  rw [hsum]
  exact he.2 _ hm i k hik

-- This statement needs only an arbitrary first-epoch prefix prior to the
-- next attempted check (rather than a hypothetical length-horizon continuation).
def prefixSafety : Prop := ∀ (j : ℕ) (x y : Finset ℕ) (z : Fin 3 → Fin 3 → ℝ) (τ : Tape)
    (a : Choices) (n : ℕ), 1 ≤ j → event j x y z τ → 3 ≤ n → n ≤ horizon j →
    ucbPrefix τ a n → passesCheck τ z a n ∧
      (∀ i : Fin 3, i ≠ 0 → count a n i ≤ budget j)

theorem checkedPrefixSafety : prefixSafety := by
  intro j x y z τ a n hj he hn hnh hp
  refine ⟨passes_prefix hj he a n hn hnh hp,?_⟩
  intro i hi
  have h := low_bound hj he.1 a n hn hnh hp i hi
  unfold budget
  omega

-- Fixed deterministic tie ordering: choose the smallest maximizing label.
noncomputable def selectMax (f : Fin 3 → ℝ) : Fin 3 :=
  if f 1 ≤ f 0 ∧ f 2 ≤ f 0 then 0 else if f 2 ≤ f 1 then 1 else 2

theorem selectMax_spec (f : Fin 3 → ℝ) (i : Fin 3) : f i ≤ f (selectMax f) := by
  unfold selectMax
  by_cases h0 : f 1 ≤ f 0 ∧ f 2 ≤ f 0
  · rw [if_pos h0]
    fin_cases i <;> simp_all
  · rw [if_neg h0]
    by_cases h1 : f 2 ≤ f 1
    · rw [if_pos h1]
      have h01 : f 0 ≤ f 1 := by
        by_contra h
        exact h0 ⟨(lt_of_not_ge h).le,h1.trans (lt_of_not_ge h).le⟩
      fin_cases i <;> simp_all
    · rw [if_neg h1]
      have h02 : f 0 ≤ f 2 := by
        by_contra h
        exact h0 ⟨(lt_of_not_ge h1).le.trans (lt_of_not_ge h).le,(lt_of_not_ge h).le⟩
      fin_cases i <;> simp_all [le_of_lt (lt_of_not_ge h1)]

noncomputable def chooseAt (τ : Tape) (t : ℕ) (c : Fin 3 → ℕ) : Fin 3 :=
  if h : t < 3 then ⟨t,h⟩ else selectMax (index τ t c)

noncomputable def generatedCounts (τ : Tape) : ℕ → Fin 3 → ℕ
  | 0 => fun _ => 0
  | t+1 => fun i => generatedCounts τ t i + if chooseAt τ t (generatedCounts τ t) = i then 1 else 0

noncomputable def generated (τ : Tape) : Choices :=
  fun t => chooseAt τ t (generatedCounts τ t)

theorem generatedCounts_eq (τ : Tape) (t : ℕ) : generatedCounts τ t = count (generated τ) t := by
  induction t with
  | zero => funext i; simp [generatedCounts,count]
  | succ t ih =>
    funext i
    rw [count_succ]
    simp only [generatedCounts,generated]
    rw [← ih]

theorem generated_prefix (τ : Tape) (n : ℕ) : ucbPrefix τ (generated τ) n := by
  refine ⟨?_,?_⟩
  · intro k hk
    simp [generated,chooseAt,hk]
  · intro t ht _ i
    have hn : ¬ t < 3 := by omega
    have hchoice : generated τ t = selectMax (index τ t (count (generated τ) t)) := by
      change chooseAt τ t (generatedCounts τ t) = _
      rw [chooseAt,dif_neg hn,generatedCounts_eq]
    rw [hchoice]
    exact selectMax_spec _ i

noncomputable def armMean (i : Fin 3) : ℝ := if i=0 then 3/4 else 1/8

noncomputable def meanLoss (a : Choices) (n : ℕ) : ℝ := ∑ k ∈ range n, (1-armMean (a k))

theorem loss_lower (a : Choices) (n : ℕ) : (n:ℝ)/4 ≤ meanLoss a n := by
  unfold meanLoss
  calc
    (n:ℝ)/4 = ∑ _k ∈ range n, (1/4:ℝ) := by simp [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      unfold armMean
      split <;> norm_num

-- The actual reward deficit also enjoys this bound on such a tape. The tape
-- index at pull k is its arm count before this pull (zero-based rewards).
noncomputable def rewardLoss (τ : Tape) (a : Choices) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (1-τ (a k) (count a k (a k)))

theorem rewardLoss_lower {j : ℕ} {x y : Finset ℕ} {τ : Tape}
    (h : compatible j x y τ) (a : Choices) (n : ℕ) : (n:ℝ)/4 ≤ rewardLoss τ a n := by
  unfold rewardLoss
  calc
    (n:ℝ)/4 = ∑ _k ∈ range n, (1/4:ℝ) := by simp [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      by_cases ha : a k = 0
      · have hval : τ (a k) (count a k (a k)) = 3/4 := by rw [ha,h.1]
        linarith
      · linarith [(h.2.1 (a k) ha (count a k (a k))).2]

def noResetResult : Prop := ∀ (j : ℕ) (x y : Finset ℕ) (z : Fin 3 → Fin 3 → ℝ) (τ : Tape),
    1 ≤ j → event j x y z τ →
    (∀ a : Choices, ucbPrefix τ a (horizon j) →
      firstEpochThrough τ z a (horizon j) ∧ (horizon j:ℝ)/4 ≤ meanLoss a (horizon j) ∧
      ∀ n : ℕ, 3 ≤ n → n ≤ horizon j → ∀ i : Fin 3, i ≠ 0 → count a n i ≤ budget j) ∧
    (∃ a : Choices, firstEpochThrough τ z a (horizon j) ∧ (horizon j:ℝ)/4 ≤ meanLoss a (horizon j))

theorem checkedNeverReset : noResetResult := by
  intro j x y z τ hj he
  have h3 := horizon_ge_three j hj
  have hall (a : Choices) (hp : ucbPrefix τ a (horizon j)) :
      firstEpochThrough τ z a (horizon j) ∧ (horizon j:ℝ)/4 ≤ meanLoss a (horizon j) ∧
      ∀ n : ℕ, 3 ≤ n → n ≤ horizon j → ∀ i : Fin 3, i ≠ 0 → count a n i ≤ budget j := by
    refine ⟨⟨h3,hp,min_init a hp.1,?_,?_,?_⟩, loss_lower a _,?_⟩
    · intro t ht htn
      have hpre : ucbPrefix τ a t := ⟨hp.1,fun u hu hut => hp.2 u hu (by omega)⟩
      exact passes_prefix hj he a t ht htn hpre
    · intro t _ _
      exact min_update a t
    · intro t _
      exact count_total a t
    · intro n hn hnh i hi
      have hpre : ucbPrefix τ a n := ⟨hp.1,fun u hu hun => hp.2 u hu (by omega)⟩
      have hlow := low_bound hj he.1 a n hn hnh hpre i hi
      unfold budget
      omega
  refine ⟨hall,?_⟩
  obtain ⟨hpath,hloss,_⟩ := hall (generated τ) (generated_prefix τ _)
  exact ⟨generated τ,hpath,hloss⟩

end FrontierRL.Nested319.Path
namespace FrontierRL.Nested319.Law

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section

-- Three independent uniform type labels, two independent fair binary
-- prefixes, and one independent standard Gaussian per unordered pair.
abbrev Group := Fin 3 × Fin 3 × Fin 3
abbrev Pair := Finset ℕ × Finset ℕ
abbrev Triple := ℝ × ℝ × ℝ

local instance wordsSpace : MeasurableSpace (Finset ℕ) := ⊤
local instance wordsSingleton : MeasurableSingletonClass (Finset ℕ) := ⟨fun _ => trivial⟩

def bad : Group := (1, 2, 2)
def groups : Measure Group := (PMF.uniformOfFintype Group).toMeasure
def pairs (j : ℕ) : Finset Pair := words j ×ˢ words j

theorem pairs_ne (j : ℕ) : (pairs j).Nonempty := by
  have h : (words j).Nonempty := ⟨∅, by simp [words]⟩
  exact h.product h

def prefixes (j : ℕ) : Measure Pair := (PMF.uniformOfFinset (pairs j) (pairs_ne j)).toMeasure
def normal : Measure ℝ := gaussianReal 0 1
def offsets : Measure Triple := normal.prod (normal.prod normal)

local instance groupsProb : IsProbabilityMeasure groups := by unfold groups; infer_instance
local instance prefixesProb (j : ℕ) : IsProbabilityMeasure (prefixes j) := by
  unfold prefixes; infer_instance
local instance normalProb : IsProbabilityMeasure normal := by unfold normal; infer_instance
local instance offsetsProb : IsProbabilityMeasure offsets := by unfold offsets; infer_instance

def tail : Set ℝ := Set.Ioi 1000065
def high : Set Triple := tail ×ˢ tail ×ˢ tail

def z (d : Triple) (a b : Fin 3) : ℝ :=
  if a = 0 then (if b = 1 then d.1 else d.2.1) else d.2.2

theorem highOffset {d : Triple} (h : d ∈ high) (a b : Fin 3) (_ : a < b) :
    1000065 ≤ z d a b := by
  have h₁ : 1000065 < d.1 := h.1
  have h₂ : 1000065 < d.2.1 := h.2.1
  have h₃ : 1000065 < d.2.2 := h.2.2
  unfold z
  split_ifs <;> linarith

theorem tail_pos : 0 < normal.real tail := by
  rw [measureReal_def]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro he
  have hv : volume tail = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero he
  simp [tail, Real.volume_Ioi] at hv

theorem high_pos : 0 < offsets.real high := by
  rw [offsets, high, measureReal_prod_prod, measureReal_prod_prod]
  exact mul_pos tail_pos (mul_pos tail_pos tail_pos)

theorem groupMass : groups.real {bad} = 1/27 := by
  rw [measureReal_def, groups, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num [Group, Fintype.card_prod]

theorem prefixMass (j : ℕ) {s : Finset Pair} (hs : s ⊆ pairs j) :
    (prefixes j).real (s : Set Pair) = (s.card:ℝ) / ((words j).card:ℝ)^2 := by
  classical
  rw [measureReal_def, prefixes, PMF.toMeasure_uniformOfFinset_apply _ _ s.measurableSet,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [pairs, card_product, Nat.cast_mul, pow_two]
  congr 3
  ext a
  simp only [Finset.mem_filter]
  exact ⟨fun ha => ha.2,fun ha => ⟨hs ha,ha⟩⟩

abbrev Sample (Ω : Type) := Group × Pair × Triple × Ω

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

def experiment (j : ℕ) : Measure (Sample Ω) :=
  groups.prod ((prefixes j).prod (offsets.prod P))

local instance experimentProb (j : ℕ) : IsProbabilityMeasure (experiment P j) := by
  unfold experiment
  infer_instance

def eventSet (s : Finset Pair) : Set (Sample Ω) :=
  ({bad} : Set Group) ×ˢ (s : Set Pair) ×ˢ high ×ˢ Set.univ

theorem eventMeasurable (s : Finset Pair) : MeasurableSet (eventSet (Ω := Ω) s) := by
  have ht : MeasurableSet tail := measurableSet_Ioi
  have hh : MeasurableSet high := ht.prod (ht.prod ht)
  exact (measurableSet_singleton _).prod (s.measurableSet.prod (hh.prod MeasurableSet.univ))

theorem mass (j : ℕ) {s : Finset Pair} (hs : s ⊆ pairs j) :
    (experiment P j).real (eventSet s) =
      (1/27) * ((s.card:ℝ) / ((words j).card:ℝ)^2 * offsets.real high) := by
  have hu : P.real Set.univ = 1 := by simp [measureReal_def]
  rw [experiment, eventSet, measureReal_prod_prod, measureReal_prod_prod,
    measureReal_prod_prod, groupMass, prefixMass j hs, hu, mul_one]

end

end FrontierRL.Nested319.Law
namespace FrontierRL.Nested319.Law

open MeasureTheory ProbabilityTheory Finset Path
open scoped ENNReal

noncomputable section
attribute [local instance] wordsSpace wordsSingleton
attribute [local instance] groupsProb prefixesProb normalProb offsetsProb experimentProb

-- A trace exposes precisely the first epoch. Later epochs may be chosen
-- arbitrarily, subject only to the one-step reward cap.
structure Trace where
  tape : Tape
  arm : Choices
  stop : ℕ
  later : ℕ → ℝ

def payoff (r : Trace) (k : ℕ) : ℝ :=
  if k < r.stop then r.tape (r.arm k) (Path.count r.arm k (r.arm k)) else r.later k

def deficit (n : ℕ) (r : Trace) : ℝ := ∑ k ∈ range n, (1 - payoff r k)

variable {Ω : Type}

-- For the ordered type draw (1,2,2) the rewards are 3/4, and independent
-- fair bits times 1/4. Type 0 has deterministic payoff 1. Only an upper
-- bound is used on all other type draws. This weakens the policy premises.
def legal (j : ℕ) (x : Sample Ω) (r : Trace) : Prop :=
  (∀ k : ℕ, k < horizon j → payoff r k ≤ 1) ∧
  (x.1 = bad →
    compatible j x.2.1.1 x.2.1.2 r.tape ∧
    3 ≤ r.stop ∧ r.stop ≤ horizon j ∧ ucbPrefix r.tape r.arm r.stop ∧
    (r.stop < horizon j → ¬ passesCheck r.tape (z x.2.2.1) r.arm r.stop))

theorem payoff_bound {j : ℕ} {x : Sample Ω} {r : Trace} (h : legal j x r) :
    0 ≤ deficit (horizon j) r := by
  exact sum_nonneg (fun k hk => sub_nonneg.mpr (h.1 k (mem_range.mp hk)))

theorem deficit_bound {j : ℕ} {x : Sample Ω} {r : Trace}
    (hj : 1 ≤ j) (h : legal j x r) (h₁ : x.1 = bad)
    (h₂ : tilted j x.2.1.1 x.2.1.2) (h₃ : x.2.2.1 ∈ high) :
    r.stop = horizon j ∧ (horizon j:ℝ)/4 ≤ deficit (horizon j) r := by
  obtain ⟨ht,hl,hu,hp,hr⟩ := h.2 h₁
  have he : Path.event j x.2.1.1 x.2.1.2 (z x.2.2.1) r.tape :=
    ⟨ht,fun _ hm => surviveTest h₂ hm (highOffset h₃)⟩
  have hpass := (checkedPrefixSafety j _ _ _ _ _ r.stop hj he hl hu hp).1
  have hs : r.stop = horizon j := le_antisymm hu (le_of_not_gt (fun hlt => hr hlt hpass))
  refine ⟨hs, ?_⟩
  have hval : deficit (horizon j) r = rewardLoss r.tape r.arm (horizon j) := by
    apply sum_congr rfl
    intro k hk
    rw [payoff, if_pos (show k < r.stop by rw [hs]; exact mem_range.mp hk)]
  rw [hval]
  exact rewardLoss_lower ht r.arm (horizon j)

variable [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

def risk (j : ℕ) (F : Sample Ω → Trace) : ℝ :=
  ∫ x, deficit (horizon j) (F x) ∂experiment P j

def realizes (j : ℕ) (F : Sample Ω → Trace) : Prop :=
  Integrable (fun x => deficit (horizon j) (F x)) (experiment P j) ∧
  (∀ᵐ x ∂experiment P j, legal j x (F x))

theorem cylinder {j : ℕ} (hj : 1 ≤ j) (F : Sample Ω → Trace)
    (hF : realizes P j F) {s : Finset Pair} (hs : s ⊆ pairs j)
    (ht : ∀ p ∈ s, tilted j p.1 p.2) :
    (1/27) * ((s.card:ℝ) / ((words j).card:ℝ)^2 * offsets.real high)
        * ((horizon j:ℝ)/4) ≤ risk P j F := by
  have hm := eventMeasurable (Ω := Ω) s
  rw [← mass P j hs, ← smul_eq_mul, ← integral_indicator_const _ hm]
  refine integral_mono_ae ((integrable_const _).indicator hm) hF.1 ?_
  filter_upwards [hF.2] with x h
  by_cases hx : x ∈ eventSet s
  · rw [Set.indicator_of_mem hx]
    exact (deficit_bound hj h hx.1 (ht _ hx.2.1) hx.2.2.1).2
  · rw [Set.indicator_of_notMem hx]
    exact payoff_bound h

end

end FrontierRL.Nested319.Law
namespace FrontierRL.Nested319.Law

open MeasureTheory ProbabilityTheory Finset Path

noncomputable section
attribute [local instance] wordsSpace wordsSingleton
attribute [local instance] groupsProb prefixesProb normalProb offsetsProb experimentProb

def constant : ℝ := offsets.real high / 108

theorem constant_pos : 0 < constant := div_pos high_pos (by norm_num)

theorem countLower {j : ℕ} {s : Finset Pair}
    (hc : (words j).card ^ 2 ≤ 2 ^ (20*j) * s.card) :
    constant * 2 ^ (12*j) ≤ (1/27) * ((s.card:ℝ) / ((words j).card:ℝ)^2 * offsets.real high)
        * ((horizon j:ℝ)/4) := by
  have hw : 0 < ((words j).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (words j).Nonempty from ⟨∅, by simp [words]⟩)
  have hb : ((words j).card:ℝ)^2 ≤ 2 ^ (20*j) * (s.card:ℝ) := by exact_mod_cast hc
  have hh : (horizon j:ℝ) = 2 ^ (12*j) * 2 ^ (20*j) := by
    rw [horizon, Nat.cast_pow, show 32*j = 12*j+20*j by omega, pow_add]
    norm_num
  rw [hh, constant]
  have ho := high_pos
  calc
    _ = offsets.real high / 108 * 2 ^ (12*j) *
        (((words j).card:ℝ)^2 / ((words j).card:ℝ)^2) := by
          rw [div_self (by positivity), mul_one]
    _ ≤ offsets.real high / 108 * 2 ^ (12*j) *
        ((2 ^ (20*j) * (s.card:ℝ)) / ((words j).card:ℝ)^2) := by gcongr
    _ = _ := by ring

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem lower {j : ℕ} (hj : 1 ≤ j) (F : Sample Ω → Trace) (hF : realizes P j F) :
    constant * 2 ^ (12*j) ≤ risk P j F := by
  obtain ⟨s,hs,ht,hc⟩ := tiltedPairs j
  exact (countLower hc).trans (cylinder P hj F hF hs ht)

def riskLaw (R : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ F : Sample Ω → Trace, realizes P j F ∧ R (horizon j) = risk P j F

def logarithmic (R : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → R n ≤ C * Real.log n

theorem quadraticGrowth (j : ℕ) : j^2 ≤ 2^(12*j) := by
  calc
    j^2 ≤ (2^j)^2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
    _ = 2^(j*2) := (pow_mul _ _ _).symm
    _ ≤ 2^(12*j) := Nat.pow_le_pow_right (by decide) (by omega)

theorem growthRefutes (R : ℕ → ℝ)
    (h : ∀ j : ℕ, 1 ≤ j → constant * 2^(12*j) ≤ R (horizon j)) : ¬ logarithmic R := by
  rintro ⟨C,hC,n₀,hupper⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (32*C/constant)
  let j := m + n₀ + 1
  have hj : 1 ≤ j := by unfold j; omega
  have hmj : m ≤ j := by unfold j; omega
  have hn : n₀ ≤ horizon j := by
    unfold horizon
    exact le_trans (show n₀ ≤ 32*j by unfold j;omega) Nat.lt_two_pow_self.le
  have hl : (j:ℝ)^2 ≤ 2^(12*j) := by
    exact_mod_cast quadraticGrowth j
  have hjr : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hlg : 32*C < (j:ℝ)*constant := by
    apply (div_lt_iff₀ constant_pos).mp
    exact hm.trans_le (by exact_mod_cast hmj)
  have hi := (h j hj).trans (hupper _ hn)
  have hsmall : Real.log (horizon j:ℝ) ≤ 32*(j:ℝ) := by linarith [log_horizon_le j]
  have hbad := (mul_le_mul_of_nonneg_left hl constant_pos.le).trans
    (hi.trans (mul_le_mul_of_nonneg_left hsmall hC))
  linarith only [hbad, mul_lt_mul_of_pos_right hlg hjr]

theorem superlog (R : ℕ → ℝ) (h : riskLaw P R) : ¬ logarithmic R := by
  apply growthRefutes
  intro j hj
  obtain ⟨F,hF,hR⟩ := h j hj
  exact (lower P hj F hF).trans_eq hR.symm

end

end FrontierRL.Nested319.Law
namespace FrontierRL.Nested319.Law

open MeasureTheory ProbabilityTheory Finset Path
open scoped Classical

noncomputable section
attribute [local instance] wordsSpace wordsSingleton
attribute [local instance] groupsProb prefixesProb normalProb offsetsProb experimentProb

-- Remaining fair bits, up to the global horizon.
abbrev Extra := Finset ℕ × Finset ℕ × Finset ℕ
abbrev Data := Group × Pair × Extra
abbrev Point := Sample Extra

def fair (n : ℕ) : Measure (Finset ℕ) :=
  (PMF.uniformOfFinset (range n).powerset ⟨∅, by simp⟩).toMeasure

def extraLaw (j : ℕ) : Measure Extra :=
  (fair (horizon j)).prod ((fair (horizon j)).prod (fair (horizon j)))

local instance extraProb (j : ℕ) : IsProbabilityMeasure (extraLaw j) := by
  unfold extraLaw fair
  infer_instance

def data (x : Point) : Data := (x.1, x.2.1, x.2.2.2)
def kind (d : Data) (i : Fin 3) : Fin 3 :=
  if i = 0 then d.1.1 else if i = 1 then d.1.2.1 else d.1.2.2

def extraBits (d : Data) (i : Fin 3) : Finset ℕ :=
  if i = 0 then d.2.2.1 else if i = 1 then d.2.2.2.1 else d.2.2.2.2

def bits (j : ℕ) (d : Data) (i : Fin 3) (k : ℕ) : Finset ℕ :=
  if k < budget j ∧ i ≠ 0 then (if i = 1 then d.2.1.1 else d.2.1.2)
  else extraBits d i

def tape (j : ℕ) (d : Data) : Tape := fun i k =>
  if kind d i = 0 then 1 else if kind d i = 1 then 3/4
  else if k ∈ bits j d i k then 1/4 else 0

theorem unitTape (j : ℕ) (d : Data) (i : Fin 3) (k : ℕ) :
    0 ≤ tape j d i k ∧ tape j d i k ≤ 1 := by
  unfold tape
  split_ifs <;> norm_num

theorem bad_compatible (j : ℕ) (x : Point) (hx : x.1 = bad) :
    compatible j x.2.1.1 x.2.1.2 (tape j (data x)) := by
  have highKind : kind (data x) 0 = 1 := by simp [kind,data,hx,bad]
  have lowKind (i : Fin 3) (hi : i ≠ 0) : kind (data x) i = 2 := by
    simp [kind,data,hx,bad,hi]
  apply compatible_of_low_prefixes
  · intro k
    simp [tape,highKind]
  · intro i hi k
    simp only [tape,lowKind i hi,show (2:Fin 3) ≠ 0 by decide,
      show (2:Fin 3) ≠ 1 by decide,if_false]
    split <;> norm_num
  · intro i hi k hk
    rw [tape, lowKind i hi]
    simp [bits,hk,hi,data,streams]
    split <;> simp_all

def action (j : ℕ) (d : Data) : Choices := generated (tape j d)

def stopTest (j : ℕ) (x : Point) (t : ℕ) : Prop :=
  t = horizon j ∨ (3 ≤ t ∧
    ¬ passesCheck (tape j (data x)) (z x.2.2.1) (action j (data x)) t)

theorem existsStop (j : ℕ) (x : Point) : ∃ t, stopTest j x t :=
  ⟨horizon j, Or.inl rfl⟩

def reset (j : ℕ) (x : Point) : ℕ := Nat.find (existsStop j x)

theorem reset_le (j : ℕ) (x : Point) : reset j x ≤ horizon j :=
  Nat.find_min' (existsStop j x) (Or.inl rfl)

theorem beforeReset (j : ℕ) (x : Point) (t : ℕ) (hl : 3 ≤ t) (hu : t < reset j x) :
    passesCheck (tape j (data x)) (z x.2.2.1) (action j (data x)) t := by
  by_contra h
  exact hu.not_ge (Nat.find_min' (existsStop j x) (Or.inr ⟨hl,h⟩))

-- Only the first epoch is charged. Award the best possible payoff after
-- the first failed test, even when a restart would miss the best type.
def first (j : ℕ) (x : Point) : Trace :=
  ⟨tape j (data x), action j (data x), reset j x, fun _ => 1⟩

theorem payFirst (j k : ℕ) (x : Point) :
    0 ≤ payoff (first j x) k ∧ payoff (first j x) k ≤ 1 := by
  simp only [first,payoff]
  split
  · exact unitTape _ _ _ _
  · norm_num

theorem legalFirst {j : ℕ} (hj : 1 ≤ j) (x : Point) : legal j x (first j x) := by
  refine ⟨fun k _ => (payFirst j k x).2, fun h => ?_⟩
  have hs : stopTest j x (reset j x) := Nat.find_spec (existsStop j x)
  refine ⟨bad_compatible j x h, ?_, reset_le j x, generated_prefix (tape j (data x)) _, ?_⟩
  · change 3 ≤ reset j x
    exact hs.elim (fun he => (horizon_ge_three j hj).trans_eq he.symm) (fun hr => hr.1)
  · intro hlt
    exact (hs.resolve_left hlt.ne).2

end

end FrontierRL.Nested319.Law
namespace FrontierRL.Nested319.Law

open MeasureTheory ProbabilityTheory Finset Path
open scoped Classical
noncomputable section
attribute [local instance] wordsSpace wordsSingleton
attribute [local instance] groupsProb prefixesProb normalProb offsetsProb experimentProb extraProb

theorem measurable_data : Measurable data :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)

theorem measurable_on_data {α : Type} [MeasurableSpace α] (f : Data → α) :
    Measurable (fun x => f (data x)) :=
  (measurable_of_countable f).comp measurable_data

theorem measurable_pass (j t : ℕ) :
    MeasurableSet {x : Point |
      passesCheck (tape j (data x)) (z x.2.2.1) (action j (data x)) t} := by
  unfold passesCheck
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro k
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro _
  have h : Measurable (fun x : Point => z x.2.2.1 i k) := by
    unfold z
    split_ifs <;> fun_prop
  exact measurableSet_le
    (measurable_on_data fun d => boundary (minCount (action j d) t))
    (h.add (measurable_on_data fun d =>
      ∑ q ∈ range (minCount (action j d) t), (tape j d i q - tape j d k q))).abs

theorem measurable_reset (j : ℕ) : Measurable (reset j) := by
  apply measurable_find (existsStop j)
  intro k
  by_cases he : k = horizon j
  · simp [stopTest,he]
  by_cases hl : 3 ≤ k
  · simp only [stopTest,he,false_or,hl,true_and]
    exact (measurable_pass j k).compl
  · simp [stopTest,he,hl]

theorem measurable_deficit (j : ℕ) :
    Measurable (fun x => deficit (horizon j) (first j x)) := by
  apply Finset.measurable_sum
  intro k _
  apply Measurable.sub measurable_const
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_reset j))
    (measurable_on_data fun d =>
      tape j d (action j d k) (Path.count (action j d) k (action j d k))) measurable_const

theorem realized {j : ℕ} (hj : 1 ≤ j) : realizes (extraLaw j) j (first j) := by
  refine ⟨?_,Filter.Eventually.of_forall (legalFirst hj)⟩
  apply Integrable.mono' (integrable_const (horizon j:ℝ)) (measurable_deficit j).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (payoff_bound (legalFirst hj x))]
  calc
    deficit (horizon j) (first j x) ≤ ∑ _ ∈ range (horizon j), (1:ℝ) :=
      sum_le_sum fun k _ => sub_le_self _ (payFirst j k x).1
    _ = _ := by simp

def firstRisk (j : ℕ) : ℝ := risk (extraLaw j) j (first j)

theorem firstLower {j : ℕ} (hj : 1 ≤ j) :
    constant * 2^(12*j) ≤ firstRisk j := lower (extraLaw j) hj (first j) (realized hj)

theorem noLog (R : ℕ → ℝ) (h : ∀ j : ℕ, 1 ≤ j → firstRisk j ≤ R (horizon j)) :
    ¬ logarithmic R := growthRefutes R (fun j hj => (firstLower hj).trans (h j hj))

end

end FrontierRL.Nested319.Law

namespace FrontierRL.Nested319.Law

open MeasureTheory ProbabilityTheory Finset Path
open scoped Classical
noncomputable section
attribute [local instance] wordsSpace wordsSingleton
attribute [local instance] groupsProb prefixesProb normalProb offsetsProb experimentProb extraProb

-- The benchmark pays 1 from the stopping time onward. No continuation
-- whose rewards are at most 1 can have a smaller expected shortfall.
def agrees (j : ℕ) (x : Point) (reward : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, k < horizon j → reward k ≤ 1 ∧
    (k < reset j x → reward k = payoff (first j x) k)

def shortfall (n : ℕ) (reward : ℕ → ℝ) : ℝ := ∑ k ∈ range n, (1 - reward k)

theorem charge {j : ℕ} {x : Point} {reward : ℕ → ℝ} (h : agrees j x reward) :
    deficit (horizon j) (first j x) ≤ shortfall (horizon j) reward := by
  apply sum_le_sum
  intro k hk
  obtain ⟨hc,he⟩ := h k (mem_range.mp hk)
  by_cases hb : k < reset j x
  · rw [he hb]
  · simp only [payoff,first,hb,if_false]
    exact sub_le_sub_left hc _

theorem expectationCharge (j : ℕ) (hj : 1 ≤ j) (Y : Point → ℕ → ℝ)
    (hy : ∀ᵐ x ∂experiment (extraLaw j) j, agrees j x (Y x))
    (hi : Integrable (fun x => shortfall (horizon j) (Y x)) (experiment (extraLaw j) j)) :
    firstRisk j ≤ ∫ x, shortfall (horizon j) (Y x) ∂experiment (extraLaw j) j := by
  apply integral_mono_ae (realized hj).1 hi
  filter_upwards [hy] with x h
  exact charge h

-- A lower benchmark on every horizon n ≥ 1 uses the first epoch only
-- through the last power of 2^32 at or below n.
def block (n : ℕ) := Nat.log 2 n / 32
def benchmark (n : ℕ) : ℝ := firstRisk (block n)

theorem through (n : ℕ) (hn : 1 ≤ n) : horizon (block n) ≤ n := by
  unfold horizon block
  have he := Nat.mul_div_le (Nat.log 2 n) 32
  exact (Nat.pow_le_pow_right (show 0 < 2 by decide) he).trans
    (Nat.pow_log_le_self 2 (by omega))

theorem exactBlock (j : ℕ) : block (horizon j) = j := by
  unfold block horizon
  rw [Nat.log_pow (by decide)]
  omega

theorem benchmarkNonLog : ¬ logarithmic benchmark := by
  apply noLog
  intro j _
  simp [benchmark,exactBlock]

end

end FrontierRL.Nested319.Law
namespace FrontierRL.Nested319.Certificate

open scoped Classical
open MeasureTheory ProbabilityTheory Finset Path Law
attribute [local instance] wordsSpace wordsSingleton
attribute [local instance] groupsProb prefixesProb normalProb offsetsProb experimentProb extraProb

def prefixCount : Prop :=
  ∀ j : ℕ, ∃ s : Finset Pair, s ⊆ pairs j ∧ (∀ p ∈ s, tilted j p.1 p.2) ∧
    (words j).card ^ 2 ≤ 2 ^ (20*j) * s.card

theorem checkedPrefixCount : prefixCount := tiltedPairs

def allTests : Prop :=
  ∀ (j : ℕ) (x y : Finset ℕ) (u : Fin 3 → Fin 3 → ℝ),
    tilted j x y → (∀ a b : Fin 3, a < b → 1000065 ≤ u a b) →
    ∀ m : ℕ, m ≤ budget j → separation x y u m

theorem checkedAllTests : allTests := by
  intro j x y u h hu m hm
  exact surviveTest h hm hu

def arbitraryTies : Prop := prefixSafety ∧ noResetResult

theorem checkedArbitraryTies : arbitraryTies :=
  ⟨checkedPrefixSafety,checkedNeverReset⟩

def probabilityCost : Prop :=
  0 < normal.real tail ∧ constant = (normal.real tail)^3 / 108 ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (j : ℕ) (s : Finset Pair), s ⊆ pairs j →
      (experiment P j).real (eventSet s) =
        (1/27) * ((s.card:ℝ) / ((words j).card:ℝ)^2 * offsets.real high)

theorem checkedProbabilityCost : probabilityCost := by
  refine ⟨tail_pos,?_,?_⟩
  · rw [constant,offsets,high,measureReal_prod_prod,measureReal_prod_prod]
    ring
  · intro Ω _ P _ j s h
    exact mass P j h

def firstEpoch : Prop :=
  ∀ j : ℕ, 1 ≤ j → realizes (extraLaw j) j (first j) ∧
    ∀ x : Point, ucbPrefix (tape j (data x)) (action j (data x)) (reset j x) ∧
      reset j x ≤ horizon j ∧
      (∀ t : ℕ, 3 ≤ t → t < reset j x →
        passesCheck (tape j (data x)) (z x.2.2.1) (action j (data x)) t) ∧
      (reset j x < horizon j →
        ¬ passesCheck (tape j (data x)) (z x.2.2.1) (action j (data x)) (reset j x))

theorem checkedFirstEpoch : firstEpoch := by
  intro j hj
  refine ⟨realized hj,?_⟩
  intro x
  refine ⟨generated_prefix _ _, reset_le j x, beforeReset j x, ?_⟩
  intro h
  have hs : stopTest j x (reset j x) := Nat.find_spec (existsStop j x)
  exact (hs.resolve_left h.ne).2

def firstEpochLoss : Prop :=
  0 < constant ∧ ∀ j : ℕ, 1 ≤ j → constant * 2^(12*j) ≤ firstRisk j

theorem checkedFirstEpochLoss : firstEpochLoss :=
  ⟨constant_pos,fun _ hj => firstLower hj⟩

def allContinuations : Prop :=
  ∀ (j : ℕ), 1 ≤ j → ∀ (Y : Point → ℕ → ℝ),
    (∀ᵐ x ∂experiment (extraLaw j) j, agrees j x (Y x)) →
    Integrable (fun x => shortfall (horizon j) (Y x)) (experiment (extraLaw j) j) →
    firstRisk j ≤ ∫ x, shortfall (horizon j) (Y x) ∂experiment (extraLaw j) j

theorem checkedAllContinuations : allContinuations := expectationCharge

def noLogarithmicBound : Prop :=
  (∀ n : ℕ, 1 ≤ n → horizon (block n) ≤ n) ∧ ¬ logarithmic benchmark ∧
  ∀ R : ℕ → ℝ, (∀ j : ℕ, 1 ≤ j → firstRisk j ≤ R (horizon j)) → ¬ logarithmic R

theorem checkedNoLogarithmicBound : noLogarithmicBound :=
  ⟨through, benchmarkNonLog, noLog⟩

def arbitraryExecutions : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
    (∀ (j : ℕ), 1 ≤ j → ∀ F : Sample Ω → Trace, realizes P j F →
      constant * 2^(12*j) ≤ risk P j F) ∧
    (∀ R : ℕ → ℝ, riskLaw P R → ¬ logarithmic R)

theorem checkedArbitraryExecutions : arbitraryExecutions := by
  intro Ω _ P _
  exact ⟨fun _ hj => lower P hj,superlog P⟩

end FrontierRL.Nested319.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Nested319.Certificate.prefixCount := FrontierRL.Nested319.Certificate.checkedPrefixCount
#print axioms FrontierRL.Nested319.Certificate.checkedPrefixCount
example : FrontierRL.Nested319.Certificate.allTests := FrontierRL.Nested319.Certificate.checkedAllTests
#print axioms FrontierRL.Nested319.Certificate.checkedAllTests
example : FrontierRL.Nested319.Certificate.arbitraryTies := FrontierRL.Nested319.Certificate.checkedArbitraryTies
#print axioms FrontierRL.Nested319.Certificate.checkedArbitraryTies
example : FrontierRL.Nested319.Certificate.probabilityCost := FrontierRL.Nested319.Certificate.checkedProbabilityCost
#print axioms FrontierRL.Nested319.Certificate.checkedProbabilityCost
example : FrontierRL.Nested319.Certificate.firstEpoch := FrontierRL.Nested319.Certificate.checkedFirstEpoch
#print axioms FrontierRL.Nested319.Certificate.checkedFirstEpoch
example : FrontierRL.Nested319.Certificate.firstEpochLoss := FrontierRL.Nested319.Certificate.checkedFirstEpochLoss
#print axioms FrontierRL.Nested319.Certificate.checkedFirstEpochLoss
example : FrontierRL.Nested319.Certificate.allContinuations := FrontierRL.Nested319.Certificate.checkedAllContinuations
#print axioms FrontierRL.Nested319.Certificate.checkedAllContinuations
example : FrontierRL.Nested319.Certificate.noLogarithmicBound := FrontierRL.Nested319.Certificate.checkedNoLogarithmicBound
#print axioms FrontierRL.Nested319.Certificate.checkedNoLogarithmicBound
example : FrontierRL.Nested319.Certificate.arbitraryExecutions := FrontierRL.Nested319.Certificate.checkedArbitraryExecutions
#print axioms FrontierRL.Nested319.Certificate.checkedArbitraryExecutions

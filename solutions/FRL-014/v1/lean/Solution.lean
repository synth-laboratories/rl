import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Bits

set_option autoImplicit false

namespace FrontierRL.Bits
open Finset

abbrev Position (t : ℕ) := Fin (4 * t)
abbrev Symbol (t : ℕ) := Fin (2 ^ t)
abbrev Word (t : ℕ) := Position t → Symbol t
abbrev Message (t : ℕ) := Fin (2 ^ (t * t))

noncomputable def matchingPositions (t : ℕ) (answer word : Word t) :
    Finset (Position t) :=
  univ.filter fun i => answer i = word i

-- The decoder for a message is a whole vector of possible query answers.
noncomputable def heavyWords (t : ℕ) (encode : Word t → Message t)
    (decode : Message t → Word t) : Finset (Word t) := by
  classical
  exact univ.filter fun word => 2 * t ≤ (matchingPositions t (decode (encode word)) word).card

noncomputable def successfulPairs (t : ℕ) (encode : Word t → Message t)
    (decode : Message t → Word t) : Finset (Word t × Position t) := by
  classical
  exact univ.filter fun pair => decode (encode pair.1) pair.2 = pair.1 pair.2

-- The heavy fraction is at most one quarter under the uniform word distribution.
def heavyWordBound : Prop :=
  ∀ (t : ℕ) (encode : Word t → Message t) (decode : Message t → Word t),
    5 ≤ t → 4 * (heavyWords t encode decode).card ≤ (2 ^ t) ^ (4 * t)

-- Independent uniform word and query have success probability at most three quarters.
def oneBlock : Prop :=
  ∀ (t : ℕ) (encode : Word t → Message t) (decode : Message t → Word t),
    5 ≤ t →
      4 * (successfulPairs t encode decode).card ≤ 3 * (4 * t) * (2 ^ t) ^ (4 * t)

-- p is the probability of no reveal. The other branch can succeed with probability one.
def revealingMixture : Prop :=
  ∀ (p u v : ℝ), 0 ≤ p → p ≤ 1 → u ≤ 3 / 4 → v ≤ 1 →
    p * u + (1 - p) * v ≤ 1 - p / 4

-- survival k is the unconditional probability of completing the first k blocks.
-- A conditional bound for every surviving history implies the recurrence here.
def survivalAmplification : Prop :=
  ∀ (t d C : ℕ) (survival : ℕ → ℝ),
    let blocks := 4 * C * 2 ^ (5 * d * t)
    survival 0 = 1 →
    (∀ k, k < blocks →
      survival (k + 1) ≤ survival k * (1 - 1 / (4 * (2 : ℝ) ^ (5 * d * t)))) →
    survival blocks ≤ Real.exp (-(C : ℝ))

end FrontierRL.Bits
namespace FrontierRL.Bits
open Finset

private theorem wordCount (t : ℕ) :
    Fintype.card (Word t) = (2 ^ t) ^ (4 * t) := by
  simp [Word, Position, Symbol]

private theorem matchingPositionsBound (t : ℕ) (answer word : Word t) :
    (matchingPositions t answer word).card ≤ 4 * t := by
  simpa [Position] using Finset.card_le_univ (matchingPositions t answer word)

-- Fixing some coordinates leaves only the values on the complement free.
private noncomputable def fixedWords (t : ℕ) (answer : Word t)
    (required : Finset (Position t)) : Finset (Word t) := by
  classical
  exact univ.filter fun word => ∀ i ∈ required, answer i = word i

private theorem fixedWordsBound (t : ℕ) (answer : Word t)
    (required : Finset (Position t)) (hrequired : 2 * t ≤ required.card) :
    (fixedWords t answer required).card ≤ (2 ^ t) ^ (2 * t) := by
  classical
  let restrict : Word t → ({i : Position t // i ∈ requiredᶜ} → Symbol t) :=
    fun word i => word i.1
  have hinjective : Set.InjOn restrict ↑(fixedWords t answer required) := by
    intro x hx y hy hequal
    have hx' : ∀ i ∈ required, answer i = x i := by
      simpa [fixedWords] using hx
    have hy' : ∀ i ∈ required, answer i = y i := by
      simpa [fixedWords] using hy
    funext i
    by_cases hi : i ∈ required
    · exact (hx' i hi).symm.trans (hy' i hi)
    · have hic : i ∈ requiredᶜ := by simpa using hi
      exact congrFun hequal ⟨i, hic⟩
  have hcomplement : requiredᶜ.card ≤ 2 * t := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  calc
    (fixedWords t answer required).card ≤
        (univ : Finset ({i : Position t // i ∈ requiredᶜ} → Symbol t)).card :=
      Finset.card_le_card_of_injOn restrict (by simp [Set.MapsTo]) hinjective
    _ = (2 ^ t) ^ requiredᶜ.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    _ ≤ (2 ^ t) ^ (2 * t) := Nat.pow_le_pow_right (by positivity) hcomplement

private noncomputable def largeAgreementWords (t : ℕ) (answer : Word t) :
    Finset (Word t) := by
  classical
  exact univ.filter fun word => 2 * t ≤ (matchingPositions t answer word).card

-- Every word with large agreement belongs to a fixed-coordinate set.
private theorem largeAgreementBound (t : ℕ) (answer : Word t) :
    (largeAgreementWords t answer).card ≤ 2 ^ (4 * t) * (2 ^ t) ^ (2 * t) := by
  classical
  let subsets : Finset (Finset (Position t)) :=
    (univ : Finset (Position t)).powerset.filter (fun required => 2 * t ≤ required.card)
  have hcovered : largeAgreementWords t answer ⊆ subsets.biUnion (fixedWords t answer) := by
    intro word hword
    have hcard : 2 * t ≤ (matchingPositions t answer word).card := by
      simpa [largeAgreementWords] using hword
    apply Finset.mem_biUnion.mpr
    refine ⟨matchingPositions t answer word, ?_, ?_⟩
    · simp [subsets, hcard]
    · simp [fixedWords, matchingPositions]
  have hsubsets : subsets.card ≤ 2 ^ (4 * t) := by
    calc
      subsets.card ≤ (univ : Finset (Position t)).powerset.card :=
        Finset.card_filter_le _ _
      _ = 2 ^ (4 * t) := by simp [Position]
  calc
    (largeAgreementWords t answer).card ≤ (subsets.biUnion (fixedWords t answer)).card :=
      Finset.card_le_card hcovered
    _ ≤ ∑ required ∈ subsets, (fixedWords t answer required).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _required ∈ subsets, (2 ^ t) ^ (2 * t) := by
      apply Finset.sum_le_sum
      intro required hrequired
      exact fixedWordsBound t answer required (Finset.mem_filter.mp hrequired).2
    _ = subsets.card * (2 ^ t) ^ (2 * t) := by simp
    _ ≤ 2 ^ (4 * t) * (2 ^ t) ^ (2 * t) := Nat.mul_le_mul_right _ hsubsets

-- The second union covers all messages, regardless of which words use them.
private theorem heavyUnionBound (t : ℕ) (encode : Word t → Message t)
    (decode : Message t → Word t) :
    (heavyWords t encode decode).card ≤
      2 ^ (t * t) * (2 ^ (4 * t) * (2 ^ t) ^ (2 * t)) := by
  classical
  let family := fun message => largeAgreementWords t (decode message)
  have hcovered : heavyWords t encode decode ⊆
      (univ : Finset (Message t)).biUnion family := by
    intro word hword
    refine Finset.mem_biUnion.mpr ⟨encode word, Finset.mem_univ _, ?_⟩
    simpa [family, heavyWords, largeAgreementWords] using hword
  calc
    (heavyWords t encode decode).card ≤ ((univ : Finset (Message t)).biUnion family).card :=
      Finset.card_le_card hcovered
    _ ≤ ∑ message : Message t, (family message).card := Finset.card_biUnion_le
    _ ≤ ∑ _message : Message t, 2 ^ (4 * t) * (2 ^ t) ^ (2 * t) := by
      apply Finset.sum_le_sum
      intro message _
      exact largeAgreementBound t (decode message)
    _ = 2 ^ (t * t) * (2 ^ (4 * t) * (2 ^ t) ^ (2 * t)) := by
      simp [Message]

theorem checkedHeavy : heavyWordBound := by
  intro t encode decode ht
  have hexponent : 2 + t * t + 4 * t + t * (2 * t) ≤ t * (4 * t) := by
    nlinarith [Nat.mul_le_mul_left t ht]
  calc
    4 * (heavyWords t encode decode).card ≤
      4 * (2 ^ (t * t) * (2 ^ (4 * t) * (2 ^ t) ^ (2 * t))) :=
      Nat.mul_le_mul_left 4 (heavyUnionBound t encode decode)
    _ = 2 ^ (2 + t * t + 4 * t + t * (2 * t)) := by
      simp only [Nat.pow_add, Nat.pow_mul 2 t (2 * t)]
      norm_num
      ring
    _ ≤ 2 ^ (t * (4 * t)) := Nat.pow_le_pow_right (by decide) hexponent
    _ = (2 ^ t) ^ (4 * t) := Nat.pow_mul _ _ _

-- Counting the agreeing pairs by their word gives a sum of agreement counts.
private theorem successfulPairCount (t : ℕ) (encode : Word t → Message t)
    (decode : Message t → Word t) :
    (successfulPairs t encode decode).card =
      ∑ word : Word t, (matchingPositions t (decode (encode word)) word).card := by
  classical
  unfold successfulPairs
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro word _
  exact (Finset.card_filter _ _).symm

theorem checkedBlock : oneBlock := by
  intro t encode decode ht
  classical
  let heavy := heavyWords t encode decode
  have hheavy : 4 * heavy.card ≤ (2 ^ t) ^ (4 * t) :=
    checkedHeavy t encode decode ht
  have hsum :
      (successfulPairs t encode decode).card ≤
        (2 ^ t) ^ (4 * t) * (2 * t) + heavy.card * (4 * t) := by
    calc
      (successfulPairs t encode decode).card =
          ∑ word : Word t, (matchingPositions t (decode (encode word)) word).card :=
        successfulPairCount t encode decode
      _ ≤ ∑ word : Word t, (2 * t + if word ∈ heavy then 4 * t else 0) := by
        apply Finset.sum_le_sum
        intro word _
        by_cases hword : word ∈ heavy
        · rw [if_pos hword]
          have hcap := matchingPositionsBound t (decode (encode word)) word
          omega
        · have hsmall : ¬ 2 * t ≤ (matchingPositions t (decode (encode word)) word).card := by
            simpa [heavy, heavyWords] using hword
          rw [if_neg hword]
          omega
      _ = (2 ^ t) ^ (4 * t) * (2 * t) + heavy.card * (4 * t) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul,
          Finset.card_univ, wordCount, ← Finset.sum_filter,
          Finset.sum_const, Nat.nsmul_eq_mul]
        have hunivFilter : (univ : Finset (Word t)).filter (fun word => word ∈ heavy) =
            heavy := by
          ext word
          simp
        rw [hunivFilter]
  calc
    4 * (successfulPairs t encode decode).card ≤
        4 * ((2 ^ t) ^ (4 * t) * (2 * t) + heavy.card * (4 * t)) :=
      Nat.mul_le_mul_left 4 hsum
    _ = 4 * ((2 ^ t) ^ (4 * t) * (2 * t)) + (4 * heavy.card) * (4 * t) := by ring
    _ ≤ 4 * ((2 ^ t) ^ (4 * t) * (2 * t)) + (2 ^ t) ^ (4 * t) * (4 * t) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hheavy) _
    _ = 3 * (4 * t) * (2 ^ t) ^ (4 * t) := by ring

theorem checkedMixture : revealingMixture := by
  intro p u v hp hp1 hu hv
  have hfirst := mul_le_mul_of_nonneg_left hu hp
  have hsecond := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hp1)
  linarith

theorem checkedAmplification : survivalAmplification := by
  intro t d C survival
  let blocks : ℕ := 4 * C * 2 ^ (5 * d * t)
  let failure : ℝ := 1 / (4 * (2 : ℝ) ^ (5 * d * t))
  change survival 0 = 1 →
    (∀ k, k < blocks → survival (k + 1) ≤ survival k * (1 - failure)) →
    survival blocks ≤ Real.exp (-(C : ℝ))
  intro hstart hstep
  have hdenominator : 0 < 4 * (2 : ℝ) ^ (5 * d * t) := by positivity
  have hdenominator1 : 1 ≤ 4 * (2 : ℝ) ^ (5 * d * t) := by
    have hpow : (1 : ℝ) ≤ 2 ^ (5 * d * t) := one_le_pow₀ (by norm_num)
    linarith
  have hnonnegative : 0 ≤ 1 - failure := by
    have hle : failure ≤ 1 :=
      (div_le_iff₀ hdenominator).2 (by simpa only [one_mul] using hdenominator1)
    exact sub_nonneg.mpr hle
  have hrecurrence : ∀ k ≤ blocks, survival k ≤ (1 - failure) ^ k := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [pow_zero, hstart]
    | succ k ih =>
        intro hk
        have hless : k < blocks := by omega
        calc
          survival (k + 1) ≤ survival k * (1 - failure) := hstep k hless
          _ ≤ (1 - failure) ^ k * (1 - failure) :=
            mul_le_mul_of_nonneg_right (ih (Nat.le_of_lt hless)) hnonnegative
          _ = (1 - failure) ^ (k + 1) := (pow_succ _ _).symm
  calc
    survival blocks ≤ (1 - failure) ^ blocks := hrecurrence blocks le_rfl
    _ ≤ Real.exp (-failure) ^ blocks := by
      apply pow_le_pow_left₀ hnonnegative
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-failure)
    _ = Real.exp (-(C : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [failure, blocks]
      push_cast
      field_simp

end FrontierRL.Bits

set_option autoImplicit false

namespace FrontierRL.Bits.Controller
open Finset
open FrontierRL.Bits

-- Each fixed tape and incoming history specifies a deterministic controller.
-- The phase-specific time indices are free; all persistent information is Memory.
structure FiniteController (t : ℕ) (Memory : Type) where
  initial : Memory
  present : Position t → Symbol t → Memory → Bool × Memory
  query : Fin t → Option (Position t) → Memory → Bool × Memory

-- Present each symbol in order. Actions do not affect the presentation.
def presentMemory {t : ℕ} {Memory : Type} (c : FiniteController t Memory)
    (word : Word t) : ℕ → Memory
  | 0 => c.initial
  | k + 1 =>
    let prior := presentMemory c word k
    if h : k < 4 * t then (c.present ⟨k, h⟩ (word ⟨k, h⟩) prior).2 else prior

-- In the artificial all-live trajectory the observation is always the index.
def simulatedMemory {t : ℕ} {Memory : Type} (c : FiniteController t Memory)
    (message : Memory) (j : Position t) : ℕ → Memory
  | 0 => message
  | k + 1 =>
    let prior := simulatedMemory c message j k
    if h : k < t then (c.query ⟨k, h⟩ (some j) prior).2 else prior

def simulatedBits {t : ℕ} {Memory : Type} (c : FiniteController t Memory)
    (message : Memory) (j : Position t) (k : Fin t) : Bool :=
  (c.query k (some j) (simulatedMemory c message j k.val)).1

-- The actual query receives the index while live and a separate dead observation
-- after failure. The first component is an absorbing live flag.
def actualQuery {t : ℕ} {Memory : Type} (c : FiniteController t Memory)
    (bits : Symbol t ≃ (Fin t → Bool)) (word : Word t) (j : Position t) :
    ℕ → Bool × Memory
  | 0 => (true, presentMemory c word (4 * t))
  | k + 1 =>
    let prior := actualQuery c bits word j k
    if h : k < t then
      let response := c.query ⟨k, h⟩ (if prior.1 then some j else none) prior.2
      (prior.1 && (response.1 == bits (word j) ⟨k, h⟩), response.2)
    else prior

noncomputable def successIndicator {t : ℕ} {Memory : Type}
    (c : FiniteController t Memory) (bits : Symbol t ≃ (Fin t → Bool))
    (pair : Word t × Position t) : ℝ :=
  if (actualQuery c bits pair.1 pair.2 t).1 then 1 else 0

-- The denominator is the number of independent uniform (word, index) pairs.
noncomputable def uniformSurvival {t : ℕ} {Memory : Type}
    (c : FiniteController t Memory) (bits : Symbol t ≃ (Fin t → Bool)) : ℝ :=
  (∑ pair : Word t × Position t, successIndicator c bits pair) /
    (Fintype.card (Word t × Position t) : ℝ)

-- The tape law is independent of the fresh word and index.
noncomputable def weightedSurvival {t : ℕ} {Memory Tape : Type} [Fintype Tape]
    (controllers : Tape → FiniteController t Memory)
    (bits : Symbol t ≃ (Fin t → Bool)) (weight : Tape → ℝ) : ℝ :=
  ∑ tape : Tape, weight tape * uniformSurvival (controllers tape) bits

-- Any fixed bijection specifies a binary representation of all symbols.
def binaryRepresentation : Prop :=
  ∀ t : ℕ, Nonempty (Symbol t ≃ (Fin t → Bool))

-- Survival agrees with the all-live simulation through any query prefix.
def queryCorrespondence : Prop :=
  ∀ (t : ℕ) (Memory : Type) (c : FiniteController t Memory)
    (bits : Symbol t ≃ (Fin t → Bool)) (word : Word t) (j : Position t) (k : ℕ),
    k ≤ t →
    ((actualQuery c bits word j k).1 = true ↔
      ∀ i : Fin t, i.val < k →
        simulatedBits c (presentMemory c word (4 * t)) j i = bits (word j) i) ∧
    ((actualQuery c bits word j k).1 = true →
      (actualQuery c bits word j k).2 =
        simulatedMemory c (presentMemory c word (4 * t)) j k)

-- For every finite message alphabet within the bit budget, the uniform bound
-- follows from the sequential controller itself.
def deterministicBound : Prop :=
  ∀ (t : ℕ) (Memory : Type) [Fintype Memory]
    (c : FiniteController t Memory) (bits : Symbol t ≃ (Fin t → Bool)),
    5 ≤ t → Fintype.card Memory ≤ 2 ^ (t * t) → uniformSurvival c bits ≤ 3 / 4

def randomizedBound : Prop :=
  ∀ (t : ℕ) (Memory Tape : Type) [Fintype Memory] [Fintype Tape]
    (controllers : Tape → FiniteController t Memory)
    (bits : Symbol t ≃ (Fin t → Bool)) (weight : Tape → ℝ),
    5 ≤ t → Fintype.card Memory ≤ 2 ^ (t * t) →
    (∀ tape, 0 ≤ weight tape) → (∑ tape : Tape, weight tape) = 1 →
    weightedSurvival controllers bits weight ≤ 3 / 4

-- Each surviving history has its own controller and conditional tape law.
-- The incoming mass may be subnormalized. Each fresh block has the same
-- independent no-reveal probability, with arbitrary behavior on its complement.
noncomputable def nextSurvivingMass {t : ℕ} {Memory Tape History : Type}
    [Fintype Tape] [Fintype History]
    (controllers : History → Tape → FiniteController t Memory)
    (bits : Symbol t ≃ (Fin t → Bool)) (tapeWeight : History → Tape → ℝ)
    (historyMass revealSurvival : History → ℝ) (p : ℝ) : ℝ :=
  ∑ h : History, historyMass h *
    (p * weightedSurvival (controllers h) bits (tapeWeight h) + (1 - p) * revealSurvival h)

def historyBound : Prop :=
  ∀ (t : ℕ) (Memory Tape History : Type) [Fintype Memory] [Fintype Tape] [Fintype History]
    (controllers : History → Tape → FiniteController t Memory)
    (bits : Symbol t ≃ (Fin t → Bool)) (tapeWeight : History → Tape → ℝ)
    (historyMass revealSurvival : History → ℝ) (p : ℝ),
    5 ≤ t → Fintype.card Memory ≤ 2 ^ (t * t) →
    (∀ h tape, 0 ≤ tapeWeight h tape) → (∀ h, (∑ tape : Tape, tapeWeight h tape) = 1) →
    (∀ h, 0 ≤ historyMass h) → (∀ h, revealSurvival h ≤ 1) → 0 ≤ p → p ≤ 1 →
    nextSurvivingMass controllers bits tapeWeight historyMass revealSurvival p ≤
      (∑ h : History, historyMass h) * (1 - p / 4)

-- Across blocks, any history distribution and tape posterior may be carried
-- forward. The next-mass identity expresses the conditional total probability
-- rule for each fresh draw; no independence of block survival events is assumed.
def blockSequenceBound : Prop :=
  ∀ (t d C : ℕ) (Memory Tape History : Type) [Fintype Memory] [Fintype Tape] [Fintype History]
    (controllers : ℕ → History → Tape → FiniteController t Memory)
    (bits : Symbol t ≃ (Fin t → Bool)) (tapeWeight : ℕ → History → Tape → ℝ)
    (historyMass revealSurvival : ℕ → History → ℝ),
    let blocks := 4 * C * 2 ^ (5 * d * t)
    let p : ℝ := 1 / (2 : ℝ) ^ (5 * d * t)
    5 ≤ t → Fintype.card Memory ≤ 2 ^ (t * t) →
    (∀ k h tape, 0 ≤ tapeWeight k h tape) →
    (∀ k h, (∑ tape : Tape, tapeWeight k h tape) = 1) →
    (∀ k h, 0 ≤ historyMass k h) → (∀ k h, revealSurvival k h ≤ 1) →
    (∑ h : History, historyMass 0 h) = 1 →
    (∀ k, k < blocks →
      (∑ h : History, historyMass (k + 1) h) =
        nextSurvivingMass (controllers k) bits (tapeWeight k) (historyMass k) (revealSurvival k) p) →
    (∑ h : History, historyMass blocks h) ≤ Real.exp (-(C : ℝ))

end FrontierRL.Bits.Controller
namespace FrontierRL.Bits.Controller
open Finset
open FrontierRL.Bits

theorem checkedBinaryRepresentation : binaryRepresentation := by
  intro t
  exact ⟨Fintype.equivOfCardEq (by simp [Symbol])⟩

theorem checkedQueryCorrespondence : queryCorrespondence := by
  intro t Memory c bits word j k
  induction k with
  | zero =>
    intro _
    simp [actualQuery, simulatedMemory]
  | succ k ih =>
    intro hk
    have hstep : k < t := by omega
    have previous := ih (by omega)
    let message := presentMemory c word (4 * t)
    by_cases halive : (actualQuery c bits word j k).1 = true
    · have hmemory : (actualQuery c bits word j k).2 =
          simulatedMemory c message j k := previous.2 halive
      have hactual : actualQuery c bits word j (k + 1) =
          (simulatedBits c message j ⟨k, hstep⟩ == bits (word j) ⟨k, hstep⟩,
            simulatedMemory c message j (k + 1)) := by
        simp [actualQuery, simulatedMemory, simulatedBits, hstep, halive, hmemory]
      rw [hactual]
      constructor
      · constructor
        · intro hcurrent i hi
          by_cases hearlier : i.val < k
          · exact previous.1.mp halive i hearlier
          · have hequal : i = ⟨k, hstep⟩ := Fin.ext (by
              change i.val = k
              omega)
            subst i
            simpa using hcurrent
        · intro hprefix
          simpa using hprefix ⟨k, hstep⟩ (Nat.lt_succ_self k)
      · intro _
        rfl
    · have hdead : (actualQuery c bits word j k).1 = false := by
        cases hflag : (actualQuery c bits word j k).1 <;> simp_all
      have hcurrent : (actualQuery c bits word j (k + 1)).1 = false := by
        simp [actualQuery, hstep, hdead]
      rw [hcurrent]
      constructor
      · constructor
        · simp
        · intro hprefix
          have hprevious := previous.1.mpr (fun i hi => hprefix i (by omega))
          simp [hdead] at hprevious
      · simp

theorem checkedDeterministicBound : deterministicBound := by
  intro t Memory _ c bits ht hmemory
  classical
  letI : Nonempty Memory := ⟨c.initial⟩
  let inject : Memory → Message t :=
    fun memory => Fin.castLE hmemory (Fintype.equivFin Memory memory)
  have hinjective : Function.Injective inject := by
    intro x y hequal
    apply (Fintype.equivFin Memory).injective
    exact Fin.ext (congrArg (fun code : Message t => code.val) hequal)
  let recover := Function.invFun inject
  have hrecover : ∀ memory, recover (inject memory) = memory :=
    Function.leftInverse_invFun hinjective
  let encode : Word t → Message t :=
    fun word => inject (presentMemory c word (4 * t))
  let decode : Message t → Word t :=
    fun message j => bits.symm (simulatedBits c (recover message) j)
  have hsuccess (pair : Word t × Position t) :
      (actualQuery c bits pair.1 pair.2 t).1 = true ↔
        decode (encode pair.1) pair.2 = pair.1 pair.2 := by
    rw [(checkedQueryCorrespondence t Memory c bits pair.1 pair.2 t le_rfl).1]
    dsimp [decode, encode]
    rw [hrecover]
    constructor
    · intro hprefix
      apply bits.injective
      rw [Equiv.apply_symm_apply]
      funext i
      exact hprefix i i.isLt
    · intro hequal i _
      have hbits := congrArg bits hequal
      rw [Equiv.apply_symm_apply] at hbits
      exact congrFun hbits i
  have hcount : (∑ pair : Word t × Position t, successIndicator c bits pair) =
      ((successfulPairs t encode decode).card : ℝ) := by
    rw [successfulPairs, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro pair _
    unfold successIndicator
    by_cases halive : (actualQuery c bits pair.1 pair.2 t).1 = true
    · rw [if_pos halive, if_pos ((hsuccess pair).mp halive)]
    · rw [if_neg halive, if_neg (fun hequal => halive ((hsuccess pair).mpr hequal))]
  have htotal : Fintype.card (Word t × Position t) = (4 * t) * (2 ^ t) ^ (4 * t) := by
    simp [Word, Symbol, Position, Nat.mul_comm]
  have htotalPositive : 0 < (Fintype.card (Word t × Position t) : ℝ) := by
    rw [htotal]
    have htPositive : 0 < t := by omega
    positivity
  have hbound := checkedBlock t encode decode ht
  have hcast : (4 : ℝ) * (successfulPairs t encode decode).card ≤
      3 * (4 * (t : ℝ)) * (2 ^ t) ^ (4 * t) := by
    exact_mod_cast hbound
  rw [uniformSurvival, hcount]
  apply (div_le_iff₀ htotalPositive).2
  rw [htotal]
  push_cast
  linarith

theorem checkedRandomizedBound : randomizedBound := by
  intro t Memory Tape _ _ controllers bits weight ht hmemory hweight hnormalized
  unfold weightedSurvival
  calc
    (∑ tape : Tape, weight tape * uniformSurvival (controllers tape) bits) ≤
        ∑ tape : Tape, weight tape * (3 / 4) := by
      apply Finset.sum_le_sum
      intro tape _
      exact mul_le_mul_of_nonneg_left
        (checkedDeterministicBound t Memory (controllers tape) bits ht hmemory) (hweight tape)
    _ = 3 / 4 := by rw [← Finset.sum_mul, hnormalized, one_mul]

theorem checkedHistoryBound : historyBound := by
  intro t Memory Tape History _ _ _ controllers bits tapeWeight historyMass revealSurvival p
    ht hmemory hweight hnormalized hmass hreveal hp hp1
  unfold nextSurvivingMass
  calc
    (∑ h : History, historyMass h *
      (p * weightedSurvival (controllers h) bits (tapeWeight h) + (1 - p) * revealSurvival h)) ≤
        ∑ h : History, historyMass h * (1 - p / 4) := by
      apply Finset.sum_le_sum
      intro h _
      apply mul_le_mul_of_nonneg_left _ (hmass h)
      apply checkedMixture p _ _ hp hp1
      · exact checkedRandomizedBound t Memory Tape (controllers h) bits (tapeWeight h)
          ht hmemory (hweight h) (hnormalized h)
      · exact hreveal h
    _ = (∑ h : History, historyMass h) * (1 - p / 4) := by rw [Finset.sum_mul]

theorem checkedBlockSequenceBound : blockSequenceBound := by
  intro t d C Memory Tape History _ _ _ controllers bits tapeWeight historyMass revealSurvival
  dsimp only
  intro ht hmemory hweight hnormalized hmass hreveal hstart hnext
  let survival : ℕ → ℝ := fun k => ∑ h : History, historyMass k h
  let p : ℝ := 1 / (2 : ℝ) ^ (5 * d * t)
  have hp : 0 ≤ p := by
    dsimp [p]
    positivity
  have hp1 : p ≤ 1 := by
    have hdenominator : 0 < (2 : ℝ) ^ (5 * d * t) := by positivity
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * d * t) := one_le_pow₀ (by norm_num)
    exact (div_le_iff₀ hdenominator).2 (by simpa only [one_mul] using hone)
  have hfailure : p / 4 = 1 / (4 * (2 : ℝ) ^ (5 * d * t)) := by
    dsimp [p]
    have hpower : (2 : ℝ) ^ (5 * d * t) ≠ 0 := by positivity
    field_simp
  apply checkedAmplification t d C survival hstart
  intro k hk
  change (∑ h : History, historyMass (k + 1) h) ≤
    (∑ h : History, historyMass k h) * (1 - 1 / (4 * (2 : ℝ) ^ (5 * d * t)))
  rw [hnext k hk, ← hfailure]
  exact checkedHistoryBound t Memory Tape History (controllers k) bits (tapeWeight k)
    (historyMass k) (revealSurvival k) p ht hmemory (hweight k) (hnormalized k)
    (hmass k) (hreveal k) hp hp1

end FrontierRL.Bits.Controller

set_option autoImplicit false

namespace FrontierRL.BitsChannel
open Finset
open scoped BigOperators

-- A tagged observation has a disjoint revealing coordinate for each state.
abbrev Tagged (State Ordinary : Type) := State ⊕ Ordinary

def emission {State Ordinary : Type} [DecidableEq State] [DecidableEq Ordinary]
    (reveal : ℝ) (ordinary : State → Ordinary) (source : State)
    (observation : Tagged State Ordinary) : ℝ :=
  match observation with
  | Sum.inl exposed => if exposed = source then reveal else 0
  | Sum.inr symbol => if symbol = ordinary source then 1 - reveal else 0

def signedImage {State Ordinary : Type} [Fintype State] [DecidableEq State]
    [DecidableEq Ordinary] (reveal : ℝ) (ordinary : State → Ordinary) (v : State → ℝ)
    (observation : Tagged State Ordinary) : ℝ :=
  ∑ source, emission reveal ordinary source observation * v source

def l1 {Coordinate : Type} [Fintype Coordinate] (v : Coordinate → ℝ) : ℝ :=
  ∑ i, |v i|

noncomputable def l2 {Coordinate : Type} [Fintype Coordinate] (v : Coordinate → ℝ) : ℝ :=
  Real.sqrt (∑ i, (v i)^2)

def decode {State Ordinary : Type} (fallback : State) : Tagged State Ordinary → State
  | Sum.inl source => source
  | Sum.inr _ => fallback

def recoverOrdinary {State Ordinary : Type} (ordinary : State → Ordinary) :
    Tagged State Ordinary → Ordinary
  | Sum.inl source => ordinary source
  | Sum.inr symbol => symbol

def decodeMass {State Ordinary : Type} [Fintype State] [Fintype Ordinary]
    [DecidableEq State] [DecidableEq Ordinary] (reveal : ℝ) (ordinary : State → Ordinary)
    (fallback source : State) : ℝ :=
  ∑ observation, if decode fallback observation = source then
    emission reveal ordinary source observation else 0

def stochastic {State Ordinary : Type} [Fintype State] [Fintype Ordinary]
    [DecidableEq State] [DecidableEq Ordinary] (reveal : ℝ) (ordinary : State → Ordinary) : Prop :=
  (∀ source observation, 0 ≤ emission reveal ordinary source observation) ∧
  (∀ source, ∑ observation, emission reveal ordinary source observation = 1)

-- The expansion statements quantify over arbitrary signed inputs, before taking norms.
def stochasticChannel : Prop :=
  ∀ (State Ordinary : Type) [Fintype State] [Fintype Ordinary]
    [DecidableEq State] [DecidableEq Ordinary] (reveal : ℝ) (ordinary : State → Ordinary),
      0 ≤ reveal → reveal ≤ 1 → stochastic reveal ordinary

def l1Expansion : Prop :=
  ∀ (State Ordinary : Type) [Fintype State] [Fintype Ordinary]
    [DecidableEq State] [DecidableEq Ordinary] (reveal : ℝ) (ordinary : State → Ordinary)
    (v : State → ℝ), 0 ≤ reveal →
      reveal * l1 v ≤ l1 (signedImage reveal ordinary v)

def l2Expansion : Prop :=
  ∀ (State Ordinary : Type) [Fintype State] [Fintype Ordinary]
    [DecidableEq State] [DecidableEq Ordinary] (reveal : ℝ) (ordinary : State → Ordinary)
    (v : State → ℝ), 0 ≤ reveal →
      reveal * l2 v ≤ l2 (signedImage reveal ordinary v)

def decoding : Prop :=
  ∀ (State Ordinary : Type) [Fintype State] [Fintype Ordinary]
    [DecidableEq State] [DecidableEq Ordinary] (reveal : ℝ) (ordinary : State → Ordinary)
    (fallback source : State), 0 ≤ reveal → reveal ≤ 1 →
      reveal ≤ decodeMass reveal ordinary fallback source

def recovery : Prop :=
  ∀ (State Ordinary : Type) [DecidableEq State] [DecidableEq Ordinary]
    (reveal : ℝ) (ordinary : State → Ordinary) (source : State),
      (∀ observation, emission reveal ordinary source observation ≠ 0 →
        recoverOrdinary ordinary observation = ordinary source) ∧
      recoverOrdinary ordinary (Sum.inl source) = ordinary source

-- Finite live states store only the selected index, target, and current symbol.
inductive PhysicalState (positions symbols : ℕ)
  | live (index : Fin positions) (target current : Fin symbols)
  | start
  | dead
  deriving DecidableEq, Fintype

inductive Ordinary (positions symbols : ℕ)
  | presented (symbol : Fin symbols)
  | queried (index : Fin positions)
  | success
  | start
  | dead
  deriving DecidableEq, Fintype

inductive Stage (positions bits : ℕ)
  | start
  | present (position : Fin positions)
  | query (bit : Fin bits)
  | terminal
  deriving DecidableEq

def stageOrdinary {positions symbols bits : ℕ} (stage : Stage positions bits) :
    PhysicalState positions symbols → Ordinary positions symbols
  | .start => .start
  | .dead => .dead
  | .live index _ current =>
    match stage with
    | .start => .start
    | .present _ => .presented current
    | .query _ => .queried index
    | .terminal => .success

def stageChannel {positions symbols bits : ℕ} (reveal : ℝ) (stage : Stage positions bits) :=
  emission reveal (stageOrdinary (symbols := symbols) stage)

def stageReward {positions symbols bits : ℕ} (stage : Stage positions bits)
    (observation : Tagged (PhysicalState positions symbols) (Ordinary positions symbols)) : ℝ :=
  match stage with
  | .terminal => if recoverOrdinary (stageOrdinary stage) observation = .success then 1 else 0
  | _ => 0

def stateReward {positions symbols bits : ℕ} (stage : Stage positions bits)
    (source : PhysicalState positions symbols) : ℝ :=
  match stage, source with
  | .terminal, .live _ _ _ => 1
  | _, _ => 0

-- These properties hold on the complete tagged channel for every stage and every state.
def stageSensor : Prop :=
  ∀ (positions symbols bits : ℕ) (reveal : ℝ) (stage : Stage positions bits),
    0 ≤ reveal → reveal ≤ 1 →
      stochastic reveal (stageOrdinary (symbols := symbols) stage) ∧
      (∀ v : PhysicalState positions symbols → ℝ,
        reveal * l1 v ≤ l1 (signedImage reveal (stageOrdinary stage) v) ∧
        reveal * l2 v ≤ l2 (signedImage reveal (stageOrdinary stage) v)) ∧
      (∀ source : PhysicalState positions symbols,
        reveal ≤ decodeMass reveal (stageOrdinary stage) .start source) ∧
      (∀ source observation, stageChannel (symbols := symbols) reveal stage source observation ≠ 0 →
        recoverOrdinary (stageOrdinary stage) observation = stageOrdinary stage source ∧
        stageReward stage observation = stateReward stage source)

-- A complete word of fresh independent draws includes the draw ignored at the target index.
abbrev Word (positions symbols : ℕ) := Fin positions → Fin symbols
abbrev PresentationDraw (positions symbols : ℕ) :=
  Fin positions × Fin symbols × Word positions symbols

def forcedSymbol {positions symbols : ℕ} (index : Fin positions) (target : Fin symbols)
    (position : Fin positions) (fresh : Fin symbols) : Fin symbols :=
  if position = index then target else fresh

def presentedWord {positions symbols : ℕ} (draw : PresentationDraw positions symbols) :
    Word positions symbols := fun position =>
  forcedSymbol draw.1 draw.2.1 position (draw.2.2 position)

def presentationOutcome {positions symbols : ℕ} (draw : PresentationDraw positions symbols) :
    Word positions symbols × Fin positions := (presentedWord draw, draw.1)

noncomputable def presentationFiber {positions symbols : ℕ}
    (outcome : Word positions symbols × Fin positions) :
    Finset (PresentationDraw positions symbols) := by
  classical
  exact univ.filter fun draw => presentationOutcome draw = outcome

-- Every word-index pair has exactly one preimage for each value of the unused fresh draw.
def uniformPresentation : Prop :=
  ∀ (positions symbols : ℕ) (outcome : Word positions symbols × Fin positions),
    (presentationFiber outcome).card = symbols ∧
    (∀ draw, presentationOutcome draw = outcome → draw.2.1 = outcome.1 outcome.2) ∧
    (0 < symbols →
      ((presentationFiber outcome).card : ℝ) /
        (Fintype.card (PresentationDraw positions symbols) : ℝ) =
      1 / (Fintype.card (Word positions symbols × Fin positions) : ℝ))

-- A fresh draw supplies an index, target and symbol. All stages share the same sample type.
abbrev Fresh (positions symbols : ℕ) := Fin positions × Fin symbols × Fin symbols

def freshState {positions symbols : ℕ} (position : Fin positions)
    (draw : Fresh positions symbols) : PhysicalState positions symbols :=
  .live draw.1 draw.2.1 (forcedSymbol draw.1 draw.2.1 position draw.2.2)

-- These stage rules cover the initial row, all presentation and query rows, restarts and death.
inductive Step (positions bits : ℕ)
  | begin (first : Fin positions)
  | presentNext (position : Fin positions)
  | enterQuery
  | queryContinue (bit : Fin bits)
  | queryRestart (bit : Fin bits) (first : Fin positions)
  | queryFinish (bit : Fin bits)
  | terminal

def step {positions symbols bits : ℕ} (zero : Fin symbols) (rule : Step positions bits)
    (source : PhysicalState positions symbols) (action : Bool) (draw : Fresh positions symbols) :
    PhysicalState positions symbols :=
  match source with
  | .dead => .dead
  | .start =>
    match rule with
    | .begin first => freshState first draw
    | _ => .start
  | .live index target current =>
    match rule with
    | .begin first => freshState first draw
    | .presentNext position => .live index target (forcedSymbol index target position draw.2.2)
    | .enterQuery => .live index target zero
    | .queryContinue bit =>
      if action = target.val.testBit bit.val then .live index target current else .dead
    | .queryRestart bit first =>
      if action = target.val.testBit bit.val then freshState first draw else .dead
    | .queryFinish bit =>
      if action = target.val.testBit bit.val then .live index target current else .dead
    | .terminal => .live index target current

noncomputable def transitionKernel {positions symbols bits : ℕ} (zero : Fin symbols)
    (rule : Step positions bits) (source : PhysicalState positions symbols) (action : Bool)
    (destination : PhysicalState positions symbols) : ℝ :=
  (∑ draw : Fresh positions symbols, if step zero rule source action draw = destination then
    (1 : ℝ) else 0) / (Fintype.card (Fresh positions symbols) : ℝ)

def finiteTransitionRows : Prop :=
  ∀ (positions symbols bits : ℕ) (_index : Fin positions) (zero : Fin symbols)
    (rule : Step positions bits) (source : PhysicalState positions symbols) (action : Bool),
      (∀ destination, 0 ≤ transitionKernel zero rule source action destination) ∧
      (∑ destination, transitionKernel zero rule source action destination = 1)

def presentationStages : Prop :=
  ∀ (positions symbols bits : ℕ) (zero : Fin symbols)
    (draw : PresentationDraw positions symbols) (previous position : Fin positions) (action : Bool),
      step zero (Step.begin (bits := bits) position) .start action
        (draw.1, draw.2.1, draw.2.2 position) =
      .live draw.1 draw.2.1 (presentedWord draw position) ∧
      (∀ freshIndex freshTarget,
        step zero (Step.presentNext (bits := bits) position)
          (.live draw.1 draw.2.1 (presentedWord draw previous)) action
          (freshIndex, freshTarget, draw.2.2 position) =
        .live draw.1 draw.2.1 (presentedWord draw position)) ∧
      (∀ fresh : Fresh positions symbols,
        step zero (Step.enterQuery (bits := bits))
          (.live draw.1 draw.2.1 (presentedWord draw previous)) action fresh =
        .live draw.1 draw.2.1 zero) ∧
      stageOrdinary (Stage.present (bits := bits) position)
        (.live draw.1 draw.2.1 (presentedWord draw position)) =
      .presented (presentedWord draw position)

end FrontierRL.BitsChannel
namespace FrontierRL.BitsChannel
open Finset
open scoped BigOperators

private theorem emissionNonnegative {State Ordinary : Type} [DecidableEq State]
    [DecidableEq Ordinary] (reveal : ℝ) (ordinary : State → Ordinary)
    (lower : 0 ≤ reveal) (upper : reveal ≤ 1) (source : State)
    (observation : Tagged State Ordinary) :
    0 ≤ emission reveal ordinary source observation := by
  cases observation <;> simp only [emission] <;> split <;> linarith

private theorem revealingCoordinate {State Ordinary : Type} [Fintype State]
    [DecidableEq State] [DecidableEq Ordinary] (reveal : ℝ) (ordinary : State → Ordinary)
    (v : State → ℝ) (source : State) :
    signedImage reveal ordinary v (Sum.inl source) = reveal * v source := by
  simp [signedImage, emission, ite_mul]

theorem checkedStochastic : stochasticChannel := by
  intro State Ordinary _ _ _ _ reveal ordinary lower upper
  constructor
  · exact emissionNonnegative reveal ordinary lower upper
  · intro source
    rw [Fintype.sum_sum_type]
    simp [emission]

theorem checkedL1 : l1Expansion := by
  intro State Ordinary _ _ _ _ reveal ordinary v lower
  unfold l1
  rw [Fintype.sum_sum_type]
  have revealed : (∑ source, |signedImage reveal ordinary v (Sum.inl source)|) =
      reveal * ∑ source, |v source| := by
    simp_rw [revealingCoordinate reveal ordinary v, abs_mul, abs_of_nonneg lower]
    exact (Finset.mul_sum _ _ _).symm
  rw [revealed]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem checkedL2 : l2Expansion := by
  intro State Ordinary _ _ _ _ reveal ordinary v lower
  unfold l2
  rw [Fintype.sum_sum_type]
  have revealed : (∑ source, signedImage reveal ordinary v (Sum.inl source) ^ 2) =
      reveal ^ 2 * ∑ source, (v source)^2 := by
    simp_rw [revealingCoordinate reveal ordinary v, mul_pow]
    exact (Finset.mul_sum _ _ _).symm
  rw [revealed]
  calc
    reveal * Real.sqrt (∑ source, (v source)^2) =
        Real.sqrt (reveal ^ 2 * ∑ source, (v source)^2) := by
      rw [Real.sqrt_mul (sq_nonneg reveal), Real.sqrt_sq lower]
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem checkedDecoding : decoding := by
  intro State Ordinary _ _ _ _ reveal ordinary fallback source lower upper
  unfold decodeMass
  have retained := Finset.single_le_sum (s := univ)
    (f := fun observation : Tagged State Ordinary =>
      if decode fallback observation = source then emission reveal ordinary source observation else 0)
    (a := Sum.inl source)
    (by
      intro observation _
      dsimp only
      split
      · exact emissionNonnegative reveal ordinary lower upper source observation
      · exact le_rfl)
    (mem_univ (Sum.inl source))
  simpa [decode, emission] using retained

theorem checkedRecovery : recovery := by
  intro State Ordinary _ _ reveal ordinary source
  refine ⟨?_, rfl⟩
  intro observation nonzero
  cases observation with
  | inl exposed =>
    by_cases equal : exposed = source
    · subst exposed
      rfl
    · simp [emission, equal] at nonzero
  | inr symbol =>
    by_cases equal : symbol = ordinary source
    · exact equal
    · simp [emission, equal] at nonzero

theorem checkedStageSensor : stageSensor := by
  intro positions symbols bits reveal stage lower upper
  refine ⟨checkedStochastic _ _ _ _ lower upper, ?_, ?_, ?_⟩
  · intro v
    exact ⟨checkedL1 _ _ _ _ v lower, checkedL2 _ _ _ _ v lower⟩
  · intro source
    exact checkedDecoding (PhysicalState positions symbols) (Ordinary positions symbols)
      reveal (stageOrdinary stage) .start source lower upper
  · intro source observation nonzero
    have recovered := (checkedRecovery _ _ reveal (stageOrdinary stage) source).1 observation nonzero
    refine ⟨recovered, ?_⟩
    cases stage <;> cases source <;> simp [stageReward, stateReward, recovered, stageOrdinary]

private def fiberDraw {positions symbols : ℕ}
    (outcome : Word positions symbols × Fin positions) (ignored : Fin symbols) :
    PresentationDraw positions symbols :=
  (outcome.2, outcome.1 outcome.2, fun position => if position = outcome.2 then
    ignored else outcome.1 position)

private theorem targetFromOutcome {positions symbols : ℕ}
    (draw : PresentationDraw positions symbols) (outcome : Word positions symbols × Fin positions)
    (same : presentationOutcome draw = outcome) : draw.2.1 = outcome.1 outcome.2 := by
  have indexEqual : draw.1 = outcome.2 := congrArg Prod.snd same
  have wordEqual : presentedWord draw = outcome.1 := congrArg Prod.fst same
  have atIndex := congrFun wordEqual draw.1
  rw [← indexEqual]
  simpa [presentedWord, forcedSymbol] using atIndex

private theorem fiberDrawOutcome {positions symbols : ℕ}
    (outcome : Word positions symbols × Fin positions) (ignored : Fin symbols) :
    presentationOutcome (fiberDraw outcome ignored) = outcome := by
  apply Prod.ext
  · funext position
    change forcedSymbol outcome.2 (outcome.1 outcome.2) position
      (if position = outcome.2 then ignored else outcome.1 position) = outcome.1 position
    by_cases equal : position = outcome.2
    · subst position
      simp [forcedSymbol]
    · simp [forcedSymbol, equal]
  · rfl

private theorem fiberDrawInverse {positions symbols : ℕ}
    (draw : PresentationDraw positions symbols) (outcome : Word positions symbols × Fin positions)
    (same : presentationOutcome draw = outcome) : fiberDraw outcome (draw.2.2 outcome.2) = draw := by
  have indexEqual : draw.1 = outcome.2 := congrArg Prod.snd same
  have wordEqual : presentedWord draw = outcome.1 := congrArg Prod.fst same
  apply Prod.ext
  · exact indexEqual.symm
  · apply Prod.ext
    · exact (targetFromOutcome draw outcome same).symm
    · funext position
      change (if position = outcome.2 then draw.2.2 outcome.2 else outcome.1 position) =
        draw.2.2 position
      by_cases equal : position = outcome.2
      · subst position
        simp
      · have different : position ≠ draw.1 := by simpa [indexEqual] using equal
        have atPosition := congrFun wordEqual position
        simpa [presentedWord, forcedSymbol, different, equal] using atPosition.symm

private theorem fiberCard {positions symbols : ℕ}
    (outcome : Word positions symbols × Fin positions) :
    (presentationFiber outcome).card = symbols := by
  classical
  calc
    (presentationFiber outcome).card = (univ : Finset (Fin symbols)).card := by
      apply Finset.card_bij' (fun draw _ => draw.2.2 outcome.2)
        (fun ignored _ => fiberDraw outcome ignored)
      · intro draw _
        exact mem_univ (draw.2.2 outcome.2)
      · intro ignored _
        simpa [presentationFiber] using fiberDrawOutcome outcome ignored
      · intro draw member
        have same : presentationOutcome draw = outcome := by simpa [presentationFiber] using member
        exact fiberDrawInverse draw outcome same
      · intro ignored _
        simp [fiberDraw]
    _ = symbols := by simp

theorem checkedUniformPresentation : uniformPresentation := by
  intro positions symbols outcome
  refine ⟨fiberCard outcome, ?_, ?_⟩
  · intro draw same
    exact targetFromOutcome draw outcome same
  · intro positive
    rw [fiberCard]
    simp only [PresentationDraw, Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    have positionNonzero : (positions : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt outcome.2.isLt))
    have symbolNonzero : (symbols : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt positive)
    have powerNonzero : (symbols : ℝ) ^ positions ≠ 0 := pow_ne_zero _ symbolNonzero
    field_simp

theorem checkedTransitionRows : finiteTransitionRows := by
  intro positions symbols bits index zero rule source action
  have drawCountPositive : 0 < (Fintype.card (Fresh positions symbols) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(index, zero, zero)⟩ :
      0 < Fintype.card (Fresh positions symbols))
  refine ⟨?_, ?_⟩
  · intro destination
    unfold transitionKernel
    apply div_nonneg _ drawCountPositive.le
    exact Finset.sum_nonneg fun draw _ => by split <;> norm_num
  · unfold transitionKernel
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_comm]
    have inner (draw : Fresh positions symbols) :
        (∑ destination, if step zero rule source action draw = destination then (1 : ℝ) else 0) = 1 := by
      simp
    simp_rw [inner]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact mul_inv_cancel₀ drawCountPositive.ne'

theorem checkedPresentationStages : presentationStages := by
  intro positions symbols bits zero draw previous position action
  simp [step, freshState, presentedWord, stageOrdinary]

end FrontierRL.BitsChannel

set_option autoImplicit false

namespace FrontierRL.ExecutionMemory
open FrontierRL.Bits
open FrontierRL.Bits.Controller
open Finset
open scoped BigOperators
noncomputable section

variable {t : ℕ}

def physicalBit (x : Symbol t) (i : Fin t) : Bool := x.val.testBit i.val

def readout (t : ℕ) : Symbol t ≃ (Fin t → Bool) :=
  Equiv.ofBijective physicalBit (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Symbol]⟩
    intro x y h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < t
    · exact congrFun h ⟨i, hi⟩
    have power : 2 ^ t ≤ (2 : ℕ) ^ i :=
      Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt power)).trans
      (Nat.testBit_lt_two_pow (lt_of_lt_of_le y.isLt power)).symm)

abbrev State (t : ℕ) := BitsChannel.PhysicalState (4 * t) (2 ^ t)
abbrev Letter (t : ℕ) := BitsChannel.Ordinary (4 * t) (2 ^ t)
abbrev Signal (t : ℕ) := BitsChannel.Tagged (State t) (Letter t)
abbrev Input (t : ℕ) := BitsChannel.PresentationDraw (4 * t) (2 ^ t)
abbrev Digits (t d : ℕ) := Fin (5 * t) → Fin (2 ^ d)

def average {A : Type} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

theorem average_mono {A : Type} [Fintype A] {f g : A → ℝ} (le : ∀ a, f a ≤ g a) :
    average f ≤ average g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => le a) (by positivity)

theorem average_const {A : Type} [Fintype A] (pos : 0 < Fintype.card A) (c : ℝ) :
    average (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp only [average, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem average_scale {A : Type} [Fintype A] (c : ℝ) (f : A → ℝ) :
    average (fun x => c * f x) = c * average f := by
  simp only [average, ← mul_sum, mul_div_assoc]

theorem average_outcome (t : ℕ) (f : Word t × Position t → ℝ) :
    average (fun x : Input t => f (BitsChannel.presentationOutcome x)) = average f := by
  classical
  let g : Input t → Word t × Position t := BitsChannel.presentationOutcome
  unfold average
  rw [← Finset.sum_fiberwise univ g (fun x => f (g x)),
      div_eq_mul_inv, div_eq_mul_inv, sum_mul, sum_mul]
  apply sum_congr rfl
  intro y _
  have h : (∑ x ∈ univ.filter (fun x => g x = y), f (g x)) =
      ((BitsChannel.presentationFiber y).card : ℝ) * f y := by
    unfold BitsChannel.presentationFiber
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2
  rw [h]
  have fibers := (BitsChannel.checkedUniformPresentation (4 * t) (2 ^ t) y).2.2
    (by positivity)
  simp only [div_eq_mul_inv, one_mul] at fibers
  rw [mul_comm _ (f y), mul_assoc, fibers]

def physicalReadout : Prop :=
  ∀ t : ℕ, (∀ (x : Symbol t) (i : Fin t), readout t x i = x.val.testBit i.val) ∧
    (∀ f : Word t × Position t → ℝ,
      average (fun x : Input t => f (BitsChannel.presentationOutcome x)) = average f)

theorem checkedPhysicalReadout : physicalReadout := by
  exact fun t => ⟨fun _ _ => rfl, average_outcome t⟩

end
end FrontierRL.ExecutionMemory
set_option autoImplicit false

namespace FrontierRL.ExecutionMemory
open FrontierRL.Bits
open FrontierRL.Bits.Controller
open Finset
noncomputable section

variable {t d : ℕ} {M : Type}

-- A block-specific pair of deterministic tables. The block and local slot
-- together give the controller its public clock. Only M carries history.
structure Program (t : ℕ) (M : Type) where
  showAt : Position t → Signal t → M → Bool × M
  askAt : Fin t → Signal t → M → Bool × M

def quietDigit (d : ℕ) : Fin (2 ^ d) := ⟨0, by positivity⟩
def quiet (t d : ℕ) : Digits t d := fun _ => quietDigit d

def visible (slot : BitsChannel.Stage (4 * t) t) (s : State t)
    (digit : Fin (2 ^ d)) : Signal t :=
  if digit = quietDigit d then .inr (BitsChannel.stageOrdinary slot s) else .inl s

def showSlot (i : Position t) : Fin (5 * t) := ⟨i.val, by omega⟩
def askSlot (k : Fin t) : Fin (5 * t) := ⟨4 * t + k.val, by omega⟩

def showState (x : Input t) (i : Position t) : State t :=
  .live x.1 x.2.1 (BitsChannel.presentedWord x i)

def startAsk (x : Input t) : State t :=
  .live x.1 x.2.1 (quietDigit t)

def display (p : Program t M) (m : M) (x : Input t) (z : Digits t d) : ℕ → M
  | 0 => m
  | i+1 =>
    let past := display p m x z i
    if hi : i < 4 * t then
      let pos : Position t := ⟨i, hi⟩
      let o := visible (.present pos) (showState x pos) (z (showSlot pos))
      (p.showAt pos o past).2
    else past

def advance (x : Input t) (k : Fin t) (s : State t) (a : Bool) : State t :=
  BitsChannel.step (quietDigit t) (.queryContinue k) s a (x.1, x.2.1, quietDigit t)

def answer (p : Program t M) (m : M) (x : Input t) (z : Digits t d) : ℕ → State t × M
  | 0 => (startAsk x, display p m x z (4 * t))
  | i+1 =>
    let past := answer p m x z i
    if hi : i < t then
      let k : Fin t := ⟨i, hi⟩
      let o := visible (.query k) past.1 (z (askSlot k))
      let r := p.askAt k o past.2
      (advance x k past.1 r.1, r.2)
    else past

def alive (s : State t) : Bool :=
  match s with
  | .live _ _ _ => true
  | _ => false

def survive (p : Program t M) (m : M) (x : Input t) (z : Digits t d) : ℝ :=
  if alive (answer p m x z t).1 then 1 else 0

def plain (p : Program t M) (m : M) : FiniteController t M where
  initial := m
  present i a b := p.showAt i (.inr (.presented a)) b
  query k j b :=
    match j with
    | some i => p.askAt k (.inr (.queried i)) b
    | none => p.askAt k (.inr .dead) b

theorem display_quiet (p : Program t M) (m : M) (x : Input t) (d i : ℕ) :
    display p m x (quiet t d) i =
      presentMemory (plain p m) (BitsChannel.presentedWord x) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases h : i < 4 * t <;>
      simp [display, presentMemory, h, ih, visible, quiet, showState, BitsChannel.stageOrdinary,
        plain]

def embed (x : Input t) (b : Bool) : State t := if b then startAsk x else .dead

theorem target_letter (x : Input t) : x.2.1 = BitsChannel.presentedWord x x.1 := by
  simp [BitsChannel.presentedWord, BitsChannel.forcedSymbol]

theorem ask_step (x : Input t) (k : Fin t) (b a : Bool) :
    advance x k (embed x b) a =
    embed x (b && (a == readout t (BitsChannel.presentedWord x x.1) k)) := by
  rw [← target_letter]
  have hr : readout t x.2.1 k = x.2.1.val.testBit k.val := rfl
  rw [hr]
  cases b <;> simp [embed, startAsk, advance, BitsChannel.step, beq_iff_eq]

theorem quiet_response (p : Program t M) (m : M) (x : Input t) (k : Fin t) (b : Bool)
    (u : M) (d : ℕ) :
    p.askAt k (visible (.query k) (embed x b) (quiet t d (askSlot k))) u =
      (plain p m).query k (if b then some x.1 else none) u := by
  cases b <;> simp [embed, startAsk, visible, quiet, BitsChannel.stageOrdinary, plain]

theorem answer_quiet (p : Program t M) (m : M) (x : Input t) (d i : ℕ) :
    answer p m x (quiet t d) i =
      Prod.map (embed x) id
        (actualQuery (plain p m) (readout t) (BitsChannel.presentedWord x) x.1 i) := by
  induction i with
  | zero =>
    simp [answer, actualQuery, display_quiet, embed]
  | succ i ih =>
    by_cases hi : i < t
    · simp only [answer, actualQuery, hi, ↓reduceDIte, ih, Prod.map_fst, Prod.map_snd, id_eq]
      rw [quiet_response p m, ask_step]
      rfl
    · simp only [answer, actualQuery, hi, ↓reduceDIte, ih]

def quietCase : Prop :=
  ∀ (t d : ℕ) (M : Type) (p : Program t M) (m : M) (x : Input t),
    survive p m x (quiet t d) =
    successIndicator (plain p m) (readout t) (BitsChannel.presentationOutcome x)

theorem checkedQuietCase : quietCase := by
  intro t d M p m x
  have eq (b : Bool) : alive (embed x b) = b := by cases b <;> rfl
  unfold survive successIndicator
  rw [answer_quiet, Prod.map_fst, eq]
  rfl

end
end FrontierRL.ExecutionMemory
set_option autoImplicit false
namespace FrontierRL.ExecutionMemory
open FrontierRL.Bits
open FrontierRL.Bits.Controller
open Finset

noncomputable section
variable {t d : ℕ} {M : Type}

theorem positive_inputs (ht : 0 < t) : 0 < Fintype.card (Input t) := by
  simp only [Input, BitsChannel.PresentationDraw, BitsChannel.Word, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]
  positivity

theorem digits_size (t d : ℕ) :
    Fintype.card (Digits t d) = 2 ^ (5 * d * t) := by
  simp only [Digits, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  congr 1
  ring

def penalty (t d : ℕ) : ℝ := 1 - 1 / (4 * (2 : ℝ) ^ (5 * d * t))

theorem penalty_nonneg (t d : ℕ) : 0 ≤ penalty t d := by
  have h : (1 : ℝ) ≤ 2 ^ (5 * d * t) := one_le_pow₀ (by norm_num)
  unfold penalty
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity)]
  linarith

-- A single bad flag vector already suffices. The other vectors contribute at most one.
theorem quiet_loss (t d : ℕ) :
    average (fun z : Digits t d => 1 - if z = quiet t d then (1:ℝ)/4 else 0) =
    penalty t d := by
  classical
  simp only [average, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    Fintype.sum_ite_eq', digits_size, Nat.cast_pow, Nat.cast_ofNat, penalty]
  field_simp

def blockSuccess (p : Program t M) (m : M) (d : ℕ) : ℝ :=
  average (fun z : Digits t d => average (fun x => survive p m x z))

def blockBound : Prop :=
  ∀ (t d : ℕ) (M : Type) [Fintype M] (p : Program t M) (m : M),
    5 ≤ t → Fintype.card M ≤ 2 ^ (t * t) → blockSuccess p m d ≤ penalty t d

theorem checkedBlockBound : blockBound := by
  intro t d M inst p m ht hm
  rw [← quiet_loss]
  apply average_mono
  intro z
  by_cases hz : z = quiet t d
  · subst z
    simp only [if_true, checkedQuietCase t d M p m]
    rw [average_outcome t (successIndicator (plain p m) (readout t))]
    have h := checkedDeterministicBound t M (plain p m) (readout t) ht hm
    exact h.trans (by norm_num)
  · simp only [if_neg hz, sub_zero]
    refine (average_mono (g := fun _ : Input t => 1) ?_).trans_eq
      (average_const (positive_inputs (by omega : 0 < t)) 1)
    intro x
    unfold survive
    split <;> norm_num

-- The state after an error is absorbing. A successful block passes its
-- final message to a fresh draw, without resetting controller memory.
def value (d : ℕ) : List (Program t M) → M → ℝ
  | [], _ => 1
  | p :: tail, m =>
    average (fun z : Digits t d => average (fun x =>
      survive p m x z * value d tail (answer p m x z t).2))

theorem continuation_upper (ps : List (Program t M)) (p : Program t M)
    (m : M) (d : ℕ) (cap : ℝ) (hc : ∀ a, value d ps a ≤ cap) :
    value d (p :: ps) m ≤ cap * blockSuccess p m d := by
  unfold blockSuccess
  rw [value, ← average_scale]
  apply average_mono
  intro z
  rw [← average_scale]
  apply average_mono
  intro x
  dsimp only
  rw [mul_comm cap]
  apply mul_le_mul_of_nonneg_left (hc _)
  unfold survive
  split <;> norm_num

theorem sequence_upper [Fintype M] (ps : List (Program t M)) (m : M) (d : ℕ)
    (ht : 5 ≤ t) (hm : Fintype.card M ≤ 2 ^ (t * t)) :
    value d ps m ≤ penalty t d ^ ps.length := by
  induction ps generalizing m with
  | nil => simp [value]
  | cons p tail ih =>
    rw [List.length_cons, pow_succ]
    exact (continuation_upper tail p m d _ ih).trans
      (mul_le_mul_of_nonneg_left (checkedBlockBound t d M p m ht hm)
        (pow_nonneg (penalty_nonneg t d) _))

def totalBlocks (t d C : ℕ) : ℕ := 4 * C * 2 ^ (5 * d * t)

theorem exponential_cap (t d C : ℕ) :
    penalty t d ^ totalBlocks t d C ≤ Real.exp (-(C : ℝ)) := by
  apply checkedAmplification t d C (fun k => penalty t d ^ k)
  · exact pow_zero _
  · intro k _
    exact le_of_eq (pow_succ _ _)

def tapeValue {A : Type} [Fintype A] (d : ℕ) (w : A → ℝ)
    (pol : A → List (Program t M)) (initial : A → M) : ℝ :=
  ∑ u, w u * value d (pol u) (initial u)

def randomizedUpper : Prop :=
  ∀ (t d C : ℕ) (M A : Type) [Fintype M] [Fintype A]
    (w : A → ℝ) (pol : A → List (Program t M)) (initial : A → M),
    5 ≤ t → Fintype.card M ≤ 2 ^ (t * t) →
    (∀ u, (pol u).length = totalBlocks t d C) →
    (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
    tapeValue d w pol initial ≤ Real.exp (-(C : ℝ))

theorem checkedRandomizedUpper : randomizedUpper := by
  intro t d C M A instM instA w pol initial ht hm hlen hw hsum
  calc
    _ ≤ ∑ u, w u * Real.exp (-(C : ℝ)) := by
      apply sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_left _ (hw u)
      have h := sequence_upper (pol u) (initial u) d ht hm
      rw [hlen] at h
      exact h.trans (exponential_cap t d C)
    _ = _ := by rw [← sum_mul, hsum, one_mul]

end
end FrontierRL.ExecutionMemory
set_option autoImplicit false
namespace FrontierRL.ExecutionMemory
open FrontierRL.Bits
open FrontierRL.Bits.Controller
noncomputable section
variable {t d : ℕ}

def ordinary (stage : BitsChannel.Stage (4 * t) t) (o : Signal t) : Letter t :=
  BitsChannel.recoverOrdinary (BitsChannel.stageOrdinary stage) o

theorem ordinary_visible (stage : BitsChannel.Stage (4 * t) t)
    (s : State t) (a : Fin (2 ^ d)) :
    ordinary stage (visible stage s a) = BitsChannel.stageOrdinary stage s := by
  unfold visible
  split <;> rfl

-- This controller stores exactly the word, reusing the same space in every block.
def recall (t : ℕ) : Program t (Word t) where
  showAt i o m :=
    match ordinary (.present i) o with
    | .presented a => (false, fun j => if j = i then a else m j)
    | _ => (false, m)
  askAt k o m :=
    match ordinary (.query k) o with
    | .queried j => (physicalBit (m j) k, m)
    | _ => (false, m)

theorem stored (x : Input t) (z : Digits t d) (m : Word t) (n : ℕ) :
    ∀ j : Position t, j.val < n →
    display (recall t) m x z n j = BitsChannel.presentedWord x j := by
  induction n with
  | zero =>
    intro j hj
    omega
  | succ i ih =>
    intro j hj
    by_cases hi : i < 4 * t
    · simp only [display, hi, ↓reduceDIte, recall, ordinary_visible, showState,
        BitsChannel.stageOrdinary]
      by_cases eq : j = (⟨i, hi⟩ : Position t)
      · subst j
        simp
      · simp only [if_neg eq]
        exact ih j (by have : j.val ≠ i := fun e => eq (Fin.ext e); omega)
    · simp only [display, hi, ↓reduceDIte]
      exact ih j (by omega)

theorem recalled (x : Input t) (z : Digits t d) (m : Word t) (n : ℕ) :
    answer (recall t) m x z n = (startAsk x, BitsChannel.presentedWord x) := by
  induction n with
  | zero =>
    rw [answer]
    exact congrArg (Prod.mk (startAsk x)) (funext fun j => stored x z m (4*t) j j.isLt)
  | succ i ih =>
    by_cases hi : i < t
    · simp only [answer, hi, ↓reduceDIte, ih]
      simp only [recall, ordinary_visible, startAsk, BitsChannel.stageOrdinary]
      simp only [advance, BitsChannel.step, ← target_letter, physicalBit, ↓reduceIte]
    · simp only [answer, hi, ↓reduceDIte, ih]

def perfectBenchmark : Prop :=
  ∀ (t d : ℕ) (m : Word t) (n : ℕ), 0 < t →
    value d (List.replicate n (recall t)) m = 1

theorem checkedPerfectBenchmark : perfectBenchmark := by
  intro t d m n ht
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, value]
    have sure (x : Input t) (z : Digits t d) : survive (recall t) m x z = 1 := by
      rw [survive, recalled]
      rfl
    simp only [sure, one_mul, ih, average_const (positive_inputs ht)]
    apply average_const
    rw [digits_size]
    positivity

end
end FrontierRL.ExecutionMemory
set_option autoImplicit false
namespace FrontierRL.ExecutionMemory
open FrontierRL.Bits
open Finset

noncomputable section
variable {t d : ℕ}

def reveal (d : ℕ) : ℝ := 1 - 1 / (2 : ℝ) ^ d

theorem reveal_range (d : ℕ) : 0 ≤ reveal d ∧ reveal d < 1 := by
  have hp : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simpa using hp)),
    sub_lt_self _ (by positivity)⟩

theorem one_digit (f : Fin (2 ^ d) → ℝ) (a b : ℝ)
    (cases_f : ∀ x, f x = if x = quietDigit d then a else b) :
    average f = b + (a - b) / (2 : ℝ) ^ d := by
  have h (x) : f x = b + if x = quietDigit d then a - b else 0 := by
    rw [cases_f]
    split <;> ring
  unfold average
  simp only [h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.sum_ite_eq',
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

def singleSignal : Prop :=
  ∀ (t d : ℕ) (stage : BitsChannel.Stage (4 * t) t) (s : State t)
    (o : Signal t), average (fun x : Fin (2 ^ d) =>
      if visible stage s x = o then (1 : ℝ) else 0) =
    BitsChannel.stageChannel (reveal d) stage s o

theorem checkedSingleSignal : singleSignal := by
  intro t d stage s o
  let a : ℝ := if Sum.inr (BitsChannel.stageOrdinary stage s) = o then 1 else 0
  let b : ℝ := if Sum.inl s = o then 1 else 0
  rw [one_digit _ a b (by intro x; unfold visible; split <;> rfl)]
  cases o with
  | inl r =>
    by_cases h : r = s <;>
      simp [a, b, BitsChannel.stageChannel, BitsChannel.emission, h, Ne.symm, reveal,
        eq_comm]
    ring
  | inr y =>
    by_cases h : y = BitsChannel.stageOrdinary stage s <;>
      simp [a, b, BitsChannel.stageChannel, BitsChannel.emission, h, Ne.symm, reveal,
        eq_comm]

def flagIndex (t : ℕ) : Position t ⊕ Fin t → Fin (5 * t)
  | .inl i => showSlot i
  | .inr k => askSlot k

def freshSlots : Prop := ∀ t, Function.Bijective (flagIndex t)

theorem checkedFreshSlots : freshSlots := by
  intro t
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Position]; omega⟩
  rintro (i | i) (j | j) eq <;>
    simp [flagIndex, showSlot, askSlot, Fin.ext_iff] at eq ⊢ <;> omega

def sample (x : Input t) (i : Position t) : BitsChannel.Fresh (4 * t) (2 ^ t) :=
  (x.1, x.2.1, x.2.2 i)

-- A correct final answer plus an independent reset is the original single
-- transition from this query to the next display. There is no extra observation.
def stageAgreement : Prop :=
  ∀ (t : ℕ) (x : Input t) (i j : Position t) (a : Bool) (k : Fin t)
    (s : State t) (f : BitsChannel.Fresh (4 * t) (2 ^ t)),
    BitsChannel.step (quietDigit t) (BitsChannel.Step.begin (bits := t) i)
      .start a (sample x i) = showState x i ∧
    BitsChannel.step (quietDigit t) (BitsChannel.Step.presentNext (bits := t) j)
      (showState x i) a (sample x j) = showState x j ∧
    BitsChannel.step (quietDigit t) (BitsChannel.Step.enterQuery (bits := t))
      (showState x i) a f = startAsk x ∧
    BitsChannel.step (quietDigit t) (.queryFinish k) s a f = advance x k s a ∧
    (s ≠ .start → BitsChannel.step (quietDigit t) (.queryRestart k i)
      s a (sample x i) = if alive (advance x k s a) then showState x i else .dead)

theorem checkedStageAgreement : stageAgreement := by
  intro t x i j a k s f
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · cases s <;> rfl
  · intro hs
    cases s with
    | start => contradiction
    | dead => rfl
    | live pos target current =>
      by_cases h : a = target.val.testBit k.val <;>
        simp [BitsChannel.step, advance, h, alive, BitsChannel.freshState, sample, showState,
          BitsChannel.presentedWord]

def terminalValue : Prop :=
  ∀ (t d : ℕ) (s : State t) (x : Fin (2 ^ d)),
    BitsChannel.stageReward (BitsChannel.Stage.terminal (bits := t))
      (visible .terminal s x) = if alive s then 1 else 0

theorem checkedTerminalValue : terminalValue := by
  intro t d s x
  cases s <;> unfold visible <;> split <;> rfl

end
end FrontierRL.ExecutionMemory
set_option autoImplicit false
namespace FrontierRL.ExecutionMemory
open FrontierRL.Bits

noncomputable section

def codeState (t : ℕ) :
    State t ≃ (Position t × Symbol t × Symbol t) ⊕ Bool where
  toFun
    | .live j a b => .inl (j,a,b)
    | .start => .inr false
    | .dead => .inr true
  invFun
    | .inl (j,a,b) => .live j a b
    | .inr false => .start
    | .inr true => .dead
  left_inv := by intro s; cases s <;> rfl
  right_inv := by rintro (⟨_,_,_⟩ | _ | _) <;> rfl

def codeLetter (t : ℕ) :
    Letter t ≃ Symbol t ⊕ Position t ⊕ Option Bool where
  toFun
    | .presented a => .inl a
    | .queried j => .inr (.inl j)
    | .success => .inr (.inr none)
    | .start => .inr (.inr (some false))
    | .dead => .inr (.inr (some true))
  invFun
    | .inl a => .presented a
    | .inr (.inl j) => .queried j
    | .inr (.inr none) => .success
    | .inr (.inr (some false)) => .start
    | .inr (.inr (some true)) => .dead
  left_inv := by intro s; cases s <;> rfl
  right_inv := by rintro (a | j | _ | (_ | _)) <;> rfl

def duration (t d C R : ℕ) := 1 + 5 * t * totalBlocks t d C + R

def fits (t d C R K : ℕ) : Prop :=
  duration t d C R ≤ K ∧ Fintype.card (State t) ≤ K ∧
    Fintype.card (Signal t) ≤ K ∧ Fintype.card Bool ≤ K

def dimensions : Prop :=
  ∀ t : ℕ,
  Fintype.card (State t) = 4 * t * 2 ^ t * 2 ^ t + 2 ∧
  Fintype.card (Signal t) = 4 * t * 2 ^ t * 2 ^ t + 2 ^ t + 4 * t + 5 ∧
  Fintype.card (Word t) = 2 ^ (4 * t * t)

theorem checkedDimensions : dimensions := by
  intro t
  simp only [Signal, BitsChannel.Tagged, Fintype.card_sum, Fintype.card_congr (codeState t),
    Fintype.card_congr (codeLetter t), Position, Word, Symbol, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_option, Fintype.card_fun]
  constructor
  · ring
  constructor
  · ring
  · rw [← pow_mul]
    congr 1
    ring

theorem state_count_bound (t : ℕ) (ht : 5 ≤ t) :
    4 * t * 2 ^ t * 2 ^ t + 2 ^ t + 4 * t + 5 ≤ 2 ^ (4 * t) := by
  rw [Nat.mul_comm 4 t] -- rewrite every occurrence that has this factor
  rw [pow_mul]
  have m : 32 ≤ (2 : ℕ) ^ t := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht
  have b : t ≤ 2 ^ t := le_of_lt (Nat.lt_pow_self (a := 2) (n := t) (by decide))
  have u : 2 ^ t ≤ (2 ^ t : ℕ) ^ 2 := by nlinarith
  have v : (2 ^ t : ℕ) ^ 2 ≤ (2 ^ t : ℕ) ^ 3 := by
    exact Nat.pow_le_pow_right (by positivity) (by decide)
  calc
    _ ≤ 2 ^ t * 4 * 2 ^ t * 2 ^ t + 2 ^ t + 2 ^ t * 4 + 5 := by gcongr
    _ ≤ 10 * (2 ^ t : ℕ) ^ 3 := by nlinarith
    _ ≤ (2 ^ t : ℕ) ^ 4 := by
      rw [pow_succ, mul_comm 10]
      exact Nat.mul_le_mul_left _ (by omega)

theorem duration_bound (t d C R : ℕ) (ht : 5 ≤ t) (hc : C ≤ t) (hr : R ≤ t) :
    duration t d C R ≤ 2 ^ (5 * d * t) * 2 ^ (4 * t) := by
  let size := (2 : ℕ)^t
  let N := (2 : ℕ)^(5*d*t)
  have hn : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
  have large : 32 ≤ size := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht
  have small : t ≤ size := le_of_lt (Nat.lt_pow_self (a := 2) (n := t) (by decide))
  have hm : size ≤ size ^ 2 := by nlinarith
  have h : 1 + 20 * t * C + R ≤ size ^ 4 := by
    have htc : t*C ≤ size^2 := by rw [pow_two]; gcongr; omega
    calc
      _ ≤ 22 * size ^ 2 := by nlinarith
      _ ≤ size ^ 2 * size ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = size ^ 4 := by ring
  rw [show 2 ^ (4*t) = size ^ 4 by unfold size; rw [mul_comm 4, pow_mul]]
  change 1 + 5*t*(4*C*N) + R ≤ N * size^4
  calc
    _ ≤ N * (1 + 20*t*C + R) := by
      have hh := Nat.mul_le_mul_right R hn
      nlinarith
    _ ≤ N * size^4 := Nat.mul_le_mul_left N h

def factor (d : ℕ) := 5*d + 4
def digitBudget (d K : ℕ) := (Nat.log 2 K) / (factor d)
def threshold (d C R : ℕ) := 2 ^ ((5 + C + R) * factor d)

def everyCap : Prop :=
  ∀ d C R K : ℕ, threshold d C R ≤ K →
    let t := digitBudget d K
    5 ≤ t ∧ fits t d C R K ∧ Nat.log 2 K + 1 ≤ 2 * factor d * t

theorem checkedEveryCap : everyCap := by
  intro d C R K HK
  let t := digitBudget d K
  have hpos : 0 < factor d := by unfold factor; omega
  have ht : 5 + C + R ≤ t := (Nat.le_div_iff_mul_le hpos).mpr
    (Nat.le_log_of_pow_le (by decide : 1 < 2) HK)
  have h5 : 5 ≤ t := by omega
  have hk : 2^(5*d*t)*2^(4*t) ≤ K := by
    rw [← pow_add, show 5*d*t + 4*t = t*factor d by unfold factor; ring]
    have hK : 0 < K := lt_of_lt_of_le (by unfold threshold; positivity) HK
    exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
      (Nat.pow_log_le_self 2 hK.ne')
  have cnt := state_count_bound t h5
  have total : 4*t*2^t*2^t + 2^t + 4*t + 5 ≤ K :=
    cnt.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans hk)
  have hp : 1 ≤ (2:ℕ)^t := Nat.one_le_pow _ _ (by decide)
  have hg : 1 ≤ 4*t*2^t*2^t := Nat.succ_le_of_lt (by positivity)
  obtain ⟨s, o, _⟩ := checkedDimensions t
  refine ⟨h5, ⟨(duration_bound t d C R h5 (by omega) (by omega)).trans hk, ?_, ?_, ?_⟩, ?_⟩
  · change Fintype.card (State t) ≤ K
    rw [s]
    clear s o
    omega
  · exact o.le.trans total
  · rw [Fintype.card_bool]
    clear s o
    omega
  · have hlog : Nat.log 2 K < factor d * (t+1) := Nat.lt_mul_div_succ _ hpos
    have h := Nat.mul_le_mul_left (factor d) (show t+1 ≤ 2*t by omega)
    rw [show factor d * (2*t) = 2 * factor d * t by ring] at h
    exact (Nat.succ_le_of_lt hlog).trans h

end
end FrontierRL.ExecutionMemory
set_option autoImplicit false
namespace FrontierRL.ExecutionMemory
open FrontierRL.Bits
open Finset

noncomputable section

-- The cap is external. All policy tables and tape probabilities come after the
-- choice of the model. Each draw has at most 2^B possible retained messages.
def hardInstance (t d C R K : ℕ) (rho eps : ℝ) : Prop :=
  fits t d C R K ∧ rho ≤ reveal d ∧ reveal d < 1 ∧
  (∀ m : Word t, value d (List.replicate (totalBlocks t d C) (recall t)) m = 1) ∧
  ∀ (B : ℕ) (M A : Type) [Fintype M] [Fintype A] (w : A → ℝ)
    (pol : A → List (Program t M)) (initial : A → M),
    Fintype.card M ≤ 2 ^ B → (∀ u, (pol u).length = totalBlocks t d C) →
    (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
    (R : ℝ) * (1 - tapeValue d w pol initial) ≤ eps →
    t * t < B ∧ (Nat.log 2 K + 1)^2 < 4 * (factor d)^2 * B

theorem instance_lower (d C R K : ℕ) (rho eps : ℝ)
    (hrho : rho ≤ reveal d) (herr : eps < (R : ℝ) * (1 - Real.exp (-(C : ℝ))))
    (hk : threshold d C R ≤ K) :
    hardInstance (digitBudget d K) d C R K rho eps := by
  let t := digitBudget d K
  obtain ⟨ht,hfit,hlog⟩ := checkedEveryCap d C R K hk
  refine ⟨hfit, hrho, (reveal_range d).2, fun m =>
    checkedPerfectBenchmark _ _ _ _ (by omega), ?_⟩
  intro B M A instM instA w pol initial hm hl hw h1 good
  have need : t*t < B := by
    by_contra! bad
    have small := hm.trans (Nat.pow_le_pow_right (by decide) bad)
    have fail := checkedRandomizedUpper t d C M A w pol initial ht small hl hw h1
    exact not_le.mpr herr ((mul_le_mul_of_nonneg_left (sub_le_sub_left fail 1)
      (Nat.cast_nonneg R)).trans good)
  refine ⟨need, ?_⟩
  calc
    _ ≤ (2 * factor d * t) ^ 2 := Nat.pow_le_pow_left hlog 2
    _ = 4 * (factor d)^2 * (t*t) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left need (by unfold factor; positivity)

theorem adequate_reveal (rho : ℝ) (hr : rho < 1) :
    ∃ d : ℕ, 1 ≤ d ∧ rho ≤ reveal d := by
  obtain ⟨d,h⟩ := exists_nat_gt (1 / (1 - rho))
  refine ⟨d+1, by omega, ?_⟩
  have hnat : d < (2 : ℕ) ^ (d+1) :=
    lt_trans (Nat.lt_succ_self d) (Nat.lt_pow_self (by decide : (2:ℕ) > 1))
  have e : (d:ℝ) < (2:ℝ) ^ (d+1) := by exact_mod_cast hnat
  have prod := (div_lt_iff₀ (by linarith : 0 < 1 - rho)).mp (lt_trans h e)
  apply le_sub_comm.mpr
  rw [div_le_iff₀ (by positivity)]
  exact le_of_lt (by rwa [mul_comm])

theorem adequate_gap (eps : ℝ) :
    ∃ C R : ℕ, 1 ≤ C ∧ 1 ≤ R ∧ (eps < 1 → R = 1) ∧
      eps < (R : ℝ) * (1 - Real.exp (-(C : ℝ))) := by
  by_cases small : eps < 1
  · obtain ⟨C,h⟩ := exists_nat_gt (1 / (1 - eps))
    refine ⟨C+1,1,by omega,le_rfl,fun _ => rfl,?_⟩
    have hC := Real.add_one_le_exp ((C:ℝ)+1)
    have pos : 0 < 1 - eps := by linarith
    have e : 1 / (1 - eps) < Real.exp ((C:ℝ)+1) := by linarith
    have prod := (div_lt_iff₀ pos).mp e
    rw [Nat.cast_one, one_mul, Real.exp_neg, Nat.cast_add, Nat.cast_one]
    apply lt_sub_comm.mpr
    rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    exact (by rwa [mul_comm])
  · obtain ⟨R,h⟩ := exists_nat_gt (2 * eps)
    refine ⟨1,R+1,le_rfl,by omega,fun e => (small e).elim,?_⟩
    have hC := Real.add_one_le_exp 1
    have half : (Real.exp 1)⁻¹ ≤ (1:ℝ)/2 := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith
    rw [Real.exp_neg, Nat.cast_one, Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) R]

def allFixedErrors : Prop :=
  ∀ rho eps : ℝ, 0 < rho → rho < 1 → 0 < eps →
    ∃ d C R : ℕ, 1 ≤ d ∧ 1 ≤ C ∧ 1 ≤ R ∧ (eps < 1 → R = 1) ∧
    ∀ K : ℕ, threshold d C R ≤ K →
      hardInstance (digitBudget d K) d C R K rho eps

theorem checkedAllFixedErrors : allFixedErrors := by
  intro rho eps _ hr _
  obtain ⟨d,hd,h⟩ := adequate_reveal rho hr
  obtain ⟨C,R,hC,hR,hone,he⟩ := adequate_gap eps
  exact ⟨d,C,R,hd,hC,hR,hone,fun K hk => instance_lower d C R K rho eps h he hk⟩

end
end FrontierRL.ExecutionMemory

-- Public target comparisons and axiom reports.
example : FrontierRL.Bits.heavyWordBound := FrontierRL.Bits.checkedHeavy
#print axioms FrontierRL.Bits.checkedHeavy
example : FrontierRL.Bits.oneBlock := FrontierRL.Bits.checkedBlock
#print axioms FrontierRL.Bits.checkedBlock
example : FrontierRL.Bits.revealingMixture := FrontierRL.Bits.checkedMixture
#print axioms FrontierRL.Bits.checkedMixture
example : FrontierRL.Bits.survivalAmplification := FrontierRL.Bits.checkedAmplification
#print axioms FrontierRL.Bits.checkedAmplification
example : FrontierRL.Bits.Controller.binaryRepresentation := FrontierRL.Bits.Controller.checkedBinaryRepresentation
#print axioms FrontierRL.Bits.Controller.checkedBinaryRepresentation
example : FrontierRL.Bits.Controller.queryCorrespondence := FrontierRL.Bits.Controller.checkedQueryCorrespondence
#print axioms FrontierRL.Bits.Controller.checkedQueryCorrespondence
example : FrontierRL.Bits.Controller.deterministicBound := FrontierRL.Bits.Controller.checkedDeterministicBound
#print axioms FrontierRL.Bits.Controller.checkedDeterministicBound
example : FrontierRL.Bits.Controller.randomizedBound := FrontierRL.Bits.Controller.checkedRandomizedBound
#print axioms FrontierRL.Bits.Controller.checkedRandomizedBound
example : FrontierRL.Bits.Controller.historyBound := FrontierRL.Bits.Controller.checkedHistoryBound
#print axioms FrontierRL.Bits.Controller.checkedHistoryBound
example : FrontierRL.Bits.Controller.blockSequenceBound := FrontierRL.Bits.Controller.checkedBlockSequenceBound
#print axioms FrontierRL.Bits.Controller.checkedBlockSequenceBound
example : FrontierRL.BitsChannel.stochasticChannel := FrontierRL.BitsChannel.checkedStochastic
#print axioms FrontierRL.BitsChannel.checkedStochastic
example : FrontierRL.BitsChannel.l1Expansion := FrontierRL.BitsChannel.checkedL1
#print axioms FrontierRL.BitsChannel.checkedL1
example : FrontierRL.BitsChannel.l2Expansion := FrontierRL.BitsChannel.checkedL2
#print axioms FrontierRL.BitsChannel.checkedL2
example : FrontierRL.BitsChannel.decoding := FrontierRL.BitsChannel.checkedDecoding
#print axioms FrontierRL.BitsChannel.checkedDecoding
example : FrontierRL.BitsChannel.recovery := FrontierRL.BitsChannel.checkedRecovery
#print axioms FrontierRL.BitsChannel.checkedRecovery
example : FrontierRL.BitsChannel.stageSensor := FrontierRL.BitsChannel.checkedStageSensor
#print axioms FrontierRL.BitsChannel.checkedStageSensor
example : FrontierRL.BitsChannel.uniformPresentation := FrontierRL.BitsChannel.checkedUniformPresentation
#print axioms FrontierRL.BitsChannel.checkedUniformPresentation
example : FrontierRL.BitsChannel.finiteTransitionRows := FrontierRL.BitsChannel.checkedTransitionRows
#print axioms FrontierRL.BitsChannel.checkedTransitionRows
example : FrontierRL.BitsChannel.presentationStages := FrontierRL.BitsChannel.checkedPresentationStages
#print axioms FrontierRL.BitsChannel.checkedPresentationStages
example : FrontierRL.ExecutionMemory.physicalReadout := FrontierRL.ExecutionMemory.checkedPhysicalReadout
#print axioms FrontierRL.ExecutionMemory.checkedPhysicalReadout
example : FrontierRL.ExecutionMemory.quietCase := FrontierRL.ExecutionMemory.checkedQuietCase
#print axioms FrontierRL.ExecutionMemory.checkedQuietCase
example : FrontierRL.ExecutionMemory.blockBound := FrontierRL.ExecutionMemory.checkedBlockBound
#print axioms FrontierRL.ExecutionMemory.checkedBlockBound
example : FrontierRL.ExecutionMemory.randomizedUpper := FrontierRL.ExecutionMemory.checkedRandomizedUpper
#print axioms FrontierRL.ExecutionMemory.checkedRandomizedUpper
example : FrontierRL.ExecutionMemory.perfectBenchmark := FrontierRL.ExecutionMemory.checkedPerfectBenchmark
#print axioms FrontierRL.ExecutionMemory.checkedPerfectBenchmark
example : FrontierRL.ExecutionMemory.singleSignal := FrontierRL.ExecutionMemory.checkedSingleSignal
#print axioms FrontierRL.ExecutionMemory.checkedSingleSignal
example : FrontierRL.ExecutionMemory.freshSlots := FrontierRL.ExecutionMemory.checkedFreshSlots
#print axioms FrontierRL.ExecutionMemory.checkedFreshSlots
example : FrontierRL.ExecutionMemory.stageAgreement := FrontierRL.ExecutionMemory.checkedStageAgreement
#print axioms FrontierRL.ExecutionMemory.checkedStageAgreement
example : FrontierRL.ExecutionMemory.terminalValue := FrontierRL.ExecutionMemory.checkedTerminalValue
#print axioms FrontierRL.ExecutionMemory.checkedTerminalValue
example : FrontierRL.ExecutionMemory.dimensions := FrontierRL.ExecutionMemory.checkedDimensions
#print axioms FrontierRL.ExecutionMemory.checkedDimensions
example : FrontierRL.ExecutionMemory.everyCap := FrontierRL.ExecutionMemory.checkedEveryCap
#print axioms FrontierRL.ExecutionMemory.checkedEveryCap
example : FrontierRL.ExecutionMemory.allFixedErrors := FrontierRL.ExecutionMemory.checkedAllFixedErrors
#print axioms FrontierRL.ExecutionMemory.checkedAllFixedErrors

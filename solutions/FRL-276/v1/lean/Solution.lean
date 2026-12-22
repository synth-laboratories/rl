import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

namespace FrontierRL.Successor.Center

open scoped BigOperators

noncomputable section

variable {S I : Type*} [Fintype S] [DecidableEq S]

def rowLaw (row : S → ℝ) : Prop :=
  (∀ y, 0 ≤ row y) ∧ (∑ y, row y) = 1

def bernoulliMass (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

def bit (b : Bool) : ℝ := if b then 1 else 0

def companionMass (row : S → ℝ) (j y : S) : ℝ :=
  if row j = 1 then
    if y = j then 1 else 0
  else
    if y = j then 0 else row y / (1 - row j)

def realizedDestination (j : S) (b : Bool) (y : S) : S :=
  if b then j else y

def jointMass (row : S → ℝ) (j : S) (b : Bool) (y : S) : ℝ :=
  bernoulliMass (row j) b * companionMass row j y

omit [DecidableEq S] in
theorem checkedRowAtMostOne (row : S → ℝ) (hrow : rowLaw row) (j : S) :
    row j ≤ 1 := by
  calc
    row j ≤ ∑ y, row y :=
      Finset.single_le_sum (fun y _ => hrow.1 y) (Finset.mem_univ j)
    _ = 1 := hrow.2

theorem checkedDegenerateRow (row : S → ℝ) (hrow : rowLaw row)
    (j y : S) (hp : row j = 1) (hy : y ≠ j) : row y = 0 := by
  have hs := Finset.sum_erase_add Finset.univ row (Finset.mem_univ j)
  rw [hrow.2, hp] at hs
  have hle : row y ≤ ∑ z ∈ Finset.univ.erase j, row z :=
    Finset.single_le_sum (fun z _ => hrow.1 z)
      (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
  linarith [hrow.1 y]

def companionLaw (row : S → ℝ) (j : S) : Prop :=
  rowLaw (companionMass row j)

theorem checkedCompanionLaw (row : S → ℝ) (hrow : rowLaw row) (j : S) :
    companionLaw row j := by
  have hp := checkedRowAtMostOne row hrow j
  constructor
  · intro y
    by_cases hone : row j = 1
    · simp [companionMass, hone]
      split <;> norm_num
    · by_cases hy : y = j
      · simp [companionMass, hone, hy]
      · simp [companionMass, hone, hy]
        exact div_nonneg (hrow.1 y) (by linarith)
  · by_cases hone : row j = 1
    · simp [companionMass, hone, Finset.sum_ite_eq']
    · have hden : 1 - row j ≠ 0 := by
        intro hz
        apply hone
        linarith
      have herase := Finset.sum_erase_add Finset.univ (companionMass row j)
        (Finset.mem_univ j)
      have hzero : companionMass row j j = 0 := by simp [companionMass, hone]
      rw [hzero, add_zero] at herase
      rw [← herase]
      calc
        (∑ y ∈ Finset.univ.erase j, companionMass row j y) =
            ∑ y ∈ Finset.univ.erase j, row y / (1 - row j) := by
              apply Finset.sum_congr rfl
              intro y hy
              simp [companionMass, hone, (Finset.mem_erase.mp hy).1]
        _ = (∑ y ∈ Finset.univ.erase j, row y) / (1 - row j) := by
              simp only [div_eq_mul_inv, Finset.sum_mul]
        _ = 1 := by
              have hsum := Finset.sum_erase_add Finset.univ row (Finset.mem_univ j)
              rw [hrow.2] at hsum
              apply (div_eq_iff hden).2
              linarith

def companionDecomposition (row : S → ℝ) (j : S) : Prop :=
  ∀ y, (1 - row j) * companionMass row j y = if y = j then 0 else row y

theorem checkedCompanionDecomposition (row : S → ℝ) (hrow : rowLaw row) (j : S) :
    companionDecomposition row j := by
  intro y
  by_cases hone : row j = 1
  · by_cases hy : y = j
    · simp [hone, hy]
    · simp [hone, hy, checkedDegenerateRow row hrow j y hone hy]
  · by_cases hy : y = j
    · simp [companionMass, hone, hy]
    · simp only [companionMass, hone, hy, if_false]
      have hden : 1 - row j ≠ 0 := by
        intro hz
        apply hone
        linarith
      field_simp

def realizedMarginal (row : S → ℝ) (j : S) : Prop :=
  ∀ z, (∑ b : Bool, ∑ y : S,
    if realizedDestination j b y = z then jointMass row j b y else 0) = row z

theorem checkedRealizedMarginal (row : S → ℝ) (hrow : rowLaw row) (j : S) :
    realizedMarginal row j := by
  intro z
  rw [Fintype.sum_bool]
  by_cases hz : j = z
  · subst z
    simp [realizedDestination, jointMass, bernoulliMass, ← Finset.mul_sum,
      (checkedCompanionLaw row hrow j).2]
    simpa using (checkedCompanionDecomposition row hrow j) j
  · simp [realizedDestination, jointMass, bernoulliMass, hz]
    simpa [Ne.symm hz] using (checkedCompanionDecomposition row hrow j) z

def centeredBernoulliMean (p : ℝ) : Prop :=
  (∑ b : Bool, bernoulliMass p b * (bit b - p)) = 0

theorem checkedCenteredBernoulliMean (p : ℝ) : centeredBernoulliMean p := by
  unfold centeredBernoulliMean
  rw [Fintype.sum_bool]
  simp [bernoulliMass, bit]
  ring

def centeredBernoulliMoment (p : ℝ) : Prop :=
  (∑ b : Bool, bernoulliMass p b * (bit b - p)^2) = p * (1-p)

theorem checkedCenteredBernoulliMoment (p : ℝ) : centeredBernoulliMoment p := by
  unfold centeredBernoulliMoment
  rw [Fintype.sum_bool]
  simp [bernoulliMass, bit]
  ring

theorem checkedBernoulliMassSum (p : ℝ) :
    (∑ b : Bool, bernoulliMass p b) = 1 := by
  rw [Fintype.sum_bool]
  simp [bernoulliMass]

theorem checkedJointNonneg (row : S → ℝ) (hrow : rowLaw row)
    (j : S) (b : Bool) (y : S) : 0 ≤ jointMass row j b y := by
  apply mul_nonneg
  · cases b
    · simp [bernoulliMass, checkedRowAtMostOne row hrow j]
    · simp [bernoulliMass, hrow.1 j]
  · exact (checkedCompanionLaw row hrow j).1 y

theorem checkedJointSum (row : S → ℝ) (hrow : rowLaw row) (j : S) :
    (∑ b : Bool, ∑ y : S, jointMass row j b y) = 1 := by
  simp only [jointMass, ← Finset.mul_sum, (checkedCompanionLaw row hrow j).2,
    mul_one, checkedBernoulliMassSum]

variable [Fintype I] [DecidableEq I]

def productJoint (rows : I → S → ℝ) (j : S) (b : I → Bool) (y : I → S) : ℝ :=
  ∏ i, jointMass (rows i) j (b i) (y i)

def productBernoulli (rows : I → S → ℝ) (j : S) (b : I → Bool) : ℝ :=
  ∏ i, bernoulliMass (rows i j) (b i)

def productCompanion (rows : I → S → ℝ) (j : S) (y : I → S) : ℝ :=
  ∏ i, companionMass (rows i) j (y i)

omit [Fintype S] [DecidableEq I] in
theorem checkedProductFactorization (rows : I → S → ℝ) (j : S)
    (b : I → Bool) (y : I → S) :
    productJoint rows j b y = productBernoulli rows j b * productCompanion rows j y := by
  simp only [productJoint, productBernoulli, productCompanion, jointMass,
    Finset.prod_mul_distrib]

omit [Fintype S] [DecidableEq S] in
theorem checkedProductBernoulliSum (rows : I → S → ℝ) (j : S) :
    (∑ b : I → Bool, productBernoulli rows j b) = 1 := by
  unfold productBernoulli
  rw [← Fintype.prod_sum]
  simp [bernoulliMass]

theorem checkedProductCompanionSum (rows : I → S → ℝ)
    (hrows : ∀ i, rowLaw (rows i)) (j : S) :
    (∑ y : I → S, productCompanion rows j y) = 1 := by
  unfold productCompanion
  rw [← Fintype.prod_sum]
  simp [(checkedCompanionLaw (rows _) (hrows _) j).2]

theorem checkedProductJointSum (rows : I → S → ℝ)
    (hrows : ∀ i, rowLaw (rows i)) (j : S) :
    (∑ b : I → Bool, ∑ y : I → S, productJoint rows j b y) = 1 := by
  simp only [checkedProductFactorization, ← Finset.mul_sum,
    checkedProductCompanionSum rows hrows j, mul_one, checkedProductBernoulliSum]

def retainedMarginal (rows : I → S → ℝ) (j : S) (y : I → S) : ℝ :=
  ∑ b : I → Bool, productJoint rows j b y

omit [Fintype S] in
theorem checkedRetainedMarginal (rows : I → S → ℝ) (j : S) (y : I → S) :
    retainedMarginal rows j y = productCompanion rows j y := by
  simp only [retainedMarginal, checkedProductFactorization, ← Finset.sum_mul,
    checkedProductBernoulliSum, one_mul]

def conditionalProductLaw (rows : I → S → ℝ) (j : S) : Prop :=
  ∀ (b : I → Bool) (y : I → S), retainedMarginal rows j y > 0 →
    productJoint rows j b y / retainedMarginal rows j y = productBernoulli rows j b

omit [Fintype S] in
theorem checkedConditionalProductLaw (rows : I → S → ℝ) (j : S) :
    conditionalProductLaw rows j := by
  intro b y hy
  rw [checkedRetainedMarginal] at hy
  rw [checkedRetainedMarginal, checkedProductFactorization]
  exact mul_div_cancel_right₀ _ (ne_of_gt hy)

end

end FrontierRL.Successor.Center
namespace FrontierRL.Successor.Center

open scoped BigOperators

noncomputable section

variable {S K I : Type*} [Fintype S] [DecidableEq S]

def indicator (x y : S) : ℝ := if x = y then 1 else 0

omit [Fintype S] in
theorem checkedPositiveCompanionSupport (row : S → ℝ) (j y : S) (b : Bool)
    (hpositive : 0 < jointMass row j b y) :
    y ≠ j ∨ (row j = 1 ∧ b = true) := by
  by_cases hy : y = j
  · right
    subst y
    by_cases hp : row j = 1
    · constructor
      · exact hp
      · cases b
        · simp [jointMass, companionMass, bernoulliMass, hp] at hpositive
        · rfl
    · simp [jointMass, companionMass, hp] at hpositive
  · exact Or.inl hy

def rawSample (j y : S) (b : Bool) (Z : ℝ) (u x v : S) : ℝ :=
  indicator u x * indicator v (realizedDestination j b y) / Z

def centeredSample (j y : S) (p Z : ℝ) (u x v : S) : ℝ :=
  indicator u x * (p * indicator v j + (1-p) * indicator v y) / Z

def residualSample (j y : S) (b : Bool) (p Z : ℝ) (u x v : S) : ℝ :=
  indicator u x * ((bit b-p)/Z) * (indicator v j-indicator v y)

def sampleDecomposition (j y : S) (b : Bool) (p Z : ℝ) : Prop :=
  ∀ u x v : S, rawSample j y b Z u x v - centeredSample j y p Z u x v =
    residualSample j y b p Z u x v

omit [Fintype S] in
theorem checkedSampleDecomposition (j y : S) (b : Bool) (p Z : ℝ) :
    sampleDecomposition j y b p Z := by
  intro u x v
  cases b <;> simp [rawSample, centeredSample, residualSample, realizedDestination,
    bit, div_eq_mul_inv] <;> ring

omit [Fintype S] in
theorem checkedSampleCenteredColumn (row : S → ℝ) (j y x : S) (b : Bool)
    (Z : ℝ) (hpositive : 0 < jointMass row j b y) :
    centeredSample j y (row j) Z x x j = row j / Z := by
  rcases checkedPositiveCompanionSupport row j y b hpositive with hy | ⟨hp, hb⟩
  · simp [centeredSample, indicator, Ne.symm hy]
  · simp [centeredSample, indicator, hp]

def empiricalColumn (j : S) (counts : S → ℕ)
    (b : ∀ x, Fin (counts x) → Bool) (y : ∀ x, Fin (counts x) → S) (x : S) : ℝ :=
  ∑ i : Fin (counts x), rawSample j (y x i) (b x i) (counts x) x x j

def centeredColumn (rows : S → S → ℝ) (j : S) (counts : S → ℕ)
    (y : ∀ x, Fin (counts x) → S) (x : S) : ℝ :=
  ∑ i : Fin (counts x), centeredSample j (y x i) (rows x j) (counts x) x x j

def residualColumn (rows : S → S → ℝ) (j : S) (counts : S → ℕ)
    (b : ∀ x, Fin (counts x) → Bool) (y : ∀ x, Fin (counts x) → S) (x : S) : ℝ :=
  ∑ i : Fin (counts x), residualSample j (y x i) (b x i) (rows x j) (counts x) x x j

def exactEmpiricalColumn (rows : S → S → ℝ) (j : S) (counts : S → ℕ)
    (b : ∀ x, Fin (counts x) → Bool) (y : ∀ x, Fin (counts x) → S) : Prop :=
  ∀ x, centeredColumn rows j counts y x = rows x j ∧
    residualColumn rows j counts b y x = empiricalColumn j counts b y x - rows x j

omit [Fintype S] in
theorem checkedExactEmpiricalColumn (rows : S → S → ℝ) (j : S) (counts : S → ℕ)
    (hcounts : ∀ x, 0 < counts x)
    (b : ∀ x, Fin (counts x) → Bool) (y : ∀ x, Fin (counts x) → S)
    (hsupport : ∀ x i, 0 < jointMass (rows x) j (b x i) (y x i)) :
    exactEmpiricalColumn rows j counts b y := by
  intro x
  have hcenter : centeredColumn rows j counts y x = rows x j := by
    unfold centeredColumn
    have hterm : ∀ i : Fin (counts x),
        centeredSample j (y x i) (rows x j) (counts x) x x j =
          rows x j / (counts x : ℝ) :=
      fun i => checkedSampleCenteredColumn (rows x) j (y x i) x (b x i) _ (hsupport x i)
    simp only [hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have hne : (counts x : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hcounts x))
    field_simp
  refine ⟨hcenter, ?_⟩
  rw [← hcenter]
  unfold residualColumn empiricalColumn centeredColumn
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  symm
  exact checkedSampleDecomposition j (y x i) (b x i) (rows x j) _ x x j

def forwardVector (F : S → K → ℝ) (j y x : S) (b : Bool) (p Z : ℝ)
    (u : S) (a : K) : ℝ :=
  indicator u x * ((bit b-p)/Z) * (F j a - F y a)

def adjointVector (F : S → K → ℝ) (weight : S → ℝ) (j y x : S) (b : Bool)
    (p Z : ℝ) (u : S) (a : K) : ℝ :=
  (weight x / weight u) * ((bit b-p)/Z) *
    (indicator u j-indicator u y) * F x a

theorem checkedForwardAction (F : S → K → ℝ) (j y x : S) (b : Bool)
    (p Z : ℝ) (u : S) (a : K) :
    (∑ v, residualSample j y b p Z u x v * F v a) =
      forwardVector F j y x b p Z u a := by
  unfold residualSample forwardVector
  calc
    (∑ v, indicator u x * ((bit b-p)/Z) *
        (indicator v j-indicator v y) * F v a) =
        indicator u x * ((bit b-p)/Z) *
          (∑ v, (indicator v j-indicator v y) * F v a) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro v _
            ring
    _ = _ := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      simp [indicator, Finset.sum_ite_eq']

theorem checkedAdjointAction (F : S → K → ℝ) (weight : S → ℝ) (j y x : S)
    (b : Bool) (p Z : ℝ) (u : S) (a : K) :
    (∑ v, (weight v / weight u) * residualSample j y b p Z v x u * F v a) =
      adjointVector F weight j y x b p Z u a := by
  unfold residualSample adjointVector indicator
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

end

end FrontierRL.Successor.Center
namespace FrontierRL.Successor.Center

open scoped BigOperators

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

def rowSquare (F : S → K → ℝ) (x : S) : ℝ :=
  ∑ a, (F x a)^2

def differenceSquare (F : S → K → ℝ) (j y : S) : ℝ :=
  ∑ a, (F j a - F y a)^2

def weightedSquare (F : S → K → ℝ) (weight : S → ℝ) : ℝ :=
  ∑ u, weight u * rowSquare F u

def forwardFactor (F : S → K → ℝ) (weight : S → ℝ) (j y x : S)
    (Z : ℝ) : ℝ :=
  weight x / Z * (1/Z) * differenceSquare F j y

def adjointFactor (F : S → K → ℝ) (weight : S → ℝ) (j y x : S)
    (Z : ℝ) : ℝ :=
  (weight x / Z)^2 * (1 / weight j + 1 / weight y) * rowSquare F x

omit [Fintype S] [DecidableEq S] in
theorem checkedRowSquareNonneg (F : S → K → ℝ) (x : S) : 0 ≤ rowSquare F x := by
  unfold rowSquare
  positivity

omit [Fintype S] [DecidableEq S] in
theorem checkedDifferenceSquareNonneg (F : S → K → ℝ) (j y : S) :
    0 ≤ differenceSquare F j y := by
  unfold differenceSquare
  positivity

omit [Fintype S] [DecidableEq S] in
theorem checkedDifferenceSquareBound (F : S → K → ℝ) (j y : S)
    (radius : ℝ) (hF : ∀ u, rowSquare F u ≤ radius^2) :
    differenceSquare F j y ≤ 4*radius^2 := by
  calc
    differenceSquare F j y ≤ ∑ a, (2*(F j a)^2+2*(F y a)^2) := by
      unfold differenceSquare
      apply Finset.sum_le_sum
      intro a _
      nlinarith [sq_nonneg (F j a + F y a)]
    _ = 2*rowSquare F j + 2*rowSquare F y := by
      simp only [rowSquare, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith [hF j, hF y]

def forwardSquareIdentity (F : S → K → ℝ) (weight : S → ℝ) (j y x : S)
    (b : Bool) (p Z : ℝ) : Prop :=
  weightedSquare (forwardVector F j y x b p Z) weight =
    forwardFactor F weight j y x Z * (bit b-p)^2

theorem checkedForwardSquareIdentity (F : S → K → ℝ) (weight : S → ℝ) (j y x : S)
    (b : Bool) (p Z : ℝ) : forwardSquareIdentity F weight j y x b p Z := by
  unfold forwardSquareIdentity weightedSquare
  have hfun : ∀ u : S, weight u * rowSquare (forwardVector F j y x b p Z) u =
      if u = x then weight x * ((bit b-p)/Z)^2 * differenceSquare F j y else 0 := by
    intro u
    by_cases hu : u = x
    · subst u
      simp [rowSquare, forwardVector, indicator, differenceSquare, mul_pow, ← Finset.mul_sum]
      ring
    · simp [rowSquare, forwardVector, indicator, hu]
  simp only [hfun, Finset.sum_ite_eq', Finset.mem_univ, if_true, forwardFactor]
  ring

def adjointSquareIdentity (F : S → K → ℝ) (weight : S → ℝ) (j y x : S)
    (b : Bool) (p Z : ℝ) : Prop :=
  weightedSquare (adjointVector F weight j y x b p Z) weight =
    adjointFactor F weight j y x Z * (bit b-p)^2

theorem checkedAdjointSquareIdentity (F : S → K → ℝ) (weight : S → ℝ) (j y x : S)
    (b : Bool) (p Z : ℝ) (hy : j ≠ y) (hw : ∀ z, 0 < weight z) :
    adjointSquareIdentity F weight j y x b p Z := by
  unfold adjointSquareIdentity weightedSquare rowSquare adjointVector indicator
  have hfun : ∀ u : S, weight u *
      (∑ a : K, (weight x / weight u * ((bit b - p) / Z) *
        ((if u = j then 1 else 0) - if u = y then 1 else 0) * F x a)^2) =
      ((if u = j then (weight x / Z)^2 / weight j * (bit b-p)^2 else 0) +
       (if u = y then (weight x / Z)^2 / weight y * (bit b-p)^2 else 0)) *
         ∑ a : K, (F x a)^2 := by
    intro u
    by_cases huj : u = j
    · subst u
      simp [hy, ← Finset.mul_sum, mul_pow]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      field_simp [ne_of_gt (hw j)]
    · by_cases huy : u = y
      · subst u
        simp [huj, ← Finset.mul_sum, mul_pow]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        field_simp [ne_of_gt (hw y)]
      · simp [huj, huy]
  simp only [hfun, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, adjointFactor, rowSquare]
  ring

omit [Fintype S] [DecidableEq S] in
theorem checkedForwardFactorBound (F : S → K → ℝ) (weight : S → ℝ) (j y x : S)
    (Z L radius : ℝ) (hZ : 0 < Z) (hw : 0 < weight x)
    (hcount : 1/Z ≤ L) (hF : ∀ u, rowSquare F u ≤ radius^2) :
    forwardFactor F weight j y x Z ≤ 4*L*(weight x/Z)*radius^2 := by
  unfold forwardFactor
  have hx : 0 ≤ weight x / Z := by positivity
  have hdiff := checkedDifferenceSquareNonneg F j y
  have hL : 0 ≤ L := le_trans (by positivity : 0 ≤ 1/Z) hcount
  calc
    weight x / Z * (1/Z) * differenceSquare F j y ≤
        weight x / Z * L * differenceSquare F j y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount hx) hdiff
    _ ≤ weight x / Z * L * (4*radius^2) :=
      mul_le_mul_of_nonneg_left (checkedDifferenceSquareBound F j y radius hF)
        (mul_nonneg hx hL)
    _ = _ := by ring

omit [Fintype S] [DecidableEq S] in
theorem checkedAdjointFactorBound (F : S → K → ℝ) (weight : S → ℝ) (j y x : S)
    (Z L radius : ℝ) (hZ : 0 < Z) (hw : ∀ u, 0 < weight u)
    (hj : weight x/Z ≤ L*weight j) (hy : weight x/Z ≤ L*weight y)
    (hF : ∀ u, rowSquare F u ≤ radius^2) :
    adjointFactor F weight j y x Z ≤ 4*L*(weight x/Z)*radius^2 := by
  let c := weight x / Z
  have hc : 0 ≤ c := div_nonneg (le_of_lt (hw x)) (le_of_lt hZ)
  have hj' : c / weight j ≤ L := (div_le_iff₀ (hw j)).2 hj
  have hy' : c / weight y ≤ L := (div_le_iff₀ (hw y)).2 hy
  have hL : 0 ≤ L := le_trans (div_nonneg hc (le_of_lt (hw j))) hj'
  have hsum : c/weight j+c/weight y ≤ 2*L := by linarith
  calc
    adjointFactor F weight j y x Z =
        c*(c/weight j+c/weight y)*rowSquare F x := by
          unfold adjointFactor
          dsimp [c]
          ring
    _ ≤ c*(2*L)*rowSquare F x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hc)
        (checkedRowSquareNonneg F x)
    _ ≤ c*(2*L)*radius^2 := by
      apply mul_le_mul_of_nonneg_left (hF x)
      exact mul_nonneg hc (mul_nonneg (by norm_num) hL)
    _ ≤ _ := by
      dsimp [c]
      nlinarith [mul_nonneg (mul_nonneg hL hc) (sq_nonneg radius)]

theorem checkedCenteredBitSquare (p : ℝ) (b : Bool) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (bit b-p)^2 ≤ 1 := by
  have hmul := mul_nonneg hp (sub_nonneg.mpr hp')
  cases b
  · change (0-p)^2 ≤ 1
    nlinarith
  · change (1-p)^2 ≤ 1
    nlinarith

def scalarEnvelope (factor p L w radius : ℝ) : Prop :=
  ∀ b : Bool, factor*(bit b-p)^2 ≤ 4*L^2*w*radius^2

theorem checkedScalarEnvelope (factor p c L w radius : ℝ)
    (hf : 0 ≤ factor) (hL : 0 ≤ L) (hc : c ≤ L*w)
    (hfactor : factor ≤ 4*L*c*radius^2)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : scalarEnvelope factor p L w radius := by
  intro b
  calc
    factor*(bit b-p)^2 ≤ factor*1 :=
      mul_le_mul_of_nonneg_left (checkedCenteredBitSquare p b hp hp') hf
    _ = factor := mul_one _
    _ ≤ 4*L*c*radius^2 := hfactor
    _ ≤ 4*L*(L*w)*radius^2 := by
      gcongr
    _ = _ := by ring

theorem checkedScalarMoment (factor p c L radius : ℝ)
    (hf : 0 ≤ factor) (hfactor : factor ≤ 4*L*c*radius^2)
    (hp : 0 ≤ p) :
    (∑ b : Bool, bernoulliMass p b * (factor*(bit b-p)^2)) ≤
      4*L*p*c*radius^2 := by
  calc
    (∑ b : Bool, bernoulliMass p b * (factor*(bit b-p)^2)) =
        factor * (∑ b : Bool, bernoulliMass p b * (bit b-p)^2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = factor * (p*(1-p)) := by rw [checkedCenteredBernoulliMoment p]
    _ ≤ factor*p := by
      apply mul_le_mul_of_nonneg_left _ hf
      nlinarith [sq_nonneg p]
    _ ≤ (4*L*c*radius^2)*p := mul_le_mul_of_nonneg_right hfactor hp
    _ = _ := by ring

end

end FrontierRL.Successor.Center
namespace FrontierRL.Successor.Center

open scoped BigOperators

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

def edgeBudget (P : S → S → ℝ) (weights : S → ℝ)
    (counts : S → ℕ) (L : ℝ) : Prop :=
  ∀ x y, 0 < P x y →
    (weights x + weights y) / ((counts x : ℝ) * weights y) ≤ L

omit [Fintype S] [DecidableEq S] in
theorem checkedEdgeRatios (P : S → S → ℝ) (weights : S → ℝ)
    (counts : S → ℕ) (L : ℝ) (hbudget : edgeBudget P weights counts L)
    (hweights : ∀ u, 0 < weights u) (hcounts : ∀ u, 0 < counts u)
    (x y : S) (hp : 0 < P x y) :
    1 / (counts x : ℝ) ≤ L ∧ weights x / (counts x : ℝ) ≤ L * weights y := by
  have hZ : 0 < (counts x : ℝ) := by exact_mod_cast hcounts x
  have hh := (div_le_iff₀ (mul_pos hZ (hweights y))).1 (hbudget x y hp)
  have hh' : weights y ≤ (L * (counts x : ℝ)) * weights y := by
    nlinarith [hweights x]
  have hh'' : 1 ≤ L * (counts x : ℝ) := by
    by_contra hhnot
    have hlt : L * (counts x : ℝ) < 1 := lt_of_not_ge hhnot
    have hprod := mul_lt_mul_of_pos_right hlt (hweights y)
    linarith
  constructor
  · exact (div_le_iff₀ hZ).2 hh''
  · apply (div_le_iff₀ hZ).2
    nlinarith [hweights y]

omit [Fintype S] in
theorem checkedCompanionPositiveEdge (row : S → ℝ) (j y : S)
    (hp : row j < 1) (hy : 0 < companionMass row j y) :
    y ≠ j ∧ 0 < row y := by
  have hne := ne_of_lt hp
  by_cases hyj : y = j
  · simp [companionMass, hne, hyj] at hy
  · refine ⟨hyj, ?_⟩
    simp only [companionMass, hne, hyj, if_false] at hy
    exact (div_pos_iff_of_pos_right (by linarith)).1 hy

def directionVector (forward : Bool) (F : S → K → ℝ) (weight : S → ℝ)
    (j y x : S) (b : Bool) (p Z : ℝ) : S → K → ℝ :=
  if forward then forwardVector F j y x b p Z
  else adjointVector F weight j y x b p Z

def directionFactor (forward : Bool) (F : S → K → ℝ) (weight : S → ℝ)
    (j y x : S) (Z : ℝ) : ℝ :=
  if forward then forwardFactor F weight j y x Z
  else adjointFactor F weight j y x Z

theorem checkedDirectionSquare (forward : Bool) (F : S → K → ℝ) (weight : S → ℝ)
    (j y x : S) (b : Bool) (p Z : ℝ)
    (hjy : j ≠ y) (hw : ∀ z, 0 < weight z) :
    weightedSquare (directionVector forward F weight j y x b p Z) weight =
      directionFactor forward F weight j y x Z * (bit b-p)^2 := by
  cases forward
  · exact checkedAdjointSquareIdentity F weight j y x b p Z hjy hw
  · exact checkedForwardSquareIdentity F weight j y x b p Z

theorem checkedDirectionCenteredZero (forward : Bool) (F : S → K → ℝ)
    (weight : S → ℝ) (j y x : S) (b : Bool) (p Z : ℝ) (hb : bit b = p) :
    weightedSquare (directionVector forward F weight j y x b p Z) weight = 0 := by
  cases forward <;>
    simp [directionVector, forwardVector, adjointVector, weightedSquare, rowSquare, hb]

omit [Fintype S] [DecidableEq S] in
theorem checkedDirectionFactorBound (forward : Bool) (F : S → K → ℝ)
    (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ) (L radius : ℝ)
    (hbudget : edgeBudget P weight counts L) (hw : ∀ u, 0 < weight u)
    (hcounts : ∀ u, 0 < counts u)
    (hF : ∀ u, rowSquare F u ≤ radius^2)
    (j y x : S) (hp : 0 < P x j) (hy : 0 < P x y) :
    directionFactor forward F weight j y x (counts x) ≤
      4*L*(weight x/(counts x : ℝ))*radius^2 := by
  have hZ : 0 < (counts x : ℝ) := by exact_mod_cast hcounts x
  obtain ⟨hcount,hj⟩ := checkedEdgeRatios P weight counts L hbudget hw hcounts x j hp
  have hy' := (checkedEdgeRatios P weight counts L hbudget hw hcounts x y hy).2
  cases forward
  · exact checkedAdjointFactorBound F weight j y x _ L radius hZ hw hj hy' hF
  · exact checkedForwardFactorBound F weight j y x _ L radius hZ (hw x) hcount hF

omit [Fintype S] [DecidableEq S] in
theorem checkedDirectionFactorNonneg (forward : Bool) (F : S → K → ℝ)
    (weight : S → ℝ) (j y x : S) (Z : ℝ)
    (hZ : 0 < Z) (hw : ∀ z, 0 < weight z) :
    0 ≤ directionFactor forward F weight j y x Z := by
  have hrow := checkedRowSquareNonneg F x
  have hdiff := checkedDifferenceSquareNonneg F j y
  have hx := hw x
  have hj := hw j
  have hy := hw y
  cases forward <;> simp [directionFactor, forwardFactor, adjointFactor] <;> positivity

def conditionalColumnMoment (forward : Bool) (F : S → K → ℝ) (weight : S → ℝ)
    (j y x : S) (p Z : ℝ) : ℝ :=
  ∑ b : Bool, bernoulliMass p b *
    weightedSquare (directionVector forward F weight j y x b p Z) weight

theorem checkedDegenerateMoment (forward : Bool) (F : S → K → ℝ)
    (weight : S → ℝ) (j y x : S) (p Z : ℝ) (hp : p = 0 ∨ p = 1) :
    conditionalColumnMoment forward F weight j y x p Z = 0 := by
  unfold conditionalColumnMoment
  rw [Fintype.sum_bool]
  rcases hp with rfl | rfl
  · simp [bernoulliMass, checkedDirectionCenteredZero forward F weight j y x false 0 Z (by rfl)]
  · simp [bernoulliMass, checkedDirectionCenteredZero forward F weight j y x true 1 Z (by rfl)]

theorem checkedConditionalColumnMoment (forward : Bool) (F : S → K → ℝ)
    (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ) (L radius : ℝ)
    (hrows : ∀ x, rowLaw (P x)) (hbudget : edgeBudget P weight counts L)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u)
    (hL : 0 ≤ L) (hF : ∀ u, rowSquare F u ≤ radius^2)
    (j y x : S) (hy : 0 < companionMass (P x) j y) :
    conditionalColumnMoment forward F weight j y x (P x j) (counts x) ≤
      4*L*P x j*(weight x/(counts x : ℝ))*radius^2 := by
  have hp0 := (hrows x).1 j
  have hp1 := checkedRowAtMostOne (P x) (hrows x) j
  by_cases hpzero : P x j = 0
  · rw [checkedDegenerateMoment _ _ _ _ _ _ _ _ (Or.inl hpzero), hpzero]
    simp
  · by_cases hpone : P x j = 1
    · rw [checkedDegenerateMoment _ _ _ _ _ _ _ _ (Or.inr hpone), hpone]
      have hx := hw x
      have hZ : 0 < (counts x : ℝ) := by exact_mod_cast hcounts x
      positivity
    · have hp := lt_of_le_of_ne hp0 (Ne.symm hpzero)
      obtain ⟨hjy, hpy⟩ := checkedCompanionPositiveEdge (P x) j y
        (lt_of_le_of_ne hp1 hpone) hy
      have hZ : 0 < (counts x : ℝ) := by exact_mod_cast hcounts x
      unfold conditionalColumnMoment
      simp only [checkedDirectionSquare forward F weight j y x _ _ _ (Ne.symm hjy) hw]
      exact checkedScalarMoment _ _ _ _ _ (checkedDirectionFactorNonneg forward F weight j y x _ hZ hw)
        (checkedDirectionFactorBound forward F P weight counts L radius hbudget hw hcounts hF
          j y x hp hpy) hp0

def stationarityCancellation (P : S → S → ℝ) (weight : S → ℝ)
    (counts : S → ℕ) (L radius : ℝ) (j : S) : Prop :=
  (∑ x, ∑ _i : Fin (counts x), 4*L*P x j*(weight x/(counts x : ℝ))*radius^2)
    = 4*L*weight j*radius^2

omit [DecidableEq S] in
theorem checkedStationarityCancellation (P : S → S → ℝ) (weight : S → ℝ)
    (counts : S → ℕ) (L radius : ℝ) (j : S)
    (hcounts : ∀ u, 0 < counts u) (hstationary : (∑ x, weight x * P x j) = weight j) :
    stationarityCancellation P weight counts L radius j := by
  unfold stationarityCancellation
  have hrow : ∀ x, (∑ _i : Fin (counts x), 4*L*P x j*(weight x/(counts x : ℝ))*radius^2)
      = (4*L*radius^2)*(weight x * P x j) := by
    intro x
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have hne : (counts x : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hcounts x)
    field_simp
  simp only [hrow, ← Finset.mul_sum, hstationary]
  ring

def totalConditionalMoment (forward : Bool) (F : S → K → ℝ) (P : S → S → ℝ)
    (weight : S → ℝ) (counts : S → ℕ) (j : S) (y : ∀ x, Fin (counts x) → S) : ℝ :=
  ∑ x, ∑ i : Fin (counts x),
    conditionalColumnMoment forward F weight j (y x i) x (P x j) (counts x)

theorem checkedTotalConditionalMoment (forward : Bool) (F : S → K → ℝ)
    (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ) (L radius : ℝ)
    (hrows : ∀ x, rowLaw (P x)) (hbudget : edgeBudget P weight counts L)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u)
    (hL : 0 ≤ L) (hF : ∀ u, rowSquare F u ≤ radius^2)
    (j : S) (hstationary : (∑ x, weight x * P x j) = weight j)
    (y : ∀ x, Fin (counts x) → S)
    (hsupport : ∀ x i, 0 < companionMass (P x) j (y x i)) :
    totalConditionalMoment forward F P weight counts j y ≤ 4*L*weight j*radius^2 := by
  unfold totalConditionalMoment
  calc
    _ ≤ ∑ x, ∑ _i : Fin (counts x), 4*L*P x j*(weight x/(counts x : ℝ))*radius^2 := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro i _
      exact checkedConditionalColumnMoment forward F P weight counts L radius
        hrows hbudget hw hcounts hL hF j (y x i) x (hsupport x i)
    _ = _ := checkedStationarityCancellation P weight counts L radius j hcounts hstationary

end

end FrontierRL.Successor.Center
namespace FrontierRL.Successor.Center

open scoped BigOperators

noncomputable section

variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]

def realizedProductMass (rows : I → S → ℝ) (j : S) (z : I → S) : ℝ :=
  ∑ b : I → Bool, ∑ y : I → S, ∏ i,
    if realizedDestination j (b i) (y i) = z i
    then jointMass (rows i) j (b i) (y i)
    else 0

def realizedProductLaw (rows : I → S → ℝ) (j : S) : Prop :=
  ∀ z : I → S, realizedProductMass rows j z = ∏ i, rows i (z i)

theorem checkedRealizedProductLaw (rows : I → S → ℝ)
    (hrows : ∀ i, rowLaw (rows i)) (j : S) : realizedProductLaw rows j := by
  intro z
  unfold realizedProductMass
  let f := fun (i : I) (b : Bool) (y : S) =>
    if realizedDestination j b y = z i
    then jointMass (rows i) j b y else 0
  change (∑ b : I → Bool, ∑ y : I → S, ∏ i, f i (b i) (y i)) = _
  have hy (b : I → Bool) :
      (∑ y : I → S, ∏ i, f i (b i) (y i)) = ∏ i, ∑ y : S, f i (b i) y :=
    (Fintype.prod_sum (fun i y => f i (b i) y)).symm
  simp_rw [hy]
  rw [← Fintype.prod_sum (fun i b => ∑ y : S, f i b y)]
  apply Finset.prod_congr rfl
  intro i _
  exact checkedRealizedMarginal (rows i) (hrows i) j (z i)

omit [DecidableEq I] in
theorem checkedProductJointNonneg (rows : I → S → ℝ)
    (hrows : ∀ i, rowLaw (rows i)) (j : S) (b : I → Bool) (y : I → S) :
    0 ≤ productJoint rows j b y := by
  unfold productJoint
  exact Finset.prod_nonneg (fun i _ => checkedJointNonneg (rows i) (hrows i) j (b i) (y i))

variable {K : Type*} [Fintype K]

def conditionalVectorMean (forward : Bool) (F : S → K → ℝ) (weight : S → ℝ)
    (j y x : S) (p Z : ℝ) : Prop :=
  ∀ u a, (∑ b : Bool, bernoulliMass p b *
    directionVector forward F weight j y x b p Z u a) = 0

omit [Fintype S] [Fintype K] in
theorem checkedConditionalVectorMean (forward : Bool) (F : S → K → ℝ)
    (weight : S → ℝ) (j y x : S) (p Z : ℝ) :
    conditionalVectorMean forward F weight j y x p Z := by
  intro u a
  rw [Fintype.sum_bool]
  cases forward <;>
    simp [directionVector, forwardVector, adjointVector, bernoulliMass, bit] <;> ring

omit [Fintype S] in
theorem checkedDegenerateBit (row : S → ℝ) (j y : S) (b : Bool)
    (hpositive : 0 < jointMass row j b y) (hp : row j = 0 ∨ row j = 1) :
    bit b = row j := by
  rcases hp with hp | hp
  · cases b
    · simp [bit, hp]
    · simp [jointMass, bernoulliMass, hp] at hpositive
  · cases b
    · simp [jointMass, bernoulliMass, hp] at hpositive
    · simp [bit, hp]

def columnEnvelope (forward : Bool) (F : S → K → ℝ) (P : S → S → ℝ)
    (weight : S → ℝ) (counts : S → ℕ) (L radius : ℝ) (j y x : S) (b : Bool) : Prop :=
  weightedSquare (directionVector forward F weight j y x b (P x j) (counts x)) weight
    ≤ 4*L^2*weight j*radius^2

theorem checkedColumnEnvelope (forward : Bool) (F : S → K → ℝ)
    (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ) (L radius : ℝ)
    (hrows : ∀ x, rowLaw (P x)) (hbudget : edgeBudget P weight counts L)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u)
    (hL : 0 ≤ L) (hF : ∀ u, rowSquare F u ≤ radius^2)
    (j y x : S) (b : Bool) (hpositive : 0 < jointMass (P x) j b y) :
    columnEnvelope forward F P weight counts L radius j y x b := by
  unfold columnEnvelope
  have hp0 := (hrows x).1 j
  have hp1 := checkedRowAtMostOne (P x) (hrows x) j
  by_cases hdeg : P x j = 0 ∨ P x j = 1
  · rw [checkedDirectionCenteredZero _ _ _ _ _ _ _ _ _
      (checkedDegenerateBit (P x) j y b hpositive hdeg)]
    have hj := hw j
    positivity
  · have hp := lt_of_le_of_ne hp0 (Ne.symm (fun h => hdeg (Or.inl h)))
    have hp' := lt_of_le_of_ne hp1 (fun h => hdeg (Or.inr h))
    have hcomp : 0 < companionMass (P x) j y := by
      by_contra! hbad
      have heq := le_antisymm hbad ((checkedCompanionLaw (P x) (hrows x) j).1 y)
      simp [jointMass, heq] at hpositive
    obtain ⟨hjy,hpy⟩ := checkedCompanionPositiveEdge (P x) j y hp' hcomp
    rw [checkedDirectionSquare forward F weight j y x b (P x j) _ (Ne.symm hjy) hw]
    have hZ : 0 < (counts x : ℝ) := by exact_mod_cast hcounts x
    have hc := (checkedEdgeRatios P weight counts L hbudget hw hcounts x j hp).2
    exact checkedScalarEnvelope _ _ _ _ _ _
      (checkedDirectionFactorNonneg forward F weight j y x _ hZ hw) hL hc
      (checkedDirectionFactorBound forward F P weight counts L radius hbudget hw hcounts hF
        j y x hp hpy) hp0 hp1 b

end

end FrontierRL.Successor.Center
namespace FrontierRL.Successor.Row

open scoped BigOperators
open FrontierRL.Successor.Center

noncomputable section

variable {S I J : Type*} [Fintype S] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

def productRow (row : S → ℝ) (observations : I → S) : ℝ :=
  ∏ i, row (observations i)

omit [Fintype S] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem checkedRowProductNonneg (row : S → ℝ)
    (hrow : ∀ y, 0 ≤ row y) (observations : I → S) :
    0 ≤ productRow row observations := by
  exact Finset.prod_nonneg (fun _ _ => hrow _)

omit [Fintype J] [DecidableEq J] in
theorem checkedRowProductSum (row : S → ℝ) (hrow : rowLaw row) :
    (∑ observations : I → S, productRow row observations) = 1 := by
  unfold productRow
  rw [← Fintype.prod_sum]
  simp [hrow.2]

def outsideProduct (outsideRows : J → S → ℝ) (outside : J → S) : ℝ :=
  ∏ t, outsideRows t (outside t)

def rowJoint (row : S → ℝ) (outsideRows : J → S → ℝ)
    (observations : I → S) (outside : J → S) : ℝ :=
  productRow row observations * outsideProduct outsideRows outside

def rowConditionalProduct (row : S → ℝ) (outsideRows : J → S → ℝ) : Prop :=
  ∀ (observations : I → S) (outside : J → S),
    0 < outsideProduct outsideRows outside →
    rowJoint row outsideRows observations outside /
      (∑ draws : I → S, rowJoint row outsideRows draws outside) =
        productRow row observations

omit [DecidableEq J] in
theorem checkedRowConditionalProduct (row : S → ℝ) (outsideRows : J → S → ℝ)
    (hrow : rowLaw row) : rowConditionalProduct (I := I) row outsideRows := by
  intro observations outside houtside
  unfold rowJoint
  rw [← Finset.sum_mul, checkedRowProductSum row hrow, one_mul,
    mul_div_cancel_right₀ _ (ne_of_gt houtside)]

end

end FrontierRL.Successor.Row
namespace FrontierRL.Successor.Row

open scoped BigOperators
open FrontierRL.Successor.Center

noncomputable section

variable {S D : Type*} [Fintype S] [Fintype D]

def scalarMean (probability : S → ℝ) (sample : S → ℝ) : ℝ :=
  ∑ y, probability y * sample y

def squaredNorm (weight : D → ℝ) (vector : D → ℝ) : ℝ :=
  ∑ z, weight z * (vector z)^2

def vectorMean (probability : S → ℝ) (sample : S → D → ℝ) (z : D) : ℝ :=
  scalarMean probability (fun y => sample y z)

def centeredVector (probability : S → ℝ) (sample : S → D → ℝ)
    (y : S) (z : D) : ℝ :=
  sample y z - vectorMean probability sample z

def expectedSquare (probability : S → ℝ) (weight : D → ℝ)
    (sample : S → D → ℝ) : ℝ :=
  ∑ y, probability y * squaredNorm weight (sample y)

def scalarVarianceIdentity (probability : S → ℝ) (sample : S → ℝ) : Prop :=
  (∑ y, probability y * (sample y - scalarMean probability sample)^2) =
    (∑ y, probability y * (sample y)^2) - (scalarMean probability sample)^2

theorem checkedScalarVarianceIdentity (probability : S → ℝ) (sample : S → ℝ)
    (hlaw : rowLaw probability) : scalarVarianceIdentity probability sample := by
  unfold scalarVarianceIdentity
  let m := scalarMean probability sample
  change (∑ y, probability y * (sample y-m)^2) = _ - m^2
  calc
    (∑ y, probability y * (sample y-m)^2) =
        (∑ y, probability y * (sample y)^2) -
          2*m*(∑ y, probability y * sample y) +
          m^2*(∑ y, probability y) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      rw [hlaw.2]
      change _ - 2*m*m+m^2*1 = _
      ring

theorem checkedSquaredNormNonneg (weight : D → ℝ) (vector : D → ℝ)
    (hw : ∀ z, 0 ≤ weight z) : 0 ≤ squaredNorm weight vector := by
  unfold squaredNorm
  exact Finset.sum_nonneg (fun z _ => mul_nonneg (hw z) (sq_nonneg _))

theorem checkedExpectedSquareNonneg (probability : S → ℝ) (weight : D → ℝ)
    (sample : S → D → ℝ) (hlaw : rowLaw probability) (hw : ∀ z, 0 ≤ weight z) :
    0 ≤ expectedSquare probability weight sample := by
  unfold expectedSquare
  exact Finset.sum_nonneg (fun y _ =>
    mul_nonneg (hlaw.1 y) (checkedSquaredNormNonneg weight (sample y) hw))

theorem checkedMeanSwap (probability : S → ℝ) (weight : D → ℝ)
    (sample : S → D → ℝ) :
    expectedSquare probability weight sample =
      ∑ z, weight z * ∑ y, probability y * (sample y z)^2 := by
  unfold expectedSquare squaredNorm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  ring

def vectorVarianceIdentity (probability : S → ℝ) (weight : D → ℝ)
    (sample : S → D → ℝ) : Prop :=
  expectedSquare probability weight (centeredVector probability sample) =
    expectedSquare probability weight sample -
      squaredNorm weight (vectorMean probability sample)

theorem checkedVectorVarianceIdentity (probability : S → ℝ) (weight : D → ℝ)
    (sample : S → D → ℝ) (hlaw : rowLaw probability) :
    vectorVarianceIdentity probability weight sample := by
  unfold vectorVarianceIdentity
  rw [checkedMeanSwap, checkedMeanSwap]
  calc
    _ = ∑ z, weight z * ((∑ y, probability y * (sample y z)^2) -
        (vectorMean probability sample z)^2) := by
      apply Finset.sum_congr rfl
      intro z _
      congr 1
      exact checkedScalarVarianceIdentity probability (fun y => sample y z) hlaw
    _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, squaredNorm]

theorem checkedVarianceUpper (probability : S → ℝ) (weight : D → ℝ)
    (sample : S → D → ℝ) (hlaw : rowLaw probability) (hw : ∀ z, 0 ≤ weight z) :
    expectedSquare probability weight (centeredVector probability sample) ≤
      expectedSquare probability weight sample := by
  rw [checkedVectorVarianceIdentity probability weight sample hlaw]
  exact sub_le_self _ (checkedSquaredNormNonneg weight (vectorMean probability sample) hw)

theorem checkedMeanSquareUpper (probability : S → ℝ) (weight : D → ℝ)
    (sample : S → D → ℝ) (hlaw : rowLaw probability) (hw : ∀ z, 0 ≤ weight z) :
    squaredNorm weight (vectorMean probability sample) ≤
      expectedSquare probability weight sample := by
  have hnonneg := checkedExpectedSquareNonneg probability weight
    (centeredVector probability sample) hlaw hw
  rw [checkedVectorVarianceIdentity probability weight sample hlaw] at hnonneg
  linarith

theorem checkedExpectedSquareUpper (probability : S → ℝ) (weight : D → ℝ)
    (sample : S → D → ℝ) (hlaw : rowLaw probability) (C : ℝ)
    (hbound : ∀ y, 0 < probability y → squaredNorm weight (sample y) ≤ C) :
    expectedSquare probability weight sample ≤ C := by
  unfold expectedSquare
  calc
    (∑ y, probability y * squaredNorm weight (sample y)) ≤ ∑ y, probability y*C := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : 0 < probability y
      · exact mul_le_mul_of_nonneg_left (hbound y hy) (hlaw.1 y)
      · have heq : probability y = 0 := le_antisymm (le_of_not_gt hy) (hlaw.1 y)
        simp [heq]
    _ = C := by rw [← Finset.sum_mul, hlaw.2, one_mul]

theorem checkedCenteredSquareUpper (probability : S → ℝ) (weight : D → ℝ)
    (sample : S → D → ℝ) (hw : ∀ z, 0 ≤ weight z) (y : S) :
    squaredNorm weight (centeredVector probability sample y) ≤
      2*squaredNorm weight (sample y) + 2*squaredNorm weight (vectorMean probability sample) := by
  unfold squaredNorm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  have h : (sample y z - vectorMean probability sample z)^2 ≤
      2 * (sample y z)^2 + 2 * (vectorMean probability sample z)^2 := by
    nlinarith [sq_nonneg (sample y z + vectorMean probability sample z)]
  have hm := mul_le_mul_of_nonneg_left h (hw z)
  dsimp only [centeredVector]
  linarith

def centeredEnvelope (probability : S → ℝ) (weight : D → ℝ)
    (sample : S → D → ℝ) (C : ℝ) : Prop :=
  ∀ y, 0 < probability y → squaredNorm weight (centeredVector probability sample y) ≤ 4*C

theorem checkedCenteredEnvelope (probability : S → ℝ) (weight : D → ℝ)
    (sample : S → D → ℝ) (hlaw : rowLaw probability) (hw : ∀ z, 0 ≤ weight z)
    (C : ℝ) (hbound : ∀ y, 0 < probability y → squaredNorm weight (sample y) ≤ C) :
    centeredEnvelope probability weight sample C := by
  intro y hy
  have hmean := le_trans (checkedMeanSquareUpper probability weight sample hlaw hw)
    (checkedExpectedSquareUpper probability weight sample hlaw C hbound)
  have hraw := hbound y hy
  have hc := checkedCenteredSquareUpper probability weight sample hw y
  linarith

omit [Fintype D] in
theorem checkedCenteredVectorMean (probability : S → ℝ) (sample : S → D → ℝ)
    (hlaw : rowLaw probability) (z : D) :
    (∑ y, probability y * centeredVector probability sample y z) = 0 := by
  unfold centeredVector vectorMean scalarMean
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlaw.2, one_mul, sub_self]

end

end FrontierRL.Successor.Row
namespace FrontierRL.Successor.Row

open scoped BigOperators
open FrontierRL.Successor.Center

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

def rawEntry (j y : S) (Z : ℝ) (u v : S) : ℝ :=
  indicator u j * indicator v y / Z

def meanEntry (row : S → ℝ) (j : S) (Z : ℝ) (u v : S) : ℝ :=
  scalarMean row (fun y => rawEntry j y Z u v)

def residualEntry (row : S → ℝ) (j y : S) (Z : ℝ) (u v : S) : ℝ :=
  rawEntry j y Z u v - meanEntry row j Z u v

theorem checkedMeanEntry (row : S → ℝ) (j : S) (Z : ℝ) (u v : S) :
    meanEntry row j Z u v = indicator u j * row v / Z := by
  unfold meanEntry scalarMean rawEntry indicator
  by_cases hu : u = j
  · simp [hu, div_eq_mul_inv, Finset.sum_ite_eq]
  · simp [hu]

def empiricalRow (j : S) (count : ℕ) (observations : Fin count → S)
    (v : S) : ℝ :=
  ∑ i, rawEntry j (observations i) count j v

def centeredRow (row : S → ℝ) (j : S) (count : ℕ) (v : S) : ℝ :=
  ∑ _i : Fin count, meanEntry row j count j v

def rowResidual (row : S → ℝ) (j : S) (count : ℕ) (observations : Fin count → S)
    (v : S) : ℝ :=
  ∑ i, residualEntry row j (observations i) count j v

def exactEmpiricalRow (row : S → ℝ) (j : S) (count : ℕ)
    (observations : Fin count → S) : Prop :=
  ∀ v, centeredRow row j count v = row v ∧
    rowResidual row j count observations v = empiricalRow j count observations v-row v

theorem checkedExactEmpiricalRow (row : S → ℝ) (j : S) (count : ℕ)
    (hcount : 0 < count) (observations : Fin count → S) :
    exactEmpiricalRow row j count observations := by
  intro v
  have hcenter : centeredRow row j count v = row v := by
    unfold centeredRow
    simp only [checkedMeanEntry, indicator, if_true, one_mul,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have hne : (count : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hcount
    field_simp
  refine ⟨hcenter, ?_⟩
  rw [← hcenter]
  simp [rowResidual, residualEntry, empiricalRow, centeredRow, Finset.sum_sub_distrib]

def coordinateWeight (weight : S → ℝ) (z : S × K) : ℝ := weight z.1

def forwardSample (F : S → K → ℝ) (j y : S) (Z : ℝ) (z : S × K) : ℝ :=
  indicator z.1 j * F y z.2 / Z

def adjointSample (F : S → K → ℝ) (weight : S → ℝ) (j y : S)
    (Z : ℝ) (z : S × K) : ℝ :=
  indicator z.1 y * (weight j / weight z.1) * F j z.2 / Z

omit [Fintype K] in
theorem checkedRawForwardAction (F : S → K → ℝ) (j y : S) (Z : ℝ)
    (u : S) (a : K) :
    (∑ v, rawEntry j y Z u v * F v a) = forwardSample F j y Z (u,a) := by
  unfold rawEntry forwardSample indicator
  by_cases hu : u = j
  · simp [hu, div_eq_mul_inv, Finset.sum_ite_eq']
    ring
  · simp [hu]

omit [Fintype K] in
theorem checkedRawAdjointAction (F : S → K → ℝ) (weight : S → ℝ) (j y : S)
    (Z : ℝ) (u : S) (a : K) :
    (∑ v, (weight v / weight u) * rawEntry j y Z v u * F v a) =
      adjointSample F weight j y Z (u,a) := by
  unfold rawEntry adjointSample indicator
  by_cases hu : u = y
  · simp [hu, div_eq_mul_inv, Finset.sum_ite_eq']
    ring
  · simp [hu]

omit [Fintype K] in
theorem checkedResidualForwardAction (row : S → ℝ) (F : S → K → ℝ)
    (j y : S) (Z : ℝ) (u : S) (a : K) :
    (∑ v, residualEntry row j y Z u v * F v a) =
      centeredVector row (fun z => forwardSample F j z Z) y (u,a) := by
  unfold residualEntry centeredVector vectorMean scalarMean
  simp only [sub_mul, Finset.sum_sub_distrib, checkedRawForwardAction, checkedMeanEntry]
  congr 1
  unfold forwardSample
  apply Finset.sum_congr rfl
  intro v _
  ring

omit [Fintype K] in
theorem checkedResidualAdjointAction (row : S → ℝ) (F : S → K → ℝ)
    (weight : S → ℝ) (j y : S) (Z : ℝ) (u : S) (a : K) :
    (∑ v, (weight v / weight u) * residualEntry row j y Z v u * F v a) =
      centeredVector row (fun z => adjointSample F weight j z Z) y (u,a) := by
  unfold residualEntry centeredVector vectorMean scalarMean
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, checkedRawAdjointAction, checkedMeanEntry]
  congr 1
  calc
    _ = ∑ v, if v = j then (weight j / weight u) * (row u / Z) * F j a else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = j
      · subst v
        simp [indicator]
      · simp [indicator, hv]
    _ = (weight j / weight u) * (row u / Z) * F j a := by simp
    _ = ∑ v, if v = u then row u * (weight j / weight u) * F j a / Z else 0 := by
      simp
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = u
      · subst v
        simp [adjointSample, indicator]
        ring
      · simp [adjointSample, indicator, hv, Ne.symm hv]

theorem checkedForwardRawNorm (F : S → K → ℝ) (weight : S → ℝ) (j y : S)
    (Z : ℝ) :
    squaredNorm (coordinateWeight weight) (forwardSample F j y Z) =
      weight j / Z^2 * rowSquare F y := by
  unfold squaredNorm
  rw [Fintype.sum_prod_type]
  have hfun : ∀ u : S, (∑ a : K, coordinateWeight weight (u,a) *
      (forwardSample F j y Z (u,a))^2) =
        if u=j then weight j / Z^2 * rowSquare F y else 0 := by
    intro u
    by_cases hu : u=j
    · subst u
      simp only [forwardSample, coordinateWeight, indicator, if_true, one_mul, rowSquare,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    · simp [forwardSample, coordinateWeight, indicator, hu]
  simp only [hfun, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem checkedAdjointRawNorm (F : S → K → ℝ) (weight : S → ℝ) (j y : S)
    (Z : ℝ) (hw : ∀ u, 0 < weight u) :
    squaredNorm (coordinateWeight weight) (adjointSample F weight j y Z) =
      (weight j/Z)^2 / weight y * rowSquare F j := by
  unfold squaredNorm
  rw [Fintype.sum_prod_type]
  have hfun : ∀ u : S, (∑ a : K, coordinateWeight weight (u,a) *
      (adjointSample F weight j y Z (u,a))^2) =
        if u=y then (weight j/Z)^2 / weight y * rowSquare F j else 0 := by
    intro u
    by_cases hu : u=y
    · subst u
      simp only [adjointSample, coordinateWeight, indicator, if_true, one_mul,
        rowSquare, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      field_simp [ne_of_gt (hw y)]
    · simp [adjointSample, coordinateWeight, indicator, hu]
  simp only [hfun, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end

end FrontierRL.Successor.Row
namespace FrontierRL.Successor.Row

open scoped BigOperators
open FrontierRL.Successor.Center

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

def rowDirectionSample (forward : Bool) (F : S → K → ℝ) (weight : S → ℝ)
    (j y : S) (Z : ℝ) : S × K → ℝ :=
  if forward then forwardSample F j y Z else adjointSample F weight j y Z

theorem checkedRawRowMomentBound (forward : Bool) (F : S → K → ℝ)
    (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ) (L radius : ℝ)
    (hbudget : edgeBudget P weight counts L)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u)
    (hF : ∀ u, rowSquare F u ≤ radius^2)
    (j y : S) (hy : 0 < P j y) :
    squaredNorm (coordinateWeight weight)
      (rowDirectionSample forward F weight j y (counts j)) ≤
        L*(weight j/(counts j : ℝ))*radius^2 := by
  have hZ : 0 < (counts j : ℝ) := by exact_mod_cast hcounts j
  have hwj := hw j
  have hwy := hw y
  have hc : 0 ≤ weight j/(counts j : ℝ) := by positivity
  obtain ⟨hcount,hedge⟩ := checkedEdgeRatios P weight counts L hbudget hw hcounts j y hy
  have hL : 0 ≤ L := le_trans (by positivity : 0 ≤ 1/(counts j : ℝ)) hcount
  cases forward
  · change squaredNorm (coordinateWeight weight) (adjointSample F weight j y _) ≤ _
    rw [checkedAdjointRawNorm F weight j y _ hw]
    calc
      (weight j/(counts j : ℝ))^2 / weight y * rowSquare F j =
          (weight j/(counts j : ℝ)) *
            ((weight j/(counts j : ℝ))/weight y) * rowSquare F j := by ring
      _ ≤ (weight j/(counts j : ℝ)) * L * rowSquare F j := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((div_le_iff₀ hwy).2 hedge) hc)
          (checkedRowSquareNonneg F j)
      _ ≤ (weight j/(counts j : ℝ))*L*radius^2 :=
        mul_le_mul_of_nonneg_left (hF j) (mul_nonneg hc hL)
      _ = _ := by ring
  · change squaredNorm (coordinateWeight weight) (forwardSample F j y _) ≤ _
    rw [checkedForwardRawNorm F weight j y]
    calc
      weight j/(counts j : ℝ)^2 * rowSquare F y =
          (weight j/(counts j : ℝ)) * (1/(counts j : ℝ)) * rowSquare F y := by ring
      _ ≤ (weight j/(counts j : ℝ))*L*rowSquare F y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount hc)
          (checkedRowSquareNonneg F y)
      _ ≤ (weight j/(counts j : ℝ))*L*radius^2 :=
        mul_le_mul_of_nonneg_left (hF y) (mul_nonneg hc hL)
      _ = _ := by ring

def rowEnvelope (forward : Bool) (F : S → K → ℝ) (P : S → S → ℝ)
    (weight : S → ℝ) (counts : S → ℕ) (L radius : ℝ) (j : S) : Prop :=
  centeredEnvelope (P j) (coordinateWeight weight)
    (fun y => rowDirectionSample forward F weight j y (counts j))
    (L^2*weight j*radius^2)

theorem checkedRowEnvelope (forward : Bool) (F : S → K → ℝ)
    (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ) (L radius : ℝ)
    (hrows : ∀ x, rowLaw (P x)) (hbudget : edgeBudget P weight counts L)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u)
    (hL : 0 ≤ L) (hF : ∀ u, rowSquare F u ≤ radius^2) (j : S) :
    rowEnvelope forward F P weight counts L radius j := by
  unfold rowEnvelope
  apply checkedCenteredEnvelope (P j) (coordinateWeight weight) _ (hrows j)
    (fun z => le_of_lt (hw z.1))
  intro y hy
  have hcount := (checkedEdgeRatios P weight counts L hbudget hw hcounts j y hy).1
  calc
    _ ≤ L*(weight j/(counts j : ℝ))*radius^2 :=
      checkedRawRowMomentBound forward F P weight counts L radius hbudget hw hcounts hF j y hy
    _ = L*(weight j*(1/(counts j : ℝ)))*radius^2 := by ring
    _ ≤ L*(weight j*L)*radius^2 := by
      gcongr
      exact le_of_lt (hw j)
    _ = _ := by ring

def totalRowMoment (forward : Bool) (F : S → K → ℝ) (P : S → S → ℝ)
    (weight : S → ℝ) (counts : S → ℕ) (j : S) : ℝ :=
  ∑ _i : Fin (counts j), expectedSquare (P j) (coordinateWeight weight)
    (centeredVector (P j) (fun y => rowDirectionSample forward F weight j y (counts j)))

theorem checkedTotalRowMoment (forward : Bool) (F : S → K → ℝ)
    (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ) (L radius : ℝ)
    (hrows : ∀ x, rowLaw (P x)) (hbudget : edgeBudget P weight counts L)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u)
    (hF : ∀ u, rowSquare F u ≤ radius^2) (j : S) :
    totalRowMoment forward F P weight counts j ≤ L*weight j*radius^2 := by
  let sample := fun y => rowDirectionSample forward F weight j y (counts j)
  have hbound : expectedSquare (P j) (coordinateWeight weight)
      (centeredVector (P j) sample) ≤ L*(weight j/(counts j : ℝ))*radius^2 :=
    le_trans (checkedVarianceUpper _ _ _ (hrows j) (fun z => le_of_lt (hw z.1)))
      (checkedExpectedSquareUpper _ _ sample (hrows j) _ (fun y hy =>
        checkedRawRowMomentBound forward F P weight counts L radius hbudget hw hcounts hF j y hy))
  unfold totalRowMoment
  change (∑ _i : Fin (counts j), expectedSquare (P j) (coordinateWeight weight)
      (centeredVector (P j) sample)) ≤ _
  calc
    _ ≤ ∑ _i : Fin (counts j), L*(weight j/(counts j : ℝ))*radius^2 := by
      exact Finset.sum_le_sum (fun _ _ => hbound)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have hne : (counts j : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hcounts j)
      field_simp

end

end FrontierRL.Successor.Row
namespace FrontierRL.Successor.Row

open scoped BigOperators
open FrontierRL.Successor.Center

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

def rawCoefficient (weight : S → ℝ) (counts : S → ℕ) (x y : S) : ℝ :=
  Real.sqrt (weight x / weight y) / (counts x : ℝ)

omit [Fintype S] [DecidableEq S] in
theorem checkedRawCoefficientSquare (weight : S → ℝ) (counts : S → ℕ)
    (hw : ∀ u, 0 < weight u) (x y : S) :
    (rawCoefficient weight counts x y)^2 =
      (weight x / ((counts x : ℝ)*weight y)) * (1/(counts x : ℝ)) := by
  unfold rawCoefficient
  rw [div_pow, Real.sq_sqrt (div_nonneg (le_of_lt (hw x)) (le_of_lt (hw y)))]
  ring

omit [Fintype S] [DecidableEq S] in
theorem checkedRawCoefficientEnvelope (P : S → S → ℝ) (weight : S → ℝ)
    (counts : S → ℕ) (L : ℝ) (hbudget : edgeBudget P weight counts L)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u)
    (x y : S) (hp : 0 < P x y) : (rawCoefficient weight counts x y)^2 ≤ L^2 := by
  have hZ : 0 < (counts x : ℝ) := by exact_mod_cast hcounts x
  have hwx := hw x
  have hwy := hw y
  obtain ⟨hcount,hedge⟩ := checkedEdgeRatios P weight counts L hbudget hw hcounts x y hp
  have hratio : weight x / ((counts x : ℝ)*weight y) ≤ L := by
    rw [← div_div]
    exact (div_le_iff₀ hwy).2 hedge
  have hL : 0 ≤ L := le_trans (by positivity : 0 ≤ 1/(counts x : ℝ)) hcount
  rw [checkedRawCoefficientSquare weight counts hw]
  exact (mul_le_mul hratio hcount (by positivity) hL).trans_eq (by ring)

def conjugatedEntry (weight : S → ℝ) (counts : S → ℕ) (x y u v : S) : ℝ :=
  indicator u x * indicator v y * rawCoefficient weight counts x y

def leftDiagonal (weight : S → ℝ) (counts : S → ℕ) (x y u v : S) : ℝ :=
  indicator u x * indicator v x * (rawCoefficient weight counts x y)^2

def rightDiagonal (weight : S → ℝ) (counts : S → ℕ) (x y u v : S) : ℝ :=
  indicator u y * indicator v y * (rawCoefficient weight counts x y)^2

theorem checkedLeftDiagonal (weight : S → ℝ) (counts : S → ℕ) (x y u v : S) :
    (∑ t, conjugatedEntry weight counts x y u t *
      conjugatedEntry weight counts x y v t) = leftDiagonal weight counts x y u v := by
  unfold conjugatedEntry leftDiagonal indicator
  by_cases hu : u = x <;> by_cases hv : v = x <;> simp [hu,hv,Finset.sum_ite_eq',pow_two]

theorem checkedRightDiagonal (weight : S → ℝ) (counts : S → ℕ) (x y u v : S) :
    (∑ t, conjugatedEntry weight counts x y t u *
      conjugatedEntry weight counts x y t v) = rightDiagonal weight counts x y u v := by
  unfold conjugatedEntry rightDiagonal indicator
  by_cases hu : u = y <;> by_cases hv : v = y <;> simp [hu,hv,Finset.sum_ite_eq',pow_two]

def leftVariance (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ) (x : S) : ℝ :=
  ∑ y, P x y * (weight x / ((counts x : ℝ)*weight y))

def rightVariance (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ) (y : S) : ℝ :=
  ∑ x, P x y * (weight x / ((counts x : ℝ)*weight y))

omit [DecidableEq S] in
theorem checkedLeftVarianceBound (P : S → S → ℝ) (weight : S → ℝ)
    (counts : S → ℕ) (L : ℝ) (hbudget : edgeBudget P weight counts L)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u)
    (hrows : ∀ u, rowLaw (P u)) (x : S) : leftVariance P weight counts x ≤ L := by
  unfold leftVariance
  calc
    _ ≤ ∑ y, P x y * L := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : 0 < P x y
      · have hedge := (checkedEdgeRatios P weight counts L hbudget hw hcounts x y hy).2
        apply mul_le_mul_of_nonneg_left _ ((hrows x).1 y)
        rw [← div_div]
        exact (div_le_iff₀ (hw y)).2 hedge
      · have heq := le_antisymm (le_of_not_gt hy) ((hrows x).1 y)
        simp [heq]
    _ = L := by rw [← Finset.sum_mul, (hrows x).2, one_mul]

omit [DecidableEq S] in
theorem checkedRightVarianceBound (P : S → S → ℝ) (weight : S → ℝ)
    (counts : S → ℕ) (L : ℝ) (hbudget : edgeBudget P weight counts L)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u)
    (hrows : ∀ u, rowLaw (P u)) (y : S)
    (hstationary : (∑ x, weight x * P x y) = weight y) :
    rightVariance P weight counts y ≤ L := by
  unfold rightVariance
  calc
    _ ≤ ∑ x, (L / weight y) * (weight x * P x y) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : 0 < P x y
      · have hcount := (checkedEdgeRatios P weight counts L hbudget hw hcounts x y hx).1
        calc
          _ = (P x y * (weight x / weight y)) * (1/(counts x : ℝ)) := by ring
          _ ≤ (P x y * (weight x / weight y)) * L := by
            exact mul_le_mul_of_nonneg_left hcount
              (mul_nonneg ((hrows x).1 y) (div_nonneg (le_of_lt (hw x)) (le_of_lt (hw y))))
          _ = _ := by ring
      · have heq := le_antisymm (le_of_not_gt hx) ((hrows x).1 y)
        simp [heq]
    _ = _ := by
      rw [← Finset.mul_sum, hstationary]
      field_simp [ne_of_gt (hw y)]

omit [Fintype S] [DecidableEq S] in
theorem checkedSampleCountVariance (weight : S → ℝ) (counts : S → ℕ)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u) (x y : S) :
    (counts x : ℝ) * (rawCoefficient weight counts x y)^2 =
      weight x / ((counts x : ℝ) * weight y) := by
  rw [checkedRawCoefficientSquare weight counts hw]
  have hne : (counts x : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hcounts x)
  field_simp

def allLeftGram (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ)
    (u v : S) : ℝ :=
  ∑ x, (counts x : ℝ) * ∑ y, P x y * leftDiagonal weight counts x y u v

def allRightGram (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ)
    (u v : S) : ℝ :=
  ∑ x, (counts x : ℝ) * ∑ y, P x y * rightDiagonal weight counts x y u v

theorem checkedAllLeftGram (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u) (u v : S) :
    allLeftGram P weight counts u v = if u = v then leftVariance P weight counts u else 0 := by
  unfold allLeftGram leftDiagonal indicator
  have hfun : ∀ x : S, (counts x : ℝ) *
      (∑ y, P x y * ((if u=x then 1 else 0) * (if v=x then 1 else 0) *
        (rawCoefficient weight counts x y)^2)) =
      if u=x then (if v=x then leftVariance P weight counts x else 0) else 0 := by
    intro x
    by_cases hu : u = x <;> by_cases hv : v = x <;> simp [hu,hv,leftVariance,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← checkedSampleCountVariance weight counts hw hcounts x y]
    ring
  simp only [hfun, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : u = v
  · simp [h]
  · simp [h, Ne.symm h]

theorem checkedAllRightGram (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u) (u v : S) :
    allRightGram P weight counts u v = if u = v then rightVariance P weight counts u else 0 := by
  unfold allRightGram rightDiagonal indicator rightVariance
  by_cases huv : u = v
  · subst v
    simp only [if_true]
    apply Finset.sum_congr rfl
    intro x _
    have hy : (∑ y, P x y * ((if u = y then 1 else 0) *
        (if u = y then 1 else 0) * (rawCoefficient weight counts x y)^2)) =
        P x u * (rawCoefficient weight counts x u)^2 := by
      calc
        _ = ∑ y, if u = y then P x y * (rawCoefficient weight counts x y)^2 else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases h : u=y <;> simp [h]
        _ = _ := by simp
    rw [hy, ← checkedSampleCountVariance weight counts hw hcounts x u]
    ring
  · simp only [huv, if_false]
    apply Finset.sum_eq_zero
    intro x _
    have hsum : (∑ y, P x y * ((if u = y then 1 else 0) *
        (if v = y then 1 else 0) * (rawCoefficient weight counts x y)^2)) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : u = y
      · subst y
        simp [Ne.symm huv]
      · simp [hy]
    rw [hsum, mul_zero]

end

end FrontierRL.Successor.Row
namespace FrontierRL.Successor.Row

open scoped BigOperators
open FrontierRL.Successor.Center

noncomputable section

variable {S : Type*} [Fintype S]

def massCoefficient (weight : S → ℝ) (counts : S → ℕ) (x j : S) : ℝ :=
  weight x / ((counts x : ℝ)*weight j)

def massResidual (weight : S → ℝ) (counts : S → ℕ) (x j : S) (p : ℝ) (b : Bool) : ℝ :=
  massCoefficient weight counts x j * (bit b-p)

def massMoment (weight : S → ℝ) (counts : S → ℕ) (x j : S) (p : ℝ) : ℝ :=
  ∑ b : Bool, bernoulliMass p b * (massResidual weight counts x j p b)^2

omit [Fintype S] in
theorem checkedMassMean (weight : S → ℝ) (counts : S → ℕ) (x j : S) (p : ℝ) :
    (∑ b : Bool, bernoulliMass p b * massResidual weight counts x j p b) = 0 := by
  calc
    _ = massCoefficient weight counts x j *
        (∑ b : Bool, bernoulliMass p b * (bit b-p)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      unfold massResidual
      ring
    _ = 0 := by rw [checkedCenteredBernoulliMean p, mul_zero]

omit [Fintype S] in
theorem checkedMassMoment (weight : S → ℝ) (counts : S → ℕ) (x j : S) (p : ℝ) :
    massMoment weight counts x j p = (massCoefficient weight counts x j)^2 * (p*(1-p)) := by
  unfold massMoment
  calc
    _ = (massCoefficient weight counts x j)^2 *
        (∑ b : Bool, bernoulliMass p b * (bit b-p)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      unfold massResidual
      ring
    _ = _ := by rw [checkedCenteredBernoulliMoment p]

omit [Fintype S] in
theorem checkedMassCoefficientBound (P : S → S → ℝ) (weight : S → ℝ)
    (counts : S → ℕ) (L : ℝ) (hbudget : edgeBudget P weight counts L)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u)
    (x j : S) (hp : 0 < P x j) : massCoefficient weight counts x j ≤ L := by
  unfold massCoefficient
  rw [← div_div]
  exact (div_le_iff₀ (hw j)).2
    (checkedEdgeRatios P weight counts L hbudget hw hcounts x j hp).2

def massEnvelope (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ) (L : ℝ) : Prop :=
  ∀ x j b, 0 < bernoulliMass (P x j) b →
    (massResidual weight counts x j (P x j) b)^2 ≤ L^2

theorem checkedMassEnvelope (P : S → S → ℝ) (weight : S → ℝ)
    (counts : S → ℕ) (L : ℝ) (hbudget : edgeBudget P weight counts L)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u)
    (hrows : ∀ u, rowLaw (P u)) : massEnvelope P weight counts L := by
  intro x j b hb
  have hp0 := (hrows x).1 j
  have hp1 := checkedRowAtMostOne (P x) (hrows x) j
  by_cases hpzero : P x j = 0
  · cases b
    · simp [massResidual, hpzero, bit, sq_nonneg]
    · simp [bernoulliMass, hpzero] at hb
  · have hp := lt_of_le_of_ne hp0 (Ne.symm hpzero)
    have hc := checkedMassCoefficientBound P weight counts L hbudget hw hcounts x j hp
    have hZ : 0 < (counts x : ℝ) := by exact_mod_cast hcounts x
    have hwx := hw x
    have hwj := hw j
    have hcn : 0 ≤ massCoefficient weight counts x j := by unfold massCoefficient; positivity
    have hL : 0 ≤ L := le_trans hcn hc
    have hsq := checkedCenteredBitSquare (P x j) b hp0 hp1
    unfold massResidual
    rw [mul_pow]
    calc
      _ ≤ (massCoefficient weight counts x j)^2 * 1 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ ≤ L^2 := by
        rw [mul_one]
        exact (sq_le_sq₀ hcn hL).2 hc

def totalMassVariance (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ) (j : S) : ℝ :=
  ∑ x, (counts x : ℝ) * massMoment weight counts x j (P x j)

theorem checkedTotalMassVariance (P : S → S → ℝ) (weight : S → ℝ)
    (counts : S → ℕ) (L : ℝ) (hbudget : edgeBudget P weight counts L)
    (hw : ∀ u, 0 < weight u) (hcounts : ∀ u, 0 < counts u)
    (hrows : ∀ u, rowLaw (P u)) (j : S)
    (hstationary : (∑ x, weight x * P x j) = weight j) :
    totalMassVariance P weight counts j ≤ L := by
  unfold totalMassVariance
  calc
    _ ≤ ∑ x, (L / weight j) * (weight x * P x j) := by
      apply Finset.sum_le_sum
      intro x _
      have hp0 := (hrows x).1 j
      by_cases hpzero : P x j = 0
      · simp [checkedMassMoment, hpzero]
      · have hp := lt_of_le_of_ne hp0 (Ne.symm hpzero)
        have hc := checkedMassCoefficientBound P weight counts L hbudget hw hcounts x j hp
        have hZ : 0 < (counts x : ℝ) := by exact_mod_cast hcounts x
        have hwx := hw x
        have hwj := hw j
        have hcn : 0 ≤ massCoefficient weight counts x j := by unfold massCoefficient; positivity
        rw [checkedMassMoment]
        apply le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (show P x j*(1-P x j) ≤ P x j by nlinarith [sq_nonneg (P x j)])
            (sq_nonneg (massCoefficient weight counts x j))) (le_of_lt hZ))
        have hcoef : (massCoefficient weight counts x j)^2 ≤
            L * massCoefficient weight counts x j := by
          simpa only [pow_two] using mul_le_mul_of_nonneg_right hc hcn
        calc
          _ ≤ (counts x : ℝ) * ((L * massCoefficient weight counts x j) * P x j) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hp0) (le_of_lt hZ)
          _ = _ := by
            unfold massCoefficient
            field_simp [ne_of_gt hZ, ne_of_gt hwj]
    _ = L := by
      rw [← Finset.mul_sum, hstationary]
      field_simp [ne_of_gt (hw j)]

end

end FrontierRL.Successor.Row

namespace FrontierRL.Successor.Clip

variable {ι V W : Type*} [Fintype ι]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]

noncomputable def normalizedAt (t : ℝ) (F : ι → V) : ι → V :=
  fun i => min t (‖F i‖)⁻¹ • F i

noncomputable def clipArray (b : ℝ) (F : ι → V) : ι → V :=
  b • normalizedAt b⁻¹ F

noncomputable def reciprocalKnots (F : ι → V) : Finset ℝ :=
  insert 0 (Finset.univ.image fun i => (‖F i‖)⁻¹)

noncomputable def positiveRadii (F : ι → V) : Finset ℝ :=
  (Finset.univ.image fun i => ‖F i‖).filter (fun b => 0 < b)

def uniformClipping (E : (ι → V) →ₗ[ℝ] W) (F : ι → V) (K : ℝ) : Prop :=
  0 ≤ K →
  (∀ i, 0 < ‖F i‖ → ‖E (clipArray ‖F i‖ F)‖ ≤ K * ‖F i‖) →
  ∀ b, 0 ≤ b → ‖E (clipArray b F)‖ ≤ K * b

omit [Fintype ι] in
private theorem normalized_zero (F : ι → V) : normalizedAt 0 F = 0 := by
  funext i
  simp [normalizedAt]

omit [NormedSpace ℝ V] in
private theorem knot_mem (F : ι → V) (i : ι) :
    (‖F i‖)⁻¹ ∈ reciprocalKnots F := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

private theorem bound_normalized (E : (ι → V) →ₗ[ℝ] W) (F : ι → V) (K : ℝ)
    (hknots : ∀ x ∈ reciprocalKnots F, ‖E (normalizedAt x F)‖ ≤ K)
    (t : ℝ) (ht : 0 ≤ t) : ‖E (normalizedAt t F)‖ ≤ K := by
  classical
  let knots := reciprocalKnots F
  let lows := knots.filter (fun x => x ≤ t)
  have hlow : lows.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp [knots, reciprocalKnots], ht⟩⟩
  let lo := lows.max' hlow
  have hlo : lo ∈ lows := Finset.max'_mem _ _
  have hloK : lo ∈ knots := (Finset.mem_filter.mp hlo).1
  have hlole : lo ≤ t := (Finset.mem_filter.mp hlo).2
  have hlo_max : ∀ x ∈ knots, x ≤ t → x ≤ lo := by
    intro x hx hxt
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hx, hxt⟩)
  let highs := knots.filter (fun x => t ≤ x)
  by_cases hhigh : highs.Nonempty
  · let hi := highs.min' hhigh
    have hhi : hi ∈ highs := Finset.min'_mem _ _
    have hhiK : hi ∈ knots := (Finset.mem_filter.mp hhi).1
    have hhile : t ≤ hi := (Finset.mem_filter.mp hhi).2
    have hhi_min : ∀ x ∈ knots, t ≤ x → hi ≤ x := by
      intro x hx htx
      exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx, htx⟩)
    by_cases heq : lo = hi
    · have htlo : t = lo := le_antisymm (heq ▸ hhile) hlole
      rw [htlo]
      exact hknots lo hloK
    · have hspan : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (hlole.trans hhile) heq)
      let left : ℝ := (hi - t) / (hi - lo)
      let right : ℝ := (t - lo) / (hi - lo)
      have hleft : 0 ≤ left := div_nonneg (sub_nonneg.mpr hhile) hspan.le
      have hright : 0 ≤ right := div_nonneg (sub_nonneg.mpr hlole) hspan.le
      have hsum : left + right = 1 := by
        dsimp [left, right]
        field_simp [hspan.ne']
        ring
      have hmean : left * lo + right * hi = t := by
        dsimp [left, right]
        field_simp [hspan.ne']
        ring
      have harray : normalizedAt t F = left • normalizedAt lo F + right • normalizedAt hi F := by
        funext i
        change (min t (‖F i‖)⁻¹) • F i =
          left • ((min lo (‖F i‖)⁻¹) • F i) + right • ((min hi (‖F i‖)⁻¹) • F i)
        rw [smul_smul, smul_smul, ← add_smul]
        apply congrArg (fun a : ℝ => a • F i)
        have hm : (‖F i‖)⁻¹ ∈ knots := knot_mem F i
        by_cases hlt : (‖F i‖)⁻¹ ≤ t
        · have hl : (‖F i‖)⁻¹ ≤ lo := hlo_max _ hm hlt
          rw [min_eq_right hlt, min_eq_right hl, min_eq_right (hlt.trans hhile)]
          rw [← add_mul, hsum, one_mul]
        · have hgt : t ≤ (‖F i‖)⁻¹ := le_of_not_ge hlt
          have hh : hi ≤ (‖F i‖)⁻¹ := hhi_min _ hm hgt
          rw [min_eq_left hgt, min_eq_left (hlole.trans hgt), min_eq_left hh, hmean]
      rw [harray, map_add, map_smul, map_smul]
      calc
        ‖left • E (normalizedAt lo F) + right • E (normalizedAt hi F)‖
            ≤ ‖left • E (normalizedAt lo F)‖ + ‖right • E (normalizedAt hi F)‖ := norm_add_le _ _
        _ = left * ‖E (normalizedAt lo F)‖ + right * ‖E (normalizedAt hi F)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hleft,
            abs_of_nonneg hright]
        _ ≤ left * K + right * K := add_le_add
          (mul_le_mul_of_nonneg_left (hknots lo hloK) hleft)
          (mul_le_mul_of_nonneg_left (hknots hi hhiK) hright)
        _ = K := by rw [← add_mul, hsum, one_mul]
  · have harray : normalizedAt t F = normalizedAt lo F := by
      funext i
      have hm : (‖F i‖)⁻¹ ∈ knots := knot_mem F i
      have hlt : (‖F i‖)⁻¹ ≤ t := by
        by_contra h
        exact hhigh ⟨(‖F i‖)⁻¹, Finset.mem_filter.mpr ⟨hm, le_of_not_ge h⟩⟩
      have hl := hlo_max _ hm hlt
      simp only [normalizedAt, min_eq_right hlt, min_eq_right hl]
    rw [harray]
    exact hknots lo hloK

theorem checkedUniformClipping (E : (ι → V) →ₗ[ℝ] W) (F : ι → V) (K : ℝ) :
    uniformClipping E F K := by
  intro hK h b hb
  classical
  have hknots : ∀ x ∈ reciprocalKnots F, ‖E (normalizedAt x F)‖ ≤ K := by
    intro x hx
    by_cases hz : x = 0
    · rw [hz, normalized_zero, map_zero, norm_zero]
      exact hK
    · have hm : x ∈ Finset.univ.image (fun i => (‖F i‖)⁻¹) :=
        (Finset.mem_insert.mp hx).resolve_left hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
      have hn : 0 < ‖F j‖ := lt_of_le_of_ne (norm_nonneg _) (by
        intro heq
        exact hz (by simp [← heq]))
      have hh := h j hn
      rw [clipArray, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hn] at hh
      exact le_of_mul_le_mul_left (by simpa [mul_comm] using hh) hn
  have ht := bound_normalized E F K hknots b⁻¹ (inv_nonneg.mpr hb)
  rw [clipArray, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  exact (mul_le_mul_of_nonneg_left ht hb).trans_eq (mul_comm b K)

def finiteRadiusUnion (E : (ι → V) →ₗ[ℝ] W) (F : ι → V) (K : ℝ) : Prop :=
  (positiveRadii F).card ≤ Fintype.card ι ∧
  (0 ≤ K → (∀ b ∈ positiveRadii F, ‖E (clipArray b F)‖ ≤ K * b) →
    ∀ b, 0 ≤ b → ‖E (clipArray b F)‖ ≤ K * b)

theorem checkedFiniteRadiusUnion (E : (ι → V) →ₗ[ℝ] W) (F : ι → V) (K : ℝ) :
    finiteRadiusUnion E F K := by
  classical
  constructor
  · unfold positiveRadii
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq Finset.card_univ)
  · intro hK h
    apply checkedUniformClipping E F K hK
    intro i hi
    apply h
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩

omit [NormedSpace ℝ V] in
theorem checkedPositiveRadiusMembership (F : ι → V) (b : ℝ) :
    b ∈ positiveRadii F ↔ 0 < b ∧ ∃ i, ‖F i‖ = b := by
  classical
  simp [positiveRadii, and_comm]

def normalizedRadiusUnion (E : (ι → V) →ₗ[ℝ] W) (F : ι → V) (K : ℝ) : Prop :=
  0 ≤ K → (∀ b ∈ positiveRadii F, ‖E (normalizedAt b⁻¹ F)‖ ≤ K) →
  ∀ b, 0 ≤ b → ‖E (normalizedAt b⁻¹ F)‖ ≤ K

theorem checkedNormalizedRadiusUnion (E : (ι → V) →ₗ[ℝ] W) (F : ι → V) (K : ℝ) :
    normalizedRadiusUnion E F K := by
  intro hK hk b hb
  have hpos : ∀ a ∈ positiveRadii F, ‖E (clipArray a F)‖ ≤ K * a := by
    intro a ha
    have ha0 := ((checkedPositiveRadiusMembership F a).mp ha).1.le
    rw [clipArray, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
    exact (mul_le_mul_of_nonneg_left (hk a ha) ha0).trans_eq (mul_comm a K)
  by_cases hzero : b = 0
  · rw [hzero, inv_zero, normalized_zero, map_zero, norm_zero]
    exact hK
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hzero)
    have h := (checkedFiniteRadiusUnion E F K).2 hK hpos b hb
    rw [clipArray, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb] at h
    exact le_of_mul_le_mul_left (by simpa [mul_comm] using h) hbpos

omit [Fintype ι] in
theorem checkedNormalizedIdentity (F : ι → V) (b : ℝ) (hb : 0 < b) :
    b⁻¹ • clipArray b F = normalizedAt b⁻¹ F := by
  rw [clipArray, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]

def transformCompatibility (T : V →ₗ[ℝ] W) (F : ι → V) (b : ℝ) : Prop :=
  (∀ v, ‖T v‖ = ‖v‖) →
  clipArray b (fun i => T (F i)) = fun i => T (clipArray b F i)

omit [Fintype ι] in
theorem checkedTransformCompatibility (T : V →ₗ[ℝ] W) (F : ι → V) (b : ℝ) :
    transformCompatibility T F b := by
  intro hT
  funext i
  change b • (min b⁻¹ (‖T (F i)‖)⁻¹ • T (F i)) =
    T (b • (min b⁻¹ (‖F i‖)⁻¹ • F i))
  rw [hT, map_smul, map_smul]

end FrontierRL.Successor.Clip

namespace FrontierRL.Successor.Clip

open scoped InnerProductSpace

variable {ι V W : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]

noncomputable def clipPoint (b : ℝ) (v : V) : V :=
  (b * min b⁻¹ (‖v‖)⁻¹) • v

theorem clipArray_apply (b : ℝ) (F : ι → V) (i : ι) :
    clipArray b F i = clipPoint b (F i) := by
  change b • (min b⁻¹ (‖F i‖)⁻¹ • F i) = _
  rw [smul_smul, clipPoint]

private theorem clip_inside {b : ℝ} {v : V} (hv : ‖v‖ ≤ b) :
    clipPoint b v = v := by
  by_cases hz : v = 0
  · simp [hz, clipPoint]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hz
    have hp : 0 < b := hn.trans_le hv
    have hmin : b⁻¹ ≤ (‖v‖)⁻¹ := (inv_le_inv₀ hp hn).mpr hv
    rw [clipPoint, min_eq_left hmin, mul_inv_cancel₀ hp.ne', one_smul]

private theorem clip_outside {b : ℝ} {v : V} (hb : 0 ≤ b) (hv : b < ‖v‖) :
    clipPoint b v = (b / ‖v‖) • v := by
  by_cases hz : b = 0
  · simp [hz, clipPoint]
  · have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
    have hn : 0 < ‖v‖ := hp.trans hv
    have hmin : (‖v‖)⁻¹ ≤ b⁻¹ := (inv_le_inv₀ hn hp).mpr hv.le
    rw [clipPoint, min_eq_right hmin, div_eq_mul_inv]

def rowProjection (b : ℝ) (v : V) : Prop :=
  0 ≤ b →
  (‖v‖ ≤ b → clipPoint b v = v) ∧
  (b < ‖v‖ → clipPoint b v = (b / ‖v‖) • v) ∧
  ‖clipPoint b v‖ ≤ b

theorem checkedRowProjection (b : ℝ) (v : V) : rowProjection b v := by
  intro hb
  refine ⟨clip_inside, clip_outside hb, ?_⟩
  by_cases hv : ‖v‖ ≤ b
  · rw [clip_inside hv]
    exact hv
  · have ho : b < ‖v‖ := lt_of_not_ge hv
    have hn : 0 < ‖v‖ := hb.trans_lt ho
    rw [clip_outside hb ho, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hb hn.le), div_mul_cancel₀ b hn.ne']

def rowNonexpansive (b : ℝ) (x y : V) : Prop :=
  0 ≤ b → ‖x‖ ≤ b → ‖x - clipPoint b y‖ ≤ ‖x - y‖

theorem checkedRowNonexpansive (b : ℝ) (x y : V) : rowNonexpansive b x y := by
  intro hb hx
  by_cases hy : ‖y‖ ≤ b
  · rw [clip_inside hy]
  · have ho : b < ‖y‖ := lt_of_not_ge hy
    have hn : 0 < ‖y‖ := hb.trans_lt ho
    let alpha : ℝ := b / ‖y‖
    have hα0 : 0 ≤ alpha := div_nonneg hb hn.le
    have hα1 : alpha ≤ 1 := (div_le_iff₀ hn).mpr (by simpa using ho.le)
    have hαy : alpha * ‖y‖ = b := div_mul_cancel₀ b hn.ne'
    have hxy : ⟪x, y⟫_ℝ ≤ alpha * ‖y‖ ^ 2 := calc
      ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm _ _
      _ ≤ b * ‖y‖ := mul_le_mul_of_nonneg_right hx hn.le
      _ = alpha * ‖y‖ ^ 2 := by rw [pow_two, ← mul_assoc, hαy]
    have hbracket : 0 ≤ (1 + alpha) * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ := by
      have hp := mul_nonneg (sub_nonneg.mpr hα1) (sq_nonneg ‖y‖)
      nlinarith
    have hproduct := mul_nonneg (sub_nonneg.mpr hα1) hbracket
    rw [clip_outside hb ho]
    change ‖x - alpha • y‖ ≤ ‖x - y‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hα0, real_inner_smul_right]
    nlinarith

variable [Fintype ι]

noncomputable def weightedArrayNorm (weight : ι → ℝ) (F : ι → V) : ℝ :=
  Real.sqrt (∑ i, weight i * ‖F i‖ ^ 2)

def weightedNonexpansive (weight : ι → ℝ) (b : ℝ) (F G : ι → V) : Prop :=
  (∀ i, 0 ≤ weight i) → 0 ≤ b → (∀ i, ‖F i‖ ≤ b) →
  weightedArrayNorm weight (F - clipArray b G) ≤ weightedArrayNorm weight (F - G)

theorem checkedWeightedNonexpansive (weight : ι → ℝ) (b : ℝ) (F G : ι → V) :
    weightedNonexpansive weight b F G := by
  intro hw hb hF
  unfold weightedArrayNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply, Pi.sub_apply, clipArray_apply]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  exact checkedRowNonexpansive b (F i) (G i) hb (hF i)

def weightedTransformedNonexpansive (T : V →ₗ[ℝ] V) (weight : ι → ℝ) (b : ℝ)
    (F G : ι → V) : Prop :=
  (∀ v, ‖T v‖ = ‖v‖) → (∀ i, 0 ≤ weight i) → 0 ≤ b → (∀ i, ‖F i‖ ≤ b) →
  weightedArrayNorm weight (F - fun i => T (clipArray b G i)) ≤
  weightedArrayNorm weight (F - fun i => T (G i))

theorem checkedWeightedTransformedNonexpansive (T : V →ₗ[ℝ] V) (weight : ι → ℝ) (b : ℝ)
    (F G : ι → V) : weightedTransformedNonexpansive T weight b F G := by
  intro hT hw hb hF
  rw [← checkedTransformCompatibility T G b hT]
  exact checkedWeightedNonexpansive weight b F (fun i => T (G i)) hw hb hF

end FrontierRL.Successor.Clip

namespace FrontierRL.Successor.Resolvent

open scoped BigOperators

section Algebra

variable {R : Type*} [Ring R]

def shifted (x rx : R) (i : ℕ) : R := x ^ i * rx

def powerTelescope : Prop :=
  ∀ (x y : R) (i : ℕ), x ^ i - y ^ i =
    ∑ j ∈ Finset.range i, y ^ j * (x - y) * x ^ (i - 1 - j)

theorem checkedPowerTelescope : powerTelescope (R := R) := by
  intro x y i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ']
    have hTerm (j : ℕ) :
        y ^ (j + 1) * (x - y) * x ^ (i - (j + 1)) =
          y * (y ^ j * (x - y) * x ^ (i - 1 - j)) := by
      have hIndex : i - (j + 1) = i - 1 - j := by omega
      rw [hIndex, pow_succ']
      noncomm_ring
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel, hTerm]
    rw [← Finset.mul_sum, ← ih, pow_succ', pow_succ']
    noncomm_ring

def resolventDifference : Prop :=
  ∀ (x y rx ry g : R), (1 - g * x) * rx = 1 → ry * (1 - g * y) = 1 →
    rx - ry = ry * g * (x - y) * rx

theorem checkedResolventDifference : resolventDifference (R := R) := by
  intro x y rx ry g hx hy
  calc
    rx - ry = (ry * (1 - g * y)) * rx - ry * ((1 - g * x) * rx) := by
      rw [hy, hx, one_mul, mul_one]
    _ = ry * g * (x - y) * rx := by noncomm_ring

def shiftedDifference : Prop :=
  ∀ (x y rx ry g : R) (i : ℕ), (1 - g * x) * rx = 1 → ry * (1 - g * y) = 1 →
    shifted x rx i - shifted y ry i =
      y ^ i * ry * g * ((x - y) * rx) +
        ∑ j ∈ Finset.range i, y ^ j * (x - y) * shifted x rx (i - 1 - j)

theorem checkedShiftedDifference : shiftedDifference (R := R) := by
  intro x y rx ry g i hx hy
  have hResolvent := checkedResolventDifference x y rx ry g hx hy
  have hPower := checkedPowerTelescope x y i
  unfold shifted
  calc
    x ^ i * rx - y ^ i * ry = y ^ i * (rx - ry) + (x ^ i - y ^ i) * rx := by
      noncomm_ring
    _ = y ^ i * ry * g * ((x - y) * rx) +
        (∑ j ∈ Finset.range i, y ^ j * (x - y) * x ^ (i - 1 - j)) * rx := by
      rw [hResolvent, hPower]
      simp only [mul_assoc]
    _ = _ := by
      rw [Finset.sum_mul]
      simp only [mul_assoc]

end Algebra

section RealScalar

variable {R : Type*} [Ring R] [Algebra ℝ R]

def realShiftedDifference : Prop :=
  ∀ (x y rx ry : R) (gamma : ℝ) (i : ℕ),
    (1 - gamma • x) * rx = 1 → ry * (1 - gamma • y) = 1 →
    shifted x rx i - shifted y ry i =
      gamma • (y ^ i * ry * ((x - y) * rx)) +
        ∑ j ∈ Finset.range i, y ^ j * (x - y) * shifted x rx (i - 1 - j)

theorem checkedRealShiftedDifference : realShiftedDifference (R := R) := by
  intro x y rx ry gamma i hx hy
  simp only [Algebra.smul_def] at hx hy ⊢
  rw [checkedShiftedDifference x y rx ry (algebraMap ℝ R gamma) i hx hy]
  rw [← mul_assoc (algebraMap ℝ R gamma) (y ^ i * ry) ((x - y) * rx)]
  rw [Algebra.commutes gamma (y ^ i * ry)]

end RealScalar
end FrontierRL.Successor.Resolvent

namespace FrontierRL.Successor.Resolvent

open scoped BigOperators

section Action

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

structure ActionHypotheses (size : E → ℝ) (x y rx ry g : R) (v : E)
    (k : ℕ) (p q d : ℝ) : Prop where
  leftInverse : (1 - g * x) * rx = 1
  rightInverse : ry * (1 - g * y) = 1
  zero : size 0 ≤ 0
  add : ∀ a b : E, size (a + b) ≤ size a + size b
  powerNonnegative : 0 ≤ p
  resolventNonnegative : 0 ≤ q
  residualNonnegative : 0 ≤ d
  discount : ∀ a : E, size (g • a) ≤ size a
  power : ∀ j ≤ k, ∀ a : E, size (y ^ j • a) ≤ p * size a
  resolvent : ∀ a : E, size (ry • a) ≤ q * size a
  residual : ∀ j ≤ k, size ((x - y) • (shifted x rx j • v)) ≤ d

private theorem sizeSum {ι : Type*} (size : E → ℝ)
    (hZero : size 0 ≤ 0) (hAdd : ∀ a b : E, size (a + b) ≤ size a + size b)
    (f : ι → E) (s : Finset ι) : size (∑ j ∈ s, f j) ≤ ∑ j ∈ s, size (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hZero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (hAdd (f j) _).trans (add_le_add_left ih _)

def actionResidual : Prop :=
  ∀ (size : E → ℝ) (x y rx ry g : R) (v : E) (k : ℕ) (p q d : ℝ),
    ActionHypotheses size x y rx ry g v k p q d → ∀ i ≤ k,
    size ((shifted x rx i - shifted y ry i) • v) ≤ p * q * d + (i : ℝ) * p * d

theorem checkedActionResidual : actionResidual (R := R) (E := E) := by
  intro size x y rx ry g v k p q d h i hi
  have hAtZero := h.residual 0 (Nat.zero_le k)
  have hBase : size ((x - y) • (rx • v)) ≤ d := by
    simpa [shifted] using hAtZero
  have hFirst : size ((y ^ i * ry * g * ((x - y) * rx)) • v) ≤ p * q * d := by
    simp only [mul_smul]
    calc
      size (y ^ i • (ry • (g • ((x - y) • (rx • v))))) ≤
          p * size (ry • (g • ((x - y) • (rx • v)))) := h.power i hi _
      _ ≤ p * (q * size (g • ((x - y) • (rx • v)))) :=
        mul_le_mul_of_nonneg_left (h.resolvent _) h.powerNonnegative
      _ ≤ p * (q * size ((x - y) • (rx • v))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h.discount _) h.resolventNonnegative)
          h.powerNonnegative
      _ ≤ p * (q * d) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hBase h.resolventNonnegative) h.powerNonnegative
      _ = _ := by ring
  have hRest (j : ℕ) (hj : j ∈ Finset.range i) :
      size ((y ^ j * (x - y) * shifted x rx (i - 1 - j)) • v) ≤ p * d := by
    have hJ : j ≤ k := by
      have := Finset.mem_range.mp hj
      omega
    have hIndex : i - 1 - j ≤ k := by omega
    simp only [mul_smul]
    exact (h.power j hJ _).trans
      (mul_le_mul_of_nonneg_left (h.residual (i - 1 - j) hIndex) h.powerNonnegative)
  rw [checkedShiftedDifference x y rx ry g i h.leftInverse h.rightInverse, add_smul,
    Finset.sum_smul]
  calc
    _ ≤ size ((y ^ i * ry * g * ((x - y) * rx)) • v) +
        size (∑ j ∈ Finset.range i, (y ^ j * (x - y) * shifted x rx (i - 1 - j)) • v) :=
      h.add _ _
    _ ≤ p * q * d +
        ∑ j ∈ Finset.range i, size ((y ^ j * (x - y) * shifted x rx (i - 1 - j)) • v) :=
      add_le_add hFirst (sizeSum size h.zero h.add _ _)
    _ ≤ p * q * d + ∑ _j ∈ Finset.range i, p * d :=
      add_le_add_left (Finset.sum_le_sum hRest) _
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

def hsResidual : Prop :=
  ∀ (size : E → ℝ) (x y rx ry g : R) (v : E) (k : ℕ) (H T d : ℝ),
    H ≤ T → (k : ℝ) ≤ T → ActionHypotheses size x y rx ry g v k 2 (2 * H) d →
    ∀ i ≤ k, size ((shifted x rx i - shifted y ry i) • v) ≤ 6 * T * d

theorem checkedHSResidual : hsResidual (R := R) (E := E) := by
  intro size x y rx ry g v k H T d hH hk h i hi
  have hi' : (i : ℝ) ≤ T := (Nat.cast_le.mpr hi).trans hk
  have hBound := checkedActionResidual size x y rx ry g v k 2 (2 * H) d h i hi
  have hScalar : 2 * (2 * H) * d + (i : ℝ) * 2 * d ≤ 6 * T * d := by
    have hOne := mul_le_mul_of_nonneg_right hH h.residualNonnegative
    have hTwo := mul_le_mul_of_nonneg_right hi' h.residualNonnegative
    linarith
  exact hBound.trans hScalar

def rowResidual : Prop :=
  ∀ (size : E → ℝ) (x y rx ry g : R) (v : E) (k : ℕ) (H T d : ℝ),
    H ≤ T → (k : ℝ) ≤ T → ActionHypotheses size x y rx ry g v k 1 H d →
    ∀ i ≤ k, size ((shifted x rx i - shifted y ry i) • v) ≤ 2 * T * d

theorem checkedRowResidual : rowResidual (R := R) (E := E) := by
  intro size x y rx ry g v k H T d hH hk h i hi
  have hi' : (i : ℝ) ≤ T := (Nat.cast_le.mpr hi).trans hk
  have hBound := checkedActionResidual size x y rx ry g v k 1 H d h i hi
  have hScalar : 1 * H * d + (i : ℝ) * 1 * d ≤ 2 * T * d := by
    have hOne := mul_le_mul_of_nonneg_right hH h.residualNonnegative
    have hTwo := mul_le_mul_of_nonneg_right hi' h.residualNonnegative
    linarith
  exact hBound.trans hScalar

end Action
end FrontierRL.Successor.Resolvent

namespace FrontierRL.Successor.Resolvent

private theorem scalarPowerProduct (e : ℝ) (he : 0 ≤ e) (i : ℕ) :
    (1 - (i : ℝ) * e) * (1 + e)^i ≤ 1 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    have hFac : (1 - ((i : ℝ) + 1) * e) * (1 + e) ≤ 1 - (i : ℝ) * e := by
      have hCoeff : 0 ≤ (i : ℝ) + 1 := by positivity
      have hNonnegative := mul_nonneg hCoeff (sq_nonneg e)
      nlinarith
    rw [Nat.cast_succ, pow_succ']
    calc
      _ = ((1 - ((i : ℝ) + 1) * e) * (1 + e)) * (1 + e)^i := by ring
      _ ≤ (1 - (i : ℝ) * e) * (1 + e)^i :=
        mul_le_mul_of_nonneg_right hFac (by positivity)
      _ ≤ 1 := ih

def scalarPower : Prop :=
  ∀ (e : ℝ) (i : ℕ), 0 ≤ e → (i : ℝ) * e ≤ 1/2 → (1+e)^i ≤ 2

theorem checkedScalarPower : scalarPower := by
  intro e i he hSmall
  have hProduct := scalarPowerProduct e he i
  have hHalf : (1/2 : ℝ) ≤ 1 - (i : ℝ) * e := by linarith
  have hNonnegative : 0 ≤ (1+e)^i := by positivity
  have hBound := (mul_le_mul_of_nonneg_right hHalf hNonnegative).trans hProduct
  linarith

section Geometry

variable {R : Type*} [NormedRing R] [NormOneClass R]

def powerBound : Prop :=
  ∀ (x : R) (e T : ℝ) (k : ℕ), 0 ≤ e → ‖x‖ ≤ 1+e → (k : ℝ) ≤ T →
    T * e ≤ 1/2 → ∀ i ≤ k, ‖x^i‖ ≤ 2

theorem checkedPowerBound : powerBound (R := R) := by
  intro x e T k he hx hk hSmall i hi
  have hiT : (i : ℝ) ≤ T := (Nat.cast_le.mpr hi).trans hk
  have hiSmall := (mul_le_mul_of_nonneg_right hiT he).trans hSmall
  exact (norm_pow_le x i).trans ((pow_le_pow_left₀ (norm_nonneg x) hx i).trans
    (checkedScalarPower e i he hiSmall))

def contractionPower : Prop :=
  ∀ x : R, ‖x‖ ≤ 1 → ∀ i : ℕ, ‖x^i‖ ≤ 1

theorem checkedContractionPower : contractionPower (R := R) := by
  intro x hx i
  exact (norm_pow_le x i).trans (by simpa using pow_le_pow_left₀ (norm_nonneg x) hx i)

variable [HasSummableGeomSeries R] [NormedAlgebra ℝ R]

noncomputable def discountedInverse (x : R) (gamma : ℝ) : R :=
  Ring.inverse (1 - gamma • x)

private theorem inverseBound (x : R) (gamma : ℝ) (hLt : ‖gamma • x‖ < 1) :
    (1 - gamma • x) * discountedInverse x gamma = 1 ∧
    discountedInverse x gamma * (1 - gamma • x) = 1 ∧
    ‖discountedInverse x gamma‖ ≤ (1 - ‖gamma • x‖)⁻¹ := by
  let t : R := gamma • x
  have hUnit : IsUnit (1 - t) := by
    rw [← Units.val_oneSub t hLt]
    exact (Units.oneSub t hLt).isUnit
  refine ⟨Ring.mul_inverse_cancel _ hUnit, Ring.inverse_mul_cancel _ hUnit, ?_⟩
  unfold discountedInverse
  rw [NormedRing.inverse_one_sub _ hLt]
  change ‖∑' n : ℕ, t^n‖ ≤ (1 - ‖t‖)⁻¹
  simpa only [norm_one, sub_self, zero_add] using tsum_geometric_le_of_norm_lt_one t hLt

def resolventBound : Prop :=
  ∀ (x : R) (gamma e : ℝ), 0 ≤ gamma → gamma < 1 → 0 ≤ e → ‖x‖ ≤ 1+e →
    (1-gamma)⁻¹ * e ≤ 1/2 →
    (1 - gamma • x) * discountedInverse x gamma = 1 ∧
    discountedInverse x gamma * (1 - gamma • x) = 1 ∧
    ‖discountedInverse x gamma‖ ≤ 2 * (1-gamma)⁻¹

theorem checkedResolventBound : resolventBound (R := R) := by
  intro x gamma e hg hgLt he hx hSmall
  have hPos : 0 < 1 - gamma := sub_pos.mpr hgLt
  have hDiv : e / (1 - gamma) ≤ 1/2 := by
    simpa only [div_eq_mul_inv, mul_comm e] using hSmall
  have hMargin := (div_le_iff₀ hPos).mp hDiv
  have hMul := mul_le_mul_of_nonneg_left hx hg
  have hGE : gamma * e ≤ e := by
    exact (mul_le_mul_of_nonneg_right (le_of_lt hgLt) he).trans_eq (one_mul e)
  have hNorm : ‖gamma • x‖ ≤ gamma + (1 - gamma) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hg]
    nlinarith
  have hLt : ‖gamma • x‖ < 1 := by linarith
  obtain ⟨hLeft, hRight, hBound⟩ := inverseBound x gamma hLt
  have hHalf : (1 - gamma) / 2 ≤ 1 - ‖gamma • x‖ := by linarith
  have hHalfPos : 0 < (1 - gamma)/2 := by positivity
  have hInv := (inv_le_inv₀ (sub_pos.mpr hLt) hHalfPos).mpr hHalf
  refine ⟨hLeft, hRight, hBound.trans (hInv.trans_eq ?_)⟩
  rw [inv_div, div_eq_mul_inv]

def contractionResolvent : Prop :=
  ∀ (x : R) (gamma : ℝ), 0 ≤ gamma → gamma < 1 → ‖x‖ ≤ 1 →
    (1 - gamma • x) * discountedInverse x gamma = 1 ∧
    discountedInverse x gamma * (1 - gamma • x) = 1 ∧
    ‖discountedInverse x gamma‖ ≤ (1-gamma)⁻¹

theorem checkedContractionResolvent : contractionResolvent (R := R) := by
  intro x gamma hg hgLt hx
  have hNorm : ‖gamma • x‖ ≤ gamma := by
    rw [norm_smul, Real.norm_of_nonneg hg]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx hg
  have hLt := hNorm.trans_lt hgLt
  obtain ⟨hLeft, hRight, hBound⟩ := inverseBound x gamma hLt
  refine ⟨hLeft, hRight, hBound.trans ?_⟩
  exact (inv_le_inv₀ (sub_pos.mpr hLt) (sub_pos.mpr hgLt)).mpr (by linarith)

end Geometry
end FrontierRL.Successor.Resolvent

namespace FrontierRL.Successor.Resolvent

section NormedAction

variable {R E : Type*} [NormedRing R] [SeminormedAddCommGroup E] [Module R E]
  [IsBoundedSMul R E]

def normedActionHypotheses : Prop :=
  ∀ (x y rx ry g : R) (v : E) (k : ℕ) (p q d : ℝ),
    (1 - g*x) * rx = 1 → ry * (1 - g*y) = 1 →
    0 ≤ p → 0 ≤ q → 0 ≤ d → ‖g‖ ≤ 1 →
    (∀ j ≤ k, ‖y^j‖ ≤ p) → ‖ry‖ ≤ q →
    (∀ j ≤ k, ‖(x-y) • (shifted x rx j • v)‖ ≤ d) →
    ActionHypotheses (fun a : E => ‖a‖) x y rx ry g v k p q d

theorem checkedNormedActionHypotheses : normedActionHypotheses (R := R) (E := E) := by
  intro x y rx ry g v k p q d hx hy hp hq hd hg hPower hResolvent hResidual
  refine ⟨hx, hy, by simp, norm_add_le, hp, hq, hd, ?_, ?_, ?_, hResidual⟩
  · intro a
    have hBound := mul_le_mul_of_nonneg_right hg (norm_nonneg a)
    rw [one_mul] at hBound
    exact (norm_smul_le g a).trans hBound
  · intro j hj a
    exact (norm_smul_le (y^j) a).trans (mul_le_mul_of_nonneg_right (hPower j hj) (norm_nonneg a))
  · intro a
    exact (norm_smul_le ry a).trans (mul_le_mul_of_nonneg_right hResolvent (norm_nonneg a))

end NormedAction

-- The event used in the perturbation audit supplies e = a*eta, with a = 16.
def auditSmallness : Prop :=
  ∀ (a H T eta delta : ℝ), 0 ≤ a → 1 ≤ H → H ≤ T → 0 ≤ eta →
    0 < delta → a * H * T * eta ≤ (1/512 : ℝ) * min 1 delta →
    T * (a * eta) ≤ 1/512 ∧ H * (a * eta) ≤ 1/512

theorem checkedAuditSmallness : auditSmallness := by
  intro a H T eta delta ha hH hHT he hd hSmall
  have hT : 0 ≤ T := by linarith
  have hAe : 0 ≤ a * eta := mul_nonneg ha he
  have hTe : 0 ≤ T * (a * eta) := mul_nonneg hT hAe
  have hMin : (1/512 : ℝ) * min 1 delta ≤ 1/512 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 delta)
      (by norm_num : (0 : ℝ) ≤ 1/512)
  have hProduct := hSmall.trans hMin
  have hFactor := mul_le_mul_of_nonneg_right hH hTe
  have hTEta : T * (a * eta) ≤ 1/512 := by nlinarith
  exact ⟨hTEta, (mul_le_mul_of_nonneg_right hHT hAe).trans hTEta⟩

end FrontierRL.Successor.Resolvent

namespace FrontierRL.Successor.Spectral

open Matrix
open scoped BigOperators

section FiniteCoordinates

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

noncomputable def frobeniusNorm (X : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (X i j) ^ 2)

omit [DecidableEq m] [DecidableEq n] in
lemma frobeniusNormNonnegative (X : Matrix m n ℝ) : 0 ≤ frobeniusNorm X :=
  Real.sqrt_nonneg _

omit [DecidableEq m] [DecidableEq n] in
lemma frobeniusNormSquare (X : Matrix m n ℝ) :
    frobeniusNorm X ^ 2 = ∑ i, ∑ j, (X i j) ^ 2 := by
  unfold frobeniusNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

noncomputable def matrixOperator (X : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)

noncomputable def spectralNorm (X : Matrix m n ℝ) : ℝ := ‖matrixOperator X‖

omit [DecidableEq m] in
lemma spectralNormNonnegative (X : Matrix m n ℝ) : 0 ≤ spectralNorm X :=
  norm_nonneg _

omit [DecidableEq m] in
lemma matrixOperatorApply (X : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    matrixOperator X v = WithLp.toLp 2 (X *ᵥ WithLp.ofLp v) := rfl

omit [DecidableEq m] in
lemma matrixOperatorAdd (X Y : Matrix m n ℝ) :
    matrixOperator (X + Y) = matrixOperator X + matrixOperator Y := by
  unfold matrixOperator
  rw [map_add, map_add]

omit [DecidableEq m] in
lemma matrixOperatorMul (X : Matrix m n ℝ) (Y : Matrix n p ℝ) :
    matrixOperator (X * Y) = (matrixOperator X).comp (matrixOperator Y) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, matrixOperatorApply, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec]

omit [DecidableEq m] in
lemma spectralNormAdd (X Y : Matrix m n ℝ) :
    spectralNorm (X + Y) ≤ spectralNorm X + spectralNorm Y := by
  unfold spectralNorm
  rw [matrixOperatorAdd]
  exact norm_add_le _ _

omit [DecidableEq m] in
lemma spectralNormMul (X : Matrix m n ℝ) (Y : Matrix n p ℝ) :
    spectralNorm (X * Y) ≤ spectralNorm X * spectralNorm Y := by
  unfold spectralNorm
  rw [matrixOperatorMul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

lemma spectralNormDiagonal (d : m → ℝ) (bound : ℝ) (hb : 0 ≤ bound)
    (hd : ∀ i, |d i| ≤ bound) : spectralNorm (Matrix.diagonal d) ≤ bound := by
  unfold spectralNorm
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [matrixOperatorApply, PiLp.toLp_apply, Matrix.mulVec_diagonal]
  simp only [Real.norm_eq_abs, abs_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hb).mpr (hd i)) (sq_nonneg _)

-- The equation is in the eigenbases of the excluded and selected spectra.
def frobeniusSeparation : Prop :=
  ∀ (X R : Matrix m n ℝ) (lower : m → ℝ) (upper : n → ℝ) (a b : ℝ),
    a < b → (∀ i, lower i ≤ a) → (∀ j, b ≤ upper j) →
    X * Matrix.diagonal upper - Matrix.diagonal lower * X = R →
    (b - a) * frobeniusNorm X ≤ frobeniusNorm R

theorem checkedFrobeniusSeparation : frobeniusSeparation (m := m) (n := n) := by
  intro X R lower upper a b hab hl hu heq
  have hgap : 0 ≤ b - a := by linarith
  apply (sq_le_sq₀ (mul_nonneg hgap (frobeniusNormNonnegative X))
    (frobeniusNormNonnegative R)).mp
  rw [mul_pow, frobeniusNormSquare, frobeniusNormSquare, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hEntry : R i j = (upper j - lower i) * X i j := by
    have h := congrArg (fun A : Matrix m n ℝ => A i j) heq
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    linarith only [h]
  have hsep : b - a ≤ upper j - lower i := by linarith [hl i, hu j]
  have hsq : (b - a) ^ 2 ≤ (upper j - lower i) ^ 2 :=
    (sq_le_sq₀ hgap (hgap.trans hsep)).mpr hsep
  rw [hEntry, mul_pow]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

-- The shifted spectra are nonnegative on the excluded side and positive on the selected side.
-- This factorization permits norm absorption without bounding the norm entrywise.
def spectralSeparation : Prop :=
  ∀ (X R : Matrix m n ℝ) (lower : m → ℝ) (upper : n → ℝ) (a b : ℝ),
    a < b → (∀ i, lower i ≤ a) → (∀ j, b ≤ upper j) →
    X * Matrix.diagonal upper - Matrix.diagonal lower * X = R →
    (b - a) * spectralNorm X ≤ spectralNorm R

theorem checkedSpectralSeparation : spectralSeparation (m := m) (n := n) := by
  intro X R lower upper a b hab hl hu heq
  let shift : ℝ := |a| + |b| + (∑ i, |lower i|) + 1
  have hsum : 0 ≤ ∑ i, |lower i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hA : 0 ≤ a + shift := by
    dsimp [shift]
    linarith [neg_abs_le a, abs_nonneg b]
  have hB : 0 < b + shift := by
    dsimp [shift]
    linarith [neg_abs_le b, abs_nonneg a]
  have hL : ∀ i, 0 ≤ lower i + shift := by
    intro i
    have hpart : |lower i| ≤ ∑ z, |lower z| :=
      Finset.single_le_sum (fun z _ => abs_nonneg (lower z)) (Finset.mem_univ i)
    dsimp [shift]
    linarith [neg_abs_le (lower i), abs_nonneg a, abs_nonneg b]
  have hU : ∀ j, 0 < upper j + shift := fun j => by linarith [hu j]
  let J : Matrix m m ℝ := Matrix.diagonal (fun i => lower i + shift)
  let Inv : Matrix n n ℝ := Matrix.diagonal (fun j => (upper j + shift)⁻¹)
  have hJ : spectralNorm J ≤ a + shift := by
    apply spectralNormDiagonal _ _ hA
    intro i
    rw [abs_of_nonneg (hL i)]
    linarith [hl i]
  have hI : spectralNorm Inv ≤ (b + shift)⁻¹ := by
    apply spectralNormDiagonal _ _ (inv_nonneg.mpr hB.le)
    intro j
    rw [abs_of_pos (inv_pos.mpr (hU j))]
    exact inv_anti₀ hB (by linarith [hu j])
  have hFactor : X = (R + J * X) * Inv := by
    ext i j
    have hEntry : R i j = (upper j - lower i) * X i j := by
      have h := congrArg (fun A : Matrix m n ℝ => A i j) heq
      simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      linarith only [h]
    simp only [Inv, J, Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_mul, hEntry]
    field_simp [ne_of_gt (hU j)]
    ring
  have hAbsorb : spectralNorm X ≤
      (spectralNorm R + (a + shift) * spectralNorm X) * (b + shift)⁻¹ := by
    calc
      spectralNorm X = spectralNorm ((R + J * X) * Inv) := congrArg spectralNorm hFactor
      _ ≤ spectralNorm (R + J * X) * spectralNorm Inv := spectralNormMul _ _
      _ ≤ (spectralNorm R + spectralNorm (J * X)) * spectralNorm Inv :=
        mul_le_mul_of_nonneg_right (spectralNormAdd _ _) (spectralNormNonnegative _)
      _ ≤ (spectralNorm R + (a + shift) * spectralNorm X) * spectralNorm Inv := by
        exact mul_le_mul_of_nonneg_right
          (add_le_add_left ((spectralNormMul _ _).trans
            (mul_le_mul_of_nonneg_right hJ (spectralNormNonnegative X))) _)
          (spectralNormNonnegative _)
      _ ≤ (spectralNorm R + (a + shift) * spectralNorm X) * (b + shift)⁻¹ :=
        mul_le_mul_of_nonneg_left hI
          (add_nonneg (spectralNormNonnegative R) (mul_nonneg hA (spectralNormNonnegative X)))
  have hMultiply : spectralNorm X * (b + shift) ≤ spectralNorm R +
      (a + shift) * spectralNorm X := by
    apply (le_div_iff₀ hB).mp
    simpa only [div_eq_mul_inv] using hAbsorb
  linarith only [hMultiply]

end FiniteCoordinates

end FrontierRL.Successor.Spectral

namespace FrontierRL.Successor.Spectral

open Matrix
open scoped BigOperators

section Projectors

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
lemma matrixOperatorSub (X Y : Matrix m n ℝ) :
    matrixOperator (X - Y) = matrixOperator X - matrixOperator Y := by
  unfold matrixOperator
  rw [map_sub, map_sub]

omit [DecidableEq m] in
lemma spectralNormSub (X Y : Matrix m n ℝ) :
    spectralNorm (X - Y) ≤ spectralNorm X + spectralNorm Y := by
  unfold spectralNorm
  rw [matrixOperatorSub]
  exact norm_sub_le _ _

lemma matrixOperatorInnerTranspose (X : Matrix m n ℝ) (v : EuclideanSpace ℝ n)
    (w : EuclideanSpace ℝ m) :
    inner ℝ v (matrixOperator X.transpose w) = inner ℝ (matrixOperator X v) w := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, matrixOperatorApply, WithLp.ofLp_toLp,
    star_trivial, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

lemma spectralNormTransposeLe (X : Matrix m n ℝ) :
    spectralNorm X.transpose ≤ spectralNorm X := by
  unfold spectralNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  let v := matrixOperator X.transpose w
  change ‖v‖ ≤ ‖matrixOperator X‖ * ‖w‖
  have hBound : ‖v‖ ^ 2 ≤ ‖matrixOperator X‖ * ‖v‖ * ‖w‖ := by
    calc
      _ = inner ℝ v (matrixOperator X.transpose w) := (real_inner_self_eq_norm_sq v).symm
      _ = inner ℝ (matrixOperator X v) w := matrixOperatorInnerTranspose X v w
      _ ≤ ‖matrixOperator X v‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  by_cases hZero : ‖v‖ = 0
  · rw [hZero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hPos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero)
    apply (mul_le_mul_iff_left₀ hPos).mp
    simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using hBound

lemma spectralNormTranspose (X : Matrix m n ℝ) :
    spectralNorm X.transpose = spectralNorm X := by
  apply le_antisymm (spectralNormTransposeLe X)
  simpa only [Matrix.transpose_transpose] using spectralNormTransposeLe X.transpose

lemma matrixOperatorIdentity (v : EuclideanSpace ℝ n) : matrixOperator (1 : Matrix n n ℝ) v = v := by
  rw [matrixOperatorApply, Matrix.one_mulVec, WithLp.toLp_ofLp]

lemma frameContraction (U : Matrix m n ℝ) (h : U.transpose * U = 1) :
    spectralNorm U ≤ 1 := by
  unfold spectralNorm
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = inner ℝ (matrixOperator U v) (matrixOperator U v) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ v (matrixOperator U.transpose (matrixOperator U v)) :=
      (matrixOperatorInnerTranspose U v (matrixOperator U v)).symm
    _ = inner ℝ v (matrixOperator (U.transpose * U) v) := by
      rw [matrixOperatorMul, ContinuousLinearMap.comp_apply]
    _ ≤ _ := by rw [h, matrixOperatorIdentity, real_inner_self_eq_norm_sq]

lemma frameTransposeContraction (U : Matrix m n ℝ) (h : U.transpose * U = 1) :
    spectralNorm U.transpose ≤ 1 := by
  rw [spectralNormTranspose]
  exact frameContraction U h

noncomputable def frameProjector (U : Matrix m n ℝ) : Matrix m m ℝ := U * U.transpose

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
lemma frameProjectorSymmetric (U : Matrix m n ℝ) :
    (frameProjector U).transpose = frameProjector U := by
  unfold frameProjector
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

lemma leftComplementBound (U : Matrix m n ℝ) (P : Matrix m m ℝ)
    (h : U.transpose * U = 1) :
    spectralNorm ((1 - P) * frameProjector U) ≤ spectralNorm ((1 - P) * U) := by
  unfold frameProjector
  rw [← Matrix.mul_assoc]
  have hProduct := mul_le_mul_of_nonneg_left (frameTransposeContraction U h)
    (spectralNormNonnegative ((1-P) * U))
  exact (spectralNormMul _ _).trans (by simpa only [mul_one] using hProduct)

-- The two complementary frame bounds control the full projector difference.
-- This conclusion does not require a Procrustes rotation or gaps inside the selected block.
def projectorDifference : Prop :=
  ∀ (U V : Matrix m n ℝ), U.transpose * U = 1 → V.transpose * V = 1 →
    spectralNorm (frameProjector U - frameProjector V) ≤
      spectralNorm ((1 - frameProjector V) * U) + spectralNorm ((1 - frameProjector U) * V)

theorem checkedProjectorDifference : projectorDifference (m := m) (n := n) := by
  intro U V hU hV
  let P := frameProjector U
  let Q := frameProjector V
  have hDecompose : P - Q = (1 - Q) * P - Q * (1 - P) := by noncomm_ring
  have hTranspose : (Q * (1-P)).transpose = (1-P) * Q := by
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      frameProjectorSymmetric, frameProjectorSymmetric]
  change spectralNorm (P-Q) ≤ spectralNorm ((1-Q)*U) + spectralNorm ((1-P)*V)
  rw [hDecompose]
  refine (spectralNormSub _ _).trans ?_
  rw [← spectralNormTranspose (Q*(1-P)), hTranspose]
  exact add_le_add (leftComplementBound U Q hU) (leftComplementBound V P hV)

end Projectors

end FrontierRL.Successor.Spectral

namespace FrontierRL.Successor.Spectral

open Matrix
open scoped BigOperators

section Alignment

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma columnGram (A B : Matrix m n ℝ) (j : n) :
    (A.transpose * B) j j = ∑ i, A i j * B i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

omit [Fintype n] [DecidableEq m] in
lemma columnSquareSum (A : Matrix m n ℝ) (hA : A.transpose * A = 1) (j : n) :
    ∑ i, (A i j)^2 = 1 := by
  simp only [pow_two]
  rw [← columnGram A A j, hA, Matrix.one_apply_eq]

omit [Fintype n] [DecidableEq m] in
lemma pairedColumnInner (A B : Matrix m n ℝ) (c : n → ℝ)
    (hAB : A.transpose * B = Matrix.diagonal c) (j : n) :
    ∑ i, A i j * B i j = c j := by
  rw [← columnGram A B j, hAB, Matrix.diagonal_apply_eq]

-- The diagonal of the cross Gram matrix contains the principal cosines.
omit [DecidableEq m] in
lemma principalFrameDistance (A B : Matrix m n ℝ) (c : n → ℝ)
    (hA : A.transpose * A = 1) (hB : B.transpose * B = 1)
    (hAB : A.transpose * B = Matrix.diagonal c) :
    frobeniusNorm (A-B)^2 = ∑ j, 2*(1-c j) := by
  rw [frobeniusNormSquare, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply]
  calc
    (∑ i, (A i j - B i j)^2) = ∑ i, ((A i j)^2 + (B i j)^2 - 2*(A i j * B i j)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 1 + 1 - 2*c j := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        columnSquareSum A hA, columnSquareSum B hB, pairedColumnInner A B c hAB]
    _ = 2*(1-c j) := by ring

lemma principalComplementDistance (A B : Matrix m n ℝ) (c : n → ℝ)
    (hA : A.transpose * A = 1) (hB : B.transpose * B = 1)
    (hAB : A.transpose * B = Matrix.diagonal c) :
    frobeniusNorm ((1 - frameProjector A) * B)^2 = ∑ j, (1 - (c j)^2) := by
  have hResidual : (1 - frameProjector A) * B = B - A * Matrix.diagonal c := by
    unfold frameProjector
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hAB]
  rw [hResidual, frobeniusNormSquare, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply, Matrix.mul_diagonal]
  calc
    (∑ i, (B i j - A i j * c j)^2) =
        ∑ i, ((B i j)^2 + (c j)^2*(A i j)^2 - 2*c j*(A i j*B i j)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 1 + (c j)^2*1 - 2*c j*c j := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, columnSquareSum A hA, columnSquareSum B hB,
        pairedColumnInner A B c hAB]
    _ = 1-(c j)^2 := by ring

def principalAlignment : Prop :=
  ∀ (A B : Matrix m n ℝ) (c : n → ℝ),
    A.transpose * A = 1 → B.transpose * B = 1 →
    A.transpose * B = Matrix.diagonal c → (∀ j, 0 ≤ c j ∧ c j ≤ 1) →
    frobeniusNorm (A-B) ≤ Real.sqrt 2 * frobeniusNorm ((1-frameProjector A)*B)

theorem checkedPrincipalAlignment : principalAlignment (m := m) (n := n) := by
  intro A B c hA hB hAB hc
  apply (sq_le_sq₀ (frobeniusNormNonnegative _) (mul_nonneg (Real.sqrt_nonneg _) (frobeniusNormNonnegative _))).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), principalFrameDistance A B c hA hB hAB,
    principalComplementDistance A B c hA hB hAB, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := mul_nonneg (hc j).1 (sub_nonneg.mpr (hc j).2)
  nlinarith only [h]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
lemma rowGramSquare (X : Matrix m n ℝ) (i : m) :
    (X * X.transpose) i i = ∑ j, (X i j)^2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]

omit [DecidableEq m] in
lemma rightFrobeniusIsometry (X : Matrix m n ℝ) (O : Matrix n n ℝ)
    (hO : O * O.transpose = 1) : frobeniusNorm (X * O) = frobeniusNorm X := by
  apply le_antisymm
  · apply (sq_le_sq₀ (frobeniusNormNonnegative _) (frobeniusNormNonnegative _)).mp
    simp only [frobeniusNormSquare, ← rowGramSquare, Matrix.transpose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc O O.transpose, hO, Matrix.one_mul]
  · apply (sq_le_sq₀ (frobeniusNormNonnegative _) (frobeniusNormNonnegative _)).mp
    simp only [frobeniusNormSquare, ← rowGramSquare, Matrix.transpose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc O O.transpose, hO, Matrix.one_mul]

-- The only supplied spectral decomposition data are the principal vector rotations and cosines.
-- The checked conclusion is an orthogonal alignment of the original frames.
def rotatedFrameAlignment : Prop :=
  ∀ (U V : Matrix m n ℝ) (L R : Matrix n n ℝ) (c : n → ℝ),
    U.transpose * U = 1 → V.transpose * V = 1 →
    L.transpose * L = 1 → L * L.transpose = 1 →
    R.transpose * R = 1 → R * R.transpose = 1 →
    (U * L).transpose * (V * R) = Matrix.diagonal c → (∀ j, 0 ≤ c j ∧ c j ≤ 1) →
    ∃ O : Matrix n n ℝ, O.transpose * O = 1 ∧ O * O.transpose = 1 ∧
      frobeniusNorm (U * O - V) ≤ Real.sqrt 2 * frobeniusNorm ((1-frameProjector U)*V)

theorem checkedRotatedFrameAlignment : rotatedFrameAlignment (m := m) (n := n) := by
  intro U V L R c hU hV hLt hL hRt hR hPrincipal hc
  let O := L * R.transpose
  have hO1 : O.transpose * O = 1 := by
    dsimp [O]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc L.transpose L, hLt, Matrix.one_mul, hR]
  have hO2 : O * O.transpose = 1 := by
    dsimp [O]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc R.transpose R, hRt, Matrix.one_mul, hL]
  have hUL : (U * L).transpose * (U * L) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.transpose U, hU,
      Matrix.one_mul, hLt]
  have hVR : (V * R).transpose * (V * R) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.transpose V, hV,
      Matrix.one_mul, hRt]
  have hDistance : (U * L - V * R) = (U * O - V) * R := by
    dsimp [O]
    rw [Matrix.sub_mul, Matrix.mul_assoc U, Matrix.mul_assoc L, hRt, Matrix.mul_one]
  have hProjector : frameProjector (U * L) = frameProjector U := by
    unfold frameProjector
    rw [Matrix.transpose_mul, Matrix.mul_assoc U, ← Matrix.mul_assoc L L.transpose,
      hL, Matrix.one_mul]
  refine ⟨O, hO1, hO2, ?_⟩
  have hAligned := checkedPrincipalAlignment (U*L) (V*R) c hUL hVR hPrincipal hc
  rw [hDistance, rightFrobeniusIsometry _ R hR, hProjector] at hAligned
  have hRight : (1-frameProjector U) * (V*R) = ((1-frameProjector U)*V)*R :=
    (Matrix.mul_assoc _ _ _).symm
  rw [hRight, rightFrobeniusIsometry _ R hR] at hAligned
  exact hAligned

end Alignment

end FrontierRL.Successor.Spectral
namespace FrontierRL.Successor.Spectral

open Matrix
open scoped BigOperators

section Complement

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

noncomputable def columnVector (X : Matrix m n ℝ) (j : n) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun i => X i j)

omit [DecidableEq m] [DecidableEq n] in
lemma frobeniusColumns (X : Matrix m n ℝ) :
    frobeniusNorm X ^ 2 = ∑ j, ‖columnVector X j‖ ^ 2 := by
  rw [frobeniusNormSquare, Finset.sum_comm]
  simp only [EuclideanSpace.norm_sq_eq, columnVector, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]

omit [DecidableEq m] [Fintype p] [DecidableEq p] in
lemma operatorColumn (X : Matrix m n ℝ) (Y : Matrix n p ℝ) (j : p) :
    matrixOperator X (columnVector Y j) = columnVector (X * Y) j := by
  rfl

omit [DecidableEq m] [DecidableEq p] in
lemma frobeniusLeftOperator (X : Matrix m n ℝ) (Y : Matrix n p ℝ) :
    frobeniusNorm (X*Y) ≤ spectralNorm X * frobeniusNorm Y := by
  apply (sq_le_sq₀ (frobeniusNormNonnegative _) (mul_nonneg (spectralNormNonnegative _) (frobeniusNormNonnegative _))).mp
  rw [mul_pow, frobeniusColumns, frobeniusColumns, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← operatorColumn, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (spectralNormNonnegative _) (norm_nonneg _))).mpr
    (ContinuousLinearMap.le_opNorm _ _)

-- A and A0 are the empirical and centered self-adjoint dilations.
-- Only their specified eigenframe equations are needed for the residual identity.
omit [DecidableEq m] in
lemma complementEquation (A A0 : Matrix m m ℝ) (Z : Matrix m n ℝ)
    (W : Matrix m p ℝ) (lower : p → ℝ) (upper : n → ℝ)
    (hZ : A*Z = Z*Matrix.diagonal upper)
    (hW : W.transpose*A0 = Matrix.diagonal lower*W.transpose) :
    (W.transpose*Z)*Matrix.diagonal upper - Matrix.diagonal lower*(W.transpose*Z) =
      W.transpose*((A-A0)*Z) := by
  rw [Matrix.mul_assoc W.transpose Z, ← hZ,
    ← Matrix.mul_assoc (Matrix.diagonal lower) W.transpose Z, ← hW,
    Matrix.mul_assoc W.transpose A0, Matrix.sub_mul, Matrix.mul_sub]

-- The complement basis W has orthonormal columns, and its eigenvalues all lie below a.
-- The selected empirical frame Z has eigenvalues all at least b, with a strict gap b-a.
def spectralComplementResidual : Prop :=
  ∀ (A A0 : Matrix m m ℝ) (Z : Matrix m n ℝ) (W : Matrix m p ℝ)
    (lower : p → ℝ) (upper : n → ℝ) (a b : ℝ),
    W.transpose * W = 1 → A*Z = Z*Matrix.diagonal upper →
    W.transpose*A0 = Matrix.diagonal lower*W.transpose →
    a < b → (∀ i, lower i ≤ a) → (∀ j, b ≤ upper j) →
    (b-a)*spectralNorm ((W*W.transpose)*Z) ≤ spectralNorm ((A-A0)*Z)

theorem checkedSpectralComplementResidual : spectralComplementResidual (m := m) (n := n) (p := p) := by
  intro A A0 Z W lower upper a b hWOrtho hZ hW hGap hl hu
  have hLeft : spectralNorm (W*(W.transpose*Z)) ≤ spectralNorm (W.transpose*Z) := by
    have h := mul_le_mul_of_nonneg_right (frameContraction W hWOrtho)
      (spectralNormNonnegative (W.transpose*Z))
    exact (spectralNormMul _ _).trans (by simpa only [one_mul] using h)
  have hRight : spectralNorm (W.transpose*((A-A0)*Z)) ≤ spectralNorm ((A-A0)*Z) := by
    have h := mul_le_mul_of_nonneg_right (frameTransposeContraction W hWOrtho)
      (spectralNormNonnegative ((A-A0)*Z))
    exact (spectralNormMul _ _).trans (by simpa only [one_mul] using h)
  rw [Matrix.mul_assoc]
  calc
    _ ≤ (b-a)*spectralNorm (W.transpose*Z) :=
      mul_le_mul_of_nonneg_left hLeft (sub_nonneg.mpr hGap.le)
    _ ≤ spectralNorm (W.transpose*((A-A0)*Z)) :=
      checkedSpectralSeparation _ _ lower upper a b hGap hl hu (complementEquation A A0 Z W lower upper hZ hW)
    _ ≤ _ := hRight

def frobeniusComplementResidual : Prop :=
  ∀ (A A0 : Matrix m m ℝ) (Z : Matrix m n ℝ) (W : Matrix m p ℝ)
    (lower : p → ℝ) (upper : n → ℝ) (a b : ℝ),
    W.transpose * W = 1 → A*Z = Z*Matrix.diagonal upper →
    W.transpose*A0 = Matrix.diagonal lower*W.transpose →
    a < b → (∀ i, lower i ≤ a) → (∀ j, b ≤ upper j) →
    (b-a)*frobeniusNorm ((W*W.transpose)*Z) ≤ frobeniusNorm ((A-A0)*Z)

theorem checkedFrobeniusComplementResidual : frobeniusComplementResidual (m := m) (n := n) (p := p) := by
  intro A A0 Z W lower upper a b hWOrtho hZ hW hGap hl hu
  have hLeft : frobeniusNorm (W*(W.transpose*Z)) ≤ frobeniusNorm (W.transpose*Z) := by
    have h := mul_le_mul_of_nonneg_right (frameContraction W hWOrtho)
      (frobeniusNormNonnegative (W.transpose*Z))
    exact (frobeniusLeftOperator _ _).trans (by simpa only [one_mul] using h)
  have hRight : frobeniusNorm (W.transpose*((A-A0)*Z)) ≤ frobeniusNorm ((A-A0)*Z) := by
    have h := mul_le_mul_of_nonneg_right (frameTransposeContraction W hWOrtho)
      (frobeniusNormNonnegative ((A-A0)*Z))
    exact (frobeniusLeftOperator _ _).trans (by simpa only [one_mul] using h)
  rw [Matrix.mul_assoc]
  calc
    _ ≤ (b-a)*frobeniusNorm (W.transpose*Z) :=
      mul_le_mul_of_nonneg_left hLeft (sub_nonneg.mpr hGap.le)
    _ ≤ frobeniusNorm (W.transpose*((A-A0)*Z)) :=
      checkedFrobeniusSeparation _ _ lower upper a b hGap hl hu (complementEquation A A0 Z W lower upper hZ hW)
    _ ≤ _ := hRight

end Complement

end FrontierRL.Successor.Spectral
namespace FrontierRL.Successor.Spectral

open Matrix
open scoped BigOperators

section StackedFrames

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

noncomputable def stackingScale : ℝ := (Real.sqrt 2)⁻¹

lemma stackingScaleSquare : stackingScale ^ 2 = 1/2 := by
  unfold stackingScale
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

noncomputable def stackedFrame (A : Matrix m n ℝ) (B : Matrix p n ℝ) : Matrix (Sum m p) n ℝ :=
  fun i j => stackingScale * Sum.elim (fun z => A z j) (fun z => B z j) i

omit [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p] in
lemma stackedFrameLeft (A : Matrix m n ℝ) (B : Matrix p n ℝ) (i : m) (j : n) :
    stackedFrame A B (Sum.inl i) j = stackingScale * A i j := rfl

omit [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p] in
lemma stackedFrameRight (A : Matrix m n ℝ) (B : Matrix p n ℝ) (i : p) (j : n) :
    stackedFrame A B (Sum.inr i) j = stackingScale * B i j := rfl

omit [Fintype n] [DecidableEq m] [DecidableEq n] [DecidableEq p] in
lemma stackedFrobenius (A : Matrix m n ℝ) (B : Matrix p n ℝ) [Fintype n] :
    frobeniusNorm (stackedFrame A B)^2 =
      (frobeniusNorm A^2 + frobeniusNorm B^2)/2 := by
  rw [frobeniusNormSquare, Fintype.sum_sum_type, frobeniusNormSquare, frobeniusNormSquare]
  simp only [stackedFrameLeft, stackedFrameRight, mul_pow, ← Finset.mul_sum, stackingScaleSquare]
  ring

omit [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p] in
lemma stackedFrameAction (A A0 : Matrix m n ℝ) (B B0 : Matrix p n ℝ) (O : Matrix n n ℝ) :
    stackedFrame A B - stackedFrame A0 B0 * O = stackedFrame (A-A0*O) (B-B0*O) := by
  ext i j
  cases i with
  | inl i =>
    simp only [Matrix.sub_apply, Matrix.mul_apply, stackedFrameLeft, mul_assoc, ← Finset.mul_sum]
    ring
  | inr i =>
    simp only [Matrix.sub_apply, Matrix.mul_apply, stackedFrameRight, mul_assoc, ← Finset.mul_sum]
    ring

-- A common rotation of the normalized stack controls the sum of the two frame errors.
def pairedFrameSplit : Prop :=
  ∀ (U V U0 V0 : Matrix m n ℝ) (O : Matrix n n ℝ),
    frobeniusNorm (U-U0*O) + frobeniusNorm (V-V0*O) ≤
      2 * frobeniusNorm (stackedFrame U V - stackedFrame U0 V0 * O)

omit [DecidableEq m] [DecidableEq n] in
theorem checkedPairedFrameSplit : pairedFrameSplit (m := m) (n := n) := by
  intro U V U0 V0 O
  rw [stackedFrameAction]
  apply (sq_le_sq₀ (add_nonneg (frobeniusNormNonnegative _) (frobeniusNormNonnegative _))
    (mul_nonneg (by norm_num) (frobeniusNormNonnegative _))).mp
  rw [mul_pow, stackedFrobenius]
  nlinarith only [sq_nonneg (frobeniusNorm (U-U0*O)-frobeniusNorm (V-V0*O))]

-- For paired orthonormal frames the normalized stack itself has orthonormal columns.
def stackedFrameOrthonormal : Prop :=
  ∀ (U V : Matrix m n ℝ), U.transpose * U = 1 → V.transpose * V = 1 →
    (stackedFrame U V).transpose * stackedFrame U V = 1

omit [Fintype n] [DecidableEq m] in
theorem checkedStackedFrameOrthonormal : stackedFrameOrthonormal (m := m) (n := n) := by
  intro U V hU hV
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, stackedFrameLeft, stackedFrameRight]
  have hUU : (∑ z, U z i * U z j) = (1 : Matrix n n ℝ) i j := by
    have h := congrArg (fun X : Matrix n n ℝ => X i j) hU
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h
  have hVV : (∑ z, V z i * V z j) = (1 : Matrix n n ℝ) i j := by
    have h := congrArg (fun X : Matrix n n ℝ => X i j) hV
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h
  calc
    _ = (∑ z, stackingScale^2*(U z i * U z j)) +
        (∑ z, stackingScale^2*(V z i * V z j)) := by
      congr 1 <;> apply Finset.sum_congr rfl <;> intro z _ <;> ring
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, hUU, hVV, stackingScaleSquare]; ring

omit [DecidableEq m] [DecidableEq n] in
lemma frobeniusDifferenceSymmetric (X Y : Matrix m n ℝ) :
    frobeniusNorm (X-Y) = frobeniusNorm (Y-X) := by
  unfold frobeniusNorm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply]
  ring

-- Principal rotations of the two normalized dilations are the supplied spectral decomposition.
-- The conclusion aligns both unstacked frames using the same matrix O.
def pairedFrameAlignment : Prop :=
  ∀ (U V U0 V0 : Matrix m n ℝ) (L R : Matrix n n ℝ) (c : n → ℝ),
    U.transpose*U = 1 → V.transpose*V = 1 → U0.transpose*U0 = 1 → V0.transpose*V0 = 1 →
    L.transpose*L = 1 → L*L.transpose = 1 → R.transpose*R = 1 → R*R.transpose = 1 →
    (stackedFrame U0 V0 * L).transpose * (stackedFrame U V * R) = Matrix.diagonal c →
    (∀ j, 0 ≤ c j ∧ c j ≤ 1) →
    ∃ O : Matrix n n ℝ, O.transpose*O = 1 ∧ O*O.transpose = 1 ∧
      frobeniusNorm (U-U0*O) + frobeniusNorm (V-V0*O) ≤
        2*Real.sqrt 2*frobeniusNorm ((1-frameProjector (stackedFrame U0 V0))*stackedFrame U V)

theorem checkedPairedFrameAlignment : pairedFrameAlignment (m := m) (n := n) := by
  intro U V U0 V0 L R c hU hV hU0 hV0 hLt hL hRt hR hCross hc
  have hZ0 := checkedStackedFrameOrthonormal U0 V0 hU0 hV0
  have hZ := checkedStackedFrameOrthonormal U V hU hV
  obtain ⟨O,hO1,hO2,hAlign⟩ := checkedRotatedFrameAlignment (stackedFrame U0 V0)
    (stackedFrame U V) L R c hZ0 hZ hLt hL hRt hR hCross hc
  refine ⟨O,hO1,hO2,?_⟩
  rw [frobeniusDifferenceSymmetric] at hAlign
  exact (checkedPairedFrameSplit U V U0 V0 O).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hAlign (by norm_num : (0:ℝ) ≤ 2))

end StackedFrames

end FrontierRL.Successor.Spectral

namespace FrontierRL.Successor.Tail

open scoped BigOperators

def bernsteinExponent : Prop :=
  ∀ (L eta s envelope variance : ℝ),
    0 < L → 1 ≤ s → 0 ≤ eta → 16*eta ≤ 1 → eta^2 = L*Real.log s →
    0 ≤ envelope → envelope ≤ 2*L → 0 ≤ variance → variance ≤ 4*L →
    0 < 2*(variance+envelope*(16*eta)/3) →
    27*Real.log s ≤ (16*eta)^2 / (2*(variance+envelope*(16*eta)/3))

theorem checkedBernsteinExponent : bernsteinExponent := by
  intro L eta s b v hL hs he hSmall hEta hb hbL hv hvL hDenom
  have hLog : 0 ≤ Real.log s := Real.log_nonneg hs
  have hT : 0 ≤ 16*eta := by positivity
  have hEnvelope := mul_le_mul_of_nonneg_right hSmall hb
  have hDenomBound : 2*(v+b*(16*eta)/3) ≤ (28/3)*L := by
    linarith
  have hNum : (16*eta)^2 = 256*L*Real.log s := by
    calc
      (16*eta)^2 = 256*eta^2 := by ring
      _ = 256*L*Real.log s := by rw [hEta]; ring
  apply (le_div_iff₀ hDenom).2
  calc
    _ ≤ (27*Real.log s)*((28/3)*L) :=
      mul_le_mul_of_nonneg_left hDenomBound (by positivity)
    _ ≤ 256*L*Real.log s := by
      nlinarith [mul_nonneg (le_of_lt hL) hLog]
    _ = _ := hNum.symm

def bernsteinProxy : Prop :=
  ∀ (L eta s : ℝ), 0 < L → 1 ≤ s → 0 ≤ eta → 16*eta ≤ 1 →
    eta^2 = L*Real.log s →
    Real.exp (-((16*eta)^2 / (2*(4*L+2*L*(16*eta)/3)))) ≤ (s^27)⁻¹

theorem checkedBernsteinProxy : bernsteinProxy := by
  intro L eta s hL hs he hSmall hEta
  have hExponent := checkedBernsteinExponent L eta s (2*L) (4*L) hL hs he hSmall hEta
    (by positivity) le_rfl (by positivity) le_rfl (by positivity)
  have hExp : Real.exp (-(27*Real.log s)) = (s^27)⁻¹ := by
    rw [Real.exp_neg]
    rw [show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    rw [Real.exp_log (by linarith)]
  exact (Real.exp_le_exp.mpr (neg_le_neg hExponent)).trans_eq hExp

def auditSmallness : Prop :=
  ∀ (H T eta deltaGap : ℝ), 1 ≤ H → H ≤ T → 0 ≤ eta →
    H*T*eta ≤ (1/8192 : ℝ)*min 1 deltaGap → 16*eta ≤ 1

theorem checkedAuditSmallness : auditSmallness := by
  intro H T eta deltaGap hH hHT he hSmall
  have hT : 1 ≤ T := hH.trans hHT
  have hProd : 1 ≤ H*T := by
    calc
      (1:ℝ) = 1*1 := by ring
      _ ≤ H*T := mul_le_mul hH hT (by norm_num) (by linarith)
  have hEta := mul_le_mul_of_nonneg_right hProd he
  have hMin := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) deltaGap)
    (by norm_num : (0:ℝ) ≤ 1/8192)
  linarith

def samplingScale : Prop :=
  ∀ (k n r : ℕ) (delta s : ℝ), 2 ≤ n → 1 ≤ r → 0 < delta → delta < 1 →
    s = ((k:ℝ)+2)*(r:ℝ)*(n:ℝ)/delta → 4 < s ∧ (n:ℝ) ≤ s

theorem checkedSamplingScale : samplingScale := by
  intro k n r delta s hn hr hDelta hDeltaOne hs
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (2:ℝ) ≤ (k:ℝ)+2 := by linarith [show (0:ℝ) ≤ (k:ℝ) by positivity]
  have hFour : (4:ℝ) ≤ ((k:ℝ)+2)*(r:ℝ)*(n:ℝ) := by
    calc
      (4:ℝ) = 2*1*2 := by ring
      _ ≤ ((k:ℝ)+2)*(r:ℝ)*(n:ℝ) := by gcongr
  have hN : (n:ℝ) ≤ ((k:ℝ)+2)*(r:ℝ)*(n:ℝ) := by
    calc
      (n:ℝ) = 1*1*(n:ℝ) := by ring
      _ ≤ ((k:ℝ)+2)*(r:ℝ)*(n:ℝ) := by gcongr; linarith
  rw [hs]
  constructor
  · exact (lt_div_iff₀ hDelta).2 ((by linarith : (4:ℝ)*delta < 4).trans_le hFour)
  · apply (le_div_iff₀ hDelta).2
    exact (by nlinarith : (n:ℝ)*delta ≤ (n:ℝ)).trans hN

-- One empirical matrix and 2n centerings; n mass coordinates; 2n centerings,
-- 2(k+1) retained arrays, 2 directions and n endpoints of each clipping path.
def prefactor (k n r : ℕ) : ℝ :=
  (2*(n:ℝ)+1)*(2*(n:ℝ)) + (n:ℝ)*2 +
  (2*(n:ℝ))*(2*((k:ℝ)+1))*2*(n:ℝ)*((n:ℝ)*(r:ℝ)+1)

def prefactorBound : Prop :=
  ∀ (k n r : ℕ), 1 ≤ n → 1 ≤ r →
    prefactor k n r ≤ 20*((k:ℝ)+2)*(n:ℝ)^3*(r:ℝ)

theorem checkedPrefactorBound : prefactorBound := by
  intro k n r hn hr
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hNR : (1:ℝ) ≤ (n:ℝ)*(r:ℝ) := by
    calc
      (1:ℝ) = 1*1 := by ring
      _ ≤ (n:ℝ)*(r:ℝ) := by gcongr
  have hClip : (n:ℝ)*(r:ℝ)+1 ≤ 2*(n:ℝ)*(r:ℝ) := by linarith
  have hN2 : (n:ℝ)^2 ≤ (n:ℝ)^3*(r:ℝ) := by
    calc
      (n:ℝ)^2 = (n:ℝ)^2*1 := by ring
      _ ≤ (n:ℝ)^2*((n:ℝ)*(r:ℝ)) := mul_le_mul_of_nonneg_left hNR (by positivity)
      _ = _ := by ring
  have hN3 : (n:ℝ) ≤ (n:ℝ)^3*(r:ℝ) := by
    have hN : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (n:ℝ) by positivity)]
    exact hN.trans hN2
  unfold prefactor
  calc
    _ ≤ (2*(n:ℝ)+1)*(2*(n:ℝ)) + (n:ℝ)*2 +
        (2*(n:ℝ))*(2*((k:ℝ)+1))*2*(n:ℝ)*(2*(n:ℝ)*(r:ℝ)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hClip (by positivity)) _
    _ = 4*(n:ℝ)^2 + 4*(n:ℝ) + 16*((k:ℝ)+1)*((n:ℝ)^3*(r:ℝ)) := by ring
    _ ≤ 8*((n:ℝ)^3*(r:ℝ)) + 16*((k:ℝ)+1)*((n:ℝ)^3*(r:ℝ)) := by linarith
    _ = (8+16*((k:ℝ)+1))*((n:ℝ)^3*(r:ℝ)) := by ring
    _ ≤ 20*((k:ℝ)+2)*((n:ℝ)^3*(r:ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [show (0:ℝ) ≤ (k:ℝ) by positivity]) (by positivity)
    _ = _ := by ring

def prefactorBudget : Prop :=
  ∀ (k n r : ℕ) (delta s : ℝ), 2 ≤ n → 1 ≤ r → 0 < delta → delta < 1 →
    s = ((k:ℝ)+2)*(r:ℝ)*(n:ℝ)/delta → prefactor k n r * (s^27)⁻¹ < delta

theorem checkedPrefactorBudget : prefactorBudget := by
  intro k n r delta s hn hr hDelta hDeltaOne hs
  obtain ⟨hsFour, hsN⟩ := checkedSamplingScale k n r delta s hn hr hDelta hDeltaOne hs
  have hsPos : 0 < s := by linarith
  have hScale : delta*s = ((k:ℝ)+2)*(r:ℝ)*(n:ℝ) := by
    rw [hs]
    field_simp
  have hSquare : (n:ℝ)^2 ≤ s^2 := pow_le_pow_left₀ (by positivity) hsN _
  have hBound := checkedPrefactorBound k n r (by omega) hr
  have hPref : prefactor k n r ≤ 20*delta*s^3 := by
    calc
      _ ≤ 20*((k:ℝ)+2)*(n:ℝ)^3*(r:ℝ) := hBound
      _ = 20*(((k:ℝ)+2)*(r:ℝ)*(n:ℝ))*(n:ℝ)^2 := by ring
      _ ≤ 20*(((k:ℝ)+2)*(r:ℝ)*(n:ℝ))*s^2 :=
        mul_le_mul_of_nonneg_left hSquare (by positivity)
      _ = 20*delta*s^3 := by rw [← hScale]; ring
  have hS3 : (20:ℝ) < s^3 := (by norm_num : (20:ℝ) < 4^3).trans_le
    (pow_le_pow_left₀ (by norm_num) (le_of_lt hsFour) _)
  have hS24 : (20:ℝ) < s^24 := hS3.trans_le (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hPower : 0 < s^27 := by positivity
  calc
    _ ≤ (20*delta*s^3)*(s^27)⁻¹ := mul_le_mul_of_nonneg_right hPref (by positivity)
    _ = (20*delta*s^3)/(s^27) := by rw [div_eq_mul_inv]
    _ < delta := by
      apply (div_lt_iff₀ hPower).2
      calc
        20*delta*s^3 < s^24*delta*s^3 := by gcongr
        _ = delta*s^27 := by ring

end FrontierRL.Successor.Tail
namespace FrontierRL.Successor.Tail

open scoped BigOperators

section Finite

variable {Ω I Y : Type*} [Fintype Ω]

noncomputable def eventMass (w : Ω → ℝ) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω : Ω, if event ω then w ω else 0

private theorem massNonnegative (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (event : Ω → Prop) :
    0 ≤ eventMass w event := by
  classical
  unfold eventMass
  apply Finset.sum_nonneg
  intro ω _
  split <;> simp_all

def massMonotone : Prop :=
  ∀ (w : Ω → ℝ) (a b : Ω → Prop), (∀ ω, 0 ≤ w ω) →
    (∀ ω, a ω → b ω) → eventMass w a ≤ eventMass w b

theorem checkedMassMonotone : massMonotone (Ω := Ω) := by
  intro w a b hw hab
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : a ω
  · simp [ha, hab ω ha]
  · by_cases hb : b ω
    · simpa [ha, hb] using hw ω
    · simp [ha, hb]

def massOr : Prop :=
  ∀ (w : Ω → ℝ) (a b : Ω → Prop), (∀ ω, 0 ≤ w ω) →
    eventMass w (fun ω => a ω ∨ b ω) ≤ eventMass w a + eventMass w b

theorem checkedMassOr : massOr (Ω := Ω) := by
  intro w a b hw
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : a ω <;> by_cases hb : b ω <;> simp [ha, hb, hw ω]

variable [Fintype I]

def finiteUnion : Prop :=
  ∀ (w : Ω → ℝ) (events : I → Ω → Prop), (∀ ω, 0 ≤ w ω) →
    eventMass w (fun ω => ∃ i, events i ω) ≤ ∑ i, eventMass w (events i)

theorem checkedFiniteUnion : finiteUnion (Ω := Ω) (I := I) := by
  intro w events hw
  classical
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hExists : ∃ i, events i ω
  · obtain ⟨i, hi⟩ := hExists
    have hTerm : (if events i ω then w ω else 0) ≤
        ∑ j : I, if events j ω then w ω else 0 := by
      refine Finset.single_le_sum (s := Finset.univ) (f := fun j : I => if events j ω then w ω else 0) ?_ (Finset.mem_univ i)
      · intro j _
        change 0 ≤ if events j ω then w ω else 0
        split <;> simp_all
    simpa [hi, show ∃ j, events j ω from ⟨i, hi⟩] using hTerm
  · simp [hExists]
    apply Finset.sum_nonneg
    intro i _
    split <;> simp_all

def finiteUnionCard : Prop :=
  ∀ (w : Ω → ℝ) (events : I → Ω → Prop) (q : ℝ), (∀ ω, 0 ≤ w ω) →
    (∀ i, eventMass w (events i) ≤ q) →
    eventMass w (fun ω => ∃ i, events i ω) ≤ (Fintype.card I : ℝ)*q

theorem checkedFiniteUnionCard : finiteUnionCard (Ω := Ω) (I := I) := by
  intro w events q hw hEach
  calc
    _ ≤ ∑ i, eventMass w (events i) := checkedFiniteUnion w events hw
    _ ≤ ∑ _i : I, q := Finset.sum_le_sum (fun i _ => hEach i)
    _ = _ := by simp [nsmul_eq_mul]

variable [Fintype Y]

def fiberPartition : Prop :=
  ∀ (w : Ω → ℝ) (ret : Ω → Y) (event : Ω → Prop),
    eventMass w event = ∑ y, eventMass w (fun ω => ret ω = y ∧ event ω)

theorem checkedFiberPartition : fiberPartition (Ω := Ω) (Y := Y) := by
  intro w ret event
  classical
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_eq_single (ret ω)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

-- Conditional bounds are required only on positive-mass retained fibers.
-- A zero-mass fiber has no contribution to the unconditional probability.
def conditionalToUnconditional : Prop :=
  ∀ (w : Ω → ℝ) (ret : Ω → Y) (event : Ω → Prop) (q : ℝ),
    (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 →
    (∀ y, 0 < eventMass w (fun ω => ret ω = y) →
      eventMass w (fun ω => ret ω = y ∧ event ω) /
        eventMass w (fun ω => ret ω = y) ≤ q) →
    eventMass w event ≤ q

theorem checkedConditionalToUnconditional : conditionalToUnconditional (Ω := Ω) (Y := Y) := by
  intro w ret event q hw hTotal hConditional
  have hEach (y : Y) : eventMass w (fun ω => ret ω = y ∧ event ω) ≤
      q * eventMass w (fun ω => ret ω = y) := by
    have hNonnegative := massNonnegative w hw (fun ω => ret ω = y)
    rcases eq_or_lt_of_le hNonnegative with he | hp
    · have hBound := checkedMassMonotone w (fun ω => ret ω = y ∧ event ω)
        (fun ω => ret ω = y) hw (fun _ h => h.1)
      simpa [← he] using hBound
    · exact (div_le_iff₀ hp).mp (hConditional y hp)
  have hPartition : (∑ y, eventMass w (fun ω => ret ω = y)) = 1 := by
    have hF := checkedFiberPartition w ret (fun _ => True)
    have hEq (y : Y) : (fun ω => ret ω = y ∧ True) = (fun ω => ret ω = y) := by
      funext ω
      exact and_true (ret ω = y)
    simp only [hEq] at hF
    have hTrue : eventMass w (fun _ => True) = 1 := by simp [eventMass, hTotal]
    rw [hTrue] at hF
    exact hF.symm
  calc
    eventMass w event = ∑ y, eventMass w (fun ω => ret ω = y ∧ event ω) :=
      checkedFiberPartition w ret event
    _ ≤ ∑ y, q * eventMass w (fun ω => ret ω = y) :=
      Finset.sum_le_sum (fun y _ => hEach y)
    _ = q * (∑ y, eventMass w (fun ω => ret ω = y)) := by rw [Finset.mul_sum]
    _ = q := by rw [hPartition, mul_one]

end Finite
end FrontierRL.Successor.Tail
namespace FrontierRL.Successor.Tail

open scoped BigOperators

abbrev ClipCase (k n : ℕ) := Fin (2*n) × Fin (2*(k+1)) × Fin 2

section Union

variable {Ω Y : Type*} [Fintype Ω] [Fintype Y]

def familyFailure {k n : ℕ} (op : Fin (2*n+1) → Ω → Prop) (mass : Fin n → Ω → Prop)
    (clip : ClipCase k n → Fin n → Ω → Prop) (ω : Ω) : Prop :=
  (∃ i, op i ω) ∨ (∃ j, mass j ω) ∨ ∃ c i, clip c i ω

-- Every clipping event may use its own retained observation. In the application
-- ret depends only on the centering component of c. No independence between
-- different choices of c is needed.
def familiesOfEvents : Prop :=
  ∀ (k n r : ℕ) (w : Ω → ℝ) (op : Fin (2*n+1) → Ω → Prop) (mass : Fin n → Ω → Prop)
    (clip : ClipCase k n → Fin n → Ω → Prop) (ret : ClipCase k n → Ω → Y) (q : ℝ),
    (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 →
    (∀ i, eventMass w (op i) ≤ (2*(n:ℝ))*q) →
    (∀ j, eventMass w (mass j) ≤ 2*q) →
    (∀ c i y, 0 < eventMass w (fun ω => ret c ω = y) →
      eventMass w (fun ω => ret c ω = y ∧ clip c i ω) /
        eventMass w (fun ω => ret c ω = y) ≤ ((n:ℝ)*(r:ℝ)+1)*q) →
    eventMass w (familyFailure op mass clip) ≤ prefactor k n r * q

theorem checkedFamiliesOfEvents : familiesOfEvents (Ω := Ω) (Y := Y) := by
  intro k n r w op mass clip ret q hw hTotal hOperator hMass hClip
  have hOp := checkedFiniteUnionCard w op ((2*(n:ℝ))*q) hw hOperator
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hOp
  have hM := checkedFiniteUnionCard w mass (2*q) hw hMass
  simp only [Fintype.card_fin] at hM
  have hClipEndpoint (c : ClipCase k n) (i : Fin n) :
      eventMass w (clip c i) ≤ ((n:ℝ)*(r:ℝ)+1)*q :=
    checkedConditionalToUnconditional w (ret c) (clip c i) (((n:ℝ)*(r:ℝ)+1)*q)
      hw hTotal (hClip c i)
  have hClipCase (c : ClipCase k n) :
      eventMass w (fun ω => ∃ i, clip c i ω) ≤ (n:ℝ)*(((n:ℝ)*(r:ℝ)+1)*q) := by
    simpa only [Fintype.card_fin] using
      checkedFiniteUnionCard w (clip c) (((n:ℝ)*(r:ℝ)+1)*q) hw (hClipEndpoint c)
  have hClipUnion := checkedFiniteUnionCard w (fun c ω => ∃ i, clip c i ω)
    ((n:ℝ)*(((n:ℝ)*(r:ℝ)+1)*q)) hw hClipCase
  simp only [ClipCase, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one] at hClipUnion
  unfold familyFailure
  have hFirst := checkedMassOr w (fun ω => ∃ i, op i ω)
    (fun ω => (∃ j, mass j ω) ∨ ∃ c i, clip c i ω) hw
  have hSecond := checkedMassOr w (fun ω => ∃ j, mass j ω)
    (fun ω => ∃ c i, clip c i ω) hw
  calc
    _ ≤ eventMass w (fun ω => ∃ i, op i ω) +
        eventMass w (fun ω => (∃ j, mass j ω) ∨ ∃ c i, clip c i ω) := hFirst
    _ ≤ (2*(n:ℝ)+1)*((2*(n:ℝ))*q) +
        ((n:ℝ)*(2*q) + (2*(n:ℝ)*(2*((k:ℝ)+1))*2)*((n:ℝ)*(((n:ℝ)*(r:ℝ)+1)*q))) := by
      apply add_le_add hOp
      apply hSecond.trans
      apply add_le_add hM
      convert hClipUnion using 1; ring
    _ = _ := by unfold prefactor; ring

end Union

section Final

variable {Ω : Type*} [Fintype Ω]

def complementMass : Prop :=
  ∀ (w : Ω → ℝ) (event : Ω → Prop),
    eventMass w event + eventMass w (fun ω => ¬event ω) = ∑ ω, w ω

theorem checkedComplementMass : complementMass (Ω := Ω) := by
  intro w event
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : event ω <;> simp [h]

variable {Y : Type*} [Fintype Y]

noncomputable def rawTail (L eta : ℝ) : ℝ :=
  Real.exp (-((16*eta)^2 / (2*(4*L+2*L*(16*eta)/3))))

def simultaneousTail : Prop :=
  ∀ (k n r : ℕ) (w : Ω → ℝ) (op : Fin (2*n+1) → Ω → Prop) (mass : Fin n → Ω → Prop)
    (clip : ClipCase k n → Fin n → Ω → Prop) (ret : ClipCase k n → Ω → Y)
    (delta s H T L eta deltaGap : ℝ),
    2 ≤ n → 1 ≤ r → 0 < delta → delta < 1 → 0 < L → 0 ≤ eta →
    s = ((k:ℝ)+2)*(r:ℝ)*(n:ℝ)/delta → eta^2 = L*Real.log s →
    1 ≤ H → H ≤ T → H*T*eta ≤ (1/8192 : ℝ)*min 1 deltaGap →
    (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 →
    (∀ i, eventMass w (op i) ≤ (2*(n:ℝ))*rawTail L eta) →
    (∀ j, eventMass w (mass j) ≤ 2*rawTail L eta) →
    (∀ c i y, 0 < eventMass w (fun ω => ret c ω = y) →
      eventMass w (fun ω => ret c ω = y ∧ clip c i ω) /
        eventMass w (fun ω => ret c ω = y) ≤ ((n:ℝ)*(r:ℝ)+1)*rawTail L eta) →
    eventMass w (familyFailure op mass clip) < delta ∧
    1-delta < eventMass w (fun ω => ¬familyFailure op mass clip ω)

theorem checkedSimultaneousTail : simultaneousTail (Ω := Ω) (Y := Y) := by
  intro k n r w op mass clip ret delta s H T L eta deltaGap hn hr hd hdOne hL he hs hEta
    hH hHT hSmall hw hTotal hOp hMass hClip
  have hT := checkedAuditSmallness H T eta deltaGap hH hHT he hSmall
  obtain ⟨hsFour, _⟩ := checkedSamplingScale k n r delta s hn hr hd hdOne hs
  have hExp : rawTail L eta ≤ (s^27)⁻¹ :=
    checkedBernsteinProxy L eta s hL (by linarith) he hT hEta
  have hFamily := checkedFamiliesOfEvents k n r w op mass clip ret (rawTail L eta)
    hw hTotal hOp hMass hClip
  have hPref : 0 ≤ prefactor k n r := by unfold prefactor; positivity
  have hFail := (hFamily.trans (mul_le_mul_of_nonneg_left hExp hPref)).trans_lt
    (checkedPrefactorBudget k n r delta s hn hr hd hdOne hs)
  have hComplement := checkedComplementMass w (familyFailure op mass clip)
  rw [hTotal] at hComplement
  exact ⟨hFail, by linarith⟩

end Final
end FrontierRL.Successor.Tail

namespace FrontierRL.Successor.Stability

open FrontierRL.Successor.Clip

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def embed (ν : ι → ℝ) :
    (ι → V) →ₗ[ℝ] PiLp 2 (fun _ : ι => V) where
  toFun F := WithLp.toLp 2 (fun i => Real.sqrt (ν i) • F i)
  map_add' F G := by
    apply PiLp.ext
    intro i
    change Real.sqrt (ν i) • (F i + G i) = _
    rw [smul_add]
    rfl
  map_smul' c F := by
    apply PiLp.ext
    intro i
    change Real.sqrt (ν i) • c • F i = c • Real.sqrt (ν i) • F i
    exact smul_comm _ _ _

theorem embed_norm (ν : ι → ℝ) (hν : ∀ i, 0 ≤ ν i) (F : ι → V) :
    ‖embed ν F‖ = weightedArrayNorm ν F := by
  rw [PiLp.norm_eq_of_L2, weightedArrayNorm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ‖Real.sqrt (ν i) • F i‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hν i)]

theorem entry_bound (ν : ι → ℝ) (hν : ∀ i, 0 ≤ ν i) (F : ι → V) (j : ι) :
    Real.sqrt (ν j) * ‖F j‖ ≤ weightedArrayNorm ν F := by
  have h := PiLp.norm_apply_le (embed ν F) j
  rw [embed_norm ν hν] at h
  change ‖Real.sqrt (ν j) • F j‖ ≤ _ at h
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h

theorem array_triangle (ν : ι → ℝ) (hν : ∀ i, 0 ≤ ν i) (F G : ι → V) :
    weightedArrayNorm ν F ≤ weightedArrayNorm ν G + weightedArrayNorm ν (F - G) := by
  rw [← embed_norm ν hν, ← embed_norm ν hν, ← embed_norm ν hν, map_sub]
  linarith only [norm_sub_norm_le (embed ν F) (embed ν G)]

noncomputable def rotate (O : V →ₗ[ℝ] V) (G : ι → V) : ι → V := fun i => O (G i)

theorem rotate_norm (ν : ι → ℝ) (O : V →ₗ[ℝ] V)
    (hO : ∀ v, ‖O v‖ = ‖v‖) (F : ι → V) :
    weightedArrayNorm ν (rotate O F) = weightedArrayNorm ν F := by
  simp only [weightedArrayNorm, rotate, hO]

def knotTransfer (ν : ι → ℝ) (O : V →ₗ[ℝ] V) (E : (ι → V) →ₗ[ℝ] (ι → V))
    (F G : ι → V) (b K e : ℝ) : Prop :=
  (∀ i, 0 ≤ ν i) → (∀ v, ‖O v‖ = ‖v‖) →
  (∀ X, E (rotate O X) = rotate O (E X)) →
  0 ≤ b → 0 ≤ K → 0 ≤ e →
  (∀ i, ‖F i‖ ≤ b) →
  (∀ X, weightedArrayNorm ν (E X) ≤ e * weightedArrayNorm ν X) →
  (∀ t ∈ positiveRadii G, weightedArrayNorm ν (E (clipArray t G)) ≤ K * t) →
  weightedArrayNorm ν (E F) ≤ K * b + e * weightedArrayNorm ν (F - rotate O G)

theorem checkedKnotTransfer (ν : ι → ℝ) (O : V →ₗ[ℝ] V)
    (E : (ι → V) →ₗ[ℝ] (ι → V)) (F G : ι → V) (b K e : ℝ) :
    knotTransfer ν O E F G b K e := by
  intro hν hO hcomm hb hK he hF hE hk
  let L := (embed ν).comp E
  have hv : ∀ t ∈ positiveRadii G, ‖L (clipArray t G)‖ ≤ K * t := by
    intro t ht
    simpa only [L, LinearMap.comp_apply, embed_norm ν hν] using hk t ht
  have hu := (checkedFiniteRadiusUnion L G K).2 hK hv b hb
  simp only [L, LinearMap.comp_apply, embed_norm ν hν] at hu
  let C := rotate O (clipArray b G)
  have hC : weightedArrayNorm ν (E C) ≤ K * b := by
    unfold C
    rwa [hcomm, rotate_norm ν O hO]
  have hc : weightedArrayNorm ν (F - C) ≤ weightedArrayNorm ν (F - rotate O G) :=
    checkedWeightedTransformedNonexpansive O ν b F G hO hν hb hF
  apply (array_triangle ν hν (E F) (E C)).trans
  rw [← map_sub]
  exact add_le_add hC ((hE _).trans (mul_le_mul_of_nonneg_left hc he))

end FrontierRL.Successor.Stability
namespace FrontierRL.Successor.Stability

open FrontierRL.Successor.Clip

variable {ι V S : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

-- Each s collects one power and one side of the singular equations.
-- The comparison uses one alignment O for both sides.
structure Comparison (ν : ι → ℝ) (j : ι) (H T Δ η B : ℝ)
    (X : S → (ι → V) →ₗ[ℝ] (ι → V)) (U : S → ι → V) where
  Y : S → (ι → V) →ₗ[ℝ] (ι → V)
  E : S → (ι → V) →ₗ[ℝ] (ι → V)
  U₀ : S → ι → V
  O : V →ₗ[ℝ] V
  isometry : ∀ v, ‖O v‖ = ‖v‖
  commuteE : ∀ s F, E s (rotate O F) = rotate O (E s F)
  commuteY : ∀ s F, Y s (rotate O F) = rotate O (Y s F)
  small : ∀ s F, weightedArrayNorm ν (E s F) ≤ 32 * η * weightedArrayNorm ν F
  power : ∀ s F, weightedArrayNorm ν (Y s F) ≤ 4 * H * weightedArrayNorm ν F
  knots : ∀ s, ∀ b ∈ positiveRadii (Y s (U₀ s)),
    weightedArrayNorm ν (E s (clipArray b (Y s (U₀ s)))) ≤
      16 * η * Real.sqrt (ν j) * b
  telescope : ∀ d : ℝ, 0 ≤ d →
    (∀ s, weightedArrayNorm ν (E s (X s (U s))) ≤ d) →
    ∀ s, weightedArrayNorm ν (X s (U s) - Y s (U s)) ≤ 6 * T * d
  alignment : ∀ d : ℝ, 0 ≤ d →
    (∀ s, weightedArrayNorm ν (X s (U s) - Y s (U s)) ≤ 6 * T * d) →
    ∀ s, weightedArrayNorm ν (U s - rotate O (U₀ s)) ≤ 16 * T * d / Δ
  row : ∀ s i, ‖X s (U s) i‖ ≤ 4 * H * B

theorem alignedEstimate {ν : ι → ℝ} {j : ι} {H T Δ η B d : ℝ}
    {X : S → (ι → V) →ₗ[ℝ] (ι → V)} {U : S → ι → V}
    (c : Comparison ν j H T Δ η B X U)
    (hν : ∀ i, 0 ≤ ν i) (hH : 0 ≤ H) (hT : 0 ≤ T) (hΔ : 0 < Δ) (hgap : Δ ≤ H)
    (hd : 0 ≤ d) (hres : ∀ s, weightedArrayNorm ν (c.E s (X s (U s))) ≤ d)
    (s : S) :
    weightedArrayNorm ν (X s (U s) - rotate c.O (c.Y s (c.U₀ s))) ≤
      70 * H * T * d / Δ := by
  have hr := c.telescope d hd hres
  have ha := c.alignment d hd hr s
  have hy := (c.power s _).trans (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4 * H))
  rw [map_sub, c.commuteY] at hy
  have ht := array_triangle ν hν (X s (U s) - rotate c.O (c.Y s (c.U₀ s)))
    (c.Y s (U s) - rotate c.O (c.Y s (c.U₀ s)))
  rw [sub_sub_sub_cancel_right] at ht
  apply ht.trans
  apply (add_le_add hy (hr s)).trans
  have hdiff := mul_le_mul_of_nonneg_right hgap (by positivity : 0 ≤ 6 * T * d)
  field_simp
  linarith only [hdiff]

theorem firstAbsorption {H T Δ η B v d : ℝ}
    (hH : 0 < H) (hT : 0 < T) (hΔ : 0 < Δ)
    (hη : 0 ≤ η) (hd : 0 ≤ d) (hsmall : 8192 * (H * T * η) ≤ Δ)
    (h : d ≤ 16 * η * v * (4 * H * B) + 32 * η * (70 * H * T * d / Δ)) :
    d ≤ 128 * η * v * H * B := by
  have hcoef : 32 * η * (70 * H * T * d / Δ) ≤ d / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hΔ (by norm_num : (0 : ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_right hsmall hd,
      show 0 ≤ H * T * η * d by positivity]
  linarith only [h, hcoef]

variable [Fintype S] [Nonempty S]

def centeredRow (ν : ι → ℝ) (j : ι) (H T Δ η B : ℝ)
    (X : S → (ι → V) →ₗ[ℝ] (ι → V)) (U : S → ι → V)
    (c : Comparison ν j H T Δ η B X U) : Prop :=
  (∀ i, 0 < ν i) → 0 < H → 0 < T → 0 < Δ → Δ ≤ H → 0 ≤ η → 0 ≤ B →
  8192 * (H * T * η) ≤ Δ → ∀ s, ‖c.E s (X s (U s)) j‖ ≤ 128 * η * H * B

theorem checkedCenteredRow (ν : ι → ℝ) (j : ι) (H T Δ η B : ℝ)
    (X : S → (ι → V) →ₗ[ℝ] (ι → V)) (U : S → ι → V)
    (c : Comparison ν j H T Δ η B X U) : centeredRow ν j H T Δ η B X U c := by
  intro hν hH hT hΔ hgap hη hB hsmall
  let f (s : S) := weightedArrayNorm ν (c.E s (X s (U s)))
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hres : ∀ s, f s ≤ f m := fun s => hm s (Finset.mem_univ _)
  have hd : 0 ≤ f m := Real.sqrt_nonneg _
  have hn : ∀ i, 0 ≤ ν i := fun i => (hν i).le
  have hal := alignedEstimate c hn hH.le hT.le hΔ hgap hd hres m
  have h1 : f m ≤ 16 * η * Real.sqrt (ν j) * (4 * H * B) +
      32 * η * (70 * H * T * f m / Δ) := by
    apply (checkedKnotTransfer ν c.O (c.E m) (X m (U m)) (c.Y m (c.U₀ m))
      (4 * H * B) (16 * η * Real.sqrt (ν j)) (32 * η) hn c.isometry (c.commuteE m)
      (by positivity) (by positivity) (by positivity) (c.row m) (c.small m) (c.knots m)).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hal (by positivity))
  have h2 := firstAbsorption hH hT hΔ hη hd hsmall h1
  intro s
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (hν j))
  apply (entry_bound ν hn (c.E s (X s (U s))) j).trans
  apply (hres s).trans
  exact h2.trans_eq (by ring)

end FrontierRL.Successor.Stability
namespace FrontierRL.Successor.Stability

open FrontierRL.Successor.Clip

variable {ι V S : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

-- Algebraic facts about one empirical singular block.
structure Truncation (ν : ι → ℝ) (H T Δ η σ W B : ℝ)
    (X : S → (ι → V) →ₗ[ℝ] (ι → V)) (U : S → ι → V) where
  -- Uncentered transition errors in either orientation.
  D : S → (ι → V) →ₗ[ℝ] (ι → V)
  localCopy : ∀ j s, ∃ c : Comparison ν j H T Δ η B X U,
    ∀ F, c.E s F j = D s F j
  -- Error of the power-resolvent on the empirical singular frames.
  residual : Bool → ι → V
  population : ∀ z : ℝ, 0 ≤ z →
    (∀ s i, ‖D s (X s (U s)) i‖ ≤ z) →
    ∀ side i, ‖residual side i‖ ≤ 2 * T * z
  -- A singular equation at a row of maximal length.
  σhat : ℝ
  weyl : σ - 96 * (H * T * η) ≤ σhat
  equation : ∃ side i, ∃ m : V, ‖m‖ ≤ W ∧ σhat * B ≤ ‖m + residual side i‖
  -- Two spectral complements for the self-adjoint dilations.
  complement₁ : ℝ
  complement₂ : ℝ
  sep₁ : (Δ - 96 * (H * T * η)) * complement₁ ≤ 96 * (H * T * η)
  sep₂ : (Δ - 96 * (H * T * η)) * complement₂ ≤ 96 * (H * T * η)
  projectors : ℝ
  block : projectors ≤ 2 * (complement₁ + complement₂)

variable [Fintype S] [Nonempty S]

theorem frame_error {ν : ι → ℝ} {H T Δ η σ W B : ℝ}
    {X : S → (ι → V) →ₗ[ℝ] (ι → V)} {U : S → ι → V}
    (t : Truncation ν H T Δ η σ W B X U)
    (hν : ∀ i, 0 < ν i) (hH : 0 < H) (hT : 0 < T)
    (hΔ : 0 < Δ) (hgap : Δ ≤ H) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hsmall : 8192 * (H * T * η) ≤ Δ) :
    ∀ side i, ‖t.residual side i‖ ≤ 256 * (H * T * η) * B := by
  have rows : ∀ s i, ‖t.D s (X s (U s)) i‖ ≤ 128 * η * H * B := by
    intro s i
    obtain ⟨c, same⟩ := t.localCopy i s
    rw [← same]
    exact checkedCenteredRow ν i H T Δ η B X U c hν hH hT hΔ hgap hη hB hsmall s
  intro side i
  apply (t.population _ (by positivity) rows side i).trans_eq
  ring

omit [Fintype S] [Nonempty S] in
theorem projection_error {ν : ι → ℝ} {H T Δ η σ W B : ℝ}
    {X : S → (ι → V) →ₗ[ℝ] (ι → V)} {U : S → ι → V}
    (t : Truncation ν H T Δ η σ W B X U)
    (hΔ : 0 < Δ) (he : 0 ≤ H * T * η)
    (hsmall : 8192 * (H * T * η) ≤ Δ) :
    t.projectors ≤ 448 * (H * T * η) / Δ := by
  let e := H * T * η
  have sep : 0 < Δ - 96 * e := by
    dsimp [e]
    linarith
  have side : ∀ x : ℝ, (Δ - 96 * e) * x ≤ 96 * e → x ≤ 112 * e / Δ := by
    intro x hx
    apply le_of_mul_le_mul_left _ sep
    apply hx.trans
    rw [← mul_div_assoc, le_div_iff₀ hΔ]
    have h : 8192 * e ≤ Δ := hsmall
    have hp : 0 ≤ e := he
    linarith only [mul_le_mul_of_nonneg_right h hp, sq_nonneg e]
  exact t.block.trans (by
    change 2 * (t.complement₁ + t.complement₂) ≤ 448 * e / Δ
    have hl := side _ t.sep₁
    have hr := side _ t.sep₂
    have hid : 448 * e / Δ = 2 * (112 * e / Δ + 112 * e / Δ) := by ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left (add_le_add hl hr) (by norm_num))

def localTruncation (ν : ι → ℝ) (H T Δ η σ W B : ℝ)
    (X : S → (ι → V) →ₗ[ℝ] (ι → V)) (U : S → ι → V)
    (t : Truncation ν H T Δ η σ W B X U) : Prop :=
  (∀ i, 0 < ν i) → 0 < H → H ≤ T → 0 < Δ → Δ ≤ σ → σ ≤ H →
  0 ≤ η → 0 ≤ W → 0 ≤ B → 8192 * (H * T * η) ≤ min 1 Δ →
  σ * B ≤ 2 * W ∧
  ∀ (i : ι) (left right : ℝ), |left| ≤ ‖t.residual false i‖ →
    |right| ≤ W * t.projectors →
    |left + right| ≤ 1024 * W * (H * T * η) / Δ

theorem checkedLocalTruncation (ν : ι → ℝ) (H T Δ η σ W B : ℝ)
    (X : S → (ι → V) →ₗ[ℝ] (ι → V)) (U : S → ι → V)
    (t : Truncation ν H T Δ η σ W B X U) :
    localTruncation ν H T Δ η σ W B X U t := by
  intro hν hH ht hΔ hσ htop hη hW hB hsmall
  have hT := lt_of_lt_of_le hH ht
  have hgap := hsmall.trans (min_le_right _ _)
  have he : 0 ≤ H * T * η := by positivity
  have hr := frame_error t hν hH hT hΔ (hσ.trans htop) hη hB hgap
  have hproj := projection_error t hΔ he hgap
  have hb : σ * B ≤ 2 * W := by
    obtain ⟨o, i, m, hw, h⟩ := t.equation
    have bound := h.trans ((norm_add_le m _).trans (add_le_add hw (hr o i)))
    linarith only [bound, mul_le_mul_of_nonneg_right t.weyl hB,
      mul_le_mul_of_nonneg_right (hgap.trans hσ) hB, mul_nonneg he hB]
  refine ⟨hb, ?_⟩
  intro i a b ha hb'
  have h1 : |a| * Δ ≤ 512 * W * (H * T * η) := by
    have hbd := (mul_le_mul_of_nonneg_right hσ hB).trans hb
    have hx := mul_le_mul_of_nonneg_right (ha.trans (hr false i)) hΔ.le
    linarith only [hx, mul_le_mul_of_nonneg_right hbd he]
  have h2 : |b| * Δ ≤ 448 * W * (H * T * η) := by
    have hpr := (le_div_iff₀ hΔ).mp hproj
    linarith only [mul_le_mul_of_nonneg_right hb' hΔ.le, mul_le_mul_of_nonneg_left hpr hW]
  apply (abs_add_le a b).trans
  rw [le_div_iff₀ hΔ]
  linarith only [h1, h2, mul_nonneg hW he]

theorem rate_comparison {H T Δ η σ W : ℝ}
    (hH : 0 < H) (ht : H ≤ T) (hΔ : 0 < Δ) (hσ : 0 < σ) (htop : σ ≤ H)
    (hη : 0 ≤ η) (hW : 0 ≤ W) :
    H * T * η ≤ T ^ 2 * η ∧
    1024 * W * (H * T * η) / Δ ≤
      1024 * (H * W / (σ * Δ)) * (T ^ 2 * η) := by
  have hT : 0 < T := hH.trans_le ht
  constructor
  · rw [sq]
    gcongr
  field_simp
  have hh := mul_le_mul_of_nonneg_right (htop.trans ht)
    (by positivity : 0 ≤ W * η)
  linarith only [hh]

def frozenTruncation (ν : ι → ℝ) (H T Δ η σ W B : ℝ)
    (X : S → (ι → V) →ₗ[ℝ] (ι → V)) (U : S → ι → V)
    (t : Truncation ν H T Δ η σ W B X U) : Prop :=
  (∀ i, 0 < ν i) → 0 < H → H ≤ T → 0 < Δ → Δ ≤ σ → σ ≤ H →
  0 ≤ η → 0 ≤ W → 0 ≤ B → T ^ 2 * η ≤ (1 / 8192) * min 1 Δ →
  ∀ (i : ι) (left right : ℝ), |left| ≤ ‖t.residual false i‖ →
    |right| ≤ W * t.projectors →
    |left + right| ≤ 1024 * (H * W / (σ * Δ)) * (T ^ 2 * η)

theorem checkedFrozenTruncation (ν : ι → ℝ) (H T Δ η σ W B : ℝ)
    (X : S → (ι → V) →ₗ[ℝ] (ι → V)) (U : S → ι → V)
    (t : Truncation ν H T Δ η σ W B X U) :
    frozenTruncation ν H T Δ η σ W B X U t := by
  intro hν hH ht hΔ hσ htop hη hW hB hsmall i a b ha hb
  obtain ⟨hc, hr⟩ := rate_comparison hH ht hΔ (hΔ.trans_le hσ) htop hη hW
  have hx : 8192 * (H * T * η) ≤ min 1 Δ := by linarith only [hc, hsmall]
  exact ((checkedLocalTruncation ν H T Δ η σ W B X U t hν hH ht hΔ hσ htop hη hW hB hx).2
    i a b ha hb).trans hr

end FrontierRL.Successor.Stability
namespace FrontierRL.Successor.Stability

open scoped InnerProductSpace

variable {ι V S A : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

-- The output operators return physical coordinates. R and Rhat act on the
-- weighted input space, and Z gives the empirical right-frame coordinates.
structure SingularAction {ν : ι → ℝ} {H T Δ η σ W B : ℝ}
    {X : S → (ι → V) →ₗ[ℝ] (ι → V)} {U : S → ι → V}
    (t : Truncation ν H T Δ η σ W B X U)
    (M Mhat : A →ₗ[ℝ] (ι → ℝ)) (R Rhat : A →ₗ[ℝ] A) where
  Z : A →ₗ[ℝ] V
  contraction : ∀ f, ‖Z f‖ ≤ ‖f‖
  action : ∀ f i, Mhat (Rhat f) i - M (Rhat f) i = ⟪t.residual false i, Z f⟫_ℝ
  base : ∀ f i, |M f i| ≤ W * ‖f‖
  bound : ∀ f, ‖f‖ ≤ 1 → ‖Rhat f - R f‖ ≤ t.projectors

def rowBound (M Mhat : A →ₗ[ℝ] (ι → ℝ)) (R Rhat : A →ₗ[ℝ] A) (a : ℝ) : Prop :=
  ∀ f, ‖f‖ ≤ 1 → ∀ i, |Mhat (Rhat f) i - M (R f) i| ≤ a

variable [Fintype S] [Nonempty S]

theorem action_bound {ν : ι → ℝ} {H T Δ η σ W B : ℝ}
    {X : S → (ι → V) →ₗ[ℝ] (ι → V)} {U : S → ι → V}
    {t : Truncation ν H T Δ η σ W B X U}
    {M Mhat : A →ₗ[ℝ] (ι → ℝ)} {R Rhat : A →ₗ[ℝ] A}
    (b : SingularAction t M Mhat R Rhat)
    (hν : ∀ i, 0 < ν i) (hH : 0 < H) (ht : H ≤ T)
    (hΔ : 0 < Δ) (hσ : Δ ≤ σ) (hmax : σ ≤ H) (hη : 0 ≤ η)
    (hW : 0 ≤ W) (hB : 0 ≤ B) (hsmall : 8192 * (H * T * η) ≤ min 1 Δ) :
    rowBound M Mhat R Rhat (1024 * W * (H * T * η) / Δ) := by
  have est := (checkedLocalTruncation ν H T Δ η σ W B X U t
    hν hH ht hΔ hσ hmax hη hW hB hsmall).2
  intro f hf i
  have hl : |Mhat (Rhat f) i - M (Rhat f) i| ≤ ‖t.residual false i‖ := by
    rw [b.action]
    apply (abs_real_inner_le_norm _ _).trans
    exact mul_le_of_le_one_right (norm_nonneg _) ((b.contraction f).trans hf)
  have hr := (b.base (Rhat f - R f) i).trans
    (mul_le_mul_of_nonneg_left (b.bound f hf) hW)
  rw [map_sub, Pi.sub_apply] at hr
  have h := est i _ _ hl hr
  rwa [sub_add_sub_cancel] at h

end FrontierRL.Successor.Stability
namespace FrontierRL.Successor.Stability

open FrontierRL.Successor.Tail

variable {Ω Y Λ : Type*} [Fintype Ω] [Fintype Y] [Fintype Λ]

theorem forgetAlternatives (w : Ω → ℝ) (p : Λ → ℝ) (obs : Ω → Λ)
    (hp : ∀ x, eventMass w (fun ω => obs ω = x) = p x) (event : Λ → Prop) :
    eventMass w (fun ω => event (obs ω)) = eventMass p event := by
  classical
  rw [checkedFiberPartition w obs]
  conv => rhs; unfold eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : event x
  · rw [if_pos hx, ← hp]
    congr 1
    funext ω
    exact propext ⟨And.left, fun he => ⟨he, he.symm ▸ hx⟩⟩
  · rw [if_neg hx]
    have hzero : ∀ ω, ¬(obs ω = x ∧ event (obs ω)) := by
      rintro ω ⟨he, ha⟩
      exact hx (he ▸ ha)
    simp only [eventMass, if_neg (hzero _), Finset.sum_const_zero]

variable {V A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

-- All spaces and operators vary universally. Events on the augmented draws
-- may depend on companions. The two truncations only use the original law.
def highProbabilityReduction : Prop :=
  ∀ (k n r : ℕ) (ν : Fin n → ℝ)
    (w : Ω → ℝ) (p : Λ → ℝ) (obs : Ω → Λ)
    (op : Fin (2*n+1) → Ω → Prop) (mass : Fin n → Ω → Prop)
    (clip : ClipCase k n → Fin n → Ω → Prop) (ret : ClipCase k n → Ω → Y)
    (δ s H T L η Δ σ W : ℝ)
    (M : A →ₗ[ℝ] (Fin n → ℝ)) (Mhat : Λ → A →ₗ[ℝ] (Fin n → ℝ))
    (R : A →ₗ[ℝ] A) (Rhat : Λ → A →ₗ[ℝ] A),
    2 ≤ n → 1 ≤ r → 0 < δ → δ < 1 → 0 < L → 0 ≤ η →
    s = ((k:ℝ)+2)*(r:ℝ)*(n:ℝ)/δ → η^2 = L * Real.log s →
    (∀ i, 0 < ν i) → 1 ≤ H → H ≤ T → 0 < Δ → Δ ≤ σ → σ ≤ H → 0 ≤ W →
    H * T * η ≤ (1/8192 : ℝ) * min 1 Δ →
    (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 →
    (∀ x, eventMass w (fun ω => obs ω = x) = p x) →
    (∀ i, eventMass w (op i) ≤ (2*(n:ℝ))*rawTail L η) →
    (∀ j, eventMass w (mass j) ≤ 2*rawTail L η) →
    (∀ c i y, 0 < eventMass w (fun ω => ret c ω = y) →
      eventMass w (fun ω => ret c ω = y ∧ clip c i ω) /
        eventMass w (fun ω => ret c ω = y) ≤ ((n:ℝ)*(r:ℝ)+1)*rawTail L η) →
    (∀ ω, ¬ familyFailure op mass clip ω →
      ∃ (B : ℝ) (X : Fin (2*(k+1)) → (Fin n → V) →ₗ[ℝ] (Fin n → V))
        (U : Fin (2*(k+1)) → Fin n → V) (t : Truncation ν H T Δ η σ W B X U),
        0 ≤ B ∧ Nonempty (SingularAction t M (Mhat (obs ω)) R (Rhat (obs ω)))) →
    1 - δ < eventMass p (fun x =>
      rowBound M (Mhat x) R (Rhat x) (1024 * W * (H * T * η) / Δ) ∧
      rowBound M (Mhat x) R (Rhat x) (1024 * (H * W / (σ * Δ)) * (T ^ 2 * η)))

theorem checkedHighProbabilityReduction :
    highProbabilityReduction (Ω := Ω) (Y := Y) (Λ := Λ) (V := V) (A := A) := by
  intro k n r ν w p obs op mass clip ret δ s H T L η Δ σ W M Mhat R Rhat
    hn hr hd hd' hL he hs hη hν hH hT hΔ hσ hmax hW hsmall hw htotal hp
    hop hmass hclip hdata
  have h := (checkedSimultaneousTail k n r w op mass clip ret δ s H T L η Δ
    hn hr hd hd' hL he hs hη hH hT hsmall hw htotal hop hmass hclip).2
  rw [← forgetAlternatives w p obs hp]
  apply h.trans_le
  apply checkedMassMonotone w _ _ hw
  intro ω hgood
  obtain ⟨B, X, U, t, hB, ⟨b⟩⟩ := hdata ω hgood
  have hpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hbound := action_bound b hν hpos hT hΔ hσ hmax he hW hB (by linarith only [hsmall])
  refine ⟨hbound, ?_⟩
  intro f hf i
  exact (hbound f hf i).trans (rate_comparison hpos hT hΔ (hΔ.trans_le hσ) hmax he hW).2

end FrontierRL.Successor.Stability
-- The public targets quantify the finite dimensions, operators and laws.
-- Sections in the accompanying paper give the concrete matrix instantiations.
namespace FrontierRL.Successor.Certificate

def realizedProductLaw : Prop :=
  ∀ {S : Type} {I : Type} [Fintype S]
    [DecidableEq S] [Fintype I] [DecidableEq I] (rows : I → S → ℝ),
    (∀ (i : I), Center.rowLaw (rows i)) →
      ∀ (j : S), Center.realizedProductLaw rows j

theorem checkedRealizedProductLaw : realizedProductLaw :=
  @Center.checkedRealizedProductLaw

def conditionalProductLaw : Prop :=
  ∀ {S : Type} {I : Type} [DecidableEq S]
    [Fintype I] [DecidableEq I] (rows : I → S → ℝ) (j : S),
    Center.conditionalProductLaw rows j

theorem checkedConditionalProductLaw : conditionalProductLaw :=
  @Center.checkedConditionalProductLaw

def exactEmpiricalColumn : Prop :=
  ∀ {S : Type} [DecidableEq S] (rows : S → S → ℝ)
    (j : S) (counts : S → ℕ),
    (∀ (x : S), 0 < counts x) →
      ∀ (b : (x : S) → Fin (counts x) → Bool) (y : (x : S) → Fin (counts x) → S),
        (∀ (x : S) (i : Fin (counts x)), 0 < Center.jointMass (rows x) j (b x i) (y x i)) →
          Center.exactEmpiricalColumn rows j counts b y

theorem checkedExactEmpiricalColumn : exactEmpiricalColumn :=
  @Center.checkedExactEmpiricalColumn

def forwardAction : Prop :=
  ∀ {S : Type} {K : Type} [Fintype S]
    [DecidableEq S] (F : S → K → ℝ) (j y x : S) (b : Bool) (p Z : ℝ) (u : S) (a : K),
    ∑ v, Center.residualSample j y b p Z u x v * F v a =
      Center.forwardVector F j y x b p Z u a

theorem checkedForwardAction : forwardAction :=
  @Center.checkedForwardAction

def adjointAction : Prop :=
  ∀ {S : Type} {K : Type} [Fintype S]
    [DecidableEq S] (F : S → K → ℝ) (weight : S → ℝ) (j y x : S) (b : Bool) (p Z : ℝ) (u : S) (a : K),
    ∑ v, weight v / weight u * Center.residualSample j y b p Z v x u * F v a =
      Center.adjointVector F weight j y x b p Z u a

theorem checkedAdjointAction : adjointAction :=
  @Center.checkedAdjointAction

def conditionalVectorMean : Prop :=
  ∀ {S : Type} [DecidableEq S] {K : Type}
    (forward : Bool) (F : S → K → ℝ) (weight : S → ℝ) (j y x : S) (p Z : ℝ),
    Center.conditionalVectorMean forward F weight j y x p Z

theorem checkedConditionalVectorMean : conditionalVectorMean :=
  @Center.checkedConditionalVectorMean

def columnEnvelope : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S]
    {K : Type} [Fintype K] (forward : Bool) (F : S → K → ℝ) (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ)
    (L radius : ℝ),
    (∀ (x : S), Center.rowLaw (P x)) →
      Center.edgeBudget P weight counts L →
        (∀ (u : S), 0 < weight u) →
          (∀ (u : S), 0 < counts u) →
            0 ≤ L →
              (∀ (u : S), Center.rowSquare F u ≤ radius ^ 2) →
                ∀ (j y x : S) (b : Bool),
                  0 < Center.jointMass (P x) j b y →
                    Center.columnEnvelope forward F P weight counts L radius j y x b

theorem checkedColumnEnvelope : columnEnvelope :=
  @Center.checkedColumnEnvelope

def totalConditionalMoment : Prop :=
  ∀ {S : Type} {K : Type} [Fintype S]
    [DecidableEq S] [Fintype K] (forward : Bool) (F : S → K → ℝ) (P : S → S → ℝ) (weight : S → ℝ)
    (counts : S → ℕ) (L radius : ℝ),
    (∀ (x : S), Center.rowLaw (P x)) →
      Center.edgeBudget P weight counts L →
        (∀ (u : S), 0 < weight u) →
          (∀ (u : S), 0 < counts u) →
            0 ≤ L →
              (∀ (u : S), Center.rowSquare F u ≤ radius ^ 2) →
                ∀ (j : S),
                  ∑ x, weight x * P x j = weight j →
                    ∀ (y : (x : S) → Fin (counts x) → S),
                      (∀ (x : S) (i : Fin (counts x)), 0 < Center.companionMass (P x) j (y x i)) →
                        Center.totalConditionalMoment forward F P weight counts j y ≤
                          4 * L * weight j * radius ^ 2

theorem checkedTotalConditionalMoment : totalConditionalMoment :=
  @Center.checkedTotalConditionalMoment

def rowConditionalProduct : Prop :=
  ∀ {S : Type} {I : Type} {J : Type}
    [Fintype S] [Fintype I] [Fintype J] [DecidableEq I] (row : S → ℝ)
    (outsideRows : J → S → ℝ),
    Center.rowLaw row → Row.rowConditionalProduct (I := I) row outsideRows

theorem checkedRowConditionalProduct : rowConditionalProduct :=
  @Row.checkedRowConditionalProduct

def exactEmpiricalRow : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S]
    (row : S → ℝ) (j : S) (count : ℕ),
    0 < count → ∀ (observations : Fin count → S), Row.exactEmpiricalRow row j count observations

theorem checkedExactEmpiricalRow : exactEmpiricalRow :=
  @Row.checkedExactEmpiricalRow

def residualForwardAction : Prop :=
  ∀ {S : Type} {K : Type} [Fintype S]
    [DecidableEq S] (row : S → ℝ) (F : S → K → ℝ) (j y : S) (Z : ℝ) (u : S) (a : K),
    ∑ v, Row.residualEntry row j y Z u v * F v a =
      Row.centeredVector row (fun z => Row.forwardSample F j z Z) y (u, a)

theorem checkedResidualForwardAction : residualForwardAction :=
  @Row.checkedResidualForwardAction

def residualAdjointAction : Prop :=
  ∀ {S : Type} {K : Type} [Fintype S]
    [DecidableEq S] (row : S → ℝ) (F : S → K → ℝ) (weight : S → ℝ) (j y : S) (Z : ℝ) (u : S) (a : K),
    ∑ v, weight v / weight u * Row.residualEntry row j y Z v u * F v a =
      Row.centeredVector row (fun z => Row.adjointSample F weight j z Z) y
        (u, a)

theorem checkedResidualAdjointAction : residualAdjointAction :=
  @Row.checkedResidualAdjointAction

def rowEnvelope : Prop :=
  ∀ {S : Type} {K : Type} [Fintype S]
    [DecidableEq S] [Fintype K] (forward : Bool) (F : S → K → ℝ) (P : S → S → ℝ) (weight : S → ℝ)
    (counts : S → ℕ) (L radius : ℝ),
    (∀ (x : S), Center.rowLaw (P x)) →
      Center.edgeBudget P weight counts L →
        (∀ (u : S), 0 < weight u) →
          (∀ (u : S), 0 < counts u) →
            0 ≤ L →
              (∀ (u : S), Center.rowSquare F u ≤ radius ^ 2) →
                ∀ (j : S), Row.rowEnvelope forward F P weight counts L radius j

theorem checkedRowEnvelope : rowEnvelope :=
  @Row.checkedRowEnvelope

def totalRowMoment : Prop :=
  ∀ {S : Type} {K : Type} [Fintype S]
    [DecidableEq S] [Fintype K] (forward : Bool) (F : S → K → ℝ) (P : S → S → ℝ) (weight : S → ℝ)
    (counts : S → ℕ) (L radius : ℝ),
    (∀ (x : S), Center.rowLaw (P x)) →
      Center.edgeBudget P weight counts L →
        (∀ (u : S), 0 < weight u) →
          (∀ (u : S), 0 < counts u) →
            (∀ (u : S), Center.rowSquare F u ≤ radius ^ 2) →
              ∀ (j : S), Row.totalRowMoment forward F P weight counts j ≤ L * weight j * radius ^ 2

theorem checkedTotalRowMoment : totalRowMoment :=
  @Row.checkedTotalRowMoment

def allLeftGram : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S]
    (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ),
    (∀ (u : S), 0 < weight u) →
      (∀ (u : S), 0 < counts u) →
        ∀ (u v : S),
          Row.allLeftGram P weight counts u v =
            if u = v then Row.leftVariance P weight counts u else 0

theorem checkedAllLeftGram : allLeftGram :=
  @Row.checkedAllLeftGram

def allRightGram : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S]
    (P : S → S → ℝ) (weight : S → ℝ) (counts : S → ℕ),
    (∀ (u : S), 0 < weight u) →
      (∀ (u : S), 0 < counts u) →
        ∀ (u v : S),
          Row.allRightGram P weight counts u v =
            if u = v then Row.rightVariance P weight counts u else 0

theorem checkedAllRightGram : allRightGram :=
  @Row.checkedAllRightGram

def totalMassVariance : Prop :=
  ∀ {S : Type} [Fintype S] (P : S → S → ℝ)
    (weight : S → ℝ) (counts : S → ℕ) (L : ℝ),
    Center.edgeBudget P weight counts L →
      (∀ (u : S), 0 < weight u) →
        (∀ (u : S), 0 < counts u) →
          (∀ (u : S), Center.rowLaw (P u)) →
            ∀ (j : S), ∑ x, weight x * P x j = weight j → Row.totalMassVariance P weight counts j ≤ L

theorem checkedTotalMassVariance : totalMassVariance :=
  @Row.checkedTotalMassVariance

def finiteRadiusUnion : Prop :=
  ∀ {ι : Type} {V : Type} {W : Type} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (E : (ι → V) →ₗ[ℝ] W) (F : ι → V) (K : ℝ), Clip.finiteRadiusUnion E F K

theorem checkedFiniteRadiusUnion : finiteRadiusUnion :=
  @Clip.checkedFiniteRadiusUnion

def weightedTransformedNonexpansive : Prop :=
  ∀ {ι : Type} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι] (T : V →ₗ[ℝ] V) (weight : ι → ℝ)
    (b : ℝ) (F G : ι → V), Clip.weightedTransformedNonexpansive T weight b F G

theorem checkedWeightedTransformedNonexpansive : weightedTransformedNonexpansive :=
  @Clip.checkedWeightedTransformedNonexpansive

def realShiftedDifference : Prop :=
  ∀ {R : Type} [Ring R] [Algebra ℝ R],
    Resolvent.realShiftedDifference (R := R)

theorem checkedRealShiftedDifference : realShiftedDifference :=
  @Resolvent.checkedRealShiftedDifference

def hsResidual : Prop :=
  ∀ {R : Type} {E : Type} [Ring R]
    [AddCommGroup E] [Module R E], Resolvent.hsResidual (R := R) (E := E)

theorem checkedHSResidual : hsResidual :=
  @Resolvent.checkedHSResidual

def rowResidual : Prop :=
  ∀ {R : Type} {E : Type} [Ring R]
    [AddCommGroup E] [Module R E], Resolvent.rowResidual (R := R) (E := E)

theorem checkedRowResidual : rowResidual :=
  @Resolvent.checkedRowResidual

def powerBound : Prop :=
  ∀ {R : Type} [NormedRing R] [NormOneClass R],
    Resolvent.powerBound (R := R)

theorem checkedPowerBound : powerBound :=
  @Resolvent.checkedPowerBound

def resolventBound : Prop :=
  ∀ {R : Type} [NormedRing R] [NormOneClass R]
    [HasSummableGeomSeries R] [NormedAlgebra ℝ R], Resolvent.resolventBound (R := R)

theorem checkedResolventBound : resolventBound :=
  @Resolvent.checkedResolventBound

def frobeniusComplementResidual : Prop :=
  ∀ {m : Type} {n : Type} {p : Type}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]
    [DecidableEq p], Spectral.frobeniusComplementResidual (m := m) (n := n) (p := p)

theorem checkedFrobeniusComplementResidual : frobeniusComplementResidual :=
  @Spectral.checkedFrobeniusComplementResidual

def spectralComplementResidual : Prop :=
  ∀ {m : Type} {n : Type} {p : Type}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]
    [DecidableEq p], Spectral.spectralComplementResidual (m := m) (n := n) (p := p)

theorem checkedSpectralComplementResidual : spectralComplementResidual :=
  @Spectral.checkedSpectralComplementResidual

def projectorDifference : Prop :=
  ∀ {m : Type} {n : Type} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n],
    Spectral.projectorDifference (m := m) (n := n)

theorem checkedProjectorDifference : projectorDifference :=
  @Spectral.checkedProjectorDifference

def pairedFrameAlignment : Prop :=
  ∀ {m : Type} {n : Type} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n],
    Spectral.pairedFrameAlignment (m := m) (n := n)

theorem checkedPairedFrameAlignment : pairedFrameAlignment :=
  @Spectral.checkedPairedFrameAlignment

def simultaneousTail : Prop :=
  ∀ {Ω : Type} [Fintype Ω] {Y : Type} [Fintype Y],
    Tail.simultaneousTail (Ω := Ω) (Y := Y)

theorem checkedSimultaneousTail : simultaneousTail :=
  @Tail.checkedSimultaneousTail

def knotTransfer : Prop :=
  ∀ {ι : Type} {V : Type} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ν : ι → ℝ) (O : V →ₗ[ℝ] V) (E : (ι → V) →ₗ[ℝ] (ι → V))
    (F G : ι → V) (b K e : ℝ), Stability.knotTransfer ν O E F G b K e

theorem checkedKnotTransfer : knotTransfer :=
  @Stability.checkedKnotTransfer

def centeredRow : Prop :=
  ∀ {ι : Type} {V : Type} {S : Type} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype S] [Nonempty S] (ν : ι → ℝ) (j : ι)
    (H T Δ η B : ℝ) (X : S → (ι → V) →ₗ[ℝ] (ι → V)) (U : S → ι → V)
    (c : Stability.Comparison ν j H T Δ η B X U),
    Stability.centeredRow ν j H T Δ η B X U c

theorem checkedCenteredRow : centeredRow :=
  @Stability.checkedCenteredRow

def localTruncation : Prop :=
  ∀ {ι : Type} {V : Type} {S : Type}
    [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype S] [Nonempty S]
    (ν : ι → ℝ) (H T Δ η σ W B : ℝ) (X : S → (ι → V) →ₗ[ℝ] (ι → V)) (U : S → ι → V)
    (t : Stability.Truncation ν H T Δ η σ W B X U),
    Stability.localTruncation ν H T Δ η σ W B X U t

theorem checkedLocalTruncation : localTruncation :=
  @Stability.checkedLocalTruncation

def highProbabilityReduction : Prop :=
  ∀ {Ω : Type} {Y : Type} {Λ : Type}
    [Fintype Ω] [Fintype Y] [Fintype Λ] {V : Type} {A : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup A] [NormedSpace ℝ A],
    Stability.highProbabilityReduction (Ω := Ω) (Y := Y) (Λ := Λ) (V := V) (A := A)

theorem checkedHighProbabilityReduction : highProbabilityReduction :=
  @Stability.checkedHighProbabilityReduction

end FrontierRL.Successor.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Successor.Certificate.realizedProductLaw := FrontierRL.Successor.Certificate.checkedRealizedProductLaw
#print axioms FrontierRL.Successor.Certificate.checkedRealizedProductLaw
example : FrontierRL.Successor.Certificate.conditionalProductLaw := FrontierRL.Successor.Certificate.checkedConditionalProductLaw
#print axioms FrontierRL.Successor.Certificate.checkedConditionalProductLaw
example : FrontierRL.Successor.Certificate.exactEmpiricalColumn := FrontierRL.Successor.Certificate.checkedExactEmpiricalColumn
#print axioms FrontierRL.Successor.Certificate.checkedExactEmpiricalColumn
example : FrontierRL.Successor.Certificate.forwardAction := FrontierRL.Successor.Certificate.checkedForwardAction
#print axioms FrontierRL.Successor.Certificate.checkedForwardAction
example : FrontierRL.Successor.Certificate.adjointAction := FrontierRL.Successor.Certificate.checkedAdjointAction
#print axioms FrontierRL.Successor.Certificate.checkedAdjointAction
example : FrontierRL.Successor.Certificate.conditionalVectorMean := FrontierRL.Successor.Certificate.checkedConditionalVectorMean
#print axioms FrontierRL.Successor.Certificate.checkedConditionalVectorMean
example : FrontierRL.Successor.Certificate.columnEnvelope := FrontierRL.Successor.Certificate.checkedColumnEnvelope
#print axioms FrontierRL.Successor.Certificate.checkedColumnEnvelope
example : FrontierRL.Successor.Certificate.totalConditionalMoment := FrontierRL.Successor.Certificate.checkedTotalConditionalMoment
#print axioms FrontierRL.Successor.Certificate.checkedTotalConditionalMoment
example : FrontierRL.Successor.Certificate.rowConditionalProduct := FrontierRL.Successor.Certificate.checkedRowConditionalProduct
#print axioms FrontierRL.Successor.Certificate.checkedRowConditionalProduct
example : FrontierRL.Successor.Certificate.exactEmpiricalRow := FrontierRL.Successor.Certificate.checkedExactEmpiricalRow
#print axioms FrontierRL.Successor.Certificate.checkedExactEmpiricalRow
example : FrontierRL.Successor.Certificate.residualForwardAction := FrontierRL.Successor.Certificate.checkedResidualForwardAction
#print axioms FrontierRL.Successor.Certificate.checkedResidualForwardAction
example : FrontierRL.Successor.Certificate.residualAdjointAction := FrontierRL.Successor.Certificate.checkedResidualAdjointAction
#print axioms FrontierRL.Successor.Certificate.checkedResidualAdjointAction
example : FrontierRL.Successor.Certificate.rowEnvelope := FrontierRL.Successor.Certificate.checkedRowEnvelope
#print axioms FrontierRL.Successor.Certificate.checkedRowEnvelope
example : FrontierRL.Successor.Certificate.totalRowMoment := FrontierRL.Successor.Certificate.checkedTotalRowMoment
#print axioms FrontierRL.Successor.Certificate.checkedTotalRowMoment
example : FrontierRL.Successor.Certificate.allLeftGram := FrontierRL.Successor.Certificate.checkedAllLeftGram
#print axioms FrontierRL.Successor.Certificate.checkedAllLeftGram
example : FrontierRL.Successor.Certificate.allRightGram := FrontierRL.Successor.Certificate.checkedAllRightGram
#print axioms FrontierRL.Successor.Certificate.checkedAllRightGram
example : FrontierRL.Successor.Certificate.totalMassVariance := FrontierRL.Successor.Certificate.checkedTotalMassVariance
#print axioms FrontierRL.Successor.Certificate.checkedTotalMassVariance
example : FrontierRL.Successor.Certificate.finiteRadiusUnion := FrontierRL.Successor.Certificate.checkedFiniteRadiusUnion
#print axioms FrontierRL.Successor.Certificate.checkedFiniteRadiusUnion
example : FrontierRL.Successor.Certificate.weightedTransformedNonexpansive := FrontierRL.Successor.Certificate.checkedWeightedTransformedNonexpansive
#print axioms FrontierRL.Successor.Certificate.checkedWeightedTransformedNonexpansive
example : FrontierRL.Successor.Certificate.realShiftedDifference := FrontierRL.Successor.Certificate.checkedRealShiftedDifference
#print axioms FrontierRL.Successor.Certificate.checkedRealShiftedDifference
example : FrontierRL.Successor.Certificate.hsResidual := FrontierRL.Successor.Certificate.checkedHSResidual
#print axioms FrontierRL.Successor.Certificate.checkedHSResidual
example : FrontierRL.Successor.Certificate.rowResidual := FrontierRL.Successor.Certificate.checkedRowResidual
#print axioms FrontierRL.Successor.Certificate.checkedRowResidual
example : FrontierRL.Successor.Certificate.powerBound := FrontierRL.Successor.Certificate.checkedPowerBound
#print axioms FrontierRL.Successor.Certificate.checkedPowerBound
example : FrontierRL.Successor.Certificate.resolventBound := FrontierRL.Successor.Certificate.checkedResolventBound
#print axioms FrontierRL.Successor.Certificate.checkedResolventBound
example : FrontierRL.Successor.Certificate.frobeniusComplementResidual := FrontierRL.Successor.Certificate.checkedFrobeniusComplementResidual
#print axioms FrontierRL.Successor.Certificate.checkedFrobeniusComplementResidual
example : FrontierRL.Successor.Certificate.spectralComplementResidual := FrontierRL.Successor.Certificate.checkedSpectralComplementResidual
#print axioms FrontierRL.Successor.Certificate.checkedSpectralComplementResidual
example : FrontierRL.Successor.Certificate.projectorDifference := FrontierRL.Successor.Certificate.checkedProjectorDifference
#print axioms FrontierRL.Successor.Certificate.checkedProjectorDifference
example : FrontierRL.Successor.Certificate.pairedFrameAlignment := FrontierRL.Successor.Certificate.checkedPairedFrameAlignment
#print axioms FrontierRL.Successor.Certificate.checkedPairedFrameAlignment
example : FrontierRL.Successor.Certificate.simultaneousTail := FrontierRL.Successor.Certificate.checkedSimultaneousTail
#print axioms FrontierRL.Successor.Certificate.checkedSimultaneousTail
example : FrontierRL.Successor.Certificate.knotTransfer := FrontierRL.Successor.Certificate.checkedKnotTransfer
#print axioms FrontierRL.Successor.Certificate.checkedKnotTransfer
example : FrontierRL.Successor.Certificate.centeredRow := FrontierRL.Successor.Certificate.checkedCenteredRow
#print axioms FrontierRL.Successor.Certificate.checkedCenteredRow
example : FrontierRL.Successor.Certificate.localTruncation := FrontierRL.Successor.Certificate.checkedLocalTruncation
#print axioms FrontierRL.Successor.Certificate.checkedLocalTruncation
example : FrontierRL.Successor.Certificate.highProbabilityReduction := FrontierRL.Successor.Certificate.checkedHighProbabilityReduction
#print axioms FrontierRL.Successor.Certificate.checkedHighProbabilityReduction

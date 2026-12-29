import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr

/-!
# Protected comparisons and adaptive policy improvement

An interior policy is indexed from zero, so position i between the
endpoints uses the bit at index i-1. A true bit favors the left exit.
The formulas allow for endpoint values determined by the rest of an
affine program, including feedback through this very walk.
-/

open Finset Filter Topology
open scoped BigOperators RealInnerProductSpace
namespace ProtectedPI
noncomputable section

structure Chain where
  half : ℕ
  hp : 0 < half
  gain : ℕ
  low : 2 ≤ gain
  high : gain ≤ 4
  A : ℝ
  large : 1 < A

def width (C : Chain) := 2*C.half
def base (C : Chain) : ℤ := 2*(width C:ℤ)+1
abbrev Bits := ℕ → Bool

def leftCount (p : Bits) (i : ℕ) := ∑ j ∈ range i, if p j then (1:ℕ) else 0

def score (C : Chain) (p : Bits) (i : ℕ) : ℤ :=
  (i:ℤ) + base C * ((C.gain:ℤ)*leftCount p i-i)

def jump (C : Chain) (b : Bool) : ℤ :=
  if b then 1+base C*((C.gain:ℤ)-1) else 1-base C

def favored (C : Chain) (p : Bits) (i : ℕ) : Prop :=
  i ≤ width C ∧ ∀ j ≤ width C, score C p j ≤ score C p i

def score_step_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (i : ℕ), score C p (i+1) = score C p i + jump C (p i)

theorem score_step : score_step_stmt := by
  intro C p i
  unfold score jump leftCount
  rw [sum_range_succ]
  cases p i <;> simp <;> ring

def base_large_stmt : Prop :=
  ∀ C : Chain, (width C:ℤ) < base C ∧ 1 < base C

theorem base_large : base_large_stmt := by
  intro C
  have hp := C.hp
  unfold base width
  omega

def distinct_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (i j : ℕ), i ≤ width C → j ≤ width C →
    score C p i = score C p j → i = j

theorem distinct : distinct_stmt := by
  intro C p i j hi hj he
  let t := fun n : ℕ => (C.gain:ℤ)*leftCount p n-n
  change (i:ℤ)+base C*t i = (j:ℤ)+base C*t j at he
  have hbase := (base_large C).1
  have hb : 0 ≤ base C := by omega
  rcases lt_trichotomy (t i) (t j) with h|h|h
  · have ht : base C * (t i+1) ≤ base C * t j :=
      mul_le_mul_of_nonneg_left (by omega) hb
    rw [mul_add,mul_one] at ht
    omega
  · rw [h] at he
    omega
  · have ht : base C * (t j+1) ≤ base C * t i :=
      mul_le_mul_of_nonneg_left (by omega) hb
    rw [mul_add,mul_one] at ht
    omega

def single_peak_stmt : Prop :=
  ∀ (C : Chain) (p : Bits), ∃! i, favored C p i

theorem single_peak : single_peak_stmt := by
  intro C p
  obtain ⟨i,hi,hm⟩ := exists_max_image (range (width C+1)) (score C p)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have he : favored C p i := ⟨Nat.le_of_lt_succ (mem_range.mp hi),fun j hj =>
    hm j (mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  refine ⟨i,he,?_⟩
  intro j hj
  exact distinct C p j i hj.1 he.1 ((he.2 _ hj.1).antisymm (hj.2 _ he.1))

def peak (C : Chain) (p : Bits) := Classical.choose (single_peak C p).exists

lemma is_peak (C : Chain) (p : Bits) : favored C p (peak C p) :=
  Classical.choose_spec (single_peak C p).exists

abbrev representsLeft (C : Chain) (p : Bits) := C.half ≤ peak C p

def peak_gap_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (i : ℕ), i ≤ width C → i ≠ peak C p →
    score C p i + 1 ≤ score C p (peak C p)

theorem peak_gap : peak_gap_stmt := by
  intro C p i hi hn
  have hm := is_peak C p
  have hl := hm.2 _ hi
  have he := mt (distinct C p i _ hi hm.1) hn
  omega

def includesBits (p q : Bits) := ∀ i, p i = true → q i = true

lemma count_step (p : Bits) (j : ℕ) :
    leftCount p (j+1) = leftCount p j + if p j then 1 else 0 :=
  Finset.sum_range_succ _ _

def count_in_interval_stmt : Prop :=
  ∀ (p : Bits) (i j : ℕ), i ≤ j → leftCount p i ≤ leftCount p j ∧
    leftCount p j + i ≤ leftCount p i + j

theorem count_in_interval : count_in_interval_stmt := by
  intro p i j h
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ j _ ih =>
    rw [count_step]
    split <;> omega

def interval_order_stmt : Prop :=
  ∀ (p q : Bits) (i j : ℕ), includesBits p q → i ≤ j →
    leftCount p j + leftCount q i ≤ leftCount q j + leftCount p i

theorem interval_order : interval_order_stmt := by
  intro p q i j h hi
  induction j, hi using Nat.le_induction with
  | base => omega
  | succ j _ ih =>
    have hd : (if p j then 1 else 0 : ℕ) ≤ (if q j then 1 else 0 : ℕ) := by
      by_cases hp : p j = true
      · simp [hp,h _ hp]
      · simp [hp]
    rw [count_step,count_step]
    omega

def scores_shift_stmt : Prop :=
  ∀ (C : Chain) (p q : Bits) (i j : ℕ), includesBits p q → i ≤ j →
    score C p j - score C p i ≤ score C q j - score C q i

theorem scores_shift : scores_shift_stmt := by
  intro C p q i j h hi
  have hv : (leftCount p j:ℤ) + leftCount q i ≤ (leftCount q j:ℤ) + leftCount p i := by
    exact_mod_cast interval_order p q i j h hi
  have hp := (base_large C).2
  have hb : 0 ≤ base C * (C.gain:ℤ) := mul_nonneg (by omega) (by positivity)
  unfold score
  linarith only [mul_le_mul_of_nonneg_left hv hb]

def monotone_peak_stmt : Prop :=
  ∀ (C : Chain) (p q : Bits), includesBits p q → peak C p ≤ peak C q

theorem monotone_peak : monotone_peak_stmt := by
  intro C p q h
  by_contra! hn
  have he := (is_peak C p).2 _ (is_peak C q).1
  have hq := peak_gap C q _ (is_peak C p).1 hn.ne'
  have hv := scores_shift C p q _ _ h hn.le
  omega

def ordered_switch_stmt : Prop :=
  ∀ (C : Chain) (p q : Bits), includesBits p q → representsLeft C p → representsLeft C q

theorem ordered_switch : ordered_switch_stmt := by
  intro C p q h hp
  exact Nat.le_trans hp (monotone_peak C p q h)

def right_test_stmt : Prop :=
  ∀ (C : Chain) (p : Bits),
    (∀ i, C.half ≤ i → i ≤ width C → C.gain * leftCount p i < i) →
    ¬ representsLeft C p

theorem right_test : right_test_stmt := by
  intro C p h ht
  have hd := is_peak C p
  have hm := hd.2 0 (Nat.zero_le _)
  have hz : score C p 0 = 0 := by simp [score,leftCount]
  rw [hz] at hm
  have hb := (base_large C).1
  have hn : 0 ≤ base C := by omega
  have hc : (C.gain:ℤ)*leftCount p (peak C p) < peak C p := by
    exact_mod_cast h _ ht hd.1
  have hj := mul_le_mul_of_nonneg_left
    (show (C.gain:ℤ)*leftCount p (peak C p) - peak C p ≤ -1 by omega) hn
  rw [mul_neg_one] at hj
  unfold score at hm
  have := hd.1
  omega

def left_test_stmt : Prop :=
  ∀ (C : Chain) (p : Bits),
    (∀ i < C.half, width C - i ≤ C.gain * (leftCount p (width C) - leftCount p i)) →
    representsLeft C p

theorem left_test : left_test_stmt := by
  intro C p h
  unfold representsLeft
  by_contra! hn
  have hi : peak C p < width C := by unfold width; omega
  have hv := h _ hn
  have hx := (count_in_interval p _ _ hi.le).1
  have hm := (is_peak C p).2 (width C) le_rfl
  have hc : (width C:ℤ) - peak C p ≤
      (C.gain:ℤ) * (leftCount p (width C) - (leftCount p (peak C p):ℤ)) := by
    have he := Int.ofNat_le.mpr hv
    rwa [Int.ofNat_sub hi.le, Int.natCast_mul, Int.ofNat_sub hx] at he
  have hb := (base_large C).2
  have hj := mul_le_mul_of_nonneg_left hc (show 0 ≤ base C by omega)
  have hd : (peak C p:ℤ) < width C := by exact_mod_cast hi
  unfold score at hm
  linarith only [hd,hm,hj]

def resistant_right_stmt : Prop :=
  ∀ (C : Chain) (p : Bits), 2*C.gain*leftCount p (width C) < width C →
    ¬ representsLeft C p

theorem resistant_right : resistant_right_stmt := by
  intro C p he
  apply right_test
  intro i hi hw
  have hs := Nat.mul_le_mul_left C.gain (count_in_interval p i _ hw).1
  unfold width at *
  linarith only [he,hi,hs]

def resistant_left_stmt : Prop :=
  ∀ (C : Chain) (p : Bits), width C ≤ leftCount p (width C) + C.half / 2 →
    representsLeft C p

theorem resistant_left : resistant_left_stmt := by
  intro C p he
  apply left_test
  intro i hi
  have h := Nat.mul_le_mul_right (leftCount p (width C) - leftCount p i) C.low
  have hx := (count_in_interval p 0 i (Nat.zero_le _)).2
  have hz : leftCount p 0 = 0 := by simp [leftCount]
  apply le_trans _ h
  unfold width at *
  omega

def altered (p q : Bits) (i : ℕ) := ∑ j ∈ range i, if p j = q j then (0:ℕ) else 1

def damaged_segment_stmt : Prop :=
  ∀ (p q : Bits) (i j l : ℕ), i ≤ j → j ≤ l →
    leftCount p j - leftCount p i ≤ leftCount q j - leftCount q i + altered p q l

theorem damaged_segment : damaged_segment_stmt := by
  intro p q i j l hij hjl
  have h : leftCount p j + leftCount q i ≤ leftCount q j + leftCount p i + altered p q j := by
    clear hjl
    induction j, hij using Nat.le_induction with
    | base => omega
    | succ j _ ih =>
      have hs : altered p q (j+1) = altered p q j + (if p j = q j then 0 else 1) :=
        Finset.sum_range_succ _ _
      rw [hs,count_step,count_step]
      cases p j <;> cases q j <;> simp <;> omega
  have hd : altered p q j ≤ altered p q l :=
    Finset.sum_le_sum_of_subset_of_nonneg (range_mono hjl) (fun _ _ _ => Nat.zero_le _)
  omega

def typical_left_stmt : Prop :=
  ∀ (C : Chain) (p q : Bits), C.gain = 4 →
    (∀ i < C.half, 3*(width C - i) ≤ 8*(leftCount p (width C) - leftCount p i)) →
    32*altered p q (width C) ≤ width C → representsLeft C q

theorem typical_left : typical_left_stmt := by
  intro C p q hg h hd
  apply left_test
  intro i hi
  have hw : i ≤ width C := by unfold width; omega
  have hv := damaged_segment p q i _ _ hw (le_refl _)
  have hm := h i hi
  rw [hg]
  unfold width at *
  omega

def mass (C : Chain) (p : Bits) (i : ℕ) := C.A ^ score C p i
def partialMass (C : Chain) (p : Bits) (j : ℕ) := ∑ i ∈ range j, mass C p i
def normMass (C : Chain) (p : Bits) := partialMass C p (width C + 1)
def odds (C : Chain) (b : Bool) := C.A ^ jump C b
def chance (C : Chain) (p : Bits) (j : ℕ) := partialMass C p j / normMass C p
def walk (C : Chain) (p : Bits) (L R : ℝ) (i : ℕ) :=
  L + (R-L)*chance C p i
def mix (a x y : ℝ) := (a*x+y)/(1+a)

lemma weight_pos (C : Chain) (p : Bits) (i : ℕ) : 0 < mass C p i :=
  zpow_pos (zero_lt_one.trans C.large) _

lemma odds_pos (C : Chain) (b : Bool) : 0 < odds C b :=
  zpow_pos (zero_lt_one.trans C.large) _

lemma norm_pos (C : Chain) (p : Bits) : 0 < normMass C p :=
  sum_pos (fun i _ => weight_pos C p i) (nonempty_range_iff.mpr (Nat.succ_ne_zero _))

def chance_range_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (i : ℕ), i ≤ width C+1 → 0 ≤ chance C p i ∧ chance C p i ≤ 1

theorem chance_range : chance_range_stmt := by
  intro C p i hi
  exact ⟨div_nonneg (sum_nonneg (fun j _ => (weight_pos C p j).le)) (norm_pos C p).le,
    (div_le_one (norm_pos C p)).mpr (sum_le_sum_of_subset_of_nonneg (range_mono hi)
      (fun j _ _ => (weight_pos C p j).le))⟩

def weight_step_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (i : ℕ), mass C p (i+1) = odds C (p i) * mass C p i

theorem weight_step : weight_step_stmt := by
  intro C p i
  have ha := zero_lt_one.trans C.large
  rw [mass,score_step,zpow_add₀ ha.ne',mul_comm]
  rfl

def jump_order_stmt : Prop :=
  ∀ (C : Chain), odds C false < odds C true

theorem jump_order : jump_order_stmt := by
  intro C
  apply zpow_lt_zpow_right₀ C.large
  have hb : 0 < base C := lt_trans zero_lt_one (base_large C).2
  have hg : 0 < (C.gain:ℤ) := by have := C.low; omega
  simp only [jump, Bool.false_eq_true, ↓reduceIte]
  linarith only [mul_pos hb hg]

def mass_gap_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (i : ℕ), i ≤ width C → i ≠ peak C p →
    mass C p i * C.A ≤ mass C p (peak C p)

theorem mass_gap : mass_gap_stmt := by
  intro C p i hi hn
  have h := zpow_le_zpow_right₀ C.large.le (peak_gap C p i hi hn)
  rwa [zpow_add₀ (zero_lt_one.trans C.large).ne',zpow_one] at h

def exceptional_mass_stmt : Prop :=
  ∀ (C : Chain) (p : Bits),
    (normMass C p - mass C p (peak C p)) * C.A ≤
      (width C:ℝ) * normMass C p

theorem exceptional_mass : exceptional_mass_stmt := by
  intro C p
  let i := peak C p
  let S := Finset.range (width C+1)
  have hi : i ∈ S := mem_range.mpr (Nat.lt_succ_of_le (is_peak C p).1)
  have he : normMass C p - mass C p i = ∑ j ∈ S.erase i, mass C p j :=
    (sub_eq_iff_eq_add).mpr (Finset.sum_erase_add S (mass C p) hi).symm
  have hb : mass C p i ≤ normMass C p := Finset.single_le_sum
    (f := mass C p) (fun j _ => (weight_pos C p j).le) hi
  rw [he,Finset.sum_mul]
  calc
    _ ≤ ∑ _j ∈ S.erase i, normMass C p := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hn,hj'⟩ := mem_erase.mp hj
        exact (mass_gap C p j (Nat.le_of_lt_succ (mem_range.mp hj')) hn).trans hb
    _ = _ := by rw [sum_const,card_erase_of_mem hi, card_range, Nat.add_sub_cancel,nsmul_eq_mul]

def representative_weight_stmt : Prop :=
  ∀ (C : Chain) (p : Bits),
    (if representsLeft C p then chance C p C.half else 1 - chance C p C.half) ≤
      (width C:ℝ) / C.A

theorem representative_weight : representative_weight_stmt := by
  classical
  intro C p
  have hn := norm_pos C p
  have ha := zero_lt_one.trans C.large
  have hm := exceptional_mass C p
  unfold chance
  split
  · rename_i he
    have hsub : range C.half ⊆ (range (width C + 1)).erase (peak C p) := by
      intro j hj
      have hj' := mem_range.mp hj
      unfold representsLeft at he
      apply mem_erase.mpr
      refine ⟨by omega,mem_range.mpr ?_⟩
      unfold width
      omega
    have ht := sum_le_sum_of_subset_of_nonneg (f := mass C p) hsub
      (fun j _ _ => (weight_pos C p j).le)
    rw [sum_erase_eq_sub (mem_range.mpr (Nat.lt_succ_of_le (is_peak C p).1))] at ht
    apply (div_le_div_iff₀ hn ha).mpr
    exact (mul_le_mul_of_nonneg_right ht ha.le).trans hm
  · rename_i he
    have hi : peak C p < C.half := lt_of_not_ge he
    have ht : mass C p (peak C p) ≤ partialMass C p C.half :=
      single_le_sum (f := mass C p) (fun j _ => (weight_pos C p j).le) (mem_range.mpr hi)
    have ht' : 1 - partialMass C p C.half / normMass C p =
        (normMass C p - partialMass C p C.half) / normMass C p := by
      rw [sub_div,div_self hn.ne']
    rw [ht',div_le_div_iff₀ hn ha]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left ht _) ha.le).trans hm

def walk_delta_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (L R : ℝ) (i : ℕ),
    walk C p L R (i+1)-walk C p L R i = (R-L)*(mass C p i / normMass C p)

theorem walk_delta : walk_delta_stmt := by
  intro C p L R i
  unfold walk chance partialMass
  rw [sum_range_succ,add_div]
  ring

def walk_boundary_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (L R : ℝ), walk C p L R 0 = L ∧ walk C p L R (width C+1) = R

theorem walk_boundary : walk_boundary_stmt := by
  intro C p L R
  constructor
  · simp [walk,chance,partialMass]
  · have hv : chance C p (width C + 1) = 1 := div_self (norm_pos C p).ne'
    rw [walk,hv]
    ring

def solves (C : Chain) (p : Bits) (L R : ℝ) (x : ℕ → ℝ) : Prop :=
  x 0 = L ∧ x (width C+1) = R ∧ ∀ i < width C,
    x (i+1) = mix (odds C (p i)) (x i) (x (i+2))

def row_iff_stmt : Prop :=
  ∀ (a x y z : ℝ), 0 < a → (y = mix a x z ↔ z-y = a*(y-x))

theorem row_iff : row_iff_stmt := by
  intro a x y z ha
  rw [mix,eq_div_iff (by positivity : (1+a) ≠ 0)]
  constructor <;> intro h <;> linarith only [h]

def solve_equations_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (L R : ℝ), solves C p L R (walk C p L R)

theorem solve_equations : solve_equations_stmt := by
  intro C p L R
  refine ⟨(walk_boundary C p L R).1,(walk_boundary C p L R).2,?_⟩
  intro i _
  rw [row_iff _ _ _ _ (odds_pos C (p i)),walk_delta C p L R (i+1),walk_delta,weight_step]
  ring

def solve_differences_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (L R : ℝ) (x : ℕ → ℝ), solves C p L R x →
    ∀ i ≤ width C, x (i+1)-x i = (x 1 - L) * mass C p i

theorem solve_differences : solve_differences_stmt := by
  intro C p L R x h i hi
  induction i with
  | zero => simp [h.1,mass,score,leftCount]
  | succ i ih =>
    have ht := (row_iff _ _ _ _ (odds_pos C (p i))).mp (h.2.2 i (by omega))
    rw [ht,ih (by omega),weight_step]
    ring

def solve_partial_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (L R : ℝ) (x : ℕ → ℝ), solves C p L R x →
    ∀ j ≤ width C+1, x j-L = (x 1-L)*partialMass C p j

theorem solve_partial : solve_partial_stmt := by
  intro C p L R x h j hj
  have ht : ∑ i ∈ range j, (x (i+1)-x i) =
      ∑ i ∈ range j, (x 1-L)*mass C p i := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    exact solve_differences C p L R x h i (by omega)
  rwa [Finset.sum_range_sub x, h.1, ← Finset.mul_sum] at ht

def walk_unique_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (L R : ℝ) (x : ℕ → ℝ), solves C p L R x →
    ∀ j ≤ width C+1, x j = walk C p L R j

theorem walk_unique : walk_unique_stmt := by
  intro C p L R x h j hj
  have ht := solve_partial C p L R x h (width C+1) le_rfl
  rw [h.2.1] at ht
  have he : R-L = (x 1-L)*normMass C p := ht
  have hd := solve_partial C p L R x h j hj
  rw [walk,chance,he,mul_assoc,mul_div_cancel₀ _ (norm_pos C p).ne']
  linarith only [hd]

def successive_delta_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (L R : ℝ) (x : ℕ → ℝ), solves C p L R x →
    ∀ i < width C, x (i+2) - x i =
      (R-L)*((mass C p i + mass C p (i+1))/normMass C p)

theorem successive_delta : successive_delta_stmt := by
  intro C p L R x h i hi
  rw [walk_unique C p L R x h (i+2) (by omega), walk_unique C p L R x h i (by omega),
    ← sub_add_sub_cancel _ (walk C p L R (i+1)), walk_delta C p L R (i+1),
    walk_delta C p L R i, add_div]
  ring

def value_order_stmt : Prop :=
  ∀ (a b x y : ℝ), 0 < b → b < a → (mix a x y < mix b x y ↔ x < y)

theorem value_order : value_order_stmt := by
  intro a b x y hb ha
  rw [mix,mix, div_lt_div_iff₀ (by linarith : 0 < 1+a) (by positivity : 0 < 1+b)]
  have hp := sub_pos.mpr ha
  constructor
  · intro h
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h]
  · intro h
    linarith only [mul_lt_mul_of_pos_left h hp]

def aligned_actions_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (L R : ℝ) (x : ℕ → ℝ), solves C p L R x →
    ∀ i < width C,
    (mix (odds C true) (x i) (x (i+2)) < mix (odds C false) (x i) (x (i+2)) ↔ L < R) ∧
    (mix (odds C false) (x i) (x (i+2)) < mix (odds C true) (x i) (x (i+2)) ↔ R < L)

theorem aligned_actions : aligned_actions_stmt := by
  intro C p L R x h i hi
  have hs := successive_delta C p L R x h i hi
  have hp := div_pos (add_pos (weight_pos C p i) (weight_pos C p (i+1))) (norm_pos C p)
  have he := jump_order C
  have hn := odds_pos C false
  have ht := odds_pos C true
  constructor
  · rw [value_order _ _ _ _ hn he,← sub_pos,hs,mul_pos_iff_of_pos_right hp,sub_pos]
  · rw [mix,mix,div_lt_div_iff₀ (by positivity : 0 < 1+odds C false)
      (by positivity : 0 < 1+odds C true)]
    have hs' : x (i+2) < x i ↔ R < L := by
      rw [← sub_neg,hs]
      constructor
      · intro hlt
        exact lt_of_not_ge fun hge => (mul_nonneg (sub_nonneg.mpr hge) hp.le).not_gt hlt
      · intro hlt
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hp
    rw [← hs']
    constructor
    · intro hx
      apply lt_of_mul_lt_mul_left _ (sub_pos.mpr he).le
      linarith only [hx]
    · intro hx
      linarith only [mul_lt_mul_of_pos_left hx (sub_pos.mpr he)]

def bitsChange (C : Chain) (x : ℕ → ℝ) (p q : Bits) :=
  ∀ i, p i ≠ q i → i < width C ∧
    mix (odds C (p i)) (x i) (x (i+2)) < mix (odds C (q i)) (x i) (x (i+2))

def aligned_decision_stmt : Prop :=
  ∀ (C : Chain) (p q : Bits) (L R : ℝ) (x : ℕ → ℝ), solves C p L R x →
    bitsChange C x p q →
    (representsLeft C p → ¬representsLeft C q → L < R) ∧
    (¬representsLeft C p → representsLeft C q → R < L)

theorem aligned_decision : aligned_decision_stmt := by
  intro C p q L R x h hu
  constructor
  · intro hp hq
    by_contra! hn
    apply hq
    apply ordered_switch C p q _ hp
    intro i hi
    by_contra he
    have hv : q i = false := Bool.eq_false_iff.mpr he
    obtain ⟨hl,hg⟩ := hu i (by simp [hi,hv])
    rw [hi,hv] at hg
    exact (not_lt_of_ge hn) ((aligned_actions C p L R x h i hl).1.mp hg)
  · intro hp hq
    by_contra! hn
    apply hp
    apply ordered_switch C q p _ hq
    intro i hi
    by_contra he
    have hv : p i = false := Bool.eq_false_iff.mpr he
    obtain ⟨hl,hg⟩ := hu i (by simp [hi,hv])
    rw [hi,hv] at hg
    exact (not_lt_of_ge hn) ((aligned_actions C p L R x h i hl).2.mp hg)

/-! Reduction to a common discount. A strictly positive vector z pays
one unit per step for every row of the original affine program. The
unused probability goes to a zero sink. -/
section Rescale

structure Program (I : Type) [Fintype I] where
  reward : I → Bool → ℝ
  row : I → Bool → I → ℝ
  nonneg : ∀ i a j, 0 ≤ row i a j
  size : ∀ i a, ∑ j, row i a j ≤ 1

variable {I : Type} [Fintype I] (P : Program I)

def evalAt (i : I) (a : Bool) (x : I → ℝ) := P.reward i a + ∑ j, P.row i a j * x j

def realizes (π : I → Bool) (x : I → ℝ) :=
  ∀ i, x i = evalAt P i (π i) x

structure TimeScale (P : Program I) where
  z : I → ℝ
  lower : ∀ i, 1 ≤ z i
  pay : ∀ i a, 1 + (∑ j, P.row i a j * z j) ≤ z i
  cap : ℝ
  atLeast : 1 ≤ cap
  bound : ∀ i, z i ≤ cap

variable {P} (S : TimeScale P)

def discount := 1-1/(2*S.cap)
def rate (i : I) (a : Bool) (j : I) := P.row i a j * S.z j / (discount S * S.z i)

def transition (i : I) (a : Bool) : Option I → ℝ
  | none => 1-∑ j, rate S i a j
  | some j => rate S i a j

def scaled (x : I → ℝ) : Option I → ℝ
  | none => 0
  | some j => x j / S.z j

def discountedRow (i : I) (a : Bool) (y : Option I → ℝ) :=
  P.reward i a / S.z i + discount S * ∑ k, transition S i a k * y k

lemma scale_pos (i : I) : 0 < S.z i := zero_lt_one.trans_le (S.lower i)

def discount_range_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (S : TimeScale P),
    0 < discount S ∧ discount S < 1

theorem discount_range : discount_range_stmt := by
  intro I _ P S
  have hp := S.atLeast
  have hv : 0 < 2*S.cap := by linarith
  exact ⟨sub_pos.mpr ((div_lt_one hv).mpr (by linarith)),sub_lt_self _ (by positivity)⟩

def row_mass_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (S : TimeScale P) (i : I) (a : Bool),
    (∑ j, rate S i a j) ≤ 1

theorem row_mass : row_mass_stmt := by
  intro I _ P S i a
  have hp := (discount_range I P S).1
  have hz := scale_pos S i
  have hc := S.atLeast
  unfold rate
  rw [← Finset.sum_div,div_le_one (mul_pos hp hz)]
  have he : 1/(2*S.cap)*S.z i ≤ 1 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_one (by linarith)]
    linarith only [S.bound i,hc]
  unfold discount
  linarith only [he,S.pay i a]

def stochastic_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (S : TimeScale P) (i : I) (a : Bool),
    (∀ k, 0 ≤ transition S i a k) ∧ (∑ k, transition S i a k) = 1

theorem stochastic : stochastic_stmt := by
  intro I _ P S i a
  constructor
  · intro k
    cases k with
    | none => exact sub_nonneg.mpr (row_mass I P S i a)
    | some j =>
      exact div_nonneg (mul_nonneg (P.nonneg i a j) (scale_pos S j).le)
        (mul_nonneg (discount_range I P S).1.le (scale_pos S i).le)
  · rw [Fintype.sum_option]
    simp [transition]

def scaled_row_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (S : TimeScale P) (i : I) (a : Bool)
    (x : I → ℝ), discountedRow S i a (scaled S x) = evalAt P i a x / S.z i

theorem scaled_row : scaled_row_stmt := by
  intro I _ P S i a x
  rw [discountedRow,Fintype.sum_option]
  simp only [transition,scaled,mul_zero,zero_add]
  rw [evalAt,add_div,Finset.sum_div,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  have hp := (discount_range I P S).1
  have hi := scale_pos S i
  have hj := scale_pos S j
  unfold rate
  field_simp

def scaled_preference_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (S : TimeScale P) (i : I) (a b : Bool)
    (x : I → ℝ),
    (discountedRow S i a (scaled S x) < discountedRow S i b (scaled S x) ↔
     evalAt P i a x < evalAt P i b x)

theorem scaled_preference : scaled_preference_stmt := by
  intro I _ P S i a b x
  rw [scaled_row I P,scaled_row I P,div_lt_div_iff_of_pos_right (scale_pos S i)]

def scaled_policy_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (S : TimeScale P) (π : I → Bool)
    (x : I → ℝ), realizes P π x →
    (∀ i, scaled S x (some i) = discountedRow S i (π i) (scaled S x)) ∧ scaled S x none = 0

theorem scaled_policy : scaled_policy_stmt := by
  intro I _ P S π x h
  refine ⟨?_,rfl⟩
  intro i
  rw [scaled,scaled_row I P,← h i]

end Rescale

/-! A maximum principle for the reduced system. The same time bound
works for arbitrary mixtures. A comparison at real endpoint values
can thus be certified from the represented deterministic policy. -/
section Perturb
variable {I : Type} [Fintype I] {P : Program I}

def step (P : Program I) (i : I) (a : Bool) (u : I → ℝ) :=
  ∑ j, P.row i a j * u j

def time_comparison_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (S : TimeScale P)
    (u : I → ℝ) (R : ℝ), 0 ≤ R →
    (∀ i, ∃ a, u i ≤ R + step P i a u) → ∀ i, u i ≤ R * S.z i

theorem time_comparison : time_comparison_stmt := by
  intro I _ P S u R hR h i
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (univ : Finset I)
    (fun j => u j / S.z j) ⟨i,mem_univ i⟩
  let m := u k / S.z k
  have hmax (j) : u j ≤ m * S.z j :=
    (div_le_iff₀ (scale_pos S j)).mp (hk j (mem_univ j))
  suffices m ≤ R from (hmax i).trans (mul_le_mul_of_nonneg_right this (scale_pos S i).le)
  by_contra! hh
  obtain ⟨a,ha⟩ := h k
  have hl : step P k a u ≤ m * (∑ j, P.row k a j * S.z j) := by
    rw [step,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm m]
    exact mul_le_mul_of_nonneg_left (hmax j) (P.nonneg k a j)
  have hb := mul_le_mul_of_nonneg_left (S.pay k a) (hR.trans hh.le)
  have he : m * S.z k = u k := div_mul_cancel₀ _ (scale_pos S k).ne'
  linarith only [ha,hl,hb,he,hh]

def policy_improvement_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (_S : TimeScale P)
    (ρ : I → Bool) (x y : I → ℝ), realizes P ρ y →
    (∀ i, x i ≤ evalAt P i (ρ i) x) → ∀ i, x i ≤ y i

theorem policy_improvement : policy_improvement_stmt := by
  intro I _ P S ρ x y hy hx i
  have h (k) : x k - y k ≤ 0 + step P k (ρ k) (fun j => x j - y j) := by
    calc
      _ ≤ evalAt P k (ρ k) x - evalAt P k (ρ k) y := sub_le_sub (hx k) (hy k).ge
      _ = _ := by
        simp only [evalAt,step,mul_sub,Finset.sum_sub_distrib]
        ring
  have h0 := time_comparison I P S (fun j => x j - y j) 0 le_rfl (fun k => ⟨ρ k,h k⟩) i
  simpa [sub_nonpos] using h0

def strict_gain_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (_S : TimeScale P)
    (ρ : I → Bool) (x y : I → ℝ), realizes P ρ y →
    (∀ i, x i ≤ evalAt P i (ρ i) x) → ∀ i, evalAt P i (ρ i) x - x i ≤ y i - x i

theorem strict_gain : strict_gain_stmt := by
  intro I _ P S ρ x y hy hx i
  refine sub_le_sub ?_ le_rfl
  rw [hy i,evalAt,evalAt]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (policy_improvement I P S ρ x y hy hx j) (P.nonneg i (ρ i) j))

def row_bound_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (x : I → ℝ) (i : I) (a : Bool),
    |evalAt P i a x| ≤ |P.reward i a| + step P i a (fun j => |x j|)

theorem row_bound : row_bound_stmt := by
  intro I _ P x i a
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  exact Finset.sum_le_sum fun j _ => by rw [abs_mul,abs_of_nonneg (P.nonneg i a j)]

def uniform_step_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (u : I → ℝ) (M : ℝ), 0 ≤ M →
    (∀ j, u j ≤ M) → ∀ i a, step P i a u ≤ M

theorem uniform_step : uniform_step_stmt := by
  intro I _ P u M hM h i a
  calc
    _ ≤ ∑ j, P.row i a j * M := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h j) (P.nonneg i a j)
    _ ≤ M := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hM (P.size i a)

def rewardLimit (P : Program I) (R : ℝ) := ∀ i a, |P.reward i a| ≤ R
def closeRows (P : Program I) (π : I → Bool) (δ : ℝ) (y : I → ℝ) :=
  ∀ i, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ p ≤ δ ∧
    y i = (1-p)*evalAt P i (π i) y + p*evalAt P i (!(π i)) y

def value_bound_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (S : TimeScale P)
    (π : I → Bool) (x : I → ℝ) (R : ℝ), 0 ≤ R → rewardLimit P R →
    realizes P π x → ∀ i, |x i| ≤ R*S.cap

theorem value_bound : value_bound_stmt := by
  intro I _ P S π x R hR hr hx i
  suffices |x i| ≤ R*S.z i from this.trans (mul_le_mul_of_nonneg_left (S.bound i) hR)
  refine time_comparison I P S (fun j => |x j|) R hR ?_ i
  intro j
  refine ⟨π j,?_⟩
  change |x j| ≤ _
  rw [hx j]
  exact (row_bound I P x j (π j)).trans (add_le_add (hr _ _) le_rfl)

def row_distance_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (x y : I → ℝ) (i : I) (a : Bool),
    |evalAt P i a y - evalAt P i a x| ≤ step P i a (fun j => |y j - x j|)

theorem row_distance : row_distance_stmt := by
  intro I _ P x y i a
  rw [evalAt,evalAt,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (P.nonneg i a j)]

def residual_bound_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (S : TimeScale P)
    (π : I → Bool) (x : I → ℝ) (R : ℝ), 0 ≤ R → rewardLimit P R →
    realizes P π x → ∀ i a, |evalAt P i a x - x i| ≤ 2*(1+S.cap)*R

theorem residual_bound : residual_bound_stmt := by
  intro I _ P S π x R hR hr hx i a
  have h := value_bound I P S π x R hR hr hx
  have hB : 0 ≤ S.cap := zero_le_one.trans S.atLeast
  have hs := uniform_step I P (fun j => |x j|) (R*S.cap) (mul_nonneg hR hB) h i a
  have he := (row_bound I P x i a).trans (add_le_add (hr i a) hs)
  linarith only [he,h i,abs_sub (evalAt P i a x) (x i),hR]

def mixture_step_stmt : Prop :=
  ∀ (x y a b c d p M : ℝ), 0 ≤ p → p ≤ 1 → x = a → y = (1-p)*b+p*d →
    |b-a| ≤ M → |d-c| ≤ M → |y-x| ≤ M+p*|c-x|

theorem mixture_step : mixture_step_stmt := by
  intro x y a b c d p M hp h1 hx hy hba hdc
  have he : y-x = ((1-p)*(b-a)+p*(d-c)) + p*(c-x) := by rw [hy,hx];ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul p,abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg hp]
    calc
      _ ≤ (1-p)*M+p*M := add_le_add (mul_le_mul_of_nonneg_left hba (sub_nonneg.mpr h1))
        (mul_le_mul_of_nonneg_left hdc hp)
      _ = M := by ring
  · rw [abs_mul,abs_of_nonneg hp]

def errFactor (B R δ : ℝ) := δ*(2*(1+B)*R)

def mixture_error_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (S : TimeScale P)
    (π : I → Bool) (x y : I → ℝ) (R δ : ℝ), 0 ≤ R → 0 ≤ δ → rewardLimit P R →
    realizes P π x → closeRows P π δ y → ∀ i, |y i-x i| ≤ errFactor S.cap R δ*S.cap

theorem mixture_error : mixture_error_stmt := by
  intro I _ P S π x y R δ hR hδ hr hx hy i
  let u := fun j => |y j-x j|
  have hB : 0 ≤ S.cap := zero_le_one.trans S.atLeast
  have hp0 : 0 ≤ errFactor S.cap R δ := by unfold errFactor;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.bound i) hp0)
  refine time_comparison I P S u _ hp0 ?_ i
  intro j
  obtain ⟨p,hp,h1,hpδ,hyp⟩ := hy j
  let L := step P j (π j) u
  let H := step P j (!(π j)) u
  have hm := mixture_step (x j) (y j) (evalAt P j (π j) x)
    (evalAt P j (π j) y) (evalAt P j (!(π j)) x) (evalAt P j (!(π j)) y)
    p (max L H) hp h1 (hx j) hyp
    ((row_distance I P x y j (π j)).trans (le_max_left _ _))
    ((row_distance I P x y j (!(π j))).trans (le_max_right _ _))
  have hrb := residual_bound I P S π x R hR hr hx j (!(π j))
  have he := hm.trans (add_le_add le_rfl (mul_le_mul hpδ hrb (abs_nonneg _) hδ))
  rw [add_comm] at he
  rcases le_total H L with h|h
  · rw [max_eq_left h] at he
    exact ⟨π j,he⟩
  · rw [max_eq_right h] at he
    exact ⟨!(π j),he⟩

def preserve_order_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (S : TimeScale P)
    (π : I → Bool) (x y : I → ℝ) (R δ : ℝ), 0 ≤ R → 0 ≤ δ → rewardLimit P R →
    realizes P π x → closeRows P π δ y → ∀ i a b,
    2*errFactor S.cap R δ*S.cap < evalAt P i b x - evalAt P i a x →
      evalAt P i a y < evalAt P i b y

theorem preserve_order : preserve_order_stmt := by
  intro I _ P S π x y R δ hR hδ hr hx hy i a b hgap
  have hB : 0 ≤ S.cap := zero_le_one.trans S.atLeast
  have hM : 0 ≤ errFactor S.cap R δ*S.cap := by unfold errFactor;positivity
  have hh := uniform_step I P (fun j => |y j-x j|) _ hM
    (mixture_error I P S π x y R δ hR hδ hr hx hy) i
  have hd (c) := abs_le.mp ((row_distance I P x y i c).trans (hh c))
  linarith only [(hd a).2,(hd b).1,hgap]

end Perturb

/-! Arbitrary fixed-size subsampling. The complement map is also used
for unused improvements and applies when the chosen size is maximal. -/
section Sampling

def falling_ratio_stmt : Prop :=
  ∀ (n k u : ℕ), 0 < n → k ≤ n → u ≤ n →
    (k.choose u:ℝ) ≤ (k/(n:ℝ))^u * (n.choose u:ℝ)

theorem falling_ratio : falling_ratio_stmt := by
  intro n k u hn hk hu
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  induction u with
  | zero => simp
  | succ u ih =>
    by_cases hu' : k < u+1
    · rw [Nat.choose_eq_zero_of_lt hu',Nat.cast_zero]
      positivity
    have huk : u ≤ k := by omega
    have hun : u ≤ n := by omega
    have hkr : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast hk
    have hstep : ((k-u:ℕ):ℝ) ≤ k/(n:ℝ) * ((n-u:ℕ):ℝ) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hn',Nat.cast_sub huk,Nat.cast_sub hun]
      nlinarith only [mul_le_mul_of_nonneg_right hkr (Nat.cast_nonneg (α := ℝ) u)]
    have hp : 0 < ((u+1:ℕ):ℝ) := by positivity
    have hs (m : ℕ) : (m.choose (u+1):ℝ)*((u+1:ℕ):ℝ) =
        (m.choose u:ℝ) * ((m-u:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq m u
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [hs,mul_assoc _ (n.choose (u+1):ℝ),hs,pow_succ]
    have h := mul_le_mul (ih hun) hstep (by positivity) (by positivity)
    exact h.trans_eq (by ring)

def inclusion_count_stmt : Prop :=
  ∀ (n k u : ℕ), 0 < n → k ≤ n → u ≤ k →
    ((n-u).choose (k-u):ℝ) / (n.choose k:ℝ) ≤ (k/(n:ℝ))^u

theorem inclusion_count : inclusion_count_stmt := by
  intro n k u hn hk hu
  have hun := hu.trans hk
  have hpos : 0 < (n.choose u : ℝ) := by exact_mod_cast Nat.choose_pos hun
  have hp : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have he : (n.choose k:ℝ) * (k.choose u:ℝ) =
      (n.choose u:ℝ) * ((n-u).choose (k-u):ℝ) := by exact_mod_cast Nat.choose_mul hk hu
  rw [div_le_iff₀ hp]
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [← he]
  exact (mul_le_mul_of_nonneg_left (falling_ratio n k u hn hk hun) hp.le).trans_eq (by ring)

variable {I : Type} [DecidableEq I]

def allIn (U : Finset I) (k : ℕ) (R : Finset I) :=
  ((U.powersetCard k).filter fun A => R ⊆ A)

def allOut (U : Finset I) (k : ℕ) (R : Finset I) :=
  ((U.powersetCard k).filter fun A => R ⊆ U \ A)

def without_replacement_stmt : Prop :=
  ∀ (I : Type) [DecidableEq I] (U R : Finset I) (k : ℕ),
    0 < U.card → k ≤ U.card → R ⊆ U →
    ((allIn U k R).card:ℝ) / ((U.powersetCard k).card:ℝ) ≤ (k/(U.card:ℝ))^R.card

theorem without_replacement : without_replacement_stmt := by
  intro I _ U R k hU hk hR
  rw [card_powersetCard]
  by_cases hr : R.card ≤ k
  · have hs : (allIn U k R).card ≤ ((U \ R).powersetCard (k-R.card)).card := by
      refine card_le_card_of_injOn (fun A => A \ R) ?_ ?_
      · intro A ha
        obtain ⟨h1,h2⟩ := mem_filter.mp ha
        obtain ⟨h3,h4⟩ := mem_powersetCard.mp h1
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff h3 (Subset.refl R),
          by rw [card_sdiff_of_subset h2,h4]⟩
      · intro A ha B hb e
        have h1 := (mem_filter.mp ha).2
        have h2 := (mem_filter.mp hb).2
        have ee : A \ R = B \ R := e
        calc
          A = (A \ R) ∪ R := (sdiff_union_of_subset h1).symm
          _ = B := by rw [ee,sdiff_union_of_subset h2]
    rw [card_powersetCard,card_sdiff_of_subset hR] at hs
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans
      (inclusion_count _ _ _ hU hk hr)
  · have he : allIn U k R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨h1,h2⟩ := mem_filter.mp ha
      exact hr ((card_le_card h2).trans_eq (mem_powersetCard.mp h1).2)
    rw [he,card_empty,Nat.cast_zero,zero_div]
    positivity

def missed_without_replacement_stmt : Prop :=
  ∀ (I : Type) [DecidableEq I] (U R : Finset I) (k : ℕ),
    0 < U.card → k ≤ U.card → R ⊆ U →
    ((allOut U k R).card:ℝ) / ((U.powersetCard k).card:ℝ) ≤ (1-k/(U.card:ℝ))^R.card

theorem missed_without_replacement : missed_without_replacement_stmt := by
  intro I _ U R k hU hk hR
  have hs : (allOut U k R).card ≤ (allIn U (U.card-k) R).card := by
    refine card_le_card_of_injOn (fun A => U \ A) ?_ ?_
    · intro A ha
      obtain ⟨h1,h2⟩ := mem_filter.mp ha
      obtain ⟨h3,h4⟩ := mem_powersetCard.mp h1
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,
        by rw [card_sdiff_of_subset h3,h4]⟩,h2⟩
    · intro A ha B hb e
      have ee : U \ A = U \ B := e
      have h1 := (mem_powersetCard.mp (mem_filter.mp ha).1).1
      have h2 := (mem_powersetCard.mp (mem_filter.mp hb).1).1
      rw [← sdiff_sdiff_eq_self h1,ee,sdiff_sdiff_eq_self h2]
  have he := without_replacement I U R (U.card-k) hU (Nat.sub_le _ _) hR
  have hp : 0 < (U.card:ℝ) := by exact_mod_cast hU
  rw [card_powersetCard,Nat.choose_symm hk,Nat.cast_sub hk,sub_div,div_self hp.ne'] at he
  rw [card_powersetCard]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans he

end Sampling

/-! Moment bounds from the two joint probability inequalities.
The requested set can change with all the information then available. -/
section Trials
variable {I Ω : Type} [DecidableEq I] [Fintype Ω]

def inclusionLaw (p : Ω → ℝ) (M : Ω → Finset I) (R : Finset I) (s : ℝ) :=
  ∀ T ∈ R.powerset, (∑ w, if T ⊆ M w then p w else 0) ≤ s^T.card

def trial (A : ℝ) (p : Ω → ℝ) (M : Ω → Finset I) (R : Finset I) (s : ℝ) :=
  (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
    inclusionLaw p M R (A*s) ∧ inclusionLaw p (fun w => R \ M w) R (1-s)

def expansion_stmt : Prop :=
  ∀ (I : Type) [DecidableEq I] (R A : Finset I) (c : ℝ),
    (1+c)^(R ∩ A).card = ∑ T ∈ R.powerset, if T ⊆ A then c^T.card else 0

theorem expansion : expansion_stmt := by
  intro I _ R A c
  have he : (R.powerset.filter (fun T => T ⊆ A)) = (R ∩ A).powerset := by
    ext T
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => subset_inter h.1 h.2,fun h =>
      ⟨h.trans inter_subset_left,h.trans inter_subset_right⟩⟩
  rw [← Finset.sum_filter,he,add_comm]
  simpa using (Finset.sum_pow_mul_eq_add_pow c 1 (R ∩ A)).symm

def mark_moment_stmt : Prop :=
  ∀ (I Ω : Type) [DecidableEq I] [Fintype Ω] (p : Ω → ℝ)
    (M : Ω → Finset I) (R : Finset I) (s c : ℝ), 0 ≤ c →
    inclusionLaw p M R s →
    (∑ w, p w * (1+c)^(R ∩ M w).card) ≤ (1+c*s)^R.card

theorem mark_moment : mark_moment_stmt := by
  intro I Ω _ _ p M R s c hc hl
  calc
    _ = ∑ T ∈ R.powerset, (∑ w, if T ⊆ M w then p w else 0) * c^T.card := by
      simp_rw [expansion I R,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl fun w _ => ?_)
      by_cases h : T ⊆ M w <;> simp [h]
    _ ≤ ∑ T ∈ R.powerset, s^T.card * c^T.card :=
      Finset.sum_le_sum fun T hT =>
        mul_le_mul_of_nonneg_right (hl T hT) (pow_nonneg hc _)
    _ = (1+c*s)^R.card := by
      rw [add_comm (1:ℝ),mul_comm c s]
      simpa only [one_pow,mul_one,mul_pow]
        using Finset.sum_pow_mul_eq_add_pow (s*c) 1 R

def generating_bounds_stmt : Prop :=
  ∀ (I Ω : Type) [DecidableEq I] [Fintype Ω] (p : Ω → ℝ)
    (M : Ω → Finset I) (R : Finset I) (s A : ℝ), 0 ≤ A → trial A p M R s →
    (∑ w, p w * (1/2:ℝ)^(R ∩ M w).card) ≤ (1-s/2)^R.card ∧
    (∑ w, p w * (16:ℝ)^(R ∩ M w).card) ≤ (1+15*(A*s))^R.card

theorem generating_bounds : generating_bounds_stmt := by
  intro I Ω _ _ p M R s A _ h
  obtain ⟨_,_,_,_,hl,hu⟩ := h
  constructor
  · have hh := mark_moment I Ω p (fun w => R \ M w) R (1-s) 1 zero_le_one hu
    have he (w) : p w * (1/2:ℝ)^(R ∩ M w).card =
        p w * (1+1:ℝ)^(R ∩ (R \ M w)).card / 2^R.card := by
      rw [inter_eq_right.mpr sdiff_subset]
      norm_num [div_pow]
      have hpow : (2:ℝ)^R.card = 2^(R \ M w).card * 2^(R ∩ M w).card := by
        rw [← pow_add,card_sdiff_add_card_inter]
      rw [hpow]
      field_simp
    simp_rw [he]
    rw [← Finset.sum_div]
    refine (div_le_div_of_nonneg_right hh (by positivity)).trans_eq ?_
    rw [← div_pow]
    congr 1
    ring
  · simpa only [show (1+15:ℝ) = 16 by norm_num] using
      mark_moment I Ω p M R (A*s) 15 (by norm_num) hl

def exp_gen_stmt : Prop :=
  ∀ (I Ω : Type) [DecidableEq I] [Fintype Ω] (p : Ω → ℝ)
    (M : Ω → Finset I) (R : Finset I) (s A : ℝ), 0 ≤ A → trial A p M R s →
    (∑ w, p w * (1/2:ℝ)^(R ∩ M w).card) ≤ Real.exp (-R.card*s/2) ∧
    (∑ w, p w * (16:ℝ)^(R ∩ M w).card) ≤ Real.exp (15*R.card*(A*s))

theorem exp_gen : exp_gen_stmt := by
  intro I Ω _ _ p M R s A hA h
  obtain ⟨ha,hb⟩ := generating_bounds I Ω p M R s A hA h
  have hs := h.2.2.1
  have ht := h.2.2.2.1
  constructor
  · refine ha.trans ((pow_le_pow_left₀ (by linarith : 0 ≤ 1-s/2)
      (by linarith only [Real.add_one_le_exp (-s/2)] : 1-s/2 ≤ Real.exp (-s/2)) _).trans_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  · refine hb.trans ((pow_le_pow_left₀ (by positivity : 0 ≤ 1+15*(A*s))
      (by linarith only [Real.add_one_le_exp (15*(A*s))] : 1+15*(A*s) ≤ Real.exp (15*(A*s))) _).trans_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    ring

end Trials

/-! A finite probability tree. Branches can even have different
lengths. A fresh choice made before a trial can be modeled by a
node of cost zero with no hits. Each step uses its own watch set. -/
section Stopping
variable {I Ω : Type} [DecidableEq I] [Fintype Ω]

inductive Tree (I Ω : Type) where
  | stop
  | node (p : Ω → ℝ) (M : Ω → Finset I) (R : Finset I) (s : ℝ)
      (children : Ω → Tree I Ω)

def budget (A : ℝ) (q : ℕ) (l h : ℝ) : Tree I Ω → Prop
  | .stop => l ≤ 0 ∧ 0 ≤ h
  | .node p M R s t => R.card = q ∧ trial A p M R s ∧ ∀ w, budget A q (l-s) (h-s) (t w)

def integrate (g : ℕ → ℝ) : Tree I Ω → ℝ
  | .stop => g 0
  | .node p M R _ t => ∑ w, p w * integrate (fun z => g ((R ∩ M w).card + z)) (t w)

def integral_order_stmt : Prop :=
  ∀ (I Ω : Type) [DecidableEq I] [Fintype Ω]
    (T : Tree I Ω) (A : ℝ) (q : ℕ) (l h : ℝ), budget A q l h T →
    ∀ (g f : ℕ → ℝ), (∀ z, g z ≤ f z) → integrate g T ≤ integrate f T

theorem integral_order : integral_order_stmt := by
  intro I Ω _ _ T A q l h
  induction T generalizing l h with
  | stop =>
    intro _ g f hgf
    exact hgf 0
  | node p M R s t ih =>
    intro ht g f hgf
    rw [budget] at ht
    rw [integrate,integrate]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (ih w (l-s) (h-s) (ht.2.2 w) _ _ (fun _ => hgf _)) (ht.2.1.1 w)

def integral_scale_stmt : Prop :=
  ∀ (I Ω : Type) [DecidableEq I] [Fintype Ω]
    (T : Tree I Ω) (c : ℝ) (g : ℕ → ℝ),
    integrate (fun z => c*g z) T = c*integrate g T

theorem integral_scale : integral_scale_stmt := by
  intro I Ω _ _ T c g
  induction T generalizing g with
  | stop => rfl
  | node p M R s t ih =>
    rw [integrate,integrate,Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ih w (fun z => g ((R ∩ M w).card + z)),mul_left_comm]

def total_mass_stmt : Prop :=
  ∀ (I Ω : Type) [DecidableEq I] [Fintype Ω]
    (T : Tree I Ω) (A : ℝ) (q : ℕ) (l h : ℝ), budget A q l h T → integrate (fun _ => 1) T = 1

theorem total_mass : total_mass_stmt := by
  intro I Ω _ _ T A q l h
  induction T generalizing l h with
  | stop => intro _;rfl
  | node p M R s t ih =>
    intro ht
    rw [budget] at ht
    rw [integrate]
    refine Eq.trans ?_ ht.2.1.2.1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ih w _ _ (ht.2.2 w),mul_one]

def branch_moment_stmt : Prop :=
  ∀ (I Ω : Type) [DecidableEq I] [Fintype Ω]
    (p : Ω → ℝ) (M : Ω → Finset I) (R : Finset I) (s : ℝ)
    (t : Ω → Tree I Ω) (b v y : ℝ), 0 ≤ b → (∀ w, 0 ≤ p w) →
    (∑ w, p w * b^(R ∩ M w).card) ≤ Real.exp v →
    (∀ w, integrate (fun z => b^z) (t w) ≤ Real.exp y) →
    integrate (fun z => b^z) (.node p M R s t) ≤ Real.exp (v+y)

theorem branch_moment : branch_moment_stmt := by
  intro I Ω _ _ p M R s t b v y hb hp h1 h2
  rw [integrate,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  simp_rw [pow_add]
  rw [integral_scale I Ω,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h2 w) (pow_nonneg hb _)) (hp w)

def stopped_bounds_stmt : Prop :=
  ∀ (I Ω : Type) [DecidableEq I] [Fintype Ω] (T : Tree I Ω)
    (A : ℝ) (q : ℕ) (l h : ℝ), 0 ≤ A → budget A q l h T →
    integrate (fun z => (1/2:ℝ)^z) T ≤ Real.exp (-(q:ℝ)*l/2) ∧
    integrate (fun z => (16:ℝ)^z) T ≤ Real.exp (15*q*(A*h))

theorem stopped_bounds : stopped_bounds_stmt := by
  intro I Ω _ _ T A q l h hA
  induction T generalizing l h with
  | stop =>
    intro ht
    rw [budget] at ht
    simp only [integrate,pow_zero,Real.one_le_exp_iff]
    exact ⟨div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by simp) ht.1) (by norm_num),
      mul_nonneg (by positivity) (mul_nonneg hA ht.2)⟩
  | node p M R s t ih =>
    intro ht
    rw [budget] at ht
    obtain ⟨hq,htrial,hk⟩ := ht
    obtain ⟨ha,hb⟩ := exp_gen I Ω p M R s A hA htrial
    rw [hq] at ha hb
    constructor
    · refine (branch_moment I Ω p M R s t _ _ _ (by norm_num) htrial.1 ha
        (fun w => (ih w _ _ (hk w)).1)).trans_eq ?_
      congr 1
      ring
    · refine (branch_moment I Ω p M R s t _ _ _ (by norm_num) htrial.1 hb
        (fun w => (ih w _ _ (hk w)).2)).trans_eq ?_
      congr 1
      ring

def slow_tail_stmt : Prop :=
  ∀ (I Ω : Type) [DecidableEq I] [Fintype Ω] (T : Tree I Ω)
    (A : ℝ) (q : ℕ) (u : ℝ) (r : ℕ), 0 ≤ A → budget A q u (u+1) T →
    integrate (fun z => if z ≤ r then 1 else 0) T ≤ 2^r * Real.exp (-(q:ℝ)*u/2)

theorem slow_tail : slow_tail_stmt := by
  intro I Ω _ _ T A q u r hA ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (stopped_bounds I Ω T A _ _ _ hA ht).1
    (by positivity : (0:ℝ) ≤ 2^r))
  rw [← integral_scale I Ω]
  refine integral_order I Ω T A q _ _ ht _ _ fun z => ?_
  by_cases hz : z ≤ r
  · rw [if_pos hz,div_pow,one_pow,← mul_div_assoc,mul_one]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hz)
  · rw [if_neg hz]
    positivity

def fast_tail_stmt : Prop :=
  ∀ (I Ω : Type) [DecidableEq I] [Fintype Ω] (T : Tree I Ω)
    (A : ℝ) (q : ℕ) (u : ℝ) (r : ℕ), 0 ≤ A → budget A q u (u+1) T →
    integrate (fun z => if r ≤ z then 1 else 0) T ≤ Real.exp (15*q*(A*(u+1)))/16^r

theorem fast_tail : fast_tail_stmt := by
  intro I Ω _ _ T A q u r hA ht
  rw [le_div_iff₀ (by positivity),mul_comm,← integral_scale I Ω]
  refine le_trans ?_ (stopped_bounds I Ω T A _ _ _ hA ht).2
  refine integral_order I Ω T A q _ _ ht _ _ fun z => ?_
  by_cases hz : r ≤ z
  · rw [if_pos hz,mul_one]
    exact pow_le_pow_right₀ (by norm_num) hz
  · rw [if_neg hz,mul_zero]
    positivity

end Stopping

/-! Realization of the trial hypotheses on improving positions. -/
section Realization
variable {I : Type} [DecidableEq I]

lemma uniform_count {Ω : Type} (F : Finset Ω) (P : Ω → Prop) [DecidablePred P] :
    (∑ w : ↥F, if P w.val then 1/(F.card:ℝ) else 0) =
      ((F.filter P).card:ℝ) / F.card := by
  rw [Finset.sum_coe_sort F (fun w => if P w then 1/(F.card:ℝ) else 0),← Finset.sum_filter]
  rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]

def fixed_size_trial_stmt : Prop :=
  ∀ (I : Type) [DecidableEq I] (U R : Finset I) (k : ℕ),
    0 < U.card → k ≤ U.card → R ⊆ U →
    trial 1 (fun _ : ↥(U.powersetCard k) => 1/((U.powersetCard k).card:ℝ))
      (fun w => w.val) R (k/(U.card:ℝ))

theorem fixed_size_trial : fixed_size_trial_stmt := by
  intro I _ U R k hU hk hR
  have hp : 0 < (U.card:ℝ) := by exact_mod_cast hU
  have hF : 0 < ((U.powersetCard k).card:ℝ) := by
    rw [card_powersetCard]
    exact_mod_cast Nat.choose_pos hk
  refine ⟨fun _ => by positivity,?_,by positivity,(div_le_one hp).mpr (by exact_mod_cast hk),?_,?_⟩
  · rw [Finset.sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one_div,div_self hF.ne']
  · intro T hT
    rw [one_mul,uniform_count (U.powersetCard k) (fun a => T ⊆ a)]
    exact without_replacement I U T k hU hk ((mem_powerset.mp hT).trans hR)
  · intro T hT
    have ht := mem_powerset.mp hT
    have he (a : Finset I) : T ⊆ R \ a ↔ T ⊆ U \ a := by
      constructor
      · exact fun h => h.trans (sdiff_subset_sdiff hR (Subset.refl _))
      · intro h i hi
        exact mem_sdiff.mpr ⟨ht hi,(mem_sdiff.mp (h hi)).2⟩
    simp_rw [he]
    rw [uniform_count (U.powersetCard k) (fun a => T ⊆ U \ a)]
    exact missed_without_replacement I U T k hU hk (ht.trans hR)

def avoidance_stmt : Prop :=
  ∀ (s : ℝ) (n : ℕ), 0 ≤ s → s ≤ 1 → 1-(n:ℝ)*s ≤ (1-s)^n

theorem avoidance : avoidance_stmt := by
  intro s n hs h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1))
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg s)]

def biased_trial_stmt : Prop :=
  ∀ (I : Type) [DecidableEq I] [Fintype I] (p : I → ℝ) (s A : ℝ) (R : Finset I),
    0 ≤ s → s ≤ 1 → 0 ≤ A → (∑ i, p i) = 1 →
    (∀ i, s ≤ p i ∧ p i ≤ A*s) → trial A p (fun i => {i}) R s

theorem biased_trial : biased_trial_stmt := by
  intro I _ _ p s A R hs ht hA hsum hb
  refine ⟨fun i => hs.trans (hb i).1,hsum,hs,ht,?_,?_⟩
  · intro T _
    rcases T.eq_empty_or_nonempty with h|h
    · simp [h,hsum]
    obtain ⟨i,hi⟩ := h
    by_cases hh : T ⊆ {i}
    · have hT : T = {i} := Subset.antisymm hh (singleton_subset_iff.mpr hi)
      simp [hT,hb i]
    have hnone (j) : ¬ T ⊆ {j} := by
      intro hj
      have hh' := mem_singleton.mp (hj hi)
      exact hh (hh' ▸ hj)
    simp only [if_neg (hnone _),Finset.sum_const_zero]
    positivity
  · intro T hT
    have ht' := mem_powerset.mp hT
    have he (i) : T ⊆ R \ {i} ↔ i ∉ T := by
      constructor
      · intro h hi
        exact (mem_sdiff.mp (h hi)).2 (mem_singleton_self i)
      · intro h j hj
        exact mem_sdiff.mpr ⟨ht' hj,fun he' => h (mem_singleton.mp he' ▸ hj)⟩
    have hadd : (∑ i, if T ⊆ R \ {i} then p i else 0) + (∑ i ∈ T, p i) = 1 := by
      calc
        _ = (∑ i, if T ⊆ R \ {i} then p i else 0) + ∑ i, if i ∈ T then p i else 0 := by
          rw [← Finset.sum_filter (p := fun i => i ∈ T),filter_mem_eq_inter,univ_inter]
        _ = ∑ i, p i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : i ∈ T <;> simp [he i,h]
        _ = 1 := hsum
    have hm : (T.card:ℝ)*s ≤ ∑ i ∈ T, p i := by
      simpa using (Finset.sum_le_sum (s := T) (fun i _ => (hb i).1))
    linarith only [hadd,hm,avoidance s T.card hs ht]

end Realization

/-! Numerical costs of union bounds. The parameter m is the total
list length over q watched lists, not the size of the MDP. -/
section TailEstimates

lemma log_two_limits : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma exp_two_power (n : ℕ) : (2:ℝ)^n = Real.exp (n * Real.log 2) := by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]

def slow_cost_stmt : Prop :=
  ∀ (r : ℕ) (v : ℝ), 8*r ≤ v →
    2^r * Real.exp (-v/2) ≤ Real.exp (-3*v/8)

theorem slow_cost : slow_cost_stmt := by
  intro r v hr
  rw [exp_two_power,← Real.exp_add,Real.exp_le_exp]
  linarith only [hr,mul_le_mul_of_nonneg_left log_two_limits.2 (Nat.cast_nonneg (α := ℝ) r)]

def fast_cost_stmt : Prop :=
  ∀ (m r : ℕ) (z : ℝ), m ≤ 2*r → 4*z ≤ m →
    (2:ℝ)^m * (Real.exp z / 16^r) ≤ Real.exp (-(m:ℝ)*Real.log 2/2)

theorem fast_cost : fast_cost_stmt := by
  intro m r z hr hz
  have hr' : (m:ℝ) ≤ 2*r := by exact_mod_cast hr
  have hn : 0 ≤ Real.log 2 := by linarith [log_two_limits.1]
  rw [show (16:ℝ) = 2^4 by norm_num,← pow_mul,exp_two_power,exp_two_power,
    ← Real.exp_sub,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [hz,mul_le_mul_of_nonneg_right hr' hn,
    mul_le_mul_of_nonneg_left log_two_limits.1 (Nat.cast_nonneg (α := ℝ) m)]

def duration_cost_stmt : Prop :=
  ∀ (A : ℝ) (L q j : ℕ), 0 < A → 0 < L → 1024*A*L ≤ j →
    4*(15*((L*q:ℕ):ℝ)*(A*((j:ℝ)/(64*A*L)+1))) ≤ ((q*j:ℕ):ℝ)

theorem duration_cost : duration_cost_stmt := by
  intro A L q j hA hL hj
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  push_cast
  have he : 4*(15*((L:ℝ)*q)*(A*((j:ℝ)/(64*A*L)+1))) =
      60*(q:ℝ)*(j/64 + A*L) := by
    field_simp
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) q),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) j)]

def fast_subsequences_stmt : Prop :=
  ∀ (I Ω : Type) [DecidableEq I] [Fintype Ω] (T : Tree I Ω)
    (A : ℝ) (L q j r : ℕ), 0 < A → 0 < L → 1024*A*L ≤ j → q*j ≤ 2*r →
    budget A (L*q) (j/(64*A*L)) (j/(64*A*L)+1) T →
    (2:ℝ)^(q*j)*integrate (fun z => if r ≤ z then 1 else 0) T ≤
      Real.exp (-((q*j:ℕ):ℝ)*Real.log 2/2)

theorem fast_subsequences : fast_subsequences_stmt := by
  intro I Ω _ _ T A L q j r hA hL hj hr ht
  have he := fast_tail I Ω T A (L*q) _ r hA.le ht
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
    (fast_cost _ _ _ hr (duration_cost A L q j hA hL hj))

def tests_union_stmt : Prop :=
  ∀ (I : Type) (F : Finset I) (p : I → ℝ) (m e : ℝ), 0 ≤ m →
    (∀ i ∈ F, p i ≤ Real.exp (-m*Real.log 2/2)) →
    (F.card:ℝ) ≤ Real.exp (m/4-e) → ∑ i ∈ F, p i ≤ Real.exp (-e)

theorem tests_union : tests_union_stmt := by
  intro I F p m e hm hp hn
  refine (Finset.sum_le_sum hp).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left log_two_limits.1 hm]

end TailEstimates

/-! Small-set expansion and error repair. The left vertices are
symbols, the right ones are labeled checks. Repeated groups retain
distinct labels. The damaged sums need not be random or disjoint. -/
section Repair
variable {I J : Type} [DecidableEq I] [DecidableEq J]

def checks (N : I → Finset J) (E : Finset I) := E.biUnion N

def hits (N : I → Finset J) (E : Finset I) (j : J) :=
  (E.filter fun i => j ∈ N i).card

def repeats (N : I → Finset J) (E : Finset I) :=
  (checks N E).filter fun j => 2 ≤ hits N E j

def risks (N : I → Finset J) (E : Finset I) (i : I) :=
  N i ∩ checks N (E.erase i)

def expands (N : I → Finset J) (c : ℕ) :=
  (∀ i, (N i).card = 32) ∧
  ∀ T : Finset I, T.card ≤ 8*c → 30*T.card ≤ (checks N T).card

def incidence_identity_stmt : Prop :=
  ∀ (I J : Type) [DecidableEq J] (N : I → Finset J) (E : Finset I) (F : Finset J),
    ∑ i ∈ E, (N i ∩ F).card = ∑ j ∈ F, hits N E j

theorem incidence_identity : incidence_identity_stmt := by
  intro I J _ N E F
  have hc (i) : (N i ∩ F).card = ∑ j ∈ F, if j ∈ N i then (1:ℕ) else 0 := by
    rw [← Finset.sum_filter]
    have he : F.filter (fun j => j ∈ N i) = N i ∩ F := by
      ext j
      simp [and_comm]
    simp [he]
  have hd (j) : hits N E j = ∑ i ∈ E, if j ∈ N i then (1:ℕ) else 0 := by
    rw [hits,← Finset.sum_filter]
    simp
  simp_rw [hc,hd]
  exact Finset.sum_comm

def total_checks_stmt : Prop :=
  ∀ (I J : Type) [DecidableEq J] (N : I → Finset J) (E : Finset I),
    (∀ i, (N i).card = 32) →
    ∑ j ∈ checks N E, hits N E j = 32*E.card

theorem total_checks : total_checks_stmt := by
  intro I J _ N E hn
  rw [← incidence_identity I J]
  have he (i) (hi : i ∈ E) : N i ⊆ checks N E :=
    fun j hj => mem_biUnion.mpr ⟨i,hi,hj⟩
  calc
    _ = ∑ _i ∈ E, 32 := Finset.sum_congr rfl fun i hi => by
      rw [inter_eq_left.mpr (he i hi),hn]
    _ = _ := by simp [Nat.mul_comm]

def collision_cost_stmt : Prop :=
  ∀ (I J : Type) [DecidableEq J] (N : I → Finset J) (c : ℕ) (E : Finset I),
    expands N c → E.card ≤ c → ∑ j ∈ repeats N E, hits N E j ≤ 4*E.card

theorem collision_cost : collision_cost_stmt := by
  intro I J _ N c E hn he
  have hi (j) (hj : j ∈ checks N E) :
      (if 2 ≤ hits N E j then hits N E j else 0) + 2 ≤ 2*hits N E j := by
    obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
    have h : 0 < hits N E j := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hij⟩⟩
    split <;> omega
  have h := Finset.sum_le_sum hi
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
    smul_eq_mul,← Finset.mul_sum,total_checks I J N E hn.1] at h
  have hl := hn.2 E (by omega)
  unfold repeats
  omega

def risk_incidence_stmt : Prop :=
  ∀ (I J : Type) [DecidableEq I] [DecidableEq J] (N : I → Finset J)
    (E : Finset I) (i : I), i ∈ E → risks N E i ⊆ N i ∩ repeats N E

theorem risk_incidence : risk_incidence_stmt := by
  intro I J _ _ N E i hi j hj
  obtain ⟨hn,hc⟩ := mem_inter.mp hj
  obtain ⟨k,hk,hkj⟩ := mem_biUnion.mp hc
  obtain ⟨hne,hke⟩ := mem_erase.mp hk
  refine mem_inter.mpr ⟨hn,mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hn⟩,?_⟩⟩
  have hs : ({k,i} : Finset I) ⊆ E.filter (fun l => j ∈ N l) := by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact mem_filter.mpr ⟨hke,hkj⟩
    · exact mem_filter.mpr ⟨hi,hn⟩
  exact (card_pair hne).symm.le.trans (card_le_card hs)

def inside_repairs_stmt : Prop :=
  ∀ (I J : Type) [DecidableEq I] [DecidableEq J] (N : I → Finset J)
    (c : ℕ) (E : Finset I), expands N c → E.card ≤ c →
    3*(E.filter fun i => 12 ≤ (risks N E i).card).card ≤ E.card

theorem inside_repairs : inside_repairs_stmt := by
  intro I J _ _ N c E hn he
  let S := E.filter fun i => 12 ≤ (risks N E i).card
  have h : 12*S.card ≤ 4*E.card := by
    calc
      _ = ∑ _i ∈ S, 12 := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ S, (N i ∩ repeats N E).card := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hi',hh⟩ := mem_filter.mp hi
        exact hh.trans (card_le_card (risk_incidence I J N E i hi'))
      _ ≤ ∑ i ∈ E, (N i ∩ repeats N E).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = ∑ j ∈ repeats N E, hits N E j := incidence_identity I J _ _ _
      _ ≤ _ := collision_cost I J N c E hn he
  change 3*S.card ≤ _
  omega

def union_budget_stmt : Prop :=
  ∀ (I J : Type) [DecidableEq I] [DecidableEq J] (N : I → Finset J)
    (E T : Finset I) (F : Finset J) (k : ℕ),
    (∀ i, (N i).card = 32) → checks N E ⊆ F →
    (∀ i ∈ T, k ≤ (N i ∩ F).card) →
    (checks N (E ∪ T)).card ≤ F.card + T.card*(32-k)

theorem union_budget : union_budget_stmt := by
  intro I J _ _ N E T F k hn hf ht
  have hs : checks N (E ∪ T) ⊆ F ∪ T.biUnion (fun i => N i \ F) := by
    intro j hj
    obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
    by_cases h : j ∈ F
    · exact mem_union.mpr (Or.inl h)
    have hi' : i ∈ T := (mem_union.mp hi).resolve_left
      (fun he => h (hf (mem_biUnion.mpr ⟨i,he,hij⟩)))
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨i,hi',mem_sdiff.mpr ⟨hij,h⟩⟩))
  refine (card_le_card hs).trans ((card_union_le _ _).trans (add_le_add le_rfl ?_))
  refine card_biUnion_le_card_mul _ _ _ fun i hi => ?_
  have he := card_sdiff_add_card_inter (N i) F
  rw [hn] at he
  have hk := ht i hi
  omega

def outside_repairs_stmt : Prop :=
  ∀ (I J : Type) [DecidableEq I] [DecidableEq J] (N : I → Finset J)
    (c : ℕ) (E U : Finset I), expands N c → E.card ≤ c →
    5*((U \ E).filter fun i => 12 ≤ (risks N E i).card).card ≤ E.card

theorem outside_repairs : outside_repairs_stmt := by
  intro I J _ _ N c E U hn he
  let S := (U \ E).filter fun i => 12 ≤ (risks N E i).card
  by_cases h0 : E.card = 0
  · rw [card_eq_zero.mp h0]
    simp [risks,checks]
  change 5*S.card ≤ E.card
  by_contra! h
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq (show E.card/5+1 ≤ S.card by omega)
  have hd : Disjoint E T := by
    refine disjoint_left.mpr fun i hi hit => ?_
    exact (mem_sdiff.mp (mem_filter.mp (ht hit)).1).2 hi
  have h1 := hn.2 (E ∪ T) (by rw [card_union_of_disjoint hd];omega)
  rw [card_union_of_disjoint hd] at h1
  have hh (i) (hi : i ∈ T) : 12 ≤ (N i ∩ checks N E).card := by
    obtain ⟨hi',hm⟩ := mem_filter.mp (ht hi)
    rwa [risks,erase_eq_of_notMem (mem_sdiff.mp hi').2] at hm
  have h2 := union_budget I J N E T (checks N E) 12 hn.1 (Subset.refl _) hh
  have h3 : (checks N E).card ≤ E.card*32 :=
    card_biUnion_le_card_mul E N 32 (fun i _ => (hn.1 i).le)
  omega

def corrupt_sums_stmt : Prop :=
  ∀ (I J : Type) [DecidableEq I] [DecidableEq J] (N : I → Finset J)
    (c : ℕ) (U : Finset I) (G : Finset J), expands N c → G.card ≤ c →
    2*(U.filter fun i => 4 ≤ (N i ∩ G).card).card ≤ G.card

theorem corrupt_sums : corrupt_sums_stmt := by
  intro I J _ _ N c U G hn hg
  by_cases h0 : G.card = 0
  · rw [card_eq_zero.mp h0]
    simp
  let S := U.filter fun i => 4 ≤ (N i ∩ G).card
  change 2*S.card ≤ G.card
  by_contra! h
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq (show G.card/2+1 ≤ S.card by omega)
  have h1 := hn.2 T (by omega)
  have h2 := union_budget I J N ∅ T G 4 hn.1 (by simp [checks])
    (fun i hi => (mem_filter.mp (ht hi)).2)
  rw [empty_union] at h2
  omega

def affected (N : I → Finset J) (E U : Finset I) (G : Finset J) :=
  U.filter fun i => 16 ≤ (risks N E i ∪ (N i ∩ G)).card

def repair_pass_stmt : Prop :=
  ∀ (I J : Type) [DecidableEq I] [DecidableEq J] (N : I → Finset J)
    (c : ℕ) (E U : Finset I) (G : Finset J), expands N c → E.card ≤ c → G.card ≤ c →
    30*(affected N E U G).card ≤ 16*E.card + 15*G.card

theorem repair_pass : repair_pass_stmt := by
  intro I J _ _ N c E U G hn he hg
  let B := E.filter fun i => 12 ≤ (risks N E i).card
  let D := (U \ E).filter fun i => 12 ≤ (risks N E i).card
  let F := U.filter fun i => 4 ≤ (N i ∩ G).card
  have hs : affected N E U G ⊆ (B ∪ D) ∪ F := by
    intro i hi
    obtain ⟨hi',ha⟩ := mem_filter.mp hi
    by_cases h : 4 ≤ (N i ∩ G).card
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi',h⟩))
    have ht := ha.trans (card_union_le _ _)
    have hh : 12 ≤ (risks N E i).card := by omega
    refine mem_union.mpr (Or.inl (mem_union.mpr ?_))
    by_cases hh' : i ∈ E
    · exact Or.inl (mem_filter.mpr ⟨hh',hh⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi',hh'⟩,hh⟩)
  have h1 : 3*B.card ≤ E.card := inside_repairs I J N c E hn he
  have h2 : 5*D.card ≤ E.card := outside_repairs I J N c E U hn he
  have h3 : 2*F.card ≤ G.card := corrupt_sums I J N c U G hn hg
  have h4 := (card_le_card hs).trans (card_union_le _ _)
  have h5 := card_union_le B D
  omega

def repair_charges_stmt : Prop :=
  ∀ (I J : Type) [DecidableEq I] [DecidableEq J] (N : I → Finset J)
    (c : ℕ) (E U X B : Finset I) (G : Finset J), expands N c → E.card ≤ c → G.card ≤ c →
    X ⊆ affected N E U G ∪ B → 10*X.card ≤ 6*E.card + 5*G.card + 10*B.card

theorem repair_charges : repair_charges_stmt := by
  intro I J _ _ N c E U X B G hn he hg hx
  have ha := (card_le_card hx).trans (card_union_le _ _)
  have hb := repair_pass I J N c E U G hn he hg
  omega

end Repair

/-! Controlling all intermediate error sets before using expansion.
Charges are arbitrary per-pass sets. Even their locations can depend
on the entire previous history of errors. -/
section Iteration

def charges {I : Type} (B : ℕ → Finset I) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, ((B i).card:ℝ)

lemma charge_order {I : Type} (B : ℕ → Finset I) {n m : ℕ} (hn : n ≤ m) :
    charges B n ≤ charges B m := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono hn) fun _ _ _ => by positivity

lemma charge_nonneg {I : Type} (B : ℕ → Finset I) (m) : 0 ≤ charges B m :=
  Finset.sum_nonneg fun _ _ => by positivity

def repeated_repair_stmt : Prop :=
  ∀ (I J : Type) [DecidableEq I] [DecidableEq J] (N : I → Finset J)
    (c m : ℕ) (U : Finset I) (G : Finset J) (E B : ℕ → Finset I),
    expands N c → G.card ≤ c →
    (∀ i < m, E (i+1) ⊆ affected N (E i) U G ∪ B i) →
    ((E 0).card:ℝ) + 5/4*G.card + charges B m ≤ c →
    ∀ i ≤ m, ((E i).card:ℝ) ≤ (3/5:ℝ)^i*(E 0).card + 5/4*G.card + charges B i

theorem repeated_repair : repeated_repair_stmt := by
  intro I J _ _ N c m U G E B hn hg hx hstart i hi
  induction i with
  | zero =>
    rw [pow_zero,one_mul]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (charge_nonneg B _)
  | succ i ih =>
    have hm : i ≤ m := by omega
    have he := ih hm
    have hec : (E i).card ≤ c := by
      have h1 : (3/5:ℝ)^i * (E 0).card ≤ (E 0).card :=
        mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      have h2 : ((E i).card:ℝ) ≤ c := by linarith only [he,h1,hstart,charge_order B hm]
      exact_mod_cast h2
    have hh := repair_charges I J N c (E i) U (E (i+1)) (B i) G hn hec hg (hx i hi)
    have hr : (10:ℝ)*(E (i+1)).card ≤
        6*(E i).card + 5*G.card + 10*(B i).card := by exact_mod_cast hh
    have hc : charges B (i+1) = charges B i + (B i).card := Finset.sum_range_succ _ _
    rw [pow_succ,hc]
    linarith only [he,hr,charge_nonneg B i]

def residual_decay_stmt : Prop :=
  ∀ (a n : ℕ), 2 ≤ a → n ≤ 4*2^a → (3/5:ℝ)^(8*a)*n ≤ 1/8

theorem residual_decay : residual_decay_stmt := by
  intro a n ha hn
  have hr : (n:ℝ) ≤ 4*2^a := by exact_mod_cast hn
  calc
    _ ≤ (3/5:ℝ)^(8*a)*(4*2^a) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 4 * ((3/5:ℝ)^8*2)^a := by rw [pow_mul,mul_pow];ring
    _ ≤ 4 * ((3/5:ℝ)^8*2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha)
        (by norm_num)
    _ ≤ 1/8 := by norm_num

def availability_stmt : Prop :=
  ∀ (I J : Type) [DecidableEq I] [DecidableEq J] (N : I → Finset J)
    (c a : ℕ) (U : Finset I) (G : Finset J) (E B : ℕ → Finset I),
    2 ≤ a → (E 0).card ≤ 4*2^a → expands N c → G.card ≤ c →
    (∀ i < 8*a, E (i+1) ⊆ affected N (E i) U G ∪ B i) →
    ((E 0).card:ℝ) + 5/4*G.card + charges B (8*a) ≤ c →
    7*((E (8*a)).card:ℝ) ≤ 10*G.card + 8*charges B (8*a)

theorem availability : availability_stmt := by
  intro I J _ _ N c a U G E B ha hn hex hg hx hc
  obtain h := repeated_repair I J N c (8*a) U G E B hex hg hx hc (8*a) le_rfl
  have he := residual_decay a _ ha hn
  by_cases h0 : (E (8*a)).card = 0
  · rw [h0,Nat.cast_zero,mul_zero]
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (charge_nonneg _ _))
  have hp : (1:ℝ) ≤ (E (8*a)).card := by exact_mod_cast (show 1 ≤ (E (8*a)).card by omega)
  linarith only [hp,h,he]

def error_elimination_stmt : Prop :=
  ∀ (I J : Type) [DecidableEq I] [DecidableEq J] (N : I → Finset J)
    (c a : ℕ) (U : Finset I) (E : ℕ → Finset I),
    2 ≤ a → (E 0).card ≤ 4*2^a → expands N c → (E 0).card ≤ c →
    (∀ i < 8*a, E (i+1) ⊆ affected N (E i) U ∅) →
    E (8*a) = ∅

theorem error_elimination : error_elimination_stmt := by
  intro I J _ _ N c a U E ha hn hex he hx
  have hb (m) : charges (fun _ => (∅ : Finset I)) m = 0 := by simp [charges]
  have h := availability I J N c a U ∅ E (fun _ => ∅) ha hn hex (by simp)
    (by simpa using hx) (by simpa [hb] using he)
  rw [hb,card_empty,Nat.cast_zero] at h
  have he' : ((E (8*a)).card:ℝ) ≤ 0 := by linarith
  simpa using he'

def replicated_cost_stmt : Prop :=
  ∀ (m : ℕ) (D : ℝ) (w e : ℕ → ℝ), 0 ≤ D → e m = 0 →
    (∀ i < m, w (i+1) = 2*w i) →
    (∀ i < m, 7*(w i*e i) ≤ 10*w i*e (i+1) + 8*D) →
      ∀ i ≤ m, w i*e i ≤ 4*D

theorem replicated_cost : replicated_cost_stmt := by
  intro m D w e hD he hw hstep i hi
  induction hi using Nat.decreasingInduction with
  | self => rw [he,mul_zero];positivity
  | of_succ i hi ih =>
    rw [hw i hi] at ih
    linarith only [ih,hstep i hi]

end Iteration

/-! A deterministic maximal inequality for adaptive paths. The
prefix lengths may be chosen separately for every output coordinate.
At each bisection the two partial terms have disjoint row supports.
Young's inequality pays for at most one more full half-block. -/
section Maximal
variable {I J : Type} [Fintype I] [Fintype J]

def applied (D : I → J → ℝ) (x : J → ℝ) (i : I) := ∑ j, D i j * x j
def energy {K : Type} [Fintype K] (x : K → ℝ) := ∑ k, (x k)^2
def normLimit (D : I → J → ℝ) (B : ℝ) :=
  ∀ x, energy (applied D x) ≤ B*energy x
def chunk (x : ℕ → J → ℝ) (n : ℕ) (j : J) := ∑ u ∈ range n, x u j
def varAbs (x : ℕ → J → ℝ) (n : ℕ) (j : J) := ∑ u ∈ range n, |x u j|
def shifted (x : ℕ → J → ℝ) (n : ℕ) (u : ℕ) := x (n+u)
def observed (D : I → J → ℝ) (x : ℕ → J → ℝ) (k : I → ℕ) (i : I) :=
  applied D (chunk x (k i)) i

lemma energy_nonneg {K : Type} [Fintype K] (x : K → ℝ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype J] in
lemma var_nonneg (x : ℕ → J → ℝ) (n j) : 0 ≤ varAbs x n j :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

def half_decomposition_stmt : Prop :=
  ∀ (J : Type) (x : ℕ → J → ℝ) (n m : ℕ) (j : J),
    chunk x (n+m) j = chunk x n j + chunk (shifted x n) m j ∧
    varAbs x (n+m) j = varAbs x n j + varAbs (shifted x n) m j

theorem half_decomposition : half_decomposition_stmt := by
  intro J x n m j
  simp only [chunk,varAbs,shifted,Finset.sum_range_add,true_and]

def energy_partition_stmt : Prop :=
  ∀ (J : Type) [Fintype J] (x : ℕ → J → ℝ) (n m : ℕ),
    energy (varAbs x n) + energy (varAbs (shifted x n) m) ≤ energy (varAbs x (n+m))

theorem energy_partition : energy_partition_stmt := by
  intro J _ x n m
  rw [energy,energy,energy,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [(half_decomposition J x n m j).2]
  linarith only [mul_nonneg (var_nonneg x n j) (var_nonneg (shifted x n) m j)]

def block_energy_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (D : I → J → ℝ)
    (x : ℕ → J → ℝ) (B : ℝ) (n : ℕ), 0 ≤ B → normLimit D B →
    energy (applied D (chunk x n)) ≤ B*energy (varAbs x n)

theorem block_energy : block_energy_stmt := by
  intro I J _ _ D x B n hb hd
  refine (hd _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hb)
  have hh : |chunk x n j| ≤ varAbs x n j := Finset.abs_sum_le_sum_abs _ _
  exact (sq_le_sq.mpr (hh.trans (le_abs_self _)))

def block_split_stmt : Prop :=
  ∀ (I J : Type) [Fintype J] (D : I → J → ℝ) (x : ℕ → J → ℝ)
    (n m : ℕ) (i : I), applied D (chunk x (n+m)) i =
      applied D (chunk x n) i + applied D (chunk (shifted x n) m) i

theorem block_split : block_split_stmt := by
  intro I J _ D x n m i
  unfold applied
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(half_decomposition J x n m j).1,mul_add]

omit [Fintype I] in
lemma empty_value (D : I → J → ℝ) (x : ℕ → J → ℝ) (i : I) :
    applied D (chunk x 0) i = 0 := by simp [applied,chunk]

def local_split_stmt : Prop :=
  ∀ (I J : Type) [Fintype J] (D : I → J → ℝ) (x : ℕ → J → ℝ)
    (k : I → ℕ) (n : ℕ) (i : I) (t : ℝ), 0 ≤ t →
    t*(observed D x k i)^2 ≤ (t+1) *
      ((observed D x (fun l => if k l ≤ n then k l else 0) i)^2 +
       (observed D (shifted x n) (fun l => k l - n) i)^2 +
       t*(applied D (chunk x n) i)^2)

theorem local_split : local_split_stmt := by
  intro I J _ D x k n i t ht
  simp only [observed]
  by_cases h : k i ≤ n
  · rw [if_pos h,Nat.sub_eq_zero_of_le h,empty_value]
    have hh := mul_nonneg (mul_nonneg (add_nonneg ht zero_le_one) ht)
      (sq_nonneg (applied D (chunk x n) i))
    linarith only [hh,sq_nonneg (applied D (chunk x (k i)) i)]
  · rw [if_neg h,empty_value]
    have he := block_split I J D x n (k i - n) i
    rw [Nat.add_sub_of_le (by omega : n ≤ k i)] at he
    rw [he]
    linarith only [sq_nonneg (t * applied D (chunk x n) i -
      applied D (chunk (shifted x n) (k i - n)) i)]

def split_cost_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (D : I → J → ℝ) (x : ℕ → J → ℝ)
    (k : I → ℕ) (n : ℕ) (t : ℝ), 0 ≤ t →
    t*energy (observed D x k) ≤ (t+1) *
      (energy (observed D x (fun l => if k l ≤ n then k l else 0)) +
       energy (observed D (shifted x n) (fun l => k l - n)) +
       t*energy (applied D (chunk x n)))

theorem split_cost : split_cost_stmt := by
  intro I J _ _ D x k n t ht
  unfold energy
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => local_split I J D x k n i t ht

lemma split_algebra {X Y Z W E F G t B : ℝ} (ht : 0 < t) (hb : 0 ≤ B)
    (hn : 0 ≤ F) (hs : t*X ≤ (t+1)*(Y+Z+t*W))
    (hy : Y ≤ t^2*B*E) (hz : Z ≤ t^2*B*F) (hw : W ≤ B*E) (he : E+F ≤ G) :
    X ≤ (t+1)^2*B*G := by
  have h1 : Y+Z ≤ t^2*B*G := by
    linarith only [hy,hz,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ t^2*B)]
  have h2 := hw.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right hn).trans he) hb)
  apply (mul_le_mul_iff_right₀ ht).mp
  refine hs.trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add h1 (mul_le_mul_of_nonneg_left h2 ht.le)) (by positivity : 0 ≤ t+1)).trans_eq ?_
  ring

def maximal_prefix_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (D : I → J → ℝ) (B : ℝ), 0 ≤ B →
    normLimit D B → ∀ (a : ℕ) (x : ℕ → J → ℝ) (k : I → ℕ),
      (∀ i, k i ≤ 2^a) →
      energy (observed D x k) ≤ ((a:ℝ)+1)^2*B*energy (varAbs x (2^a))

theorem maximal_prefix : maximal_prefix_stmt := by
  intro I J _ _ D B hb hd a
  induction a with
  | zero =>
    intro x k hk
    simp only [pow_zero,Nat.cast_zero,zero_add,one_pow,one_mul]
    refine le_trans ?_ (block_energy I J D x B 1 hb hd)
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hk i
    rw [pow_zero] at hi
    rcases (show k i = 0 ∨ k i = 1 by omega) with h|h
    · rw [observed,h,empty_value,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [observed,h]
  | succ a ih =>
    intro x k hk
    let n := 2^a
    have hh (i) : k i ≤ n+n := by
      have h := hk i
      rw [pow_succ,mul_two] at h
      exact h
    have h1 := ih x (fun i => if k i ≤ n then k i else 0)
      (by intro i;change (if k i ≤ n then k i else 0) ≤ n;split;assumption;exact Nat.zero_le _)
    have h2 := ih (shifted x n) (fun i => k i-n)
      (by intro i;change k i - n ≤ n;have := hh i;omega)
    have hp : 0 < (a:ℝ)+1 := by positivity
    have hs := split_cost I J D x k n _ hp.le
    have h3 := block_energy I J D x B n hb hd
    rw [Nat.cast_succ,pow_succ (2:ℕ) a,mul_two]
    exact split_algebra hp hb (energy_nonneg _) hs h1 h2 h3 (energy_partition J x n n)

def badPrefixes (D : I → J → ℝ) (x : ℕ → J → ℝ) (n : ℕ) (r : ℝ) :=
  univ.filter fun i => r ≤ (range (n+1)).sup'
    (by exact ⟨0,mem_range.mpr (by omega)⟩) (fun k => |applied D (chunk x k) i|)

def exceptional_rows_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (D : I → J → ℝ) (B : ℝ), 0 ≤ B →
    normLimit D B → ∀ (a : ℕ) (x : ℕ → J → ℝ) (r : ℝ), 0 ≤ r →
      ((badPrefixes D x (2^a) r).card:ℝ)*r^2 ≤
      ((a:ℝ)+1)^2*B*energy (varAbs x (2^a))

theorem exceptional_rows : exceptional_rows_stmt := by
  intro I J _ _ D B hb hd a x r hr
  classical
  let V := range (2^a+1)
  have hv : V.Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have hx (i) := Finset.exists_mem_eq_sup' hv (fun k => |applied D (chunk x k) i|)
  let k := fun i => Classical.choose (hx i)
  have hmem (i) : k i ∈ V := (Classical.choose_spec (hx i)).1
  have hmax (i) := (Classical.choose_spec (hx i)).2
  have hk (i) : k i ≤ 2^a := Nat.le_of_lt_succ (mem_range.mp (hmem i))
  refine le_trans ?_ (maximal_prefix I J D B hb hd a x k hk)
  calc
    _ = ∑ _i ∈ badPrefixes D x (2^a) r, r^2 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ badPrefixes D x (2^a) r, (observed D x k i)^2 := by
      refine Finset.sum_le_sum fun i hi => sq_le_sq.mpr ?_
      rw [abs_of_nonneg hr]
      exact (mem_filter.mp hi).2.trans_eq (hmax i)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)

end Maximal

/-! A signed column lookup. Orthogonality and the energy bound
on a masked sign table are separate hypotheses. -/
section Lookup
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def orthogonalSigns (W : J → J → ℝ) (d : ℝ) :=
  (∀ j k, W j k = W k j) ∧
  ∀ j k, (∑ t, W t j * W t k) = if j = k then d else 0

def decode (L : I → J → ℝ) (W : J → J → ℝ) (d : ℝ) (i : I) (j : J) :=
  (∑ k, L i k * W k j)/d

def composition_stmt : Prop :=
  ∀ (I J : Type) [Fintype J] (L : I → J → ℝ) (W : J → J → ℝ)
    (d : ℝ) (x : J → ℝ) (i : I),
    applied (decode L W d) x i = applied L (applied W x) i / d

theorem composition : composition_stmt := by
  intro I J _ L W d x i
  unfold applied decode
  simp_rw [div_mul_eq_mul_div,Finset.sum_mul,← Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

def column_identity_stmt : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (W : J → J → ℝ) (d : ℝ),
    orthogonalSigns W d → ∀ j k,
      applied W (fun i => W i k) j = if j = k then d else 0

theorem column_identity : column_identity_stmt := by
  intro J _ _ W d hw j k
  rw [← hw.2 j k,applied]
  exact Finset.sum_congr rfl fun i _ => by rw [hw.1 j i]

def lookup_identity_stmt : Prop :=
  ∀ (I J : Type) [Fintype J] [DecidableEq J] (L : I → J → ℝ) (W : J → J → ℝ)
    (d : ℝ), 0 < d → orthogonalSigns W d →
    ∀ i k, applied (decode L W d) (fun j => W j k) i = L i k

theorem lookup_identity : lookup_identity_stmt := by
  intro I J _ _ L W d hd hw i k
  rw [composition I J,applied]
  simp_rw [column_identity J W d hw]
  simp [hd.ne']

def parseval_stmt : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (W : J → J → ℝ) (d : ℝ),
    orthogonalSigns W d → ∀ x, energy (applied W x) = d * energy x

theorem parseval : parseval_stmt := by
  intro J _ _ W d hw x
  have he (j) : (∑ t, W t j * applied W x t) = d*x j := by
    calc
      _ = ∑ k, (∑ t, W t j * W t k) * x k := by
        simp_rw [applied,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
      _ = _ := by simp_rw [hw.2];simp
  calc
    _ = ∑ t, (∑ j, W t j * x j) * applied W x t := by simp only [energy,sq,applied]
    _ = ∑ j, (∑ t, W t j * applied W x t) * x j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
    _ = _ := by simp_rw [he];simp only [energy,Finset.mul_sum,sq,mul_assoc]

def decoded_norm_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (L : I → J → ℝ) (W : J → J → ℝ) (d b : ℝ), 0 < d →
    orthogonalSigns W d → normLimit L (b*d) → normLimit (decode L W d) b

theorem decoded_norm : decoded_norm_stmt := by
  intro I J _ _ _ L W d b hd hw hl x
  have h := hl (applied W x)
  rw [parseval J W d hw] at h
  calc
    _ = energy (applied L (applied W x)) / d^2 := by
      simp only [energy,composition I J,div_pow,Finset.sum_div]
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < d^2)).mpr (h.trans_eq (by ring))

def decoded_signal_stmt : Prop :=
  ∀ (I J : Type) [Fintype J] [DecidableEq J] (L : I → J → ℝ) (W : J → J → ℝ)
    (d : ℝ), 0 < d → orthogonalSigns W d →
    ∀ (v : J → ℝ) (i : I) k,
      applied (decode L W d) (fun j => W j k + v j) i =
        L i k + applied (decode L W d) v i

theorem decoded_signal : decoded_signal_stmt := by
  intro I J _ _ L W d hd hw v i k
  rw [← lookup_identity I J L W d hd hw i k]
  simp only [applied,mul_add,Finset.sum_add_distrib]

def lookup_path_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (L : I → J → ℝ) (W : J → J → ℝ) (d b : ℝ), 0 < d → 0 ≤ b →
    orthogonalSigns W d → normLimit L (b*d) →
    ∀ (a : ℕ) (x : ℕ → J → ℝ) (k : J),
      ∃ F : Finset I, (F.card:ℝ) ≤ 4*((a:ℝ)+1)^2*b*energy (varAbs x (2^a)) ∧
      ∀ i ∉ F, ∀ n ≤ 2^a,
        |applied (decode L W d) (fun j => W j k + chunk x n j) i - L i k| < 1/2

theorem lookup_path : lookup_path_stmt := by
  intro I J _ _ _ L W d b hd hb hw hl a x k
  let D := decode L W d
  have hn := decoded_norm I J L W d b hd hw hl
  refine ⟨badPrefixes D x (2^a) (1/2),?_,?_⟩
  · have h := exceptional_rows I J D b hb hn a x (1/2) (by norm_num)
    linarith only [h]
  · intro i hi n hn'
    rw [decoded_signal I J L W d hd hw,add_sub_cancel_left]
    by_contra! hh
    exact hi (mem_filter.mpr ⟨mem_univ _,Finset.le_sup'_iff _ |>.mpr
      ⟨n,mem_range.mpr (Nat.lt_succ_of_le hn'),hh⟩⟩)

end Lookup

section Motion
variable {J : Type} [Fintype J]

def diffSignal (P Q : ℕ → J → ℝ) (c : J → ℝ) (n : ℕ) (j : J) :=
  P n j - Q n j - c j

def incs (x : ℕ → J → ℝ) : ℕ → J → ℝ
  | 0 => x 0
  | k+1 => fun j => x (k+1) j - x k j

def path_sum_stmt : Prop :=
  ∀ (J : Type) (x : ℕ → J → ℝ) (n : ℕ) (j : J), chunk (incs x) (n+1) j = x n j

theorem path_sum : path_sum_stmt := by
  intro J x n j
  induction n with
  | zero => simp [chunk,incs]
  | succ n ih =>
    unfold chunk at *
    rw [Finset.sum_range_succ,ih,incs]
    ring

def motion_bound_stmt : Prop :=
  ∀ (J : Type) (P Q : ℕ → J → ℝ) (c : J → ℝ) (j : J) (n : ℕ),
    (∀ l < n, P l j ≤ P (l+1) j) → (∀ l < n, Q l j ≤ Q (l+1) j) →
    varAbs (incs (diffSignal P Q c)) (n+1) j ≤
      |diffSignal P Q c 0 j| + (P n j-P 0 j) + (Q n j-Q 0 j)

theorem motion_bound : motion_bound_stmt := by
  intro J P Q c j n hp hq
  induction n with
  | zero => simp [varAbs,incs]
  | succ n ih =>
    have hi := ih (fun l hl => hp l (by omega)) (fun l hl => hq l (by omega))
    have he : |incs (diffSignal P Q c) (n+1) j| ≤
        (P (n+1) j-P n j) + (Q (n+1) j-Q n j) := by
      simp only [incs,diffSignal,abs_le]
      constructor <;> linarith only [hp n (by omega),hq n (by omega)]
    unfold varAbs at *
    rw [Finset.sum_range_succ]
    linarith only [hi,he]

def sparse_variation_stmt : Prop :=
  ∀ (J : Type) [Fintype J] (x : ℕ → J → ℝ) (S : Finset J)
    (n : ℕ) (v : ℝ), (∀ j ∈ S, varAbs x n j ≤ v) →
    (∀ j ∉ S, ∀ l < n, x l j = 0) → energy (varAbs x n) ≤ S.card*v^2

theorem sparse_variation : sparse_variation_stmt := by
  intro J _ x S n v hs h0
  classical
  unfold energy
  rw [← Finset.sum_subset (subset_univ S) (show ∀ j ∈ univ, j ∉ S → (varAbs x n j)^2 = 0 from ?_)]
  · calc
      _ ≤ ∑ _j ∈ S, v^2 := Finset.sum_le_sum fun j hj =>
        pow_le_pow_left₀ (var_nonneg _ _ _) (hs j hj) _
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  · intro j _ hj
    have h : varAbs x n j = 0 := Finset.sum_eq_zero fun l hl => by
      rw [h0 j hj l (mem_range.mp hl),abs_zero]
    rw [h]
    norm_num

def motion_lookup_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (L : I → J → ℝ) (W : J → J → ℝ) (d b : ℝ), 0 < d → 0 ≤ b →
    orthogonalSigns W d → normLimit L (b*d) →
    ∀ (a : ℕ) (x : ℕ → J → ℝ) (k : J) (S : Finset J) (v : ℝ),
      (∀ j ∈ S, varAbs x (2^a) j ≤ v) → (∀ j ∉ S, ∀ l < 2^a, x l j = 0) →
      ∃ F : Finset I, (F.card:ℝ) ≤ 4*((a:ℝ)+1)^2*b*(S.card*v^2) ∧
      ∀ i ∉ F, ∀ n ≤ 2^a,
        |applied (decode L W d) (fun j => W j k + chunk x n j) i - L i k| < 1/2

theorem motion_lookup : motion_lookup_stmt := by
  intro I J _ _ _ L W d b hd hb hw hl a x k S v hs h0
  obtain ⟨F,hf,hg⟩ := lookup_path I J L W d b hd hb hw hl a x k
  exact ⟨F,hf.trans (mul_le_mul_of_nonneg_left (sparse_variation J x S _ v hs h0)
    (by positivity)),hg⟩

def digitize_stmt : Prop :=
  ∀ (P Q X ρ : ℝ), 0 < ρ → ρ < |P-Q| →
    max ((P+X)/2) ((Q+X)/2) + ρ/4 - max ((P+X)/2) ((Q+X)/2+ρ/2) =
      if Q < P then ρ/4 else -ρ/4

theorem digitize : digitize_stmt := by
  intro P Q X ρ hρ h
  rcases lt_abs.mp h with h|h
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),if_pos (by linarith)]
    ring
  · rw [max_eq_right (by linarith),max_eq_right (by linarith),if_neg (by linarith)]
    ring

def digital_and_stmt : Prop :=
  ∀ (A B C D : ℝ),
    (A+C)/2 - max ((B+C)/2) ((A+D)/2) = min (A-B) (C-D)/2

theorem digital_and : digital_and_stmt := by
  intro A B C D
  rcases le_total (A-B) (C-D) with h|h
  · rw [max_eq_left (by linarith),min_eq_left h]
    ring
  · rw [max_eq_right (by linarith),min_eq_right h]
    ring

end Motion

/-! Counter displays. Include the constant two in the potential.
Even the first overflow would cost 2^(d+1)-2 increments. -/
section Counter

structure Display where
  ptr : ℕ
  bits : ℕ → Bool

def digit (p : Display) (i : ℕ) : ℕ := if p.bits i then 2^(i+1)-1 else 0
def readBits (d : ℕ) (p : Display) : ℕ := ∑ i ∈ range d, digit p i
def height (d : ℕ) (p : Display) := readBits d p + 2^(p.ptr+1)

def increment (p : Display) : Display :=
  ⟨if p.bits p.ptr then p.ptr+1 else 0,
   fun j => if j = p.ptr then !(p.bits j) else p.bits j⟩

def counter : ℕ → Display
  | 0 => ⟨0,fun _ => false⟩
  | n+1 => increment (counter n)

def changed_digit_stmt : Prop :=
  ∀ (d : ℕ) (p : Display), p.ptr < d →
    readBits d (increment p) + digit p p.ptr = readBits d p + digit (increment p) p.ptr

theorem changed_digit : changed_digit_stmt := by
  intro d p hp
  have h : p.ptr ∈ range d := mem_range.mpr hp
  have he : (∑ i ∈ (range d).erase p.ptr, digit (increment p) i) =
      ∑ i ∈ (range d).erase p.ptr, digit p i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [digit,increment,(mem_erase.mp hi).1]
  unfold readBits
  rw [← Finset.sum_erase_add _ _ h,← Finset.sum_erase_add _ (digit p) h,he]
  omega

def exact_increment_stmt : Prop :=
  ∀ (d : ℕ) (p : Display), p.ptr < d →
    height d (increment p) = height d p + 1

theorem exact_increment : exact_increment_stmt := by
  intro d p hp
  have h := changed_digit d p hp
  have hn : 0 < (2:ℕ)^(p.ptr+1) := by positivity
  unfold height
  have m : (increment p).ptr = if p.bits p.ptr then p.ptr+1 else 0 := rfl
  rw [m]
  cases e : p.bits p.ptr
  · have hd : digit (increment p) p.ptr = 2^(p.ptr+1)-1 := by simp [digit,increment,e]
    rw [hd,show digit p p.ptr = 0 by simp [digit,e]] at h
    simp only [Bool.false_eq_true,if_false,pow_one,Nat.zero_add]
    omega
  · have hd : digit (increment p) p.ptr = 0 := by simp [digit,increment,e]
    rw [hd,show digit p p.ptr = 2^(p.ptr+1)-1 by simp [digit,e]] at h
    simp only [if_true,pow_succ (2:ℕ) (p.ptr+1)]
    omega

def before_overflow_stmt : Prop :=
  ∀ (d : ℕ) (p : Display), height d p < 2^(d+1) → p.ptr < d

theorem before_overflow : before_overflow_stmt := by
  intro d p h
  by_contra! he
  have hh : (2:ℕ)^(d+1) ≤ 2^(p.ptr+1) := pow_le_pow_right₀ (by decide) (by omega)
  unfold height at h
  omega

def counter_length_stmt : Prop :=
  ∀ (d n : ℕ), n+2 ≤ 2^(d+1) → height d (counter n) = n+2

theorem counter_length : counter_length_stmt := by
  intro d n hn
  induction n with
  | zero => simp [height,readBits,counter,digit]
  | succ n ih =>
    have h := ih (by omega)
    have hp := before_overflow d (counter n) (by omega)
    rw [counter,exact_increment d _ hp,h]

def distinct_displays_stmt : Prop :=
  ∀ (d n m : ℕ), n < m → m+2 ≤ 2^(d+1) → counter n ≠ counter m

theorem distinct_displays : distinct_displays_stmt := by
  intro d n m hnm hm he
  have hn := counter_length d n (by omega)
  rw [he,counter_length d m hm] at hn
  omega

def weightedWord (d : ℕ) (p : Display) := ∑ i ∈ range d,
  if p.bits i then (2:ℝ)^i else 0
def weightCount (d : ℕ) (p : Display) := ∑ i ∈ range d,
  if p.bits i then (1:ℝ) else 0

def potential_identity_stmt : Prop :=
  ∀ (d : ℕ) (p : Display), (height d p:ℝ) =
    2*weightedWord d p - weightCount d p + 2^(p.ptr+1)

theorem potential_identity : potential_identity_stmt := by
  intro d p
  unfold height readBits weightedWord weightCount
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases e : p.bits i
  · simp [digit,e]
  · simp [digit,e,pow_succ,mul_comm]

def recovered_read_stmt : Prop :=
  ∀ (d n : ℕ) (J : ℝ), 0 < d → 0 < J → n+2 ≤ 2^(d+1) →
    let p := counter n
    let M := (2:ℝ)^d-1
    2*J*M * (weightedWord d p / (J*M)) +
      J*d * (1-weightCount d p / (J*d)) +
      2^d * ((2:ℝ)^(p.ptr+1)/2^d) = n+(J*d+2)

theorem recovered_read : recovered_read_stmt := by
  intro d n J hd hJ hn p M
  have hm : 0 < M := sub_pos.mpr (one_lt_pow₀ (by norm_num) hd.ne')
  have hh := potential_identity d (counter n)
  rw [counter_length d n hn,Nat.cast_add,Nat.cast_ofNat] at hh
  change (n:ℝ) + 2 = 2*weightedWord d p - weightCount d p + 2^(p.ptr+1) at hh
  have h1 : 2*J*M * (weightedWord d p / (J*M)) = 2*weightedWord d p := by
    field_simp
  have h2 : J*d * (1-weightCount d p / (J*d)) = J*d-weightCount d p := by
    field_simp
  have h3 : 2^d * ((2:ℝ)^(p.ptr+1)/2^d) = (2:ℝ)^(p.ptr+1) := by
    field_simp
  rw [h1,h2,h3]
  linarith only [hh]

end Counter

/-! Lists, indexed from zero. A true entry selects the preceding
value. All comparisons in an update are made before any changes. -/
section Lists

def listValue (p : ℕ → Bool) (u : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | i+1 => if p i then listValue p u x i else u i

def allowed (p q : ℕ → Bool) (u : ℕ → ℝ) (x : ℝ) (m : ℕ) :=
  ∀ i < m, (p i = false → q i = true → u i ≤ listValue p u x i) ∧
    (p i = true → q i = false → listValue p u x i ≤ u i)

def raised_signal_stmt : Prop :=
  ∀ (p : ℕ → Bool) (u : ℕ → ℝ) (x : ℝ) (n : ℕ),
    (∀ i < n, p i = true) → listValue p u x n = x

theorem raised_signal : raised_signal_stmt := by
  intro p u x n h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [listValue,h n (by omega),if_pos rfl,ih (fun i hi => h i (by omega))]

def interrupted_stmt : Prop :=
  ∀ (p : ℕ → Bool) (u : ℕ → ℝ) (x : ℝ) (i n : ℕ), i < n → p i = false →
    ∃ k, i ≤ k ∧ k < n ∧ listValue p u x n = u k

theorem interrupted : interrupted_stmt := by
  intro p u x i n h hp
  induction n with
  | zero => omega
  | succ n ih =>
    rw [listValue]
    cases h' : p n with
    | false => exact ⟨n,by omega,by omega,rfl⟩
    | true =>
      have hne : i ≠ n := by rintro rfl;simp [hp] at h'
      obtain ⟨k,hk,hn,he⟩ := ih (by omega)
      exact ⟨k,hk,by omega,he⟩

def earlier_first_stmt : Prop :=
  ∀ (p q : ℕ → Bool) (u : ℕ → ℝ) (x : ℝ) (m : ℕ), allowed p q u x m →
    (∀ i j, i < j → j < m → u i < u j) →
    ∀ j < m, p j = false → q j = true → ∀ i < j, p i = true

theorem earlier_first : earlier_first_stmt := by
  intro p q u x m h hu j hj hp hq i hi
  by_contra! he
  obtain ⟨k,_,hk,hv⟩ := interrupted p u x i j hi (by simpa using he)
  have hc := (h j hj).1 hp hq
  rw [hv] at hc
  exact (hu k j hk hj).not_ge hc

def passage_order_stmt : Prop :=
  ∀ (p : ℕ → ℕ → Bool) (u : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (m t : ℕ),
    (∀ l < t, allowed (p l) (p (l+1)) (u l) (x l) m) →
    (∀ l < t, ∀ i j, i < j → j < m → u l i < u l j) →
    (∀ i < m, p t i = true) →
    ∃ T : ℕ → ℕ,
      (∀ i < m, p 0 i = false → T i < t ∧ p (T i) i = false ∧ p (T i+1) i = true) ∧
      (∀ i j, i < j → j < m → p 0 i = false → p 0 j = false → T i < T j)

theorem passage_order : passage_order_stmt := by
  intro p u x m t h hu he
  classical
  let T := fun i => (range (t+1)).filter (fun l => p l i = true)
  let first := fun i => if h : (T i).Nonempty then (T i).min' h else 0
  have spec (i) (hi : i < m) : first i ≤ t ∧ p (first i) i = true ∧
      ∀ l ≤ t, p l i = true → first i ≤ l := by
    have hn : (T i).Nonempty := ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),he i hi⟩⟩
    dsimp [first]
    rw [dif_pos hn]
    obtain ⟨hh1,hh2⟩ := mem_filter.mp (min'_mem (T i) hn)
    refine ⟨Nat.le_of_lt_succ (mem_range.mp hh1),hh2,?_⟩
    intro l hl hp
    exact min'_le _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)
  let f := fun i => first i - 1
  have properties (i) (hi : i < m) (hp : p 0 i = false) :
      f i < t ∧ p (f i) i = false ∧ p (f i+1) i = true := by
    obtain ⟨h1,h2,h3⟩ := spec i hi
    have hn : first i ≠ 0 := by intro hz;rw [hz,hp] at h2;contradiction
    have hl : f i < first i := by dsimp [f];omega
    have hh : f i+1 = first i := by dsimp [f];omega
    refine ⟨by omega,?_,hh.symm ▸ h2⟩
    cases hc : p (f i) i
    · rfl
    · exact False.elim (hl.not_ge (h3 (f i) (by omega) hc))
  refine ⟨f,properties,?_⟩
  intro i j hij hj hp hq
  obtain ⟨ht,h0,h1⟩ := properties j hj hq
  have hv := earlier_first _ _ _ _ _ (h _ ht) (hu _ ht) j hj h0 h1 i hij
  have hf := (spec i (by omega)).2.2 (f j) ht.le hv
  have he' : first i ≠ 0 := by
    intro h0'
    have hg := (spec i (by omega)).2.1
    rw [h0',hp] at hg
    contradiction
  change first i - 1 < f j
  omega

def dominant_holds_stmt : Prop :=
  ∀ (p q : ℕ → Bool) (u : ℕ → ℝ) (x : ℝ) (m r : ℕ), allowed p q u x m →
    r ≤ m → (∀ i < r, p i = true) → (∀ i < r, u i < x) → ∀ i < r, q i = true

theorem dominant_holds : dominant_holds_stmt := by
  intro p q u x m r h hm hp hx i hi
  cases hq : q i
  · have hv := (h i (by omega)).2 (hp i hi) hq
    rw [raised_signal p u x i (fun j hj => hp j (by omega))] at hv
    exact False.elim ((hx i hi).not_ge hv)
  · rfl

end Lists

/-! Clamping and closing the feedback route. -/
section Feedback

def clamp_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (_S : TimeScale P)
    (π : I → Bool) (x y : I → ℝ), realizes P π x →
    (∀ i, evalAt P i (π i) y ≤ y i) → ∀ i, x i ≤ y i

theorem clamp : clamp_stmt := by
  intro I _ P S π x y hx hy i
  have h (k) : x k - y k ≤ 0 + step P k (π k) (fun j => x j - y j) := by
    calc
      _ ≤ evalAt P k (π k) x - evalAt P k (π k) y := sub_le_sub (hx k).le (hy k)
      _ = _ := by
        simp only [evalAt,step,mul_sub,Finset.sum_sub_distrib]
        ring
  have h0 := time_comparison I P S (fun j => x j-y j) 0 le_rfl (fun k => ⟨π k,h k⟩) i
  simpa [sub_nonpos] using h0

def evaluation_unique_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (_S : TimeScale P)
    (π : I → Bool) (x y : I → ℝ), realizes P π x → realizes P π y → x = y

theorem evaluation_unique : evaluation_unique_stmt := by
  intro I _ P S π x y hx hy
  exact funext fun i => le_antisymm
    (clamp I P S π x y hx (fun j => (hy j).ge) i)
    (clamp I P S π y x hy (fun j => (hx j).ge) i)

def loop (r b X : ℝ) := r*X+(1-r)*b

def read_amplitude_stmt : Prop :=
  ∀ (M v X b A : ℝ), 0 < M → 0 < v →
    let r := M/(M+v)
    0 < r ∧ r < 1 ∧
      r/M * (M*X+v*(b+A)-v*A) = loop r b X

theorem read_amplitude : read_amplitude_stmt := by
  intro M v X b A hm hv r
  have hp : 0 < M+v := by positivity
  refine ⟨div_pos hm hp,(div_lt_one hp).mpr (by linarith),?_⟩
  unfold loop r
  field_simp
  ring

def loop_identity_stmt : Prop :=
  ∀ (r b X : ℝ), r < 1 → (X = loop r b X ↔ X = b)

theorem loop_identity : loop_identity_stmt := by
  intro r b X hr
  constructor
  · intro h
    unfold loop at h
    exact (mul_right_inj' (sub_pos.mpr hr).ne').mp
      (show (1-r)*X = (1-r)*b by linarith)
  · intro h
    rw [h,loop]
    ring

def display_substitution_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (_S : TimeScale P)
    (π : I → Bool) (x y : I → ℝ) (k : I) (r b : ℝ),
    realizes P π x → y k = b →
    (∀ i, i ≠ k → y i = evalAt P i (π i) y) →
    evalAt P k (π k) y = loop r b (y k) → x k = b

theorem display_substitution : display_substitution_stmt := by
  intro I _ P S π x y k r b hx hk he hloop
  have hy : realizes P π y := by
    intro i
    by_cases h : i = k
    · rw [h,hloop,hk,loop]
      ring
    · exact he i h
  exact (congrFun (evaluation_unique I P S π x y hx hy) k).trans hk

def reset_gap_stmt : Prop :=
  ∀ (n r : ℝ), r < 1 → (1-r)*n ≤ 1/256 →
    let b := r*n-3/8
    n-1 < b ∧ loop r (n-1) b < b-(1-r)/4

theorem reset_gap : reset_gap_stmt := by
  intro n r hr hn b
  have hh : 1/4 < b-(n-1) := by dsimp [b];linarith
  constructor
  · linarith
  · have h := mul_lt_mul_of_pos_left hh (sub_pos.mpr hr)
    unfold loop
    linarith only [h]

def close_gap_stmt : Prop :=
  ∀ (n r μ : ℝ), 0 ≤ n → r < 1 → (1-r)*n ≤ 1/256 → 0 < μ → 2*(1-r) < μ*(5/16) →
    let B := r*n-3/8
    let P := r*n-1/16
    let H := loop r (n+1) P
    P < H ∧ H-μ*(H-B) < P

theorem close_gap : close_gap_stmt := by
  intro n r μ hn hr he hm hg B P H
  have h1 : 0 < (n+1)-P := by
    dsimp [P]
    linarith only [mul_nonneg (sub_pos.mpr hr).le hn]
  have h2 : (n+1)-P ≤ 2 := by dsimp [P];linarith only [he]
  have hh : H-P = (1-r)*((n+1)-P) := by dsimp [H,loop];ring
  have hv : P < H := sub_pos.mp (hh.symm ▸ mul_pos (sub_pos.mpr hr) h1)
  have hb : 5/16 ≤ H-B := by
    have hd : P-B = 5/16 := by dsimp [P,B];ring
    linarith only [hv,hd]
  refine ⟨hv,?_⟩
  linarith only [hh,mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hr).le,hg,
    mul_le_mul_of_nonneg_left hb hm.le]

def incomplete_loss_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (w v : I → ℝ) (H B μ : ℝ) (k : I),
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, v i ≤ H) → B ≤ H → v k ≤ B →
    μ ≤ w k → (∑ i, w i * v i) ≤ H-μ*(H-B)

theorem incomplete_loss : incomplete_loss_stmt := by
  intro I _ w v H B μ k hw hs hv hb hk ht
  have hh : μ*(H-B) ≤ ∑ i, w i * (H-v i) := by
    refine (mul_le_mul ht (sub_le_sub le_rfl hk) (sub_nonneg.mpr hb) (hw k)).trans ?_
    exact Finset.single_le_sum (f := fun i => w i * (H-v i))
      (fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hv i))) (mem_univ k)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul] at hh
  linarith only [hh]

def exact_closure_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (w v : I → ℝ) (H B P μ : ℝ),
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → B ≤ H →
    (∀ i, 0 < w i → μ ≤ w i) → (∀ i, v i = H ∨ v i ≤ B) →
    H-μ*(H-B) < P → P ≤ ∑ i, w i*v i →
    (∀ i, 0 < w i → v i = H) ∧ ∑ i, w i*v i = H

theorem exact_closure : exact_closure_stmt := by
  intro I _ w v H B P μ hw hs hb ht hv hgap hP
  have hall (i) : v i ≤ H := (hv i).elim Eq.le fun h => h.trans hb
  have he (i) (hi : 0 < w i) : v i = H := by
    refine (hv i).resolve_right fun h => hgap.not_ge ?_
    exact hP.trans (incomplete_loss I w v H B μ i hw hs hall hb h (ht i hi))
  refine ⟨he,?_⟩
  calc
    _ = ∑ i, w i*H := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (hw i).eq_or_lt with h|h
      · rw [← h,zero_mul,zero_mul]
      · rw [he i h]
    _ = H := by rw [← Finset.sum_mul,hs,one_mul]

end Feedback

/-! The sign at an adjacent occupation vector. Here P.row includes
the discount, so every row sums to γ in the fixed-discount setting.
Supply is one at each state. -/
section Edges
variable {I : Type} [Fintype I]

def balance (P : Program I) (π : I → Bool) (w : I → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ ∀ j, w j = 1 + ∑ i, w i * P.row i (π i) j

def profit (P : Program I) (π : I → Bool) (w : I → ℝ) :=
  ∑ i, w i * P.reward i (π i)

def flow_positive_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (π : I → Bool) (w : I → ℝ),
    balance P π w → ∀ j, 1 ≤ w j

theorem flow_positive : flow_positive_stmt := by
  intro I _ P π w h j
  conv_rhs => rw [h.2 j]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => mul_nonneg (h.1 i) (P.nonneg _ _ _))

def mass_identity_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (π : I → Bool) (w : I → ℝ)
    (γ : ℝ), balance P π w → (∀ i a, ∑ j, P.row i a j = γ) →
      (1-γ)*(∑ i, w i) = Fintype.card I

theorem mass_identity : mass_identity_stmt := by
  intro I _ P π w γ h hu
  have he (i) : ∑ j, w i * P.row i (π i) j = w i*γ := by
    rw [← Finset.mul_sum,hu]
  have ht : (∑ j, w j) = ∑ j, (1 + ∑ i, w i * P.row i (π i) j) :=
    Finset.sum_congr rfl fun j _ => h.2 j
  rw [Finset.sum_add_distrib,Finset.sum_const,card_univ,nsmul_eq_mul,mul_one,
    Finset.sum_comm (f := fun j i => w i * P.row i (π i) j)] at ht
  simp_rw [he,← Finset.sum_mul] at ht
  linarith only [ht]

def price_transport_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (π : I → Bool) (w v : I → ℝ),
    balance P π w →
      (∑ i, w i * step P i (π i) v) = ∑ j, (w j - 1) * v j

theorem price_transport : price_transport_stmt := by
  intro I _ P π w v h
  simp only [step,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : w j-1 = ∑ i, w i * P.row i (π i) j := by linarith only [h.2 j]
  rw [he,Finset.sum_mul]
  simp only [mul_assoc]

def price_identity_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (π : I → Bool) (w v : I → ℝ),
    balance P π w →
    profit P π w - (∑ j, v j) = ∑ i, w i*(evalAt P i (π i) v - v i)

theorem price_identity : price_identity_stmt := by
  intro I _ P π w v h
  have hp := price_transport I P π w v h
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib] at hp
  change profit P π w - (∑ j, v j) =
    ∑ i, w i*(P.reward i (π i)+step P i (π i) v-v i)
  simp only [profit,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linarith only [hp]

def supported_profit_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (π : I → Bool) (w v : I → ℝ),
    balance P π w → realizes P π v → profit P π w = ∑ i, v i

theorem supported_profit : supported_profit_stmt := by
  intro I _ P π w v hw hv
  apply sub_eq_zero.mp
  rw [price_identity I P π w v hw]
  exact Finset.sum_eq_zero fun i _ => by rw [← hv i,sub_self,mul_zero]

def pivot_difference_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (π ρ : I → Bool) (w u v : I → ℝ)
    (k : I), balance P π w → balance P ρ u → realizes P π v →
    (∀ i, i ≠ k → π i = ρ i) →
    profit P ρ u - profit P π w = u k * (evalAt P k (ρ k) v - v k)

theorem pivot_difference : pivot_difference_stmt := by
  intro I _ P π ρ w u v k hw hu hv hp
  rw [supported_profit I P π w v hw hv,price_identity I P ρ u v hu]
  refine Finset.sum_eq_single_of_mem k (mem_univ _) ?_
  intro i _ h
  rw [← hp i h,← hv i,sub_self,mul_zero]

def pivot_orientation_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (π ρ : I → Bool) (w u v : I → ℝ)
    (k : I), balance P π w → balance P ρ u → realizes P π v →
    (∀ i, i ≠ k → π i = ρ i) →
    (profit P π w < profit P ρ u ↔ v k < evalAt P k (ρ k) v)

theorem pivot_orientation : pivot_orientation_stmt := by
  intro I _ P π ρ w u v k hw hu hv hp
  have hh := zero_lt_one.trans_le (flow_positive I P ρ u hu k)
  rw [← sub_pos,pivot_difference I P π ρ w u v k hw hu hv hp,
    mul_pos_iff_of_pos_left hh,sub_pos]

def changeAt [DecidableEq I] (π : I → Bool) (k i : I) :=
  if i = k then !(π i) else π i

def improving_edges_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Program I) (π : I → Bool)
    (w : (I → Bool) → I → ℝ) (v : I → ℝ),
    (∀ ρ, balance P ρ (w ρ)) → realizes P π v →
    (univ.filter fun k => profit P π (w π) < profit P (changeAt π k) (w (changeAt π k))) =
      (univ.filter fun k => v k < evalAt P k (!(π k)) v)

theorem improving_edges : improving_edges_stmt := by
  intro I _ _ P π w v hw hv
  ext k
  simp only [mem_filter,mem_univ,true_and]
  have he : ∀ i, i ≠ k → π i = changeAt π k i := by
    intro i hi
    simp [changeAt,hi]
  rw [pivot_orientation I P π (changeAt π k) _ _ v k (hw π) (hw _) hv he]
  simp [changeAt]

end Edges

/-! Combine the walk, its actual coupled endpoint values, and the
maximum principle. Each row is either direct or a protected walk.
The next represented action is determined by the new policy bits,
before any new value vector has been used. -/
section Projection
variable {I : Type} [Fintype I]

def represented (C : Chain) (p : Bits) : Bool :=
  if representsLeft C p then true else false

def fineStep (P : Program I) (π ρ : I → Bool) (y : I → ℝ) (δ : ℝ) :=
  ∀ i, (y i = evalAt P i (π i) y ∧
    (π i ≠ ρ i → evalAt P i (π i) y < evalAt P i (ρ i) y)) ∨
    ∃ (C : Chain) (p q : Bits) (z : ℕ → ℝ), (width C:ℝ)/C.A ≤ δ ∧
      solves C p (evalAt P i true y) (evalAt P i false y) z ∧ y i = z C.half ∧
      bitsChange C z p q ∧ π i = represented C p ∧ ρ i = represented C q

def walk_mixture_stmt : Prop :=
  ∀ (C : Chain) (p : Bits) (L R : ℝ) (z : ℕ → ℝ), solves C p L R z →
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ v ≤ width C / C.A ∧
      z C.half = (1-v)*(if represented C p then L else R) +
        v*(if !(represented C p) then L else R)

theorem walk_mixture : walk_mixture_stmt := by
  intro C p L R z hz
  have hl : C.half ≤ width C+1 := by unfold width;omega
  have hr := chance_range C p C.half hl
  have hw := representative_weight C p
  rw [walk_unique C p L R z hz C.half hl,walk]
  by_cases h : representsLeft C p
  · rw [if_pos h] at hw
    refine ⟨_,hr.1,hr.2,hw,?_⟩
    simp [represented,h]
    ring
  · rw [if_neg h] at hw
    refine ⟨_,sub_nonneg.mpr hr.2,sub_le_self _ hr.1,hw,?_⟩
    simp [represented,h]
    ring

def lifted_mixture_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (π ρ : I → Bool)
    (y : I → ℝ) (δ : ℝ), 0 ≤ δ → fineStep P π ρ y δ → closeRows P π δ y

theorem lifted_mixture : lifted_mixture_stmt := by
  intro I _ P π ρ y δ hδ h i
  rcases h i with hh|⟨C,p,_,z,hc,hz,hy,_,hp,_⟩
  · refine ⟨0,le_rfl,zero_le_one,hδ,?_⟩
    simpa using hh.1
  obtain ⟨v,hv,h1,hb,he⟩ := walk_mixture C p _ _ z hz
  refine ⟨v,hv,h1,hb.trans hc,?_⟩
  rw [hp]
  refine hy.trans (he.trans ?_)
  cases represented C p <;> rfl

def projected_preference_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (π ρ : I → Bool)
    (y : I → ℝ) (δ : ℝ), fineStep P π ρ y δ →
    ∀ i, π i ≠ ρ i → evalAt P i (π i) y < evalAt P i (ρ i) y

theorem projected_preference : projected_preference_stmt := by
  intro I _ P π ρ y δ h i hne
  rcases h i with hh|⟨C,p,q,z,_,hz,_,hu,hp,hq⟩
  · exact hh.2 hne
  obtain ⟨hl,hr⟩ := aligned_decision C p q _ _ z hz hu
  rw [hp,hq] at hne ⊢
  by_cases a : representsLeft C p <;> by_cases b : representsLeft C q
  · exact False.elim (hne (by simp [represented,a,b]))
  · simpa only [represented,if_pos a,if_neg b] using hl a b
  · simpa only [represented,if_neg a,if_pos b] using hr a b
  · exact False.elim (hne (by simp [represented,a,b]))

def projected_step_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Program I) (S : TimeScale P) (π ρ : I → Bool)
    (x y x' : I → ℝ) (R δ : ℝ), 0 ≤ R → 0 ≤ δ → rewardLimit P R →
    realizes P π x → realizes P ρ x' → fineStep P π ρ y δ →
    (∀ i, 2*errFactor S.cap R δ*S.cap <
      |evalAt P i true x - evalAt P i false x|) →
    (∀ i, x i ≤ x' i) ∧ (∀ i, π i ≠ ρ i → x i < evalAt P i (ρ i) x ∧ x i < x' i)

theorem projected_step : projected_step_stmt := by
  intro I _ P S π ρ x y x' R δ hR hδ hr hx hx' h hgap
  have hm := lifted_mixture I P π ρ y δ hδ h
  have ht (i) (hne : π i ≠ ρ i) : x i < evalAt P i (ρ i) x := by
    have ho := projected_preference I P π ρ y δ h i hne
    have ha : 2*errFactor S.cap R δ*S.cap <
        |evalAt P i (ρ i) x - evalAt P i (π i) x| := by
      cases h0 : ρ i <;> cases h1 : π i
      · exact False.elim (hne (h1.trans h0.symm))
      · rw [abs_sub_comm];exact hgap i
      · exact hgap i
      · exact False.elim (hne (h1.trans h0.symm))
    rw [hx i]
    rcases lt_abs.mp ha with hp|hp
    · have hB : 0 ≤ S.cap := zero_le_one.trans S.atLeast
      have hn : 0 ≤ 2*errFactor S.cap R δ*S.cap := by unfold errFactor;positivity
      linarith only [hn,hp]
    · have hh := preserve_order I P S π x y R δ hR hδ hr hx hm i (ρ i) (π i)
        (by linarith only [hp])
      exact False.elim (ho.not_ge hh.le)
  have hw (i) : x i ≤ evalAt P i (ρ i) x := by
    by_cases h' : π i = ρ i
    · rw [← h'];exact (hx i).le
    · exact (ht i h').le
  refine ⟨policy_improvement I P S ρ x x' hx' hw,?_⟩
  intro i hi
  exact ⟨ht _ hi,by linarith only [ht i hi,strict_gain I P S ρ x x' hx' hw i]⟩

end Projection

/-! Fair independent initialization, modeled by a uniform subset
of the positions. Membership indicates the *right* action. -/
section Fair
variable {I : Type} [DecidableEq I]

def fair (U : Finset I) (_ : ↥U.powerset) : ℝ := 1/(U.powerset.card:ℝ)

def fair_subset_stmt : Prop :=
  ∀ (I : Type) [DecidableEq I] (U R : Finset I), R ⊆ U →
    inclusionLaw (fair U) (fun w => w.val) R (1/2)

theorem fair_subset : fair_subset_stmt := by
  intro I _ U R hr T ht
  have hT := (mem_powerset.mp ht).trans hr
  have hs : (U.powerset.filter (fun A => T ⊆ A)).card ≤ (U \ T).powerset.card := by
    refine card_le_card_of_injOn (fun A => A \ T) ?_ ?_
    · intro A ha
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp ha).1)
        (Subset.refl T))
    · intro A ha B hb e
      have he : A \ T = B \ T := e
      calc
        A = (A \ T) ∪ T := (sdiff_union_of_subset (mem_filter.mp ha).2).symm
        _ = B := by rw [he,sdiff_union_of_subset (mem_filter.mp hb).2]
  unfold fair
  rw [uniform_count U.powerset (fun A => T ⊆ A)]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans_eq ?_
  rw [card_powerset,card_powerset,card_sdiff_of_subset hT,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,div_pow,one_pow]
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul,← pow_add,
    Nat.sub_add_cancel (card_le_card hT)]

def eighth_decay_stmt : Prop :=
  ∀ (m r : ℕ) (p : ℝ), 5*m ≤ 8*r → 0 ≤ p → p*2^r ≤ (3/2:ℝ)^m →
    p^8 ≤ (6561/8192:ℝ)^m

theorem eighth_decay : eighth_decay_stmt := by
  intro m r p h hp he
  have hh := pow_le_pow_left₀ (show 0 ≤ p * 2^r by positivity) he 8
  rw [mul_pow,← pow_mul,← pow_mul] at hh
  have hs : (2:ℝ)^(5*m) ≤ 2^(r*8) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^(5*m))).mp
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ p^8)).trans (hh.trans_eq ?_)
  rw [mul_comm m 8,pow_mul,pow_mul,← mul_pow]
  norm_num

def threshold (m : ℕ) := 5*m/8+1

def crowded (R A : Finset I) := 5*R.card < 8*(R ∩ A).card

instance (R A : Finset I) : Decidable (crowded R A) := by unfold crowded;infer_instance

def costFair (U R : Finset I) :=
  ∑ w : ↥U.powerset, if crowded R w.val then fair U w else 0

def crowding_stmt : Prop :=
  ∀ (I : Type) [DecidableEq I] (U R : Finset I), R ⊆ U →
    costFair U R ^ 8 ≤ (6561/8192:ℝ)^R.card

theorem crowding : crowding_stmt := by
  intro I _ U R hr
  have hf (w) : 0 ≤ fair U w := by unfold fair;positivity
  have hg := mark_moment I (↥U.powerset) (fair U) (fun w => w.val) R (1/2) 1
    zero_le_one (fair_subset I U R hr)
  rw [show (1+1*(1/2):ℝ) = 3/2 by norm_num,show (1+1:ℝ) = 2 by norm_num] at hg
  refine eighth_decay R.card (threshold R.card) _ (by unfold threshold;omega) ?_ ?_
  · exact Finset.sum_nonneg fun w _ => by split <;> simp [hf]
  · unfold costFair
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) hg
    by_cases hh : crowded R w.val
    · rw [if_pos hh]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ?_) (hf w)
      unfold crowded at hh
      change threshold R.card ≤ (R ∩ w.val).card
      unfold threshold
      omega
    · rw [if_neg hh,zero_mul]
      exact mul_nonneg (hf w) (by positivity)

end Fair

section Starts

def fromRight (A : Finset ℕ) : Bits := fun i => if i ∈ A then false else true
def suffixOf (C : Chain) (i : ℕ) := range (width C) \ range i
def exceptionalCenters (C : Chain) :=
  (range C.half).biUnion fun i => (range (width C)).powerset.filter
    (fun A => crowded (suffixOf C i) A)

def right_accounting_stmt : Prop :=
  ∀ (A : Finset ℕ) (n : ℕ), leftCount (fromRight A) n = (range n \ A).card

theorem right_accounting : right_accounting_stmt := by
  intro A n
  have he : (range n \ A) = (range n).filter (fun i => i ∉ A) := by
    ext i
    simp
  rw [he,leftCount]
  calc
    _ = ∑ i ∈ range n, if i ∉ A then (1:ℕ) else 0 := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : j ∈ A <;> simp [fromRight,h]
    _ = _ := by rw [← Finset.sum_filter];simp

def suffix_accounting_stmt : Prop :=
  ∀ (C : Chain) (A : Finset ℕ) (i : ℕ), i ≤ width C →
    leftCount (fromRight A) (width C) - leftCount (fromRight A) i =
      (suffixOf C i \ A).card

theorem suffix_accounting : suffix_accounting_stmt := by
  intro C A i hi
  rw [right_accounting,right_accounting,← card_sdiff_of_subset
    (sdiff_subset_sdiff (range_mono hi) (Subset.refl A))]
  congr 1
  ext j
  simp only [suffixOf,mem_sdiff]
  tauto

def robust_centers_stmt : Prop :=
  ∀ (C : Chain) (A : Finset ℕ) (q : Bits), C.gain = 4 → A ⊆ range (width C) →
    A ∉ exceptionalCenters C → 32 * altered (fromRight A) q (width C) ≤ width C →
      representsLeft C q

theorem robust_centers : robust_centers_stmt := by
  intro C A q hg ha he hd
  refine typical_left C (fromRight A) q hg ?_ hd
  intro i hi
  have hi' : i ≤ width C := by unfold width;omega
  have h : ¬crowded (suffixOf C i) A := by
    intro hx
    exact he (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨mem_powerset.mpr ha,hx⟩⟩)
  have hm := card_sdiff_add_card_inter (suffixOf C i) A
  have hs : (suffixOf C i).card = width C-i := by
    rw [suffixOf,card_sdiff_of_subset (range_mono hi'),card_range,card_range]
  rw [suffix_accounting C A i hi']
  unfold crowded at h
  omega

def center_count_stmt : Prop :=
  ∀ C : Chain, (((exceptionalCenters C).card:ℝ) / ((range (width C)).powerset.card:ℝ))^8 ≤
    (C.half:ℝ)^8 * (6561/8192:ℝ)^C.half

theorem center_count : center_count_stmt := by
  intro C
  let U := range (width C)
  let F := fun i => U.powerset.filter (fun A => crowded (suffixOf C i) A)
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (range C.half) (fun j => (F j).card)
    (nonempty_range_iff.mpr C.hp.ne')
  have hu := mem_range.mp hi
  have hcard : (exceptionalCenters C).card ≤ C.half * (F i).card := by
    simpa only [card_range] using card_biUnion_le_card_mul (range C.half) F (F i).card hm
  have hc := crowding ℕ U (suffixOf C i) sdiff_subset
  have hh : costFair U (suffixOf C i) = ((F i).card:ℝ)/U.powerset.card :=
    uniform_count U.powerset (fun A => crowded (suffixOf C i) A)
  rw [hh] at hc
  have hm' : C.half ≤ (suffixOf C i).card := by
    have hr : i ≤ width C := by unfold width;omega
    rw [suffixOf,card_sdiff_of_subset (range_mono hr),card_range,card_range]
    unfold width
    omega
  have he : ((exceptionalCenters C).card:ℝ) / U.powerset.card ≤
      (C.half:ℝ) * ((F i).card/U.powerset.card : ℝ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) he 8).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hc.trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm')) (by positivity)

end Starts

/-! A concrete feedback check with genuine improvement. The old
program pays either zero or one, returning to itself with probability
one half. Both endpoints therefore depend on the represented state. -/
section Example

def feedbackChain : Chain := ⟨1,by decide,2,by decide,by decide,4096,by norm_num⟩
def turnLeft (C : Chain) : Bits := fun i => if i < width C then true else false
def noLeft : Bits := fun _ => false
def toy : Program Unit where
  reward _ a := if a then 1 else 0
  row _ _ _ := 1/2
  nonneg := by intros;norm_num
  size := by intros;norm_num

def toyScale : TimeScale toy where
  z _ := 2
  lower := by intros;norm_num
  pay := by intros;norm_num [toy]
  cap := 2
  atLeast := by norm_num
  bound := by intros;exact le_rfl

def whole_walk_stmt : Prop :=
  ∀ (C : Chain) (R : ℝ),
    represented C noLeft = false ∧ represented C (turnLeft C) = true ∧
    bitsChange C (walk C noLeft (R+1) R) noLeft (turnLeft C)

theorem whole_walk : whole_walk_stmt := by
  intro C R
  have h0 : leftCount noLeft (width C) = 0 := by simp [leftCount,noLeft]
  have h1 : leftCount (turnLeft C) (width C) = width C := by
    unfold leftCount
    calc
      _ = ∑ _i ∈ range (width C), 1 := Finset.sum_congr rfl fun i hi => by
        simp [turnLeft,mem_range.mp hi]
      _ = _ := by simp
  have hn := resistant_right C noLeft (by rw [h0,mul_zero];unfold width;have := C.hp;omega)
  have hl := resistant_left C (turnLeft C) (by rw [h1];omega)
  refine ⟨by simp [represented,hn],by simp [represented,hl],?_⟩
  intro i hi
  have hv : i < width C := by
    by_contra h
    exact hi (by simp [turnLeft,noLeft,h])
  refine ⟨hv,?_⟩
  have he := (aligned_actions C noLeft (R+1) R _ (solve_equations _ _ _ _) i hv).2.mpr
    (by linarith)
  simpa only [turnLeft,if_pos hv,noLeft] using he

def toyValue (_ : Unit) := 2*(1-chance feedbackChain noLeft feedbackChain.half)

lemma toy_at (x : Unit → ℝ) (a : Bool) :
    evalAt toy () a x = (if a then 1 else 0) + x ()/2 := by
  simp [evalAt,toy]
  ring

def example_dynamics_stmt : Prop :=
  ∃ y : Unit → ℝ, fineStep toy (fun _ => false) (fun _ => true) y (1/1024) ∧
    (∀ i, y i ≠ evalAt toy i false y) ∧
    realizes toy (fun _ => false) (fun _ => 0) ∧
    realizes toy (fun _ => true) (fun _ => 2)

theorem example_dynamics : example_dynamics_stmt := by
  have he := whole_walk feedbackChain (toyValue ()/2)
  have hl : evalAt toy () true toyValue = toyValue ()/2 + 1 := by rw [toy_at];simp [add_comm]
  have hr : evalAt toy () false toyValue = toyValue ()/2 := by rw [toy_at];simp
  refine ⟨toyValue,?_,?_,?_,?_⟩
  · rintro ⟨⟩
    refine Or.inr ⟨feedbackChain,noLeft,turnLeft feedbackChain,
      walk feedbackChain noLeft (toyValue ()/2+1) (toyValue ()/2),?_,?_,?_,he.2.2,
      he.1.symm,he.2.1.symm⟩
    · norm_num [feedbackChain,width]
    · rw [hl,hr]
      exact solve_equations _ _ _ _
    · unfold toyValue walk
      ring
  · rintro ⟨⟩
    rw [hr]
    have hc : chance feedbackChain noLeft feedbackChain.half < 1 := by
      have hh : feedbackChain.half < width feedbackChain+1 := by decide
      have ht : partialMass feedbackChain noLeft feedbackChain.half <
          partialMass feedbackChain noLeft (feedbackChain.half+1) := by
        unfold partialMass
        rw [Finset.sum_range_succ]
        exact lt_add_of_pos_right _ (weight_pos _ _ _)
      have hn : partialMass feedbackChain noLeft (feedbackChain.half+1) ≤
          normMass feedbackChain noLeft :=
        Finset.sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun i _ _ => (weight_pos _ _ i).le)
      exact (div_lt_one (norm_pos _ _)).mpr (ht.trans_le hn)
    unfold toyValue
    linarith only [hc]
  · rintro ⟨⟩
    rw [toy_at]
    norm_num
  · rintro ⟨⟩
    rw [toy_at]
    norm_num

def feedback_certificate_stmt : Prop :=
  ∃ (y x x' : Unit → ℝ) (π ρ : Unit → Bool) (R δ : ℝ),
    0 < R ∧ 0 < δ ∧ rewardLimit toy R ∧ realizes toy π x ∧ realizes toy ρ x' ∧
    fineStep toy π ρ y δ ∧ (∀ i, y i ≠ evalAt toy i (π i) y) ∧
    (∀ i, 2*errFactor toyScale.cap R δ*toyScale.cap <
      |evalAt toy i true x - evalAt toy i false x|) ∧
    ∀ i, π i ≠ ρ i ∧ x i < evalAt toy i (ρ i) x ∧ x i < x' i

theorem feedback_certificate : feedback_certificate_stmt := by
  obtain ⟨y,hf,he,hx,hx'⟩ := example_dynamics
  have hr : rewardLimit toy 1 := by intro i a;cases a <;> norm_num [toy]
  have hg (i : Unit) : 2*errFactor toyScale.cap 1 (1/1024)*toyScale.cap <
      |evalAt toy i true (fun _ => 0) - evalAt toy i false (fun _ => 0)| := by
    cases i
    rw [toy_at,toy_at]
    norm_num [errFactor,toyScale]
  have hh := projected_step Unit toy toyScale _ _ _ y _ 1 (1/1024)
    zero_le_one (by norm_num) hr hx hx' hf hg
  exact ⟨y,_,_,_,_,_,_,zero_lt_one,by norm_num,hr,hx,hx',hf,he,hg,
    fun i => ⟨by decide,hh.2 i (by decide)⟩⟩

end Example

/-! Padding. A resource ceiling of 2^a (a+1)^m, up to constant
factors, loses only one extra logarithm to absorb the constants.
All logarithms in the conversion are natural. -/
section Padding

def exponentAt (N m : ℕ) := (N:ℝ) / (Real.log N)^(m+1)

def size_to_log_stmt : Prop :=
  ∀ (a N : ℕ), 0 < a → 2^a ≤ N →
    0 < Real.log N ∧ (a:ℝ)+1 ≤ 4*Real.log N

theorem size_to_log : size_to_log_stmt := by
  intro a N ha hn
  have h1 : (2:ℝ)^a ≤ N := by exact_mod_cast hn
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left log_two_limits.1 (Nat.cast_nonneg (α := ℝ) a)
  have h4 : (1:ℝ) ≤ a := by exact_mod_cast ha
  constructor <;> linarith only [h2,h3,h4]

def exponent_control_stmt : Prop :=
  ∀ (a N m : ℕ) (c : ℝ), 0 < a → 2^a ≤ N →
    N ≤ 2^(a+1)*(a+1)^m → 2*4^m ≤ c*Real.log N →
    exponentAt N m ≤ c*2^a

theorem exponent_control : exponent_control_stmt := by
  intro a N m c ha hlo hhi hc
  obtain ⟨hp,hs⟩ := size_to_log a N ha hlo
  have hm : (N:ℝ) ≤ 2^(a+1)*((a:ℝ)+1)^m := by exact_mod_cast hhi
  rw [exponentAt,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2^(a+1)*(4*Real.log N)^m := hm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hs m) (by positivity))
    _ = (2*4^m)*(2^a*(Real.log N)^m) := by rw [mul_pow,pow_succ];ring
    _ ≤ c*Real.log N*(2^a*(Real.log N)^m) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [pow_succ];ring

def count_budget_stmt : Prop :=
  ∀ (d : ℕ) (D : ℝ), 2 ≤ d → D ≤ d/4 → Real.exp D ≤ (2:ℝ)^d-2

theorem count_budget : count_budget_stmt := by
  intro d D hd hh
  have h0 : 1 ≤ d-1 := by omega
  have h1 : (2:ℝ) ≤ 2^(d-1) := by
    simpa using (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h0)
  have h2 : (2:ℝ)^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  refine le_trans (b := (2:ℝ)^(d-1)) ?_ (by linarith only [h1,h2])
  rw [exp_two_power,Real.exp_le_exp]
  have hr : (2:ℝ) ≤ d := by exact_mod_cast hd
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  linarith only [hh,hr,mul_le_mul_of_nonneg_left log_two_limits.1
    (by linarith only [hr] : (0:ℝ) ≤ d-1)]

def near_exponential_stmt : Prop :=
  ∀ (a N m : ℕ) (c : ℝ), 0 < a → 2^a ≤ N →
    N ≤ 2^(a+1)*(a+1)^m → 2*4^m ≤ min c (1/4)*Real.log N →
    ∀ (Ω : Type) [DecidableEq Ω] (space good : Finset Ω)
      (p : Ω → ℝ) (changed : Ω → Finset ℕ), good ⊆ space →
    (∀ w, 0 ≤ p w) → (∑ w ∈ space, p w) = 1 →
    (∑ w ∈ space \ good, p w) ≤ Real.exp (-c*2^a) →
    (∀ w ∈ good, ∃ f : ℕ → ℕ, Set.InjOn f ↑(range (2^(2^a)-2)) ∧
      ∀ t ∈ range (2^(2^a)-2), f t ∈ changed w) →
    let D := exponentAt N m
    (∑ w ∈ space, if Real.exp D ≤ ((changed w).card:ℝ) then p w else 0) ≥
      1-Real.exp (-D) ∧
    (∑ w ∈ space, p w * (changed w).card) ≥ Real.exp D * (1-Real.exp (-D))

theorem near_exponential : near_exponential_stmt := by
  intro a N m c ha hlo hhi hc Ω _ space good p changed hs hp hm hf ht D
  have he := exponent_control a N m _ ha hlo hhi hc
  have hd : 2 ≤ (2:ℕ)^a := by
    simpa using pow_le_pow_right₀ (show 1 ≤ (2:ℕ) by decide) (show 1 ≤ a from ha)
  have hb : D ≤ ((2^a:ℕ):ℝ)/4 := by
    have h := he.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact h.trans_eq (by ring)
  have hx := count_budget _ D hd hb
  have hsize (w) (hw : w ∈ good) : Real.exp D ≤ ((changed w).card:ℝ) := by
    obtain ⟨f,hi,hf'⟩ := ht w hw
    have hh : (range (2^(2^a)-2)).card ≤ (changed w).card :=
      card_le_card_of_injOn f (fun _ h => hf' _ h) hi
    rw [card_range] at hh
    have hh' : 2^(2^a) ≤ (changed w).card+2 := by omega
    have hc' : (2:ℝ)^(2^a) ≤ (changed w).card+2 := by exact_mod_cast hh'
    linarith only [hx,hc']
  have hmass : 1-Real.exp (-D) ≤ ∑ w ∈ good, p w := by
    have hc' : D ≤ c*2^a := he.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hr : Real.exp (-c*2^a) ≤ Real.exp (-D) :=
      Real.exp_le_exp.mpr (by linarith only [hc'])
    have h := Finset.sum_sdiff hs (f := p)
    linarith only [hr,hf,hm,h]
  constructor
  · refine hmass.trans ?_
    calc
      _ = ∑ w ∈ good, if Real.exp D ≤ ((changed w).card:ℝ) then p w else 0 :=
        Finset.sum_congr rfl fun w hw => (if_pos (hsize w hw)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun w _ _ => by
        split <;> simp [hp]
  · calc
      _ ≤ Real.exp D * ∑ w ∈ good, p w :=
        mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le
      _ ≤ ∑ w ∈ good, p w * (changed w).card := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun w hw => by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hsize w hw) (hp w)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs
        fun w _ _ => mul_nonneg (hp w) (by positivity)

end Padding

/-! Shrinking layers. The hypotheses below are squared Euclidean
bounds. They permit arbitrary choices of slots at each output. -/
section Layers
variable {I : Type} [Fintype I]

def transported_mass_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (w y z : I → ℝ) (n : ℝ), n = Fintype.card I → 0 < n →
    n * energy w ≤ 32 →
    64 * energy (fun i => y i-1/n) ≤ energy w →
    (∀ i, 0 ≤ z i ∧ z i ≤ 2*y i) →
    n * energy z ≤ 16

theorem transported_mass : transported_mass_stmt := by
  intro I _ w y z n hn hp hw he hz
  have h1 (i) : (z i)^2 ≤ 8*((y i-1/n)^2 + (1/n)^2) := by
    have h := pow_le_pow_left₀ (hz i).1 (hz i).2 2
    linarith only [h,sq_nonneg (y i-2*(1/n))]
  have h2 := Finset.sum_le_sum (s := univ) fun i _ => h1 i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,card_univ,nsmul_eq_mul,
    ← hn] at h2
  have h3 : n * (n * (1/n)^2) = 1 := by field_simp
  unfold energy at *
  linarith only [hw,mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_left h2 hp.le,h3]

def short_mass_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (w : I → ℝ) (E : Finset I) (d : ℝ),
    0 ≤ d → d*energy w ≤ 16 → d*(∑ i ∈ E, w i)^2 ≤ 16*E.card

theorem short_mass : short_mass_stmt := by
  intro I _ w E d hd hw
  have h := Finset.sum_mul_sq_le_sq_mul_sq E w (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul] at h
  have he : ∑ i ∈ E, (w i)^2 ≤ energy w :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _ => sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h hd).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left he hd).trans hw) (by positivity)

def half_faults_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (y : I → ℝ) (s μ : ℝ),
    μ ≤ 1/8 → 64 * energy (fun i => y i-μ) ≤ s →
    9*((univ.filter fun i => 1/2 ≤ y i).card:ℝ) ≤ s

theorem half_faults : half_faults_stmt := by
  intro I _ y s μ hm ht
  let F := univ.filter fun i => 1/2 ≤ y i
  have h (i) (hi : i ∈ F) : 9 ≤ 64*(y i-μ)^2 := by
    have hv : 3/8 ≤ y i-μ := by linarith only [hm,(mem_filter.mp hi).2]
    have hs := pow_le_pow_left₀ (by norm_num) hv 2
    linarith only [hs]
  change 9*(F.card:ℝ) ≤ _
  calc
    _ = ∑ _i ∈ F, (9:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ F, 64*(y i-μ)^2 := Finset.sum_le_sum h
    _ ≤ 64*energy (fun i => y i-μ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (subset_univ F) (fun _ _ _ => sq_nonneg _)) (by norm_num)
    _ ≤ _ := ht

def combine_defects_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (y : I → ℝ) (μ : ℝ)
    (B X : Finset I) (n s : ℕ),
    8*s ≤ n → μ ≤ 1/8 → 64 * energy (fun i => y i-μ) ≤ s →
    32*B.card ≤ n → X ⊆ (univ.filter fun i => 1/2 ≤ y i) ∪ B → 16*X.card ≤ n

theorem combine_defects : combine_defects_stmt := by
  intro I _ _ y μ B X n s hs hm he hb hx
  have h : 9*(univ.filter fun i => 1/2 ≤ y i).card ≤ s := by
    exact_mod_cast half_faults I y s μ hm he
  have hh := (card_le_card hx).trans (card_union_le _ _)
  omega

def convex_hit_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (w x : I → ℝ) (X : ℝ),
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, x i ≤ X) →
    ((∑ i, w i*x i) = X ↔ ∀ i, 0 < w i → x i = X)

theorem convex_hit : convex_hit_stmt := by
  intro I _ w x X hw hs hx
  constructor
  · intro he i hi
    by_contra hne
    have h := incomplete_loss I w x X (x i) (w i) i hw hs hx (hx i) le_rfl le_rfl
    have hp := mul_pos hi (sub_pos.mpr ((hx i).lt_of_ne hne))
    linarith only [h,he,hp]
  · intro hh
    calc
      _ = ∑ i, w i*X := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases (hw i).eq_or_lt with h|h
        · rw [← h,zero_mul,zero_mul]
        · rw [hh i h]
      _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

end Layers

end

end ProtectedPI

-- Public statement comparisons and dependency reports.
example : ProtectedPI.score_step_stmt := ProtectedPI.score_step
#print axioms ProtectedPI.score_step
example : ProtectedPI.base_large_stmt := ProtectedPI.base_large
#print axioms ProtectedPI.base_large
example : ProtectedPI.distinct_stmt := ProtectedPI.distinct
#print axioms ProtectedPI.distinct
example : ProtectedPI.single_peak_stmt := ProtectedPI.single_peak
#print axioms ProtectedPI.single_peak
example : ProtectedPI.peak_gap_stmt := ProtectedPI.peak_gap
#print axioms ProtectedPI.peak_gap
example : ProtectedPI.count_in_interval_stmt := ProtectedPI.count_in_interval
#print axioms ProtectedPI.count_in_interval
example : ProtectedPI.interval_order_stmt := ProtectedPI.interval_order
#print axioms ProtectedPI.interval_order
example : ProtectedPI.scores_shift_stmt := ProtectedPI.scores_shift
#print axioms ProtectedPI.scores_shift
example : ProtectedPI.monotone_peak_stmt := ProtectedPI.monotone_peak
#print axioms ProtectedPI.monotone_peak
example : ProtectedPI.ordered_switch_stmt := ProtectedPI.ordered_switch
#print axioms ProtectedPI.ordered_switch
example : ProtectedPI.right_test_stmt := ProtectedPI.right_test
#print axioms ProtectedPI.right_test
example : ProtectedPI.left_test_stmt := ProtectedPI.left_test
#print axioms ProtectedPI.left_test
example : ProtectedPI.resistant_right_stmt := ProtectedPI.resistant_right
#print axioms ProtectedPI.resistant_right
example : ProtectedPI.resistant_left_stmt := ProtectedPI.resistant_left
#print axioms ProtectedPI.resistant_left
example : ProtectedPI.damaged_segment_stmt := ProtectedPI.damaged_segment
#print axioms ProtectedPI.damaged_segment
example : ProtectedPI.typical_left_stmt := ProtectedPI.typical_left
#print axioms ProtectedPI.typical_left
example : ProtectedPI.chance_range_stmt := ProtectedPI.chance_range
#print axioms ProtectedPI.chance_range
example : ProtectedPI.weight_step_stmt := ProtectedPI.weight_step
#print axioms ProtectedPI.weight_step
example : ProtectedPI.jump_order_stmt := ProtectedPI.jump_order
#print axioms ProtectedPI.jump_order
example : ProtectedPI.mass_gap_stmt := ProtectedPI.mass_gap
#print axioms ProtectedPI.mass_gap
example : ProtectedPI.exceptional_mass_stmt := ProtectedPI.exceptional_mass
#print axioms ProtectedPI.exceptional_mass
example : ProtectedPI.representative_weight_stmt := ProtectedPI.representative_weight
#print axioms ProtectedPI.representative_weight
example : ProtectedPI.walk_delta_stmt := ProtectedPI.walk_delta
#print axioms ProtectedPI.walk_delta
example : ProtectedPI.walk_boundary_stmt := ProtectedPI.walk_boundary
#print axioms ProtectedPI.walk_boundary
example : ProtectedPI.row_iff_stmt := ProtectedPI.row_iff
#print axioms ProtectedPI.row_iff
example : ProtectedPI.solve_equations_stmt := ProtectedPI.solve_equations
#print axioms ProtectedPI.solve_equations
example : ProtectedPI.solve_differences_stmt := ProtectedPI.solve_differences
#print axioms ProtectedPI.solve_differences
example : ProtectedPI.solve_partial_stmt := ProtectedPI.solve_partial
#print axioms ProtectedPI.solve_partial
example : ProtectedPI.walk_unique_stmt := ProtectedPI.walk_unique
#print axioms ProtectedPI.walk_unique
example : ProtectedPI.successive_delta_stmt := ProtectedPI.successive_delta
#print axioms ProtectedPI.successive_delta
example : ProtectedPI.value_order_stmt := ProtectedPI.value_order
#print axioms ProtectedPI.value_order
example : ProtectedPI.aligned_actions_stmt := ProtectedPI.aligned_actions
#print axioms ProtectedPI.aligned_actions
example : ProtectedPI.aligned_decision_stmt := ProtectedPI.aligned_decision
#print axioms ProtectedPI.aligned_decision
example : ProtectedPI.discount_range_stmt := ProtectedPI.discount_range
#print axioms ProtectedPI.discount_range
example : ProtectedPI.row_mass_stmt := ProtectedPI.row_mass
#print axioms ProtectedPI.row_mass
example : ProtectedPI.stochastic_stmt := ProtectedPI.stochastic
#print axioms ProtectedPI.stochastic
example : ProtectedPI.scaled_row_stmt := ProtectedPI.scaled_row
#print axioms ProtectedPI.scaled_row
example : ProtectedPI.scaled_preference_stmt := ProtectedPI.scaled_preference
#print axioms ProtectedPI.scaled_preference
example : ProtectedPI.scaled_policy_stmt := ProtectedPI.scaled_policy
#print axioms ProtectedPI.scaled_policy
example : ProtectedPI.time_comparison_stmt := ProtectedPI.time_comparison
#print axioms ProtectedPI.time_comparison
example : ProtectedPI.policy_improvement_stmt := ProtectedPI.policy_improvement
#print axioms ProtectedPI.policy_improvement
example : ProtectedPI.strict_gain_stmt := ProtectedPI.strict_gain
#print axioms ProtectedPI.strict_gain
example : ProtectedPI.row_bound_stmt := ProtectedPI.row_bound
#print axioms ProtectedPI.row_bound
example : ProtectedPI.uniform_step_stmt := ProtectedPI.uniform_step
#print axioms ProtectedPI.uniform_step
example : ProtectedPI.value_bound_stmt := ProtectedPI.value_bound
#print axioms ProtectedPI.value_bound
example : ProtectedPI.row_distance_stmt := ProtectedPI.row_distance
#print axioms ProtectedPI.row_distance
example : ProtectedPI.residual_bound_stmt := ProtectedPI.residual_bound
#print axioms ProtectedPI.residual_bound
example : ProtectedPI.mixture_step_stmt := ProtectedPI.mixture_step
#print axioms ProtectedPI.mixture_step
example : ProtectedPI.mixture_error_stmt := ProtectedPI.mixture_error
#print axioms ProtectedPI.mixture_error
example : ProtectedPI.preserve_order_stmt := ProtectedPI.preserve_order
#print axioms ProtectedPI.preserve_order
example : ProtectedPI.falling_ratio_stmt := ProtectedPI.falling_ratio
#print axioms ProtectedPI.falling_ratio
example : ProtectedPI.inclusion_count_stmt := ProtectedPI.inclusion_count
#print axioms ProtectedPI.inclusion_count
example : ProtectedPI.without_replacement_stmt := ProtectedPI.without_replacement
#print axioms ProtectedPI.without_replacement
example : ProtectedPI.missed_without_replacement_stmt := ProtectedPI.missed_without_replacement
#print axioms ProtectedPI.missed_without_replacement
example : ProtectedPI.expansion_stmt := ProtectedPI.expansion
#print axioms ProtectedPI.expansion
example : ProtectedPI.mark_moment_stmt := ProtectedPI.mark_moment
#print axioms ProtectedPI.mark_moment
example : ProtectedPI.generating_bounds_stmt := ProtectedPI.generating_bounds
#print axioms ProtectedPI.generating_bounds
example : ProtectedPI.exp_gen_stmt := ProtectedPI.exp_gen
#print axioms ProtectedPI.exp_gen
example : ProtectedPI.integral_order_stmt := ProtectedPI.integral_order
#print axioms ProtectedPI.integral_order
example : ProtectedPI.integral_scale_stmt := ProtectedPI.integral_scale
#print axioms ProtectedPI.integral_scale
example : ProtectedPI.total_mass_stmt := ProtectedPI.total_mass
#print axioms ProtectedPI.total_mass
example : ProtectedPI.branch_moment_stmt := ProtectedPI.branch_moment
#print axioms ProtectedPI.branch_moment
example : ProtectedPI.stopped_bounds_stmt := ProtectedPI.stopped_bounds
#print axioms ProtectedPI.stopped_bounds
example : ProtectedPI.slow_tail_stmt := ProtectedPI.slow_tail
#print axioms ProtectedPI.slow_tail
example : ProtectedPI.fast_tail_stmt := ProtectedPI.fast_tail
#print axioms ProtectedPI.fast_tail
example : ProtectedPI.fixed_size_trial_stmt := ProtectedPI.fixed_size_trial
#print axioms ProtectedPI.fixed_size_trial
example : ProtectedPI.avoidance_stmt := ProtectedPI.avoidance
#print axioms ProtectedPI.avoidance
example : ProtectedPI.biased_trial_stmt := ProtectedPI.biased_trial
#print axioms ProtectedPI.biased_trial
example : ProtectedPI.slow_cost_stmt := ProtectedPI.slow_cost
#print axioms ProtectedPI.slow_cost
example : ProtectedPI.fast_cost_stmt := ProtectedPI.fast_cost
#print axioms ProtectedPI.fast_cost
example : ProtectedPI.duration_cost_stmt := ProtectedPI.duration_cost
#print axioms ProtectedPI.duration_cost
example : ProtectedPI.fast_subsequences_stmt := ProtectedPI.fast_subsequences
#print axioms ProtectedPI.fast_subsequences
example : ProtectedPI.tests_union_stmt := ProtectedPI.tests_union
#print axioms ProtectedPI.tests_union
example : ProtectedPI.incidence_identity_stmt := ProtectedPI.incidence_identity
#print axioms ProtectedPI.incidence_identity
example : ProtectedPI.total_checks_stmt := ProtectedPI.total_checks
#print axioms ProtectedPI.total_checks
example : ProtectedPI.collision_cost_stmt := ProtectedPI.collision_cost
#print axioms ProtectedPI.collision_cost
example : ProtectedPI.risk_incidence_stmt := ProtectedPI.risk_incidence
#print axioms ProtectedPI.risk_incidence
example : ProtectedPI.inside_repairs_stmt := ProtectedPI.inside_repairs
#print axioms ProtectedPI.inside_repairs
example : ProtectedPI.union_budget_stmt := ProtectedPI.union_budget
#print axioms ProtectedPI.union_budget
example : ProtectedPI.outside_repairs_stmt := ProtectedPI.outside_repairs
#print axioms ProtectedPI.outside_repairs
example : ProtectedPI.corrupt_sums_stmt := ProtectedPI.corrupt_sums
#print axioms ProtectedPI.corrupt_sums
example : ProtectedPI.repair_pass_stmt := ProtectedPI.repair_pass
#print axioms ProtectedPI.repair_pass
example : ProtectedPI.repair_charges_stmt := ProtectedPI.repair_charges
#print axioms ProtectedPI.repair_charges
example : ProtectedPI.repeated_repair_stmt := ProtectedPI.repeated_repair
#print axioms ProtectedPI.repeated_repair
example : ProtectedPI.residual_decay_stmt := ProtectedPI.residual_decay
#print axioms ProtectedPI.residual_decay
example : ProtectedPI.availability_stmt := ProtectedPI.availability
#print axioms ProtectedPI.availability
example : ProtectedPI.error_elimination_stmt := ProtectedPI.error_elimination
#print axioms ProtectedPI.error_elimination
example : ProtectedPI.replicated_cost_stmt := ProtectedPI.replicated_cost
#print axioms ProtectedPI.replicated_cost
example : ProtectedPI.half_decomposition_stmt := ProtectedPI.half_decomposition
#print axioms ProtectedPI.half_decomposition
example : ProtectedPI.energy_partition_stmt := ProtectedPI.energy_partition
#print axioms ProtectedPI.energy_partition
example : ProtectedPI.block_energy_stmt := ProtectedPI.block_energy
#print axioms ProtectedPI.block_energy
example : ProtectedPI.block_split_stmt := ProtectedPI.block_split
#print axioms ProtectedPI.block_split
example : ProtectedPI.local_split_stmt := ProtectedPI.local_split
#print axioms ProtectedPI.local_split
example : ProtectedPI.split_cost_stmt := ProtectedPI.split_cost
#print axioms ProtectedPI.split_cost
example : ProtectedPI.maximal_prefix_stmt := ProtectedPI.maximal_prefix
#print axioms ProtectedPI.maximal_prefix
example : ProtectedPI.exceptional_rows_stmt := ProtectedPI.exceptional_rows
#print axioms ProtectedPI.exceptional_rows
example : ProtectedPI.composition_stmt := ProtectedPI.composition
#print axioms ProtectedPI.composition
example : ProtectedPI.column_identity_stmt := ProtectedPI.column_identity
#print axioms ProtectedPI.column_identity
example : ProtectedPI.lookup_identity_stmt := ProtectedPI.lookup_identity
#print axioms ProtectedPI.lookup_identity
example : ProtectedPI.parseval_stmt := ProtectedPI.parseval
#print axioms ProtectedPI.parseval
example : ProtectedPI.decoded_norm_stmt := ProtectedPI.decoded_norm
#print axioms ProtectedPI.decoded_norm
example : ProtectedPI.decoded_signal_stmt := ProtectedPI.decoded_signal
#print axioms ProtectedPI.decoded_signal
example : ProtectedPI.lookup_path_stmt := ProtectedPI.lookup_path
#print axioms ProtectedPI.lookup_path
example : ProtectedPI.path_sum_stmt := ProtectedPI.path_sum
#print axioms ProtectedPI.path_sum
example : ProtectedPI.motion_bound_stmt := ProtectedPI.motion_bound
#print axioms ProtectedPI.motion_bound
example : ProtectedPI.sparse_variation_stmt := ProtectedPI.sparse_variation
#print axioms ProtectedPI.sparse_variation
example : ProtectedPI.motion_lookup_stmt := ProtectedPI.motion_lookup
#print axioms ProtectedPI.motion_lookup
example : ProtectedPI.digitize_stmt := ProtectedPI.digitize
#print axioms ProtectedPI.digitize
example : ProtectedPI.digital_and_stmt := ProtectedPI.digital_and
#print axioms ProtectedPI.digital_and
example : ProtectedPI.changed_digit_stmt := ProtectedPI.changed_digit
#print axioms ProtectedPI.changed_digit
example : ProtectedPI.exact_increment_stmt := ProtectedPI.exact_increment
#print axioms ProtectedPI.exact_increment
example : ProtectedPI.before_overflow_stmt := ProtectedPI.before_overflow
#print axioms ProtectedPI.before_overflow
example : ProtectedPI.counter_length_stmt := ProtectedPI.counter_length
#print axioms ProtectedPI.counter_length
example : ProtectedPI.distinct_displays_stmt := ProtectedPI.distinct_displays
#print axioms ProtectedPI.distinct_displays
example : ProtectedPI.potential_identity_stmt := ProtectedPI.potential_identity
#print axioms ProtectedPI.potential_identity
example : ProtectedPI.recovered_read_stmt := ProtectedPI.recovered_read
#print axioms ProtectedPI.recovered_read
example : ProtectedPI.raised_signal_stmt := ProtectedPI.raised_signal
#print axioms ProtectedPI.raised_signal
example : ProtectedPI.interrupted_stmt := ProtectedPI.interrupted
#print axioms ProtectedPI.interrupted
example : ProtectedPI.earlier_first_stmt := ProtectedPI.earlier_first
#print axioms ProtectedPI.earlier_first
example : ProtectedPI.passage_order_stmt := ProtectedPI.passage_order
#print axioms ProtectedPI.passage_order
example : ProtectedPI.dominant_holds_stmt := ProtectedPI.dominant_holds
#print axioms ProtectedPI.dominant_holds
example : ProtectedPI.clamp_stmt := ProtectedPI.clamp
#print axioms ProtectedPI.clamp
example : ProtectedPI.evaluation_unique_stmt := ProtectedPI.evaluation_unique
#print axioms ProtectedPI.evaluation_unique
example : ProtectedPI.read_amplitude_stmt := ProtectedPI.read_amplitude
#print axioms ProtectedPI.read_amplitude
example : ProtectedPI.loop_identity_stmt := ProtectedPI.loop_identity
#print axioms ProtectedPI.loop_identity
example : ProtectedPI.display_substitution_stmt := ProtectedPI.display_substitution
#print axioms ProtectedPI.display_substitution
example : ProtectedPI.reset_gap_stmt := ProtectedPI.reset_gap
#print axioms ProtectedPI.reset_gap
example : ProtectedPI.close_gap_stmt := ProtectedPI.close_gap
#print axioms ProtectedPI.close_gap
example : ProtectedPI.incomplete_loss_stmt := ProtectedPI.incomplete_loss
#print axioms ProtectedPI.incomplete_loss
example : ProtectedPI.exact_closure_stmt := ProtectedPI.exact_closure
#print axioms ProtectedPI.exact_closure
example : ProtectedPI.flow_positive_stmt := ProtectedPI.flow_positive
#print axioms ProtectedPI.flow_positive
example : ProtectedPI.mass_identity_stmt := ProtectedPI.mass_identity
#print axioms ProtectedPI.mass_identity
example : ProtectedPI.price_transport_stmt := ProtectedPI.price_transport
#print axioms ProtectedPI.price_transport
example : ProtectedPI.price_identity_stmt := ProtectedPI.price_identity
#print axioms ProtectedPI.price_identity
example : ProtectedPI.supported_profit_stmt := ProtectedPI.supported_profit
#print axioms ProtectedPI.supported_profit
example : ProtectedPI.pivot_difference_stmt := ProtectedPI.pivot_difference
#print axioms ProtectedPI.pivot_difference
example : ProtectedPI.pivot_orientation_stmt := ProtectedPI.pivot_orientation
#print axioms ProtectedPI.pivot_orientation
example : ProtectedPI.improving_edges_stmt := ProtectedPI.improving_edges
#print axioms ProtectedPI.improving_edges
example : ProtectedPI.walk_mixture_stmt := ProtectedPI.walk_mixture
#print axioms ProtectedPI.walk_mixture
example : ProtectedPI.lifted_mixture_stmt := ProtectedPI.lifted_mixture
#print axioms ProtectedPI.lifted_mixture
example : ProtectedPI.projected_preference_stmt := ProtectedPI.projected_preference
#print axioms ProtectedPI.projected_preference
example : ProtectedPI.projected_step_stmt := ProtectedPI.projected_step
#print axioms ProtectedPI.projected_step
example : ProtectedPI.fair_subset_stmt := ProtectedPI.fair_subset
#print axioms ProtectedPI.fair_subset
example : ProtectedPI.eighth_decay_stmt := ProtectedPI.eighth_decay
#print axioms ProtectedPI.eighth_decay
example : ProtectedPI.crowding_stmt := ProtectedPI.crowding
#print axioms ProtectedPI.crowding
example : ProtectedPI.right_accounting_stmt := ProtectedPI.right_accounting
#print axioms ProtectedPI.right_accounting
example : ProtectedPI.suffix_accounting_stmt := ProtectedPI.suffix_accounting
#print axioms ProtectedPI.suffix_accounting
example : ProtectedPI.robust_centers_stmt := ProtectedPI.robust_centers
#print axioms ProtectedPI.robust_centers
example : ProtectedPI.center_count_stmt := ProtectedPI.center_count
#print axioms ProtectedPI.center_count
example : ProtectedPI.whole_walk_stmt := ProtectedPI.whole_walk
#print axioms ProtectedPI.whole_walk
example : ProtectedPI.example_dynamics_stmt := ProtectedPI.example_dynamics
#print axioms ProtectedPI.example_dynamics
example : ProtectedPI.feedback_certificate_stmt := ProtectedPI.feedback_certificate
#print axioms ProtectedPI.feedback_certificate
example : ProtectedPI.size_to_log_stmt := ProtectedPI.size_to_log
#print axioms ProtectedPI.size_to_log
example : ProtectedPI.exponent_control_stmt := ProtectedPI.exponent_control
#print axioms ProtectedPI.exponent_control
example : ProtectedPI.count_budget_stmt := ProtectedPI.count_budget
#print axioms ProtectedPI.count_budget
example : ProtectedPI.near_exponential_stmt := ProtectedPI.near_exponential
#print axioms ProtectedPI.near_exponential
example : ProtectedPI.transported_mass_stmt := ProtectedPI.transported_mass
#print axioms ProtectedPI.transported_mass
example : ProtectedPI.short_mass_stmt := ProtectedPI.short_mass
#print axioms ProtectedPI.short_mass
example : ProtectedPI.half_faults_stmt := ProtectedPI.half_faults
#print axioms ProtectedPI.half_faults
example : ProtectedPI.combine_defects_stmt := ProtectedPI.combine_defects
#print axioms ProtectedPI.combine_defects
example : ProtectedPI.convex_hit_stmt := ProtectedPI.convex_hit
#print axioms ProtectedPI.convex_hit

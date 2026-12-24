import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

open scoped BigOperators

namespace FrontierRL
namespace LowSwitch574

-- ############################################################################
-- Module: S01_Schedule
-- ############################################################################

-- ============================================================================
-- Section 1: Elementary Numerical Constants and Exponential/Log Inequalities
-- ============================================================================

lemma exp_one_gt_2718 : (2718 : ℝ) / 1000 < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma exp_one_lt_2719 : Real.exp 1 < (2719 : ℝ) / 1000 := by
  have h := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) (n := 7) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma log_two_gt_0693 : (693 : ℝ) / 1000 < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_bound' (x := (693 : ℝ) / 1000) (by norm_num) (by norm_num) (n := 6) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma log_two_lt_0694 : Real.log 2 < (694 : ℝ) / 1000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (694 : ℝ) / 1000) (by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma rpow_half_eq_sqrt (x : ℝ) : x ^ ((1 : ℝ) / 2) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]

lemma rpow_quarter_eq_sqrt_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt x) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

lemma rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
  rw [rpow_quarter_eq_sqrt_sqrt hx]
  have h1 : (Real.sqrt (Real.sqrt x)) ^ 4 = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
  rw [h1, Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx]

lemma one_add_div_pow_le_exp {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    (1 + c / (n : ℝ)) ^ n ≤ Real.exp c := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : 1 + c / (n : ℝ) ≤ Real.exp (c / (n : ℝ)) := by
    have := Real.add_one_le_exp (c / (n : ℝ))
    linarith
  have h0 : 0 ≤ 1 + c / (n : ℝ) := by positivity
  calc (1 + c / (n : ℝ)) ^ n
      ≤ (Real.exp (c / (n : ℝ))) ^ n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp ((n : ℝ) * (c / (n : ℝ))) := (Real.exp_nat_mul (c / (n : ℝ)) n).symm
    _ = Real.exp c := by field_simp

-- ============================================================================
-- Section 2: Unit-Cost Elementary Integer-Root, Division, and Log Primitives
-- ============================================================================

def expSearchBitsAux (pred : ℕ → Bool) (fuel : ℕ) (p : ℕ) (acc : List ℕ) (ops : ℕ) :
    List ℕ × ℕ :=
  match fuel with
  | 0 => (acc, ops)
  | fuel' + 1 =>
    if pred p then
      expSearchBitsAux pred fuel' (p + p) (p :: acc) (ops + 3)
    else
      (acc, ops + 2)

lemma expSearchBitsAux_sound (pred : ℕ → Bool) (fuel p : ℕ) (acc : List ℕ) (ops : ℕ)
    (hacc : ∀ q ∈ acc, pred q = true)
    (hfuel : pred (p * 2 ^ fuel) = false) :
    let res := expSearchBitsAux pred fuel p acc ops
    (∀ q ∈ res.1, pred q = true) ∧
    (∃ k ≤ fuel, res.1.length = acc.length + k ∧
      res.2 ≤ ops + 3 * k + 2 ∧
      pred (p * 2 ^ k) = false ∧
      (∀ i < k, res.1.getD i 0 = p * 2 ^ (k - 1 - i)) ∧
      (∀ i, res.1.getD (k + i) 0 = acc.getD i 0)) := by
  induction fuel generalizing p acc ops with
  | zero =>
    simp only [pow_zero, mul_one] at hfuel
    simp only [expSearchBitsAux]
    refine ⟨hacc, 0, le_refl 0, by simp, by omega, by simpa, by intro i hi; omega, by simp⟩
  | succ fuel' ih =>
    simp only [expSearchBitsAux]
    cases hp : pred p with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hacc, 0, Nat.zero_le _, by simp, by omega, by simpa, by intro i hi; omega, by simp⟩
    | true =>
      simp only [↓reduceIte]
      have hfuel' : pred ((p + p) * 2 ^ fuel') = false := by
        have heq : (p + p) * 2 ^ fuel' = p * 2 ^ (fuel' + 1) := by ring
        rw [heq]; exact hfuel
      have hacc' : ∀ q ∈ p :: acc, pred q = true := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp
        · exact hacc q hq
      obtain ⟨hall, k, hk, hlen, hops, hfalse, hget1, hget2⟩ :=
        ih (p + p) (p :: acc) (ops + 3) hacc' hfuel'
      refine ⟨hall, k + 1, by omega, ?_, by omega, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hlen; omega
      · have heq : p * 2 ^ (k + 1) = (p + p) * 2 ^ k := by ring
        rw [heq]; exact hfalse
      · intro i hi
        by_cases hik : i < k
        · rw [hget1 i hik]
          have hsub : k - 1 - i + 1 = k + 1 - 1 - i := by omega
          calc (p + p) * 2 ^ (k - 1 - i) = p * 2 ^ (k - 1 - i + 1) := by ring
            _ = p * 2 ^ (k + 1 - 1 - i) := by rw [hsub]
        · have hik' : i = k := by omega
          subst hik'
          have := hget2 0
          simp only [add_zero, List.getD_cons_zero] at this
          rw [this]
          simp
      · intro i
        have h1 : k + 1 + i = k + (i + 1) := by omega
        rw [h1, hget2 (i + 1)]
        simp

def bitRefine (pred : ℕ → Bool) (bits : List ℕ) (ans : ℕ) (ops : ℕ) : ℕ × ℕ :=
  match bits with
  | [] => (ans, ops)
  | b :: rest =>
    let cand := ans + b
    if pred cand then
      bitRefine pred rest cand (ops + 3)
    else
      bitRefine pred rest ans (ops + 3)

lemma bitRefine_ops (pred : ℕ → Bool) (bits : List ℕ) (ans ops : ℕ) :
    (bitRefine pred bits ans ops).2 = ops + 3 * bits.length := by
  induction bits generalizing ans ops with
  | nil => simp [bitRefine]
  | cons b rest ih =>
    simp only [bitRefine, List.length_cons]
    split_ifs <;> rw [ih] <;> omega

lemma bitRefine_pow2_invariant (pred : ℕ → Bool) (k : ℕ) (bits : List ℕ) (ans ops : ℕ)
    (hlen : bits.length = k)
    (hbits : ∀ i < k, bits.getD i 0 = 2 ^ (k - 1 - i))
    (hlo : pred ans = true)
    (hhi : pred (ans + 2 ^ k) = false) :
    let res := bitRefine pred bits ans ops
    pred res.1 = true ∧ pred (res.1 + 1) = false := by
  induction k generalizing bits ans ops with
  | zero =>
    cases bits with
    | nil =>
      simp only [pow_zero] at hhi
      exact ⟨hlo, hhi⟩
    | cons _ _ => simp at hlen
  | succ k' ih =>
    cases bits with
    | nil => simp at hlen
    | cons b rest =>
      have hb : b = 2 ^ k' := by
        have := hbits 0 (by omega)
        simp only [List.getD_cons_zero] at this
        simpa using this
      have hrest_len : rest.length = k' := by simp at hlen; exact hlen
      have hrest_bits : ∀ i < k', rest.getD i 0 = 2 ^ (k' - 1 - i) := by
        intro i hi
        have := hbits (i + 1) (by omega)
        simp only [List.getD_cons_succ] at this
        have hsub : k' + 1 - 1 - (i + 1) = k' - 1 - i := by omega
        rw [hsub] at this
        exact this
      simp only [bitRefine, hb]
      cases hc : pred (ans + 2 ^ k') with
      | true =>
        apply ih rest (ans + 2 ^ k') (ops + 3) hrest_len hrest_bits hc
        have heq : ans + 2 ^ k' + 2 ^ k' = ans + 2 ^ (k' + 1) := by ring
        rw [heq]; exact hhi
      | false =>
        exact ih rest ans (ops + 3) hrest_len hrest_bits hlo hc

def isqrtWork (n : ℕ) : ℕ × ℕ :=
  let pred : ℕ → Bool := fun x => decide (x * x ≤ n)
  let (bits, ops1) := expSearchBitsAux pred (n + 1) 1 [] 0
  bitRefine pred bits 0 ops1

lemma isqrtWork_spec (n : ℕ) :
    (isqrtWork n).1 = Nat.sqrt n ∧
    (isqrtWork n).2 ≤ 6 * (Nat.log 2 (n + 2) + 2) + 2 := by
  unfold isqrtWork
  let pred : ℕ → Bool := fun x => decide (x * x ≤ n)
  have hfuel : pred (1 * 2 ^ (n + 1)) = false := by
    simp only [pred, one_mul, decide_eq_false_iff_not, not_le]
    have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (n + 1) ≤ 2 ^ (n + 1) * 2 ^ (n + 1) := Nat.le_mul_self _
    omega
  obtain ⟨hall, k, _, hlen, hops1, hfalse, hget1, _⟩ :=
    expSearchBitsAux_sound pred (n + 1) 1 [] 0 (by simp) hfuel
  set res1 := expSearchBitsAux pred (n + 1) 1 [] 0
  have hlo : pred 0 = true := by simp [pred]
  have hhi : pred (0 + 2 ^ k) = false := by simpa using hfalse
  have hbits : ∀ i < k, res1.1.getD i 0 = 2 ^ (k - 1 - i) := by
    intro i hi; simpa using hget1 i hi
  have hlen' : res1.1.length = k := by simpa using hlen
  obtain ⟨h1, h2⟩ := bitRefine_pow2_invariant pred k res1.1 0 res1.2 hlen' hbits hlo hhi
  have hsq1 : (bitRefine pred res1.1 0 res1.2).1 * (bitRefine pred res1.1 0 res1.2).1 ≤ n := by
    simpa [pred] using h1
  have hsq2 : n < ((bitRefine pred res1.1 0 res1.2).1 + 1) *
      ((bitRefine pred res1.1 0 res1.2).1 + 1) := by
    simpa [pred] using h2
  have heq_sqrt : (bitRefine pred res1.1 0 res1.2).1 = Nat.sqrt n := by
    apply le_antisymm
    · exact Nat.le_sqrt.mpr hsq1
    · by_contra hlt
      push_neg at hlt
      have hge : (bitRefine pred res1.1 0 res1.2).1 + 1 ≤ Nat.sqrt n := hlt
      have := Nat.mul_le_mul hge hge
      have := Nat.sqrt_le n
      omega
  have hk_bound : k ≤ Nat.log 2 (n + 2) + 2 := by
    by_cases hk0 : k = 0
    · omega
    · have hprev_mem : res1.1.getD 0 0 ∈ res1.1 := by
        cases hl : res1.1 with
        | nil => simp [hl] at hlen'; omega
        | cons x xs => simp
      have hprev_val : res1.1.getD 0 0 = 2 ^ (k - 1) := by
        simpa using hbits 0 (by omega)
      have hprev_true : pred (2 ^ (k - 1)) = true := by
        rw [← hprev_val]; exact hall _ hprev_mem
      have hle_n : 2 ^ (k - 1) ≤ n := by
        simp only [pred, decide_eq_true_eq] at hprev_true
        have hmul : 2 ^ (k - 1) ≤ 2 ^ (k - 1) * 2 ^ (k - 1) := Nat.le_mul_self _
        omega
      have hlt_log : k - 1 ≤ Nat.log 2 (n + 2) := by
        apply Nat.le_log_of_pow_le (by omega)
        omega
      omega
  have hops_tot : (bitRefine pred res1.1 0 res1.2).2 ≤ 6 * (Nat.log 2 (n + 2) + 2) + 2 := by
    rw [bitRefine_ops, hlen']
    omega
  exact ⟨heq_sqrt, hops_tot⟩

def i4rt (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt n)

def i4rtWork (n : ℕ) : ℕ × ℕ :=
  let (s1, ops1) := isqrtWork n
  let (s2, ops2) := isqrtWork s1
  (s2, ops1 + ops2)

lemma i4rt_pow_le (n : ℕ) : (i4rt n) ^ 4 ≤ n := by
  unfold i4rt
  have h1 : Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) ≤ Nat.sqrt n := Nat.sqrt_le _
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  calc (Nat.sqrt (Nat.sqrt n)) ^ 4
      = (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) *
        (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) := by ring
    _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h1 h1
    _ ≤ n := h2

lemma lt_i4rt_succ_pow (n : ℕ) : n < (i4rt n + 1) ^ 4 := by
  unfold i4rt
  have h1 : Nat.sqrt n < (Nat.sqrt (Nat.sqrt n) + 1) * (Nat.sqrt (Nat.sqrt n) + 1) := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (Nat.sqrt n)
  have h1' : Nat.sqrt n + 1 ≤ (Nat.sqrt (Nat.sqrt n) + 1) * (Nat.sqrt (Nat.sqrt n) + 1) := h1
  have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n
  calc n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := h2
    _ ≤ ((Nat.sqrt (Nat.sqrt n) + 1) * (Nat.sqrt (Nat.sqrt n) + 1)) *
        ((Nat.sqrt (Nat.sqrt n) + 1) * (Nat.sqrt (Nat.sqrt n) + 1)) :=
      Nat.mul_le_mul h1' h1'
    _ = (Nat.sqrt (Nat.sqrt n) + 1) ^ 4 := by ring

lemma nat_sqrt_cast_bounds (n : ℕ) :
    ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧
    Real.sqrt (n : ℝ) < ((Nat.sqrt n : ℕ) : ℝ) + 1 := by
  constructor
  · rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have h : (Nat.sqrt n) * (Nat.sqrt n) ≤ n := Nat.sqrt_le n
    have h' : ((Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ)) ≤ (n : ℝ) := by exact_mod_cast h
    nlinarith
  · rw [Real.sqrt_lt' (by positivity)]
    have h : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
      simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n
    have h' : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) * ((Nat.sqrt n : ℝ) + 1) := by exact_mod_cast h
    nlinarith

lemma i4rt_cast_bounds (n : ℕ) :
    ((i4rt n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) ∧
    (n : ℝ) ^ ((1 : ℝ) / 4) < ((i4rt n : ℕ) : ℝ) + 1 := by
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (n : ℝ) := rpow_quarter_pow_four hnn
  have hrnn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hnn _
  constructor
  · by_contra hlt
    push_neg at hlt
    have hpow : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 < ((i4rt n : ℝ)) ^ 4 :=
      pow_lt_pow_left₀ hlt hrnn (by omega)
    rw [h4] at hpow
    have hle : ((i4rt n : ℝ)) ^ 4 ≤ (n : ℝ) := by exact_mod_cast i4rt_pow_le n
    linarith
  · by_contra hge
    push_neg at hge
    have hpow : (((i4rt n : ℝ) + 1)) ^ 4 ≤ ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hge 4
    rw [h4] at hpow
    have hlt : (n : ℝ) < (((i4rt n : ℝ) + 1)) ^ 4 := by exact_mod_cast lt_i4rt_succ_pow n
    linarith

lemma i4rtWork_spec (n : ℕ) :
    (i4rtWork n).1 = i4rt n ∧
    (i4rtWork n).2 ≤ 12 * (Nat.log 2 (n + 2) + 2) + 4 := by
  unfold i4rtWork
  dsimp only
  obtain ⟨hs1, ho1⟩ := isqrtWork_spec n
  obtain ⟨hs2, ho2⟩ := isqrtWork_spec (isqrtWork n).1
  rw [hs1] at hs2 ho2 ⊢
  have hle : Nat.sqrt n + 2 ≤ n + 2 := by
    have := Nat.sqrt_le_self n
    omega
  have hlog : Nat.log 2 (Nat.sqrt n + 2) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right hle
  refine ⟨hs2, by omega⟩

def divWork (a b : ℕ) : ℕ × ℕ :=
  if b = 0 then (0, 1)
  else
    let pred : ℕ → Bool := fun q => decide (b * q ≤ a)
    let (bits, ops1) := expSearchBitsAux pred (a + 1) 1 [] 0
    bitRefine pred bits 0 ops1

lemma divWork_spec (a b : ℕ) (hb : 0 < b) :
    (divWork a b).1 = a / b ∧
    (divWork a b).2 ≤ 6 * (Nat.log 2 (a / b + 2) + 2) + 2 := by
  unfold divWork
  rw [if_neg (by omega : b ≠ 0)]
  let pred : ℕ → Bool := fun q => decide (b * q ≤ a)
  have hfuel : pred (1 * 2 ^ (a + 1)) = false := by
    simp only [pred, one_mul, decide_eq_false_iff_not, not_le]
    have h1 : a + 1 < 2 ^ (a + 1) := Nat.lt_two_pow_self
    have h2 : 1 * 2 ^ (a + 1) ≤ b * 2 ^ (a + 1) := Nat.mul_le_mul_right _ hb
    omega
  obtain ⟨hall, k, _, hlen, hops1, hfalse, hget1, _⟩ :=
    expSearchBitsAux_sound pred (a + 1) 1 [] 0 (by simp) hfuel
  set res1 := expSearchBitsAux pred (a + 1) 1 [] 0
  have hlo : pred 0 = true := by simp [pred]
  have hhi : pred (0 + 2 ^ k) = false := by simpa using hfalse
  have hbits : ∀ i < k, res1.1.getD i 0 = 2 ^ (k - 1 - i) := by
    intro i hi; simpa using hget1 i hi
  have hlen' : res1.1.length = k := by simpa using hlen
  obtain ⟨h1, h2⟩ := bitRefine_pow2_invariant pred k res1.1 0 res1.2 hlen' hbits hlo hhi
  have hd1 : b * (bitRefine pred res1.1 0 res1.2).1 ≤ a := by simpa [pred] using h1
  have hd2 : a < b * ((bitRefine pred res1.1 0 res1.2).1 + 1) := by simpa [pred] using h2
  have heq_div : (bitRefine pred res1.1 0 res1.2).1 = a / b := by
    apply le_antisymm
    · exact (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm]; exact hd1)
    · by_contra hlt
      push_neg at hlt
      have hge : (bitRefine pred res1.1 0 res1.2).1 + 1 ≤ a / b := hlt
      have hmul := Nat.mul_le_mul_left b hge
      have hle := Nat.mul_div_le a b
      omega
  have hk_bound : k ≤ Nat.log 2 (a / b + 2) + 2 := by
    by_cases hk0 : k = 0
    · omega
    · have hprev_mem : res1.1.getD 0 0 ∈ res1.1 := by
        cases hl : res1.1 with
        | nil => simp [hl] at hlen'; omega
        | cons x xs => simp
      have hprev_val : res1.1.getD 0 0 = 2 ^ (k - 1) := by
        simpa using hbits 0 (by omega)
      have hprev_true : pred (2 ^ (k - 1)) = true := by
        rw [← hprev_val]; exact hall _ hprev_mem
      have hle_q : 2 ^ (k - 1) ≤ a / b := by
        simp only [pred, decide_eq_true_eq] at hprev_true
        exact (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm]; exact hprev_true)
      have hlt_log : k - 1 ≤ Nat.log 2 (a / b + 2) := by
        apply Nat.le_log_of_pow_le (by omega)
        omega
      omega
  have hops_tot : (bitRefine pred res1.1 0 res1.2).2 ≤ 6 * (Nat.log 2 (a / b + 2) + 2) + 2 := by
    rw [bitRefine_ops, hlen']
    omega
  exact ⟨heq_div, hops_tot⟩

-- Repeated doubling to compute ceil(log2(x)) for x > 1 using only +, <=.
noncomputable def ceilLog2Loop (x : ℝ) : ℕ → ℕ → ℝ → ℕ → ℕ × ℕ
  | 0, k, _, ops => (k, ops)
  | fuel + 1, k, p, ops =>
    if x ≤ p then (k, ops + 1)
    else ceilLog2Loop x fuel (k + 1) (p + p) (ops + 3)

noncomputable def ceilLog2Work (x : ℝ) : ℕ × ℕ :=
  ceilLog2Loop x (Nat.ceil (max x 1) + 1) 1 2 0

lemma ceilLog2Loop_spec (x : ℝ) (fuel k : ℕ) (ops : ℕ)
    (hprev : ∀ j, 1 ≤ j → j < k → (2 : ℝ) ^ j < x)
    (hreach : x ≤ (2 : ℝ) ^ (k + fuel)) :
    let res := ceilLog2Loop x fuel k ((2 : ℝ) ^ k) ops
    k ≤ res.1 ∧ x ≤ (2 : ℝ) ^ res.1 ∧
    (∀ j, 1 ≤ j → j < res.1 → (2 : ℝ) ^ j < x) ∧
    res.2 ≤ ops + 3 * (res.1 - k) + 1 := by
  induction fuel generalizing k ops with
  | zero =>
    simp only [add_zero] at hreach
    simp only [ceilLog2Loop]
    exact ⟨le_refl k, hreach, hprev, by omega⟩
  | succ fuel' ih =>
    simp only [ceilLog2Loop]
    split_ifs with hle
    · exact ⟨le_refl k, hle, hprev, by omega⟩
    · push_neg at hle
      have h2 : (2 : ℝ) ^ k + (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) := by ring
      rw [h2]
      have hprev' : ∀ j, 1 ≤ j → j < k + 1 → (2 : ℝ) ^ j < x := by
        intro j hj1 hjk
        by_cases hjeq : j = k
        · subst hjeq; exact hle
        · exact hprev j hj1 (by omega)
      have hreach' : x ≤ (2 : ℝ) ^ (k + 1 + fuel') := by
        have : k + 1 + fuel' = k + (fuel' + 1) := by omega
        rw [this]; exact hreach
      obtain ⟨hk1, hxr, hpr, hop⟩ := ih (k + 1) (ops + 3) hprev' hreach'
      exact ⟨by omega, hxr, hpr, by omega⟩

noncomputable def ceilLog2Real (x : ℝ) : ℕ := Nat.ceil (Real.log x / Real.log 2)

lemma ceilLog2Work_spec {x : ℝ} (hx : 2 < x) :
    (ceilLog2Work x).1 = ceilLog2Real x ∧
    (ceilLog2Work x).2 ≤ 3 * ceilLog2Real x + 1 := by
  unfold ceilLog2Work ceilLog2Real
  have hreach : x ≤ (2 : ℝ) ^ (1 + (Nat.ceil (max x 1) + 1)) := by
    have h1 : x ≤ (Nat.ceil (max x 1) : ℝ) :=
      le_trans (le_max_left x 1) (Nat.le_ceil _)
    have h2 : Nat.ceil (max x 1) < 2 ^ (1 + (Nat.ceil (max x 1) + 1)) := by
      have := Nat.lt_two_pow_self (n := 1 + (Nat.ceil (max x 1) + 1))
      omega
    have h2' : (Nat.ceil (max x 1) : ℝ) < (2 : ℝ) ^ (1 + (Nat.ceil (max x 1) + 1)) := by
      exact_mod_cast h2
    linarith
  have hpow1 : (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
  have hres := ceilLog2Loop_spec x (Nat.ceil (max x 1) + 1) 1 0 (by intro j hj1 hjk; omega) hreach
  rw [← hpow1] at hres
  obtain ⟨hk1, hle, hprev, hops⟩ := hres
  set k := (ceilLog2Loop x (Nat.ceil (max x 1) + 1) 1 2 0).1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkeq : k = Nat.ceil (Real.log x / Real.log 2) := by
    apply le_antisymm
    · by_contra hgt
      push_neg at hgt
      have hge1 : 1 ≤ Nat.ceil (Real.log x / Real.log 2) := by
        have h1 : 1 < Real.log x / Real.log 2 := by
          rw [one_lt_div hlog2_pos]
          exact Real.log_lt_log (by norm_num) hx
        exact Nat.one_le_iff_ne_zero.mpr (by
          intro hz
          have := Nat.le_ceil (Real.log x / Real.log 2)
          rw [hz] at this; norm_num at this; linarith)
      have hlt_x := hprev (Nat.ceil (Real.log x / Real.log 2)) hge1 hgt
      have hlog_le : Real.log x ≤ (Nat.ceil (Real.log x / Real.log 2) : ℝ) * Real.log 2 := by
        have := Nat.le_ceil (Real.log x / Real.log 2)
        exact (div_le_iff₀ hlog2_pos).mp this
      have hpow_ge : x ≤ (2 : ℝ) ^ (Nat.ceil (Real.log x / Real.log 2)) := by
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (Nat.ceil (Real.log x / Real.log 2)) := by positivity
        rw [← Real.log_le_log_iff (by linarith : 0 < x) hpos2, Real.log_pow]
        exact hlog_le
      linarith
    · apply Nat.ceil_le.mpr
      rw [div_le_iff₀ hlog2_pos]
      have := Real.log_le_log (by linarith : 0 < x) hle
      rwa [Real.log_pow] at this
  refine ⟨hkeq, by omega⟩

-- Exact integer ceiling ceil(x) for x in (0, B] using only +, <= via bit refinement.
noncomputable def ceilNatBoundedWork (x : ℝ) (B : ℕ) : ℕ × ℕ :=
  let pred : ℕ → Bool := fun q => decide ((q : ℝ) < x)
  let (bits, ops1) := expSearchBitsAux pred (B + 1) 1 [] 0
  let (ans, ops2) := bitRefine pred bits 0 ops1
  (ans + 1, ops2 + 1)

lemma ceilNatBoundedWork_spec {x : ℝ} {B : ℕ} (hx0 : 0 < x) (hxB : x ≤ (B : ℝ)) :
    (ceilNatBoundedWork x B).1 = Nat.ceil x ∧
    (ceilNatBoundedWork x B).2 ≤ 6 * (Nat.log 2 (B + 2) + 2) + 3 := by
  unfold ceilNatBoundedWork
  let pred : ℕ → Bool := fun q => decide ((q : ℝ) < x)
  have hfuel : pred (1 * 2 ^ (B + 1)) = false := by
    simp only [pred, one_mul, decide_eq_false_iff_not, not_lt]
    have h1 : B < 2 ^ (B + 1) := by
      have := Nat.lt_two_pow_self (n := B + 1)
      omega
    have h2 : (B : ℝ) ≤ ((2 ^ (B + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt h1
    linarith
  obtain ⟨hall, k, _, hlen, hops1, hfalse, hget1, _⟩ :=
    expSearchBitsAux_sound pred (B + 1) 1 [] 0 (by simp) hfuel
  set res1 := expSearchBitsAux pred (B + 1) 1 [] 0
  have hlo : pred 0 = true := by simp [pred, hx0]
  have hhi : pred (0 + 2 ^ k) = false := by simpa using hfalse
  have hbits : ∀ i < k, res1.1.getD i 0 = 2 ^ (k - 1 - i) := by
    intro i hi; simpa using hget1 i hi
  have hlen' : res1.1.length = k := by simpa using hlen
  obtain ⟨h1, h2⟩ := bitRefine_pow2_invariant pred k res1.1 0 res1.2 hlen' hbits hlo hhi
  set ans := (bitRefine pred res1.1 0 res1.2).1
  have hlt : (ans : ℝ) < x := by simpa [pred] using h1
  have hle : x ≤ ((ans + 1 : ℕ) : ℝ) := by
    have : ¬ (((ans + 1 : ℕ) : ℝ) < x) := by simpa [pred] using h2
    linarith
  have heq : ans + 1 = Nat.ceil x := by
    apply le_antisymm
    · by_contra hgt
      push_neg at hgt
      have hle_nat : Nat.ceil x ≤ ans := by omega
      have hle_real : (Nat.ceil x : ℝ) ≤ (ans : ℝ) := by exact_mod_cast hle_nat
      have := Nat.le_ceil x
      linarith
    · exact Nat.ceil_le.mpr hle
  have hk_bound : k ≤ Nat.log 2 (B + 2) + 2 := by
    by_cases hk0 : k = 0
    · omega
    · have hprev_mem : res1.1.getD 0 0 ∈ res1.1 := by
        cases hl : res1.1 with
        | nil => simp [hl] at hlen'; omega
        | cons y ys => simp
      have hprev_val : res1.1.getD 0 0 = 2 ^ (k - 1) := by simpa using hbits 0 (by omega)
      have hprev_true : pred (2 ^ (k - 1)) = true := by rw [← hprev_val]; exact hall _ hprev_mem
      have hlt_B : 2 ^ (k - 1) ≤ B := by
        simp only [pred, decide_eq_true_eq] at hprev_true
        have hlt_r : ((2 ^ (k - 1) : ℕ) : ℝ) < (B : ℝ) := lt_of_lt_of_le hprev_true hxB
        have : 2 ^ (k - 1) < B := by exact_mod_cast hlt_r
        omega
      have hlt_log : k - 1 ≤ Nat.log 2 (B + 2) := by
        apply Nat.le_log_of_pow_le (by omega)
        omega
      omega
  have hops_tot : (bitRefine pred res1.1 0 res1.2).2 + 1 ≤ 6 * (Nat.log 2 (B + 2) + 2) + 3 := by
    rw [bitRefine_ops, hlen']
    omega
  exact ⟨heq, hops_tot⟩

-- ============================================================================
-- Section 3: Reference Scales and Algorithm 1 (BuildSchedule)
-- ============================================================================

noncomputable def D1 (H S A : ℕ) : ℝ :=
  Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ))

def D2Nat (H S A : ℕ) : ℕ := H ^ 6 * S ^ 3 * A ^ 2

noncomputable def D2 (H S A : ℕ) : ℝ := (D2Nat H S A : ℝ)

noncomputable def R0 (K H S A : ℕ) : ℝ :=
  Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ)) +
  (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (K : ℝ) ^ ((1 : ℝ) / 4)

def R0Low (K H S A : ℕ) : ℕ :=
  Nat.sqrt (H ^ 5 * S ^ 2 * A * K) + i4rt (H ^ 20 * S ^ 12 * A ^ 8 * K)

def B_A_stage (S A : ℕ) : ℕ := 2 * (S + 1) * A
def B_A (H S A : ℕ) : ℕ := (H - 1) * B_A_stage S A
def B_B (H S A : ℕ) : ℕ := 2 * ((H - 1) * S * A + 1)
def B_ep (H S A : ℕ) : ℕ := B_A H S A + B_B H S A

def nextEpochLen (K H S A K_m : ℕ) : ℕ :=
  let t1 := Nat.sqrt (K * K_m) + i4rt (H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2)
  let t2 := (R0Low K H S A * K_m) / D2Nat H S A
  min t1 t2

def nextEpochLenWork (K H S A R0L K_m : ℕ) : ℕ × ℕ :=
  let (s1, o1) := isqrtWork (K * K_m)
  let (s2, o2) := i4rtWork (H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2)
  let t1 := s1 + s2
  let (t2, o3) := divWork (R0L * K_m) (D2Nat H S A)
  (min t1 t2, o1 + o2 + o3 + 30)

def buildEpochsAux (K H S A : ℕ) (R_rem K_m : ℕ) : List ℕ :=
  if R_rem = 0 then []
  else
    let K_next := nextEpochLen K H S A K_m
    if R_rem ≤ K_next then [R_rem]
    else if K_next = 0 then [R_rem]
    else K_next :: buildEpochsAux K H S A (R_rem - K_next) K_next
termination_by R_rem
decreasing_by omega

def buildEpochs (K H S A : ℕ) : List ℕ :=
  if H * K ≤ R0Low K H S A + 2 then [K]
  else
    let K1 := R0Low K H S A / H
    K1 :: buildEpochsAux K H S A (K - K1) K1

def buildEpochsWorkAux (K H S A R0L : ℕ) (R_rem K_m ops : ℕ) : List ℕ × ℕ :=
  if R_rem = 0 then ([], ops + 1)
  else
    let (K_next, o_step) := nextEpochLenWork K H S A R0L K_m
    if R_rem ≤ K_next then ([R_rem], ops + o_step + 2)
    else if K_next = 0 then ([R_rem], ops + o_step + 3)
    else
      let (rest, o_rest) := buildEpochsWorkAux K H S A R0L (R_rem - K_next) K_next (ops + o_step + 4)
      (K_next :: rest, o_rest)
termination_by R_rem
decreasing_by omega

def buildEpochsWork (K H S A : ℕ) : List ℕ × ℕ :=
  let (s1, o1) := isqrtWork (H ^ 5 * S ^ 2 * A * K)
  let (s2, o2) := i4rtWork (H ^ 20 * S ^ 12 * A ^ 8 * K)
  let R0L := s1 + s2
  let o0 := o1 + o2 + 50
  if H * K ≤ R0L + 2 then ([K], o0 + 3)
  else
    let (K1, o3) := divWork R0L H
    let (rest, o4) := buildEpochsWorkAux K H S A R0L (K - K1) K1 (o0 + o3 + 5)
    (K1 :: rest, o4)

-- Phase A and Phase B episode/block lengths for an exploration epoch of length K_m.
def phaseAStageLen (H K_m : ℕ) : ℕ := K_m / (2 * (H - 1))
def phaseATotalLen (H K_m : ℕ) : ℕ := (H - 1) * phaseAStageLen H K_m
def phaseBLen (H K_m : ℕ) : ℕ := K_m - phaseATotalLen H K_m
def phaseABlockLen (H S A K_m : ℕ) : ℕ := phaseAStageLen H K_m / B_A_stage S A
def phaseBBlockLen (H S A K_m : ℕ) : ℕ := phaseBLen H K_m / B_B H S A

-- Partition L episodes into B consecutive blocks (first block gets remainder L % B).
def makeBlockLengths (L B : ℕ) : List ℕ :=
  match B with
  | 0 => []
  | B' + 1 => (L / (B' + 1) + L % (B' + 1)) :: List.replicate B' (L / (B' + 1))

lemma makeBlockLengths_length (L B : ℕ) : (makeBlockLengths L B).length = B := by
  cases B with
  | zero => simp [makeBlockLengths]
  | succ B' => simp [makeBlockLengths]

lemma makeBlockLengths_sum (L B : ℕ) (hB : 0 < B) : (makeBlockLengths L B).sum = L := by
  cases B with
  | zero => omega
  | succ B' =>
    simp only [makeBlockLengths, List.sum_cons, List.sum_replicate, smul_eq_mul]
    have hdiv := Nat.div_add_mod L (B' + 1)
    linarith

lemma makeBlockLengths_pos (L B : ℕ) (hL : B ≤ L) (hB : 0 < B) :
    ∀ x ∈ makeBlockLengths L B, 0 < x := by
  cases B with
  | zero => omega
  | succ B' =>
    intro x hx
    have hq : 1 ≤ L / (B' + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    simp only [makeBlockLengths, List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ <;> omega

-- Block lengths of a single exploration epoch of length K_m.
def exploreEpochBlockLengths (H S A K_m : ℕ) : List ℕ :=
  let stageBlocks := makeBlockLengths (phaseAStageLen H K_m) (B_A_stage S A)
  let phaseABlocks := (List.replicate (H - 1) stageBlocks).flatten
  let phaseBBlocks := makeBlockLengths (phaseBLen H K_m) (B_B H S A)
  phaseABlocks ++ phaseBBlocks

lemma exploreEpochBlockLengths_length (H S A K_m : ℕ) :
    (exploreEpochBlockLengths H S A K_m).length = B_ep H S A := by
  unfold exploreEpochBlockLengths B_ep B_A
  rw [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul, makeBlockLengths_length, makeBlockLengths_length]

lemma exploreEpochBlockLengths_sum (H S A K_m : ℕ) (_hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A) :
    (exploreEpochBlockLengths H S A K_m).sum = K_m := by
  unfold exploreEpochBlockLengths
  have hBA : 0 < B_A_stage S A := by unfold B_A_stage; positivity
  have hBB : 0 < B_B H S A := by unfold B_B; positivity
  rw [List.sum_append, List.sum_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
      makeBlockLengths_sum _ _ hBA, makeBlockLengths_sum _ _ hBB]
  unfold phaseBLen phaseATotalLen
  have hle : (H - 1) * phaseAStageLen H K_m ≤ K_m := by
    unfold phaseAStageLen
    have h1 : (2 * (H - 1)) * (K_m / (2 * (H - 1))) ≤ K_m := Nat.mul_div_le K_m (2 * (H - 1))
    nlinarith
  omega

-- Block lengths of the full schedule (epochs 1..M-1 exploration, epoch M exploitation).
def scheduleBlockLengthsAux (H S A : ℕ) : List ℕ → List ℕ
  | [] => []
  | [K_last] => [K_last]
  | K_m :: rest => exploreEpochBlockLengths H S A K_m ++ scheduleBlockLengthsAux H S A rest

def scheduleBlockLengths (K H S A : ℕ) : List ℕ :=
  scheduleBlockLengthsAux H S A (buildEpochs K H S A)

-- Convert positive block lengths into 1-indexed starting episode indices (excluding episode 1).
def blockStartsAux (cur : ℕ) : List ℕ → List ℕ
  | [] => []
  | _ :: [] => []
  | len :: rest => (cur + len) :: blockStartsAux (cur + len) rest

def preScheduledBoundaries (K H S A : ℕ) : Finset ℕ :=
  (blockStartsAux 1 (scheduleBlockLengths K H S A)).toFinset

lemma blockStartsAux_length (cur : ℕ) (ls : List ℕ) :
    (blockStartsAux cur ls).length = ls.length - 1 := by
  induction ls generalizing cur with
  | nil => simp [blockStartsAux]
  | cons a rest ih =>
    cases rest with
    | nil => simp [blockStartsAux]
    | cons b tail =>
      simp only [blockStartsAux, List.length_cons]
      rw [ih]
      simp

lemma blockStartsAux_subset_Icc (cur : ℕ) (ls : List ℕ) (hcur : 1 ≤ cur)
    (hpos : ∀ x ∈ ls, 0 < x) :
    ∀ u ∈ blockStartsAux cur ls, cur + 1 ≤ u ∧ u ≤ cur + ls.sum - 1 := by
  induction ls generalizing cur with
  | nil => simp [blockStartsAux]
  | cons a rest ih =>
    cases rest with
    | nil => simp [blockStartsAux]
    | cons b tail =>
      intro u hu
      have ha : 0 < a := hpos a (by simp)
      have hb : 0 < b := hpos b (by simp)
      simp only [blockStartsAux, List.mem_cons] at hu
      rcases hu with rfl | hu
      · simp only [List.sum_cons]; omega
      · have hrest_pos : ∀ x ∈ b :: tail, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
        obtain ⟨h1, h2⟩ := ih (cur + a) (by omega) hrest_pos u hu
        simp only [List.sum_cons] at h2 ⊢
        omega

lemma scheduleBlockLengthsAux_length (H S A : ℕ) (es : List ℕ) (hne : es ≠ []) :
    (scheduleBlockLengthsAux H S A es).length = (es.length - 1) * B_ep H S A + 1 := by
  induction es with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => simp [scheduleBlockLengthsAux]
    | cons b tail =>
      simp only [scheduleBlockLengthsAux, List.length_append, exploreEpochBlockLengths_length]
      rw [ih (by simp)]
      simp only [List.length_cons, Nat.add_sub_cancel]
      ring

lemma scheduleBlockLengthsAux_sum (H S A : ℕ) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (es : List ℕ) : (scheduleBlockLengthsAux H S A es).sum = es.sum := by
  induction es with
  | nil => simp [scheduleBlockLengthsAux]
  | cons a rest ih =>
    cases rest with
    | nil => simp [scheduleBlockLengthsAux]
    | cons b tail =>
      simp only [scheduleBlockLengthsAux, List.sum_append, List.sum_cons]
      rw [exploreEpochBlockLengths_sum H S A a hH hS hA, ih]
      simp

-- ============================================================================
-- Section 4: Lemma 1 (Complete Schedule Guarantees)
-- ============================================================================

lemma R0_ge_1217 {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A) :
    (1217 : ℝ) < R0 K H S A := by
  unfold R0
  have h1 : (0 : ℝ) ≤ Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ)) :=
    Real.sqrt_nonneg _
  have hH' : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hA' : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hcoef : (1024 : ℝ) ≤ (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 := by
    have hS3 : (8 : ℝ) ≤ (S : ℝ) ^ 3 := by nlinarith
    have hA2 : (4 : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith
    have hH5 : (32 : ℝ) ≤ (H : ℝ) ^ 5 := by
      have : (2 : ℝ) ^ 5 ≤ (H : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hH' 5
      linarith
    have hSA : (32 : ℝ) ≤ (S : ℝ) ^ 3 * (A : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h2q : (1217 : ℝ) / 1024 < (2 : ℝ) ^ ((1 : ℝ) / 4) := by
    by_contra hge
    push_neg at hge
    have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 ≤ ((1217 : ℝ) / 1024) ^ 4 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hge 4
    rw [rpow_quarter_pow_four (by norm_num : (0 : ℝ) ≤ 2)] at hpow
    norm_num at hpow
  have hKq : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (K : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by norm_num) hK' (by norm_num)
  have h2 : (1217 : ℝ) < (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (K : ℝ) ^ ((1 : ℝ) / 4) := by
    have hq : (1217 : ℝ) / 1024 < (K : ℝ) ^ ((1 : ℝ) / 4) := lt_of_lt_of_le h2q hKq
    nlinarith
  linarith

lemma R0Low_bounds (K H S A : ℕ) :
    R0 K H S A - 2 < (R0Low K H S A : ℝ) ∧ (R0Low K H S A : ℝ) ≤ R0 K H S A := by
  unfold R0 R0Low
  push_cast
  have h1 := nat_sqrt_cast_bounds (H ^ 5 * S ^ 2 * A * K)
  have h2 := i4rt_cast_bounds (H ^ 20 * S ^ 12 * A ^ 8 * K)
  have heq1 : ((H ^ 5 * S ^ 2 * A * K : ℕ) : ℝ) = (H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) := by
    push_cast; ring
  have heq2 : (((H ^ 20 * S ^ 12 * A ^ 8 * K : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) =
      (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (K : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow : ((H ^ 20 * S ^ 12 * A ^ 8 * K : ℕ) : ℝ) =
        ((S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5) ^ 4 * (K : ℝ) := by push_cast; ring
    rw [hpow, Real.mul_rpow (by positivity) (Nat.cast_nonneg K)]
    have h4 : (((S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5) ^ 4) ^ ((1 : ℝ) / 4) =
        (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h4]
  rw [heq1] at h1
  rw [heq2] at h2
  constructor <;> linarith

lemma R0Low_gt_0998_R0 {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A) :
    (998 : ℝ) / 1000 * R0 K H S A < (R0Low K H S A : ℝ) := by
  have hR := R0_ge_1217 hK hH hS hA
  have ⟨hl, _⟩ := R0Low_bounds K H S A
  linarith

lemma buildEpochsAux_sum (K H S A R_rem K_m : ℕ) :
    (buildEpochsAux K H S A R_rem K_m).sum = R_rem := by
  induction R_rem using Nat.strong_induction_on generalizing K_m with
  | h R_rem ih =>
    rw [buildEpochsAux]
    dsimp only
    split_ifs with h0 hle hkn
    · simp [h0]
    · simp
    · simp
    · simp only [List.sum_cons]
      have hlt : R_rem - nextEpochLen K H S A K_m < R_rem := by omega
      rw [ih _ hlt]
      omega

lemma buildEpochs_sum {K H S A : ℕ} (hH : 2 ≤ H) :
    (buildEpochs K H S A).sum = K := by
  unfold buildEpochs
  split_ifs with htriv
  · simp
  · push_neg at htriv
    simp only [List.sum_cons]
    rw [buildEpochsAux_sum]
    have hK1_le : R0Low K H S A / H ≤ K := by
      have h1 : R0Low K H S A < H * K := by omega
      have h2 : R0Low K H S A / H < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega)
      omega
    omega

lemma buildEpochs_ne_nil (K H S A : ℕ) : buildEpochs K H S A ≠ [] := by
  unfold buildEpochs
  split_ifs <;> simp

-- Exact real identity for t1 and bounds (S1).
lemma nextEpochLen_t1_identity (K H S A K_m : ℕ) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A) :
    R0 K H S A / D1 H S A * Real.sqrt (K_m : ℝ) =
    Real.sqrt ((K : ℝ) * (K_m : ℝ)) +
    (((H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) := by
  have hD1_pos : 0 < D1 H S A := by
    unfold D1
    apply Real.sqrt_pos.mpr
    have hH' : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    have hS' : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
    have hA' : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
    positivity
  unfold R0 D1
  rw [add_div, add_mul]
  congr 1
  · have hsqrt_pos : 0 < Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ)) := hD1_pos
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ))]
    rw [mul_div_cancel_left₀ _ (ne_of_gt hsqrt_pos)]
    rw [← Real.sqrt_mul (Nat.cast_nonneg K)]
  · have hH' : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    have hS' : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
    have hA' : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
    have hLHS_nn : 0 ≤ (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (K : ℝ) ^ ((1 : ℝ) / 4) /
        Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ)) * Real.sqrt (K_m : ℝ) := by positivity
    have hRHS_nn : 0 ≤ (((H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) := by
      positivity
    apply (pow_left_inj₀ hLHS_nn hRHS_nn (by omega : 4 ≠ 0)).mp
    rw [rpow_quarter_pow_four (Nat.cast_nonneg _)]
    have hsq1 : (Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ))) ^ 4 =
        ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ)) ^ 2 := by
      have : ∀ u : ℝ, u ^ 4 = (u ^ 2) ^ 2 := fun u => by ring
      rw [this, Real.sq_sqrt (by positivity)]
    have hsq2 : (Real.sqrt (K_m : ℝ)) ^ 4 = (K_m : ℝ) ^ 2 := by
      have : ∀ u : ℝ, u ^ 4 = (u ^ 2) ^ 2 := fun u => by ring
      rw [this, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hqK : ((K : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (K : ℝ) := rpow_quarter_pow_four (Nat.cast_nonneg K)
    rw [mul_pow, div_pow, mul_pow, hsq1, hsq2, hqK]
    push_cast
    field_simp

lemma nextEpochLen_bounds {K H S A K_m : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A) :
    let t1 := Nat.sqrt (K * K_m) + i4rt (H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2)
    let t2 := (R0Low K H S A * K_m) / D2Nat H S A
    (R0 K H S A / D1 H S A * Real.sqrt (K_m : ℝ) - 2 < (t1 : ℝ) ∧
      (t1 : ℝ) ≤ R0 K H S A / D1 H S A * Real.sqrt (K_m : ℝ)) ∧
    ((998 : ℝ) / 1000 * (R0 K H S A / D2 H S A) * (K_m : ℝ) - 1 < (t2 : ℝ) ∧
      (t2 : ℝ) ≤ R0 K H S A / D2 H S A * (K_m : ℝ)) := by
  have hD2_pos : 0 < D2Nat H S A := by unfold D2Nat; positivity
  have hD2_rpos : (0 : ℝ) < D2 H S A := by unfold D2; exact_mod_cast hD2_pos
  constructor
  · have h1 := nat_sqrt_cast_bounds (K * K_m)
    have h2 := i4rt_cast_bounds (H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2)
    have hid := nextEpochLen_t1_identity K H S A K_m hH hS hA
    push_cast at h1 ⊢
    rw [hid]
    constructor <;> linarith
  · have hdiv_le : ((R0Low K H S A * K_m / D2Nat H S A : ℕ) : ℝ) ≤
        ((R0Low K H S A * K_m : ℕ) : ℝ) / (D2Nat H S A : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hD2_pos)]
      have hmul : (R0Low K H S A * K_m / D2Nat H S A) * D2Nat H S A ≤ R0Low K H S A * K_m := by
        rw [mul_comm]; exact Nat.mul_div_le _ _
      exact_mod_cast hmul
    have hdiv_gt : ((R0Low K H S A * K_m : ℕ) : ℝ) / (D2Nat H S A : ℝ) - 1 <
        ((R0Low K H S A * K_m / D2Nat H S A : ℕ) : ℝ) := by
      have hlt : R0Low K H S A * K_m <
          D2Nat H S A * (R0Low K H S A * K_m / D2Nat H S A + 1) := by
        have := Nat.div_add_mod (R0Low K H S A * K_m) (D2Nat H S A)
        have := Nat.mod_lt (R0Low K H S A * K_m) hD2_pos
        linarith
      have hlt' : ((R0Low K H S A * K_m : ℕ) : ℝ) <
          (D2Nat H S A : ℝ) * (((R0Low K H S A * K_m / D2Nat H S A : ℕ) : ℝ) + 1) := by
        exact_mod_cast hlt
      have hlt'' : ((R0Low K H S A * K_m : ℕ) : ℝ) / (D2Nat H S A : ℝ) <
          ((R0Low K H S A * K_m / D2Nat H S A : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ (by exact_mod_cast hD2_pos : (0 : ℝ) < (D2Nat H S A : ℝ))).mpr (by linarith)
      linarith
    have hR0_up := (R0Low_bounds K H S A).2
    have hR0_lo := R0Low_gt_0998_R0 hK hH hS hA
    unfold D2
    constructor
    · have hkm_nn : (0 : ℝ) ≤ (K_m : ℝ) := Nat.cast_nonneg K_m
      have h1 : (998 : ℝ) / 1000 * R0 K H S A * (K_m : ℝ) / (D2Nat H S A : ℝ) ≤
          ((R0Low K H S A * K_m : ℕ) : ℝ) / (D2Nat H S A : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        push_cast
        nlinarith
      have h2 : (998 : ℝ) / 1000 * (R0 K H S A / (D2Nat H S A : ℝ)) * (K_m : ℝ) =
          (998 : ℝ) / 1000 * R0 K H S A * (K_m : ℝ) / (D2Nat H S A : ℝ) := by ring
      linarith
    · have h1 : ((R0Low K H S A * K_m : ℕ) : ℝ) / (D2Nat H S A : ℝ) ≤
          R0 K H S A / (D2Nat H S A : ℝ) * (K_m : ℝ) := by
        rw [show R0 K H S A / (D2Nat H S A : ℝ) * (K_m : ℝ) =
            (R0 K H S A * (K_m : ℝ)) / (D2Nat H S A : ℝ) by ring]
        apply div_le_div_of_nonneg_right _ (by positivity)
        push_cast
        have hkm_nn : (0 : ℝ) ≤ (K_m : ℝ) := Nat.cast_nonneg K_m
        nlinarith
      linarith

-- Lemma 1.2(a): Nontrivial regime lower bounds on K and K1.
lemma lemma1_2a {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K) :
    let K1 := R0Low K H S A / H
    R0 K H S A < (H : ℝ) * (K : ℝ) ∧
    H ^ 16 * S ^ 12 * A ^ 8 < K ^ 3 ∧
    4096 < K ∧
    H ^ 16 * S ^ 12 * A ^ 8 < 8 * K1 ^ 3 ∧
    2048 ≤ K1 ∧
    K1 < K ∧
    Real.sqrt (K : ℝ) < (K1 : ℝ) := by
  have hHK_gt : R0 K H S A < (H : ℝ) * (K : ℝ) := by
    have ⟨hl, _⟩ := R0Low_bounds K H S A
    have hnt' : (R0Low K H S A : ℝ) + 2 < (H : ℝ) * (K : ℝ) := by exact_mod_cast hnt
    linarith
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hterm2 : (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (K : ℝ) ^ ((1 : ℝ) / 4) <
      (H : ℝ) * (K : ℝ) := by
    have hsq : 0 ≤ Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ)) :=
      Real.sqrt_nonneg _
    unfold R0 at hHK_gt
    linarith
  have hK3_gt : H ^ 16 * S ^ 12 * A ^ 8 < K ^ 3 := by
    have hpow : ((S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (K : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 <
        ((H : ℝ) * (K : ℝ)) ^ 4 :=
      pow_lt_pow_left₀ hterm2 (by positivity) (by omega)
    rw [mul_pow, rpow_quarter_pow_four (Nat.cast_nonneg K)] at hpow
    have hcancel : (H : ℝ) ^ 4 * (K : ℝ) * ((H : ℝ) ^ 16 * (S : ℝ) ^ 12 * (A : ℝ) ^ 8) <
        (H : ℝ) ^ 4 * (K : ℝ) * (K : ℝ) ^ 3 := by linarith
    have hdiv : (H : ℝ) ^ 16 * (S : ℝ) ^ 12 * (A : ℝ) ^ 8 < (K : ℝ) ^ 3 :=
      lt_of_mul_lt_mul_left hcancel (by positivity)
    exact_mod_cast hdiv
  have hK_4096 : 4096 < K := by
    have h1 : 4096 ^ 3 ≤ H ^ 16 * S ^ 12 * A ^ 8 := by
      have hH16 : 2 ^ 16 ≤ H ^ 16 := Nat.pow_le_pow_left hH 16
      have hS12 : 2 ^ 12 ≤ S ^ 12 := Nat.pow_le_pow_left hS 12
      have hA8 : 2 ^ 8 ≤ A ^ 8 := Nat.pow_le_pow_left hA 8
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul hH16 hS12) hA8
      norm_num at hprod ⊢
      exact hprod
    by_contra hle
    push_neg at hle
    have := Nat.pow_le_pow_left hle 3
    omega
  have hR0H_cube : ((H ^ 16 * S ^ 12 * A ^ 8 : ℕ) : ℝ) < (R0 K H S A / (H : ℝ)) ^ 3 := by
    have h1 : (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 4 * (K : ℝ) ^ ((1 : ℝ) / 4) ≤
        R0 K H S A / (H : ℝ) := by
      unfold R0
      have hsq : 0 ≤ Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ)) :=
        Real.sqrt_nonneg _
      rw [le_div_iff₀ hH_pos]
      nlinarith
    have h2 : ((S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 4 * (K : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 ≤
        (R0 K H S A / (H : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    have hK34 : (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 < ((K : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 := by
      by_contra hge
      push_neg at hge
      have hp4 : (((K : ℝ) ^ ((1 : ℝ) / 4)) ^ 3) ^ 4 ≤
          ((H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hge 4
      have h4 : (((K : ℝ) ^ ((1 : ℝ) / 4)) ^ 3) ^ 4 = (K : ℝ) ^ 3 := by
        rw [← pow_mul, show 3 * 4 = 4 * 3 by ring, pow_mul,
            rpow_quarter_pow_four (Nat.cast_nonneg K)]
      rw [h4] at hp4
      have hK3' : (H : ℝ) ^ 16 * (S : ℝ) ^ 12 * (A : ℝ) ^ 8 < (K : ℝ) ^ 3 := by
        exact_mod_cast hK3_gt
      have : ((H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2) ^ 4 =
          (H : ℝ) ^ 16 * (S : ℝ) ^ 12 * (A : ℝ) ^ 8 := by ring
      linarith
    have h3 : (H : ℝ) ^ 16 * (S : ℝ) ^ 12 * (A : ℝ) ^ 8 <
        ((S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 4 * (K : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 := by
      have hcoef_pos : 0 < ((S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 4) ^ 3 := by positivity
      calc (H : ℝ) ^ 16 * (S : ℝ) ^ 12 * (A : ℝ) ^ 8
          = ((S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 4) ^ 3 *
            ((H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2) := by ring
        _ < ((S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 4) ^ 3 *
            ((K : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 := mul_lt_mul_of_pos_left hK34 hcoef_pos
        _ = ((S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 4 * (K : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 := by ring
    push_cast
    linarith
  have hR0_nn : 0 ≤ R0 K H S A := by have := R0_ge_1217 hK hH hS hA; linarith
  have hR0H_4096 : (4096 : ℝ) < R0 K H S A / (H : ℝ) := by
    by_contra hle
    push_neg at hle
    have hpow : (R0 K H S A / (H : ℝ)) ^ 3 ≤ (4096 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (div_nonneg hR0_nn (le_of_lt hH_pos)) hle 3
    have h1 : (4096 : ℝ) ^ 3 ≤ ((H ^ 16 * S ^ 12 * A ^ 8 : ℕ) : ℝ) := by
      have hH16 : 2 ^ 16 ≤ H ^ 16 := Nat.pow_le_pow_left hH 16
      have hS12 : 2 ^ 12 ≤ S ^ 12 := Nat.pow_le_pow_left hS 12
      have hA8 : 2 ^ 8 ≤ A ^ 8 := Nat.pow_le_pow_left hA 8
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul hH16 hS12) hA8
      exact_mod_cast (by norm_num at hprod ⊢; exact hprod : 4096 ^ 3 ≤ H ^ 16 * S ^ 12 * A ^ 8)
    linarith
  set K1 := R0Low K H S A / H with hK1_def
  have hK1_half : (1 : ℝ) / 2 * (R0 K H S A / (H : ℝ)) ≤ (K1 : ℝ) := by
    have hdiv : (R0Low K H S A : ℝ) / (H : ℝ) - 1 < (K1 : ℝ) := by
      have hlt : R0Low K H S A < H * (K1 + 1) := by
        have hdm := Nat.div_add_mod (R0Low K H S A) H
        have hml := Nat.mod_lt (R0Low K H S A) (by omega : 0 < H)
        rw [← hK1_def] at hdm
        linarith
      have hlt' : (R0Low K H S A : ℝ) < (H : ℝ) * ((K1 : ℝ) + 1) := by exact_mod_cast hlt
      have hdiv' : (R0Low K H S A : ℝ) / (H : ℝ) < (K1 : ℝ) + 1 :=
        (div_lt_iff₀ hH_pos).mpr (by linarith)
      linarith
    have ⟨hl, _⟩ := R0Low_bounds K H S A
    have h2H : (2 : ℝ) / (H : ℝ) ≤ 1 := by
      rw [div_le_one hH_pos]; exact_mod_cast hH
    have h3 : R0 K H S A / (H : ℝ) - 2 < (K1 : ℝ) := by
      have hsub : (R0 K H S A - 2) / (H : ℝ) < (R0Low K H S A : ℝ) / (H : ℝ) :=
        div_lt_div_of_pos_right hl hH_pos
      have hsplit : (R0 K H S A - 2) / (H : ℝ) = R0 K H S A / (H : ℝ) - 2 / (H : ℝ) := by ring
      linarith
    linarith
  have h8K1 : H ^ 16 * S ^ 12 * A ^ 8 < 8 * K1 ^ 3 := by
    have hpow : (R0 K H S A / (H : ℝ)) ^ 3 ≤ (2 * (K1 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (div_nonneg hR0_nn (le_of_lt hH_pos)) (by linarith) 3
    have hlt : ((H ^ 16 * S ^ 12 * A ^ 8 : ℕ) : ℝ) < 8 * (K1 : ℝ) ^ 3 := by
      have : (2 * (K1 : ℝ)) ^ 3 = 8 * (K1 : ℝ) ^ 3 := by ring
      linarith
    exact_mod_cast hlt
  have hK1_2048 : 2048 ≤ K1 := by
    have h1 : (2048 : ℝ) < (K1 : ℝ) := by linarith
    have h2 : 2048 < K1 := by exact_mod_cast h1
    omega
  have hK1_lt_K : K1 < K := by
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < H)).mpr (by rw [mul_comm]; omega)
  have hK1_sqrt : Real.sqrt (K : ℝ) < (K1 : ℝ) := by
    have hterm1 : Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ)) ≤ R0 K H S A := by
      unfold R0
      have : 0 ≤ (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (K : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      linarith
    have hcoef : (8 : ℝ) * (H : ℝ) * Real.sqrt (K : ℝ) ≤
        Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 * (H : ℝ))]
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      have h1nat : 64 * H ^ 2 ≤ H ^ 5 * S ^ 2 * A := by
        have hH3 : 8 ≤ H ^ 3 := by
          have := Nat.pow_le_pow_left hH 3; norm_num at this; exact this
        have hS2 : 4 ≤ S ^ 2 := by
          have := Nat.pow_le_pow_left hS 2; norm_num at this; exact this
        have hprod : 64 ≤ H ^ 3 * S ^ 2 * A := by
          have h1 := Nat.mul_le_mul (Nat.mul_le_mul hH3 hS2) hA
          norm_num at h1; exact h1
        calc 64 * H ^ 2 ≤ (H ^ 3 * S ^ 2 * A) * H ^ 2 := Nat.mul_le_mul_right _ hprod
          _ = H ^ 5 * S ^ 2 * A := by ring
      have h1 : (64 : ℝ) * (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) := by
        exact_mod_cast h1nat
      have hsq : (8 * (H : ℝ)) ^ 2 = 64 * (H : ℝ) ^ 2 := by ring
      rw [hsq]
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg K)
    have h4sqrt : 4 * Real.sqrt (K : ℝ) ≤ (K1 : ℝ) := by
      have : 8 * Real.sqrt (K : ℝ) ≤ R0 K H S A / (H : ℝ) := by
        rw [le_div_iff₀ hH_pos]
        linarith
      linarith
    have hsqpos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
    linarith
  exact ⟨hHK_gt, hK3_gt, hK_4096, h8K1, hK1_2048, hK1_lt_K, hK1_sqrt⟩

-- Helper: lower bound on K_next in the two regimes relative to K* = H^7 * S^4 * A^3.
def Kstar (H S A : ℕ) : ℕ := H ^ 7 * S ^ 4 * A ^ 3

lemma rho_lower_bound {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K) :
    let rho := R0 K H S A / D2 H S A
    (4 : ℝ) < rho ∧
    ((H : ℝ) * (S : ℝ) ^ 3 * (A : ℝ) ^ 2) < rho ^ 3 := by
  obtain ⟨_, hK3, _, _, _, _, _⟩ := lemma1_2a hK hH hS hA hnt
  have hD2_pos : (0 : ℝ) < D2 H S A := by unfold D2 D2Nat; positivity
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hrho_ge : (K : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ) ≤ R0 K H S A / D2 H S A := by
    rw [div_le_div_iff₀ hH_pos hD2_pos]
    unfold R0 D2 D2Nat
    push_cast
    have hsq : 0 ≤ Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ)) :=
      Real.sqrt_nonneg _
    nlinarith
  have hcube : (H : ℝ) * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 < ((K : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ)) ^ 3 := by
    by_contra hge
    push_neg at hge
    have hp4 : (((K : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ)) ^ 3) ^ 4 ≤
        ((H : ℝ) * (S : ℝ) ^ 3 * (A : ℝ) ^ 2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hge 4
    have h4 : (((K : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ)) ^ 3) ^ 4 = (K : ℝ) ^ 3 / (H : ℝ) ^ 12 := by
      rw [div_pow, div_pow, ← pow_mul, show 3 * 4 = 4 * 3 by ring, pow_mul,
          rpow_quarter_pow_four (Nat.cast_nonneg K), ← pow_mul]
    rw [h4, div_le_iff₀ (by positivity : (0 : ℝ) < (H : ℝ) ^ 12)] at hp4
    have hK3' : (H : ℝ) ^ 16 * (S : ℝ) ^ 12 * (A : ℝ) ^ 8 < (K : ℝ) ^ 3 := by
      exact_mod_cast hK3
    have : ((H : ℝ) * (S : ℝ) ^ 3 * (A : ℝ) ^ 2) ^ 4 * (H : ℝ) ^ 12 =
        (H : ℝ) ^ 16 * (S : ℝ) ^ 12 * (A : ℝ) ^ 8 := by ring
    linarith
  have hcube2 : (H : ℝ) * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 < (R0 K H S A / D2 H S A) ^ 3 := by
    have hle := pow_le_pow_left₀ (by positivity) hrho_ge 3
    linarith
  have hgt4 : (4 : ℝ) < R0 K H S A / D2 H S A := by
    have h64 : (64 : ℝ) ≤ (H : ℝ) * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 := by
      have hnat : 64 ≤ H * S ^ 3 * A ^ 2 := by
        have hS3 : 8 ≤ S ^ 3 := by have := Nat.pow_le_pow_left hS 3; norm_num at this; exact this
        have hA2 : 4 ≤ A ^ 2 := by have := Nat.pow_le_pow_left hA 2; norm_num at this; exact this
        have h1 := Nat.mul_le_mul (Nat.mul_le_mul hH hS3) hA2
        norm_num at h1; exact h1
      exact_mod_cast hnat
    have hR0_nn : 0 ≤ R0 K H S A := by have := R0_ge_1217 hK hH hS hA; linarith
    by_contra hle
    push_neg at hle
    have := pow_le_pow_left₀ (div_nonneg hR0_nn (le_of_lt hD2_pos)) hle 3
    linarith
  exact ⟨hgt4, hcube2⟩

lemma nextEpochLen_phase1_bound {K H S A K_m : ℕ}
    (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K)
    (hKm_lo : 2048 ≤ K_m) (hKm_lt : K_m < Kstar H S A) :
    (1 : ℝ) / 2 * (R0 K H S A / D2 H S A) * (K_m : ℝ) ≤ (nextEpochLen K H S A K_m : ℝ) ∧
    2 * K_m ≤ nextEpochLen K H S A K_m := by
  have hD1_pos : 0 < D1 H S A := by unfold D1; apply Real.sqrt_pos.mpr; positivity
  have hD2_pos : 0 < D2 H S A := by unfold D2 D2Nat; positivity
  have hR0_pos : 0 < R0 K H S A := by have := R0_ge_1217 hK hH hS hA; linarith
  have ⟨hrho4, _⟩ := rho_lower_bound hK hH hS hA hnt
  have hD1_lt : R0 K H S A / D2 H S A * (K_m : ℝ) < R0 K H S A / D1 H S A * Real.sqrt (K_m : ℝ) := by
    have hsq_lt : (K_m : ℝ) < (D2 H S A / D1 H S A) ^ 2 := by
      have hKstar_eq : (D2 H S A / D1 H S A) ^ 2 = (Kstar H S A : ℝ) := by
        unfold D2 D2Nat D1 Kstar
        rw [div_pow, Real.sq_sqrt (by positivity)]
        push_cast
        have hH' : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
        have hS' : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
        have hA' : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
        field_simp
      rw [hKstar_eq]
      exact_mod_cast hKm_lt
    have hsqrt_lt : Real.sqrt (K_m : ℝ) < D2 H S A / D1 H S A := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hsq_lt
    have hKm_pos : (0 : ℝ) < Real.sqrt (K_m : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < K_m))
    have hmul : (K_m : ℝ) / D2 H S A < Real.sqrt (K_m : ℝ) / D1 H S A := by
      rw [div_lt_div_iff₀ hD2_pos hD1_pos]
      have h1 := (lt_div_iff₀ hD1_pos).mp hsqrt_lt
      have hsq : Real.sqrt (K_m : ℝ) * Real.sqrt (K_m : ℝ) = (K_m : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg K_m)
      nlinarith
    have hmul2 := mul_lt_mul_of_pos_left hmul hR0_pos
    have heq1 : R0 K H S A * ((K_m : ℝ) / D2 H S A) = R0 K H S A / D2 H S A * (K_m : ℝ) := by ring
    have heq2 : R0 K H S A * (Real.sqrt (K_m : ℝ) / D1 H S A) =
        R0 K H S A / D1 H S A * Real.sqrt (K_m : ℝ) := by ring
    linarith
  have ⟨⟨ht1_lo, _⟩, ⟨ht2_lo, _⟩⟩ := nextEpochLen_bounds (K_m := K_m) hK hH hS hA
  have hKm_r : (2048 : ℝ) ≤ (K_m : ℝ) := by exact_mod_cast hKm_lo
  have hrhoKm : (8192 : ℝ) < R0 K H S A / D2 H S A * (K_m : ℝ) := by nlinarith
  have h1 : (1 : ℝ) / 2 * (R0 K H S A / D2 H S A) * (K_m : ℝ) ≤
      ((Nat.sqrt (K * K_m) + i4rt (H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2) : ℕ) : ℝ) := by
    linarith
  have h2 : (1 : ℝ) / 2 * (R0 K H S A / D2 H S A) * (K_m : ℝ) ≤
      (((R0Low K H S A * K_m) / D2Nat H S A : ℕ) : ℝ) := by
    linarith
  have hmin : (1 : ℝ) / 2 * (R0 K H S A / D2 H S A) * (K_m : ℝ) ≤
      (nextEpochLen K H S A K_m : ℝ) := by
    unfold nextEpochLen
    rw [Nat.cast_min]
    exact le_min h1 h2
  have h2Km : 2 * K_m ≤ nextEpochLen K H S A K_m := by
    have : (2 * K_m : ℝ) ≤ (nextEpochLen K H S A K_m : ℝ) := by nlinarith
    exact_mod_cast this
  exact ⟨hmin, h2Km⟩

lemma nextEpochLen_phase2_bound {K H S A K_m : ℕ}
    (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K)
    (hKm_lo : R0Low K H S A / H ≤ K_m) (hKm_ge : Kstar H S A ≤ K_m) :
    (3 : ℝ) / 4 * Real.sqrt ((K : ℝ) * (K_m : ℝ)) ≤ (nextEpochLen K H S A K_m : ℝ) := by
  obtain ⟨_, _, _, _, hK1_2048, hK1_lt_K, _⟩ := lemma1_2a hK hH hS hA hnt
  have hD1_pos : 0 < D1 H S A := by unfold D1; apply Real.sqrt_pos.mpr; positivity
  have hD2_pos : 0 < D2 H S A := by unfold D2 D2Nat; positivity
  have hR0_pos : 0 < R0 K H S A := by have := R0_ge_1217 hK hH hS hA; linarith
  have hD2_ge : R0 K H S A / D1 H S A * Real.sqrt (K_m : ℝ) ≤ R0 K H S A / D2 H S A * (K_m : ℝ) := by
    have hKstar_eq : (D2 H S A / D1 H S A) ^ 2 = (Kstar H S A : ℝ) := by
      unfold D2 D2Nat D1 Kstar
      rw [div_pow, Real.sq_sqrt (by positivity)]
      push_cast
      have hH' : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
      have hS' : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
      have hA' : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
      field_simp
    have hsqrt_ge : D2 H S A / D1 H S A ≤ Real.sqrt (K_m : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg K_m), hKstar_eq]
      exact_mod_cast hKm_ge
    have hmul : Real.sqrt (K_m : ℝ) / D1 H S A ≤ (K_m : ℝ) / D2 H S A := by
      rw [div_le_div_iff₀ hD1_pos hD2_pos]
      have h1 := (div_le_iff₀ hD1_pos).mp hsqrt_ge
      have hsq : Real.sqrt (K_m : ℝ) * Real.sqrt (K_m : ℝ) = (K_m : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg K_m)
      have hsr_nn : 0 ≤ Real.sqrt (K_m : ℝ) := Real.sqrt_nonneg _
      have h2 := mul_le_mul_of_nonneg_left h1 hsr_nn
      nlinarith
    have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hR0_pos)
    have heq1 : R0 K H S A * (Real.sqrt (K_m : ℝ) / D1 H S A) =
        R0 K H S A / D1 H S A * Real.sqrt (K_m : ℝ) := by ring
    have heq2 : R0 K H S A * ((K_m : ℝ) / D2 H S A) = R0 K H S A / D2 H S A * (K_m : ℝ) := by ring
    linarith
  have hsqrt_KKm : Real.sqrt ((K : ℝ) * (K_m : ℝ)) ≤ R0 K H S A / D1 H S A * Real.sqrt (K_m : ℝ) := by
    rw [nextEpochLen_t1_identity K H S A K_m hH hS hA]
    have : 0 ≤ (((H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) := by positivity
    linarith
  have hKKm_2048 : (2048 : ℝ) ≤ Real.sqrt ((K : ℝ) * (K_m : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hK_ge : (2048 : ℝ) ≤ K := by exact_mod_cast (by omega : 2048 ≤ K)
    have hKm_ge' : (2048 : ℝ) ≤ K_m := by exact_mod_cast (by omega : 2048 ≤ K_m)
    nlinarith
  have ⟨⟨ht1_lo, _⟩, ⟨ht2_lo, _⟩⟩ := nextEpochLen_bounds (K_m := K_m) hK hH hS hA
  have h1 : (3 : ℝ) / 4 * Real.sqrt ((K : ℝ) * (K_m : ℝ)) ≤
      ((Nat.sqrt (K * K_m) + i4rt (H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2) : ℕ) : ℝ) := by
    linarith
  have h2 : (3 : ℝ) / 4 * Real.sqrt ((K : ℝ) * (K_m : ℝ)) ≤
      (((R0Low K H S A * K_m) / D2Nat H S A : ℕ) : ℝ) := by
    linarith
  unfold nextEpochLen
  rw [Nat.cast_min]
  exact le_min h1 h2

-- Strict growth of exploration epochs: if R_rem > K_next and R_rem + K_m <= K, then K_next > K_m.
lemma nextEpochLen_gt_self {K H S A K_m R_rem : ℕ}
    (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K)
    (hKm_lo : R0Low K H S A / H ≤ K_m)
    (hrem_le : R_rem + K_m ≤ K)
    (hrem_gt : nextEpochLen K H S A K_m < R_rem) :
    K_m < nextEpochLen K H S A K_m := by
  obtain ⟨_, _, _, _, hK1_2048, _, _⟩ := lemma1_2a hK hH hS hA hnt
  by_cases hlt : K_m < Kstar H S A
  · have ⟨_, h2Km⟩ := nextEpochLen_phase1_bound hK hH hS hA hnt (by omega) hlt
    omega
  · push_neg at hlt
    have hbound := nextEpochLen_phase2_bound hK hH hS hA hnt hKm_lo hlt
    have hKm_lt_half : 2 * K_m < K := by
      by_contra hge
      push_neg at hge
      have hrem_half : 2 * R_rem ≤ K := by omega
      have hsq : (K : ℝ) ^ 2 / 4 < ((3 : ℝ) / 4 * Real.sqrt ((K : ℝ) * (K_m : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
        have hge' : (K : ℝ) ≤ 2 * (K_m : ℝ) := by exact_mod_cast hge
        nlinarith
      have hlt_kn : (K : ℝ) / 2 < (nextEpochLen K H S A K_m : ℝ) := by
        have h1 : (K : ℝ) / 2 < (3 : ℝ) / 4 * Real.sqrt ((K : ℝ) * (K_m : ℝ)) := by
          nlinarith [Real.sqrt_nonneg ((K : ℝ) * (K_m : ℝ))]
        linarith
      have hrem_r : (R_rem : ℝ) ≤ (K : ℝ) / 2 := by
        have : 2 * (R_rem : ℝ) ≤ (K : ℝ) := by exact_mod_cast hrem_half
        linarith
      have hgt_r : (nextEpochLen K H S A K_m : ℝ) < (R_rem : ℝ) := by exact_mod_cast hrem_gt
      linarith
    have hsq_gt : (K_m : ℝ) ^ 2 < ((3 : ℝ) / 4 * Real.sqrt ((K : ℝ) * (K_m : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hKm_pos : (0 : ℝ) < K_m := by exact_mod_cast (by omega : 0 < K_m)
      have hlt' : 2 * (K_m : ℝ) < (K : ℝ) := by exact_mod_cast hKm_lt_half
      nlinarith
    have hgt_r : (K_m : ℝ) < (nextEpochLen K H S A K_m : ℝ) := by
      have : (K_m : ℝ) < (3 : ℝ) / 4 * Real.sqrt ((K : ℝ) * (K_m : ℝ)) := by
        nlinarith [Real.sqrt_nonneg ((K : ℝ) * (K_m : ℝ))]
      linarith
    exact_mod_cast hgt_r

-- Exploration-epoch block-size guarantees (Lemma 1.2(c)).
lemma explore_epoch_sizes {K H S A K_m : ℕ}
    (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K)
    (hKm_ge : R0Low K H S A / H ≤ K_m) :
    (K_m : ℝ) / (4 * (H : ℝ)) ≤ (phaseAStageLen H K_m : ℝ) ∧
    (K_m : ℝ) / 2 ≤ (phaseBLen H K_m : ℝ) ∧
    41 ≤ phaseABlockLen H S A K_m ∧
    42 ≤ phaseBBlockLen H S A K_m := by
  obtain ⟨_, _, _, h8K1, hK1_2048, _, _⟩ := lemma1_2a hK hH hS hA hnt
  have h8Km : H ^ 16 * S ^ 12 * A ^ 8 < 8 * K_m ^ 3 := by
    have := Nat.pow_le_pow_left hKm_ge 3
    omega
  have hKm_div_2H : 128 * S * A < K_m / (2 * H) + 1 := by
    by_contra hle
    push_neg at hle
    have hq_le : K_m / (2 * H) + 1 ≤ 128 * S * A := hle
    have hKm_lt : K_m < 2 * H * (128 * S * A) := by
      have h1 := Nat.div_add_mod K_m (2 * H)
      have h2 := Nat.mod_lt K_m (by omega : 0 < 2 * H)
      have h3 : 2 * H * (K_m / (2 * H) + 1) ≤ 2 * H * (128 * S * A) :=
        Nat.mul_le_mul_left _ hq_le
      linarith
    have hcube : 8 * K_m ^ 3 < 8 * (2 * H * (128 * S * A)) ^ 3 := by
      have hpow : K_m ^ 3 < (2 * H * (128 * S * A)) ^ 3 := Nat.pow_lt_pow_left hKm_lt (by omega)
      omega
    have hbound : 8 * (2 * H * (128 * S * A)) ^ 3 ≤ H ^ 16 * S ^ 12 * A ^ 8 := by
      have hH13 : 2 ^ 13 ≤ H ^ 13 := Nat.pow_le_pow_left hH 13
      have hS9 : 2 ^ 9 ≤ S ^ 9 := Nat.pow_le_pow_left hS 9
      have hA5 : 2 ^ 5 ≤ A ^ 5 := Nat.pow_le_pow_left hA 5
      have hprod : 2 ^ 27 ≤ H ^ 13 * S ^ 9 * A ^ 5 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul hH13 hS9) hA5
        norm_num at this ⊢
        exact this
      have h1 : 8 * (2 * H * (128 * S * A)) ^ 3 = 2 ^ 27 * (H ^ 3 * S ^ 3 * A ^ 3) := by ring
      have h2 : H ^ 16 * S ^ 12 * A ^ 8 = (H ^ 13 * S ^ 9 * A ^ 5) * (H ^ 3 * S ^ 3 * A ^ 3) := by
        ring
      rw [h1, h2]
      exact Nat.mul_le_mul_right _ hprod
    linarith
  have hKm_ge_256 : 256 * H * S * A ≤ K_m := by
    have hq : 128 * S * A ≤ K_m / (2 * H) := by omega
    have := Nat.mul_le_mul_left (2 * H) hq
    have := Nat.mul_div_le K_m (2 * H)
    linarith
  have hLA_ge_div : K_m / (2 * H) ≤ phaseAStageLen H K_m := by
    unfold phaseAStageLen
    exact Nat.div_le_div_left (by omega) (by omega)
  have hLA_ge_128 : 128 * S * A ≤ phaseAStageLen H K_m := by omega
  have hLA_real : (K_m : ℝ) / (4 * (H : ℝ)) ≤ (phaseAStageLen H K_m : ℝ) := by
    have h1 : (K_m : ℝ) / (2 * (H : ℝ)) - 1 < ((K_m / (2 * H) : ℕ) : ℝ) := by
      have hlt : K_m < (2 * H) * (K_m / (2 * H) + 1) := by
        have := Nat.div_add_mod K_m (2 * H)
        have := Nat.mod_lt K_m (by omega : 0 < 2 * H)
        linarith
      have hlt' : (K_m : ℝ) < (2 * (H : ℝ)) * (((K_m / (2 * H) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      have hpos : (0 : ℝ) < 2 * (H : ℝ) := by positivity
      have hdiv : (K_m : ℝ) / (2 * (H : ℝ)) < ((K_m / (2 * H) : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ hpos).mpr (by linarith)
      linarith
    have h2 : ((K_m / (2 * H) : ℕ) : ℝ) ≤ (phaseAStageLen H K_m : ℝ) := by exact_mod_cast hLA_ge_div
    have hKm_r : (4 : ℝ) * (H : ℝ) ≤ (K_m : ℝ) := by
      have h4H : 4 * H ≤ K_m := by
        have hSA : 4 ≤ S * A := by nlinarith
        have hmul : 256 * H * 4 ≤ 256 * H * (S * A) := Nat.mul_le_mul_left _ hSA
        have heq : 256 * H * (S * A) = 256 * H * S * A := by ring
        omega
      exact_mod_cast h4H
    have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    have h3 : (1 : ℝ) ≤ (K_m : ℝ) / (4 * (H : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h4 : (K_m : ℝ) / (2 * (H : ℝ)) = 2 * ((K_m : ℝ) / (4 * (H : ℝ))) := by ring
    linarith
  have hLB_real : (K_m : ℝ) / 2 ≤ (phaseBLen H K_m : ℝ) := by
    unfold phaseBLen phaseATotalLen phaseAStageLen
    have h1 : 2 * ((H - 1) * (K_m / (2 * (H - 1)))) ≤ K_m := by
      have := Nat.mul_div_le K_m (2 * (H - 1))
      linarith
    have h2 : K_m ≤ 2 * (K_m - (H - 1) * (K_m / (2 * (H - 1)))) := by omega
    have h2' : (K_m : ℝ) ≤ 2 * ((K_m - (H - 1) * (K_m / (2 * (H - 1))) : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  have hBA_le : B_A_stage S A ≤ 3 * S * A := by
    unfold B_A_stage
    have hS1 : 2 * (S + 1) ≤ 3 * S := by omega
    calc 2 * (S + 1) * A ≤ (3 * S) * A := Nat.mul_le_mul_right A hS1
      _ = 3 * S * A := by ring
  have h41 : 41 ≤ phaseABlockLen H S A K_m := by
    unfold phaseABlockLen
    apply (Nat.le_div_iff_mul_le (by unfold B_A_stage; positivity)).mpr
    calc 41 * B_A_stage S A ≤ 41 * (3 * S * A) := Nat.mul_le_mul_left 41 hBA_le
      _ = 123 * (S * A) := by ring
      _ ≤ 128 * (S * A) := Nat.mul_le_mul_right _ (by omega)
      _ = 128 * S * A := by ring
      _ ≤ phaseAStageLen H K_m := hLA_ge_128
  have hBB_le : B_B H S A ≤ 3 * H * S * A := by
    unfold B_B
    have hSA : 4 ≤ S * A := by nlinarith
    have hsub : (H - 1) * S * A + S * A = H * S * A := by
      have : H - 1 + 1 = H := by omega
      calc (H - 1) * S * A + S * A = (H - 1 + 1) * (S * A) := by ring
        _ = H * (S * A) := by rw [this]
        _ = H * S * A := by ring
    have h1 : 2 * ((H - 1) * S * A + 1) ≤ 2 * (H * S * A) := by omega
    have h2 : 2 * (H * S * A) ≤ 3 * H * S * A := by
      have : 2 * (H * S * A) ≤ 3 * (H * S * A) := Nat.mul_le_mul_right _ (by omega)
      linarith
    omega
  have hLB_ge : 128 * H * S * A ≤ phaseBLen H K_m := by
    have h1 : (K_m : ℝ) / 2 ≤ (phaseBLen H K_m : ℝ) := hLB_real
    have h2 : K_m ≤ 2 * phaseBLen H K_m := by
      have : (K_m : ℝ) ≤ 2 * (phaseBLen H K_m : ℝ) := by linarith only [h1]
      exact_mod_cast this
    linarith only [hKm_ge_256, h2]
  have h42 : 42 ≤ phaseBBlockLen H S A K_m := by
    unfold phaseBBlockLen
    have hBB_pos : 0 < B_B H S A := by unfold B_B; exact Nat.mul_pos (by omega) (Nat.succ_pos _)
    apply (Nat.le_div_iff_mul_le hBB_pos).mpr
    calc 42 * B_B H S A ≤ 42 * (3 * H * S * A) := Nat.mul_le_mul_left 42 hBB_le
      _ = 126 * (H * S * A) := by ring
      _ ≤ 128 * (H * S * A) := Nat.mul_le_mul_right _ (by omega)
      _ = 128 * H * S * A := by ring
      _ ≤ phaseBLen H K_m := hLB_ge
  exact ⟨hLA_real, hLB_real, h41, h42⟩

-- Recursive invariants on buildEpochsAux:
-- 1. All ratios satisfy Lemma 1.2(b)
-- 2. All exploration epochs (init of list) are >= K1 and strictly increasing
-- 3. Length bound (Lemma 1.2(d))

lemma buildEpochsAux_step_ratios {K H S A : ℕ}
    (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K)
    (R_rem K_m : ℕ) (hKm_lo : R0Low K H S A / H ≤ K_m) (hrem_le : R_rem + K_m ≤ K) :
    let es := K_m :: buildEpochsAux K H S A R_rem K_m
    (∀ i, i + 1 < es.length →
      (es.getD (i + 1) 0 : ℝ) / Real.sqrt (es.getD i 0 : ℝ) ≤ R0 K H S A / D1 H S A ∧
      (es.getD (i + 1) 0 : ℝ) / (es.getD i 0 : ℝ) ≤ R0 K H S A / D2 H S A) ∧
    (∀ i, i + 1 < es.length → R0Low K H S A / H ≤ es.getD i 0) ∧
    (∀ i, i + 2 < es.length → es.getD i 0 < es.getD (i + 1) 0) ∧
    (∀ x ∈ es, 0 < x) := by
  induction R_rem using Nat.strong_induction_on generalizing K_m with
  | h R_rem ih =>
    obtain ⟨_, _, _, _, hK1_2048, _, _⟩ := lemma1_2a hK hH hS hA hnt
    have hKm_pos : 0 < K_m := by omega
    rw [buildEpochsAux]
    dsimp only
    split_ifs with h0 hle hkn
    · simp only [List.length_cons, List.length_nil]
      refine ⟨by intro i hi; omega, by intro i hi; omega, by intro i hi; omega,
              by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hKm_pos⟩
    · have hR_pos : 0 < R_rem := by omega
      have ⟨⟨_, ht1_hi⟩, ⟨_, ht2_hi⟩⟩ := nextEpochLen_bounds (K_m := K_m) hK hH hS hA
      have hkn_le1 : (nextEpochLen K H S A K_m : ℝ) ≤
          R0 K H S A / D1 H S A * Real.sqrt (K_m : ℝ) := by
        unfold nextEpochLen; rw [Nat.cast_min]; exact le_trans (min_le_left _ _) ht1_hi
      have hkn_le2 : (nextEpochLen K H S A K_m : ℝ) ≤
          R0 K H S A / D2 H S A * (K_m : ℝ) := by
        unfold nextEpochLen; rw [Nat.cast_min]; exact le_trans (min_le_right _ _) ht2_hi
      have hR_le : (R_rem : ℝ) ≤ (nextEpochLen K H S A K_m : ℝ) := by exact_mod_cast hle
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        constructor
        · rw [div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hKm_pos))]
          linarith
        · rw [div_le_iff₀ (by exact_mod_cast hKm_pos : (0 : ℝ) < K_m)]
          linarith
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa using hKm_lo
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        omega
      · intro x hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> omega
    · exfalso
      have hgt : K_m < nextEpochLen K H S A K_m :=
        nextEpochLen_gt_self hK hH hS hA hnt hKm_lo hrem_le (by omega)
      omega
    · have hgt : K_m < nextEpochLen K H S A K_m :=
        nextEpochLen_gt_self hK hH hS hA hnt hKm_lo hrem_le (by omega)
      set K_next := nextEpochLen K H S A K_m
      have hlt_rem : R_rem - K_next < R_rem := by omega
      have hrem_le' : (R_rem - K_next) + K_next ≤ K := by omega
      obtain ⟨hRat, hLo, hInc, hPos⟩ := ih (R_rem - K_next) hlt_rem K_next (by omega) hrem_le'
      have ⟨⟨_, ht1_hi⟩, ⟨_, ht2_hi⟩⟩ := nextEpochLen_bounds (K_m := K_m) hK hH hS hA
      have hkn_le1 : (K_next : ℝ) ≤ R0 K H S A / D1 H S A * Real.sqrt (K_m : ℝ) := by
        unfold K_next nextEpochLen; rw [Nat.cast_min]; exact le_trans (min_le_left _ _) ht1_hi
      have hkn_le2 : (K_next : ℝ) ≤ R0 K H S A / D2 H S A * (K_m : ℝ) := by
        unfold K_next nextEpochLen; rw [Nat.cast_min]; exact le_trans (min_le_right _ _) ht2_hi
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          constructor
          · rw [div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hKm_pos))]
            exact hkn_le1
          · rw [div_le_iff₀ (by exact_mod_cast hKm_pos : (0 : ℝ) < K_m)]
            exact hkn_le2
        | succ i' =>
          simp only [List.getD_cons_succ]
          simp only [List.length_cons] at hi
          exact hRat i' (by simp only [List.length_cons]; omega)
      · intro i hi
        cases i with
        | zero => simpa using hKm_lo
        | succ i' =>
          simp only [List.getD_cons_succ]
          simp only [List.length_cons] at hi
          exact hLo i' (by simp only [List.length_cons]; omega)
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          exact hgt
        | succ i' =>
          simp only [List.getD_cons_succ]
          simp only [List.length_cons] at hi
          exact hInc i' (by simp only [List.length_cons]; omega)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hKm_pos
        · exact hPos x hx'

-- Phase 2 step bound on length of buildEpochsAux when K_m >= Kstar.
lemma buildEpochsAux_phase2_len {K H S A : ℕ}
    (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K) :
    ∀ (R_rem K_m : ℕ),
      R0Low K H S A / H ≤ K_m → Kstar H S A ≤ K_m → R_rem + K_m ≤ K →
      ∀ (r : ℕ),
        Real.log ((K_m : ℝ) / (K : ℝ)) ≥
          -((2 : ℝ)⁻¹ ^ r) * ((1 : ℝ) / 2 * Real.log (K : ℝ)) +
          2 * (1 - (2 : ℝ)⁻¹ ^ r) * Real.log ((3 : ℝ) / 4) →
        (buildEpochsAux K H S A R_rem K_m).length ≤
          (ceilLog2Real (Real.log (K : ℝ) / Real.log 2) - r) + 3 := by
  intro R_rem
  induction R_rem using Nat.strong_induction_on with
  | h R_rem ih =>
    intro K_m hKm_lo hKm_star hrem_le r hlog
    obtain ⟨_, _, hK_4096, _, hK1_2048, _, _⟩ := lemma1_2a hK hH hS hA hnt
    set rStar := ceilLog2Real (Real.log (K : ℝ) / Real.log 2)
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hKm_pos : (0 : ℝ) < K_m := by exact_mod_cast (by omega : 0 < K_m)
    -- Helper: if 3 * K_m > K, then at most 2 more entries in buildEpochsAux.
    have hlarge_case : K < 3 * K_m → (buildEpochsAux K H S A R_rem K_m).length ≤ 2 := by
      intro h3Km
      rw [buildEpochsAux]
      dsimp only
      split_ifs with h0 hle hkn
      · simp
      · simp
      · simp
      · simp only [List.length_cons]
        set K_next := nextEpochLen K H S A K_m
        have hgt : K_m < K_next := nextEpochLen_gt_self hK hH hS hA hnt hKm_lo hrem_le (by omega)
        -- Now R_rem - K_next <= K - K_m - K_next < K / 3 < K_next < nextEpochLen K_next.
        have hrem2_lt : R_rem - K_next < K_next := by omega
        rw [buildEpochsAux]
        dsimp only
        split_ifs with h0' hle' hkn'
        · simp
        · simp
        · simp
        · exfalso
          have hrem2_le : (R_rem - K_next) + K_next ≤ K := by omega
          have hgt2 : K_next < nextEpochLen K H S A K_next :=
            nextEpochLen_gt_self hK hH hS hA hnt (by omega) hrem2_le (by omega)
          omega
    by_cases hr : rStar ≤ r
    · -- At r >= rStar, log(K_m / K) > log(1/3), so 3 * K_m > K.
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
      have h2r_ge : Real.log (K : ℝ) / Real.log 2 ≤ (2 : ℝ) ^ r := by
        have h1 : Real.log (K : ℝ) / Real.log 2 ≤ (2 : ℝ) ^ rStar := by
          have hlog_ge : Real.log (Real.log (K : ℝ) / Real.log 2) ≤ (rStar : ℝ) * Real.log 2 := by
            have := Nat.le_ceil (Real.log (Real.log (K : ℝ) / Real.log 2) / Real.log 2)
            exact (div_le_iff₀ hlog2_pos).mp this
          have hpos_arg : 0 < Real.log (K : ℝ) / Real.log 2 := div_pos hlogK_pos hlog2_pos
          rw [← Real.exp_log hpos_arg, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ rStar)]
          apply Real.exp_le_exp.mpr
          rw [Real.log_pow]
          exact hlog_ge
        have h2 : (2 : ℝ) ^ rStar ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
        linarith
      have hinv_le : (2 : ℝ)⁻¹ ^ r * Real.log (K : ℝ) ≤ Real.log 2 := by
        rw [inv_pow, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
        have := (div_le_iff₀ hlog2_pos).mp h2r_ge
        linarith
      have hlog34_neg : Real.log ((3 : ℝ) / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ r := by positivity
      have hterm2 : 2 * Real.log ((3 : ℝ) / 4) ≤ 2 * (1 - (2 : ℝ)⁻¹ ^ r) * Real.log ((3 : ℝ) / 4) := by
        nlinarith
      have hcomb : Real.log (1 / 3 : ℝ) < Real.log ((K_m : ℝ) / (K : ℝ)) := by
        have h1 : -(1 / 2 : ℝ) * Real.log 2 + 2 * Real.log ((3 : ℝ) / 4) ≤
            Real.log ((K_m : ℝ) / (K : ℝ)) := by linarith
        have h2 : Real.log (1 / 3 : ℝ) < -(1 / 2 : ℝ) * Real.log 2 + 2 * Real.log ((3 : ℝ) / 4) := by
          have hlogA : -(1 / 2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
            (Real.log_rpow (by norm_num : (0 : ℝ) < 2) _).symm
          have hlogB : 2 * Real.log ((3 : ℝ) / 4) = Real.log (((3 : ℝ) / 4) ^ (2 : ℕ)) := by
            rw [Real.log_pow]; norm_num
          rw [hlogA, hlogB, ← Real.log_mul (by positivity) (by positivity)]
          apply Real.log_lt_log (by norm_num)
          have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((3 : ℝ) / 4) ^ 2) ^ 2 =
              (2 : ℝ)⁻¹ * (81 / 256 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
            norm_num
          have hpos_r : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((3 : ℝ) / 4) ^ 2 := by positivity
          nlinarith
        linarith
      have h3Km_r : (1 / 3 : ℝ) < (K_m : ℝ) / (K : ℝ) :=
        (Real.log_lt_log_iff (by norm_num) (div_pos hKm_pos hK_pos)).mp hcomb
      have h3Km : K < 3 * K_m := by
        have h1 : (K : ℝ) < 3 * (K_m : ℝ) := by
          have := (lt_div_iff₀ hK_pos).mp h3Km_r
          linarith
        exact_mod_cast h1
      have := hlarge_case h3Km
      omega
    · -- Step case r < rStar.
      rw [buildEpochsAux]
      dsimp only
      split_ifs with h0 hle hkn
      · simp
      · simp
      · simp
      · simp only [List.length_cons]
        set K_next := nextEpochLen K H S A K_m
        have hgt : K_m < K_next := nextEpochLen_gt_self hK hH hS hA hnt hKm_lo hrem_le (by omega)
        have hkn_bound := nextEpochLen_phase2_bound hK hH hS hA hnt hKm_lo hKm_star
        have hnext_ratio : (3 : ℝ) / 4 * Real.sqrt ((K_m : ℝ) / (K : ℝ)) ≤ (K_next : ℝ) / (K : ℝ) := by
          rw [le_div_iff₀ hK_pos]
          have h1 : Real.sqrt ((K_m : ℝ) / (K : ℝ)) * (K : ℝ) = Real.sqrt ((K : ℝ) * (K_m : ℝ)) := by
            have hKeq : (K : ℝ) = Real.sqrt ((K : ℝ) ^ 2) := (Real.sqrt_sq (le_of_lt hK_pos)).symm
            calc Real.sqrt ((K_m : ℝ) / (K : ℝ)) * (K : ℝ)
                = Real.sqrt ((K_m : ℝ) / (K : ℝ)) * Real.sqrt ((K : ℝ) ^ 2) := by rw [← hKeq]
              _ = Real.sqrt (((K_m : ℝ) / (K : ℝ)) * (K : ℝ) ^ 2) :=
                  (Real.sqrt_mul (by positivity) _).symm
              _ = Real.sqrt ((K : ℝ) * (K_m : ℝ)) := by congr 1; field_simp
          linarith
        have hlog_next : Real.log ((K_next : ℝ) / (K : ℝ)) ≥
            -((2 : ℝ)⁻¹ ^ (r + 1)) * ((1 : ℝ) / 2 * Real.log (K : ℝ)) +
            2 * (1 - (2 : ℝ)⁻¹ ^ (r + 1)) * Real.log ((3 : ℝ) / 4) := by
          have h1 : Real.log ((3 : ℝ) / 4 * Real.sqrt ((K_m : ℝ) / (K : ℝ))) ≤
              Real.log ((K_next : ℝ) / (K : ℝ)) :=
            Real.log_le_log (by positivity) hnext_ratio
          rw [Real.log_mul (by norm_num) (by positivity),
              Real.log_sqrt (by positivity)] at h1
          have hpow : (2 : ℝ)⁻¹ ^ (r + 1) = (2 : ℝ)⁻¹ ^ r / 2 := by ring
          have hlog_half : Real.log ((K_m : ℝ) / (K : ℝ)) / 2 ≥
              -((2 : ℝ)⁻¹ ^ r / 2) * ((1 : ℝ) / 2 * Real.log (K : ℝ)) +
              (1 - (2 : ℝ)⁻¹ ^ r) * Real.log ((3 : ℝ) / 4) := by linarith
          have h34 : Real.log ((3 : ℝ) / 4) + (1 - (2 : ℝ)⁻¹ ^ r) * Real.log ((3 : ℝ) / 4) =
              2 * (1 - (2 : ℝ)⁻¹ ^ r / 2) * Real.log ((3 : ℝ) / 4) := by ring
          rw [hpow]
          linarith
        have hsub := ih (R_rem - K_next) (by omega) K_next (by omega) (by omega) (by omega)
          (r + 1) hlog_next
        omega

-- Phase 1 step bound: at most 6 steps before K_m >= Kstar.
lemma buildEpochsAux_phase1_len {K H S A : ℕ}
    (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K) :
    ∀ (steps : ℕ) (R_rem K_m : ℕ),
      steps ≤ 6 →
      R0Low K H S A / H ≤ K_m →
      R_rem + K_m ≤ K →
      ((R0Low K H S A / H : ℕ) : ℝ) * ((1 : ℝ) / 2 * (R0 K H S A / D2 H S A)) ^ steps ≤ (K_m : ℝ) →
      (buildEpochsAux K H S A R_rem K_m).length ≤
        (6 - steps) + ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 3 := by
  intro steps R_rem
  induction R_rem using Nat.strong_induction_on generalizing steps with
  | h R_rem ih =>
    intro K_m hsteps hKm_lo hrem_le hgrowth
    obtain ⟨_, _, _, h8K1, hK1_2048, _, hK1_sqrt⟩ := lemma1_2a hK hH hS hA hnt
    by_cases hstar : Kstar H S A ≤ K_m
    · -- Already in Phase 2!
      have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      have hlog0 : Real.log ((K_m : ℝ) / (K : ℝ)) ≥
          -((2 : ℝ)⁻¹ ^ 0) * ((1 : ℝ) / 2 * Real.log (K : ℝ)) +
          2 * (1 - (2 : ℝ)⁻¹ ^ 0) * Real.log ((3 : ℝ) / 4) := by
        have hrhs : -((2 : ℝ)⁻¹ ^ 0) * ((1 : ℝ) / 2 * Real.log (K : ℝ)) +
            2 * (1 - (2 : ℝ)⁻¹ ^ 0) * Real.log ((3 : ℝ) / 4) =
            -(1 / 2 : ℝ) * Real.log (K : ℝ) := by ring
        rw [hrhs]
        have h1 : (K : ℝ) ^ (-(1 / 2 : ℝ)) < (K_m : ℝ) / (K : ℝ) := by
          have hKm_sqrt : Real.sqrt (K : ℝ) < (K_m : ℝ) := by
            have : ((R0Low K H S A / H : ℕ) : ℝ) ≤ (K_m : ℝ) := by exact_mod_cast hKm_lo
            linarith
          rw [lt_div_iff₀ hK_pos]
          have hpow : (K : ℝ) ^ (-(1 / 2 : ℝ)) * (K : ℝ) = Real.sqrt (K : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            conv_rhs => rw [show (1 / 2 : ℝ) = -(1 / 2 : ℝ) + 1 by norm_num]
            rw [Real.rpow_add hK_pos, Real.rpow_one]
          linarith
        have h2 := Real.log_lt_log (by positivity) h1
        rw [Real.log_rpow hK_pos] at h2
        linarith
      have hlen := buildEpochsAux_phase2_len hK hH hS hA hnt R_rem K_m hKm_lo hstar hrem_le 0 hlog0
      omega
    · push_neg at hstar
      -- Impossible when steps = 6: show K_m > Kstar when steps = 6!
      by_cases hs6 : steps = 6
      · exfalso
        subst hs6
        have ⟨_, hrho_cube⟩ := rho_lower_bound hK hH hS hA hnt
        have hrho_nn : 0 ≤ R0 K H S A / D2 H S A := by
          have hR0 : 0 ≤ R0 K H S A := by have := R0_ge_1217 hK hH hS hA; linarith
          unfold D2 D2Nat; positivity
        have hpow6 : (H : ℝ) ^ 2 * (A : ℝ) ^ 4 < ((1 : ℝ) / 2 * (R0 K H S A / D2 H S A)) ^ 6 := by
          have hsq : ((H : ℝ) * (S : ℝ) ^ 3 * (A : ℝ) ^ 2) ^ 2 <
              ((R0 K H S A / D2 H S A) ^ 3) ^ 2 :=
            pow_lt_pow_left₀ hrho_cube (by positivity) (by omega)
          have hS6 : (64 : ℝ) ≤ (S : ℝ) ^ 6 := by
            have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
            have := pow_le_pow_left₀ (by norm_num) hS' 6
            linarith
          have h1 : (64 : ℝ) * ((H : ℝ) ^ 2 * (A : ℝ) ^ 4) ≤
              ((H : ℝ) * (S : ℝ) ^ 3 * (A : ℝ) ^ 2) ^ 2 := by
            have heq : ((H : ℝ) * (S : ℝ) ^ 3 * (A : ℝ) ^ 2) ^ 2 =
                (S : ℝ) ^ 6 * ((H : ℝ) ^ 2 * (A : ℝ) ^ 4) := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right hS6 (by positivity)
          have h2 : ((1 : ℝ) / 2 * (R0 K H S A / D2 H S A)) ^ 6 =
              ((R0 K H S A / D2 H S A) ^ 3) ^ 2 / 64 := by ring
          linarith
        have hKm_cube : (Kstar H S A : ℝ) ^ 3 < (K_m : ℝ) ^ 3 := by
          have h1 : ((R0Low K H S A / H : ℕ) : ℝ) ^ 3 *
              (((1 : ℝ) / 2 * (R0 K H S A / D2 H S A)) ^ 6) ^ 3 ≤ (K_m : ℝ) ^ 3 := by
            have := pow_le_pow_left₀ (by positivity) hgrowth 3
            rw [mul_pow] at this
            exact this
          have h2 : ((H : ℝ) ^ 2 * (A : ℝ) ^ 4) ^ 3 <
              (((1 : ℝ) / 2 * (R0 K H S A / D2 H S A)) ^ 6) ^ 3 :=
            pow_lt_pow_left₀ hpow6 (by positivity) (by omega)
          have h3 : (H : ℝ) ^ 16 * (S : ℝ) ^ 12 * (A : ℝ) ^ 8 / 8 <
              ((R0Low K H S A / H : ℕ) : ℝ) ^ 3 := by
            have h8K1' : (H : ℝ) ^ 16 * (S : ℝ) ^ 12 * (A : ℝ) ^ 8 <
                8 * ((R0Low K H S A / H : ℕ) : ℝ) ^ 3 := by exact_mod_cast h8K1
            linarith
          have h4 : (Kstar H S A : ℝ) ^ 3 ≤
              (H : ℝ) ^ 16 * (S : ℝ) ^ 12 * (A : ℝ) ^ 8 / 8 * ((H : ℝ) ^ 2 * (A : ℝ) ^ 4) ^ 3 := by
            unfold Kstar
            push_cast
            have hH' : (2 : ℝ) ≤ H := by exact_mod_cast hH
            have hA' : (2 : ℝ) ≤ A := by exact_mod_cast hA
            have hA11 : (2048 : ℝ) ≤ (A : ℝ) ^ 11 := by
              have := pow_le_pow_left₀ (by norm_num) hA' 11
              linarith
            have hHA : (8 : ℝ) ≤ (H : ℝ) * (A : ℝ) ^ 11 := by nlinarith
            have hpos : (0 : ℝ) ≤ (H : ℝ) ^ 21 * (S : ℝ) ^ 12 * (A : ℝ) ^ 9 := by positivity
            have hmul : 8 * ((H : ℝ) ^ 21 * (S : ℝ) ^ 12 * (A : ℝ) ^ 9) ≤
                ((H : ℝ) * (A : ℝ) ^ 11) * ((H : ℝ) ^ 21 * (S : ℝ) ^ 12 * (A : ℝ) ^ 9) :=
              mul_le_mul_of_nonneg_right hHA hpos
            have heq1 : ((H : ℝ) ^ 7 * (S : ℝ) ^ 4 * (A : ℝ) ^ 3) ^ 3 =
                (H : ℝ) ^ 21 * (S : ℝ) ^ 12 * (A : ℝ) ^ 9 := by ring
            have heq2 : (H : ℝ) ^ 16 * (S : ℝ) ^ 12 * (A : ℝ) ^ 8 / 8 *
                ((H : ℝ) ^ 2 * (A : ℝ) ^ 4) ^ 3 =
                ((H : ℝ) * (A : ℝ) ^ 11) * ((H : ℝ) ^ 21 * (S : ℝ) ^ 12 * (A : ℝ) ^ 9) / 8 := by ring
            rw [heq1, heq2]
            linarith
          have hK1_pos : (0 : ℝ) < ((R0Low K H S A / H : ℕ) : ℝ) ^ 3 := by
            have : (0 : ℝ) < ((R0Low K H S A / H : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < R0Low K H S A / H)
            positivity
          have hprod_lt : (H : ℝ) ^ 16 * (S : ℝ) ^ 12 * (A : ℝ) ^ 8 / 8 *
              ((H : ℝ) ^ 2 * (A : ℝ) ^ 4) ^ 3 <
              ((R0Low K H S A / H : ℕ) : ℝ) ^ 3 *
              (((1 : ℝ) / 2 * (R0 K H S A / D2 H S A)) ^ 6) ^ 3 := by
            have hA := mul_lt_mul_of_pos_right h3 (by positivity : (0 : ℝ) < ((H : ℝ) ^ 2 * (A : ℝ) ^ 4) ^ 3)
            have hB := mul_lt_mul_of_pos_left h2 hK1_pos
            linarith
          linarith
        have hKm_lt_r : (K_m : ℝ) < (Kstar H S A : ℝ) := by exact_mod_cast hstar
        have := pow_lt_pow_left₀ hKm_lt_r (Nat.cast_nonneg K_m) (by omega : 3 ≠ 0)
        linarith
      · -- Step case steps < 6.
        rw [buildEpochsAux]
        dsimp only
        split_ifs with h0 hle hkn
        · simp
        · simp
        · simp
        · simp only [List.length_cons]
          set K_next := nextEpochLen K H S A K_m
          have hgt : K_m < K_next := nextEpochLen_gt_self hK hH hS hA hnt hKm_lo hrem_le (by omega)
          have ⟨hkn_p1, _⟩ := nextEpochLen_phase1_bound hK hH hS hA hnt (by omega) hstar
          have hgrowth' : ((R0Low K H S A / H : ℕ) : ℝ) *
              ((1 : ℝ) / 2 * (R0 K H S A / D2 H S A)) ^ (steps + 1) ≤ (K_next : ℝ) := by
            have hfac_nn : 0 ≤ (1 : ℝ) / 2 * (R0 K H S A / D2 H S A) := by
              have hR0 : 0 ≤ R0 K H S A := by have := R0_ge_1217 hK hH hS hA; linarith
              unfold D2 D2Nat; positivity
            calc ((R0Low K H S A / H : ℕ) : ℝ) *
                ((1 : ℝ) / 2 * (R0 K H S A / D2 H S A)) ^ (steps + 1)
                = ((1 : ℝ) / 2 * (R0 K H S A / D2 H S A)) *
                  (((R0Low K H S A / H : ℕ) : ℝ) *
                    ((1 : ℝ) / 2 * (R0 K H S A / D2 H S A)) ^ steps) := by ring
              _ ≤ ((1 : ℝ) / 2 * (R0 K H S A / D2 H S A)) * (K_m : ℝ) :=
                mul_le_mul_of_nonneg_left hgrowth hfac_nn
              _ ≤ (K_next : ℝ) := by linarith
          have hsub := ih (R_rem - K_next) (by omega) (steps + 1) K_next (by omega)
            (by omega) (by omega) hgrowth'
          omega

-- Lemma 1.3 arithmetic bound: (ceil(log2(log2 K)) + 9) * 6 <= 66 * (1 + ln(ln T)).
lemma switch_constant_bound {K H : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) :
    ((ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9 : ℕ) : ℝ) * 6 ≤
    66 * (1 + Real.log (Real.log ((K * H : ℕ) : ℝ))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo : (693 : ℝ) / 1000 < Real.log 2 := log_two_gt_0693
  have hlog2_hi : Real.log 2 < (694 : ℝ) / 1000 := log_two_lt_0694
  have hKH : (4 : ℝ) ≤ ((K * H : ℕ) : ℝ) := by
    have : 4 ≤ K * H := by nlinarith
    exact_mod_cast this
  have hlogT_ge : 2 * Real.log 2 ≤ Real.log ((K * H : ℕ) : ℝ) := by
    have h1 : Real.log 4 ≤ Real.log ((K * H : ℕ) : ℝ) := Real.log_le_log (by norm_num) hKH
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlogT_gt1 : 1 < Real.log ((K * H : ℕ) : ℝ) := by linarith
  have hu_pos : 0 < Real.log (Real.log ((K * H : ℕ) : ℝ)) := Real.log_pos hlogT_gt1
  have hK_le_T : (K : ℝ) ≤ ((K * H : ℕ) : ℝ) := by
    have : K ≤ K * H := Nat.le_mul_of_pos_right K (by omega)
    exact_mod_cast this
  have hlogK_le : Real.log (K : ℝ) ≤ Real.log ((K * H : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < K)) hK_le_T
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have harg_ge1 : 1 ≤ Real.log (K : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hK)
  have hceil_lt : (ceilLog2Real (Real.log (K : ℝ) / Real.log 2) : ℝ) <
      Real.log (Real.log (K : ℝ) / Real.log 2) / Real.log 2 + 1 := by
    unfold ceilLog2Real
    have hnn : 0 ≤ Real.log (Real.log (K : ℝ) / Real.log 2) / Real.log 2 := by
      apply div_nonneg (Real.log_nonneg harg_ge1) (le_of_lt hlog2_pos)
    exact Nat.ceil_lt_add_one hnn
  have hlog_div : Real.log (Real.log (K : ℝ) / Real.log 2) ≤
      Real.log (Real.log ((K * H : ℕ) : ℝ)) - Real.log (Real.log 2) := by
    rw [Real.log_div (ne_of_gt hlogK_pos) (ne_of_gt hlog2_pos)]
    have := Real.log_le_log hlogK_pos hlogK_le
    linarith
  have hneg_log_log2 : -Real.log (Real.log 2) < (45 : ℝ) / 100 := by
    have h1 : -Real.log (Real.log 2) = Real.log ((Real.log 2)⁻¹) := (Real.log_inv _).symm
    rw [h1]
    have h2 : Real.log ((Real.log 2)⁻¹) ≤ (Real.log 2)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hlog2_pos)
    have h3 : (Real.log 2)⁻¹ < (1000 : ℝ) / 693 := by
      rw [inv_lt_comm₀ hlog2_pos (by norm_num)]
      norm_num
      exact hlog2_lo
    linarith
  have h2 : (Real.log (Real.log ((K * H : ℕ) : ℝ)) + (45 : ℝ) / 100) / ((693 : ℝ) / 1000) =
      (1000 : ℝ) / 693 * Real.log (Real.log ((K * H : ℕ) : ℝ)) + 450 / 693 := by ring
  have hdiv_bound : Real.log (Real.log (K : ℝ) / Real.log 2) / Real.log 2 <
      (145 : ℝ) / 100 * Real.log (Real.log ((K * H : ℕ) : ℝ)) + (65 : ℝ) / 100 := by
    have hnum_le : Real.log (Real.log (K : ℝ) / Real.log 2) <
        Real.log (Real.log ((K * H : ℕ) : ℝ)) + (45 : ℝ) / 100 := by linarith
    have h1 : Real.log (Real.log (K : ℝ) / Real.log 2) / Real.log 2 <
        (Real.log (Real.log ((K * H : ℕ) : ℝ)) + (45 : ℝ) / 100) / ((693 : ℝ) / 1000) := by
      have ha : Real.log (Real.log (K : ℝ) / Real.log 2) / Real.log 2 <
          (Real.log (Real.log ((K * H : ℕ) : ℝ)) + (45 : ℝ) / 100) / Real.log 2 :=
        div_lt_div_of_pos_right hnum_le hlog2_pos
      have hb : (Real.log (Real.log ((K * H : ℕ) : ℝ)) + (45 : ℝ) / 100) / Real.log 2 ≤
          (Real.log (Real.log ((K * H : ℕ) : ℝ)) + (45 : ℝ) / 100) / ((693 : ℝ) / 1000) :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (le_of_lt hlog2_lo)
      linarith
    linarith
  have hcast : ((ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9 : ℕ) : ℝ) =
      (ceilLog2Real (Real.log (K : ℝ) / Real.log 2) : ℝ) + 9 := by push_cast; ring
  rw [hcast]
  linarith

lemma B_ep_le_6HSA {H S A : ℕ} (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A) :
    B_ep H S A ≤ 6 * H * S * A := by
  unfold B_ep B_A B_A_stage B_B
  have h1 : (H - 1) * (2 * (S + 1) * A) ≤ 3 * H * S * A := by
    have hH1 : H - 1 ≤ H := Nat.sub_le H 1
    have hS1 : 2 * (S + 1) ≤ 3 * S := by omega
    calc (H - 1) * (2 * (S + 1) * A) = (H - 1) * (2 * (S + 1)) * A := by ring
      _ ≤ H * (3 * S) * A := Nat.mul_le_mul_right A (Nat.mul_le_mul hH1 hS1)
      _ = 3 * H * S * A := by ring
  have h2 : 2 * ((H - 1) * S * A + 1) ≤ 2 * H * S * A := by
    have hSA : 4 ≤ S * A := by nlinarith
    have hsub : (H - 1) * S * A + S * A = H * S * A := by
      have : H - 1 + 1 = H := by omega
      calc (H - 1) * S * A + S * A = (H - 1 + 1) * (S * A) := by ring
        _ = H * (S * A) := by rw [this]
        _ = H * S * A := by ring
    linarith
  have h3 : 3 * H * S * A + 2 * H * S * A ≤ 6 * H * S * A := by
    have : 5 * (H * S * A) ≤ 6 * (H * S * A) := Nat.mul_le_mul_right _ (by omega)
    linarith
  linarith

-- Complete Lemma 1 bundled theorem.
theorem lemma1_schedule_guarantees {K H S A : ℕ}
    (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A) :
    let epochs := buildEpochs K H S A
    let M := epochs.length
    let U := preScheduledBoundaries K H S A
    epochs.sum = K ∧
    1 ≤ M ∧
    U ⊆ Finset.Icc 2 K ∧
    (H * K ≤ R0Low K H S A + 2 →
      M = 1 ∧ (H : ℝ) * (K : ℝ) ≤ 2 * R0 K H S A ∧ U = ∅) ∧
    (R0Low K H S A + 2 < H * K →
      (H : ℝ) * (epochs.getD 0 0 : ℝ) ≤ R0 K H S A ∧
      (∀ m, m + 1 < M →
        (epochs.getD (m + 1) 0 : ℝ) / Real.sqrt (epochs.getD m 0 : ℝ) ≤ R0 K H S A / D1 H S A ∧
        (epochs.getD (m + 1) 0 : ℝ) / (epochs.getD m 0 : ℝ) ≤ R0 K H S A / D2 H S A) ∧
      (∀ m, m + 1 < M →
        let Km := epochs.getD m 0
        R0Low K H S A / H ≤ Km ∧
        (Km : ℝ) / (4 * (H : ℝ)) ≤ (phaseAStageLen H Km : ℝ) ∧
        (Km : ℝ) / 2 ≤ (phaseBLen H Km : ℝ) ∧
        41 ≤ phaseABlockLen H S A Km ∧
        42 ≤ phaseBBlockLen H S A Km) ∧
      M ≤ ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 10) ∧
    U.card ≤ (ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9) * (6 * H * S * A) ∧
    (U.card : ℝ) ≤ 66 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
      (1 + Real.log (Real.log ((K * H : ℕ) : ℝ))) := by
  have hsum : (buildEpochs K H S A).sum = K := buildEpochs_sum hH
  have hne : buildEpochs K H S A ≠ [] := buildEpochs_ne_nil K H S A
  have hM1 : 1 ≤ (buildEpochs K H S A).length := List.length_pos_of_ne_nil hne
  -- Trivial regime
  have htriv_imp : H * K ≤ R0Low K H S A + 2 →
      (buildEpochs K H S A).length = 1 ∧
      (H : ℝ) * (K : ℝ) ≤ 2 * R0 K H S A ∧
      preScheduledBoundaries K H S A = ∅ := by
    intro htriv
    have heq : buildEpochs K H S A = [K] := by unfold buildEpochs; rw [if_pos htriv]
    refine ⟨by simp [heq], ?_, ?_⟩
    · have ⟨_, hup⟩ := R0Low_bounds K H S A
      have h1217 := R0_ge_1217 hK hH hS hA
      have htriv' : (H : ℝ) * (K : ℝ) ≤ (R0Low K H S A : ℝ) + 2 := by exact_mod_cast htriv
      linarith
    · unfold preScheduledBoundaries scheduleBlockLengths
      rw [heq]
      simp [scheduleBlockLengthsAux, blockStartsAux]
  -- Nontrivial regime
  have hnt_imp : R0Low K H S A + 2 < H * K →
      (H : ℝ) * ((buildEpochs K H S A).getD 0 0 : ℝ) ≤ R0 K H S A ∧
      (∀ m, m + 1 < (buildEpochs K H S A).length →
        ((buildEpochs K H S A).getD (m + 1) 0 : ℝ) /
          Real.sqrt ((buildEpochs K H S A).getD m 0 : ℝ) ≤ R0 K H S A / D1 H S A ∧
        ((buildEpochs K H S A).getD (m + 1) 0 : ℝ) /
          ((buildEpochs K H S A).getD m 0 : ℝ) ≤ R0 K H S A / D2 H S A) ∧
      (∀ m, m + 1 < (buildEpochs K H S A).length →
        let Km := (buildEpochs K H S A).getD m 0
        R0Low K H S A / H ≤ Km ∧
        (Km : ℝ) / (4 * (H : ℝ)) ≤ (phaseAStageLen H Km : ℝ) ∧
        (Km : ℝ) / 2 ≤ (phaseBLen H Km : ℝ) ∧
        41 ≤ phaseABlockLen H S A Km ∧
        42 ≤ phaseBBlockLen H S A Km) ∧
      (buildEpochs K H S A).length ≤ ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 10 := by
    intro hnt
    obtain ⟨_, _, _, _, hK1_2048, hK1_lt_K, _⟩ := lemma1_2a hK hH hS hA hnt
    have heq : buildEpochs K H S A =
        (R0Low K H S A / H) :: buildEpochsAux K H S A (K - R0Low K H S A / H) (R0Low K H S A / H) := by
      unfold buildEpochs; rw [if_neg (by omega)]
    rw [heq]
    have hrem_le : (K - R0Low K H S A / H) + (R0Low K H S A / H) ≤ K := by omega
    obtain ⟨hRat, hLo, _, _⟩ :=
      buildEpochsAux_step_ratios hK hH hS hA hnt (K - R0Low K H S A / H) (R0Low K H S A / H)
        (le_refl _) hrem_le
    refine ⟨?_, hRat, ?_, ?_⟩
    · simp only [List.getD_cons_zero]
      have hmul : H * (R0Low K H S A / H) ≤ R0Low K H S A := Nat.mul_div_le _ _
      have hmul' : (H : ℝ) * ((R0Low K H S A / H : ℕ) : ℝ) ≤ (R0Low K H S A : ℝ) := by
        exact_mod_cast hmul
      have ⟨_, hup⟩ := R0Low_bounds K H S A
      linarith
    · intro m hm
      have hge := hLo m hm
      obtain ⟨hLA, hLB, h41, h42⟩ := explore_epoch_sizes hK hH hS hA hnt hge
      exact ⟨hge, hLA, hLB, h41, h42⟩
    · simp only [List.length_cons]
      have hlen := buildEpochsAux_phase1_len hK hH hS hA hnt 0 (K - R0Low K H S A / H)
        (R0Low K H S A / H) (by omega) (le_refl _) hrem_le (by simp)
      omega
  -- Subset U ⊆ Icc 2 K
  have hU_sub : preScheduledBoundaries K H S A ⊆ Finset.Icc 2 K := by
    intro u hu
    unfold preScheduledBoundaries at hu
    rw [List.mem_toFinset] at hu
    have hpos : ∀ x ∈ scheduleBlockLengths K H S A, 0 < x := by
      by_cases htriv : H * K ≤ R0Low K H S A + 2
      · have heq : buildEpochs K H S A = [K] := by unfold buildEpochs; rw [if_pos htriv]
        unfold scheduleBlockLengths
        rw [heq]
        simp only [scheduleBlockLengthsAux, List.mem_singleton]
        intro x hx; subst hx; omega
      · push_neg at htriv
        obtain ⟨_, _, _, _, hK1_2048, hK1_lt_K, _⟩ := lemma1_2a hK hH hS hA htriv
        have heq : buildEpochs K H S A =
            (R0Low K H S A / H) ::
              buildEpochsAux K H S A (K - R0Low K H S A / H) (R0Low K H S A / H) := by
          unfold buildEpochs; rw [if_neg (by omega)]
        obtain ⟨_, hLo, _, hPos⟩ :=
          buildEpochsAux_step_ratios hK hH hS hA htriv (K - R0Low K H S A / H) (R0Low K H S A / H)
            (le_refl _) (by omega)
        have haux : ∀ es : List ℕ,
            (∀ i, i + 1 < es.length → R0Low K H S A / H ≤ es.getD i 0) →
            (∀ x ∈ es, 0 < x) →
            ∀ x ∈ scheduleBlockLengthsAux H S A es, 0 < x := by
          intro es
          induction es with
          | nil => simp [scheduleBlockLengthsAux]
          | cons a rest ih =>
            intro hlo hpos_es
            cases rest with
            | nil =>
              simp only [scheduleBlockLengthsAux, List.mem_singleton]
              intro x hx; subst hx; exact hpos_es x (by simp)
            | cons b tail =>
              simp only [scheduleBlockLengthsAux, List.mem_append]
              intro x hx
              rcases hx with hx1 | hx2
              · have ha_ge : R0Low K H S A / H ≤ a := by
                  have := hlo 0 (by simp only [List.length_cons]; omega)
                  simpa using this
                obtain ⟨_, _, h41, h42⟩ := explore_epoch_sizes hK hH hS hA htriv ha_ge
                unfold exploreEpochBlockLengths at hx1
                simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at hx1
                rcases hx1 with ⟨s, ⟨_, rfl⟩, hs⟩ | hxB
                · exact makeBlockLengths_pos _ _ (by
                    have := (Nat.le_div_iff_mul_le (by unfold B_A_stage; positivity)).mp h41
                    omega) (by unfold B_A_stage; positivity) x hs
                · exact makeBlockLengths_pos _ _ (by
                    have := (Nat.le_div_iff_mul_le (by unfold B_B; positivity)).mp h42
                    omega) (by unfold B_B; positivity) x hxB
              · apply ih
                · intro i hi
                  have := hlo (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
                  simpa using this
                · intro y hy; exact hpos_es y (List.mem_cons_of_mem a hy)
                · exact hx2
        unfold scheduleBlockLengths
        rw [heq]
        exact haux _ hLo hPos
    obtain ⟨hlo, hhi⟩ := blockStartsAux_subset_Icc 1 (scheduleBlockLengths K H S A) (le_refl 1) hpos u hu
    have hsum_blk : (scheduleBlockLengths K H S A).sum = K := by
      unfold scheduleBlockLengths
      rw [scheduleBlockLengthsAux_sum H S A hH hS hA, hsum]
    rw [hsum_blk] at hhi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  -- Cardinality bound on U
  have hM_bound : (buildEpochs K H S A).length ≤
      ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 10 := by
    by_cases htriv : H * K ≤ R0Low K H S A + 2
    · have h1 := (htriv_imp htriv).1; omega
    · exact (hnt_imp (by omega)).2.2.2
  have hU_card : (preScheduledBoundaries K H S A).card ≤
      (ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9) * (6 * H * S * A) := by
    unfold preScheduledBoundaries
    calc (blockStartsAux 1 (scheduleBlockLengths K H S A)).toFinset.card
        ≤ (blockStartsAux 1 (scheduleBlockLengths K H S A)).length := List.toFinset_card_le _
      _ = (scheduleBlockLengths K H S A).length - 1 := blockStartsAux_length 1 _
      _ = ((buildEpochs K H S A).length - 1) * B_ep H S A := by
          unfold scheduleBlockLengths
          rw [scheduleBlockLengthsAux_length H S A _ hne]
          omega
      _ ≤ (ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9) * (6 * H * S * A) :=
          Nat.mul_le_mul (by omega) (B_ep_le_6HSA hH hS hA)
  have hU_real : ((preScheduledBoundaries K H S A).card : ℝ) ≤
      66 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
        (1 + Real.log (Real.log ((K * H : ℕ) : ℝ))) := by
    have h1 : ((preScheduledBoundaries K H S A).card : ℝ) ≤
        ((ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9 : ℕ) : ℝ) *
        (6 * (H : ℝ) * (S : ℝ) * (A : ℝ)) := by
      exact_mod_cast hU_card
    have h2 := switch_constant_bound hK hH
    have hHSA_nn : 0 ≤ (H : ℝ) * (S : ℝ) * (A : ℝ) := by positivity
    calc ((preScheduledBoundaries K H S A).card : ℝ)
        ≤ ((ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9 : ℕ) : ℝ) * 6 *
            ((H : ℝ) * (S : ℝ) * (A : ℝ)) := by linarith
      _ ≤ (66 * (1 + Real.log (Real.log ((K * H : ℕ) : ℝ)))) *
            ((H : ℝ) * (S : ℝ) * (A : ℝ)) := mul_le_mul_of_nonneg_right h2 hHSA_nn
      _ = 66 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
            (1 + Real.log (Real.log ((K * H : ℕ) : ℝ))) := by ring
  exact ⟨hsum, hM1, hU_sub, htriv_imp, hnt_imp, hU_card, hU_real⟩

-- Work bound for buildEpochsWork: exact equality with buildEpochs + O(M * log(H S A K)) ops.
lemma nextEpochLenWork_spec {K H S A K_m : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hKm : K_m ≤ K) :
    (nextEpochLenWork K H S A (R0Low K H S A) K_m).1 = nextEpochLen K H S A K_m ∧
    (nextEpochLenWork K H S A (R0Low K H S A) K_m).2 ≤
      700 * (Nat.log 2 (H * S * A * K + 2) + 2) := by
  unfold nextEpochLenWork nextEpochLen
  dsimp only
  have hD2_pos : 0 < D2Nat H S A := by unfold D2Nat; positivity
  obtain ⟨hs1, ho1⟩ := isqrtWork_spec (K * K_m)
  obtain ⟨hs2, ho2⟩ := i4rtWork_spec (H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2)
  obtain ⟨hd, ho3⟩ := divWork_spec (R0Low K H S A * K_m) (D2Nat H S A) hD2_pos
  rw [hs1, hs2, hd]
  refine ⟨rfl, ?_⟩
  -- Bound each argument by (H * S * A * K + 2) ^ 27.
  set B := H * S * A * K + 2
  have hlog_pow : ∀ (e : ℕ), Nat.log 2 (B ^ e) ≤ e * (Nat.log 2 B + 1) := by
    intro e
    cases e with
    | zero => simp
    | succ e' =>
      have hB_lt : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (by omega) B
      have hlt : B ^ (e' + 1) < 2 ^ ((e' + 1) * (Nat.log 2 B + 1)) := by
        calc B ^ (e' + 1) < (2 ^ (Nat.log 2 B + 1)) ^ (e' + 1) :=
              Nat.pow_lt_pow_left hB_lt (by omega)
          _ = 2 ^ ((Nat.log 2 B + 1) * (e' + 1)) := (pow_mul 2 _ _).symm
          _ = 2 ^ ((e' + 1) * (Nat.log 2 B + 1)) := by rw [mul_comm]
      have hpos : 0 < B ^ (e' + 1) := by positivity
      have := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
  have hH_le : H ≤ B := by
    calc H ≤ H * (S * A * K) := Nat.le_mul_of_pos_right H (by positivity)
      _ = H * S * A * K := by ring
      _ ≤ B := Nat.le_add_right _ _
  have hS_le : S ≤ B := by
    calc S ≤ S * (H * A * K) := Nat.le_mul_of_pos_right S (by positivity)
      _ = H * S * A * K := by ring
      _ ≤ B := Nat.le_add_right _ _
  have hA_le : A ≤ B := by
    calc A ≤ A * (H * S * K) := Nat.le_mul_of_pos_right A (by positivity)
      _ = H * S * A * K := by ring
      _ ≤ B := Nat.le_add_right _ _
  have hK_le : K ≤ B := by
    calc K ≤ K * (H * S * A) := Nat.le_mul_of_pos_right K (by positivity)
      _ = H * S * A * K := by ring
      _ ≤ B := Nat.le_add_right _ _
  have hKm_le : K_m ≤ B := le_trans hKm hK_le
  have hB2 : 2 ≤ B := by omega
  have h1_le : K * K_m + 2 ≤ B ^ 3 := by
    calc K * K_m + 2 ≤ B * B + B := by nlinarith
      _ ≤ B * B * B := by nlinarith
      _ = B ^ 3 := by ring
  have h2_le : H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2 + 2 ≤ B ^ 28 := by
    have hH10 : H ^ 10 ≤ B ^ 10 := Nat.pow_le_pow_left hH_le 10
    have hS8 : S ^ 8 ≤ B ^ 8 := Nat.pow_le_pow_left hS_le 8
    have hA6 : A ^ 6 ≤ B ^ 6 := Nat.pow_le_pow_left hA_le 6
    have hKm2 : K_m ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hKm_le 2
    have hprod : H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2 ≤ B ^ 27 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hH10 hS8) hA6) hK_le) hKm2
      calc H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2
          ≤ B ^ 10 * B ^ 8 * B ^ 6 * B * B ^ 2 := this
        _ = B ^ 27 := by ring
    have hB27 : 2 ≤ B ^ 27 := by
      have : 2 ^ 1 ≤ B ^ 27 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ 27))
        (Nat.pow_le_pow_left hB2 27)
      simpa using this
    calc H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2 + 2
        ≤ B ^ 27 + B ^ 27 := by omega
      _ = 2 * B ^ 27 := by ring
      _ ≤ B * B ^ 27 := Nat.mul_le_mul_right _ hB2
      _ = B ^ 28 := by ring
  have hR0L_le : R0Low K H S A ≤ 2 * B ^ 11 := by
    unfold R0Low
    have ha : Nat.sqrt (H ^ 5 * S ^ 2 * A * K) ≤ B ^ 11 := by
      calc Nat.sqrt (H ^ 5 * S ^ 2 * A * K)
          ≤ H ^ 5 * S ^ 2 * A * K := Nat.sqrt_le_self _
        _ ≤ B ^ 5 * B ^ 2 * B * B :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hH_le 5)
              (Nat.pow_le_pow_left hS_le 2)) hA_le) hK_le
        _ = B ^ 9 := by ring
        _ ≤ B ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
    have hb : i4rt (H ^ 20 * S ^ 12 * A ^ 8 * K) ≤ B ^ 11 := by
      have h4 : H ^ 20 * S ^ 12 * A ^ 8 * K ≤ (B ^ 11) ^ 4 := by
        calc H ^ 20 * S ^ 12 * A ^ 8 * K
            ≤ B ^ 20 * B ^ 12 * B ^ 8 * B :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hH_le 20)
                (Nat.pow_le_pow_left hS_le 12)) (Nat.pow_le_pow_left hA_le 8)) hK_le
          _ = B ^ 41 := by ring
          _ ≤ B ^ 44 := Nat.pow_le_pow_right (by omega) (by omega)
          _ = (B ^ 11) ^ 4 := by ring
      by_contra hgt
      push_neg at hgt
      have hge : B ^ 11 + 1 ≤ i4rt (H ^ 20 * S ^ 12 * A ^ 8 * K) := hgt
      have h1 := Nat.pow_le_pow_left hge 4
      have h2 := i4rt_pow_le (H ^ 20 * S ^ 12 * A ^ 8 * K)
      have h3 : (B ^ 11) ^ 4 < (B ^ 11 + 1) ^ 4 := Nat.pow_lt_pow_left (by omega) (by omega)
      omega
    omega
  have h3_le : R0Low K H S A * K_m / D2Nat H S A + 2 ≤ B ^ 14 := by
    have hdiv : R0Low K H S A * K_m / D2Nat H S A ≤ R0Low K H S A * K_m := Nat.div_le_self _ _
    have hmul : R0Low K H S A * K_m ≤ 2 * B ^ 12 := by
      calc R0Low K H S A * K_m ≤ (2 * B ^ 11) * B := Nat.mul_le_mul hR0L_le hKm_le
        _ = 2 * B ^ 12 := by ring
    have h2B12 : 2 * B ^ 12 + 2 ≤ B ^ 14 := by
      have hgen : ∀ x : ℕ, 2 ≤ x → 2 * x ^ 12 + 2 ≤ x ^ 14 := by
        intro x hx
        have h1 : 2 ≤ x ^ 12 := le_trans (by norm_num : 2 ≤ 2 ^ 12) (Nat.pow_le_pow_left hx 12)
        have h2 : 4 ≤ x ^ 2 := by
          have := Nat.pow_le_pow_left hx 2; norm_num at this; exact this
        calc 2 * x ^ 12 + 2 ≤ 2 * x ^ 12 + x ^ 12 := Nat.add_le_add_left h1 _
          _ = 3 * x ^ 12 := by ring
          _ ≤ 4 * x ^ 12 := Nat.mul_le_mul_right _ (by omega)
          _ ≤ x ^ 2 * x ^ 12 := Nat.mul_le_mul_right _ h2
          _ = x ^ 14 := by ring
      exact hgen B hB2
    exact le_trans (Nat.add_le_add_right (le_trans hdiv hmul) 2) h2B12
  have hlog1 : Nat.log 2 (K * K_m + 2) ≤ 3 * (Nat.log 2 B + 1) :=
    le_trans (Nat.log_mono_right h1_le) (hlog_pow 3)
  have hlog2 : Nat.log 2 (H ^ 10 * S ^ 8 * A ^ 6 * K * K_m ^ 2 + 2) ≤ 28 * (Nat.log 2 B + 1) :=
    le_trans (Nat.log_mono_right h2_le) (hlog_pow 28)
  have hlog3 : Nat.log 2 (R0Low K H S A * K_m / D2Nat H S A + 2) ≤ 14 * (Nat.log 2 B + 1) :=
    le_trans (Nat.log_mono_right h3_le) (hlog_pow 14)
  linarith only [ho1, ho2, ho3, hlog1, hlog2, hlog3]

lemma buildEpochsWorkAux_spec {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (R_rem K_m ops : ℕ) (hKm : K_m ≤ K) (hR : R_rem ≤ K) :
    let res := buildEpochsWorkAux K H S A (R0Low K H S A) R_rem K_m ops
    res.1 = buildEpochsAux K H S A R_rem K_m ∧
    res.2 ≤ ops + (res.1.length + 1) * (710 * (Nat.log 2 (H * S * A * K + 2) + 2)) := by
  induction R_rem using Nat.strong_induction_on generalizing K_m ops with
  | h R_rem ih =>
    rw [buildEpochsWorkAux, buildEpochsAux]
    dsimp only
    by_cases h0 : R_rem = 0
    · simp only [if_pos h0, List.length_nil]
      refine ⟨trivial, by omega⟩
    · simp only [if_neg h0]
      obtain ⟨heq_n, ho_n⟩ := nextEpochLenWork_spec hK hH hS hA hKm
      set step := nextEpochLenWork K H S A (R0Low K H S A) K_m
      have hst1 : step.1 = nextEpochLen K H S A K_m := heq_n
      rw [hst1]
      by_cases hle : R_rem ≤ nextEpochLen K H S A K_m
      · simp only [if_pos hle, List.length_singleton]
        refine ⟨trivial, by omega⟩
      · simp only [if_neg hle]
        by_cases hkn : nextEpochLen K H S A K_m = 0
        · simp only [if_pos hkn, List.length_singleton]
          refine ⟨trivial, by omega⟩
        · simp only [if_neg hkn]
          have hkn_le : nextEpochLen K H S A K_m ≤ K := by omega
          obtain ⟨heq_r, ho_r⟩ := ih (R_rem - nextEpochLen K H S A K_m) (by omega)
            (nextEpochLen K H S A K_m) (ops + step.2 + 4) hkn_le (by omega)
          simp only [List.length_cons]
          refine ⟨congrArg (nextEpochLen K H S A K_m :: ·) heq_r, ?_⟩
          calc (buildEpochsWorkAux K H S A (R0Low K H S A)
                  (R_rem - nextEpochLen K H S A K_m) (nextEpochLen K H S A K_m)
                  (ops + step.2 + 4)).2
              ≤ (ops + step.2 + 4) +
                ((buildEpochsWorkAux K H S A (R0Low K H S A)
                  (R_rem - nextEpochLen K H S A K_m) (nextEpochLen K H S A K_m)
                  (ops + step.2 + 4)).1.length + 1) *
                (710 * (Nat.log 2 (H * S * A * K + 2) + 2)) := ho_r
            _ ≤ ops + (((buildEpochsWorkAux K H S A (R0Low K H S A)
                  (R_rem - nextEpochLen K H S A K_m) (nextEpochLen K H S A K_m)
                  (ops + step.2 + 4)).1.length + 1) + 1) *
                (710 * (Nat.log 2 (H * S * A * K + 2) + 2)) := by
                  have hstep_le : step.2 + 4 ≤ 710 * (Nat.log 2 (H * S * A * K + 2) + 2) := by omega
                  nlinarith

theorem buildEpochsWork_spec {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A) :
    (buildEpochsWork K H S A).1 = buildEpochs K H S A ∧
    (buildEpochsWork K H S A).2 ≤
      ((buildEpochs K H S A).length + 2) * (1000 * (Nat.log 2 (H * S * A * K + 2) + 2)) := by
  unfold buildEpochsWork buildEpochs
  dsimp only
  obtain ⟨hs1, ho1⟩ := isqrtWork_spec (H ^ 5 * S ^ 2 * A * K)
  obtain ⟨hs2, ho2⟩ := i4rtWork_spec (H ^ 20 * S ^ 12 * A ^ 8 * K)
  have hR0L : (isqrtWork (H ^ 5 * S ^ 2 * A * K)).1 +
      (i4rtWork (H ^ 20 * S ^ 12 * A ^ 8 * K)).1 = R0Low K H S A := by
    rw [hs1, hs2]; rfl
  simp only [hR0L]
  set B := H * S * A * K + 2
  have hB2 : 2 ≤ B := by omega
  have hlog_pow : ∀ (e : ℕ), Nat.log 2 (B ^ e) ≤ e * (Nat.log 2 B + 1) := by
    intro e
    cases e with
    | zero => simp
    | succ e' =>
      have hB_lt : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (by omega) B
      have hlt : B ^ (e' + 1) < 2 ^ ((e' + 1) * (Nat.log 2 B + 1)) := by
        calc B ^ (e' + 1) < (2 ^ (Nat.log 2 B + 1)) ^ (e' + 1) :=
              Nat.pow_lt_pow_left hB_lt (by omega)
          _ = 2 ^ ((Nat.log 2 B + 1) * (e' + 1)) := (pow_mul 2 _ _).symm
          _ = 2 ^ ((e' + 1) * (Nat.log 2 B + 1)) := by rw [mul_comm]
      have hpos : 0 < B ^ (e' + 1) := by positivity
      have := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
  have hH_le : H ≤ B := by
    calc H ≤ H * (S * A * K) := Nat.le_mul_of_pos_right H (by positivity)
      _ = H * S * A * K := by ring
      _ ≤ B := Nat.le_add_right _ _
  have hS_le : S ≤ B := by
    calc S ≤ S * (H * A * K) := Nat.le_mul_of_pos_right S (by positivity)
      _ = H * S * A * K := by ring
      _ ≤ B := Nat.le_add_right _ _
  have hA_le : A ≤ B := by
    calc A ≤ A * (H * S * K) := Nat.le_mul_of_pos_right A (by positivity)
      _ = H * S * A * K := by ring
      _ ≤ B := Nat.le_add_right _ _
  have hK_le : K ≤ B := by
    calc K ≤ K * (H * S * A) := Nat.le_mul_of_pos_right K (by positivity)
      _ = H * S * A * K := by ring
      _ ≤ B := Nat.le_add_right _ _
  have h1_le : H ^ 5 * S ^ 2 * A * K + 2 ≤ B ^ 10 := by
    have hp : H ^ 5 * S ^ 2 * A * K ≤ B ^ 9 := by
      calc H ^ 5 * S ^ 2 * A * K
          ≤ B ^ 5 * B ^ 2 * B * B :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hH_le 5)
              (Nat.pow_le_pow_left hS_le 2)) hA_le) hK_le
        _ = B ^ 9 := by ring
    have h2 : 2 ≤ B ^ 9 := le_trans (by norm_num : 2 ≤ 2 ^ 9) (Nat.pow_le_pow_left hB2 9)
    calc H ^ 5 * S ^ 2 * A * K + 2 ≤ 2 * B ^ 9 := by omega
      _ ≤ B * B ^ 9 := Nat.mul_le_mul_right _ hB2
      _ = B ^ 10 := by ring
  have h2_le : H ^ 20 * S ^ 12 * A ^ 8 * K + 2 ≤ B ^ 42 := by
    have hp : H ^ 20 * S ^ 12 * A ^ 8 * K ≤ B ^ 41 := by
      calc H ^ 20 * S ^ 12 * A ^ 8 * K
          ≤ B ^ 20 * B ^ 12 * B ^ 8 * B :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hH_le 20)
              (Nat.pow_le_pow_left hS_le 12)) (Nat.pow_le_pow_left hA_le 8)) hK_le
        _ = B ^ 41 := by ring
    have h2 : 2 ≤ B ^ 41 := le_trans (by norm_num : 2 ≤ 2 ^ 41) (Nat.pow_le_pow_left hB2 41)
    calc H ^ 20 * S ^ 12 * A ^ 8 * K + 2 ≤ 2 * B ^ 41 := by omega
      _ ≤ B * B ^ 41 := Nat.mul_le_mul_right _ hB2
      _ = B ^ 42 := by ring
  have hlog1 : Nat.log 2 (H ^ 5 * S ^ 2 * A * K + 2) ≤ 10 * (Nat.log 2 B + 1) :=
    le_trans (Nat.log_mono_right h1_le) (hlog_pow 10)
  have hlog2 : Nat.log 2 (H ^ 20 * S ^ 12 * A ^ 8 * K + 2) ≤ 42 * (Nat.log 2 B + 1) :=
    le_trans (Nat.log_mono_right h2_le) (hlog_pow 42)
  by_cases htriv : H * K ≤ R0Low K H S A + 2
  · simp only [if_pos htriv, List.length_singleton]
    refine ⟨trivial, by omega⟩
  · simp only [if_neg htriv]
    push_neg at htriv
    obtain ⟨hd, ho3⟩ := divWork_spec (R0Low K H S A) H (by omega)
    simp only [hd]
    have hK1_le : R0Low K H S A / H ≤ K := by
      have : R0Low K H S A / H < K :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega)
      omega
    have hK2_le : K + 2 ≤ B := by
      have h1 : K ≤ H * S * A * K := by
        calc K ≤ K * (H * S * A) := Nat.le_mul_of_pos_right K (by positivity)
          _ = H * S * A * K := by ring
      omega
    have hlog3 : Nat.log 2 (R0Low K H S A / H + 2) ≤ Nat.log 2 B :=
      Nat.log_mono_right (le_trans (Nat.add_le_add_right hK1_le 2) hK2_le)
    obtain ⟨heq_aux, ho_aux⟩ := buildEpochsWorkAux_spec hK hH hS hA
      (K - R0Low K H S A / H) (R0Low K H S A / H)
      ((isqrtWork (H ^ 5 * S ^ 2 * A * K)).2 +
       (i4rtWork (H ^ 20 * S ^ 12 * A ^ 8 * K)).2 + 50 +
       (divWork (R0Low K H S A) H).2 + 5) hK1_le (Nat.sub_le _ _)
    refine ⟨congrArg (R0Low K H S A / H :: ·) heq_aux, ?_⟩
    simp only [List.length_cons]
    rw [heq_aux] at ho_aux
    set L := (buildEpochsAux K H S A (K - R0Low K H S A / H) (R0Low K H S A / H)).length
    have hinit : (isqrtWork (H ^ 5 * S ^ 2 * A * K)).2 +
        (i4rtWork (H ^ 20 * S ^ 12 * A ^ 8 * K)).2 + 50 +
        (divWork (R0Low K H S A) H).2 + 5 ≤ 1000 * (Nat.log 2 B + 2) := by omega
    nlinarith

-- ############################################################################
-- Module: S02_MDP
-- ############################################################################

-- ============================================================================
-- Section 1: Tabular Episodic MDP, Policies, Surviving Sets, Absorbing MDPs
-- ============================================================================

structure MDP (H S A : ℕ) where
  P : Fin H → Fin S → Fin A → Fin S → ℝ
  r : Fin H → Fin S → Fin A → ℝ
  s1 : Fin S
  P_nonneg : ∀ h s a s', 0 ≤ P h s a s'
  P_sum_one : ∀ h s a, ∑ s' : Fin S, P h s a s' = 1
  r_nonneg : ∀ h s a, 0 ≤ r h s a
  r_le_one : ∀ h s a, r h s a ≤ 1

abbrev Policy (H S A : ℕ) := Fin H → Fin S → Fin A
abbrev SurvSet (H S A : ℕ) := Fin H → Fin S → Finset (Fin A)
abbrev KnownSet (H S A : ℕ) := Fin H → Finset (Fin S × Fin A)

def ValidSurvSet {H S A : ℕ} (As : SurvSet H S A) : Prop :=
  ∀ h s, (As h s).Nonempty

def InSurvSet {H S A : ℕ} (As : SurvSet H S A) (π : Policy H S A) : Prop :=
  ∀ h s, π h s ∈ As h s

def fullSurvSet (H S A : ℕ) : SurvSet H S A := fun _ _ => Finset.univ

def fullKnownSet (H S A : ℕ) : KnownSet H S A := fun _ => Finset.univ

def KnownSub {H S A : ℕ} (K1 K2 : KnownSet H S A) : Prop :=
  ∀ h, K1 h ⊆ K2 h

def ValidKernel {H S A : ℕ} (Q : Fin H → Fin S → Fin A → Fin S → ℝ)
    (Kset : KnownSet H S A) : Prop :=
  ∀ h s a, (s, a) ∈ Kset h →
    (∀ s', 0 ≤ Q h s a s') ∧ ∑ s' : Fin S, Q h s a s' = 1

lemma MDP.validKernel {H S A : ℕ} (M : MDP H S A) (Kset : KnownSet H S A) :
    ValidKernel M.P Kset :=
  fun h s a _ => ⟨M.P_nonneg h s a, M.P_sum_one h s a⟩

-- ============================================================================
-- Section 2: Inner Products, Variances, and Minkowski Triangle Inequality
-- ============================================================================

def iprod {S : ℕ} (q v : Fin S → ℝ) : ℝ :=
  ∑ s : Fin S, q s * v s

def varDist {S : ℕ} (q v : Fin S → ℝ) : ℝ :=
  ∑ s : Fin S, q s * (v s - iprod q v) ^ 2

lemma iprod_nonneg {S : ℕ} {q v : Fin S → ℝ}
    (hq : ∀ s, 0 ≤ q s) (hv : ∀ s, 0 ≤ v s) : 0 ≤ iprod q v :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hq s) (hv s)

lemma iprod_le_of_le {S : ℕ} {q v : Fin S → ℝ} {B : ℝ}
    (hq : ∀ s, 0 ≤ q s) (hsum : ∑ s, q s = 1) (hv : ∀ s, v s ≤ B) :
    iprod q v ≤ B := by
  calc iprod q v = ∑ s, q s * v s := rfl
    _ ≤ ∑ s, q s * B := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hv s) (hq s)
    _ = (∑ s, q s) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [hsum, one_mul]

lemma iprod_mono {S : ℕ} {q u v : Fin S → ℝ}
    (hq : ∀ s, 0 ≤ q s) (huv : ∀ s, u s ≤ v s) : iprod q u ≤ iprod q v :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (huv s) (hq s)

lemma iprod_add {S : ℕ} (q u v : Fin S → ℝ) :
    iprod q (fun s => u s + v s) = iprod q u + iprod q v := by
  unfold iprod
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma iprod_sub {S : ℕ} (q u v : Fin S → ℝ) :
    iprod q (fun s => u s - v s) = iprod q u - iprod q v := by
  unfold iprod
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma iprod_const_mul {S : ℕ} (q v : Fin S → ℝ) (c : ℝ) :
    iprod q (fun s => c * v s) = c * iprod q v := by
  unfold iprod
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma varDist_nonneg {S : ℕ} {q v : Fin S → ℝ} (hq : ∀ s, 0 ≤ q s) :
    0 ≤ varDist q v :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hq s) (sq_nonneg _)

lemma varDist_eq_second_sub_sq {S : ℕ} {q v : Fin S → ℝ} (hsum : ∑ s, q s = 1) :
    varDist q v = iprod q (fun s => v s ^ 2) - (iprod q v) ^ 2 := by
  unfold varDist iprod
  have hexp : ∀ s : Fin S,
      q s * (v s - ∑ x, q x * v x) ^ 2 =
      q s * v s ^ 2 - 2 * (∑ x, q x * v x) * (q s * v s) +
      q s * (∑ x, q x * v x) ^ 2 := fun s => by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum]
  ring

lemma varDist_le_centered {S : ℕ} {q v : Fin S → ℝ} (hsum : ∑ s, q s = 1) (c : ℝ) :
    varDist q v ≤ ∑ s : Fin S, q s * (v s - c) ^ 2 := by
  have hid : ∑ s : Fin S, q s * (v s - c) ^ 2 = varDist q v + (iprod q v - c) ^ 2 := by
    rw [varDist_eq_second_sub_sq hsum]
    unfold iprod
    have hexp : ∀ s : Fin S, q s * (v s - c) ^ 2 = q s * v s ^ 2 - 2 * c * (q s * v s) + q s * c ^ 2 :=
      fun s => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum]
    ring
  nlinarith [sq_nonneg (iprod q v - c)]

lemma varDist_le_iprod_sq {S : ℕ} {q v : Fin S → ℝ} (hsum : ∑ s, q s = 1) :
    varDist q v ≤ iprod q (fun s => v s ^ 2) := by
  rw [varDist_eq_second_sub_sq hsum]
  nlinarith [sq_nonneg (iprod q v)]

lemma varDist_le_sq_bound {S : ℕ} {q v : Fin S → ℝ} {B : ℝ}
    (hq : ∀ s, 0 ≤ q s) (hsum : ∑ s, q s = 1) (hB : 0 ≤ B)
    (hv : ∀ s, 0 ≤ v s ∧ v s ≤ B) :
    varDist q v ≤ B ^ 2 := by
  calc varDist q v ≤ iprod q (fun s => v s ^ 2) := varDist_le_iprod_sq hsum
    _ ≤ B ^ 2 := iprod_le_of_le hq hsum fun s => by nlinarith [(hv s).1, (hv s).2]

-- Minkowski triangle inequality for L2(q) seminorm sqrt(varDist q ·).
lemma sqrt_varDist_triangle {S : ℕ} {q u v : Fin S → ℝ}
    (hq : ∀ s, 0 ≤ q s) :
    Real.sqrt (varDist q u) ≤
      Real.sqrt (varDist q v) + Real.sqrt (varDist q (fun s => u s - v s)) := by
  have hnu := varDist_nonneg (v := u) hq
  have hnv := varDist_nonneg (v := v) hq
  have hnd := varDist_nonneg (v := fun s => u s - v s) hq
  set a : Fin S → ℝ := fun s => Real.sqrt (q s) * (v s - iprod q v)
  set b : Fin S → ℝ := fun s => Real.sqrt (q s) * ((u s - v s) - iprod q (fun x => u x - v x))
  have hsum_a : ∑ s, a s ^ 2 = varDist q v := by
    unfold varDist
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [a, mul_pow, Real.sq_sqrt (hq s)]
  have hsum_b : ∑ s, b s ^ 2 = varDist q (fun s => u s - v s) := by
    unfold varDist
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [b, mul_pow, Real.sq_sqrt (hq s)]
  have hsum_ab : ∑ s, (a s + b s) ^ 2 = varDist q u := by
    unfold varDist
    refine Finset.sum_congr rfl fun s _ => ?_
    have hdiff : iprod q (fun x => u x - v x) = iprod q u - iprod q v := iprod_sub q u v
    have hcomb : a s + b s = Real.sqrt (q s) * (u s - iprod q u) := by
      simp only [a, b, hdiff]; ring
    rw [hcomb, mul_pow, Real.sq_sqrt (hq s)]
  have hcs : (∑ s, a s * b s) ^ 2 ≤ (∑ s, a s ^ 2) * (∑ s, b s ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hcross : ∑ s, a s * b s ≤ Real.sqrt (varDist q v) * Real.sqrt (varDist q (fun s => u s - v s)) := by
    rw [← Real.sqrt_mul hnv, ← hsum_a, ← hsum_b]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : varDist q u = varDist q v + 2 * (∑ s, a s * b s) + varDist q (fun s => u s - v s) := by
    rw [← hsum_ab, ← hsum_a, ← hsum_b]
    have : ∀ s, (a s + b s) ^ 2 = a s ^ 2 + 2 * (a s * b s) + b s ^ 2 := fun s => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : varDist q u ≤ (Real.sqrt (varDist q v) + Real.sqrt (varDist q (fun s => u s - v s))) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hnv, Real.sq_sqrt hnd]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

-- ============================================================================
-- Section 3: Absorbing MDP Occupancy Measures
-- ============================================================================

def occStateNat {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (π : Policy H S A) : ℕ → Fin S → ℝ
  | 0, s => if s = s1 then 1 else 0
  | t + 1, s' =>
    if ht : t < H then
      ∑ s : Fin S,
        if (s, π ⟨t, ht⟩ s) ∈ Kset ⟨t, ht⟩ then
          occStateNat s1 Q Kset π t s * Q ⟨t, ht⟩ s (π ⟨t, ht⟩ s) s'
        else 0
    else 0

def occState {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (π : Policy H S A) (h : Fin H) (s : Fin S) : ℝ :=
  occStateNat s1 Q Kset π h.val s

def occSA {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (π : Policy H S A) (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  if π h s = a then occState s1 Q Kset π h s else 0

lemma occStateNat_nonneg {H S A : ℕ} (s1 : Fin S)
    {Q : Fin H → Fin S → Fin A → Fin S → ℝ} {Kset : KnownSet H S A}
    (hQ : ValidKernel Q Kset) (π : Policy H S A) (t : ℕ) (s : Fin S) :
    0 ≤ occStateNat s1 Q Kset π t s := by
  induction t generalizing s with
  | zero =>
    simp only [occStateNat]
    split_ifs <;> norm_num
  | succ t ih =>
    simp only [occStateNat]
    split_ifs with ht
    · apply Finset.sum_nonneg
      intro x _
      split_ifs with hmem
      · exact mul_nonneg (ih x) ((hQ ⟨t, ht⟩ x (π ⟨t, ht⟩ x) hmem).1 s)
      · exact le_refl 0
    · exact le_refl 0

lemma occState_nonneg {H S A : ℕ} (s1 : Fin S)
    {Q : Fin H → Fin S → Fin A → Fin S → ℝ} {Kset : KnownSet H S A}
    (hQ : ValidKernel Q Kset) (π : Policy H S A) (h : Fin H) (s : Fin S) :
    0 ≤ occState s1 Q Kset π h s :=
  occStateNat_nonneg s1 hQ π h.val s

lemma occSA_nonneg {H S A : ℕ} (s1 : Fin S)
    {Q : Fin H → Fin S → Fin A → Fin S → ℝ} {Kset : KnownSet H S A}
    (hQ : ValidKernel Q Kset) (π : Policy H S A) (h : Fin H) (s : Fin S) (a : Fin A) :
    0 ≤ occSA s1 Q Kset π h s a := by
  unfold occSA
  split_ifs
  · exact occState_nonneg s1 hQ π h s
  · exact le_refl 0

lemma sum_occSA_eq_occState {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (π : Policy H S A) (h : Fin H) (s : Fin S) :
    ∑ a : Fin A, occSA s1 Q Kset π h s a = occState s1 Q Kset π h s := by
  unfold occSA
  simp

lemma sum_occSA_mul {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (π : Policy H S A) (h : Fin H) (f : Fin S → Fin A → ℝ) :
    ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q Kset π h s a * f s a =
    ∑ s : Fin S, occState s1 Q Kset π h s * f s (π h s) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold occSA
  simp

lemma occStateNat_sum_le_one {H S A : ℕ} (s1 : Fin S)
    {Q : Fin H → Fin S → Fin A → Fin S → ℝ} {Kset : KnownSet H S A}
    (hQ : ValidKernel Q Kset) (π : Policy H S A) (t : ℕ) :
    ∑ s : Fin S, occStateNat s1 Q Kset π t s ≤ 1 := by
  induction t with
  | zero =>
    simp [occStateNat]
  | succ t ih =>
    simp only [occStateNat]
    split_ifs with ht
    · rw [Finset.sum_comm]
      calc ∑ s : Fin S, ∑ s' : Fin S,
            (if (s, π ⟨t, ht⟩ s) ∈ Kset ⟨t, ht⟩ then
              occStateNat s1 Q Kset π t s * Q ⟨t, ht⟩ s (π ⟨t, ht⟩ s) s'
            else 0)
          = ∑ s : Fin S,
            if (s, π ⟨t, ht⟩ s) ∈ Kset ⟨t, ht⟩ then
              occStateNat s1 Q Kset π t s * ∑ s' : Fin S, Q ⟨t, ht⟩ s (π ⟨t, ht⟩ s) s'
            else 0 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              split_ifs
              · rw [← Finset.mul_sum]
              · simp
        _ = ∑ s : Fin S,
            if (s, π ⟨t, ht⟩ s) ∈ Kset ⟨t, ht⟩ then occStateNat s1 Q Kset π t s else 0 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              split_ifs with hmem
              · rw [(hQ ⟨t, ht⟩ s (π ⟨t, ht⟩ s) hmem).2, mul_one]
              · rfl
        _ ≤ ∑ s : Fin S, occStateNat s1 Q Kset π t s := by
              refine Finset.sum_le_sum fun s _ => ?_
              split_ifs
              · exact le_refl _
              · exact occStateNat_nonneg s1 hQ π t s
        _ ≤ 1 := ih
    · simp

lemma occStateNat_full_sum_one {H S A : ℕ} (M : MDP H S A) (π : Policy H S A)
    {t : ℕ} (ht : t < H) :
    ∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π t s = 1 := by
  induction t with
  | zero => simp [occStateNat]
  | succ t ih =>
    have ht' : t < H := by omega
    simp only [occStateNat, dif_pos ht', fullKnownSet, Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    calc ∑ s : Fin S, ∑ s' : Fin S,
          occStateNat M.s1 M.P (fullKnownSet H S A) π t s * M.P ⟨t, ht'⟩ s (π ⟨t, ht'⟩ s) s'
        = ∑ s : Fin S,
          occStateNat M.s1 M.P (fullKnownSet H S A) π t s *
            ∑ s' : Fin S, M.P ⟨t, ht'⟩ s (π ⟨t, ht'⟩ s) s' := by
              refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π t s := by
              refine Finset.sum_congr rfl fun s _ => by rw [M.P_sum_one, mul_one]
      _ = 1 := ih ht'

lemma occState_le_one {H S A : ℕ} (s1 : Fin S)
    {Q : Fin H → Fin S → Fin A → Fin S → ℝ} {Kset : KnownSet H S A}
    (hQ : ValidKernel Q Kset) (π : Policy H S A) (h : Fin H) (s : Fin S) :
    occState s1 Q Kset π h s ≤ 1 := by
  have h1 : occState s1 Q Kset π h s ≤ ∑ x : Fin S, occState s1 Q Kset π h x :=
    Finset.single_le_sum (fun x _ => occState_nonneg s1 hQ π h x) (Finset.mem_univ s)
  exact le_trans h1 (occStateNat_sum_le_one s1 hQ π h.val)

lemma occSA_le_one {H S A : ℕ} (s1 : Fin S)
    {Q : Fin H → Fin S → Fin A → Fin S → ℝ} {Kset : KnownSet H S A}
    (hQ : ValidKernel Q Kset) (π : Policy H S A) (h : Fin H) (s : Fin S) (a : Fin A) :
    occSA s1 Q Kset π h s a ≤ 1 := by
  unfold occSA
  split_ifs
  · exact occState_le_one s1 hQ π h s
  · norm_num

-- Absorbing monotonicity: K1 ⊆ K2 => d(M(P, K1)) <= d(M(P, K2)).
lemma occStateNat_mono_known {H S A : ℕ} (s1 : Fin S)
    {P : Fin H → Fin S → Fin A → Fin S → ℝ} {K1 K2 : KnownSet H S A}
    (hsub : KnownSub K1 K2) (hP : ValidKernel P K2) (π : Policy H S A) (t : ℕ) (s : Fin S) :
    occStateNat s1 P K1 π t s ≤ occStateNat s1 P K2 π t s := by
  have hP1 : ValidKernel P K1 := fun h x a hx => hP h x a (hsub h hx)
  induction t generalizing s with
  | zero => exact le_refl _
  | succ t ih =>
    simp only [occStateNat]
    split_ifs with ht
    · apply Finset.sum_le_sum
      intro x _
      by_cases h1 : (x, π ⟨t, ht⟩ x) ∈ K1 ⟨t, ht⟩
      · have h2 : (x, π ⟨t, ht⟩ x) ∈ K2 ⟨t, ht⟩ := hsub ⟨t, ht⟩ h1
        rw [if_pos h1, if_pos h2]
        exact mul_le_mul_of_nonneg_right (ih x) ((hP ⟨t, ht⟩ x (π ⟨t, ht⟩ x) h2).1 s)
      · rw [if_neg h1]
        split_ifs with h2
        · exact mul_nonneg (occStateNat_nonneg s1 hP π t x) ((hP ⟨t, ht⟩ x (π ⟨t, ht⟩ x) h2).1 s)
        · exact le_refl 0
    · exact le_refl 0

lemma occState_mono_known {H S A : ℕ} (s1 : Fin S)
    {P : Fin H → Fin S → Fin A → Fin S → ℝ} {K1 K2 : KnownSet H S A}
    (hsub : KnownSub K1 K2) (hP : ValidKernel P K2) (π : Policy H S A) (h : Fin H) (s : Fin S) :
    occState s1 P K1 π h s ≤ occState s1 P K2 π h s :=
  occStateNat_mono_known s1 hsub hP π h.val s

lemma occSA_mono_known {H S A : ℕ} (s1 : Fin S)
    {P : Fin H → Fin S → Fin A → Fin S → ℝ} {K1 K2 : KnownSet H S A}
    (hsub : KnownSub K1 K2) (hP : ValidKernel P K2) (π : Policy H S A)
    (h : Fin H) (s : Fin S) (a : Fin A) :
    occSA s1 P K1 π h s a ≤ occSA s1 P K2 π h s a := by
  unfold occSA
  split_ifs
  · exact occState_mono_known s1 hsub hP π h s
  · exact le_refl 0

-- Prefix dependence of occupancy on stages < t.
lemma occStateNat_congr_prefix {H S A : ℕ} (s1 : Fin S)
    (Q1 Q2 : Fin H → Fin S → Fin A → Fin S → ℝ)
    (K1 K2 : KnownSet H S A) (π1 π2 : Policy H S A) (t : ℕ)
    (hQ : ∀ h : Fin H, h.val < t → Q1 h = Q2 h)
    (hK : ∀ h : Fin H, h.val < t → K1 h = K2 h)
    (hπ : ∀ h : Fin H, h.val < t → π1 h = π2 h) :
    ∀ s : Fin S, occStateNat s1 Q1 K1 π1 t s = occStateNat s1 Q2 K2 π2 t s := by
  induction t with
  | zero => intro s; rfl
  | succ t ih =>
    intro s'
    simp only [occStateNat]
    split_ifs with ht
    · refine Finset.sum_congr rfl fun s _ => ?_
      have hlt : (⟨t, ht⟩ : Fin H).val < t + 1 := Nat.lt_succ_self t
      have hπt : π1 ⟨t, ht⟩ = π2 ⟨t, ht⟩ := hπ ⟨t, ht⟩ hlt
      have hKt : K1 ⟨t, ht⟩ = K2 ⟨t, ht⟩ := hK ⟨t, ht⟩ hlt
      have hQt : Q1 ⟨t, ht⟩ = Q2 ⟨t, ht⟩ := hQ ⟨t, ht⟩ hlt
      have hprev : occStateNat s1 Q1 K1 π1 t s = occStateNat s1 Q2 K2 π2 t s :=
        ih (fun h hh => hQ h (Nat.lt_succ_of_lt hh))
           (fun h hh => hK h (Nat.lt_succ_of_lt hh))
           (fun h hh => hπ h (Nat.lt_succ_of_lt hh)) s
      rw [hπt, hKt, hQt, hprev]
    · rfl

-- ============================================================================
-- Section 4: Value Functions, Occupancy-Value Duality, and Optimal Policy
-- ============================================================================

def valFunNat {H S A : ℕ}
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (π : Policy H S A) (t : ℕ) (s : Fin S) : ℝ :=
  if ht : t < H then
    let h : Fin H := ⟨t, ht⟩
    let a := π h s
    g h s a +
      if t + 1 < H ∧ (s, a) ∈ Kset h then
        ∑ s' : Fin S, Q h s a s' * valFunNat Q Kset g π (t + 1) s'
      else 0
  else 0
termination_by H - t

def valFun {H S A : ℕ}
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (π : Policy H S A) (h : Fin H) (s : Fin S) : ℝ :=
  valFunNat Q Kset g π h.val s

def qFun {H S A : ℕ}
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (π : Policy H S A) (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  g h s a +
    if h.val + 1 < H ∧ (s, a) ∈ Kset h then
      ∑ s' : Fin S, Q h s a s' * valFunNat Q Kset g π (h.val + 1) s'
    else 0

-- True MDP value V^pi(s_1), V^pi_h(s), Q^pi_h(s, a).
def trueVal {H S A : ℕ} (M : MDP H S A) (π : Policy H S A) (h : Fin H) (s : Fin S) : ℝ :=
  valFun M.P (fullKnownSet H S A) M.r π h s

def trueQ {H S A : ℕ} (M : MDP H S A) (π : Policy H S A) (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  qFun M.P (fullKnownSet H S A) M.r π h s a

def trueValInit {H S A : ℕ} (M : MDP H S A) (hH : 0 < H) (π : Policy H S A) : ℝ :=
  trueVal M π ⟨0, hH⟩ M.s1

lemma valFunNat_ge {H S A : ℕ}
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (π : Policy H S A) {t : ℕ} (ht : H ≤ t) (s : Fin S) :
    valFunNat Q Kset g π t s = 0 := by
  rw [valFunNat, dif_neg (by omega)]

lemma valFunNat_eq_qFun {H S A : ℕ}
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (π : Policy H S A) (h : Fin H) (s : Fin S) :
    valFun Q Kset g π h s = qFun Q Kset g π h s (π h s) := by
  unfold valFun qFun
  rw [valFunNat, dif_pos h.isLt]

lemma valFunNat_nonneg {H S A : ℕ}
    {Q : Fin H → Fin S → Fin A → Fin S → ℝ} {Kset : KnownSet H S A}
    (hQ : ValidKernel Q Kset) {g : Fin H → Fin S → Fin A → ℝ}
    (hg : ∀ h s a, 0 ≤ g h s a) (π : Policy H S A) (t : ℕ) (s : Fin S) :
    0 ≤ valFunNat Q Kset g π t s := by
  induction ht : H - t generalizing t s with
  | zero =>
    rw [valFunNat_ge Q Kset g π (by omega)]
  | succ d ih =>
    have hlt : t < H := by omega
    rw [valFunNat, dif_pos hlt]
    apply add_nonneg (hg ⟨t, hlt⟩ s (π ⟨t, hlt⟩ s))
    split_ifs with hc
    · apply Finset.sum_nonneg
      intro s' _
      exact mul_nonneg ((hQ ⟨t, hlt⟩ s (π ⟨t, hlt⟩ s) hc.2).1 s') (ih (t + 1) s' (by omega))
    · exact le_refl 0

lemma valFunNat_le_rem {H S A : ℕ}
    {Q : Fin H → Fin S → Fin A → Fin S → ℝ} {Kset : KnownSet H S A}
    (hQ : ValidKernel Q Kset) {g : Fin H → Fin S → Fin A → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ h s a, g h s a ≤ B) (π : Policy H S A) (t : ℕ) (s : Fin S) :
    valFunNat Q Kset g π t s ≤ ((H - t : ℕ) : ℝ) * B := by
  induction hd : H - t generalizing t s with
  | zero =>
    rw [valFunNat_ge Q Kset g π (by omega)]
    simp
  | succ d ih =>
    have hlt : t < H := by omega
    rw [valFunNat, dif_pos hlt]
    have hg1 : g ⟨t, hlt⟩ s (π ⟨t, hlt⟩ s) ≤ B := hg ⟨t, hlt⟩ s (π ⟨t, hlt⟩ s)
    have hnext : (if t + 1 < H ∧ (s, π ⟨t, hlt⟩ s) ∈ Kset ⟨t, hlt⟩ then
        ∑ s' : Fin S, Q ⟨t, hlt⟩ s (π ⟨t, hlt⟩ s) s' * valFunNat Q Kset g π (t + 1) s' else 0) ≤
        (d : ℝ) * B := by
      split_ifs with hc
      · calc ∑ s' : Fin S, Q ⟨t, hlt⟩ s (π ⟨t, hlt⟩ s) s' * valFunNat Q Kset g π (t + 1) s'
            ≤ ∑ s' : Fin S, Q ⟨t, hlt⟩ s (π ⟨t, hlt⟩ s) s' * ((H - (t + 1) : ℕ) : ℝ) * B := by
              refine Finset.sum_le_sum fun s' _ => ?_
              rw [mul_assoc]
              have hsub : H - (t + 1) = d := by omega
              rw [hsub]
              exact mul_le_mul_of_nonneg_left (ih (t + 1) s' hsub)
                ((hQ ⟨t, hlt⟩ s (π ⟨t, hlt⟩ s) hc.2).1 s')
          _ = (∑ s' : Fin S, Q ⟨t, hlt⟩ s (π ⟨t, hlt⟩ s) s') * (d : ℝ) * B := by
              rw [show H - (t + 1) = d by omega, ← Finset.sum_mul, ← Finset.sum_mul]
          _ = (d : ℝ) * B := by
              rw [(hQ ⟨t, hlt⟩ s (π ⟨t, hlt⟩ s) hc.2).2, one_mul]
      · positivity
    push_cast
    linarith

lemma trueVal_bounds {H S A : ℕ} (M : MDP H S A) (π : Policy H S A) (h : Fin H) (s : Fin S) :
    0 ≤ trueVal M π h s ∧ trueVal M π h s ≤ (H : ℝ) := by
  constructor
  · exact valFunNat_nonneg (M.validKernel _) M.r_nonneg π h.val s
  · have h1 := valFunNat_le_rem (M.validKernel (fullKnownSet H S A)) (B := 1) (by norm_num)
      M.r_le_one π h.val s
    have hle : ((H - h.val : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h.val
    unfold trueVal valFun
    linarith

lemma trueQ_bounds {H S A : ℕ} (M : MDP H S A) (π : Policy H S A)
    (h : Fin H) (s : Fin S) (a : Fin A) :
    0 ≤ trueQ M π h s a ∧ trueQ M π h s a ≤ (H : ℝ) := by
  unfold trueQ qFun
  constructor
  · apply add_nonneg (M.r_nonneg h s a)
    split_ifs
    · apply Finset.sum_nonneg
      intro s' _
      exact mul_nonneg (M.P_nonneg h s a s') (valFunNat_nonneg (M.validKernel _) M.r_nonneg π _ s')
    · exact le_refl 0
  · have h1 : M.r h s a ≤ 1 := M.r_le_one h s a
    have h2 : (if h.val + 1 < H ∧ (s, a) ∈ fullKnownSet H S A h then
        ∑ s' : Fin S, M.P h s a s' * valFunNat M.P (fullKnownSet H S A) M.r π (h.val + 1) s'
        else 0) ≤ ((H - (h.val + 1) : ℕ) : ℝ) := by
      split_ifs with hc
      · calc ∑ s' : Fin S, M.P h s a s' * valFunNat M.P (fullKnownSet H S A) M.r π (h.val + 1) s'
            ≤ ∑ s' : Fin S, M.P h s a s' * ((H - (h.val + 1) : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun s' _ => ?_
              have hv := valFunNat_le_rem (M.validKernel (fullKnownSet H S A)) (B := 1)
                (by norm_num) M.r_le_one π (h.val + 1) s'
              rw [mul_one] at hv
              exact mul_le_mul_of_nonneg_left hv (M.P_nonneg h s a s')
          _ = (∑ s' : Fin S, M.P h s a s') * ((H - (h.val + 1) : ℕ) : ℝ) :=
              (Finset.sum_mul _ _ _).symm
          _ = ((H - (h.val + 1) : ℕ) : ℝ) := by rw [M.P_sum_one, one_mul]
      · positivity
    have hle : (1 : ℝ) + ((H - (h.val + 1) : ℕ) : ℝ) ≤ (H : ℝ) := by
      have : 1 + (H - (h.val + 1)) ≤ H := by omega
      exact_mod_cast this
    linarith

lemma valFunNat_congr_suffix {H S A : ℕ}
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (π1 π2 : Policy H S A) (t : ℕ)
    (hπ : ∀ h : Fin H, t ≤ h.val → π1 h = π2 h) :
    ∀ s : Fin S, valFunNat Q Kset g π1 t s = valFunNat Q Kset g π2 t s := by
  induction hd : H - t generalizing t with
  | zero =>
    intro s
    rw [valFunNat_ge Q Kset g π1 (by omega), valFunNat_ge Q Kset g π2 (by omega)]
  | succ d ih =>
    intro s
    have hlt : t < H := by omega
    rw [valFunNat, valFunNat, dif_pos hlt, dif_pos hlt]
    dsimp only
    have hπt : π1 ⟨t, hlt⟩ = π2 ⟨t, hlt⟩ := hπ ⟨t, hlt⟩ (le_refl t)
    rw [hπt]
    congr 1
    split_ifs
    · refine Finset.sum_congr rfl fun s' _ => ?_
      rw [ih (t + 1) (fun h hh => hπ h (by omega)) (by omega) s']
    · rfl

-- One-step occupancy-value identity.
lemma sum_occStateNat_mul_valFunNat_step {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (π : Policy H S A) {t : ℕ} (ht : t < H) :
    ∑ s : Fin S, occStateNat s1 Q Kset π t s * valFunNat Q Kset g π t s =
    ∑ s : Fin S, occStateNat s1 Q Kset π t s * g ⟨t, ht⟩ s (π ⟨t, ht⟩ s) +
    if t + 1 < H then
      ∑ s' : Fin S, occStateNat s1 Q Kset π (t + 1) s' * valFunNat Q Kset g π (t + 1) s'
    else 0 := by
  have hstep : ∀ s : Fin S,
      occStateNat s1 Q Kset π t s * valFunNat Q Kset g π t s =
      occStateNat s1 Q Kset π t s * g ⟨t, ht⟩ s (π ⟨t, ht⟩ s) +
      if t + 1 < H then
        if (s, π ⟨t, ht⟩ s) ∈ Kset ⟨t, ht⟩ then
          ∑ s' : Fin S, occStateNat s1 Q Kset π t s * Q ⟨t, ht⟩ s (π ⟨t, ht⟩ s) s' *
            valFunNat Q Kset g π (t + 1) s'
        else 0
      else 0 := by
    intro s
    rw [valFunNat, dif_pos ht, mul_add]
    congr 1
    by_cases ht1 : t + 1 < H
    · rw [if_pos ht1]
      by_cases hmem : (s, π ⟨t, ht⟩ s) ∈ Kset ⟨t, ht⟩
      · rw [if_pos ⟨ht1, hmem⟩, if_pos hmem, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => by ring
      · rw [if_neg (by intro hc; exact hmem hc.2), if_neg hmem, mul_zero]
    · rw [if_neg ht1, if_neg (by intro hc; exact ht1 hc.1), mul_zero]
  simp_rw [hstep, Finset.sum_add_distrib]
  congr 1
  split_ifs with ht1
  · simp only [occStateNat, dif_pos ht]
    calc ∑ s : Fin S,
          (if (s, π ⟨t, ht⟩ s) ∈ Kset ⟨t, ht⟩ then
            ∑ s' : Fin S, occStateNat s1 Q Kset π t s * Q ⟨t, ht⟩ s (π ⟨t, ht⟩ s) s' *
              valFunNat Q Kset g π (t + 1) s'
          else 0)
        = ∑ s : Fin S, ∑ s' : Fin S,
          (if (s, π ⟨t, ht⟩ s) ∈ Kset ⟨t, ht⟩ then
            occStateNat s1 Q Kset π t s * Q ⟨t, ht⟩ s (π ⟨t, ht⟩ s) s'
          else 0) * valFunNat Q Kset g π (t + 1) s' := by
            refine Finset.sum_congr rfl fun s _ => ?_
            split_ifs <;> simp
      _ = ∑ s' : Fin S, (∑ s : Fin S,
          if (s, π ⟨t, ht⟩ s) ∈ Kset ⟨t, ht⟩ then
            occStateNat s1 Q Kset π t s * Q ⟨t, ht⟩ s (π ⟨t, ht⟩ s) s'
          else 0) * valFunNat Q Kset g π (t + 1) s' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ => (Finset.sum_mul _ _ _).symm
  · simp

-- Fundamental Occupancy-Value Duality for all stages [t0, H).
lemma occ_val_duality_from {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (π : Policy H S A) (t0 : ℕ) (ht0 : t0 ≤ H) :
    ∑ s : Fin S, occStateNat s1 Q Kset π t0 s * valFunNat Q Kset g π t0 s =
    ∑ t ∈ Finset.Ico t0 H,
      if ht : t < H then
        ∑ s : Fin S, occStateNat s1 Q Kset π t s * g ⟨t, ht⟩ s (π ⟨t, ht⟩ s)
      else 0 := by
  induction hd : H - t0 generalizing t0 with
  | zero =>
    have heq : t0 = H := by omega
    subst heq
    simp [valFunNat_ge Q Kset g π (le_refl t0)]
  | succ d ih =>
    have hlt : t0 < H := by omega
    rw [sum_occStateNat_mul_valFunNat_step s1 Q Kset g π hlt]
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt, dif_pos hlt]
    congr 1
    by_cases ht1 : t0 + 1 < H
    · rw [if_pos ht1]
      exact ih (t0 + 1) (by omega) (by omega)
    · rw [if_neg ht1]
      have heq : t0 + 1 = H := by omega
      rw [heq, Finset.Ico_self, Finset.sum_empty]

lemma occ_val_duality {H S A : ℕ} (s1 : Fin S) (hH : 0 < H)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (π : Policy H S A) :
    valFun Q Kset g π ⟨0, hH⟩ s1 =
    ∑ h : Fin H, ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q Kset π h s a * g h s a := by
  have h1 := occ_val_duality_from s1 Q Kset g π 0 (Nat.zero_le H)
  have hLHS : ∑ s : Fin S, occStateNat s1 Q Kset π 0 s * valFunNat Q Kset g π 0 s =
      valFun Q Kset g π ⟨0, hH⟩ s1 := by
    simp [occStateNat, valFun]
  rw [hLHS] at h1
  rw [h1, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range (f := fun t => if ht : t < H then
      ∑ s : Fin S, occStateNat s1 Q Kset π t s * g ⟨t, ht⟩ s (π ⟨t, ht⟩ s) else 0)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [dif_pos h.isLt]
  exact (sum_occSA_mul s1 Q Kset π h (g h)).symm

-- General unrolling inequality on an absorbing MDP M(Q, Kset):
-- If f_t(s) <= phi_t(s, pi_t(s)) + c * (if (s, pi_t(s)) in Kset t then <Q_t, f_{t+1}> else 0)
-- with f_H = 0, then <d_{t0}, f_{t0}> <= sum_{t=t0}^{H-1} c^(t - t0) <d_t, phi_t>.
lemma absorbing_unroll_le {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (hQ : ValidKernel Q Kset) (π : Policy H S A)
    (f : ℕ → Fin S → ℝ) (phi : Fin H → Fin S → Fin A → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (t0 : ℕ) (ht0 : t0 ≤ H)
    (hfH : ∀ s, f H s = 0)
    (hstep : ∀ (t : ℕ) (ht : t < H), t0 ≤ t → ∀ s : Fin S,
      f t s ≤ phi ⟨t, ht⟩ s (π ⟨t, ht⟩ s) +
        c * (if (s, π ⟨t, ht⟩ s) ∈ Kset ⟨t, ht⟩ then
          ∑ s' : Fin S, Q ⟨t, ht⟩ s (π ⟨t, ht⟩ s) s' * f (t + 1) s'
        else 0)) :
    ∑ s : Fin S, occStateNat s1 Q Kset π t0 s * f t0 s ≤
    ∑ t ∈ Finset.Ico t0 H,
      if ht : t < H then
        c ^ (t - t0) * ∑ s : Fin S, occStateNat s1 Q Kset π t s * phi ⟨t, ht⟩ s (π ⟨t, ht⟩ s)
      else 0 := by
  -- Prove weighted telescoping for any k >= t0, then specialize at k = t0.
  suffices hgen : ∀ (k : ℕ), t0 ≤ k → k ≤ H →
      c ^ (k - t0) * ∑ s : Fin S, occStateNat s1 Q Kset π k s * f k s ≤
      ∑ t ∈ Finset.Ico k H,
        if ht : t < H then
          c ^ (t - t0) * ∑ s : Fin S, occStateNat s1 Q Kset π t s * phi ⟨t, ht⟩ s (π ⟨t, ht⟩ s)
        else 0 by
    have := hgen t0 (le_refl t0) ht0
    simpa using this
  intro k htk hkH
  induction hd : H - k generalizing k with
  | zero =>
    have heq : k = H := by omega
    subst heq
    simp [hfH]
  | succ d ih =>
    have hlt : k < H := by omega
    have hone : ∑ s : Fin S, occStateNat s1 Q Kset π k s * f k s ≤
        ∑ s : Fin S, occStateNat s1 Q Kset π k s * phi ⟨k, hlt⟩ s (π ⟨k, hlt⟩ s) +
        c * ∑ s' : Fin S, occStateNat s1 Q Kset π (k + 1) s' * f (k + 1) s' := by
      calc ∑ s : Fin S, occStateNat s1 Q Kset π k s * f k s
          ≤ ∑ s : Fin S, occStateNat s1 Q Kset π k s *
              (phi ⟨k, hlt⟩ s (π ⟨k, hlt⟩ s) +
                c * (if (s, π ⟨k, hlt⟩ s) ∈ Kset ⟨k, hlt⟩ then
                  ∑ s' : Fin S, Q ⟨k, hlt⟩ s (π ⟨k, hlt⟩ s) s' * f (k + 1) s'
                else 0)) := by
              refine Finset.sum_le_sum fun s _ =>
                mul_le_mul_of_nonneg_left (hstep k hlt htk s) (occStateNat_nonneg s1 hQ π k s)
        _ = ∑ s : Fin S, occStateNat s1 Q Kset π k s * phi ⟨k, hlt⟩ s (π ⟨k, hlt⟩ s) +
            c * ∑ s : Fin S,
              if (s, π ⟨k, hlt⟩ s) ∈ Kset ⟨k, hlt⟩ then
                ∑ s' : Fin S, occStateNat s1 Q Kset π k s * Q ⟨k, hlt⟩ s (π ⟨k, hlt⟩ s) s' * f (k + 1) s'
              else 0 := by
              have hexp : ∀ s : Fin S,
                  occStateNat s1 Q Kset π k s *
                    (phi ⟨k, hlt⟩ s (π ⟨k, hlt⟩ s) +
                      c * (if (s, π ⟨k, hlt⟩ s) ∈ Kset ⟨k, hlt⟩ then
                        ∑ s' : Fin S, Q ⟨k, hlt⟩ s (π ⟨k, hlt⟩ s) s' * f (k + 1) s'
                      else 0)) =
                  occStateNat s1 Q Kset π k s * phi ⟨k, hlt⟩ s (π ⟨k, hlt⟩ s) +
                  c * (if (s, π ⟨k, hlt⟩ s) ∈ Kset ⟨k, hlt⟩ then
                    ∑ s' : Fin S, occStateNat s1 Q Kset π k s * Q ⟨k, hlt⟩ s (π ⟨k, hlt⟩ s) s' *
                      f (k + 1) s'
                  else 0) := by
                intro s
                split_ifs
                · rw [mul_add, Finset.mul_sum]; congr 1; rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s' _ => by ring
                · ring
              simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = ∑ s : Fin S, occStateNat s1 Q Kset π k s * phi ⟨k, hlt⟩ s (π ⟨k, hlt⟩ s) +
            c * ∑ s' : Fin S, occStateNat s1 Q Kset π (k + 1) s' * f (k + 1) s' := by
              congr 2
              simp only [occStateNat, dif_pos hlt]
              calc ∑ s : Fin S,
                    (if (s, π ⟨k, hlt⟩ s) ∈ Kset ⟨k, hlt⟩ then
                      ∑ s' : Fin S, occStateNat s1 Q Kset π k s * Q ⟨k, hlt⟩ s (π ⟨k, hlt⟩ s) s' *
                        f (k + 1) s'
                    else 0)
                  = ∑ s : Fin S, ∑ s' : Fin S,
                    (if (s, π ⟨k, hlt⟩ s) ∈ Kset ⟨k, hlt⟩ then
                      occStateNat s1 Q Kset π k s * Q ⟨k, hlt⟩ s (π ⟨k, hlt⟩ s) s'
                    else 0) * f (k + 1) s' := by
                      refine Finset.sum_congr rfl fun s _ => ?_
                      split_ifs <;> simp
                _ = ∑ s' : Fin S, (∑ s : Fin S,
                    if (s, π ⟨k, hlt⟩ s) ∈ Kset ⟨k, hlt⟩ then
                      occStateNat s1 Q Kset π k s * Q ⟨k, hlt⟩ s (π ⟨k, hlt⟩ s) s'
                    else 0) * f (k + 1) s' := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun s' _ => (Finset.sum_mul _ _ _).symm
    have hpow_nn : 0 ≤ c ^ (k - t0) := pow_nonneg hc _
    have hpow_step : c ^ (k - t0) * c = c ^ (k + 1 - t0) := by
      have : k + 1 - t0 = (k - t0) + 1 := by omega
      rw [this, pow_succ]
    have hmul := mul_le_mul_of_nonneg_left hone hpow_nn
    rw [mul_add, ← mul_assoc, hpow_step] at hmul
    have hrec := ih (k + 1) (by omega) (by omega) (by omega)
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt, dif_pos hlt]
    linarith

-- ============================================================================
-- Section 5: Backward Induction Optimal Value and Optimal Policy over SurvSet
-- ============================================================================

noncomputable def optValNat {H S A : ℕ}
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (As : SurvSet H S A)
    (hAs : ValidSurvSet As) (t : ℕ) (s : Fin S) : ℝ :=
  if ht : t < H then
    let h : Fin H := ⟨t, ht⟩
    Finset.sup' (As h s) (hAs h s) fun a =>
      g h s a +
        if t + 1 < H ∧ (s, a) ∈ Kset h then
          ∑ s' : Fin S, Q h s a s' * optValNat Q Kset g As hAs (t + 1) s'
        else 0
  else 0
termination_by H - t

noncomputable def optQ {H S A : ℕ}
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (As : SurvSet H S A)
    (hAs : ValidSurvSet As) (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  g h s a +
    if h.val + 1 < H ∧ (s, a) ∈ Kset h then
      ∑ s' : Fin S, Q h s a s' * optValNat Q Kset g As hAs (h.val + 1) s'
    else 0

-- Deterministic argmax over a nonempty Finset (Fin A) by explicit list fold (unit-cost ops).
noncomputable def argmaxFinset {A : ℕ} (f : Fin A → ℝ) (Sset : Finset (Fin A))
    (hne : Sset.Nonempty) : Fin A :=
  (Finset.exists_max_image Sset f hne).choose

lemma argmaxFinset_mem {A : ℕ} (f : Fin A → ℝ) (Sset : Finset (Fin A)) (hne : Sset.Nonempty) :
    argmaxFinset f Sset hne ∈ Sset :=
  (Finset.exists_max_image Sset f hne).choose_spec.1

lemma argmaxFinset_max {A : ℕ} (f : Fin A → ℝ) (Sset : Finset (Fin A)) (hne : Sset.Nonempty)
    {a : Fin A} (ha : a ∈ Sset) :
    f a ≤ f (argmaxFinset f Sset hne) :=
  (Finset.exists_max_image Sset f hne).choose_spec.2 a ha

lemma argmaxFinset_eq_sup' {A : ℕ} (f : Fin A → ℝ) (Sset : Finset (Fin A)) (hne : Sset.Nonempty) :
    f (argmaxFinset f Sset hne) = Finset.sup' Sset hne f := by
  apply le_antisymm
  · exact Finset.le_sup' f (argmaxFinset_mem f Sset hne)
  · exact Finset.sup'_le hne f fun a ha => argmaxFinset_max f Sset hne ha

noncomputable def optPolicy {H S A : ℕ}
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (As : SurvSet H S A)
    (hAs : ValidSurvSet As) : Policy H S A :=
  fun h s => argmaxFinset (optQ Q Kset g As hAs h s) (As h s) (hAs h s)

lemma optPolicy_mem {H S A : ℕ}
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (As : SurvSet H S A) (hAs : ValidSurvSet As) :
    InSurvSet As (optPolicy Q Kset g As hAs) :=
  fun h s => argmaxFinset_mem _ (As h s) (hAs h s)

lemma valFunNat_le_optValNat {H S A : ℕ}
    {Q : Fin H → Fin S → Fin A → Fin S → ℝ} {Kset : KnownSet H S A}
    (hQ : ValidKernel Q Kset) (g : Fin H → Fin S → Fin A → ℝ)
    (As : SurvSet H S A) (hAs : ValidSurvSet As)
    {π : Policy H S A} (hπ : InSurvSet As π) (t : ℕ) (s : Fin S) :
    valFunNat Q Kset g π t s ≤ optValNat Q Kset g As hAs t s := by
  induction hd : H - t generalizing t s with
  | zero =>
    rw [valFunNat_ge Q Kset g π (by omega), optValNat, dif_neg (by omega)]
  | succ d ih =>
    have hlt : t < H := by omega
    rw [valFunNat, optValNat, dif_pos hlt, dif_pos hlt]
    dsimp only
    have hmem : π ⟨t, hlt⟩ s ∈ As ⟨t, hlt⟩ s := hπ ⟨t, hlt⟩ s
    refine le_trans ?_ (Finset.le_sup' (f := fun a =>
        g ⟨t, hlt⟩ s a +
          if t + 1 < H ∧ (s, a) ∈ Kset ⟨t, hlt⟩ then
            ∑ s' : Fin S, Q ⟨t, hlt⟩ s a s' * optValNat Q Kset g As hAs (t + 1) s'
          else 0) hmem)
    apply add_le_add_left
    split_ifs with hc
    · refine Finset.sum_le_sum fun s' _ =>
        mul_le_mul_of_nonneg_left (ih (t + 1) s' (by omega))
          ((hQ ⟨t, hlt⟩ s (π ⟨t, hlt⟩ s) hc.2).1 s')
    · exact le_refl 0

lemma valFunNat_optPolicy_eq {H S A : ℕ}
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (t : ℕ) (s : Fin S) :
    valFunNat Q Kset g (optPolicy Q Kset g As hAs) t s = optValNat Q Kset g As hAs t s := by
  induction hd : H - t generalizing t s with
  | zero =>
    rw [valFunNat_ge Q Kset g _ (by omega), optValNat, dif_neg (by omega)]
  | succ d ih =>
    have hlt : t < H := by omega
    rw [valFunNat, optValNat, dif_pos hlt, dif_pos hlt]
    dsimp only
    have heq : (if t + 1 < H ∧ (s, optPolicy Q Kset g As hAs ⟨t, hlt⟩ s) ∈ Kset ⟨t, hlt⟩ then
        ∑ s' : Fin S, Q ⟨t, hlt⟩ s (optPolicy Q Kset g As hAs ⟨t, hlt⟩ s) s' *
          valFunNat Q Kset g (optPolicy Q Kset g As hAs) (t + 1) s'
      else 0) =
      (if t + 1 < H ∧ (s, optPolicy Q Kset g As hAs ⟨t, hlt⟩ s) ∈ Kset ⟨t, hlt⟩ then
        ∑ s' : Fin S, Q ⟨t, hlt⟩ s (optPolicy Q Kset g As hAs ⟨t, hlt⟩ s) s' *
          optValNat Q Kset g As hAs (t + 1) s'
      else 0) := by
      split_ifs
      · refine Finset.sum_congr rfl fun s' _ => by rw [ih (t + 1) s' (by omega)]
      · rfl
    rw [heq]
    exact argmaxFinset_eq_sup' (optQ Q Kset g As hAs ⟨t, hlt⟩ s) (As ⟨t, hlt⟩ s) (hAs ⟨t, hlt⟩ s)

-- Global optimal policy piStar, V*, Q* for true MDP M (given 0 < A).
lemma validFullSurvSet {H S A : ℕ} (hA : 0 < A) : ValidSurvSet (fullSurvSet H S A) :=
  fun _ _ => ⟨⟨0, hA⟩, Finset.mem_univ _⟩

noncomputable def piStar {H S A : ℕ} (M : MDP H S A) (hA : 0 < A) : Policy H S A :=
  optPolicy M.P (fullKnownSet H S A) M.r (fullSurvSet H S A) (validFullSurvSet hA)

noncomputable def vStar {H S A : ℕ} (M : MDP H S A) (hA : 0 < A) (h : Fin H) (s : Fin S) : ℝ :=
  trueVal M (piStar M hA) h s

noncomputable def qStar {H S A : ℕ} (M : MDP H S A) (hA : 0 < A)
    (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  trueQ M (piStar M hA) h s a

noncomputable def vStarInit {H S A : ℕ} (M : MDP H S A) (hH : 0 < H) (hA : 0 < A) : ℝ :=
  trueValInit M hH (piStar M hA)

lemma trueVal_le_vStar {H S A : ℕ} (M : MDP H S A) (hA : 0 < A)
    (π : Policy H S A) (h : Fin H) (s : Fin S) :
    trueVal M π h s ≤ vStar M hA h s := by
  unfold vStar trueVal valFun piStar
  rw [valFunNat_optPolicy_eq]
  exact valFunNat_le_optValNat (M.validKernel _) M.r (fullSurvSet H S A) (validFullSurvSet hA)
    (fun _ _ => Finset.mem_univ _) h.val s

lemma qStar_le_vStar {H S A : ℕ} (M : MDP H S A) (hA : 0 < A)
    (h : Fin H) (s : Fin S) (a : Fin A) :
    qStar M hA h s a ≤ vStar M hA h s := by
  unfold qStar vStar trueQ trueVal valFun qFun piStar
  rw [valFunNat_optPolicy_eq]
  have heq : (if h.val + 1 < H ∧ (s, a) ∈ fullKnownSet H S A h then
      ∑ s' : Fin S, M.P h s a s' *
        valFunNat M.P (fullKnownSet H S A) M.r
          (optPolicy M.P (fullKnownSet H S A) M.r (fullSurvSet H S A) (validFullSurvSet hA))
          (h.val + 1) s'
    else 0) =
    (if h.val + 1 < H ∧ (s, a) ∈ fullKnownSet H S A h then
      ∑ s' : Fin S, M.P h s a s' *
        optValNat M.P (fullKnownSet H S A) M.r (fullSurvSet H S A) (validFullSurvSet hA)
          (h.val + 1) s'
    else 0) := by
    split_ifs
    · refine Finset.sum_congr rfl fun s' _ => by rw [valFunNat_optPolicy_eq]
    · rfl
  rw [heq, optValNat, dif_pos h.isLt]
  exact Finset.le_sup' (f := fun a' => M.r h s a' +
      if h.val + 1 < H ∧ (s, a') ∈ fullKnownSet H S A h then
        ∑ s' : Fin S, M.P h s a' s' *
          optValNat M.P (fullKnownSet H S A) M.r (fullSurvSet H S A) (validFullSurvSet hA)
            (h.val + 1) s'
      else 0) (Finset.mem_univ a)

-- ============================================================================
-- Section 6: Lemma 11 (Law of Total Variance, Purely Algebraic Proof)
-- ============================================================================

-- Second moment of cumulative reward-to-go M2_t(s) = E[(sum_{j=t}^{H-1} r_j)^2 | s_t = s].
def secondMomentNat {H S A : ℕ} (M : MDP H S A) (π : Policy H S A) (t : ℕ) (s : Fin S) : ℝ :=
  if ht : t < H then
    let h : Fin H := ⟨t, ht⟩
    let a := π h s
    let rv := M.r h s a
    if t + 1 < H then
      rv ^ 2 +
      2 * rv * (∑ s' : Fin S, M.P h s a s' * valFunNat M.P (fullKnownSet H S A) M.r π (t + 1) s') +
      ∑ s' : Fin S, M.P h s a s' * secondMomentNat M π (t + 1) s'
    else
      rv ^ 2
  else 0
termination_by H - t

lemma secondMomentNat_le_sq_rem {H S A : ℕ} (M : MDP H S A) (π : Policy H S A)
    (t : ℕ) (s : Fin S) :
    secondMomentNat M π t s ≤ ((H - t : ℕ) : ℝ) ^ 2 := by
  induction hd : H - t generalizing t s with
  | zero =>
    rw [secondMomentNat, dif_neg (by omega)]
    positivity
  | succ d ih =>
    have hlt : t < H := by omega
    rw [secondMomentNat, dif_pos hlt]
    set a := π ⟨t, hlt⟩ s
    have hr0 : 0 ≤ M.r ⟨t, hlt⟩ s a := M.r_nonneg _ _ _
    have hr1 : M.r ⟨t, hlt⟩ s a ≤ 1 := M.r_le_one _ _ _
    split_ifs with ht1
    · have hv_le : ∑ s' : Fin S, M.P ⟨t, hlt⟩ s a s' *
          valFunNat M.P (fullKnownSet H S A) M.r π (t + 1) s' ≤ (d : ℝ) := by
        calc ∑ s' : Fin S, M.P ⟨t, hlt⟩ s a s' *
              valFunNat M.P (fullKnownSet H S A) M.r π (t + 1) s'
            ≤ ∑ s' : Fin S, M.P ⟨t, hlt⟩ s a s' * (d : ℝ) := by
              refine Finset.sum_le_sum fun s' _ => ?_
              have hv := valFunNat_le_rem (M.validKernel (fullKnownSet H S A)) (B := 1)
                (by norm_num) M.r_le_one π (t + 1) s'
              rw [mul_one, show H - (t + 1) = d by omega] at hv
              exact mul_le_mul_of_nonneg_left hv (M.P_nonneg _ _ _ _)
          _ = (d : ℝ) := by rw [← Finset.sum_mul, M.P_sum_one, one_mul]
      have hm_le : ∑ s' : Fin S, M.P ⟨t, hlt⟩ s a s' * secondMomentNat M π (t + 1) s' ≤
          (d : ℝ) ^ 2 := by
        calc ∑ s' : Fin S, M.P ⟨t, hlt⟩ s a s' * secondMomentNat M π (t + 1) s'
            ≤ ∑ s' : Fin S, M.P ⟨t, hlt⟩ s a s' * (d : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun s' _ => ?_
              have hm := ih (t + 1) s' (by omega)
              exact mul_le_mul_of_nonneg_left hm (M.P_nonneg _ _ _ _)
          _ = (d : ℝ) ^ 2 := by rw [← Finset.sum_mul, M.P_sum_one, one_mul]
      have hcast : ((d + 1 : ℕ) : ℝ) ^ 2 = (1 + (d : ℝ)) ^ 2 := by push_cast; ring
      rw [hcast]
      nlinarith
    · have hcast : ((d + 1 : ℕ) : ℝ) ≥ 1 := by exact_mod_cast (by omega : 1 ≤ d + 1)
      nlinarith

-- Variance-to-go identity: U_t(s) = M2_t(s) - V_t(s)^2 satisfies
-- U_t(s) = Var_{P_t}(V_{t+1}) + <P_t, U_{t+1}> for t + 1 < H, and U_{H-1}(s) = 0.
lemma cond_var_bellman_eq {H S A : ℕ} (M : MDP H S A) (π : Policy H S A)
    {t : ℕ} (ht1 : t + 1 < H) (s : Fin S) :
    let ht : t < H := by omega
    let h : Fin H := ⟨t, ht⟩
    let a := π h s
    let Vnext : Fin S → ℝ := valFunNat M.P (fullKnownSet H S A) M.r π (t + 1)
    let U : ℕ → Fin S → ℝ := fun k x =>
      secondMomentNat M π k x - (valFunNat M.P (fullKnownSet H S A) M.r π k x) ^ 2
    U t s = varDist (M.P h s a) Vnext + ∑ s' : Fin S, M.P h s a s' * U (t + 1) s' := by
  intro ht h a Vnext U
  have hM2 : secondMomentNat M π t s =
      M.r h s a ^ 2 + 2 * M.r h s a * iprod (M.P h s a) Vnext +
      ∑ s' : Fin S, M.P h s a s' * secondMomentNat M π (t + 1) s' := by
    rw [secondMomentNat, dif_pos ht, if_pos ht1]
    rfl
  have hV : valFunNat M.P (fullKnownSet H S A) M.r π t s =
      M.r h s a + iprod (M.P h s a) Vnext := by
    rw [valFunNat, dif_pos ht]
    dsimp only
    rw [if_pos ⟨ht1, Finset.mem_univ _⟩]
    rfl
  have hvar : varDist (M.P h s a) Vnext =
      iprod (M.P h s a) (fun s' => Vnext s' ^ 2) - (iprod (M.P h s a) Vnext) ^ 2 :=
    varDist_eq_second_sub_sq (M.P_sum_one h s a)
  have hUsum : ∑ s' : Fin S, M.P h s a s' * U (t + 1) s' =
      ∑ s' : Fin S, M.P h s a s' * secondMomentNat M π (t + 1) s' -
      iprod (M.P h s a) (fun s' => Vnext s' ^ 2) := by
    simp only [U, Vnext, iprod, mul_sub, Finset.sum_sub_distrib]
  change secondMomentNat M π t s - (valFunNat M.P (fullKnownSet H S A) M.r π t s) ^ 2 = _
  rw [hM2, hV, hvar, hUsum]
  ring

theorem lemma11_law_of_total_variance {H S A : ℕ} (M : MDP H S A) (π : Policy H S A)
    (h0 : Fin H) :
    (∑ t ∈ Finset.Ico h0.val (H - 1),
      if ht : t + 1 < H then
        ∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π t s *
          varDist (M.P ⟨t, by omega⟩ s (π ⟨t, by omega⟩ s))
            (valFunNat M.P (fullKnownSet H S A) M.r π (t + 1))
      else 0) ≤ (H : ℝ) ^ 2 := by
  let U : ℕ → Fin S → ℝ := fun k x =>
    secondMomentNat M π k x - (valFunNat M.P (fullKnownSet H S A) M.r π k x) ^ 2
  have hH_pos : 0 < H := Nat.lt_of_le_of_lt (Nat.zero_le _) h0.isLt
  -- Show by induction on (H - 1) - k that sum_{t in Ico k (H-1)} <d_t, Var> = <d_k, U_k> - <d_{H-1}, U_{H-1}>.
  have hteles : ∀ (k : ℕ), k ≤ H - 1 →
      (∑ t ∈ Finset.Ico k (H - 1),
        if ht : t + 1 < H then
          ∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π t s *
            varDist (M.P ⟨t, by omega⟩ s (π ⟨t, by omega⟩ s))
              (valFunNat M.P (fullKnownSet H S A) M.r π (t + 1))
        else 0) =
      ∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π k s * U k s := by
    intro k hk
    induction hd : (H - 1) - k generalizing k with
    | zero =>
      have heq : k = H - 1 := by omega
      subst heq
      rw [Finset.Ico_self, Finset.sum_empty]
      symm
      apply Finset.sum_eq_zero
      intro s _
      have hU_zero : U (H - 1) s = 0 := by
        have hlt : H - 1 < H := by omega
        have hn : ¬ (H - 1 + 1 < H) := by omega
        simp only [U]
        rw [secondMomentNat, dif_pos hlt, if_neg hn, valFunNat, dif_pos hlt]
        dsimp only
        rw [if_neg (by intro hc; exact hn hc.1), add_zero]
        ring
      rw [hU_zero, mul_zero]
    | succ d ih =>
      have hk_lt : k < H - 1 := by omega
      have hk1 : k + 1 < H := by omega
      have hkt : k < H := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hk_lt, dif_pos hk1, ih (k + 1) (by omega) (by omega)]
      have hstep : ∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π k s * U k s =
          ∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π k s *
            varDist (M.P ⟨k, hkt⟩ s (π ⟨k, hkt⟩ s))
              (valFunNat M.P (fullKnownSet H S A) M.r π (k + 1)) +
          ∑ s' : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π (k + 1) s' * U (k + 1) s' := by
        have h1 : ∀ s : Fin S,
            occStateNat M.s1 M.P (fullKnownSet H S A) π k s * U k s =
            occStateNat M.s1 M.P (fullKnownSet H S A) π k s *
              varDist (M.P ⟨k, hkt⟩ s (π ⟨k, hkt⟩ s))
                (valFunNat M.P (fullKnownSet H S A) M.r π (k + 1)) +
            ∑ s' : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π k s *
              M.P ⟨k, hkt⟩ s (π ⟨k, hkt⟩ s) s' * U (k + 1) s' := by
          intro s
          have hbell : U k s =
              varDist (M.P ⟨k, hkt⟩ s (π ⟨k, hkt⟩ s))
                (valFunNat M.P (fullKnownSet H S A) M.r π (k + 1)) +
              ∑ s' : Fin S, M.P ⟨k, hkt⟩ s (π ⟨k, hkt⟩ s) s' * U (k + 1) s' :=
            cond_var_bellman_eq M π hk1 s
          rw [hbell, mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun s' _ => by ring
        simp_rw [h1, Finset.sum_add_distrib]
        congr 1
        simp only [occStateNat, dif_pos hkt, fullKnownSet, Finset.mem_univ, if_true]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => (Finset.sum_mul _ _ _).symm
      rw [hstep]
  have hh0 : h0.val ≤ H - 1 := by omega
  rw [hteles h0.val hh0]
  calc ∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π h0.val s * U h0.val s
      ≤ ∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π h0.val s * (H : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun s _ => ?_
        apply mul_le_mul_of_nonneg_left _ (occStateNat_nonneg M.s1 (M.validKernel _) π h0.val s)
        have hM2 := secondMomentNat_le_sq_rem M π h0.val s
        have hsub : ((H - h0.val : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h0.val
        have hsq : ((H - h0.val : ℕ) : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 := by
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsub 2
        have hv_sq : 0 ≤ (valFunNat M.P (fullKnownSet H S A) M.r π h0.val s) ^ 2 := sq_nonneg _
        simp only [U]
        linarith
    _ = (∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π h0.val s) * (H : ℝ) ^ 2 :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (H : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (occStateNat_sum_le_one M.s1 (M.validKernel _) π h0.val)
          (sq_nonneg _)
    _ = (H : ℝ) ^ 2 := one_mul _

-- ############################################################################
-- Module: S03_Planning
-- ############################################################################

-- ============================================================================
-- Section 1: Elementary Log Inequality for Frank-Wolfe (Lemma 2 Helper)
-- ============================================================================

lemma log_one_add_ge_sub_sq {u : ℝ} (hu : -(1 : ℝ) / 2 ≤ u) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  by_cases hu0 : 0 ≤ u
  · have h1 : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      have hdiff : (1 - (1 + u)⁻¹) - (u - u ^ 2) = u ^ 3 / (1 + u) := by
        field_simp
        ring
      have hnn : 0 ≤ u ^ 3 / (1 + u) := by positivity
      linarith
    linarith
  · push_neg at hu0
    set v := -u
    have hv0 : 0 < v := by linarith
    have hv_half : v ≤ (1 : ℝ) / 2 := by linarith
    have hvv_nn : 0 ≤ v + v ^ 2 := by positivity
    have hexp : 1 + (v + v ^ 2) + (v + v ^ 2) ^ 2 / 2 ≤ Real.exp (v + v ^ 2) := by
      have h := Real.sum_le_exp_of_nonneg hvv_nn 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      linarith
    have h1mv_pos : 0 < 1 - v := by linarith
    have hpoly : 1 ≤ (1 - v) * (1 + (v + v ^ 2) + (v + v ^ 2) ^ 2 / 2) := by
      have hid : (1 - v) * (1 + (v + v ^ 2) + (v + v ^ 2) ^ 2 / 2) - 1 =
          v ^ 2 / 2 * (1 - v - v ^ 2 - v ^ 3) := by ring
      have hv2 : v ^ 2 ≤ (1 : ℝ) / 4 := by nlinarith
      have hv3 : v ^ 3 ≤ (1 : ℝ) / 8 := by nlinarith
      have hfac : 0 ≤ 1 - v - v ^ 2 - v ^ 3 := by linarith
      have hnn : 0 ≤ v ^ 2 / 2 * (1 - v - v ^ 2 - v ^ 3) := by positivity
      linarith
    have hmul : 1 ≤ (1 - v) * Real.exp (v + v ^ 2) :=
      le_trans hpoly (mul_le_mul_of_nonneg_left hexp (le_of_lt h1mv_pos))
    have hle_exp : Real.exp (-(v + v ^ 2)) ≤ 1 - v := by
      rw [Real.exp_neg]
      have hexp_pos : 0 < Real.exp (v + v ^ 2) := Real.exp_pos _
      rw [inv_le_iff_one_le_mul₀ hexp_pos]
      linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hle_exp
    rw [Real.log_exp] at hlog
    have hsub1 : -(v + v ^ 2) = u - u ^ 2 := by simp only [v]; ring
    have hsub2 : 1 - v = 1 + u := by simp only [v]; ring
    rw [hsub1, hsub2] at hlog
    exact hlog

-- ============================================================================
-- Section 2: Executable DP Oracle and Forward Occupancy with Unit-Cost Work
-- ============================================================================

-- Generic linear objective over surviving policies induced by an absorbing MDP M(Q, Kset).
structure DesignOracle (H S A D : ℕ) (As : SurvSet H S A) (x : Policy H S A → Fin D → ℝ) where
  solve : (Fin D → ℝ) → Policy H S A × (Fin D → ℝ) × ℕ
  workBound : ℕ
  mem_surv : ∀ g, InSurvSet As (solve g).1
  vec_eq : ∀ g, (solve g).2.1 = x (solve g).1
  opt : ∀ g, (∀ i, 0 ≤ g i) → ∀ π, InSurvSet As π →
    ∑ i : Fin D, g i * x π i ≤ ∑ i : Fin D, g i * (solve g).2.1 i
  work_le : ∀ g, (solve g).2.2 ≤ workBound

-- Executable backward induction over surviving actions (exact optPolicy + O(H S^2 A) work).
noncomputable def dpBackwardWork {H S A : ℕ}
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (g : Fin H → Fin S → Fin A → ℝ) (As : SurvSet H S A) (hAs : ValidSurvSet As) :
    Policy H S A × ℕ :=
  -- Each stage h, state s, action a computes <Q_h(.|s,a), V_{h+1}> (2*S ops) + 1 add;
  -- max over a in As h s takes <= A comparisons. Total <= H * S * A * (2 * S + 3).
  (optPolicy Q Kset g As hAs, H * S * A * (2 * S + 3))

-- Executable forward occupancy evaluation (exact occState + O(H S^2 + D) work).
noncomputable def forwardEvalWork {H S A D : ℕ}
    (x : Policy H S A → Fin D → ℝ) (π : Policy H S A) :
    (Fin D → ℝ) × ℕ :=
  (x π, 2 * H * S * S + D)

-- State mode design map at stage h: D = S, x(pi)_s = d^pi_h(s; M(Q, Kset)).
def stateModeVec {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (h : Fin H) (π : Policy H S A) (s : Fin S) : ℝ :=
  occState s1 Q Kset π h s

def stateModeReward {H S A : ℕ} (h : Fin H) (g : Fin S → ℝ) :
    Fin H → Fin S → Fin A → ℝ :=
  fun t s _ => if t = h then g s else 0

lemma stateMode_val_eq {H S A : ℕ} (s1 : Fin S) (hH : 0 < H)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (h : Fin H) (g : Fin S → ℝ) (π : Policy H S A) :
    valFun Q Kset (stateModeReward h g) π ⟨0, hH⟩ s1 =
    ∑ s : Fin S, g s * stateModeVec s1 Q Kset h π s := by
  rw [occ_val_duality s1 hH Q Kset (stateModeReward h g) π]
  unfold stateModeReward stateModeVec
  have h1 : ∀ t : Fin H,
      (∑ s : Fin S, ∑ a : Fin A, occSA s1 Q Kset π t s a * (if t = h then g s else 0)) =
      if t = h then ∑ s : Fin S, g s * occState s1 Q Kset π h s else 0 := by
    intro t
    by_cases hth : t = h
    · subst hth
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_mul, sum_occSA_eq_occState, mul_comm]
    · simp [hth]
  simp_rw [h1]
  simp

noncomputable def mkStateModeOracle {H S A : ℕ} (s1 : Fin S) (hH : 0 < H)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (hQ : ValidKernel Q Kset) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (h : Fin H) : DesignOracle H S A S As (stateModeVec s1 Q Kset h) where
  solve g :=
    let (π, o1) := dpBackwardWork Q Kset (stateModeReward h g) As hAs
    let (v, o2) := forwardEvalWork (stateModeVec s1 Q Kset h) π
    (π, v, o1 + o2 + H * S * A)
  workBound := H * S * A * (2 * S + 4) + 2 * H * S * S + S
  mem_surv g := optPolicy_mem Q Kset (stateModeReward h g) As hAs
  vec_eq _ := rfl
  opt g _ π hπ := by
    dsimp only [dpBackwardWork, forwardEvalWork]
    rw [← stateMode_val_eq s1 hH Q Kset h g π, ← stateMode_val_eq s1 hH Q Kset h g]
    unfold valFun
    rw [valFunNat_optPolicy_eq]
    exact valFunNat_le_optValNat hQ (stateModeReward h g) As hAs hπ 0 s1
  work_le _ := by
    dsimp only [dpBackwardWork, forwardEvalWork]
    ring_nf
    omega

-- Joint mode indexing bijection between Fin ((H - 1) * S * A) and Fin (H - 1) × Fin S × Fin A.
def jointEquiv (H S A : ℕ) : Fin ((H - 1) * S * A) ≃ (Fin (H - 1) × Fin S × Fin A) :=
  (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin A)))).trans
    (Equiv.prodAssoc (Fin (H - 1)) (Fin S) (Fin A))

def jointModeVec {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (KA : KnownSet H S A) (π : Policy H S A) (idx : Fin ((H - 1) * S * A)) : ℝ :=
  let (t, s, a) := jointEquiv H S A idx
  let h : Fin H := ⟨t.val, by omega⟩
  if (s, a) ∈ KA h then occSA s1 Q Kset π h s a else 0

def jointModeReward {H S A : ℕ} (KA : KnownSet H S A)
    (g : Fin ((H - 1) * S * A) → ℝ) (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  if ht : h.val < H - 1 then
    if (s, a) ∈ KA h then
      g ((jointEquiv H S A).symm (⟨h.val, ht⟩, s, a))
    else 0
  else 0

lemma jointMode_val_eq {H S A : ℕ} (s1 : Fin S) (hH : 0 < H)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (KA : KnownSet H S A) (g : Fin ((H - 1) * S * A) → ℝ) (π : Policy H S A) :
    valFun Q Kset (jointModeReward KA g) π ⟨0, hH⟩ s1 =
    ∑ idx : Fin ((H - 1) * S * A), g idx * jointModeVec s1 Q Kset KA π idx := by
  rw [occ_val_duality s1 hH Q Kset (jointModeReward KA g) π]
  have hRHS : (∑ idx : Fin ((H - 1) * S * A), g idx * jointModeVec s1 Q Kset KA π idx) =
      ∑ p : Fin (H - 1) × Fin S × Fin A,
        g ((jointEquiv H S A).symm p) *
          (if (p.2.1, p.2.2) ∈ KA ⟨p.1.val, by omega⟩ then
            occSA s1 Q Kset π ⟨p.1.val, by omega⟩ p.2.1 p.2.2
          else 0) := by
    refine Fintype.sum_equiv (jointEquiv H S A) _ _ fun idx => ?_
    simp only [Equiv.symm_apply_apply, jointModeVec]
    rfl
  rw [hRHS, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Match sum over h : Fin H (with h.val < H - 1) to sum over t : Fin (H - 1).
  have hLHS : (∑ h : Fin H, ∑ s : Fin S, ∑ a : Fin A,
        occSA s1 Q Kset π h s a * jointModeReward KA g h s a) =
      ∑ t : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
        g ((jointEquiv H S A).symm (t, s, a)) *
          (if (s, a) ∈ KA ⟨t.val, by omega⟩ then
            occSA s1 Q Kset π ⟨t.val, by omega⟩ s a
          else 0) := by
    have h1 : (∑ h : Fin H, ∑ s : Fin S, ∑ a : Fin A,
          occSA s1 Q Kset π h s a * jointModeReward KA g h s a) =
        ∑ h : Fin H, (fun k => if hk : k < H then
          ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q Kset π ⟨k, hk⟩ s a *
            jointModeReward KA g ⟨k, hk⟩ s a
        else 0) h.val := Finset.sum_congr rfl fun h _ => by dsimp only; rw [dif_pos h.isLt]
    have h2 : (∑ t : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
          g ((jointEquiv H S A).symm (t, s, a)) *
            (if (s, a) ∈ KA ⟨t.val, by omega⟩ then
              occSA s1 Q Kset π ⟨t.val, by omega⟩ s a
            else 0)) =
        ∑ t : Fin (H - 1), (fun k => if hk : k < H - 1 then
          ∑ s : Fin S, ∑ a : Fin A,
            g ((jointEquiv H S A).symm (⟨k, hk⟩, s, a)) *
              (if (s, a) ∈ KA ⟨k, by omega⟩ then
                occSA s1 Q Kset π ⟨k, by omega⟩ s a
              else 0)
        else 0) t.val := Finset.sum_congr rfl fun t _ => by dsimp only; rw [dif_pos t.isLt]
    rw [h1, h2,
        Fin.sum_univ_eq_sum_range (f := fun k => if hk : k < H then
          ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q Kset π ⟨k, hk⟩ s a *
            jointModeReward KA g ⟨k, hk⟩ s a else 0),
        Fin.sum_univ_eq_sum_range (f := fun k => if hk : k < H - 1 then
          ∑ s : Fin S, ∑ a : Fin A,
            g ((jointEquiv H S A).symm (⟨k, hk⟩, s, a)) *
              (if (s, a) ∈ KA ⟨k, by omega⟩ then
                occSA s1 Q Kset π ⟨k, by omega⟩ s a else 0) else 0)]
    have hrange : Finset.range H = insert (H - 1) (Finset.range (H - 1)) := by
      rw [← Finset.range_add_one]; congr 1; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hlast : (if hk : H - 1 < H then
        ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q Kset π ⟨H - 1, hk⟩ s a *
          jointModeReward KA g ⟨H - 1, hk⟩ s a else 0) = 0 := by
      rw [dif_pos (by omega)]
      apply Finset.sum_eq_zero; intro s _
      apply Finset.sum_eq_zero; intro a _
      unfold jointModeReward
      rw [dif_neg (by dsimp only; omega), mul_zero]
    rw [hlast, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : k < H - 1 := Finset.mem_range.mp hk
    have hkH : k < H := by omega
    rw [dif_pos hkH, dif_pos hk1]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold jointModeReward
    rw [dif_pos hk1]
    split_ifs <;> ring
  exact hLHS

noncomputable def mkJointModeOracle {H S A : ℕ} (s1 : Fin S) (hH : 0 < H)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (hQ : ValidKernel Q Kset) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (KA : KnownSet H S A) :
    DesignOracle H S A ((H - 1) * S * A) As (jointModeVec s1 Q Kset KA) where
  solve g :=
    let (π, o1) := dpBackwardWork Q Kset (jointModeReward KA g) As hAs
    let (v, o2) := forwardEvalWork (jointModeVec s1 Q Kset KA) π
    (π, v, o1 + o2 + H * S * A)
  workBound := H * S * A * (2 * S + 4) + 2 * H * S * S + (H - 1) * S * A
  mem_surv g := optPolicy_mem Q Kset (jointModeReward KA g) As hAs
  vec_eq _ := rfl
  opt g _ π hπ := by
    dsimp only [dpBackwardWork, forwardEvalWork]
    rw [← jointMode_val_eq s1 hH Q Kset KA g π, ← jointMode_val_eq s1 hH Q Kset KA g]
    unfold valFun
    rw [valFunNat_optPolicy_eq]
    exact valFunNat_le_optValNat hQ (jointModeReward KA g) As hAs hπ 0 s1
  work_le _ := by
    dsimp only [dpBackwardWork, forwardEvalWork]
    ring_nf
    omega

-- ============================================================================
-- Section 3: Algorithm 2 (Scale-Invariant Frank-Wolfe) and Lemma 2
-- ============================================================================

-- Potential Phi_eta(x) = sum_{i < D} log(x_i + eta).
noncomputable def fwPotential {D : ℕ} (eta : ℝ) (x : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, Real.log (x i + eta)

lemma fwPotential_diff_le {D : ℕ} {eta : ℝ} (heta : 0 < eta) {x x0 : Fin D → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hx0 : ∀ i, 0 ≤ x0 i ∧ x0 i ≤ 1) :
    fwPotential eta x - fwPotential eta x0 ≤ (D : ℝ) * Real.log (1 + 1 / eta) := by
  unfold fwPotential
  rw [← Finset.sum_sub_distrib]
  calc ∑ i : Fin D, (Real.log (x i + eta) - Real.log (x0 i + eta))
      ≤ ∑ _i : Fin D, Real.log (1 + 1 / eta) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : 0 < x i + eta := by linarith [(hx i).1]
        have h2 : 0 < x0 i + eta := by linarith [(hx0 i).1]
        rw [← Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
        apply Real.log_le_log (div_pos h1 h2)
        calc (x i + eta) / (x0 i + eta)
            ≤ (1 + eta) / eta := by
              rw [div_le_div_iff₀ h2 heta]
              nlinarith [(hx i).1, (hx i).2, (hx0 i).1]
          _ = 1 + 1 / eta := by field_simp; ring
    _ = (D : ℝ) * Real.log (1 + 1 / eta) := by simp

-- Single Frank-Wolfe step potential gain > 1/40 when G > 2D.
lemma fw_step_potential_gain {D : ℕ} (hD : 1 ≤ D) {eta : ℝ} (heta : 0 < eta)
    {x y : Fin D → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (hG : (2 : ℝ) * (D : ℝ) < ∑ i : Fin D, y i / (x i + eta)) :
    let G := ∑ i : Fin D, y i / (x i + eta)
    let alpha := 1 / (10 * G)
    let xNext : Fin D → ℝ := fun i => (1 - alpha) * x i + alpha * y i
    (1 : ℝ) / 40 < fwPotential eta xNext - fwPotential eta x := by
  intro G alpha xNext
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hG_pos : 0 < G := by linarith
  have hG_gt2 : 2 < G := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have halpha_pos : 0 < alpha := by positivity
  have halpha_lt : alpha < (1 : ℝ) / 20 := by
    unfold alpha
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set r : Fin D → ℝ := fun i => (y i + eta) / (x i + eta)
  set u : Fin D → ℝ := fun i => alpha * (r i - 1)
  have hr_pos : ∀ i, 0 < r i := fun i =>
    div_pos (by linarith [(hy i).1]) (by linarith [(hx i).1])
  have hu_ge : ∀ i, -(1 : ℝ) / 2 ≤ u i := fun i => by
    have hr0 : 0 < r i := hr_pos i
    have : -alpha < alpha * (r i - 1) := by nlinarith
    linarith
  have hsum_r_ge : G ≤ ∑ i : Fin D, r i := by
    show (∑ i : Fin D, y i / (x i + eta)) ≤ ∑ i : Fin D, (y i + eta) / (x i + eta)
    refine Finset.sum_le_sum fun i _ => ?_
    apply div_le_div_of_nonneg_right (by linarith) (by linarith [(hx i).1])
  have hsum_r_le : ∑ i : Fin D, r i ≤ G + (D : ℝ) := by
    have hsplit : ∀ i : Fin D, r i = y i / (x i + eta) + eta / (x i + eta) := fun i => by
      simp only [r]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have heta_le : ∑ i : Fin D, eta / (x i + eta) ≤ (D : ℝ) := by
      calc ∑ i : Fin D, eta / (x i + eta)
          ≤ ∑ _i : Fin D, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [div_le_one (by linarith [(hx i).1])]
            linarith [(hx i).1]
        _ = (D : ℝ) := by simp
    linarith
  have hsum_r_sub : G / 2 < ∑ i : Fin D, (r i - 1) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have hsum_r_sq : ∑ i : Fin D, r i ^ 2 ≤ (∑ i : Fin D, r i) ^ 2 := by
    have hnn : ∀ i : Fin D, 0 ≤ r i := fun i => le_of_lt (hr_pos i)
    -- Standard: sum r_i^2 <= (sum r_i)^2 for nonnegative r_i.
    have hterm : ∀ i : Fin D, r i ^ 2 ≤ r i * ∑ j : Fin D, r j := fun i => by
      have hle : r i ≤ ∑ j : Fin D, r j :=
        Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      nlinarith [hnn i]
    calc ∑ i : Fin D, r i ^ 2
        ≤ ∑ i : Fin D, r i * ∑ j : Fin D, r j := Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin D, r i) * (∑ j : Fin D, r j) := (Finset.sum_mul _ _ _).symm
      _ = (∑ i : Fin D, r i) ^ 2 := (sq _).symm
  have hsum_sq_sub : ∑ i : Fin D, (r i - 1) ^ 2 < (5 : ℝ) / 2 * G ^ 2 := by
    have hterm : ∀ i : Fin D, (r i - 1) ^ 2 ≤ r i ^ 2 + 1 := fun i => by
      have := hr_pos i; nlinarith
    have h1 : ∑ i : Fin D, (r i - 1) ^ 2 ≤ (∑ i : Fin D, r i ^ 2) + (D : ℝ) := by
      calc ∑ i : Fin D, (r i - 1) ^ 2
          ≤ ∑ i : Fin D, (r i ^ 2 + 1) := Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin D, r i ^ 2) + (D : ℝ) := by rw [Finset.sum_add_distrib]; simp
    have hR_lt : ∑ i : Fin D, r i < (3 : ℝ) / 2 * G := by linarith
    have hR_nn : 0 ≤ ∑ i : Fin D, r i := Finset.sum_nonneg fun i _ => le_of_lt (hr_pos i)
    have hR2 : (∑ i : Fin D, r i) ^ 2 < (9 : ℝ) / 4 * G ^ 2 := by nlinarith
    have hD_lt : (D : ℝ) < (1 : ℝ) / 4 * G ^ 2 := by nlinarith
    linarith
  have hdiff_eq : fwPotential eta xNext - fwPotential eta x = ∑ i : Fin D, Real.log (1 + u i) := by
    unfold fwPotential
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi_pos : 0 < x i + eta := by linarith [(hx i).1]
    have hxni_pos : 0 < xNext i + eta := by
      have : xNext i = (1 - alpha) * x i + alpha * y i := rfl
      have h1 : 0 ≤ (1 - alpha) * x i := mul_nonneg (by linarith) (hx i).1
      have h2 : 0 ≤ alpha * y i := mul_nonneg (le_of_lt halpha_pos) (hy i).1
      linarith
    rw [← Real.log_div (ne_of_gt hxni_pos) (ne_of_gt hxi_pos)]
    congr 1
    simp only [xNext, u, r]
    field_simp
    ring
  rw [hdiff_eq]
  calc (1 : ℝ) / 40
      = alpha * (G / 2) - alpha ^ 2 * ((5 : ℝ) / 2 * G ^ 2) := by
        unfold alpha; field_simp; ring
    _ < alpha * (∑ i : Fin D, (r i - 1)) - alpha ^ 2 * (∑ i : Fin D, (r i - 1) ^ 2) := by
        have h1 : alpha * (G / 2) < alpha * (∑ i : Fin D, (r i - 1)) :=
          mul_lt_mul_of_pos_left hsum_r_sub halpha_pos
        have h2 : alpha ^ 2 * (∑ i : Fin D, (r i - 1) ^ 2) < alpha ^ 2 * ((5 : ℝ) / 2 * G ^ 2) :=
          mul_lt_mul_of_pos_left hsum_sq_sub (sq_pos_of_pos halpha_pos)
        linarith
    _ = ∑ i : Fin D, (u i - u i ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp only [u]; ring
    _ ≤ ∑ i : Fin D, Real.log (1 + u i) :=
        Finset.sum_le_sum fun i _ => log_one_add_ge_sub_sq (hu_ge i)

-- Step 3 backward weight pass: O(T) ops reconstructing exact weights from reversed step log.
def fwBackwardWeights {H S A D : ℕ}
    (base : Policy H S A × (Fin D → ℝ))
    (revSteps : List (Policy H S A × (Fin D → ℝ) × ℝ))
    (p : ℝ) (ops : ℕ) : List (Policy H S A × (Fin D → ℝ) × ℝ) × ℕ :=
  match revSteps with
  | [] => ([(base.1, base.2, p)], ops + 1)
  | (π, y, alpha) :: rest =>
    let (tail, o_tail) := fwBackwardWeights base rest (p * (1 - alpha)) (ops + 3)
    ((π, y, p * alpha) :: tail, o_tail)

-- Reconstruct x^(T) directly from base and revSteps (for verifying exactness of backward pass).
def fwEvalRev {H S A D : ℕ}
    (base : Policy H S A × (Fin D → ℝ))
    (revSteps : List (Policy H S A × (Fin D → ℝ) × ℝ)) (i : Fin D) : ℝ :=
  match revSteps with
  | [] => base.2 i
  | (_, y, alpha) :: rest => (1 - alpha) * fwEvalRev base rest i + alpha * y i

lemma fwBackwardWeights_spec {H S A D : ℕ}
    (As : SurvSet H S A) (x : Policy H S A → Fin D → ℝ)
    (base : Policy H S A × (Fin D → ℝ))
    (hbase_mem : InSurvSet As base.1) (hbase_vec : base.2 = x base.1)
    (revSteps : List (Policy H S A × (Fin D → ℝ) × ℝ))
    (hsteps : ∀ e ∈ revSteps, InSurvSet As e.1 ∧ e.2.1 = x e.1 ∧ 0 < e.2.2 ∧ e.2.2 < 1)
    (p : ℝ) (hp : 0 < p) (ops : ℕ) :
    let res := fwBackwardWeights base revSteps p ops
    res.1.length = revSteps.length + 1 ∧
    res.2 = ops + 3 * revSteps.length + 1 ∧
    (∀ e ∈ res.1, InSurvSet As e.1 ∧ e.2.1 = x e.1 ∧ 0 < e.2.2) ∧
    (res.1.map (fun e => e.2.2)).sum = p ∧
    (∀ i : Fin D, (res.1.map (fun e => e.2.2 * e.2.1 i)).sum = p * fwEvalRev base revSteps i) := by
  induction revSteps generalizing p ops with
  | nil =>
    simp [fwBackwardWeights, fwEvalRev, hbase_mem, hbase_vec, hp]
  | cons hd rest ih =>
    rcases hd with ⟨π, y, alpha⟩
    have hhd : InSurvSet As π ∧ y = x π ∧ 0 < alpha ∧ alpha < 1 := hsteps (π, y, alpha) (by simp)
    have hrest : ∀ e ∈ rest, InSurvSet As e.1 ∧ e.2.1 = x e.1 ∧ 0 < e.2.2 ∧ e.2.2 < 1 :=
      fun e he => hsteps e (List.mem_cons_of_mem _ he)
    have hp' : 0 < p * (1 - alpha) := mul_pos hp (by linarith)
    obtain ⟨hlen, hops, hall, hsumw, hsumv⟩ := ih hrest (p * (1 - alpha)) hp' (ops + 3)
    simp only [fwBackwardWeights, fwEvalRev, List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨hhd.1, hhd.2.1, mul_pos hp hhd.2.2.1⟩
      · exact hall e he'
    · rw [hsumw]; ring
    · intro i; rw [hsumv i]; ring

-- Algorithm 2 main loop (with fuel bound, zero weight-rescaling inside loop).
noncomputable def fwLoop {H S A D : ℕ} {As : SurvSet H S A} {x : Policy H S A → Fin D → ℝ}
    (oracle : DesignOracle H S A D As x) (eta : ℝ)
    (fuel : ℕ) (xCur : Fin D → ℝ)
    (revSteps : List (Policy H S A × (Fin D → ℝ) × ℝ)) (ops : ℕ) :
    List (Policy H S A × (Fin D → ℝ) × ℝ) × (Fin D → ℝ) × ℕ :=
  match fuel with
  | 0 => (revSteps, xCur, ops)
  | fuel' + 1 =>
    let g : Fin D → ℝ := fun i => 1 / (xCur i + eta)
    let (πNew, yNew, o_or) := oracle.solve g
    let G := ∑ i : Fin D, g i * yNew i
    if G ≤ 2 * (D : ℝ) then
      (revSteps, xCur, ops + o_or + 4 * D + 2)
    else
      let alpha := 1 / (10 * G)
      let xNext : Fin D → ℝ := fun i => (1 - alpha) * xCur i + alpha * yNew i
      fwLoop oracle eta fuel' xNext ((πNew, yNew, alpha) :: revSteps)
        (ops + o_or + 8 * D + 5)

noncomputable def fwDesignWork {H S A D : ℕ} {As : SurvSet H S A} {x : Policy H S A → Fin D → ℝ}
    (oracle : DesignOracle H S A D As x) (eta : ℝ)
    (π0 : Policy H S A) (x0 : Fin D → ℝ) (o0 : ℕ) :
    List (Policy H S A × (Fin D → ℝ) × ℝ) × (Fin D → ℝ) × ℕ :=
  let fuel := Nat.floor (40 * (D : ℝ) * Real.log (1 + 1 / eta)) + 1
  let (revSteps, xFinal, o_loop) := fwLoop oracle eta fuel x0 [] o0
  let (weightedList, o_tot) := fwBackwardWeights (π0, x0) revSteps 1 o_loop
  (weightedList, xFinal, o_tot)

lemma fwLoop_spec {H S A D : ℕ} (hD : 1 ≤ D) {As : SurvSet H S A} {x : Policy H S A → Fin D → ℝ}
    (hx_bounds : ∀ π i, 0 ≤ x π i ∧ x π i ≤ 1)
    (oracle : DesignOracle H S A D As x) {eta : ℝ} (heta : 0 < eta)
    (base : Policy H S A × (Fin D → ℝ))
    (_hbase_mem : InSurvSet As base.1) (hbase_vec : base.2 = x base.1) :
    ∀ (fuel : ℕ) (xCur : Fin D → ℝ)
      (revSteps : List (Policy H S A × (Fin D → ℝ) × ℝ)) (ops : ℕ),
      (∀ i, 0 ≤ xCur i ∧ xCur i ≤ 1) →
      (∀ i, xCur i = fwEvalRev base revSteps i) →
      (∀ e ∈ revSteps, InSurvSet As e.1 ∧ e.2.1 = x e.1 ∧ 0 < e.2.2 ∧ e.2.2 < 1) →
      ((revSteps.length : ℝ) / 40 ≤ fwPotential eta xCur - fwPotential eta base.2) →
      ((D : ℝ) * Real.log (1 + 1 / eta) < ((revSteps.length + fuel : ℕ) : ℝ) / 40) →
      let res := fwLoop oracle eta fuel xCur revSteps ops
      res.1.length ≤ Nat.floor (40 * (D : ℝ) * Real.log (1 + 1 / eta)) ∧
      (∀ i, res.2.1 i = fwEvalRev base res.1 i) ∧
      (∀ e ∈ res.1, InSurvSet As e.1 ∧ e.2.1 = x e.1 ∧ 0 < e.2.2 ∧ e.2.2 < 1) ∧
      (∀ π, InSurvSet As π → ∑ i : Fin D, x π i / (res.2.1 i + eta) ≤ 2 * (D : ℝ)) ∧
      res.2.2 ≤ ops + (res.1.length - revSteps.length + 1) * (oracle.workBound + 8 * D + 5) := by
  intro fuel
  induction fuel with
  | zero =>
    intro xCur revSteps ops hxCur _ _ hpot hfuel
    exfalso
    have hbase_b : ∀ i, 0 ≤ base.2 i ∧ base.2 i ≤ 1 := by
      rw [hbase_vec]; exact hx_bounds base.1
    have hle := fwPotential_diff_le heta hxCur hbase_b
    simp only [add_zero] at hfuel
    linarith
  | succ fuel' ih =>
    intro xCur revSteps ops hxCur heval hsteps hpot hfuel
    simp only [fwLoop]
    set g : Fin D → ℝ := fun i => 1 / (xCur i + eta)
    set res_or := oracle.1 g
    set G := ∑ i : Fin D, g i * res_or.2.1 i
    have hg_nn : ∀ i, 0 ≤ g i := fun i => by
      dsimp only [g]; exact div_nonneg (by norm_num) (by linarith [(hxCur i).1])
    have hor_work : res_or.2.2 ≤ oracle.workBound := oracle.work_le g
    split_ifs with hG
    · -- Terminated!
      have hlen_le : revSteps.length ≤ Nat.floor (40 * (D : ℝ) * Real.log (1 + 1 / eta)) := by
        have hbase_b : ∀ i, 0 ≤ base.2 i ∧ base.2 i ≤ 1 := by
          rw [hbase_vec]; exact hx_bounds base.1
        have hle := fwPotential_diff_le heta hxCur hbase_b
        have hreal : (revSteps.length : ℝ) ≤ 40 * (D : ℝ) * Real.log (1 + 1 / eta) := by linarith
        exact Nat.le_floor hreal
      refine ⟨hlen_le, heval, hsteps, ?_, ?_⟩
      · intro π hπ
        have hopt := oracle.opt g hg_nn π hπ
        have hrew : ∑ i : Fin D, x π i / (xCur i + eta) = ∑ i : Fin D, g i * x π i := by
          refine Finset.sum_congr rfl fun i _ => by simp only [g]; ring
        rw [hrew]
        exact le_trans hopt hG
      · simp only [Nat.sub_self, zero_add, one_mul]
        have hw : (oracle.solve g).2.2 ≤ oracle.workBound := oracle.work_le g
        exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hw ops) (4 * D + 2)) (by omega)
    · -- Continuing step!
      push_neg at hG
      set alpha := 1 / (10 * G)
      set xNext : Fin D → ℝ := fun i => (1 - alpha) * xCur i + alpha * res_or.2.1 i
      have hy_b : ∀ i, 0 ≤ res_or.2.1 i ∧ res_or.2.1 i ≤ 1 := by
        rw [oracle.vec_eq g]; exact hx_bounds res_or.1
      have hG_eq : G = ∑ i : Fin D, res_or.2.1 i / (xCur i + eta) := by
        refine Finset.sum_congr rfl fun i _ => by simp only [g]; ring
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hG_pos : 0 < G := by linarith
      have halpha_pos : 0 < alpha := by positivity
      have halpha_lt1 : alpha < 1 := by
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        unfold alpha
        rw [div_lt_one (by positivity)]
        linarith
      have hxNext_b : ∀ i, 0 ≤ xNext i ∧ xNext i ≤ 1 := fun i => by
        constructor
        · exact add_nonneg (mul_nonneg (by linarith) (hxCur i).1)
            (mul_nonneg (le_of_lt halpha_pos) (hy_b i).1)
        · nlinarith [(hxCur i).2, (hy_b i).2]
      have hgain : (1 : ℝ) / 40 < fwPotential eta xNext - fwPotential eta xCur := by
        have hG' : 2 * (D : ℝ) < ∑ i : Fin D, res_or.2.1 i / (xCur i + eta) := by
          rw [← hG_eq]; exact hG
        have := fw_step_potential_gain hD heta hxCur hy_b hG'
        simpa [← hG_eq, alpha, xNext] using this
      have hpot' : ((( (res_or.1, res_or.2.1, alpha) :: revSteps ).length : ℝ) / 40) ≤
          fwPotential eta xNext - fwPotential eta base.2 := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
      have heval' : ∀ i, xNext i = fwEvalRev base ((res_or.1, res_or.2.1, alpha) :: revSteps) i := by
        intro i; simp only [fwEvalRev, xNext, ← heval i]
      have hsteps' : ∀ e ∈ (res_or.1, res_or.2.1, alpha) :: revSteps,
          InSurvSet As e.1 ∧ e.2.1 = x e.1 ∧ 0 < e.2.2 ∧ e.2.2 < 1 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨oracle.mem_surv g, oracle.vec_eq g, halpha_pos, halpha_lt1⟩
        · exact hsteps e he'
      have hfuel' : (D : ℝ) * Real.log (1 + 1 / eta) <
          ((( (res_or.1, res_or.2.1, alpha) :: revSteps ).length + fuel' : ℕ) : ℝ) / 40 := by
        simp only [List.length_cons]
        have : revSteps.length + 1 + fuel' = revSteps.length + (fuel' + 1) := by omega
        rw [this]; exact hfuel
      obtain ⟨hlen, hev, hst, hcov, hops⟩ := ih xNext ((res_or.1, res_or.2.1, alpha) :: revSteps)
        (ops + res_or.2.2 + 8 * D + 5) hxNext_b heval' hsteps' hpot' hfuel'
      have hlen_ge : revSteps.length + 1 ≤
          (fwLoop oracle eta fuel' xNext ((res_or.1, res_or.2.1, alpha) :: revSteps)
            (ops + res_or.2.2 + 8 * D + 5)).1.length := by
        -- Length only increases across fwLoop calls.
        have hmono : ∀ (f : ℕ) (xc : Fin D → ℝ) (rs : List _) (op : ℕ),
            rs.length ≤ (fwLoop oracle eta f xc rs op).1.length := by
          intro f
          induction f with
          | zero => intro xc rs op; exact le_refl _
          | succ f' ihf =>
            intro xc rs op
            simp only [fwLoop]
            split_ifs
            · exact le_refl _
            · exact le_trans (by simp : rs.length ≤ (_ :: rs).length) (ihf _ _ _)
        simpa using hmono fuel' xNext ((res_or.1, res_or.2.1, alpha) :: revSteps)
          (ops + res_or.2.2 + 8 * D + 5)
      refine ⟨hlen, hev, hst, hcov, ?_⟩
      set L := (fwLoop oracle eta fuel' xNext ((res_or.1, res_or.2.1, alpha) :: revSteps)
        (ops + res_or.2.2 + 8 * D + 5)).1.length
      simp only [List.length_cons] at hops
      have hsub : L - revSteps.length + 1 = (L - (revSteps.length + 1) + 1) + 1 := by omega
      rw [hsub, add_mul, one_mul]
      calc (fwLoop oracle eta fuel' xNext ((res_or.1, res_or.2.1, alpha) :: revSteps)
              (ops + res_or.2.2 + 8 * D + 5)).2.2
          ≤ ops + res_or.2.2 + 8 * D + 5 +
              (L - (revSteps.length + 1) + 1) * (oracle.workBound + 8 * D + 5) := hops
        _ ≤ ops + oracle.workBound + 8 * D + 5 +
              (L - (revSteps.length + 1) + 1) * (oracle.workBound + 8 * D + 5) := by
              have := Nat.add_le_add_left hor_work ops
              omega
        _ = ops + ((L - (revSteps.length + 1) + 1) * (oracle.workBound + 8 * D + 5) +
              (oracle.workBound + 8 * D + 5)) := by ring

theorem lemma2_fwDesign {H S A D : ℕ} (hD : 1 ≤ D) {As : SurvSet H S A}
    {x : Policy H S A → Fin D → ℝ} (hx_bounds : ∀ π i, 0 ≤ x π i ∧ x π i ≤ 1)
    (oracle : DesignOracle H S A D As x) {eta : ℝ} (heta : 0 < eta)
    (π0 : Policy H S A) (hπ0 : InSurvSet As π0) (o0 : ℕ) :
    let res := fwDesignWork oracle eta π0 (x π0) o0
    res.1.length ≤ Nat.floor (40 * (D : ℝ) * Real.log (1 + 1 / eta)) + 1 ∧
    (∀ e ∈ res.1, InSurvSet As e.1 ∧ e.2.1 = x e.1 ∧ 0 < e.2.2) ∧
    (res.1.map (fun e => e.2.2)).sum = 1 ∧
    (∀ i : Fin D, (res.1.map (fun e => e.2.2 * e.2.1 i)).sum = res.2.1 i) ∧
    (∀ π, InSurvSet As π → ∑ i : Fin D, x π i / (res.2.1 i + eta) ≤ 2 * (D : ℝ)) ∧
    res.2.2 ≤ o0 + (Nat.floor (40 * (D : ℝ) * Real.log (1 + 1 / eta)) + 1) *
      (oracle.workBound + 8 * D + 8) + 1 := by
  unfold fwDesignWork
  dsimp only
  set fuel := Nat.floor (40 * (D : ℝ) * Real.log (1 + 1 / eta)) + 1
  have hlog_nn : 0 ≤ Real.log (1 + 1 / eta) := by
    apply Real.log_nonneg
    have : 0 < 1 / eta := by positivity
    linarith
  have hfuel : (D : ℝ) * Real.log (1 + 1 / eta) <
      ((([] : List (Policy H S A × (Fin D → ℝ) × ℝ)).length + fuel : ℕ) : ℝ) / 40 := by
    simp only [List.length_nil, zero_add]
    have hlt := Nat.lt_floor_add_one (40 * (D : ℝ) * Real.log (1 + 1 / eta))
    have hcast : (fuel : ℝ) = (Nat.floor (40 * (D : ℝ) * Real.log (1 + 1 / eta)) : ℝ) + 1 := by
      unfold fuel; push_cast; ring
    rw [hcast]
    linarith
  obtain ⟨hlen, heval, hsteps, hcov, hops⟩ := fwLoop_spec hD hx_bounds oracle heta
    (π0, x π0) hπ0 rfl fuel (x π0) [] o0 (hx_bounds π0) (fun _ => rfl) (by simp) (by simp) hfuel
  set loopRes := fwLoop oracle eta fuel (x π0) [] o0
  obtain ⟨hwlen, hwops, hwall, hwsum, hwvec⟩ :=
    fwBackwardWeights_spec As x (π0, x π0) hπ0 rfl loopRes.1 hsteps 1 (by norm_num) loopRes.2.2
  have hgoal_len : (fwBackwardWeights (π0, x π0) loopRes.1 1 loopRes.2.2).1.length ≤ fuel := by
    dsimp only [fuel, loopRes] at hlen hwlen ⊢; omega
  refine ⟨hgoal_len, hwall, hwsum, fun i => by rw [hwvec i, one_mul, heval i], hcov, ?_⟩
  simp only [List.length_nil, Nat.sub_zero] at hops
  have hlen1 : loopRes.1.length + 1 ≤ fuel := by dsimp only [fuel, loopRes] at hlen ⊢; omega
  have hmul : (loopRes.1.length + 1) * (oracle.workBound + 8 * D + 5) ≤
      fuel * (oracle.workBound + 8 * D + 5) := Nat.mul_le_mul_right _ hlen1
  have h3 : 3 * loopRes.1.length ≤ fuel * 3 := by omega
  have hdist : fuel * (oracle.workBound + 8 * D + 5) + fuel * 3 =
      fuel * (oracle.workBound + 8 * D + 8) := by ring
  calc (fwBackwardWeights (π0, x π0) loopRes.1 1 loopRes.2.2).2
      = loopRes.2.2 + 3 * loopRes.1.length + 1 := hwops
    _ ≤ (o0 + (loopRes.1.length + 1) * (oracle.workBound + 8 * D + 5)) +
          3 * loopRes.1.length + 1 := Nat.add_le_add_right (Nat.add_le_add_right hops _) 1
    _ ≤ o0 + fuel * (oracle.workBound + 8 * D + 5) + fuel * 3 + 1 := by omega
    _ = o0 + fuel * (oracle.workBound + 8 * D + 8) + 1 := by omega

-- ============================================================================
-- Section 4: Algorithm 3 (Exact Gauss-Jordan RREF Caratheodory Reduction) & Lemma 3
-- ============================================================================

-- Elementary row operations on m x n real matrices.
def swapRows {m n : ℕ} (M : Fin m → Fin n → ℝ) (r1 r2 : Fin m) : Fin m → Fin n → ℝ :=
  fun i j => if i = r1 then M r2 j else if i = r2 then M r1 j else M i j

def scaleRow {m n : ℕ} (M : Fin m → Fin n → ℝ) (r : Fin m) (c : ℝ) : Fin m → Fin n → ℝ :=
  fun i j => if i = r then c * M r j else M i j

def addRowMul {m n : ℕ} (M : Fin m → Fin n → ℝ) (dst src : Fin m) (c : ℝ) : Fin m → Fin n → ℝ :=
  fun i j => if i = dst then M dst j + c * M src j else M i j

lemma swapRows_ker {m n : ℕ} (M : Fin m → Fin n → ℝ) (r1 r2 : Fin m) (lam : Fin n → ℝ) :
    (∀ i, ∑ j : Fin n, swapRows M r1 r2 i j * lam j = 0) ↔
    (∀ i, ∑ j : Fin n, M i j * lam j = 0) := by
  constructor
  · intro h i
    by_cases h1 : i = r1
    · subst h1
      have := h r2
      simp only [swapRows] at this
      by_cases h12 : r2 = i
      · subst h12; simpa using this
      · simpa [h12] using this
    · by_cases h2 : i = r2
      · subst h2
        have := h r1
        simpa [swapRows] using this
      · have := h i
        simpa [swapRows, h1, h2] using this
  · intro h i
    simp only [swapRows]
    split_ifs <;> exact h _

lemma scaleRow_ker {m n : ℕ} (M : Fin m → Fin n → ℝ) (r : Fin m) {c : ℝ} (hc : c ≠ 0)
    (lam : Fin n → ℝ) :
    (∀ i, ∑ j : Fin n, scaleRow M r c i j * lam j = 0) ↔
    (∀ i, ∑ j : Fin n, M i j * lam j = 0) := by
  constructor
  · intro h i
    have hi := h i
    simp only [scaleRow] at hi
    split_ifs at hi with hir
    · subst hir
      have hfac : ∑ j : Fin n, c * M i j * lam j = c * ∑ j : Fin n, M i j * lam j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac] at hi
      exact (mul_eq_zero.mp hi).resolve_left hc
    · exact hi
  · intro h i
    simp only [scaleRow]
    split_ifs with hir
    · subst hir
      have hfac : ∑ j : Fin n, c * M i j * lam j = c * ∑ j : Fin n, M i j * lam j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, h i, mul_zero]
    · exact h i

lemma addRowMul_ker {m n : ℕ} (M : Fin m → Fin n → ℝ) (dst src : Fin m) (hne : dst ≠ src)
    (c : ℝ) (lam : Fin n → ℝ) :
    (∀ i, ∑ j : Fin n, addRowMul M dst src c i j * lam j = 0) ↔
    (∀ i, ∑ j : Fin n, M i j * lam j = 0) := by
  constructor
  · intro h i
    by_cases hid : i = dst
    · subst hid
      have hd := h i
      have hs := h src
      simp only [addRowMul, ↓reduceIte, if_neg hne.symm] at hd hs
      have hsplit : ∑ j : Fin n, (M i j + c * M src j) * lam j =
          (∑ j : Fin n, M i j * lam j) + c * (∑ j : Fin n, M src j * lam j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, hs, mul_zero, add_zero] at hd
      exact hd
    · have := h i
      simpa [addRowMul, hid] using this
  · intro h i
    simp only [addRowMul]
    split_ifs with hid
    · subst hid
      have hsplit : ∑ j : Fin n, (M i j + c * M src j) * lam j =
          (∑ j : Fin n, M i j * lam j) + c * (∑ j : Fin n, M src j * lam j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, h i, h src, mul_zero, add_zero]
    · exact h i

-- Partial pivoting: find row p >= r in column c maximizing |M p c|.
noncomputable def findPivotRow {m n : ℕ} (M : Fin m → Fin n → ℝ) (c : Fin n)
    (r : ℕ) (hr : r < m) : Fin m × ℕ :=
  -- Scan rows i in [r, m) keeping best row by |M i c|.
  let rec go (k : ℕ) (best : Fin m) (ops : ℕ) : Fin m × ℕ :=
    match k with
    | 0 => (best, ops)
    | k' + 1 =>
      let idx := r + k'
      if hlt : idx < m then
        let cand : Fin m := ⟨idx, hlt⟩
        if |M best c| < |M cand c| then go k' cand (ops + 3)
        else go k' best (ops + 3)
      else go k' best ops
  go (m - r) ⟨r, hr⟩ 0

lemma findPivotRow_spec {m n : ℕ} (M : Fin m → Fin n → ℝ) (c : Fin n) (r : ℕ) (hr : r < m) :
    let res := findPivotRow M c r hr
    r ≤ res.1.val ∧
    (∀ i : Fin m, r ≤ i.val → |M i c| ≤ |M res.1 c|) ∧
    res.2 ≤ 3 * m := by
  unfold findPivotRow
  suffices hgo : ∀ (k : ℕ) (best : Fin m) (ops : ℕ),
      r ≤ best.val →
      (∀ i : Fin m, r + k ≤ i.val → i.val < m → |M i c| ≤ |M best c|) →
      let res := findPivotRow.go M c r k best ops
      r ≤ res.1.val ∧
      (∀ i : Fin m, r ≤ i.val → i.val < m → |M i c| ≤ |M res.1 c|) ∧
      res.2 ≤ ops + 3 * k by
    obtain ⟨h1, h2, h3⟩ := hgo (m - r) ⟨r, hr⟩ 0 (le_refl r) (fun i hi1 hi2 => by omega)
    exact ⟨h1, fun i hi => h2 i hi i.isLt, by omega⟩
  intro k
  induction k with
  | zero =>
    intro best ops hge hall
    simp only [findPivotRow.go, add_zero] at hall ⊢
    exact ⟨hge, hall, by omega⟩
  | succ k' ih =>
    intro best ops hge hall
    simp only [findPivotRow.go]
    split_ifs with hlt hgt
    · have hge' : r ≤ (⟨r + k', hlt⟩ : Fin m).val := by dsimp only; omega
      have hall' : ∀ i : Fin m, r + k' ≤ i.val → i.val < m →
          |M i c| ≤ |M ⟨r + k', hlt⟩ c| := by
        intro i hi1 hi2
        by_cases heq : i.val = r + k'
        · have : i = ⟨r + k', hlt⟩ := Fin.ext heq; rw [this]
        · exact le_trans (hall i (by omega) hi2) (le_of_lt hgt)
      obtain ⟨a, b, d⟩ := ih ⟨r + k', hlt⟩ (ops + 3) hge' hall'
      exact ⟨a, b, by omega⟩
    · push_neg at hgt
      have hall' : ∀ i : Fin m, r + k' ≤ i.val → i.val < m → |M i c| ≤ |M best c| := by
        intro i hi1 hi2
        by_cases heq : i.val = r + k'
        · have : i = ⟨r + k', hlt⟩ := Fin.ext heq; rw [this]; exact hgt
        · exact hall i (by omega) hi2
      obtain ⟨a, b, d⟩ := ih best (ops + 3) hge hall'
      exact ⟨a, b, by omega⟩
    · have hall' : ∀ i : Fin m, r + k' ≤ i.val → i.val < m → |M i c| ≤ |M best c| := by
        intro i hi1 hi2; omega
      obtain ⟨a, b, d⟩ := ih best ops hge hall'
      exact ⟨a, b, by omega⟩

-- Eliminate column c from all rows i != r using normalized pivot row r (M r c = 1).
def elimCol {m n : ℕ} (M : Fin m → Fin n → ℝ) (r : Fin m) (c : Fin n) : Fin m → Fin n → ℝ :=
  fun i j => if i = r then M r j else M i j - M i c * M r j

lemma elimCol_ker {m n : ℕ} (M : Fin m → Fin n → ℝ) (r : Fin m) (c : Fin n) (lam : Fin n → ℝ) :
    (∀ i, ∑ j : Fin n, elimCol M r c i j * lam j = 0) ↔
    (∀ i, ∑ j : Fin n, M i j * lam j = 0) := by
  constructor
  · intro h i
    have hr := h r
    simp only [elimCol, ↓reduceIte] at hr
    by_cases hir : i = r
    · subst hir; exact hr
    · have hi := h i
      simp only [elimCol, if_neg hir] at hi
      have hsplit : ∑ j : Fin n, (M i j - M i c * M r j) * lam j =
          (∑ j : Fin n, M i j * lam j) - M i c * (∑ j : Fin n, M r j * lam j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, hr, mul_zero, sub_zero] at hi
      exact hi
  · intro h i
    simp only [elimCol]
    split_ifs with hir
    · subst hir; exact h i
    · have hsplit : ∑ j : Fin n, (M i j - M i c * M r j) * lam j =
          (∑ j : Fin n, M i j * lam j) - M i c * (∑ j : Fin n, M r j * lam j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, h i, h r, mul_zero, sub_zero]

-- Gauss-Jordan RREF loop over columns k = 0 .. n - 1, recording pivot columns for rows 0 .. r - 1.
structure RREFState (m n : ℕ) where
  mat : Fin m → Fin n → ℝ
  rank : ℕ
  pivCols : List (Fin n)
  ops : ℕ

noncomputable def rrefStep {m n : ℕ} (st : RREFState m n) (c : Fin n) : RREFState m n :=
  if hr : st.rank < m then
    let (pRow, o_piv) := findPivotRow st.mat c st.rank hr
    if st.mat pRow c = 0 then
      { st with ops := st.ops + o_piv + 1 }
    else
      let rFin : Fin m := ⟨st.rank, hr⟩
      let M1 := swapRows st.mat rFin pRow
      let M2 := scaleRow M1 rFin (M1 rFin c)⁻¹
      let M3 := elimCol M2 rFin c
      -- Ops: findPivotRow (<= 3m) + swap (n) + inv & scale (n+1) + elim (2*m*n).
      { mat := M3
        rank := st.rank + 1
        pivCols := st.pivCols ++ [c]
        ops := st.ops + o_piv + 2 * m * n + 2 * n + 2 }
  else
    st

noncomputable def rrefLoop {m n : ℕ} (M : Fin m → Fin n → ℝ) :
    ℕ → RREFState m n → RREFState m n
  | 0, st => st
  | k + 1, st =>
    if hk : n - 1 - k < n then
      rrefLoop M k (rrefStep st ⟨n - 1 - k, hk⟩)
    else st

def RREFInv {m n : ℕ} (Morig : Fin m → Fin n → ℝ) (colDone : ℕ) (st : RREFState m n) : Prop :=
  st.rank ≤ m ∧
  st.pivCols.length = st.rank ∧
  (∀ lam : Fin n → ℝ, (∀ i, ∑ j, st.mat i j * lam j = 0) ↔ (∀ i, ∑ j, Morig i j * lam j = 0)) ∧
  (∀ p ∈ st.pivCols, p.val < colDone) ∧
  st.pivCols.Nodup ∧
  (∀ (idx : ℕ) (hidx : idx < st.pivCols.length),
    let c := st.pivCols[idx]'hidx
    ∀ i : Fin m, st.mat i c = if i.val = idx then 1 else 0) ∧
  (∀ (c : Fin n), c.val < colDone → c ∉ st.pivCols →
    ∀ i : Fin m, st.rank ≤ i.val → st.mat i c = 0)

lemma rrefStep_preserves {m n : ℕ} (Morig : Fin m → Fin n → ℝ) (col : ℕ) (hcol : col < n)
    (st : RREFState m n) (hinv : RREFInv Morig col st) :
    RREFInv Morig (col + 1) (rrefStep st ⟨col, hcol⟩) ∧
    (rrefStep st ⟨col, hcol⟩).ops ≤ st.ops +
      (if (rrefStep st ⟨col, hcol⟩).rank = st.rank then 3 * m + 1
       else 2 * m * n + 3 * m + 2 * n + 2) := by
  rcases hinv with ⟨hr_le, hlen, hker, hpiv_lt, hnodup, hbasis, hfree⟩
  set c : Fin n := ⟨col, hcol⟩
  have hc_not_mem : c ∉ st.pivCols := by
    intro hmem; have := hpiv_lt c hmem; simp [c] at this
  unfold rrefStep
  by_cases hr : st.rank < m
  · rw [dif_pos hr]
    dsimp only
    obtain ⟨hp_ge, hp_max, ho_piv⟩ := findPivotRow_spec st.mat c st.rank hr
    set pRow := (findPivotRow st.mat c st.rank hr).1
    by_cases hz : st.mat pRow c = 0
    · rw [if_pos hz]
      refine ⟨⟨hr_le, hlen, hker, fun p hp => Nat.lt_succ_of_lt (hpiv_lt p hp),
              hnodup, hbasis, ?_⟩, by simp; omega⟩
      intro c' hc' hnot i hi
      by_cases hcc : c' = c
      · subst hcc
        have hle := hp_max i hi
        rw [hz, abs_zero] at hle
        exact abs_nonpos_iff.mp hle
      · have hlt : c'.val < col := by
          have : c'.val ≠ col := fun heq => hcc (Fin.ext heq)
          omega
        exact hfree c' hlt hnot i hi
    · rw [if_neg hz]
      set rFin : Fin m := ⟨st.rank, hr⟩
      set M1 := swapRows st.mat rFin pRow
      have hM1_piv : M1 rFin c ≠ 0 := by
        simp only [M1, swapRows, ↓reduceIte]; exact hz
      set M2 := scaleRow M1 rFin (M1 rFin c)⁻¹
      set M3 := elimCol M2 rFin c
      have hM2_piv : M2 rFin c = 1 := by
        simp only [M2, scaleRow, ↓reduceIte]
        exact inv_mul_cancel₀ hM1_piv
      have hker3 : ∀ lam : Fin n → ℝ,
          (∀ i, ∑ j, M3 i j * lam j = 0) ↔ (∀ i, ∑ j, Morig i j * lam j = 0) := by
        intro lam
        rw [elimCol_ker, scaleRow_ker _ _ (inv_ne_zero hM1_piv), swapRows_ker, hker]
      have hnodup' : (st.pivCols ++ [c]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnodup, List.nodup_singleton c, fun a ha b hb heq => by
          simp only [List.mem_singleton] at hb; subst hb; subst heq; exact hc_not_mem ha⟩
      have hM1_old_piv : ∀ (idx : ℕ) (hidx : idx < st.pivCols.length) (i : Fin m),
          M1 i (st.pivCols[idx]'hidx) = if i.val = idx then 1 else 0 := by
        intro idx hidx i
        have hold := hbasis idx hidx
        simp only [M1, swapRows]
        have hr_ne : rFin.val ≠ idx := by simp [rFin]; omega
        have hp_ne : pRow.val ≠ idx := by omega
        by_cases h1 : i = rFin
        · rw [if_pos h1, hold pRow, if_neg hp_ne, if_neg (by rw [h1]; exact hr_ne)]
        · rw [if_neg h1]
          by_cases h2 : i = pRow
          · rw [if_pos h2, hold rFin, if_neg hr_ne, if_neg (by rw [h2]; exact hp_ne)]
          · rw [if_neg h2]; exact hold i
      have hM2_old_piv : ∀ (idx : ℕ) (hidx : idx < st.pivCols.length) (i : Fin m),
          M2 i (st.pivCols[idx]'hidx) = if i.val = idx then 1 else 0 := by
        intro idx hidx i
        simp only [M2, scaleRow]
        have hr_ne : rFin.val ≠ idx := by simp [rFin]; omega
        by_cases h1 : i = rFin
        · rw [if_pos h1, hM1_old_piv idx hidx rFin, if_neg hr_ne, mul_zero,
              if_neg (by rw [h1]; exact hr_ne)]
        · rw [if_neg h1]; exact hM1_old_piv idx hidx i
      have hbasis' : ∀ (idx : ℕ) (hidx : idx < (st.pivCols ++ [c]).length),
          ∀ i : Fin m, M3 i ((st.pivCols ++ [c])[idx]'hidx) =
            if i.val = idx then 1 else 0 := by
        intro idx hidx i
        by_cases hlt : idx < st.pivCols.length
        · have hget : (st.pivCols ++ [c])[idx]'hidx = st.pivCols[idx]'hlt :=
            List.getElem_append_left hlt
          rw [hget]
          simp only [M3, elimCol]
          have hr_ne : rFin.val ≠ idx := by simp [rFin]; omega
          by_cases h1 : i = rFin
          · rw [if_pos h1, hM2_old_piv idx hlt rFin, if_neg hr_ne,
                if_neg (by rw [h1]; exact hr_ne)]
          · rw [if_neg h1, hM2_old_piv idx hlt rFin, if_neg hr_ne, mul_zero, sub_zero,
                hM2_old_piv idx hlt i]
        · have heq : idx = st.pivCols.length := by simp at hidx; omega
          subst heq
          have hget : (st.pivCols ++ [c])[st.pivCols.length]'hidx = c := by
            rw [List.getElem_append_right (le_refl _)]
            simp
          rw [hget]
          simp only [M3, elimCol]
          by_cases hir : i = rFin
          · subst hir; simp [hM2_piv, rFin, hlen]
          · have hne : i.val ≠ st.pivCols.length := fun h => hir (Fin.ext (by simp [rFin]; omega))
            simp [hir, hM2_piv, hne]
      have hfree' : ∀ (c' : Fin n), c'.val < col + 1 → c' ∉ st.pivCols ++ [c] →
          ∀ i : Fin m, st.rank + 1 ≤ i.val → M3 i c' = 0 := by
        intro c' hc' hnot i hi
        have hnot1 : c' ∉ st.pivCols := fun h => hnot (List.mem_append_left _ h)
        have hne_c : c' ≠ c := fun h => hnot (List.mem_append_right _ (by simp [h]))
        have hlt : c'.val < col := by
          have : c'.val ≠ col := fun h => hne_c (Fin.ext h)
          omega
        have hzero_ge : ∀ k : Fin m, st.rank ≤ k.val → st.mat k c' = 0 := hfree c' hlt hnot1
        have hM1_r : M1 rFin c' = 0 := by
          simp only [M1, swapRows, ↓reduceIte]; exact hzero_ge pRow hp_ge
        have hM1_i : M1 i c' = 0 := by
          simp only [M1, swapRows]
          split_ifs
          · exact hzero_ge pRow hp_ge
          · exact hzero_ge rFin (le_refl _)
          · exact hzero_ge i (by omega)
        have hM2_r : M2 rFin c' = 0 := by simp [M2, scaleRow, hM1_r]
        have hM2_i : M2 i c' = 0 := by
          simp only [M2, scaleRow]; split_ifs <;> simp [hM1_r, hM1_i]
        have hir : i ≠ rFin := fun h => by have := congrArg Fin.val h; simp [rFin] at this; omega
        simp [M3, elimCol, hir, hM2_i, hM2_r]
      refine ⟨⟨by dsimp only; omega, by simp [hlen], hker3, ?_, hnodup', hbasis', hfree'⟩, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact Nat.lt_succ_of_lt (hpiv_lt p hp1)
        · simp only [List.mem_singleton] at hp2; subst hp2; simp [c]
      · have hneq : ¬ (st.rank + 1 = st.rank) := by omega
        change st.ops + (findPivotRow st.mat c st.rank hr).2 + 2 * m * n + 2 * n + 2 ≤
          st.ops + (if st.rank + 1 = st.rank then 3 * m + 1 else 2 * m * n + 3 * m + 2 * n + 2)
        rw [if_neg hneq]
        have : (findPivotRow st.mat c st.rank hr).2 ≤ 3 * m := ho_piv
        omega
  · rw [dif_neg hr]
    have hrm : st.rank = m := by omega
    refine ⟨⟨hr_le, hlen, hker, fun p hp => Nat.lt_succ_of_lt (hpiv_lt p hp),
            hnodup, hbasis, ?_⟩, by simp⟩
    intro c' _ _ i hi
    omega

-- Exact RREF kernel vector finder for m < n (returns lam with M * lam = 0, exists j with lam j = 1).
noncomputable def rrefKernelWork {m n : ℕ} (hmn : m < n) (M : Fin m → Fin n → ℝ) :
    (Fin n → ℝ) × ℕ :=
  let init : RREFState m n := { mat := M, rank := 0, pivCols := [], ops := 0 }
  let fin := rrefLoop M n init
  -- Pick a free column c* not in fin.pivCols (exists since pivCols.length <= m < n).
  let freeCols := (List.finRange n).filter (fun c => decide (c ∉ fin.pivCols))
  let cStar : Fin n := freeCols.headD ⟨0, by omega⟩
  -- Build kernel vector: lam c* = 1, lam (pivCols[idx]) = -fin.mat idx c*, else 0.
  let lam : Fin n → ℝ := fun j =>
    if j = cStar then 1
    else
      match fin.pivCols.idxOf? j with
      | some idx =>
        if hidx : idx < m then -(fin.mat ⟨idx, hidx⟩ cStar) else 0
      | none => 0
  (lam, fin.ops + 2 * n * (m + 1) + 5)

lemma rrefKernelWork_spec {m n : ℕ} (hmn : m < n) (M : Fin m → Fin n → ℝ) :
    let res := rrefKernelWork hmn M
    (∀ i : Fin m, ∑ j : Fin n, M i j * res.1 j = 0) ∧
    (∃ j : Fin n, res.1 j = 1) ∧
    res.2 ≤ 2 * m * m * n + 6 * m * n + 4 * n * n + 5 * n + 5 := by
  unfold rrefKernelWork
  dsimp only
  set init : RREFState m n := { mat := M, rank := 0, pivCols := [], ops := 0 }
  -- Prove invariant & ops through rrefLoop M k.
  have hloop : ∀ (k : ℕ) (hk : k ≤ n) (st : RREFState m n),
      RREFInv M (n - k) st →
      let fin := rrefLoop M k st
      RREFInv M n fin ∧
      fin.ops ≤ st.ops + (fin.rank - st.rank) * (2 * m * n + 2 * n + 1) + k * (3 * m + 1) := by
    intro k
    induction k with
    | zero =>
      intro _ st hinv
      simp only [Nat.sub_zero] at hinv
      simp only [rrefLoop, Nat.sub_self, zero_mul, add_zero]
      exact ⟨hinv, le_refl _⟩
    | succ k' ih =>
      intro hk st hinv
      simp only [rrefLoop]
      have hlt : n - 1 - k' < n := by omega
      rw [dif_pos hlt]
      have hcol : n - (k' + 1) = n - 1 - k' := by omega
      rw [hcol] at hinv
      obtain ⟨hinv1, hops1⟩ := rrefStep_preserves M (n - 1 - k') hlt st hinv
      have hcol2 : n - 1 - k' + 1 = n - k' := by omega
      rw [hcol2] at hinv1
      obtain ⟨hinv2, hops2⟩ := ih (by omega) (rrefStep st ⟨n - 1 - k', hlt⟩) hinv1
      have hrank_mono : st.rank ≤ (rrefStep st ⟨n - 1 - k', hlt⟩).rank := by
        unfold rrefStep; dsimp only; split_ifs <;> simp
      have hrank_le : (rrefStep st ⟨n - 1 - k', hlt⟩).rank ≤
          (rrefLoop M k' (rrefStep st ⟨n - 1 - k', hlt⟩)).rank := by
        have hgen : ∀ (t : ℕ) (s : RREFState m n), s.rank ≤ (rrefLoop M t s).rank := by
          intro t
          induction t with
          | zero => intro s; exact le_refl _
          | succ t' iht =>
            intro s; simp only [rrefLoop]; split_ifs
            · refine le_trans ?_ (iht _)
              unfold rrefStep; dsimp only; split_ifs <;> simp
            · exact le_refl _
        exact hgen k' _
      refine ⟨hinv2, ?_⟩
      by_cases heq : (rrefStep st ⟨n - 1 - k', hlt⟩).rank = st.rank
      · rw [if_pos heq] at hops1
        rw [heq] at hops2
        have : (k' + 1) * (3 * m + 1) = k' * (3 * m + 1) + (3 * m + 1) := by ring
        omega
      · rw [if_neg heq] at hops1
        have hstep1 : (rrefStep st ⟨n - 1 - k', hlt⟩).rank = st.rank + 1 := by
          unfold rrefStep at heq ⊢
          dsimp only at heq ⊢
          split_ifs at heq ⊢ <;> simp at heq ⊢
        set Rfin := (rrefLoop M k' (rrefStep st ⟨n - 1 - k', hlt⟩)).rank
        have hsub : Rfin - st.rank = (Rfin - (st.rank + 1)) + 1 := by omega
        rw [hstep1] at hops2
        rw [hsub]
        have hexp : ((Rfin - (st.rank + 1)) + 1) * (2 * m * n + 2 * n + 1) +
            (k' + 1) * (3 * m + 1) =
            (Rfin - (st.rank + 1)) * (2 * m * n + 2 * n + 1) + k' * (3 * m + 1) +
            (2 * m * n + 3 * m + 2 * n + 2) := by ring
        dsimp only [Rfin] at hops2 hexp ⊢
        omega
  have hinit : RREFInv M (n - n) init := by
    simp only [Nat.sub_self, init]
    refine ⟨Nat.zero_le m, rfl, fun _ => Iff.rfl, by simp, List.nodup_nil,
            by intro idx hidx; simp at hidx, by intro c hc; omega⟩
  obtain ⟨hfin_inv, hfin_ops⟩ := hloop n (le_refl n) init hinit
  rcases hfin_inv with ⟨hr_le, hlen, hker, _, hnodup, hbasis, hfree⟩
  set fin := rrefLoop M n init
  set freeCols := (List.finRange n).filter (fun c => decide (c ∉ fin.pivCols))
  -- Show freeCols is nonempty because pivCols.length <= m < n.
  have hfree_ne : freeCols ≠ [] := by
    intro hemp
    have hall : ∀ c : Fin n, c ∈ fin.pivCols := by
      intro c
      by_contra hnot
      have hmem : c ∈ freeCols := by
        simp [freeCols, List.mem_filter, List.mem_finRange, hnot]
      rw [hemp] at hmem
      exact List.not_mem_nil hmem
    have hcard : n ≤ fin.pivCols.length := by
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ fin.pivCols.toFinset := by
        intro c _; exact List.mem_toFinset.mpr (hall c)
      calc n = (Finset.univ : Finset (Fin n)).card := by simp
        _ ≤ fin.pivCols.toFinset.card := Finset.card_le_card hsub
        _ ≤ fin.pivCols.length := List.toFinset_card_le _
    omega
  set cStar := freeCols.headD ⟨0, by omega⟩
  have hcStar_mem : cStar ∈ freeCols := by
    cases hf : freeCols with
    | nil => exact absurd hf hfree_ne
    | cons x xs => simp [cStar, hf]
  have hcStar_free : cStar ∉ fin.pivCols := by
    simp only [freeCols, List.mem_filter, decide_eq_true_eq] at hcStar_mem
    exact hcStar_mem.2
  set lam : Fin n → ℝ := fun j =>
    if j = cStar then 1
    else
      match fin.pivCols.idxOf? j with
      | some idx =>
        if hidx : idx < m then -(fin.mat ⟨idx, hidx⟩ cStar) else 0
      | none => 0
  have hlam_cStar : lam cStar = 1 := by simp [lam]
  have hlam_piv : ∀ (idx : ℕ) (hidx : idx < fin.rank),
      lam (fin.pivCols[idx]'(by omega)) = -(fin.mat ⟨idx, by omega⟩ cStar) := by
    intro idx hidx
    set cj := fin.pivCols[idx]'(by omega)
    have hne : cj ≠ cStar := fun heq => hcStar_free (by rw [← heq]; exact List.getElem_mem _)
    have hgo_nodup : ∀ (l : List (Fin n)) (off : ℕ), l.Nodup → ∀ (k : ℕ) (hk : k < l.length),
        List.findIdx?.go (· == l[k]'hk) l off = some (off + k) := by
      intro l
      induction l with
      | nil => intro _ _ k hk; simp at hk
      | cons a as ihl =>
        intro off hn k hk
        rw [List.nodup_cons] at hn
        cases k with
        | zero => simp [List.findIdx?.go]
        | succ k' =>
          have hk' : k' < as.length := by simp at hk; omega
          have hne_a : a ≠ as[k']'hk' := fun heq => hn.1 (heq ▸ List.getElem_mem hk')
          simp only [List.getElem_cons_succ, List.findIdx?.go, beq_iff_eq, hne_a, ↓reduceIte]
          rw [ihl (off + 1) hn.2 k' hk']
          congr 1; omega
    have hidxOf : fin.pivCols.idxOf? cj = some idx := by
      simpa [List.idxOf?, List.findIdx?, cj] using hgo_nodup fin.pivCols 0 hnodup idx (by omega)
    simp only [lam, if_neg hne, hidxOf, dif_pos (by omega : idx < m)]
  have hlam_other : ∀ j : Fin n, j ≠ cStar → j ∉ fin.pivCols → lam j = 0 := by
    intro j hne hnot
    have hgo_none : ∀ (l : List (Fin n)) (off : ℕ), j ∉ l →
        List.findIdx?.go (· == j) l off = none := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons a as ihl =>
        intro off hn
        have h1 : a ≠ j := fun h => hn (by simp [h])
        have h2 : j ∉ as := fun h => hn (List.mem_cons_of_mem a h)
        simp only [List.findIdx?.go, beq_iff_eq, h1, ↓reduceIte]
        exact ihl (off + 1) h2
    have hnone : fin.pivCols.idxOf? j = none := by
      simpa [List.idxOf?, List.findIdx?] using hgo_none fin.pivCols 0 hnot
    simp [lam, hne, hnone]
  -- Check fin.mat * lam = 0!
  have hker_fin : ∀ i : Fin m, ∑ j : Fin n, fin.mat i j * lam j = 0 := by
    intro i
    -- Partition Finset.univ into {cStar}, fin.pivCols.toFinset, and rest (where lam = 0).
    have hsum_eq : ∑ j : Fin n, fin.mat i j * lam j =
        fin.mat i cStar * 1 +
        ∑ k : Fin fin.rank,
          fin.mat i (fin.pivCols[k.val]'(by omega)) * lam (fin.pivCols[k.val]'(by omega)) := by
      have hterm_zero : ∀ j : Fin n, j ∉ insert cStar fin.pivCols.toFinset →
          fin.mat i j * lam j = 0 := by
        intro j hj
        simp only [Finset.mem_insert, List.mem_toFinset, not_or] at hj
        rw [hlam_other j hj.1 hj.2, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ (insert cStar fin.pivCols.toFinset))
            (fun j _ hj => hterm_zero j hj)]
      rw [Finset.sum_insert (by simp [hcStar_free]), hlam_cStar]
      congr 1
      -- Map sum over fin.pivCols.toFinset to sum over k : Fin fin.rank via Nodup bijection.
      have hbij : ∑ j ∈ fin.pivCols.toFinset, fin.mat i j * lam j =
          ∑ k : Fin fin.rank,
            fin.mat i (fin.pivCols[k.val]'(by omega)) * lam (fin.pivCols[k.val]'(by omega)) := by
        symm
        apply Finset.sum_bij (fun (k : Fin fin.rank) _ => fin.pivCols[k.val]'(by omega))
        · intro k _; exact List.mem_toFinset.mpr (List.getElem_mem _)
        · intro k1 _ k2 _ heq
          exact Fin.ext (hnodup.getElem_inj_iff.mp heq)
        · intro j hj
          rw [List.mem_toFinset] at hj
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hj
          exact ⟨⟨idx, by omega⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      exact hbij
    rw [hsum_eq]
    have hsum_piv : (∑ k : Fin fin.rank,
        fin.mat i (fin.pivCols[k.val]'(by omega)) * lam (fin.pivCols[k.val]'(by omega))) =
        ∑ k : Fin fin.rank,
          (if i.val = k.val then -(fin.mat ⟨k.val, by omega⟩ cStar) else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hbasis k.val (by omega) i, hlam_piv k.val k.isLt]
      split_ifs <;> ring
    rw [hsum_piv]
    by_cases hir : i.val < fin.rank
    · have hsingle : (∑ k : Fin fin.rank,
          if i.val = k.val then -(fin.mat ⟨k.val, by omega⟩ cStar) else 0) =
          -(fin.mat i cStar) := by
        rw [Finset.sum_eq_single ⟨i.val, hir⟩]
        · simp
        · intro k _ hne
          have : i.val ≠ k.val := fun h => hne (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle]; ring
    · have hzero : (∑ k : Fin fin.rank,
          if i.val = k.val then -(fin.mat ⟨k.val, by omega⟩ cStar) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have : i.val ≠ k.val := by omega
        simp [this]
      have hfree_i : fin.mat i cStar = 0 := hfree cStar cStar.isLt hcStar_free i (by omega)
      rw [hzero, hfree_i]; ring
  have hker_orig : ∀ i : Fin m, ∑ j : Fin n, M i j * lam j = 0 := (hker lam).mp hker_fin
  -- Work bound
  have hops_bound : fin.ops + 2 * n * (m + 1) + 5 ≤
      2 * m * m * n + 6 * m * n + 4 * n * n + 5 * n + 5 := by
    simp only [init, Nat.sub_zero, zero_add] at hfin_ops
    have h1 : fin.rank * (2 * m * n + 2 * n + 1) ≤ m * (2 * m * n + 2 * n + 1) :=
      Nat.mul_le_mul_right _ hr_le
    have h2 : m ≤ n := le_of_lt hmn
    have hmn_le : m * n ≤ n * n := Nat.mul_le_mul_right n h2
    calc fin.ops + 2 * n * (m + 1) + 5
        ≤ m * (2 * m * n + 2 * n + 1) + n * (3 * m + 1) + 2 * n * (m + 1) + 5 := by
          dsimp only [fin] at hfin_ops h1 ⊢; omega
      _ = 2 * m * m * n + 7 * m * n + m + 3 * n + 5 := by ring
      _ ≤ 2 * m * m * n + 6 * m * n + 4 * n * n + 5 * n + 5 := by
          nlinarith
  exact ⟨hker_orig, ⟨cStar, hlam_cStar⟩, hops_bound⟩

-- Single Caratheodory elimination step reducing D + 2 positive-weight entries to <= D + 1.
noncomputable def caratheodoryStepWork {H S A D : ℕ}
    (entries : List (Policy H S A × (Fin D → ℝ) × ℝ))
    (hlen : entries.length = D + 2) :
    List (Policy H S A × (Fin D → ℝ) × ℝ) × ℕ :=
  let M : Fin (D + 1) → Fin (D + 2) → ℝ := fun i j =>
    if hi : i.val < D then (entries[j.val]'(by omega)).2.1 ⟨i.val, hi⟩
    else 1
  let (lam, o_rref) := rrefKernelWork (by omega : D + 1 < D + 2) M
  -- Compute theta = min_{j : lam j > 0} w_j / lam_j.
  let posIdx := (List.finRange (D + 2)).filter (fun j => decide (0 < lam j))
  let ratios := posIdx.map (fun j => (entries[j.val]'(by omega)).2.2 / lam j)
  let theta : ℝ := ratios.foldl min (ratios.headD 0)
  let updated := (List.finRange (D + 2)).filterMap fun j =>
    let e := entries[j.val]'(by omega)
    let wNew := e.2.2 - theta * lam j
    if 0 < wNew then some (e.1, e.2.1, wNew) else none
  (updated, o_rref + 10 * (D + 2))

lemma foldl_min_le_all (l : List ℝ) (init : ℝ) :
    l.foldl min init ≤ init ∧ ∀ x ∈ l, l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (min init a)
    refine ⟨le_trans h1 (min_le_left _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_trans h1 (min_le_right _ _)
    · exact h2 x hx'

lemma foldl_min_mem (l : List ℝ) (hne : l ≠ []) :
    l.foldl min (l.headD 0) ∈ l := by
  cases l with
  | nil => contradiction
  | cons a rest =>
    simp only [List.headD_cons]
    suffices h : ∀ (r : List ℝ) (acc : ℝ), acc ∈ a :: rest → (∀ x ∈ r, x ∈ a :: rest) →
        r.foldl min acc ∈ a :: rest by
      exact h (a :: rest) a (by simp) (fun _ hx => hx)
    intro r
    induction r with
    | nil => intro acc hacc _; exact hacc
    | cons b bs ih =>
      intro acc hacc hsub
      simp only [List.foldl_cons]
      apply ih
      · by_cases hle : acc ≤ b
        · rw [min_eq_left hle]; exact hacc
        · rw [min_eq_right (le_of_not_ge hle)]; exact hsub b (by simp)
      · intro x hx; exact hsub x (List.mem_cons_of_mem b hx)

lemma caratheodoryStepWork_spec {H S A D : ℕ}
    (entries : List (Policy H S A × (Fin D → ℝ) × ℝ))
    (hlen : entries.length = D + 2)
    (hpos : ∀ e ∈ entries, 0 < e.2.2) :
    let res := caratheodoryStepWork entries hlen
    res.1.length ≤ D + 1 ∧
    (∀ e ∈ res.1, 0 < e.2.2 ∧ ∃ e0 ∈ entries, e.1 = e0.1 ∧ e.2.1 = e0.2.1) ∧
    (res.1.map (fun e => e.2.2)).sum = (entries.map (fun e => e.2.2)).sum ∧
    (∀ i : Fin D, (res.1.map (fun e => e.2.2 * e.2.1 i)).sum =
      (entries.map (fun e => e.2.2 * e.2.1 i)).sum) ∧
    res.2 ≤ 20 * (D + 2) ^ 3 := by
  unfold caratheodoryStepWork
  dsimp only
  set M : Fin (D + 1) → Fin (D + 2) → ℝ := fun i j =>
    if hi : i.val < D then (entries[j.val]'(by omega)).2.1 ⟨i.val, hi⟩ else 1
  obtain ⟨hker, ⟨jPos, hjPos⟩, ho_rref⟩ := rrefKernelWork_spec (by omega : D + 1 < D + 2) M
  set lam := (rrefKernelWork (by omega : D + 1 < D + 2) M).1
  set posIdx := (List.finRange (D + 2)).filter (fun j => decide (0 < lam j))
  set ratios := posIdx.map (fun j => (entries[j.val]'(by omega)).2.2 / lam j)
  set theta := ratios.foldl min (ratios.headD 0)
  have hposIdx_ne : posIdx ≠ [] := by
    intro hemp
    have hmem : jPos ∈ posIdx := by
      simp [posIdx, List.mem_filter, List.mem_finRange, hjPos]
    rw [hemp] at hmem; exact List.not_mem_nil hmem
  have hratios_ne : ratios ≠ [] := by simp [ratios, hposIdx_ne]
  have htheta_mem : theta ∈ ratios := foldl_min_mem ratios hratios_ne
  obtain ⟨jMin, hjMin_posIdx, hjMin_eq⟩ := List.mem_map.mp htheta_mem
  have hjMin_lam : 0 < lam jMin := by
    simp only [posIdx, List.mem_filter, decide_eq_true_eq] at hjMin_posIdx
    exact hjMin_posIdx.2
  have htheta_pos : 0 < theta := by
    rw [← hjMin_eq]
    exact div_pos (hpos _ (List.getElem_mem _)) hjMin_lam
  have htheta_le : ∀ j : Fin (D + 2), 0 < lam j →
      theta ≤ (entries[j.val]'(by omega)).2.2 / lam j := by
    intro j hj
    have hmem : (entries[j.val]'(by omega)).2.2 / lam j ∈ ratios := by
      apply List.mem_map.mpr
      exact ⟨j, by simp [posIdx, List.mem_filter, List.mem_finRange, hj], rfl⟩
    exact (foldl_min_le_all ratios (ratios.headD 0)).2 _ hmem
  have hwNew_nn : ∀ j : Fin (D + 2), 0 ≤ (entries[j.val]'(by omega)).2.2 - theta * lam j := by
    intro j
    by_cases hj : 0 < lam j
    · have hle := htheta_le j hj
      have := (le_div_iff₀ hj).mp hle
      linarith
    · push_neg at hj
      have hw : 0 < (entries[j.val]'(by omega)).2.2 := hpos _ (List.getElem_mem _)
      nlinarith
  have hwMin_zero : (entries[jMin.val]'(by omega)).2.2 - theta * lam jMin = 0 := by
    rw [← hjMin_eq]
    field_simp [ne_of_gt hjMin_lam]
    ring
  set f : Fin (D + 2) → Option (Policy H S A × (Fin D → ℝ) × ℝ) := fun j =>
    let e := entries[j.val]'(by omega)
    let wNew := e.2.2 - theta * lam j
    if 0 < wNew then some (e.1, e.2.1, wNew) else none
  set updated := (List.finRange (D + 2)).filterMap f
  -- Length <= D + 1 since jMin maps to none.
  have hlen_upd : updated.length ≤ D + 1 := by
    have hcard : updated.length =
        ((List.finRange (D + 2)).filter (fun j => decide (0 < (entries[j.val]'(by omega)).2.2 - theta * lam j))).length := by
      have hgen : ∀ l : List (Fin (D + 2)),
          (l.filterMap f).length =
          (l.filter (fun j => decide (0 < (entries[j.val]'(by omega)).2.2 - theta * lam j))).length := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          by_cases hx : 0 < (entries[x.val]'(by omega)).2.2 - theta * lam x
          · have hfx : f x = some ((entries[x.val]'(by omega)).1, (entries[x.val]'(by omega)).2.1,
                (entries[x.val]'(by omega)).2.2 - theta * lam x) := by
              dsimp only [f]; rw [if_pos hx]
            rw [List.filterMap_cons, hfx, List.filter_cons, decide_eq_true hx]
            simp [ih]
          · have hfx : f x = none := by dsimp only [f]; rw [if_neg hx]
            rw [List.filterMap_cons, hfx, List.filter_cons, decide_eq_false hx]
            simp [ih]
      exact hgen (List.finRange (D + 2))
    rw [hcard]
    have hlt_len : ((List.finRange (D + 2)).filter
        (fun j => decide (0 < (entries[j.val]'(by omega)).2.2 - theta * lam j))).length <
        (List.finRange (D + 2)).length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨jMin, List.mem_finRange jMin, by simp [hwMin_zero]⟩
    simp only [List.length_finRange] at hlt_len
    omega
  -- Element membership
  have hmem_upd : ∀ e ∈ updated,
      0 < e.2.2 ∧ ∃ e0 ∈ entries, e.1 = e0.1 ∧ e.2.1 = e0.2.1 := by
    intro e he
    obtain ⟨j, _, hjf⟩ := List.mem_filterMap.mp he
    simp only [f] at hjf
    split_ifs at hjf with hgt
    · cases hjf
      exact ⟨hgt, entries[j.val]'(by omega), List.getElem_mem _, rfl, rfl⟩
  -- Helper: sum of map g over updated = sum_{j : Fin (D+2)} wNew_j * g'(j) when g' respects zero.
  have hsum_updated : ∀ (val : Policy H S A × (Fin D → ℝ) → ℝ),
      (updated.map (fun e => e.2.2 * val (e.1, e.2.1))).sum =
      ∑ j : Fin (D + 2), ((entries[j.val]'(by omega)).2.2 - theta * lam j) *
        val ((entries[j.val]'(by omega)).1, (entries[j.val]'(by omega)).2.1) := by
    intro val
    have hgen : ∀ l : List (Fin (D + 2)),
        ((l.filterMap f).map (fun e => e.2.2 * val (e.1, e.2.1))).sum =
        (l.map (fun j => ((entries[j.val]'(by omega)).2.2 - theta * lam j) *
          val ((entries[j.val]'(by omega)).1, (entries[j.val]'(by omega)).2.1))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons j rest ih =>
        by_cases hgt : 0 < (entries[j.val]'(by omega)).2.2 - theta * lam j
        · have hfj : f j = some ((entries[j.val]'(by omega)).1, (entries[j.val]'(by omega)).2.1,
              (entries[j.val]'(by omega)).2.2 - theta * lam j) := by
            dsimp only [f]; rw [if_pos hgt]
          rw [List.filterMap_cons, hfj]
          simp [ih]
        · have hfj : f j = none := by dsimp only [f]; rw [if_neg hgt]
          have hzero : (entries[j.val]'(by omega)).2.2 - theta * lam j = 0 :=
            le_antisymm (not_lt.mp hgt) (hwNew_nn j)
          rw [List.filterMap_cons, hfj]
          simp [hzero, ih]
    rw [hgen (List.finRange (D + 2))]
    rw [← Fin.sum_univ_def]
  have hsum_entries : ∀ (val : Policy H S A × (Fin D → ℝ) → ℝ),
      (entries.map (fun e => e.2.2 * val (e.1, e.2.1))).sum =
      ∑ j : Fin (D + 2), (entries[j.val]'(by omega)).2.2 *
        val ((entries[j.val]'(by omega)).1, (entries[j.val]'(by omega)).2.1) := by
    intro val
    have hmap : entries = (List.finRange (D + 2)).map (fun j => entries[j.val]'(by omega)) := by
      apply List.ext_getElem (by simp [hlen])
      intro k hk1 hk2
      simp
    conv_lhs => rw [hmap]
    rw [List.map_map]
    exact (Fin.sum_univ_def _).symm
  -- Kernel equations: sum lam j = 0 and sum (v_j i) * lam j = 0.
  have hsum_lam : ∑ j : Fin (D + 2), lam j = 0 := by
    have h := hker ⟨D, by omega⟩
    simpa [M] using h
  have hsum_lam_v : ∀ i : Fin D,
      ∑ j : Fin (D + 2), (entries[j.val]'(by omega)).2.1 i * lam j = 0 := by
    intro i
    have h := hker ⟨i.val, by omega⟩
    simpa [M, i.isLt] using h
  have hsum_w : (updated.map (fun e => e.2.2)).sum = (entries.map (fun e => e.2.2)).sum := by
    have h1 := hsum_updated (fun _ => 1)
    have h2 := hsum_entries (fun _ => 1)
    simp only [mul_one] at h1 h2
    rw [h1, h2]
    have hsplit : ∑ j : Fin (D + 2), ((entries[j.val]'(by omega)).2.2 - theta * lam j) =
        (∑ j : Fin (D + 2), (entries[j.val]'(by omega)).2.2) - theta * ∑ j : Fin (D + 2), lam j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hsplit, hsum_lam, mul_zero, sub_zero]
  have hsum_v : ∀ i : Fin D,
      (updated.map (fun e => e.2.2 * e.2.1 i)).sum =
      (entries.map (fun e => e.2.2 * e.2.1 i)).sum := by
    intro i
    have h1 := hsum_updated (fun p => p.2 i)
    have h2 := hsum_entries (fun p => p.2 i)
    rw [h1, h2]
    have hsplit : ∑ j : Fin (D + 2),
        ((entries[j.val]'(by omega)).2.2 - theta * lam j) * (entries[j.val]'(by omega)).2.1 i =
        (∑ j : Fin (D + 2), (entries[j.val]'(by omega)).2.2 * (entries[j.val]'(by omega)).2.1 i) -
        theta * ∑ j : Fin (D + 2), (entries[j.val]'(by omega)).2.1 i * lam j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, hsum_lam_v i, mul_zero, sub_zero]
  have hops_le : (rrefKernelWork (by omega : D + 1 < D + 2) M).2 + 10 * (D + 2) ≤
      20 * (D + 2) ^ 3 := by
    have h1 : D + 1 ≤ D + 2 := by omega
    have h2 : 1 ≤ D + 2 := by omega
    have hsq : D + 2 ≤ (D + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    have hcb : (D + 2) ^ 2 ≤ (D + 2) ^ 3 := by
      calc (D + 2) ^ 2 = (D + 2) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (D + 2) ^ 2 * (D + 2) := Nat.mul_le_mul_left _ h2
        _ = (D + 2) ^ 3 := by ring
    nlinarith
  exact ⟨hlen_upd, hmem_upd, hsum_w, hsum_v, hops_le⟩

-- Streaming Algorithm 3: CaratheodoryReduce(L, D).
noncomputable def caratheodoryStream {H S A D : ℕ}
    (input : List (Policy H S A × (Fin D → ℝ) × ℝ))
    (act : List (Policy H S A × (Fin D → ℝ) × ℝ))
    (ops : ℕ) :
    List (Policy H S A × (Fin D → ℝ) × ℝ) × ℕ :=
  match input with
  | [] => (act, ops)
  | e :: rest =>
    let act' := e :: act
    if hlen : act'.length = D + 2 then
      let (actRed, o_step) := caratheodoryStepWork act' hlen
      caratheodoryStream rest actRed (ops + o_step + 1)
    else
      caratheodoryStream rest act' (ops + 1)

noncomputable def caratheodoryReduceWork {H S A D : ℕ}
    (L : List (Policy H S A × (Fin D → ℝ) × ℝ)) :
    List (Policy H S A × (Fin D → ℝ) × ℝ) × ℕ :=
  caratheodoryStream L [] 0

theorem lemma3_1_caratheodory {H S A D : ℕ}
    (L : List (Policy H S A × (Fin D → ℝ) × ℝ))
    (hpos : ∀ e ∈ L, 0 < e.2.2) :
    let res := caratheodoryReduceWork L
    res.1.length ≤ D + 1 ∧
    (∀ e ∈ res.1, 0 < e.2.2 ∧ ∃ e0 ∈ L, e.1 = e0.1 ∧ e.2.1 = e0.2.1) ∧
    (res.1.map (fun e => e.2.2)).sum = (L.map (fun e => e.2.2)).sum ∧
    (∀ i : Fin D, (res.1.map (fun e => e.2.2 * e.2.1 i)).sum =
      (L.map (fun e => e.2.2 * e.2.1 i)).sum) ∧
    res.2 ≤ L.length * (20 * (D + 2) ^ 3 + 1) := by
  unfold caratheodoryReduceWork
  suffices hstream : ∀ (inp act : List (Policy H S A × (Fin D → ℝ) × ℝ)) (ops : ℕ),
      act.length ≤ D + 1 →
      (∀ e ∈ inp, 0 < e.2.2) →
      (∀ e ∈ act, 0 < e.2.2) →
      let res := caratheodoryStream inp act ops
      res.1.length ≤ D + 1 ∧
      (∀ e ∈ res.1, 0 < e.2.2 ∧ ∃ e0 ∈ inp ++ act, e.1 = e0.1 ∧ e.2.1 = e0.2.1) ∧
      (res.1.map (fun e => e.2.2)).sum =
        (inp.map (fun e => e.2.2)).sum + (act.map (fun e => e.2.2)).sum ∧
      (∀ i : Fin D, (res.1.map (fun e => e.2.2 * e.2.1 i)).sum =
        (inp.map (fun e => e.2.2 * e.2.1 i)).sum + (act.map (fun e => e.2.2 * e.2.1 i)).sum) ∧
      res.2 ≤ ops + inp.length * (20 * (D + 2) ^ 3 + 1) by
    obtain ⟨hl, hm, hw, hv, ho⟩ := hstream L [] 0 (by simp) hpos (by simp)
    simp only [List.append_nil, List.map_nil, List.sum_nil, add_zero, zero_add] at hm hw hv ho
    exact ⟨hl, hm, hw, hv, ho⟩
  intro inp
  induction inp with
  | nil =>
    intro act ops hlen _ hact_pos
    simp only [caratheodoryStream, List.nil_append, List.map_nil, List.sum_nil, zero_add,
               List.length_nil, zero_mul, add_zero]
    exact ⟨hlen, fun e he => ⟨hact_pos e he, e, he, rfl, rfl⟩, trivial, fun _ => trivial, le_refl _⟩
  | cons hd rest ih =>
    intro act ops hlen hinp_pos hact_pos
    have hhd_pos : 0 < hd.2.2 := hinp_pos hd (by simp)
    have hrest_pos : ∀ e ∈ rest, 0 < e.2.2 := fun e he => hinp_pos e (List.mem_cons_of_mem hd he)
    have hact'_pos : ∀ e ∈ hd :: act, 0 < e.2.2 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hhd_pos
      · exact hact_pos e he'
    simp only [caratheodoryStream]
    split_ifs with hD2
    · obtain ⟨hred_len, hred_mem, hred_w, hred_v, hred_o⟩ :=
        caratheodoryStepWork_spec (hd :: act) hD2 hact'_pos
      set step := caratheodoryStepWork (hd :: act) hD2
      obtain ⟨hl, hm, hw, hv, ho⟩ :=
        ih step.1 (ops + step.2 + 1) hred_len hrest_pos (fun e he => (hred_mem e he).1)
      refine ⟨hl, ?_, ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨hepos, e0, he0, he1, he2⟩ := hm e he
        refine ⟨hepos, ?_⟩
        rcases List.mem_append.mp he0 with h1 | h2
        · exact ⟨e0, List.mem_append_left _ (List.mem_cons_of_mem hd h1), he1, he2⟩
        · obtain ⟨_, e1, he1m, h1a, h1b⟩ := hred_mem e0 h2
          rcases List.mem_cons.mp he1m with rfl | hactm
          · exact ⟨e1, by simp, he1.trans h1a, he2.trans h1b⟩
          · exact ⟨e1, List.mem_append_right _ hactm, he1.trans h1a, he2.trans h1b⟩
      · rw [hw, hred_w]
        simp only [List.map_cons, List.sum_cons]
        ring
      · intro i
        rw [hv i, hred_v i]
        simp only [List.map_cons, List.sum_cons]
        ring
      · simp only [List.length_cons]
        have hmul : (rest.length + 1) * (20 * (D + 2) ^ 3 + 1) =
            rest.length * (20 * (D + 2) ^ 3 + 1) + (20 * (D + 2) ^ 3 + 1) := by ring
        omega
    · have hact'_len : (hd :: act).length ≤ D + 1 := by simp at hD2 ⊢; omega
      obtain ⟨hl, hm, hw, hv, ho⟩ := ih (hd :: act) (ops + 1) hact'_len hrest_pos hact'_pos
      refine ⟨hl, ?_, ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨hepos, e0, he0, he1, he2⟩ := hm e he
        refine ⟨hepos, e0, ?_, he1, he2⟩
        rcases List.mem_append.mp he0 with h1 | h2
        · exact List.mem_append_left _ (List.mem_cons_of_mem hd h1)
        · rcases List.mem_cons.mp h2 with rfl | hactm
          · simp
          · exact List.mem_append_right _ hactm
      · rw [hw]; simp only [List.map_cons, List.sum_cons]; ring
      · intro i; rw [hv i]; simp only [List.map_cons, List.sum_cons]; ring
      · simp only [List.length_cons]
        have hmul : (rest.length + 1) * (20 * (D + 2) ^ 3 + 1) =
            rest.length * (20 * (D + 2) ^ 3 + 1) + (20 * (D + 2) ^ 3 + 1) := by ring
        omega

-- ============================================================================
-- Section 5: Uniform-Slot Weight Rounding (Lemma 3.2, 3.3) & Stage Forking (Cor. 4)
-- ============================================================================

-- Compute slot counts k_j = ceil((D + 1) * w_j) via binary search, then add slack to k_0.
noncomputable def roundWeightsRaw {H S A D : ℕ}
    (entries : List (Policy H S A × (Fin D → ℝ) × ℝ)) :
    List (Policy H S A × ℕ) × ℕ :=
  match entries with
  | [] => ([], 0)
  | (π, _, w) :: rest =>
    let (k, o1) := ceilNatBoundedWork (((D + 1 : ℕ) : ℝ) * w) (D + 1)
    let (tail, o2) := roundWeightsRaw rest
    ((π, k) :: tail, o1 + o2 + 2)

noncomputable def roundWeightsWork {H S A D : ℕ}
    (entries : List (Policy H S A × (Fin D → ℝ) × ℝ)) :
    List (Policy H S A × ℕ) × ℕ :=
  let (raw, o1) := roundWeightsRaw entries
  let Mslots := 2 * (D + 1)
  let total := (raw.map Prod.snd).sum
  let slack := Mslots - total
  match raw with
  | [] => ([], o1 + 1)
  | (π0, k0) :: rest => ((π0, k0 + slack) :: rest, o1 + raw.length + 2)

lemma roundWeightsRaw_spec {H S A D : ℕ}
    (entries : List (Policy H S A × (Fin D → ℝ) × ℝ))
    (hpos : ∀ e ∈ entries, 0 < e.2.2)
    (hle1 : ∀ e ∈ entries, e.2.2 ≤ 1) :
    let res := roundWeightsRaw entries
    res.1.length = entries.length ∧
    (∀ i (hi : i < entries.length) (hi' : i < res.1.length),
      (res.1[i]'hi').1 = (entries[i]'hi).1 ∧
      (res.1[i]'hi').2 = Nat.ceil (((D + 1 : ℕ) : ℝ) * (entries[i]'hi).2.2)) ∧
    res.2 ≤ entries.length * (6 * (Nat.log 2 (D + 3) + 2) + 5) := by
  induction entries with
  | nil => simp [roundWeightsRaw]
  | cons hd rest ih =>
    rcases hd with ⟨π, v, w⟩
    have hw0 : 0 < w := hpos (π, v, w) (by simp)
    have hw1 : w ≤ 1 := hle1 (π, v, w) (by simp)
    have hD1_pos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by positivity
    have hx0 : 0 < ((D + 1 : ℕ) : ℝ) * w := mul_pos hD1_pos hw0
    have hxB : ((D + 1 : ℕ) : ℝ) * w ≤ ((D + 1 : ℕ) : ℝ) := by nlinarith
    obtain ⟨hk, ho1⟩ := ceilNatBoundedWork_spec hx0 hxB
    obtain ⟨hlen, hget, ho2⟩ := ih (fun e he => hpos e (List.mem_cons_of_mem _ he))
      (fun e he => hle1 e (List.mem_cons_of_mem _ he))
    simp only [roundWeightsRaw, List.length_cons]
    refine ⟨by omega, ?_, ?_⟩
    · intro i hi hi'
      cases i with
      | zero => simpa using hk
      | succ i' =>
        simp only [List.getElem_cons_succ]
        exact hget i' (by omega) (by omega)
    · have hD3 : D + 1 + 2 = D + 3 := by omega
      rw [hD3] at ho1
      have hmul : (rest.length + 1) * (6 * (Nat.log 2 (D + 3) + 2) + 5) =
          rest.length * (6 * (Nat.log 2 (D + 3) + 2) + 5) + (6 * (Nat.log 2 (D + 3) + 2) + 5) := by
        ring
      omega

theorem lemma3_2_rounding {H S A D : ℕ}
    (entries : List (Policy H S A × (Fin D → ℝ) × ℝ))
    (hlen : entries.length ≤ D + 1)
    (hpos : ∀ e ∈ entries, 0 < e.2.2)
    (hsum : (entries.map (fun e => e.2.2)).sum = 1) :
    let res := roundWeightsWork entries
    res.1.length = entries.length ∧
    (res.1.map Prod.snd).sum = 2 * (D + 1) ∧
    (∀ i (hi : i < entries.length) (hi' : i < res.1.length),
      (res.1[i]'hi').1 = (entries[i]'hi).1 ∧
      1 ≤ (res.1[i]'hi').2 ∧
      (1 : ℝ) / 2 * (entries[i]'hi).2.2 ≤
        ((res.1[i]'hi').2 : ℝ) / ((2 * (D + 1) : ℕ) : ℝ)) ∧
    res.2 ≤ (D + 1) * (6 * (Nat.log 2 (D + 3) + 2) + 6) + 2 := by
  have hne : entries ≠ [] := by
    intro hemp; subst hemp; simp at hsum
  have hle1 : ∀ e ∈ entries, e.2.2 ≤ 1 := by
    intro e he
    have hmem : e.2.2 ∈ entries.map (fun x => x.2.2) := List.mem_map.mpr ⟨e, he, rfl⟩
    have hnn : ∀ x ∈ entries.map (fun y => y.2.2), 0 ≤ x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact le_of_lt (hpos y hy)
    have hsingle : ∀ (l : List ℝ) (x : ℝ), x ∈ l → (∀ y ∈ l, 0 ≤ y) → x ≤ l.sum := by
      intro l
      induction l with
      | nil => intro x hx; cases hx
      | cons a as ihl =>
        intro x hx hall
        simp only [List.sum_cons]
        rcases List.mem_cons.mp hx with rfl | hx'
        · have : 0 ≤ as.sum := List.sum_nonneg (fun y hy => hall y (List.mem_cons_of_mem x hy))
          linarith
        · have ha : 0 ≤ a := hall a (by simp)
          have := ihl x hx' (fun y hy => hall y (List.mem_cons_of_mem a hy))
          linarith
    have := hsingle _ _ hmem hnn
    linarith
  obtain ⟨hrlen, hrget, hrops⟩ := roundWeightsRaw_spec entries hpos hle1
  set raw := (roundWeightsRaw entries).1
  have hraw_sum_lt : (raw.map Prod.snd).sum < 2 * (D + 1) := by
    have hsum_real : ((raw.map Prod.snd).sum : ℝ) <
        ((D + 1 : ℕ) : ℝ) * (entries.map (fun e => e.2.2)).sum + (entries.length : ℝ) := by
      have hgen : ∀ (l1 : List (Policy H S A × ℕ)) (l2 : List (Policy H S A × (Fin D → ℝ) × ℝ)),
          l1.length = l2.length →
          (∀ i (hi : i < l2.length) (hi' : i < l1.length),
            (l1[i]'hi').2 = Nat.ceil (((D + 1 : ℕ) : ℝ) * (l2[i]'hi).2.2)) →
          (∀ e ∈ l2, 0 < e.2.2) →
          l2 ≠ [] →
          ((l1.map Prod.snd).sum : ℝ) <
            ((D + 1 : ℕ) : ℝ) * (l2.map (fun e => e.2.2)).sum + (l2.length : ℝ) := by
        intro l1
        induction l1 with
        | nil => intro l2 hl _ _ hne2; cases l2 with | nil => contradiction | cons _ _ => simp at hl
        | cons p1 r1 ih1 =>
          intro l2 hl hg hp _
          cases l2 with
          | nil => simp at hl
          | cons p2 r2 =>
            simp only [List.length_cons] at hl
            have hp1 : p1.2 = Nat.ceil (((D + 1 : ℕ) : ℝ) * p2.2.2) := by
              have := hg 0 (by simp) (by simp); simpa using this
            have hlt1 : (p1.2 : ℝ) < ((D + 1 : ℕ) : ℝ) * p2.2.2 + 1 := by
              rw [hp1]
              exact Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hp p2 (by simp))))
            cases r2 with
            | nil =>
              cases r1 with
              | nil =>
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                           List.length_singleton, Nat.cast_one]
                exact hlt1
              | cons _ _ => simp at hl
            | cons p3 r3 =>
              have hsub := ih1 (p3 :: r3) (by omega)
                (fun i hi hi' => by
                  have := hg (i + 1) (by simp at hi ⊢; omega) (by simp at hi' ⊢; omega)
                  simpa using this)
                (fun e he => hp e (List.mem_cons_of_mem _ he)) (by simp)
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hlt1 hsub ⊢
              linarith
      exact hgen raw entries hrlen (fun i hi hi' => (hrget i hi hi').2) hpos hne
    rw [hsum, mul_one] at hsum_real
    have hle_real : ((raw.map Prod.snd).sum : ℝ) < ((2 * (D + 1) : ℕ) : ℝ) := by
      have hlen_r : (entries.length : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast hlen
      have h2D : ((2 * (D + 1) : ℕ) : ℝ) = ((D + 1 : ℕ) : ℝ) + ((D + 1 : ℕ) : ℝ) := by
        push_cast; ring
      linarith
    exact_mod_cast hle_real
  unfold roundWeightsWork
  dsimp only
  cases hraw_eq : raw with
  | nil =>
    exfalso; rw [hraw_eq] at hrlen; cases entries with | nil => exact hne rfl | cons _ _ => simp at hrlen
  | cons hd tail =>
    rcases hd with ⟨π0, k0⟩
    have hraw_def : (roundWeightsRaw entries).1 = (π0, k0) :: tail := hraw_eq
    simp only [hraw_def]
    have hsum_raw_eq : (raw.map Prod.snd).sum = k0 + (tail.map Prod.snd).sum := by
      rw [hraw_eq]; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hraw_eq] at hrlen
      simp only [List.length_cons] at hrlen ⊢
      exact hrlen
    · simp only [List.map_cons, List.sum_cons]
      rw [hsum_raw_eq] at hraw_sum_lt
      omega
    · intro i hi hi'
      have hi_raw : i < raw.length := by rw [hrlen]; exact hi
      have hr_i := hrget i hi hi_raw
      have hceil_ge1 : 1 ≤ Nat.ceil (((D + 1 : ℕ) : ℝ) * (entries[i]'hi).2.2) := by
        have hpos_arg : 0 < ((D + 1 : ℕ) : ℝ) * (entries[i]'hi).2.2 :=
          mul_pos (by positivity) (hpos _ (List.getElem_mem _))
        exact Nat.one_le_iff_ne_zero.mpr fun hz => by
          have hle := Nat.le_ceil (((D + 1 : ℕ) : ℝ) * (entries[i]'hi).2.2)
          rw [hz, Nat.cast_zero] at hle
          linarith
      have hhalf : ∀ k : ℕ, Nat.ceil (((D + 1 : ℕ) : ℝ) * (entries[i]'hi).2.2) ≤ k →
          (1 : ℝ) / 2 * (entries[i]'hi).2.2 ≤ (k : ℝ) / ((2 * (D + 1) : ℕ) : ℝ) := by
        intro k hk
        have h1 : ((D + 1 : ℕ) : ℝ) * (entries[i]'hi).2.2 ≤ (k : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
        have hM_pos : (0 : ℝ) < ((2 * (D + 1) : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ hM_pos]
        have h2D : ((2 * (D + 1) : ℕ) : ℝ) = 2 * ((D + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h2D]
        linarith
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hr0 : π0 = (entries[0]'hi).1 ∧
            k0 = Nat.ceil (((D + 1 : ℕ) : ℝ) * (entries[0]'hi).2.2) := by
          have hget0 : raw[0]'hi_raw = (π0, k0) := by simp [hraw_eq]
          rw [hget0] at hr_i
          exact hr_i
        refine ⟨hr0.1, by omega, hhalf _ (by omega)⟩
      | succ i' =>
        simp only [List.getElem_cons_succ]
        have hi'_tail : i' < tail.length := by rw [hraw_eq] at hi_raw; simp at hi_raw; omega
        have hgetS : raw[i' + 1]'hi_raw = tail[i']'hi'_tail := by simp [hraw_eq]
        rw [hgetS] at hr_i
        refine ⟨hr_i.1, by omega, hhalf _ (by omega)⟩
    · have hlen_raw : ((π0, k0) :: tail).length ≤ D + 1 := by
        rw [← hraw_eq, hrlen]; exact hlen
      have h1 : entries.length * (6 * (Nat.log 2 (D + 3) + 2) + 5) ≤
          (D + 1) * (6 * (Nat.log 2 (D + 3) + 2) + 5) := Nat.mul_le_mul_right _ hlen
      have hdist : (D + 1) * (6 * (Nat.log 2 (D + 3) + 2) + 5) + (D + 1) =
          (D + 1) * (6 * (Nat.log 2 (D + 3) + 2) + 6) := by ring
      omega

-- Lemma 3.3: Block deployment coverage >= 1/4 for any nonnegative coordinate function f(pi).
lemma lemma3_3_block_coverage {H S A : ℕ}
    (policies : List (Policy H S A × ℕ)) (weights : List ℝ)
    (L Mslots : ℕ) (hM : 0 < Mslots) (hL : 2 * Mslots ≤ L)
    (hlen : policies.length = weights.length)
    (hslots : (policies.map Prod.snd).sum = Mslots)
    (hratio : ∀ i (hi : i < policies.length),
      (1 : ℝ) / 2 * (weights[i]'(by omega)) ≤ ((policies[i]'hi).2 : ℝ) / (Mslots : ℝ))
    (blockLens : List ℕ)
    (hbl_len : blockLens.length = Mslots)
    (hbl_sum : blockLens.sum = L)
    (_hbl_ge : ∀ b ∈ blockLens, L / Mslots ≤ b)
    (f : Policy H S A → ℝ) (hf_nn : ∀ π, 0 ≤ f π) :
    -- Assign policy j to its k_j consecutive blocks; total weighted f >= (L/4) * sum w_j f(pi_j).
    let ell := L / Mslots
    (1 : ℝ) / 4 * (∑ i : Fin policies.length, (weights[i.val]'(by omega)) * f (policies[i.val].1)) ≤
    (∑ i : Fin policies.length, (((policies[i.val].2 * ell : ℕ) : ℝ) / (L : ℝ)) * f (policies[i.val].1)) := by
  intro ell
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hM_pos : (0 : ℝ) < (Mslots : ℝ) := by exact_mod_cast hM
  have hell_ge : (L : ℝ) / (2 * (Mslots : ℝ)) ≤ (ell : ℝ) := by
    have hlt : L < Mslots * (ell + 1) := by
      have h1 := Nat.div_add_mod L Mslots
      have h2 := Nat.mod_lt L hM
      dsimp only [ell]; nlinarith
    have hlt' : (L : ℝ) < (Mslots : ℝ) * ((ell : ℝ) + 1) := by exact_mod_cast hlt
    have hdiv : (L : ℝ) / (Mslots : ℝ) < (ell : ℝ) + 1 := (div_lt_iff₀ hM_pos).mpr (by linarith)
    have h2 : 1 ≤ (L : ℝ) / (2 * (Mslots : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : 2 * (Mslots : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hsplit : (L : ℝ) / (Mslots : ℝ) = 2 * ((L : ℝ) / (2 * (Mslots : ℝ))) := by ring
    linarith
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf_nn _)
  have hr := hratio i.val i.isLt
  have hk_nn : (0 : ℝ) ≤ ((policies[i.val].2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hstep1 : ((policies[i.val].2 : ℕ) : ℝ) / (2 * (Mslots : ℝ)) ≤
      (((policies[i.val].2 * ell : ℕ) : ℝ)) / (L : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hL_pos]
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hell_ge hk_nn
    have heq : ((policies[i.val].2 : ℕ) : ℝ) * ((L : ℝ) / (2 * (Mslots : ℝ))) =
        ((policies[i.val].2 : ℕ) : ℝ) * (L : ℝ) / (2 * (Mslots : ℝ)) := by ring
    rw [heq, div_le_iff₀ (by positivity)] at hmul
    linarith
  have hstep2 : (1 : ℝ) / 4 * (weights[i.val]'(by omega)) ≤
      ((policies[i.val].2 : ℕ) : ℝ) / (2 * (Mslots : ℝ)) := by
    have : ((policies[i.val].2 : ℕ) : ℝ) / (2 * (Mslots : ℝ)) =
        (1 : ℝ) / 2 * (((policies[i.val].2 : ℕ) : ℝ) / (Mslots : ℝ)) := by ring
    linarith
  linarith

-- Stage-forked deterministic policy construction for Phase A (Corollary 4).
noncomputable def forkAction {A : ℕ} (Sset : Finset (Fin A)) (hne : Sset.Nonempty)
    (r : Fin A) : Fin A :=
  Sset.toList[min r.val (Sset.toList.length - 1)]'(by
    rw [Finset.length_toList]
    have := Finset.Nonempty.card_pos hne
    omega)

lemma forkAction_mem {A : ℕ} (Sset : Finset (Fin A)) (hne : Sset.Nonempty) (r : Fin A) :
    forkAction Sset hne r ∈ Sset := by
  unfold forkAction
  exact (Finset.mem_toList).mp (List.getElem_mem _)

lemma forkAction_surj {A : ℕ} (Sset : Finset (Fin A)) (hne : Sset.Nonempty)
    {a : Fin A} (ha : a ∈ Sset) :
    ∃ r : Fin A, forkAction Sset hne r = a := by
  unfold forkAction
  have hmem : a ∈ Sset.toList := Finset.mem_toList.mpr ha
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
  have hlen_le : Sset.toList.length ≤ A := by
    rw [Finset.length_toList]
    calc Sset.card ≤ (Finset.univ : Finset (Fin A)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = A := by simp
  refine ⟨⟨idx, by omega⟩, ?_⟩
  have hmin : min idx (Sset.toList.length - 1) = idx := by omega
  simp only [hmin]
  exact heq

noncomputable def forkPolicy {H S A : ℕ} (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (h : Fin H) (π : Policy H S A) (r : Fin A) : Policy H S A :=
  fun t s => if t = h then forkAction (As h s) (hAs h s) r else π t s

lemma forkPolicy_mem {H S A : ℕ} (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (h : Fin H) {π : Policy H S A} (hπ : InSurvSet As π) (r : Fin A) :
    InSurvSet As (forkPolicy As hAs h π r) := by
  intro t s
  unfold forkPolicy
  split_ifs with hth
  · subst hth; exact forkAction_mem (As t s) (hAs t s) r
  · exact hπ t s

lemma forkPolicy_occState_eq {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (Kset : KnownSet H S A)
    (As : SurvSet H S A) (hAs : ValidSurvSet As) (h : Fin H) (π : Policy H S A) (r : Fin A)
    (s : Fin S) :
    occState s1 Q Kset (forkPolicy As hAs h π r) h s = occState s1 Q Kset π h s := by
  unfold occState
  apply occStateNat_congr_prefix s1 Q Q Kset Kset _ _ h.val (fun _ _ => rfl) (fun _ _ => rfl)
  intro t ht
  funext x
  unfold forkPolicy
  have hne : t ≠ h := fun heq => by subst heq; omega
  rw [if_neg hne]

-- Corollary 4: Forked stage-h Phase A mixture achieves >= 1/(4*A) of state-cover occupancy.
theorem corollary4_forked_coverage {H S A : ℕ} (hA : 0 < A) (s1 : Fin S)
    {P : Fin H → Fin S → Fin A → Fin S → ℝ} {Kset : KnownSet H S A}
    (hP_full : ValidKernel P (fullKnownSet H S A))
    (As : SurvSet H S A) (hAs : ValidSurvSet As) (h : Fin H)
    (policies : List (Policy H S A × ℕ)) (weights : List ℝ)
    (L : ℕ) (hL : 2 * B_A_stage S A ≤ L)
    (hlen : policies.length = weights.length)
    (hratio : ∀ i (hi : i < policies.length),
      (1 : ℝ) / 2 * (weights[i]'(by omega)) ≤
        ((policies[i]'hi).2 : ℝ) / ((2 * (S + 1) : ℕ) : ℝ))
    (s : Fin S) (a : Fin A) (ha : a ∈ As h s) :
    let ell := L / B_A_stage S A
    (1 : ℝ) / (4 * (A : ℝ)) *
      (∑ i : Fin policies.length, (weights[i.val]'(by omega)) * occState s1 P Kset (policies[i.val].1) h s) ≤
    ∑ i : Fin policies.length, ∑ r : Fin A,
      (((policies[i.val].2 * ell : ℕ) : ℝ) / (L : ℝ)) *
        occSA s1 P Kset (forkPolicy As hAs h (policies[i.val].1) r) h s a ∧
    (∑ i : Fin policies.length, ∑ r : Fin A,
      (((policies[i.val].2 * ell : ℕ) : ℝ) / (L : ℝ)) *
        occSA s1 P Kset (forkPolicy As hAs h (policies[i.val].1) r) h s a) ≤
    ∑ i : Fin policies.length, ∑ r : Fin A,
      (((policies[i.val].2 * ell : ℕ) : ℝ) / (L : ℝ)) *
        occSA s1 P (fullKnownSet H S A) (forkPolicy As hAs h (policies[i.val].1) r) h s a := by
  intro ell
  have hP_K : ValidKernel P Kset := fun t x b _ => hP_full t x b (Finset.mem_univ _)
  have hBA_pos : 0 < B_A_stage S A := by unfold B_A_stage; positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hBA_rpos : (0 : ℝ) < (B_A_stage S A : ℝ) := by exact_mod_cast hBA_pos
  have hell_ge : (L : ℝ) / (2 * (B_A_stage S A : ℝ)) ≤ (ell : ℝ) := by
    have hlt : L < B_A_stage S A * (ell + 1) := by
      have h1 := Nat.div_add_mod L (B_A_stage S A)
      have h2 := Nat.mod_lt L hBA_pos
      dsimp only [ell]; nlinarith
    have hlt' : (L : ℝ) < (B_A_stage S A : ℝ) * ((ell : ℝ) + 1) := by exact_mod_cast hlt
    have hdiv : (L : ℝ) / (B_A_stage S A : ℝ) < (ell : ℝ) + 1 :=
      (div_lt_iff₀ hBA_rpos).mpr (by linarith)
    have h2 : 1 ≤ (L : ℝ) / (2 * (B_A_stage S A : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : 2 * (B_A_stage S A : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hsplit : (L : ℝ) / (B_A_stage S A : ℝ) = 2 * ((L : ℝ) / (2 * (B_A_stage S A : ℝ))) := by ring
    linarith
  obtain ⟨r0, hr0⟩ := forkAction_surj (As h s) (hAs h s) ha
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hterm : (((policies[i.val].2 * ell : ℕ) : ℝ) / (L : ℝ)) *
          occSA s1 P Kset (forkPolicy As hAs h (policies[i.val].1) r0) h s a ≤
        ∑ r : Fin A, (((policies[i.val].2 * ell : ℕ) : ℝ) / (L : ℝ)) *
          occSA s1 P Kset (forkPolicy As hAs h (policies[i.val].1) r) h s a :=
      Finset.single_le_sum (fun r _ => mul_nonneg (by positivity) (occSA_nonneg s1 hP_K _ h s a))
        (Finset.mem_univ r0)
    have hocc_eq : occSA s1 P Kset (forkPolicy As hAs h (policies[i.val].1) r0) h s a =
        occState s1 P Kset (policies[i.val].1) h s := by
      unfold occSA
      have hact : forkPolicy As hAs h (policies[i.val].1) r0 h s = a := by
        simp [forkPolicy, hr0]
      rw [if_pos hact, forkPolicy_occState_eq]
    rw [hocc_eq] at hterm
    refine le_trans ?_ hterm
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (occState_nonneg s1 hP_K _ h s)
    have hr := hratio i.val i.isLt
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    have hk_nn : (0 : ℝ) ≤ ((policies[i.val].2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hBA_eq : (B_A_stage S A : ℝ) = ((2 * (S + 1) : ℕ) : ℝ) * (A : ℝ) := by
      unfold B_A_stage; push_cast; ring
    have h1 : (1 : ℝ) / (4 * (A : ℝ)) * (weights[i.val]'(by omega)) ≤
        ((policies[i.val].2 : ℕ) : ℝ) / (2 * (B_A_stage S A : ℝ)) := by
      rw [hBA_eq]
      have h2 : (1 : ℝ) / (4 * (A : ℝ)) * (weights[i.val]'(by omega)) =
          (1 : ℝ) / (2 * (A : ℝ)) * ((1 : ℝ) / 2 * (weights[i.val]'(by omega))) := by ring
      have h3 : ((policies[i.val].2 : ℕ) : ℝ) / (2 * (((2 * (S + 1) : ℕ) : ℝ) * (A : ℝ))) =
          (1 : ℝ) / (2 * (A : ℝ)) * (((policies[i.val].2 : ℕ) : ℝ) / ((2 * (S + 1) : ℕ) : ℝ)) := by
        ring
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    have h2 : ((policies[i.val].2 : ℕ) : ℝ) / (2 * (B_A_stage S A : ℝ)) ≤
        (((policies[i.val].2 * ell : ℕ) : ℝ)) / (L : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      push_cast
      have hmul := mul_le_mul_of_nonneg_left hell_ge hk_nn
      have heq : ((policies[i.val].2 : ℕ) : ℝ) * ((L : ℝ) / (2 * (B_A_stage S A : ℝ))) =
          ((policies[i.val].2 : ℕ) : ℝ) * (L : ℝ) / (2 * (B_A_stage S A : ℝ)) := by ring
      rw [heq, div_le_iff₀ (by positivity)] at hmul
      linarith
    linarith
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact occSA_mono_known s1 (fun _ => Finset.subset_univ _) hP_full _ h s a

-- ############################################################################
-- Module: S04_Concentration
-- ############################################################################

-- ============================================================================
-- Section 1: Elementary Exponential Bounds for Chernoff and Bernstein
-- ============================================================================

lemma log_two_lt_three_quarters : Real.log 2 < (3 : ℝ) / 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (3 : ℝ) / 4) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma exp_le_quad_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
  set y := -x
  have hy : 0 ≤ y := by linarith
  have hexp : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
    have h := Real.sum_le_exp_of_nonneg hy 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hq_pos : 0 < 1 - y + y ^ 2 / 2 := by nlinarith
  have hprod : 1 ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by
    have hid : (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) - 1 =
        y ^ 3 / 6 + y ^ 4 / 12 + y ^ 5 / 12 := by ring
    have hnn : 0 ≤ y ^ 3 / 6 + y ^ 4 / 12 + y ^ 5 / 12 := by positivity
    linarith
  have hmul : 1 ≤ (1 - y + y ^ 2 / 2) * Real.exp y :=
    le_trans hprod (mul_le_mul_of_nonneg_left hexp (le_of_lt hq_pos))
  have hinv : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos y)]
    linarith
  have h1 : -y = x := by simp only [y]; ring
  have h2 : 1 - y + y ^ 2 / 2 = 1 + x + x ^ 2 / 2 := by simp only [y]; ring
  rw [h1, h2] at hinv
  exact hinv

lemma factorial_ge_two_mul_three_pow : ∀ k : ℕ, 2 * 3 ^ k ≤ (k + 2).factorial
  | 0 => by norm_num
  | k + 1 => by
    have ih := factorial_ge_two_mul_three_pow k
    have hfac : (k + 3).factorial = (k + 3) * (k + 2).factorial := Nat.factorial_succ (k + 2)
    have h3 : 3 ≤ k + 3 := by omega
    calc 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ (k + 3) * (k + 2).factorial := Nat.mul_le_mul h3 ih
      _ = (k + 3).factorial := hfac.symm

lemma exp_le_bernstein_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x < 3) :
    Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - x / 3)) := by
  have hsum_exp : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ x
  have hr0 : 0 ≤ x / 3 := by linarith
  have hr1 : x / 3 < 1 := by linarith
  have hgeom : HasSum (fun k : ℕ => (x ^ 2 / 2) * (x / 3) ^ k)
      ((x ^ 2 / 2) * (1 - x / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left (x ^ 2 / 2)
  -- Shift exp series by 2 terms: exp x = 1 + x + sum_{k >= 0} x^(k+2) / (k+2)!.
  have hshift : HasSum (fun k : ℕ => x ^ (k + 2) / ((k + 2).factorial : ℝ))
      (Real.exp x - (1 + x)) := by
    have h1 := (hasSum_nat_add_iff' 2 (f := fun n : ℕ => x ^ n / (n.factorial : ℝ))).mpr hsum_exp
    have hsum2 : ∑ i ∈ Finset.range 2, x ^ i / (i.factorial : ℝ) = 1 + x := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rwa [hsum2] at h1
  have hterm_le : ∀ k : ℕ,
      x ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ (x ^ 2 / 2) * (x / 3) ^ k := by
    intro k
    have hfac : (2 : ℝ) * 3 ^ k ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast factorial_ge_two_mul_three_pow k
    have h23_pos : (0 : ℝ) < (2 : ℝ) * 3 ^ k := by positivity
    have heq : (x ^ 2 / 2) * (x / 3) ^ k = x ^ (k + 2) / ((2 : ℝ) * 3 ^ k) := by
      rw [div_pow]; ring
    rw [heq]
    exact div_le_div_of_nonneg_left (pow_nonneg hx0 (k + 2)) h23_pos hfac
  have hle : Real.exp x - (1 + x) ≤ (x ^ 2 / 2) * (1 - x / 3)⁻¹ :=
    hasSum_le hterm_le hshift hgeom
  have hrhs : (x ^ 2 / 2) * (1 - x / 3)⁻¹ = x ^ 2 / (2 * (1 - x / 3)) := by
    have hne : 1 - x / 3 ≠ 0 := by linarith
    field_simp
  linarith

lemma bernoulli_mgf_bernstein {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlam0 : 0 < lam) (hlam3 : lam < 3) :
    (1 - p) * Real.exp (-lam * p) + p * Real.exp (lam * (1 - p)) ≤
    Real.exp (p * (1 - p) * lam ^ 2 / (2 * (1 - lam / 3))) := by
  have h1m_pos : 0 < 1 - lam / 3 := by linarith
  have h1 : Real.exp (-lam * p) ≤ 1 + (-lam * p) + (-lam * p) ^ 2 / 2 :=
    exp_le_quad_nonpos (by nlinarith)
  have h1' : (-lam * p) ^ 2 / 2 ≤ (-lam * p) ^ 2 / (2 * (1 - lam / 3)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    linarith
  have h2 : Real.exp (lam * (1 - p)) ≤
      1 + lam * (1 - p) + (lam * (1 - p)) ^ 2 / (2 * (1 - lam * (1 - p) / 3)) :=
    exp_le_bernstein_nonneg (by nlinarith) (by nlinarith)
  have h2' : (lam * (1 - p)) ^ 2 / (2 * (1 - lam * (1 - p) / 3)) ≤
      (lam * (1 - p)) ^ 2 / (2 * (1 - lam / 3)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith
  have hcomb : (1 - p) * Real.exp (-lam * p) + p * Real.exp (lam * (1 - p)) ≤
      1 + p * (1 - p) * lam ^ 2 / (2 * (1 - lam / 3)) := by
    have ha := mul_le_mul_of_nonneg_left (le_trans h1 (add_le_add_left h1' _)) (by linarith : 0 ≤ 1 - p)
    have hb := mul_le_mul_of_nonneg_left (le_trans h2 (add_le_add_left h2' _)) hp0
    have hid : (1 - p) * (1 + -lam * p + (-lam * p) ^ 2 / (2 * (1 - lam / 3))) +
        p * (1 + lam * (1 - p) + (lam * (1 - p)) ^ 2 / (2 * (1 - lam / 3))) =
        1 + p * (1 - p) * lam ^ 2 / (2 * (1 - lam / 3)) := by
      field_simp
      ring
    linarith
  exact le_trans hcomb (by have := Real.add_one_le_exp (p * (1 - p) * lam ^ 2 / (2 * (1 - lam / 3))); linarith)

-- ============================================================================
-- Section 2: Finite-Product Probability Space, Chernoff, and Bernstein
-- ============================================================================

def prodProb {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (p : (i : ι) → κ i → ℝ) (ω : (i : ι) → κ i) : ℝ :=
  ∏ i : ι, p i (ω i)

lemma prodProb_nonneg {ι : Type*} [Fintype ι] {κ : ι → Type*}
    {p : (i : ι) → κ i → ℝ} (hp : ∀ i x, 0 ≤ p i x) (ω : (i : ι) → κ i) :
    0 ≤ prodProb p ω :=
  Finset.prod_nonneg fun i _ => hp i (ω i)

lemma prodProb_sum_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {p : (i : ι) → κ i → ℝ} (hsum : ∀ i, ∑ x : κ i, p i x = 1) :
    ∑ ω : (i : ι) → κ i, prodProb p ω = 1 := by
  unfold prodProb
  rw [← Fintype.prod_sum]
  simp [hsum]

lemma prodProb_expect_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (p : (i : ι) → κ i → ℝ) (f : (i : ι) → κ i → ℝ) :
    ∑ ω : (i : ι) → κ i, prodProb p ω * ∏ i : ι, f i (ω i) =
    ∏ i : ι, ∑ x : κ i, p i x * f i x := by
  unfold prodProb
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => p i x * f i x)).symm

lemma finite_markov {Ω : Type*} [Fintype Ω]
    {prob g : Ω → ℝ} (hp : ∀ ω, 0 ≤ prob ω) (hg : ∀ ω, 0 ≤ g ω)
    {t : ℝ} (ht : 0 < t) (E : Ω → Prop) [DecidablePred E]
    (hE : ∀ ω, E ω → t ≤ g ω) :
    ∑ ω ∈ Finset.univ.filter E, prob ω ≤ (∑ ω : Ω, prob ω * g ω) / t := by
  rw [le_div_iff₀ ht, Finset.sum_mul]
  calc ∑ ω ∈ Finset.univ.filter E, prob ω * t
      ≤ ∑ ω ∈ Finset.univ.filter E, prob ω * g ω := by
        refine Finset.sum_le_sum fun ω hω => ?_
        exact mul_le_mul_of_nonneg_left (hE ω (Finset.mem_filter.mp hω).2) (hp ω)
    _ ≤ ∑ ω : Ω, prob ω * g ω :=
        Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hp ω) (hg ω)

-- Cylinder probability on finite product space.
lemma prodProb_cylinder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {p : (i : ι) → κ i → ℝ} (hsum : ∀ i, ∑ x : κ i, p i x = 1)
    (S : Finset ι) (v : (i : ι) → κ i) :
    ∑ ω ∈ Finset.univ.filter (fun ω : (i : ι) → κ i => ∀ i ∈ S, ω i = v i), prodProb p ω =
    ∏ i ∈ S, p i (v i) := by
  let f : (i : ι) → κ i → ℝ := fun i x => if i ∈ S then (if x = v i then 1 else 0) else 1
  have hind : ∀ ω : (i : ι) → κ i,
      (∏ i : ι, f i (ω i)) = if (∀ i ∈ S, ω i = v i) then 1 else 0 := by
    intro ω
    by_cases h : ∀ i ∈ S, ω i = v i
    · rw [if_pos h]
      apply Finset.prod_eq_one
      intro i _
      dsimp only [f]
      split_ifs with hi hv
      · rfl
      · exact absurd (h i hi) hv
      · rfl
    · rw [if_neg h]
      push_neg at h
      obtain ⟨i0, hi0S, hne⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i0)
      simp [f, hi0S, hne]
  have hLHS : (∑ ω ∈ Finset.univ.filter (fun ω : (i : ι) → κ i => ∀ i ∈ S, ω i = v i), prodProb p ω) =
      ∑ ω : (i : ι) → κ i, prodProb p ω * ∏ i : ι, f i (ω i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hind ω]
    split_ifs <;> ring
  rw [hLHS, prodProb_expect_prod]
  have hfac : ∀ i : ι, (∑ x : κ i, p i x * f i x) = if i ∈ S then p i (v i) else 1 := by
    intro i
    dsimp only [f]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, hsum i]
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext i; simp

-- Multiplicative Chernoff lower tail on a finite product space: Pr[N < mu / 2] <= exp(-mu / 8).
theorem prodProb_chernoff_lower {L : ℕ} {κ : Fin L → Type*} [∀ i, Fintype (κ i)]
    {p : (i : Fin L) → κ i → ℝ}
    (hp0 : ∀ i x, 0 ≤ p i x) (hsum : ∀ i, ∑ x : κ i, p i x = 1)
    (ind : (i : Fin L) → κ i → Bool) :
    let q : Fin L → ℝ := fun i => ∑ x : κ i, if ind i x then p i x else 0
    let mu : ℝ := ∑ i : Fin L, q i
    let N : ((i : Fin L) → κ i) → ℝ := fun ω => ∑ i : Fin L, if ind i (ω i) then 1 else 0
    ∑ ω ∈ Finset.univ.filter (fun ω => N ω < mu / 2), prodProb p ω ≤ Real.exp (-mu / 8) := by
  intro q mu N
  have hq_nn : ∀ i, 0 ≤ q i := fun i =>
    Finset.sum_nonneg fun x _ => by split_ifs; exact hp0 i x; exact le_refl 0
  have hmu_nn : 0 ≤ mu := Finset.sum_nonneg fun i _ => hq_nn i
  set t := Real.log 2
  have ht_pos : 0 < t := Real.log_pos (by norm_num)
  let g : ((i : Fin L) → κ i) → ℝ := fun ω => Real.exp (-t * N ω)
  have hmarkov := finite_markov (g := g) (prodProb_nonneg hp0) (fun ω => le_of_lt (Real.exp_pos _))
    (Real.exp_pos (-t * (mu / 2))) (fun ω => N ω < mu / 2)
    (fun ω hω => Real.exp_le_exp.mpr (by nlinarith))
  -- Compute E[g] = prod_i E[exp(-t * ind_i)] <= exp(-mu / 2).
  have hg_prod : ∀ ω, g ω = ∏ i : Fin L, Real.exp (-t * if ind i (ω i) then 1 else 0) := by
    intro ω
    simp only [g, N, Finset.mul_sum, Real.exp_sum]
  have hE_le : ∑ ω : (i : Fin L) → κ i, prodProb p ω * g ω ≤ Real.exp (-mu / 2) := by
    simp_rw [hg_prod]
    rw [prodProb_expect_prod (f := fun i x => Real.exp (-t * if ind i x then 1 else 0))]
    have hfactor : ∀ i : Fin L,
        ∑ x : κ i, p i x * Real.exp (-t * if ind i x then 1 else 0) ≤ Real.exp (-q i / 2) := by
      intro i
      have hexp_t : Real.exp (-t) = (1 : ℝ) / 2 := by
        simp only [t, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have hterm : ∀ x : κ i,
          p i x * Real.exp (-t * if ind i x then 1 else 0) =
          p i x - (1 / 2 : ℝ) * (if ind i x then p i x else 0) := by
        intro x
        cases hix : ind i x with
        | false => simp
        | true =>
          simp only [↓reduceIte, mul_one, hexp_t]
          ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, hsum i, ← Finset.mul_sum]
      have h1 : 1 - (1 / 2 : ℝ) * q i = -q i / 2 + 1 := by ring
      rw [h1]
      exact Real.add_one_le_exp (-q i / 2)
    calc ∏ i : Fin L, ∑ x : κ i, p i x * Real.exp (-t * if ind i x then 1 else 0)
        ≤ ∏ i : Fin L, Real.exp (-q i / 2) :=
          Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun x _ =>
            mul_nonneg (hp0 i x) (le_of_lt (Real.exp_pos _))) (fun i _ => hfactor i)
      _ = Real.exp (∑ i : Fin L, -q i / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (-mu / 2) := by
          congr 1
          simp only [mu, div_eq_mul_inv, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
  calc ∑ ω ∈ Finset.univ.filter (fun ω => N ω < mu / 2), prodProb p ω
      ≤ (∑ ω : (i : Fin L) → κ i, prodProb p ω * g ω) / Real.exp (-t * (mu / 2)) := hmarkov
    _ ≤ Real.exp (-mu / 2) / Real.exp (-t * (mu / 2)) :=
        div_le_div_of_nonneg_right hE_le (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-mu / 2 - (-t * (mu / 2))) := (Real.exp_sub _ _).symm
    _ ≤ Real.exp (-mu / 8) := by
        apply Real.exp_le_exp.mpr
        have hlt := log_two_lt_three_quarters
        nlinarith

-- One-sided Bernstein tail for n i.i.d. Bernoullis on finite product space.
lemma prodProb_bernstein_one_sided {n : ℕ} (hn : 1 ≤ n) {κ : Type*} [Fintype κ]
    {q : κ → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hqsum : ∑ x : κ, q x = 1)
    (ind : κ → Bool) {iota : ℝ} (hiota : 0 < iota) :
    let p : ℝ := ∑ x : κ, if ind x then q x else 0
    let t : ℝ := Real.sqrt (2 * (n : ℝ) * p * (1 - p) * iota) + iota
    let Z : (Fin n → κ) → ℝ := fun ω => ∑ i : Fin n, ((if ind (ω i) then (1 : ℝ) else 0) - p)
    ∑ ω ∈ Finset.univ.filter (fun ω => t < Z ω), prodProb (fun _ : Fin n => q) ω ≤ Real.exp (-iota) := by
  intro p t Z
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun x _ => by split_ifs; exact hq0 x; exact le_refl 0
  have hp1 : p ≤ 1 := by
    calc p = ∑ x : κ, if ind x then q x else 0 := rfl
      _ ≤ ∑ x : κ, q x := Finset.sum_le_sum fun x _ => by split_ifs; exact le_refl _; exact hq0 x
      _ = 1 := hqsum
  have hv_nn : 0 ≤ (n : ℝ) * p * (1 - p) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  set v := (n : ℝ) * p * (1 - p)
  have ht_eq : t = Real.sqrt (2 * v * iota) + iota := by
    dsimp only [t, v]; congr 2; ring
  have ht_pos : 0 < t := by
    have : 0 ≤ Real.sqrt (2 * v * iota) := Real.sqrt_nonneg _
    rw [ht_eq]
    linarith
  by_cases hv0 : v = 0
  · -- Degenerate Bernoulli (p = 0 or p = 1): Z = 0 almost surely, so tail prob = 0 <= exp(-iota).
    have hzero : ∑ ω ∈ Finset.univ.filter (fun ω => t < Z ω), prodProb (fun _ : Fin n => q) ω = 0 := by
      apply Finset.sum_eq_zero
      intro ω hω
      have hgt : t < Z ω := (Finset.mem_filter.mp hω).2
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hp01 : p = 0 ∨ p = 1 := by
        have hmul0 : (n : ℝ) * (p * (1 - p)) = 0 := by dsimp only [v] at hv0; linarith
        rcases mul_eq_zero.mp hmul0 with h1 | h2
        · exact absurd h1 hn_ne
        · rcases mul_eq_zero.mp h2 with h3 | h4
          · left; exact h3
          · right; linarith
      unfold prodProb
      rcases hp01 with hpz | hpo
      · -- p = 0: must have some i with ind (ω i) = true (else Z ω = 0 < t), hence q (ω i) = 0!
        have hex : ∃ i : Fin n, ind (ω i) = true := by
          by_contra hall
          push_neg at hall
          have hZ0 : Z ω = 0 := by
            dsimp only [Z]
            apply Finset.sum_eq_zero; intro i _
            have hbi : ind (ω i) = false := Bool.eq_false_iff.mpr (hall i)
            simp [hbi, hpz]
          linarith
        obtain ⟨i0, hi0⟩ := hex
        have hq0_i : q (ω i0) = 0 := by
          have hle : q (ω i0) ≤ p := by
            dsimp only [p]
            have h1 := Finset.single_le_sum
              (f := fun x : κ => if ind x = true then q x else 0)
              (fun x _ => by dsimp only; split_ifs; exact hq0 x; exact le_refl 0)
              (Finset.mem_univ (ω i0))
            simpa [hi0] using h1
          linarith [hq0 (ω i0)]
        exact Finset.prod_eq_zero (Finset.mem_univ i0) hq0_i
      · -- p = 1: Z ω <= 0 always, contradicting t < Z ω!
        exfalso
        have hZle : Z ω ≤ 0 := by
          dsimp only [Z]
          apply Finset.sum_nonpos; intro i _
          rw [hpo]
          split_ifs <;> norm_num
        linarith
    rw [hzero]
    exact le_of_lt (Real.exp_pos _)
  have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
  set lam := t / (v + t / 3)
  have hden_pos : 0 < v + t / 3 := by linarith
  have hlam0 : 0 < lam := div_pos ht_pos hden_pos
  have hlam3 : lam < 3 := by
    unfold lam
    rw [div_lt_iff₀ hden_pos]
    linarith
  let g : (Fin n → κ) → ℝ := fun ω => Real.exp (lam * Z ω)
  have hmarkov := finite_markov (g := g) (prodProb_nonneg (fun _ => hq0))
    (fun ω => le_of_lt (Real.exp_pos _)) (Real.exp_pos (lam * t)) (fun ω => t < Z ω)
    (fun ω hω => Real.exp_le_exp.mpr (by nlinarith))
  have hg_prod : ∀ ω, g ω = ∏ i : Fin n, Real.exp (lam * ((if ind (ω i) then (1 : ℝ) else 0) - p)) := by
    intro ω
    simp only [g, Z, Finset.mul_sum, Real.exp_sum]
  have hsingle : ∑ x : κ, q x * Real.exp (lam * ((if ind x then (1 : ℝ) else 0) - p)) ≤
      Real.exp (p * (1 - p) * lam ^ 2 / (2 * (1 - lam / 3))) := by
    have hsplit : ∑ x : κ, q x * Real.exp (lam * ((if ind x then (1 : ℝ) else 0) - p)) =
        (1 - p) * Real.exp (-lam * p) + p * Real.exp (lam * (1 - p)) := by
      have hterm : ∀ x : κ,
          q x * Real.exp (lam * ((if ind x then (1 : ℝ) else 0) - p)) =
          (if ind x then q x else 0) * Real.exp (lam * (1 - p)) +
          (q x - (if ind x then q x else 0)) * Real.exp (-lam * p) := by
        intro x
        cases hix : ind x with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, mul_neg, sub_zero, zero_mul, zero_add]
          ring_nf
        | true =>
          simp only [↓reduceIte, sub_self, zero_mul, add_zero]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          Finset.sum_sub_distrib, hqsum]
      ring
    rw [hsplit]
    exact bernoulli_mgf_bernstein hp0 hp1 hlam0 hlam3
  have hE_le : ∑ ω : Fin n → κ, prodProb (fun _ : Fin n => q) ω * g ω ≤
      Real.exp (v * lam ^ 2 / (2 * (1 - lam / 3))) := by
    simp_rw [hg_prod]
    let p_val : ℝ := p
    have hE_eq : (∑ ω : Fin n → κ,
        prodProb (fun _ : Fin n => q) ω *
          ∏ i : Fin n, Real.exp (lam * ((if ind (ω i) then (1 : ℝ) else 0) - p_val))) =
        ∏ _i : Fin n, ∑ x : κ, q x * Real.exp (lam * ((if ind x then (1 : ℝ) else 0) - p_val)) :=
      prodProb_expect_prod (p := fun _ : Fin n => q)
        (f := fun _ x => Real.exp (lam * ((if ind x then (1 : ℝ) else 0) - p_val)))
    rw [hE_eq]
    calc ∏ _i : Fin n, ∑ x : κ, q x * Real.exp (lam * ((if ind x then (1 : ℝ) else 0) - p))
        ≤ ∏ _i : Fin n, Real.exp (p * (1 - p) * lam ^ 2 / (2 * (1 - lam / 3))) :=
          Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun x _ =>
            mul_nonneg (hq0 x) (le_of_lt (Real.exp_pos _))) (fun _ _ => hsingle)
      _ = Real.exp ((n : ℝ) * (p * (1 - p) * lam ^ 2 / (2 * (1 - lam / 3)))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      _ = Real.exp (v * lam ^ 2 / (2 * (1 - lam / 3))) := by
          congr 1; simp only [v]; ring
  -- Algebra: lam * t - v * lam^2 / (2*(1 - lam/3)) >= t^2 / (2*(v + t/3)) >= iota.
  have hexp_bound : v * lam ^ 2 / (2 * (1 - lam / 3)) - lam * t ≤ -iota := by
    have h1m : 1 - lam / 3 = v / (v + t / 3) := by
      unfold lam; field_simp; ring
    have hquad : v * lam ^ 2 / (2 * (1 - lam / 3)) - lam * t = -t ^ 2 / (2 * (v + t / 3)) := by
      rw [h1m]
      unfold lam
      field_simp
      ring
    rw [hquad]
    have htsq : 2 * (v + t / 3) * iota ≤ t ^ 2 := by
      have hsq : (Real.sqrt (2 * v * iota)) ^ 2 = 2 * v * iota :=
        Real.sq_sqrt (by positivity)
      have hsr : 0 ≤ Real.sqrt (2 * v * iota) := Real.sqrt_nonneg _
      have hexp_t : t ^ 2 = 2 * v * iota + 2 * iota * Real.sqrt (2 * v * iota) + iota ^ 2 := by
        rw [ht_eq]; nlinarith
      have hrhs_t : 2 * (v + t / 3) * iota =
          2 * v * iota + (2 / 3 : ℝ) * iota * Real.sqrt (2 * v * iota) + (2 / 3 : ℝ) * iota ^ 2 := by
        rw [ht_eq]; ring
      nlinarith
    have hdiv : iota ≤ t ^ 2 / (2 * (v + t / 3)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hneg : -t ^ 2 / (2 * (v + t / 3)) = -(t ^ 2 / (2 * (v + t / 3))) := by ring
    linarith
  calc ∑ ω ∈ Finset.univ.filter (fun ω => t < Z ω), prodProb (fun _ : Fin n => q) ω
      ≤ (∑ ω : Fin n → κ, prodProb (fun _ : Fin n => q) ω * g ω) / Real.exp (lam * t) := hmarkov
    _ ≤ Real.exp (v * lam ^ 2 / (2 * (1 - lam / 3))) / Real.exp (lam * t) :=
        div_le_div_of_nonneg_right hE_le (le_of_lt (Real.exp_pos _))
    _ = Real.exp (v * lam ^ 2 / (2 * (1 - lam / 3)) - lam * t) := (Real.exp_sub _ _).symm
    _ ≤ Real.exp (-iota) := Real.exp_le_exp.mpr hexp_bound

-- Two-sided Bernstein bound for empirical transition probability p_hat(s').
theorem prodProb_bernstein_bernoulli {n S : ℕ} (hn : 1 ≤ n)
    {q : Fin S → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hqsum : ∑ x : Fin S, q x = 1)
    (s' : Fin S) {iota : ℝ} (hiota : 0 < iota) :
    let phat : (Fin n → Fin S) → ℝ :=
      fun ω => (∑ i : Fin n, if ω i = s' then (1 : ℝ) else 0) / (n : ℝ)
    ∑ ω ∈ Finset.univ.filter (fun ω =>
        Real.sqrt (2 * q s' * iota / (n : ℝ)) + iota / (n : ℝ) < |phat ω - q s'|),
      prodProb (fun _ : Fin n => q) ω ≤ 2 * Real.exp (-iota) := by
  intro phat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp0 : 0 ≤ q s' := hq0 s'
  have hp1 : q s' ≤ 1 := by
    calc q s' ≤ ∑ x : Fin S, q x := Finset.single_le_sum (fun x _ => hq0 x) (Finset.mem_univ s')
      _ = 1 := hqsum
  let ind1 : Fin S → Bool := fun x => decide (x = s')
  let ind2 : Fin S → Bool := fun x => decide (x ≠ s')
  have hp1_eq : (∑ x : Fin S, if ind1 x then q x else 0) = q s' := by
    simp [ind1]
  have hp2_eq : (∑ x : Fin S, if ind2 x then q x else 0) = 1 - q s' := by
    have hsplit : ∀ x : Fin S, (if ind2 x then q x else 0) = q x - (if x = s' then q x else 0) := by
      intro x; by_cases hx : x = s' <;> simp [ind2, hx]
    simp_rw [hsplit, Finset.sum_sub_distrib, hqsum]
    simp
  have hup := prodProb_bernstein_one_sided hn hq0 hqsum ind1 hiota
  have hlo := prodProb_bernstein_one_sided hn hq0 hqsum ind2 hiota
  rw [hp1_eq] at hup
  rw [hp2_eq] at hlo
  set t := Real.sqrt (2 * (n : ℝ) * q s' * (1 - q s') * iota) + iota
  have ht_le : t / (n : ℝ) ≤ Real.sqrt (2 * q s' * iota / (n : ℝ)) + iota / (n : ℝ) := by
    unfold t
    rw [add_div]
    apply add_le_add_right
    have h1m : 0 ≤ 1 - q s' := by linarith
    have hdiv_sqrt : Real.sqrt (2 * (n : ℝ) * q s' * (1 - q s') * iota) / (n : ℝ) =
        Real.sqrt (2 * (n : ℝ) * q s' * (1 - q s') * iota / (n : ℝ) ^ 2) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hn_pos)]
    rw [hdiv_sqrt]
    apply Real.sqrt_le_sqrt
    have h1 : 2 * (n : ℝ) * q s' * (1 - q s') * iota / (n : ℝ) ^ 2 =
        (2 * q s' * iota / (n : ℝ)) * (1 - q s') := by field_simp
    rw [h1]
    have hnn : 0 ≤ 2 * q s' * iota / (n : ℝ) := by positivity
    nlinarith
  let E_abs : (Fin n → Fin S) → Prop :=
    fun ω => Real.sqrt (2 * q s' * iota / (n : ℝ)) + iota / (n : ℝ) < |phat ω - q s'|
  let E_up : (Fin n → Fin S) → Prop :=
    fun ω => t < ∑ i : Fin n, ((if ind1 (ω i) then (1 : ℝ) else 0) - q s')
  let E_lo : (Fin n → Fin S) → Prop :=
    fun ω => Real.sqrt (2 * (n : ℝ) * (1 - q s') * (1 - (1 - q s')) * iota) + iota <
      ∑ i : Fin n, ((if ind2 (ω i) then (1 : ℝ) else 0) - (1 - q s'))
  have hsub : Finset.univ.filter E_abs ⊆ Finset.univ.filter E_up ∪ Finset.univ.filter E_lo := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    have hgt : t / (n : ℝ) < |phat ω - q s'| := lt_of_le_of_lt ht_le hω
    have hZ1 : (∑ i : Fin n, ((if ind1 (ω i) then (1 : ℝ) else 0) - q s')) =
        (n : ℝ) * (phat ω - q s') := by
      simp only [phat, ind1, decide_eq_true_eq, Finset.sum_sub_distrib, Finset.sum_const,
                 Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hZ2 : (∑ i : Fin n, ((if ind2 (ω i) then (1 : ℝ) else 0) - (1 - q s'))) =
        -(n : ℝ) * (phat ω - q s') := by
      have hterm : ∀ i : Fin n,
          ((if ind2 (ω i) then (1 : ℝ) else 0) - (1 - q s')) =
          -((if ind1 (ω i) then (1 : ℝ) else 0) - q s') := by
        intro i; by_cases h : ω i = s' <;> simp [ind1, ind2, h]
      simp_rw [hterm, Finset.sum_neg_distrib, hZ1]
      ring
    have ht_sym : Real.sqrt (2 * (n : ℝ) * (1 - q s') * (1 - (1 - q s')) * iota) + iota = t := by
      dsimp only [t]; congr 2; ring
    rw [lt_abs] at hgt
    rcases hgt with hpos | hneg
    · left
      dsimp only [E_up]
      rw [hZ1]
      exact (div_lt_iff₀ hn_pos).mp hpos |>.trans_eq (mul_comm _ _)
    · right
      dsimp only [E_lo]
      rw [ht_sym, hZ2]
      have := (div_lt_iff₀ hn_pos).mp hneg
      linarith
  calc ∑ ω ∈ Finset.univ.filter E_abs, prodProb (fun _ : Fin n => q) ω
      ≤ ∑ ω ∈ Finset.univ.filter E_up ∪ Finset.univ.filter E_lo,
          prodProb (fun _ : Fin n => q) ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => prodProb_nonneg (fun _ => hq0) ω)
    _ ≤ (∑ ω ∈ Finset.univ.filter E_up, prodProb (fun _ : Fin n => q) ω) +
        (∑ ω ∈ Finset.univ.filter E_lo, prodProb (fun _ : Fin n => q) ω) := by
        have hui := Finset.sum_union_inter (s₁ := Finset.univ.filter E_up)
          (s₂ := Finset.univ.filter E_lo) (f := prodProb (fun _ : Fin n => q))
        have hinter : 0 ≤ ∑ ω ∈ Finset.univ.filter E_up ∩ Finset.univ.filter E_lo,
            prodProb (fun _ : Fin n => q) ω :=
          Finset.sum_nonneg fun ω _ => prodProb_nonneg (fun _ => hq0) ω
        linarith
    _ ≤ Real.exp (-iota) + Real.exp (-iota) := add_le_add hup hlo
    _ = 2 * Real.exp (-iota) := by ring

-- ============================================================================
-- Section 3: Exact Finite Episodic MDP Trajectory Space and Tape Equivalence
-- ============================================================================

-- One episode records the H - 1 next states (s_1, ..., s_{H-1}); s_0 = s1 is fixed.
abbrev EpTraj (H S : ℕ) := Fin (H - 1) → Fin S
abbrev TrajSpace (K H S : ℕ) := Fin K → EpTraj H S

def epState {H S : ℕ} (s1 : Fin S) (tr : EpTraj H S) (h : Fin H) : Fin S :=
  if h0 : h.val = 0 then s1 else tr ⟨h.val - 1, by omega⟩

def epProb {H S A : ℕ} (M : MDP H S A) (π : Policy H S A) (tr : EpTraj H S) : ℝ :=
  ∏ t : Fin (H - 1),
    let h : Fin H := ⟨t.val, by omega⟩
    let s := epState M.s1 tr h
    M.P h s (π h s) (tr t)

lemma epProb_nonneg {H S A : ℕ} (M : MDP H S A) (π : Policy H S A) (tr : EpTraj H S) :
    0 ≤ epProb M π tr :=
  Finset.prod_nonneg fun _ _ => M.P_nonneg _ _ _ _

-- Prefix-product induction: sum over tr of epProb * f(s_h) equals sum_s occState(h, s) * f(s).
lemma epProb_expect_state_aux {H S A : ℕ} (M : MDP H S A) (π : Policy H S A) :
    ∀ (k : ℕ) (hk : k ≤ H - 1) (f : Fin S → ℝ),
      (∑ tr : Fin k → Fin S,
        (∏ t : Fin k,
          let s : Fin S := if t.val = 0 then M.s1 else tr ⟨t.val - 1, by omega⟩
          M.P ⟨t.val, by omega⟩ s (π ⟨t.val, by omega⟩ s) (tr t)) *
        f (if hk0 : k = 0 then M.s1 else tr ⟨k - 1, by omega⟩)) =
      ∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π k s * f s := by
  intro k
  induction k with
  | zero =>
    intro _ f
    simp [occStateNat]
  | succ k' ih =>
    intro hk f
    let equiv : (Fin (k' + 1) → Fin S) ≃ (Fin k' → Fin S) × Fin S :=
      { toFun := fun tr => (fun t => tr ⟨t.val, by omega⟩, tr ⟨k', Nat.lt_succ_self k'⟩)
        invFun := fun p t => if ht : t.val < k' then p.1 ⟨t.val, ht⟩ else p.2
        left_inv := fun tr => by
          funext t
          dsimp only
          split_ifs with ht
          · rfl
          · congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun p => by
          rcases p with ⟨pre, last⟩
          apply Prod.ext
          · funext t; simp [t.isLt]
          · simp }
    rw [← Fintype.sum_equiv equiv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hstep : ∀ (pre : Fin k' → Fin S) (last : Fin S),
        (∏ t : Fin (k' + 1),
          let tr := equiv.symm (pre, last)
          let s : Fin S := if t.val = 0 then M.s1 else tr ⟨t.val - 1, by omega⟩
          M.P ⟨t.val, by omega⟩ s (π ⟨t.val, by omega⟩ s) (tr t)) *
        f (if hk0 : k' + 1 = 0 then M.s1 else equiv.symm (pre, last) ⟨k' + 1 - 1, by omega⟩) =
        ((∏ t : Fin k',
          let s : Fin S := if t.val = 0 then M.s1 else pre ⟨t.val - 1, by omega⟩
          M.P ⟨t.val, by omega⟩ s (π ⟨t.val, by omega⟩ s) (pre t)) *
          let sLast : Fin S := if hk0 : k' = 0 then M.s1 else pre ⟨k' - 1, by omega⟩
          M.P ⟨k', by omega⟩ sLast (π ⟨k', by omega⟩ sLast) last) * f last := by
      intro pre last
      rw [Fin.prod_univ_castSucc]
      have hlast_eq : equiv.symm (pre, last) ⟨k' + 1 - 1, by omega⟩ = last := by
        simp [equiv]
      have hlast_eq2 : equiv.symm (pre, last) (Fin.last k') = last := by
        simp [equiv]
      simp only [Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceDIte, hlast_eq, hlast_eq2]
      congr 1
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        have hlt : t.val < k' := t.isLt
        have heq_t : equiv.symm (pre, last) t.castSucc = pre t := by
          simp [equiv, hlt]
        by_cases ht0 : t.val = 0
        · simp [ht0, heq_t]
        · have hlt_prev : t.val - 1 < k' := by omega
          have heq_p : equiv.symm (pre, last) ⟨t.val - 1, by omega⟩ = pre ⟨t.val - 1, by omega⟩ := by
            simp [equiv, hlt_prev]
          simp [ht0, heq_t, heq_p]
      · by_cases hk0 : k' = 0
        · simp [Fin.last, hk0]
        · have hlt_prev : k' - 1 < k' := by omega
          have heq_p : equiv.symm (pre, last) ⟨k' - 1, by omega⟩ = pre ⟨k' - 1, by omega⟩ := by
            simp [equiv, hlt_prev]
          simp [Fin.last, hk0, heq_p]
    simp_rw [hstep]
    have hinner : ∀ pre : Fin k' → Fin S,
        (∑ last : Fin S,
          ((∏ t : Fin k',
            let s : Fin S := if t.val = 0 then M.s1 else pre ⟨t.val - 1, by omega⟩
            M.P ⟨t.val, by omega⟩ s (π ⟨t.val, by omega⟩ s) (pre t)) *
            let sLast : Fin S := if hk0 : k' = 0 then M.s1 else pre ⟨k' - 1, by omega⟩
            M.P ⟨k', by omega⟩ sLast (π ⟨k', by omega⟩ sLast) last) * f last) =
        (∏ t : Fin k',
          let s : Fin S := if t.val = 0 then M.s1 else pre ⟨t.val - 1, by omega⟩
          M.P ⟨t.val, by omega⟩ s (π ⟨t.val, by omega⟩ s) (pre t)) *
        (let sLast : Fin S := if hk0 : k' = 0 then M.s1 else pre ⟨k' - 1, by omega⟩
          ∑ last : Fin S, M.P ⟨k', by omega⟩ sLast (π ⟨k', by omega⟩ sLast) last * f last) := by
      intro pre
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun last _ => by ring
    simp_rw [hinner]
    rw [ih (by omega) (fun s => ∑ last : Fin S, M.P ⟨k', by omega⟩ s (π ⟨k', by omega⟩ s) last * f last)]
    have hkH : k' < H := by omega
    simp only [occStateNat, dif_pos hkH, fullKnownSet, Finset.mem_univ, if_true]
    calc ∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π k' s *
          ∑ last : Fin S, M.P ⟨k', hkH⟩ s (π ⟨k', hkH⟩ s) last * f last
        = ∑ s : Fin S, ∑ last : Fin S,
          occStateNat M.s1 M.P (fullKnownSet H S A) π k' s *
            M.P ⟨k', hkH⟩ s (π ⟨k', hkH⟩ s) last * f last := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun last _ => by ring
      _ = ∑ last : Fin S, (∑ s : Fin S,
          occStateNat M.s1 M.P (fullKnownSet H S A) π k' s *
            M.P ⟨k', hkH⟩ s (π ⟨k', hkH⟩ s) last) * f last := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun last _ => (Finset.sum_mul _ _ _).symm

-- Sum out suffix trajectories after stage k (equals 1 by Markov transition sum = 1).
lemma epProb_expect_state {H S A : ℕ} (hH : 1 ≤ H) (M : MDP H S A) (π : Policy H S A)
    (h : Fin H) (f : Fin S → ℝ) :
    ∑ tr : EpTraj H S, epProb M π tr * f (epState M.s1 tr h) =
    ∑ s : Fin S, occState M.s1 M.P (fullKnownSet H S A) π h s * f s := by
  suffices hgen : ∀ (k : ℕ) (hk : k ≤ H - 1),
      (∑ tr : Fin (H - 1) → Fin S,
        (∏ t : Fin (H - 1),
          let s : Fin S := if t.val = 0 then M.s1 else tr ⟨t.val - 1, by omega⟩
          M.P ⟨t.val, by omega⟩ s (π ⟨t.val, by omega⟩ s) (tr t)) *
        f (if hk0 : k = 0 then M.s1 else tr ⟨k - 1, by omega⟩)) =
      ∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π k s * f s by
    have := hgen h.val (by omega)
    simpa [epProb, epState, occState] using this
  intro k hk
  suffices hpeel : ∀ (N : ℕ) (hN : N ≤ H - 1) (hkN : k ≤ N),
      (∑ tr : Fin N → Fin S,
        (∏ t : Fin N,
          let s : Fin S := if t.val = 0 then M.s1 else tr ⟨t.val - 1, by omega⟩
          M.P ⟨t.val, by omega⟩ s (π ⟨t.val, by omega⟩ s) (tr t)) *
        f (if hk0 : k = 0 then M.s1 else tr ⟨k - 1, by omega⟩)) =
      ∑ s : Fin S, occStateNat M.s1 M.P (fullKnownSet H S A) π k s * f s by
    exact hpeel (H - 1) (le_refl _) hk
  intro N hN hkN
  induction hd : N - k generalizing N with
  | zero =>
    have heq : N = k := by omega
    subst heq
    exact epProb_expect_state_aux M π N hN f
  | succ d ih =>
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    let equiv : (Fin (N' + 1) → Fin S) ≃ (Fin N' → Fin S) × Fin S :=
      { toFun := fun tr => (fun t => tr ⟨t.val, by omega⟩, tr ⟨N', Nat.lt_succ_self N'⟩)
        invFun := fun p t => if ht : t.val < N' then p.1 ⟨t.val, ht⟩ else p.2
        left_inv := fun tr => by
          funext t; dsimp only; split_ifs with ht
          · rfl
          · congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun p => by
          rcases p with ⟨pre, last⟩
          apply Prod.ext
          · funext t; simp [t.isLt]
          · simp }
    rw [← Fintype.sum_equiv equiv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hstep : ∀ (pre : Fin N' → Fin S),
        (∑ last : Fin S,
          (∏ t : Fin (N' + 1),
            let tr := equiv.symm (pre, last)
            let s : Fin S := if t.val = 0 then M.s1 else tr ⟨t.val - 1, by omega⟩
            M.P ⟨t.val, by omega⟩ s (π ⟨t.val, by omega⟩ s) (tr t)) *
          f (if hk0 : k = 0 then M.s1 else equiv.symm (pre, last) ⟨k - 1, by omega⟩)) =
        (∏ t : Fin N',
          let s : Fin S := if t.val = 0 then M.s1 else pre ⟨t.val - 1, by omega⟩
          M.P ⟨t.val, by omega⟩ s (π ⟨t.val, by omega⟩ s) (pre t)) *
        f (if hk0 : k = 0 then M.s1 else pre ⟨k - 1, by omega⟩) := by
      intro pre
      have hfac : ∀ last : Fin S,
          (∏ t : Fin (N' + 1),
            let tr := equiv.symm (pre, last)
            let s : Fin S := if t.val = 0 then M.s1 else tr ⟨t.val - 1, by omega⟩
            M.P ⟨t.val, by omega⟩ s (π ⟨t.val, by omega⟩ s) (tr t)) *
          f (if hk0 : k = 0 then M.s1 else equiv.symm (pre, last) ⟨k - 1, by omega⟩) =
          ((∏ t : Fin N',
            let s : Fin S := if t.val = 0 then M.s1 else pre ⟨t.val - 1, by omega⟩
            M.P ⟨t.val, by omega⟩ s (π ⟨t.val, by omega⟩ s) (pre t)) *
            f (if hk0 : k = 0 then M.s1 else pre ⟨k - 1, by omega⟩)) *
          (let sLast : Fin S := if hN0 : N' = 0 then M.s1 else pre ⟨N' - 1, by omega⟩;
            M.P ⟨N', by omega⟩ sLast (π ⟨N', by omega⟩ sLast) last) := by
        intro last
        rw [Fin.prod_univ_castSucc]
        have hf_eq : (if hk0 : k = 0 then M.s1 else equiv.symm (pre, last) ⟨k - 1, by omega⟩) =
            (if hk0 : k = 0 then M.s1 else pre ⟨k - 1, by omega⟩) := by
          split_ifs with hk0
          · rfl
          · have : k - 1 < N' := by omega
            simp [equiv, this]
        rw [hf_eq]
        have hlast_eq : equiv.symm (pre, last) (Fin.last N') = last := by simp [equiv]
        have hpre_prod : (∏ t : Fin N',
            let tr := equiv.symm (pre, last)
            let s : Fin S := if (t.castSucc : Fin (N' + 1)).val = 0 then M.s1
                             else tr ⟨(t.castSucc : Fin (N' + 1)).val - 1, by omega⟩
            M.P ⟨(t.castSucc : Fin (N' + 1)).val, by omega⟩ s
              (π ⟨(t.castSucc : Fin (N' + 1)).val, by omega⟩ s) (tr t.castSucc)) =
            ∏ t : Fin N',
              let s : Fin S := if t.val = 0 then M.s1 else pre ⟨t.val - 1, by omega⟩
              M.P ⟨t.val, by omega⟩ s (π ⟨t.val, by omega⟩ s) (pre t) := by
          refine Finset.prod_congr rfl fun t _ => ?_
          have hlt : t.val < N' := t.isLt
          have heq_t : equiv.symm (pre, last) t.castSucc = pre t := by simp [equiv, hlt]
          by_cases ht0 : t.val = 0
          · simp [ht0, heq_t]
          · have hlt_p : t.val - 1 < N' := by omega
            have heq_p : equiv.symm (pre, last) ⟨t.val - 1, by omega⟩ = pre ⟨t.val - 1, by omega⟩ := by
              simp [equiv, hlt_p]
            simp [ht0, heq_t, heq_p]
        have hlast_fac : (let tr := equiv.symm (pre, last);
            let s : Fin S := if (Fin.last N').val = 0 then M.s1
                             else tr ⟨(Fin.last N').val - 1, by simp [Fin.last]; omega⟩;
            M.P ⟨(Fin.last N').val, by simp [Fin.last]; omega⟩ s
              (π ⟨(Fin.last N').val, by simp [Fin.last]; omega⟩ s) (tr (Fin.last N'))) =
            (let sLast : Fin S := if hN0 : N' = 0 then M.s1 else pre ⟨N' - 1, by omega⟩;
            M.P ⟨N', by omega⟩ sLast (π ⟨N', by omega⟩ sLast) last) := by
          dsimp only
          rw [hlast_eq]
          by_cases hN0 : N' = 0
          · simp [Fin.last, hN0]
          · have hlt_p : N' - 1 < N' := by omega
            have heq_p : equiv.symm (pre, last) ⟨N' - 1, by omega⟩ = pre ⟨N' - 1, by omega⟩ := by
              simp [equiv, hlt_p]
            simp [Fin.last, hN0, heq_p]
        rw [hpre_prod, hlast_fac]
        ring
      simp_rw [hfac]
      rw [← Finset.mul_sum, M.P_sum_one, mul_one]
    simp_rw [hstep]
    exact ih N' (by omega) (by omega) (by omega)

lemma epProb_sum_one {H S A : ℕ} (hH : 1 ≤ H) (M : MDP H S A) (π : Policy H S A) :
    ∑ tr : EpTraj H S, epProb M π tr = 1 := by
  have h := epProb_expect_state hH M π ⟨0, hH⟩ (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  unfold occState
  exact occStateNat_full_sum_one M π hH

lemma epProb_occSA {H S A : ℕ} (hH : 1 ≤ H) (M : MDP H S A) (π : Policy H S A)
    (h : Fin H) (s : Fin S) (a : Fin A) :
    (∑ tr : EpTraj H S, if epState M.s1 tr h = s ∧ π h s = a then epProb M π tr else 0) =
    occSA M.s1 M.P (fullKnownSet H S A) π h s a := by
  have h1 := epProb_expect_state hH M π h (fun x => if x = s ∧ π h s = a then 1 else 0)
  have hLHS : (∑ tr : EpTraj H S, if epState M.s1 tr h = s ∧ π h s = a then epProb M π tr else 0) =
      ∑ tr : EpTraj H S, epProb M π tr * (if epState M.s1 tr h = s ∧ π h s = a then 1 else 0) := by
    refine Finset.sum_congr rfl fun tr _ => by split_ifs <;> ring
  rw [hLHS, h1]
  unfold occSA
  by_cases ha : π h s = a
  · simp [ha]
  · simp [ha]

-- Causal deterministic learner: episode k's policy depends ONLY on episodes j < k.
structure CausalLearner (K H S A : ℕ) where
  choosePolicy : (k : Fin K) → ((j : Fin K) → j.val < k.val → EpTraj H S) → Policy H S A

def CausalLearner.policyAt {K H S A : ℕ} (L : CausalLearner K H S A)
    (τ : TrajSpace K H S) (k : Fin K) : Policy H S A :=
  L.choosePolicy k (fun j _ => τ j)

lemma CausalLearner.policyAt_congr {K H S A : ℕ} (L : CausalLearner K H S A)
    {τ1 τ2 : TrajSpace K H S} {k : Fin K}
    (hpre : ∀ j : Fin K, j.val < k.val → τ1 j = τ2 j) :
    L.policyAt τ1 k = L.policyAt τ2 k := by
  unfold policyAt
  congr 1
  funext j hj
  exact hpre j hj

-- Exact sequential trajectory probability on TrajSpace K H S.
def trajProb {K H S A : ℕ} (M : MDP H S A) (L : CausalLearner K H S A)
    (τ : TrajSpace K H S) : ℝ :=
  ∏ k : Fin K, epProb M (L.policyAt τ k) (τ k)

lemma trajProb_nonneg {K H S A : ℕ} (M : MDP H S A) (L : CausalLearner K H S A)
    (τ : TrajSpace K H S) : 0 ≤ trajProb M L τ :=
  Finset.prod_nonneg fun _ _ => epProb_nonneg M _ _

-- Suffix marginalization on TrajSpace: for any prefix length m <= K,
-- summing trajProb over episodes >= m leaves only the prefix product.
lemma trajProb_sum_suffix {K H S A : ℕ} (hH : 1 ≤ H) (M : MDP H S A)
    (L : CausalLearner K H S A) (m : ℕ) (hm : m ≤ K) (f : TrajSpace K H S → ℝ)
    (hf : ∀ τ1 τ2 : TrajSpace K H S, (∀ j : Fin K, j.val < m → τ1 j = τ2 j) → f τ1 = f τ2) :
    ∑ τ : TrajSpace K H S, trajProb M L τ * f τ =
    ∑ pre : Fin m → EpTraj H S,
      (∏ j : Fin m,
        epProb M (L.choosePolicy ⟨j.val, by omega⟩
          (fun i hi => pre ⟨i.val, by dsimp only at hi; omega⟩)) (pre j)) *
      f (fun k => if hk : k.val < m then pre ⟨k.val, hk⟩ else fun _ => M.s1) := by
  suffices hpeel : ∀ (N : ℕ) (hN : N ≤ K) (hmN : m ≤ N),
      (∑ pre : Fin N → EpTraj H S,
        (∏ j : Fin N,
          epProb M (L.choosePolicy ⟨j.val, by omega⟩
            (fun i hi => pre ⟨i.val, by dsimp only at hi; omega⟩)) (pre j)) *
        f (fun k => if hk : k.val < m then pre ⟨k.val, lt_of_lt_of_le hk hmN⟩ else fun _ => M.s1)) =
      ∑ pre : Fin m → EpTraj H S,
        (∏ j : Fin m,
          epProb M (L.choosePolicy ⟨j.val, by omega⟩
            (fun i hi => pre ⟨i.val, by dsimp only at hi; omega⟩)) (pre j)) *
        f (fun k => if hk : k.val < m then pre ⟨k.val, hk⟩ else fun _ => M.s1) by
    have hK := hpeel K (le_refl K) hm
    rw [← hK]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hf_eq : f τ = f (fun k => if hk : k.val < m then τ ⟨k.val, lt_of_lt_of_le hk hm⟩ else fun _ => M.s1) :=
      hf _ _ fun j hj => by simp [hj]
    rw [hf_eq]
    rfl
  intro N hN hmN
  induction hd : N - m generalizing N with
  | zero =>
    have heq : N = m := by omega
    subst heq; rfl
  | succ d ih =>
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hmN' : m ≤ N' := by omega
    let equiv : (Fin (N' + 1) → EpTraj H S) ≃ (Fin N' → EpTraj H S) × EpTraj H S :=
      { toFun := fun tr => (fun j => tr ⟨j.val, by omega⟩, tr ⟨N', Nat.lt_succ_self N'⟩)
        invFun := fun p j => if hj : j.val < N' then p.1 ⟨j.val, hj⟩ else p.2
        left_inv := fun tr => by
          funext j; dsimp only; split_ifs with hj
          · rfl
          · congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun p => by
          rcases p with ⟨pre, last⟩
          apply Prod.ext
          · funext j; simp [j.isLt]
          · simp }
    rw [← Fintype.sum_equiv equiv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hstep : ∀ pre : Fin N' → EpTraj H S,
        (∑ last : EpTraj H S,
          (∏ j : Fin (N' + 1),
            epProb M (L.choosePolicy ⟨j.val, by omega⟩
              (fun i hi => equiv.symm (pre, last) ⟨i.val, by dsimp only at hi; omega⟩))
              (equiv.symm (pre, last) j)) *
          f (fun k => if hk : k.val < m then equiv.symm (pre, last) ⟨k.val, lt_of_lt_of_le hk hmN⟩
                      else fun _ => M.s1)) =
        (∏ j : Fin N',
          epProb M (L.choosePolicy ⟨j.val, by omega⟩
            (fun i hi => pre ⟨i.val, by dsimp only at hi; omega⟩)) (pre j)) *
        f (fun k => if hk : k.val < m then pre ⟨k.val, lt_of_lt_of_le hk hmN'⟩ else fun _ => M.s1) := by
      intro pre
      have hfac : ∀ last : EpTraj H S,
          (∏ j : Fin (N' + 1),
            epProb M (L.choosePolicy ⟨j.val, by omega⟩
              (fun i hi => equiv.symm (pre, last) ⟨i.val, by dsimp only at hi; omega⟩))
              (equiv.symm (pre, last) j)) *
          f (fun k => if hk : k.val < m then equiv.symm (pre, last) ⟨k.val, lt_of_lt_of_le hk hmN⟩
                      else fun _ => M.s1) =
          ((∏ j : Fin N',
            epProb M (L.choosePolicy ⟨j.val, by omega⟩
              (fun i hi => pre ⟨i.val, by dsimp only at hi; omega⟩)) (pre j)) *
            f (fun k => if hk : k.val < m then pre ⟨k.val, lt_of_lt_of_le hk hmN'⟩ else fun _ => M.s1)) *
          epProb M (L.choosePolicy ⟨N', by omega⟩ (fun i hi => pre ⟨i.val, by dsimp only at hi; omega⟩)) last := by
        intro last
        rw [Fin.prod_univ_castSucc]
        have hf_eq : (fun k : Fin K => if hk : k.val < m then equiv.symm (pre, last) ⟨k.val, lt_of_lt_of_le hk hmN⟩
                      else fun _ => M.s1) =
            (fun k : Fin K => if hk : k.val < m then pre ⟨k.val, lt_of_lt_of_le hk hmN'⟩ else fun _ => M.s1) := by
          funext k; split_ifs with hk
          · have : k.val < N' := lt_of_lt_of_le hk hmN'
            simp [equiv, this]
          · rfl
        rw [hf_eq]
        have hpre_eq : (∏ j : Fin N',
            epProb M (L.choosePolicy ⟨(j.castSucc : Fin (N' + 1)).val, by omega⟩
              (fun i hi => equiv.symm (pre, last) ⟨i.val, by dsimp only at hi; omega⟩))
              (equiv.symm (pre, last) j.castSucc)) =
            ∏ j : Fin N',
              epProb M (L.choosePolicy ⟨j.val, by omega⟩
                (fun i hi => pre ⟨i.val, by dsimp only at hi; omega⟩)) (pre j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          have h1 : equiv.symm (pre, last) j.castSucc = pre j := by simp [equiv, j.isLt]
          rw [h1]
          congr 2
          funext i hi
          have : i.val < N' := by have := j.isLt; simp at hi; omega
          simp [equiv, this]
        have hlast_eq : epProb M (L.choosePolicy ⟨(Fin.last N').val, by omega⟩
              (fun i hi => equiv.symm (pre, last) ⟨i.val, by dsimp only at hi; omega⟩))
              (equiv.symm (pre, last) (Fin.last N')) =
            epProb M (L.choosePolicy ⟨N', by omega⟩
              (fun i hi => pre ⟨i.val, by dsimp only at hi; omega⟩)) last := by
          have h1 : equiv.symm (pre, last) (Fin.last N') = last := by simp [equiv]
          rw [h1]
          congr 2
          funext i hi
          have : i.val < N' := by simpa [Fin.last] using hi
          simp [equiv, this]
        rw [hpre_eq, hlast_eq]
        ring
      simp_rw [hfac]
      rw [← Finset.mul_sum, epProb_sum_one hH M, mul_one]
    simp_rw [hstep]
    exact ih N' (by omega) hmN' (by omega)

lemma trajProb_sum_one {K H S A : ℕ} (hH : 1 ≤ H) (M : MDP H S A) (L : CausalLearner K H S A) :
    ∑ τ : TrajSpace K H S, trajProb M L τ = 1 := by
  have h := trajProb_sum_suffix hH M L 0 (Nat.zero_le K) (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at h
  rw [h]
  simp

-- Conditional Chernoff bound on a block [k0, k0 + len) whose policies depend ONLY on episodes < k0!
theorem trajProb_block_chernoff {K H S A : ℕ} (hH : 1 ≤ H) (M : MDP H S A)
    (L : CausalLearner K H S A) (k0 len : ℕ) (hklen : k0 + len ≤ K)
    (hblock_fixed : ∀ (j : Fin len) (τ1 τ2 : TrajSpace K H S),
      (∀ i : Fin K, i.val < k0 → τ1 i = τ2 i) →
      L.policyAt τ1 ⟨k0 + j.val, by omega⟩ = L.policyAt τ2 ⟨k0 + j.val, by omega⟩)
    (h : Fin H) (s : Fin S) (a : Fin A) {iota : ℝ} (_hiota : 0 < iota) :
    let mu : TrajSpace K H S → ℝ := fun τ =>
      ∑ j : Fin len, occSA M.s1 M.P (fullKnownSet H S A) (L.policyAt τ ⟨k0 + j.val, by omega⟩) h s a
    let N : TrajSpace K H S → ℝ := fun τ =>
      ∑ j : Fin len,
        if epState M.s1 (τ ⟨k0 + j.val, by omega⟩) h = s ∧
           L.policyAt τ ⟨k0 + j.val, by omega⟩ h s = a then 1 else 0
    ∑ τ ∈ Finset.univ.filter (fun τ => 8 * iota ≤ mu τ ∧ N τ < mu τ / 2), trajProb M L τ ≤
      Real.exp (-iota) := by
  intro mu N
  let f : TrajSpace K H S → ℝ := fun τ => if 8 * iota ≤ mu τ ∧ N τ < mu τ / 2 then 1 else 0
  have hLHS : (∑ τ ∈ Finset.univ.filter (fun τ => 8 * iota ≤ mu τ ∧ N τ < mu τ / 2), trajProb M L τ) =
      ∑ τ : TrajSpace K H S, trajProb M L τ * f τ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => by dsimp only [f]; split_ifs <;> ring
  rw [hLHS]
  -- Marginalize out episodes >= k0 + len.
  have hf_dep : ∀ τ1 τ2 : TrajSpace K H S,
      (∀ i : Fin K, i.val < k0 + len → τ1 i = τ2 i) → f τ1 = f τ2 := by
    intro τ1 τ2 heq
    have hpol : ∀ j : Fin len, L.policyAt τ1 ⟨k0 + j.val, by omega⟩ =
        L.policyAt τ2 ⟨k0 + j.val, by omega⟩ := fun j =>
      hblock_fixed j τ1 τ2 (fun i hi => heq i (by omega))
    have hmu : mu τ1 = mu τ2 := by
      dsimp only [mu]; refine Finset.sum_congr rfl fun j _ => by rw [hpol j]
    have hN : N τ1 = N τ2 := by
      dsimp only [N]; refine Finset.sum_congr rfl fun j _ => by
        rw [hpol j, heq ⟨k0 + j.val, by omega⟩ (by dsimp only; omega)]
    simp only [f, hmu, hN]
  rw [trajProb_sum_suffix hH M L (k0 + len) hklen f hf_dep]
  -- Split Fin (k0 + len) -> EpTraj into (pre : Fin k0 -> EpTraj, blk : Fin len -> EpTraj).
  let equiv : (Fin (k0 + len) → EpTraj H S) ≃ (Fin k0 → EpTraj H S) × (Fin len → EpTraj H S) :=
    { toFun := fun x => (fun i => x ⟨i.val, by omega⟩, fun j => x ⟨k0 + j.val, by omega⟩)
      invFun := fun p idx =>
        if h1 : idx.val < k0 then p.1 ⟨idx.val, h1⟩
        else p.2 ⟨idx.val - k0, by omega⟩
      left_inv := fun x => by
        funext idx; dsimp only; split_ifs with h1
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun p => by
        rcases p with ⟨pre, blk⟩
        apply Prod.ext
        · funext i; simp [i.isLt]
        · funext j
          have : ¬ (k0 + j.val < k0) := by omega
          simp [this] }
  rw [← Fintype.sum_equiv equiv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  -- For each fixed prefix pre, sum over blk is <= preProb * exp(-iota)!
  have hpre_bound : ∀ pre : Fin k0 → EpTraj H S,
      let preProb := ∏ i : Fin k0,
        epProb M (L.choosePolicy ⟨i.val, by omega⟩ (fun r hr => pre ⟨r.val, by dsimp only at hr; omega⟩)) (pre i)
      (∑ blk : Fin len → EpTraj H S,
        (∏ j : Fin (k0 + len),
          epProb M (L.choosePolicy ⟨j.val, by omega⟩
            (fun r hr => equiv.symm (pre, blk) ⟨r.val, by dsimp only at hr; omega⟩))
            (equiv.symm (pre, blk) j)) *
        f (fun k => if hk : k.val < k0 + len then equiv.symm (pre, blk) ⟨k.val, hk⟩
                    else fun _ => M.s1)) ≤
      preProb * Real.exp (-iota) := by
    intro pre preProb
    -- Define the fixed canonical trajectory extending pre with dummy episodes >= k0.
    let τ0 : TrajSpace K H S := fun k =>
      if hk : k.val < k0 then pre ⟨k.val, hk⟩ else fun _ => M.s1
    let piBlk : Fin len → Policy H S A := fun j => L.policyAt τ0 ⟨k0 + j.val, by omega⟩
    let pBlk : (j : Fin len) → EpTraj H S → ℝ := fun j tr => epProb M (piBlk j) tr
    let indBlk : (j : Fin len) → EpTraj H S → Bool := fun j tr =>
      decide (epState M.s1 tr h = s ∧ piBlk j h s = a)
    -- Show every policy inside [k0, k0 + len) equals piBlk j independent of blk!
    have hpol_blk : ∀ (blk : Fin len → EpTraj H S) (j : Fin len),
        L.policyAt (fun k => if hk : k.val < k0 + len then equiv.symm (pre, blk) ⟨k.val, hk⟩
                             else fun _ => M.s1) ⟨k0 + j.val, by omega⟩ = piBlk j := by
      intro blk j
      apply hblock_fixed j
      intro i hi
      have hi2 : i.val < k0 + len := by omega
      simp [τ0, equiv, hi, hi2]
    have hprod_split : ∀ blk : Fin len → EpTraj H S,
        (∏ j : Fin (k0 + len),
          epProb M (L.choosePolicy ⟨j.val, by omega⟩
            (fun r hr => equiv.symm (pre, blk) ⟨r.val, by dsimp only at hr; omega⟩))
            (equiv.symm (pre, blk) j)) =
        preProb * prodProb pBlk blk := by
      intro blk
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : equiv.symm (pre, blk) (Fin.castAdd len i) = pre i := by simp [equiv, i.isLt]
        rw [h1]
        congr 2
        funext r hr
        have : r.val < k0 := by have := i.isLt; simp at hr; omega
        simp [equiv, this]
      · unfold prodProb pBlk
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : equiv.symm (pre, blk) (Fin.natAdd k0 j) = blk j := by
          have : ¬ (k0 + j.val < k0) := by omega
          simp [equiv, Fin.natAdd, this]
        have h2 : L.choosePolicy ⟨(Fin.natAdd k0 j).val, by omega⟩
            (fun r hr => equiv.symm (pre, blk) ⟨r.val, by dsimp only at hr; omega⟩) = piBlk j := by
          have hpol := hpol_blk blk j
          rw [← hpol]
          unfold CausalLearner.policyAt
          congr 1
          funext r hr
          have hr2 : r.val < k0 + len := by simp [Fin.natAdd] at hr; omega
          simp [hr2]
        rw [h1, h2]
    simp_rw [hprod_split, mul_assoc, ← Finset.mul_sum]
    have hpre_nn : 0 ≤ preProb := Finset.prod_nonneg fun _ _ => epProb_nonneg M _ _
    apply mul_le_mul_of_nonneg_left _ hpre_nn
    -- Check mu_0 = sum_j occSA(piBlk j) = sum_j Pr[indBlk j].
    set mu0 : ℝ := ∑ j : Fin len, occSA M.s1 M.P (fullKnownSet H S A) (piBlk j) h s a
    have hq_eq : ∀ j : Fin len,
        (∑ tr : EpTraj H S, if indBlk j tr then pBlk j tr else 0) =
        occSA M.s1 M.P (fullKnownSet H S A) (piBlk j) h s a := by
      intro j
      simpa [indBlk, pBlk] using epProb_occSA hH M (piBlk j) h s a
    by_cases hmu8 : 8 * iota ≤ mu0
    · have hchern := prodProb_chernoff_lower (p := pBlk)
        (fun j tr => epProb_nonneg M _ tr) (fun j => epProb_sum_one hH M _) indBlk
      simp_rw [hq_eq] at hchern
      have hexp_le : Real.exp (-mu0 / 8) ≤ Real.exp (-iota) :=
        Real.exp_le_exp.mpr (by linarith)
      have hsum_eq : (∑ blk : Fin len → EpTraj H S,
          prodProb pBlk blk *
            f (fun k => if hk : k.val < k0 + len then equiv.symm (pre, blk) ⟨k.val, hk⟩
                        else fun _ => M.s1)) =
          ∑ blk ∈ Finset.univ.filter (fun blk =>
            (∑ j : Fin len, if indBlk j (blk j) then (1 : ℝ) else 0) < mu0 / 2),
          prodProb pBlk blk := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun blk _ => ?_
        set τb : TrajSpace K H S := fun k =>
          if hk : k.val < k0 + len then equiv.symm (pre, blk) ⟨k.val, hk⟩ else fun _ => M.s1
        have hmu_eq : mu τb = mu0 := by
          dsimp only [mu, mu0]; refine Finset.sum_congr rfl fun j _ => by rw [hpol_blk blk j]
        have hN_eq : N τb = ∑ j : Fin len, if indBlk j (blk j) then (1 : ℝ) else 0 := by
          dsimp only [N, indBlk]
          refine Finset.sum_congr rfl fun j _ => ?_
          have htr : τb ⟨k0 + j.val, by omega⟩ = blk j := by
            have h1 : k0 + j.val < k0 + len := by omega
            have h2 : ¬ (k0 + j.val < k0) := by omega
            simp [τb, equiv, h1, h2]
          rw [hpol_blk blk j, htr]
          simp
        simp only [f, hmu_eq, hN_eq, hmu8, true_and]
        split_ifs <;> ring
      rw [hsum_eq]
      exact le_trans hchern hexp_le
    · -- When mu0 < 8 * iota, f = 0 identically!
      have hzero : ∀ blk : Fin len → EpTraj H S,
          f (fun k => if hk : k.val < k0 + len then equiv.symm (pre, blk) ⟨k.val, hk⟩
                      else fun _ => M.s1) = 0 := by
        intro blk
        set τb : TrajSpace K H S := fun k =>
          if hk : k.val < k0 + len then equiv.symm (pre, blk) ⟨k.val, hk⟩ else fun _ => M.s1
        have hmu_eq : mu τb = mu0 := by
          dsimp only [mu, mu0]; refine Finset.sum_congr rfl fun j _ => by rw [hpol_blk blk j]
        simp [f, hmu_eq, hmu8]
      simp_rw [hzero, mul_zero, Finset.sum_const_zero]
      exact le_of_lt (Real.exp_pos _)
  calc ∑ pre : Fin k0 → EpTraj H S,
        ∑ blk : Fin len → EpTraj H S,
          (∏ j : Fin (k0 + len),
            epProb M (L.choosePolicy ⟨j.val, by omega⟩
              (fun r hr => equiv.symm (pre, blk) ⟨r.val, by dsimp only at hr; omega⟩))
              (equiv.symm (pre, blk) j)) *
          f (fun k => if hk : k.val < k0 + len then equiv.symm (pre, blk) ⟨k.val, hk⟩
                      else fun _ => M.s1)
      ≤ ∑ pre : Fin k0 → EpTraj H S,
          (∏ i : Fin k0,
            epProb M (L.choosePolicy ⟨i.val, by omega⟩
              (fun r hr => pre ⟨r.val, by dsimp only at hr; omega⟩)) (pre i)) * Real.exp (-iota) :=
        Finset.sum_le_sum fun pre _ => hpre_bound pre
    _ = (∑ pre : Fin k0 → EpTraj H S,
          ∏ i : Fin k0,
            epProb M (L.choosePolicy ⟨i.val, by omega⟩
              (fun r hr => pre ⟨r.val, by dsimp only at hr; omega⟩)) (pre i)) * Real.exp (-iota) :=
        (Finset.sum_mul _ _ _).symm
    _ = 1 * Real.exp (-iota) := by
        congr 1
        have h1 := trajProb_sum_suffix hH M L k0 (by omega) (fun _ => 1) (fun _ _ _ => rfl)
        simp only [mul_one] at h1
        rw [← h1, trajProb_sum_one hH M L]
    _ = Real.exp (-iota) := one_mul _

-- ============================================================================
-- Section 4: Independent-Tape Representation and Exact Pushforward Equivalence
-- ============================================================================

-- Tape index: (group : Fin G, stage : Fin (H - 1), state : Fin S, action : Fin A, visit : Fin K).
abbrev TapeIdx (G H S A K : ℕ) := Fin G × Fin (H - 1) × Fin S × Fin A × Fin K
abbrev TapeSpace (G H S A K : ℕ) := TapeIdx G H S A K → Fin S

def tapeMarginal {G H S A K : ℕ} (M : MDP H S A) (idx : TapeIdx G H S A K) : Fin S → ℝ :=
  M.P ⟨idx.2.1.val, by omega⟩ idx.2.2.1 idx.2.2.2.1

def tapeProb {G H S A K : ℕ} (M : MDP H S A) (ω : TapeSpace G H S A K) : ℝ :=
  prodProb (tapeMarginal M) ω

lemma tapeProb_nonneg {G H S A K : ℕ} (M : MDP H S A) (ω : TapeSpace G H S A K) :
    0 ≤ tapeProb M ω :=
  prodProb_nonneg (fun _ s' => M.P_nonneg _ _ _ s') ω

lemma tapeProb_sum_one {G H S A K : ℕ} (M : MDP H S A) :
    ∑ ω : TapeSpace G H S A K, tapeProb M ω = 1 :=
  prodProb_sum_one (fun _ => M.P_sum_one _ _ _)

-- Count prior visits to (g, t, s, a) strictly before episode k in trajectory τ under learner L.
def priorVisitCount {G K H S A : ℕ} (s1 : Fin S) (L : CausalLearner K H S A)
    (groupOf : Fin K → Fin G) (τ : TrajSpace K H S)
    (k : Fin K) (t : Fin (H - 1)) (s : Fin S) (a : Fin A) : ℕ :=
  (Finset.univ.filter (fun j : Fin K =>
    j.val < k.val ∧ groupOf j = groupOf k ∧
    epState s1 (τ j) ⟨t.val, by omega⟩ = s ∧
    L.policyAt τ j ⟨t.val, by omega⟩ s = a)).card

lemma priorVisitCount_lt_K {G K H S A : ℕ} (s1 : Fin S) (L : CausalLearner K H S A)
    (groupOf : Fin K → Fin G) (τ : TrajSpace K H S)
    (k : Fin K) (t : Fin (H - 1)) (s : Fin S) (a : Fin A) :
    priorVisitCount s1 L groupOf τ k t s a < K := by
  unfold priorVisitCount
  have hsub : Finset.univ.filter (fun j : Fin K =>
      j.val < k.val ∧ groupOf j = groupOf k ∧
      epState s1 (τ j) ⟨t.val, by omega⟩ = s ∧
      L.policyAt τ j ⟨t.val, by omega⟩ s = a) ⊆ Finset.univ.erase k := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_erase]
    exact ⟨fun heq => by subst heq; omega, Finset.mem_univ j⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at hcard
  have hklt := k.isLt
  omega

-- The exact tape index read at step (k, t) of trajectory τ.
def tapeIdxOfStep {G K H S A : ℕ} (s1 : Fin S) (L : CausalLearner K H S A)
    (groupOf : Fin K → Fin G) (τ : TrajSpace K H S) (k : Fin K) (t : Fin (H - 1)) :
    TapeIdx G H S A K :=
  let h : Fin H := ⟨t.val, by omega⟩
  let s := epState s1 (τ k) h
  let a := L.policyAt τ k h s
  let cnt := priorVisitCount s1 L groupOf τ k t s a
  (groupOf k, t, s, a, ⟨cnt, priorVisitCount_lt_K s1 L groupOf τ k t s a⟩)

-- KEY INJECTIVITY: Distinct (k, t) steps ALWAYS read distinct tape indices!
lemma tapeIdxOfStep_injective {G K H S A : ℕ} (s1 : Fin S) (L : CausalLearner K H S A)
    (groupOf : Fin K → Fin G) (τ : TrajSpace K H S) :
    Function.Injective (fun p : Fin K × Fin (H - 1) => tapeIdxOfStep s1 L groupOf τ p.1 p.2) := by
  rintro ⟨k1, t1⟩ ⟨k2, t2⟩ heq
  unfold tapeIdxOfStep at heq
  dsimp only at heq
  injection heq with hg hrest1
  injection hrest1 with ht hrest2
  subst ht
  injection hrest2 with hs hrest3
  injection hrest3 with ha hcnt
  have hcnt_val : priorVisitCount s1 L groupOf τ k1 t1 (epState s1 (τ k1) ⟨t1.val, by omega⟩)
      (L.policyAt τ k1 ⟨t1.val, by omega⟩ (epState s1 (τ k1) ⟨t1.val, by omega⟩)) =
      priorVisitCount s1 L groupOf τ k2 t1 (epState s1 (τ k2) ⟨t1.val, by omega⟩)
      (L.policyAt τ k2 ⟨t1.val, by omega⟩ (epState s1 (τ k2) ⟨t1.val, by omega⟩)) :=
    congrArg Fin.val hcnt
  -- Show k1 = k2: if k1 < k2, then priorVisitCount at k1 is strictly smaller than at k2!
  suffices hk : k1 = k2 by subst hk; rfl
  rcases lt_trichotomy k1.val k2.val with hlt | heqk | hgt
  · exfalso
    set s := epState s1 (τ k1) ⟨t1.val, by omega⟩
    set a := L.policyAt τ k1 ⟨t1.val, by omega⟩ s
    have hstrict : Finset.univ.filter (fun j : Fin K =>
        j.val < k1.val ∧ groupOf j = groupOf k1 ∧
        epState s1 (τ j) ⟨t1.val, by omega⟩ = s ∧
        L.policyAt τ j ⟨t1.val, by omega⟩ s = a) ⊂
      Finset.univ.filter (fun j : Fin K =>
        j.val < k2.val ∧ groupOf j = groupOf k2 ∧
        epState s1 (τ j) ⟨t1.val, by omega⟩ = epState s1 (τ k2) ⟨t1.val, by omega⟩ ∧
        L.policyAt τ j ⟨t1.val, by omega⟩ (epState s1 (τ k2) ⟨t1.val, by omega⟩) =
          L.policyAt τ k2 ⟨t1.val, by omega⟩ (epState s1 (τ k2) ⟨t1.val, by omega⟩)) := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, by omega, ?_, ?_, ?_⟩
        · rw [← hg]; exact hj.2.2.1
        · exact hj.2.2.2.1.trans hs
        · have := hj.2.2.2.2.trans ha
          simpa [hs] using this
      · intro hset_eq
        have hk1_mem : k1 ∈ Finset.univ.filter (fun j : Fin K =>
            j.val < k2.val ∧ groupOf j = groupOf k2 ∧
            epState s1 (τ j) ⟨t1.val, by omega⟩ = epState s1 (τ k2) ⟨t1.val, by omega⟩ ∧
            L.policyAt τ j ⟨t1.val, by omega⟩ (epState s1 (τ k2) ⟨t1.val, by omega⟩) =
              L.policyAt τ k2 ⟨t1.val, by omega⟩ (epState s1 (τ k2) ⟨t1.val, by omega⟩)) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ k1, hlt, hg, hs, ?_⟩
          calc L.policyAt τ k1 ⟨t1.val, by omega⟩ (epState s1 (τ k2) ⟨t1.val, by omega⟩)
              = L.policyAt τ k1 ⟨t1.val, by omega⟩ (epState s1 (τ k1) ⟨t1.val, by omega⟩) :=
                congrArg (L.policyAt τ k1 ⟨t1.val, by omega⟩) hs.symm
            _ = L.policyAt τ k2 ⟨t1.val, by omega⟩ (epState s1 (τ k2) ⟨t1.val, by omega⟩) := ha
        rw [← hset_eq, Finset.mem_filter] at hk1_mem
        omega
    have hlt_card := Finset.card_lt_card hstrict
    unfold priorVisitCount at hcnt_val
    omega
  · exact Fin.ext heqk
  · exfalso
    set s := epState s1 (τ k2) ⟨t1.val, by omega⟩
    set a := L.policyAt τ k2 ⟨t1.val, by omega⟩ s
    have hstrict : Finset.univ.filter (fun j : Fin K =>
        j.val < k2.val ∧ groupOf j = groupOf k2 ∧
        epState s1 (τ j) ⟨t1.val, by omega⟩ = s ∧
        L.policyAt τ j ⟨t1.val, by omega⟩ s = a) ⊂
      Finset.univ.filter (fun j : Fin K =>
        j.val < k1.val ∧ groupOf j = groupOf k1 ∧
        epState s1 (τ j) ⟨t1.val, by omega⟩ = epState s1 (τ k1) ⟨t1.val, by omega⟩ ∧
        L.policyAt τ j ⟨t1.val, by omega⟩ (epState s1 (τ k1) ⟨t1.val, by omega⟩) =
          L.policyAt τ k1 ⟨t1.val, by omega⟩ (epState s1 (τ k1) ⟨t1.val, by omega⟩)) := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, by omega, ?_, ?_, ?_⟩
        · rw [hg]; exact hj.2.2.1
        · exact hj.2.2.2.1.trans hs.symm
        · have := hj.2.2.2.2.trans ha.symm
          simpa [hs] using this
      · intro hset_eq
        have hk2_mem : k2 ∈ Finset.univ.filter (fun j : Fin K =>
            j.val < k1.val ∧ groupOf j = groupOf k1 ∧
            epState s1 (τ j) ⟨t1.val, by omega⟩ = epState s1 (τ k1) ⟨t1.val, by omega⟩ ∧
            L.policyAt τ j ⟨t1.val, by omega⟩ (epState s1 (τ k1) ⟨t1.val, by omega⟩) =
              L.policyAt τ k1 ⟨t1.val, by omega⟩ (epState s1 (τ k1) ⟨t1.val, by omega⟩)) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ k2, hgt, hg.symm, hs.symm, ?_⟩
          simpa [hs] using ha.symm
        rw [← hset_eq, Finset.mem_filter] at hk2_mem
        omega
    have hlt_card := Finset.card_lt_card hstrict
    unfold priorVisitCount at hcnt_val
    omega

-- Sequential rollout of learner L on an independent tape ω (exact causal recursion).
def rolloutEpOnTape {G K H S A : ℕ} (s1 : Fin S) (g : Fin G) (π : Policy H S A)
    (priorCnt : Fin (H - 1) → Fin S → Fin A → ℕ)
    (hprior : ∀ t s a, priorCnt t s a < K)
    (ω : TapeSpace G H S A K) :
    (t : ℕ) → (ht : t < H - 1) → Fin S
  | 0, ht =>
    let a := π ⟨0, by omega⟩ s1
    ω (g, ⟨0, ht⟩, s1, a, ⟨priorCnt ⟨0, ht⟩ s1 a, hprior _ _ _⟩)
  | t' + 1, ht =>
    let s := rolloutEpOnTape s1 g π priorCnt hprior ω t' (by omega)
    let a := π ⟨t' + 1, by omega⟩ s
    ω (g, ⟨t' + 1, ht⟩, s, a, ⟨priorCnt ⟨t' + 1, ht⟩ s a, hprior _ _ _⟩)

def rolloutPrefixOnTape {G K H S A : ℕ} (s1 : Fin S) (L : CausalLearner K H S A)
    (groupOf : Fin K → Fin G) (ω : TapeSpace G H S A K) :
    (m : ℕ) → (hm : m ≤ K) → (Fin m → EpTraj H S)
  | 0, _ => fun i => Fin.elim0 i
  | m' + 1, hm =>
    let pre := rolloutPrefixOnTape s1 L groupOf ω m' (by omega)
    let kFin : Fin K := ⟨m', by omega⟩
    let π := L.choosePolicy kFin (fun j hj => pre ⟨j.val, hj⟩)
    let priorCnt : Fin (H - 1) → Fin S → Fin A → ℕ := fun t s a =>
      (Finset.univ.filter (fun j : Fin m' =>
        groupOf ⟨j.val, by omega⟩ = groupOf kFin ∧
        epState s1 (pre j) ⟨t.val, by omega⟩ = s ∧
        L.choosePolicy ⟨j.val, by omega⟩ (fun i hi => pre ⟨i.val, lt_trans hi j.isLt⟩)
          ⟨t.val, by omega⟩ s = a)).card
    have hprior : ∀ t s a, priorCnt t s a < K := fun t s a => by
      have hle : priorCnt t s a ≤ m' := by
        calc priorCnt t s a ≤ (Finset.univ : Finset (Fin m')).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = m' := by simp
      omega
    let ep : EpTraj H S := fun t => rolloutEpOnTape s1 (groupOf kFin) π priorCnt hprior ω t.val t.isLt
    fun idx => if hlt : idx.val < m' then pre ⟨idx.val, hlt⟩ else ep

def rolloutTape {G K H S A : ℕ} (s1 : Fin S) (L : CausalLearner K H S A)
    (groupOf : Fin K → Fin G) (ω : TapeSpace G H S A K) : TrajSpace K H S :=
  rolloutPrefixOnTape s1 L groupOf ω K (le_refl K)

-- Prefix consistency: rolloutPrefixOnTape at m' equals restriction of rolloutTape!
lemma rolloutPrefixOnTape_eq_restrict {G K H S A : ℕ} (s1 : Fin S) (L : CausalLearner K H S A)
    (groupOf : Fin K → Fin G) (ω : TapeSpace G H S A K) :
    ∀ (m1 m2 : ℕ) (hm1 : m1 ≤ m2) (hm2 : m2 ≤ K) (i : Fin m1),
      rolloutPrefixOnTape s1 L groupOf ω m2 hm2 ⟨i.val, by omega⟩ =
      rolloutPrefixOnTape s1 L groupOf ω m1 (by omega) i := by
  intro m1 m2 hm1 hm2 i
  induction hd : m2 - m1 generalizing m2 with
  | zero =>
    have heq : m2 = m1 := by omega
    subst heq; rfl
  | succ d ih =>
    obtain ⟨m2', rfl⟩ : ∃ m2', m2 = m2' + 1 := ⟨m2 - 1, by omega⟩
    simp only [rolloutPrefixOnTape, dif_pos (by omega : i.val < m2')]
    exact ih m2' (by omega) (by omega) (by omega)

-- Characterization: rolloutTape ω = τ iff ω agrees with τ at every tapeIdxOfStep(τ, k, t)!
lemma rolloutTape_eq_iff {G K H S A : ℕ} (s1 : Fin S) (L : CausalLearner K H S A)
    (groupOf : Fin K → Fin G) (ω : TapeSpace G H S A K) (τ : TrajSpace K H S) :
    rolloutTape s1 L groupOf ω = τ ↔
    ∀ (k : Fin K) (t : Fin (H - 1)), ω (tapeIdxOfStep s1 L groupOf τ k t) = τ k t := by
  -- Helper showing priorCnt in rolloutPrefixOnTape at m' agrees with priorVisitCount for τ
  -- whenever rolloutPrefix agrees with τ on < m'.
  have hprior_eq : ∀ (m' : ℕ) (hm' : m' < K),
      (∀ j : Fin m', rolloutPrefixOnTape s1 L groupOf ω m' (by omega) j = τ ⟨j.val, by omega⟩) →
      ∀ (t : Fin (H - 1)) (s : Fin S) (a : Fin A),
        (Finset.univ.filter (fun j : Fin m' =>
          groupOf ⟨j.val, by omega⟩ = groupOf ⟨m', hm'⟩ ∧
          epState s1 (rolloutPrefixOnTape s1 L groupOf ω m' (by omega) j) ⟨t.val, by omega⟩ = s ∧
          L.choosePolicy ⟨j.val, by omega⟩
            (fun i hi => rolloutPrefixOnTape s1 L groupOf ω m' (by omega) ⟨i.val, lt_trans hi j.isLt⟩)
            ⟨t.val, by omega⟩ s = a)).card =
        priorVisitCount s1 L groupOf τ ⟨m', hm'⟩ t s a := by
    intro m' hm' hagree t s a
    unfold priorVisitCount
    apply Finset.card_bij (fun (j : Fin m') _ => (⟨j.val, by omega⟩ : Fin K))
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, j.isLt, hj.2.1, ?_, ?_⟩
      · rw [← hagree j]; exact hj.2.2.1
      · have hpol : L.policyAt τ ⟨j.val, by omega⟩ =
            L.choosePolicy ⟨j.val, by omega⟩
              (fun i hi => rolloutPrefixOnTape s1 L groupOf ω m' (by omega) ⟨i.val, lt_trans hi j.isLt⟩) := by
          unfold CausalLearner.policyAt
          congr 1; funext i hi; exact (hagree ⟨i.val, lt_trans hi j.isLt⟩).symm
        rw [hpol]; exact hj.2.2.2
    · intro j1 _ j2 _ heq; exact Fin.ext (congrArg (fun x : Fin K => x.val) heq)
    · intro j hj
      rw [Finset.mem_filter] at hj
      have hj_lt : j.val < m' := by simpa using hj.2.1
      refine ⟨⟨j.val, hj_lt⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hj.2.2.1, ?_, ?_⟩
      · rw [hagree ⟨j.val, hj_lt⟩]; exact hj.2.2.2.1
      · have hpol : L.choosePolicy ⟨j.val, by omega⟩
            (fun i hi => rolloutPrefixOnTape s1 L groupOf ω m' (by omega) ⟨i.val, by dsimp only at hi; omega⟩) =
            L.policyAt τ j := by
          unfold CausalLearner.policyAt
          congr 1; funext i hi; exact hagree ⟨i.val, by dsimp only at hi; omega⟩
        rw [hpol]; exact hj.2.2.2.2
  -- Prove prefix equivalence by induction on m <= K!
  suffices hgen : ∀ (m : ℕ) (hm : m ≤ K),
      (∀ k : Fin m, rolloutPrefixOnTape s1 L groupOf ω m hm k = τ ⟨k.val, by omega⟩) ↔
      (∀ (k : Fin m) (t : Fin (H - 1)),
        ω (tapeIdxOfStep s1 L groupOf τ ⟨k.val, by omega⟩ t) = τ ⟨k.val, by omega⟩ t) by
    have hK := hgen K (le_refl K)
    constructor
    · intro heq k t; exact hK.mp (fun j => congrFun heq j) k t
    · intro hall; funext k; exact hK.mpr hall k
  intro m
  induction m with
  | zero =>
    intro _; constructor <;> (intro _ k; exact Fin.elim0 k)
  | succ m' ih =>
    intro hm
    have hm' : m' < K := by omega
    have hpre_step : ∀ (k : Fin m'),
        rolloutPrefixOnTape s1 L groupOf ω (m' + 1) hm ⟨k.val, by omega⟩ =
        rolloutPrefixOnTape s1 L groupOf ω m' (by omega) k := fun k => by
      simp [rolloutPrefixOnTape, k.isLt]
    -- Helper: once prefix < m' agrees with τ, episode m' matches iff ω matches on episode m'!
    have hep_iff :
        (∀ j : Fin m', rolloutPrefixOnTape s1 L groupOf ω m' (by omega) j = τ ⟨j.val, by omega⟩) →
        (rolloutPrefixOnTape s1 L groupOf ω (m' + 1) hm ⟨m', Nat.lt_succ_self m'⟩ = τ ⟨m', hm'⟩ ↔
         ∀ t : Fin (H - 1), ω (tapeIdxOfStep s1 L groupOf τ ⟨m', hm'⟩ t) = τ ⟨m', hm'⟩ t) := by
      intro hagree
      set pre := rolloutPrefixOnTape s1 L groupOf ω m' (by omega)
      set kFin : Fin K := ⟨m', hm'⟩
      set π := L.choosePolicy kFin (fun j hj => pre ⟨j.val, hj⟩)
      have hπ_eq : π = L.policyAt τ kFin := by
        unfold CausalLearner.policyAt
        dsimp only [π]
        congr 1; funext j hj; exact hagree ⟨j.val, hj⟩
      set priorCnt : Fin (H - 1) → Fin S → Fin A → ℕ := fun t s a =>
        (Finset.univ.filter (fun j : Fin m' =>
          groupOf ⟨j.val, by omega⟩ = groupOf kFin ∧
          epState s1 (pre j) ⟨t.val, by omega⟩ = s ∧
          L.choosePolicy ⟨j.val, by omega⟩ (fun i hi => pre ⟨i.val, lt_trans hi j.isLt⟩)
            ⟨t.val, by omega⟩ s = a)).card
      have hcnt_eq : ∀ t s a, priorCnt t s a = priorVisitCount s1 L groupOf τ kFin t s a :=
        hprior_eq m' hm' hagree
      -- Induction on stage t < H - 1 (for any proof hpr : ∀ t s a, priorCnt t s a < K)!
      have hstage : ∀ (hpr : ∀ t s a, priorCnt t s a < K) (t : ℕ) (ht : t < H - 1),
          (∀ u : ℕ, (hu : u ≤ t) →
            rolloutEpOnTape s1 (groupOf kFin) π priorCnt hpr ω u (by omega) =
              τ kFin ⟨u, by omega⟩) ↔
          (∀ u : ℕ, (hu : u ≤ t) →
            ω (tapeIdxOfStep s1 L groupOf τ kFin ⟨u, by omega⟩) = τ kFin ⟨u, by omega⟩) := by
        intro hpr t
        induction t with
        | zero =>
          intro ht
          constructor
          · intro h u hu
            have hu0 : u = 0 := by omega
            subst hu0
            have h0 := h 0 (le_refl 0)
            simp only [rolloutEpOnTape] at h0
            rw [← h0]
            congr 1
            unfold tapeIdxOfStep
            simp [epState, hπ_eq, hcnt_eq]
          · intro h u hu
            have hu0 : u = 0 := by omega
            subst hu0
            have h0 := h 0 (le_refl 0)
            simp only [rolloutEpOnTape]
            rw [← h0]
            congr 1
            unfold tapeIdxOfStep
            simp [epState, hπ_eq, hcnt_eq]
        | succ t' iht =>
          intro ht
          have hprev := iht (by omega)
          constructor
          · intro h u hu
            by_cases hle : u ≤ t'
            · exact hprev.mp (fun v hv => h v (by omega)) u hle
            · have heq : u = t' + 1 := by omega
              subst heq
              have hcur := h (t' + 1) (le_refl _)
              have hprev_s := h t' (by omega)
              have hep_s : epState s1 (τ kFin) ⟨t' + 1, by omega⟩ = τ kFin ⟨t', by omega⟩ := by
                simp [epState]
              have hstep_idx :
                  (groupOf kFin, (⟨t' + 1, ht⟩ : Fin (H - 1)),
                    rolloutEpOnTape s1 (groupOf kFin) π priorCnt hpr ω t' (by omega),
                    π ⟨t' + 1, by omega⟩ (rolloutEpOnTape s1 (groupOf kFin) π priorCnt hpr ω t' (by omega)),
                    (⟨priorCnt ⟨t' + 1, ht⟩
                      (rolloutEpOnTape s1 (groupOf kFin) π priorCnt hpr ω t' (by omega))
                      (π ⟨t' + 1, by omega⟩ (rolloutEpOnTape s1 (groupOf kFin) π priorCnt hpr ω t' (by omega))),
                      hpr _ _ _⟩ : Fin K)) =
                  tapeIdxOfStep s1 L groupOf τ kFin ⟨t' + 1, ht⟩ := by
                unfold tapeIdxOfStep
                dsimp only
                refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))
                · rw [hprev_s, hep_s]
                · rw [hprev_s, hep_s, hπ_eq]
                · apply Fin.ext; dsimp only; rw [hprev_s, hep_s, hπ_eq, hcnt_eq]
              simp only [rolloutEpOnTape] at hcur
              rw [← hstep_idx]
              exact hcur
          · intro h u hu
            by_cases hle : u ≤ t'
            · exact hprev.mpr (fun v hv => h v (by omega)) u hle
            · have heq : u = t' + 1 := by omega
              subst heq
              have hprev_s : rolloutEpOnTape s1 (groupOf kFin) π priorCnt hpr ω t' (by omega) =
                  τ kFin ⟨t', by omega⟩ := hprev.mpr (fun v hv => h v (by omega)) t' (le_refl _)
              have hcur := h (t' + 1) (le_refl _)
              have hep_s : epState s1 (τ kFin) ⟨t' + 1, by omega⟩ = τ kFin ⟨t', by omega⟩ := by
                simp [epState]
              have hstep_idx :
                  (groupOf kFin, (⟨t' + 1, ht⟩ : Fin (H - 1)),
                    rolloutEpOnTape s1 (groupOf kFin) π priorCnt hpr ω t' (by omega),
                    π ⟨t' + 1, by omega⟩ (rolloutEpOnTape s1 (groupOf kFin) π priorCnt hpr ω t' (by omega)),
                    (⟨priorCnt ⟨t' + 1, ht⟩
                      (rolloutEpOnTape s1 (groupOf kFin) π priorCnt hpr ω t' (by omega))
                      (π ⟨t' + 1, by omega⟩ (rolloutEpOnTape s1 (groupOf kFin) π priorCnt hpr ω t' (by omega))),
                      hpr _ _ _⟩ : Fin K)) =
                  tapeIdxOfStep s1 L groupOf τ kFin ⟨t' + 1, ht⟩ := by
                unfold tapeIdxOfStep
                dsimp only
                refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))
                · rw [hprev_s, hep_s]
                · rw [hprev_s, hep_s, hπ_eq]
                · apply Fin.ext; dsimp only; rw [hprev_s, hep_s, hπ_eq, hcnt_eq]
              simp only [rolloutEpOnTape]
              rw [hstep_idx]
              exact hcur
      have hpr0 : ∀ t s a, priorCnt t s a < K := fun t s a => by
        rw [hcnt_eq]; exact priorVisitCount_lt_K _ _ _ _ _ _ _ _
      have hroll_m : rolloutPrefixOnTape s1 L groupOf ω (m' + 1) hm ⟨m', Nat.lt_succ_self m'⟩ =
          fun t : Fin (H - 1) =>
            rolloutEpOnTape s1 (groupOf kFin) π priorCnt hpr0 ω t.val t.isLt := by
        simp only [rolloutPrefixOnTape, lt_self_iff_false, ↓reduceDIte]
        rfl
      rw [hroll_m]
      by_cases hH1 : H - 1 = 0
      · constructor
        · intro _ t; exact absurd t.isLt (by omega)
        · intro _; funext t; exact absurd t.isLt (by omega)
      · have htop := hstage hpr0 (H - 2) (by omega)
        constructor
        · intro heq t
          exact htop.mp (fun u hu => congrFun heq ⟨u, by omega⟩) t.val (by omega)
        · intro hall
          funext t
          exact htop.mpr (fun u hu => hall ⟨u, by omega⟩) t.val (by omega)
    constructor
    · intro hall k t
      by_cases hk : k.val < m'
      · have h1 := (ih (by omega)).mp (fun j => by rw [← hpre_step j]; exact hall ⟨j.val, by omega⟩)
        exact h1 ⟨k.val, hk⟩ t
      · have hkeq : k.val = m' := by omega
        have hagree : ∀ j : Fin m',
            rolloutPrefixOnTape s1 L groupOf ω m' (by omega) j = τ ⟨j.val, by omega⟩ :=
          fun j => by rw [← hpre_step j]; exact hall ⟨j.val, by omega⟩
        have hlast := (hep_iff hagree).mp (hall ⟨m', Nat.lt_succ_self m'⟩) t
        have hk_fin : (⟨k.val, by omega⟩ : Fin K) = ⟨m', hm'⟩ := Fin.ext hkeq
        rw [hk_fin]
        exact hlast
    · intro hall k
      have hpre_ok : ∀ j : Fin m',
          rolloutPrefixOnTape s1 L groupOf ω m' (by omega) j = τ ⟨j.val, by omega⟩ :=
        (ih (by omega)).mpr (fun j t => hall ⟨j.val, by omega⟩ t)
      by_cases hk : k.val < m'
      · have h1 := hpre_step ⟨k.val, hk⟩
        have h2 := hpre_ok ⟨k.val, hk⟩
        exact h1.trans h2
      · have hkeq : k = ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext (by dsimp only; omega)
        rw [hkeq]
        exact (hep_iff hpre_ok).mpr (fun t => hall ⟨m', Nat.lt_succ_self m'⟩ t)

-- MASTER PUSHFORWARD THEOREM: Exact equality of trajectory distributions on TapeSpace and TrajSpace!
theorem tapeProb_rollout_eq_trajProb {G K H S A : ℕ} (M : MDP H S A)
    (L : CausalLearner K H S A) (groupOf : Fin K → Fin G) (τ : TrajSpace K H S) :
    ∑ ω ∈ Finset.univ.filter (fun ω : TapeSpace G H S A K => rolloutTape M.s1 L groupOf ω = τ),
      tapeProb M ω = trajProb M L τ := by
  let Sset : Finset (TapeIdx G H S A K) :=
    Finset.univ.image (fun p : Fin K × Fin (H - 1) => tapeIdxOfStep M.s1 L groupOf τ p.1 p.2)
  -- Define target vector v on TapeIdx: for idx = tapeIdxOfStep(k, t), v idx = τ k t.
  let v : TapeIdx G H S A K → Fin S := fun idx =>
    if h : ∃ p : Fin K × Fin (H - 1), tapeIdxOfStep M.s1 L groupOf τ p.1 p.2 = idx then
      τ h.choose.1 h.choose.2
    else M.s1
  have hv_step : ∀ (k : Fin K) (t : Fin (H - 1)),
      v (tapeIdxOfStep M.s1 L groupOf τ k t) = τ k t := by
    intro k t
    have hex : ∃ p : Fin K × Fin (H - 1),
        tapeIdxOfStep M.s1 L groupOf τ p.1 p.2 = tapeIdxOfStep M.s1 L groupOf τ k t :=
      ⟨(k, t), rfl⟩
    simp only [v, dif_pos hex]
    have hpeq : hex.choose = (k, t) := tapeIdxOfStep_injective M.s1 L groupOf τ hex.choose_spec
    rw [hpeq]
  have hfilter_eq : Finset.univ.filter (fun ω : TapeSpace G H S A K => rolloutTape M.s1 L groupOf ω = τ) =
      Finset.univ.filter (fun ω : TapeSpace G H S A K => ∀ idx ∈ Sset, ω idx = v idx) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rolloutTape_eq_iff]
    constructor
    · intro h idx hidx
      obtain ⟨⟨k, t⟩, _, rfl⟩ := Finset.mem_image.mp hidx
      rw [hv_step k t]
      exact h k t
    · intro h k t
      have hmem : tapeIdxOfStep M.s1 L groupOf τ k t ∈ Sset :=
        Finset.mem_image.mpr ⟨(k, t), Finset.mem_univ _, rfl⟩
      rw [← hv_step k t]
      exact h _ hmem
  rw [hfilter_eq]
  unfold tapeProb
  have hcyl := prodProb_cylinder (κ := fun _ : TapeIdx G H S A K => Fin S)
    (p := tapeMarginal M) (fun _ => M.P_sum_one _ _ _) Sset v
  have hcyl' : ∑ ω ∈ Finset.univ.filter (fun ω : TapeSpace G H S A K => ∀ idx ∈ Sset, ω idx = v idx),
      prodProb (tapeMarginal M) ω = ∏ i ∈ Sset, tapeMarginal M i (v i) := by
    convert hcyl
  rw [hcyl']
  dsimp only [Sset]
  rw [Finset.prod_image (fun p1 _ p2 _ heq => tapeIdxOfStep_injective M.s1 L groupOf τ heq)]
  rw [Fintype.prod_prod_type]
  unfold trajProb epProb
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun t _ => ?_
  rw [hv_step k t]
  rfl

theorem tapeProb_event_eq_trajProb {G K H S A : ℕ} (M : MDP H S A)
    (L : CausalLearner K H S A) (groupOf : Fin K → Fin G)
    (E : TrajSpace K H S → Prop) [DecidablePred E] :
    ∑ ω ∈ Finset.univ.filter (fun ω : TapeSpace G H S A K => E (rolloutTape M.s1 L groupOf ω)),
      tapeProb M ω =
    ∑ τ ∈ Finset.univ.filter E, trajProb M L τ := by
  have h1 : (∑ ω ∈ Finset.univ.filter (fun ω => E (rolloutTape M.s1 L groupOf ω)), tapeProb M ω) =
      ∑ τ ∈ Finset.univ.filter E,
        ∑ ω ∈ Finset.univ.filter (fun ω => rolloutTape M.s1 L groupOf ω = τ), tapeProb M ω := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := rolloutTape M.s1 L groupOf)
          (s := Finset.univ.filter (fun ω => E (rolloutTape M.s1 L groupOf ω)))
          (t := Finset.univ.filter E)
          (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩)]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hEτ : E τ := (Finset.mem_filter.mp hτ).2
    constructor
    · intro h; exact h.2
    · intro heq; exact ⟨by rw [heq]; exact hEτ, heq⟩
  rw [h1]
  refine Finset.sum_congr rfl fun τ _ => tapeProb_rollout_eq_trajProb M L groupOf τ

-- Empirical transition counts observed in rolloutTape ω for group g equal prefix of tape ω!
lemma rolloutTape_visit_transition_eq {G K H S A : ℕ} (s1 : Fin S) (L : CausalLearner K H S A)
    (groupOf : Fin K → Fin G) (ω : TapeSpace G H S A K)
    (g : Fin G) (t : Fin (H - 1)) (s : Fin S) (a : Fin A) (s' : Fin S) :
    let τ := rolloutTape s1 L groupOf ω
    let visits := Finset.univ.filter (fun k : Fin K =>
      groupOf k = g ∧ epState s1 (τ k) ⟨t.val, by omega⟩ = s ∧
      L.policyAt τ k ⟨t.val, by omega⟩ s = a)
    let transVisits := visits.filter (fun k => τ k t = s')
    transVisits.card =
    (Finset.univ.filter (fun i : Fin K =>
      i.val < visits.card ∧ ω (g, t, s, a, i) = s')).card := by
  intro τ visits transVisits
  -- Bijection k |-> priorVisitCount(k) maps visits onto {0, ..., visits.card - 1}!
  have hbij_all : ∀ k ∈ visits, priorVisitCount s1 L groupOf τ k t s a < visits.card := by
    intro k hk
    unfold priorVisitCount
    have hss : Finset.univ.filter (fun j : Fin K =>
        j.val < k.val ∧ groupOf j = groupOf k ∧
        epState s1 (τ j) ⟨t.val, by omega⟩ = s ∧
        L.policyAt τ j ⟨t.val, by omega⟩ s = a) ⊂ visits := by
      rw [Finset.ssubset_iff_subset_ne]
      have hgk : groupOf k = g := (Finset.mem_filter.mp hk).2.1
      constructor
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ j, by rw [← hgk]; exact hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2⟩
      · intro heq
        have hk_mem := hk
        rw [← heq, Finset.mem_filter] at hk_mem
        omega
    exact Finset.card_lt_card hss
  have hcard_range : (Finset.univ.filter (fun i : Fin K => i.val < visits.card)).card = visits.card := by
    have hle : visits.card ≤ K := by
      calc visits.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = K := by simp
    conv_rhs => rw [← Finset.card_range visits.card]
    apply Finset.card_bij (fun (i : Fin K) _ => i.val)
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i1 _ i2 _ heq; exact Fin.ext heq
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  have hinj_v : Set.InjOn
      (fun k : Fin K => (⟨priorVisitCount s1 L groupOf τ k t s a,
        priorVisitCount_lt_K s1 L groupOf τ k t s a⟩ : Fin K))
      (visits : Set (Fin K)) := by
    intro k1 hk1 k2 hk2 heq
    have h1 := Finset.mem_filter.mp hk1
    have h2 := Finset.mem_filter.mp hk2
    have hidx_eq : tapeIdxOfStep s1 L groupOf τ k1 t = tapeIdxOfStep s1 L groupOf τ k2 t := by
      unfold tapeIdxOfStep
      dsimp only
      have hval := congrArg Fin.val heq
      simp only [h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2]
      exact congrArg (fun c => (g, t, s, a, c)) (Fin.ext hval)
    have hpeq : (k1, t) = (k2, t) := tapeIdxOfStep_injective s1 L groupOf τ hidx_eq
    exact congrArg Prod.fst hpeq
  have hsurj_v : Set.SurjOn
      (fun k : Fin K => (⟨priorVisitCount s1 L groupOf τ k t s a,
        priorVisitCount_lt_K s1 L groupOf τ k t s a⟩ : Fin K))
      (visits : Set (Fin K))
      ((Finset.univ.filter (fun i : Fin K => i.val < visits.card)) : Set (Fin K)) := by
    have hmaps : Set.MapsTo
        (fun k : Fin K => (⟨priorVisitCount s1 L groupOf τ k t s a,
          priorVisitCount_lt_K s1 L groupOf τ k t s a⟩ : Fin K))
        (visits : Set (Fin K))
        ((Finset.univ.filter (fun i : Fin K => i.val < visits.card)) : Set (Fin K)) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbij_all k hk⟩
    have himg_sub : visits.image (fun k : Fin K => (⟨priorVisitCount s1 L groupOf τ k t s a,
        priorVisitCount_lt_K s1 L groupOf τ k t s a⟩ : Fin K)) ⊆
        Finset.univ.filter (fun i : Fin K => i.val < visits.card) := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact hmaps hk
    have himg_eq : visits.image (fun k : Fin K => (⟨priorVisitCount s1 L groupOf τ k t s a,
        priorVisitCount_lt_K s1 L groupOf τ k t s a⟩ : Fin K)) =
        Finset.univ.filter (fun i : Fin K => i.val < visits.card) := by
      apply Finset.eq_of_subset_of_card_le himg_sub
      rw [Finset.card_image_of_injOn hinj_v, hcard_range]
    intro i hi
    have hi' : i ∈ visits.image (fun k : Fin K => (⟨priorVisitCount s1 L groupOf τ k t s a,
        priorVisitCount_lt_K s1 L groupOf τ k t s a⟩ : Fin K)) := by
      rw [himg_eq]; exact hi
    obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hi'
    exact ⟨k, hk, hkeq⟩
  have hval_eq : ∀ k ∈ visits,
      ω (g, t, s, a, ⟨priorVisitCount s1 L groupOf τ k t s a,
        priorVisitCount_lt_K s1 L groupOf τ k t s a⟩) = τ k t := by
    intro k hk
    have hroll := (rolloutTape_eq_iff s1 L groupOf ω τ).mp rfl k t
    have hk' := Finset.mem_filter.mp hk
    have hidx : tapeIdxOfStep s1 L groupOf τ k t =
        (g, t, s, a, ⟨priorVisitCount s1 L groupOf τ k t s a,
          priorVisitCount_lt_K s1 L groupOf τ k t s a⟩) := by
      unfold tapeIdxOfStep
      simp [hk'.2.1, hk'.2.2.1, hk'.2.2.2]
    rw [← hidx]
    exact hroll
  apply Finset.card_bij (fun (k : Fin K) _ => (⟨priorVisitCount s1 L groupOf τ k t s a,
    priorVisitCount_lt_K s1 L groupOf τ k t s a⟩ : Fin K))
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hbij_all k hk.1, by rw [hval_eq k hk.1]; exact hk.2⟩
  · intro k1 hk1 k2 hk2 heq
    exact hinj_v (Finset.mem_filter.mp hk1).1 (Finset.mem_filter.mp hk2).1 heq
  · intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨k, hk, hkeq⟩ := hsurj_v (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2.1⟩)
    refine ⟨k, ?_, hkeq⟩
    rw [Finset.mem_filter]
    refine ⟨hk, ?_⟩
    have hv := hval_eq k hk
    have hv' : ω (g, t, s, a, i) = τ k t := by
      calc ω (g, t, s, a, i)
          = ω (g, t, s, a, ⟨priorVisitCount s1 L groupOf τ k t s a,
              priorVisitCount_lt_K s1 L groupOf τ k t s a⟩) := by rw [← hkeq]
        _ = τ k t := hv
    exact hv'.symm.trans hi.2.2

-- ============================================================================
-- Section 5: Lemma 6 (Elementary Consequences of the Good Event)
-- ============================================================================

-- Lemma 6.1: Two-sided count bounds from (mu >= 8 * iota -> N >= mu / 2).
lemma lemma6_1_count_bounds {N mu iota : ℝ} (hN : 0 ≤ N) (hiota : 0 ≤ iota)
    (hgood : 8 * iota ≤ mu → mu / 2 ≤ N) :
    mu / 2 - 4 * iota ≤ N ∧ mu ≤ 2 * N + 8 * iota := by
  by_cases h : 8 * iota ≤ mu
  · have h1 := hgood h
    constructor <;> linarith
  · push_neg at h
    constructor <;> linarith

-- Lemma 6.2: All four transition inequalities from Bernstein good event.
lemma lemma6_2_transitions {p phat iota n : ℝ} {H : ℕ}
    (hH : 2 ≤ H) (hp0 : 0 ≤ p) (hph0 : 0 ≤ phat) (hiota : 0 ≤ iota) (hn : 0 < n)
    (hbern : |phat - p| ≤ Real.sqrt (2 * p * iota / n) + iota / n) :
    (|phat - p| ≤ Real.sqrt (4 * phat * iota / n) + 4 * iota / n) ∧
    (phat ≤ 2 * p + 2 * iota / n) ∧
    (phat ≤ (1 + 1 / (4 * (H : ℝ))) * p + 3 * (H : ℝ) * iota / n) ∧
    (phat ≤ (1 + 1 / (H : ℝ)) * p + 3 * (H : ℝ) * iota / n) ∧
    (p ≤ (1 + 1 / (H : ℝ)) * phat + 3 * (H : ℝ) * iota / n) := by
  have hH_ge2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have habs : phat - p ≤ Real.sqrt (2 * p * iota / n) + iota / n ∧
      p - phat ≤ Real.sqrt (2 * p * iota / n) + iota / n := by
    have := abs_le.mp hbern
    exact ⟨this.2, by linarith⟩
  -- AM-GM helper: sqrt(a * b) <= a / 2 + b / 2.
  have hamgm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a * b) ≤ a / 2 + b / 2 := by
    intro a b ha hb
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_nonneg (a - b)]⟩
  -- (2a): p <= 2*phat + 4*iota/n, then substitute back.
  have hp_le : p ≤ 2 * phat + 4 * iota / n := by
    have h1 : Real.sqrt (2 * p * iota / n) ≤ p / 2 + iota / n := by
      have heq : 2 * p * iota / n = p * (2 * iota / n) := by ring
      rw [heq]
      have h2 := hamgm p (2 * iota / n) hp0 (by positivity)
      have hr : p / 2 + (2 * iota / n) / 2 = p / 2 + iota / n := by ring
      linarith
    have hr2 : 2 * (iota / n + iota / n) = 4 * iota / n := by ring
    linarith
  have h2a : |phat - p| ≤ Real.sqrt (4 * phat * iota / n) + 4 * iota / n := by
    have hsub : 2 * p * iota / n ≤ 4 * phat * iota / n + 8 * (iota / n) ^ 2 := by
      have h1 : 2 * p * iota / n ≤ 2 * (2 * phat + 4 * iota / n) * iota / n := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hn)
        have h2i : 0 ≤ 2 * iota := by positivity
        nlinarith
      have h2 : 2 * (2 * phat + 4 * iota / n) * iota / n =
          4 * phat * iota / n + 8 * (iota / n) ^ 2 := by field_simp; ring
      linarith
    have hrt_add : Real.sqrt (4 * phat * iota / n + 8 * (iota / n) ^ 2) ≤
        Real.sqrt (4 * phat * iota / n) + Real.sqrt (8 * (iota / n) ^ 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have : 0 ≤ Real.sqrt (4 * phat * iota / n) * Real.sqrt (8 * (iota / n) ^ 2) := by positivity
      linarith
    have hrt8 : Real.sqrt (8 * (iota / n) ^ 2) ≤ 3 * (iota / n) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith⟩
    have hrt_le : Real.sqrt (2 * p * iota / n) ≤
        Real.sqrt (4 * phat * iota / n) + 3 * (iota / n) :=
      le_trans (Real.sqrt_le_sqrt hsub) (le_trans hrt_add (by linarith))
    have hr : 3 * (iota / n) + iota / n = 4 * iota / n := by ring
    linarith
  -- (2b): phat <= 2*p + 2*iota/n.
  have h2b : phat ≤ 2 * p + 2 * iota / n := by
    have h1 : Real.sqrt (2 * p * iota / n) ≤ p + iota / (2 * n) := by
      have heq : 2 * p * iota / n = (2 * p) * (iota / n) := by ring
      rw [heq]
      have h2 := hamgm (2 * p) (iota / n) (by positivity) (by positivity)
      have hr : (2 * p) / 2 + (iota / n) / 2 = p + iota / (2 * n) := by ring
      linarith
    have h2 : iota / (2 * n) + iota / n ≤ 2 * iota / n := by
      have : 0 ≤ iota / n := by positivity
      have hr1 : iota / (2 * n) + iota / n = (3 / 2 : ℝ) * (iota / n) := by ring
      have hr2 : 2 * iota / n = 2 * (iota / n) := by ring
      linarith
    linarith
  -- (2c): phat <= (1 + 1/(4*H)) * p + 3*H*iota/n and <= (1 + 1/H) * p + 3*H*iota/n.
  have h2c1 : phat ≤ (1 + 1 / (4 * (H : ℝ))) * p + 3 * (H : ℝ) * iota / n := by
    have h1 : Real.sqrt (2 * p * iota / n) ≤ p / (4 * (H : ℝ)) + 2 * (H : ℝ) * iota / n := by
      have heq : 2 * p * iota / n = (p / (2 * (H : ℝ))) * (4 * (H : ℝ) * iota / n) := by
        field_simp; ring
      rw [heq]
      have := hamgm (p / (2 * (H : ℝ))) (4 * (H : ℝ) * iota / n) (by positivity) (by positivity)
      have hr : (p / (2 * (H : ℝ))) / 2 + (4 * (H : ℝ) * iota / n) / 2 =
          p / (4 * (H : ℝ)) + 2 * (H : ℝ) * iota / n := by ring
      linarith
    have h2 : iota / n ≤ (H : ℝ) * iota / n := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hn)
      nlinarith
    have hr : (1 + 1 / (4 * (H : ℝ))) * p = p + p / (4 * (H : ℝ)) := by ring
    have hr2 : 2 * (H : ℝ) * iota / n + (H : ℝ) * iota / n = 3 * (H : ℝ) * iota / n := by ring
    linarith
  have h2c2 : phat ≤ (1 + 1 / (H : ℝ)) * p + 3 * (H : ℝ) * iota / n := by
    have hfrac : 1 / (4 * (H : ℝ)) ≤ 1 / (H : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hH_pos]; linarith
    nlinarith
  -- (2d): p <= (1 + 1/H) * phat + 3*H*iota/n.
  have h2d : p ≤ (1 + 1 / (H : ℝ)) * phat + 3 * (H : ℝ) * iota / n := by
    have h1 : Real.sqrt (2 * p * iota / n) ≤ p / (2 * (H : ℝ)) + (H : ℝ) * iota / n := by
      have heq : 2 * p * iota / n = (p / (H : ℝ)) * (2 * (H : ℝ) * iota / n) := by
        field_simp
      rw [heq]
      have := hamgm (p / (H : ℝ)) (2 * (H : ℝ) * iota / n) (by positivity) (by positivity)
      have hr : (p / (H : ℝ)) / 2 + (2 * (H : ℝ) * iota / n) / 2 =
          p / (2 * (H : ℝ)) + (H : ℝ) * iota / n := by ring
      linarith
    have h2 : iota / n ≤ (H : ℝ) * iota / n := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hn)
      nlinarith
    have h3 : (1 - 1 / (2 * (H : ℝ))) * p ≤ phat + 2 * (H : ℝ) * iota / n := by
      have hr : (1 - 1 / (2 * (H : ℝ))) * p = p - p / (2 * (H : ℝ)) := by ring
      have hr2 : (H : ℝ) * iota / n + (H : ℝ) * iota / n = 2 * (H : ℝ) * iota / n := by ring
      linarith
    have hfac_pos : 0 < 1 - 1 / (2 * (H : ℝ)) := by
      have : 1 / (2 * (H : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hinv1 : (1 - 1 / (2 * (H : ℝ)))⁻¹ ≤ 1 + 1 / (H : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hfac_pos]
      have hexp : (1 + 1 / (H : ℝ)) * (1 - 1 / (2 * (H : ℝ))) =
          1 + (H - 1) / (2 * (H : ℝ) ^ 2) := by field_simp; ring
      rw [hexp]
      have : 0 ≤ ((H : ℝ) - 1) / (2 * (H : ℝ) ^ 2) := by
        apply div_nonneg (by linarith) (by positivity)
      linarith
    have hinv2 : 2 * (1 - 1 / (2 * (H : ℝ)))⁻¹ ≤ 3 := by
      have : 1 + 1 / (H : ℝ) ≤ (3 : ℝ) / 2 := by
        have : 1 / (H : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hH_pos (by norm_num)]; linarith
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (le_of_lt hfac_pos))
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hfac_pos), one_mul, mul_add] at hmul
    have ha : (1 - 1 / (2 * (H : ℝ)))⁻¹ * phat ≤ (1 + 1 / (H : ℝ)) * phat :=
      mul_le_mul_of_nonneg_right hinv1 hph0
    have hb : (1 - 1 / (2 * (H : ℝ)))⁻¹ * (2 * (H : ℝ) * iota / n) ≤ 3 * (H : ℝ) * iota / n := by
      have heq : (1 - 1 / (2 * (H : ℝ)))⁻¹ * (2 * (H : ℝ) * iota / n) =
          (2 * (1 - 1 / (2 * (H : ℝ)))⁻¹) * ((H : ℝ) * iota / n) := by ring
      rw [heq]
      have hnn : 0 ≤ (H : ℝ) * iota / n := by positivity
      have h3m := mul_le_mul_of_nonneg_right hinv2 hnn
      have hr : 3 * ((H : ℝ) * iota / n) = 3 * (H : ℝ) * iota / n := by ring
      linarith
    linarith
  exact ⟨h2a, h2b, h2c1, h2c2, h2d⟩

-- Lemma 6.3: Variance-weighted inner-product bounds (uniform for all V in [0, H]^S).
lemma lemma6_3_inner_product {S : ℕ} {p phat V : Fin S → ℝ} {H : ℕ} {iota n : ℝ}
    (hH : 2 ≤ H)
    (hp0 : ∀ s', 0 ≤ p s') (hpsum : ∑ s', p s' = 1)
    (hph0 : ∀ s', 0 ≤ phat s') (hphsum : ∑ s', phat s' = 1)
    (hiota : 0 ≤ iota) (hn : 0 < n)
    (hV : ∀ s', 0 ≤ V s' ∧ V s' ≤ (H : ℝ))
    (hbern : ∀ s', |phat s' - p s'| ≤ Real.sqrt (2 * p s' * iota / n) + iota / n) :
    (|iprod phat V - iprod p V| ≤
      Real.sqrt (4 * (S : ℝ) * iota * varDist phat V / n) + 4 * (H : ℝ) * (S : ℝ) * iota / n) ∧
    (|iprod phat V - iprod p V| ≤
      Real.sqrt (2 * (S : ℝ) * iota * varDist p V / n) + (H : ℝ) * (S : ℝ) * iota / n) := by
  -- Generic Cauchy-Schwarz helper for centered inner product.
  have hgen : ∀ (q : Fin S → ℝ) (c1 c2 : ℝ),
      (∀ s', 0 ≤ q s') → (∑ s', q s' = 1) → 0 ≤ c1 → 0 ≤ c2 →
      (∀ s', |phat s' - p s'| ≤ Real.sqrt (c1 * q s' * iota / n) + c2 * iota / n) →
      |iprod phat V - iprod p V| ≤
        Real.sqrt (c1 * (S : ℝ) * iota * varDist q V / n) + c2 * (H : ℝ) * (S : ℝ) * iota / n := by
    intro q c1 c2 hq0 hqsum hc1 hc2 hpt
    set mu := iprod q V
    have hmu0 : 0 ≤ mu := iprod_nonneg hq0 (fun s' => (hV s').1)
    have hmuH : mu ≤ (H : ℝ) := iprod_le_of_le hq0 hqsum (fun s' => (hV s').2)
    have hdiff : iprod phat V - iprod p V = ∑ s' : Fin S, (phat s' - p s') * (V s' - mu) := by
      unfold iprod
      have hexp : ∀ s' : Fin S, (phat s' - p s') * (V s' - mu) =
          (phat s' * V s' - p s' * V s') - mu * (phat s' - p s') := fun s' => by ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          hphsum, hpsum]
      ring
    have hVabs : ∀ s' : Fin S, |V s' - mu| ≤ (H : ℝ) := fun s' =>
      abs_le.mpr ⟨by linarith [(hV s').1], by linarith [(hV s').2]⟩
    have h1 : |iprod phat V - iprod p V| ≤
        (∑ s' : Fin S, Real.sqrt (c1 * q s' * iota / n) * |V s' - mu|) +
        c2 * (H : ℝ) * (S : ℝ) * iota / n := by
      rw [hdiff]
      calc |∑ s' : Fin S, (phat s' - p s') * (V s' - mu)|
          ≤ ∑ s' : Fin S, |(phat s' - p s') * (V s' - mu)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s' : Fin S, |phat s' - p s'| * |V s' - mu| := by
            refine Finset.sum_congr rfl fun s' _ => abs_mul _ _
        _ ≤ ∑ s' : Fin S, (Real.sqrt (c1 * q s' * iota / n) + c2 * iota / n) * |V s' - mu| :=
            Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_right (hpt s') (abs_nonneg _)
        _ = (∑ s' : Fin S, Real.sqrt (c1 * q s' * iota / n) * |V s' - mu|) +
            ∑ s' : Fin S, (c2 * iota / n) * |V s' - mu| := by
            simp_rw [add_mul, Finset.sum_add_distrib]
        _ ≤ (∑ s' : Fin S, Real.sqrt (c1 * q s' * iota / n) * |V s' - mu|) +
            ∑ _s' : Fin S, (c2 * iota / n) * (H : ℝ) := by
            apply add_le_add_left
            refine Finset.sum_le_sum fun s' _ =>
              mul_le_mul_of_nonneg_left (hVabs s') (by positivity)
        _ = (∑ s' : Fin S, Real.sqrt (c1 * q s' * iota / n) * |V s' - mu|) +
            c2 * (H : ℝ) * (S : ℝ) * iota / n := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hcs : ∑ s' : Fin S, Real.sqrt (c1 * q s' * iota / n) * |V s' - mu| ≤
        Real.sqrt (c1 * (S : ℝ) * iota * varDist q V / n) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin S => (1 : ℝ))
        (fun s' : Fin S => Real.sqrt (c1 * q s' * iota / n) * |V s' - mu|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                 nsmul_eq_mul, mul_one] at hsq
      have hrhs : ∑ s' : Fin S, (Real.sqrt (c1 * q s' * iota / n) * |V s' - mu|) ^ 2 =
          c1 * iota * varDist q V / n := by
        unfold varDist
        have hterm : ∀ s' : Fin S, (Real.sqrt (c1 * q s' * iota / n) * |V s' - mu|) ^ 2 =
            (c1 * iota / n) * (q s' * (V s' - mu) ^ 2) := by
          intro s'
          have hqnn : 0 ≤ q s' := hq0 s'
          rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        ring
      rw [hrhs] at hsq
      have hprod : (S : ℝ) * (c1 * iota * varDist q V / n) =
          c1 * (S : ℝ) * iota * varDist q V / n := by ring
      rw [hprod] at hsq
      exact Real.le_sqrt_of_sq_le hsq
    linarith
  constructor
  · exact hgen phat 4 4 hph0 hphsum (by norm_num) (by norm_num)
      (fun s' => (lemma6_2_transitions hH (hp0 s') (hph0 s') hiota hn (hbern s')).1)
  · have h2 := hgen p 2 1 hp0 hpsum (by norm_num) (by norm_num)
      (fun s' => by simpa [one_mul] using hbern s')
    simpa [one_mul] using h2

-- ############################################################################
-- Module: S05_PhaseA
-- ############################################################################

-- ============================================================================
-- Section 1: Phase A Thresholds and Inverse-Count Potentials
-- ============================================================================

def NA_min (H S : ℕ) (iota : ℕ) : ℕ := 178 * H ^ 2 * S ^ 2 * iota
def NB_min (H S : ℕ) (iota : ℕ) : ℕ := H ^ 3 * S * iota

lemma NA_min_exp_bounds (H S iota : ℕ) :
    24 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (iota : ℝ) ≤ (NA_min H S iota : ℝ) ∧
    (NA_min H S iota : ℝ) ≤ 25 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (iota : ℝ) := by
  have he1 := exp_one_gt_2718
  have he2 := exp_one_lt_2719
  have h1 : 24 * Real.exp 1 ^ 2 ≤ (178 : ℝ) := by nlinarith
  have h2 : (178 : ℝ) ≤ 25 * Real.exp 1 ^ 2 := by nlinarith
  unfold NA_min
  push_cast
  have hnn : 0 ≤ (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (iota : ℝ) := by positivity
  constructor <;> nlinarith

-- Inverse-count potential over first `len` stages (0 <= t < len).
noncomputable def invCountPot {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (KA : KnownSet H S A)
    (NA : Fin H → Fin S → Fin A → ℕ) (π : Policy H S A) (len : ℕ) : ℝ :=
  ∑ t ∈ Finset.range len,
    if ht : t < H then
      ∑ s : Fin S, ∑ a : Fin A,
        if (s, a) ∈ KA ⟨t, ht⟩ then
          occSA s1 Q KA π ⟨t, ht⟩ s a / (NA ⟨t, ht⟩ s a : ℝ)
        else 0
    else 0

lemma invCountPot_zero {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (KA : KnownSet H S A)
    (NA : Fin H → Fin S → Fin A → ℕ) (π : Policy H S A) :
    invCountPot s1 Q KA NA π 0 = 0 := by
  simp [invCountPot]

lemma invCountPot_nonneg {H S A : ℕ} (s1 : Fin S)
    {Q : Fin H → Fin S → Fin A → Fin S → ℝ} {KA : KnownSet H S A}
    (hQ : ValidKernel Q KA) (NA : Fin H → Fin S → Fin A → ℕ)
    (π : Policy H S A) (len : ℕ) :
    0 ≤ invCountPot s1 Q KA NA π len := by
  unfold invCountPot
  apply Finset.sum_nonneg
  intro t _
  split_ifs with ht
  · apply Finset.sum_nonneg; intro s _
    apply Finset.sum_nonneg; intro a _
    split_ifs
    · exact div_nonneg (occSA_nonneg s1 hQ π ⟨t, ht⟩ s a) (Nat.cast_nonneg _)
    · exact le_refl 0
  · exact le_refl 0

lemma invCountPot_mono_len {H S A : ℕ} (s1 : Fin S)
    {Q : Fin H → Fin S → Fin A → Fin S → ℝ} {KA : KnownSet H S A}
    (hQ : ValidKernel Q KA) (NA : Fin H → Fin S → Fin A → ℕ)
    (π : Policy H S A) {len1 len2 : ℕ} (hle : len1 ≤ len2) :
    invCountPot s1 Q KA NA π len1 ≤ invCountPot s1 Q KA NA π len2 := by
  unfold invCountPot
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
  intro t _ _
  split_ifs with ht
  · apply Finset.sum_nonneg; intro s _
    apply Finset.sum_nonneg; intro a _
    split_ifs
    · exact div_nonneg (occSA_nonneg s1 hQ π ⟨t, ht⟩ s a) (Nat.cast_nonneg _)
    · exact le_refl 0
  · exact le_refl 0

-- ============================================================================
-- Section 2: Lemma 7 (Two-Sided Absorbing-MDP Transition Transfer Lemma)
-- ============================================================================

-- Generic one-direction transfer from model Q1 to model Q2 under multiplicative+additive kernel bound.
theorem absorbing_transfer_one_dir {H S A : ℕ} (hH : 2 ≤ H) (s1 : Fin S)
    {Q1 Q2 : Fin H → Fin S → Fin A → Fin S → ℝ} {KA : KnownSet H S A}
    (hQ1 : ValidKernel Q1 KA) (hQ2 : ValidKernel Q2 KA)
    (NA : Fin H → Fin S → Fin A → ℕ) {iota : ℝ} (hiota : 0 ≤ iota)
    (hkernel : ∀ (h : Fin H), h.val + 1 < H → ∀ s a, (s, a) ∈ KA h → ∀ s' : Fin S,
      Q1 h s a s' ≤ (1 + 1 / (H : ℝ)) * Q2 h s a s' + 3 * (H : ℝ) * iota / (NA h s a : ℝ))
    {len : ℕ} (hlen : 1 ≤ len) (hlenH : len ≤ H)
    {g : Fin H → Fin S → Fin A → ℝ} (hg_nn : ∀ h s a, 0 ≤ g h s a)
    (hg_zero : ∀ h : Fin H, len ≤ h.val → ∀ s a, g h s a = 0)
    (π : Policy H S A) {Gmax : ℝ} (hGmax_nn : 0 ≤ Gmax)
    (hGmax : ∀ (t : ℕ) (s : Fin S), t < len → valFunNat Q1 KA g π t s ≤ Gmax) :
    (∑ t ∈ Finset.range len,
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q1 KA π ⟨t, ht⟩ s a * g ⟨t, ht⟩ s a
      else 0) ≤
    Real.exp 1 *
      (∑ t ∈ Finset.range len,
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q2 KA π ⟨t, ht⟩ s a * g ⟨t, ht⟩ s a
        else 0) +
    3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * Gmax * iota *
      invCountPot s1 Q2 KA NA π (len - 1) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  let f : ℕ → Fin S → ℝ := valFunNat Q1 KA g π
  have hf_zero_ge : ∀ t : ℕ, len ≤ t → ∀ s : Fin S, f t s = 0 := by
    intro t ht s
    induction hd : H - t generalizing t s with
    | zero => exact valFunNat_ge Q1 KA g π (by omega) s
    | succ d ih =>
      have hlt : t < H := by omega
      dsimp only [f]
      rw [valFunNat, dif_pos hlt]
      dsimp only
      rw [hg_zero ⟨t, hlt⟩ ht, zero_add]
      split_ifs
      · apply Finset.sum_eq_zero; intro s' _
        have ih' := ih (t + 1) (by omega) s' (by omega)
        dsimp only [f] at ih'
        rw [ih', mul_zero]
      · rfl
  have hf_nn : ∀ t s, 0 ≤ f t s := fun t s => valFunNat_nonneg hQ1 hg_nn π t s
  -- Define effective per-step reward phi on Q2.
  let phi : Fin H → Fin S → Fin A → ℝ := fun h s a =>
    g h s a +
      if h.val < len - 1 ∧ (s, a) ∈ KA h then
        3 * (H : ℝ) * (S : ℝ) * Gmax * iota / (NA h s a : ℝ)
      else 0
  have hstep : ∀ (t : ℕ) (ht : t < H), 0 ≤ t → ∀ s : Fin S,
      f t s ≤ phi ⟨t, ht⟩ s (π ⟨t, ht⟩ s) +
        (1 + 1 / (H : ℝ)) *
          (if (s, π ⟨t, ht⟩ s) ∈ KA ⟨t, ht⟩ then
            ∑ s' : Fin S, Q2 ⟨t, ht⟩ s (π ⟨t, ht⟩ s) s' * f (t + 1) s'
          else 0) := by
    intro t ht _ s
    set h : Fin H := ⟨t, ht⟩
    set a := π h s
    by_cases hlt : t < len
    · dsimp only [f]
      rw [valFunNat, dif_pos ht]
      dsimp only [phi]
      by_cases ht_last : t + 1 < len
      · have ht1H : t + 1 < H := by omega
        by_cases hmem : (s, a) ∈ KA h
        · rw [if_pos ⟨ht1H, hmem⟩, if_pos ⟨(by omega : t < len - 1), hmem⟩, if_pos hmem]
          have hsum_le : ∑ s' : Fin S, Q1 h s a s' * f (t + 1) s' ≤
              (1 + 1 / (H : ℝ)) * (∑ s' : Fin S, Q2 h s a s' * f (t + 1) s') +
              3 * (H : ℝ) * (S : ℝ) * Gmax * iota / (NA h s a : ℝ) := by
            calc ∑ s' : Fin S, Q1 h s a s' * f (t + 1) s'
                ≤ ∑ s' : Fin S,
                    ((1 + 1 / (H : ℝ)) * Q2 h s a s' +
                      3 * (H : ℝ) * iota / (NA h s a : ℝ)) * f (t + 1) s' :=
                  Finset.sum_le_sum fun s' _ =>
                    mul_le_mul_of_nonneg_right (hkernel h ht1H s a hmem s') (hf_nn (t + 1) s')
              _ = (1 + 1 / (H : ℝ)) * (∑ s' : Fin S, Q2 h s a s' * f (t + 1) s') +
                  ∑ s' : Fin S, (3 * (H : ℝ) * iota / (NA h s a : ℝ)) * f (t + 1) s' := by
                  have hexp : ∀ s' : Fin S,
                      ((1 + 1 / (H : ℝ)) * Q2 h s a s' +
                        3 * (H : ℝ) * iota / (NA h s a : ℝ)) * f (t + 1) s' =
                      (1 + 1 / (H : ℝ)) * (Q2 h s a s' * f (t + 1) s') +
                      (3 * (H : ℝ) * iota / (NA h s a : ℝ)) * f (t + 1) s' := fun _ => by ring
                  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
              _ ≤ (1 + 1 / (H : ℝ)) * (∑ s' : Fin S, Q2 h s a s' * f (t + 1) s') +
                  ∑ _s' : Fin S, (3 * (H : ℝ) * iota / (NA h s a : ℝ)) * Gmax := by
                  apply add_le_add_left
                  refine Finset.sum_le_sum fun s' _ =>
                    mul_le_mul_of_nonneg_left (hGmax (t + 1) s' ht_last) (by positivity)
              _ = (1 + 1 / (H : ℝ)) * (∑ s' : Fin S, Q2 h s a s' * f (t + 1) s') +
                  3 * (H : ℝ) * (S : ℝ) * Gmax * iota / (NA h s a : ℝ) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  ring
          linarith
        · rw [if_neg (by intro hc; exact hmem hc.2), if_neg (by intro hc; exact hmem hc.2),
              if_neg hmem]
          linarith
      · -- t = len - 1: f (t + 1) = 0 everywhere!
        have hf1 : ∀ s', f (t + 1) s' = 0 := hf_zero_ge (t + 1) (by omega)
        have hsum1 : ∑ s' : Fin S, Q1 h s a s' * f (t + 1) s' = 0 :=
          Finset.sum_eq_zero fun s' _ => by rw [hf1 s', mul_zero]
        have hsum2 : ∑ s' : Fin S, Q2 h s a s' * f (t + 1) s' = 0 :=
          Finset.sum_eq_zero fun s' _ => by rw [hf1 s', mul_zero]
        rw [hsum1, hsum2]
        have hnot : ¬ (h.val < len - 1 ∧ (s, a) ∈ KA h) := by dsimp only [h]; omega
        rw [if_neg hnot]
        dsimp only [h, a]
        simp
    · -- t >= len: f t s = 0, and RHS >= 0.
      rw [hf_zero_ge t (by omega) s]
      have hg0 : 0 ≤ g h s a := hg_nn h s a
      have hphi_nn : 0 ≤ if h.val < len - 1 ∧ (s, a) ∈ KA h then
          3 * (H : ℝ) * (S : ℝ) * Gmax * iota / (NA h s a : ℝ) else 0 := by
        split_ifs <;> positivity
      have hq_nn : 0 ≤ (1 + 1 / (H : ℝ)) *
          (if (s, a) ∈ KA h then ∑ s' : Fin S, Q2 h s a s' * f (t + 1) s' else 0) := by
        apply mul_nonneg (by positivity)
        split_ifs with hmem
        · exact Finset.sum_nonneg fun s' _ => mul_nonneg ((hQ2 h s a hmem).1 s') (hf_nn (t + 1) s')
        · exact le_refl 0
      dsimp only [phi]
      linarith
  have hunroll := absorbing_unroll_le s1 Q2 KA hQ2 π f phi (1 + 1 / (H : ℝ)) (by positivity)
    0 (Nat.zero_le H) (valFunNat_ge Q1 KA g π (le_refl H)) hstep
  -- LHS of hunroll = f 0 s1 = sum_{t < len} <d_t(Q1), g_t>!
  have hLHS : ∑ s : Fin S, occStateNat s1 Q2 KA π 0 s * f 0 s =
      ∑ t ∈ Finset.range len,
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q1 KA π ⟨t, ht⟩ s a * g ⟨t, ht⟩ s a
        else 0 := by
    have h0 : ∑ s : Fin S, occStateNat s1 Q2 KA π 0 s * f 0 s = f 0 s1 := by
      simp [occStateNat]
    rw [h0]
    have hdu := occ_val_duality s1 (by omega : 0 < H) Q1 KA g π
    change valFun Q1 KA g π ⟨0, by omega⟩ s1 = _
    rw [hdu]
    have hrew : (∑ h : Fin H, ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q1 KA π h s a * g h s a) =
        ∑ h : Fin H, (fun t => if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q1 KA π ⟨t, ht⟩ s a * g ⟨t, ht⟩ s a
        else 0) h.val := Finset.sum_congr rfl fun h _ => by dsimp only; rw [dif_pos h.isLt]
    rw [hrew, Fin.sum_univ_eq_sum_range (f := fun t => if ht : t < H then
      ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q1 KA π ⟨t, ht⟩ s a * g ⟨t, ht⟩ s a else 0)]
    symm
    apply Finset.sum_subset (Finset.range_mono hlenH)
    intro t htH htnot
    rw [Finset.mem_range] at htH htnot
    rw [dif_pos htH]
    apply Finset.sum_eq_zero; intro s _
    apply Finset.sum_eq_zero; intro a _
    rw [hg_zero ⟨t, htH⟩ (by dsimp only; omega), mul_zero]
  -- Bound RHS of hunroll using (1 + 1/H)^t <= exp 1.
  have hRHS : (∑ t ∈ Finset.Ico 0 H,
      if ht : t < H then
        (1 + 1 / (H : ℝ)) ^ (t - 0) *
          ∑ s : Fin S, occStateNat s1 Q2 KA π t s * phi ⟨t, ht⟩ s (π ⟨t, ht⟩ s)
      else 0) ≤
      Real.exp 1 *
        (∑ t ∈ Finset.range len,
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q2 KA π ⟨t, ht⟩ s a * g ⟨t, ht⟩ s a
          else 0) +
      3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * Gmax * iota *
        invCountPot s1 Q2 KA NA π (len - 1) := by
    rw [Nat.Ico_zero_eq_range]
    have hpow_le : ∀ t < H, (1 + 1 / (H : ℝ)) ^ (t - 0) ≤ Real.exp 1 := by
      intro t ht
      rw [Nat.sub_zero]
      have h1 : (1 + 1 / (H : ℝ)) ^ t ≤ (1 + 1 / (H : ℝ)) ^ H :=
        pow_le_pow_right₀ (by
          have : 0 ≤ 1 / (H : ℝ) := by positivity
          linarith) (le_of_lt ht)
      exact le_trans h1 (one_add_div_pow_le_exp (c := 1) (by norm_num) (by omega))
    have hterm_le : ∀ t ∈ Finset.range H,
        (if ht : t < H then
          (1 + 1 / (H : ℝ)) ^ (t - 0) *
            ∑ s : Fin S, occStateNat s1 Q2 KA π t s * phi ⟨t, ht⟩ s (π ⟨t, ht⟩ s)
        else 0) ≤
        Real.exp 1 *
          (if ht : t < H then
            ∑ s : Fin S, occStateNat s1 Q2 KA π t s * phi ⟨t, ht⟩ s (π ⟨t, ht⟩ s)
          else 0) := by
      intro t ht
      have htH : t < H := Finset.mem_range.mp ht
      rw [dif_pos htH, dif_pos htH]
      apply mul_le_mul_of_nonneg_right (hpow_le t htH)
      apply Finset.sum_nonneg; intro s _
      apply mul_nonneg (occStateNat_nonneg s1 hQ2 π t s)
      dsimp only [phi]
      apply add_nonneg (hg_nn _ _ _)
      split_ifs <;> positivity
    calc ∑ t ∈ Finset.range H,
          (if ht : t < H then
            (1 + 1 / (H : ℝ)) ^ (t - 0) *
              ∑ s : Fin S, occStateNat s1 Q2 KA π t s * phi ⟨t, ht⟩ s (π ⟨t, ht⟩ s)
          else 0)
        ≤ ∑ t ∈ Finset.range H,
          Real.exp 1 *
            (if ht : t < H then
              ∑ s : Fin S, occStateNat s1 Q2 KA π t s * phi ⟨t, ht⟩ s (π ⟨t, ht⟩ s)
            else 0) := Finset.sum_le_sum hterm_le
      _ = Real.exp 1 * ∑ t ∈ Finset.range H,
            (if ht : t < H then
              ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q2 KA π ⟨t, ht⟩ s a * phi ⟨t, ht⟩ s a
            else 0) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs with ht
          · exact (sum_occSA_mul s1 Q2 KA π ⟨t, ht⟩ (phi ⟨t, ht⟩)).symm
          · rfl
      _ = Real.exp 1 *
            (∑ t ∈ Finset.range len,
              if ht : t < H then
                ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q2 KA π ⟨t, ht⟩ s a * g ⟨t, ht⟩ s a
              else 0) +
          3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * Gmax * iota *
            invCountPot s1 Q2 KA NA π (len - 1) := by
          have hsplit : ∀ t ∈ Finset.range H,
              (if ht : t < H then
                ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q2 KA π ⟨t, ht⟩ s a * phi ⟨t, ht⟩ s a
              else 0) =
              (if ht : t < H then
                ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q2 KA π ⟨t, ht⟩ s a * g ⟨t, ht⟩ s a
              else 0) +
              (3 * (H : ℝ) * (S : ℝ) * Gmax * iota) *
                (if ht : t < H then
                  if t < len - 1 then
                    ∑ s : Fin S, ∑ a : Fin A,
                      if (s, a) ∈ KA ⟨t, ht⟩ then
                        occSA s1 Q2 KA π ⟨t, ht⟩ s a / (NA ⟨t, ht⟩ s a : ℝ)
                      else 0
                  else 0
                else 0) := by
            intro t ht
            have htH : t < H := Finset.mem_range.mp ht
            rw [dif_pos htH, dif_pos htH, dif_pos htH]
            have hinner : ∀ s : Fin S, ∀ a : Fin A,
                occSA s1 Q2 KA π ⟨t, htH⟩ s a * phi ⟨t, htH⟩ s a =
                occSA s1 Q2 KA π ⟨t, htH⟩ s a * g ⟨t, htH⟩ s a +
                (3 * (H : ℝ) * (S : ℝ) * Gmax * iota) *
                  (if t < len - 1 then
                    if (s, a) ∈ KA ⟨t, htH⟩ then
                      occSA s1 Q2 KA π ⟨t, htH⟩ s a / (NA ⟨t, htH⟩ s a : ℝ)
                    else 0
                  else 0) := by
              intro s a
              dsimp only [phi]
              by_cases hc1 : t < len - 1
              · by_cases hc2 : (s, a) ∈ KA ⟨t, htH⟩
                · simp [hc1, hc2]; ring
                · simp [hc1, hc2]
              · simp [hc1]
            simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 2
            by_cases hc1 : t < len - 1
            · simp [hc1]
            · simp [hc1]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 : (∑ t ∈ Finset.range H,
              if ht : t < H then
                ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q2 KA π ⟨t, ht⟩ s a * g ⟨t, ht⟩ s a
              else 0) =
              ∑ t ∈ Finset.range len,
                if ht : t < H then
                  ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q2 KA π ⟨t, ht⟩ s a * g ⟨t, ht⟩ s a
                else 0 := by
            symm
            apply Finset.sum_subset (Finset.range_mono hlenH)
            intro t htH htnot
            rw [Finset.mem_range] at htH htnot
            rw [dif_pos htH]
            apply Finset.sum_eq_zero; intro s _
            apply Finset.sum_eq_zero; intro a _
            rw [hg_zero ⟨t, htH⟩ (by dsimp only; omega), mul_zero]
          have h2' : (∑ t ∈ Finset.range H,
              if ht : t < H then
                if t < len - 1 then
                  ∑ s : Fin S, ∑ a : Fin A,
                    if (s, a) ∈ KA ⟨t, ht⟩ then
                      occSA s1 Q2 KA π ⟨t, ht⟩ s a / (NA ⟨t, ht⟩ s a : ℝ)
                    else 0
                else 0
              else 0) = invCountPot s1 Q2 KA NA π (len - 1) := by
            symm
            unfold invCountPot
            calc (∑ t ∈ Finset.range (len - 1),
                  if ht : t < H then
                    ∑ s : Fin S, ∑ a : Fin A,
                      if (s, a) ∈ KA ⟨t, ht⟩ then
                        occSA s1 Q2 KA π ⟨t, ht⟩ s a / (NA ⟨t, ht⟩ s a : ℝ)
                      else 0
                  else 0)
                = ∑ t ∈ Finset.range (len - 1),
                    if ht : t < H then
                      if t < len - 1 then
                        ∑ s : Fin S, ∑ a : Fin A,
                          if (s, a) ∈ KA ⟨t, ht⟩ then
                            occSA s1 Q2 KA π ⟨t, ht⟩ s a / (NA ⟨t, ht⟩ s a : ℝ)
                          else 0
                      else 0
                    else 0 := by
                  refine Finset.sum_congr rfl fun t ht => ?_
                  have ht1 : t < len - 1 := Finset.mem_range.mp ht
                  split_ifs <;> rfl
              _ = ∑ t ∈ Finset.range H,
                    if ht : t < H then
                      if t < len - 1 then
                        ∑ s : Fin S, ∑ a : Fin A,
                          if (s, a) ∈ KA ⟨t, ht⟩ then
                            occSA s1 Q2 KA π ⟨t, ht⟩ s a / (NA ⟨t, ht⟩ s a : ℝ)
                          else 0
                      else 0
                    else 0 := by
                  apply Finset.sum_subset (Finset.range_mono (by omega : len - 1 ≤ H))
                  intro t htH htnot
                  rw [Finset.mem_range] at htH htnot
                  rw [dif_pos htH, if_neg htnot]
          rw [h1, h2']
          ring
  linarith

-- Lemma 7.4: Equivalence of true and empirical Phase A inverse-count potentials (factor 2e).
theorem lemma7_4_potential_equiv {H S A : ℕ} (hH : 2 ≤ H) (hS : 1 ≤ S) (s1 : Fin S)
    {P PhatA : Fin H → Fin S → Fin A → Fin S → ℝ} {KA : KnownSet H S A}
    (hP : ValidKernel P KA) (hPhat : ValidKernel PhatA KA)
    (NA : Fin H → Fin S → Fin A → ℕ) {iota : ℕ} (hiota : 1 ≤ iota)
    (hNA_min : ∀ h : Fin H, h.val + 1 < H → ∀ s a, (s, a) ∈ KA h → NA_min H S iota ≤ NA h s a)
    (hker_P : ∀ (h : Fin H), h.val + 1 < H → ∀ s a, (s, a) ∈ KA h → ∀ s' : Fin S,
      P h s a s' ≤ (1 + 1 / (H : ℝ)) * PhatA h s a s' + 3 * (H : ℝ) * (iota : ℝ) / (NA h s a : ℝ))
    (hker_Phat : ∀ (h : Fin H), h.val + 1 < H → ∀ s a, (s, a) ∈ KA h → ∀ s' : Fin S,
      PhatA h s a s' ≤ (1 + 1 / (H : ℝ)) * P h s a s' + 3 * (H : ℝ) * (iota : ℝ) / (NA h s a : ℝ))
    (π : Policy H S A) {len : ℕ} (hlen : len ≤ H - 1) :
    invCountPot s1 P KA NA π len ≤ 2 * Real.exp 1 * invCountPot s1 PhatA KA NA π len ∧
    invCountPot s1 PhatA KA NA π len ≤ 2 * Real.exp 1 * invCountPot s1 P KA NA π len := by
  by_cases hlen0 : len = 0
  · subst hlen0; simp [invCountPot_zero]
  have hlen1 : 1 ≤ len := by omega
  have hNA_min_pos : 0 < NA_min H S iota := by unfold NA_min; positivity
  have h3H2S : 3 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) ≤ (NA_min H S iota : ℝ) := by
    unfold NA_min
    push_cast
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hnn : 0 ≤ (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) := by positivity
    nlinarith
  let g : Fin H → Fin S → Fin A → ℝ := fun h s a =>
    if h.val < len ∧ (s, a) ∈ KA h then 1 / (NA h s a : ℝ) else 0
  have hg_nn : ∀ h s a, 0 ≤ g h s a := fun h s a => by dsimp only [g]; split_ifs <;> positivity
  have hg_zero : ∀ h : Fin H, len ≤ h.val → ∀ s a, g h s a = 0 := fun h hh s a => by
    dsimp only [g]; rw [if_neg (by intro hc; omega)]
  have hg_le : ∀ h s a, g h s a ≤ 1 / (NA_min H S iota : ℝ) := fun h s a => by
    dsimp only [g]
    split_ifs with hc
    · apply one_div_le_one_div_of_le (by exact_mod_cast hNA_min_pos)
      exact_mod_cast hNA_min h (by omega) s a hc.2
    · positivity
  have hGmax_Q : ∀ (Q : Fin H → Fin S → Fin A → Fin S → ℝ), ValidKernel Q KA →
      ∀ (t : ℕ) (s : Fin S), t < len → valFunNat Q KA g π t s ≤ (H : ℝ) / (NA_min H S iota : ℝ) := by
    intro Q hQ t s _
    have h1 := valFunNat_le_rem hQ (B := 1 / (NA_min H S iota : ℝ)) (by positivity) hg_le π t s
    have h2 : ((H - t : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H t
    calc valFunNat Q KA g π t s
        ≤ ((H - t : ℕ) : ℝ) * (1 / (NA_min H S iota : ℝ)) := h1
      _ ≤ (H : ℝ) * (1 / (NA_min H S iota : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (H : ℝ) / (NA_min H S iota : ℝ) := by ring
  have hsum_eq : ∀ Q : Fin H → Fin S → Fin A → Fin S → ℝ,
      (∑ t ∈ Finset.range len,
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q KA π ⟨t, ht⟩ s a * g ⟨t, ht⟩ s a
        else 0) = invCountPot s1 Q KA NA π len := by
    intro Q
    unfold invCountPot
    refine Finset.sum_congr rfl fun t ht => ?_
    have htlen : t < len := Finset.mem_range.mp ht
    split_ifs with htH
    · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
      dsimp only [g]
      by_cases hm : (s, a) ∈ KA ⟨t, htH⟩
      · simp [htlen, hm, div_eq_mul_inv]
      · simp [htlen, hm]
    · rfl
  have hcoeff : 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * ((H : ℝ) / (NA_min H S iota : ℝ)) * (iota : ℝ) ≤
      Real.exp 1 := by
    have hNA_rpos : (0 : ℝ) < (NA_min H S iota : ℝ) := by exact_mod_cast hNA_min_pos
    have hrew : 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * ((H : ℝ) / (NA_min H S iota : ℝ)) * (iota : ℝ) =
        Real.exp 1 * (3 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / (NA_min H S iota : ℝ)) := by ring
    rw [hrew]
    have hfrac : 3 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / (NA_min H S iota : ℝ) ≤ 1 :=
      (div_le_one hNA_rpos).mpr h3H2S
    have hexp_nn : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    nlinarith
  constructor
  · have htr := absorbing_transfer_one_dir hH s1 hP hPhat NA (Nat.cast_nonneg iota)
      hker_P hlen1 (by omega) hg_nn hg_zero π (by positivity) (hGmax_Q P hP)
    rw [hsum_eq P, hsum_eq PhatA] at htr
    have hmono : invCountPot s1 PhatA KA NA π (len - 1) ≤ invCountPot s1 PhatA KA NA π len :=
      invCountPot_mono_len s1 hPhat NA π (Nat.sub_le len 1)
    have hnn := invCountPot_nonneg s1 hPhat NA π (len - 1)
    have hmul : 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * ((H : ℝ) / (NA_min H S iota : ℝ)) * (iota : ℝ) *
        invCountPot s1 PhatA KA NA π (len - 1) ≤ Real.exp 1 * invCountPot s1 PhatA KA NA π len := by
      calc _ ≤ Real.exp 1 * invCountPot s1 PhatA KA NA π (len - 1) :=
            mul_le_mul_of_nonneg_right hcoeff hnn
        _ ≤ Real.exp 1 * invCountPot s1 PhatA KA NA π len :=
            mul_le_mul_of_nonneg_left hmono (le_of_lt (Real.exp_pos 1))
    linarith
  · have htr := absorbing_transfer_one_dir hH s1 hPhat hP NA (Nat.cast_nonneg iota)
      hker_Phat hlen1 (by omega) hg_nn hg_zero π (by positivity) (hGmax_Q PhatA hPhat)
    rw [hsum_eq PhatA, hsum_eq P] at htr
    have hmono : invCountPot s1 P KA NA π (len - 1) ≤ invCountPot s1 P KA NA π len :=
      invCountPot_mono_len s1 hP NA π (Nat.sub_le len 1)
    have hnn := invCountPot_nonneg s1 hP NA π (len - 1)
    have hmul : 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * ((H : ℝ) / (NA_min H S iota : ℝ)) * (iota : ℝ) *
        invCountPot s1 P KA NA π (len - 1) ≤ Real.exp 1 * invCountPot s1 P KA NA π len := by
      calc _ ≤ Real.exp 1 * invCountPot s1 P KA NA π (len - 1) :=
            mul_le_mul_of_nonneg_right hcoeff hnn
        _ ≤ Real.exp 1 * invCountPot s1 P KA NA π len :=
            mul_le_mul_of_nonneg_left hmono (le_of_lt (Real.exp_pos 1))
    linarith

-- Single-stage indicator transfer corollary (used for (A1), (B4), and escape probabilities).
lemma transfer_single_stage_indicator {H S A : ℕ} (hH : 2 ≤ H) (s1 : Fin S)
    {Q1 Q2 : Fin H → Fin S → Fin A → Fin S → ℝ} {KA : KnownSet H S A}
    (hQ1 : ValidKernel Q1 KA) (hQ2 : ValidKernel Q2 KA)
    (NA : Fin H → Fin S → Fin A → ℕ) {iota : ℝ} (hiota : 0 ≤ iota)
    (hkernel : ∀ (h : Fin H), h.val + 1 < H → ∀ s a, (s, a) ∈ KA h → ∀ s' : Fin S,
      Q1 h s a s' ≤ (1 + 1 / (H : ℝ)) * Q2 h s a s' + 3 * (H : ℝ) * iota / (NA h s a : ℝ))
    (h0 : Fin H) (ind : Fin S → Fin A → ℝ)
    (hind0 : ∀ s a, 0 ≤ ind s a) (hind1 : ∀ s a, ind s a ≤ 1)
    (π : Policy H S A) :
    (∑ s : Fin S, ∑ a : Fin A, occSA s1 Q1 KA π h0 s a * ind s a) ≤
    Real.exp 1 * (∑ s : Fin S, ∑ a : Fin A, occSA s1 Q2 KA π h0 s a * ind s a) +
    3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * iota * invCountPot s1 Q2 KA NA π h0.val := by
  let g : Fin H → Fin S → Fin A → ℝ := fun h s a => if h = h0 then ind s a else 0
  have hg_nn : ∀ h s a, 0 ≤ g h s a := fun h s a => by
    dsimp only [g]; split_ifs; exact hind0 s a; exact le_refl 0
  have hg_zero : ∀ h : Fin H, h0.val + 1 ≤ h.val → ∀ s a, g h s a = 0 := fun h hh s a => by
    dsimp only [g]
    have hne : h ≠ h0 := fun heq => by subst heq; omega
    rw [if_neg hne]
  have hGmax : ∀ (t : ℕ) (s : Fin S), t < h0.val + 1 → valFunNat Q1 KA g π t s ≤ 1 := by
    intro t s _
    -- Since g is nonzero ONLY at stage h0, value from any t <= h0 is <= 1!
    induction hd : h0.val - t generalizing t s with
    | zero =>
      by_cases heq : t = h0.val
      · subst heq
        rw [valFunNat, dif_pos h0.isLt]
        dsimp only
        have hnext : ∀ s', valFunNat Q1 KA g π (h0.val + 1) s' = 0 := by
          intro s'
          -- Backward induction for u >= h0.val + 1.
          suffices hz : ∀ u, h0.val + 1 ≤ u → ∀ x, valFunNat Q1 KA g π u x = 0 from hz _ (le_refl _) s'
          intro u hu x
          induction hdu : H - u generalizing u x with
          | zero => exact valFunNat_ge Q1 KA g π (by omega) x
          | succ d' ihu =>
            have hult : u < H := by omega
            rw [valFunNat, dif_pos hult]
            dsimp only
            rw [hg_zero ⟨u, hult⟩ hu, zero_add]
            split_ifs
            · exact Finset.sum_eq_zero fun y _ => by rw [ihu (u + 1) (by omega) y (by omega), mul_zero]
            · rfl
        have hsum0 : ∑ s' : Fin S, Q1 ⟨h0.val, h0.isLt⟩ s (π ⟨h0.val, h0.isLt⟩ s) s' *
            valFunNat Q1 KA g π (h0.val + 1) s' = 0 :=
          Finset.sum_eq_zero fun s' _ => by rw [hnext s', mul_zero]
        rw [hsum0]
        simp only [ite_self, add_zero, g, Fin.eta, ↓reduceIte]
        exact hind1 s (π h0 s)
      · have hgt : h0.val + 1 ≤ t := by omega
        -- Same zero argument for t > h0.val.
        suffices hz : ∀ u, h0.val + 1 ≤ u → ∀ x, valFunNat Q1 KA g π u x = 0 by
          rw [hz t hgt s]; norm_num
        intro u hu x
        induction hdu : H - u generalizing u x with
        | zero => exact valFunNat_ge Q1 KA g π (by omega) x
        | succ d' ihu =>
          have hult : u < H := by omega
          rw [valFunNat, dif_pos hult]
          dsimp only
          rw [hg_zero ⟨u, hult⟩ hu, zero_add]
          split_ifs
          · exact Finset.sum_eq_zero fun y _ => by rw [ihu (u + 1) (by omega) y (by omega), mul_zero]
          · rfl
    | succ d ih =>
      have htlt : t < h0.val := by omega
      have htH : t < H := by omega
      rw [valFunNat, dif_pos htH]
      dsimp only [g]
      have hne : (⟨t, htH⟩ : Fin H) ≠ h0 := fun heq => by
        have := congrArg Fin.val heq; simp at this; omega
      rw [if_neg hne, zero_add]
      split_ifs with hc
      · calc ∑ s' : Fin S, Q1 ⟨t, htH⟩ s (π ⟨t, htH⟩ s) s' * valFunNat Q1 KA g π (t + 1) s'
            ≤ ∑ s' : Fin S, Q1 ⟨t, htH⟩ s (π ⟨t, htH⟩ s) s' * 1 :=
              Finset.sum_le_sum fun s' _ =>
                mul_le_mul_of_nonneg_left (ih (t + 1) s' (by omega) (by omega))
                  ((hQ1 ⟨t, htH⟩ s (π ⟨t, htH⟩ s) hc.2).1 s')
          _ = 1 := by rw [← Finset.sum_mul, (hQ1 _ _ _ hc.2).2, one_mul]
      · norm_num
  have htr := absorbing_transfer_one_dir hH s1 hQ1 hQ2 NA hiota hkernel
    (len := h0.val + 1) (by omega) (by omega) hg_nn hg_zero π (Gmax := 1) (by norm_num) hGmax
  have hcollapse : ∀ Q : Fin H → Fin S → Fin A → Fin S → ℝ,
      (∑ t ∈ Finset.range (h0.val + 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q KA π ⟨t, ht⟩ s a * g ⟨t, ht⟩ s a
        else 0) =
      ∑ s : Fin S, ∑ a : Fin A, occSA s1 Q KA π h0 s a * ind s a := by
    intro Q
    rw [Finset.sum_eq_single h0.val]
    · rw [dif_pos h0.isLt]
      simp [g]
    · intro t ht hne
      split_ifs with htH
      · apply Finset.sum_eq_zero; intro s _
        apply Finset.sum_eq_zero; intro a _
        dsimp only [g]
        have hne' : (⟨t, htH⟩ : Fin H) ≠ h0 := fun h => hne (congrArg Fin.val h)
        rw [if_neg hne', mul_zero]
      · rfl
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self h0.val)) h
  rw [hcollapse Q1, hcollapse Q2, Nat.add_sub_cancel] at htr
  linarith

-- ============================================================================
-- Section 3: Lemma 8 (Phase A Coverage and Escape Bounds)
-- ============================================================================

-- Abstract Phase A epoch interface capturing the exact hypotheses holding on good event E.
structure PhaseAData (H S A : ℕ) where
  s1 : Fin S
  P : Fin H → Fin S → Fin A → Fin S → ℝ
  PhatA : Fin H → Fin S → Fin A → Fin S → ℝ
  KA : KnownSet H S A
  NA : Fin H → Fin S → Fin A → ℕ
  As : SurvSet H S A
  LA : ℕ
  Km : ℕ
  iota : ℕ
  -- Per-stage Phase A cover mixtures nu_h (supported on As)
  nu : (h : Fin H) → List (Policy H S A × ℝ)
  -- Validity & good-event hypotheses
  hH : 2 ≤ H
  hS : 2 ≤ S
  hA : 2 ≤ A
  hiota : 1 ≤ iota
  hLA_pos : 0 < LA
  hKm_pos : 0 < Km
  hLA_ge : (Km : ℝ) / (4 * (H : ℝ)) ≤ (LA : ℝ)
  hP_full : ValidKernel P (fullKnownSet H S A)
  hPhat : ValidKernel PhatA KA
  hKA_def : ∀ h : Fin H, h.val + 1 < H → ∀ s a, (s, a) ∈ KA h ↔ NA_min H S iota ≤ NA h s a
  hker_P : ∀ (h : Fin H), h.val + 1 < H → ∀ s a, (s, a) ∈ KA h → ∀ s' : Fin S,
    P h s a s' ≤ (1 + 1 / (H : ℝ)) * PhatA h s a s' + 3 * (H : ℝ) * (iota : ℝ) / (NA h s a : ℝ)
  hker_Phat : ∀ (h : Fin H), h.val + 1 < H → ∀ s a, (s, a) ∈ KA h → ∀ s' : Fin S,
    PhatA h s a s' ≤ (1 + 1 / (H : ℝ)) * P h s a s' + 3 * (H : ℝ) * (iota : ℝ) / (NA h s a : ℝ)
  -- Mixture nu_h properties (from Lemma 2 + Lemma 3.1)
  hnu_mem : ∀ h : Fin H, h.val + 1 < H → ∀ e ∈ nu h, InSurvSet As e.1 ∧ 0 < e.2
  hnu_sum : ∀ h : Fin H, h.val + 1 < H → ((nu h).map Prod.snd).sum = 1
  hnu_gopt : ∀ h : Fin H, h.val + 1 < H → ∀ π, InSurvSet As π →
    ∑ s : Fin S,
      occState s1 PhatA KA π h s /
        (((nu h).map (fun e => e.2 * occState s1 PhatA KA e.1 h s)).sum +
          32 * (A : ℝ) * (iota : ℝ) / (LA : ℝ)) ≤ 2 * (S : ℝ)
  -- Deployed forked Phase A count lower/upper bounds on E_count (from Corollary 4 + Lemma 6.1)
  hNA_count_lo : ∀ h : Fin H, h.val + 1 < H → ∀ s a, a ∈ As h s →
    let dNuTrue := ((nu h).map (fun e => e.2 * occState s1 P KA e.1 h s)).sum
    (32 * (A : ℝ) * (iota : ℝ) / (LA : ℝ) ≤ dNuTrue →
      (LA : ℝ) / (8 * (A : ℝ)) * dNuTrue ≤ (NA h s a : ℝ))
  hNA_count_hi : ∀ h : Fin H, h.val + 1 < H → ∀ s a, a ∈ As h s →
    let dNuTrue := ((nu h).map (fun e => e.2 * occState s1 P KA e.1 h s)).sum
    (LA : ℝ) / (4 * (A : ℝ)) * dNuTrue ≤ 2 * (NA h s a : ℝ) + 8 * (iota : ℝ)

-- Helper: sum of occSA against state indicator = occState.
lemma sum_occSA_state_ind {H S A : ℕ} (s1 : Fin S)
    (Q : Fin H → Fin S → Fin A → Fin S → ℝ) (KA : KnownSet H S A)
    (π : Policy H S A) (h : Fin H) (s : Fin S) :
    (∑ x : Fin S, ∑ a : Fin A, occSA s1 Q KA π h x a * (if x = s then (1 : ℝ) else 0)) =
    occState s1 Q KA π h s := by
  rw [Finset.sum_eq_single s]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (π h s)]
    · simp [occSA]
    · intro a _ hne; simp [occSA, Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro x _ hne
    apply Finset.sum_eq_zero; intro a _
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

-- Helper: linear combination of inequalities over a list.
lemma list_map_sum_le_lin {α : Type*} (L : List α) (f g : α → ℝ) (w : α → ℝ)
    (c1 c2 : ℝ) (h : ∀ e ∈ L, 0 ≤ w e ∧ f e ≤ c1 * g e + c2) :
    (L.map (fun e => w e * f e)).sum ≤
    c1 * (L.map (fun e => w e * g e)).sum + c2 * (L.map w).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, List.sum_cons]
    have h1 : w a * f a ≤ w a * (c1 * g a + c2) := mul_le_mul_of_nonneg_left ha.2 ha.1
    linarith

-- Helper: (A1) transfer bound for mixture nu_h at stage h.
lemma phaseA_A1 {H S A : ℕ} (D : PhaseAData H S A) (h : Fin H) (hh : h.val + 1 < H)
    (psiBar : ℝ)
    (hpsiBar : ∀ π, InSurvSet D.As π → invCountPot D.s1 D.PhatA D.KA D.NA π h.val ≤ psiBar)
    (s : Fin S) :
    ((D.nu h).map (fun e => e.2 * occState D.s1 D.PhatA D.KA e.1 h s)).sum ≤
    Real.exp 1 * ((D.nu h).map (fun e => e.2 * occState D.s1 D.P D.KA e.1 h s)).sum +
    6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) * psiBar := by
  have hP_K : ValidKernel D.P D.KA := fun t x b _ => D.hP_full t x b (Finset.mem_univ _)
  have hNA_min : ∀ t : Fin H, t.val + 1 < H → ∀ x b, (x, b) ∈ D.KA t →
      NA_min H S D.iota ≤ D.NA t x b := fun t ht x b hm => (D.hKA_def t ht x b).mp hm
  have hle := list_map_sum_le_lin (D.nu h)
    (fun e => occState D.s1 D.PhatA D.KA e.1 h s)
    (fun e => occState D.s1 D.P D.KA e.1 h s)
    (fun e => e.2) (Real.exp 1)
    (6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) * psiBar)
    (by
      intro e he
      have hmem := D.hnu_mem h hh e he
      refine ⟨le_of_lt hmem.2, ?_⟩
      have htr := transfer_single_stage_indicator D.hH D.s1 D.hPhat hP_K D.NA
        (Nat.cast_nonneg D.iota) D.hker_Phat h (fun x _ => if x = s then 1 else 0)
        (fun x _ => by dsimp only; split_ifs <;> norm_num)
        (fun x _ => by dsimp only; split_ifs <;> norm_num) e.1
      rw [sum_occSA_state_ind, sum_occSA_state_ind] at htr
      have heq := (lemma7_4_potential_equiv D.hH (by have := D.hS; omega) D.s1 hP_K D.hPhat
        D.NA D.hiota hNA_min D.hker_P D.hker_Phat e.1 (by omega : h.val ≤ H - 1)).1
      have hpsi := hpsiBar e.1 hmem.1
      have hpot : invCountPot D.s1 D.P D.KA D.NA e.1 h.val ≤ 2 * Real.exp 1 * psiBar :=
        le_trans heq (mul_le_mul_of_nonneg_left hpsi (by positivity))
      have hfac_nn : 0 ≤ 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hpot hfac_nn
      nlinarith)
  rw [D.hnu_sum h hh, mul_one] at hle
  exact hle

-- Helper for Lemma 8.1 single inductive step with opaque Phi, dNuHat, dNuTrue (zero heartbeat blowup).
lemma lemma8_1_stage_step {H S A : ℕ} (D : PhaseAData H S A) (h : Fin H) (hh : h.val + 1 < H)
    (π : Policy H S A) (hπ : InSurvSet D.As π) (Phi : ℝ) (hPhi_nn : 0 ≤ Phi)
    (hA1 : ∀ s : Fin S,
      ((D.nu h).map (fun e => e.2 * occState D.s1 D.PhatA D.KA e.1 h s)).sum ≤
      Real.exp 1 * ((D.nu h).map (fun e => e.2 * occState D.s1 D.P D.KA e.1 h s)).sum +
      6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) * Phi) :
    (∑ s : Fin S,
      if (s, π h s) ∈ D.KA h then
        occState D.s1 D.PhatA D.KA π h s / (D.NA h s (π h s) : ℝ)
      else 0) ≤
    (1 / (H : ℝ)) * Phi + 65 * Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by have := D.hH; omega : 0 < H)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by have := D.hS; omega : 0 < S)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by have := D.hA; omega : 0 < A)
  have hLA_pos : (0 : ℝ) < (D.LA : ℝ) := by exact_mod_cast D.hLA_pos
  have hiota_pos : (0 : ℝ) < (D.iota : ℝ) := by exact_mod_cast (by have := D.hiota; omega : 0 < D.iota)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  generalize hetaA : (32 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ)) = etaA
  have hetaA_pos : 0 < etaA := by rw [← hetaA]; positivity
  generalize hdHat : (fun s : Fin S =>
    ((D.nu h).map (fun e => e.2 * occState D.s1 D.PhatA D.KA e.1 h s)).sum) = dNuHat
  generalize hdTrue : (fun s : Fin S =>
    ((D.nu h).map (fun e => e.2 * occState D.s1 D.P D.KA e.1 h s)).sum) = dNuTrue
  have hdNuHat_nn : ∀ s, 0 ≤ dNuHat s := fun s => by
    rw [← hdHat]
    apply List.sum_nonneg; intro x hx
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    exact mul_nonneg (le_of_lt (D.hnu_mem h hh e he).2) (occState_nonneg D.s1 D.hPhat e.1 h s)
  have hA1' : ∀ s, dNuHat s ≤ Real.exp 1 * dNuTrue s +
      6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) * Phi := by
    intro s; rw [← hdHat, ← hdTrue]; exact hA1 s
  have hgopt : ∑ s : Fin S, occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA) ≤ 2 * (S : ℝ) := by
    rw [← hdHat, ← hetaA]; exact D.hnu_gopt h hh π hπ
  have hNA_lo' : ∀ s, etaA ≤ dNuTrue s →
      (D.LA : ℝ) / (8 * (A : ℝ)) * dNuTrue s ≤ (D.NA h s (π h s) : ℝ) := by
    intro s hs
    have hlo := D.hNA_count_lo h hh s (π h s) (hπ h s)
    dsimp only at hlo
    have hds := congrFun hdTrue s
    rw [hds] at hlo
    exact hlo (by rw [← hetaA] at hs; exact hs)
  let isSI : Fin S → Prop := fun s =>
    6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) * Phi + etaA ≤ dNuTrue s ∧
    etaA ≤ dNuHat s
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isSI]
  have h_SI : (∑ s ∈ Finset.univ.filter isSI,
      if (s, π h s) ∈ D.KA h then
        occState D.s1 D.PhatA D.KA π h s / (D.NA h s (π h s) : ℝ) else 0) ≤
      64 * Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) := by
    have hterm : ∀ s ∈ Finset.univ.filter isSI,
        (if (s, π h s) ∈ D.KA h then
          occState D.s1 D.PhatA D.KA π h s / (D.NA h s (π h s) : ℝ) else 0) ≤
        (32 * Real.exp 1 * (A : ℝ) / (D.LA : ℝ)) *
          (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) := by
      intro s hs
      have hSI := (Finset.mem_filter.mp hs).2
      have hd_pos : 0 < dNuHat s + etaA := by linarith only [hdNuHat_nn s, hetaA_pos]
      have hocc_nn : 0 ≤ occState D.s1 D.PhatA D.KA π h s := occState_nonneg D.s1 D.hPhat π h s
      split_ifs with hmem
      · have hhat_le : dNuHat s ≤ 2 * Real.exp 1 * dNuTrue s := by
          have h1 := hA1' s
          have h2 : 6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) * Phi ≤
              Real.exp 1 * dNuTrue s := by
            have := mul_le_mul_of_nonneg_left hSI.1 (le_of_lt he_pos)
            have h3 : 0 ≤ Real.exp 1 * etaA := mul_nonneg (le_of_lt he_pos) (le_of_lt hetaA_pos)
            linarith only [this, h3]
          linarith only [h1, h2]
        have htrue_ge : etaA ≤ dNuTrue s := by
          have hnn : 0 ≤ 6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) * Phi := by positivity
          linarith only [hSI.1, hnn]
        have hNA_lo := hNA_lo' s htrue_ge
        have hNA_ge : (D.LA : ℝ) / (32 * Real.exp 1 * (A : ℝ)) * (dNuHat s + etaA) ≤
            (D.NA h s (π h s) : ℝ) := by
          have h2 : dNuHat s + etaA ≤ 2 * dNuHat s := by linarith only [hSI.2]
          have h3 : (dNuHat s + etaA) / (4 * Real.exp 1) ≤ dNuTrue s := by
            rw [div_le_iff₀ (by positivity)]; linarith only [h2, hhat_le]
          have h4 : (D.LA : ℝ) / (32 * Real.exp 1 * (A : ℝ)) * (dNuHat s + etaA) =
              (D.LA : ℝ) / (8 * (A : ℝ)) * ((dNuHat s + etaA) / (4 * Real.exp 1)) := by
            field_simp; ring
          rw [h4]
          exact le_trans (mul_le_mul_of_nonneg_left h3 (by positivity)) hNA_lo
        have hNA_rpos : (0 : ℝ) < (D.NA h s (π h s) : ℝ) := by
          have hpos : 0 < (D.LA : ℝ) / (32 * Real.exp 1 * (A : ℝ)) * (dNuHat s + etaA) := by positivity
          linarith only [hpos, hNA_ge]
        have hdiv : 1 / (D.NA h s (π h s) : ℝ) ≤
            (32 * Real.exp 1 * (A : ℝ) / (D.LA : ℝ)) / (dNuHat s + etaA) := by
          rw [div_le_div_iff₀ hNA_rpos hd_pos]
          have hmul := mul_le_mul_of_nonneg_left hNA_ge
            (show 0 ≤ 32 * Real.exp 1 * (A : ℝ) / (D.LA : ℝ) by positivity)
          have hcancel : (32 * Real.exp 1 * (A : ℝ) / (D.LA : ℝ)) *
              ((D.LA : ℝ) / (32 * Real.exp 1 * (A : ℝ)) * (dNuHat s + etaA)) =
              dNuHat s + etaA := by field_simp
          linarith only [hmul, hcancel]
        calc occState D.s1 D.PhatA D.KA π h s / (D.NA h s (π h s) : ℝ)
            = occState D.s1 D.PhatA D.KA π h s * (1 / (D.NA h s (π h s) : ℝ)) := by ring
          _ ≤ occState D.s1 D.PhatA D.KA π h s *
                ((32 * Real.exp 1 * (A : ℝ) / (D.LA : ℝ)) / (dNuHat s + etaA)) :=
              mul_le_mul_of_nonneg_left hdiv hocc_nn
          _ = (32 * Real.exp 1 * (A : ℝ) / (D.LA : ℝ)) *
                (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) := by ring
      · exact mul_nonneg (by positivity) (div_nonneg hocc_nn (le_of_lt hd_pos))
    calc ∑ s ∈ Finset.univ.filter isSI,
          (if (s, π h s) ∈ D.KA h then
            occState D.s1 D.PhatA D.KA π h s / (D.NA h s (π h s) : ℝ) else 0)
        ≤ ∑ s ∈ Finset.univ.filter isSI,
            (32 * Real.exp 1 * (A : ℝ) / (D.LA : ℝ)) *
              (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ s : Fin S,
            (32 * Real.exp 1 * (A : ℝ) / (D.LA : ℝ)) *
              (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) := by
          apply Finset.sum_le_univ_sum_of_nonneg; intro s
          have : 0 < dNuHat s + etaA := by linarith only [hdNuHat_nn s, hetaA_pos]
          exact mul_nonneg (by positivity)
            (div_nonneg (occState_nonneg D.s1 D.hPhat π h s) (le_of_lt this))
      _ = (32 * Real.exp 1 * (A : ℝ) / (D.LA : ℝ)) *
            ∑ s : Fin S, occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA) := by
          rw [← Finset.mul_sum]
      _ ≤ (32 * Real.exp 1 * (A : ℝ) / (D.LA : ℝ)) * (2 * (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hgopt (by positivity)
      _ = 64 * Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) := by ring
  have h_SII : (∑ s ∈ Finset.univ.filter (fun s => ¬ isSI s),
      if (s, π h s) ∈ D.KA h then
        occState D.s1 D.PhatA D.KA π h s / (D.NA h s (π h s) : ℝ) else 0) ≤
      (1 / (H : ℝ)) * Phi + Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) := by
    generalize hM_II : (12 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) * Phi +
      (32 * Real.exp 1 + 64) * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ)) = M_II
    have hM_II_nn : 0 ≤ M_II := by rw [← hM_II]; positivity
    have hNA_min_rpos : (0 : ℝ) < (NA_min H S D.iota : ℝ) := by
      have : 0 < NA_min H S D.iota := by
        unfold NA_min; have := D.hH; have := D.hS; have := D.hiota; positivity
      exact_mod_cast this
    have hterm : ∀ s ∈ Finset.univ.filter (fun s => ¬ isSI s),
        (if (s, π h s) ∈ D.KA h then
          occState D.s1 D.PhatA D.KA π h s / (D.NA h s (π h s) : ℝ) else 0) ≤
        (M_II / (NA_min H S D.iota : ℝ)) *
          (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) := by
      intro s hs
      have hnotSI : ¬ isSI s := (Finset.mem_filter.mp hs).2
      have hd_pos : 0 < dNuHat s + etaA := by linarith only [hdNuHat_nn s, hetaA_pos]
      have hocc_nn : 0 ≤ occState D.s1 D.PhatA D.KA π h s := occState_nonneg D.s1 D.hPhat π h s
      have hd_le_M : dNuHat s + etaA ≤ M_II := by
        rw [← hM_II]
        by_cases hcase : dNuHat s < etaA
        · have h1 : dNuHat s + etaA ≤ 2 * etaA := by linarith only [hcase]
          have h2 : 2 * etaA = 64 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by rw [← hetaA]; ring
          have h3 : 0 ≤ 12 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) * Phi := by positivity
          have h4 : 0 ≤ 32 * Real.exp 1 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by positivity
          have h5 : (32 * Real.exp 1 + 64) * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) =
              32 * Real.exp 1 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) +
              64 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by ring
          linarith only [h1, h2, h3, h4, h5]
        · push_neg at hcase
          have hlt : dNuTrue s < 6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) * Phi + etaA := by
            by_contra hge; push_neg at hge; exact hnotSI ⟨hge, hcase⟩
          have h1 := hA1' s
          have h2 : Real.exp 1 * dNuTrue s ≤
              6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) * Phi +
              Real.exp 1 * etaA := by
            have := mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt he_pos)
            linarith only [this]
          have h3 : Real.exp 1 * etaA + etaA ≤
              (32 * Real.exp 1 + 64) * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
            have ha : Real.exp 1 * etaA + etaA =
                (32 * Real.exp 1 + 32) * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by rw [← hetaA]; ring
            have hb : 0 ≤ 32 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by positivity
            have hc : (32 * Real.exp 1 + 64) * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) =
                (32 * Real.exp 1 + 32) * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) +
                32 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by ring
            linarith only [ha, hb, hc]
          linarith only [h1, h2, h3]
      split_ifs with hmem
      · have hNA_ge : (NA_min H S D.iota : ℝ) ≤ (D.NA h s (π h s) : ℝ) := by
          exact_mod_cast (D.hKA_def h hh s (π h s)).mp hmem
        have hdiv1 : occState D.s1 D.PhatA D.KA π h s / (D.NA h s (π h s) : ℝ) ≤
            occState D.s1 D.PhatA D.KA π h s / (NA_min H S D.iota : ℝ) :=
          div_le_div_of_nonneg_left hocc_nn hNA_min_rpos hNA_ge
        have hdiv2 : occState D.s1 D.PhatA D.KA π h s / (NA_min H S D.iota : ℝ) ≤
            (M_II / (NA_min H S D.iota : ℝ)) *
              (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) := by
          have hrew : occState D.s1 D.PhatA D.KA π h s / (NA_min H S D.iota : ℝ) =
              ((dNuHat s + etaA) / (NA_min H S D.iota : ℝ)) *
                (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) := by field_simp
          rw [hrew]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hd_le_M (le_of_lt hNA_min_rpos))
            (div_nonneg hocc_nn (le_of_lt hd_pos))
        exact le_trans hdiv1 hdiv2
      · exact mul_nonneg (by positivity) (div_nonneg hocc_nn (le_of_lt hd_pos))
    have hsum_le : (∑ s ∈ Finset.univ.filter (fun s => ¬ isSI s),
        if (s, π h s) ∈ D.KA h then
          occState D.s1 D.PhatA D.KA π h s / (D.NA h s (π h s) : ℝ) else 0) ≤
        (M_II / (NA_min H S D.iota : ℝ)) * (2 * (S : ℝ)) := by
      calc _ ≤ ∑ s ∈ Finset.univ.filter (fun s => ¬ isSI s),
            (M_II / (NA_min H S D.iota : ℝ)) *
              (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ s : Fin S,
            (M_II / (NA_min H S D.iota : ℝ)) *
              (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) := by
            apply Finset.sum_le_univ_sum_of_nonneg; intro s
            have : 0 < dNuHat s + etaA := by linarith only [hdNuHat_nn s, hetaA_pos]
            exact mul_nonneg (by positivity)
              (div_nonneg (occState_nonneg D.s1 D.hPhat π h s) (le_of_lt this))
        _ = (M_II / (NA_min H S D.iota : ℝ)) *
              ∑ s : Fin S, occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA) := by
            rw [← Finset.mul_sum]
        _ ≤ (M_II / (NA_min H S D.iota : ℝ)) * (2 * (S : ℝ)) :=
            mul_le_mul_of_nonneg_left hgopt (by positivity)
    have hNA_exp := (NA_min_exp_bounds H S D.iota).1
    have hden_pos : 0 < 24 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (D.iota : ℝ) := by positivity
    have hstep_div : (M_II / (NA_min H S D.iota : ℝ)) * (2 * (S : ℝ)) ≤
        (M_II / (24 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (D.iota : ℝ))) * (2 * (S : ℝ)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hM_II_nn hden_pos hNA_exp) (by positivity)
    have hsimp : (M_II / (24 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (D.iota : ℝ))) *
        (2 * (S : ℝ)) =
        (1 / (H : ℝ)) * Phi +
        ((32 * Real.exp 1 + 64) / (12 * Real.exp 1 ^ 2)) *
          ((A : ℝ) / ((H : ℝ) ^ 2 * (S : ℝ) * (D.LA : ℝ))) := by
      rw [← hM_II]; field_simp; ring
    have hconst : (32 * Real.exp 1 + 64) / (12 * Real.exp 1 ^ 2) ≤ Real.exp 1 := by
      rw [div_le_iff₀ (by positivity)]
      have he1 := exp_one_gt_2718
      have he2 := exp_one_lt_2719
      have he2_ge : 7.38 ≤ Real.exp 1 ^ 2 := by nlinarith only [he1]
      nlinarith only [he1, he2, he2_ge]
    have hHS_ge : (1 : ℝ) ≤ (H : ℝ) ^ 2 * (S : ℝ) ^ 2 := by
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by have := D.hH; omega : 1 ≤ H)
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by have := D.hS; omega : 1 ≤ S)
      have hH2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH1]
      have hS2 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith only [hS1]
      nlinarith only [hH2, hS2]
    have hterm2 : ((32 * Real.exp 1 + 64) / (12 * Real.exp 1 ^ 2)) *
        ((A : ℝ) / ((H : ℝ) ^ 2 * (S : ℝ) * (D.LA : ℝ))) ≤
        Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) := by
      calc _ ≤ Real.exp 1 * ((A : ℝ) / ((H : ℝ) ^ 2 * (S : ℝ) * (D.LA : ℝ))) :=
            mul_le_mul_of_nonneg_right hconst (by positivity)
        _ ≤ Real.exp 1 * ((S : ℝ) * (A : ℝ) / (D.LA : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt he_pos)
            rw [div_le_div_iff₀ (by positivity) hLA_pos]
            have hnn : 0 ≤ (A : ℝ) * (D.LA : ℝ) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hHS_ge hnn
            have hrw1 : (A : ℝ) * (D.LA : ℝ) * ((H : ℝ) ^ 2 * (S : ℝ) ^ 2) =
                (S : ℝ) * (A : ℝ) * ((H : ℝ) ^ 2 * (S : ℝ) * (D.LA : ℝ)) := by ring
            linarith only [hmul, hrw1]
        _ = Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) := by ring
    linarith only [hsum_le, hstep_div, hsimp, hterm2]
  have h65 : 64 * Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) +
      Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) =
      65 * Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) := by ring
  linarith only [h_SI, h_SII, h65]

-- Lemma 8 Part 1: Induction on len <= H - 1 giving uniform bound on Phase A inverse-count potential.
theorem lemma8_1_phaseA_potential {H S A : ℕ} (D : PhaseAData H S A) :
    (∀ (len : ℕ), len ≤ H - 1 → ∀ π, InSurvSet D.As π →
      invCountPot D.s1 D.PhatA D.KA D.NA π len ≤
        65 * Real.exp 1 ^ 2 * (len : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ)) ∧
    (∀ π, InSurvSet D.As π →
      invCountPot D.s1 D.PhatA D.KA D.NA π (H - 1) ≤
        260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by have := D.hH; omega : 0 < H)
  have hLA_pos : (0 : ℝ) < (D.LA : ℝ) := by exact_mod_cast D.hLA_pos
  have hKm_pos : (0 : ℝ) < (D.Km : ℝ) := by exact_mod_cast D.hKm_pos
  let PhiBar : ℕ → ℝ := fun len =>
    65 * Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) *
      ∑ j ∈ Finset.range len, (1 + 1 / (H : ℝ)) ^ j
  have hPhiBar_nn : ∀ len, 0 ≤ PhiBar len := fun len => by
    dsimp only [PhiBar]
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun j _ => by positivity
  have hPhiBar_step : ∀ len,
      (1 + 1 / (H : ℝ)) * PhiBar len + 65 * Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) =
      PhiBar (len + 1) := by
    intro len
    dsimp only [PhiBar]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    ring
  have hind : ∀ len, len ≤ H - 1 → ∀ π, InSurvSet D.As π →
      invCountPot D.s1 D.PhatA D.KA D.NA π len ≤ PhiBar len := by
    intro len
    induction len with
    | zero =>
      intro _ π _
      rw [invCountPot_zero]
      simp [PhiBar]
    | succ len ih =>
      intro hlen π hπ
      have hlenH : len < H := by omega
      have hlenH1 : len + 1 < H := by omega
      set h : Fin H := ⟨len, hlenH⟩
      have hih : ∀ σ, InSurvSet D.As σ → invCountPot D.s1 D.PhatA D.KA D.NA σ len ≤ PhiBar len :=
        ih (by omega)
      have hsplit_pot : invCountPot D.s1 D.PhatA D.KA D.NA π (len + 1) =
          invCountPot D.s1 D.PhatA D.KA D.NA π len +
          ∑ s : Fin S,
            if (s, π h s) ∈ D.KA h then
              occState D.s1 D.PhatA D.KA π h s / (D.NA h s (π h s) : ℝ)
            else 0 := by
        unfold invCountPot
        rw [Finset.sum_range_succ, dif_pos hlenH]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [h]
        rw [Finset.sum_eq_single (π ⟨len, hlenH⟩ s)]
        · simp [occSA]
        · intro a _ hne
          by_cases hm : (s, a) ∈ D.KA ⟨len, hlenH⟩
          · rw [if_pos hm]; simp [occSA, Ne.symm hne]
          · rw [if_neg hm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsplit_pot]
      have hstep := lemma8_1_stage_step D h hlenH1 π hπ (PhiBar len) (hPhiBar_nn len)
        (fun s => phaseA_A1 D h hlenH1 (PhiBar len) hih s)
      have hprev := hih π hπ
      have htot : invCountPot D.s1 D.PhatA D.KA D.NA π len +
          (∑ s : Fin S,
            if (s, π h s) ∈ D.KA h then
              occState D.s1 D.PhatA D.KA π h s / (D.NA h s (π h s) : ℝ) else 0) ≤
          (1 + 1 / (H : ℝ)) * PhiBar len + 65 * Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) := by
        linarith only [hprev, hstep]
      rw [hPhiBar_step len] at htot
      exact htot
  have hPhiBar_le : ∀ len, len ≤ H - 1 →
      PhiBar len ≤ 65 * Real.exp 1 ^ 2 * (len : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) := by
    intro len hlen
    dsimp only [PhiBar]
    have hsum_le : ∑ j ∈ Finset.range len, (1 + 1 / (H : ℝ)) ^ j ≤ (len : ℝ) * Real.exp 1 := by
      calc ∑ j ∈ Finset.range len, (1 + 1 / (H : ℝ)) ^ j
          ≤ ∑ _j ∈ Finset.range len, Real.exp 1 := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjH : j ≤ H := by have := Finset.mem_range.mp hj; omega
            have h1 : (1 + 1 / (H : ℝ)) ^ j ≤ (1 + 1 / (H : ℝ)) ^ H :=
              pow_le_pow_right₀ (by
                have : 0 ≤ 1 / (H : ℝ) := by positivity
                linarith) hjH
            exact le_trans h1 (one_add_div_pow_le_exp (c := 1) (by norm_num) (by have := D.hH; omega))
        _ = (len : ℝ) * Real.exp 1 := by simp
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (show 0 ≤ 65 * Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) by positivity)
    have hrw : 65 * Real.exp 1 * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) * ((len : ℝ) * Real.exp 1) =
        65 * Real.exp 1 ^ 2 * (len : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) := by ring
    linarith only [hmul, hrw]
  have hpart1 : ∀ len, len ≤ H - 1 → ∀ π, InSurvSet D.As π →
      invCountPot D.s1 D.PhatA D.KA D.NA π len ≤
        65 * Real.exp 1 ^ 2 * (len : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) :=
    fun len hlen π hπ => le_trans (hind len hlen π hπ) (hPhiBar_le len hlen)
  refine ⟨hpart1, fun π hπ => ?_⟩
  have h1 := hpart1 (H - 1) (le_refl _) π hπ
  have hHm1 : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
  have h2 : 65 * Real.exp 1 ^ 2 * ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) ≤
      65 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hLA_pos)
    have hmul := mul_le_mul_of_nonneg_right hHm1
      (show 0 ≤ 65 * Real.exp 1 ^ 2 * (S : ℝ) * (A : ℝ) by positivity)
    linarith only [hmul]
  have h3 : 65 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) ≤
      260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) := by
    have hdiv_inv : 1 / (D.LA : ℝ) ≤ 4 * (H : ℝ) / (D.Km : ℝ) := by
      rw [div_le_div_iff₀ hLA_pos hKm_pos]
      have := (div_le_iff₀ (show (0 : ℝ) < 4 * (H : ℝ) by positivity)).mp D.hLA_ge
      linarith only [this]
    have hrew1 : 65 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) =
        (65 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ)) * (1 / (D.LA : ℝ)) := by ring
    have hrew2 : 260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) =
        (65 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ)) * (4 * (H : ℝ) / (D.Km : ℝ)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left hdiv_inv (by positivity)
  linarith only [h1, h2, h3]

-- Helper for Lemma 8.2 single stage escape bound (opaque C0, dNuHat, dNuTrue).
lemma lemma8_2_stage_escape {H S A : ℕ} (D : PhaseAData H S A) (h : Fin H) (hh : h.val + 1 < H)
    (π : Policy H S A) (hπ : InSurvSet D.As π)
    (hpart1 : ∀ len, len ≤ H - 1 → ∀ σ, InSurvSet D.As σ →
      invCountPot D.s1 D.PhatA D.KA D.NA σ len ≤
        65 * Real.exp 1 ^ 2 * (len : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ)) :
    (∑ s : Fin S, ∑ a : Fin A,
      if (s, a) ∉ D.KA h then occSA D.s1 D.P D.KA π h s a else 0) ≤
    (2 * Real.exp 1 * (300 * Real.exp 1 ^ 3 + 390 * Real.exp 1 ^ 4 + 32) + 195 * Real.exp 1 ^ 3) *
      (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
  have hP_K : ValidKernel D.P D.KA := fun t x b _ => D.hP_full t x b (Finset.mem_univ _)
  have hLA_pos : (0 : ℝ) < (D.LA : ℝ) := by exact_mod_cast D.hLA_pos
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by have := D.hH; omega : 1 ≤ H)
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by have := D.hS; omega : 1 ≤ S)
  have hpsi_H : ∀ σ, InSurvSet D.As σ →
      invCountPot D.s1 D.PhatA D.KA D.NA σ h.val ≤
        65 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ) := by
    intro σ hσ
    have h1 := hpart1 h.val (by omega) σ hσ
    have ht_le_H : (h.val : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_of_lt h.isLt
    have hmul := mul_le_mul_of_nonneg_right ht_le_H
      (show 0 ≤ 65 * Real.exp 1 ^ 2 * (S : ℝ) * (A : ℝ) by positivity)
    exact le_trans h1 (div_le_div_of_nonneg_right (by linarith only [hmul]) (le_of_lt hLA_pos))
  have hA1_all : ∀ s,
      ((D.nu h).map (fun e => e.2 * occState D.s1 D.PhatA D.KA e.1 h s)).sum ≤
      Real.exp 1 * ((D.nu h).map (fun e => e.2 * occState D.s1 D.P D.KA e.1 h s)).sum +
      6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
        (65 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ)) :=
    fun s => phaseA_A1 D h hh _ hpsi_H s
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by have := D.hA; omega : 0 < A)
  have hiota_pos : (0 : ℝ) < (D.iota : ℝ) := by exact_mod_cast (by have := D.hiota; omega : 0 < D.iota)
  generalize hC0 : (300 * Real.exp 1 ^ 3 + 390 * Real.exp 1 ^ 4 + 32 : ℝ) = C0
  have hC0_nn : 0 ≤ C0 := by rw [← hC0]; positivity
  generalize hetaA : (32 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ)) = etaA
  have hetaA_pos : 0 < etaA := by rw [← hetaA]; positivity
  generalize hdHat : (fun s : Fin S =>
    ((D.nu h).map (fun e => e.2 * occState D.s1 D.PhatA D.KA e.1 h s)).sum) = dNuHat
  generalize hdTrue : (fun s : Fin S =>
    ((D.nu h).map (fun e => e.2 * occState D.s1 D.P D.KA e.1 h s)).sum) = dNuTrue
  have hdNuHat_nn : ∀ s, 0 ≤ dNuHat s := fun s => by
    rw [← hdHat]; apply List.sum_nonneg; intro x hx
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    exact mul_nonneg (le_of_lt (D.hnu_mem h hh e he).2) (occState_nonneg D.s1 D.hPhat e.1 h s)
  have hgopt : ∑ s : Fin S, occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA) ≤ 2 * (S : ℝ) := by
    rw [← hdHat, ← hetaA]; exact D.hnu_gopt h hh π hπ
  have hBh : (∑ s : Fin S, ∑ a : Fin A,
      if (s, a) ∉ D.KA h then occSA D.s1 D.PhatA D.KA π h s a else 0) ≤
      2 * C0 * (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
    have hcoll : (∑ s : Fin S, ∑ a : Fin A,
        if (s, a) ∉ D.KA h then occSA D.s1 D.PhatA D.KA π h s a else 0) =
        ∑ s : Fin S, if (s, π h s) ∉ D.KA h then occState D.s1 D.PhatA D.KA π h s else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single (π h s)]
      · simp [occSA]
      · intro a _ hne
        by_cases hm : (s, a) ∉ D.KA h
        · rw [if_pos hm]; simp [occSA, Ne.symm hne]
        · rw [if_neg hm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hcoll]
    have hterm : ∀ s : Fin S,
        (if (s, π h s) ∉ D.KA h then occState D.s1 D.PhatA D.KA π h s else 0) ≤
        (C0 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ)) *
          (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) := by
      intro s
      have hd_pos : 0 < dNuHat s + etaA := by linarith only [hdNuHat_nn s, hetaA_pos]
      have hocc_nn : 0 ≤ occState D.s1 D.PhatA D.KA π h s := occState_nonneg D.s1 D.hPhat π h s
      by_cases hnotmem : (s, π h s) ∉ D.KA h
      · rw [if_pos hnotmem]
        have hNA_lt : D.NA h s (π h s) < NA_min H S D.iota := by
          by_contra hge; push_neg at hge; exact hnotmem ((D.hKA_def h hh s (π h s)).mpr hge)
        have h8_le : 8 * D.iota ≤ NA_min H S D.iota := by
          unfold NA_min
          have hH2 : 4 ≤ H ^ 2 := by have := D.hH; nlinarith only [this]
          have hS2 : 4 ≤ S ^ 2 := by have := D.hS; nlinarith only [this]
          have hHS : 16 ≤ H ^ 2 * S ^ 2 := by nlinarith only [hH2, hS2]
          nlinarith only [hHS]
        have hhi : (D.LA : ℝ) / (4 * (A : ℝ)) * dNuTrue s ≤
            2 * (D.NA h s (π h s) : ℝ) + 8 * (D.iota : ℝ) := by
          have := D.hNA_count_hi h hh s (π h s) (hπ h s)
          dsimp only at this
          have hds := congrFun hdTrue s
          rw [hds] at this
          exact this
        have hNA_3 : 2 * (D.NA h s (π h s) : ℝ) + 8 * (D.iota : ℝ) ≤
            3 * (NA_min H S D.iota : ℝ) := by
          have h1 : (D.NA h s (π h s) : ℝ) ≤ (NA_min H S D.iota : ℝ) := by
            exact_mod_cast le_of_lt hNA_lt
          have h2 : 8 * (D.iota : ℝ) ≤ (NA_min H S D.iota : ℝ) := by exact_mod_cast h8_le
          linarith only [h1, h2]
        have hNA_exp := (NA_min_exp_bounds H S D.iota).2
        have hdTrue_le : dNuTrue s ≤
            300 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
          have h1 : (D.LA : ℝ) / (4 * (A : ℝ)) * dNuTrue s ≤
              75 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (D.iota : ℝ) := by
            linarith only [hhi, hNA_3, hNA_exp]
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (A : ℝ) / (D.LA : ℝ) by positivity)
          have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by have := D.hA; omega : 0 < A)
          have hcancel : 4 * (A : ℝ) / (D.LA : ℝ) * ((D.LA : ℝ) / (4 * (A : ℝ)) * dNuTrue s) =
              dNuTrue s := by field_simp
          have hrhs : 4 * (A : ℝ) / (D.LA : ℝ) *
              (75 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (D.iota : ℝ)) =
              300 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
            ring
          linarith only [h2, hcancel, hrhs]
        have hA1s : dNuHat s ≤ Real.exp 1 * dNuTrue s +
            6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
              (65 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ)) := by
          rw [← hdHat, ← hdTrue]; exact hA1_all s
        have hdHat_le : dNuHat s + etaA ≤
            C0 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
          have h1 : Real.exp 1 * dNuTrue s ≤
              300 * Real.exp 1 ^ 3 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
            have := mul_le_mul_of_nonneg_left hdTrue_le (le_of_lt (Real.exp_pos 1))
            have hrw : Real.exp 1 *
                (300 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ)) =
                300 * Real.exp 1 ^ 3 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
              ring
            linarith only [this, hrw]
          have h2 : 6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
              (65 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ)) =
              390 * Real.exp 1 ^ 4 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
            ring
          have h3 : etaA ≤ 32 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
            rw [← hetaA]
            apply div_le_div_of_nonneg_right _ (le_of_lt hLA_pos)
            have hH2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH1]
            have hS2 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith only [hS1]
            have hHS2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 * (S : ℝ) ^ 2 := by nlinarith only [hH2, hS2]
            have hmul := mul_le_mul_of_nonneg_right hHS2
              (show 0 ≤ 32 * (A : ℝ) * (D.iota : ℝ) by positivity)
            have hrw : (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (32 * (A : ℝ) * (D.iota : ℝ)) =
                32 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) := by ring
            linarith only [hmul, hrw]
          have hC0_rw : C0 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) =
              300 * Real.exp 1 ^ 3 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) +
              390 * Real.exp 1 ^ 4 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) +
              32 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
            rw [← hC0]; ring
          linarith only [hA1s, h1, h2, h3, hC0_rw]
        have hrew : occState D.s1 D.PhatA D.KA π h s =
            (dNuHat s + etaA) * (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) := by
          have hne := ne_of_gt hd_pos
          field_simp
        calc occState D.s1 D.PhatA D.KA π h s
            = (dNuHat s + etaA) * (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) := hrew
          _ ≤ (C0 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ)) *
                (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) :=
              mul_le_mul_of_nonneg_right hdHat_le (div_nonneg hocc_nn (le_of_lt hd_pos))
      · rw [if_neg hnotmem]
        exact mul_nonneg (by positivity) (div_nonneg hocc_nn (le_of_lt hd_pos))
    calc (∑ s : Fin S, if (s, π h s) ∉ D.KA h then occState D.s1 D.PhatA D.KA π h s else 0)
        ≤ ∑ s : Fin S,
            (C0 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ)) *
              (occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA)) :=
          Finset.sum_le_sum fun s _ => hterm s
      _ = (C0 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ)) *
            ∑ s : Fin S, occState D.s1 D.PhatA D.KA π h s / (dNuHat s + etaA) := by
          rw [← Finset.mul_sum]
      _ ≤ (C0 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ)) * (2 * (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hgopt (by positivity)
      _ = 2 * C0 * (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by ring
  have htr := transfer_single_stage_indicator D.hH D.s1 hP_K D.hPhat D.NA
    (Nat.cast_nonneg D.iota) D.hker_P h (fun s a => if (s, a) ∉ D.KA h then 1 else 0)
    (fun s a => by dsimp only; split_ifs <;> norm_num)
    (fun s a => by dsimp only; split_ifs <;> norm_num) π
  have hsimp_ind : ∀ Q : Fin H → Fin S → Fin A → Fin S → ℝ,
      (∑ s : Fin S, ∑ a : Fin A, occSA D.s1 Q D.KA π h s a *
        (if (s, a) ∉ D.KA h then (1 : ℝ) else 0)) =
      ∑ s : Fin S, ∑ a : Fin A, if (s, a) ∉ D.KA h then occSA D.s1 Q D.KA π h s a else 0 := by
    intro Q
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [hsimp_ind D.P, hsimp_ind D.PhatA] at htr
  have hterm1 : Real.exp 1 *
      (∑ s : Fin S, ∑ a : Fin A, if (s, a) ∉ D.KA h then occSA D.s1 D.PhatA D.KA π h s a else 0) ≤
      2 * Real.exp 1 * C0 * (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
    have := mul_le_mul_of_nonneg_left hBh (le_of_lt (Real.exp_pos 1))
    have hrw : Real.exp 1 *
        (2 * C0 * (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ)) =
        2 * Real.exp 1 * C0 * (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
      ring
    linarith only [this, hrw]
  have hterm2 : 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
      invCountPot D.s1 D.PhatA D.KA D.NA π h.val ≤
      195 * Real.exp 1 ^ 3 * (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (hpsi_H π hπ)
      (show 0 ≤ 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) by positivity)
    have h2 : 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
        (65 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.LA : ℝ)) =
        195 * Real.exp 1 ^ 3 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
      ring
    have h3 : 195 * Real.exp 1 ^ 3 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) ≤
        195 * Real.exp 1 ^ 3 * (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hLA_pos)
      have hmul := mul_le_mul_of_nonneg_right hS1
        (show 0 ≤ 195 * Real.exp 1 ^ 3 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) by positivity)
      linarith only [hmul]
    linarith only [h1, h2, h3]
  have hrw : (2 * Real.exp 1 * C0 + 195 * Real.exp 1 ^ 3) *
      (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) =
      2 * Real.exp 1 * C0 * (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) +
      195 * Real.exp 1 ^ 3 * (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
    ring
  linarith only [htr, hterm1, hterm2, hrw]

-- Lemma 8 Part 2: Phase A absorbing escape probability bound.
theorem lemma8_2_phaseA_escape {H S A : ℕ} (D : PhaseAData H S A)
    (π : Policy H S A) (hπ : InSurvSet D.As π) :
    (∑ t ∈ Finset.range (H - 1),
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if (s, a) ∉ D.KA ⟨t, ht⟩ then occSA D.s1 D.P D.KA π ⟨t, ht⟩ s a else 0
      else 0) ≤
    620000 * (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by have := D.hH; omega : 0 < H)
  have hLA_pos : (0 : ℝ) < (D.LA : ℝ) := by exact_mod_cast D.hLA_pos
  have hKm_pos : (0 : ℝ) < (D.Km : ℝ) := by exact_mod_cast D.hKm_pos
  have hpart1 := (lemma8_1_phaseA_potential D).1
  set C0 : ℝ := 300 * Real.exp 1 ^ 3 + 390 * Real.exp 1 ^ 4 + 32
  have hstage : ∀ t ∈ Finset.range (H - 1),
      (if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if (s, a) ∉ D.KA ⟨t, ht⟩ then occSA D.s1 D.P D.KA π ⟨t, ht⟩ s a else 0
      else 0) ≤
      (2 * Real.exp 1 * C0 + 195 * Real.exp 1 ^ 3) *
        (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
    intro t ht
    have ht1 : t < H - 1 := Finset.mem_range.mp ht
    have htH : t < H := by omega
    rw [dif_pos htH]
    exact lemma8_2_stage_escape D ⟨t, htH⟩ (by dsimp only; omega) π hπ hpart1
  have hsum : (∑ t ∈ Finset.range (H - 1),
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if (s, a) ∉ D.KA ⟨t, ht⟩ then occSA D.s1 D.P D.KA π ⟨t, ht⟩ s a else 0
      else 0) ≤
      (2 * Real.exp 1 * C0 + 195 * Real.exp 1 ^ 3) *
        (H : ℝ) ^ 3 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by
    calc _ ≤ ∑ _t ∈ Finset.range (H - 1),
          (2 * Real.exp 1 * C0 + 195 * Real.exp 1 ^ 3) *
            (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) :=
          Finset.sum_le_sum hstage
      _ = ((H - 1 : ℕ) : ℝ) *
            ((2 * Real.exp 1 * C0 + 195 * Real.exp 1 ^ 3) *
              (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ)) := by simp
      _ ≤ (H : ℝ) *
            ((2 * Real.exp 1 * C0 + 195 * Real.exp 1 ^ 3) *
              (H : ℝ) ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ)) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1) (by positivity)
      _ = (2 * Real.exp 1 * C0 + 195 * Real.exp 1 ^ 3) *
            (H : ℝ) ^ 3 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) := by ring
  have hdiv_inv : 1 / (D.LA : ℝ) ≤ 4 * (H : ℝ) / (D.Km : ℝ) := by
    rw [div_le_div_iff₀ hLA_pos hKm_pos]
    have := (div_le_iff₀ (show (0 : ℝ) < 4 * (H : ℝ) by positivity)).mp D.hLA_ge
    linarith only [this]
  have hconst_num : 4 * (2 * Real.exp 1 * C0 + 195 * Real.exp 1 ^ 3) ≤ (620000 : ℝ) := by
    have he1 := exp_one_gt_2718
    have he2 := exp_one_lt_2719
    have he2_lt : Real.exp 1 ^ 2 < 7.393 := by nlinarith only [he1, he2]
    have he3_lt : Real.exp 1 ^ 3 < 20.102 := by nlinarith only [he1, he2, he2_lt]
    have he4_lt : Real.exp 1 ^ 4 < 54.658 := by nlinarith only [he1, he2, he3_lt]
    have hC0_lt : C0 < 27380 := by dsimp only [C0]; linarith only [he3_lt, he4_lt]
    nlinarith only [he1, he2, he3_lt, hC0_lt]
  calc _ ≤ (2 * Real.exp 1 * C0 + 195 * Real.exp 1 ^ 3) *
        (H : ℝ) ^ 3 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) * (1 / (D.LA : ℝ)) := by
        linarith only [hsum, show (2 * Real.exp 1 * C0 + 195 * Real.exp 1 ^ 3) *
            (H : ℝ) ^ 3 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.LA : ℝ) =
            (2 * Real.exp 1 * C0 + 195 * Real.exp 1 ^ 3) *
            (H : ℝ) ^ 3 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) * (1 / (D.LA : ℝ)) by ring]
    _ ≤ (2 * Real.exp 1 * C0 + 195 * Real.exp 1 ^ 3) *
        (H : ℝ) ^ 3 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) * (4 * (H : ℝ) / (D.Km : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv_inv (by positivity)
    _ = (4 * (2 * Real.exp 1 * C0 + 195 * Real.exp 1 ^ 3)) *
        ((H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) := by ring
    _ ≤ 620000 * ((H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) :=
        mul_le_mul_of_nonneg_right hconst_num (by positivity)
    _ = 620000 * (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) := by ring

-- ############################################################################
-- Module: S06_PhaseB_Elim
-- ############################################################################

-- ============================================================================
-- Section 1: Fixed-Iteration Regularized Newton (SqrtUpper) and Lemma 9a
-- ============================================================================

noncomputable def newtonGam : ℝ := 1025 / 1024

noncomputable def sqrtUpperLoop (Xtilde y : ℝ) : ℕ → ℝ × ℕ
  | 0 => (y, 0)
  | t + 1 =>
    let (yf, ops) := sqrtUpperLoop Xtilde ((y + Xtilde / y) / 2) t
    (yf, ops + 3)

noncomputable def sqrtUpperWork (X eps : ℝ) (TN : ℕ) : ℝ × ℕ :=
  let Xtilde := X + eps * eps
  let y0 := max 1 Xtilde
  let (yT, ops) := sqrtUpperLoop Xtilde y0 TN
  (yT, ops + 4)

lemma sqrtUpperLoop_spec {Xtilde : ℝ} (hXt : 0 < Xtilde) :
    ∀ (t : ℕ) (y : ℝ), Real.sqrt Xtilde ≤ y →
      let res := sqrtUpperLoop Xtilde y t
      Real.sqrt Xtilde ≤ res.1 ∧
      res.1 - Real.sqrt Xtilde ≤ (y - Real.sqrt Xtilde) / (2 : ℝ) ^ t ∧
      res.2 = 3 * t := by
  intro t
  induction t with
  | zero =>
    intro y hy
    simp [sqrtUpperLoop, hy]
  | succ t' ih =>
    intro y hy
    have hsq_pos : 0 < Real.sqrt Xtilde := Real.sqrt_pos.mpr hXt
    have hy_pos : 0 < y := lt_of_lt_of_le hsq_pos hy
    have hsq2 : (Real.sqrt Xtilde) ^ 2 = Xtilde := Real.sq_sqrt (le_of_lt hXt)
    set y1 := (y + Xtilde / y) / 2
    have hdiff : y1 - Real.sqrt Xtilde = (y - Real.sqrt Xtilde) ^ 2 / (2 * y) := by
      dsimp only [y1]
      have hne : y ≠ 0 := ne_of_gt hy_pos
      field_simp [hne]
      nlinarith only [hsq2]
    have hy1_ge : Real.sqrt Xtilde ≤ y1 := by
      have hnn : 0 ≤ (y - Real.sqrt Xtilde) ^ 2 / (2 * y) := by positivity
      linarith only [hdiff, hnn]
    have hhalf : y1 - Real.sqrt Xtilde ≤ (y - Real.sqrt Xtilde) / 2 := by
      rw [hdiff]
      have hfrac : (y - Real.sqrt Xtilde) / y ≤ 1 := (div_le_one hy_pos).mpr (by linarith only [hsq_pos])
      have hrew : (y - Real.sqrt Xtilde) ^ 2 / (2 * y) =
          ((y - Real.sqrt Xtilde) / 2) * ((y - Real.sqrt Xtilde) / y) := by ring
      rw [hrew]
      have hnn : 0 ≤ (y - Real.sqrt Xtilde) / 2 := by linarith only [hy]
      nlinarith only [hfrac, hnn]
    obtain ⟨h1, h2, h3⟩ := ih y1 hy1_ge
    dsimp only [y1] at h3
    simp only [sqrtUpperLoop]
    refine ⟨h1, ?_, by omega⟩
    have hdiv : (y1 - Real.sqrt Xtilde) / (2 : ℝ) ^ t' ≤ ((y - Real.sqrt Xtilde) / 2) / (2 : ℝ) ^ t' :=
      div_le_div_of_nonneg_right hhalf (by positivity)
    have hpow : ((y - Real.sqrt Xtilde) / 2) / (2 : ℝ) ^ t' =
        (y - Real.sqrt Xtilde) / (2 : ℝ) ^ (t' + 1) := by
      rw [pow_succ]; ring
    linarith only [h2, hdiv, hpow]

-- Helper: every intermediate iterate stays >= sqrt(Xtilde) >= eps > 0 (no division by zero).
lemma sqrtUpperLoop_iter_ge {Xtilde : ℝ} (hXt : 0 < Xtilde) :
    ∀ (t : ℕ) (y : ℝ), Real.sqrt Xtilde ≤ y →
      Real.sqrt Xtilde ≤ (sqrtUpperLoop Xtilde y t).1 :=
  fun t y hy => (sqrtUpperLoop_spec hXt t y hy).1

theorem lemma9a_sqrtUpper {H S K iota n TN : ℕ}
    (hH : 2 ≤ H) (hS : 2 ≤ S) (hK : 1 ≤ K) (hiota : 1 ≤ iota)
    (hn1 : 1 ≤ n) (hnK : n ≤ K)
    {X : ℝ} (hX0 : 0 ≤ X) (hXmax : X ≤ 4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ))
    (hTN : (1024 : ℝ) * (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) ≤ (2 : ℝ) ^ TN) :
    let eps : ℝ := (H : ℝ) * (S : ℝ) * (iota : ℝ) / (n : ℝ)
    let res := sqrtUpperWork X eps TN
    Real.sqrt X ≤ res.1 ∧
    res.1 ≤ newtonGam * Real.sqrt X + newtonGam * eps ∧
    (∀ t ≤ TN, eps ≤ (sqrtUpperLoop (X + eps * eps) (max 1 (X + eps * eps)) t).1) ∧
    res.2 = 3 * TN + 4 := by
  intro eps res
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hiota_pos : (0 : ℝ) < (iota : ℝ) := by exact_mod_cast (by omega : 0 < iota)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have heps_pos : 0 < eps := by positivity
  set Xtilde := X + eps * eps
  have hXt_ge_eps2 : eps ^ 2 ≤ Xtilde := by dsimp only [Xtilde]; nlinarith only [hX0]
  have hXt_pos : 0 < Xtilde := lt_of_lt_of_le (sq_pos_of_pos heps_pos) hXt_ge_eps2
  have hsq_ge_eps : eps ≤ Real.sqrt Xtilde := by
    rw [← Real.sqrt_sq (le_of_lt heps_pos)]
    exact Real.sqrt_le_sqrt hXt_ge_eps2
  have hsq_ge_X : Real.sqrt X ≤ Real.sqrt Xtilde :=
    Real.sqrt_le_sqrt (by dsimp only [Xtilde]; nlinarith only [heps_pos])
  have hsq_le_add : Real.sqrt Xtilde ≤ Real.sqrt X + eps := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsqX : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX0
    have hsr_nn : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
    dsimp only [Xtilde]
    nlinarith only [hsqX, hsr_nn, heps_pos]
  set y0 := max 1 Xtilde
  have hy0_ge_sq : Real.sqrt Xtilde ≤ y0 := by
    by_cases h1 : Xtilde ≤ 1
    · have : Real.sqrt Xtilde ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
      exact le_trans this (le_max_left 1 Xtilde)
    · push_neg at h1
      have : Real.sqrt Xtilde ≤ Xtilde := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith only [h1], by nlinarith only [h1]⟩
      exact le_trans this (le_max_right 1 Xtilde)
  obtain ⟨hge, herr, hops⟩ := sqrtUpperLoop_spec hXt_pos TN y0 hy0_ge_sq
  -- Bound y0 <= 3 * H * S * K * iota * sqrt(Xtilde).
  have hy0_ratio : y0 ≤ 3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ) * Real.sqrt Xtilde := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hiota1 : (1 : ℝ) ≤ (iota : ℝ) := by exact_mod_cast hiota
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnK_r : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hnK
    by_cases h1 : Xtilde ≤ 1
    · have hy0_eq : y0 = 1 := max_eq_left h1
      rw [hy0_eq]
      have h1_le_K_eps : (1 : ℝ) ≤ (K : ℝ) * eps := by
        dsimp only [eps]
        have hHS : (1 : ℝ) ≤ (H : ℝ) * (S : ℝ) := by nlinarith only [hH1, hS1]
        have hHSi : (1 : ℝ) ≤ (H : ℝ) * (S : ℝ) * (iota : ℝ) := by nlinarith only [hHS, hiota1]
        have hnum : (n : ℝ) ≤ (K : ℝ) * ((H : ℝ) * (S : ℝ) * (iota : ℝ)) := by
          nlinarith only [hnK_r, hHSi, hK_pos]
        have hrew : (K : ℝ) * ((H : ℝ) * (S : ℝ) * (iota : ℝ) / (n : ℝ)) =
            (K : ℝ) * ((H : ℝ) * (S : ℝ) * (iota : ℝ)) / (n : ℝ) := by ring
        rw [hrew, le_div_iff₀ hn_pos]; linarith only [hnum]
      have h3HS : (1 : ℝ) ≤ 3 * (H : ℝ) * (S : ℝ) * (iota : ℝ) := by
        have h1' : (1 : ℝ) ≤ (H : ℝ) * (S : ℝ) := by nlinarith only [hH1, hS1]
        nlinarith only [h1', hiota1]
      have hK_le : (K : ℝ) ≤ 3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ) := by
        have := mul_le_mul_of_nonneg_left h3HS (le_of_lt hK_pos)
        linarith only [this]
      calc (1 : ℝ) ≤ (K : ℝ) * eps := h1_le_K_eps
        _ ≤ (K : ℝ) * Real.sqrt Xtilde := mul_le_mul_of_nonneg_left hsq_ge_eps (le_of_lt hK_pos)
        _ ≤ 3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ) * Real.sqrt Xtilde :=
            mul_le_mul_of_nonneg_right hK_le (Real.sqrt_nonneg _)
    · push_neg at h1
      have hy0_eq : y0 = Xtilde := max_eq_right (le_of_lt h1)
      rw [hy0_eq]
      have heps_le : eps ≤ (H : ℝ) * (S : ℝ) * (iota : ℝ) := by
        dsimp only [eps]
        rw [div_le_iff₀ hn_pos]
        have hnn : 0 ≤ (H : ℝ) * (S : ℝ) * (iota : ℝ) := by positivity
        nlinarith only [hn1_r, hnn]
      have hX_le : X ≤ 4 * ((H : ℝ) * (S : ℝ) * (iota : ℝ)) ^ 2 := by
        have hSi : (1 : ℝ) ≤ (S : ℝ) * (iota : ℝ) := by nlinarith only [hS1, hiota1]
        have hnn : 0 ≤ 4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hSi hnn
        have hrw : 4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) * ((S : ℝ) * (iota : ℝ)) =
            4 * ((H : ℝ) * (S : ℝ) * (iota : ℝ)) ^ 2 := by ring
        linarith only [hXmax, hmul, hrw]
      have hXt_le : Xtilde ≤ (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) ^ 2 := by
        have heps2 : eps * eps ≤ ((H : ℝ) * (S : ℝ) * (iota : ℝ)) ^ 2 := by
          nlinarith only [heps_pos, heps_le]
        have h5 : Xtilde ≤ 5 * ((H : ℝ) * (S : ℝ) * (iota : ℝ)) ^ 2 := by
          dsimp only [Xtilde]; linarith only [hX_le, heps2]
        have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith only [hK1]
        have hnn : 0 ≤ ((H : ℝ) * (S : ℝ) * (iota : ℝ)) ^ 2 := by positivity
        have h9 : 5 * ((H : ℝ) * (S : ℝ) * (iota : ℝ)) ^ 2 ≤
            9 * (K : ℝ) ^ 2 * ((H : ℝ) * (S : ℝ) * (iota : ℝ)) ^ 2 := by
          nlinarith only [hK2, hnn]
        have hrw : 9 * (K : ℝ) ^ 2 * ((H : ℝ) * (S : ℝ) * (iota : ℝ)) ^ 2 =
            (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) ^ 2 := by ring
        linarith only [h5, h9, hrw]
      have hsq_le : Real.sqrt Xtilde ≤ 3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨by positivity, hXt_le⟩
      have hmul := mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg Xtilde)
      have hsq2 : Real.sqrt Xtilde * Real.sqrt Xtilde = Xtilde := Real.mul_self_sqrt (le_of_lt hXt_pos)
      linarith only [hmul, hsq2]
  have herr_bound : (sqrtUpperLoop Xtilde y0 TN).1 - Real.sqrt Xtilde ≤
      (1 / 1024 : ℝ) * Real.sqrt Xtilde := by
    have h1 : (y0 - Real.sqrt Xtilde) / (2 : ℝ) ^ TN ≤ y0 / (2 : ℝ) ^ TN :=
      div_le_div_of_nonneg_right (by linarith only [Real.sqrt_nonneg Xtilde]) (by positivity)
    have h2 : y0 / (2 : ℝ) ^ TN ≤ (1 / 1024 : ℝ) * Real.sqrt Xtilde := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hTN (Real.sqrt_nonneg Xtilde)
      have hrw : (1 / 1024 : ℝ) * Real.sqrt Xtilde * (2 : ℝ) ^ TN =
          ((2 : ℝ) ^ TN * Real.sqrt Xtilde) / 1024 := by ring
      linarith only [hy0_ratio, hmul, hrw]
    linarith only [herr, h1, h2]
  dsimp only [Xtilde, y0] at hops
  refine ⟨le_trans hsq_ge_X hge, ?_, fun t _ => le_trans hsq_ge_eps (sqrtUpperLoop_iter_ge hXt_pos t y0 hy0_ge_sq), by dsimp only [res, sqrtUpperWork]; omega⟩
  have hgam : (sqrtUpperLoop Xtilde y0 TN).1 ≤ newtonGam * Real.sqrt Xtilde := by
    dsimp only [newtonGam]; linarith only [herr_bound]
  have hgam_nn : 0 ≤ newtonGam := by unfold newtonGam; norm_num
  have hmul := mul_le_mul_of_nonneg_left hsq_le_add hgam_nn
  dsimp only [res, sqrtUpperWork]
  linarith only [hgam, hmul]

-- ============================================================================
-- Section 2: Empirical-Bernstein Backward Induction, Elimination & Lemma 9
-- ============================================================================

noncomputable def ebBonus {S : ℕ} (H S_nat iota TN : ℕ)
    (pHat : Fin S → ℝ) (n : ℕ) (Vlo Vhi : Fin S → ℝ) : ℝ × ℕ :=
  let X : ℝ := 4 * (S_nat : ℝ) * (iota : ℝ) * varDist pHat Vlo / (n : ℝ)
  let eps : ℝ := (H : ℝ) * (S_nat : ℝ) * (iota : ℝ) / (n : ℝ)
  let (sigmaHat, o_n) := sqrtUpperWork X eps TN
  let b : ℝ := sigmaHat + (1 / (4 * (H : ℝ))) * iprod pHat (fun s' => Vhi s' - Vlo s') +
    8 * (H : ℝ) ^ 2 * (S_nat : ℝ) * (iota : ℝ) / (n : ℝ)
  (b, o_n + 8 * S + 15)

-- Backward induction computing (Vlo, Vhi) at stage t (returns pair of vectors Fin S -> ℝ).
noncomputable def ebVNat {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) (t : ℕ) : (Fin S → ℝ) × (Fin S → ℝ) :=
  if ht : t < H then
    let h : Fin H := ⟨t, ht⟩
    if t + 1 < H then
      let (VloNext, VhiNext) := ebVNat M As hAs Kset Phat NB iota TN (t + 1)
      let Qlo : Fin S → Fin A → ℝ := fun s a =>
        if (s, a) ∈ Kset h then
          let b := (ebBonus H S iota TN (Phat h s a) (NB h s a) VloNext VhiNext).1
          max 0 (M.r h s a + iprod (Phat h s a) VloNext - b)
        else 0
      let Qhi : Fin S → Fin A → ℝ := fun s a =>
        if (s, a) ∈ Kset h then
          let b := (ebBonus H S iota TN (Phat h s a) (NB h s a) VloNext VhiNext).1
          min (H : ℝ) (M.r h s a + iprod (Phat h s a) VhiNext + b)
        else (H : ℝ)
      (fun s => Finset.sup' (As h s) (hAs h s) (Qlo s),
       fun s => Finset.sup' (As h s) (hAs h s) (Qhi s))
    else
      (fun s => Finset.sup' (As h s) (hAs h s) (M.r h s),
       fun s => Finset.sup' (As h s) (hAs h s) (M.r h s))
  else (fun _ => 0, fun _ => 0)
termination_by H - t

noncomputable def ebVlo {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) (h : Fin H) (s : Fin S) : ℝ :=
  (ebVNat M As hAs Kset Phat NB iota TN h.val).1 s

noncomputable def ebVhi {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) (h : Fin H) (s : Fin S) : ℝ :=
  (ebVNat M As hAs Kset Phat NB iota TN h.val).2 s

noncomputable def ebQlo {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  if h.val + 1 < H then
    if (s, a) ∈ Kset h then
      let VloNext := (ebVNat M As hAs Kset Phat NB iota TN (h.val + 1)).1
      let VhiNext := (ebVNat M As hAs Kset Phat NB iota TN (h.val + 1)).2
      let b := (ebBonus H S iota TN (Phat h s a) (NB h s a) VloNext VhiNext).1
      max 0 (M.r h s a + iprod (Phat h s a) VloNext - b)
    else 0
  else M.r h s a

noncomputable def ebQhi {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  if h.val + 1 < H then
    if (s, a) ∈ Kset h then
      let VloNext := (ebVNat M As hAs Kset Phat NB iota TN (h.val + 1)).1
      let VhiNext := (ebVNat M As hAs Kset Phat NB iota TN (h.val + 1)).2
      let b := (ebBonus H S iota TN (Phat h s a) (NB h s a) VloNext VhiNext).1
      min (H : ℝ) (M.r h s a + iprod (Phat h s a) VhiNext + b)
    else (H : ℝ)
  else M.r h s a

lemma ebVlo_eq_sup' {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) (h : Fin H) (s : Fin S) :
    ebVlo M As hAs Kset Phat NB iota TN h s =
    Finset.sup' (As h s) (hAs h s) (ebQlo M As hAs Kset Phat NB iota TN h s) := by
  unfold ebVlo ebQlo
  rw [ebVNat, dif_pos h.isLt]
  by_cases hl : h.val + 1 < H
  · simp [hl]
  · simp [hl]

lemma ebVhi_eq_sup' {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) (h : Fin H) (s : Fin S) :
    ebVhi M As hAs Kset Phat NB iota TN h s =
    Finset.sup' (As h s) (hAs h s) (ebQhi M As hAs Kset Phat NB iota TN h s) := by
  unfold ebVhi ebQhi
  rw [ebVNat, dif_pos h.isLt]
  by_cases hl : h.val + 1 < H
  · simp [hl]
  · simp [hl]

-- Greedy optimistic policy piBar in As.
noncomputable def ebPiBar {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) : Policy H S A :=
  fun h s => argmaxFinset (ebQhi M As hAs Kset Phat NB iota TN h s) (As h s) (hAs h s)

lemma ebPiBar_mem {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) :
    InSurvSet As (ebPiBar M As hAs Kset Phat NB iota TN) :=
  fun h s => argmaxFinset_mem _ (As h s) (hAs h s)

lemma ebQhi_piBar_eq_Vhi {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) (h : Fin H) (s : Fin S) :
    ebQhi M As hAs Kset Phat NB iota TN h s (ebPiBar M As hAs Kset Phat NB iota TN h s) =
    ebVhi M As hAs Kset Phat NB iota TN h s := by
  rw [ebVhi_eq_sup']
  exact argmaxFinset_eq_sup' _ (As h s) (hAs h s)

-- Local action elimination with defensive nonempty guard (Algorithm 4 Step 7).
noncomputable def ebElimRaw {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) : SurvSet H S A :=
  fun h s => (As h s).filter (fun a =>
    ebVlo M As hAs Kset Phat NB iota TN h s ≤ ebQhi M As hAs Kset Phat NB iota TN h s a)

noncomputable def ebElimNext {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) : SurvSet H S A :=
  fun h s =>
    let raw := ebElimRaw M As hAs Kset Phat NB iota TN h s
    if raw.Nonempty then raw else As h s

lemma ebElimNext_valid {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) :
    ValidSurvSet (ebElimNext M As hAs Kset Phat NB iota TN) := by
  intro h s
  unfold ebElimNext
  dsimp only
  split_ifs with hne
  · exact hne
  · exact hAs h s

lemma ebElimNext_subset {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (NB : Fin H → Fin S → Fin A → ℕ) (iota TN : ℕ) (h : Fin H) (s : Fin S) :
    ebElimNext M As hAs Kset Phat NB iota TN h s ⊆ As h s := by
  unfold ebElimNext ebElimRaw
  dsimp only
  split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.Subset.refl _

-- Exact deterministic work count of Empirical-Bernstein backward induction + action elimination.
noncomputable def ebElimWorkCount {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A)
    (hAs : ValidSurvSet As) (Kset : KnownSet H S A)
    (Phat : Fin H → Fin S → Fin A → Fin S → ℝ) (NB : Fin H → Fin S → Fin A → ℕ)
    (iota TN : ℕ) : ℕ :=
  (∑ h : Fin H, ∑ s : Fin S, ∑ a : Fin A,
    if h.val + 1 < H ∧ (s, a) ∈ Kset h then
      let VloNext := (ebVNat M As hAs Kset Phat NB iota TN (h.val + 1)).1
      let VhiNext := (ebVNat M As hAs Kset Phat NB iota TN (h.val + 1)).2
      (ebBonus H S iota TN (Phat h s a) (NB h s a) VloNext VhiNext).2 + 4 * S + 10
    else 2) + 4 * H * S * A

lemma ebElimWorkCount_le {H S A : ℕ} (M : MDP H S A) (As : SurvSet H S A)
    (hAs : ValidSurvSet As) (Kset : KnownSet H S A)
    (Phat : Fin H → Fin S → Fin A → Fin S → ℝ) (NB : Fin H → Fin S → Fin A → ℕ)
    (iota TN : ℕ) :
    ebElimWorkCount M As hAs Kset Phat NB iota TN ≤
    H * S * A * (12 * S + 3 * TN + 33) := by
  have hloop_ops : ∀ (Xt y : ℝ) (t : ℕ), (sqrtUpperLoop Xt y t).2 = 3 * t := by
    intro Xt y t
    induction t generalizing y with
    | zero => rfl
    | succ t' ih => simp [sqrtUpperLoop, ih]; omega
  have hterm : ∀ (h : Fin H) (s : Fin S) (a : Fin A),
      (if h.val + 1 < H ∧ (s, a) ∈ Kset h then
        let VloNext := (ebVNat M As hAs Kset Phat NB iota TN (h.val + 1)).1
        let VhiNext := (ebVNat M As hAs Kset Phat NB iota TN (h.val + 1)).2
        (ebBonus H S iota TN (Phat h s a) (NB h s a) VloNext VhiNext).2 + 4 * S + 10
      else 2) ≤ 12 * S + 3 * TN + 29 := by
    intro h s a
    split_ifs
    · unfold ebBonus sqrtUpperWork
      dsimp only
      rw [hloop_ops]
      omega
    · omega
  unfold ebElimWorkCount
  have hsum : (∑ h : Fin H, ∑ s : Fin S, ∑ a : Fin A,
      if h.val + 1 < H ∧ (s, a) ∈ Kset h then
        let VloNext := (ebVNat M As hAs Kset Phat NB iota TN (h.val + 1)).1
        let VhiNext := (ebVNat M As hAs Kset Phat NB iota TN (h.val + 1)).2
        (ebBonus H S iota TN (Phat h s a) (NB h s a) VloNext VhiNext).2 + 4 * S + 10
      else 2) ≤ H * S * A * (12 * S + 3 * TN + 29) := by
    calc _ ≤ ∑ _h : Fin H, ∑ _s : Fin S, ∑ _a : Fin A, (12 * S + 3 * TN + 29) :=
          Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ =>
            Finset.sum_le_sum fun a _ => hterm h s a
      _ = H * S * A * (12 * S + 3 * TN + 29) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hdist : H * S * A * (12 * S + 3 * TN + 29) + 4 * H * S * A =
      H * S * A * (12 * S + 3 * TN + 33) := by ring
  omega

-- Helper: bonus b >= |<pHat - p, V*>| when 0 <= Vlo <= V* <= Vhi <= H.
lemma ebBonus_ge_err {H S K iota n TN : ℕ}
    (hH : 2 ≤ H) (hS : 2 ≤ S) (hK : 1 ≤ K) (hiota : 1 ≤ iota)
    (hn1 : 1 ≤ n) (hnK : n ≤ K)
    (hTN : (1024 : ℝ) * (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) ≤ (2 : ℝ) ^ TN)
    {p pHat Vlo Vstar Vhi : Fin S → ℝ}
    (hpHat0 : ∀ s', 0 ≤ pHat s') (hpHat1 : ∑ s', pHat s' = 1)
    (hVlo0 : ∀ s', 0 ≤ Vlo s') (hVlo_le : ∀ s', Vlo s' ≤ Vstar s')
    (hVstar_le : ∀ s', Vstar s' ≤ Vhi s') (hVhi_le : ∀ s', Vhi s' ≤ (H : ℝ))
    (hip : |iprod pHat Vstar - iprod p Vstar| ≤
      Real.sqrt (4 * (S : ℝ) * (iota : ℝ) * varDist pHat Vstar / (n : ℝ)) +
      4 * (H : ℝ) * (S : ℝ) * (iota : ℝ) / (n : ℝ)) :
    |iprod pHat Vstar - iprod p Vstar| ≤ (ebBonus H S iota TN pHat n Vlo Vhi).1 := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hiota_pos : (0 : ℝ) < (iota : ℝ) := by exact_mod_cast (by omega : 0 < iota)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Step 1: Minkowski on Vstar = Vlo + (Vstar - Vlo), and Var_{pHat}(Vstar - Vlo) <= H * <pHat, D>.
  have htri := sqrt_varDist_triangle (q := pHat) (u := Vstar) (v := Vlo) hpHat0
  have hvar_diff : varDist pHat (fun s' => Vstar s' - Vlo s') ≤
      (H : ℝ) * iprod pHat (fun s' => Vhi s' - Vlo s') := by
    have h1 := varDist_le_iprod_sq (q := pHat) (v := fun s' => Vstar s' - Vlo s') hpHat1
    refine le_trans h1 ?_
    unfold iprod
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s' _ => ?_
    have h0 : 0 ≤ Vstar s' - Vlo s' := by linarith only [hVlo_le s']
    have hleD : Vstar s' - Vlo s' ≤ Vhi s' - Vlo s' := by linarith only [hVstar_le s']
    have hleH : Vstar s' - Vlo s' ≤ (H : ℝ) := by linarith only [hVlo0 s', hVstar_le s', hVhi_le s']
    have hsq : (Vstar s' - Vlo s') ^ 2 ≤ (H : ℝ) * (Vhi s' - Vlo s') := by nlinarith only [h0, hleD, hleH]
    have hmul := mul_le_mul_of_nonneg_left hsq (hpHat0 s')
    linarith only [hmul]
  -- Step 2: Scale by sqrt(4 S iota / n) and apply AM-GM to the second term.
  set c : ℝ := 4 * (S : ℝ) * (iota : ℝ) / (n : ℝ)
  have hc_nn : 0 ≤ c := by positivity
  have hsqrt_split : Real.sqrt (4 * (S : ℝ) * (iota : ℝ) * varDist pHat Vstar / (n : ℝ)) ≤
      Real.sqrt (4 * (S : ℝ) * (iota : ℝ) * varDist pHat Vlo / (n : ℝ)) +
      Real.sqrt (c * ((H : ℝ) * iprod pHat (fun s' => Vhi s' - Vlo s'))) := by
    have hrew1 : 4 * (S : ℝ) * (iota : ℝ) * varDist pHat Vstar / (n : ℝ) =
        c * varDist pHat Vstar := by dsimp only [c]; ring
    have hrew2 : 4 * (S : ℝ) * (iota : ℝ) * varDist pHat Vlo / (n : ℝ) =
        c * varDist pHat Vlo := by dsimp only [c]; ring
    rw [hrew1, hrew2, Real.sqrt_mul hc_nn, Real.sqrt_mul hc_nn, Real.sqrt_mul hc_nn]
    have hmul := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg c)
    have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar_diff) (Real.sqrt_nonneg c)
    linarith only [hmul, h2]
  have hD_nn : 0 ≤ iprod pHat (fun s' => Vhi s' - Vlo s') :=
    iprod_nonneg hpHat0 (fun s' => by linarith only [hVlo_le s', hVstar_le s'])
  have hamgm : Real.sqrt (c * ((H : ℝ) * iprod pHat (fun s' => Vhi s' - Vlo s'))) ≤
      (1 / (4 * (H : ℝ))) * iprod pHat (fun s' => Vhi s' - Vlo s') +
      4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / (n : ℝ) := by
    set A1 : ℝ := (1 / (2 * (H : ℝ))) * iprod pHat (fun s' => Vhi s' - Vlo s')
    set B1 : ℝ := 8 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / (n : ℝ)
    have hprod : c * ((H : ℝ) * iprod pHat (fun s' => Vhi s' - Vlo s')) = A1 * B1 := by
      dsimp only [c, A1, B1]; field_simp; ring
    rw [hprod, Real.sqrt_le_iff]
    have hA1_nn : 0 ≤ A1 := by dsimp only [A1]; positivity
    have hB1_nn : 0 ≤ B1 := by dsimp only [B1]; positivity
    refine ⟨by positivity, ?_⟩
    have hrw : (1 / (4 * (H : ℝ))) * iprod pHat (fun s' => Vhi s' - Vlo s') +
        4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / (n : ℝ) = (A1 + B1) / 2 := by
      dsimp only [A1, B1]; ring
    rw [hrw]
    nlinarith only [sq_nonneg (A1 - B1)]
  -- Step 3: Apply Lemma 9a lower bound sigmaHat >= sqrt(X).
  have hvar_Vlo_le : varDist pHat Vlo ≤ (H : ℝ) ^ 2 :=
    varDist_le_sq_bound hpHat0 hpHat1 (le_of_lt hH_pos) (fun s' => ⟨hVlo0 s', by linarith only [hVlo_le s', hVstar_le s', hVhi_le s']⟩)
  have hX_nn : 0 ≤ 4 * (S : ℝ) * (iota : ℝ) * varDist pHat Vlo / (n : ℝ) :=
    div_nonneg (mul_nonneg (by positivity) (varDist_nonneg hpHat0)) (le_of_lt hn_pos)
  have hX_le : 4 * (S : ℝ) * (iota : ℝ) * varDist pHat Vlo / (n : ℝ) ≤
      4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) := by
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h1 : 4 * (S : ℝ) * (iota : ℝ) * varDist pHat Vlo / (n : ℝ) ≤
        4 * (S : ℝ) * (iota : ℝ) * varDist pHat Vlo :=
      div_le_self (mul_nonneg (by positivity) (varDist_nonneg hpHat0)) hn1_r
    have h2 : 4 * (S : ℝ) * (iota : ℝ) * varDist pHat Vlo ≤ 4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hvar_Vlo_le (show 0 ≤ 4 * (S : ℝ) * (iota : ℝ) by positivity)
      linarith only [hmul]
    linarith only [h1, h2]
  have h9a := (lemma9a_sqrtUpper hH hS hK hiota hn1 hnK hX_nn hX_le hTN).1
  have hH_le_H2 : (H : ℝ) ≤ (H : ℝ) ^ 2 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    nlinarith only [hH1]
  have h4H_le : 4 * (H : ℝ) * (S : ℝ) * (iota : ℝ) / (n : ℝ) ≤
      4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / (n : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
    have hmul := mul_le_mul_of_nonneg_right hH_le_H2 (show 0 ≤ 4 * (S : ℝ) * (iota : ℝ) by positivity)
    linarith only [hmul]
  have h8 : 4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / (n : ℝ) +
      4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / (n : ℝ) =
      8 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / (n : ℝ) := by ring
  unfold ebBonus
  dsimp only
  linarith only [hip, hsqrt_split, hamgm, h9a, h4H_le, h8]

-- Lemma 9: Optimism, Pessimism, Value Bounds, and Survival of pi*.
theorem lemma9_optimism_pessimism {H S A K iota TN : ℕ}
    (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 0 < A) (hK : 1 ≤ K) (hiota : 1 ≤ iota)
    (hTN : (1024 : ℝ) * (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) ≤ (2 : ℝ) ^ TN)
    (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (hpiStar : InSurvSet As (piStar M hA))
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (hPhat : ValidKernel Phat Kset) (NB : Fin H → Fin S → Fin A → ℕ)
    (hNB : ∀ h : Fin H, h.val + 1 < H → ∀ s a, (s, a) ∈ Kset h → 1 ≤ NB h s a ∧ NB h s a ≤ K)
    (hE_ip : ∀ h : Fin H, (hh : h.val + 1 < H) → ∀ s a, (s, a) ∈ Kset h →
      let VstarNext : Fin S → ℝ := fun s' => vStar M hA ⟨h.val + 1, hh⟩ s'
      |iprod (Phat h s a) VstarNext - iprod (M.P h s a) VstarNext| ≤
        Real.sqrt (4 * (S : ℝ) * (iota : ℝ) * varDist (Phat h s a) VstarNext / (NB h s a : ℝ)) +
        4 * (H : ℝ) * (S : ℝ) * (iota : ℝ) / (NB h s a : ℝ)) :
    let Qlo := ebQlo M As hAs Kset Phat NB iota TN
    let Qhi := ebQhi M As hAs Kset Phat NB iota TN
    let Vlo := ebVlo M As hAs Kset Phat NB iota TN
    let Vhi := ebVhi M As hAs Kset Phat NB iota TN
    let piBar := ebPiBar M As hAs Kset Phat NB iota TN
    let AsRaw := ebElimRaw M As hAs Kset Phat NB iota TN
    let AsNext := ebElimNext M As hAs Kset Phat NB iota TN
    -- Part 1: Optimism & pessimism
    (∀ h s a, 0 ≤ Qlo h s a ∧ Qlo h s a ≤ qStar M hA h s a ∧
      qStar M hA h s a ≤ Qhi h s a ∧ Qhi h s a ≤ (H : ℝ)) ∧
    (∀ h s, 0 ≤ Vlo h s ∧ Vlo h s ≤ vStar M hA h s ∧
      vStar M hA h s ≤ Vhi h s ∧ Vhi h s ≤ (H : ℝ)) ∧
    -- Part 2: D, G, W bounds & terminal zero
    (∀ h s, 0 ≤ Vhi h s - Vlo h s ∧ Vhi h s - Vlo h s ≤ (H : ℝ) ∧
      0 ≤ Vhi h s - trueVal M piBar h s ∧ Vhi h s - trueVal M piBar h s ≤ (H : ℝ)) ∧
    (∀ s, Vhi ⟨H - 1, by omega⟩ s = vStar M hA ⟨H - 1, by omega⟩ s ∧
      Vlo ⟨H - 1, by omega⟩ s = vStar M hA ⟨H - 1, by omega⟩ s ∧
      trueVal M piBar ⟨H - 1, by omega⟩ s = vStar M hA ⟨H - 1, by omega⟩ s) ∧
    -- Part 3: Survival of pi*, guard never triggers, terminal exactness
    (∀ h s, piStar M hA h s ∈ AsRaw h s ∧ AsNext h s = AsRaw h s) ∧
    InSurvSet AsNext (piStar M hA) ∧
    (∀ s a, a ∈ AsNext ⟨H - 1, by omega⟩ s → M.r ⟨H - 1, by omega⟩ s a = vStar M hA ⟨H - 1, by omega⟩ s) := by
  intro Qlo Qhi Vlo Vhi piBar AsRaw AsNext
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
  -- Helper: qStar and vStar bounds [0, H] and Bellman equations.
  have hvStar_eq_qStar : ∀ h s, vStar M hA h s = qStar M hA h s (piStar M hA h s) := by
    intro h s
    unfold vStar qStar trueVal trueQ valFun
    exact valFunNat_eq_qFun M.P (fullKnownSet H S A) M.r (piStar M hA) h s
  have hqStar_bellman : ∀ (h : Fin H) (s : Fin S) (a : Fin A),
      qStar M hA h s a = M.r h s a +
        if hh : h.val + 1 < H then iprod (M.P h s a) (fun s' => vStar M hA ⟨h.val + 1, hh⟩ s') else 0 := by
    intro h s a
    unfold qStar vStar trueQ trueVal qFun valFun iprod
    by_cases hh : h.val + 1 < H
    · simp [hh, fullKnownSet]
    · simp [hh, fullKnownSet]
  have hqStar_bounds : ∀ h s a, 0 ≤ qStar M hA h s a ∧ qStar M hA h s a ≤ (H : ℝ) :=
    fun h s a => trueQ_bounds M (piStar M hA) h s a
  -- Backward induction on d = H - 1 - h.val proving Part 1 for all h.
  have hind : ∀ (d : ℕ) (h : Fin H), H - 1 - h.val = d →
      (∀ s a, 0 ≤ Qlo h s a ∧ Qlo h s a ≤ qStar M hA h s a ∧
        qStar M hA h s a ≤ Qhi h s a ∧ Qhi h s a ≤ (H : ℝ)) ∧
      (∀ s, 0 ≤ Vlo h s ∧ Vlo h s ≤ vStar M hA h s ∧
        vStar M hA h s ≤ Vhi h s ∧ Vhi h s ≤ (H : ℝ)) := by
    intro d
    induction d with
    | zero =>
      intro h hd
      have hlast : ¬ (h.val + 1 < H) := by omega
      have hQ_eq : ∀ s a, Qlo h s a = M.r h s a ∧ Qhi h s a = M.r h s a ∧ qStar M hA h s a = M.r h s a := by
        intro s a
        refine ⟨by simp [Qlo, ebQlo, hlast], by simp [Qhi, ebQhi, hlast], ?_⟩
        rw [hqStar_bellman, dif_neg hlast, add_zero]
      have hQ : ∀ s a, 0 ≤ Qlo h s a ∧ Qlo h s a ≤ qStar M hA h s a ∧
          qStar M hA h s a ≤ Qhi h s a ∧ Qhi h s a ≤ (H : ℝ) := by
        intro s a
        obtain ⟨h1, h2, h3⟩ := hQ_eq s a
        have hr : 0 ≤ M.r h s a ∧ M.r h s a ≤ 1 := ⟨M.r_nonneg h s a, M.r_le_one h s a⟩
        rw [h1, h2, h3]
        exact ⟨hr.1, le_refl _, le_refl _, le_trans hr.2 hH1⟩
      refine ⟨hQ, fun s => ?_⟩
      have hVlo : Vlo h s = Finset.sup' (As h s) (hAs h s) (Qlo h s) := ebVlo_eq_sup' ..
      have hVhi : Vhi h s = Finset.sup' (As h s) (hAs h s) (Qhi h s) := ebVhi_eq_sup' ..
      have hV_le : Vlo h s ≤ vStar M hA h s := by
        rw [hVlo]
        exact Finset.sup'_le (hAs h s) _ fun a _ =>
          le_trans (hQ s a).2.1 (qStar_le_vStar M hA h s a)
      have hV_ge : vStar M hA h s ≤ Vhi h s := by
        rw [hVhi, hvStar_eq_qStar]
        exact le_trans (hQ s (piStar M hA h s)).2.2.1 (Finset.le_sup' (Qhi h s) (hpiStar h s))
      have hV_0 : 0 ≤ Vlo h s := by
        rw [hVlo]
        exact le_trans (hQ s (piStar M hA h s)).1 (Finset.le_sup' (Qlo h s) (hpiStar h s))
      have hV_H : Vhi h s ≤ (H : ℝ) := by
        rw [hVhi]
        exact Finset.sup'_le (hAs h s) _ fun a _ => (hQ s a).2.2.2
      exact ⟨hV_0, hV_le, hV_ge, hV_H⟩
    | succ d' ih =>
      intro h hd
      have hh : h.val + 1 < H := by omega
      set h1 : Fin H := ⟨h.val + 1, hh⟩
      obtain ⟨_, hV1⟩ := ih h1 (by dsimp only [h1]; omega)
      have hQ : ∀ s a, 0 ≤ Qlo h s a ∧ Qlo h s a ≤ qStar M hA h s a ∧
          qStar M hA h s a ≤ Qhi h s a ∧ Qhi h s a ≤ (H : ℝ) := by
        intro s a
        have hqs := hqStar_bounds h s a
        by_cases hm : (s, a) ∈ Kset h
        · have hQlo_eq : Qlo h s a = max 0 (M.r h s a + iprod (Phat h s a) (Vlo h1) -
              (ebBonus H S iota TN (Phat h s a) (NB h s a) (Vlo h1) (Vhi h1)).1) := by
            dsimp only [Qlo, ebQlo, Vlo, Vhi, ebVlo, ebVhi, h1]
            rw [if_pos hh, if_pos hm]
            rfl
          have hQhi_eq : Qhi h s a = min (H : ℝ) (M.r h s a + iprod (Phat h s a) (Vhi h1) +
              (ebBonus H S iota TN (Phat h s a) (NB h s a) (Vlo h1) (Vhi h1)).1) := by
            dsimp only [Qhi, ebQhi, Vlo, Vhi, ebVlo, ebVhi, h1]
            rw [if_pos hh, if_pos hm]
            rfl
          have hnb := hNB h hh s a hm
          have hb := ebBonus_ge_err hH hS hK hiota hnb.1 hnb.2 hTN
            (hPhat h s a hm).1 (hPhat h s a hm).2
            (fun s' => (hV1 s').1) (fun s' => (hV1 s').2.1)
            (fun s' => (hV1 s').2.2.1) (fun s' => (hV1 s').2.2.2)
            (hE_ip h hh s a hm)
          rw [abs_le] at hb
          have hlo_ip : iprod (Phat h s a) (Vlo h1) ≤ iprod (Phat h s a) (vStar M hA h1) :=
            iprod_mono (hPhat h s a hm).1 (fun s' => (hV1 s').2.1)
          have hhi_ip : iprod (Phat h s a) (vStar M hA h1) ≤ iprod (Phat h s a) (Vhi h1) :=
            iprod_mono (hPhat h s a hm).1 (fun s' => (hV1 s').2.2.1)
          have hbell : qStar M hA h s a = M.r h s a + iprod (M.P h s a) (vStar M hA h1) := by
            rw [hqStar_bellman, dif_pos hh]
          rw [hQlo_eq, hQhi_eq]
          refine ⟨le_max_left _ _, max_le hqs.1 ?_, le_min hqs.2 ?_, min_le_left _ _⟩
          · linarith only [hb.2, hlo_ip, hbell]
          · linarith only [hb.1, hhi_ip, hbell]
        · have hQlo_eq : Qlo h s a = 0 := by simp [Qlo, ebQlo, hh, hm]
          have hQhi_eq : Qhi h s a = (H : ℝ) := by simp [Qhi, ebQhi, hh, hm]
          rw [hQlo_eq, hQhi_eq]
          exact ⟨le_refl 0, hqs.1, hqs.2, le_refl _⟩
      refine ⟨hQ, fun s => ?_⟩
      have hVlo : Vlo h s = Finset.sup' (As h s) (hAs h s) (Qlo h s) := ebVlo_eq_sup' ..
      have hVhi : Vhi h s = Finset.sup' (As h s) (hAs h s) (Qhi h s) := ebVhi_eq_sup' ..
      have hV_le : Vlo h s ≤ vStar M hA h s := by
        rw [hVlo]
        exact Finset.sup'_le (hAs h s) _ fun a _ =>
          le_trans (hQ s a).2.1 (qStar_le_vStar M hA h s a)
      have hV_ge : vStar M hA h s ≤ Vhi h s := by
        rw [hVhi, hvStar_eq_qStar]
        exact le_trans (hQ s (piStar M hA h s)).2.2.1 (Finset.le_sup' (Qhi h s) (hpiStar h s))
      have hV_0 : 0 ≤ Vlo h s := by
        rw [hVlo]
        exact le_trans (hQ s (piStar M hA h s)).1 (Finset.le_sup' (Qlo h s) (hpiStar h s))
      have hV_H : Vhi h s ≤ (H : ℝ) := by
        rw [hVhi]
        exact Finset.sup'_le (hAs h s) _ fun a _ => (hQ s a).2.2.2
      exact ⟨hV_0, hV_le, hV_ge, hV_H⟩
  have hPart1Q : ∀ h s a, 0 ≤ Qlo h s a ∧ Qlo h s a ≤ qStar M hA h s a ∧
      qStar M hA h s a ≤ Qhi h s a ∧ Qhi h s a ≤ (H : ℝ) :=
    fun h s a => (hind (H - 1 - h.val) h rfl).1 s a
  have hPart1V : ∀ h s, 0 ≤ Vlo h s ∧ Vlo h s ≤ vStar M hA h s ∧
      vStar M hA h s ≤ Vhi h s ∧ Vhi h s ≤ (H : ℝ) :=
    fun h s => (hind (H - 1 - h.val) h rfl).2 s
  have hPart2 : ∀ h s, 0 ≤ Vhi h s - Vlo h s ∧ Vhi h s - Vlo h s ≤ (H : ℝ) ∧
      0 ≤ Vhi h s - trueVal M piBar h s ∧ Vhi h s - trueVal M piBar h s ≤ (H : ℝ) := by
    intro h s
    have hV := hPart1V h s
    have htv := trueVal_bounds M piBar h s
    have htv_le := trueVal_le_vStar M hA piBar h s
    refine ⟨by linarith only [hV.2.1, hV.2.2.1], by linarith only [hV.1, hV.2.2.2],
            by linarith only [htv_le, hV.2.2.1], by linarith only [htv.1, hV.2.2.2]⟩
  have hTerm : ∀ s, Vhi ⟨H - 1, by omega⟩ s = vStar M hA ⟨H - 1, by omega⟩ s ∧
      Vlo ⟨H - 1, by omega⟩ s = vStar M hA ⟨H - 1, by omega⟩ s ∧
      trueVal M piBar ⟨H - 1, by omega⟩ s = vStar M hA ⟨H - 1, by omega⟩ s := by
    intro s
    set hL : Fin H := ⟨H - 1, by omega⟩
    have hnot : ¬ (hL.val + 1 < H) := by dsimp only [hL]; omega
    have hVlo_eq : Vlo hL s = Finset.sup' (As hL s) (hAs hL s) (M.r hL s) := by
      dsimp only [Vlo]; rw [ebVlo_eq_sup']
      exact Finset.sup'_congr (hAs hL s) rfl fun a _ => by simp [ebQlo, hnot]
    have hVhi_eq : Vhi hL s = Finset.sup' (As hL s) (hAs hL s) (M.r hL s) := by
      dsimp only [Vhi]; rw [ebVhi_eq_sup']
      exact Finset.sup'_congr (hAs hL s) rfl fun a _ => by simp [ebQhi, hnot]
    have hV := hPart1V hL s
    have heqV : Vhi hL s = Vlo hL s := by rw [hVhi_eq, hVlo_eq]
    have h1 : Vhi hL s = vStar M hA hL s := by linarith only [heqV, hV.2.1, hV.2.2.1]
    have h2 : Vlo hL s = vStar M hA hL s := by linarith only [heqV, h1]
    have htv : trueVal M piBar hL s = M.r hL s (piBar hL s) := by
      unfold trueVal valFun
      rw [valFunNat, dif_pos hL.isLt]
      simp [hnot]
    have hpiBar_r : M.r hL s (piBar hL s) = Vhi hL s := by
      have hq := ebQhi_piBar_eq_Vhi M As hAs Kset Phat NB iota TN hL s
      have hqr : Qhi hL s (piBar hL s) = M.r hL s (piBar hL s) := by simp [Qhi, ebQhi, hnot]
      linarith only [hq, hqr]
    exact ⟨h1, h2, by linarith only [htv, hpiBar_r, h1]⟩
  have hPart3_mem : ∀ h s, piStar M hA h s ∈ AsRaw h s ∧ AsNext h s = AsRaw h s := by
    intro h s
    have hV := hPart1V h s
    have hQ := hPart1Q h s (piStar M hA h s)
    have hmem : piStar M hA h s ∈ AsRaw h s := by
      unfold AsRaw ebElimRaw
      rw [Finset.mem_filter]
      refine ⟨hpiStar h s, ?_⟩
      have hvq := hvStar_eq_qStar h s
      linarith only [hV.2.1, hvq, hQ.2.2.1]
    have hne : (AsRaw h s).Nonempty := ⟨piStar M hA h s, hmem⟩
    refine ⟨hmem, ?_⟩
    unfold AsNext ebElimNext
    exact if_pos hne
  refine ⟨hPart1Q, hPart1V, hPart2, hTerm, hPart3_mem, fun h s => ?_, fun s a ha => ?_⟩
  · rw [(hPart3_mem h s).2]; exact (hPart3_mem h s).1
  · set hL : Fin H := ⟨H - 1, by omega⟩
    rw [(hPart3_mem hL s).2] at ha
    unfold AsRaw ebElimRaw at ha
    rw [Finset.mem_filter] at ha
    have hnot : ¬ (hL.val + 1 < H) := by dsimp only [hL]; omega
    have hqr : ebQhi M As hAs Kset Phat NB iota TN hL s a = M.r hL s a := by
      simp [ebQhi, hnot]
    have hle : M.r hL s a ≤ vStar M hA hL s := by
      have h1 : M.r hL s a = qStar M hA hL s a := by rw [hqStar_bellman, dif_neg hnot, add_zero]
      rw [h1]; exact qStar_le_vStar M hA hL s a
    have hge : vStar M hA hL s ≤ M.r hL s a := by
      have hVlo_eq := (hTerm s).2.1
      linarith only [ha.2, hqr, hVlo_eq]
    linarith only [hle, hge]

-- ============================================================================
-- Section 3: Lemma 10 (Coupled One-Step Bellman Recursion for W_h)
-- ============================================================================

-- Elementary numerical bounds used in Lemma 10.
lemma lemma10_numeric_B3 :
    newtonGam * (16 + (2 * Real.sqrt 2 + 1) / 2) + 3 / 8 + 8 ≤ (28 : ℝ) := by
  have hsq2 : Real.sqrt 2 < (142 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold newtonGam
  linarith only [hsq2]

lemma lemma10_numeric_gam :
    (1 : ℝ) + 6 * newtonGam ≤ (701 / 100 : ℝ) := by
  unfold newtonGam; norm_num

-- Helper for Lemma 10: pure vector-level bounds on <pHat, D1> and ebBonus (avoids unfolding MDP).
private lemma lemma10_bonus_bound {H S K iota nNat TN : ℕ}
    (hH : 2 ≤ H) (hS : 2 ≤ S) (hK : 1 ≤ K) (hiota : 1 ≤ iota)
    (hn1 : 1 ≤ nNat) (hnK : nNat ≤ K)
    (hTN : (1024 : ℝ) * (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) ≤ (2 : ℝ) ^ TN)
    {p pHat Vlo1 Vhi1 Vpi1 : Fin S → ℝ}
    (hp0 : ∀ s', 0 ≤ p s') (hp1 : ∑ s', p s' = 1)
    (hpHat0 : ∀ s', 0 ≤ pHat s') (hpHat1 : ∑ s', pHat s' = 1)
    (hV_bounds : ∀ s', 0 ≤ Vlo1 s' ∧ Vlo1 s' ≤ Vhi1 s' ∧ Vhi1 s' ≤ (H : ℝ) ∧
      0 ≤ Vpi1 s' ∧ Vpi1 s' ≤ Vhi1 s')
    (hpHat_2 : ∀ s', pHat s' ≤ 2 * p s' + 2 * (iota : ℝ) / (nNat : ℝ))
    (hpHat_4H : ∀ s', pHat s' ≤
      (1 + 1 / (4 * (H : ℝ))) * p s' + 3 * (H : ℝ) * (iota : ℝ) / (nNat : ℝ)) :
    let D1 : Fin S → ℝ := fun s' => Vhi1 s' - Vlo1 s'
    let G1 : Fin S → ℝ := fun s' => Vhi1 s' - Vpi1 s'
    let W1 : Fin S → ℝ := fun s' => D1 s' + G1 s'
    let n : ℝ := (nNat : ℝ)
    let varTerm : ℝ := Real.sqrt (2 * (S : ℝ) * (iota : ℝ) * varDist p Vpi1 / n)
    (iprod pHat D1 ≤
      (1 + 1 / (4 * (H : ℝ))) * iprod p D1 + 3 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) ∧
    ((ebBonus H S iota TN pHat nNat Vlo1 Vhi1).1 ≤
      2 * newtonGam * varTerm + (9 / (64 * (H : ℝ))) * iprod p W1 +
      (1 / (4 * (H : ℝ))) * (1 + 1 / (4 * (H : ℝ))) * iprod p D1 +
      28 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) := by
  intro D1 G1 W1 n varTerm
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hiota_pos : (0 : ℝ) < (iota : ℝ) := by exact_mod_cast (by omega : 0 < iota)
  have hn_pos : (0 : ℝ) < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < nNat)
  have hD1_b : ∀ s', 0 ≤ D1 s' ∧ D1 s' ≤ (H : ℝ) := fun s' => by
    have hv := hV_bounds s'; dsimp only [D1]; exact ⟨by linarith only [hv.2.1], by linarith only [hv.1, hv.2.2.1]⟩
  have hG1_b : ∀ s', 0 ≤ G1 s' ∧ G1 s' ≤ (H : ℝ) := fun s' => by
    have hv := hV_bounds s'; dsimp only [G1]; exact ⟨by linarith only [hv.2.2.2.2], by linarith only [hv.2.2.1, hv.2.2.2.1]⟩
  have hW1_nn : ∀ s', 0 ≤ W1 s' := fun s' => add_nonneg (hD1_b s').1 (hG1_b s').1
  have hipW1_nn : 0 ≤ iprod p W1 := iprod_nonneg hp0 hW1_nn
  -- Step A: Bound Var_{pHat}(Vlo1) <= 2 Var_p(Vlo1) + 2 H^2 S iota / n.
  have hvar_pHat : varDist pHat Vlo1 ≤
      2 * varDist p Vlo1 + 2 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
    have hcent := varDist_le_centered (q := pHat) (v := Vlo1) hpHat1 (iprod p Vlo1)
    refine le_trans hcent ?_
    have hmu_b : 0 ≤ iprod p Vlo1 ∧ iprod p Vlo1 ≤ (H : ℝ) :=
      ⟨iprod_nonneg hp0 (fun s' => (hV_bounds s').1),
       iprod_le_of_le hp0 hp1 (fun s' => by have hv := hV_bounds s'; linarith only [hv.2.1, hv.2.2.1])⟩
    have hsq_b : ∀ s', (Vlo1 s' - iprod p Vlo1) ^ 2 ≤ (H : ℝ) ^ 2 := fun s' => by
      have hv := hV_bounds s'
      have hlo : -(H : ℝ) ≤ Vlo1 s' - iprod p Vlo1 := by linarith only [hv.1, hmu_b.2]
      have hhi : Vlo1 s' - iprod p Vlo1 ≤ (H : ℝ) := by linarith only [hv.2.1, hv.2.2.1, hmu_b.1]
      nlinarith only [hlo, hhi]
    calc ∑ s' : Fin S, pHat s' * (Vlo1 s' - iprod p Vlo1) ^ 2
        ≤ ∑ s' : Fin S, (2 * p s' + 2 * (iota : ℝ) / n) * (Vlo1 s' - iprod p Vlo1) ^ 2 :=
          Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_right (hpHat_2 s') (sq_nonneg _)
      _ = 2 * varDist p Vlo1 +
            ∑ s' : Fin S, (2 * (iota : ℝ) / n) * (Vlo1 s' - iprod p Vlo1) ^ 2 := by
          unfold varDist
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s' _ => by ring
      _ ≤ 2 * varDist p Vlo1 + ∑ _s' : Fin S, (2 * (iota : ℝ) / n) * (H : ℝ) ^ 2 := by
          apply add_le_add_left
          exact Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hsq_b s') (by positivity)
      _ = 2 * varDist p Vlo1 + 2 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Step B: Bound sqrt(X) <= 2 varTerm + (1/(8H)) <p, W1> + (16 H^2 + 2 sqrt 2 H) S iota / n.
  set X : ℝ := 4 * (S : ℝ) * (iota : ℝ) * varDist pHat Vlo1 / n
  have hX_nn : 0 ≤ X := div_nonneg (mul_nonneg (by positivity) (varDist_nonneg hpHat0)) (le_of_lt hn_pos)
  have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    intro a b ha hb
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have ha2 := Real.sq_sqrt ha
    have hb2 := Real.sq_sqrt hb
    have hprod : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
    nlinarith only [ha2, hb2, hprod]
  have hsqrtX_1 : Real.sqrt X ≤
      Real.sqrt (8 * (S : ℝ) * (iota : ℝ) * varDist p Vlo1 / n) +
      2 * Real.sqrt 2 * (H : ℝ) * (S : ℝ) * (iota : ℝ) / n := by
    have hX_le : X ≤ 8 * (S : ℝ) * (iota : ℝ) * varDist p Vlo1 / n +
        8 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (iota : ℝ) ^ 2 / n ^ 2 := by
      dsimp only [X]
      have hmul := mul_le_mul_of_nonneg_left hvar_pHat (show 0 ≤ 4 * (S : ℝ) * (iota : ℝ) / n by positivity)
      have hrw1 : 4 * (S : ℝ) * (iota : ℝ) / n * varDist pHat Vlo1 =
          4 * (S : ℝ) * (iota : ℝ) * varDist pHat Vlo1 / n := by ring
      have hrw2 : 4 * (S : ℝ) * (iota : ℝ) / n *
          (2 * varDist p Vlo1 + 2 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) =
          8 * (S : ℝ) * (iota : ℝ) * varDist p Vlo1 / n +
          8 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (iota : ℝ) ^ 2 / n ^ 2 := by ring
      linarith only [hmul, hrw1, hrw2]
    have hsq2 : Real.sqrt (8 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (iota : ℝ) ^ 2 / n ^ 2) =
        2 * Real.sqrt 2 * (H : ℝ) * (S : ℝ) * (iota : ℝ) / n := by
      have h8 : 8 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (iota : ℝ) ^ 2 / n ^ 2 =
          2 * (2 * (H : ℝ) * (S : ℝ) * (iota : ℝ) / n) ^ 2 := by ring
      rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      ring
    calc Real.sqrt X ≤ Real.sqrt (8 * (S : ℝ) * (iota : ℝ) * varDist p Vlo1 / n +
            8 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (iota : ℝ) ^ 2 / n ^ 2) := Real.sqrt_le_sqrt hX_le
      _ ≤ Real.sqrt (8 * (S : ℝ) * (iota : ℝ) * varDist p Vlo1 / n) +
            Real.sqrt (8 * (H : ℝ) ^ 2 * (S : ℝ) ^ 2 * (iota : ℝ) ^ 2 / n ^ 2) :=
          hsqrt_add _ _ (div_nonneg (mul_nonneg (by positivity) (varDist_nonneg hp0)) (le_of_lt hn_pos))
            (by positivity)
      _ = _ := by rw [hsq2]
  have hsqrt_Vlo_pi : Real.sqrt (8 * (S : ℝ) * (iota : ℝ) * varDist p Vlo1 / n) ≤
      2 * varTerm + (1 / (8 * (H : ℝ))) * iprod p W1 +
      16 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
    have htri := sqrt_varDist_triangle (q := p) (u := Vlo1) (v := Vpi1) hp0
    have hvar_diff : varDist p (fun s' => Vlo1 s' - Vpi1 s') ≤ (H : ℝ) * iprod p W1 := by
      refine le_trans (varDist_le_iprod_sq hp1) ?_
      unfold iprod
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s' _ => ?_
      have hv := hV_bounds s'
      have habs_W : |Vlo1 s' - Vpi1 s'| ≤ W1 s' := by
        dsimp only [W1, D1, G1]
        rw [abs_le]
        exact ⟨by linarith only [hv.2.1, hv.2.2.2.2], by linarith only [hv.2.1, hv.2.2.2.2]⟩
      have habs_H : |Vlo1 s' - Vpi1 s'| ≤ (H : ℝ) := by
        rw [abs_le]
        exact ⟨by linarith only [hv.1, hv.2.2.1, hv.2.2.2.2], by linarith only [hv.2.1, hv.2.2.1, hv.2.2.2.1]⟩
      have hsq : (Vlo1 s' - Vpi1 s') ^ 2 ≤ (H : ℝ) * W1 s' := by
        rw [← sq_abs]
        have habs_nn := abs_nonneg (Vlo1 s' - Vpi1 s')
        nlinarith only [habs_nn, habs_W, habs_H]
      have hmul := mul_le_mul_of_nonneg_left hsq (hp0 s')
      linarith only [hmul]
    set c8 : ℝ := 8 * (S : ℝ) * (iota : ℝ) / n
    have hc8_nn : 0 ≤ c8 := by positivity
    have h1 : Real.sqrt (8 * (S : ℝ) * (iota : ℝ) * varDist p Vlo1 / n) ≤
        2 * varTerm + Real.sqrt (c8 * ((H : ℝ) * iprod p W1)) := by
      have hrew1 : 8 * (S : ℝ) * (iota : ℝ) * varDist p Vlo1 / n = c8 * varDist p Vlo1 := by
        dsimp only [c8]; ring
      have hrew2 : 2 * varTerm = Real.sqrt c8 * Real.sqrt (varDist p Vpi1) := by
        dsimp only [varTerm, c8]
        have h4 : 8 * (S : ℝ) * (iota : ℝ) / n = 4 * (2 * (S : ℝ) * (iota : ℝ) / n) := by ring
        have hmul_v : 2 * (S : ℝ) * (iota : ℝ) * varDist p Vpi1 / n =
            (2 * (S : ℝ) * (iota : ℝ) / n) * varDist p Vpi1 := by ring
        rw [h4, Real.sqrt_mul (by norm_num), (show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num),
            hmul_v, Real.sqrt_mul (by positivity)]
        ring
      rw [hrew1, Real.sqrt_mul hc8_nn, Real.sqrt_mul hc8_nn, hrew2]
      have ha := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg c8)
      have hb := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar_diff) (Real.sqrt_nonneg c8)
      linarith only [ha, hb]
    have hamgm : Real.sqrt (c8 * ((H : ℝ) * iprod p W1)) ≤
        (1 / (8 * (H : ℝ))) * iprod p W1 + 16 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
      set A1 := (1 / (4 * (H : ℝ))) * iprod p W1
      set B1 := 32 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n
      have hprod : c8 * ((H : ℝ) * iprod p W1) = A1 * B1 := by dsimp only [c8, A1, B1]; field_simp; ring
      rw [hprod, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hrw : (1 / (8 * (H : ℝ))) * iprod p W1 + 16 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n =
          (A1 + B1) / 2 := by dsimp only [A1, B1]; ring
      rw [hrw]; nlinarith only [sq_nonneg (A1 - B1)]
    linarith only [h1, hamgm]
  -- Step C: Bound <pHat, D1> <= (1 + 1/(4H)) <p, D1> + 3 H^2 S iota / n.
  have hpHat_D1 : iprod pHat D1 ≤
      (1 + 1 / (4 * (H : ℝ))) * iprod p D1 + 3 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
    unfold iprod
    calc ∑ s' : Fin S, pHat s' * D1 s'
        ≤ ∑ s' : Fin S, ((1 + 1 / (4 * (H : ℝ))) * p s' + 3 * (H : ℝ) * (iota : ℝ) / n) * D1 s' :=
          Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_right (hpHat_4H s') (hD1_b s').1
      _ = (1 + 1 / (4 * (H : ℝ))) * (∑ s' : Fin S, p s' * D1 s') +
            ∑ s' : Fin S, (3 * (H : ℝ) * (iota : ℝ) / n) * D1 s' := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s' _ => by ring
      _ ≤ (1 + 1 / (4 * (H : ℝ))) * (∑ s' : Fin S, p s' * D1 s') +
            ∑ _s' : Fin S, (3 * (H : ℝ) * (iota : ℝ) / n) * (H : ℝ) := by
          apply add_le_add_left
          exact Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hD1_b s').2 (by positivity)
      _ = (1 + 1 / (4 * (H : ℝ))) * (∑ s' : Fin S, p s' * D1 s') +
            3 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Step D: Establish (B3) for b = ebBonus.
  refine ⟨hpHat_D1, ?_⟩
  have hX_le : X ≤ 4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) := by
    have hvar_le : varDist pHat Vlo1 ≤ (H : ℝ) ^ 2 :=
      varDist_le_sq_bound hpHat0 hpHat1 (le_of_lt hH_pos)
        (fun s' => ⟨(hV_bounds s').1, by have hv := hV_bounds s'; linarith only [hv.2.1, hv.2.2.1]⟩)
    have hn1_r : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn1
    have h1 : X ≤ 4 * (S : ℝ) * (iota : ℝ) * varDist pHat Vlo1 :=
      div_le_self (mul_nonneg (by positivity) (varDist_nonneg hpHat0)) hn1_r
    have hmul := mul_le_mul_of_nonneg_left hvar_le (show 0 ≤ 4 * (S : ℝ) * (iota : ℝ) by positivity)
    linarith only [h1, hmul]
  have h9a := (lemma9a_sqrtUpper hH hS hK hiota hn1 hnK hX_nn hX_le hTN).2.1
  have hgam_nn : 0 ≤ newtonGam := by unfold newtonGam; norm_num
  have hsig_le : (sqrtUpperWork X ((H : ℝ) * (S : ℝ) * (iota : ℝ) / n) TN).1 ≤
      2 * newtonGam * varTerm + (9 / (64 * (H : ℝ))) * iprod p W1 +
      newtonGam * (16 + (2 * Real.sqrt 2 + 1) / 2) * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
    have h1 : newtonGam * Real.sqrt X ≤
        newtonGam * (2 * varTerm + (1 / (8 * (H : ℝ))) * iprod p W1 +
          16 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n +
          2 * Real.sqrt 2 * (H : ℝ) * (S : ℝ) * (iota : ℝ) / n) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsqrtX_1, hsqrt_Vlo_pi]) hgam_nn
    have hgam8 : newtonGam * (1 / (8 * (H : ℝ))) * iprod p W1 ≤ (9 / (64 * (H : ℝ))) * iprod p W1 := by
      apply mul_le_mul_of_nonneg_right _ hipW1_nn
      rw [show newtonGam * (1 / (8 * (H : ℝ))) = (newtonGam / 8) / (H : ℝ) by ring,
          show 9 / (64 * (H : ℝ)) = (9 / 64 : ℝ) / (H : ℝ) by ring]
      apply div_le_div_of_nonneg_right _ (le_of_lt hH_pos)
      unfold newtonGam; norm_num
    have hH_half : (H : ℝ) ≤ (1 / 2 : ℝ) * (H : ℝ) ^ 2 := by nlinarith only [hH2]
    have hlin_H : (2 * Real.sqrt 2 + 1) * (H : ℝ) * (S : ℝ) * (iota : ℝ) / n ≤
        ((2 * Real.sqrt 2 + 1) / 2) * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
      have hmul := mul_le_mul_of_nonneg_left hH_half (show 0 ≤ (2 * Real.sqrt 2 + 1) * (S : ℝ) * (iota : ℝ) by positivity)
      have hrw1 : (2 * Real.sqrt 2 + 1) * (S : ℝ) * (iota : ℝ) * (H : ℝ) =
          (2 * Real.sqrt 2 + 1) * (H : ℝ) * (S : ℝ) * (iota : ℝ) := by ring
      have hrw2 : (2 * Real.sqrt 2 + 1) * (S : ℝ) * (iota : ℝ) * ((1 / 2 : ℝ) * (H : ℝ) ^ 2) =
          ((2 * Real.sqrt 2 + 1) / 2) * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) := by ring
      linarith only [hmul, hrw1, hrw2]
    have hlin_g := mul_le_mul_of_nonneg_left hlin_H hgam_nn
    have hexp1 : newtonGam * (2 * varTerm + (1 / (8 * (H : ℝ))) * iprod p W1 +
          16 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n +
          2 * Real.sqrt 2 * (H : ℝ) * (S : ℝ) * (iota : ℝ) / n) +
          newtonGam * ((H : ℝ) * (S : ℝ) * (iota : ℝ) / n) =
        2 * newtonGam * varTerm + newtonGam * (1 / (8 * (H : ℝ))) * iprod p W1 +
        newtonGam * 16 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n +
        newtonGam * ((2 * Real.sqrt 2 + 1) * (H : ℝ) * (S : ℝ) * (iota : ℝ) / n) := by ring
    have hexp2 : newtonGam * 16 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n +
        newtonGam * (((2 * Real.sqrt 2 + 1) / 2) * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) =
        newtonGam * (16 + (2 * Real.sqrt 2 + 1) / 2) * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by ring
    linarith only [h9a, h1, hgam8, hlin_g, hexp1, hexp2]
  have hD_term : (1 / (4 * (H : ℝ))) * iprod pHat D1 ≤
      (1 / (4 * (H : ℝ))) * (1 + 1 / (4 * (H : ℝ))) * iprod p D1 +
      (3 / 8 : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
    have h1 := mul_le_mul_of_nonneg_left hpHat_D1 (show 0 ≤ 1 / (4 * (H : ℝ)) by positivity)
    have h2 : (1 / (4 * (H : ℝ))) * (3 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) ≤
        (3 / 8 : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
      have hrew : (1 / (4 * (H : ℝ))) * (3 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) =
          (3 / 4 : ℝ) * (H : ℝ) * (S : ℝ) * (iota : ℝ) / n := by field_simp
      rw [hrew]
      apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
      have hH_half : (H : ℝ) ≤ (1 / 2 : ℝ) * (H : ℝ) ^ 2 := by nlinarith only [hH2]
      have hmul := mul_le_mul_of_nonneg_left hH_half (show 0 ≤ (3 / 4 : ℝ) * (S : ℝ) * (iota : ℝ) by positivity)
      have hrw1 : (3 / 4 : ℝ) * (S : ℝ) * (iota : ℝ) * (H : ℝ) = (3 / 4 : ℝ) * (H : ℝ) * (S : ℝ) * (iota : ℝ) := by ring
      have hrw2 : (3 / 4 : ℝ) * (S : ℝ) * (iota : ℝ) * ((1 / 2 : ℝ) * (H : ℝ) ^ 2) =
          (3 / 8 : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) := by ring
      linarith only [hmul, hrw1, hrw2]
    have hexp : (1 / (4 * (H : ℝ))) * ((1 + 1 / (4 * (H : ℝ))) * iprod p D1 +
          3 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) =
        (1 / (4 * (H : ℝ))) * (1 + 1 / (4 * (H : ℝ))) * iprod p D1 +
        (1 / (4 * (H : ℝ))) * (3 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) := by ring
    linarith only [h1, h2, hexp]
  have hnum := mul_le_mul_of_nonneg_right lemma10_numeric_B3
    (show 0 ≤ (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n by positivity)
  have hb_def : (ebBonus H S iota TN pHat nNat Vlo1 Vhi1).1 =
      (sqrtUpperWork X ((H : ℝ) * (S : ℝ) * (iota : ℝ) / n) TN).1 +
      (1 / (4 * (H : ℝ))) * iprod pHat D1 +
      8 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := rfl
  have hcomb : (newtonGam * (16 + (2 * Real.sqrt 2 + 1) / 2) + 3 / 8 + 8) *
        ((H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) =
      newtonGam * (16 + (2 * Real.sqrt 2 + 1) / 2) * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n +
      (3 / 8 : ℝ) * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n +
      8 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by ring
  have h28 : (28 : ℝ) * ((H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) =
      28 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by ring
  linarith only [hb_def, hsig_le, hD_term, hnum, hcomb, h28]

-- Lemma 10: Coupled one-step recursion (Parts 1, 2, 3).
theorem lemma10_coupled_recursion {H S A K iota TN : ℕ}
    (hH : 2 ≤ H) (hS : 2 ≤ S) (_hA : 0 < A) (hK : 1 ≤ K) (hiota : 1 ≤ iota)
    (hTN : (1024 : ℝ) * (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) ≤ (2 : ℝ) ^ TN)
    (M : MDP H S A) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (Kset : KnownSet H S A) (Phat : Fin H → Fin S → Fin A → Fin S → ℝ)
    (hPhat : ValidKernel Phat Kset) (NB : Fin H → Fin S → Fin A → ℕ)
    -- Assume Lemma 9 bounds at stage h + 1 (we apply on good event).
    (h : Fin H) (hh : h.val + 1 < H)
    (hV_bounds : ∀ s',
      let Vlo1 := ebVlo M As hAs Kset Phat NB iota TN ⟨h.val + 1, hh⟩ s'
      let Vhi1 := ebVhi M As hAs Kset Phat NB iota TN ⟨h.val + 1, hh⟩ s'
      let Vpi1 := trueVal M (ebPiBar M As hAs Kset Phat NB iota TN) ⟨h.val + 1, hh⟩ s'
      0 ≤ Vlo1 ∧ Vlo1 ≤ Vhi1 ∧ Vhi1 ≤ (H : ℝ) ∧ 0 ≤ Vpi1 ∧ Vpi1 ≤ Vhi1)
    (s : Fin S) (a : Fin A) (hm : (s, a) ∈ Kset h)
    (hn1 : 1 ≤ NB h s a) (hnK : NB h s a ≤ K)
    -- Good-event transition bounds at (h, s, a) (Lemma 6.2(b), 6.2(c), 6.3).
    (hpHat_2 : ∀ s', Phat h s a s' ≤ 2 * M.P h s a s' + 2 * (iota : ℝ) / (NB h s a : ℝ))
    (hpHat_4H : ∀ s', Phat h s a s' ≤
      (1 + 1 / (4 * (H : ℝ))) * M.P h s a s' + 3 * (H : ℝ) * (iota : ℝ) / (NB h s a : ℝ))
    (hip_Vhi : |iprod (Phat h s a) (ebVhi M As hAs Kset Phat NB iota TN ⟨h.val + 1, hh⟩) -
        iprod (M.P h s a) (ebVhi M As hAs Kset Phat NB iota TN ⟨h.val + 1, hh⟩)| ≤
      Real.sqrt (2 * (S : ℝ) * (iota : ℝ) *
        varDist (M.P h s a) (ebVhi M As hAs Kset Phat NB iota TN ⟨h.val + 1, hh⟩) / (NB h s a : ℝ)) +
      (H : ℝ) * (S : ℝ) * (iota : ℝ) / (NB h s a : ℝ)) :
    let h1 : Fin H := ⟨h.val + 1, hh⟩
    let Qlo := ebQlo M As hAs Kset Phat NB iota TN
    let Qhi := ebQhi M As hAs Kset Phat NB iota TN
    let Vlo := ebVlo M As hAs Kset Phat NB iota TN
    let Vhi := ebVhi M As hAs Kset Phat NB iota TN
    let piBar := ebPiBar M As hAs Kset Phat NB iota TN
    let D1 : Fin S → ℝ := fun s' => Vhi h1 s' - Vlo h1 s'
    let G1 : Fin S → ℝ := fun s' => Vhi h1 s' - trueVal M piBar h1 s'
    let W1 : Fin S → ℝ := fun s' => D1 s' + G1 s'
    let p := M.P h s a
    let n : ℝ := (NB h s a : ℝ)
    let varTerm : ℝ := Real.sqrt (2 * (S : ℝ) * (iota : ℝ) * varDist p (trueVal M piBar h1) / n)
    -- Part 1
    (Qhi h s a - Qlo h s a ≤
      (1 + 1 / (H : ℝ)) * iprod p D1 + (9 / (32 * (H : ℝ))) * iprod p W1 +
      4 * newtonGam * varTerm + 59 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) ∧
    -- Part 2
    (Qhi h s a - trueQ M piBar h s a ≤
      iprod p G1 + (5 / (8 * (H : ℝ))) * iprod p W1 +
      (1 + 2 * newtonGam) * varTerm + 33 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) ∧
    -- Part 3 (for Qhi - Qlo, and for W_h(s) when a = piBar h s)
    (Qhi h s a - Qlo h s a ≤
      (1 + 2 / (H : ℝ)) * iprod p W1 +
      min (2 * (H : ℝ)) ((701 / 100 : ℝ) * varTerm + 92 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n)) ∧
    (a = piBar h s →
      0 ≤ Vlo h s → Vhi h s ≤ (H : ℝ) → 0 ≤ trueVal M piBar h s →
      (Vhi h s - Vlo h s) + (Vhi h s - trueVal M piBar h s) ≤
        (1 + 2 / (H : ℝ)) * iprod p W1 +
        min (2 * (H : ℝ)) ((701 / 100 : ℝ) * varTerm + 92 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n)) := by
  intro h1 Qlo Qhi Vlo Vhi piBar D1 G1 W1 p n varTerm
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hiota_pos : (0 : ℝ) < (iota : ℝ) := by exact_mod_cast (by omega : 0 < iota)
  have hn_pos : (0 : ℝ) < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < NB h s a)
  have hp0 : ∀ s', 0 ≤ p s' := fun s' => M.P_nonneg h s a s'
  have hp1 : ∑ s', p s' = 1 := M.P_sum_one h s a
  have hpHat0 : ∀ s', 0 ≤ Phat h s a s' := (hPhat h s a hm).1
  have hpHat1 : ∑ s', Phat h s a s' = 1 := (hPhat h s a hm).2
  have hD1_b : ∀ s', 0 ≤ D1 s' ∧ D1 s' ≤ (H : ℝ) := fun s' => by
    have hv := hV_bounds s'; dsimp only [D1]; exact ⟨by linarith only [hv.2.1], by linarith only [hv.1, hv.2.2.1]⟩
  have hG1_b : ∀ s', 0 ≤ G1 s' ∧ G1 s' ≤ (H : ℝ) := fun s' => by
    have hv := hV_bounds s'; dsimp only [G1]; exact ⟨by linarith only [hv.2.2.2.2], by linarith only [hv.2.2.1, hv.2.2.2.1]⟩
  have hW1_nn : ∀ s', 0 ≤ W1 s' := fun s' => add_nonneg (hD1_b s').1 (hG1_b s').1
  have hD1_le_W1 : ∀ s', D1 s' ≤ W1 s' := fun s' => by dsimp only [W1]; linarith only [(hG1_b s').1]
  have hG1_le_W1 : ∀ s', G1 s' ≤ W1 s' := fun s' => by dsimp only [W1]; linarith only [(hD1_b s').1]
  have hipD1_nn : 0 ≤ iprod p D1 := iprod_nonneg hp0 (fun s' => (hD1_b s').1)
  have hipG1_nn : 0 ≤ iprod p G1 := iprod_nonneg hp0 (fun s' => (hG1_b s').1)
  have hipW1_nn : 0 ≤ iprod p W1 := iprod_nonneg hp0 hW1_nn
  have hipD1_le_W1 : iprod p D1 ≤ iprod p W1 := iprod_mono hp0 hD1_le_W1
  have hipG1_le_W1 : iprod p G1 ≤ iprod p W1 := iprod_mono hp0 hG1_le_W1
  set b : ℝ := (ebBonus H S iota TN (Phat h s a) (NB h s a) (Vlo h1) (Vhi h1)).1
  obtain ⟨hpHat_D1, hB3⟩ :
      (iprod (Phat h s a) D1 ≤
        (1 + 1 / (4 * (H : ℝ))) * iprod p D1 + 3 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) ∧
      (b ≤ 2 * newtonGam * varTerm + (9 / (64 * (H : ℝ))) * iprod p W1 +
        (1 / (4 * (H : ℝ))) * (1 + 1 / (4 * (H : ℝ))) * iprod p D1 +
        28 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) :=
    lemma10_bonus_bound hH hS hK hiota hn1 hnK hTN
      hp0 hp1 hpHat0 hpHat1 hV_bounds hpHat_2 hpHat_4H
  -- Part 1: Qhi - Qlo <= <pHat, D1> + 2 b.
  have hQdiff_raw : Qhi h s a - Qlo h s a ≤ iprod (Phat h s a) D1 + 2 * b := by
    have hQhi_le : Qhi h s a ≤ M.r h s a + iprod (Phat h s a) (Vhi h1) + b := by
      dsimp only [Qhi, ebQhi, Vlo, Vhi, ebVlo, ebVhi, h1, b]
      rw [if_pos hh, if_pos hm]
      exact min_le_right _ _
    have hQlo_ge : M.r h s a + iprod (Phat h s a) (Vlo h1) - b ≤ Qlo h s a := by
      dsimp only [Qlo, ebQlo, Vlo, Vhi, ebVlo, ebVhi, h1, b]
      rw [if_pos hh, if_pos hm]
      exact le_max_right _ _
    have hsub : iprod (Phat h s a) (Vhi h1) - iprod (Phat h s a) (Vlo h1) = iprod (Phat h s a) D1 :=
      (iprod_sub _ _ _).symm
    linarith only [hQhi_le, hQlo_ge, hsub]
  have hPart1 : Qhi h s a - Qlo h s a ≤
      (1 + 1 / (H : ℝ)) * iprod p D1 + (9 / (32 * (H : ℝ))) * iprod p W1 +
      4 * newtonGam * varTerm + 59 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
    have hcoeffD : (1 + 1 / (2 * (H : ℝ))) * (1 + 1 / (4 * (H : ℝ))) ≤ 1 + 1 / (H : ℝ) := by
      have hdiff : (1 + 1 / (H : ℝ)) - (1 + 1 / (2 * (H : ℝ))) * (1 + 1 / (4 * (H : ℝ))) =
          (2 * (H : ℝ) - 1) / (8 * (H : ℝ) ^ 2) := by field_simp; ring
      have hnn : 0 ≤ (2 * (H : ℝ) - 1) / (8 * (H : ℝ) ^ 2) := div_nonneg (by linarith only [hH2]) (by positivity)
      linarith only [hdiff, hnn]
    have hDmul := mul_le_mul_of_nonneg_right hcoeffD hipD1_nn
    have hrewD : (1 + 1 / (4 * (H : ℝ))) * iprod p D1 +
        2 * ((1 / (4 * (H : ℝ))) * (1 + 1 / (4 * (H : ℝ))) * iprod p D1) =
        (1 + 1 / (2 * (H : ℝ))) * (1 + 1 / (4 * (H : ℝ))) * iprod p D1 := by ring
    have hrewW : 2 * ((9 / (64 * (H : ℝ))) * iprod p W1) = (9 / (32 * (H : ℝ))) * iprod p W1 := by ring
    have hrew59 : 3 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n +
        2 * (28 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) =
        59 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by ring
    linarith only [hQdiff_raw, hpHat_D1, hB3, hDmul, hrewD, hrewW, hrew59]
  -- Part 2: Qhi - trueQ piBar <= <p, G1> + <pHat - p, Vhi1> + b.
  have hPart2 : Qhi h s a - trueQ M piBar h s a ≤
      iprod p G1 + (5 / (8 * (H : ℝ))) * iprod p W1 +
      (1 + 2 * newtonGam) * varTerm + 33 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
    have hQhi_le : Qhi h s a ≤ M.r h s a + iprod (Phat h s a) (Vhi h1) + b := by
      dsimp only [Qhi, ebQhi, Vlo, Vhi, ebVlo, ebVhi, h1, b]
      rw [if_pos hh, if_pos hm]
      exact min_le_right _ _
    have htrueQ_eq : trueQ M piBar h s a = M.r h s a + iprod p (trueVal M piBar h1) := by
      unfold trueQ qFun trueVal valFun iprod p
      simp [hh, fullKnownSet, h1]
    have hsubG : iprod p (Vhi h1) - iprod p (trueVal M piBar h1) = iprod p G1 :=
      (iprod_sub _ _ _).symm
    -- Bound <pHat - p, Vhi1> <= varTerm + (1/(8H)) <p, G1> + 4 H^2 S iota / n + H S iota / n.
    have hip_bound : iprod (Phat h s a) (Vhi h1) - iprod p (Vhi h1) ≤
        varTerm + (1 / (8 * (H : ℝ))) * iprod p G1 +
        4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n + (H : ℝ) * (S : ℝ) * (iota : ℝ) / n := by
      have hip_le := (abs_le.mp hip_Vhi).2
      have htri := sqrt_varDist_triangle (q := p) (u := Vhi h1) (v := trueVal M piBar h1) hp0
      have hvar_G1 : varDist p G1 ≤ (H : ℝ) * iprod p G1 := by
        refine le_trans (varDist_le_iprod_sq hp1) ?_
        unfold iprod; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s' _ => ?_
        have hsq : (G1 s') ^ 2 ≤ (H : ℝ) * G1 s' := by nlinarith only [(hG1_b s').1, (hG1_b s').2]
        have hmul := mul_le_mul_of_nonneg_left hsq (hp0 s')
        linarith only [hmul]
      set c2 : ℝ := 2 * (S : ℝ) * (iota : ℝ) / n
      have hc2_nn : 0 ≤ c2 := by positivity
      have hsqrt_le : Real.sqrt (2 * (S : ℝ) * (iota : ℝ) * varDist p (Vhi h1) / n) ≤
          varTerm + Real.sqrt (c2 * ((H : ℝ) * iprod p G1)) := by
        have hrew1 : 2 * (S : ℝ) * (iota : ℝ) * varDist p (Vhi h1) / n = c2 * varDist p (Vhi h1) := by
          dsimp only [c2]; ring
        have hrew2 : 2 * (S : ℝ) * (iota : ℝ) * varDist p (trueVal M piBar h1) / n =
            c2 * varDist p (trueVal M piBar h1) := by dsimp only [c2]; ring
        rw [hrew1, Real.sqrt_mul hc2_nn, Real.sqrt_mul hc2_nn]
        dsimp only [varTerm]
        rw [hrew2, Real.sqrt_mul hc2_nn]
        have ha := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg c2)
        have hb := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar_G1) (Real.sqrt_nonneg c2)
        linarith only [ha, hb]
      have hamgm : Real.sqrt (c2 * ((H : ℝ) * iprod p G1)) ≤
          (1 / (8 * (H : ℝ))) * iprod p G1 + 4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
        set A1 := (1 / (4 * (H : ℝ))) * iprod p G1
        set B1 := 8 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n
        have hprod : c2 * ((H : ℝ) * iprod p G1) = A1 * B1 := by dsimp only [c2, A1, B1]; field_simp; ring
        rw [hprod, Real.sqrt_le_iff]
        have hA1_nn : 0 ≤ A1 := by dsimp only [A1]; positivity
        have hB1_nn : 0 ≤ B1 := by dsimp only [B1]; positivity
        refine ⟨by positivity, ?_⟩
        have hrw : (1 / (8 * (H : ℝ))) * iprod p G1 + 4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n =
            (A1 + B1) / 2 := by dsimp only [A1, B1]; ring
        rw [hrw]; nlinarith only [sq_nonneg (A1 - B1)]
      linarith only [hip_le, hsqrt_le, hamgm]
    have hcoeffD : (1 / (4 * (H : ℝ))) * (1 + 1 / (4 * (H : ℝ))) ≤ 3 / (8 * (H : ℝ)) := by
      have hdiff : 3 / (8 * (H : ℝ)) - (1 / (4 * (H : ℝ))) * (1 + 1 / (4 * (H : ℝ))) =
          (2 * (H : ℝ) - 1) / (16 * (H : ℝ) ^ 2) := by field_simp; ring
      have hnn : 0 ≤ (2 * (H : ℝ) - 1) / (16 * (H : ℝ) ^ 2) := div_nonneg (by linarith only [hH2]) (by positivity)
      linarith only [hdiff, hnn]
    have hD_le := mul_le_mul_of_nonneg_right hcoeffD hipD1_nn
    have hW_comb : (1 / (8 * (H : ℝ))) * iprod p G1 + (3 / (8 * (H : ℝ))) * iprod p D1 +
        (9 / (64 * (H : ℝ))) * iprod p W1 ≤ (5 / (8 * (H : ℝ))) * iprod p W1 := by
      have h1 : (1 / (8 * (H : ℝ))) * iprod p G1 ≤ (3 / (8 * (H : ℝ))) * iprod p G1 := by
        apply mul_le_mul_of_nonneg_right _ hipG1_nn
        have : 1 / (8 * (H : ℝ)) ≤ 3 / (8 * (H : ℝ)) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        exact this
      have hsumWG : iprod p D1 + iprod p G1 = iprod p W1 := (iprod_add p D1 G1).symm
      have hrew1 : (3 / (8 * (H : ℝ))) * iprod p G1 + (3 / (8 * (H : ℝ))) * iprod p D1 =
          (3 / (8 * (H : ℝ))) * iprod p W1 := by rw [← hsumWG]; ring
      have hrew2 : (3 / (8 * (H : ℝ))) * iprod p W1 + (9 / (64 * (H : ℝ))) * iprod p W1 =
          (33 / (64 * (H : ℝ))) * iprod p W1 := by ring
      have h33 : (33 / (64 * (H : ℝ))) * iprod p W1 ≤ (5 / (8 * (H : ℝ))) * iprod p W1 := by
        apply mul_le_mul_of_nonneg_right _ hipW1_nn
        rw [show 5 / (8 * (H : ℝ)) = 40 / (64 * (H : ℝ)) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h1, hrew1, hrew2, h33]
    have hH_le_H2 : (H : ℝ) * (S : ℝ) * (iota : ℝ) / n ≤ (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
      have hHle : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH2]
      have hmul := mul_le_mul_of_nonneg_right hHle (show 0 ≤ (S : ℝ) * (iota : ℝ) by positivity)
      linarith only [hmul]
    have hrew33 : 4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n +
        (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n +
        28 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n =
        33 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by ring
    have hrewVar : varTerm + 2 * newtonGam * varTerm = (1 + 2 * newtonGam) * varTerm := by ring
    linarith only [hQhi_le, htrueQ_eq, hsubG, hip_bound, hB3, hD_le, hW_comb, hH_le_H2, hrew33, hrewVar]
  -- Part 3: both Qhi - Qlo and W_h(s) (at a = piBar h s) satisfy the coupled min(2H, ...) bound.
  have hvar_nn : 0 ≤ varTerm := Real.sqrt_nonneg _
  have hgam_le : 1 + 6 * newtonGam ≤ (701 / 100 : ℝ) := lemma10_numeric_gam
  have h4gam_le : 4 * newtonGam ≤ (701 / 100 : ℝ) := by unfold newtonGam; norm_num
  have hPart3_Q : Qhi h s a - Qlo h s a ≤
      (1 + 2 / (H : ℝ)) * iprod p W1 +
      min (2 * (H : ℝ)) ((701 / 100 : ℝ) * varTerm + 92 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) := by
    have hQ_le_2H : Qhi h s a - Qlo h s a ≤ 2 * (H : ℝ) := by
      have hq1 : Qhi h s a ≤ (H : ℝ) := by simp only [Qhi, ebQhi, hh, hm, ↓reduceIte]; exact min_le_left _ _
      have hq0 : 0 ≤ Qlo h s a := by simp only [Qlo, ebQlo, hh, hm, ↓reduceIte]; exact le_max_left _ _
      linarith only [hq1, hq0, hH_pos]
    have hQ_le_rhs : Qhi h s a - Qlo h s a ≤
        (1 + 2 / (H : ℝ)) * iprod p W1 +
        ((701 / 100 : ℝ) * varTerm + 92 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) := by
      have h1 : (1 + 1 / (H : ℝ)) * iprod p D1 + (9 / (32 * (H : ℝ))) * iprod p W1 ≤
          (1 + 2 / (H : ℝ)) * iprod p W1 := by
        have ha : (1 + 1 / (H : ℝ)) * iprod p D1 ≤ (1 + 1 / (H : ℝ)) * iprod p W1 :=
          mul_le_mul_of_nonneg_left hipD1_le_W1 (by positivity)
        have hb : (1 + 1 / (H : ℝ)) + 9 / (32 * (H : ℝ)) ≤ 1 + 2 / (H : ℝ) := by
          have h9 : 9 / (32 * (H : ℝ)) ≤ 1 / (H : ℝ) := by
            rw [show 1 / (H : ℝ) = 32 / (32 * (H : ℝ)) by ring]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
          have h2H : 2 / (H : ℝ) = 1 / (H : ℝ) + 1 / (H : ℝ) := by ring
          linarith only [h9, h2H]
        have hc := mul_le_mul_of_nonneg_right hb hipW1_nn
        linarith only [ha, hc]
      have h2 := mul_le_mul_of_nonneg_right h4gam_le hvar_nn
      have h3 : 59 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n ≤
          92 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
        have : 0 ≤ (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) := by positivity
        nlinarith only [this]
      linarith only [hPart1, h1, h2, h3]
    have hA_nn : 0 ≤ (1 + 2 / (H : ℝ)) * iprod p W1 := mul_nonneg (by positivity) hipW1_nn
    rw [add_min]
    exact le_min (by linarith only [hQ_le_2H, hA_nn]) hQ_le_rhs
  refine ⟨hPart1, hPart2, hPart3_Q, fun ha hVlo0 hVhiH hVpi0 => ?_⟩
  subst ha
  have hQhi_eq : Qhi h s (piBar h s) = Vhi h s := ebQhi_piBar_eq_Vhi M As hAs Kset Phat NB iota TN h s
  have hQlo_le : Qlo h s (piBar h s) ≤ Vlo h s := by
    dsimp only [Vlo]; rw [ebVlo_eq_sup']
    exact Finset.le_sup' (Qlo h s) (ebPiBar_mem M As hAs Kset Phat NB iota TN h s)
  have htv_eq : trueQ M piBar h s (piBar h s) = trueVal M piBar h s := by
    unfold trueQ trueVal valFun
    exact (valFunNat_eq_qFun M.P (fullKnownSet H S A) M.r piBar h s).symm
  have hW_le_2H : (Vhi h s - Vlo h s) + (Vhi h s - trueVal M piBar h s) ≤ 2 * (H : ℝ) := by
    linarith only [hVlo0, hVhiH, hVpi0]
  have hW_le_rhs : (Vhi h s - Vlo h s) + (Vhi h s - trueVal M piBar h s) ≤
      (1 + 2 / (H : ℝ)) * iprod p W1 +
      ((701 / 100 : ℝ) * varTerm + 92 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n) := by
    have hsum12 : (Vhi h s - Vlo h s) + (Vhi h s - trueVal M piBar h s) ≤
        (Qhi h s (piBar h s) - Qlo h s (piBar h s)) +
        (Qhi h s (piBar h s) - trueQ M piBar h s (piBar h s)) := by
      linarith only [hQhi_eq, hQlo_le, htv_eq]
    have hsumDG : iprod p D1 + iprod p G1 = iprod p W1 := (iprod_add p D1 G1).symm
    have hcoeffW : (1 + 1 / (H : ℝ)) * iprod p D1 + iprod p G1 +
        (9 / (32 * (H : ℝ))) * iprod p W1 + (5 / (8 * (H : ℝ))) * iprod p W1 ≤
        (1 + 2 / (H : ℝ)) * iprod p W1 := by
      have h1 : (1 / (H : ℝ)) * iprod p D1 ≤ (1 / (H : ℝ)) * iprod p W1 :=
        mul_le_mul_of_nonneg_left hipD1_le_W1 (by positivity)
      have hrew : (1 + 1 / (H : ℝ)) * iprod p D1 + iprod p G1 =
          iprod p W1 + (1 / (H : ℝ)) * iprod p D1 := by rw [← hsumDG]; ring
      have hfrac : 1 / (H : ℝ) + 9 / (32 * (H : ℝ)) + 5 / (8 * (H : ℝ)) ≤ 2 / (H : ℝ) := by
        rw [show 1 / (H : ℝ) + 9 / (32 * (H : ℝ)) + 5 / (8 * (H : ℝ)) = 61 / (32 * (H : ℝ)) by ring,
            show 2 / (H : ℝ) = 64 / (32 * (H : ℝ)) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have hm := mul_le_mul_of_nonneg_right hfrac hipW1_nn
      linarith only [h1, hrew, hm]
    have hvar_le := mul_le_mul_of_nonneg_right hgam_le hvar_nn
    have hrewVar : 4 * newtonGam * varTerm + (1 + 2 * newtonGam) * varTerm =
        (1 + 6 * newtonGam) * varTerm := by ring
    have hrew92 : 59 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n +
        33 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n =
        92 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) / n := by ring
    linarith only [hsum12, hPart1, hPart2, hcoeffW, hvar_le, hrewVar, hrew92]
  have hA_nn : 0 ≤ (1 + 2 / (H : ℝ)) * iprod p W1 := mul_nonneg (by positivity) hipW1_nn
  rw [add_min]
  exact le_min (by linarith only [hW_le_2H, hA_nn]) hW_le_rhs

-- ============================================================================
-- Section 4: Lemma 12 (Master Unrolling & Phase B Error) and Lemma 13 (Regret)
-- ============================================================================

noncomputable def Bm (H S A iota Km : ℕ) : ℝ :=
  10000 * Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (iota : ℝ) / (Km : ℝ)) +
  20000000 * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (iota : ℝ) / (Km : ℝ)

-- Abstract Phase B good-event interface bundling all epoch-m hypotheses on E.
structure PhaseBData (H S A K : ℕ) where
  hH : 2 ≤ H
  hS : 2 ≤ S
  hA : 2 ≤ A
  hK : 1 ≤ K
  M : MDP H S A
  As : SurvSet H S A
  hAs : ValidSurvSet As
  hpiStar : InSurvSet As (piStar M (by omega))
  -- Phase A objects & Lemma 8 outputs
  KA : KnownSet H S A
  PhatA : Fin H → Fin S → Fin A → Fin S → ℝ
  NA : Fin H → Fin S → Fin A → ℕ
  -- Phase B objects
  KB : KnownSet H S A
  PhatB : Fin H → Fin S → Fin A → Fin S → ℝ
  NB : Fin H → Fin S → Fin A → ℕ
  LB : ℕ
  Km : ℕ
  iota : ℕ
  TN : ℕ
  muRaw : List (Policy H S A × ℝ)
  -- Parameter bounds
  hiota : 1 ≤ iota
  hLB_pos : 0 < LB
  hKm_pos : 0 < Km
  hLB_ge : (Km : ℝ) / 2 ≤ (LB : ℝ)
  hTN : (1024 : ℝ) * (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) ≤ (2 : ℝ) ^ TN
  -- Kernels & known sets
  hPhatA : ValidKernel PhatA KA
  hPhatB : ValidKernel PhatB KB
  hKB_sub : KnownSub KB KA
  hKB_def : ∀ h : Fin H, h.val + 1 < H → ∀ s a,
    (s, a) ∈ KB h ↔ (s, a) ∈ KA h ∧ NB_min H S iota ≤ NB h s a
  hNB_le_K : ∀ h : Fin H, h.val + 1 < H → ∀ s a, (s, a) ∈ KB h → 1 ≤ NB h s a ∧ NB h s a ≤ K
  -- Phase A transfer & Lemma 8 conclusions
  hNA_min : ∀ h : Fin H, h.val + 1 < H → ∀ s a, (s, a) ∈ KA h → NA_min H S iota ≤ NA h s a
  hkerA_P : ∀ (h : Fin H), h.val + 1 < H → ∀ s a, (s, a) ∈ KA h → ∀ s' : Fin S,
    M.P h s a s' ≤ (1 + 1 / (H : ℝ)) * PhatA h s a s' + 3 * (H : ℝ) * (iota : ℝ) / (NA h s a : ℝ)
  hkerA_Phat : ∀ (h : Fin H), h.val + 1 < H → ∀ s a, (s, a) ∈ KA h → ∀ s' : Fin S,
    PhatA h s a s' ≤ (1 + 1 / (H : ℝ)) * M.P h s a s' + 3 * (H : ℝ) * (iota : ℝ) / (NA h s a : ℝ)
  hPsiA_bound : ∀ π, InSurvSet As π →
    invCountPot M.s1 PhatA KA NA π (H - 1) ≤
      260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (Km : ℝ)
  hEscA_bound : ∀ π, InSurvSet As π →
    (∑ t ∈ Finset.range (H - 1),
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if (s, a) ∉ KA ⟨t, ht⟩ then occSA M.s1 M.P KA π ⟨t, ht⟩ s a else 0
      else 0) ≤
    620000 * (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) * (iota : ℝ) / (Km : ℝ)
  -- Phase B mixture muRaw properties (Lemma 2 + Lemma 3.1 + Lemma 3.3 + E_count)
  hmu_mem : ∀ e ∈ muRaw, InSurvSet As e.1 ∧ 0 < e.2
  hmu_sum : (muRaw.map Prod.snd).sum = 1
  hmu_gopt : ∀ σ, InSurvSet As σ →
    (∑ t ∈ Finset.range (H - 1),
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if (s, a) ∈ KA ⟨t, ht⟩ then
            occSA M.s1 PhatA KA σ ⟨t, ht⟩ s a /
              ((muRaw.map (fun e => e.2 * occSA M.s1 PhatA KA e.1 ⟨t, ht⟩ s a)).sum +
                32 * (iota : ℝ) / (LB : ℝ))
          else 0
      else 0) ≤ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ)
  hNB_count_lo : ∀ h : Fin H, h.val + 1 < H → ∀ s a,
    let dMuTrue := (muRaw.map (fun e => e.2 * occSA M.s1 M.P KA e.1 h s a)).sum
    (32 * (iota : ℝ) / (LB : ℝ) ≤ dMuTrue →
      (LB : ℝ) / 8 * dMuTrue ≤ (NB h s a : ℝ))
  -- Phase B empirical transition concentration on KB (Lemma 6.2 & 6.3)
  hB_trans_2 : ∀ h : Fin H, h.val + 1 < H → ∀ s a, (s, a) ∈ KB h → ∀ s',
    PhatB h s a s' ≤ 2 * M.P h s a s' + 2 * (iota : ℝ) / (NB h s a : ℝ)
  hB_trans_4H : ∀ h : Fin H, h.val + 1 < H → ∀ s a, (s, a) ∈ KB h → ∀ s',
    PhatB h s a s' ≤ (1 + 1 / (4 * (H : ℝ))) * M.P h s a s' + 3 * (H : ℝ) * (iota : ℝ) / (NB h s a : ℝ)
  hB_ip_pHat : ∀ h : Fin H, h.val + 1 < H → ∀ s a, (s, a) ∈ KB h →
    ∀ V : Fin S → ℝ, (∀ s', 0 ≤ V s' ∧ V s' ≤ (H : ℝ)) →
      |iprod (PhatB h s a) V - iprod (M.P h s a) V| ≤
        Real.sqrt (4 * (S : ℝ) * (iota : ℝ) * varDist (PhatB h s a) V / (NB h s a : ℝ)) +
        4 * (H : ℝ) * (S : ℝ) * (iota : ℝ) / (NB h s a : ℝ)
  hB_ip_p : ∀ h : Fin H, h.val + 1 < H → ∀ s a, (s, a) ∈ KB h →
    ∀ V : Fin S → ℝ, (∀ s', 0 ≤ V s' ∧ V s' ≤ (H : ℝ)) →
      |iprod (PhatB h s a) V - iprod (M.P h s a) V| ≤
        Real.sqrt (2 * (S : ℝ) * (iota : ℝ) * varDist (M.P h s a) V / (NB h s a : ℝ)) +
        (H : ℝ) * (S : ℝ) * (iota : ℝ) / (NB h s a : ℝ)

-- Helper: (B4) transfer bound for Phase B mixture muRaw.
lemma phaseB_B4 {H S A K : ℕ} (D : PhaseBData H S A K)
    (h : Fin H) (hh : h.val + 1 < H) (s : Fin S) (a : Fin A) :
    (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 h s a)).sum ≤
    Real.exp 1 * (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.M.P D.KA e.1 h s a)).sum +
    6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
      (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) := by
  have hP_K : ValidKernel D.M.P D.KA := D.M.validKernel D.KA
  have hle := list_map_sum_le_lin D.muRaw
    (fun e => occSA D.M.s1 D.PhatA D.KA e.1 h s a)
    (fun e => occSA D.M.s1 D.M.P D.KA e.1 h s a)
    (fun e => e.2) (Real.exp 1)
    (6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
      (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)))
    (by
      intro e he
      have hm := D.hmu_mem e he
      refine ⟨le_of_lt hm.2, ?_⟩
      have htr := transfer_single_stage_indicator D.hH D.M.s1 D.hPhatA hP_K D.NA
        (Nat.cast_nonneg D.iota) D.hkerA_Phat h
        (fun x b => if x = s ∧ b = a then 1 else 0)
        (fun x b => by dsimp only; split_ifs <;> norm_num)
        (fun x b => by dsimp only; split_ifs <;> norm_num) e.1
      have hcoll : ∀ Q : Fin H → Fin S → Fin A → Fin S → ℝ,
          (∑ x : Fin S, ∑ b : Fin A, occSA D.M.s1 Q D.KA e.1 h x b *
            (if x = s ∧ b = a then (1 : ℝ) else 0)) = occSA D.M.s1 Q D.KA e.1 h s a := by
        intro Q
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hne; simp [hne]
          · intro h1; exact absurd (Finset.mem_univ _) h1
        · intro x _ hne; apply Finset.sum_eq_zero; intro b _; simp [hne]
        · intro h1; exact absurd (Finset.mem_univ _) h1
      rw [hcoll D.PhatA, hcoll D.M.P] at htr
      have heq := (lemma7_4_potential_equiv D.hH (by have := D.hS; omega) D.M.s1 hP_K D.hPhatA
        D.NA D.hiota D.hNA_min D.hkerA_P D.hkerA_Phat e.1 (by omega : h.val ≤ H - 1)).1
      have hmono := invCountPot_mono_len D.M.s1 D.hPhatA D.NA e.1 (by omega : h.val ≤ H - 1)
      have hpsi := le_trans hmono (D.hPsiA_bound e.1 hm.1)
      have hpot : invCountPot D.M.s1 D.M.P D.KA D.NA e.1 h.val ≤
          2 * Real.exp 1 * (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) :=
        le_trans heq (mul_le_mul_of_nonneg_left hpsi (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hpot
        (show 0 ≤ 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) by positivity)
      have hrw : 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
          (2 * Real.exp 1 * (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ))) =
          6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
          (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) := by ring
      linarith only [htr, hmul, hrw])
  rw [D.hmu_sum, mul_one] at hle
  exact hle

-- Explicit numeric inequalities for Lemma 12 constants.
lemma lemma12_numeric_consts :
    let C_psiB : ℝ := 128 * Real.exp 1 ^ 2 + 780 * Real.exp 1 ^ 3
    let tauCoeff : ℝ := 6 * Real.exp 1 * (260 * Real.exp 1 ^ 2) + 5
    C_psiB ≤ 16613 ∧
    tauCoeff ≤ 31343 ∧
    Real.exp 1 ^ 2 * ((701 / 100 : ℝ) * Real.sqrt (2 * C_psiB)) ≤ 10000 ∧
    Real.exp 1 ^ 2 * (92 * C_psiB / 16 + 1240000 / 2 +
      2 * (Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4)) ≤ 20000000 := by
  intro C_psiB tauCoeff
  have he1 : (2.718 : ℝ) < Real.exp 1 := by
    have h := exp_one_gt_2718; linarith only [h]
  have he2 : Real.exp 1 < (2.71829 : ℝ) := by
    have h := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) (n := 8) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith only [h]
  have he2_lt : Real.exp 1 ^ 2 < 7.38911 := by nlinarith only [he1, he2]
  have he3_lt : Real.exp 1 ^ 3 < 20.0858 := by nlinarith only [he1, he2, he2_lt]
  have hCpsi : C_psiB ≤ 16613 := by
    dsimp only [C_psiB]; nlinarith only [he2_lt, he3_lt]
  have htau : tauCoeff ≤ 31343 := by
    dsimp only [tauCoeff]
    have h1 : 6 * Real.exp 1 * (260 * Real.exp 1 ^ 2) = 1560 * Real.exp 1 ^ 3 := by ring
    linarith only [h1, he3_lt]
  have hvar : Real.exp 1 ^ 2 * ((701 / 100 : ℝ) * Real.sqrt (2 * C_psiB)) ≤ 10000 := by
    have hsq : Real.sqrt (2 * C_psiB) ≤ (183 : ℝ) := by
      rw [Real.sqrt_le_iff]; constructor; norm_num; linarith only [hCpsi]
    have hnn : 0 ≤ Real.exp 1 ^ 2 := by positivity
    nlinarith only [he2_lt, hsq, hnn]
  have hlow : Real.exp 1 ^ 2 * (92 * C_psiB / 16 + 1240000 / 2 +
      2 * (Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4)) ≤ 20000000 := by
    have hinner1 : 2 * (2 * Real.exp 1 * tauCoeff + 2) < 340900 := by
      have htau_nn : 0 ≤ tauCoeff := by dsimp only [tauCoeff]; positivity
      nlinarith only [he2, htau, htau_nn]
    have hinner2 : Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) < 926910 := by
      have hpos : 0 ≤ 2 * (2 * Real.exp 1 * tauCoeff + 2) := by
        dsimp only [tauCoeff]; positivity
      nlinarith only [he1, he2, hinner1, hpos]
    have hinner3 : 92 * C_psiB / 16 + 1240000 / 2 +
        2 * (Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4) < 2577200 := by
      linarith only [hCpsi, hinner2, he3_lt]
    have hnn : 0 ≤ Real.exp 1 ^ 2 := by positivity
    nlinarith only [he2_lt, hinner3, hnn]
  exact ⟨hCpsi, htau, hvar, hlow⟩

-- Claim A of Lemma 12: G^B subset KB and inverse-count sum on G^B.
private lemma lemma12_claim_A {H S A K : ℕ} (D : PhaseBData H S A K)
    (σ : Policy H S A) (hσ : InSurvSet D.As σ) :
    let tauB : ℝ := 6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
        (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) +
      (8 * (NB_min H S D.iota : ℝ) + 32 * (D.iota : ℝ)) / (D.LB : ℝ)
    let etaB : ℝ := 32 * (D.iota : ℝ) / (D.LB : ℝ)
    let isGB : (t : ℕ) → (ht : t < H) → Fin S → Fin A → Prop := fun t ht s a =>
      (s, a) ∈ D.KA ⟨t, ht⟩ ∧
      tauB ≤ (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.M.P D.KA e.1 ⟨t, ht⟩ s a)).sum ∧
      etaB ≤ (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, ht⟩ s a)).sum
    (∀ (t : ℕ) (ht : t + 1 < H) s a, isGB t (by omega) s a → (s, a) ∈ D.KB ⟨t, by omega⟩) ∧
    (∑ t ∈ Finset.range (H - 1),
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
      else 0) ≤
    (128 * Real.exp 1 ^ 2 + 780 * Real.exp 1 ^ 3) * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) := by
  classical
  intro tauB etaB isGB
  have hP_KA : ValidKernel D.M.P D.KA := D.M.validKernel D.KA
  have hP_KB : ValidKernel D.M.P D.KB := D.M.validKernel D.KB
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by have := D.hH; omega : 0 < H)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by have := D.hS; omega : 0 < S)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by have := D.hA; omega : 0 < A)
  have hLB_pos : (0 : ℝ) < (D.LB : ℝ) := by exact_mod_cast D.hLB_pos
  have hKm_pos : (0 : ℝ) < (D.Km : ℝ) := by exact_mod_cast D.hKm_pos
  have hiota_pos : (0 : ℝ) < (D.iota : ℝ) := by exact_mod_cast (by have := D.hiota; omega : 0 < D.iota)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast D.hH
  have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast D.hS
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast D.hA
  have h1_LB : 1 / (D.LB : ℝ) ≤ 2 / (D.Km : ℝ) := by
    rw [div_le_div_iff₀ hLB_pos hKm_pos]
    linarith only [D.hLB_ge]
  -- (1) G^B subset KB, and NB lower bound on G^B.
  have hGB_props : ∀ (t : ℕ) (ht : t + 1 < H) (s : Fin S) (a : Fin A),
      isGB t (by omega) s a →
      (s, a) ∈ D.KB ⟨t, by omega⟩ ∧
      (NB_min H S D.iota : ℝ) ≤ (D.NB ⟨t, by omega⟩ s a : ℝ) ∧
      (D.LB : ℝ) / (32 * Real.exp 1) *
        ((D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, by omega⟩ s a)).sum + etaB) ≤
      (D.NB ⟨t, by omega⟩ s a : ℝ) := by
    intro t ht s a hgb
    set h : Fin H := ⟨t, by omega⟩
    set dHat := (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 h s a)).sum
    set dTrue := (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.M.P D.KA e.1 h s a)).sum
    have hB4 := phaseB_B4 D h ht s a
    have hhat_le : dHat ≤ 2 * Real.exp 1 * dTrue := by
      have h1 : 6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
          (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) ≤ dTrue := by
        have hnn : 0 ≤ (8 * (NB_min H S D.iota : ℝ) + 32 * (D.iota : ℝ)) / (D.LB : ℝ) := by positivity
        linarith only [hgb.2.1, hnn]
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt he_pos)
      have hrw : Real.exp 1 * (6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
          (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ))) =
          6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
          (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) := by ring
      linarith only [hB4, h2, hrw]
    have hdTrue_ge_eta : etaB ≤ dTrue := by
      have hnn1 : 0 ≤ 6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
          (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) := by positivity
      have hnn2 : 0 ≤ 8 * (NB_min H S D.iota : ℝ) / (D.LB : ℝ) := by positivity
      have hsplit : (8 * (NB_min H S D.iota : ℝ) + 32 * (D.iota : ℝ)) / (D.LB : ℝ) =
          8 * (NB_min H S D.iota : ℝ) / (D.LB : ℝ) + etaB := by dsimp only [etaB]; ring
      linarith only [hgb.2.1, hnn1, hnn2, hsplit]
    have hNB_lo : (D.LB : ℝ) / 8 * dTrue ≤ (D.NB h s a : ℝ) := by
      have hlo := D.hNB_count_lo h ht s a
      dsimp only at hlo
      exact hlo hdTrue_ge_eta
    have hNB_min_r : (NB_min H S D.iota : ℝ) ≤ (D.NB h s a : ℝ) := by
      have h1 : 8 * (NB_min H S D.iota : ℝ) / (D.LB : ℝ) ≤ dTrue := by
        have hnn1 : 0 ≤ 6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
            (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) := by positivity
        have hnn2 : 0 ≤ etaB := by positivity
        have hsplit : (8 * (NB_min H S D.iota : ℝ) + 32 * (D.iota : ℝ)) / (D.LB : ℝ) =
            8 * (NB_min H S D.iota : ℝ) / (D.LB : ℝ) + etaB := by dsimp only [etaB]; ring
        linarith only [hgb.2.1, hnn1, hnn2, hsplit]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (D.LB : ℝ) / 8 by positivity)
      have hcancel : (D.LB : ℝ) / 8 * (8 * (NB_min H S D.iota : ℝ) / (D.LB : ℝ)) =
          (NB_min H S D.iota : ℝ) := by field_simp
      linarith only [h2, hcancel, hNB_lo]
    have hNB_min_nat : NB_min H S D.iota ≤ D.NB h s a := by exact_mod_cast hNB_min_r
    have hmemKB : (s, a) ∈ D.KB h := (D.hKB_def h ht s a).mpr ⟨hgb.1, hNB_min_nat⟩
    have hNB_hat : (D.LB : ℝ) / (32 * Real.exp 1) * (dHat + etaB) ≤ (D.NB h s a : ℝ) := by
      have h1 : dHat + etaB ≤ 2 * dHat := by linarith only [hgb.2.2]
      have h2 : (dHat + etaB) / (4 * Real.exp 1) ≤ dTrue := by
        rw [div_le_iff₀ (by positivity)]; linarith only [h1, hhat_le]
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (D.LB : ℝ) / 8 by positivity)
      have hrew : (D.LB : ℝ) / 8 * ((dHat + etaB) / (4 * Real.exp 1)) =
          (D.LB : ℝ) / (32 * Real.exp 1) * (dHat + etaB) := by field_simp; ring
      linarith only [h3, hrew, hNB_lo]
    exact ⟨hmemKB, hNB_min_r, hNB_hat⟩
  -- (2) Claim A: inverse-count bound on G^B.
  have hClaimA : (∑ t ∈ Finset.range (H - 1),
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
      else 0) ≤
      (128 * Real.exp 1 ^ 2 + 780 * Real.exp 1 ^ 3) * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) := by
    -- First bound empirical sum under PhatA by 128 e H S A / Km.
    have hemp : (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if isGB t ht s a then occSA D.M.s1 D.PhatA D.KA σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
        else 0) ≤ 128 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) := by
      have hterm : ∀ t ∈ Finset.range (H - 1),
          (if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if isGB t ht s a then occSA D.M.s1 D.PhatA D.KA σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
          else 0) ≤
          (32 * Real.exp 1 / (D.LB : ℝ)) *
            (if ht : t < H then
              ∑ s : Fin S, ∑ a : Fin A,
                if (s, a) ∈ D.KA ⟨t, ht⟩ then
                  occSA D.M.s1 D.PhatA D.KA σ ⟨t, ht⟩ s a /
                    ((D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, ht⟩ s a)).sum + etaB)
                else 0
            else 0) := by
        intro t ht_r
        have ht1 : t < H - 1 := Finset.mem_range.mp ht_r
        have htH : t < H := by omega
        rw [dif_pos htH, dif_pos htH, Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        set dHat := (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, htH⟩ s a)).sum
        have hdHat_nn : 0 ≤ dHat := by
          apply List.sum_nonneg; intro x hx
          rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
          exact mul_nonneg (le_of_lt (D.hmu_mem e he).2) (occSA_nonneg D.M.s1 D.hPhatA e.1 _ s a)
        have hd_pos : 0 < dHat + etaB := by
          have heta_pos : 0 < etaB := by positivity
          linarith only [hdHat_nn, heta_pos]
        have hocc_nn : 0 ≤ occSA D.M.s1 D.PhatA D.KA σ ⟨t, htH⟩ s a := occSA_nonneg D.M.s1 D.hPhatA σ _ s a
        by_cases hgb : isGB t htH s a
        · rw [if_pos hgb, if_pos hgb.1]
          have hNB_hat := (hGB_props t (by omega) s a hgb).2.2
          have hNB_pos : (0 : ℝ) < (D.NB ⟨t, htH⟩ s a : ℝ) := by
            have : 0 < (D.LB : ℝ) / (32 * Real.exp 1) * (dHat + etaB) := by positivity
            linarith only [this, hNB_hat]
          have hinv : 1 / (D.NB ⟨t, htH⟩ s a : ℝ) ≤ (32 * Real.exp 1 / (D.LB : ℝ)) / (dHat + etaB) := by
            rw [div_le_div_iff₀ hNB_pos hd_pos]
            have hmul := mul_le_mul_of_nonneg_left hNB_hat (show 0 ≤ 32 * Real.exp 1 / (D.LB : ℝ) by positivity)
            have hcancel : (32 * Real.exp 1 / (D.LB : ℝ)) * ((D.LB : ℝ) / (32 * Real.exp 1) * (dHat + etaB)) =
                dHat + etaB := by field_simp
            linarith only [hmul, hcancel]
          have hmul := mul_le_mul_of_nonneg_left hinv hocc_nn
          have hrw1 : occSA D.M.s1 D.PhatA D.KA σ ⟨t, htH⟩ s a * (1 / (D.NB ⟨t, htH⟩ s a : ℝ)) =
              occSA D.M.s1 D.PhatA D.KA σ ⟨t, htH⟩ s a / (D.NB ⟨t, htH⟩ s a : ℝ) := by ring
          have hrw2 : occSA D.M.s1 D.PhatA D.KA σ ⟨t, htH⟩ s a *
              ((32 * Real.exp 1 / (D.LB : ℝ)) / (dHat + etaB)) =
              (32 * Real.exp 1 / (D.LB : ℝ)) * (occSA D.M.s1 D.PhatA D.KA σ ⟨t, htH⟩ s a / (dHat + etaB)) := by ring
          linarith only [hmul, hrw1, hrw2]
        · rw [if_neg hgb]
          split_ifs
          · exact mul_nonneg (by positivity) (div_nonneg hocc_nn (le_of_lt hd_pos))
          · positivity
      calc _ ≤ (32 * Real.exp 1 / (D.LB : ℝ)) *
              (∑ t ∈ Finset.range (H - 1),
                if ht : t < H then
                  ∑ s : Fin S, ∑ a : Fin A,
                    if (s, a) ∈ D.KA ⟨t, ht⟩ then
                      occSA D.M.s1 D.PhatA D.KA σ ⟨t, ht⟩ s a /
                        ((D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, ht⟩ s a)).sum + etaB)
                    else 0
                else 0) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (32 * Real.exp 1 / (D.LB : ℝ)) * (2 * (H : ℝ) * (S : ℝ) * (A : ℝ)) :=
            mul_le_mul_of_nonneg_left (D.hmu_gopt σ hσ) (by positivity)
        _ = 64 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (1 / (D.LB : ℝ)) := by ring
        _ ≤ 64 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (2 / (D.Km : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_LB (by positivity)
        _ = 128 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) := by ring
    -- Transfer from M(P, KA) to M(PhatA, KA) via Lemma 7.1 with Gmax = 1 / (H^2 S iota), and use KB subset KA.
    let gA : Fin H → Fin S → Fin A → ℝ := fun h s a =>
      if h.val < H - 1 ∧ isGB h.val h.isLt s a then 1 / (D.NB h s a : ℝ) else 0
    have hgA_nn : ∀ h s a, 0 ≤ gA h s a := fun h s a => by dsimp only [gA]; split_ifs <;> positivity
    have hgA_zero : ∀ h : Fin H, H - 1 ≤ h.val → ∀ s a, gA h s a = 0 := fun h hh s a => by
      dsimp only [gA]; rw [if_neg (by intro hc; omega)]
    have hgA_le : ∀ h s a, gA h s a ≤ 1 / ((H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ)) := fun h s a => by
      dsimp only [gA]
      split_ifs with hc
      · have hmin := (hGB_props h.val (by omega) s a hc.2).2.1
        have hNB_eq : (NB_min H S D.iota : ℝ) = (H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ) := by
          unfold NB_min; push_cast; ring
        rw [hNB_eq] at hmin
        exact one_div_le_one_div_of_le (by positivity) hmin
      · positivity
    have hGmax : ∀ (t : ℕ) (s : Fin S), t < H - 1 →
        valFunNat D.M.P D.KA gA σ t s ≤ 1 / ((H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ)) := by
      intro t s _
      have h1 := valFunNat_le_rem hP_KA (B := 1 / ((H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ)))
        (by positivity) hgA_le σ t s
      have h2 : ((H - t : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H t
      calc valFunNat D.M.P D.KA gA σ t s
          ≤ ((H - t : ℕ) : ℝ) * (1 / ((H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ))) := h1
        _ ≤ (H : ℝ) * (1 / ((H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ))) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 1 / ((H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ)) := by field_simp
    have htr := absorbing_transfer_one_dir D.hH D.M.s1 hP_KA D.hPhatA D.NA
      (Nat.cast_nonneg D.iota) D.hkerA_P (len := H - 1) (by have := D.hH; omega) (Nat.sub_le H 1)
      hgA_nn hgA_zero σ (by positivity) hGmax
    have hsum_eq : ∀ Q : Fin H → Fin S → Fin A → Fin S → ℝ,
        (∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A, occSA D.M.s1 Q D.KA σ ⟨t, ht⟩ s a * gA ⟨t, ht⟩ s a
          else 0) =
        ∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if isGB t ht s a then occSA D.M.s1 Q D.KA σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
          else 0 := by
      intro Q
      refine Finset.sum_congr rfl fun t ht_r => ?_
      have ht1 : t < H - 1 := Finset.mem_range.mp ht_r
      split_ifs with htH
      · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
        dsimp only [gA]
        by_cases hgb : isGB t htH s a
        · simp [ht1, hgb, div_eq_mul_inv]
        · simp [ht1, hgb]
      · rfl
    rw [hsum_eq D.M.P, hsum_eq D.PhatA] at htr
    have hmono_KB : (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
        else 0) ≤
        ∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if isGB t ht s a then occSA D.M.s1 D.M.P D.KA σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
          else 0 := by
      refine Finset.sum_le_sum fun t _ => ?_
      split_ifs with htH
      · refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
        split_ifs
        · exact div_le_div_of_nonneg_right (occSA_mono_known D.M.s1 D.hKB_sub hP_KA σ ⟨t, htH⟩ s a)
            (Nat.cast_nonneg _)
        · exact le_refl 0
      · exact le_refl 0
    have hpot_le : invCountPot D.M.s1 D.PhatA D.KA D.NA σ (H - 1 - 1) ≤
        260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) :=
      le_trans (invCountPot_mono_len D.M.s1 D.hPhatA D.NA σ (Nat.sub_le _ 1)) (D.hPsiA_bound σ hσ)
    have hterm1 : Real.exp 1 * (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if isGB t ht s a then occSA D.M.s1 D.PhatA D.KA σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
        else 0) ≤ 128 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) := by
      have := mul_le_mul_of_nonneg_left hemp (le_of_lt he_pos)
      have hrw : Real.exp 1 * (128 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) =
          128 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) := by ring
      linarith only [this, hrw]
    have hterm2 : 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (1 / ((H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ))) *
        (D.iota : ℝ) * invCountPot D.M.s1 D.PhatA D.KA D.NA σ (H - 1 - 1) ≤
        780 * Real.exp 1 ^ 3 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hpot_le
        (show 0 ≤ 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (1 / ((H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ))) *
          (D.iota : ℝ) by positivity)
      have hrw : 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (1 / ((H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ))) *
          (D.iota : ℝ) * (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) =
          780 * Real.exp 1 ^ 3 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) := by
        field_simp; ring
      linarith only [hmul, hrw]
    have hcomb : (128 * Real.exp 1 ^ 2 + 780 * Real.exp 1 ^ 3) * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) =
        128 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) +
        780 * Real.exp 1 ^ 3 * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) := by ring
    linarith only [hmono_KB, htr, hterm1, hterm2, hcomb]
  exact ⟨fun t ht s a hgb => (hGB_props t ht s a hgb).1, hClaimA⟩

-- Claim B of Lemma 12: complement bound (2H * sum_{not in G^B} occSA).
private lemma lemma12_claim_B {H S A K : ℕ} (D : PhaseBData H S A K)
    (σ : Policy H S A) (hσ : InSurvSet D.As σ) :
    let tauB : ℝ := 6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
        (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) +
      (8 * (NB_min H S D.iota : ℝ) + 32 * (D.iota : ℝ)) / (D.LB : ℝ)
    let etaB : ℝ := 32 * (D.iota : ℝ) / (D.LB : ℝ)
    let isGB : (t : ℕ) → (ht : t < H) → Fin S → Fin A → Prop := fun t ht s a =>
      (s, a) ∈ D.KA ⟨t, ht⟩ ∧
      tauB ≤ (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.M.P D.KA e.1 ⟨t, ht⟩ s a)).sum ∧
      etaB ≤ (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, ht⟩ s a)).sum
    (2 * (H : ℝ) * ∑ t ∈ Finset.range (H - 1),
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if ¬ isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a else 0
      else 0) ≤
    (1240000 / 2 + 2 * (Real.exp 1 * (2 * (2 * Real.exp 1 *
        (6 * Real.exp 1 * (260 * Real.exp 1 ^ 2) + 5) + 2)) + 780 * Real.exp 1 ^ 3 / 4)) *
      (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by
  classical
  intro tauB etaB isGB
  have hP_KA : ValidKernel D.M.P D.KA := D.M.validKernel D.KA
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by have := D.hH; omega : 0 < H)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by have := D.hS; omega : 0 < S)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by have := D.hA; omega : 0 < A)
  have hLB_pos : (0 : ℝ) < (D.LB : ℝ) := by exact_mod_cast D.hLB_pos
  have hKm_pos : (0 : ℝ) < (D.Km : ℝ) := by exact_mod_cast D.hKm_pos
  have hiota_pos : (0 : ℝ) < (D.iota : ℝ) := by exact_mod_cast (by have := D.hiota; omega : 0 < D.iota)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast D.hH
  have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast D.hS
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast D.hA
  have h1_LB : 1 / (D.LB : ℝ) ≤ 2 / (D.Km : ℝ) := by
    rw [div_le_div_iff₀ hLB_pos hKm_pos]
    linarith only [D.hLB_ge]
  -- (3) Claim B: complement split into outside KA and inside KA \ G^B.
  have hClaimB : (2 * (H : ℝ) * ∑ t ∈ Finset.range (H - 1),
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if ¬ isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a else 0
      else 0) ≤
      (1240000 / 2 + 2 * (Real.exp 1 * (2 * (2 * Real.exp 1 *
          (6 * Real.exp 1 * (260 * Real.exp 1 ^ 2) + 5) + 2)) + 780 * Real.exp 1 ^ 3 / 4)) *
        (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by
    set tauCoeff : ℝ := 6 * Real.exp 1 * (260 * Real.exp 1 ^ 2) + 5
    have hSA4 : (4 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith only [hS2, hA2]
    have htauB_le : tauB ≤ tauCoeff * (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) := by
      have hterm1 : 6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
          (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) =
          (6 * Real.exp 1 * (260 * Real.exp 1 ^ 2)) *
            (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) := by ring
      have hNB_eq : (NB_min H S D.iota : ℝ) = (H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ) := by
        unfold NB_min; push_cast; ring
      have hterm2 : 8 * (NB_min H S D.iota : ℝ) / (D.LB : ℝ) ≤
          4 * (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) := by
        rw [hNB_eq]
        have h1 : 8 * ((H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ)) / (D.LB : ℝ) ≤
            16 * (H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left h1_LB (show 0 ≤ 8 * ((H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ)) by positivity)
          have hrw1 : 8 * ((H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ)) * (1 / (D.LB : ℝ)) =
              8 * ((H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ)) / (D.LB : ℝ) := by ring
          have hrw2 : 8 * ((H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ)) * (2 / (D.Km : ℝ)) =
              16 * (H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) := by ring
          linarith only [hm, hrw1, hrw2]
        have h2 : 16 * (H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ) ≤
            4 * (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hSA4 (show 0 ≤ 4 * (H : ℝ) ^ 3 * (S : ℝ) * (D.iota : ℝ) by positivity)
          linarith only [hm]
        exact le_trans h1 (div_le_div_of_nonneg_right h2 (le_of_lt hKm_pos))
      have heta_le : 32 * (D.iota : ℝ) / (D.LB : ℝ) ≤
          (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) := by
        have h1 : 32 * (D.iota : ℝ) / (D.LB : ℝ) ≤ 64 * (D.iota : ℝ) / (D.Km : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left h1_LB (show 0 ≤ 32 * (D.iota : ℝ) by positivity)
          linarith only [hm, show 32 * (D.iota : ℝ) * (1 / (D.LB : ℝ)) = 32 * (D.iota : ℝ) / (D.LB : ℝ) by ring,
            show 32 * (D.iota : ℝ) * (2 / (D.Km : ℝ)) = 64 * (D.iota : ℝ) / (D.Km : ℝ) by ring]
        have h64 : (64 : ℝ) ≤ (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) := by
          have hH3 : (8 : ℝ) ≤ (H : ℝ) ^ 3 := by nlinarith only [hH2, show (4 : ℝ) ≤ (H : ℝ) ^ 2 by nlinarith only [hH2]]
          have hS2A : (8 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) := by nlinarith only [hA2, show (4 : ℝ) ≤ (S : ℝ) ^ 2 by nlinarith only [hS2]]
          nlinarith only [hH3, hS2A]
        have h2 : 64 * (D.iota : ℝ) ≤ (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) :=
          mul_le_mul_of_nonneg_right h64 (le_of_lt hiota_pos)
        exact le_trans h1 (div_le_div_of_nonneg_right h2 (le_of_lt hKm_pos))
      have hsplit : (8 * (NB_min H S D.iota : ℝ) + 32 * (D.iota : ℝ)) / (D.LB : ℝ) =
          8 * (NB_min H S D.iota : ℝ) / (D.LB : ℝ) + 32 * (D.iota : ℝ) / (D.LB : ℝ) := by ring
      have htau_rw : tauCoeff * (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) =
          (6 * Real.exp 1 * (260 * Real.exp 1 ^ 2)) * (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) +
          4 * (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) +
          (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) := by dsimp only [tauCoeff]; ring
      dsimp only [tauB]
      linarith only [hterm1, hterm2, heta_le, hsplit, htau_rw]
    have hetaB_le : etaB ≤ (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) := by
      have h1 : etaB ≤ 64 * (D.iota : ℝ) / (D.Km : ℝ) := by
        dsimp only [etaB]
        have hm := mul_le_mul_of_nonneg_left h1_LB (show 0 ≤ 32 * (D.iota : ℝ) by positivity)
        linarith only [hm, show 32 * (D.iota : ℝ) * (1 / (D.LB : ℝ)) = 32 * (D.iota : ℝ) / (D.LB : ℝ) by ring,
          show 32 * (D.iota : ℝ) * (2 / (D.Km : ℝ)) = 64 * (D.iota : ℝ) / (D.Km : ℝ) by ring]
      have h64 : (64 : ℝ) ≤ (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) := by
        have hH3 : (8 : ℝ) ≤ (H : ℝ) ^ 3 := by nlinarith only [hH2, show (4 : ℝ) ≤ (H : ℝ) ^ 2 by nlinarith only [hH2]]
        have hS2A : (8 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) := by nlinarith only [hA2, show (4 : ℝ) ≤ (S : ℝ) ^ 2 by nlinarith only [hS2]]
        nlinarith only [hH3, hS2A]
      exact le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h64 (le_of_lt hiota_pos)) (le_of_lt hKm_pos))
    -- Split sum_{not isGB} <= sum_{not KA} + sum_{KA and not isGB} (under KA, using KB subset KA).
    have hsplit_sum : (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if ¬ isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a else 0
        else 0) ≤
        (∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if (s, a) ∉ D.KA ⟨t, ht⟩ then occSA D.M.s1 D.M.P D.KA σ ⟨t, ht⟩ s a else 0
          else 0) +
        (∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if (s, a) ∈ D.KA ⟨t, ht⟩ ∧ ¬ isGB t ht s a then occSA D.M.s1 D.M.P D.KA σ ⟨t, ht⟩ s a else 0
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      split_ifs with htH
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ => ?_
        have hmono := occSA_mono_known D.M.s1 D.hKB_sub hP_KA σ ⟨t, htH⟩ s a
        have hnn := occSA_nonneg D.M.s1 hP_KA σ ⟨t, htH⟩ s a
        by_cases hgb : isGB t htH s a
        · rw [if_neg (not_not.mpr hgb), if_neg (not_not.mpr hgb.1), if_neg (by intro hc; exact hc.2 hgb)]; norm_num
        · rw [if_pos hgb]
          by_cases hka : (s, a) ∈ D.KA ⟨t, htH⟩
          · rw [if_neg (not_not.mpr hka), if_pos ⟨hka, hgb⟩, zero_add]; exact hmono
          · rw [if_pos hka, if_neg (by intro hc; exact hka hc.1), add_zero]; exact hmono
      · norm_num
    -- Piece 1: Outside KA (using Lemma 8.2 and 2 <= A).
    have hPiece1 : 2 * (H : ℝ) * (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if (s, a) ∉ D.KA ⟨t, ht⟩ then occSA D.M.s1 D.M.P D.KA σ ⟨t, ht⟩ s a else 0
        else 0) ≤
        (1240000 / 2 : ℝ) * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (D.hEscA_bound σ hσ) (show 0 ≤ 2 * (H : ℝ) by positivity)
      have h2 : 2 * (H : ℝ) * (620000 * (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) ≤
          (1240000 / 2 : ℝ) * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hA2
          (show 0 ≤ 620000 * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) by positivity)
        have hrw1 : 620000 * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) * 2 =
            2 * (H : ℝ) * (620000 * (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) := by ring
        have hrw2 : 620000 * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) * (A : ℝ) =
            (1240000 / 2 : ℝ) * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by ring
        linarith only [hm, hrw1, hrw2]
      linarith only [h1, h2]
    -- Piece 2: Inside KA \ G^B (empirical G-opt + Lemma 7.1 transfer with Gmax <= H).
    have hPiece2_emp : (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if (s, a) ∈ D.KA ⟨t, ht⟩ ∧ ¬ isGB t ht s a then occSA D.M.s1 D.PhatA D.KA σ ⟨t, ht⟩ s a else 0
        else 0) ≤
        2 * (2 * Real.exp 1 * tauCoeff + 2) *
          (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by
      set M_B : ℝ := (2 * Real.exp 1 * tauCoeff + 2) *
        (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)
      have hterm : ∀ t ∈ Finset.range (H - 1),
          (if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if (s, a) ∈ D.KA ⟨t, ht⟩ ∧ ¬ isGB t ht s a then occSA D.M.s1 D.PhatA D.KA σ ⟨t, ht⟩ s a else 0
          else 0) ≤
          M_B * (if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if (s, a) ∈ D.KA ⟨t, ht⟩ then
                occSA D.M.s1 D.PhatA D.KA σ ⟨t, ht⟩ s a /
                  ((D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, ht⟩ s a)).sum + etaB)
              else 0
          else 0) := by
        intro t ht_r
        have ht1 : t < H - 1 := Finset.mem_range.mp ht_r
        have htH : t < H := by omega
        rw [dif_pos htH, dif_pos htH, Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        set dHat := (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, htH⟩ s a)).sum
        set dTrue := (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.M.P D.KA e.1 ⟨t, htH⟩ s a)).sum
        have hdHat_nn : 0 ≤ dHat := by
          apply List.sum_nonneg; intro x hx
          rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
          exact mul_nonneg (le_of_lt (D.hmu_mem e he).2) (occSA_nonneg D.M.s1 D.hPhatA e.1 _ s a)
        have hd_pos : 0 < dHat + etaB := by
          have heta_pos : 0 < etaB := by positivity
          linarith only [hdHat_nn, heta_pos]
        have hocc_nn : 0 ≤ occSA D.M.s1 D.PhatA D.KA σ ⟨t, htH⟩ s a := occSA_nonneg D.M.s1 D.hPhatA σ _ s a
        by_cases hc : (s, a) ∈ D.KA ⟨t, htH⟩ ∧ ¬ isGB t htH s a
        · rw [if_pos hc, if_pos hc.1]
          have hd_le : dHat + etaB ≤ M_B := by
            have h2e : dHat + etaB ≤ 2 * Real.exp 1 * tauB + 2 * etaB := by
              by_cases hlt : dHat < etaB
              · have hnn : 0 ≤ 2 * Real.exp 1 * tauB := by dsimp only [tauB]; positivity
                linarith only [hlt, hnn]
              · push_neg at hlt
                have htrue_lt : dTrue < tauB := by
                  by_contra hge; push_neg at hge; exact hc.2 ⟨hc.1, hge, hlt⟩
                have hB4 := phaseB_B4 D ⟨t, htH⟩ (by dsimp only; omega) s a
                have h1 : Real.exp 1 * dTrue ≤ Real.exp 1 * tauB :=
                  mul_le_mul_of_nonneg_left (le_of_lt htrue_lt) (le_of_lt he_pos)
                have h2 : 6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
                    (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) ≤
                    Real.exp 1 * tauB := by
                  have ha : 6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
                      (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) ≤ tauB := by
                    dsimp only [tauB]
                    have : 0 ≤ (8 * (NB_min H S D.iota : ℝ) + 32 * (D.iota : ℝ)) / (D.LB : ℝ) := by positivity
                    linarith only [this]
                  have hb := mul_le_mul_of_nonneg_left ha (le_of_lt he_pos)
                  have hrw : Real.exp 1 * (6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
                      (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ))) =
                      6 * Real.exp 1 ^ 2 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
                      (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) := by ring
                  linarith only [hb, hrw]
                have heta_nn : 0 ≤ etaB := by positivity
                linarith only [hB4, h1, h2, heta_nn]
            have h3 := mul_le_mul_of_nonneg_left htauB_le (show 0 ≤ 2 * Real.exp 1 by positivity)
            have hrew : M_B = 2 * Real.exp 1 * (tauCoeff * (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) +
                2 * ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) := by dsimp only [M_B]; ring
            linarith only [h2e, h3, hetaB_le, hrew]
          have hrew : occSA D.M.s1 D.PhatA D.KA σ ⟨t, htH⟩ s a =
              (dHat + etaB) * (occSA D.M.s1 D.PhatA D.KA σ ⟨t, htH⟩ s a / (dHat + etaB)) := by
            have := ne_of_gt hd_pos; field_simp
          calc occSA D.M.s1 D.PhatA D.KA σ ⟨t, htH⟩ s a
              = (dHat + etaB) * (occSA D.M.s1 D.PhatA D.KA σ ⟨t, htH⟩ s a / (dHat + etaB)) := hrew
            _ ≤ M_B * (occSA D.M.s1 D.PhatA D.KA σ ⟨t, htH⟩ s a / (dHat + etaB)) :=
                mul_le_mul_of_nonneg_right hd_le (div_nonneg hocc_nn (le_of_lt hd_pos))
        · rw [if_neg hc]
          have hMB_nn : 0 ≤ M_B := by dsimp only [M_B, tauCoeff]; positivity
          split_ifs
          · exact mul_nonneg hMB_nn (div_nonneg hocc_nn (le_of_lt hd_pos))
          · positivity
      calc _ ≤ M_B * (∑ t ∈ Finset.range (H - 1),
              if ht : t < H then
                ∑ s : Fin S, ∑ a : Fin A,
                  if (s, a) ∈ D.KA ⟨t, ht⟩ then
                    occSA D.M.s1 D.PhatA D.KA σ ⟨t, ht⟩ s a /
                      ((D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, ht⟩ s a)).sum + etaB)
                  else 0
              else 0) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ M_B * (2 * (H : ℝ) * (S : ℝ) * (A : ℝ)) :=
            mul_le_mul_of_nonneg_left (D.hmu_gopt σ hσ) (by dsimp only [M_B, tauCoeff]; positivity)
        _ = 2 * (2 * Real.exp 1 * tauCoeff + 2) *
              (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by dsimp only [M_B]; ring
    -- Transfer Piece 2 from PhatA to P via Lemma 7.1 with Gmax <= H.
    let gB : Fin H → Fin S → Fin A → ℝ := fun h s a =>
      if h.val < H - 1 ∧ (s, a) ∈ D.KA h ∧ ¬ isGB h.val h.isLt s a then 1 else 0
    have hgB_nn : ∀ h s a, 0 ≤ gB h s a := fun h s a => by dsimp only [gB]; split_ifs <;> norm_num
    have hgB_zero : ∀ h : Fin H, H - 1 ≤ h.val → ∀ s a, gB h s a = 0 := fun h hh s a => by
      dsimp only [gB]; rw [if_neg (by intro hc; omega)]
    have hgB_le1 : ∀ h s a, gB h s a ≤ 1 := fun h s a => by dsimp only [gB]; split_ifs <;> norm_num
    have hGmaxB : ∀ (t : ℕ) (s : Fin S), t < H - 1 → valFunNat D.M.P D.KA gB σ t s ≤ (H : ℝ) := by
      intro t s _
      have h1 := valFunNat_le_rem hP_KA (B := 1) (by norm_num) hgB_le1 σ t s
      have h2 : ((H - t : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H t
      linarith only [h1, h2]
    have htrB := absorbing_transfer_one_dir D.hH D.M.s1 hP_KA D.hPhatA D.NA
      (Nat.cast_nonneg D.iota) D.hkerA_P (len := H - 1) (by have := D.hH; omega) (Nat.sub_le H 1)
      hgB_nn hgB_zero σ (le_of_lt hH_pos) hGmaxB
    have hsum_eqB : ∀ Q : Fin H → Fin S → Fin A → Fin S → ℝ,
        (∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A, occSA D.M.s1 Q D.KA σ ⟨t, ht⟩ s a * gB ⟨t, ht⟩ s a
          else 0) =
        ∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if (s, a) ∈ D.KA ⟨t, ht⟩ ∧ ¬ isGB t ht s a then occSA D.M.s1 Q D.KA σ ⟨t, ht⟩ s a else 0
          else 0 := by
      intro Q
      refine Finset.sum_congr rfl fun t ht_r => ?_
      have ht1 : t < H - 1 := Finset.mem_range.mp ht_r
      split_ifs with htH
      · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
        dsimp only [gB]
        by_cases hc : (s, a) ∈ D.KA ⟨t, htH⟩ ∧ ¬ isGB t htH s a
        · simp [ht1, hc]
        · simp [ht1, hc]
      · rfl
    rw [hsum_eqB D.M.P, hsum_eqB D.PhatA] at htrB
    have hpot_le : invCountPot D.M.s1 D.PhatA D.KA D.NA σ (H - 1 - 1) ≤
        260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) :=
      le_trans (invCountPot_mono_len D.M.s1 D.hPhatA D.NA σ (Nat.sub_le _ 1)) (D.hPsiA_bound σ hσ)
    have hPiece2_tr : (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if (s, a) ∈ D.KA ⟨t, ht⟩ ∧ ¬ isGB t ht s a then occSA D.M.s1 D.M.P D.KA σ ⟨t, ht⟩ s a else 0
        else 0) ≤
        (Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4) *
          (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by
      have ha := mul_le_mul_of_nonneg_left hPiece2_emp (le_of_lt he_pos)
      have hb := mul_le_mul_of_nonneg_left hpot_le
        (show 0 ≤ 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (H : ℝ) * (D.iota : ℝ) by positivity)
      have h780 : 3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (H : ℝ) * (D.iota : ℝ) *
          (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) ≤
          (780 * Real.exp 1 ^ 3 / 4) * (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hSA4
          (show 0 ≤ (780 * Real.exp 1 ^ 3 / 4) * (H : ℝ) ^ 4 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) by positivity)
        have hrw1 : (780 * Real.exp 1 ^ 3 / 4) * (H : ℝ) ^ 4 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) * 4 =
            3 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (H : ℝ) * (D.iota : ℝ) *
            (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) := by ring
        have hrw2 : (780 * Real.exp 1 ^ 3 / 4) * (H : ℝ) ^ 4 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) * ((S : ℝ) * (A : ℝ)) =
            (780 * Real.exp 1 ^ 3 / 4) * (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by ring
        linarith only [hm, hrw1, hrw2]
      have hrwA : Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2) *
            (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ)) =
          Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) *
            (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by ring
      have hcomb : (Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4) *
            (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) =
          Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) *
            (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) +
          (780 * Real.exp 1 ^ 3 / 4) * (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by ring
      linarith only [htrB, ha, hb, h780, hrwA, hcomb]
    have hPiece2 := mul_le_mul_of_nonneg_left hPiece2_tr (show 0 ≤ 2 * (H : ℝ) by positivity)
    have hsplit2 := mul_le_mul_of_nonneg_left hsplit_sum (show 0 ≤ 2 * (H : ℝ) by positivity)
    have hrw2 : 2 * (H : ℝ) * ((Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4) *
          (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ)) =
        2 * (Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4) *
          (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by ring
    have hcomb_all : (1240000 / 2 + 2 * (Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4)) *
          (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) =
        (1240000 / 2 : ℝ) * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) +
        2 * (Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4) *
          (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by ring
    linarith only [hsplit2, hPiece1, hPiece2, hrw2, hcomb_all]
  exact hClaimB

-- Claims A and B of Lemma 12 combined.
theorem lemma12_claims_AB {H S A K : ℕ} (D : PhaseBData H S A K)
    (σ : Policy H S A) (hσ : InSurvSet D.As σ) :
    let tauB : ℝ := 6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
        (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) +
      (8 * (NB_min H S D.iota : ℝ) + 32 * (D.iota : ℝ)) / (D.LB : ℝ)
    let etaB : ℝ := 32 * (D.iota : ℝ) / (D.LB : ℝ)
    let isGB : (t : ℕ) → (ht : t < H) → Fin S → Fin A → Prop := fun t ht s a =>
      (s, a) ∈ D.KA ⟨t, ht⟩ ∧
      tauB ≤ (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.M.P D.KA e.1 ⟨t, ht⟩ s a)).sum ∧
      etaB ≤ (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, ht⟩ s a)).sum
    (∀ (t : ℕ) (ht : t + 1 < H) s a, isGB t (by omega) s a → (s, a) ∈ D.KB ⟨t, by omega⟩) ∧
    (∑ t ∈ Finset.range (H - 1),
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
      else 0) ≤
    (128 * Real.exp 1 ^ 2 + 780 * Real.exp 1 ^ 3) * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ) ∧
    (2 * (H : ℝ) * ∑ t ∈ Finset.range (H - 1),
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if ¬ isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a else 0
      else 0) ≤
    (1240000 / 2 + 2 * (Real.exp 1 * (2 * (2 * Real.exp 1 *
        (6 * Real.exp 1 * (260 * Real.exp 1 ^ 2) + 5) + 2)) + 780 * Real.exp 1 ^ 3 / 4)) *
      (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) :=
  let ⟨h1, h2⟩ := lemma12_claim_A D σ hσ
  ⟨h1, h2, lemma12_claim_B D σ hσ⟩

-- Helper for Lemma 12: master unrolling bound for any f0 satisfying the stage-h0 coupled step.
private lemma lemma12_master_unroll {H S A K : ℕ} (D : PhaseBData H S A K)
    (h0 : Fin H) (hh0 : h0.val + 1 < H) (σ : Policy H S A) (hσ : InSurvSet D.As σ)
    (hagree : ∀ (t : Fin H), h0.val < t.val →
      σ t = ebPiBar D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN t)
    (f0 : Fin S → ℝ)
    (hf0_2H : ∀ s, f0 s ≤ 2 * (H : ℝ))
    (hf0_rec : ∀ s, (s, σ h0 s) ∈ D.KB h0 →
      let Vlo := ebVlo D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
      let Vhi := ebVhi D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
      let piBar := ebPiBar D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
      let W : Fin H → Fin S → ℝ := fun h s => (Vhi h s - Vlo h s) + (Vhi h s - trueVal D.M piBar h s)
      f0 s ≤ (1 + 2 / (H : ℝ)) * iprod (D.M.P h0 s (σ h0 s)) (W ⟨h0.val + 1, hh0⟩) +
        min (2 * (H : ℝ))
          ((701 / 100 : ℝ) * Real.sqrt (2 * (S : ℝ) * (D.iota : ℝ) *
            varDist (D.M.P h0 s (σ h0 s)) (trueVal D.M piBar ⟨h0.val + 1, hh0⟩) / (D.NB h0 s (σ h0 s) : ℝ)) +
           92 * (H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ) / (D.NB h0 s (σ h0 s) : ℝ))) :
    ∑ s : Fin S, occState D.M.s1 D.M.P D.KB σ h0 s * f0 s ≤ Bm H S A D.iota D.Km := by
  classical
  set Vlo := ebVlo D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
  set Vhi := ebVhi D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
  set piBar := ebPiBar D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
  set W : Fin H → Fin S → ℝ := fun h s => (Vhi h s - Vlo h s) + (Vhi h s - trueVal D.M piBar h s)
  have hA_pos : 0 < A := by have := D.hA; omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by have := D.hH; omega : 0 < H)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by have := D.hS; omega : 0 < S)
  have hKm_pos : (0 : ℝ) < (D.Km : ℝ) := by exact_mod_cast D.hKm_pos
  have hiota_pos : (0 : ℝ) < (D.iota : ℝ) := by exact_mod_cast (by have := D.hiota; omega : 0 < D.iota)
  have hP_KB : ValidKernel D.M.P D.KB := D.M.validKernel D.KB
  have hL9 := lemma9_optimism_pessimism D.hH D.hS hA_pos D.hK D.hiota D.hTN
    D.M D.As D.hAs D.hpiStar D.KB D.PhatB D.hPhatB D.NB D.hNB_le_K
    (fun h hh s a hm => D.hB_ip_pHat h hh s a hm (vStar D.M hA_pos ⟨h.val + 1, hh⟩)
      (fun s' => trueVal_bounds D.M (piStar D.M hA_pos) ⟨h.val + 1, hh⟩ s'))
  -- Define f t s = f0 s if t = h0, W t s if h0 < t < H, 0 if t >= H.
  let f : ℕ → Fin S → ℝ := fun t s =>
    if ht : t < H then
      if t = h0.val then f0 s else W ⟨t, ht⟩ s
    else 0
  -- Define phi t s a (exact Lemma 12 formula with V^sigma_{t+1} = V^{piBar}_{t+1} for t >= h0).
  let phi : Fin H → Fin S → Fin A → ℝ := fun h s a =>
    if hh : h.val + 1 < H then
      if (s, a) ∈ D.KB h then
        min (2 * (H : ℝ))
          ((701 / 100 : ℝ) * Real.sqrt (2 * (S : ℝ) * (D.iota : ℝ) *
            varDist (D.M.P h s a) (trueVal D.M σ ⟨h.val + 1, hh⟩) / (D.NB h s a : ℝ)) +
           92 * (H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ) / (D.NB h s a : ℝ))
      else 2 * (H : ℝ)
    else 0
  have hVσ_eq : ∀ (t : ℕ) (ht : t + 1 < H), h0.val ≤ t →
      trueVal D.M σ ⟨t + 1, ht⟩ = trueVal D.M piBar ⟨t + 1, ht⟩ := by
    intro t ht hge
    funext s'
    unfold trueVal valFun
    exact valFunNat_congr_suffix D.M.P (fullKnownSet H S A) D.M.r σ piBar (t + 1)
      (fun u hu => hagree u (by omega)) s'
  have hf_step : ∀ (t : ℕ) (ht : t < H), h0.val ≤ t → ∀ s : Fin S,
      f t s ≤ phi ⟨t, ht⟩ s (σ ⟨t, ht⟩ s) +
        (1 + 2 / (H : ℝ)) *
          (if (s, σ ⟨t, ht⟩ s) ∈ D.KB ⟨t, ht⟩ then
            ∑ s' : Fin S, D.M.P ⟨t, ht⟩ s (σ ⟨t, ht⟩ s) s' * f (t + 1) s'
          else 0) := by
    intro t ht hge s
    by_cases ht1 : t + 1 < H
    · have hf_next : ∀ s', f (t + 1) s' = W ⟨t + 1, ht1⟩ s' := fun s' => by
        dsimp only [f]; rw [dif_pos ht1, if_neg (by omega)]
      have hsum_next : ∑ s' : Fin S, D.M.P ⟨t, ht⟩ s (σ ⟨t, ht⟩ s) s' * f (t + 1) s' =
          iprod (D.M.P ⟨t, ht⟩ s (σ ⟨t, ht⟩ s)) (W ⟨t + 1, ht1⟩) := by
        unfold iprod; refine Finset.sum_congr rfl fun s' _ => by rw [hf_next s']
      have hVeq := hVσ_eq t ht1 hge
      by_cases hmem : (s, σ ⟨t, ht⟩ s) ∈ D.KB ⟨t, ht⟩
      · rw [if_pos hmem, hsum_next]
        by_cases hteq : t = h0.val
        · subst hteq
          have hft : f h0.val s = f0 s := by dsimp only [f]; rw [dif_pos h0.isLt, if_pos rfl]
          have hrec := hf0_rec s (by simpa using hmem)
          have hphi_eq : phi ⟨h0.val, ht⟩ s (σ ⟨h0.val, ht⟩ s) =
              min (2 * (H : ℝ))
                ((701 / 100 : ℝ) * Real.sqrt (2 * (S : ℝ) * (D.iota : ℝ) *
                  varDist (D.M.P h0 s (σ h0 s)) (trueVal D.M piBar ⟨h0.val + 1, hh0⟩) / (D.NB h0 s (σ h0 s) : ℝ)) +
                 92 * (H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ) / (D.NB h0 s (σ h0 s) : ℝ)) := by
            dsimp only [phi]; rw [dif_pos ht1, if_pos hmem, hVeq]
          rw [hft, hphi_eq]
          linarith only [hrec]
        · have hgt : h0.val < t := by omega
          have hft : f t s = W ⟨t, ht⟩ s := by dsimp only [f]; rw [dif_pos ht, if_neg hteq]
          have hσ_eq : σ ⟨t, ht⟩ s = piBar ⟨t, ht⟩ s := congrFun (hagree ⟨t, ht⟩ hgt) s
          have hnb := D.hNB_le_K ⟨t, ht⟩ ht1 s (σ ⟨t, ht⟩ s) hmem
          have hL10 := lemma10_coupled_recursion D.hH D.hS hA_pos D.hK D.hiota D.hTN
            D.M D.As D.hAs D.KB D.PhatB D.hPhatB D.NB ⟨t, ht⟩ ht1
            (fun s' => by
              have hV1 := hL9.2.1 ⟨t + 1, ht1⟩ s'
              have htv := trueVal_bounds D.M piBar ⟨t + 1, ht1⟩ s'
              have htv_le := trueVal_le_vStar D.M hA_pos piBar ⟨t + 1, ht1⟩ s'
              exact ⟨hV1.1, by linarith only [hV1.2.1, hV1.2.2.1], hV1.2.2.2, htv.1, by linarith only [htv_le, hV1.2.2.1]⟩)
            s (σ ⟨t, ht⟩ s) hmem hnb.1 hnb.2
            (D.hB_trans_2 ⟨t, ht⟩ ht1 s _ hmem)
            (D.hB_trans_4H ⟨t, ht⟩ ht1 s _ hmem)
            (D.hB_ip_p ⟨t, ht⟩ ht1 s _ hmem (Vhi ⟨t + 1, ht1⟩)
              (fun s' => ⟨by have := hL9.2.1 ⟨t + 1, ht1⟩ s'; linarith only [this.1, this.2.1, this.2.2.1],
                          (hL9.2.1 ⟨t + 1, ht1⟩ s').2.2.2⟩))
          have hVcur := hL9.2.1 ⟨t, ht⟩ s
          have htvcur := trueVal_bounds D.M piBar ⟨t, ht⟩ s
          have hrec := hL10.2.2.2 hσ_eq hVcur.1 hVcur.2.2.2 htvcur.1
          have hphi_eq : phi ⟨t, ht⟩ s (σ ⟨t, ht⟩ s) =
              min (2 * (H : ℝ))
                ((701 / 100 : ℝ) * Real.sqrt (2 * (S : ℝ) * (D.iota : ℝ) *
                  varDist (D.M.P ⟨t, ht⟩ s (σ ⟨t, ht⟩ s)) (trueVal D.M piBar ⟨t + 1, ht1⟩) / (D.NB ⟨t, ht⟩ s (σ ⟨t, ht⟩ s) : ℝ)) +
                 92 * (H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ) / (D.NB ⟨t, ht⟩ s (σ ⟨t, ht⟩ s) : ℝ)) := by
            dsimp only [phi]; rw [dif_pos ht1, if_pos hmem, hVeq]
          rw [hft, hphi_eq]
          dsimp only [W] at hrec ⊢
          linarith only [hrec]
      · -- (s, σ t s) ∉ KB t: phi = 2H >= f t s and second term = 0.
        rw [if_neg hmem, mul_zero, add_zero]
        have hphi_eq : phi ⟨t, ht⟩ s (σ ⟨t, ht⟩ s) = 2 * (H : ℝ) := by
          dsimp only [phi]; rw [dif_pos ht1, if_neg hmem]
        rw [hphi_eq]
        dsimp only [f]
        rw [dif_pos ht]
        split_ifs
        · exact hf0_2H s
        · have h2 := hL9.2.2.1 ⟨t, ht⟩ s
          dsimp only [W]; linarith only [h2.2.1, h2.2.2.2]
    · -- Terminal stage t = H - 1: f (H - 1) s = W (H - 1) s = 0 <= RHS.
      have ht_last : t = H - 1 := by omega
      have hne_h0 : t ≠ h0.val := by omega
      have hf0_term : f t s = 0 := by
        dsimp only [f]
        rw [dif_pos ht, if_neg hne_h0]
        have hfin : (⟨t, ht⟩ : Fin H) = ⟨H - 1, by omega⟩ := Fin.ext ht_last
        rw [hfin]
        have hT := hL9.2.2.2.1 s
        dsimp only [W]; linarith only [hT.1, hT.2.1, hT.2.2]
      have hf_H : ∀ s', f (t + 1) s' = 0 := fun s' => by
        dsimp only [f]; rw [dif_neg (by omega)]
      rw [hf0_term]
      have hphi0 : phi ⟨t, ht⟩ s (σ ⟨t, ht⟩ s) = 0 := by dsimp only [phi]; rw [dif_neg ht1]
      rw [hphi0, zero_add]
      split_ifs
      · simp [hf_H]
      · norm_num
  have hunroll := absorbing_unroll_le D.M.s1 D.M.P D.KB hP_KB σ f phi (1 + 2 / (H : ℝ))
    (by positivity) h0.val (le_of_lt h0.isLt)
    (fun s => by dsimp only [f]; rw [dif_neg (lt_irrefl H)]) hf_step
  -- Simplify LHS of hunroll = sum_s occState(h0, s) * f0 s.
  have hLHS : ∑ s : Fin S, occStateNat D.M.s1 D.M.P D.KB σ h0.val s * f h0.val s =
      ∑ s : Fin S, occState D.M.s1 D.M.P D.KB σ h0 s * f0 s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [f, occState]; rw [dif_pos h0.isLt, if_pos rfl]
  -- Bound RHS of hunroll <= e^2 * sum_{t in Ico h0 (H-1)} <d_t(KB), phi_t>.
  have hphi_nn : ∀ h s a, 0 ≤ phi h s a := fun h s a => by
    dsimp only [phi]; split_ifs <;> positivity
  have hU1 : ∑ s : Fin S, occState D.M.s1 D.M.P D.KB σ h0 s * f0 s ≤
      Real.exp 1 ^ 2 * ∑ t ∈ Finset.Ico h0.val (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A, occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a * phi ⟨t, ht⟩ s a
        else 0 := by
    have hpow : ∀ t ∈ Finset.Ico h0.val H, (1 + 2 / (H : ℝ)) ^ (t - h0.val) ≤ Real.exp 1 ^ 2 := by
      intro t ht
      have htH : t < H := (Finset.mem_Ico.mp ht).2
      have h1 : (1 + 2 / (H : ℝ)) ^ (t - h0.val) ≤ (1 + 2 / (H : ℝ)) ^ H :=
        pow_le_pow_right₀ (by
          have : 0 ≤ 2 / (H : ℝ) := by positivity
          linarith) (by omega)
      have h2 := one_add_div_pow_le_exp (c := 2) (n := H) (by norm_num) (by have := D.hH; omega)
      have h3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      linarith only [h1, h2, h3]
    have hdrop_last : (∑ t ∈ Finset.Ico h0.val H,
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A, occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a * phi ⟨t, ht⟩ s a
        else 0) =
        ∑ t ∈ Finset.Ico h0.val (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A, occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a * phi ⟨t, ht⟩ s a
          else 0 := by
      symm
      apply Finset.sum_subset (Finset.Ico_subset_Ico_right (Nat.sub_le H 1))
      intro t htH htnot
      rw [Finset.mem_Ico] at htH htnot
      have ht_last : ¬ (t + 1 < H) := by omega
      rw [dif_pos htH.2]
      apply Finset.sum_eq_zero; intro s _
      apply Finset.sum_eq_zero; intro a _
      have : phi ⟨t, htH.2⟩ s a = 0 := by dsimp only [phi]; rw [dif_neg ht_last]
      rw [this, mul_zero]
    rw [← hLHS]
    refine le_trans hunroll ?_
    rw [← hdrop_last, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have htH : t < H := (Finset.mem_Ico.mp ht).2
    rw [dif_pos htH, dif_pos htH, sum_occSA_mul D.M.s1 D.M.P D.KB σ ⟨t, htH⟩ (phi ⟨t, htH⟩)]
    apply mul_le_mul_of_nonneg_right (hpow t ht)
    exact Finset.sum_nonneg fun s _ => mul_nonneg (occStateNat_nonneg D.M.s1 hP_KB σ t s) (hphi_nn _ _ _)
  -- Apply Claims A and B on G^B!
  obtain ⟨hGB_sub, hClaimA, hClaimB⟩ := lemma12_claims_AB D σ hσ
  let tauB : ℝ := 6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
      (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) +
    (8 * (NB_min H S D.iota : ℝ) + 32 * (D.iota : ℝ)) / (D.LB : ℝ)
  let etaB : ℝ := 32 * (D.iota : ℝ) / (D.LB : ℝ)
  let isGB : (t : ℕ) → (ht : t < H) → Fin S → Fin A → Prop := fun t ht s a =>
    (s, a) ∈ D.KA ⟨t, ht⟩ ∧
    tauB ≤ (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.M.P D.KA e.1 ⟨t, ht⟩ s a)).sum ∧
    etaB ≤ (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, ht⟩ s a)).sum
  set C_psiB : ℝ := 128 * Real.exp 1 ^ 2 + 780 * Real.exp 1 ^ 3
  set tauCoeff : ℝ := 6 * Real.exp 1 * (260 * Real.exp 1 ^ 2) + 5
  -- Split sum_{t in Ico h0 (H-1)} <d_t, phi_t> into varTerm on G^B + 92/NB on G^B + 2H on not G^B.
  have hsplit_inner : (∑ t ∈ Finset.Ico h0.val (H - 1),
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A, occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a * phi ⟨t, ht⟩ s a
      else 0) ≤
      (701 / 100 : ℝ) * (∑ t ∈ Finset.Ico h0.val (H - 1),
        if ht : t + 1 < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if isGB t (by omega) s a then
              occSA D.M.s1 D.M.P D.KB σ ⟨t, by omega⟩ s a *
                Real.sqrt (2 * (S : ℝ) * (D.iota : ℝ) *
                  varDist (D.M.P ⟨t, by omega⟩ s a) (trueVal D.M σ ⟨t + 1, ht⟩) / (D.NB ⟨t, by omega⟩ s a : ℝ))
            else 0
        else 0) +
      92 * (H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ) * (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
        else 0) +
      2 * (H : ℝ) * (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if ¬ isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a else 0
        else 0) := by
    have hsub_ico : Finset.Ico h0.val (H - 1) ⊆ Finset.range (H - 1) := by
      intro t ht; exact Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
    have h2_le : (∑ t ∈ Finset.Ico h0.val (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
        else 0) ≤
        ∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
          else 0 := Finset.sum_le_sum_of_subset_of_nonneg hsub_ico (fun t _ _ => by
            split_ifs
            · exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => by
                split_ifs
                · exact div_nonneg (occSA_nonneg D.M.s1 hP_KB σ _ s a) (Nat.cast_nonneg _)
                · exact le_refl 0
            · exact le_refl 0)
    have h3_le : (∑ t ∈ Finset.Ico h0.val (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if ¬ isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a else 0
        else 0) ≤
        ∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if ¬ isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a else 0
          else 0 := Finset.sum_le_sum_of_subset_of_nonneg hsub_ico (fun t _ _ => by
            split_ifs
            · exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => by
                split_ifs
                · exact le_refl 0
                · exact occSA_nonneg D.M.s1 hP_KB σ _ s a
            · exact le_refl 0)
    have hpoint : (∑ t ∈ Finset.Ico h0.val (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A, occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a * phi ⟨t, ht⟩ s a
        else 0) ≤
        (701 / 100 : ℝ) * (∑ t ∈ Finset.Ico h0.val (H - 1),
          if ht : t + 1 < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if isGB t (by omega) s a then
                occSA D.M.s1 D.M.P D.KB σ ⟨t, by omega⟩ s a *
                  Real.sqrt (2 * (S : ℝ) * (D.iota : ℝ) *
                    varDist (D.M.P ⟨t, by omega⟩ s a) (trueVal D.M σ ⟨t + 1, ht⟩) / (D.NB ⟨t, by omega⟩ s a : ℝ))
              else 0
          else 0) +
        92 * (H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ) * (∑ t ∈ Finset.Ico h0.val (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
          else 0) +
        2 * (H : ℝ) * (∑ t ∈ Finset.Ico h0.val (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if ¬ isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a else 0
          else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht_ico => ?_
      have ht1 : t + 1 < H := by have := (Finset.mem_Ico.mp ht_ico).2; omega
      have htH : t < H := by omega
      simp only [htH, ht1, ↓reduceDIte]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      refine Finset.sum_le_sum fun a _ => ?_
      have hocc_nn := occSA_nonneg D.M.s1 hP_KB σ ⟨t, htH⟩ s a
      by_cases hgb : isGB t htH s a
      · have hmemKB := hGB_sub t ht1 s a hgb
        simp only [hgb, ↓reduceIte, not_true_eq_false, mul_zero, add_zero]
        have hphi_le : phi ⟨t, htH⟩ s a ≤
            (701 / 100 : ℝ) * Real.sqrt (2 * (S : ℝ) * (D.iota : ℝ) *
              varDist (D.M.P ⟨t, htH⟩ s a) (trueVal D.M σ ⟨t + 1, ht1⟩) / (D.NB ⟨t, htH⟩ s a : ℝ)) +
            92 * (H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ) / (D.NB ⟨t, htH⟩ s a : ℝ) := by
          dsimp only [phi]; rw [dif_pos ht1, if_pos hmemKB]; exact min_le_right _ _
        have hm := mul_le_mul_of_nonneg_left hphi_le hocc_nn
        linarith only [hm, show occSA D.M.s1 D.M.P D.KB σ ⟨t, htH⟩ s a *
            ((701 / 100 : ℝ) * Real.sqrt (2 * (S : ℝ) * (D.iota : ℝ) *
              varDist (D.M.P ⟨t, htH⟩ s a) (trueVal D.M σ ⟨t + 1, ht1⟩) / (D.NB ⟨t, htH⟩ s a : ℝ)) +
             92 * (H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ) / (D.NB ⟨t, htH⟩ s a : ℝ)) =
            (701 / 100 : ℝ) * (occSA D.M.s1 D.M.P D.KB σ ⟨t, htH⟩ s a *
              Real.sqrt (2 * (S : ℝ) * (D.iota : ℝ) *
                varDist (D.M.P ⟨t, htH⟩ s a) (trueVal D.M σ ⟨t + 1, ht1⟩) / (D.NB ⟨t, htH⟩ s a : ℝ))) +
            92 * (H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ) *
              (occSA D.M.s1 D.M.P D.KB σ ⟨t, htH⟩ s a / (D.NB ⟨t, htH⟩ s a : ℝ)) by ring]
      · simp only [hgb, ↓reduceIte, not_false_eq_true, mul_zero, add_zero, zero_add]
        have hphi_le : phi ⟨t, htH⟩ s a ≤ 2 * (H : ℝ) := by
          dsimp only [phi]; rw [dif_pos ht1]; split_ifs; exact min_le_left _ _; exact le_refl _
        have hm := mul_le_mul_of_nonneg_left hphi_le hocc_nn
        linarith only [hm]
    have hm2 := mul_le_mul_of_nonneg_left h2_le (show 0 ≤ 92 * (H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ) by positivity)
    have hm3 := mul_le_mul_of_nonneg_left h3_le (show 0 ≤ 2 * (H : ℝ) by positivity)
    linarith only [hpoint, hm2, hm3]
  -- Cauchy-Schwarz + Lemma 11 (Law of Total Variance) + Claim A on the variance sum!
  have hVar_CS : (∑ t ∈ Finset.Ico h0.val (H - 1),
      if ht : t + 1 < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if isGB t (by omega) s a then
            occSA D.M.s1 D.M.P D.KB σ ⟨t, by omega⟩ s a *
              Real.sqrt (2 * (S : ℝ) * (D.iota : ℝ) *
                varDist (D.M.P ⟨t, by omega⟩ s a) (trueVal D.M σ ⟨t + 1, ht⟩) / (D.NB ⟨t, by omega⟩ s a : ℝ))
          else 0
      else 0) ≤
      Real.sqrt (2 * C_psiB) *
        Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) := by
    -- Apply Finset.sum_mul_sq_le_sq_mul_sq over the product index set Ico h0 (H-1) x Fin S x Fin A!
    let idxSet := (Finset.Ico h0.val (H - 1)) ×ˢ
      ((Finset.univ : Finset (Fin S)) ×ˢ (Finset.univ : Finset (Fin A)))
    let Xv : ℕ × Fin S × Fin A → ℝ := fun p =>
      if ht : p.1 + 1 < H then
        if isGB p.1 (by omega) p.2.1 p.2.2 then
          Real.sqrt (occSA D.M.s1 D.M.P D.KB σ ⟨p.1, by omega⟩ p.2.1 p.2.2 *
            varDist (D.M.P ⟨p.1, by omega⟩ p.2.1 p.2.2) (trueVal D.M σ ⟨p.1 + 1, ht⟩))
        else 0
      else 0
    let Yv : ℕ × Fin S × Fin A → ℝ := fun p =>
      if ht : p.1 + 1 < H then
        if isGB p.1 (by omega) p.2.1 p.2.2 then
          Real.sqrt (2 * (S : ℝ) * (D.iota : ℝ) *
            occSA D.M.s1 D.M.P D.KB σ ⟨p.1, by omega⟩ p.2.1 p.2.2 / (D.NB ⟨p.1, by omega⟩ p.2.1 p.2.2 : ℝ))
        else 0
      else 0
    have hLHS_eq : (∑ t ∈ Finset.Ico h0.val (H - 1),
        if ht : t + 1 < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if isGB t (by omega) s a then
              occSA D.M.s1 D.M.P D.KB σ ⟨t, by omega⟩ s a *
                Real.sqrt (2 * (S : ℝ) * (D.iota : ℝ) *
                  varDist (D.M.P ⟨t, by omega⟩ s a) (trueVal D.M σ ⟨t + 1, ht⟩) / (D.NB ⟨t, by omega⟩ s a : ℝ))
            else 0
        else 0) = ∑ p ∈ idxSet, Xv p * Yv p := by
      dsimp only [idxSet]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_product]
      by_cases ht : t + 1 < H
      · rw [dif_pos ht]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
        dsimp only [Xv, Yv]
        rw [dif_pos ht, dif_pos ht]
        by_cases hgb : isGB t (by omega) s a
        · rw [if_pos hgb, if_pos hgb, if_pos hgb]
          have hocc_nn := occSA_nonneg D.M.s1 hP_KB σ ⟨t, by omega⟩ s a
          have hvar_nn := varDist_nonneg (D.M.P_nonneg ⟨t, by omega⟩ s a) (v := trueVal D.M σ ⟨t + 1, ht⟩)
          conv_lhs => rw [← Real.sqrt_sq hocc_nn, ← Real.sqrt_mul (sq_nonneg _)]
          conv_rhs => rw [← Real.sqrt_mul (mul_nonneg hocc_nn hvar_nn)]
          congr 1; ring
        · simp [hgb]
      · rw [dif_neg ht]; symm
        apply Finset.sum_eq_zero; intro s _; apply Finset.sum_eq_zero; intro a _
        simp [Xv, ht]
    have hsumX2 : ∑ p ∈ idxSet, (Xv p) ^ 2 ≤ (H : ℝ) ^ 2 := by
      dsimp only [idxSet]
      rw [Finset.sum_product]
      refine le_trans ?_ (lemma11_law_of_total_variance D.M σ h0)
      refine Finset.sum_le_sum fun t _ => ?_
      rw [Finset.sum_product]
      by_cases ht : t + 1 < H
      · rw [dif_pos ht]
        have hcoll : ∑ s : Fin S, ∑ a : Fin A, (Xv (t, s, a)) ^ 2 ≤
            ∑ s : Fin S, occStateNat D.M.s1 D.M.P (fullKnownSet H S A) σ t s *
              varDist (D.M.P ⟨t, by omega⟩ s (σ ⟨t, by omega⟩ s))
                (valFunNat D.M.P (fullKnownSet H S A) D.M.r σ (t + 1)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [Finset.sum_eq_single (σ ⟨t, by omega⟩ s)]
          · dsimp only [Xv]
            rw [dif_pos ht]
            have hvar_nn := varDist_nonneg (D.M.P_nonneg ⟨t, by omega⟩ s (σ ⟨t, by omega⟩ s))
              (v := trueVal D.M σ ⟨t + 1, ht⟩)
            split_ifs
            · rw [Real.sq_sqrt (mul_nonneg (occSA_nonneg D.M.s1 hP_KB σ _ s _) hvar_nn)]
              have hocc_le : occSA D.M.s1 D.M.P D.KB σ ⟨t, by omega⟩ s (σ ⟨t, by omega⟩ s) ≤
                  occStateNat D.M.s1 D.M.P (fullKnownSet H S A) σ t s := by
                have h1 : occSA D.M.s1 D.M.P D.KB σ ⟨t, by omega⟩ s (σ ⟨t, by omega⟩ s) =
                    occState D.M.s1 D.M.P D.KB σ ⟨t, by omega⟩ s := by simp [occSA]
                rw [h1]
                exact occState_mono_known D.M.s1 (fun _ => Finset.subset_univ _)
                  (D.M.validKernel (fullKnownSet H S A)) σ ⟨t, by omega⟩ s
              exact mul_le_mul_of_nonneg_right hocc_le hvar_nn
            · norm_num
              exact mul_nonneg (occStateNat_nonneg D.M.s1 (D.M.validKernel _) σ t s) hvar_nn
          · intro a _ hne
            dsimp only [Xv]; rw [dif_pos ht]
            split_ifs
            · have h0 : occSA D.M.s1 D.M.P D.KB σ ⟨t, by omega⟩ s a = 0 := by simp [occSA, Ne.symm hne]
              simp [h0]
            · simp
          · intro hm; exact absurd (Finset.mem_univ _) hm
        exact hcoll
      · rw [dif_neg ht]
        have : ∑ s : Fin S, ∑ a : Fin A, (Xv (t, s, a)) ^ 2 = 0 :=
          Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => by simp [Xv, ht]
        rw [this]
    have hsumY2 : ∑ p ∈ idxSet, (Yv p) ^ 2 ≤
        2 * (S : ℝ) * (D.iota : ℝ) * (C_psiB * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) := by
      have h1 : ∑ p ∈ idxSet, (Yv p) ^ 2 ≤
          2 * (S : ℝ) * (D.iota : ℝ) * ∑ t ∈ Finset.range (H - 1),
            if ht : t < H then
              ∑ s : Fin S, ∑ a : Fin A,
                if isGB t ht s a then occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a / (D.NB ⟨t, ht⟩ s a : ℝ) else 0
            else 0 := by
        dsimp only [idxSet]
        rw [Finset.sum_product, Finset.mul_sum]
        refine le_trans ?_
          (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico h0.val (H - 1))
            (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
            (fun t _ _ => by
              apply mul_nonneg (by positivity)
              split_ifs
              · exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => by
                  split_ifs
                  · exact div_nonneg (occSA_nonneg D.M.s1 hP_KB σ _ s a) (Nat.cast_nonneg _)
                  · exact le_refl 0
              · exact le_refl 0))
        refine Finset.sum_le_sum fun t ht_ico => ?_
        have ht1 : t + 1 < H := by have := (Finset.mem_Ico.mp ht_ico).2; omega
        have htH : t < H := by omega
        rw [Finset.sum_product, dif_pos htH, Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        dsimp only [Yv]; rw [dif_pos ht1]
        split_ifs with hgb
        · have hocc_nn := occSA_nonneg D.M.s1 hP_KB σ ⟨t, htH⟩ s a
          rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by positivity) hocc_nn) (Nat.cast_nonneg _))]
          ring_nf; exact le_refl _
        · simp
      exact le_trans h1 (mul_le_mul_of_nonneg_left hClaimA (by positivity))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq idxSet Xv Yv
    have hprod_le : (∑ p ∈ idxSet, (Xv p) ^ 2) * (∑ p ∈ idxSet, (Yv p) ^ 2) ≤
        (Real.sqrt (2 * C_psiB) *
          Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ))) ^ 2 := by
      have hX_nn : 0 ≤ ∑ p ∈ idxSet, (Xv p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hY_nn : 0 ≤ ∑ p ∈ idxSet, (Yv p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : (∑ p ∈ idxSet, (Xv p) ^ 2) * (∑ p ∈ idxSet, (Yv p) ^ 2) ≤
          (H : ℝ) ^ 2 * (2 * (S : ℝ) * (D.iota : ℝ) * (C_psiB * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ))) :=
        mul_le_mul hsumX2 hsumY2 hY_nn (by positivity)
      have h2 : (Real.sqrt (2 * C_psiB) *
          Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ))) ^ 2 =
          (2 * C_psiB) * ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by dsimp only [C_psiB]; positivity), Real.sq_sqrt (by positivity)]
      rw [h2]
      have heq : (H : ℝ) ^ 2 * (2 * (S : ℝ) * (D.iota : ℝ) * (C_psiB * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ))) =
          (2 * C_psiB) * ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) := by ring
      linarith only [h1, heq]
    rw [hLHS_eq]
    have hsq_le : (∑ p ∈ idxSet, Xv p * Yv p) ^ 2 ≤
        (Real.sqrt (2 * C_psiB) *
          Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ))) ^ 2 :=
      le_trans hcs hprod_le
    nlinarith only [hsq_le, show 0 ≤ Real.sqrt (2 * C_psiB) *
      Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) by positivity]
  -- Combine all pieces in (U1) using lemma12_numeric_consts!
  have hnum := lemma12_numeric_consts
  have h92_le : 92 * (H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ) *
      (C_psiB * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) ≤
      (92 * C_psiB / 16) * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by
    have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast D.hH
    have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast D.hS
    have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast D.hA
    have h16 : (16 : ℝ) ≤ (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) := by
      have hHsq : (4 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH2]
      have hSA : (4 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith only [hS2, hA2]
      nlinarith only [hHsq, hSA]
    have hm := mul_le_mul_of_nonneg_left h16
      (show 0 ≤ (92 * C_psiB / 16) * (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) by
        dsimp only [C_psiB]; positivity)
    have hrw1 : (92 * C_psiB / 16) * (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) * 16 =
        92 * (H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ) *
        (C_psiB * (H : ℝ) * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) := by ring
    have hrw2 : (92 * C_psiB / 16) * (H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ) *
        ((H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ)) =
        (92 * C_psiB / 16) * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by ring
    linarith only [hm, hrw1, hrw2]
  have hinner_tot : (∑ t ∈ Finset.Ico h0.val (H - 1),
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A, occSA D.M.s1 D.M.P D.KB σ ⟨t, ht⟩ s a * phi ⟨t, ht⟩ s a
      else 0) ≤
      ((701 / 100 : ℝ) * Real.sqrt (2 * C_psiB)) *
        Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) +
      (92 * C_psiB / 16 + 1240000 / 2 +
        2 * (Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4)) *
        ((H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hVar_CS (by norm_num : (0 : ℝ) ≤ 701 / 100)
    have h2 := mul_le_mul_of_nonneg_left hClaimA (show 0 ≤ 92 * (H : ℝ) ^ 2 * (S : ℝ) * (D.iota : ℝ) by positivity)
    have hrw1 : (701 / 100 : ℝ) * (Real.sqrt (2 * C_psiB) *
          Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ))) =
        ((701 / 100 : ℝ) * Real.sqrt (2 * C_psiB)) *
          Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) := by ring
    have hrw2 : (92 * C_psiB / 16 + 1240000 / 2 +
          2 * (Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4)) *
          ((H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ)) =
        (92 * C_psiB / 16) * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) +
        (1240000 / 2 + 2 * (Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4)) *
          (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by ring
    linarith only [hsplit_inner, h1, h2, h92_le, hClaimB, hrw1, hrw2]
  have hmul_e2 := mul_le_mul_of_nonneg_left hinner_tot (show 0 ≤ Real.exp 1 ^ 2 by positivity)
  have hvar_final := mul_le_mul_of_nonneg_right hnum.2.2.1
    (Real.sqrt_nonneg ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)))
  have hlow_final := mul_le_mul_of_nonneg_right hnum.2.2.2
    (show 0 ≤ (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) by positivity)
  have hexp_e2 : Real.exp 1 ^ 2 * (((701 / 100 : ℝ) * Real.sqrt (2 * C_psiB)) *
        Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) +
      (92 * C_psiB / 16 + 1240000 / 2 +
        2 * (Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4)) *
        ((H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ))) =
      (Real.exp 1 ^ 2 * ((701 / 100 : ℝ) * Real.sqrt (2 * C_psiB))) *
        Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) +
      (Real.exp 1 ^ 2 * (92 * C_psiB / 16 + 1240000 / 2 +
        2 * (Real.exp 1 * (2 * (2 * Real.exp 1 * tauCoeff + 2)) + 780 * Real.exp 1 ^ 3 / 4))) *
        ((H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ)) := by ring
  unfold Bm
  have hBm_rw : 20000000 * ((H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ)) =
      20000000 * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by ring
  linarith only [hU1, hmul_e2, hexp_e2, hvar_final, hlow_final, hBm_rw]

-- Lemma 12 (Master Unrolling and Phase B Error Bound).
theorem lemma12_phaseB_unroll {H S A K : ℕ} (D : PhaseBData H S A K) :
    let Qlo := ebQlo D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
    let Qhi := ebQhi D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
    let Vlo := ebVlo D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
    let Vhi := ebVhi D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
    let piBar := ebPiBar D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
    let W : Fin H → Fin S → ℝ := fun h s => (Vhi h s - Vlo h s) + (Vhi h s - trueVal D.M piBar h s)
    -- Part 1: Master unrolling bound for any policy σ in Π_m agreeing with piBar after h0
    (∀ (h0 : Fin H), h0.val + 1 < H → ∀ (σ : Policy H S A),
      InSurvSet D.As σ →
      (∀ (t : Fin H), h0.val < t.val → σ t = piBar t) →
      (σ h0 = piBar h0 →
        ∑ s : Fin S, occState D.M.s1 D.M.P D.KB σ h0 s * W h0 s ≤ Bm H S A D.iota D.Km) ∧
      (∑ s : Fin S, occState D.M.s1 D.M.P D.KB σ h0 s * (Qhi h0 s (σ h0 s) - Qlo h0 s (σ h0 s)) ≤
        Bm H S A D.iota D.Km)) ∧
    -- Part 2: Final known-set escape bound for any π in Π_m
    (∀ (π : Policy H S A), InSurvSet D.As π →
      (H : ℝ) * (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if (s, a) ∉ D.KB ⟨t, ht⟩ then occSA D.M.s1 D.M.P D.KB π ⟨t, ht⟩ s a else 0
        else 0) ≤ Bm H S A D.iota D.Km) := by
  classical
  intro Qlo Qhi Vlo Vhi piBar W
  have hA_pos : 0 < A := by have := D.hA; omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by have := D.hH; omega : 0 < H)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by have := D.hS; omega : 0 < S)
  have hKm_pos : (0 : ℝ) < (D.Km : ℝ) := by exact_mod_cast D.hKm_pos
  have hiota_pos : (0 : ℝ) < (D.iota : ℝ) := by exact_mod_cast (by have := D.hiota; omega : 0 < D.iota)
  have hP_KB : ValidKernel D.M.P D.KB := D.M.validKernel D.KB
  have hL9 := lemma9_optimism_pessimism D.hH D.hS hA_pos D.hK D.hiota D.hTN
    D.M D.As D.hAs D.hpiStar D.KB D.PhatB D.hPhatB D.NB D.hNB_le_K
    (fun h hh s a hm => D.hB_ip_pHat h hh s a hm (vStar D.M hA_pos ⟨h.val + 1, hh⟩)
      (fun s' => trueVal_bounds D.M (piStar D.M hA_pos) ⟨h.val + 1, hh⟩ s'))
  -- Now instantiate Part 1 (i) and (ii) via lemma12_master_unroll, and Part 2 directly via Claim B!
  refine ⟨fun h0 hh0 σ hσ hagree => ⟨fun hσ0 => ?_, ?_⟩, fun π hπ => ?_⟩
  · apply lemma12_master_unroll D h0 hh0 σ hσ hagree (W h0)
      (fun s => by have h2 := hL9.2.2.1 h0 s; dsimp only [W]; linarith only [h2.2.1, h2.2.2.2])
    intro s hmem
    have hnb := D.hNB_le_K h0 hh0 s (σ h0 s) hmem
    have hL10 := lemma10_coupled_recursion D.hH D.hS hA_pos D.hK D.hiota D.hTN
      D.M D.As D.hAs D.KB D.PhatB D.hPhatB D.NB h0 hh0
      (fun s' => by
        have hV1 := hL9.2.1 ⟨h0.val + 1, hh0⟩ s'
        have htv := trueVal_bounds D.M piBar ⟨h0.val + 1, hh0⟩ s'
        have htv_le := trueVal_le_vStar D.M hA_pos piBar ⟨h0.val + 1, hh0⟩ s'
        exact ⟨hV1.1, by linarith only [hV1.2.1, hV1.2.2.1], hV1.2.2.2, htv.1, by linarith only [htv_le, hV1.2.2.1]⟩)
      s (σ h0 s) hmem hnb.1 hnb.2
      (D.hB_trans_2 h0 hh0 s _ hmem) (D.hB_trans_4H h0 hh0 s _ hmem)
      (D.hB_ip_p h0 hh0 s _ hmem (Vhi ⟨h0.val + 1, hh0⟩)
        (fun s' => ⟨by have := hL9.2.1 ⟨h0.val + 1, hh0⟩ s'; linarith only [this.1, this.2.1, this.2.2.1],
                    (hL9.2.1 ⟨h0.val + 1, hh0⟩ s').2.2.2⟩))
    have hV0 := hL9.2.1 h0 s
    have htv0 := trueVal_bounds D.M piBar h0 s
    exact hL10.2.2.2 (congrFun hσ0 s) hV0.1 hV0.2.2.2 htv0.1
  · apply lemma12_master_unroll D h0 hh0 σ hσ hagree (fun s => Qhi h0 s (σ h0 s) - Qlo h0 s (σ h0 s))
      (fun s => by have hq := hL9.1 h0 s (σ h0 s); linarith only [hq.1, hq.2.2.2, hH_pos])
    intro s hmem
    have hnb := D.hNB_le_K h0 hh0 s (σ h0 s) hmem
    have hL10 := lemma10_coupled_recursion D.hH D.hS hA_pos D.hK D.hiota D.hTN
      D.M D.As D.hAs D.KB D.PhatB D.hPhatB D.NB h0 hh0
      (fun s' => by
        have hV1 := hL9.2.1 ⟨h0.val + 1, hh0⟩ s'
        have htv := trueVal_bounds D.M piBar ⟨h0.val + 1, hh0⟩ s'
        have htv_le := trueVal_le_vStar D.M hA_pos piBar ⟨h0.val + 1, hh0⟩ s'
        exact ⟨hV1.1, by linarith only [hV1.2.1, hV1.2.2.1], hV1.2.2.2, htv.1, by linarith only [htv_le, hV1.2.2.1]⟩)
      s (σ h0 s) hmem hnb.1 hnb.2
      (D.hB_trans_2 h0 hh0 s _ hmem) (D.hB_trans_4H h0 hh0 s _ hmem)
      (D.hB_ip_p h0 hh0 s _ hmem (Vhi ⟨h0.val + 1, hh0⟩)
        (fun s' => ⟨by have := hL9.2.1 ⟨h0.val + 1, hh0⟩ s'; linarith only [this.1, this.2.1, this.2.2.1],
                    (hL9.2.1 ⟨h0.val + 1, hh0⟩ s').2.2.2⟩))
    exact hL10.2.2.1
  · -- Part 2: Escape outside KB <= 2H * sum_{not in G^B} <= Bm!
    obtain ⟨hGB_sub, _, hClaimB⟩ := lemma12_claims_AB D π hπ
    have hsub : (H : ℝ) * (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if (s, a) ∉ D.KB ⟨t, ht⟩ then occSA D.M.s1 D.M.P D.KB π ⟨t, ht⟩ s a else 0
        else 0) ≤
        2 * (H : ℝ) * (∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if ¬ ((s, a) ∈ D.KA ⟨t, ht⟩ ∧
                (6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
                    (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) +
                  (8 * (NB_min H S D.iota : ℝ) + 32 * (D.iota : ℝ)) / (D.LB : ℝ)) ≤
                  (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.M.P D.KA e.1 ⟨t, ht⟩ s a)).sum ∧
                32 * (D.iota : ℝ) / (D.LB : ℝ) ≤
                  (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, ht⟩ s a)).sum)
              then occSA D.M.s1 D.M.P D.KB π ⟨t, ht⟩ s a else 0
          else 0) := by
      have h1 : (∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if (s, a) ∉ D.KB ⟨t, ht⟩ then occSA D.M.s1 D.M.P D.KB π ⟨t, ht⟩ s a else 0
          else 0) ≤
          ∑ t ∈ Finset.range (H - 1),
            if ht : t < H then
              ∑ s : Fin S, ∑ a : Fin A,
                if ¬ ((s, a) ∈ D.KA ⟨t, ht⟩ ∧
                  (6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
                      (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) +
                    (8 * (NB_min H S D.iota : ℝ) + 32 * (D.iota : ℝ)) / (D.LB : ℝ)) ≤
                    (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.M.P D.KA e.1 ⟨t, ht⟩ s a)).sum ∧
                  32 * (D.iota : ℝ) / (D.LB : ℝ) ≤
                    (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, ht⟩ s a)).sum)
                then occSA D.M.s1 D.M.P D.KB π ⟨t, ht⟩ s a else 0
            else 0 := by
        refine Finset.sum_le_sum fun t ht_r => ?_
        have ht1 : t < H - 1 := Finset.mem_range.mp ht_r
        have htH : t < H := by omega
        rw [dif_pos htH, dif_pos htH]
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
        have hocc_nn := occSA_nonneg D.M.s1 hP_KB π ⟨t, htH⟩ s a
        by_cases hnotKB : (s, a) ∉ D.KB ⟨t, htH⟩
        · have hnotGB : ¬ ((s, a) ∈ D.KA ⟨t, htH⟩ ∧
              (6 * Real.exp 1 * (H : ℝ) * (S : ℝ) * (D.iota : ℝ) *
                  (260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) +
                (8 * (NB_min H S D.iota : ℝ) + 32 * (D.iota : ℝ)) / (D.LB : ℝ)) ≤
                (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.M.P D.KA e.1 ⟨t, htH⟩ s a)).sum ∧
              32 * (D.iota : ℝ) / (D.LB : ℝ) ≤
                (D.muRaw.map (fun e => e.2 * occSA D.M.s1 D.PhatA D.KA e.1 ⟨t, htH⟩ s a)).sum) :=
            fun hgb => hnotKB (hGB_sub t (by omega) s a hgb)
          rw [if_pos hnotKB, if_pos hnotGB]
        · rw [if_neg hnotKB]
          split_ifs
          · exact le_refl 0
          · exact hocc_nn
      have hnn : 0 ≤ ∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if (s, a) ∉ D.KB ⟨t, ht⟩ then occSA D.M.s1 D.M.P D.KB π ⟨t, ht⟩ s a else 0
          else 0 := Finset.sum_nonneg fun t _ => by
        split_ifs
        · exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => by
            split_ifs
            · exact le_refl 0
            · exact occSA_nonneg D.M.s1 hP_KB π _ s a
        · exact le_refl 0
      nlinarith only [h1, hnn, hH_pos]
    have hnum := lemma12_numeric_consts
    have he2_ge1 : (1 : ℝ) ≤ Real.exp 1 ^ 2 := by
      have := exp_one_gt_2718; nlinarith only [this]
    have hcoeff_le : (1240000 / 2 + 2 * (Real.exp 1 * (2 * (2 * Real.exp 1 *
        (6 * Real.exp 1 * (260 * Real.exp 1 ^ 2) + 5) + 2)) + 780 * Real.exp 1 ^ 3 / 4)) ≤ 20000000 := by
      have hnn_C : 0 ≤ 92 * (128 * Real.exp 1 ^ 2 + 780 * Real.exp 1 ^ 3) / 16 := by positivity
      have hnn_B : 0 ≤ 1240000 / 2 + 2 * (Real.exp 1 * (2 * (2 * Real.exp 1 *
          (6 * Real.exp 1 * (260 * Real.exp 1 ^ 2) + 5) + 2)) + 780 * Real.exp 1 ^ 3 / 4) := by positivity
      nlinarith only [hnum.2.2.2, he2_ge1, hnn_C, hnn_B]
    have hterm_le := mul_le_mul_of_nonneg_right hcoeff_le
      (show 0 ≤ (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) by positivity)
    unfold Bm
    have hsq_nn : 0 ≤ 10000 * Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ)) := by
      positivity
    have hrw1 : (1240000 / 2 + 2 * (Real.exp 1 * (2 * (2 * Real.exp 1 *
          (6 * Real.exp 1 * (260 * Real.exp 1 ^ 2) + 5) + 2)) + 780 * Real.exp 1 ^ 3 / 4)) *
          ((H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ)) =
        (1240000 / 2 + 2 * (Real.exp 1 * (2 * (2 * Real.exp 1 *
          (6 * Real.exp 1 * (260 * Real.exp 1 ^ 2) + 5) + 2)) + 780 * Real.exp 1 ^ 3 / 4)) *
          (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by ring
    have hrw2 : 20000000 * ((H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ)) =
        20000000 * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (D.iota : ℝ) / (D.Km : ℝ) := by ring
    linarith only [hsub, hClaimB, hterm_le, hsq_nn, hrw1, hrw2]

-- Lemma 13 (Per-Epoch Regret Guarantee for Π_{m+1}).
theorem lemma13_epoch_regret {H S A K : ℕ} (D : PhaseBData H S A K)
    (π : Policy H S A)
    (hπ_next : InSurvSet (ebElimNext D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN) π) :
    vStarInit D.M (by have := D.hH; omega) (by have := D.hA; omega) -
      trueValInit D.M (by have := D.hH; omega) π ≤
    3 * (H : ℝ) * Bm H S A D.iota D.Km := by
  have hH_pos : 0 < H := by have := D.hH; omega
  have hA_pos : 0 < A := by have := D.hA; omega
  have hP_KB : ValidKernel D.M.P D.KB := D.M.validKernel D.KB
  set Qlo := ebQlo D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
  set Qhi := ebQhi D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
  set Vlo := ebVlo D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
  set Vhi := ebVhi D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
  set piBar := ebPiBar D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
  set W : Fin H → Fin S → ℝ := fun h s => (Vhi h s - Vlo h s) + (Vhi h s - trueVal D.M piBar h s)
  have hπ_cur : InSurvSet D.As π := fun h s =>
    ebElimNext_subset D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN h s (hπ_next h s)
  have hpiBar_cur : InSurvSet D.As piBar :=
    ebPiBar_mem D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN
  have hL9 := lemma9_optimism_pessimism D.hH D.hS hA_pos D.hK D.hiota D.hTN
    D.M D.As D.hAs D.hpiStar D.KB D.PhatB D.hPhatB D.NB D.hNB_le_K
    (fun h hh s a hm => D.hB_ip_pHat h hh s a hm (vStar D.M hA_pos ⟨h.val + 1, hh⟩)
      (fun s' => trueVal_bounds D.M (piStar D.M hA_pos) ⟨h.val + 1, hh⟩ s'))
  have hL12 := lemma12_phaseB_unroll D
  -- Stopped Performance Difference Lemma via absorbing_unroll_le with c = 1!
  let e : ℕ → Fin S → ℝ := fun t s =>
    if ht : t < H then vStar D.M hA_pos ⟨t, ht⟩ s - trueVal D.M π ⟨t, ht⟩ s else 0
  let phi : Fin H → Fin S → Fin A → ℝ := fun h s a =>
    if h.val + 1 < H then
      if (s, a) ∈ D.KB h then vStar D.M hA_pos h s - qStar D.M hA_pos h s a else (H : ℝ)
    else 0
  have he_step : ∀ (t : ℕ) (ht : t < H), 0 ≤ t → ∀ s : Fin S,
      e t s ≤ phi ⟨t, ht⟩ s (π ⟨t, ht⟩ s) +
        (1 : ℝ) * (if (s, π ⟨t, ht⟩ s) ∈ D.KB ⟨t, ht⟩ then
          ∑ s' : Fin S, D.M.P ⟨t, ht⟩ s (π ⟨t, ht⟩ s) s' * e (t + 1) s' else 0) := by
    intro t ht _ s
    set h : Fin H := ⟨t, ht⟩
    set a := π h s
    by_cases ht1 : t + 1 < H
    · have htv : trueVal D.M π h s = D.M.r h s a + iprod (D.M.P h s a) (trueVal D.M π ⟨t + 1, ht1⟩) := by
        unfold trueVal valFun iprod
        rw [valFunNat, dif_pos ht]
        simp [ht1, fullKnownSet, h, a]
      have hqs : qStar D.M hA_pos h s a = D.M.r h s a + iprod (D.M.P h s a) (vStar D.M hA_pos ⟨t + 1, ht1⟩) := by
        unfold qStar vStar trueQ qFun trueVal valFun iprod
        simp [ht1, fullKnownSet, h]
      by_cases hm : (s, a) ∈ D.KB h
      · dsimp only [e, phi]
        rw [dif_pos ht, if_pos ht1, if_pos hm, if_pos hm, one_mul]
        have hsum_e : ∑ s' : Fin S, D.M.P h s a s' * (if ht' : t + 1 < H then
            vStar D.M hA_pos ⟨t + 1, ht'⟩ s' - trueVal D.M π ⟨t + 1, ht'⟩ s' else 0) =
            iprod (D.M.P h s a) (vStar D.M hA_pos ⟨t + 1, ht1⟩) -
            iprod (D.M.P h s a) (trueVal D.M π ⟨t + 1, ht1⟩) := by
          unfold iprod; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s' _ => by rw [dif_pos ht1]; ring
        rw [hsum_e]
        linarith only [htv, hqs]
      · dsimp only [e, phi]
        rw [dif_pos ht, if_pos ht1, if_neg hm, if_neg hm, mul_zero, add_zero]
        have hv := trueVal_bounds D.M (piStar D.M hA_pos) h s
        have htvb := trueVal_bounds D.M π h s
        change trueVal D.M (piStar D.M hA_pos) h s - trueVal D.M π h s ≤ (H : ℝ)
        linarith only [hv.2, htvb.1]
    · -- Terminal stage t = H - 1: r_{H-1}(s, pi(s)) = vStar(H-1, s), so e (H-1) s = 0!
      have ht_last : t = H - 1 := by omega
      have hfin : h = ⟨H - 1, by omega⟩ := Fin.ext ht_last
      have htv : trueVal D.M π h s = D.M.r h s a := by
        unfold trueVal valFun; rw [valFunNat, dif_pos ht]; simp [ht1, h, a]
      have hr_eq : D.M.r h s a = vStar D.M hA_pos h s := by
        have hmem := hπ_next h s
        dsimp only [a]
        rw [hfin] at hmem ⊢
        exact hL9.2.2.2.2.2.2 s (π ⟨H - 1, by omega⟩ s) hmem
      dsimp only [e, phi]
      rw [dif_pos ht, if_neg ht1]
      have he0 : vStar D.M hA_pos ⟨t, ht⟩ s - trueVal D.M π ⟨t, ht⟩ s = 0 := by
        dsimp only [h] at htv hr_eq
        linarith only [htv, hr_eq]
      rw [he0, zero_add, one_mul]
      split_ifs
      · apply Finset.sum_nonneg; intro s' _
        rw [mul_zero]
      · exact le_refl 0
  have hunroll := absorbing_unroll_le D.M.s1 D.M.P D.KB hP_KB π e phi 1 (by norm_num)
    0 (Nat.zero_le H) (fun s => by dsimp only [e]; rw [dif_neg (lt_irrefl H)]) he_step
  have hPDL : vStarInit D.M hH_pos hA_pos - trueValInit D.M hH_pos π ≤
      (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if (s, a) ∈ D.KB ⟨t, ht⟩ then
              occSA D.M.s1 D.M.P D.KB π ⟨t, ht⟩ s a * (vStar D.M hA_pos ⟨t, ht⟩ s - qStar D.M hA_pos ⟨t, ht⟩ s a)
            else 0
        else 0) +
      (H : ℝ) * ∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if (s, a) ∉ D.KB ⟨t, ht⟩ then occSA D.M.s1 D.M.P D.KB π ⟨t, ht⟩ s a else 0
        else 0 := by
    have hLHS : ∑ s : Fin S, occStateNat D.M.s1 D.M.P D.KB π 0 s * e 0 s =
        vStarInit D.M hH_pos hA_pos - trueValInit D.M hH_pos π := by
      simp [occStateNat, e, hH_pos, vStarInit, trueValInit, vStar]
    rw [hLHS, Nat.Ico_zero_eq_range] at hunroll
    refine le_trans hunroll ?_
    have hdrop : (∑ t ∈ Finset.range H,
        if ht : t < H then
          (1 : ℝ) ^ (t - 0) * ∑ s : Fin S, occStateNat D.M.s1 D.M.P D.KB π t s * phi ⟨t, ht⟩ s (π ⟨t, ht⟩ s)
        else 0) =
        ∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A, occSA D.M.s1 D.M.P D.KB π ⟨t, ht⟩ s a * phi ⟨t, ht⟩ s a
          else 0 := by
      symm
      calc _ = ∑ t ∈ Finset.range (H - 1),
              if ht : t < H then
                (1 : ℝ) ^ (t - 0) * ∑ s : Fin S, occStateNat D.M.s1 D.M.P D.KB π t s * phi ⟨t, ht⟩ s (π ⟨t, ht⟩ s)
              else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            split_ifs with ht
            · rw [one_pow, one_mul, sum_occSA_mul D.M.s1 D.M.P D.KB π ⟨t, ht⟩ (phi ⟨t, ht⟩)]; rfl
            · rfl
        _ = ∑ t ∈ Finset.range H,
              if ht : t < H then
                (1 : ℝ) ^ (t - 0) * ∑ s : Fin S, occStateNat D.M.s1 D.M.P D.KB π t s * phi ⟨t, ht⟩ s (π ⟨t, ht⟩ s)
              else 0 := by
            apply Finset.sum_subset (Finset.range_mono (Nat.sub_le H 1))
            intro t htH htnot
            rw [Finset.mem_range] at htH htnot
            rw [dif_pos htH]
            have hnot1 : ¬ (t + 1 < H) := by omega
            have : ∀ s, phi ⟨t, htH⟩ s (π ⟨t, htH⟩ s) = 0 := fun s => by dsimp only [phi]; rw [if_neg hnot1]
            simp [this]
    rw [hdrop, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht_r => ?_
    have ht1 : t < H - 1 := Finset.mem_range.mp ht_r
    have htH : t < H := by omega
    rw [dif_pos htH, dif_pos htH, dif_pos htH, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    dsimp only [phi]; rw [if_pos (by omega : t + 1 < H)]
    by_cases hm : (s, a) ∈ D.KB ⟨t, htH⟩
    · rw [if_pos hm, if_pos hm, if_neg (not_not.mpr hm)]; ring_nf; exact le_refl _
    · rw [if_neg hm, if_neg hm, if_pos hm]; ring_nf; exact le_refl _
  -- Bound each stage h0 < H - 1 by 2 * Bm using switched policies σ^(h0, 0) and σ^(h0, 1) + Lemma 12!
  have hStage : ∀ t ∈ Finset.range (H - 1),
      (if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if (s, a) ∈ D.KB ⟨t, ht⟩ then
            occSA D.M.s1 D.M.P D.KB π ⟨t, ht⟩ s a * (vStar D.M hA_pos ⟨t, ht⟩ s - qStar D.M hA_pos ⟨t, ht⟩ s a)
          else 0
      else 0) ≤ 2 * Bm H S A D.iota D.Km := by
    intro t ht_r
    have ht1 : t < H - 1 := Finset.mem_range.mp ht_r
    have htH : t < H := by omega
    rw [dif_pos htH]
    set h0 : Fin H := ⟨t, htH⟩
    let σ0 : Policy H S A := fun u s => if u.val < h0.val then π u s else piBar u s
    let σ1 : Policy H S A := fun u s => if u.val ≤ h0.val then π u s else piBar u s
    have hσ0_mem : InSurvSet D.As σ0 := fun u s => by
      dsimp only [σ0]; split_ifs; exact hπ_cur u s; exact hpiBar_cur u s
    have hσ1_mem : InSurvSet D.As σ1 := fun u s => by
      dsimp only [σ1]; split_ifs; exact hπ_cur u s; exact hpiBar_cur u s
    have hσ0_occ : ∀ s, occState D.M.s1 D.M.P D.KB σ0 h0 s = occState D.M.s1 D.M.P D.KB π h0 s := fun s =>
      occStateNat_congr_prefix D.M.s1 D.M.P D.M.P D.KB D.KB σ0 π h0.val
        (fun _ _ => rfl) (fun _ _ => rfl) (fun u hu => by funext x; dsimp only [σ0]; rw [if_pos hu]) s
    have hσ1_occ : ∀ s, occState D.M.s1 D.M.P D.KB σ1 h0 s = occState D.M.s1 D.M.P D.KB π h0 s := fun s =>
      occStateNat_congr_prefix D.M.s1 D.M.P D.M.P D.KB D.KB σ1 π h0.val
        (fun _ _ => rfl) (fun _ _ => rfl) (fun u hu => by funext x; dsimp only [σ1]; rw [if_pos (le_of_lt hu)]) s
    have h12_0 := (hL12.1 h0 (by dsimp only [h0]; omega) σ0 hσ0_mem
      (fun u hu => by funext x; dsimp only [σ0]; rw [if_neg (by omega)])).1
      (by funext x; dsimp only [σ0]; rw [if_neg (lt_irrefl _)])
    have h12_1 := (hL12.1 h0 (by dsimp only [h0]; omega) σ1 hσ1_mem
      (fun u hu => by funext x; dsimp only [σ1]; rw [if_neg (by omega)])).2
    have hσ1_h0 : ∀ s, σ1 h0 s = π h0 s := fun s => by dsimp only [σ1]; rw [if_pos (le_refl _)]
    have hterm_s : ∀ s : Fin S,
        (∑ a : Fin A, if (s, a) ∈ D.KB h0 then
          occSA D.M.s1 D.M.P D.KB π h0 s a * (vStar D.M hA_pos h0 s - qStar D.M hA_pos h0 s a) else 0) ≤
        occState D.M.s1 D.M.P D.KB σ0 h0 s * W h0 s +
        occState D.M.s1 D.M.P D.KB σ1 h0 s * (Qhi h0 s (σ1 h0 s) - Qlo h0 s (σ1 h0 s)) := by
      intro s
      rw [Finset.sum_eq_single (π h0 s)]
      · rw [hσ0_occ s, hσ1_occ s, hσ1_h0 s]
        have hocc_nn := occState_nonneg D.M.s1 hP_KB π h0 s
        have hW_nn : 0 ≤ W h0 s := by have h2 := hL9.2.2.1 h0 s; dsimp only [W]; linarith only [h2.1, h2.2.2.1]
        have hQ_nn : 0 ≤ Qhi h0 s (π h0 s) - Qlo h0 s (π h0 s) := by
          have hq := hL9.1 h0 s (π h0 s); linarith only [hq.2.1, hq.2.2.1]
        by_cases hm : (s, π h0 s) ∈ D.KB h0
        · rw [if_pos hm]
          have hocc_eq : occSA D.M.s1 D.M.P D.KB π h0 s (π h0 s) = occState D.M.s1 D.M.P D.KB π h0 s := by
            simp [occSA]
          rw [hocc_eq]
          -- V* - Q* <= (Vhi - Vlo) + (Qhi - Qlo) <= W + (Qhi - Qlo)!
          have hsurv : Vlo h0 s ≤ Qhi h0 s (π h0 s) := by
            have hmem := hπ_next h0 s
            rw [(hL9.2.2.2.2.1 h0 s).2] at hmem
            exact (Finset.mem_filter.mp hmem).2
          have hV := hL9.2.1 h0 s
          have hQ := hL9.1 h0 s (π h0 s)
          have hG_nn := (hL9.2.2.1 h0 s).2.2.1
          have hgap : vStar D.M hA_pos h0 s - qStar D.M hA_pos h0 s (π h0 s) ≤
              W h0 s + (Qhi h0 s (π h0 s) - Qlo h0 s (π h0 s)) := by
            dsimp only [W]; linarith only [hsurv, hV.2.2.1, hQ.2.1, hG_nn]
          have hmul := mul_le_mul_of_nonneg_left hgap hocc_nn
          linarith only [hmul]
        · rw [if_neg hm]; nlinarith only [hocc_nn, hW_nn, hQ_nn]
      · intro a _ hne
        split_ifs
        · simp [occSA, Ne.symm hne]
        · rfl
      · intro hm; exact absurd (Finset.mem_univ _) hm
    calc _ ≤ ∑ s : Fin S, (occState D.M.s1 D.M.P D.KB σ0 h0 s * W h0 s +
            occState D.M.s1 D.M.P D.KB σ1 h0 s * (Qhi h0 s (σ1 h0 s) - Qlo h0 s (σ1 h0 s))) :=
          Finset.sum_le_sum fun s _ => hterm_s s
      _ = (∑ s : Fin S, occState D.M.s1 D.M.P D.KB σ0 h0 s * W h0 s) +
          (∑ s : Fin S, occState D.M.s1 D.M.P D.KB σ1 h0 s * (Qhi h0 s (σ1 h0 s) - Qlo h0 s (σ1 h0 s))) :=
          Finset.sum_add_distrib
      _ ≤ Bm H S A D.iota D.Km + Bm H S A D.iota D.Km := add_le_add h12_0 h12_1
      _ = 2 * Bm H S A D.iota D.Km := by ring
  have hSumStages : (∑ t ∈ Finset.range (H - 1),
      if ht : t < H then
        ∑ s : Fin S, ∑ a : Fin A,
          if (s, a) ∈ D.KB ⟨t, ht⟩ then
            occSA D.M.s1 D.M.P D.KB π ⟨t, ht⟩ s a * (vStar D.M hA_pos ⟨t, ht⟩ s - qStar D.M hA_pos ⟨t, ht⟩ s a)
          else 0
      else 0) ≤ 2 * (H : ℝ) * Bm H S A D.iota D.Km := by
    calc _ ≤ ∑ _t ∈ Finset.range (H - 1), (2 * Bm H S A D.iota D.Km) := Finset.sum_le_sum hStage
      _ = ((H - 1 : ℕ) : ℝ) * (2 * Bm H S A D.iota D.Km) := by simp
      _ ≤ (H : ℝ) * (2 * Bm H S A D.iota D.Km) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1)
          unfold Bm; positivity
      _ = 2 * (H : ℝ) * Bm H S A D.iota D.Km := by ring
  have hEsc := hL12.2 π hπ_cur
  have hBm_nn : 0 ≤ Bm H S A D.iota D.Km := by unfold Bm; positivity
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by have := D.hH; omega : 1 ≤ H)
  have h1B : Bm H S A D.iota D.Km ≤ (H : ℝ) * Bm H S A D.iota D.Km := by nlinarith only [hBm_nn, hH1]
  linarith only [hPDL, hSumStages, hEsc, h1B]

-- ############################################################################
-- Module: S07_Algorithm
-- ############################################################################

-- ============================================================================
-- Section 1: Independent-Tape Slice Bernstein Bound & Finite Union Bound
-- ============================================================================

-- Generic finite union bound over a Fintype with nonnegative weights.
lemma finset_union_bound {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (I : Finset ι)
    (B : ι → Ω → Prop) [∀ i, DecidablePred (B i)] :
    ∑ ω ∈ Finset.univ.filter (fun ω => ∃ i ∈ I, B i ω), p ω ≤
    ∑ i ∈ I, ∑ ω ∈ Finset.univ.filter (B i), p ω := by
  classical
  have hsub : Finset.univ.filter (fun ω => ∃ i ∈ I, B i ω) ⊆
      I.biUnion (fun i => Finset.univ.filter (B i)) := by
    intro ω hω
    obtain ⟨_, i, hi, hB⟩ := Finset.mem_filter.mp hω
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hB⟩⟩
  calc ∑ ω ∈ Finset.univ.filter (fun ω => ∃ i ∈ I, B i ω), p ω
      ≤ ∑ ω ∈ I.biUnion (fun i => Finset.univ.filter (B i)), p ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hp ω)
    _ ≤ ∑ i ∈ I, ∑ ω ∈ Finset.univ.filter (B i), p ω := by
        clear hsub
        induction I using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hunion : ∑ ω ∈ Finset.univ.filter (B a) ∪ s.biUnion (fun i => Finset.univ.filter (B i)), p ω ≤
              (∑ ω ∈ Finset.univ.filter (B a), p ω) +
              ∑ ω ∈ s.biUnion (fun i => Finset.univ.filter (B i)), p ω := by
            rw [← Finset.sum_union_inter]
            have hnn : 0 ≤ ∑ ω ∈ Finset.univ.filter (B a) ∩ s.biUnion (fun i => Finset.univ.filter (B i)), p ω :=
              Finset.sum_nonneg fun ω _ => hp ω
            linarith
          linarith

-- Event that the first n entries of tape (g, t, s, a) satisfy Bernstein at s'.
def tapeTransGood {G H S A K : ℕ} (M : MDP H S A) (iota : ℝ) (ω : TapeSpace G H S A K)
    (g : Fin G) (t : Fin (H - 1)) (s : Fin S) (a : Fin A) (s' : Fin S) (n : ℕ) : Prop :=
  let cnt : ℕ := (Finset.univ.filter (fun i : Fin K => i.val < n ∧ ω (g, t, s, a, i) = s')).card
  |(cnt : ℝ) / (n : ℝ) - M.P ⟨t.val, by omega⟩ s a s'| ≤
    Real.sqrt (2 * M.P ⟨t.val, by omega⟩ s a s' * iota / (n : ℝ)) + iota / (n : ℝ)

-- Marginalizing TapeSpace onto the n-entry prefix of tape (g, t, s, a) gives exact Bernstein bound.
lemma tapeProb_slice_bernstein {G H S A K : ℕ} (M : MDP H S A)
    (g : Fin G) (t : Fin (H - 1)) (s : Fin S) (a : Fin A) (s' : Fin S)
    (n : ℕ) (hn1 : 1 ≤ n) (hnK : n ≤ K) {iota : ℝ} (hiota : 0 < iota)
    [DecidablePred (fun ω : TapeSpace G H S A K => ¬ tapeTransGood M iota ω g t s a s' n)] :
    ∑ ω ∈ Finset.univ.filter (fun ω : TapeSpace G H S A K =>
        ¬ tapeTransGood M iota ω g t s a s' n),
      tapeProb M ω ≤ 2 * Real.exp (-iota) := by
  classical
  let h : Fin H := ⟨t.val, by omega⟩
  let proj : TapeSpace G H S A K → (Fin n → Fin S) :=
    fun ω j => ω (g, t, s, a, ⟨j.val, by omega⟩)
  let badSlice : (Fin n → Fin S) → Prop := fun v =>
    Real.sqrt (2 * M.P h s a s' * iota / (n : ℝ)) + iota / (n : ℝ) <
      |(∑ j : Fin n, if v j = s' then (1 : ℝ) else 0) / (n : ℝ) - M.P h s a s'|
  -- Equate cnt(ω) with indicator sum on proj ω.
  have hcnt_eq : ∀ ω : TapeSpace G H S A K,
      ((Finset.univ.filter (fun i : Fin K => i.val < n ∧ ω (g, t, s, a, i) = s')).card : ℝ) =
      ∑ j : Fin n, if proj ω j = s' then (1 : ℝ) else 0 := by
    intro ω
    have hcard : (Finset.univ.filter (fun i : Fin K => i.val < n ∧ ω (g, t, s, a, i) = s')).card =
        (Finset.univ.filter (fun j : Fin n => proj ω j = s')).card := by
      apply Finset.card_bij (fun (i : Fin K) hi => (⟨i.val, (Finset.mem_filter.mp hi).2.1⟩ : Fin n))
      · intro i hi
        have h1 := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩
      · intro i1 _ i2 _ heq
        exact Fin.ext (congrArg (fun x : Fin n => x.val) heq)
      · intro j hj
        have h1 := (Finset.mem_filter.mp hj).2
        refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, h1⟩, ?_⟩
        exact Fin.ext rfl
    rw [hcard, Finset.sum_boole]
  have hbad_iff : ∀ ω : TapeSpace G H S A K,
      ¬ tapeTransGood M iota ω g t s a s' n ↔ badSlice (proj ω) := by
    intro ω
    unfold tapeTransGood
    dsimp only [badSlice]
    rw [hcnt_eq ω]
    exact not_le
  -- Cylinder fiber probability equals prodProb on Fin n -> Fin S.
  have hfiber : ∀ v : Fin n → Fin S,
      ∑ ω ∈ Finset.univ.filter (fun ω : TapeSpace G H S A K => proj ω = v),
        tapeProb M ω = prodProb (fun _ : Fin n => M.P h s a) v := by
    intro v
    let Sset : Finset (TapeIdx G H S A K) :=
      Finset.univ.image (fun j : Fin n => (g, t, s, a, ⟨j.val, by omega⟩))
    let vExt : TapeIdx G H S A K → Fin S := fun idx =>
      if hi : idx.2.2.2.2.val < n then v ⟨idx.2.2.2.2.val, hi⟩ else M.s1
    have hfilt : Finset.univ.filter (fun ω : TapeSpace G H S A K => proj ω = v) =
        Finset.univ.filter (fun ω : TapeSpace G H S A K => ∀ idx ∈ Sset, ω idx = vExt idx) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hproj idx hidx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hidx
        simp only [vExt, dif_pos j.isLt]
        exact congrFun hproj j
      · intro hall
        funext j
        have hmem : (g, t, s, a, (⟨j.val, by omega⟩ : Fin K)) ∈ Sset :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have h1 := hall _ hmem
        simp only [vExt, dif_pos j.isLt] at h1
        exact h1
    rw [hfilt]
    unfold tapeProb
    have hcyl := prodProb_cylinder (κ := fun _ : TapeIdx G H S A K => Fin S)
      (p := tapeMarginal M) (fun _ => M.P_sum_one _ _ _) Sset vExt
    have hcyl' : ∑ ω ∈ Finset.univ.filter (fun ω : TapeSpace G H S A K => ∀ idx ∈ Sset, ω idx = vExt idx),
        prodProb (tapeMarginal M) ω = ∏ idx ∈ Sset, tapeMarginal M idx (vExt idx) := by
      convert hcyl
    rw [hcyl']
    dsimp only [Sset]
    have hinj : ∀ j1 ∈ (Finset.univ : Finset (Fin n)), ∀ j2 ∈ (Finset.univ : Finset (Fin n)),
        (g, t, s, a, (⟨j1.val, by omega⟩ : Fin K)) = (g, t, s, a, (⟨j2.val, by omega⟩ : Fin K)) → j1 = j2 := by
      intro j1 _ j2 _ heq
      have h1 := congrArg (fun x : TapeIdx G H S A K => x.2.2.2.2.val) heq
      exact Fin.ext h1
    rw [Finset.prod_image hinj]
    unfold prodProb
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [tapeMarginal, vExt, dif_pos j.isLt]
    rfl
  -- Sum fiberwise over v : Fin n -> Fin S, then apply prodProb_bernstein_bernoulli.
  have hsum_eq : (∑ ω ∈ Finset.univ.filter (fun ω : TapeSpace G H S A K =>
        ¬ tapeTransGood M iota ω g t s a s' n), tapeProb M ω) =
      ∑ v ∈ Finset.univ.filter badSlice, prodProb (fun _ : Fin n => M.P h s a) v := by
    have hfilt_eq : Finset.univ.filter (fun ω : TapeSpace G H S A K =>
        ¬ tapeTransGood M iota ω g t s a s' n) =
        Finset.univ.filter (fun ω : TapeSpace G H S A K => badSlice (proj ω)) := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbad_iff]
    rw [hfilt_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj)
          (s := Finset.univ.filter (fun ω => badSlice (proj ω)))
          (t := Finset.univ.filter badSlice)
          (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩)]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hbv : badSlice v := (Finset.mem_filter.mp hv).2
    have hfib_eq : ((Finset.univ.filter (fun ω : TapeSpace G H S A K => badSlice (proj ω))).filter
        (fun ω => proj ω = v)) = Finset.univ.filter (fun ω => proj ω = v) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun heq => ⟨by rw [heq]; exact hbv, heq⟩⟩
    rw [hfib_eq, hfiber v]
  rw [hsum_eq]
  exact prodProb_bernstein_bernoulli hn1 (M.P_nonneg h s a) (M.P_sum_one h s a) s' hiota

-- ============================================================================
-- Section 2: Pre-Scheduled Block & Slot Indexing Infrastructure
-- ============================================================================

def epochStart (epochs : List ℕ) (m : ℕ) : ℕ :=
  (epochs.take m).sum

def epochLen (epochs : List ℕ) (m : ℕ) : ℕ :=
  epochs.getD m 0

lemma epochStart_zero (epochs : List ℕ) : epochStart epochs 0 = 0 := by
  simp [epochStart]

lemma epochStart_succ (epochs : List ℕ) (m : ℕ) (hm : m < epochs.length) :
    epochStart epochs (m + 1) = epochStart epochs m + epochLen epochs m := by
  unfold epochStart epochLen
  rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some, List.sum_append,
      List.sum_singleton, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]

lemma epochStart_le_sum (epochs : List ℕ) (m : ℕ) :
    epochStart epochs m ≤ epochs.sum := by
  unfold epochStart
  have hsplit : epochs = epochs.take m ++ epochs.drop m := (List.take_append_drop m epochs).symm
  conv_rhs => rw [hsplit]
  rw [List.sum_append]
  omega

lemma epochStart_add_len_le_sum (epochs : List ℕ) (m : ℕ) (hm : m < epochs.length) :
    epochStart epochs m + epochLen epochs m ≤ epochs.sum := by
  rw [← epochStart_succ epochs m hm]
  exact epochStart_le_sum epochs (m + 1)

lemma epochStart_mono (epochs : List ℕ) {m1 m2 : ℕ} (hle : m1 ≤ m2) :
    epochStart epochs m1 ≤ epochStart epochs m2 := by
  induction hle with
  | refl => exact le_refl _
  | @step k _ ih =>
    by_cases hk : k < epochs.length
    · rw [epochStart_succ epochs k hk]; omega
    · have h1 : epochs.take (k + 1) = epochs := List.take_of_length_le (by omega)
      have h2 : epochs.take k = epochs := List.take_of_length_le (by omega)
      unfold epochStart at ih ⊢; rw [h1]; rw [h2] at ih; exact ih

-- Locate the unique epoch index containing episode k.
def findEpochAux : List ℕ → ℕ → ℕ → ℕ
  | [], _, idx => idx
  | len :: rest, rem, idx =>
    if rem < len then idx else findEpochAux rest (rem - len) (idx + 1)

def findEpoch (epochs : List ℕ) (k : ℕ) : ℕ :=
  findEpochAux epochs k 0

lemma findEpochAux_spec (es : List ℕ) :
    ∀ (rem idx : ℕ), rem < es.sum →
      let m := findEpochAux es rem idx
      idx ≤ m ∧ m - idx < es.length ∧
      (es.take (m - idx)).sum ≤ rem ∧
      rem < (es.take (m - idx)).sum + es.getD (m - idx) 0 := by
  induction es with
  | nil => intro rem idx h; simp at h
  | cons a rest ih =>
    intro rem idx hlt
    simp only [List.sum_cons] at hlt
    simp only [findEpochAux]
    split_ifs with h1
    · simp only [Nat.sub_self, List.take_zero, List.sum_nil, List.getD_cons_zero, List.length_cons]
      omega
    · push_neg at h1
      obtain ⟨hge, hlen, hlo, hhi⟩ := ih (rem - a) (idx + 1) (by omega)
      set m := findEpochAux rest (rem - a) (idx + 1)
      have hsub : m - idx = (m - (idx + 1)) + 1 := by omega
      rw [hsub]
      simp only [List.length_cons, List.take_succ_cons, List.sum_cons, List.getD_cons_succ]
      omega

lemma findEpoch_spec (epochs : List ℕ) (k : ℕ) (hk : k < epochs.sum) :
    let m := findEpoch epochs k
    m < epochs.length ∧
    epochStart epochs m ≤ k ∧
    k < epochStart epochs m + epochLen epochs m := by
  have h := findEpochAux_spec epochs k 0 hk
  simp only [Nat.sub_zero, findEpoch, epochStart, epochLen] at h ⊢
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

lemma findEpoch_unique (epochs : List ℕ) {m k : ℕ} (hm : m < epochs.length)
    (hlo : epochStart epochs m ≤ k) (hhi : k < epochStart epochs m + epochLen epochs m) :
    findEpoch epochs k = m := by
  have hk : k < epochs.sum := lt_of_lt_of_le hhi (epochStart_add_len_le_sum epochs m hm)
  obtain ⟨hm', hlo', hhi'⟩ := findEpoch_spec epochs k hk
  set m' := findEpoch epochs k
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : epochStart epochs (m' + 1) ≤ epochStart epochs m := epochStart_mono epochs (by omega)
    rw [epochStart_succ epochs m' hm'] at h1
    omega
  · have h1 : epochStart epochs (m + 1) ≤ epochStart epochs m' := epochStart_mono epochs (by omega)
    rw [epochStart_succ epochs m hm] at h1
    omega

-- Block starts helper lemmas for concatenated and replicated block lists.
lemma blockStartsAux_append (cur : ℕ) (l1 l2 : List ℕ) (hl1 : l1 ≠ []) (hl2 : l2 ≠ []) :
    blockStartsAux cur (l1 ++ l2) =
    blockStartsAux cur l1 ++ (cur + l1.sum) :: blockStartsAux (cur + l1.sum) l2 := by
  induction l1 generalizing cur with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l2 with
      | nil => contradiction
      | cons b tail =>
        simp [blockStartsAux]
    | cons b tail =>
      simp only [List.cons_append, blockStartsAux, List.sum_cons]
      have hih := ih (cur + a) (by simp)
      simp only [List.cons_append, List.sum_cons] at hih
      rw [hih]
      simp only [add_assoc]

lemma blockStartsAux_makeBlockLengths_mem (start0 L B q : ℕ)
    (hB : 0 < B) (hq : q + 1 < B) :
    start0 + 1 + (L / B + L % B + q * (L / B)) ∈
      blockStartsAux (start0 + 1) (makeBlockLengths L B) := by
  cases B with
  | zero => omega
  | succ B' =>
    simp only [makeBlockLengths]
    set ell := L / (B' + 1)
    set rem := L % (B' + 1)
    have hrep : ∀ (n cur j : ℕ), j < n →
        cur + j * ell ∈ cur :: blockStartsAux cur (List.replicate n ell) := by
      intro n
      induction n with
      | zero => intro _ _ hj; omega
      | succ n' ih =>
        intro cur j hj
        cases j with
        | zero => simp
        | succ j' =>
          cases n' with
          | zero => omega
          | succ n'' =>
            simp only [List.replicate_succ, blockStartsAux, List.mem_cons]
            right
            have h1 := ih (cur + ell) j' (by omega)
            have hrew : cur + (j' + 1) * ell = cur + ell + j' * ell := by ring
            rw [hrew]
            simpa only [List.mem_cons, List.replicate_succ] using h1
    cases B' with
    | zero => omega
    | succ B'' =>
      have h1 := hrep (B'' + 1) (start0 + 1 + (ell + rem)) q (by omega)
      have hrew : start0 + 1 + (ell + rem + q * ell) = start0 + 1 + (ell + rem) + q * ell := by omega
      rw [hrew]
      change start0 + 1 + (ell + rem) + q * ell ∈
        blockStartsAux (start0 + 1) ((ell + rem) :: ell :: List.replicate B'' ell)
      simp only [blockStartsAux]
      simpa only [List.replicate_succ] using h1

lemma blockStartsAux_replicate_flatten (cur : ℕ) (ls : List ℕ) (hls : ls ≠ []) :
    ∀ (n : ℕ) (h : ℕ), h < n →
      (0 < h → cur + h * ls.sum ∈ blockStartsAux cur (List.replicate n ls).flatten) ∧
      (∀ u ∈ blockStartsAux (cur + h * ls.sum) ls,
        u ∈ blockStartsAux cur (List.replicate n ls).flatten) := by
  intro n
  induction n generalizing cur with
  | zero => intro h hh; omega
  | succ n' ih =>
    intro h hh
    cases n' with
    | zero =>
      have hh0 : h = 0 := by omega
      subst hh0
      simp only [zero_mul, add_zero]
      exact ⟨fun h0 => by omega, fun u hu => by simpa [List.replicate] using hu⟩
    | succ n'' =>
      have hne_tail : (List.replicate (n'' + 1) ls).flatten ≠ [] := by
        simp only [List.replicate_succ, List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
        intro h1; exact absurd h1 hls
      have happ : (List.replicate (n'' + 2) ls).flatten = ls ++ (List.replicate (n'' + 1) ls).flatten := by
        simp only [List.replicate_succ, List.flatten_cons]
      rw [happ, blockStartsAux_append cur ls _ hls hne_tail]
      cases h with
      | zero =>
        simp only [zero_mul, add_zero]
        refine ⟨fun h0 => by omega, fun u hu => List.mem_append_left _ hu⟩
      | succ h' =>
        have hrew : cur + (h' + 1) * ls.sum = cur + ls.sum + h' * ls.sum := by ring
        rw [hrew]
        obtain ⟨hstart, hinner⟩ := ih (cur + ls.sum) h' (by omega)
        constructor
        · intro _
          apply List.mem_append_right
          cases h' with
          | zero => simp
          | succ h'' =>
            apply List.mem_cons_of_mem
            exact hstart (by omega)
        · intro u hu
          apply List.mem_append_right
          apply List.mem_cons_of_mem
          exact hinner u hu

-- Pre-scheduled boundary membership lemmas for full schedule epochs, stages, and sub-blocks.
lemma scheduleBlockLengthsAux_ne_nil (H S A : ℕ) (es : List ℕ) (hne : es ≠ []) :
    scheduleBlockLengthsAux H S A es ≠ [] := by
  intro hemp
  have hlen := scheduleBlockLengthsAux_length H S A es hne
  rw [hemp, List.length_nil] at hlen
  omega

lemma exploreEpochBlockLengths_ne_nil (H S A K_m : ℕ) (hS : 2 ≤ S) (hA : 2 ≤ A) :
    exploreEpochBlockLengths H S A K_m ≠ [] := by
  intro hemp
  have hlen := exploreEpochBlockLengths_length H S A K_m
  rw [hemp, List.length_nil] at hlen
  have hB : 0 < B_ep H S A := by unfold B_ep B_B; positivity
  omega

lemma mem_blockStartsAux_scheduleAux (H S A : ℕ) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A) :
    ∀ (es : List ℕ) (cur m : ℕ), m < es.length →
      (0 < m → cur + epochStart es m ∈ blockStartsAux cur (scheduleBlockLengthsAux H S A es)) ∧
      (m + 1 < es.length → ∀ u ∈ blockStartsAux (cur + epochStart es m)
          (exploreEpochBlockLengths H S A (epochLen es m)),
        u ∈ blockStartsAux cur (scheduleBlockLengthsAux H S A es)) := by
  intro es
  induction es with
  | nil => intro _ _ hm; simp at hm
  | cons a rest ih =>
    intro cur m hm
    cases rest with
    | nil =>
      have hm0 : m = 0 := by simp at hm; omega
      subst hm0
      simp [epochStart]
    | cons b tail =>
      have hne_exp := exploreEpochBlockLengths_ne_nil H S A a hS hA
      have hne_rest := scheduleBlockLengthsAux_ne_nil H S A (b :: tail) (by simp)
      have hsum_exp := exploreEpochBlockLengths_sum H S A a hH hS hA
      simp only [scheduleBlockLengthsAux]
      rw [blockStartsAux_append cur _ _ hne_exp hne_rest, hsum_exp]
      cases m with
      | zero =>
        simp only [epochStart_zero, add_zero, epochLen, List.getD_cons_zero]
        exact ⟨fun h0 => by omega, fun _ u hu => List.mem_append_left _ hu⟩
      | succ m' =>
        have hstart_eq : epochStart (a :: b :: tail) (m' + 1) = a + epochStart (b :: tail) m' := by
          simp [epochStart]
        have hlen_eq : epochLen (a :: b :: tail) (m' + 1) = epochLen (b :: tail) m' := by
          simp [epochLen]
        rw [hstart_eq, hlen_eq, ← add_assoc]
        obtain ⟨h1, h2⟩ := ih (cur + a) m' (by simp at hm ⊢; omega)
        constructor
        · intro _
          apply List.mem_append_right
          cases m' with
          | zero => simp [epochStart]
          | succ m'' =>
            apply List.mem_cons_of_mem
            exact h1 (by omega)
        · intro hlt u hu
          apply List.mem_append_right
          apply List.mem_cons_of_mem
          exact h2 (by simp at hlt ⊢; omega) u hu

lemma mem_blockStartsAux_explore (H S A K_m cur : ℕ) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A) :
    let LA := phaseAStageLen H K_m
    let LB := phaseBLen H K_m
    (∀ h < H - 1,
      (0 < h → cur + h * LA ∈ blockStartsAux cur (exploreEpochBlockLengths H S A K_m)) ∧
      (∀ u ∈ blockStartsAux (cur + h * LA) (makeBlockLengths LA (B_A_stage S A)),
        u ∈ blockStartsAux cur (exploreEpochBlockLengths H S A K_m))) ∧
    cur + phaseATotalLen H K_m ∈ blockStartsAux cur (exploreEpochBlockLengths H S A K_m) ∧
    (∀ u ∈ blockStartsAux (cur + phaseATotalLen H K_m) (makeBlockLengths LB (B_B H S A)),
      u ∈ blockStartsAux cur (exploreEpochBlockLengths H S A K_m)) := by
  intro LA LB
  have hBA : 0 < B_A_stage S A := by unfold B_A_stage; positivity
  have hBB : 0 < B_B H S A := by unfold B_B; positivity
  have hne_stage : makeBlockLengths LA (B_A_stage S A) ≠ [] := by
    intro hemp
    have := makeBlockLengths_length LA (B_A_stage S A)
    rw [hemp, List.length_nil] at this; omega
  have hne_A : (List.replicate (H - 1) (makeBlockLengths LA (B_A_stage S A))).flatten ≠ [] := by
    cases hH1 : H - 1 with
    | zero => omega
    | succ r =>
      simp only [List.replicate_succ, List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
      intro h1; exact absurd h1 hne_stage
  have hne_B : makeBlockLengths LB (B_B H S A) ≠ [] := by
    intro hemp
    have := makeBlockLengths_length LB (B_B H S A)
    rw [hemp, List.length_nil] at this; omega
  have hsum_stage : (makeBlockLengths LA (B_A_stage S A)).sum = LA :=
    makeBlockLengths_sum LA (B_A_stage S A) hBA
  have hsum_A : (List.replicate (H - 1) (makeBlockLengths LA (B_A_stage S A))).flatten.sum =
      phaseATotalLen H K_m := by
    rw [List.sum_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hsum_stage]
    rfl
  unfold exploreEpochBlockLengths
  dsimp only
  rw [blockStartsAux_append cur _ _ hne_A hne_B, hsum_A]
  refine ⟨fun h hh => ?_, List.mem_append_right _ (by simp),
          fun u hu => List.mem_append_right _ (List.mem_cons_of_mem _ hu)⟩
  obtain ⟨h1, h2⟩ := blockStartsAux_replicate_flatten cur (makeBlockLengths LA (B_A_stage S A))
    hne_stage (H - 1) h hh
  rw [hsum_stage] at h1 h2
  exact ⟨fun hpos => List.mem_append_left _ (h1 hpos), fun u hu => List.mem_append_left _ (h2 u hu)⟩

-- Uniform-slot index inside a subphase of length L partitioned into B pre-scheduled blocks.
def slotIndex (L B off : ℕ) : ℕ :=
  let ell := L / B
  let rem := L % B
  if off < ell + rem then 0
  else if ell = 0 then 0
  else 1 + (off - (ell + rem)) / ell

lemma slotIndex_lt (L B off : ℕ) (hB : 0 < B) (hL : B ≤ L) (hoff : off < L) :
    slotIndex L B off < B := by
  unfold slotIndex
  dsimp only
  have hell : 1 ≤ L / B := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  split_ifs with h1 h2
  · exact hB
  · omega
  · have hdiv := Nat.div_add_mod L B
    have hlt : off - (L / B + L % B) < (B - 1) * (L / B) := by
      have hmul : B * (L / B) = (B - 1) * (L / B) + L / B := by
        cases B with | zero => omega | succ B' => simp [Nat.succ_mul]
      omega
    have hq : (off - (L / B + L % B)) / (L / B) < B - 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      exact hlt
    omega

lemma slotIndex_change_mem (start0 L B off : ℕ) (hB : 0 < B) (hL : B ≤ L)
    (hoff0 : 0 < off) (hoff : off < L)
    (hchg : slotIndex L B off ≠ slotIndex L B (off - 1)) :
    start0 + 1 + off ∈ blockStartsAux (start0 + 1) (makeBlockLengths L B) := by
  have hell : 1 ≤ L / B := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have hne0 : L / B ≠ 0 := by omega
  set ell := L / B
  set rem := L % B
  have hdiv := Nat.div_add_mod L B
  by_cases h1 : off < ell + rem
  · exfalso; apply hchg
    unfold slotIndex; dsimp only
    rw [if_pos h1, if_pos (by omega)]
  · push_neg at h1
    by_cases h2 : off = ell + rem
    · subst h2
      have hB2 : 1 < B := by
        by_contra hB1
        have hBeq : B = 1 := by omega
        subst hBeq
        have hell1 : ell = L := by dsimp only [ell]; exact Nat.div_one L
        have hrem0 : rem = 0 := by dsimp only [rem]; exact Nat.mod_one L
        omega
      have hmem := blockStartsAux_makeBlockLengths_mem start0 L B 0 hB hB2
      have h0 : L / B + L % B + 0 * (L / B) = ell + rem := by dsimp only [ell, rem]; ring
      rw [h0] at hmem
      exact hmem
    · have hgt : ell + rem < off := by omega
      have hprev_ge : ell + rem ≤ off - 1 := by omega
      have hq_ne : (off - (ell + rem)) / ell ≠ (off - 1 - (ell + rem)) / ell := by
        intro heq; apply hchg
        unfold slotIndex; dsimp only
        rw [if_neg (by omega), if_neg hne0, if_neg (by omega), if_neg hne0, heq]
      -- If x / ell ≠ (x - 1) / ell for x >= 1, then ell ∣ x!
      set x := off - (ell + rem)
      have hx1 : 1 ≤ x := by omega
      have hx_sub : off - 1 - (ell + rem) = x - 1 := by omega
      rw [hx_sub] at hq_ne
      have hmod0 : x % ell = 0 := by
        by_contra hne
        have hrem1 : 1 ≤ x % ell := by omega
        have h1' := Nat.div_add_mod x ell
        have h2' : x - 1 = ell * (x / ell) + (x % ell - 1) := by omega
        have hlt_rem : x % ell - 1 < ell := by have := Nat.mod_lt x (by omega : 0 < ell); omega
        have hq_eq : (x - 1) / ell = x / ell := by
          rw [h2', Nat.mul_add_div (by omega : 0 < ell), Nat.div_eq_of_lt hlt_rem, add_zero]
        exact hq_ne hq_eq.symm
      set q := x / ell
      have hx_eq : x = q * ell := by
        have hdiv' : ell * q + x % ell = x := Nat.div_add_mod x ell
        rw [hmod0, add_zero, mul_comm] at hdiv'
        exact hdiv'.symm
      have hq_lt : q + 1 < B := by
        have hdiv' : B * ell + rem = L := hdiv
        have hmul : B * ell = (B - 1) * ell + ell := by
          cases B with | zero => omega | succ B' => simp [Nat.succ_mul]
        have hlt : x < (B - 1) * ell := by omega
        rw [hx_eq] at hlt
        have : q < B - 1 := Nat.lt_of_mul_lt_mul_right hlt
        omega
      have hmem := blockStartsAux_makeBlockLengths_mem start0 L B q hB hq_lt
      have hoff_eq : off = ell + rem + q * ell := by omega
      rw [hoff_eq]
      exact hmem

lemma slotIndex_fiber_card_ge (L B : ℕ) (hB : 0 < B) (hL : B ≤ L) (b : Fin B) :
    L / B ≤ (Finset.univ.filter (fun j : Fin L => slotIndex L B j.val = b.val)).card := by
  have hell : 1 ≤ L / B := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have hne0 : L / B ≠ 0 := by omega
  set ell := L / B
  set rem := L % B
  have hdiv : B * ell + rem = L := Nat.div_add_mod L B
  have hell_le_L : ell ≤ L := Nat.div_le_self L B
  by_cases hb0 : b.val = 0
  · let emb0 : Fin ell → Fin L := fun i => ⟨i.val, by omega⟩
    have hsub : Finset.univ.image emb0 ⊆
        Finset.univ.filter (fun j : Fin L => slotIndex L B j.val = b.val) := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold slotIndex; dsimp only [emb0]
      rw [if_pos (by omega), hb0]
    have hinj : Set.InjOn emb0 ((Finset.univ : Finset (Fin ell)) : Set (Fin ell)) := fun i1 _ i2 _ heq =>
      Fin.ext (congrArg (fun x : Fin L => x.val) heq)
    calc ell = (Finset.univ : Finset (Fin ell)).card := by simp
      _ = (Finset.univ.image emb0).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  · have hb1 : 1 ≤ b.val := by omega
    have hbound : ∀ i : Fin ell, ell + rem + (b.val - 1) * ell + i.val < L := by
      intro i
      have hmul : (b.val - 1) * ell + ell = b.val * ell := by
        cases hb : b.val with | zero => omega | succ b' => simp [Nat.succ_mul]
      have hmul2 : (b.val + 1) * ell ≤ B * ell := Nat.mul_le_mul_right ell b.isLt
      have hmul3 : (b.val + 1) * ell = b.val * ell + ell := by ring
      omega
    let emb : Fin ell → Fin L := fun i => ⟨ell + rem + (b.val - 1) * ell + i.val, hbound i⟩
    have hsub : Finset.univ.image emb ⊆
        Finset.univ.filter (fun j : Fin L => slotIndex L B j.val = b.val) := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold slotIndex; dsimp only [emb]
      rw [if_neg (by omega), if_neg hne0]
      have hsub_eq : ell + rem + (b.val - 1) * ell + i.val - (ell + rem) =
          (b.val - 1) * ell + i.val := by omega
      change 1 + (ell + rem + (b.val - 1) * ell + i.val - (ell + rem)) / ell = b.val
      rw [hsub_eq, mul_comm (b.val - 1) ell, Nat.mul_add_div (by omega : 0 < ell),
          Nat.div_eq_of_lt i.isLt, add_zero]
      omega
    have hinj : Set.InjOn emb ((Finset.univ : Finset (Fin ell)) : Set (Fin ell)) := fun i1 _ i2 _ heq => by
      have hv := congrArg (fun x : Fin L => x.val) heq
      dsimp only [emb] at hv
      exact Fin.ext (by omega)
    calc ell = (Finset.univ : Finset (Fin ell)).card := by simp
      _ = (Finset.univ.image emb).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub

-- Assign a policy to each slot index b from a list of (policy, slotCount) pairs.
def policyOfSlot {H S A : ℕ} (fallback : Policy H S A) :
    List (Policy H S A × ℕ) → ℕ → Policy H S A
  | [], _ => fallback
  | (π, cnt) :: rest, b => if b < cnt then π else policyOfSlot fallback rest (b - cnt)

lemma policyOfSlot_mem {H S A : ℕ} {As : SurvSet H S A} (fallback : Policy H S A)
    (hfb : InSurvSet As fallback) (sched : List (Policy H S A × ℕ))
    (hsched : ∀ e ∈ sched, InSurvSet As e.1) (b : ℕ) :
    InSurvSet As (policyOfSlot fallback sched b) := by
  induction sched generalizing b with
  | nil => exact hfb
  | cons hd rest ih =>
    rcases hd with ⟨π, cnt⟩
    simp only [policyOfSlot]
    split_ifs
    · exact hsched (π, cnt) (by simp)
    · exact ih (fun e he => hsched e (List.mem_cons_of_mem _ he)) (b - cnt)

lemma sum_policyOfSlot_eq {H S A : ℕ} (fallback : Policy H S A)
    (sched : List (Policy H S A × ℕ)) (f : Policy H S A → ℝ) :
    ∑ b : Fin (sched.map Prod.snd).sum, f (policyOfSlot fallback sched b.val) =
    ∑ i : Fin sched.length, ((sched[i.val].2 : ℕ) : ℝ) * f (sched[i.val].1) := by
  induction sched with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨π, cnt⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Fin.sum_univ_add, Fin.sum_univ_succ]
    congr 1
    · have h1 : ∀ b : Fin cnt,
          policyOfSlot fallback ((π, cnt) :: rest) (Fin.castAdd (rest.map Prod.snd).sum b).val = π := by
        intro b; simp [policyOfSlot, b.isLt]
      simp_rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                 Fin.val_zero, List.getElem_cons_zero]
    · have h2 : ∀ b : Fin (rest.map Prod.snd).sum,
          policyOfSlot fallback ((π, cnt) :: rest) (Fin.natAdd cnt b).val =
          policyOfSlot fallback rest b.val := by
        intro b
        have hval : (Fin.natAdd cnt b).val = cnt + b.val := rfl
        simp only [policyOfSlot, hval]
        rw [if_neg (by omega), Nat.add_sub_cancel_left]
      simp_rw [h2]
      exact ih

lemma sum_slotIndex_ge {H S A : ℕ} (fallback : Policy H S A)
    (sched : List (Policy H S A × ℕ)) (L B : ℕ) (hB : 0 < B) (hL : B ≤ L)
    (hsum : (sched.map Prod.snd).sum = B)
    (f : Policy H S A → ℝ) (hf_nn : ∀ π, 0 ≤ f π) :
    ∑ i : Fin sched.length, ((sched[i.val].2 * (L / B) : ℕ) : ℝ) * f (sched[i.val].1) ≤
    ∑ j : Fin L, f (policyOfSlot fallback sched (slotIndex L B j.val)) := by
  have hfib : (∑ j : Fin L, f (policyOfSlot fallback sched (slotIndex L B j.val))) =
      ∑ b : Fin B,
        ((Finset.univ.filter (fun j : Fin L => slotIndex L B j.val = b.val)).card : ℝ) *
          f (policyOfSlot fallback sched b.val) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun j : Fin L => (⟨slotIndex L B j.val, slotIndex_lt L B j.val hB hL j.isLt⟩ : Fin B))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hfilt : (Finset.univ.filter (fun j : Fin L =>
          (⟨slotIndex L B j.val, slotIndex_lt L B j.val hB hL j.isLt⟩ : Fin B) = b)) =
        Finset.univ.filter (fun j : Fin L => slotIndex L B j.val = b.val) := by
      ext j; simp [Fin.ext_iff]
    rw [hfilt]
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin L => slotIndex L B j.val = b.val),
            f (policyOfSlot fallback sched (slotIndex L B j.val))
        = ∑ _j ∈ Finset.univ.filter (fun j : Fin L => slotIndex L B j.val = b.val),
            f (policyOfSlot fallback sched b.val) :=
          Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      _ = _ := by simp [nsmul_eq_mul]
  rw [hfib]
  have hge_ell : ((L / B : ℕ) : ℝ) * ∑ b : Fin B, f (policyOfSlot fallback sched b.val) ≤
      ∑ b : Fin B,
        ((Finset.univ.filter (fun j : Fin L => slotIndex L B j.val = b.val)).card : ℝ) *
          f (policyOfSlot fallback sched b.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    apply mul_le_mul_of_nonneg_right _ (hf_nn _)
    exact_mod_cast slotIndex_fiber_card_ge L B hB hL b
  refine le_trans ?_ hge_ell
  have hcast : ∑ b : Fin B, f (policyOfSlot fallback sched b.val) =
      ∑ b : Fin (sched.map Prod.snd).sum, f (policyOfSlot fallback sched b.val) := by
    subst hsum; rfl
  rw [hcast, sum_policyOfSlot_eq fallback sched f, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  push_cast
  ring_nf
  exact le_refl _

-- Stage-forked Phase A schedule for Corollary 4 deployment.
noncomputable def forkSchedule {H S A : ℕ} (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (h : Fin H) (roundedA : List (Policy H S A × ℕ)) : List (Policy H S A × ℕ) :=
  roundedA.flatMap (fun p => (List.finRange A).map (fun r => (forkPolicy As hAs h p.1 r, p.2)))

lemma forkSchedule_mem {H S A : ℕ} (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (h : Fin H) (roundedA : List (Policy H S A × ℕ))
    (hmem : ∀ e ∈ roundedA, InSurvSet As e.1) :
    ∀ e ∈ forkSchedule As hAs h roundedA, InSurvSet As e.1 := by
  intro e he
  unfold forkSchedule at he
  obtain ⟨p, hp, he'⟩ := List.mem_flatMap.mp he
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp he'
  exact forkPolicy_mem As hAs h (hmem p hp) r

lemma forkSchedule_sum_slots {H S A : ℕ} (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (h : Fin H) (roundedA : List (Policy H S A × ℕ)) :
    ((forkSchedule As hAs h roundedA).map Prod.snd).sum =
    A * (roundedA.map Prod.snd).sum := by
  induction roundedA with
  | nil => simp [forkSchedule]
  | cons hd rest ih =>
    rcases hd with ⟨π, cnt⟩
    simp only [forkSchedule, List.flatMap_cons, List.map_append, List.sum_append,
               List.map_cons, List.sum_cons]
    have hhead : (((List.finRange A).map (fun r => (forkPolicy As hAs h π r, cnt))).map Prod.snd).sum =
        A * cnt := by
      rw [List.map_map]
      have hconst : (Prod.snd ∘ fun r : Fin A => (forkPolicy As hAs h π r, cnt)) = fun _ => cnt := rfl
      rw [hconst, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
    rw [hhead, show ((List.flatMap _ rest).map Prod.snd).sum = A * (rest.map Prod.snd).sum from ih]
    ring

private lemma sum_fin_list {α : Type*} (l : List α) (g : α → ℝ) :
    (∑ i : Fin l.length, g l[i.val]) = (l.map g).sum := by
  induction l with
  | nil =>
    change (∑ i : Fin 0, g ([][i.val])) = 0
    exact Fin.sum_univ_zero _
  | cons x xs ih =>
    let f : Fin (xs.length + 1) → ℝ := fun i => g ((x :: xs)[i.val])
    change (∑ i : Fin (xs.length + 1), f i) = (List.map g (x :: xs)).sum
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    exact congrArg (g x + ·) ih

lemma sum_forkSchedule_eq {H S A : ℕ} (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (h : Fin H) (roundedA : List (Policy H S A × ℕ)) (c : ℕ) (f : Policy H S A → ℝ) :
    ∑ i : Fin (forkSchedule As hAs h roundedA).length,
      (((forkSchedule As hAs h roundedA)[i.val].2 * c : ℕ) : ℝ) *
        f ((forkSchedule As hAs h roundedA)[i.val].1) =
    ∑ i : Fin roundedA.length, ∑ r : Fin A,
      ((roundedA[i.val].2 * c : ℕ) : ℝ) * f (forkPolicy As hAs h (roundedA[i.val].1) r) := by
  rw [sum_fin_list (forkSchedule As hAs h roundedA) (fun p => ((p.2 * c : ℕ) : ℝ) * f p.1),
      sum_fin_list roundedA (fun p => ∑ r : Fin A, ((p.2 * c : ℕ) : ℝ) * f (forkPolicy As hAs h p.1 r))]
  induction roundedA with
  | nil => simp [forkSchedule]
  | cons hd rest ih =>
    rcases hd with ⟨π, cnt⟩
    simp only [forkSchedule, List.flatMap_cons, List.map_append, List.sum_append,
               List.map_cons, List.sum_cons]
    unfold forkSchedule at ih
    rw [ih]
    congr 1
    rw [List.map_map, Fin.sum_univ_def]
    rfl

-- ============================================================================
-- Section 3: Complete Algorithm 4 (B-LAE-GOpt) - Causal Learner & Work Counter
-- ============================================================================

-- Dummy MDP using ONLY (s1, r) so B-LAE-GOpt NEVER accesses the unknown kernel M.P!
def dummyMDP {H S A : ℕ} (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1) : MDP H S A where
  P := fun _ _ _ s' => if s' = s1 then 1 else 0
  r := r
  s1 := s1
  P_nonneg := fun _ _ _ s' => by split_ifs <;> norm_num
  P_sum_one := fun _ _ _ => by simp
  r_nonneg := hr0
  r_le_one := hr1

-- Prove ebVNat, ebQlo, ebQhi, ebElimNext, ebElimWorkCount depend ONLY on M.r!
lemma ebVNat_congr_r {H S A : ℕ} (M1 M2 : MDP H S A) (hr : M1.r = M2.r)
    (As : SurvSet H S A) (hAs : ValidSurvSet As) (Kset : KnownSet H S A)
    (Phat : Fin H → Fin S → Fin A → Fin S → ℝ) (NB : Fin H → Fin S → Fin A → ℕ)
    (iota TN t : ℕ) :
    ebVNat M1 As hAs Kset Phat NB iota TN t = ebVNat M2 As hAs Kset Phat NB iota TN t := by
  induction ht_rec : H - t generalizing t with
  | zero =>
    have hge : ¬ (t < H) := by omega
    conv_lhs => rw [ebVNat]
    conv_rhs => rw [ebVNat]
    rw [dif_neg hge, dif_neg hge]
  | succ d ih =>
    have ht : t < H := by omega
    conv_lhs => rw [ebVNat]
    conv_rhs => rw [ebVNat]
    rw [dif_pos ht, dif_pos ht]
    split_ifs with ht1
    · have hrec := ih (t + 1) (by omega)
      simp only [hrec, hr]
    · simp only [hr]

lemma ebQlo_congr_r {H S A : ℕ} (M1 M2 : MDP H S A) (hr : M1.r = M2.r)
    (As : SurvSet H S A) (hAs : ValidSurvSet As) (Kset : KnownSet H S A)
    (Phat : Fin H → Fin S → Fin A → Fin S → ℝ) (NB : Fin H → Fin S → Fin A → ℕ)
    (iota TN : ℕ) :
    ebQlo M1 As hAs Kset Phat NB iota TN = ebQlo M2 As hAs Kset Phat NB iota TN := by
  funext h s a
  unfold ebQlo
  rw [ebVNat_congr_r M1 M2 hr, hr]

lemma ebQhi_congr_r {H S A : ℕ} (M1 M2 : MDP H S A) (hr : M1.r = M2.r)
    (As : SurvSet H S A) (hAs : ValidSurvSet As) (Kset : KnownSet H S A)
    (Phat : Fin H → Fin S → Fin A → Fin S → ℝ) (NB : Fin H → Fin S → Fin A → ℕ)
    (iota TN : ℕ) :
    ebQhi M1 As hAs Kset Phat NB iota TN = ebQhi M2 As hAs Kset Phat NB iota TN := by
  funext h s a
  unfold ebQhi
  rw [ebVNat_congr_r M1 M2 hr, hr]

lemma ebVlo_congr_r {H S A : ℕ} (M1 M2 : MDP H S A) (hr : M1.r = M2.r)
    (As : SurvSet H S A) (hAs : ValidSurvSet As) (Kset : KnownSet H S A)
    (Phat : Fin H → Fin S → Fin A → Fin S → ℝ) (NB : Fin H → Fin S → Fin A → ℕ)
    (iota TN : ℕ) :
    ebVlo M1 As hAs Kset Phat NB iota TN = ebVlo M2 As hAs Kset Phat NB iota TN := by
  funext h s
  unfold ebVlo
  rw [ebVNat_congr_r M1 M2 hr]

lemma ebElimNext_congr_r {H S A : ℕ} (M1 M2 : MDP H S A) (hr : M1.r = M2.r)
    (As : SurvSet H S A) (hAs : ValidSurvSet As) (Kset : KnownSet H S A)
    (Phat : Fin H → Fin S → Fin A → Fin S → ℝ) (NB : Fin H → Fin S → Fin A → ℕ)
    (iota TN : ℕ) :
    ebElimNext M1 As hAs Kset Phat NB iota TN = ebElimNext M2 As hAs Kset Phat NB iota TN := by
  funext h s
  unfold ebElimNext ebElimRaw
  rw [ebVlo_congr_r M1 M2 hr, ebQhi_congr_r M1 M2 hr]

-- Pre-play parameters iota and TN (Algorithm 4 Step 1).
noncomputable def bLaeIota (K H S A : ℕ) (delta : ℝ) : ℕ :=
  (ceilLog2Work (12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta)).1

noncomputable def bLaeTN (K H S A : ℕ) (delta : ℝ) : ℕ :=
  (ceilLog2Work (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (bLaeIota K H S A delta : ℝ))).1 + 10

noncomputable def bLaePrePlayOps (K H S A : ℕ) (delta : ℝ) : ℕ :=
  (ceilLog2Work (12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta)).2 +
  (ceilLog2Work (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (bLaeIota K H S A delta : ℝ))).2 +
  (buildEpochsWork K H S A).2 + 20

lemma bLaeIota_spec {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    bLaeIota K H S A delta =
      ceilLog2Real (12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta) ∧
    1 ≤ bLaeIota K H S A delta ∧
    12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 *
      Real.exp (-(bLaeIota K H S A delta : ℝ)) ≤ delta ∧
    (ceilLog2Work (12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta)).2 ≤
      3 * bLaeIota K H S A delta + 1 := by
  have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hnum_ge : (768 : ℝ) ≤ 12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 := by
    have hS4 : (4 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith only [hS2]
    have hK4 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith only [hK2]
    have h1 : (24 : ℝ) ≤ 12 * (H : ℝ) := by nlinarith only [hH2]
    have h2 : (96 : ℝ) ≤ 12 * (H : ℝ) * (S : ℝ) ^ 2 := by nlinarith only [h1, hS4]
    have h3 : (192 : ℝ) ≤ 12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) := by nlinarith only [h2, hA2]
    nlinarith only [h3, hK4]
  have hx_gt2 : (2 : ℝ) < 12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta := by
    rw [lt_div_iff₀ hdelta0]; nlinarith only [hnum_ge, hdelta1]
  obtain ⟨heq, hops⟩ := ceilLog2Work_spec hx_gt2
  have hiota_eq : bLaeIota K H S A delta =
      ceilLog2Real (12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta) := heq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := lt_trans log_two_lt_0694 (by norm_num)
  have hlog_x_gt : Real.log 2 < Real.log (12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta) :=
    Real.log_lt_log (by norm_num) hx_gt2
  have hge1 : 1 ≤ bLaeIota K H S A delta := by
    rw [hiota_eq]; unfold ceilLog2Real
    have hgt1 : 1 < Real.log (12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta) / Real.log 2 :=
      (one_lt_div hlog2_pos).mpr hlog_x_gt
    exact Nat.one_le_iff_ne_zero.mpr fun hz => by
      have := Nat.le_ceil (Real.log (12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta) / Real.log 2)
      rw [hz] at this; norm_num at this; linarith only [hgt1, this]
  have hexp_le : 12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 *
      Real.exp (-(bLaeIota K H S A delta : ℝ)) ≤ delta := by
    set X := 12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta
    have hX_pos : 0 < X := by positivity
    have hlog_le : Real.log X ≤ (bLaeIota K H S A delta : ℝ) := by
      have h1 : Real.log X / Real.log 2 ≤ (bLaeIota K H S A delta : ℝ) := by
        rw [hiota_eq]; unfold ceilLog2Real; exact Nat.le_ceil _
      have h2 : Real.log X ≤ Real.log X / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        have hlogX_pos : 0 < Real.log X := lt_trans hlog2_pos hlog_x_gt
        nlinarith only [hlogX_pos, hlog2_lt1]
      linarith only [h1, h2]
    have hX_le_exp : X ≤ Real.exp (bLaeIota K H S A delta : ℝ) := by
      rw [← Real.log_le_iff_le_exp hX_pos]; exact hlog_le
    have hprod : X * Real.exp (-(bLaeIota K H S A delta : ℝ)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact hX_le_exp
    have hmul := mul_le_mul_of_nonneg_left hprod (le_of_lt hdelta0)
    have hrw : delta * (X * Real.exp (-(bLaeIota K H S A delta : ℝ))) =
        12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 *
          Real.exp (-(bLaeIota K H S A delta : ℝ)) := by
      dsimp only [X]; field_simp [ne_of_gt hdelta0]
    linarith only [hmul, hrw]
  exact ⟨hiota_eq, hge1, hexp_le, by rw [hiota_eq]; exact hops⟩

lemma bLaeTN_spec {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    let iota := bLaeIota K H S A delta
    let TN := bLaeTN K H S A delta
    (1024 : ℝ) * (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) ≤ (2 : ℝ) ^ TN ∧
    TN ≤ Nat.log 2 (3 * H * S * K * iota + 2) + 12 ∧
    (ceilLog2Work (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ))).2 ≤
      3 * (Nat.log 2 (3 * H * S * K * iota + 2) + 2) + 1 := by
  intro iota TN
  have hiota1 : 1 ≤ iota := (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).2.1
  have harg_nat : 24 ≤ 3 * H * S * K * iota := by
    have hHS : 4 ≤ H * S := by nlinarith
    have hHSK : 8 ≤ H * S * K := by nlinarith
    nlinarith
  have hx_gt2 : (2 : ℝ) < 3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ) := by
    have h24 : (24 : ℝ) ≤ ((3 * H * S * K * iota : ℕ) : ℝ) := by exact_mod_cast harg_nat
    push_cast at h24
    linarith only [h24]
  obtain ⟨heq, hops⟩ := ceilLog2Work_spec hx_gt2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil_pow : 3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ) ≤
      (2 : ℝ) ^ (ceilLog2Real (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ))) := by
    unfold ceilLog2Real
    have h1 := Nat.le_ceil (Real.log (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) / Real.log 2)
    rw [div_le_iff₀ hlog2_pos] at h1
    rw [← Real.log_le_log_iff (by linarith only [hx_gt2]) (by positivity), Real.log_pow]
    exact h1
  have hpow1024 : (1024 : ℝ) * (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) ≤ (2 : ℝ) ^ TN := by
    have hTN_eq : TN = ceilLog2Real (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) + 10 := by
      dsimp only [TN, bLaeTN]; rw [heq]
    rw [hTN_eq, pow_add]
    have h210 : (2 : ℝ) ^ 10 = 1024 := by norm_num
    rw [h210]
    linarith only [mul_le_mul_of_nonneg_left hceil_pow (show (0 : ℝ) ≤ 1024 by norm_num)]
  have hceil_le_log : ceilLog2Real (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) ≤
      Nat.log 2 (3 * H * S * K * iota + 2) + 2 := by
    unfold ceilLog2Real
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hlog2_pos, ← Real.log_pow]
    apply Real.log_le_log (by linarith)
    have hlt_nat : 3 * H * S * K * iota + 2 < 2 ^ (Nat.log 2 (3 * H * S * K * iota + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) _
    have hle_nat : 3 * H * S * K * iota ≤ 2 ^ (Nat.log 2 (3 * H * S * K * iota + 2) + 2) := by
      have : 2 ^ (Nat.log 2 (3 * H * S * K * iota + 2) + 1) ≤
          2 ^ (Nat.log 2 (3 * H * S * K * iota + 2) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact_mod_cast hle_nat
  refine ⟨hpow1024, ?_, ?_⟩
  · dsimp only [TN, bLaeTN]; rw [heq]; omega
  · omega

-- Default deterministic policy in any valid surviving set As.
noncomputable def validSurvDefaultPolicy {H S A : ℕ} (As : SurvSet H S A) (hAs : ValidSurvSet As) :
    Policy H S A :=
  fun h s => (hAs h s).choose

lemma validSurvDefaultPolicy_mem {H S A : ℕ} (As : SurvSet H S A) (hAs : ValidSurvSet As) :
    InSurvSet As (validSurvDefaultPolicy As hAs) :=
  fun h s => (hAs h s).choose_spec

-- Empirical visit counts, transition counts, and empirical kernel on an episode window [k0, k0 + len).
def windowVisitCount {K H S A : ℕ} (s1 : Fin S) (τ : TrajSpace K H S)
    (k0 len : ℕ) (hklen : k0 + len ≤ K) (polOfOff : Fin len → Policy H S A)
    (h : Fin H) (s : Fin S) (a : Fin A) : ℕ :=
  (Finset.univ.filter (fun j : Fin len =>
    epState s1 (τ ⟨k0 + j.val, by omega⟩) h = s ∧ polOfOff j h s = a)).card

def windowTransCount {K H S A : ℕ} (s1 : Fin S) (τ : TrajSpace K H S)
    (k0 len : ℕ) (hklen : k0 + len ≤ K) (polOfOff : Fin len → Policy H S A)
    (h : Fin H) (hh : h.val + 1 < H) (s : Fin S) (a : Fin A) (s' : Fin S) : ℕ :=
  (Finset.univ.filter (fun j : Fin len =>
    epState s1 (τ ⟨k0 + j.val, by omega⟩) h = s ∧ polOfOff j h s = a ∧
    τ ⟨k0 + j.val, by omega⟩ ⟨h.val, by omega⟩ = s')).card

noncomputable def windowEmpKernel {K H S A : ℕ} (s1 : Fin S) (τ : TrajSpace K H S)
    (k0 len : ℕ) (hklen : k0 + len ≤ K) (polOfOff : Fin len → Policy H S A)
    (h : Fin H) (s : Fin S) (a : Fin A) (s' : Fin S) : ℝ :=
  if hh : h.val + 1 < H then
    let n := windowVisitCount s1 τ k0 len hklen polOfOff h s a
    if 0 < n then
      (windowTransCount s1 τ k0 len hklen polOfOff h hh s a s' : ℝ) / (n : ℝ)
    else if s' = s1 then 1 else 0
  else if s' = s1 then 1 else 0

lemma windowEmpKernel_valid {K H S A : ℕ} (s1 : Fin S) (τ : TrajSpace K H S)
    (k0 len : ℕ) (hklen : k0 + len ≤ K) (polOfOff : Fin len → Policy H S A)
    (Kset : KnownSet H S A) :
    ValidKernel (windowEmpKernel s1 τ k0 len hklen polOfOff) Kset := by
  intro h s a _
  unfold windowEmpKernel
  by_cases hh : h.val + 1 < H
  · simp only [dif_pos hh]
    by_cases hn : 0 < windowVisitCount s1 τ k0 len hklen polOfOff h s a
    · simp only [if_pos hn]
      constructor
      · intro s'; positivity
      · simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← div_eq_mul_inv]
        have hsum_nat : ∑ s' : Fin S, windowTransCount s1 τ k0 len hklen polOfOff h hh s a s' =
            windowVisitCount s1 τ k0 len hklen polOfOff h s a := by
          unfold windowTransCount windowVisitCount
          rw [← Finset.card_biUnion]
          · congr 1; ext j
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨_, h1, h2, rfl⟩⟩
          · intro s1' _ s2' _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            have h1 := (Finset.mem_filter.mp hj1).2.2.2
            have h2 := (Finset.mem_filter.mp hj2).2.2.2
            exact hne (h1.symm.trans h2)
        have hsum_r : (∑ s' : Fin S, (windowTransCount s1 τ k0 len hklen polOfOff h hh s a s' : ℝ)) =
            (windowVisitCount s1 τ k0 len hklen polOfOff h s a : ℝ) := by
          exact_mod_cast hsum_nat
        rw [hsum_r, div_self (by exact_mod_cast (by omega : windowVisitCount s1 τ k0 len hklen polOfOff h s a ≠ 0))]
    · simp only [if_neg hn]
      exact ⟨fun s' => by split_ifs <;> norm_num, by simp⟩
  · simp only [dif_neg hh]
    exact ⟨fun s' => by split_ifs <;> norm_num, by simp⟩

lemma windowVisitCount_le_len {K H S A : ℕ} (s1 : Fin S) (τ : TrajSpace K H S)
    (k0 len : ℕ) (hklen : k0 + len ≤ K) (polOfOff : Fin len → Policy H S A)
    (h : Fin H) (s : Fin S) (a : Fin A) :
    windowVisitCount s1 τ k0 len hklen polOfOff h s a ≤ len := by
  unfold windowVisitCount
  calc _ ≤ (Finset.univ : Finset (Fin len)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = len := by simp

lemma windowVisitCount_congr {K H S A : ℕ} (s1 : Fin S) {τ1 τ2 : TrajSpace K H S}
    (k0 len : ℕ) (hklen : k0 + len ≤ K) (polOfOff : Fin len → Policy H S A)
    (hpre : ∀ j : Fin K, j.val < k0 + len → τ1 j = τ2 j)
    (h : Fin H) (s : Fin S) (a : Fin A) :
    windowVisitCount s1 τ1 k0 len hklen polOfOff h s a =
    windowVisitCount s1 τ2 k0 len hklen polOfOff h s a := by
  unfold windowVisitCount
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hpre ⟨k0 + j.val, by omega⟩ (by dsimp only; omega)]

lemma windowEmpKernel_congr {K H S A : ℕ} (s1 : Fin S) {τ1 τ2 : TrajSpace K H S}
    (k0 len : ℕ) (hklen : k0 + len ≤ K) (polOfOff : Fin len → Policy H S A)
    (hpre : ∀ j : Fin K, j.val < k0 + len → τ1 j = τ2 j) :
    windowEmpKernel s1 τ1 k0 len hklen polOfOff =
    windowEmpKernel s1 τ2 k0 len hklen polOfOff := by
  funext h s a s'
  unfold windowEmpKernel
  have hvc := windowVisitCount_congr s1 k0 len hklen polOfOff hpre h s a
  by_cases hh : h.val + 1 < H
  · have htc : windowTransCount s1 τ1 k0 len hklen polOfOff h hh s a s' =
        windowTransCount s1 τ2 k0 len hklen polOfOff h hh s a s' := by
      unfold windowTransCount
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hpre ⟨k0 + j.val, by omega⟩ (by dsimp only; omega)]
    simp only [dif_pos hh, hvc, htc]
  · simp only [dif_neg hh]

-- Phase A stage planning step: runs FWDesign + CaratheodoryReduce + roundWeights + forkSchedule.
structure PhaseAStagePlan (H S A : ℕ) where
  nu : List (Policy H S A × ℝ)
  rounded : List (Policy H S A × ℕ)
  sched : List (Policy H S A × ℕ)
  ops : ℕ

noncomputable def planPhaseAStage {H S A : ℕ} (hH : 2 ≤ H) (s1 : Fin S)
    (PhatPrev : Fin H → Fin S → Fin A → Fin S → ℝ) (KAPrev : KnownSet H S A)
    (hPhatPrev : ValidKernel PhatPrev KAPrev)
    (As : SurvSet H S A) (hAs : ValidSurvSet As) (h : Fin H)
    (LA iota : ℕ) : PhaseAStagePlan H S A :=
  let etaA : ℝ := 32 * (A : ℝ) * (iota : ℝ) / (LA : ℝ)
  let π0 := validSurvDefaultPolicy As hAs
  let oracle := mkStateModeOracle s1 (by omega) PhatPrev KAPrev hPhatPrev As hAs h
  let fwRes := fwDesignWork oracle etaA π0 (stateModeVec s1 PhatPrev KAPrev h π0) 0
  let carRes := caratheodoryReduceWork fwRes.1
  let roundRes := roundWeightsWork carRes.1
  let sched := forkSchedule As hAs h roundRes.1
  { nu := carRes.1.map (fun e => (e.1, e.2.2))
    rounded := roundRes.1
    sched := sched
    ops := fwRes.2.2 + carRes.2 + roundRes.2 + (S + 1) * A * H * S + LA * H + S * S * A + 10 }

-- Phase A state after completing stages 0 .. stageCount - 1 of epoch m.
structure PhaseAState (H S A : ℕ) where
  KA : KnownSet H S A
  PhatA : Fin H → Fin S → Fin A → Fin S → ℝ
  hPhatA : ValidKernel PhatA KA
  NA : Fin H → Fin S → Fin A → ℕ
  plans : Fin H → PhaseAStagePlan H S A
  ops : ℕ

noncomputable def defaultPhaseAPlan {H S A : ℕ} (As : SurvSet H S A) (hAs : ValidSurvSet As) :
    PhaseAStagePlan H S A :=
  { nu := [(validSurvDefaultPolicy As hAs, 1)]
    rounded := [(validSurvDefaultPolicy As hAs, 1)]
    sched := [(validSurvDefaultPolicy As hAs, 1)]
    ops := 0 }

-- Recursively execute Phase A stages 0 .. t - 1 for epoch m starting at epStart with stage length LA.
noncomputable def runPhaseAStages {K H S A : ℕ} (hH : 2 ≤ H) (s1 : Fin S)
    (τ : TrajSpace K H S) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (epStart LA iota : ℕ) (hbound : epStart + (H - 1) * LA ≤ K) :
    (t : ℕ) → t ≤ H - 1 → PhaseAState H S A
  | 0, _ =>
    { KA := fun _ => ∅
      PhatA := fun _ _ _ s' => if s' = s1 then 1 else 0
      hPhatA := fun _ _ _ hm => False.elim (Finset.notMem_empty _ hm)
      NA := fun _ _ _ => 0
      plans := fun _ => defaultPhaseAPlan As hAs
      ops := 0 }
  | t + 1, ht =>
    let prev := runPhaseAStages hH s1 τ As hAs epStart LA iota hbound t (by omega)
    let h : Fin H := ⟨t, by omega⟩
    let plan := planPhaseAStage hH s1 prev.PhatA prev.KA prev.hPhatA As hAs h LA iota
    let stageStart := epStart + t * LA
    have hstage_le : stageStart + LA ≤ K := by
      have h1 : (t + 1) * LA ≤ (H - 1) * LA := Nat.mul_le_mul_right LA ht
      have h2 : t * LA + LA = (t + 1) * LA := by ring
      omega
    let fb := validSurvDefaultPolicy As hAs
    let polOfOff : Fin LA → Policy H S A :=
      fun j => policyOfSlot fb plan.sched (slotIndex LA (B_A_stage S A) j.val)
    let NA_h : Fin S → Fin A → ℕ := fun s a =>
      windowVisitCount s1 τ stageStart LA hstage_le polOfOff h s a
    let KA_h : Finset (Fin S × Fin A) :=
      Finset.univ.filter (fun sa => NA_min H S iota ≤ NA_h sa.1 sa.2)
    let PhatA_h : Fin S → Fin A → Fin S → ℝ := fun s a s' =>
      windowEmpKernel s1 τ stageStart LA hstage_le polOfOff h s a s'
    let KA_next : KnownSet H S A := fun u => if u = h then KA_h else prev.KA u
    let PhatA_next : Fin H → Fin S → Fin A → Fin S → ℝ :=
      fun u s a s' => if u = h then PhatA_h s a s' else prev.PhatA u s a s'
    have hPhat_next : ValidKernel PhatA_next KA_next := by
      intro u s a hm
      dsimp only [PhatA_next, KA_next] at hm ⊢
      by_cases hu : u = h
      · subst hu
        simp only [↓reduceIte] at hm ⊢
        exact windowEmpKernel_valid s1 τ stageStart LA hstage_le polOfOff (fun _ => KA_h) h s a hm
      · simp only [hu, ↓reduceIte] at hm ⊢
        exact prev.hPhatA u s a hm
    { KA := KA_next
      PhatA := PhatA_next
      hPhatA := hPhat_next
      NA := fun u s a => if u = h then NA_h s a else prev.NA u s a
      plans := fun u => if u = h then plan else prev.plans u
      ops := prev.ops + plan.ops }

-- Phase B plan + execution for exploration epoch m.
structure PhaseBPlan (H S A : ℕ) where
  muRaw : List (Policy H S A × ℝ)
  rounded : List (Policy H S A × ℕ)
  sched : List (Policy H S A × ℕ)
  ops : ℕ

noncomputable def planPhaseB {H S A : ℕ} (hH : 2 ≤ H) (s1 : Fin S)
    (PhatA : Fin H → Fin S → Fin A → Fin S → ℝ) (KA : KnownSet H S A)
    (hPhatA : ValidKernel PhatA KA) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (LB iota : ℕ) : PhaseBPlan H S A :=
  let etaB : ℝ := 32 * (iota : ℝ) / (LB : ℝ)
  let π0 := validSurvDefaultPolicy As hAs
  let oracle := mkJointModeOracle s1 (by omega) PhatA KA hPhatA As hAs KA
  let fwRes := fwDesignWork oracle etaB π0 (jointModeVec s1 PhatA KA KA π0) 0
  let carRes := caratheodoryReduceWork fwRes.1
  let roundRes := roundWeightsWork carRes.1
  { muRaw := carRes.1.map (fun e => (e.1, e.2.2))
    rounded := roundRes.1
    sched := roundRes.1
    ops := fwRes.2.2 + carRes.2 + roundRes.2 + LB * H + H * S * S * A + 10 }

-- Complete data produced by a single exploration epoch m.
structure ExploreEpochResult (H S A : ℕ) where
  phaseA : PhaseAState H S A
  phaseBPlan : PhaseBPlan H S A
  NB : Fin H → Fin S → Fin A → ℕ
  KB : KnownSet H S A
  PhatB : Fin H → Fin S → Fin A → Fin S → ℝ
  hPhatB : ValidKernel PhatB KB
  AsNext : SurvSet H S A
  hAsNext : ValidSurvSet AsNext
  ops : ℕ

noncomputable def runExploreEpoch {K H S A : ℕ} (hH : 2 ≤ H)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (τ : TrajSpace K H S) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (epStart Km iota TN : ℕ) (hbound : epStart + Km ≤ K) : ExploreEpochResult H S A :=
  let LA := phaseAStageLen H Km
  let LB := phaseBLen H Km
  have hA_le_Km : (H - 1) * LA ≤ Km := by
    dsimp only [LA, phaseAStageLen]
    have h1 := Nat.mul_div_le Km (2 * (H - 1))
    nlinarith
  have hA_bound : epStart + (H - 1) * LA ≤ K := by
    have : (H - 1) * LA ≤ Km := hA_le_Km
    omega
  let stA := runPhaseAStages hH s1 τ As hAs epStart LA iota hA_bound (H - 1) (le_refl _)
  let planB := planPhaseB hH s1 stA.PhatA stA.KA stA.hPhatA As hAs LB iota
  let bStart := epStart + phaseATotalLen H Km
  have hB_bound : bStart + LB ≤ K := by
    have hA_le_Km' : (H - 1) * phaseAStageLen H Km ≤ Km := hA_le_Km
    dsimp only [bStart, LB, phaseBLen, phaseATotalLen]; omega
  let fb := validSurvDefaultPolicy As hAs
  let polB : Fin LB → Policy H S A :=
    fun j => policyOfSlot fb planB.sched (slotIndex LB (B_B H S A) j.val)
  let NB : Fin H → Fin S → Fin A → ℕ :=
    fun h s a => windowVisitCount s1 τ bStart LB hB_bound polB h s a
  let KB : KnownSet H S A := fun h =>
    (stA.KA h).filter (fun sa => NB_min H S iota ≤ NB h sa.1 sa.2)
  let PhatB : Fin H → Fin S → Fin A → Fin S → ℝ :=
    windowEmpKernel s1 τ bStart LB hB_bound polB
  have hPhatB : ValidKernel PhatB KB :=
    windowEmpKernel_valid s1 τ bStart LB hB_bound polB KB
  let Mdum := dummyMDP s1 r hr0 hr1
  let AsNext := ebElimNext Mdum As hAs KB PhatB NB iota TN
  have hAsNext : ValidSurvSet AsNext := ebElimNext_valid Mdum As hAs KB PhatB NB iota TN
  let opsElim := ebElimWorkCount Mdum As hAs KB PhatB NB iota TN
  { phaseA := stA
    phaseBPlan := planB
    NB := NB
    KB := KB
    PhatB := PhatB
    hPhatB := hPhatB
    AsNext := AsNext
    hAsNext := hAsNext
    ops := stA.ops + planB.ops + opsElim }

-- Surviving action sets and cumulative work at the start of epoch m (for m < M_ep).
structure EpochEntryState (H S A : ℕ) where
  As : SurvSet H S A
  hAs : ValidSurvSet As
  ops : ℕ

noncomputable def runEpochEntries {K H S A : ℕ} (hH : 2 ≤ H) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (delta : ℝ) (τ : TrajSpace K H S) : ℕ → EpochEntryState H S A
  | 0 =>
    { As := fullSurvSet H S A
      hAs := validFullSurvSet (by omega)
      ops := 0 }
  | m + 1 =>
    let prev := runEpochEntries hH hA s1 r hr0 hr1 delta τ m
    let epochs := buildEpochs K H S A
    if hm : m + 1 < epochs.length then
      have hsum : epochs.sum = K := buildEpochs_sum hH
      have hbound : epochStart epochs m + epochLen epochs m ≤ K := by
        rw [← hsum]
        exact epochStart_add_len_le_sum epochs m (by omega)
      let res := runExploreEpoch hH s1 r hr0 hr1 τ prev.As prev.hAs
        (epochStart epochs m) (epochLen epochs m)
        (bLaeIota K H S A delta) (bLaeTN K H S A delta) hbound
      { As := res.AsNext
        hAs := res.hAsNext
        ops := prev.ops + res.ops }
    else prev

-- Raw policy selected by B-LAE-GOpt at episode k given trajectory τ.
noncomputable def bLaeRawPolicyAt {K H S A : ℕ} (hH : 2 ≤ H) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (delta : ℝ) (τ : TrajSpace K H S) (k : Fin K) : Policy H S A :=
  if H * K ≤ R0Low K H S A + 2 then
    fun _ _ => ⟨0, by omega⟩
  else
    let epochs := buildEpochs K H S A
    let m := findEpoch epochs k.val
    let entry := runEpochEntries hH hA s1 r hr0 hr1 delta τ m
    let fb := validSurvDefaultPolicy entry.As entry.hAs
    if hm : m + 1 < epochs.length then
      have hsum : epochs.sum = K := buildEpochs_sum hH
      have hbound : epochStart epochs m + epochLen epochs m ≤ K := by
        rw [← hsum]; exact epochStart_add_len_le_sum epochs m (by omega)
      let Km := epochLen epochs m
      let LA := phaseAStageLen H Km
      let LB := phaseBLen H Km
      let off := k.val - epochStart epochs m
      let iota := bLaeIota K H S A delta
      if off < phaseATotalLen H Km then
        if hLA0 : LA = 0 then fb
        else
          let hIdx := off / LA
          if hh : hIdx < H - 1 then
            have hA_le_Km : (H - 1) * LA ≤ Km := by
              dsimp only [LA, phaseAStageLen]
              have := Nat.mul_div_le Km (2 * (H - 1))
              nlinarith
            have hA_bound : epochStart epochs m + (H - 1) * LA ≤ K := by omega
            let stPrev := runPhaseAStages hH s1 τ entry.As entry.hAs
              (epochStart epochs m) LA iota hA_bound hIdx (by omega)
            let plan := planPhaseAStage hH s1 stPrev.PhatA stPrev.KA stPrev.hPhatA
              entry.As entry.hAs ⟨hIdx, by omega⟩ LA iota
            policyOfSlot fb plan.sched (slotIndex LA (B_A_stage S A) (off % LA))
          else fb
      else
        have hA_le_Km : (H - 1) * LA ≤ Km := by
          dsimp only [LA, phaseAStageLen]
          have := Nat.mul_div_le Km (2 * (H - 1))
          nlinarith
        have hA_bound : epochStart epochs m + (H - 1) * LA ≤ K := by omega
        let stA := runPhaseAStages hH s1 τ entry.As entry.hAs
          (epochStart epochs m) LA iota hA_bound (H - 1) (le_refl _)
        let planB := planPhaseB hH s1 stA.PhatA stA.KA stA.hPhatA entry.As entry.hAs LB iota
        policyOfSlot fb planB.sched (slotIndex LB (B_B H S A) (off - phaseATotalLen H Km))
    else
      fb

-- Pad a causal history (< k) to a full TrajSpace with dummy state s1.
def padHistory {K H S : ℕ} (s1 : Fin S) (k : Fin K)
    (hist : (j : Fin K) → j.val < k.val → EpTraj H S) : TrajSpace K H S :=
  fun j => if hj : j.val < k.val then hist j hj else fun _ => s1

-- THE CAUSAL LEARNER B-LAE-GOpt (depends ONLY on K, H, S, A, s1, r, delta; ZERO access to M.P!).
noncomputable def bLaeGOptLearner {K H S A : ℕ} (hH : 2 ≤ H) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (delta : ℝ) : CausalLearner K H S A where
  choosePolicy k hist := bLaeRawPolicyAt hH hA s1 r hr0 hr1 delta (padHistory s1 k hist) k

-- Total deterministic unit-cost field-operation & comparison work counter on every trajectory τ.
noncomputable def bLaeGOptTotalWork {K H S A : ℕ} (hH : 2 ≤ H) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (delta : ℝ) (τ : TrajSpace K H S) : ℕ :=
  let preOps := bLaePrePlayOps K H S A delta
  if H * K ≤ R0Low K H S A + 2 then
    preOps + K * H + H * S
  else
    let epochs := buildEpochs K H S A
    let lastEntry := runEpochEntries hH hA s1 r hr0 hr1 delta τ (epochs.length - 1)
    preOps + lastEntry.ops + epochLen epochs (epochs.length - 1) * H + H * S

-- ============================================================================
-- Section 4: Causal Invariance, Prefix Agreement, and Phase A/B Consistency
-- ============================================================================

-- Structural prefix invariants for runPhaseAStages!
lemma runPhaseAStages_prefix_eq {K H S A : ℕ} (hH : 2 ≤ H) (s1 : Fin S)
    (τ : TrajSpace K H S) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (epStart LA iota : ℕ) (hbound : epStart + (H - 1) * LA ≤ K)
    {t1 t2 : ℕ} (hle : t1 ≤ t2) (ht2 : t2 ≤ H - 1) :
    ∀ u : Fin H, u.val < t1 →
      (runPhaseAStages hH s1 τ As hAs epStart LA iota hbound t2 ht2).KA u =
        (runPhaseAStages hH s1 τ As hAs epStart LA iota hbound t1 (by omega)).KA u ∧
      (runPhaseAStages hH s1 τ As hAs epStart LA iota hbound t2 ht2).PhatA u =
        (runPhaseAStages hH s1 τ As hAs epStart LA iota hbound t1 (by omega)).PhatA u ∧
      (runPhaseAStages hH s1 τ As hAs epStart LA iota hbound t2 ht2).NA u =
        (runPhaseAStages hH s1 τ As hAs epStart LA iota hbound t1 (by omega)).NA u ∧
      (runPhaseAStages hH s1 τ As hAs epStart LA iota hbound t2 ht2).plans u =
        (runPhaseAStages hH s1 τ As hAs epStart LA iota hbound t1 (by omega)).plans u := by
  induction hle with
  | refl => intro u _; exact ⟨rfl, rfl, rfl, rfl⟩
  | @step k hle' ih =>
    intro u hu
    have hle'' : t1 ≤ k := hle'
    have hk : k ≤ H - 1 := by omega
    obtain ⟨h1, h2, h3, h4⟩ := ih hk u hu
    simp only [runPhaseAStages]
    have hne : u ≠ ⟨k, by omega⟩ := fun heq => by
      have hval : u.val = k := congrArg Fin.val heq
      omega
    simp only [hne, ↓reduceIte]
    exact ⟨h1, h2, h3, h4⟩

lemma runPhaseAStages_stage_eq {K H S A : ℕ} (hH : 2 ≤ H) (s1 : Fin S)
    (τ : TrajSpace K H S) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (epStart LA iota : ℕ) (hbound : epStart + (H - 1) * LA ≤ K)
    (h : Fin H) (hh : h.val + 1 < H) :
    let stFull := runPhaseAStages hH s1 τ As hAs epStart LA iota hbound (H - 1) (le_refl _)
    let stPrev := runPhaseAStages hH s1 τ As hAs epStart LA iota hbound h.val (by omega)
    let plan := planPhaseAStage hH s1 stPrev.PhatA stPrev.KA stPrev.hPhatA As hAs h LA iota
    let stageStart := epStart + h.val * LA
    have hstage_le : stageStart + LA ≤ K := by
      have h1 : (h.val + 1) * LA ≤ (H - 1) * LA := Nat.mul_le_mul_right LA (by omega)
      have h2 : h.val * LA + LA = (h.val + 1) * LA := by ring
      omega
    let fb := validSurvDefaultPolicy As hAs
    let polOfOff : Fin LA → Policy H S A :=
      fun j => policyOfSlot fb plan.sched (slotIndex LA (B_A_stage S A) j.val)
    stFull.plans h = plan ∧
    stFull.NA h = windowVisitCount s1 τ stageStart LA hstage_le polOfOff h ∧
    stFull.KA h = Finset.univ.filter (fun sa => NA_min H S iota ≤ stFull.NA h sa.1 sa.2) ∧
    stFull.PhatA h = windowEmpKernel s1 τ stageStart LA hstage_le polOfOff h ∧
    (∀ u : Fin H, u.val < h.val → stFull.KA u = stPrev.KA u ∧ stFull.PhatA u = stPrev.PhatA u) := by
  intro stFull stPrev plan stageStart hstage_le fb polOfOff
  have hpref := runPhaseAStages_prefix_eq hH s1 τ As hAs epStart LA iota hbound
    (show h.val + 1 ≤ H - 1 by omega) (le_refl _)
  obtain ⟨hKA_eq, hPh_eq, hNA_eq, hpl_eq⟩ := hpref h (by omega)
  have hprev_eq := runPhaseAStages_prefix_eq hH s1 τ As hAs epStart LA iota hbound
    (show h.val ≤ H - 1 by omega) (le_refl _)
  have hstep : (runPhaseAStages hH s1 τ As hAs epStart LA iota hbound (h.val + 1) (by omega)).plans h = plan ∧
      (runPhaseAStages hH s1 τ As hAs epStart LA iota hbound (h.val + 1) (by omega)).NA h =
        windowVisitCount s1 τ stageStart LA hstage_le polOfOff h ∧
      (runPhaseAStages hH s1 τ As hAs epStart LA iota hbound (h.val + 1) (by omega)).KA h =
        Finset.univ.filter (fun sa => NA_min H S iota ≤
          windowVisitCount s1 τ stageStart LA hstage_le polOfOff h sa.1 sa.2) ∧
      (runPhaseAStages hH s1 τ As hAs epStart LA iota hbound (h.val + 1) (by omega)).PhatA h =
        windowEmpKernel s1 τ stageStart LA hstage_le polOfOff h := by
    simp only [runPhaseAStages, Fin.eta, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨hpl_eq.trans hstep.1, hNA_eq.trans hstep.2.1, ?_, hPh_eq.trans hstep.2.2.2,
          fun u hu => ⟨(hprev_eq u hu).1, (hprev_eq u hu).2.1⟩⟩
  rw [hKA_eq, hstep.2.2.1, hNA_eq, hstep.2.1]

private lemma phaseAState_eq {H S A : ℕ} (s1 s2 : PhaseAState H S A)
    (hKA : s1.KA = s2.KA) (hPhatA : s1.PhatA = s2.PhatA)
    (hNA : s1.NA = s2.NA) (hplans : s1.plans = s2.plans) (hops : s1.ops = s2.ops) :
    s1 = s2 := by
  cases s1; cases s2
  simp only at hKA hPhatA hNA hplans hops
  subst hKA; subst hPhatA; subst hNA; subst hplans; subst hops; rfl

-- Prefix-independence of runPhaseAStages: stage t depends ONLY on episodes < epStart + t * LA!
lemma runPhaseAStages_congr {K H S A : ℕ} (hH : 2 ≤ H) (s1 : Fin S)
    {τ1 τ2 : TrajSpace K H S} (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (epStart LA iota : ℕ) (hbound : epStart + (H - 1) * LA ≤ K)
    (t : ℕ) (ht : t ≤ H - 1)
    (hpre : ∀ j : Fin K, j.val < epStart + t * LA → τ1 j = τ2 j) :
    runPhaseAStages hH s1 τ1 As hAs epStart LA iota hbound t ht =
    runPhaseAStages hH s1 τ2 As hAs epStart LA iota hbound t ht := by
  induction t with
  | zero => rfl
  | succ t' ih =>
    have hprev_eq := ih (by omega) (fun j hj => hpre j (by
      have : t' * LA ≤ (t' + 1) * LA := Nat.mul_le_mul_right LA (by omega)
      omega))
    have hstage_le : epStart + t' * LA + LA ≤ K := by
      have h1 : (t' + 1) * LA ≤ (H - 1) * LA := Nat.mul_le_mul_right LA ht
      have h2 : t' * LA + LA = (t' + 1) * LA := by ring
      omega
    have hpre' : ∀ j : Fin K, j.val < epStart + t' * LA + LA → τ1 j = τ2 j := fun j hj => by
      have h2 : epStart + t' * LA + LA = epStart + (t' + 1) * LA := by ring
      exact hpre j (by omega)
    have hplan_eq : ∀ (p1 p2 : PhaseAState H S A), p1 = p2 →
        planPhaseAStage hH s1 p1.PhatA p1.KA p1.hPhatA As hAs ⟨t', by omega⟩ LA iota =
        planPhaseAStage hH s1 p2.PhatA p2.KA p2.hPhatA As hAs ⟨t', by omega⟩ LA iota := by
      intro p1 p2 hp; subst hp; rfl
    have hpl := hplan_eq _ _ hprev_eq
    set p1 := runPhaseAStages hH s1 τ1 As hAs epStart LA iota hbound t' (by omega)
    set p2 := runPhaseAStages hH s1 τ2 As hAs epStart LA iota hbound t' (by omega)
    have hKA_p : p1.KA = p2.KA := congrArg PhaseAState.KA hprev_eq
    have hPh_p : p1.PhatA = p2.PhatA := congrArg PhaseAState.PhatA hprev_eq
    have hNA_p : p1.NA = p2.NA := congrArg PhaseAState.NA hprev_eq
    have hpl_p : p1.plans = p2.plans := congrArg PhaseAState.plans hprev_eq
    have hops_p : p1.ops = p2.ops := congrArg PhaseAState.ops hprev_eq
    set pol1 := fun j : Fin LA =>
      policyOfSlot (validSurvDefaultPolicy As hAs)
        (planPhaseAStage hH s1 p1.PhatA p1.KA p1.hPhatA As hAs ⟨t', by omega⟩ LA iota).sched
        (slotIndex LA (B_A_stage S A) j.val)
    set pol2 := fun j : Fin LA =>
      policyOfSlot (validSurvDefaultPolicy As hAs)
        (planPhaseAStage hH s1 p2.PhatA p2.KA p2.hPhatA As hAs ⟨t', by omega⟩ LA iota).sched
        (slotIndex LA (B_A_stage S A) j.val)
    have hpol_eq : pol1 = pol2 := by funext j; dsimp only [pol1, pol2]; rw [hpl]
    have hvc : ∀ s a, windowVisitCount s1 τ1 (epStart + t' * LA) LA hstage_le pol1 ⟨t', by omega⟩ s a =
        windowVisitCount s1 τ2 (epStart + t' * LA) LA hstage_le pol2 ⟨t', by omega⟩ s a := by
      intro s a; rw [hpol_eq]
      exact windowVisitCount_congr s1 (epStart + t' * LA) LA hstage_le pol2 hpre' ⟨t', by omega⟩ s a
    have hker : windowEmpKernel s1 τ1 (epStart + t' * LA) LA hstage_le pol1 =
        windowEmpKernel s1 τ2 (epStart + t' * LA) LA hstage_le pol2 := by
      rw [hpol_eq]
      exact windowEmpKernel_congr s1 (epStart + t' * LA) LA hstage_le pol2 hpre'
    apply phaseAState_eq
    · funext u; simp only [runPhaseAStages]; split_ifs
      · ext sa; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_of_eq (congrArg (NA_min H S iota ≤ ·) (hvc sa.1 sa.2))
      · exact congrFun hKA_p u
    · funext u s a s'; simp only [runPhaseAStages]; split_ifs
      · exact congrFun (congrFun (congrFun (congrFun hker _) s) a) s'
      · exact congrFun (congrFun (congrFun (congrFun hPh_p u) s) a) s'
    · funext u s a; simp only [runPhaseAStages]; split_ifs
      · exact hvc s a
      · exact congrFun (congrFun (congrFun hNA_p u) s) a
    · funext u; simp only [runPhaseAStages]; split_ifs
      · exact hpl
      · exact congrFun hpl_p u
    · simp only [runPhaseAStages]; rw [hops_p, hpl]

-- Prefix-independence of runExploreEpoch: depends ONLY on episodes < epStart + Km!
lemma runExploreEpoch_congr {K H S A : ℕ} (hH : 2 ≤ H)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    {τ1 τ2 : TrajSpace K H S} (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (epStart Km iota TN : ℕ) (hbound : epStart + Km ≤ K)
    (hpre : ∀ j : Fin K, j.val < epStart + Km → τ1 j = τ2 j) :
    runExploreEpoch hH s1 r hr0 hr1 τ1 As hAs epStart Km iota TN hbound =
    runExploreEpoch hH s1 r hr0 hr1 τ2 As hAs epStart Km iota TN hbound := by
  unfold runExploreEpoch
  dsimp only
  have hA_le_Km : (H - 1) * phaseAStageLen H Km ≤ Km := by
    unfold phaseAStageLen
    have := Nat.mul_div_le Km (2 * (H - 1))
    nlinarith
  have hA_bound : epStart + (H - 1) * phaseAStageLen H Km ≤ K := by omega
  have hstA : runPhaseAStages hH s1 τ1 As hAs epStart (phaseAStageLen H Km) iota hA_bound (H - 1) (le_refl _) =
      runPhaseAStages hH s1 τ2 As hAs epStart (phaseAStageLen H Km) iota hA_bound (H - 1) (le_refl _) :=
    runPhaseAStages_congr hH s1 As hAs epStart (phaseAStageLen H Km) iota hA_bound (H - 1) (le_refl _)
      (fun j hj => hpre j (by omega))
  revert hstA
  generalize runPhaseAStages hH s1 τ1 As hAs epStart (phaseAStageLen H Km) iota hA_bound (H - 1) (le_refl _) = st1
  generalize runPhaseAStages hH s1 τ2 As hAs epStart (phaseAStageLen H Km) iota hA_bound (H - 1) (le_refl _) = st2
  intro hst_eq; subst hst_eq
  have hB_end : epStart + phaseATotalLen H Km + phaseBLen H Km = epStart + Km := by
    unfold phaseBLen phaseATotalLen; omega
  have hpreB : ∀ j : Fin K, j.val < epStart + phaseATotalLen H Km + phaseBLen H Km → τ1 j = τ2 j := by
    rw [hB_end]; exact hpre
  set planB := planPhaseB hH s1 st1.PhatA st1.KA st1.hPhatA As hAs (phaseBLen H Km) iota
  set polB := fun j : Fin (phaseBLen H Km) =>
    policyOfSlot (validSurvDefaultPolicy As hAs) planB.sched (slotIndex (phaseBLen H Km) (B_B H S A) j.val)
  have hB_bound : epStart + phaseATotalLen H Km + phaseBLen H Km ≤ K := by omega
  have hNB : (fun h s a => windowVisitCount s1 τ1 (epStart + phaseATotalLen H Km) (phaseBLen H Km) hB_bound polB h s a) =
      (fun h s a => windowVisitCount s1 τ2 (epStart + phaseATotalLen H Km) (phaseBLen H Km) hB_bound polB h s a) := by
    funext h s a
    exact windowVisitCount_congr s1 _ _ hB_bound polB hpreB h s a
  have hPhatB : windowEmpKernel s1 τ1 (epStart + phaseATotalLen H Km) (phaseBLen H Km) hB_bound polB =
      windowEmpKernel s1 τ2 (epStart + phaseATotalLen H Km) (phaseBLen H Km) hB_bound polB :=
    windowEmpKernel_congr s1 _ _ hB_bound polB hpreB
  simp only [hNB, hPhatB]

-- Prefix-independence of runEpochEntries: entry state at epoch m depends ONLY on episodes < epochStart epochs m!
lemma runEpochEntries_congr {K H S A : ℕ} (hH : 2 ≤ H) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (delta : ℝ) {τ1 τ2 : TrajSpace K H S} (m : ℕ)
    (hpre : ∀ j : Fin K, j.val < epochStart (buildEpochs K H S A) m → τ1 j = τ2 j) :
    runEpochEntries hH hA s1 r hr0 hr1 delta τ1 m =
    runEpochEntries hH hA s1 r hr0 hr1 delta τ2 m := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    simp only [runEpochEntries]
    split_ifs with hm
    · have hst_succ := epochStart_succ (buildEpochs K H S A) m' (by omega)
      have hprev : runEpochEntries hH hA s1 r hr0 hr1 delta τ1 m' =
          runEpochEntries hH hA s1 r hr0 hr1 delta τ2 m' :=
        ih (fun j hj => hpre j (by rw [hst_succ]; omega))
      revert hprev
      generalize runEpochEntries hH hA s1 r hr0 hr1 delta τ1 m' = e1
      generalize runEpochEntries hH hA s1 r hr0 hr1 delta τ2 m' = e2
      intro he; subst he
      have hsum : (buildEpochs K H S A).sum = K := buildEpochs_sum hH
      have hbound : epochStart (buildEpochs K H S A) m' + epochLen (buildEpochs K H S A) m' ≤ K := by
        have h1 := epochStart_add_len_le_sum (buildEpochs K H S A) m' (by omega)
        omega
      have hres := runExploreEpoch_congr hH s1 r hr0 hr1 e1.As e1.hAs
        (epochStart (buildEpochs K H S A) m') (epochLen (buildEpochs K H S A) m')
        (bLaeIota K H S A delta) (bLaeTN K H S A delta) hbound
        (fun j hj => hpre j (by rw [hst_succ]; exact hj))
      simp only [hres]
    · apply ih
      intro j hj
      exact hpre j (lt_of_lt_of_le hj (epochStart_mono _ (Nat.le_succ m')))

-- Prefix-independence of bLaeRawPolicyAt: episode k's policy depends ONLY on episodes < k (and in fact < subphase start)!
lemma bLaeRawPolicyAt_congr {K H S A : ℕ} (hH : 2 ≤ H) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (delta : ℝ) {τ1 τ2 : TrajSpace K H S} (k : Fin K)
    (hpre : ∀ j : Fin K, j.val < k.val → τ1 j = τ2 j) :
    bLaeRawPolicyAt hH hA s1 r hr0 hr1 delta τ1 k =
    bLaeRawPolicyAt hH hA s1 r hr0 hr1 delta τ2 k := by
  unfold bLaeRawPolicyAt
  split_ifs with htriv
  · rfl
  · have hsum : (buildEpochs K H S A).sum = K := buildEpochs_sum hH
    obtain ⟨hm_lt, hlo, _⟩ := findEpoch_spec (buildEpochs K H S A) k.val (by rw [hsum]; exact k.isLt)
    have hentry : runEpochEntries hH hA s1 r hr0 hr1 delta τ1 (findEpoch (buildEpochs K H S A) k.val) =
        runEpochEntries hH hA s1 r hr0 hr1 delta τ2 (findEpoch (buildEpochs K H S A) k.val) :=
      runEpochEntries_congr hH hA s1 r hr0 hr1 delta (findEpoch (buildEpochs K H S A) k.val)
        (fun j hj => hpre j (lt_of_lt_of_le hj hlo))
    dsimp only
    revert hentry
    generalize runEpochEntries hH hA s1 r hr0 hr1 delta τ1 (findEpoch (buildEpochs K H S A) k.val) = e1
    generalize runEpochEntries hH hA s1 r hr0 hr1 delta τ2 (findEpoch (buildEpochs K H S A) k.val) = e2
    intro he; subst he
    split_ifs with hm hoff hLA0 hh
    · rfl
    · have hA_le_Km : (H - 1) * phaseAStageLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) ≤
          epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val) := by
        unfold phaseAStageLen
        have := Nat.mul_div_le (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) (2 * (H - 1))
        nlinarith
      have hA_bound : epochStart (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val) +
          (H - 1) * phaseAStageLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) ≤ K := by
        have := epochStart_add_len_le_sum (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val) hm_lt
        omega
      have hst : runPhaseAStages hH s1 τ1 e1.As e1.hAs
            (epochStart (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val))
            (phaseAStageLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)))
            (bLaeIota K H S A delta) hA_bound
            ((k.val - epochStart (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) /
              phaseAStageLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val))) (by omega) =
          runPhaseAStages hH s1 τ2 e1.As e1.hAs
            (epochStart (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val))
            (phaseAStageLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)))
            (bLaeIota K H S A delta) hA_bound
            ((k.val - epochStart (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) /
              phaseAStageLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val))) (by omega) := by
        apply runPhaseAStages_congr
        intro j hj
        have hmul : (k.val - epochStart (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) /
            phaseAStageLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) *
            phaseAStageLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) ≤
            k.val - epochStart (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val) :=
          Nat.div_mul_le_self _ _
        exact hpre j (by omega)
      rw [hst]
    · rfl
    · have hA_le_Km : (H - 1) * phaseAStageLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) ≤
          epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val) := by
        unfold phaseAStageLen
        have := Nat.mul_div_le (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) (2 * (H - 1))
        nlinarith
      have hA_bound : epochStart (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val) +
          (H - 1) * phaseAStageLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) ≤ K := by
        have := epochStart_add_len_le_sum (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val) hm_lt
        omega
      have hst : runPhaseAStages hH s1 τ1 e1.As e1.hAs
            (epochStart (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val))
            (phaseAStageLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)))
            (bLaeIota K H S A delta) hA_bound (H - 1) (le_refl _) =
          runPhaseAStages hH s1 τ2 e1.As e1.hAs
            (epochStart (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val))
            (phaseAStageLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)))
            (bLaeIota K H S A delta) hA_bound (H - 1) (le_refl _) := by
        apply runPhaseAStages_congr
        intro j hj
        have hge : phaseATotalLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) ≤
            k.val - epochStart (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val) := by omega
        unfold phaseATotalLen at hge
        exact hpre j (by omega)
      rw [hst]
    · rfl

-- MASTER CAUSAL AGREEMENT THEOREM: bLaeGOptLearner.policyAt τ k = bLaeRawPolicyAt ... τ k!
theorem bLaeGOptLearner_policyAt_eq {K H S A : ℕ} (hH : 2 ≤ H) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (delta : ℝ) (τ : TrajSpace K H S) (k : Fin K) :
    (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ k =
    bLaeRawPolicyAt hH hA s1 r hr0 hr1 delta τ k := by
  unfold CausalLearner.policyAt bLaeGOptLearner
  dsimp only
  apply bLaeRawPolicyAt_congr
  intro j hj
  simp only [padHistory, dif_pos hj]

-- Exact policy lookup in Phase A stage h, Phase B, and final epoch (in nontrivial regime)!
lemma bLaeGOptLearner_phaseA_policy {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (delta : ℝ) (hnt : R0Low K H S A + 2 < H * K)
    (τ : TrajSpace K H S) (m : ℕ) (hm : m + 1 < (buildEpochs K H S A).length)
    (h : Fin H) (hh : h.val + 1 < H)
    (j : Fin (phaseAStageLen H (epochLen (buildEpochs K H S A) m))) :
    let epochs := buildEpochs K H S A
    let Km := epochLen epochs m
    let LA := phaseAStageLen H Km
    let epStart := epochStart epochs m
    have hsum : epochs.sum = K := buildEpochs_sum hH
    have hbound : epStart + Km ≤ K := by
      have h1 : epStart + Km ≤ epochs.sum := epochStart_add_len_le_sum epochs m (by dsimp only [epochs]; omega)
      omega
    have hA_le_Km : (H - 1) * LA ≤ Km := by
      dsimp only [LA, phaseAStageLen]; have := Nat.mul_div_le Km (2 * (H - 1)); nlinarith
    have hstage_lt : epStart + h.val * LA + j.val < K := by
      have h1 : (h.val + 1) * LA ≤ (H - 1) * LA := Nat.mul_le_mul_right LA (by omega)
      have h2 : h.val * LA + LA = (h.val + 1) * LA := by ring
      have h3 : j.val < LA := j.isLt
      omega
    let entry := runEpochEntries hH hA s1 r hr0 hr1 delta τ m
    let res := runExploreEpoch hH s1 r hr0 hr1 τ entry.As entry.hAs epStart Km
      (bLaeIota K H S A delta) (bLaeTN K H S A delta) hbound
    (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ ⟨epStart + h.val * LA + j.val, hstage_lt⟩ =
    policyOfSlot (validSurvDefaultPolicy entry.As entry.hAs) (res.phaseA.plans h).sched
      (slotIndex LA (B_A_stage S A) j.val) := by
  intro epochs Km LA epStart hsum hbound hA_le_Km hstage_lt entry res
  rw [bLaeGOptLearner_policyAt_eq]
  unfold bLaeRawPolicyAt
  rw [if_neg (by omega)]
  dsimp only
  have h1 := lemma1_schedule_guarantees hK hH hS hA
  have h41 := (h1.2.2.2.2.1 hnt).2.2.1 m hm
  have hLA_pos : 0 < LA := by
    have hbl : 41 ≤ phaseABlockLen H S A Km := h41.2.2.2.1
    unfold phaseABlockLen at hbl
    by_contra hz
    have h0 : LA = 0 := by omega
    dsimp only [LA] at h0
    rw [h0, Nat.zero_div] at hbl
    omega
  have hoff_lt_A : h.val * LA + j.val < phaseATotalLen H Km := by
    unfold phaseATotalLen
    have h1' : (h.val + 1) * LA ≤ (H - 1) * LA := Nat.mul_le_mul_right LA (by omega)
    have h2' : h.val * LA + LA = (h.val + 1) * LA := by ring
    have h3' : j.val < LA := j.isLt
    dsimp only [LA] at h1' h2' h3' ⊢
    omega
  have hoff_lt_Km : h.val * LA + j.val < Km := lt_of_lt_of_le hoff_lt_A hA_le_Km
  have hfind : findEpoch (buildEpochs K H S A) (epStart + h.val * LA + j.val) = m :=
    findEpoch_unique (buildEpochs K H S A) (by omega)
      (by dsimp only [epStart, epochs]; omega)
      (by dsimp only [epStart, Km, epochs] at hoff_lt_Km ⊢; omega)
  have hsub : epStart + h.val * LA + j.val - epochStart (buildEpochs K H S A) m =
      h.val * phaseAStageLen H (epochLen (buildEpochs K H S A) m) + j.val := by
    dsimp only [epStart, LA, Km, epochs]; omega
  have hLA_pos' : 0 < phaseAStageLen H (epochLen (buildEpochs K H S A) m) := hLA_pos
  have hLA_ne : phaseAStageLen H (epochLen (buildEpochs K H S A) m) ≠ 0 := by omega
  have hj_lt' : j.val < phaseAStageLen H (epochLen (buildEpochs K H S A) m) := j.isLt
  have hdiv_eq : (h.val * phaseAStageLen H (epochLen (buildEpochs K H S A) m) + j.val) /
      phaseAStageLen H (epochLen (buildEpochs K H S A) m) = h.val := by
    rw [mul_comm h.val _, Nat.mul_add_div hLA_pos', Nat.div_eq_of_lt hj_lt', add_zero]
  have hmod_eq : (h.val * phaseAStageLen H (epochLen (buildEpochs K H S A) m) + j.val) %
      phaseAStageLen H (epochLen (buildEpochs K H S A) m) = j.val := by
    rw [mul_comm h.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt']
  have hhh : h.val < H - 1 := by omega
  have hoff_lt_A' : h.val * phaseAStageLen H (epochLen (buildEpochs K H S A) m) + j.val <
      phaseATotalLen H (epochLen (buildEpochs K H S A) m) := hoff_lt_A
  simp only [hfind, dif_pos hm, hsub, hoff_lt_A', ↓reduceIte, hLA_ne, ↓reduceDIte, hdiv_eq, hmod_eq, hhh]
  have hpl := (runPhaseAStages_stage_eq hH s1 τ entry.As entry.hAs epStart LA
    (bLaeIota K H S A delta) (by omega) h hh).1
  have hres_pl : res.phaseA.plans h =
      planPhaseAStage hH s1
        (runPhaseAStages hH s1 τ entry.As entry.hAs epStart LA (bLaeIota K H S A delta) (by omega) h.val (by omega)).PhatA
        (runPhaseAStages hH s1 τ entry.As entry.hAs epStart LA (bLaeIota K H S A delta) (by omega) h.val (by omega)).KA
        (runPhaseAStages hH s1 τ entry.As entry.hAs epStart LA (bLaeIota K H S A delta) (by omega) h.val (by omega)).hPhatA
        entry.As entry.hAs h LA (bLaeIota K H S A delta) := hpl
  rw [hres_pl]
  have hdv : ∀ m1 m2, m1 = m2 →
      validSurvDefaultPolicy (runEpochEntries hH hA s1 r hr0 hr1 delta τ m1).As
        (runEpochEntries hH hA s1 r hr0 hr1 delta τ m1).hAs =
      validSurvDefaultPolicy (runEpochEntries hH hA s1 r hr0 hr1 delta τ m2).As
        (runEpochEntries hH hA s1 r hr0 hr1 delta τ m2).hAs := by
    intro m1 m2 hm'; subst hm'; rfl
  exact congrArg (fun f => policyOfSlot f _ _) (hdv _ _ hfind)

lemma bLaeGOptLearner_phaseB_policy {K H S A : ℕ} (hH : 2 ≤ H) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (delta : ℝ) (hnt : R0Low K H S A + 2 < H * K)
    (τ : TrajSpace K H S) (m : ℕ) (hm : m + 1 < (buildEpochs K H S A).length)
    (j : Fin (phaseBLen H (epochLen (buildEpochs K H S A) m))) :
    let epochs := buildEpochs K H S A
    let Km := epochLen epochs m
    let LB := phaseBLen H Km
    let epStart := epochStart epochs m
    let bStart := epStart + phaseATotalLen H Km
    have hsum : epochs.sum = K := buildEpochs_sum hH
    have hbound : epStart + Km ≤ K := by
      have h1 : epStart + Km ≤ epochs.sum := epochStart_add_len_le_sum epochs m (by dsimp only [epochs]; omega)
      omega
    have hA_le_Km : phaseATotalLen H Km ≤ Km := by
      unfold phaseATotalLen phaseAStageLen
      have := Nat.mul_div_le Km (2 * (H - 1)); nlinarith
    have hb_lt : bStart + j.val < K := by
      have hj : j.val < LB := j.isLt
      dsimp only [bStart, LB, phaseBLen] at hj ⊢; omega
    let entry := runEpochEntries hH hA s1 r hr0 hr1 delta τ m
    let res := runExploreEpoch hH s1 r hr0 hr1 τ entry.As entry.hAs epStart Km
      (bLaeIota K H S A delta) (bLaeTN K H S A delta) hbound
    (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ ⟨bStart + j.val, hb_lt⟩ =
    policyOfSlot (validSurvDefaultPolicy entry.As entry.hAs) res.phaseBPlan.sched
      (slotIndex LB (B_B H S A) j.val) := by
  intro epochs Km LB epStart bStart hsum hbound hA_le_Km hb_lt entry res
  rw [bLaeGOptLearner_policyAt_eq]
  unfold bLaeRawPolicyAt
  rw [if_neg (by omega)]
  dsimp only
  have hoff_lt_Km : phaseATotalLen H Km + j.val < Km := by
    have hj : j.val < LB := j.isLt
    dsimp only [LB, phaseBLen] at hj; omega
  have hfind : findEpoch (buildEpochs K H S A) (bStart + j.val) = m :=
    findEpoch_unique (buildEpochs K H S A) (by omega)
      (by dsimp only [bStart, epStart, epochs]; omega)
      (by dsimp only [bStart, epStart, Km, epochs] at hoff_lt_Km ⊢; omega)
  have hsub1 : bStart + j.val - epochStart (buildEpochs K H S A) m =
      phaseATotalLen H (epochLen (buildEpochs K H S A) m) + j.val := by
    dsimp only [bStart, epStart, Km, epochs]; omega
  have hnotA : ¬ (phaseATotalLen H (epochLen (buildEpochs K H S A) m) + j.val <
      phaseATotalLen H (epochLen (buildEpochs K H S A) m)) := by omega
  have hsub2 : phaseATotalLen H (epochLen (buildEpochs K H S A) m) + j.val -
      phaseATotalLen H (epochLen (buildEpochs K H S A) m) = j.val := by omega
  simp only [hfind, dif_pos hm, hsub1, hnotA, ↓reduceIte, hsub2]
  have hdv : ∀ m1 m2, m1 = m2 →
      validSurvDefaultPolicy (runEpochEntries hH hA s1 r hr0 hr1 delta τ m1).As
        (runEpochEntries hH hA s1 r hr0 hr1 delta τ m1).hAs =
      validSurvDefaultPolicy (runEpochEntries hH hA s1 r hr0 hr1 delta τ m2).As
        (runEpochEntries hH hA s1 r hr0 hr1 delta τ m2).hAs := by
    intro m1 m2 hm'; subst hm'; rfl
  exact congrArg (fun f => policyOfSlot f _ _) (hdv _ _ hfind)

-- Pure Nat arithmetic helpers for Phase A and Phase B planning ops (zero heartbeat cost!).
private lemma phaseA_ops_arith {H S A LK LA fwO carO rndO T : ℕ}
    (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A) (hLK : 2 ≤ LK)
    (hT : T ≤ 41 * S * LK)
    (hfw : fwO ≤ T * (H * S * A * (2 * S + 4) + 2 * H * S * S + S + 8 * S + 8) + 1)
    (hcar : carO ≤ T * (20 * (S + 2) ^ 3 + 1))
    (hrnd : rndO ≤ (S + 1) * (6 * (Nat.log 2 (S + 3) + 2) + 6) + 2) :
    fwO + carO + rndO + (S + 1) * A * H * S + LA * H + S * S * A + 10 ≤
    60000 * H * S ^ 4 * A * LK + LA * H := by
  have hor : H * S * A * (2 * S + 4) + 2 * H * S * S + S + 8 * S + 8 ≤ 20 * H * S ^ 2 * A := by
    have h1 : H * S * A * (2 * S + 4) ≤ 4 * H * S ^ 2 * A := by
      have : 2 * S + 4 ≤ 4 * S := by omega
      have hm := Nat.mul_le_mul_left (H * S * A) this
      have hr : H * S * A * (4 * S) = 4 * H * S ^ 2 * A := by ring
      omega
    have h2 : 2 * H * S * S ≤ 2 * H * S ^ 2 * A := by
      have hm := Nat.mul_le_mul_left (2 * H * S * S) (show 1 ≤ A by omega)
      have hr : 2 * H * S * S * A = 2 * H * S ^ 2 * A := by ring
      omega
    have h3 : 9 * S + 8 ≤ 14 * H * S ^ 2 * A := by
      have h4 : 4 ≤ H * S := by nlinarith
      have h8 : 8 ≤ H * S * A := by nlinarith
      have hS_le : S ≤ H * S ^ 2 * A := by
        have hm := Nat.mul_le_mul_left S (show 1 ≤ H * S * A by omega)
        have hr : S * (H * S * A) = H * S ^ 2 * A := by ring
        omega
      have h1_le : 1 ≤ H * S ^ 2 * A := by omega
      have h14 : 14 * H * S ^ 2 * A = 14 * (H * S ^ 2 * A) := by ring
      omega
    have h20 : 4 * H * S ^ 2 * A + 2 * H * S ^ 2 * A + 14 * H * S ^ 2 * A = 20 * H * S ^ 2 * A := by ring
    omega
  have hfw_o : fwO ≤ 820 * H * S ^ 3 * A * LK + 1 := by
    have hm := Nat.mul_le_mul hT hor
    have hr : 41 * S * LK * (20 * H * S ^ 2 * A) = 820 * H * S ^ 3 * A * LK := by ring
    omega
  have hS2_cube : (S + 2) ^ 3 ≤ 8 * S ^ 3 := by
    have : S + 2 ≤ 2 * S := by omega
    calc (S + 2) ^ 3 ≤ (2 * S) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 8 * S ^ 3 := by ring
  have hcar_o : carO ≤ 6601 * S ^ 4 * LK := by
    have hS3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S (by omega)
    have hc : 20 * (S + 2) ^ 3 + 1 ≤ 161 * S ^ 3 := by omega
    have hm := Nat.mul_le_mul hT hc
    have hr : 41 * S * LK * (161 * S ^ 3) = 6601 * S ^ 4 * LK := by ring
    omega
  have hr_o : rndO ≤ 50 * S ^ 2 := by
    have hlogS : Nat.log 2 (S + 3) + 2 ≤ S + 4 := by
      have hlt : Nat.log 2 (S + 3) < S + 3 := Nat.log_lt_self 2 (by omega)
      omega
    have hS1_le : S + 1 ≤ 2 * S := by omega
    have h6 : 6 * (Nat.log 2 (S + 3) + 2) + 6 ≤ 21 * S := by omega
    have hm := Nat.mul_le_mul hS1_le h6
    have hr : 2 * S * (21 * S) = 42 * S ^ 2 := by ring
    have hS2 : 4 ≤ S ^ 2 := by nlinarith
    omega
  set B := H * S ^ 4 * A * LK
  have hB1 : 1 ≤ B := by
    have h0 : 0 < B := by dsimp only [B]; positivity
    omega
  have hterm1 : 820 * H * S ^ 3 * A * LK ≤ 820 * B := by
    have hm := Nat.mul_le_mul_left (H * S ^ 3 * A * LK) (show 1 ≤ S by omega)
    have hr : H * S ^ 3 * A * LK * S = B := by dsimp only [B]; ring
    have h1 : 820 * H * S ^ 3 * A * LK = 820 * (H * S ^ 3 * A * LK) := by ring
    omega
  have hterm2 : 6601 * S ^ 4 * LK ≤ 6601 * B := by
    have hHA : 1 ≤ H * A := by nlinarith
    have hm := Nat.mul_le_mul_left (S ^ 4 * LK) hHA
    have hr : S ^ 4 * LK * (H * A) = B := by dsimp only [B]; ring
    have h1 : 6601 * S ^ 4 * LK = 6601 * (S ^ 4 * LK) := by ring
    omega
  have hS2_le_B : S ^ 2 ≤ B := by
    have h0 : 0 < H * S ^ 2 * A * LK := by positivity
    have hm := Nat.mul_le_mul_left (S ^ 2) (show 1 ≤ H * S ^ 2 * A * LK by omega)
    have hr : S ^ 2 * (H * S ^ 2 * A * LK) = B := by dsimp only [B]; ring
    omega
  have hterm3 : (S + 1) * A * H * S ≤ 2 * B := by
    have hS1 : S + 1 ≤ 2 * S := by omega
    have hm1 := Nat.mul_le_mul_right (A * H * S) hS1
    have h0 : 0 < S ^ 2 * LK := by positivity
    have hm2 := Nat.mul_le_mul_left (2 * S * (A * H * S)) (show 1 ≤ S ^ 2 * LK by omega)
    have hr : 2 * S * (A * H * S) * (S ^ 2 * LK) = 2 * B := by dsimp only [B]; ring
    have hr2 : (S + 1) * A * H * S = (S + 1) * (A * H * S) := by ring
    omega
  have hterm4 : S * S * A ≤ B := by
    have h0 : 0 < H * S ^ 2 * LK := by positivity
    have hm := Nat.mul_le_mul_left (S * S * A) (show 1 ≤ H * S ^ 2 * LK by omega)
    have hr : S * S * A * (H * S ^ 2 * LK) = B := by dsimp only [B]; ring
    omega
  have h60k : 60000 * H * S ^ 4 * A * LK = 60000 * B := by dsimp only [B]; ring
  omega

private lemma phaseB_ops_arith {H S A D LK LB fwO carO rndO T : ℕ}
    (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A) (hLK : 2 ≤ LK)
    (hD1 : 1 ≤ D) (hD_le : D ≤ H * S * A)
    (hT : T ≤ 41 * D * LK)
    (hfw : fwO ≤ T * (H * S * A * (2 * S + 4) + 2 * H * S * S + D + 8 * D + 8) + 1)
    (hcar : carO ≤ T * (20 * (D + 2) ^ 3 + 1))
    (hrnd : rndO ≤ (D + 1) * (6 * (Nat.log 2 (D + 3) + 2) + 6) + 2) :
    fwO + carO + rndO + LB * H + H * S * S * A + 10 ≤
    60000 * H ^ 4 * S ^ 4 * A ^ 4 * LK + LB * H := by
  have hor : H * S * A * (2 * S + 4) + 2 * H * S * S + D + 8 * D + 8 ≤ 25 * H * S ^ 2 * A := by
    have h1 : H * S * A * (2 * S + 4) ≤ 4 * H * S ^ 2 * A := by
      have : 2 * S + 4 ≤ 4 * S := by omega
      have hm := Nat.mul_le_mul_left (H * S * A) this
      have hr : H * S * A * (4 * S) = 4 * H * S ^ 2 * A := by ring
      omega
    have h2 : 2 * H * S * S ≤ 2 * H * S ^ 2 * A := by
      have hm := Nat.mul_le_mul_left (2 * H * S * S) (show 1 ≤ A by omega)
      have hr : 2 * H * S * S * A = 2 * H * S ^ 2 * A := by ring
      omega
    have hHSA_le : H * S * A ≤ H * S ^ 2 * A := by
      have hm := Nat.mul_le_mul_left (H * S * A) (show 1 ≤ S by omega)
      have hr : H * S * A * S = H * S ^ 2 * A := by ring
      omega
    have h3 : D ≤ H * S ^ 2 * A := le_trans hD_le hHSA_le
    have h4 : 8 ≤ H * S ^ 2 * A := by
      have hHS : 4 ≤ H * S := by nlinarith
      have h8 : 8 ≤ H * S * A := by nlinarith
      omega
    have h25 : 4 * H * S ^ 2 * A + 2 * H * S ^ 2 * A + 9 * (H * S ^ 2 * A) + H * S ^ 2 * A ≤
        25 * H * S ^ 2 * A := by
      have hr : 25 * H * S ^ 2 * A = 25 * (H * S ^ 2 * A) := by ring
      have hr4 : 4 * H * S ^ 2 * A = 4 * (H * S ^ 2 * A) := by ring
      have hr2 : 2 * H * S ^ 2 * A = 2 * (H * S ^ 2 * A) := by ring
      omega
    omega
  have hT_HSA : T ≤ 41 * H * S * A * LK := by
    have hm := Nat.mul_le_mul_left 41 (Nat.mul_le_mul_right LK hD_le)
    have hr1 : 41 * (D * LK) = 41 * D * LK := by ring
    have hr2 : 41 * (H * S * A * LK) = 41 * H * S * A * LK := by ring
    omega
  have hfw_o : fwO ≤ 1025 * H ^ 2 * S ^ 3 * A ^ 2 * LK + 1 := by
    have hm := Nat.mul_le_mul hT_HSA hor
    have hr : 41 * H * S * A * LK * (25 * H * S ^ 2 * A) = 1025 * H ^ 2 * S ^ 3 * A ^ 2 * LK := by ring
    omega
  have hD2_cube : (D + 2) ^ 3 ≤ 27 * D ^ 3 := by
    have : D + 2 ≤ 3 * D := by omega
    calc (D + 2) ^ 3 ≤ (3 * D) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 27 * D ^ 3 := by ring
  have hD4_le : D ^ 4 ≤ H ^ 4 * S ^ 4 * A ^ 4 := by
    calc D ^ 4 ≤ (H * S * A) ^ 4 := Nat.pow_le_pow_left hD_le 4
      _ = H ^ 4 * S ^ 4 * A ^ 4 := by ring
  set B := H ^ 4 * S ^ 4 * A ^ 4 * LK
  have hB1 : 1 ≤ B := by
    have h0 : 0 < B := by dsimp only [B]; positivity
    omega
  have hcar_o : carO ≤ 22181 * B := by
    have hD3 : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D (by omega)
    have hc : 20 * (D + 2) ^ 3 + 1 ≤ 541 * D ^ 3 := by omega
    have hm := Nat.mul_le_mul hT hc
    have hr : 41 * D * LK * (541 * D ^ 3) = 22181 * (D ^ 4 * LK) := by ring
    have hmul4 := Nat.mul_le_mul_left 22181 (Nat.mul_le_mul_right LK hD4_le)
    have hrB : 22181 * (H ^ 4 * S ^ 4 * A ^ 4 * LK) = 22181 * B := rfl
    omega
  have hr_o : rndO ≤ 74 * D ^ 2 := by
    have hlogD : Nat.log 2 (D + 3) + 2 ≤ D + 4 := by
      have hlt : Nat.log 2 (D + 3) < D + 3 := Nat.log_lt_self 2 (by omega)
      omega
    have hD1_le : D + 1 ≤ 2 * D := by omega
    have h6 : 6 * (Nat.log 2 (D + 3) + 2) + 6 ≤ 36 * D := by omega
    have hm := Nat.mul_le_mul hD1_le h6
    have hr : 2 * D * (36 * D) = 72 * D ^ 2 := by ring
    have hD2 : 1 ≤ D ^ 2 := Nat.one_le_pow 2 D (by omega)
    omega
  have hfw_le : 1025 * H ^ 2 * S ^ 3 * A ^ 2 * LK ≤ 1025 * B := by
    have h0 : 0 < H ^ 2 * S * A ^ 2 := by positivity
    have hm := Nat.mul_le_mul_left (H ^ 2 * S ^ 3 * A ^ 2 * LK) (show 1 ≤ H ^ 2 * S * A ^ 2 by omega)
    have hr : H ^ 2 * S ^ 3 * A ^ 2 * LK * (H ^ 2 * S * A ^ 2) = B := by dsimp only [B]; ring
    have h1 : 1025 * H ^ 2 * S ^ 3 * A ^ 2 * LK = 1025 * (H ^ 2 * S ^ 3 * A ^ 2 * LK) := by ring
    omega
  have hD2_le_B : D ^ 2 ≤ B := by
    have hD2_pos : 1 ≤ D ^ 2 := Nat.one_le_pow 2 D (by omega)
    have h1 : D ^ 2 ≤ D ^ 4 := by
      calc D ^ 2 = D ^ 2 * 1 := (mul_one _).symm
        _ ≤ D ^ 2 * D ^ 2 := Nat.mul_le_mul_left _ hD2_pos
        _ = D ^ 4 := by ring
    have h2 : D ^ 4 ≤ D ^ 4 * LK := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : D ^ 4 * LK ≤ B := Nat.mul_le_mul_right LK hD4_le
    omega
  have hHSA_le_B : H * S * S * A ≤ B := by
    have h0 : 0 < H ^ 3 * S ^ 2 * A ^ 3 * LK := by positivity
    have hm := Nat.mul_le_mul_left (H * S * S * A) (show 1 ≤ H ^ 3 * S ^ 2 * A ^ 3 * LK by omega)
    have hr : H * S * S * A * (H ^ 3 * S ^ 2 * A ^ 3 * LK) = B := by dsimp only [B]; ring
    omega
  have h60k : 60000 * H ^ 4 * S ^ 4 * A ^ 4 * LK = 60000 * B := by dsimp only [B]; ring
  omega

-- Clean specification lemmas for planPhaseAStage and planPhaseB (bundling Lemmas 2, 3.1, 3.2 + work).
lemma planPhaseAStage_spec {H S A K : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (s1 : Fin S) (PhatPrev : Fin H → Fin S → Fin A → Fin S → ℝ) (KAPrev : KnownSet H S A)
    (hPhatPrev : ValidKernel PhatPrev KAPrev) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (h : Fin H) (LA iota : ℕ) (hLA_pos : 0 < LA) (hLA_le_K : LA ≤ K) (hiota1 : 1 ≤ iota) :
    let plan := planPhaseAStage hH s1 PhatPrev KAPrev hPhatPrev As hAs h LA iota
    let etaA : ℝ := 32 * (A : ℝ) * (iota : ℝ) / (LA : ℝ)
    (∀ e ∈ plan.nu, InSurvSet As e.1 ∧ 0 < e.2) ∧
    (plan.nu.map Prod.snd).sum = 1 ∧
    plan.nu.length ≤ S + 1 ∧
    (∀ π, InSurvSet As π →
      ∑ s : Fin S, occState s1 PhatPrev KAPrev π h s /
        ((plan.nu.map (fun e => e.2 * occState s1 PhatPrev KAPrev e.1 h s)).sum + etaA) ≤ 2 * (S : ℝ)) ∧
    plan.rounded.length = plan.nu.length ∧
    (plan.rounded.map Prod.snd).sum = 2 * (S + 1) ∧
    (∀ i (hi : i < plan.nu.length) (hi' : i < plan.rounded.length),
      (plan.rounded[i]'hi').1 = (plan.nu[i]'hi).1 ∧
      1 ≤ (plan.rounded[i]'hi').2 ∧
      (1 : ℝ) / 2 * (plan.nu[i]'hi).2 ≤ ((plan.rounded[i]'hi').2 : ℝ) / ((2 * (S + 1) : ℕ) : ℝ)) ∧
    (∀ e ∈ plan.sched, InSurvSet As e.1) ∧
    (plan.sched.map Prod.snd).sum = B_A_stage S A ∧
    plan.sched = forkSchedule As hAs h plan.rounded ∧
    plan.ops ≤ 60000 * H * S ^ 4 * A * (Nat.log 2 (K + 2) + 2) + LA * H := by
  intro plan etaA
  have hS1 : 1 ≤ S := by omega
  have hetaA_pos : 0 < etaA := by
    dsimp only [etaA]
    have : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have : (0 : ℝ) < (iota : ℝ) := by exact_mod_cast (by omega : 0 < iota)
    have : (0 : ℝ) < (LA : ℝ) := by exact_mod_cast hLA_pos
    positivity
  have hx_bounds : ∀ π (s : Fin S), 0 ≤ stateModeVec s1 PhatPrev KAPrev h π s ∧
      stateModeVec s1 PhatPrev KAPrev h π s ≤ 1 := fun π s =>
    ⟨occState_nonneg s1 hPhatPrev π h s, occState_le_one s1 hPhatPrev π h s⟩
  set π0 := validSurvDefaultPolicy As hAs
  set oracle := mkStateModeOracle s1 (by omega) PhatPrev KAPrev hPhatPrev As hAs h
  set fwRes := fwDesignWork oracle etaA π0 (stateModeVec s1 PhatPrev KAPrev h π0) 0
  obtain ⟨hfw_len, hfw_mem, hfw_sum, hfw_vec, hfw_cov, hfw_ops⟩ :=
    lemma2_fwDesign hS1 hx_bounds oracle hetaA_pos π0 (validSurvDefaultPolicy_mem As hAs) 0
  set carRes := caratheodoryReduceWork fwRes.1
  obtain ⟨hcar_len, hcar_mem, hcar_sum, hcar_vec, hcar_ops⟩ :=
    lemma3_1_caratheodory fwRes.1 (fun e he => (hfw_mem e he).2.2)
  have hcar_sum1 : (carRes.1.map (fun e => e.2.2)).sum = 1 := hcar_sum.trans hfw_sum
  have hcar_all : ∀ e ∈ carRes.1, InSurvSet As e.1 ∧ e.2.1 = stateModeVec s1 PhatPrev KAPrev h e.1 ∧ 0 < e.2.2 := by
    intro e he
    obtain ⟨hpos, e0, he0, h1, h2⟩ := hcar_mem e he
    obtain ⟨hsurv, hvec0, _⟩ := hfw_mem e0 he0
    exact ⟨by rw [h1]; exact hsurv, by rw [h2, h1]; exact hvec0, hpos⟩
  set roundRes := roundWeightsWork carRes.1
  obtain ⟨hr_len, hr_sum, hr_get, hr_ops⟩ :=
    lemma3_2_rounding carRes.1 hcar_len (fun e he => (hcar_all e he).2.2) hcar_sum1
  -- Match nu = carRes.1.map (fun e => (e.1, e.2.2)).
  have hnu_mem : ∀ e ∈ plan.nu, InSurvSet As e.1 ∧ 0 < e.2 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact ⟨(hcar_all x hx).1, (hcar_all x hx).2.2⟩
  have hnu_sum : (plan.nu.map Prod.snd).sum = 1 := by
    change ((carRes.1.map (fun e => (e.1, e.2.2))).map Prod.snd).sum = 1
    rw [List.map_map]
    exact hcar_sum1
  have hnu_len : plan.nu.length ≤ S + 1 := by
    change (carRes.1.map (fun e => (e.1, e.2.2))).length ≤ S + 1
    rw [List.length_map]; exact hcar_len
  have hnu_occ : ∀ s : Fin S,
      (plan.nu.map (fun e => e.2 * occState s1 PhatPrev KAPrev e.1 h s)).sum = fwRes.2.1 s := by
    intro s
    have h1 : (plan.nu.map (fun e => e.2 * occState s1 PhatPrev KAPrev e.1 h s)).sum =
        (carRes.1.map (fun e => e.2.2 * e.2.1 s)).sum := by
      change ((carRes.1.map (fun e => (e.1, e.2.2))).map
          (fun e => e.2 * occState s1 PhatPrev KAPrev e.1 h s)).sum = _
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun x hx => ?_
      dsimp only [Function.comp_def]
      rw [(hcar_all x hx).2.1]
      rfl
    rw [h1, hcar_vec s, hfw_vec s]
  have hnu_gopt : ∀ π, InSurvSet As π →
      ∑ s : Fin S, occState s1 PhatPrev KAPrev π h s /
        ((plan.nu.map (fun e => e.2 * occState s1 PhatPrev KAPrev e.1 h s)).sum + etaA) ≤ 2 * (S : ℝ) := by
    intro π hπ
    simp_rw [hnu_occ]
    exact hfw_cov π hπ
  have hr_len_nu : plan.rounded.length = plan.nu.length := by
    change roundRes.1.length = (carRes.1.map (fun e => (e.1, e.2.2))).length
    rw [List.length_map]; exact hr_len
  have hsched_mem : ∀ e ∈ plan.sched, InSurvSet As e.1 := by
    apply forkSchedule_mem
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hi' : i < carRes.1.length := by rw [← hr_len]; exact hi
    rw [(hr_get i hi' hi).1]
    exact (hcar_all _ (List.getElem_mem hi')).1
  have hsched_sum : (plan.sched.map Prod.snd).sum = B_A_stage S A := by
    change ((forkSchedule As hAs h roundRes.1).map Prod.snd).sum = B_A_stage S A
    rw [forkSchedule_sum_slots, hr_sum]
    unfold B_A_stage; ring
  -- Work bound: log(1 + 1/etaA) <= log(K + 2) <= Nat.log 2 (K + 2) + 1!
  have hlog_le : Real.log (1 + 1 / etaA) ≤ ((Nat.log 2 (K + 2) + 1 : ℕ) : ℝ) := by
    have hinv_le : 1 / etaA ≤ (K : ℝ) := by
      dsimp only [etaA]
      rw [one_div_div, div_le_iff₀ (by positivity)]
      have hLA_r : (LA : ℝ) ≤ (K : ℝ) := by exact_mod_cast hLA_le_K
      have h32 : (1 : ℝ) ≤ 32 * (A : ℝ) * (iota : ℝ) := by
        have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
        have hi1 : (1 : ℝ) ≤ (iota : ℝ) := by exact_mod_cast hiota1
        nlinarith only [hA1, hi1]
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith only [hLA_r, h32, hK_nn]
    have h1 : Real.log (1 + 1 / etaA) ≤ Real.log ((K + 2 : ℕ) : ℝ) := by
      apply Real.log_le_log (by positivity)
      push_cast; linarith only [hinv_le]
    have hlt2 : K + 2 < 2 ^ (Nat.log 2 (K + 2) + 1) := Nat.lt_pow_succ_log_self (by omega) (K + 2)
    have h2 : Real.log ((K + 2 : ℕ) : ℝ) ≤ ((Nat.log 2 (K + 2) + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast (le_of_lt hlt2))
    have hlog2_lt1 : Real.log 2 < 1 := lt_trans log_two_lt_0694 (by norm_num)
    have hnn : (0 : ℝ) ≤ ((Nat.log 2 (K + 2) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1, h2, hlog2_lt1, hnn]
  set LK := Nat.log 2 (K + 2) + 2
  have hT_le : Nat.floor (40 * (S : ℝ) * Real.log (1 + 1 / etaA)) + 1 ≤ 41 * S * LK := by
    have h1 : 40 * (S : ℝ) * Real.log (1 + 1 / etaA) ≤ ((40 * S * LK : ℕ) : ℝ) := by
      have hLK_ge : ((Nat.log 2 (K + 2) + 1 : ℕ) : ℝ) ≤ (LK : ℝ) := by
        dsimp only [LK]; exact_mod_cast (by omega : Nat.log 2 (K + 2) + 1 ≤ Nat.log 2 (K + 2) + 2)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hlog_le hLK_ge) (show 0 ≤ 40 * (S : ℝ) by positivity)
      push_cast; linarith only [hmul]
    have hfl : Nat.floor (40 * (S : ℝ) * Real.log (1 + 1 / etaA)) ≤ 40 * S * LK :=
      Nat.floor_le_of_le h1
    have hSLK : 1 ≤ S * LK := by
      have : 1 ≤ LK := by dsimp only [LK]; omega
      nlinarith
    have hadd : 40 * S * LK + S * LK = 41 * S * LK := by ring
    omega
  have hops_bound : plan.ops ≤ 60000 * H * S ^ 4 * A * LK + LA * H := by
    have hcar_T : carRes.2 ≤ (Nat.floor (40 * (S : ℝ) * Real.log (1 + 1 / etaA)) + 1) * (20 * (S + 2) ^ 3 + 1) :=
      le_trans hcar_ops (Nat.mul_le_mul_right _ hfw_len)
    exact phaseA_ops_arith hH hS hA (by dsimp only [LK]; omega) hT_le
      (by simpa [oracle, mkStateModeOracle] using hfw_ops) hcar_T hr_ops
  refine ⟨hnu_mem, hnu_sum, hnu_len, hnu_gopt, hr_len_nu, hr_sum, ?_, hsched_mem, hsched_sum, rfl, hops_bound⟩
  intro i hi hi'
  have hi_car : i < carRes.1.length := by
    change i < (carRes.1.map (fun e => (e.1, e.2.2))).length at hi
    rw [List.length_map] at hi; exact hi
  have hg := hr_get i hi_car hi'
  simpa only [plan, planPhaseAStage, List.getElem_map] using hg

lemma planPhaseB_spec {H S A K : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (s1 : Fin S) (PhatA : Fin H → Fin S → Fin A → Fin S → ℝ) (KA : KnownSet H S A)
    (hPhatA : ValidKernel PhatA KA) (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (LB iota : ℕ) (hLB_pos : 0 < LB) (hLB_le_K : LB ≤ K) (hiota1 : 1 ≤ iota) :
    let plan := planPhaseB hH s1 PhatA KA hPhatA As hAs LB iota
    let etaB : ℝ := 32 * (iota : ℝ) / (LB : ℝ)
    let D := (H - 1) * S * A
    (∀ e ∈ plan.muRaw, InSurvSet As e.1 ∧ 0 < e.2) ∧
    (plan.muRaw.map Prod.snd).sum = 1 ∧
    plan.muRaw.length ≤ D + 1 ∧
    (∀ σ, InSurvSet As σ →
      (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if (s, a) ∈ KA ⟨t, ht⟩ then
              occSA s1 PhatA KA σ ⟨t, ht⟩ s a /
                ((plan.muRaw.map (fun e => e.2 * occSA s1 PhatA KA e.1 ⟨t, ht⟩ s a)).sum + etaB)
            else 0
        else 0) ≤ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ)) ∧
    plan.rounded.length = plan.muRaw.length ∧
    (plan.rounded.map Prod.snd).sum = B_B H S A ∧
    (∀ i (hi : i < plan.muRaw.length) (hi' : i < plan.rounded.length),
      (plan.rounded[i]'hi').1 = (plan.muRaw[i]'hi).1 ∧
      1 ≤ (plan.rounded[i]'hi').2 ∧
      (1 : ℝ) / 2 * (plan.muRaw[i]'hi).2 ≤ ((plan.rounded[i]'hi').2 : ℝ) / ((B_B H S A : ℕ) : ℝ)) ∧
    (∀ e ∈ plan.sched, InSurvSet As e.1) ∧
    plan.sched = plan.rounded ∧
    plan.ops ≤ 60000 * H ^ 4 * S ^ 4 * A ^ 4 * (Nat.log 2 (K + 2) + 2) + LB * H := by
  intro plan etaB D
  have hD1 : 1 ≤ D := by
    have h0 : 0 < D := by
      dsimp only [D]
      have : 0 < H - 1 := by omega
      have : 0 < S := by omega
      have : 0 < A := by omega
      positivity
    omega
  have hD_le : D ≤ H * S * A := by
    dsimp only [D]
    exact Nat.mul_le_mul_right A (Nat.mul_le_mul_right S (Nat.sub_le H 1))
  have hetaB_pos : 0 < etaB := by
    dsimp only [etaB]
    have : (0 : ℝ) < (iota : ℝ) := by exact_mod_cast (by omega : 0 < iota)
    have : (0 : ℝ) < (LB : ℝ) := by exact_mod_cast hLB_pos
    positivity
  have hx_bounds : ∀ π (idx : Fin D), 0 ≤ jointModeVec s1 PhatA KA KA π idx ∧
      jointModeVec s1 PhatA KA KA π idx ≤ 1 := by
    intro π idx
    unfold jointModeVec
    dsimp only
    split_ifs
    · exact ⟨occSA_nonneg s1 hPhatA π _ _ _, occSA_le_one s1 hPhatA π _ _ _⟩
    · exact ⟨le_refl 0, by norm_num⟩
  set π0 := validSurvDefaultPolicy As hAs
  set oracle := mkJointModeOracle s1 (by omega) PhatA KA hPhatA As hAs KA
  set fwRes := fwDesignWork oracle etaB π0 (jointModeVec s1 PhatA KA KA π0) 0
  obtain ⟨hfw_len, hfw_mem, hfw_sum, hfw_vec, hfw_cov, hfw_ops⟩ :=
    lemma2_fwDesign hD1 hx_bounds oracle hetaB_pos π0 (validSurvDefaultPolicy_mem As hAs) 0
  set carRes := caratheodoryReduceWork fwRes.1
  obtain ⟨hcar_len, hcar_mem, hcar_sum, hcar_vec, hcar_ops⟩ :=
    lemma3_1_caratheodory fwRes.1 (fun e he => (hfw_mem e he).2.2)
  have hcar_sum1 : (carRes.1.map (fun e => e.2.2)).sum = 1 := hcar_sum.trans hfw_sum
  have hcar_all : ∀ e ∈ carRes.1, InSurvSet As e.1 ∧ e.2.1 = jointModeVec s1 PhatA KA KA e.1 ∧ 0 < e.2.2 := by
    intro e he
    obtain ⟨hpos, e0, he0, h1, h2⟩ := hcar_mem e he
    obtain ⟨hsurv, hvec0, _⟩ := hfw_mem e0 he0
    exact ⟨by rw [h1]; exact hsurv, by rw [h2, h1]; exact hvec0, hpos⟩
  set roundRes := roundWeightsWork carRes.1
  obtain ⟨hr_len, hr_sum, hr_get, hr_ops⟩ :=
    lemma3_2_rounding carRes.1 hcar_len (fun e he => (hcar_all e he).2.2) hcar_sum1
  have hmu_mem : ∀ e ∈ plan.muRaw, InSurvSet As e.1 ∧ 0 < e.2 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact ⟨(hcar_all x hx).1, (hcar_all x hx).2.2⟩
  have hmu_sum : (plan.muRaw.map Prod.snd).sum = 1 := by
    change ((carRes.1.map (fun e => (e.1, e.2.2))).map Prod.snd).sum = 1
    rw [List.map_map]; exact hcar_sum1
  have hmu_len : plan.muRaw.length ≤ D + 1 := by
    change (carRes.1.map (fun e => (e.1, e.2.2))).length ≤ D + 1
    rw [List.length_map]; exact hcar_len
  -- Re-index jointMode G-opt inequality into Finset.range (H - 1) x Fin S x Fin A!
  have hmu_gopt : ∀ σ, InSurvSet As σ →
      (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if (s, a) ∈ KA ⟨t, ht⟩ then
              occSA s1 PhatA KA σ ⟨t, ht⟩ s a /
                ((plan.muRaw.map (fun e => e.2 * occSA s1 PhatA KA e.1 ⟨t, ht⟩ s a)).sum + etaB)
            else 0
        else 0) ≤ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) := by
    intro σ hσ
    have hcov := hfw_cov σ hσ
    have hrew_sum : (∑ idx : Fin D, jointModeVec s1 PhatA KA KA σ idx / (fwRes.2.1 idx + etaB)) =
        ∑ t ∈ Finset.range (H - 1),
          if ht : t < H then
            ∑ s : Fin S, ∑ a : Fin A,
              if (s, a) ∈ KA ⟨t, ht⟩ then
                occSA s1 PhatA KA σ ⟨t, ht⟩ s a /
                  ((plan.muRaw.map (fun e => e.2 * occSA s1 PhatA KA e.1 ⟨t, ht⟩ s a)).sum + etaB)
              else 0
          else 0 := by
      have hcoord : ∀ idx : Fin D,
          let (t, s, a) := jointEquiv H S A idx
          (s, a) ∈ KA ⟨t.val, by omega⟩ →
          fwRes.2.1 idx =
            (plan.muRaw.map (fun e => e.2 * occSA s1 PhatA KA e.1 ⟨t.val, by omega⟩ s a)).sum := by
        intro idx
        rcases hje : jointEquiv H S A idx with ⟨t, s, a⟩
        intro hmem
        rw [← hfw_vec idx, ← hcar_vec idx]
        change (carRes.1.map (fun e => e.2.2 * e.2.1 idx)).sum =
          ((carRes.1.map (fun e => (e.1, e.2.2))).map
            (fun e => e.2 * occSA s1 PhatA KA e.1 ⟨t.val, by omega⟩ s a)).sum
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun x hx => ?_
        dsimp only [Function.comp_def]
        rw [(hcar_all x hx).2.1]
        unfold jointModeVec
        rw [hje]
        dsimp only
        rw [if_pos hmem]
      rw [Fintype.sum_equiv (jointEquiv H S A) _ (fun p : Fin (H - 1) × Fin S × Fin A =>
          if (p.2.1, p.2.2) ∈ KA ⟨p.1.val, by omega⟩ then
            occSA s1 PhatA KA σ ⟨p.1.val, by omega⟩ p.2.1 p.2.2 /
              ((plan.muRaw.map (fun e => e.2 * occSA s1 PhatA KA e.1 ⟨p.1.val, by omega⟩ p.2.1 p.2.2)).sum + etaB)
          else 0)]
      · rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hfin_eq : (∑ x : Fin (H - 1), ∑ s : Fin S, ∑ a : Fin A,
              if (s, a) ∈ KA ⟨x.val, by omega⟩ then
                occSA s1 PhatA KA σ ⟨x.val, by omega⟩ s a /
                  ((plan.muRaw.map (fun e => e.2 * occSA s1 PhatA KA e.1 ⟨x.val, by omega⟩ s a)).sum + etaB)
              else 0) =
            ∑ x : Fin (H - 1), (fun t => if ht : t < H then
              ∑ s : Fin S, ∑ a : Fin A,
                if (s, a) ∈ KA ⟨t, ht⟩ then
                  occSA s1 PhatA KA σ ⟨t, ht⟩ s a /
                    ((plan.muRaw.map (fun e => e.2 * occSA s1 PhatA KA e.1 ⟨t, ht⟩ s a)).sum + etaB)
                else 0 else 0) x.val :=
          Finset.sum_congr rfl fun x _ => by dsimp only; rw [dif_pos (by omega)]
        rw [hfin_eq, Fin.sum_univ_eq_sum_range (f := fun t => if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if (s, a) ∈ KA ⟨t, ht⟩ then
              occSA s1 PhatA KA σ ⟨t, ht⟩ s a /
                ((plan.muRaw.map (fun e => e.2 * occSA s1 PhatA KA e.1 ⟨t, ht⟩ s a)).sum + etaB)
            else 0 else 0)]
      · intro idx
        have h1 := hcoord idx
        rcases hje : jointEquiv H S A idx with ⟨t, s, a⟩
        rw [hje] at h1
        unfold jointModeVec
        rw [hje]
        dsimp only
        by_cases hmem : (s, a) ∈ KA ⟨t.val, by omega⟩
        · rw [if_pos hmem, if_pos hmem, h1 hmem]
        · rw [if_neg hmem, if_neg hmem, zero_div]
    rw [← hrew_sum]
    have hD_le_r : (D : ℝ) ≤ (H : ℝ) * (S : ℝ) * (A : ℝ) := by
      have : (D : ℝ) ≤ ((H * S * A : ℕ) : ℝ) := by exact_mod_cast hD_le
      push_cast at this; exact this
    linarith only [hcov, hD_le_r]
  have hr_len_mu : plan.rounded.length = plan.muRaw.length := by
    change roundRes.1.length = (carRes.1.map (fun e => (e.1, e.2.2))).length
    rw [List.length_map]; exact hr_len
  have hsched_mem : ∀ e ∈ plan.sched, InSurvSet As e.1 := by
    intro e he
    change e ∈ roundRes.1 at he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hi' : i < carRes.1.length := by rw [← hr_len]; exact hi
    rw [(hr_get i hi' hi).1]
    exact (hcar_all _ (List.getElem_mem hi')).1
  -- Work bound: O(H^4 S^4 A^4 log K) + LB * H!
  have hlog_le : Real.log (1 + 1 / etaB) ≤ ((Nat.log 2 (K + 2) + 1 : ℕ) : ℝ) := by
    have hinv_le : 1 / etaB ≤ (K : ℝ) := by
      dsimp only [etaB]
      rw [one_div_div, div_le_iff₀ (by positivity)]
      have hLB_r : (LB : ℝ) ≤ (K : ℝ) := by exact_mod_cast hLB_le_K
      have h32 : (1 : ℝ) ≤ 32 * (iota : ℝ) := by
        have hi1 : (1 : ℝ) ≤ (iota : ℝ) := by exact_mod_cast hiota1
        linarith only [hi1]
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith only [hLB_r, h32, hK_nn]
    have h1 : Real.log (1 + 1 / etaB) ≤ Real.log ((K + 2 : ℕ) : ℝ) := by
      apply Real.log_le_log (by positivity); push_cast; linarith only [hinv_le]
    have hlt2 : K + 2 < 2 ^ (Nat.log 2 (K + 2) + 1) := Nat.lt_pow_succ_log_self (by omega) (K + 2)
    have h2 : Real.log ((K + 2 : ℕ) : ℝ) ≤ ((Nat.log 2 (K + 2) + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast (le_of_lt hlt2))
    have hlog2_lt1 : Real.log 2 < 1 := lt_trans log_two_lt_0694 (by norm_num)
    have hnn : (0 : ℝ) ≤ ((Nat.log 2 (K + 2) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1, h2, hlog2_lt1, hnn]
  set LK := Nat.log 2 (K + 2) + 2
  have hT_le : Nat.floor (40 * (D : ℝ) * Real.log (1 + 1 / etaB)) + 1 ≤ 41 * D * LK := by
    have h1 : 40 * (D : ℝ) * Real.log (1 + 1 / etaB) ≤ ((40 * D * LK : ℕ) : ℝ) := by
      have hLK_ge : ((Nat.log 2 (K + 2) + 1 : ℕ) : ℝ) ≤ (LK : ℝ) := by
        dsimp only [LK]; exact_mod_cast (by omega : Nat.log 2 (K + 2) + 1 ≤ Nat.log 2 (K + 2) + 2)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hlog_le hLK_ge) (show 0 ≤ 40 * (D : ℝ) by positivity)
      push_cast; linarith only [hmul]
    have hfl : Nat.floor (40 * (D : ℝ) * Real.log (1 + 1 / etaB)) ≤ 40 * D * LK :=
      Nat.floor_le_of_le h1
    have hDLK : 1 ≤ D * LK := by
      have : 1 ≤ LK := by dsimp only [LK]; omega
      nlinarith
    have hadd : 40 * D * LK + D * LK = 41 * D * LK := by ring
    omega
  have hops_bound : plan.ops ≤ 60000 * H ^ 4 * S ^ 4 * A ^ 4 * LK + LB * H := by
    have hcar_T : carRes.2 ≤ (Nat.floor (40 * (D : ℝ) * Real.log (1 + 1 / etaB)) + 1) * (20 * (D + 2) ^ 3 + 1) :=
      le_trans hcar_ops (Nat.mul_le_mul_right _ hfw_len)
    exact phaseB_ops_arith hH hS hA (by dsimp only [LK]; omega) hD1 hD_le hT_le
      (by simpa [oracle, mkJointModeOracle, D] using hfw_ops) hcar_T hr_ops
  refine ⟨hmu_mem, hmu_sum, hmu_len, hmu_gopt, hr_len_mu, hr_sum, ?_, hsched_mem, rfl, hops_bound⟩
  intro i hi hi'
  have hi_car : i < carRes.1.length := by
    change i < (carRes.1.map (fun e => (e.1, e.2.2))).length at hi
    rw [List.length_map] at hi; exact hi
  have hg := hr_get i hi_car hi'
  simpa only [plan, planPhaseB, B_B, List.getElem_map] using hg

-- Every policy deployed in epoch m belongs to Π_m = InSurvSet (runEpochEntries ... τ m).As!
lemma bLaeGOptLearner_policy_mem_surv {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hnt : R0Low K H S A + 2 < H * K)
    (τ : TrajSpace K H S) (k : Fin K) :
    let epochs := buildEpochs K H S A
    let m := findEpoch epochs k.val
    let entry := runEpochEntries hH hA s1 r hr0 hr1 delta τ m
    InSurvSet entry.As ((bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ k) := by
  intro epochs m entry
  have h1 := lemma1_schedule_guarantees hK hH hS hA
  have hsum : epochs.sum = K := buildEpochs_sum hH
  have hiota1 : 1 ≤ bLaeIota K H S A delta := (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).2.1
  rw [bLaeGOptLearner_policyAt_eq]
  unfold bLaeRawPolicyAt
  rw [if_neg (by omega)]
  dsimp only
  split_ifs with hm hoff hLA0 hh
  · exact validSurvDefaultPolicy_mem entry.As entry.hAs
  · have hKm_le_K : epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val) ≤ K := by
      have h1 := epochStart_add_len_le_sum (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val) (by omega)
      dsimp only [epochs] at hsum; omega
    have hLA_le_K : phaseAStageLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) ≤ K := by
      unfold phaseAStageLen; exact le_trans (Nat.div_le_self _ _) hKm_le_K
    refine policyOfSlot_mem _ (validSurvDefaultPolicy_mem entry.As entry.hAs) _ ?_ _
    exact (planPhaseAStage_spec hK hH hS hA s1 _ _ _ entry.As entry.hAs _ _
      (bLaeIota K H S A delta) (by omega) hLA_le_K hiota1).2.2.2.2.2.2.2.1
  · exact validSurvDefaultPolicy_mem entry.As entry.hAs
  · have hKm_le_K : epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val) ≤ K := by
      have h1 := epochStart_add_len_le_sum (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val) (by omega)
      dsimp only [epochs] at hsum; omega
    have hLB_le_K : phaseBLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) ≤ K := by
      unfold phaseBLen; omega
    have hLB_pos : 0 < phaseBLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) := by
      have h42 := (h1.2.2.2.2.1 hnt).2.2.1 (findEpoch (buildEpochs K H S A) k.val) hm
      have hbl : 42 ≤ phaseBBlockLen H S A (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) :=
        h42.2.2.2.2
      unfold phaseBBlockLen at hbl
      by_contra hz
      have h0 : phaseBLen H (epochLen (buildEpochs K H S A) (findEpoch (buildEpochs K H S A) k.val)) = 0 := by omega
      rw [h0, Nat.zero_div] at hbl; omega
    refine policyOfSlot_mem _ (validSurvDefaultPolicy_mem entry.As entry.hAs) _ ?_ _
    exact (planPhaseB_spec hK hH hS hA s1 _ _ _ entry.As entry.hAs _
      (bLaeIota K H S A delta) hLB_pos hLB_le_K hiota1).2.2.2.2.2.2.2.1
  · exact validSurvDefaultPolicy_mem entry.As entry.hAs

-- Subphase fixedness for trajProb_block_chernoff:
-- Phase A stage h policies depend ONLY on episodes < phaseAStageStart m h!
lemma bLaeGOptLearner_phaseA_fixed {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (delta : ℝ) (hnt : R0Low K H S A + 2 < H * K)
    (m : ℕ) (hm : m + 1 < (buildEpochs K H S A).length)
    (h : Fin H) (hh : h.val + 1 < H) :
    let epochs := buildEpochs K H S A
    let Km := epochLen epochs m
    let LA := phaseAStageLen H Km
    let k0 := epochStart epochs m + h.val * LA
    have hsum : epochs.sum = K := buildEpochs_sum hH
    have hbound : epochStart epochs m + Km ≤ K := by
      have h1 := epochStart_add_len_le_sum epochs m (by dsimp only [epochs]; omega); omega
    have hA_le_Km : (H - 1) * LA ≤ Km := by
      dsimp only [LA, phaseAStageLen]; have := Nat.mul_div_le Km (2 * (H - 1)); nlinarith
    have hklen : k0 + LA ≤ K := by
      dsimp only [k0]
      have h1 : (h.val + 1) * LA ≤ (H - 1) * LA := Nat.mul_le_mul_right LA (by omega)
      have h2 : h.val * LA + LA = (h.val + 1) * LA := by ring
      omega
    ∀ (j : Fin LA) (τ1 τ2 : TrajSpace K H S),
      (∀ i : Fin K, i.val < k0 → τ1 i = τ2 i) →
      (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ1 ⟨k0 + j.val, by omega⟩ =
      (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ2 ⟨k0 + j.val, by omega⟩ := by
  intro epochs Km LA k0 hsum hbound hA_le_Km hklen j τ1 τ2 hpre
  rw [bLaeGOptLearner_phaseA_policy hK hH hS hA s1 r hr0 hr1 delta hnt τ1 m hm h hh j,
      bLaeGOptLearner_phaseA_policy hK hH hS hA s1 r hr0 hr1 delta hnt τ2 m hm h hh j]
  have hentry : runEpochEntries hH hA s1 r hr0 hr1 delta τ1 m =
      runEpochEntries hH hA s1 r hr0 hr1 delta τ2 m :=
    runEpochEntries_congr hH hA s1 r hr0 hr1 delta m (fun i hi => hpre i (by dsimp only [k0, epochs]; omega))
  have hstep : ∀ (e1 e2 : EpochEntryState H S A), e1 = e2 →
      policyOfSlot (validSurvDefaultPolicy e1.As e1.hAs)
        ((runExploreEpoch hH s1 r hr0 hr1 τ1 e1.As e1.hAs (epochStart epochs m) Km
          (bLaeIota K H S A delta) (bLaeTN K H S A delta) hbound).phaseA.plans h).sched
        (slotIndex LA (B_A_stage S A) j.val) =
      policyOfSlot (validSurvDefaultPolicy e2.As e2.hAs)
        ((runExploreEpoch hH s1 r hr0 hr1 τ2 e2.As e2.hAs (epochStart epochs m) Km
          (bLaeIota K H S A delta) (bLaeTN K H S A delta) hbound).phaseA.plans h).sched
        (slotIndex LA (B_A_stage S A) j.val) := by
    intro e1 e2 he; subst he
    have hA_bound : epochStart epochs m + (H - 1) * LA ≤ K := by omega
    have hpl1 := (runPhaseAStages_stage_eq hH s1 τ1 e1.As e1.hAs (epochStart epochs m) LA
      (bLaeIota K H S A delta) hA_bound h hh).1
    have hpl2 := (runPhaseAStages_stage_eq hH s1 τ2 e1.As e1.hAs (epochStart epochs m) LA
      (bLaeIota K H S A delta) hA_bound h hh).1
    have hst : runPhaseAStages hH s1 τ1 e1.As e1.hAs (epochStart epochs m) LA
          (bLaeIota K H S A delta) hA_bound h.val (by omega) =
        runPhaseAStages hH s1 τ2 e1.As e1.hAs (epochStart epochs m) LA
          (bLaeIota K H S A delta) hA_bound h.val (by omega) :=
      runPhaseAStages_congr hH s1 e1.As e1.hAs (epochStart epochs m) LA
        (bLaeIota K H S A delta) hA_bound h.val (by omega) hpre
    dsimp only [runExploreEpoch]
    rw [hpl1, hpl2]
    have hpeq : ∀ (p1 p2 : PhaseAState H S A), p1 = p2 →
        planPhaseAStage hH s1 p1.PhatA p1.KA p1.hPhatA e1.As e1.hAs h LA (bLaeIota K H S A delta) =
        planPhaseAStage hH s1 p2.PhatA p2.KA p2.hPhatA e1.As e1.hAs h LA (bLaeIota K H S A delta) := by
      intro p1 p2 hp; subst hp; rfl
    rw [hpeq _ _ hst]
  exact hstep _ _ hentry

-- Phase B policies depend ONLY on episodes < phaseBStart m!
lemma bLaeGOptLearner_phaseB_fixed {K H S A : ℕ} (hH : 2 ≤ H) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (delta : ℝ) (hnt : R0Low K H S A + 2 < H * K)
    (m : ℕ) (hm : m + 1 < (buildEpochs K H S A).length) :
    let epochs := buildEpochs K H S A
    let Km := epochLen epochs m
    let LB := phaseBLen H Km
    let k0 := epochStart epochs m + phaseATotalLen H Km
    have hsum : epochs.sum = K := buildEpochs_sum hH
    have hbound : epochStart epochs m + Km ≤ K := by
      have h1 := epochStart_add_len_le_sum epochs m (by dsimp only [epochs]; omega); omega
    have hA_le_Km : phaseATotalLen H Km ≤ Km := by
      unfold phaseATotalLen phaseAStageLen
      have := Nat.mul_div_le Km (2 * (H - 1)); nlinarith
    have hklen : k0 + LB ≤ K := by dsimp only [k0, LB, phaseBLen]; omega
    ∀ (j : Fin LB) (τ1 τ2 : TrajSpace K H S),
      (∀ i : Fin K, i.val < k0 → τ1 i = τ2 i) →
      (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ1 ⟨k0 + j.val, by omega⟩ =
      (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ2 ⟨k0 + j.val, by omega⟩ := by
  intro epochs Km LB k0 hsum hbound hA_le_Km hklen j τ1 τ2 hpre
  rw [bLaeGOptLearner_phaseB_policy hH hA s1 r hr0 hr1 delta hnt τ1 m hm j,
      bLaeGOptLearner_phaseB_policy hH hA s1 r hr0 hr1 delta hnt τ2 m hm j]
  have hentry : runEpochEntries hH hA s1 r hr0 hr1 delta τ1 m =
      runEpochEntries hH hA s1 r hr0 hr1 delta τ2 m :=
    runEpochEntries_congr hH hA s1 r hr0 hr1 delta m (fun i hi => hpre i (by dsimp only [k0, epochs]; omega))
  have hstep : ∀ (e1 e2 : EpochEntryState H S A), e1 = e2 →
      policyOfSlot (validSurvDefaultPolicy e1.As e1.hAs)
        (runExploreEpoch hH s1 r hr0 hr1 τ1 e1.As e1.hAs (epochStart epochs m) Km
          (bLaeIota K H S A delta) (bLaeTN K H S A delta) hbound).phaseBPlan.sched
        (slotIndex LB (B_B H S A) j.val) =
      policyOfSlot (validSurvDefaultPolicy e2.As e2.hAs)
        (runExploreEpoch hH s1 r hr0 hr1 τ2 e2.As e2.hAs (epochStart epochs m) Km
          (bLaeIota K H S A delta) (bLaeTN K H S A delta) hbound).phaseBPlan.sched
        (slotIndex LB (B_B H S A) j.val) := by
    intro e1 e2 he; subst he
    have hA_bound : epochStart epochs m + (H - 1) * phaseAStageLen H Km ≤ K := by
      have : (H - 1) * phaseAStageLen H Km ≤ Km := hA_le_Km
      omega
    have hst : runPhaseAStages hH s1 τ1 e1.As e1.hAs (epochStart epochs m) (phaseAStageLen H Km)
          (bLaeIota K H S A delta) hA_bound (H - 1) (le_refl _) =
        runPhaseAStages hH s1 τ2 e1.As e1.hAs (epochStart epochs m) (phaseAStageLen H Km)
          (bLaeIota K H S A delta) hA_bound (H - 1) (le_refl _) :=
      runPhaseAStages_congr hH s1 e1.As e1.hAs (epochStart epochs m) (phaseAStageLen H Km)
        (bLaeIota K H S A delta) hA_bound (H - 1) (le_refl _)
        (by simpa only [k0, phaseATotalLen] using hpre)
    dsimp only [runExploreEpoch]
    have hpeq : ∀ (p1 p2 : PhaseAState H S A), p1 = p2 →
        planPhaseB hH s1 p1.PhatA p1.KA p1.hPhatA e1.As e1.hAs LB (bLaeIota K H S A delta) =
        planPhaseB hH s1 p2.PhatA p2.KA p2.hPhatA e1.As e1.hAs LB (bLaeIota K H S A delta) := by
      intro p1 p2 hp; subst hp; rfl
    rw [hpeq _ _ hst]
  exact hstep _ _ hentry

-- ============================================================================
-- Section 5: Deterministic Pre-Scheduled Switching Bound (Theorem 1 Part 1)
-- ============================================================================

-- Exact policy-switching count N_switch = sum_{k=2}^K 1{pi_k != pi_{k-1}}.
noncomputable def switchCount {K H S A : ℕ} (L : CausalLearner K H S A) (τ : TrajSpace K H S) : ℕ :=
  (Finset.univ.filter (fun k : Fin K =>
    ∃ hk : 0 < k.val, L.policyAt τ k ≠ L.policyAt τ ⟨k.val - 1, by omega⟩)).card

-- On EVERY trajectory τ, B-LAE-GOpt switches policies ONLY at pre-scheduled boundaries in U!
theorem bLaeGOpt_switch_only_at_U {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (delta : ℝ) (τ : TrajSpace K H S) (k : Fin K) (hk0 : 0 < k.val)
    (hchg : (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ k ≠
            (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ ⟨k.val - 1, by omega⟩) :
    k.val + 1 ∈ preScheduledBoundaries K H S A := by
  by_cases htriv : H * K ≤ R0Low K H S A + 2
  · exfalso; apply hchg
    rw [bLaeGOptLearner_policyAt_eq, bLaeGOptLearner_policyAt_eq]
    unfold bLaeRawPolicyAt
    rw [if_pos htriv, if_pos htriv]
  · push_neg at htriv
    have hL1 := lemma1_schedule_guarantees hK hH hS hA
    set epochs := buildEpochs K H S A
    have hsum : epochs.sum = K := buildEpochs_sum hH
    obtain ⟨hm_lt, hlo, hhi⟩ := findEpoch_spec epochs k.val (by rw [hsum]; exact k.isLt)
    set m := findEpoch epochs k.val
    unfold preScheduledBoundaries scheduleBlockLengths
    rw [List.mem_toFinset]
    obtain ⟨hm_start, hm_inner⟩ := mem_blockStartsAux_scheduleAux H S A hH hS hA epochs 1 m hm_lt
    -- Case 1: k.val = epochStart epochs m (start of a new epoch m > 0)!
    by_cases heq_ep : k.val = epochStart epochs m
    · have hm_pos : 0 < m := by
        by_contra hz
        have hm0 : m = 0 := by omega
        rw [hm0, epochStart_zero] at heq_ep
        omega
      have hmem := hm_start hm_pos
      have hrew : k.val + 1 = 1 + epochStart epochs m := by omega
      rw [hrew]; exact hmem
    · -- Case 2: k.val - 1 is in the SAME epoch m!
      have hprev_lo : epochStart epochs m ≤ k.val - 1 := by omega
      have hprev_hi : k.val - 1 < epochStart epochs m + epochLen epochs m := by omega
      have hfind_prev : findEpoch epochs (k.val - 1) = m :=
        findEpoch_unique epochs hm_lt hprev_lo hprev_hi
      -- If m is the final epoch (m + 1 = epochs.length), policy is constant across epoch m!
      by_cases hm_exp : m + 1 < epochs.length
      · -- Inside exploration epoch m!
        have h41_42 := (hL1.2.2.2.2.1 htriv).2.2.1 m hm_exp
        set Km := epochLen epochs m
        set LA := phaseAStageLen H Km
        set LB := phaseBLen H Km
        have hBA_pos : 0 < B_A_stage S A := by unfold B_A_stage; positivity
        have hLA_ge_BA : B_A_stage S A ≤ LA := by
          have h41 : 41 ≤ phaseABlockLen H S A Km := h41_42.2.2.2.1
          unfold phaseABlockLen at h41
          have h1 := Nat.mul_div_le LA (B_A_stage S A)
          nlinarith
        have hLA_pos : 0 < LA := lt_of_lt_of_le hBA_pos hLA_ge_BA
        have hBB_pos : 0 < B_B H S A := by unfold B_B; positivity
        have hLB_ge_BB : B_B H S A ≤ LB := by
          have h42 : 42 ≤ phaseBBlockLen H S A Km := h41_42.2.2.2.2
          unfold phaseBBlockLen at h42
          have h1 := Nat.mul_div_le LB (B_B H S A)
          nlinarith
        have hLB_pos : 0 < LB := lt_of_lt_of_le hBB_pos hLB_ge_BB
        obtain ⟨hexp_A, hexp_Bstart, hexp_Binner⟩ :=
          mem_blockStartsAux_explore H S A Km (1 + epochStart epochs m) hH hS hA
        apply hm_inner hm_exp
        set off := k.val - epochStart epochs m
        have hoff_pos : 0 < off := by omega
        have hoff_lt : off < Km := by omega
        -- Case 2a: off = phaseATotalLen H Km (boundary between Phase A and Phase B)!
        by_cases hoff_Bstart : off = phaseATotalLen H Km
        · have hrew : k.val + 1 = 1 + epochStart epochs m + phaseATotalLen H Km := by omega
          rw [hrew]; exact hexp_Bstart
        · by_cases hoff_A : off < phaseATotalLen H Km
          · -- Inside Phase A!
            set hIdx := off / LA
            have hh_lt : hIdx < H - 1 := by
              unfold phaseATotalLen at hoff_A
              rw [Nat.div_lt_iff_lt_mul hLA_pos]
              have hcomm : (H - 1) * LA = LA * (H - 1) := mul_comm _ _
              dsimp only [LA] at hcomm ⊢
              omega
            by_cases hmod0 : off % LA = 0
            · -- Start of a new Phase A stage hIdx > 0!
              have hdiv_eq : hIdx * LA = off := by
                have := Nat.div_add_mod off LA
                rw [hmod0, add_zero, mul_comm] at this
                exact this
              have hh_pos : 0 < hIdx :=
                Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hdiv_eq; omega
              have hrew : k.val + 1 = 1 + epochStart epochs m + hIdx * LA := by
                have hk_off : k.val = epochStart epochs m + off := by dsimp only [off]; omega
                omega
              rw [hrew]
              exact (hexp_A hIdx hh_lt).1 hh_pos
            · -- Same Phase A stage hIdx for off and off - 1!
              have hrem_pos : 0 < off % LA := by omega
              have hrem_lt : off % LA < LA := Nat.mod_lt off hLA_pos
              have hdiv_add : hIdx * LA + off % LA = off := by
                have := Nat.div_add_mod off LA; rw [mul_comm] at this; exact this
              have hk_off : k.val = epochStart epochs m + off := by dsimp only [off]; omega
              have hk_val_eq : k.val = epochStart epochs m + hIdx * LA + off % LA := by omega
              have hk_lt1 : epochStart epochs m + hIdx * LA + off % LA < K := by
                have := k.isLt; omega
              have hk_lt2 : epochStart epochs m + hIdx * LA + (off % LA - 1) < K := by omega
              -- Therefore slotIndex LA (B_A_stage S A) must have changed between (off % LA - 1) and (off % LA)!
              have hslot_chg : slotIndex LA (B_A_stage S A) (off % LA) ≠
                  slotIndex LA (B_A_stage S A) (off % LA - 1) := by
                intro hsame
                apply hchg
                have hrem_lt1 : off % LA < phaseAStageLen H (epochLen (buildEpochs K H S A) m) := hrem_lt
                have hrem_lt2 : off % LA - 1 < phaseAStageLen H (epochLen (buildEpochs K H S A) m) := by omega
                have hp1 := bLaeGOptLearner_phaseA_policy hK hH hS hA s1 r hr0 hr1 delta htriv τ m hm_exp
                  ⟨hIdx, by omega⟩ (by dsimp only; omega) ⟨off % LA, hrem_lt1⟩
                have hp2 := bLaeGOptLearner_phaseA_policy hK hH hS hA s1 r hr0 hr1 delta htriv τ m hm_exp
                  ⟨hIdx, by omega⟩ (by dsimp only; omega) ⟨off % LA - 1, hrem_lt2⟩
                have h1' : (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ k =
                    (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ
                      ⟨epochStart epochs m + hIdx * LA + off % LA, hk_lt1⟩ := by
                  congr 1; exact Fin.ext hk_val_eq
                have h2' : (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ ⟨k.val - 1, by omega⟩ =
                    (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ
                      ⟨epochStart epochs m + hIdx * LA + (off % LA - 1), hk_lt2⟩ := by
                  congr 1; apply Fin.ext; dsimp only; omega
                rw [h1', h2', hp1, hp2]
                dsimp only
                rw [hsame]
              have hmem_blk := slotIndex_change_mem (epochStart epochs m + hIdx * LA) LA
                (B_A_stage S A) (off % LA) hBA_pos hLA_ge_BA
                hrem_pos hrem_lt hslot_chg
              have hrew1 : epochStart epochs m + hIdx * LA + 1 = 1 + epochStart epochs m + hIdx * LA := by omega
              have hrew2 : epochStart epochs m + hIdx * LA + 1 + off % LA = k.val + 1 := by omega
              rw [← hrew2]
              apply (hexp_A hIdx hh_lt).2
              rw [← hrew1]
              exact hmem_blk
          · -- Inside Phase B with off > phaseATotalLen H Km!
            set offB := off - phaseATotalLen H Km
            have hoffB_pos : 0 < offB := by omega
            have hoffB_lt : offB < LB := by dsimp only [LB, phaseBLen]; omega
            have hslot_chg : slotIndex LB (B_B H S A) offB ≠ slotIndex LB (B_B H S A) (offB - 1) := by
              intro hsame
              apply hchg
              have hoffB_lt1 : offB < phaseBLen H (epochLen (buildEpochs K H S A) m) := hoffB_lt
              have hoffB_lt2 : offB - 1 < phaseBLen H (epochLen (buildEpochs K H S A) m) := by omega
              have hp1 := bLaeGOptLearner_phaseB_policy hH hA s1 r hr0 hr1 delta htriv τ m hm_exp
                ⟨offB, hoffB_lt1⟩
              have hp2 := bLaeGOptLearner_phaseB_policy hH hA s1 r hr0 hr1 delta htriv τ m hm_exp
                ⟨offB - 1, hoffB_lt2⟩
              have h1' : (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ k =
                  (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ
                    ⟨epochStart epochs m + phaseATotalLen H Km + offB, by dsimp only [offB, off]; omega⟩ := by
                congr 1; apply Fin.ext; dsimp only [offB, off]; omega
              have h2' : (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ ⟨k.val - 1, by omega⟩ =
                  (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ
                    ⟨epochStart epochs m + phaseATotalLen H Km + (offB - 1), by dsimp only [offB, off]; omega⟩ := by
                congr 1; apply Fin.ext; dsimp only [offB, off]; omega
              rw [h1', h2', hp1, hp2]
              dsimp only
              rw [hsame]
            have hmem_blk := slotIndex_change_mem (epochStart epochs m + phaseATotalLen H Km) LB
              (B_B H S A) offB hBB_pos hLB_ge_BB hoffB_pos hoffB_lt hslot_chg
            have hrew1 : epochStart epochs m + phaseATotalLen H Km + 1 =
                1 + epochStart epochs m + phaseATotalLen H Km := by omega
            have hrew2 : epochStart epochs m + phaseATotalLen H Km + 1 + offB = k.val + 1 := by omega
            rw [← hrew2]
            apply hexp_Binner
            rw [← hrew1]
            exact hmem_blk
      · -- Final exploitation epoch: single deterministic policy!
        exfalso; apply hchg
        rw [bLaeGOptLearner_policyAt_eq, bLaeGOptLearner_policyAt_eq]
        unfold bLaeRawPolicyAt
        rw [if_neg (by omega), if_neg (by omega)]
        dsimp only
        have hfind_k : findEpoch (buildEpochs K H S A) k.val = m := rfl
        have hfind_p : findEpoch (buildEpochs K H S A) (k.val - 1) = m := hfind_prev
        have hnot_exp : ¬ (m + 1 < (buildEpochs K H S A).length) := hm_exp
        simp only [hfind_k, hfind_p, dif_neg hnot_exp]
        have hdv : ∀ m1 m2, m1 = m2 →
            validSurvDefaultPolicy (runEpochEntries hH hA s1 r hr0 hr1 delta τ m1).As
              (runEpochEntries hH hA s1 r hr0 hr1 delta τ m1).hAs =
            validSurvDefaultPolicy (runEpochEntries hH hA s1 r hr0 hr1 delta τ m2).As
              (runEpochEntries hH hA s1 r hr0 hr1 delta τ m2).hAs := by
          intro m1 m2 hm'; subst hm'; rfl
        exact hdv _ _ (hfind_k.trans hfind_p.symm)

-- Theorem 1 Part 1 (Deterministic pre-scheduled switching bound on EVERY trajectory τ)!
theorem bLaeGOpt_switchCount_bound {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    (delta : ℝ) (τ : TrajSpace K H S) :
    let U := preScheduledBoundaries K H S A
    U ⊆ Finset.Icc 2 K ∧
    switchCount (bLaeGOptLearner hH hA s1 r hr0 hr1 delta) τ ≤ U.card ∧
    (U.card : ℝ) ≤ 66 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
      (1 + Real.log (Real.log ((K * H : ℕ) : ℝ))) := by
  intro U
  have hL1 := lemma1_schedule_guarantees hK hH hS hA
  refine ⟨hL1.2.2.1, ?_, hL1.2.2.2.2.2.2⟩
  unfold switchCount
  have hcard_le : (Finset.univ.filter (fun k : Fin K =>
      ∃ hk : 0 < k.val,
        (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ k ≠
        (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ ⟨k.val - 1, by omega⟩)).card ≤ U.card := by
    have hinj : Set.InjOn (fun k : Fin K => k.val + 1)
        ((Finset.univ.filter (fun k : Fin K =>
          ∃ hk : 0 < k.val,
            (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ k ≠
            (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ ⟨k.val - 1, by omega⟩)) : Set (Fin K)) :=
      fun k1 _ k2 _ heq => Fin.ext (by dsimp only at heq; omega)
    have hsub : (Finset.univ.filter (fun k : Fin K =>
        ∃ hk : 0 < k.val,
          (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ k ≠
          (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ ⟨k.val - 1, by omega⟩)).image
          (fun k : Fin K => k.val + 1) ⊆ U := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hk0, hchg⟩ := (Finset.mem_filter.mp hk).2
      exact bLaeGOpt_switch_only_at_U hK hH hS hA s1 r hr0 hr1 delta τ k hk0 hchg
    calc _ = ((Finset.univ.filter (fun k : Fin K =>
            ∃ hk : 0 < k.val,
              (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ k ≠
              (bLaeGOptLearner hH hA s1 r hr0 hr1 delta).policyAt τ ⟨k.val - 1, by omega⟩)).image
              (fun k : Fin K => k.val + 1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ U.card := Finset.card_le_card hsub
  exact hcard_le

-- ============================================================================
-- Section 6: Deterministic Polynomial-Time Work Bound (Theorem 1 Part 3)
-- ============================================================================

private lemma nat_dist_12001 (w u v : ℕ) :
    12000 * w * u + w * v ≤ 12001 * w * (u + v) := by
  nlinarith

-- Helper 1 for Theorem 1 Part 3: Pre-play work bound (clean heartbeat budget).
private lemma bLae_prePlayOps_bound {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    let iota := bLaeIota K H S A delta
    let LlogK := ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 10
    let LK := Nat.log 2 (K + 2) + 2
    let LTN := Nat.log 2 (3 * H * S * K * iota + 2) + 12
    bLaePrePlayOps K H S A delta ≤
      12001 * LlogK * (H ^ 4 * S ^ 4 * A ^ 4 * LK + H * S ^ 2 * A * LTN) + 3 * iota + 25 := by
  intro iota LlogK LK LTN
  have hL1 := lemma1_schedule_guarantees hK hH hS hA
  obtain ⟨_, hiota1, _, hiota_ops⟩ := bLaeIota_spec hK hH hS hA hdelta0 hdelta1
  obtain ⟨_, _, hTN_ops⟩ := bLaeTN_spec hK hH hS hA hdelta0 hdelta1
  obtain ⟨_, hsched_ops⟩ := buildEpochsWork_spec hK hH hS hA
  have hM_le : (buildEpochs K H S A).length ≤ LlogK := by
    by_cases htriv : H * K ≤ R0Low K H S A + 2
    · have hM1 := (hL1.2.2.2.1 htriv).1; dsimp only [LlogK]; omega
    · push_neg at htriv; exact (hL1.2.2.2.2.1 htriv).2.2.2
  clear hL1
  have hlog_HSA : Nat.log 2 (H * S * A * K + 2) + 2 ≤ H * S * A * LK := by
    have hHS4 : 4 ≤ H * S := by nlinarith
    have hHSA8 : 8 ≤ H * S * A := by nlinarith
    have hHSA_le : H * S * A * K + 2 ≤ (H * S * A) * (K + 2) := by
      have hr : H * S * A * (K + 2) = H * S * A * K + 2 * (H * S * A) := by ring
      omega
    have hlog1 : Nat.log 2 (H * S * A * K + 2) ≤ Nat.log 2 ((H * S * A) * (K + 2)) :=
      Nat.log_mono_right hHSA_le
    have hlog_mul : Nat.log 2 ((H * S * A) * (K + 2)) ≤ Nat.log 2 (H * S * A) + Nat.log 2 (K + 2) + 1 := by
      have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (H * S * A)
      have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (K + 2)
      have hprod : (H * S * A) * (K + 2) < 2 ^ (Nat.log 2 (H * S * A) + Nat.log 2 (K + 2) + 2) := by
        calc (H * S * A) * (K + 2)
            < 2 ^ (Nat.log 2 (H * S * A) + 1) * 2 ^ (Nat.log 2 (K + 2) + 1) :=
              Nat.mul_lt_mul_of_lt_of_lt h1 h2
          _ = 2 ^ (Nat.log 2 (H * S * A) + Nat.log 2 (K + 2) + 2) := by rw [← pow_add]; congr 1; omega
      have hne0 : (H * S * A) * (K + 2) ≠ 0 := by
        have : 0 < (H * S * A) * (K + 2) := by positivity
        omega
      have := Nat.log_lt_of_lt_pow hne0 hprod
      omega
    have hlog_self : Nat.log 2 (H * S * A) < H * S * A := Nat.log_lt_self 2 (by positivity)
    have hmul_LK : H * S * A + (Nat.log 2 (K + 2) + 2) ≤ H * S * A * LK := by
      have h1 : H * S * A * 2 + H * S * A * Nat.log 2 (K + 2) = H * S * A * LK := by
        dsimp only [LK]; ring
      have h2 : Nat.log 2 (K + 2) ≤ H * S * A * Nat.log 2 (K + 2) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    omega
  have hM2_le : (buildEpochs K H S A).length + 2 ≤ 12 * LlogK := by
    have h10 : 10 ≤ LlogK := by dsimp only [LlogK]; omega
    omega
  have hpow4 : H * S * A * LK ≤ H ^ 4 * S ^ 4 * A ^ 4 * LK := by
    have h0 : 0 < H ^ 3 * S ^ 3 * A ^ 3 := by positivity
    have hm := Nat.mul_le_mul_left (H * S * A * LK) (show 1 ≤ H ^ 3 * S ^ 3 * A ^ 3 by omega)
    have hr : H * S * A * LK * (H ^ 3 * S ^ 3 * A ^ 3) = H ^ 4 * S ^ 4 * A ^ 4 * LK := by
      generalize LK = lk; ring
    omega
  have hsched_b : (buildEpochsWork K H S A).2 ≤ 12000 * LlogK * (H ^ 4 * S ^ 4 * A ^ 4 * LK) := by
    have h1 : ((buildEpochs K H S A).length + 2) * (1000 * (Nat.log 2 (H * S * A * K + 2) + 2)) ≤
        (12 * LlogK) * (1000 * (H ^ 4 * S ^ 4 * A ^ 4 * LK)) :=
      Nat.mul_le_mul hM2_le (Nat.mul_le_mul_left 1000 (le_trans hlog_HSA hpow4))
    have hrew : (12 * LlogK) * (1000 * (H ^ 4 * S ^ 4 * A ^ 4 * LK)) =
        12000 * LlogK * (H ^ 4 * S ^ 4 * A ^ 4 * LK) := by
      generalize LlogK = w; generalize H ^ 4 * S ^ 4 * A ^ 4 * LK = u; ring
    omega
  have hTN_b : (ceilLog2Work (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ))).2 ≤ 3 * LTN := by
    have h1 : (ceilLog2Work (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ))).2 ≤
        3 * (Nat.log 2 (3 * H * S * K * iota + 2) + 2) + 1 := hTN_ops
    dsimp only [LTN]; omega
  have hLTN_le : 3 * LTN ≤ LlogK * (H * S ^ 2 * A * LTN) := by
    have h10 : 10 ≤ LlogK := by dsimp only [LlogK]; omega
    have h0 : 0 < H * S ^ 2 * A := by positivity
    have h3 : 3 ≤ LlogK * (H * S ^ 2 * A) := by nlinarith
    have hm := Nat.mul_le_mul_right LTN h3
    have hr : LlogK * (H * S ^ 2 * A) * LTN = LlogK * (H * S ^ 2 * A * LTN) := by
      generalize LlogK = w; generalize LTN = z; ring
    omega
  have hdist := nat_dist_12001 LlogK (H ^ 4 * S ^ 4 * A ^ 4 * LK) (H * S ^ 2 * A * LTN)
  have hpre_def : bLaePrePlayOps K H S A delta =
      (ceilLog2Work (12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta)).2 +
      (ceilLog2Work (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ))).2 +
      (buildEpochsWork K H S A).2 + 20 := rfl
  have hiota_b : (ceilLog2Work (12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta)).2 ≤
      3 * iota + 1 := hiota_ops
  rw [hpre_def]
  have h1 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hiota_b (le_trans hTN_b hLTN_le)) hsched_b) 20
  refine le_trans h1 ?_
  have hreord : ∀ a b c d : ℕ, a + b ≤ c → (3 * d + 1) + b + a + 20 ≤ c + 3 * d + 25 := by
    intro a b c d h; omega
  exact hreord _ _ _ _ hdist

-- Helper 2 for Theorem 1 Part 3: Per-exploration-epoch work bound.
private lemma bLae_exploreEpoch_ops_bound {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1) (τ : TrajSpace K H S)
    (As : SurvSet H S A) (hAs : ValidSurvSet As)
    (epStart Km : ℕ) (hbound : epStart + Km ≤ K)
    (hLA_pos : 0 < phaseAStageLen H Km) (hLB_pos : 0 < phaseBLen H Km) :
    let iota := bLaeIota K H S A delta
    let LK := Nat.log 2 (K + 2) + 2
    let LTN := Nat.log 2 (3 * H * S * K * iota + 2) + 12
    (runExploreEpoch hH s1 r hr0 hr1 τ As hAs epStart Km iota (bLaeTN K H S A delta) hbound).ops ≤
    100000 * (H ^ 4 * S ^ 4 * A ^ 4 * LK + H * S ^ 2 * A * LTN) + Km * H := by
  intro iota LK LTN
  have hiota1 : 1 ≤ iota := (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).2.1
  have hTN_le : bLaeTN K H S A delta ≤ LTN := (bLaeTN_spec hK hH hS hA hdelta0 hdelta1).2.1
  unfold runExploreEpoch
  dsimp only
  set LA := phaseAStageLen H Km
  set LB := phaseBLen H Km
  have hA_le_Km : (H - 1) * LA ≤ Km := by
    dsimp only [LA, phaseAStageLen]; have := Nat.mul_div_le Km (2 * (H - 1)); nlinarith
  have hLA_le_K : LA ≤ K := by
    have : LA ≤ (H - 1) * LA := Nat.le_mul_of_pos_left LA (by omega)
    omega
  have hLB_le_K : LB ≤ K := by dsimp only [LB, phaseBLen]; omega
  have hA_ops : ∀ (t : ℕ) (ht : t ≤ H - 1),
      (runPhaseAStages hH s1 τ As hAs epStart LA iota (by omega) t ht).ops ≤
      t * (60000 * H * S ^ 4 * A * LK + LA * H) := by
    intro t
    induction t with
    | zero => intro _; simp [runPhaseAStages]
    | succ t' ih =>
      intro ht
      simp only [runPhaseAStages]
      have hprev := ih (by omega)
      set stPrev := runPhaseAStages hH s1 τ As hAs epStart LA iota (by omega) t' (by omega)
      have hst : (planPhaseAStage hH s1 stPrev.PhatA stPrev.KA stPrev.hPhatA
          As hAs ⟨t', by omega⟩ LA iota).ops ≤ 60000 * H * S ^ 4 * A * LK + LA * H :=
        (planPhaseAStage_spec hK hH hS hA s1 stPrev.PhatA stPrev.KA stPrev.hPhatA
          As hAs ⟨t', by omega⟩ LA iota hLA_pos hLA_le_K hiota1).2.2.2.2.2.2.2.2.2.2
      have hmul : (t' + 1) * (60000 * H * S ^ 4 * A * LK + LA * H) =
          t' * (60000 * H * S ^ 4 * A * LK + LA * H) + (60000 * H * S ^ 4 * A * LK + LA * H) := by
        rw [add_mul, one_mul]
      omega
  have hA_tot : (runPhaseAStages hH s1 τ As hAs epStart LA iota (by omega) (H - 1) (le_refl _)).ops ≤
      30000 * H ^ 4 * S ^ 4 * A ^ 4 * LK + (H - 1) * LA * H := by
    have h1 := hA_ops (H - 1) (le_refl _)
    have h2 : (H - 1) * (60000 * H * S ^ 4 * A * LK + LA * H) =
        (H - 1) * (60000 * H * S ^ 4 * A * LK) + (H - 1) * LA * H := by
      rw [mul_add, ← mul_assoc]
      congr 1
      rw [mul_assoc]
    have h3 : (H - 1) * (60000 * H * S ^ 4 * A * LK) ≤ 30000 * H ^ 4 * S ^ 4 * A ^ 4 * LK := by
      have hHm1 : H - 1 ≤ H := Nat.sub_le H 1
      have hA3 : 8 ≤ A ^ 3 := by
        have : 2 ^ 3 ≤ A ^ 3 := Nat.pow_le_pow_left hA 3; norm_num at this; exact this
      have hH2 : 4 ≤ H ^ 2 := by nlinarith
      have hstep1 : (H - 1) * (60000 * H * S ^ 4 * A * LK) ≤ 60000 * H ^ 2 * S ^ 4 * A * LK := by
        have := Nat.mul_le_mul_right (60000 * H * S ^ 4 * A * LK) hHm1
        have hr : H * (60000 * H * S ^ 4 * A * LK) = 60000 * H ^ 2 * S ^ 4 * A * LK := by
          generalize LK = lk; ring
        omega
      have hstep2 : 2 * (H ^ 2 * S ^ 4 * A * LK) ≤ H ^ 4 * S ^ 4 * A ^ 4 * LK := by
        have : 2 ≤ H ^ 2 * A ^ 3 := by nlinarith
        have := Nat.mul_le_mul_right (H ^ 2 * S ^ 4 * A * LK) this
        have hr : H ^ 2 * A ^ 3 * (H ^ 2 * S ^ 4 * A * LK) = H ^ 4 * S ^ 4 * A ^ 4 * LK := by
          generalize LK = lk; ring
        omega
      have hr1 : 60000 * H ^ 2 * S ^ 4 * A * LK = 30000 * (2 * (H ^ 2 * S ^ 4 * A * LK)) := by
        generalize LK = lk; ring
      have hr2 : 30000 * H ^ 4 * S ^ 4 * A ^ 4 * LK = 30000 * (H ^ 4 * S ^ 4 * A ^ 4 * LK) := by
        generalize LK = lk; ring
      omega
    omega
  set stA := runPhaseAStages hH s1 τ As hAs epStart LA iota (by omega) (H - 1) (le_refl _)
  have hB_ops := (planPhaseB_spec hK hH hS hA s1 stA.PhatA stA.KA stA.hPhatA
    As hAs LB iota hLB_pos hLB_le_K hiota1).2.2.2.2.2.2.2.2.2
  set polB : Fin LB → Policy H S A := fun j =>
    policyOfSlot (validSurvDefaultPolicy As hAs)
      (planPhaseB hH s1 stA.PhatA stA.KA stA.hPhatA As hAs LB iota).sched
      (slotIndex LB (B_B H S A) j.val)
  have hB_bound : epStart + phaseATotalLen H Km + LB ≤ K := by
    have hA_le_Km' : (H - 1) * phaseAStageLen H Km ≤ Km := hA_le_Km
    dsimp only [LB, phaseBLen, phaseATotalLen]; omega
  have helim_ops : ebElimWorkCount (dummyMDP s1 r hr0 hr1) As hAs
      (fun h => (stA.KA h).filter (fun sa => NB_min H S iota ≤
        windowVisitCount s1 τ (epStart + phaseATotalLen H Km) LB hB_bound polB h sa.1 sa.2))
      (windowEmpKernel s1 τ (epStart + phaseATotalLen H Km) LB hB_bound polB)
      (fun h s a => windowVisitCount s1 τ (epStart + phaseATotalLen H Km) LB hB_bound polB h s a)
      iota (bLaeTN K H S A delta) ≤
      50 * H * S ^ 2 * A * LTN := by
    have h1 := ebElimWorkCount_le (dummyMDP s1 r hr0 hr1) As hAs
      (fun h => (stA.KA h).filter (fun sa => NB_min H S iota ≤
        windowVisitCount s1 τ (epStart + phaseATotalLen H Km) LB hB_bound polB h sa.1 sa.2))
      (windowEmpKernel s1 τ (epStart + phaseATotalLen H Km) LB hB_bound polB)
      (fun h s a => windowVisitCount s1 τ (epStart + phaseATotalLen H Km) LB hB_bound polB h s a)
      iota (bLaeTN K H S A delta)
    have hinner : 12 * S + 3 * bLaeTN K H S A delta + 33 ≤ 50 * S * LTN := by
      have hLTN12 : 12 ≤ LTN := by dsimp only [LTN]; omega
      nlinarith
    have hmul := Nat.mul_le_mul_left (H * S * A) hinner
    have hr : H * S * A * (50 * S * LTN) = 50 * H * S ^ 2 * A * LTN := by
      generalize LTN = z; ring
    omega
  have hKm_split : (H - 1) * LA * H + LB * H = Km * H := by
    have hsum_AB : (H - 1) * LA + LB = Km := by
      have hA_le_Km' : (H - 1) * phaseAStageLen H Km ≤ Km := hA_le_Km
      dsimp only [LA, LB, phaseBLen, phaseATotalLen]; omega
    rw [← add_mul, hsum_AB]
  set Y1 := H ^ 4 * S ^ 4 * A ^ 4 * LK
  set Y2 := H * S ^ 2 * A * LTN
  have hA_tot' : stA.ops ≤ 30000 * Y1 + (H - 1) * LA * H := by
    have hrA : 30000 * H ^ 4 * S ^ 4 * A ^ 4 * LK = 30000 * Y1 := by dsimp only [Y1]; ac_rfl
    omega
  have hB_ops' : (planPhaseB hH s1 stA.PhatA stA.KA stA.hPhatA As hAs LB iota).ops ≤
      60000 * Y1 + LB * H := by
    have h1 : (planPhaseB hH s1 stA.PhatA stA.KA stA.hPhatA As hAs LB iota).ops ≤
        60000 * H ^ 4 * S ^ 4 * A ^ 4 * LK + LB * H := hB_ops
    have hrB : 60000 * H ^ 4 * S ^ 4 * A ^ 4 * LK = 60000 * Y1 := by dsimp only [Y1]; ac_rfl
    omega
  have helim_ops' : ebElimWorkCount (dummyMDP s1 r hr0 hr1) As hAs
      (fun h => (stA.KA h).filter (fun sa => NB_min H S iota ≤
        windowVisitCount s1 τ (epStart + phaseATotalLen H Km) LB hB_bound polB h sa.1 sa.2))
      (windowEmpKernel s1 τ (epStart + phaseATotalLen H Km) LB hB_bound polB)
      (fun h s a => windowVisitCount s1 τ (epStart + phaseATotalLen H Km) LB hB_bound polB h s a)
      iota (bLaeTN K H S A delta) ≤ 50 * Y2 := by
    have hrE : 50 * H * S ^ 2 * A * LTN = 50 * Y2 := by dsimp only [Y2]; ac_rfl
    omega
  have hcomb : stA.ops + (planPhaseB hH s1 stA.PhatA stA.KA stA.hPhatA As hAs LB iota).ops +
      ebElimWorkCount (dummyMDP s1 r hr0 hr1) As hAs
        (fun h => (stA.KA h).filter (fun sa => NB_min H S iota ≤
          windowVisitCount s1 τ (epStart + phaseATotalLen H Km) LB hB_bound polB h sa.1 sa.2))
        (windowEmpKernel s1 τ (epStart + phaseATotalLen H Km) LB hB_bound polB)
        (fun h s a => windowVisitCount s1 τ (epStart + phaseATotalLen H Km) LB hB_bound polB h s a)
        iota (bLaeTN K H S A delta) ≤
      (30000 * Y1 + (H - 1) * LA * H) + (60000 * Y1 + LB * H) + 50 * Y2 :=
    Nat.add_le_add (Nat.add_le_add hA_tot' hB_ops') helim_ops'
  refine le_trans hcomb ?_
  change (30000 * Y1 + (H - 1) * LA * H) + (60000 * Y1 + LB * H) + 50 * Y2 ≤
    100000 * (Y1 + Y2) + Km * H
  omega

-- Theorem 1 Part 3: Explicit deterministic unit-cost field-op & comparison work bound on EVERY run!
theorem bLaeGOpt_totalWork_bound {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (s1 : Fin S) (r : Fin H → Fin S → Fin A → ℝ)
    (hr0 : ∀ h s a, 0 ≤ r h s a) (hr1 : ∀ h s a, r h s a ≤ 1)
    {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1) (τ : TrajSpace K H S) :
    let iota := bLaeIota K H S A delta
    bLaeGOptTotalWork hH hA s1 r hr0 hr1 delta τ ≤
    120000 * (K * H +
      (ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 10) *
        (H ^ 4 * S ^ 4 * A ^ 4 * (Nat.log 2 (K + 2) + 2) +
         H * S ^ 2 * A * (Nat.log 2 (3 * H * S * K * iota + 2) + 12)) +
      iota + 100) := by
  intro iota
  have hL1 := lemma1_schedule_guarantees hK hH hS hA
  set M := (buildEpochs K H S A).length
  set LlogK := ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 10
  set LK := Nat.log 2 (K + 2) + 2
  set LTN := Nat.log 2 (3 * H * S * K * iota + 2) + 12
  have hM_le : M ≤ LlogK := by
    by_cases htriv : H * K ≤ R0Low K H S A + 2
    · have hM1 := (hL1.2.2.2.1 htriv).1; dsimp only [M, LlogK]; omega
    · push_neg at htriv; exact (hL1.2.2.2.2.1 htriv).2.2.2
  have hpre_ops : bLaePrePlayOps K H S A delta ≤
      12001 * LlogK * (H ^ 4 * S ^ 4 * A ^ 4 * LK + H * S ^ 2 * A * LTN) + 3 * iota + 25 :=
    bLae_prePlayOps_bound hK hH hS hA hdelta0 hdelta1
  set X := LlogK * (H ^ 4 * S ^ 4 * A ^ 4 * LK + H * S ^ 2 * A * LTN)
  have hpre_X : bLaePrePlayOps K H S A delta ≤ 12001 * X + 3 * iota + 25 := by
    have hr : 12001 * LlogK * (H ^ 4 * S ^ 4 * A ^ 4 * LK + H * S ^ 2 * A * LTN) = 12001 * X :=
      mul_assoc 12001 LlogK _
    linarith only [hpre_ops, hr]
  have hHS_X : H * S ≤ X := by
    have h10 : 10 ≤ LlogK := by dsimp only [LlogK]; omega
    have h12 : 12 ≤ LTN := by dsimp only [LTN]; omega
    have h0 : 0 < LlogK * S * A * LTN := by positivity
    have hm := Nat.mul_le_mul_left (H * S) (show 1 ≤ LlogK * S * A * LTN by omega)
    have hr1 : H * S * (LlogK * S * A * LTN) = LlogK * (H * S ^ 2 * A * LTN) := by
      generalize LlogK = w; generalize LTN = z; ring
    have hr2 : X = LlogK * (H ^ 4 * S ^ 4 * A ^ 4 * LK) + LlogK * (H * S ^ 2 * A * LTN) :=
      mul_add LlogK _ _
    omega
  unfold bLaeGOptTotalWork
  dsimp only
  change (if _ then _ else _) ≤ 120000 * (K * H + X + iota + 100)
  split_ifs with htriv
  · have htr : bLaePrePlayOps K H S A delta + K * H + H * S ≤
        (12001 * X + 3 * iota + 25) + K * H + X :=
      Nat.add_le_add (Nat.add_le_add_right hpre_X (K * H)) hHS_X
    refine le_trans htr ?_
    generalize X = x; generalize K * H = kh; generalize iota = io; omega
  · push_neg at htriv
    set epochs := buildEpochs K H S A
    have hsum : epochs.sum = K := buildEpochs_sum hH
    have hentries_ops : ∀ m, m ≤ M - 1 →
        (runEpochEntries hH hA s1 r hr0 hr1 delta τ m).ops ≤
        m * (100000 * (H ^ 4 * S ^ 4 * A ^ 4 * LK + H * S ^ 2 * A * LTN)) +
          epochStart epochs m * H := by
      intro m
      induction m with
      | zero => intro _; simp [runEpochEntries, epochStart]
      | succ m' ih =>
        intro hm
        have hm_lt : m' + 1 < epochs.length := by dsimp only [M, epochs] at hm ⊢; omega
        have hm_lt' : m' + 1 < (buildEpochs K H S A).length := hm_lt
        simp only [runEpochEntries, dif_pos hm_lt']
        have hprev := ih (by omega)
        have h41_42 := (hL1.2.2.2.2.1 htriv).2.2.1 m' hm_lt
        have hLA_pos : 0 < phaseAStageLen H (epochLen epochs m') := by
          have h41 : 41 ≤ phaseABlockLen H S A (epochLen epochs m') := h41_42.2.2.2.1
          unfold phaseABlockLen at h41
          by_contra hz
          have h0 : phaseAStageLen H (epochLen epochs m') = 0 := by omega
          rw [h0, Nat.zero_div] at h41; omega
        have hLB_pos : 0 < phaseBLen H (epochLen epochs m') := by
          have h42 : 42 ≤ phaseBBlockLen H S A (epochLen epochs m') := h41_42.2.2.2.2
          unfold phaseBBlockLen at h42
          by_contra hz
          have h0 : phaseBLen H (epochLen epochs m') = 0 := by omega
          rw [h0, Nat.zero_div] at h42; omega
        set prev := runEpochEntries hH hA s1 r hr0 hr1 delta τ m'
        have hbound_m' : epochStart epochs m' + epochLen epochs m' ≤ K := by
          have := epochStart_add_len_le_sum epochs m' (by omega); omega
        have hstep : (runExploreEpoch hH s1 r hr0 hr1 τ prev.As prev.hAs
            (epochStart epochs m') (epochLen epochs m') iota (bLaeTN K H S A delta) hbound_m').ops ≤
            100000 * (H ^ 4 * S ^ 4 * A ^ 4 * LK + H * S ^ 2 * A * LTN) + epochLen epochs m' * H :=
          bLae_exploreEpoch_ops_bound hK hH hS hA s1 r hr0 hr1 hdelta0 hdelta1 τ
            prev.As prev.hAs (epochStart epochs m') (epochLen epochs m') hbound_m' hLA_pos hLB_pos
        have hepsucc : epochStart epochs (m' + 1) = epochStart epochs m' + epochLen epochs m' :=
          epochStart_succ epochs m' (by omega)
        rw [hepsucc, add_mul, one_mul, add_mul]
        have hsum_add := Nat.add_le_add hprev hstep
        refine le_trans hsum_add ?_
        generalize m' * (100000 * (H ^ 4 * S ^ 4 * A ^ 4 * LK + H * S ^ 2 * A * LTN)) = a
        generalize 100000 * (H ^ 4 * S ^ 4 * A ^ 4 * LK + H * S ^ 2 * A * LTN) = b
        generalize epochStart epochs m' * H = c
        generalize epochLen epochs m' * H = d
        omega
    have hlast := hentries_ops (M - 1) (le_refl _)
    have hM1_le : M - 1 ≤ LlogK := by omega
    have htot_ep : epochStart epochs (M - 1) + epochLen epochs (M - 1) = K := by
      have hM1 : 1 ≤ M := hL1.2.1
      have h1 : epochStart epochs ((M - 1) + 1) = epochStart epochs (M - 1) + epochLen epochs (M - 1) :=
        epochStart_succ epochs (M - 1) (by dsimp only [M, epochs] at hM1 ⊢; omega)
      have h2 : (M - 1) + 1 = epochs.length := by dsimp only [M, epochs] at hM1 ⊢; omega
      rw [h2] at h1
      have h3 : epochStart epochs epochs.length = K := by
        unfold epochStart; rw [List.take_length, hsum]
      rw [h3] at h1
      exact h1.symm
    have hKH_eq : epochStart epochs (M - 1) * H + epochLen epochs (M - 1) * H = K * H := by
      rw [← add_mul, htot_ep]
    have hmul_M : (M - 1) * (100000 * (H ^ 4 * S ^ 4 * A ^ 4 * LK + H * S ^ 2 * A * LTN)) ≤
        100000 * X := by
      have h1 := Nat.mul_le_mul_right (100000 * (H ^ 4 * S ^ 4 * A ^ 4 * LK + H * S ^ 2 * A * LTN)) hM1_le
      have hr : LlogK * (100000 * (H ^ 4 * S ^ 4 * A ^ 4 * LK + H * S ^ 2 * A * LTN)) = 100000 * X := by
        dsimp only [X]; rw [← mul_assoc, mul_comm LlogK 100000, mul_assoc]
      omega
    have hlast2 : (runEpochEntries hH hA s1 r hr0 hr1 delta τ (M - 1)).ops ≤
        100000 * X + epochStart epochs (M - 1) * H :=
      le_trans hlast (Nat.add_le_add_right hmul_M _)
    have hnt_comb : bLaePrePlayOps K H S A delta +
        (runEpochEntries hH hA s1 r hr0 hr1 delta τ (M - 1)).ops +
        epochLen epochs (M - 1) * H + H * S ≤
        (12001 * X + 3 * iota + 25) + (100000 * X + epochStart epochs (M - 1) * H) +
        epochLen epochs (M - 1) * H + X :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hpre_X hlast2) _) hHS_X
    refine le_trans hnt_comb ?_
    have hrew : (12001 * X + 3 * iota + 25) + (100000 * X + epochStart epochs (M - 1) * H) +
        epochLen epochs (M - 1) * H + X =
        112002 * X + (epochStart epochs (M - 1) * H + epochLen epochs (M - 1) * H) + 3 * iota + 25 := by
      generalize X = x; generalize iota = io
      generalize epochStart epochs (M - 1) * H = e1; generalize epochLen epochs (M - 1) * H = e2
      omega
    rw [hrew, hKH_eq]
    generalize X = x; generalize K * H = kh; generalize iota = io; omega

-- ############################################################################
-- Module: S08_Main
-- ############################################################################

-- ============================================================================
-- Section 1: Tape Group Partition & Lemma 5 (Good-Event Probability >= 1 - delta)
-- ============================================================================

-- Helper: list sum over Fin l.length.
private lemma sum_fin_list_s08 {α : Type*} (l : List α) (g : α → ℝ) :
    (∑ i : Fin l.length, g l[i.val]) = (l.map g).sum := by
  induction l with
  | nil =>
    change (∑ i : Fin 0, g ([][i.val])) = 0
    exact Fin.sum_univ_zero _
  | cons x xs ih =>
    let f : Fin (xs.length + 1) → ℝ := fun i => g ((x :: xs)[i.val])
    change (∑ i : Fin (xs.length + 1), f i) = (List.map g (x :: xs)).sum
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    exact congrArg (g x + ·) ih

-- Helper: convert sum over rounded schedule indices using raw weights into map-sum over raw list.
private lemma sum_rounded_eq_map_sum {α : Type*}
    (rnd : List (α × ℕ)) (raw : List (α × ℝ)) (hlen : rnd.length = raw.length)
    (hpol : ∀ (i : ℕ) (hi : i < raw.length) (hi' : i < rnd.length), rnd[i].1 = raw[i].1)
    (f : α → ℝ) :
    (∑ i : Fin rnd.length,
      ((raw.map Prod.snd)[i.val]'(by rw [List.length_map]; omega)) * f rnd[i.val].1) =
    (raw.map (fun e => e.2 * f e.1)).sum := by
  refine Eq.trans ?_ (sum_fin_list_s08 raw (fun e => e.2 * f e.1))
  refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun i _ => ?_
  have hi_raw : i.val < raw.length := by omega
  have h1 := hpol i.val hi_raw i.isLt
  simp only [List.getElem_map, finCongr_apply]
  change raw[i.val].2 * f rnd[i.val].1 = raw[i.val].2 * f raw[i.val].1
  rw [h1]

-- Helper: rewrite schedule sum along list equality without generalize/whnf.
private lemma sum_sched_congr {α : Type*} {l1 l2 : List (α × ℕ)} (h : l1 = l2) (f : α × ℕ → ℝ) :
    (∑ i : Fin l1.length, f l1[i.val]) = ∑ i : Fin l2.length, f l2[i.val] := by
  subst h; rfl

-- Schedule arithmetic helpers for nontrivial exploration epochs.
lemma explore_epoch_LA_pos {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K) {m : ℕ}
    (hm : m + 1 < (buildEpochs K H S A).length) :
    let Km := epochLen (buildEpochs K H S A) m
    0 < phaseAStageLen H Km ∧ 2 * B_A_stage S A ≤ phaseAStageLen H Km := by
  intro Km
  have hL1 := lemma1_schedule_guarantees hK hH hS hA
  have h41 : 41 ≤ phaseABlockLen H S A Km := ((hL1.2.2.2.2.1 hnt).2.2.1 m hm).2.2.2.1
  unfold phaseABlockLen at h41
  have hBA_pos : 0 < B_A_stage S A := by unfold B_A_stage; positivity
  have hmul := Nat.mul_div_le (phaseAStageLen H Km) (B_A_stage S A)
  have h2 : 2 * B_A_stage S A ≤ phaseAStageLen H Km := by nlinarith
  exact ⟨by omega, h2⟩

lemma explore_epoch_LB_pos {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K) {m : ℕ}
    (hm : m + 1 < (buildEpochs K H S A).length) :
    let Km := epochLen (buildEpochs K H S A) m
    0 < phaseBLen H Km ∧ 2 * B_B H S A ≤ phaseBLen H Km := by
  intro Km
  have hL1 := lemma1_schedule_guarantees hK hH hS hA
  have h42 : 42 ≤ phaseBBlockLen H S A Km := ((hL1.2.2.2.2.1 hnt).2.2.1 m hm).2.2.2.2
  unfold phaseBBlockLen at h42
  have hBB_pos : 0 < B_B H S A := by unfold B_B; positivity
  have hmul := Nat.mul_div_le (phaseBLen H Km) (B_B H S A)
  have h2 : 2 * B_B H S A ≤ phaseBLen H Km := by nlinarith
  exact ⟨by omega, h2⟩

lemma explore_epoch_phaseA_le_K {K H S A : ℕ} (hH : 2 ≤ H) {m : ℕ}
    (hm : m + 1 < (buildEpochs K H S A).length) (h : Fin (H - 1)) :
    let epochs := buildEpochs K H S A
    let Km := epochLen epochs m
    let LA := phaseAStageLen H Km
    epochStart epochs m + h.val * LA + LA ≤ K := by
  intro epochs Km LA
  have hsum : epochs.sum = K := buildEpochs_sum hH
  have hbound : epochStart epochs m + Km ≤ K := by
    have := epochStart_add_len_le_sum epochs m (by dsimp only [epochs]; omega)
    omega
  have hA_le_Km : (H - 1) * LA ≤ Km := by
    dsimp only [LA, phaseAStageLen]
    have := Nat.mul_div_le Km (2 * (H - 1)); nlinarith
  have h1 : (h.val + 1) * LA ≤ (H - 1) * LA := Nat.mul_le_mul_right LA h.isLt
  have h2 : h.val * LA + LA = (h.val + 1) * LA := by ring
  omega

lemma explore_epoch_phaseB_le_K {K H S A : ℕ} (hH : 2 ≤ H) {m : ℕ}
    (hm : m + 1 < (buildEpochs K H S A).length) :
    let epochs := buildEpochs K H S A
    let Km := epochLen epochs m
    epochStart epochs m + phaseATotalLen H Km + phaseBLen H Km ≤ K := by
  intro epochs Km
  have hsum : epochs.sum = K := buildEpochs_sum hH
  have hbound : epochStart epochs m + Km ≤ K := by
    have := epochStart_add_len_le_sum epochs m (by dsimp only [epochs]; omega)
    omega
  have hA_le_Km : phaseATotalLen H Km ≤ Km := by
    unfold phaseATotalLen phaseAStageLen
    have := Nat.mul_div_le Km (2 * (H - 1)); nlinarith
  unfold phaseBLen
  omega

lemma explore_epochs_count_le_K {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K) :
    (buildEpochs K H S A).length - 1 ≤ K := by
  set epochs := buildEpochs K H S A
  have hsum : epochs.sum = K := buildEpochs_sum hH
  have hL1 := lemma1_schedule_guarantees hK hH hS hA
  have hK1_ge : 2048 ≤ R0Low K H S A / H := (lemma1_2a hK hH hS hA hnt).2.2.2.2.1
  have hstep : ∀ t, t ≤ epochs.length - 1 → t ≤ epochStart epochs t := by
    intro t
    induction t with
    | zero => intro _; simp [epochStart]
    | succ t' ih =>
      intro ht
      have ht' : t' + 1 < epochs.length := by
        have hM1 : 1 ≤ epochs.length := hL1.2.1
        omega
      have hlen_ge : 1 ≤ epochLen epochs t' := by
        have hkm := ((hL1.2.2.2.2.1 hnt).2.2.1 t' ht').1
        dsimp only [epochLen, epochs] at hkm ⊢; omega
      have hprev := ih (by omega)
      rw [epochStart_succ epochs t' (by omega)]
      omega
  have h1 := hstep (epochs.length - 1) (le_refl _)
  have h2 := epochStart_le_sum epochs (epochs.length - 1)
  omega

-- Helper: m * H + r < M * H + 1 whenever m + 1 < M and r < H.
private lemma group_idx_lt {m M H r : ℕ} (hm : m + 1 < M) (hr : r < H) :
    m * H + r < M * H + 1 := by
  have h1 : (m + 1) * H ≤ M * H := Nat.mul_le_mul_right H (by omega)
  have h2 : m * H + H = (m + 1) * H := by ring
  omega

-- Disjoint tape-group assignment:
-- Phase A stage (m, h) -> m * H + h
-- Phase B epoch m -> m * H + (H - 1)
-- Final exploitation epoch -> M_ep * H
def bLaeGroupOf (K H S A : ℕ) (hH : 2 ≤ H) (k : Fin K) :
    Fin ((buildEpochs K H S A).length * H + 1) :=
  let epochs := buildEpochs K H S A
  let m := findEpoch epochs k.val
  if hm : m + 1 < (buildEpochs K H S A).length then
    let Km := epochLen epochs m
    let off := k.val - epochStart epochs m
    let LA := phaseAStageLen H Km
    if hoff : off < phaseATotalLen H Km then
      if hLA : LA = 0 then
        ⟨m * H + (H - 1), group_idx_lt hm (by omega)⟩
      else
        have hdiv : off / LA < H - 1 := by
          unfold phaseATotalLen at hoff
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have : (H - 1) * LA = LA * (H - 1) := mul_comm _ _
          dsimp only [LA] at this ⊢; omega
        ⟨m * H + off / LA, group_idx_lt hm (by omega)⟩
    else
      ⟨m * H + (H - 1), group_idx_lt hm (by omega)⟩
  else ⟨(buildEpochs K H S A).length * H, by omega⟩

-- Exact fiber characterization of Phase A group m * H + h.
lemma bLaeGroupOf_phaseA_iff {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K)
    {m : ℕ} (hm : m + 1 < (buildEpochs K H S A).length)
    (h : Fin (H - 1)) (k : Fin K) :
    let epochs := buildEpochs K H S A
    let Km := epochLen epochs m
    let LA := phaseAStageLen H Km
    let g : Fin ((buildEpochs K H S A).length * H + 1) :=
      ⟨m * H + h.val, group_idx_lt hm (by have := h.isLt; omega)⟩
    bLaeGroupOf K H S A hH k = g ↔
      epochStart epochs m + h.val * LA ≤ k.val ∧ k.val < epochStart epochs m + h.val * LA + LA := by
  intro epochs Km LA g
  have hsum : (buildEpochs K H S A).sum = K := buildEpochs_sum hH
  have hLA_pos : 0 < LA := (explore_epoch_LA_pos hK hH hS hA hnt hm).1
  have hA_le_Km : (H - 1) * LA ≤ Km := by
    dsimp only [LA, phaseAStageLen]; have := Nat.mul_div_le Km (2 * (H - 1)); nlinarith
  have hH_pos : 0 < H := by omega
  constructor
  · intro hgeq
    have hval : (bLaeGroupOf K H S A hH k).val = m * H + h.val := congrArg Fin.val hgeq
    unfold bLaeGroupOf at hval
    set mk := findEpoch (buildEpochs K H S A) k.val
    obtain ⟨hmk_lt, hmk_lo, hmk_hi⟩ := findEpoch_spec (buildEpochs K H S A) k.val (by rw [hsum]; exact k.isLt)
    have hmk_exp : mk + 1 < (buildEpochs K H S A).length := by
      by_contra hnot
      rw [dif_neg hnot] at hval
      dsimp only at hval
      have h1 : (m + 1) * H ≤ (buildEpochs K H S A).length * H := Nat.mul_le_mul_right H (by omega)
      have h2 : m * H + H = (m + 1) * H := by ring
      have h3 := h.isLt
      omega
    rw [dif_pos hmk_exp] at hval
    set Kmk := epochLen (buildEpochs K H S A) mk
    set off := k.val - epochStart (buildEpochs K H S A) mk
    set LAk := phaseAStageLen H Kmk
    have hLAk_pos : 0 < LAk := (explore_epoch_LA_pos hK hH hS hA hnt hmk_exp).1
    have hoff_A : off < phaseATotalLen H Kmk := by
      by_contra hnot
      rw [dif_neg hnot] at hval
      dsimp only at hval
      have hmod : (mk * H + (H - 1)) % H = (m * H + h.val) % H := congrArg (· % H) hval
      rw [mul_comm mk H, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
          mul_comm m H, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := h.isLt; omega)] at hmod
      have := h.isLt; omega
    rw [dif_pos hoff_A, dif_neg (by omega : LAk ≠ 0)] at hval
    have hval' : mk * H + off / LAk = m * H + h.val := hval
    have hdiv_lt : off / LAk < H - 1 := by
      unfold phaseATotalLen at hoff_A
      rw [Nat.div_lt_iff_lt_mul hLAk_pos]
      have : (H - 1) * LAk = LAk * (H - 1) := mul_comm _ _
      dsimp only [LAk] at this ⊢; omega
    have hq_eq : (mk * H + off / LAk) / H = (m * H + h.val) / H := congrArg (· / H) hval'
    rw [mul_comm mk H, Nat.mul_add_div hH_pos, Nat.div_eq_of_lt (by omega), add_zero,
        mul_comm m H, Nat.mul_add_div hH_pos, Nat.div_eq_of_lt (by have := h.isLt; omega), add_zero] at hq_eq
    have hr_eq : off / LAk = h.val := by rw [hq_eq] at hval'; omega
    have hLAk_eq : LAk = LA := by dsimp only [LAk, LA, Kmk, Km, epochs]; rw [hq_eq]
    have hst_eq : epochStart (buildEpochs K H S A) mk = epochStart epochs m := by
      dsimp only [epochs]; rw [hq_eq]
    have hdm := Nat.div_add_mod off LAk
    have hmod_lt : off % LAk < LA := by rw [← hLAk_eq]; exact Nat.mod_lt off hLAk_pos
    rw [hr_eq, hLAk_eq, mul_comm] at hdm
    have hk_eq : k.val = epochStart epochs m + off := by
      dsimp only [off]; rw [hst_eq] at hmk_lo ⊢; omega
    have hmod_eq : off % LAk = off % LA := by rw [hLAk_eq]
    omega
  · rintro ⟨hlo, hhi⟩
    have hoff_lt_A : h.val * LA + (k.val - (epochStart epochs m + h.val * LA)) < phaseATotalLen H Km := by
      unfold phaseATotalLen
      have h1 : (h.val + 1) * LA ≤ (H - 1) * LA := Nat.mul_le_mul_right LA h.isLt
      have h2 : h.val * LA + LA = (h.val + 1) * LA := by ring
      have h3 : k.val - (epochStart epochs m + h.val * LA) < LA := by omega
      change h.val * LA + (k.val - (epochStart epochs m + h.val * LA)) < (H - 1) * LA
      omega
    have hlt_ep : k.val < epochStart epochs m + Km := by
      have h1 : phaseATotalLen H Km = (H - 1) * LA := rfl
      omega
    have hfind : findEpoch (buildEpochs K H S A) k.val = m :=
      findEpoch_unique (buildEpochs K H S A) (by omega)
        (by dsimp only [epochs] at hlo; omega)
        (by dsimp only [epochs, Km] at hlt_ep; exact hlt_ep)
    apply Fin.ext
    unfold bLaeGroupOf
    dsimp only [g]
    have hoff_A' : k.val - epochStart (buildEpochs K H S A) m <
        phaseATotalLen H (epochLen (buildEpochs K H S A) m) := by
      have : k.val - epochStart epochs m = h.val * LA + (k.val - (epochStart epochs m + h.val * LA)) := by omega
      change k.val - epochStart epochs m < phaseATotalLen H Km
      omega
    have hLA_ne' : phaseAStageLen H (epochLen (buildEpochs K H S A) m) ≠ 0 := by
      change LA ≠ 0; omega
    simp only [hfind, dif_pos hm, dif_pos hoff_A', dif_neg hLA_ne']
    have hr_lt : k.val - (epochStart epochs m + h.val * LA) < LA := by omega
    have hoff_eq : k.val - epochStart (buildEpochs K H S A) m =
        LA * h.val + (k.val - (epochStart epochs m + h.val * LA)) := by
      have : LA * h.val = h.val * LA := mul_comm _ _
      change k.val - epochStart epochs m = LA * h.val + (k.val - (epochStart epochs m + h.val * LA))
      omega
    have hdiv_eq : (k.val - epochStart (buildEpochs K H S A) m) /
        phaseAStageLen H (epochLen (buildEpochs K H S A) m) = h.val := by
      change (k.val - epochStart (buildEpochs K H S A) m) / LA = h.val
      rw [hoff_eq, Nat.mul_add_div hLA_pos, Nat.div_eq_of_lt hr_lt, add_zero]
    rw [hdiv_eq]

-- Exact fiber characterization of Phase B group m * H + (H - 1).
lemma bLaeGroupOf_phaseB_iff {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hnt : R0Low K H S A + 2 < H * K)
    {m : ℕ} (hm : m + 1 < (buildEpochs K H S A).length) (k : Fin K) :
    let epochs := buildEpochs K H S A
    let Km := epochLen epochs m
    let g : Fin ((buildEpochs K H S A).length * H + 1) :=
      ⟨m * H + (H - 1), group_idx_lt hm (by omega)⟩
    bLaeGroupOf K H S A hH k = g ↔
      epochStart epochs m + phaseATotalLen H Km ≤ k.val ∧ k.val < epochStart epochs m + Km := by
  intro epochs Km g
  have hsum : (buildEpochs K H S A).sum = K := buildEpochs_sum hH
  have hH_pos : 0 < H := by omega
  constructor
  · intro hgeq
    have hval : (bLaeGroupOf K H S A hH k).val = m * H + (H - 1) := congrArg Fin.val hgeq
    unfold bLaeGroupOf at hval
    set mk := findEpoch (buildEpochs K H S A) k.val
    obtain ⟨hmk_lt, hmk_lo, hmk_hi⟩ := findEpoch_spec (buildEpochs K H S A) k.val (by rw [hsum]; exact k.isLt)
    have hmk_exp : mk + 1 < (buildEpochs K H S A).length := by
      by_contra hnot
      rw [dif_neg hnot] at hval
      dsimp only at hval
      have h1 : (m + 1) * H ≤ (buildEpochs K H S A).length * H := Nat.mul_le_mul_right H (by omega)
      have h2 : m * H + H = (m + 1) * H := by ring
      omega
    rw [dif_pos hmk_exp] at hval
    set Kmk := epochLen (buildEpochs K H S A) mk
    set off := k.val - epochStart (buildEpochs K H S A) mk
    set LAk := phaseAStageLen H Kmk
    have hLAk_pos : 0 < LAk := (explore_epoch_LA_pos hK hH hS hA hnt hmk_exp).1
    have hnotA : ¬ (off < phaseATotalLen H Kmk) := by
      intro hoff_A
      rw [dif_pos hoff_A, dif_neg (by omega : LAk ≠ 0)] at hval
      have hval' : mk * H + off / LAk = m * H + (H - 1) := hval
      have hdiv_lt : off / LAk < H - 1 := by
        unfold phaseATotalLen at hoff_A
        rw [Nat.div_lt_iff_lt_mul hLAk_pos]
        have : (H - 1) * LAk = LAk * (H - 1) := mul_comm _ _
        dsimp only [LAk] at this ⊢; omega
      have hmod : (mk * H + off / LAk) % H = (m * H + (H - 1)) % H := congrArg (· % H) hval'
      rw [mul_comm mk H, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
          mul_comm m H, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    rw [dif_neg hnotA] at hval
    have hval' : mk * H + (H - 1) = m * H + (H - 1) := hval
    have hq_eq : (mk * H + (H - 1)) / H = (m * H + (H - 1)) / H := congrArg (· / H) hval'
    rw [mul_comm mk H, Nat.mul_add_div hH_pos, Nat.div_eq_of_lt (by omega), add_zero,
        mul_comm m H, Nat.mul_add_div hH_pos, Nat.div_eq_of_lt (by omega), add_zero] at hq_eq
    have hst_eq : epochStart (buildEpochs K H S A) mk = epochStart epochs m := by
      dsimp only [epochs]; rw [hq_eq]
    have hKm_eq : Kmk = Km := by dsimp only [Kmk, Km, epochs]; rw [hq_eq]
    have hlo' : epochStart epochs m ≤ k.val := by rw [← hst_eq]; exact hmk_lo
    have hhi' : k.val < epochStart epochs m + Km := by rw [← hst_eq, ← hKm_eq]; exact hmk_hi
    have hnotA' : ¬ (k.val - epochStart epochs m < phaseATotalLen H Km) := by
      rw [← hst_eq, ← hKm_eq]; exact hnotA
    omega
  · rintro ⟨hlo, hhi⟩
    have hfind : findEpoch (buildEpochs K H S A) k.val = m :=
      findEpoch_unique (buildEpochs K H S A) (by omega)
        (by dsimp only [epochs] at hlo; omega)
        (by dsimp only [epochs, Km] at hhi; exact hhi)
    apply Fin.ext
    unfold bLaeGroupOf
    dsimp only [g]
    have hnotA' : ¬ (k.val - epochStart (buildEpochs K H S A) m <
        phaseATotalLen H (epochLen (buildEpochs K H S A) m)) := by
      change ¬ (k.val - epochStart epochs m < phaseATotalLen H Km); omega
    simp only [hfind, dif_pos hm, dif_neg hnotA']

-- Good count event E_count on TrajSpace K H S (Phase A & Phase B Chernoff bounds).
def goodCountEvent {K H S A : ℕ} (hH : 2 ≤ H) (hA : 2 ≤ A)
    (M : MDP H S A) (delta : ℝ) (τ : TrajSpace K H S) : Prop :=
  let epochs := buildEpochs K H S A
  let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
  let iota : ℝ := (bLaeIota K H S A delta : ℝ)
  (∀ (m : Fin ((buildEpochs K H S A).length - 1)) (h : Fin (H - 1)) (s : Fin S) (a : Fin A),
    let Km := epochLen epochs m.val
    let LA := phaseAStageLen H Km
    let k0 := epochStart epochs m.val + h.val * LA
    have hklen : k0 + LA ≤ K := explore_epoch_phaseA_le_K hH (by have := m.isLt; omega) h
    let mu : ℝ := ∑ j : Fin LA,
      occSA M.s1 M.P (fullKnownSet H S A) (L.policyAt τ ⟨k0 + j.val, by omega⟩) ⟨h.val, by omega⟩ s a
    let N : ℝ := ∑ j : Fin LA,
      if epState M.s1 (τ ⟨k0 + j.val, by omega⟩) ⟨h.val, by omega⟩ = s ∧
         L.policyAt τ ⟨k0 + j.val, by omega⟩ ⟨h.val, by omega⟩ s = a then 1 else 0
    8 * iota ≤ mu → mu / 2 ≤ N) ∧
  (∀ (m : Fin ((buildEpochs K H S A).length - 1)) (t : Fin (H - 1)) (s : Fin S) (a : Fin A),
    let Km := epochLen epochs m.val
    let LB := phaseBLen H Km
    let k0 := epochStart epochs m.val + phaseATotalLen H Km
    have hklen : k0 + LB ≤ K := explore_epoch_phaseB_le_K hH (by have := m.isLt; omega)
    let mu : ℝ := ∑ j : Fin LB,
      occSA M.s1 M.P (fullKnownSet H S A) (L.policyAt τ ⟨k0 + j.val, by omega⟩) ⟨t.val, by omega⟩ s a
    let N : ℝ := ∑ j : Fin LB,
      if epState M.s1 (τ ⟨k0 + j.val, by omega⟩) ⟨t.val, by omega⟩ = s ∧
         L.policyAt τ ⟨k0 + j.val, by omega⟩ ⟨t.val, by omega⟩ s = a then 1 else 0
    8 * iota ≤ mu → mu / 2 ≤ N)

-- Good transition event E_trans on independent-tape space (tight Phase A + Phase B indexing).
def goodTransEvent {K H S A : ℕ} (hH : 2 ≤ H) (M : MDP H S A) (delta : ℝ)
    (ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K) : Prop :=
  let iota : ℝ := (bLaeIota K H S A delta : ℝ)
  (∀ (m : Fin ((buildEpochs K H S A).length - 1)) (t : Fin (H - 1)) (s : Fin S) (a : Fin A) (s' : Fin S) (nIdx : Fin K),
    let gA : Fin ((buildEpochs K H S A).length * H + 1) :=
      ⟨m.val * H + t.val, group_idx_lt (by have := m.isLt; omega) (by have := t.isLt; omega)⟩
    tapeTransGood M iota ω gA t s a s' (nIdx.val + 1)) ∧
  (∀ (m : Fin ((buildEpochs K H S A).length - 1)) (t : Fin (H - 1)) (s : Fin S) (a : Fin A) (s' : Fin S) (nIdx : Fin K),
    let gB : Fin ((buildEpochs K H S A).length * H + 1) :=
      ⟨m.val * H + (H - 1), group_idx_lt (by have := m.isLt; omega) (by omega)⟩
    tapeTransGood M iota ω gB t s a s' (nIdx.val + 1))

-- Combined good event E on TapeSpace!
def goodEventTape {K H S A : ℕ} (hH : 2 ≤ H) (hA : 2 ≤ A)
    (M : MDP H S A) (delta : ℝ)
    (ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K) : Prop :=
  let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
  goodCountEvent hH hA M delta (rolloutTape M.s1 L (bLaeGroupOf K H S A hH) ω) ∧
  goodTransEvent hH M delta ω

-- Lemma 5 Helper A: Count failure probability bound on TapeSpace.
private lemma lemma5_count_fail {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (M : MDP H S A) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hnt : R0Low K H S A + 2 < H * K)
    [DecidablePred (fun ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K =>
      ¬ goodCountEvent hH hA M delta
        (rolloutTape M.s1 (bLaeGOptLearner hH hA M.s1 M.r M.r_nonneg M.r_le_one delta)
          (bLaeGroupOf K H S A hH) ω))] :
    let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
    let iota : ℝ := (bLaeIota K H S A delta : ℝ)
    ∑ ω ∈ Finset.univ.filter (fun ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K =>
        ¬ goodCountEvent hH hA M delta (rolloutTape M.s1 L (bLaeGroupOf K H S A hH) ω)),
      tapeProb M ω ≤
    2 * (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) * ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) *
      Real.exp (-iota) := by
  classical
  intro L iota
  have hiota1 : 1 ≤ bLaeIota K H S A delta := (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).2.1
  have hiota_pos : 0 < iota := by dsimp only [iota]; exact_mod_cast (by omega : 0 < bLaeIota K H S A delta)
  let CIdx := Fin ((buildEpochs K H S A).length - 1) × Fin (H - 1) × Fin S × Fin A
  let badA : CIdx → TrajSpace K H S → Prop := fun ⟨m, h, s, a⟩ τ =>
    let LA := phaseAStageLen H (epochLen (buildEpochs K H S A) m.val)
    let k0 := epochStart (buildEpochs K H S A) m.val + h.val * LA
    have hklen : k0 + LA ≤ K := explore_epoch_phaseA_le_K hH (by have := m.isLt; omega) h
    let mu : ℝ := ∑ j : Fin LA,
      occSA M.s1 M.P (fullKnownSet H S A) (L.policyAt τ ⟨k0 + j.val, by omega⟩) ⟨h.val, by omega⟩ s a
    let N : ℝ := ∑ j : Fin LA,
      if epState M.s1 (τ ⟨k0 + j.val, by omega⟩) ⟨h.val, by omega⟩ = s ∧
         L.policyAt τ ⟨k0 + j.val, by omega⟩ ⟨h.val, by omega⟩ s = a then 1 else 0
    8 * iota ≤ mu ∧ N < mu / 2
  let badB : CIdx → TrajSpace K H S → Prop := fun ⟨m, t, s, a⟩ τ =>
    let LB := phaseBLen H (epochLen (buildEpochs K H S A) m.val)
    let k0 := epochStart (buildEpochs K H S A) m.val + phaseATotalLen H (epochLen (buildEpochs K H S A) m.val)
    have hklen : k0 + LB ≤ K := explore_epoch_phaseB_le_K hH (by have := m.isLt; omega)
    let mu : ℝ := ∑ j : Fin LB,
      occSA M.s1 M.P (fullKnownSet H S A) (L.policyAt τ ⟨k0 + j.val, by omega⟩) ⟨t.val, by omega⟩ s a
    let N : ℝ := ∑ j : Fin LB,
      if epState M.s1 (τ ⟨k0 + j.val, by omega⟩) ⟨t.val, by omega⟩ = s ∧
         L.policyAt τ ⟨k0 + j.val, by omega⟩ ⟨t.val, by omega⟩ s = a then 1 else 0
    8 * iota ≤ mu ∧ N < mu / 2
  have hA_le : ∑ τ ∈ Finset.univ.filter (fun τ => ∃ idx ∈ (Finset.univ : Finset CIdx), badA idx τ),
      trajProb M L τ ≤
      (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) * ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) * Real.exp (-iota) := by
    refine le_trans (finset_union_bound (trajProb M L) (trajProb_nonneg M L) Finset.univ badA) ?_
    have hpt : ∀ idx : CIdx, ∑ τ ∈ Finset.univ.filter (badA idx), trajProb M L τ ≤ Real.exp (-iota) := by
      rintro ⟨m, h, s, a⟩
      have hm_exp : m.val + 1 < (buildEpochs K H S A).length := by have := m.isLt; omega
      have hfix := bLaeGOptLearner_phaseA_fixed hK hH hS hA M.s1 M.r M.r_nonneg M.r_le_one delta hnt
        m.val hm_exp ⟨h.val, by omega⟩ (by dsimp only; have := h.isLt; omega)
      dsimp only at hfix
      exact trajProb_block_chernoff (by omega) M L
        (epochStart (buildEpochs K H S A) m.val + h.val * phaseAStageLen H (epochLen (buildEpochs K H S A) m.val))
        (phaseAStageLen H (epochLen (buildEpochs K H S A) m.val))
        (explore_epoch_phaseA_le_K hH hm_exp h) hfix ⟨h.val, by omega⟩ s a hiota_pos
    calc _ ≤ ∑ _idx : CIdx, Real.exp (-iota) := Finset.sum_le_sum fun idx _ => hpt idx
      _ = ((Fintype.card CIdx : ℕ) : ℝ) * Real.exp (-iota) := by simp [nsmul_eq_mul]
      _ = _ := by dsimp only [CIdx]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hB_le : ∑ τ ∈ Finset.univ.filter (fun τ => ∃ idx ∈ (Finset.univ : Finset CIdx), badB idx τ),
      trajProb M L τ ≤
      (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) * ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) * Real.exp (-iota) := by
    refine le_trans (finset_union_bound (trajProb M L) (trajProb_nonneg M L) Finset.univ badB) ?_
    have hpt : ∀ idx : CIdx, ∑ τ ∈ Finset.univ.filter (badB idx), trajProb M L τ ≤ Real.exp (-iota) := by
      rintro ⟨m, t, s, a⟩
      have hm_exp : m.val + 1 < (buildEpochs K H S A).length := by have := m.isLt; omega
      have hfix := bLaeGOptLearner_phaseB_fixed hH hA M.s1 M.r M.r_nonneg M.r_le_one delta hnt m.val hm_exp
      dsimp only at hfix
      exact trajProb_block_chernoff (by omega) M L
        (epochStart (buildEpochs K H S A) m.val + phaseATotalLen H (epochLen (buildEpochs K H S A) m.val))
        (phaseBLen H (epochLen (buildEpochs K H S A) m.val))
        (explore_epoch_phaseB_le_K hH hm_exp) hfix ⟨t.val, by omega⟩ s a hiota_pos
    calc _ ≤ ∑ _idx : CIdx, Real.exp (-iota) := Finset.sum_le_sum fun idx _ => hpt idx
      _ = ((Fintype.card CIdx : ℕ) : ℝ) * Real.exp (-iota) := by simp [nsmul_eq_mul]
      _ = _ := by dsimp only [CIdx]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hdec : ∑ ω ∈ Finset.univ.filter (fun ω =>
        ¬ goodCountEvent hH hA M delta (rolloutTape M.s1 L (bLaeGroupOf K H S A hH) ω)), tapeProb M ω =
      ∑ τ ∈ Finset.univ.filter (fun τ => ¬ goodCountEvent hH hA M delta τ), trajProb M L τ := by
    convert tapeProb_event_eq_trajProb M L (bLaeGroupOf K H S A hH) (fun τ => ¬ goodCountEvent hH hA M delta τ)
  rw [hdec]
  have hsub : Finset.univ.filter (fun τ => ¬ goodCountEvent hH hA M delta τ) ⊆
      Finset.univ.filter (fun τ => ∃ idx ∈ (Finset.univ : Finset CIdx), badA idx τ) ∪
      Finset.univ.filter (fun τ => ∃ idx ∈ (Finset.univ : Finset CIdx), badB idx τ) := by
    intro τ hτ
    have hneg := (Finset.mem_filter.mp hτ).2
    rw [Finset.mem_union]
    by_contra hboth
    rw [not_or] at hboth
    apply hneg
    refine ⟨fun m h s a hmu => ?_, fun m t s a hmu => ?_⟩
    · by_contra hlt; push_neg at hlt
      exact hboth.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, ⟨(m, h, s, a), Finset.mem_univ _, hmu, hlt⟩⟩)
    · by_contra hlt; push_neg at hlt
      exact hboth.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, ⟨(m, t, s, a), Finset.mem_univ _, hmu, hlt⟩⟩)
  calc ∑ τ ∈ Finset.univ.filter (fun τ => ¬ goodCountEvent hH hA M delta τ), trajProb M L τ
      ≤ ∑ τ ∈ Finset.univ.filter (fun τ => ∃ idx ∈ (Finset.univ : Finset CIdx), badA idx τ) ∪
            Finset.univ.filter (fun τ => ∃ idx ∈ (Finset.univ : Finset CIdx), badB idx τ),
          trajProb M L τ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun τ _ _ => trajProb_nonneg M L τ)
    _ ≤ (∑ τ ∈ Finset.univ.filter (fun τ => ∃ idx ∈ (Finset.univ : Finset CIdx), badA idx τ), trajProb M L τ) +
        (∑ τ ∈ Finset.univ.filter (fun τ => ∃ idx ∈ (Finset.univ : Finset CIdx), badB idx τ), trajProb M L τ) := by
        rw [← Finset.sum_union_inter]
        have : 0 ≤ ∑ τ ∈ Finset.univ.filter (fun τ => ∃ idx ∈ (Finset.univ : Finset CIdx), badA idx τ) ∩
            Finset.univ.filter (fun τ => ∃ idx ∈ (Finset.univ : Finset CIdx), badB idx τ),
            trajProb M L τ := Finset.sum_nonneg fun τ _ => trajProb_nonneg M L τ
        linarith
    _ ≤ _ := by linarith only [hA_le, hB_le]

-- Lemma 5 Helper B: Transition failure probability bound on TapeSpace.
private lemma lemma5_trans_fail {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (M : MDP H S A) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    [DecidablePred (fun ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K =>
      ¬ goodTransEvent hH M delta ω)] :
    let iota : ℝ := (bLaeIota K H S A delta : ℝ)
    ∑ ω ∈ Finset.univ.filter (fun ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K =>
        ¬ goodTransEvent hH M delta ω),
      tapeProb M ω ≤
    4 * (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) * ((H - 1 : ℕ) : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) *
      Real.exp (-iota) := by
  classical
  intro iota
  have hiota1 : 1 ≤ bLaeIota K H S A delta := (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).2.1
  have hiota_pos : 0 < iota := by dsimp only [iota]; exact_mod_cast (by omega : 0 < bLaeIota K H S A delta)
  let TransIdx := Fin ((buildEpochs K H S A).length - 1) × Fin (H - 1) × Fin S × Fin A × Fin S × Fin K
  let badTransA : TransIdx → TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K → Prop :=
    fun ⟨m, t, s, a, s', nIdx⟩ ω =>
      let gA : Fin ((buildEpochs K H S A).length * H + 1) :=
        ⟨m.val * H + t.val, group_idx_lt (by have := m.isLt; omega) (by have := t.isLt; omega)⟩
      ¬ tapeTransGood M iota ω gA t s a s' (nIdx.val + 1)
  let badTransB : TransIdx → TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K → Prop :=
    fun ⟨m, t, s, a, s', nIdx⟩ ω =>
      let gB : Fin ((buildEpochs K H S A).length * H + 1) :=
        ⟨m.val * H + (H - 1), group_idx_lt (by have := m.isLt; omega) (by omega)⟩
      ¬ tapeTransGood M iota ω gB t s a s' (nIdx.val + 1)
  have hbadTransA : ∑ ω ∈ Finset.univ.filter (fun ω => ∃ idx ∈ (Finset.univ : Finset TransIdx), badTransA idx ω),
      tapeProb M ω ≤
      2 * (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) * ((H - 1 : ℕ) : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) *
        Real.exp (-iota) := by
    refine le_trans (finset_union_bound (tapeProb M) (tapeProb_nonneg M) Finset.univ badTransA) ?_
    have hpt : ∀ idx : TransIdx,
        ∑ ω ∈ Finset.univ.filter (badTransA idx), tapeProb M ω ≤ 2 * Real.exp (-iota) := by
      rintro ⟨m, t, s, a, s', nIdx⟩
      exact tapeProb_slice_bernstein M _ t s a s' (nIdx.val + 1) (by omega) nIdx.isLt hiota_pos
    calc _ ≤ ∑ _idx : TransIdx, (2 * Real.exp (-iota)) := Finset.sum_le_sum fun idx _ => hpt idx
      _ = ((Fintype.card TransIdx : ℕ) : ℝ) * (2 * Real.exp (-iota)) := by simp [nsmul_eq_mul]
      _ = _ := by dsimp only [TransIdx]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hbadTransB : ∑ ω ∈ Finset.univ.filter (fun ω => ∃ idx ∈ (Finset.univ : Finset TransIdx), badTransB idx ω),
      tapeProb M ω ≤
      2 * (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) * ((H - 1 : ℕ) : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) *
        Real.exp (-iota) := by
    refine le_trans (finset_union_bound (tapeProb M) (tapeProb_nonneg M) Finset.univ badTransB) ?_
    have hpt : ∀ idx : TransIdx,
        ∑ ω ∈ Finset.univ.filter (badTransB idx), tapeProb M ω ≤ 2 * Real.exp (-iota) := by
      rintro ⟨m, t, s, a, s', nIdx⟩
      exact tapeProb_slice_bernstein M _ t s a s' (nIdx.val + 1) (by omega) nIdx.isLt hiota_pos
    calc _ ≤ ∑ _idx : TransIdx, (2 * Real.exp (-iota)) := Finset.sum_le_sum fun idx _ => hpt idx
      _ = ((Fintype.card TransIdx : ℕ) : ℝ) * (2 * Real.exp (-iota)) := by simp [nsmul_eq_mul]
      _ = _ := by dsimp only [TransIdx]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsub : Finset.univ.filter (fun ω => ¬ goodTransEvent hH M delta ω) ⊆
      Finset.univ.filter (fun ω => ∃ idx ∈ (Finset.univ : Finset TransIdx), badTransA idx ω) ∪
      Finset.univ.filter (fun ω => ∃ idx ∈ (Finset.univ : Finset TransIdx), badTransB idx ω) := by
    intro ω hω
    have hneg := (Finset.mem_filter.mp hω).2
    rw [Finset.mem_union]
    by_contra hboth
    rw [not_or] at hboth
    apply hneg
    refine ⟨fun m t s a s' nIdx => ?_, fun m t s a s' nIdx => ?_⟩
    · by_contra hbad
      exact hboth.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ⟨(m, t, s, a, s', nIdx), Finset.mem_univ _, hbad⟩⟩)
    · by_contra hbad
      exact hboth.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ⟨(m, t, s, a, s', nIdx), Finset.mem_univ _, hbad⟩⟩)
  calc ∑ ω ∈ Finset.univ.filter (fun ω => ¬ goodTransEvent hH M delta ω), tapeProb M ω
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ∃ idx ∈ (Finset.univ : Finset TransIdx), badTransA idx ω) ∪
            Finset.univ.filter (fun ω => ∃ idx ∈ (Finset.univ : Finset TransIdx), badTransB idx ω),
          tapeProb M ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => tapeProb_nonneg M ω)
    _ ≤ (∑ ω ∈ Finset.univ.filter (fun ω => ∃ idx ∈ (Finset.univ : Finset TransIdx), badTransA idx ω),
          tapeProb M ω) +
        (∑ ω ∈ Finset.univ.filter (fun ω => ∃ idx ∈ (Finset.univ : Finset TransIdx), badTransB idx ω),
          tapeProb M ω) := by
        rw [← Finset.sum_union_inter]
        have : 0 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ∃ idx ∈ (Finset.univ : Finset TransIdx), badTransA idx ω) ∩
            Finset.univ.filter (fun ω => ∃ idx ∈ (Finset.univ : Finset TransIdx), badTransB idx ω),
            tapeProb M ω := Finset.sum_nonneg fun ω _ => tapeProb_nonneg M ω
        linarith
    _ ≤ _ := by linarith only [hbadTransA, hbadTransB]

-- Lemma 5: Good event E holds with probability >= 1 - delta on TapeSpace!
theorem lemma5_good_event_prob {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (M : MDP H S A) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hnt : R0Low K H S A + 2 < H * K)
    [DecidablePred (goodEventTape (K := K) hH hA M delta)] :
    1 - delta ≤
    ∑ ω ∈ Finset.univ.filter (goodEventTape (K := K) hH hA M delta), tapeProb M ω := by
  classical
  let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
  let grp := bLaeGroupOf K H S A hH
  let iota : ℝ := (bLaeIota K H S A delta : ℝ)
  have hexp_delta : 12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 * Real.exp (-iota) ≤ delta :=
    (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).2.2.1
  have hsum_one : ∑ ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K, tapeProb M ω = 1 := by
    have h1 := tapeProb_event_eq_trajProb M L grp (fun _ => True)
    simp only [Finset.filter_true] at h1
    rw [h1]
    exact trajProb_sum_one (by omega) M L
  have hbadCount := lemma5_count_fail hK hH hS hA M hdelta0 hdelta1 hnt
  have hbadTrans := lemma5_trans_fail hK hH hS hA M hdelta0 hdelta1
  have hbadTotal : ∑ ω ∈ Finset.univ.filter (fun ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K =>
        ¬ goodEventTape (K := K) hH hA M delta ω), tapeProb M ω ≤ delta := by
    have hsub : Finset.univ.filter (fun ω => ¬ goodEventTape (K := K) hH hA M delta ω) ⊆
        Finset.univ.filter (fun ω => ¬ goodCountEvent hH hA M delta (rolloutTape M.s1 L grp ω)) ∪
        Finset.univ.filter (fun ω => ¬ goodTransEvent hH M delta ω) := by
      intro ω hω
      have hneg := (Finset.mem_filter.mp hω).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_contra hboth
      push_neg at hboth
      exact hneg ⟨hboth.1 (Finset.mem_univ ω), hboth.2 (Finset.mem_univ ω)⟩
    have hle_sum : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ goodEventTape (K := K) hH hA M delta ω), tapeProb M ω ≤
        (∑ ω ∈ Finset.univ.filter (fun ω => ¬ goodCountEvent hH hA M delta (rolloutTape M.s1 L grp ω)),
          tapeProb M ω) +
        (∑ ω ∈ Finset.univ.filter (fun ω => ¬ goodTransEvent (K := K) hH M delta ω), tapeProb M ω) := by
      calc _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ¬ goodCountEvent hH hA M delta (rolloutTape M.s1 L grp ω)) ∪
                Finset.univ.filter (fun ω => ¬ goodTransEvent (K := K) hH M delta ω), tapeProb M ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => tapeProb_nonneg M ω)
        _ ≤ _ := by
            rw [← Finset.sum_union_inter]
            have : 0 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ¬ goodCountEvent hH hA M delta (rolloutTape M.s1 L grp ω)) ∩
                Finset.univ.filter (fun ω => ¬ goodTransEvent (K := K) hH M delta ω), tapeProb M ω :=
              Finset.sum_nonneg fun ω _ => tapeProb_nonneg M ω
            linarith
    have hM1_K : (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast explore_epochs_count_le_K hK hH hS hA hnt
    have hHm1_H : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
    have hSK_ge1 : (1 : ℝ) ≤ (S : ℝ) * (K : ℝ) := by
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
      nlinarith only [hS1, hK1]
    have hprod_le : (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) * ((H - 1 : ℕ) : ℝ) ≤ (K : ℝ) * (H : ℝ) :=
      mul_le_mul hM1_K hHm1_H (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have htermA : 2 * (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) * ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) *
        Real.exp (-iota) ≤
        2 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 * Real.exp (-iota) := by
      have h1 := mul_le_mul_of_nonneg_right hprod_le (show 0 ≤ (S : ℝ) * (A : ℝ) by positivity)
      have h2 : (K : ℝ) * (H : ℝ) * ((S : ℝ) * (A : ℝ)) ≤ (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hSK_ge1 (show 0 ≤ (K : ℝ) * (H : ℝ) * ((S : ℝ) * (A : ℝ)) by positivity)
        linarith only [this, show (K : ℝ) * (H : ℝ) * ((S : ℝ) * (A : ℝ)) * ((S : ℝ) * (K : ℝ)) =
          (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 by ring]
      have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) (show 0 ≤ 2 * Real.exp (-iota) by positivity)
      linarith only [h3,
        show (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) * ((H - 1 : ℕ) : ℝ) * ((S : ℝ) * (A : ℝ)) * (2 * Real.exp (-iota)) =
          2 * (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) * ((H - 1 : ℕ) : ℝ) * (S : ℝ) * (A : ℝ) * Real.exp (-iota) by ring,
        show (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 * (2 * Real.exp (-iota)) =
          2 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 * Real.exp (-iota) by ring]
    have htermB : 4 * (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) * ((H - 1 : ℕ) : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) *
        Real.exp (-iota) ≤
        4 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 * Real.exp (-iota) := by
      have h1 := mul_le_mul_of_nonneg_right hprod_le
        (show 0 ≤ 4 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * Real.exp (-iota) by positivity)
      linarith only [h1,
        show (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) * ((H - 1 : ℕ) : ℝ) *
            (4 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * Real.exp (-iota)) =
          4 * (((buildEpochs K H S A).length - 1 : ℕ) : ℝ) * ((H - 1 : ℕ) : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * Real.exp (-iota) by ring,
        show (K : ℝ) * (H : ℝ) * (4 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) * Real.exp (-iota)) =
          4 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 * Real.exp (-iota) by ring]
    have h6_12 : 6 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 * Real.exp (-iota) ≤
        12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 * Real.exp (-iota) := by
      have : 0 ≤ (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 * Real.exp (-iota) := by positivity
      linarith only [this]
    linarith only [hle_sum, hbadCount, hbadTrans, htermA, htermB, h6_12, hexp_delta]
  have hcomp : (∑ ω ∈ Finset.univ.filter (goodEventTape (K := K) hH hA M delta), tapeProb M ω) +
      (∑ ω ∈ Finset.univ.filter (fun ω => ¬ goodEventTape (K := K) hH hA M delta ω), tapeProb M ω) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hsum_one
  linarith only [hcomp, hbadTotal]

-- ============================================================================
-- Section 2: Good-Event Bridge, Phase A/B Instantiation & Regret Induction
-- ============================================================================

-- Generic bridge: tapeTransGood on a group g matching window [k0, k0 + len) implies
-- exact Bernstein concentration for windowEmpKernel at every visited (s, a)!
lemma window_emp_bernstein {G K H S A : ℕ} (M : MDP H S A) (L : CausalLearner K H S A)
    (groupOf : Fin K → Fin G) (ω : TapeSpace G H S A K)
    (g : Fin G) (k0 len : ℕ) (hklen : k0 + len ≤ K)
    (polOfOff : Fin len → Policy H S A)
    (hgrp : ∀ k : Fin K, groupOf k = g ↔ k0 ≤ k.val ∧ k.val < k0 + len)
    (hpol : ∀ j : Fin len, L.policyAt (rolloutTape M.s1 L groupOf ω) ⟨k0 + j.val, by omega⟩ = polOfOff j)
    (t : Fin (H - 1)) (s : Fin S) (a : Fin A) (s' : Fin S) {iota : ℝ}
    (hn_pos : 1 ≤ windowVisitCount M.s1 (rolloutTape M.s1 L groupOf ω) k0 len hklen polOfOff
      ⟨t.val, by omega⟩ s a)
    (htape : tapeTransGood M iota ω g t s a s'
      (windowVisitCount M.s1 (rolloutTape M.s1 L groupOf ω) k0 len hklen polOfOff
        ⟨t.val, by omega⟩ s a)) :
    let τ := rolloutTape M.s1 L groupOf ω
    let h : Fin H := ⟨t.val, by omega⟩
    let n := windowVisitCount M.s1 τ k0 len hklen polOfOff h s a
    |windowEmpKernel M.s1 τ k0 len hklen polOfOff h s a s' - M.P h s a s'| ≤
      Real.sqrt (2 * M.P h s a s' * iota / (n : ℝ)) + iota / (n : ℝ) := by
  intro τ h n
  let visits := Finset.univ.filter (fun k : Fin K =>
    groupOf k = g ∧ epState M.s1 (τ k) h = s ∧ L.policyAt τ k h s = a)
  let transVisits := visits.filter (fun k => τ k t = s')
  have hvc_eq : n = visits.card := by
    unfold n windowVisitCount
    apply Finset.card_bij (fun (j : Fin len) _ => (⟨k0 + j.val, by omega⟩ : Fin K))
    · intro j hj
      obtain ⟨_, hs, ha⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _,
        (hgrp ⟨k0 + j.val, by omega⟩).mpr ⟨by dsimp only; omega, by dsimp only; have := j.isLt; omega⟩,
        hs, ?_⟩
      rw [hpol j]; exact ha
    · intro j1 _ j2 _ heq
      have hv := congrArg Fin.val heq; dsimp only at hv
      exact Fin.ext (by omega)
    · intro k hk
      obtain ⟨_, hgk, hs, ha⟩ := Finset.mem_filter.mp hk
      obtain ⟨hlo, hhi⟩ := (hgrp k).mp hgk
      refine ⟨⟨k.val - k0, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      rw [Finset.mem_filter]
      have hk_eq : (⟨k0 + (k.val - k0), by omega⟩ : Fin K) = k := Fin.ext (by dsimp only; omega)
      refine ⟨Finset.mem_univ _, by rw [hk_eq]; exact hs, ?_⟩
      have hp := hpol ⟨k.val - k0, by omega⟩
      rw [← hp, hk_eq]; exact ha
  have htc_eq : windowTransCount M.s1 τ k0 len hklen polOfOff h (by dsimp only [h]; omega) s a s' =
      transVisits.card := by
    unfold windowTransCount
    apply Finset.card_bij (fun (j : Fin len) _ => (⟨k0 + j.val, by omega⟩ : Fin K))
    · intro j hj
      obtain ⟨_, hs, ha, hs'⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _,
        (hgrp ⟨k0 + j.val, by omega⟩).mpr ⟨by dsimp only; omega, by dsimp only; have := j.isLt; omega⟩,
        hs, ?_⟩, hs'⟩
      rw [hpol j]; exact ha
    · intro j1 _ j2 _ heq
      have hv := congrArg Fin.val heq; dsimp only at hv
      exact Fin.ext (by omega)
    · intro k hk
      obtain ⟨hkv, hs'⟩ := Finset.mem_filter.mp hk
      obtain ⟨_, hgk, hs, ha⟩ := Finset.mem_filter.mp hkv
      obtain ⟨hlo, hhi⟩ := (hgrp k).mp hgk
      refine ⟨⟨k.val - k0, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      rw [Finset.mem_filter]
      have hk_eq : (⟨k0 + (k.val - k0), by omega⟩ : Fin K) = k := Fin.ext (by dsimp only; omega)
      refine ⟨Finset.mem_univ _, by rw [hk_eq]; exact hs, ?_, by rw [hk_eq]; exact hs'⟩
      have hp := hpol ⟨k.val - k0, by omega⟩
      rw [← hp, hk_eq]; exact ha
  have hroll := rolloutTape_visit_transition_eq M.s1 L groupOf ω g t s a s'
  have hcnt : windowTransCount M.s1 τ k0 len hklen polOfOff h (by dsimp only [h]; omega) s a s' =
      (Finset.univ.filter (fun i : Fin K => i.val < n ∧ ω (g, t, s, a, i) = s')).card := by
    rw [htc_eq, hroll, hvc_eq]
  have hn_gt0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn_pos
  have hker_eq : windowEmpKernel M.s1 τ k0 len hklen polOfOff h s a s' =
      ((Finset.univ.filter (fun i : Fin K => i.val < n ∧ ω (g, t, s, a, i) = s')).card : ℝ) / (n : ℝ) := by
    unfold windowEmpKernel
    rw [dif_pos (by dsimp only [h]; omega)]
    dsimp only
    rw [if_pos hn_gt0, hcnt]
  rw [hker_eq]
  exact htape

-- Helper 1 for PhaseAData: empirical Bernstein on Phase A transitions.
private lemma phaseA_stage_bern {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (M : MDP H S A) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hnt : R0Low K H S A + 2 < H * K)
    (ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K)
    (hgood : goodEventTape hH hA M delta ω)
    (m : ℕ) (hm : m + 1 < (buildEpochs K H S A).length)
    (hbound : epochStart (buildEpochs K H S A) m + epochLen (buildEpochs K H S A) m ≤ K) :
    let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
    let τ := rolloutTape M.s1 L (bLaeGroupOf K H S A hH) ω
    let Km := epochLen (buildEpochs K H S A) m
    let epStart := epochStart (buildEpochs K H S A) m
    let iota := bLaeIota K H S A delta
    let TN := bLaeTN K H S A delta
    let entry := runEpochEntries hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ m
    let res := runExploreEpoch hH M.s1 M.r M.r_nonneg M.r_le_one τ entry.As entry.hAs epStart Km iota TN hbound
    ∀ (h : Fin H), h.val + 1 < H → ∀ (s : Fin S) (a : Fin A),
      (s, a) ∈ res.phaseA.KA h →
      ∀ s' : Fin S,
        |res.phaseA.PhatA h s a s' - M.P h s a s'| ≤
          Real.sqrt (2 * M.P h s a s' * (iota : ℝ) / (res.phaseA.NA h s a : ℝ)) +
          (iota : ℝ) / (res.phaseA.NA h s a : ℝ) := by
  intro L τ Km epStart iota TN entry res h hh s a hmem s'
  let LA := phaseAStageLen H Km
  have hiota1 : 1 ≤ iota := (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).2.1
  have hA_le_Km : (H - 1) * LA ≤ Km := by
    dsimp only [LA, phaseAStageLen]; have := Nat.mul_div_le Km (2 * (H - 1)); nlinarith
  have hA_bound : epStart + (H - 1) * LA ≤ K := by omega
  have hLA_le_K : LA ≤ K := by
    have : LA ≤ (H - 1) * LA := Nat.le_mul_of_pos_left LA (by omega); omega
  have hstage_lt_K : epStart + h.val * LA + LA ≤ K :=
    explore_epoch_phaseA_le_K hH hm ⟨h.val, by omega⟩
  have hst := runPhaseAStages_stage_eq hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h hh
  have hNA_eq : res.phaseA.NA h = windowVisitCount M.s1 τ (epStart + h.val * LA) LA
      hstage_lt_K
      (fun j => policyOfSlot (validSurvDefaultPolicy entry.As entry.hAs) (res.phaseA.plans h).sched
        (slotIndex LA (B_A_stage S A) j.val)) h := by
    have h1 := hst.2.1
    have h2 := hst.1
    change (runPhaseAStages hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound (H - 1) (le_refl _)).NA h = _
    rw [h1]
    congr 1; funext j; rw [← h2]; rfl
  have hPh_eq : res.phaseA.PhatA h = windowEmpKernel M.s1 τ (epStart + h.val * LA) LA
      hstage_lt_K
      (fun j => policyOfSlot (validSurvDefaultPolicy entry.As entry.hAs) (res.phaseA.plans h).sched
        (slotIndex LA (B_A_stage S A) j.val)) h := by
    have h1 := hst.2.2.2.1
    have h2 := hst.1
    change (runPhaseAStages hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound (H - 1) (le_refl _)).PhatA h = _
    rw [h1]
    congr 1; funext j; rw [← h2]; rfl
  have hKA_eq : res.phaseA.KA h = Finset.univ.filter (fun sa => NA_min H S iota ≤ res.phaseA.NA h sa.1 sa.2) :=
    hst.2.2.1
  have hNA_min : NA_min H S iota ≤ res.phaseA.NA h s a := by
    rw [hKA_eq] at hmem; exact (Finset.mem_filter.mp hmem).2
  have hn_pos : 1 ≤ res.phaseA.NA h s a := by
    have : 0 < NA_min H S iota := by unfold NA_min; positivity
    omega
  have hn_le_K : res.phaseA.NA h s a ≤ K := by
    rw [hNA_eq]; exact le_trans (windowVisitCount_le_len ..) hLA_le_K
  have htape_g := hgood.2.1 ⟨m, by omega⟩ ⟨h.val, by omega⟩ s a s' ⟨res.phaseA.NA h s a - 1, by omega⟩
  have hn_sub : res.phaseA.NA h s a - 1 + 1 = res.phaseA.NA h s a := by omega
  rw [hn_sub] at htape_g
  have hpol_eq : ∀ j : Fin LA,
      L.policyAt τ ⟨epStart + h.val * LA + j.val, by have := j.isLt; omega⟩ =
      policyOfSlot (validSurvDefaultPolicy entry.As entry.hAs) (res.phaseA.plans h).sched
        (slotIndex LA (B_A_stage S A) j.val) := fun j =>
    bLaeGOptLearner_phaseA_policy hK hH hS hA M.s1 M.r M.r_nonneg M.r_le_one delta hnt τ m hm h hh j
  have hwb := window_emp_bernstein M L (bLaeGroupOf K H S A hH) ω
    ⟨m * H + h.val, group_idx_lt hm (by omega)⟩
    (epStart + h.val * LA) LA hstage_lt_K
    (fun j => policyOfSlot (validSurvDefaultPolicy entry.As entry.hAs) (res.phaseA.plans h).sched
      (slotIndex LA (B_A_stage S A) j.val))
    (fun k => bLaeGroupOf_phaseA_iff hK hH hS hA hnt hm ⟨h.val, by omega⟩ k)
    hpol_eq ⟨h.val, by omega⟩ s a s' (by rw [← congrFun (congrFun hNA_eq s) a]; exact hn_pos)
    (by rw [← congrFun (congrFun hNA_eq s) a]; exact htape_g)
  have hfin : (⟨h.val, by omega⟩ : Fin H) = h := Fin.ext rfl
  rw [hPh_eq, hNA_eq]
  simpa only [hfin] using hwb

-- Helper 2 for PhaseAData: expected visit lower bound from forked block coverage.
private lemma phaseA_stage_mu_ge {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (M : MDP H S A) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hnt : R0Low K H S A + 2 < H * K)
    (ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K)
    (m : ℕ) (hm : m + 1 < (buildEpochs K H S A).length)
    (hbound : epochStart (buildEpochs K H S A) m + epochLen (buildEpochs K H S A) m ≤ K) :
    let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
    let τ := rolloutTape M.s1 L (bLaeGroupOf K H S A hH) ω
    let Km := epochLen (buildEpochs K H S A) m
    let LA := phaseAStageLen H Km
    let epStart := epochStart (buildEpochs K H S A) m
    let iota := bLaeIota K H S A delta
    let TN := bLaeTN K H S A delta
    let entry := runEpochEntries hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ m
    let res := runExploreEpoch hH M.s1 M.r M.r_nonneg M.r_le_one τ entry.As entry.hAs epStart Km iota TN hbound
    ∀ (h : Fin H) (hh : h.val + 1 < H) (s : Fin S) (a : Fin A),
      a ∈ entry.As h s →
      (LA : ℝ) / (4 * (A : ℝ)) *
        (((res.phaseA.plans h).nu).map (fun e => e.2 * occState M.s1 M.P res.phaseA.KA e.1 h s)).sum ≤
      ∑ j : Fin LA,
        occSA M.s1 M.P (fullKnownSet H S A)
          (L.policyAt τ ⟨epStart + h.val * LA + j.val,
            by have hlt := explore_epoch_phaseA_le_K hH hm ⟨h.val, by omega⟩
               dsimp only at hlt
               have hj := j.isLt
               dsimp only [epStart, LA, Km] at hj ⊢
               omega⟩) h s a := by
  intro L τ Km LA epStart iota TN entry res h hh s a ha
  have hLA_info := explore_epoch_LA_pos hK hH hS hA hnt hm
  have hLA_pos : 0 < LA := hLA_info.1
  have hLA_2BA : 2 * B_A_stage S A ≤ LA := hLA_info.2
  have hiota1 : 1 ≤ iota := (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).2.1
  have hA_le_Km : (H - 1) * LA ≤ Km := by
    dsimp only [LA, phaseAStageLen]; have := Nat.mul_div_le Km (2 * (H - 1)); nlinarith
  have hA_bound : epStart + (H - 1) * LA ≤ K := by omega
  have hLA_le_K : LA ≤ K := by
    have : LA ≤ (H - 1) * LA := Nat.le_mul_of_pos_left LA (by omega); omega
  have hstage_lt_K : epStart + h.val * LA + LA ≤ K :=
    explore_epoch_phaseA_le_K hH hm ⟨h.val, by omega⟩
  have hst := runPhaseAStages_stage_eq hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h hh
  let stPrev := runPhaseAStages hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h.val (by omega)
  let plan := res.phaseA.plans h
  have hpl_eq : plan = planPhaseAStage hH M.s1 stPrev.PhatA stPrev.KA stPrev.hPhatA entry.As entry.hAs h LA iota :=
    hst.1
  have hsp := planPhaseAStage_spec hK hH hS hA M.s1 stPrev.PhatA stPrev.KA stPrev.hPhatA
    entry.As entry.hAs h LA iota hLA_pos hLA_le_K hiota1
  rw [← hpl_eq] at hsp
  have hpol_eq : ∀ j : Fin LA,
      L.policyAt τ ⟨epStart + h.val * LA + j.val, by have := j.isLt; omega⟩ =
      policyOfSlot (validSurvDefaultPolicy entry.As entry.hAs) plan.sched
        (slotIndex LA (B_A_stage S A) j.val) := fun j =>
    bLaeGOptLearner_phaseA_policy hK hH hS hA M.s1 M.r M.r_nonneg M.r_le_one delta hnt τ m hm h hh j
  simp_rw [hpol_eq]
  have hslot_ge := sum_slotIndex_ge (validSurvDefaultPolicy entry.As entry.hAs) plan.sched LA
    (B_A_stage S A) (by unfold B_A_stage; positivity) (by omega) hsp.2.2.2.2.2.2.2.2.1
    (fun π => occSA M.s1 M.P (fullKnownSet H S A) π h s a)
    (fun π => occSA_nonneg M.s1 (M.validKernel _) π h s a)
  have hsched_eq : plan.sched = forkSchedule entry.As entry.hAs h plan.rounded := hsp.2.2.2.2.2.2.2.2.2.1
  have hfork_sum : (∑ i : Fin plan.sched.length,
        ((plan.sched[i.val].2 * (LA / B_A_stage S A) : ℕ) : ℝ) *
          occSA M.s1 M.P (fullKnownSet H S A) plan.sched[i.val].1 h s a) =
      ∑ i : Fin plan.rounded.length, ∑ r : Fin A,
        ((plan.rounded[i.val].2 * (LA / B_A_stage S A) : ℕ) : ℝ) *
          occSA M.s1 M.P (fullKnownSet H S A) (forkPolicy entry.As entry.hAs h plan.rounded[i.val].1 r) h s a :=
    Eq.trans
      (sum_sched_congr hsched_eq (fun e =>
        ((e.2 * (LA / B_A_stage S A) : ℕ) : ℝ) * occSA M.s1 M.P (fullKnownSet H S A) e.1 h s a))
      (sum_forkSchedule_eq entry.As entry.hAs h plan.rounded (LA / B_A_stage S A)
        (fun π => occSA M.s1 M.P (fullKnownSet H S A) π h s a))
  have hlen_eq : plan.rounded.length = plan.nu.length := hsp.2.2.2.2.1
  have hcor4 := corollary4_forked_coverage (Kset := res.phaseA.KA) (by omega : 0 < A) M.s1 (M.validKernel _)
    entry.As entry.hAs h plan.rounded (plan.nu.map Prod.snd) LA hLA_2BA
    (by rw [List.length_map]; exact hlen_eq)
    (by
      intro i hi
      have hi_nu : i < plan.nu.length := by omega
      rw [List.getElem_map]
      exact (hsp.2.2.2.2.2.2.1 i hi_nu hi).2.2)
    s a ha
  have hcor4_comb := le_trans hcor4.1 hcor4.2
  have hLA_rpos : (0 : ℝ) < (LA : ℝ) := by exact_mod_cast hLA_pos
  have hmul_LA := mul_le_mul_of_nonneg_left hcor4_comb (le_of_lt hLA_rpos)
  have hRHS_eq : (LA : ℝ) * ∑ i : Fin plan.rounded.length, ∑ r : Fin A,
        (((plan.rounded[i.val].2 * (LA / B_A_stage S A) : ℕ) : ℝ) / (LA : ℝ)) *
          occSA M.s1 M.P (fullKnownSet H S A) (forkPolicy entry.As entry.hAs h plan.rounded[i.val].1 r) h s a =
      ∑ i : Fin plan.rounded.length, ∑ r : Fin A,
        ((plan.rounded[i.val].2 * (LA / B_A_stage S A) : ℕ) : ℝ) *
          occSA M.s1 M.P (fullKnownSet H S A) (forkPolicy entry.As entry.hAs h plan.rounded[i.val].1 r) h s a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    field_simp [ne_of_gt hLA_rpos]
  have hLHS_eq : (∑ i : Fin plan.rounded.length,
        ((plan.nu.map Prod.snd)[i.val]'(by rw [List.length_map]; have := i.isLt; omega)) *
          occState M.s1 M.P res.phaseA.KA plan.rounded[i.val].1 h s) =
      (plan.nu.map (fun e => e.2 * occState M.s1 M.P res.phaseA.KA e.1 h s)).sum :=
    sum_rounded_eq_map_sum plan.rounded plan.nu hlen_eq
      (fun i hi hi' => (hsp.2.2.2.2.2.2.1 i hi hi').1)
      (fun π => occState M.s1 M.P res.phaseA.KA π h s)
  rw [hRHS_eq, hLHS_eq] at hmul_LA
  calc (LA : ℝ) / (4 * (A : ℝ)) *
        (plan.nu.map (fun e => e.2 * occState M.s1 M.P res.phaseA.KA e.1 h s)).sum
      = (LA : ℝ) * ((1 : ℝ) / (4 * (A : ℝ)) *
          (plan.nu.map (fun e => e.2 * occState M.s1 M.P res.phaseA.KA e.1 h s)).sum) := by ring
    _ ≤ ∑ i : Fin plan.rounded.length, ∑ r : Fin A,
          ((plan.rounded[i.val].2 * (LA / B_A_stage S A) : ℕ) : ℝ) *
            occSA M.s1 M.P (fullKnownSet H S A) (forkPolicy entry.As entry.hAs h plan.rounded[i.val].1 r) h s a := hmul_LA
    _ = ∑ i : Fin plan.sched.length,
          ((plan.sched[i.val].2 * (LA / B_A_stage S A) : ℕ) : ℝ) *
            occSA M.s1 M.P (fullKnownSet H S A) plan.sched[i.val].1 h s a := hfork_sum.symm
    _ ≤ _ := hslot_ge

-- Phase A Prop-firewall lemma: bundles all Phase A guarantees (Lemmas 6, 8.1, 8.2) opaquely in Prop!
private lemma phaseA_props {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (M : MDP H S A) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hnt : R0Low K H S A + 2 < H * K)
    (ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K)
    (hgood : goodEventTape hH hA M delta ω)
    (m : ℕ) (hm : m + 1 < (buildEpochs K H S A).length)
    (hbound : epochStart (buildEpochs K H S A) m + epochLen (buildEpochs K H S A) m ≤ K) :
    let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
    let τ := rolloutTape M.s1 L (bLaeGroupOf K H S A hH) ω
    let Km := epochLen (buildEpochs K H S A) m
    let epStart := epochStart (buildEpochs K H S A) m
    let iota := bLaeIota K H S A delta
    let TN := bLaeTN K H S A delta
    let entry := runEpochEntries hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ m
    let res := runExploreEpoch hH M.s1 M.r M.r_nonneg M.r_le_one τ entry.As entry.hAs epStart Km iota TN hbound
    (0 < Km) ∧
    (∀ (h : Fin H), h.val + 1 < H → ∀ s a, (s, a) ∈ res.phaseA.KA h → NA_min H S iota ≤ res.phaseA.NA h s a) ∧
    (∀ (h : Fin H), h.val + 1 < H → ∀ s a, (s, a) ∈ res.phaseA.KA h → ∀ s' : Fin S,
      M.P h s a s' ≤ (1 + 1 / (H : ℝ)) * res.phaseA.PhatA h s a s' + 3 * (H : ℝ) * (iota : ℝ) / (res.phaseA.NA h s a : ℝ)) ∧
    (∀ (h : Fin H), h.val + 1 < H → ∀ s a, (s, a) ∈ res.phaseA.KA h → ∀ s' : Fin S,
      res.phaseA.PhatA h s a s' ≤ (1 + 1 / (H : ℝ)) * M.P h s a s' + 3 * (H : ℝ) * (iota : ℝ) / (res.phaseA.NA h s a : ℝ)) ∧
    (∀ π, InSurvSet entry.As π →
      invCountPot M.s1 res.phaseA.PhatA res.phaseA.KA res.phaseA.NA π (H - 1) ≤
        260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (Km : ℝ)) ∧
    (∀ π, InSurvSet entry.As π →
      (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if (s, a) ∉ res.phaseA.KA ⟨t, ht⟩ then occSA M.s1 M.P res.phaseA.KA π ⟨t, ht⟩ s a else 0
        else 0) ≤
      620000 * (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) * (iota : ℝ) / (Km : ℝ)) := by
  intro L τ Km epStart iota TN entry res
  let LA := phaseAStageLen H Km
  have hL1 := lemma1_schedule_guarantees hK hH hS hA
  have hEp := (hL1.2.2.2.2.1 hnt).2.2.1 m hm
  have hLA_info := explore_epoch_LA_pos hK hH hS hA hnt hm
  have hLA_pos : 0 < LA := hLA_info.1
  have hiota1 : 1 ≤ iota := (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).2.1
  have hKm_pos : 0 < Km := by
    have hK1 := (lemma1_2a hK hH hS hA hnt).2.2.2.2.1
    have hkm := hEp.1
    dsimp only [Km, epochLen] at hkm ⊢; omega
  have hA_le_Km : (H - 1) * LA ≤ Km := by
    dsimp only [LA, phaseAStageLen]; have := Nat.mul_div_le Km (2 * (H - 1)); nlinarith
  have hA_bound : epStart + (H - 1) * LA ≤ K := by omega
  have hLA_le_K : LA ≤ K := by
    have : LA ≤ (H - 1) * LA := Nat.le_mul_of_pos_left LA (by omega); omega
  have hstage_lt_K : ∀ (h : Fin H) (hh : h.val + 1 < H), epStart + h.val * LA + LA ≤ K := fun h hh =>
    explore_epoch_phaseA_le_K hH hm ⟨h.val, by omega⟩
  have hstage_bern := phaseA_stage_bern hK hH hS hA M hdelta0 hdelta1 hnt ω hgood m hm hbound
  have hstage_mu_ge := phaseA_stage_mu_ge hK hH hS hA M hdelta0 hdelta1 hnt ω m hm hbound
  let DA : PhaseAData H S A :=
    { s1 := M.s1
      P := M.P
      PhatA := res.phaseA.PhatA
      KA := res.phaseA.KA
      NA := res.phaseA.NA
      As := entry.As
      LA := LA
      Km := Km
      iota := iota
      nu := fun h => (res.phaseA.plans h).nu
      hH := hH
      hS := hS
      hA := hA
      hiota := hiota1
      hLA_pos := hLA_pos
      hKm_pos := hKm_pos
      hLA_ge := hEp.2.1
      hP_full := M.validKernel _
      hPhat := res.phaseA.hPhatA
      hKA_def := fun h hh s a => by
        have hst := (runPhaseAStages_stage_eq hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h hh).2.2.1
        change (s, a) ∈ (runPhaseAStages hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound (H - 1) (le_refl _)).KA h ↔ _
        rw [hst]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      hker_P := fun h hh s a hmem s' => by
        have hKA_eq := (runPhaseAStages_stage_eq hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h hh).2.2.1
        have hNA_min : NA_min H S iota ≤ res.phaseA.NA h s a := by
          change (s, a) ∈ (runPhaseAStages ..).KA h at hmem
          rw [hKA_eq] at hmem; exact (Finset.mem_filter.mp hmem).2
        have hn_pos : (0 : ℝ) < (res.phaseA.NA h s a : ℝ) := by
          have : 0 < NA_min H S iota := by unfold NA_min; positivity
          exact_mod_cast (by omega : 0 < res.phaseA.NA h s a)
        exact (lemma6_2_transitions hH (M.P_nonneg h s a s') ((res.phaseA.hPhatA h s a hmem).1 s')
          (Nat.cast_nonneg iota) hn_pos (hstage_bern h hh s a hmem s')).2.2.2.2
      hker_Phat := fun h hh s a hmem s' => by
        have hKA_eq := (runPhaseAStages_stage_eq hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h hh).2.2.1
        have hNA_min : NA_min H S iota ≤ res.phaseA.NA h s a := by
          change (s, a) ∈ (runPhaseAStages ..).KA h at hmem
          rw [hKA_eq] at hmem; exact (Finset.mem_filter.mp hmem).2
        have hn_pos : (0 : ℝ) < (res.phaseA.NA h s a : ℝ) := by
          have : 0 < NA_min H S iota := by unfold NA_min; positivity
          exact_mod_cast (by omega : 0 < res.phaseA.NA h s a)
        exact (lemma6_2_transitions hH (M.P_nonneg h s a s') ((res.phaseA.hPhatA h s a hmem).1 s')
          (Nat.cast_nonneg iota) hn_pos (hstage_bern h hh s a hmem s')).2.2.2.1
      hnu_mem := fun h hh => by
        have hst := (runPhaseAStages_stage_eq hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h hh).1
        let stPrev := runPhaseAStages hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h.val (by omega)
        have hsp := planPhaseAStage_spec hK hH hS hA M.s1 stPrev.PhatA stPrev.KA stPrev.hPhatA
          entry.As entry.hAs h LA iota hLA_pos hLA_le_K hiota1
        change ∀ e ∈ ((runPhaseAStages ..).plans h).nu, _
        rw [hst]; exact hsp.1
      hnu_sum := fun h hh => by
        have hst := (runPhaseAStages_stage_eq hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h hh).1
        let stPrev := runPhaseAStages hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h.val (by omega)
        have hsp := planPhaseAStage_spec hK hH hS hA M.s1 stPrev.PhatA stPrev.KA stPrev.hPhatA
          entry.As entry.hAs h LA iota hLA_pos hLA_le_K hiota1
        change (((runPhaseAStages ..).plans h).nu.map Prod.snd).sum = 1
        rw [hst]; exact hsp.2.1
      hnu_gopt := fun h hh π hπ => by
        have hst := runPhaseAStages_stage_eq hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h hh
        let stPrev := runPhaseAStages hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h.val (by omega)
        have hsp := planPhaseAStage_spec hK hH hS hA M.s1 stPrev.PhatA stPrev.KA stPrev.hPhatA
          entry.As entry.hAs h LA iota hLA_pos hLA_le_K hiota1
        have hocc_eq : ∀ π' s, occState M.s1 res.phaseA.PhatA res.phaseA.KA π' h s =
            occState M.s1 stPrev.PhatA stPrev.KA π' h s := fun π' s =>
          occStateNat_congr_prefix M.s1 res.phaseA.PhatA stPrev.PhatA res.phaseA.KA stPrev.KA π' π' h.val
            (fun u hu => (hst.2.2.2.2 u hu).2) (fun u hu => (hst.2.2.2.2 u hu).1) (fun _ _ => rfl) s
        simp_rw [hocc_eq]
        change ∑ s : Fin S, occState M.s1 stPrev.PhatA stPrev.KA π h s /
          ((((runPhaseAStages ..).plans h).nu.map (fun e => e.2 * occState M.s1 stPrev.PhatA stPrev.KA e.1 h s)).sum +
            32 * (A : ℝ) * (iota : ℝ) / (LA : ℝ)) ≤ 2 * (S : ℝ)
        rw [hst.1]
        exact hsp.2.2.2.1 π hπ
      hNA_count_lo := fun h hh s a ha hge => by
        have hmu : (LA : ℝ) / (4 * (A : ℝ)) *
            (((res.phaseA.plans h).nu).map (fun e => e.2 * occState M.s1 M.P res.phaseA.KA e.1 h s)).sum ≤
            ∑ j : Fin LA,
              occSA M.s1 M.P (fullKnownSet H S A)
                (L.policyAt τ ⟨epStart + h.val * LA + j.val, by have := hstage_lt_K h hh; have := j.isLt; omega⟩) h s a :=
          hstage_mu_ge h hh s a ha
        have h8 : 8 * (iota : ℝ) ≤ ∑ j : Fin LA,
            occSA M.s1 M.P (fullKnownSet H S A)
              (L.policyAt τ ⟨epStart + h.val * LA + j.val, by have := hstage_lt_K h hh; have := j.isLt; omega⟩) h s a := by
          have hmul := mul_le_mul_of_nonneg_left hge (show 0 ≤ (LA : ℝ) / (4 * (A : ℝ)) by positivity)
          have hcancel : (LA : ℝ) / (4 * (A : ℝ)) * (32 * (A : ℝ) * (iota : ℝ) / (LA : ℝ)) = 8 * (iota : ℝ) := by
            have hA_ne : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
            have hLA_ne : (LA : ℝ) ≠ 0 := by exact_mod_cast (by omega : LA ≠ 0)
            field_simp; ring
          linarith only [hmu, hmul, hcancel]
        have hcnt := hgood.1.1 ⟨m, by omega⟩ ⟨h.val, by omega⟩ s a h8
        have hN_eq : (res.phaseA.NA h s a : ℝ) = ∑ j : Fin LA,
            if epState M.s1 (τ ⟨epStart + h.val * LA + j.val, by have := hstage_lt_K h hh; have := j.isLt; omega⟩) h = s ∧
               L.policyAt τ ⟨epStart + h.val * LA + j.val, by have := hstage_lt_K h hh; have := j.isLt; omega⟩ h s = a
            then (1 : ℝ) else 0 := by
          have hst := runPhaseAStages_stage_eq hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h hh
          have hNA_eq : res.phaseA.NA h s a = windowVisitCount M.s1 τ (epStart + h.val * LA) LA
              (hstage_lt_K h hh)
              (fun j => L.policyAt τ ⟨epStart + h.val * LA + j.val, by have := hstage_lt_K h hh; have := j.isLt; omega⟩)
              h s a := by
            have h1 := congrFun (congrFun hst.2.1 s) a
            change (runPhaseAStages ..).NA h s a = _
            rw [h1]
            congr 1; funext j
            rw [← hst.1]
            exact (bLaeGOptLearner_phaseA_policy hK hH hS hA M.s1 M.r M.r_nonneg M.r_le_one delta hnt τ m hm h hh j).symm
          rw [hNA_eq]; unfold windowVisitCount; rw [Finset.sum_boole]
        have hcnt' : (∑ j : Fin LA,
            occSA M.s1 M.P (fullKnownSet H S A)
              (L.policyAt τ ⟨epStart + h.val * LA + j.val, by have := hstage_lt_K h hh; have := j.isLt; omega⟩) h s a) / 2 ≤
            (res.phaseA.NA h s a : ℝ) := by
          rw [hN_eq]; exact hcnt
        have hhalf : (LA : ℝ) / (8 * (A : ℝ)) *
            (((res.phaseA.plans h).nu).map (fun e => e.2 * occState M.s1 M.P res.phaseA.KA e.1 h s)).sum =
            ((LA : ℝ) / (4 * (A : ℝ)) *
            (((res.phaseA.plans h).nu).map (fun e => e.2 * occState M.s1 M.P res.phaseA.KA e.1 h s)).sum) / 2 := by ring
        linarith only [hcnt', hmu, hhalf]
      hNA_count_hi := fun h hh s a ha => by
        have hmu : (LA : ℝ) / (4 * (A : ℝ)) *
            (((res.phaseA.plans h).nu).map (fun e => e.2 * occState M.s1 M.P res.phaseA.KA e.1 h s)).sum ≤
            ∑ j : Fin LA,
              occSA M.s1 M.P (fullKnownSet H S A)
                (L.policyAt τ ⟨epStart + h.val * LA + j.val, by have := hstage_lt_K h hh; have := j.isLt; omega⟩) h s a :=
          hstage_mu_ge h hh s a ha
        have hcnt := hgood.1.1 ⟨m, by omega⟩ ⟨h.val, by omega⟩ s a
        have hN_eq : (res.phaseA.NA h s a : ℝ) = ∑ j : Fin LA,
            if epState M.s1 (τ ⟨epStart + h.val * LA + j.val, by have := hstage_lt_K h hh; have := j.isLt; omega⟩) h = s ∧
               L.policyAt τ ⟨epStart + h.val * LA + j.val, by have := hstage_lt_K h hh; have := j.isLt; omega⟩ h s = a
            then (1 : ℝ) else 0 := by
          have hst := runPhaseAStages_stage_eq hH M.s1 τ entry.As entry.hAs epStart LA iota hA_bound h hh
          have hNA_eq : res.phaseA.NA h s a = windowVisitCount M.s1 τ (epStart + h.val * LA) LA
              (hstage_lt_K h hh)
              (fun j => L.policyAt τ ⟨epStart + h.val * LA + j.val, by have := hstage_lt_K h hh; have := j.isLt; omega⟩)
              h s a := by
            have h1 := congrFun (congrFun hst.2.1 s) a
            change (runPhaseAStages ..).NA h s a = _
            rw [h1]
            congr 1; funext j
            rw [← hst.1]
            exact (bLaeGOptLearner_phaseA_policy hK hH hS hA M.s1 M.r M.r_nonneg M.r_le_one delta hnt τ m hm h hh j).symm
          rw [hNA_eq]; unfold windowVisitCount; rw [Finset.sum_boole]
        have hcnt' : 8 * (iota : ℝ) ≤ (∑ j : Fin LA,
            occSA M.s1 M.P (fullKnownSet H S A)
              (L.policyAt τ ⟨epStart + h.val * LA + j.val, by have := hstage_lt_K h hh; have := j.isLt; omega⟩) h s a) →
            (∑ j : Fin LA,
            occSA M.s1 M.P (fullKnownSet H S A)
              (L.policyAt τ ⟨epStart + h.val * LA + j.val, by have := hstage_lt_K h hh; have := j.isLt; omega⟩) h s a) / 2 ≤
            (res.phaseA.NA h s a : ℝ) := fun h8' => by
          rw [hN_eq]; exact hcnt h8'
        have h61 := (lemma6_1_count_bounds (Nat.cast_nonneg (res.phaseA.NA h s a))
          (Nat.cast_nonneg iota) hcnt').2
        linarith only [hmu, h61] }
  exact ⟨hKm_pos, fun h hh s a hmem => (DA.hKA_def h hh s a).mp hmem,
    DA.hker_P, DA.hker_Phat, (lemma8_1_phaseA_potential DA).2, lemma8_2_phaseA_escape DA⟩

-- Helper 1 for PhaseBData: empirical Bernstein on Phase B transitions.
private lemma phaseB_bern {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (M : MDP H S A) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hnt : R0Low K H S A + 2 < H * K)
    (ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K)
    (hgood : goodEventTape hH hA M delta ω)
    (m : ℕ) (hm : m + 1 < (buildEpochs K H S A).length)
    (hbound : epochStart (buildEpochs K H S A) m + epochLen (buildEpochs K H S A) m ≤ K) :
    let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
    let τ := rolloutTape M.s1 L (bLaeGroupOf K H S A hH) ω
    let Km := epochLen (buildEpochs K H S A) m
    let epStart := epochStart (buildEpochs K H S A) m
    let iota := bLaeIota K H S A delta
    let TN := bLaeTN K H S A delta
    let entry := runEpochEntries hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ m
    let res := runExploreEpoch hH M.s1 M.r M.r_nonneg M.r_le_one τ entry.As entry.hAs epStart Km iota TN hbound
    ∀ (h : Fin H), h.val + 1 < H → ∀ (s : Fin S) (a : Fin A),
      (s, a) ∈ res.KB h → ∀ s' : Fin S,
        |res.PhatB h s a s' - M.P h s a s'| ≤
          Real.sqrt (2 * M.P h s a s' * (iota : ℝ) / (res.NB h s a : ℝ)) +
          (iota : ℝ) / (res.NB h s a : ℝ) := by
  intro L τ Km epStart iota TN entry res h hh s a hmem s'
  let LB := phaseBLen H Km
  let bStart := epStart + phaseATotalLen H Km
  have hiota1 : 1 ≤ iota := (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).2.1
  have hB_bound : bStart + LB ≤ K := explore_epoch_phaseB_le_K hH hm
  have hLB_le_K : LB ≤ K := by omega
  have hNB_min : NB_min H S iota ≤ res.NB h s a := (Finset.mem_filter.mp hmem).2
  have hn_pos : 1 ≤ res.NB h s a := by
    have : 0 < NB_min H S iota := by unfold NB_min; positivity
    omega
  have hn_le_LB : res.NB h s a ≤ LB := by
    dsimp only [res, runExploreEpoch]; exact windowVisitCount_le_len ..
  have hn_le_K : res.NB h s a ≤ K := le_trans hn_le_LB hLB_le_K
  have htape_g := hgood.2.2 ⟨m, by omega⟩ ⟨h.val, by omega⟩ s a s' ⟨res.NB h s a - 1, by omega⟩
  have hn_sub : res.NB h s a - 1 + 1 = res.NB h s a := by omega
  rw [hn_sub] at htape_g
  have hpol_eq : ∀ j : Fin LB,
      L.policyAt τ ⟨bStart + j.val, by have := j.isLt; omega⟩ =
      policyOfSlot (validSurvDefaultPolicy entry.As entry.hAs) res.phaseBPlan.sched
        (slotIndex LB (B_B H S A) j.val) := fun j =>
    bLaeGOptLearner_phaseB_policy hH hA M.s1 M.r M.r_nonneg M.r_le_one delta hnt τ m hm j
  have hwb := window_emp_bernstein M L (bLaeGroupOf K H S A hH) ω
    ⟨m * H + (H - 1), group_idx_lt hm (by omega)⟩
    bStart LB hB_bound
    (fun j => policyOfSlot (validSurvDefaultPolicy entry.As entry.hAs) res.phaseBPlan.sched
      (slotIndex LB (B_B H S A) j.val))
    (fun k => by
      have hiff := bLaeGroupOf_phaseB_iff hK hH hS hA hnt hm k
      have hA_le_Km : phaseATotalLen H Km ≤ Km := by
        unfold phaseATotalLen phaseAStageLen; have := Nat.mul_div_le Km (2 * (H - 1)); nlinarith
      have hsum_AB : bStart + LB = epStart + Km := by
        dsimp only [bStart, LB, phaseBLen]; omega
      rw [hsum_AB]; exact hiff)
    hpol_eq ⟨h.val, by omega⟩ s a s' hn_pos htape_g
  have hfin : (⟨h.val, by omega⟩ : Fin H) = h := Fin.ext rfl
  simpa only [hfin] using hwb

-- Helper 2 for PhaseBData: expected visit lower bound from Phase B block coverage.
private lemma phaseB_mu_ge {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (M : MDP H S A) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hnt : R0Low K H S A + 2 < H * K)
    (ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K)
    (m : ℕ) (hm : m + 1 < (buildEpochs K H S A).length)
    (hbound : epochStart (buildEpochs K H S A) m + epochLen (buildEpochs K H S A) m ≤ K) :
    let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
    let τ := rolloutTape M.s1 L (bLaeGroupOf K H S A hH) ω
    let Km := epochLen (buildEpochs K H S A) m
    let LB := phaseBLen H Km
    let epStart := epochStart (buildEpochs K H S A) m
    let bStart := epStart + phaseATotalLen H Km
    let iota := bLaeIota K H S A delta
    let TN := bLaeTN K H S A delta
    let entry := runEpochEntries hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ m
    let res := runExploreEpoch hH M.s1 M.r M.r_nonneg M.r_le_one τ entry.As entry.hAs epStart Km iota TN hbound
    ∀ (h : Fin H), h.val + 1 < H → ∀ (s : Fin S) (a : Fin A),
      (LB : ℝ) / 4 *
        (res.phaseBPlan.muRaw.map (fun e => e.2 * occSA M.s1 M.P res.phaseA.KA e.1 h s a)).sum ≤
      ∑ j : Fin LB,
        occSA M.s1 M.P (fullKnownSet H S A)
          (L.policyAt τ ⟨bStart + j.val,
            by have hlt := explore_epoch_phaseB_le_K hH hm
               dsimp only at hlt
               have hj := j.isLt
               dsimp only [bStart, LB, epStart, Km] at hj ⊢
               omega⟩) h s a := by
  intro L τ Km LB epStart bStart iota TN entry res h _hh s a
  have hLB_info := explore_epoch_LB_pos hK hH hS hA hnt hm
  have hLB_pos : 0 < LB := hLB_info.1
  have hLB_2BB : 2 * B_B H S A ≤ LB := hLB_info.2
  have hiota1 : 1 ≤ iota := (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).2.1
  have hB_bound : bStart + LB ≤ K := explore_epoch_phaseB_le_K hH hm
  have hLB_le_K : LB ≤ K := by omega
  have hspB := planPhaseB_spec hK hH hS hA M.s1 res.phaseA.PhatA res.phaseA.KA res.phaseA.hPhatA
    entry.As entry.hAs LB iota hLB_pos hLB_le_K hiota1
  let plan := res.phaseBPlan
  have hsc_eq : plan.sched = plan.rounded := hspB.2.2.2.2.2.2.2.2.1
  have hlen_eq : plan.rounded.length = plan.muRaw.length := hspB.2.2.2.2.1
  have hsum_rnd : (plan.rounded.map Prod.snd).sum = B_B H S A := hspB.2.2.2.2.2.1
  have hpol_eq : ∀ j : Fin LB,
      L.policyAt τ ⟨bStart + j.val, by have := j.isLt; omega⟩ =
      policyOfSlot (validSurvDefaultPolicy entry.As entry.hAs) plan.sched
        (slotIndex LB (B_B H S A) j.val) := fun j =>
    bLaeGOptLearner_phaseB_policy hH hA M.s1 M.r M.r_nonneg M.r_le_one delta hnt τ m hm j
  simp_rw [hpol_eq]
  have hslot_ge := sum_slotIndex_ge (validSurvDefaultPolicy entry.As entry.hAs) plan.sched LB
    (B_B H S A) (by unfold B_B; positivity) (by omega)
    (by rw [hsc_eq]; exact hsum_rnd)
    (fun π => occSA M.s1 M.P (fullKnownSet H S A) π h s a)
    (fun π => occSA_nonneg M.s1 (M.validKernel _) π h s a)
  have hBB_pos : 0 < B_B H S A := by unfold B_B; positivity
  let blkLens : List ℕ := (LB / B_B H S A + LB % B_B H S A) :: List.replicate (B_B H S A - 1) (LB / B_B H S A)
  have hbl_len : blkLens.length = B_B H S A := by simp [blkLens]; omega
  have hbl_sum : blkLens.sum = LB := by
    simp only [blkLens, List.sum_cons, List.sum_replicate, smul_eq_mul]
    have hdiv := Nat.div_add_mod LB (B_B H S A)
    have hmul : (B_B H S A - 1) * (LB / B_B H S A) + LB / B_B H S A = B_B H S A * (LB / B_B H S A) := by
      cases hb : B_B H S A with | zero => omega | succ b' => simp [Nat.succ_mul]
    omega
  have hbl_ge : ∀ b ∈ blkLens, LB / B_B H S A ≤ b := by
    intro b hb; simp only [blkLens, List.mem_cons, List.mem_replicate] at hb
    rcases hb with rfl | ⟨_, rfl⟩ <;> omega
  have hL33 := lemma3_3_block_coverage plan.rounded (plan.muRaw.map Prod.snd) LB (B_B H S A)
    hBB_pos hLB_2BB (by rw [List.length_map]; exact hlen_eq) hsum_rnd
    (by
      intro i hi
      have hi_mu : i < plan.muRaw.length := by omega
      rw [List.getElem_map]
      exact (hspB.2.2.2.2.2.2.1 i hi_mu hi).2.2)
    blkLens hbl_len hbl_sum hbl_ge
    (fun π => occSA M.s1 M.P res.phaseA.KA π h s a)
    (fun π => occSA_nonneg M.s1 (M.validKernel _) π h s a)
  have hLB_rpos : (0 : ℝ) < (LB : ℝ) := by exact_mod_cast hLB_pos
  have hmul_LB := mul_le_mul_of_nonneg_left hL33 (le_of_lt hLB_rpos)
  have hRHS_eq : (LB : ℝ) * ∑ i : Fin plan.rounded.length,
        (((plan.rounded[i.val].2 * (LB / B_B H S A) : ℕ) : ℝ) / (LB : ℝ)) *
          occSA M.s1 M.P res.phaseA.KA plan.rounded[i.val].1 h s a =
      ∑ i : Fin plan.rounded.length,
        ((plan.rounded[i.val].2 * (LB / B_B H S A) : ℕ) : ℝ) *
          occSA M.s1 M.P res.phaseA.KA plan.rounded[i.val].1 h s a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [ne_of_gt hLB_rpos]
  have hmono : (∑ i : Fin plan.rounded.length,
        ((plan.rounded[i.val].2 * (LB / B_B H S A) : ℕ) : ℝ) *
          occSA M.s1 M.P res.phaseA.KA plan.rounded[i.val].1 h s a) ≤
      ∑ i : Fin plan.sched.length,
        ((plan.sched[i.val].2 * (LB / B_B H S A) : ℕ) : ℝ) *
          occSA M.s1 M.P (fullKnownSet H S A) plan.sched[i.val].1 h s a := by
    have hsum_cast : (∑ i : Fin plan.sched.length,
          ((plan.sched[i.val].2 * (LB / B_B H S A) : ℕ) : ℝ) *
            occSA M.s1 M.P (fullKnownSet H S A) plan.sched[i.val].1 h s a) =
        ∑ i : Fin plan.rounded.length,
          ((plan.rounded[i.val].2 * (LB / B_B H S A) : ℕ) : ℝ) *
            occSA M.s1 M.P (fullKnownSet H S A) plan.rounded[i.val].1 h s a :=
      sum_sched_congr hsc_eq (fun e =>
        ((e.2 * (LB / B_B H S A) : ℕ) : ℝ) * occSA M.s1 M.P (fullKnownSet H S A) e.1 h s a)
    rw [hsum_cast]
    refine Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (occSA_mono_known M.s1 (fun _ => Finset.subset_univ _) (M.validKernel _) _ h s a)
        (Nat.cast_nonneg _)
  have hLHS_eq : (∑ i : Fin plan.rounded.length,
        ((plan.muRaw.map Prod.snd)[i.val]'(by rw [List.length_map]; have := i.isLt; omega)) *
          occSA M.s1 M.P res.phaseA.KA plan.rounded[i.val].1 h s a) =
      (plan.muRaw.map (fun e => e.2 * occSA M.s1 M.P res.phaseA.KA e.1 h s a)).sum :=
    sum_rounded_eq_map_sum plan.rounded plan.muRaw hlen_eq
      (fun i hi hi' => (hspB.2.2.2.2.2.2.1 i hi hi').1)
      (fun π => occSA M.s1 M.P res.phaseA.KA π h s a)
  rw [hRHS_eq, hLHS_eq] at hmul_LB
  calc (LB : ℝ) / 4 * (plan.muRaw.map (fun e => e.2 * occSA M.s1 M.P res.phaseA.KA e.1 h s a)).sum
      = (LB : ℝ) * ((1 : ℝ) / 4 *
          (plan.muRaw.map (fun e => e.2 * occSA M.s1 M.P res.phaseA.KA e.1 h s a)).sum) := by ring
    _ ≤ ∑ i : Fin plan.rounded.length,
          ((plan.rounded[i.val].2 * (LB / B_B H S A) : ℕ) : ℝ) *
            occSA M.s1 M.P res.phaseA.KA plan.rounded[i.val].1 h s a := hmul_LB
    _ ≤ ∑ i : Fin plan.sched.length,
          ((plan.sched[i.val].2 * (LB / B_B H S A) : ℕ) : ℝ) *
            occSA M.s1 M.P (fullKnownSet H S A) plan.sched[i.val].1 h s a := hmono
    _ ≤ _ := hslot_ge

-- Phase B Prop-firewall lemma: proves inductive survival of piStar & epoch regret bound opaquely in Prop!
private lemma phaseB_step {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (M : MDP H S A) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hnt : R0Low K H S A + 2 < H * K)
    (ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K)
    (hgood : goodEventTape hH hA M delta ω)
    (m : ℕ) (hm : m + 1 < (buildEpochs K H S A).length)
    (hpiStar : InSurvSet
      (runEpochEntries hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
        (rolloutTape M.s1 (bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta)
          (bLaeGroupOf K H S A hH) ω) m).As
      (piStar M (by omega))) :
    let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
    let τ := rolloutTape M.s1 L (bLaeGroupOf K H S A hH) ω
    let iota := bLaeIota K H S A delta
    InSurvSet (runEpochEntries hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ (m + 1)).As (piStar M (by omega)) ∧
    (∀ π, InSurvSet (runEpochEntries hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ (m + 1)).As π →
      vStarInit M (by omega) (by omega) - trueValInit M (by omega) π ≤
        3 * (H : ℝ) * Bm H S A iota (epochLen (buildEpochs K H S A) m)) := by
  intro L τ iota
  let Km := epochLen (buildEpochs K H S A) m
  let LB := phaseBLen H Km
  let epStart := epochStart (buildEpochs K H S A) m
  let bStart := epStart + phaseATotalLen H Km
  let TN := bLaeTN K H S A delta
  have hsum : (buildEpochs K H S A).sum = K := buildEpochs_sum hH
  have hbound : epStart + Km ≤ K := by
    have := epochStart_add_len_le_sum (buildEpochs K H S A) m (by omega); omega
  let entry := runEpochEntries hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ m
  let res := runExploreEpoch hH M.s1 M.r M.r_nonneg M.r_le_one τ entry.As entry.hAs epStart Km iota TN hbound
  have hPA := phaseA_props hK hH hS hA M hdelta0 hdelta1 hnt ω hgood m hm hbound
  have hL1 := lemma1_schedule_guarantees hK hH hS hA
  have hEp := (hL1.2.2.2.2.1 hnt).2.2.1 m hm
  have hLB_info := explore_epoch_LB_pos hK hH hS hA hnt hm
  have hLB_pos : 0 < LB := hLB_info.1
  have hiota1 : 1 ≤ iota := (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).2.1
  have hTN_spec := (bLaeTN_spec hK hH hS hA hdelta0 hdelta1).1
  have hKm_pos : 0 < Km := hPA.1
  have hB_bound : bStart + LB ≤ K := explore_epoch_phaseB_le_K hH hm
  have hLB_le_K : LB ≤ K := by omega
  have hspB := planPhaseB_spec hK hH hS hA M.s1 res.phaseA.PhatA res.phaseA.KA res.phaseA.hPhatA
    entry.As entry.hAs LB iota hLB_pos hLB_le_K hiota1
  have hB_bern := phaseB_bern hK hH hS hA M hdelta0 hdelta1 hnt ω hgood m hm hbound
  have hB_mu_ge := phaseB_mu_ge hK hH hS hA M hdelta0 hdelta1 hnt ω m hm hbound
  let DB : PhaseBData H S A K :=
    { hH := hH
      hS := hS
      hA := hA
      hK := by omega
      M := M
      As := entry.As
      hAs := entry.hAs
      hpiStar := hpiStar
      KA := res.phaseA.KA
      PhatA := res.phaseA.PhatA
      NA := res.phaseA.NA
      KB := res.KB
      PhatB := res.PhatB
      NB := res.NB
      LB := LB
      Km := Km
      iota := iota
      TN := TN
      muRaw := res.phaseBPlan.muRaw
      hiota := hiota1
      hLB_pos := hLB_pos
      hKm_pos := hKm_pos
      hLB_ge := hEp.2.2.1
      hTN := hTN_spec
      hPhatA := res.phaseA.hPhatA
      hPhatB := res.hPhatB
      hKB_sub := fun h => Finset.filter_subset _ _
      hKB_def := fun h _ s a => by simp [res, runExploreEpoch]
      hNB_le_K := fun h _hh s a hmem => by
        have hmin : NB_min H S iota ≤ res.NB h s a := (Finset.mem_filter.mp hmem).2
        have hpos : 0 < NB_min H S iota := by unfold NB_min; positivity
        have hle_LB : res.NB h s a ≤ LB := by
          dsimp only [res, runExploreEpoch]; exact windowVisitCount_le_len ..
        exact ⟨by omega, le_trans hle_LB hLB_le_K⟩
      hNA_min := hPA.2.1
      hkerA_P := hPA.2.2.1
      hkerA_Phat := hPA.2.2.2.1
      hPsiA_bound := hPA.2.2.2.2.1
      hEscA_bound := hPA.2.2.2.2.2
      hmu_mem := hspB.1
      hmu_sum := hspB.2.1
      hmu_gopt := hspB.2.2.2.1
      hNB_count_lo := fun h hh s a hge => by
        have hmu : (LB : ℝ) / 4 *
            (res.phaseBPlan.muRaw.map (fun e => e.2 * occSA M.s1 M.P res.phaseA.KA e.1 h s a)).sum ≤
            ∑ j : Fin LB,
              occSA M.s1 M.P (fullKnownSet H S A)
                (L.policyAt τ ⟨bStart + j.val, by have := j.isLt; omega⟩) h s a :=
          hB_mu_ge h hh s a
        have h8 : 8 * (iota : ℝ) ≤ ∑ j : Fin LB,
            occSA M.s1 M.P (fullKnownSet H S A)
              (L.policyAt τ ⟨bStart + j.val, by have := j.isLt; omega⟩) h s a := by
          have hmul := mul_le_mul_of_nonneg_left hge (show 0 ≤ (LB : ℝ) / 4 by positivity)
          have hcancel : (LB : ℝ) / 4 * (32 * (iota : ℝ) / (LB : ℝ)) = 8 * (iota : ℝ) := by
            have hLB_ne : (LB : ℝ) ≠ 0 := by exact_mod_cast (by omega : LB ≠ 0)
            field_simp; ring
          linarith only [hmu, hmul, hcancel]
        have hcnt := hgood.1.2 ⟨m, by omega⟩ ⟨h.val, by omega⟩ s a h8
        have hN_eq : (res.NB h s a : ℝ) = ∑ j : Fin LB,
            if epState M.s1 (τ ⟨bStart + j.val, by have := j.isLt; omega⟩) h = s ∧
               L.policyAt τ ⟨bStart + j.val, by have := j.isLt; omega⟩ h s = a
            then (1 : ℝ) else 0 := by
          have hNB_eq : res.NB h s a = windowVisitCount M.s1 τ bStart LB hB_bound
              (fun j => L.policyAt τ ⟨bStart + j.val, by have := j.isLt; omega⟩) h s a := by
            unfold res runExploreEpoch; dsimp only
            congr 1; funext j
            exact (bLaeGOptLearner_phaseB_policy hH hA M.s1 M.r M.r_nonneg M.r_le_one delta hnt τ m hm j).symm
          rw [hNB_eq]; unfold windowVisitCount; rw [Finset.sum_boole]
        have hcnt' : (∑ j : Fin LB,
            occSA M.s1 M.P (fullKnownSet H S A)
              (L.policyAt τ ⟨bStart + j.val, by have := j.isLt; omega⟩) h s a) / 2 ≤
            (res.NB h s a : ℝ) := by
          rw [hN_eq]; exact hcnt
        linarith only [hcnt', hmu]
      hB_trans_2 := fun h hh s a hmem s' => by
        have hmin : NB_min H S iota ≤ res.NB h s a := (Finset.mem_filter.mp hmem).2
        have hn_pos : (0 : ℝ) < (res.NB h s a : ℝ) := by
          have : 0 < NB_min H S iota := by unfold NB_min; positivity
          exact_mod_cast (by omega : 0 < res.NB h s a)
        exact (lemma6_2_transitions hH (M.P_nonneg h s a s') ((res.hPhatB h s a hmem).1 s')
          (Nat.cast_nonneg iota) hn_pos (hB_bern h hh s a hmem s')).2.1
      hB_trans_4H := fun h hh s a hmem s' => by
        have hmin : NB_min H S iota ≤ res.NB h s a := (Finset.mem_filter.mp hmem).2
        have hn_pos : (0 : ℝ) < (res.NB h s a : ℝ) := by
          have : 0 < NB_min H S iota := by unfold NB_min; positivity
          exact_mod_cast (by omega : 0 < res.NB h s a)
        exact (lemma6_2_transitions hH (M.P_nonneg h s a s') ((res.hPhatB h s a hmem).1 s')
          (Nat.cast_nonneg iota) hn_pos (hB_bern h hh s a hmem s')).2.2.1
      hB_ip_pHat := fun h hh s a hmem V hV => by
        have hmin : NB_min H S iota ≤ res.NB h s a := (Finset.mem_filter.mp hmem).2
        have hn_pos : (0 : ℝ) < (res.NB h s a : ℝ) := by
          have : 0 < NB_min H S iota := by unfold NB_min; positivity
          exact_mod_cast (by omega : 0 < res.NB h s a)
        exact (lemma6_3_inner_product hH (M.P_nonneg h s a) (M.P_sum_one h s a)
          (res.hPhatB h s a hmem).1 (res.hPhatB h s a hmem).2 (Nat.cast_nonneg iota) hn_pos hV
          (hB_bern h hh s a hmem)).1
      hB_ip_p := fun h hh s a hmem V hV => by
        have hmin : NB_min H S iota ≤ res.NB h s a := (Finset.mem_filter.mp hmem).2
        have hn_pos : (0 : ℝ) < (res.NB h s a : ℝ) := by
          have : 0 < NB_min H S iota := by unfold NB_min; positivity
          exact_mod_cast (by omega : 0 < res.NB h s a)
        exact (lemma6_3_inner_product hH (M.P_nonneg h s a) (M.P_sum_one h s a)
          (res.hPhatB h s a hmem).1 (res.hPhatB h s a hmem).2 (Nat.cast_nonneg iota) hn_pos hV
          (hB_bern h hh s a hmem)).2 }
  have hL9 := lemma9_optimism_pessimism DB.hH DB.hS (by omega) DB.hK DB.hiota DB.hTN
    DB.M DB.As DB.hAs DB.hpiStar DB.KB DB.PhatB DB.hPhatB DB.NB DB.hNB_le_K
    (fun h hh s a hm => DB.hB_ip_pHat h hh s a hm (vStar M (by omega) ⟨h.val + 1, hh⟩)
      (fun s' => trueVal_bounds M (piStar M (by omega)) ⟨h.val + 1, hh⟩ s'))
  have hAsNext_eq : (runEpochEntries hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ (m + 1)).As =
      ebElimNext M entry.As entry.hAs res.KB res.PhatB res.NB iota TN := by
    simp only [runEpochEntries, dif_pos hm]
    exact ebElimNext_congr_r (dummyMDP M.s1 M.r M.r_nonneg M.r_le_one) M rfl
      entry.As entry.hAs res.KB res.PhatB res.NB iota TN
  refine ⟨?_, fun π hπ => ?_⟩
  · rw [hAsNext_eq]; exact hL9.2.2.2.2.2.1
  · rw [hAsNext_eq] at hπ
    exact lemma13_epoch_regret DB π hπ

-- Inductive survival of piStar and per-epoch regret bound on goodEventTape!
lemma goodEvent_epoch_induction {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (M : MDP H S A) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hnt : R0Low K H S A + 2 < H * K)
    (ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K)
    (hgood : goodEventTape hH hA M delta ω) :
    let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
    let τ := rolloutTape M.s1 L (bLaeGroupOf K H S A hH) ω
    let iota := bLaeIota K H S A delta
    ∀ m, m < (buildEpochs K H S A).length →
      InSurvSet (runEpochEntries hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ m).As (piStar M (by omega)) ∧
      (1 ≤ m → ∀ π, InSurvSet (runEpochEntries hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ m).As π →
        vStarInit M (by omega) (by omega) - trueValInit M (by omega) π ≤
          3 * (H : ℝ) * Bm H S A iota (epochLen (buildEpochs K H S A) (m - 1))) := by
  intro L τ iota m
  induction m with
  | zero =>
    intro _
    refine ⟨fun h s => Finset.mem_univ _, fun h1 => by omega⟩
  | succ m' ih =>
    intro hm_lt
    have hstep := phaseB_step hK hH hS hA M hdelta0 hdelta1 hnt ω hgood m' hm_lt (ih (by omega)).1
    exact ⟨hstep.1, fun _ π hπ => by simpa only [Nat.add_sub_cancel] using hstep.2 π hπ⟩

-- Exact episodic regret R_K = sum_{k=1}^K (V* - V^{pi_k}).
noncomputable def regret {K H S A : ℕ} (hH : 0 < H) (hA : 0 < A) (M : MDP H S A)
    (L : CausalLearner K H S A) (τ : TrajSpace K H S) : ℝ :=
  ∑ k : Fin K, (vStarInit M hH hA - trueValInit M hH (L.policyAt τ k))

-- Exact Theorem 1.2 regret bound on goodEventTape in the nontrivial regime!
lemma goodEvent_regret_bound {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (M : MDP H S A) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hnt : R0Low K H S A + 2 < H * K)
    (ω : TapeSpace ((buildEpochs K H S A).length * H + 1) H S A K)
    (hgood : goodEventTape hH hA M delta ω) :
    let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
    let τ := rolloutTape M.s1 L (bLaeGroupOf K H S A hH) ω
    let iota := bLaeIota K H S A delta
    regret (by omega) (by omega) M L τ ≤
      (1 + ((ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9 : ℕ) : ℝ) *
        (30000 * Real.sqrt (iota : ℝ) + 60000000 * (iota : ℝ))) *
      (Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ)) +
        (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (K : ℝ) ^ ((1 : ℝ) / 4)) := by
  intro L τ iota
  let epochs := buildEpochs K H S A
  have hsum : epochs.sum = K := buildEpochs_sum hH
  have hL1 := lemma1_schedule_guarantees hK hH hS hA
  have hNT := hL1.2.2.2.2.1 hnt
  have hind := goodEvent_epoch_induction hK hH hS hA M hdelta0 hdelta1 hnt ω hgood
  have hR0_nn : 0 ≤ R0 K H S A := by have := R0_ge_1217 hK hH hS hA; linarith
  have hfib_card : ∀ m : Fin epochs.length,
      (Finset.univ.filter (fun k : Fin K => findEpoch epochs k.val = m.val)).card = epochLen epochs m.val := by
    intro m
    have hbound : epochStart epochs m.val + epochLen epochs m.val ≤ K := by
      have := epochStart_add_len_le_sum epochs m.val m.isLt; omega
    conv_rhs => rw [← Fintype.card_fin (epochLen epochs m.val)]
    symm
    apply Finset.card_bij (fun (j : Fin (epochLen epochs m.val)) _ =>
      (⟨epochStart epochs m.val + j.val, by have := j.isLt; omega⟩ : Fin K))
    · intro j _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _,
        findEpoch_unique epochs m.isLt (by dsimp only; omega) (by dsimp only; have := j.isLt; omega)⟩
    · intro j1 _ j2 _ heq
      have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
    · intro k hk
      have hfeq := (Finset.mem_filter.mp hk).2
      obtain ⟨_, hlo, hhi⟩ := findEpoch_spec epochs k.val (by rw [hsum]; exact k.isLt)
      rw [hfeq] at hlo hhi
      exact ⟨⟨k.val - epochStart epochs m.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  have hreg_split : regret (by omega) (by omega) M L τ =
      ∑ m : Fin epochs.length,
        ∑ k ∈ Finset.univ.filter (fun k : Fin K => findEpoch epochs k.val = m.val),
          (vStarInit M (by omega) (by omega) - trueValInit M (by omega) (L.policyAt τ k)) := by
    unfold regret
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun k : Fin K => (⟨findEpoch epochs k.val, (findEpoch_spec epochs k.val (by rw [hsum]; exact k.isLt)).1⟩ : Fin epochs.length))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k; simp [Fin.ext_iff]
  rw [hreg_split]
  have hEp0 : ∀ m : Fin epochs.length, m.val = 0 →
      (∑ k ∈ Finset.univ.filter (fun k : Fin K => findEpoch epochs k.val = m.val),
        (vStarInit M (by omega) (by omega) - trueValInit M (by omega) (L.policyAt τ k))) ≤
      R0 K H S A := by
    intro m hm0
    have hpt : ∀ k : Fin K,
        vStarInit M (by omega) (by omega) - trueValInit M (by omega) (L.policyAt τ k) ≤ (H : ℝ) := by
      intro k
      have hv := trueVal_bounds M (piStar M (by omega)) ⟨0, by omega⟩ M.s1
      have htv := trueVal_bounds M (L.policyAt τ k) ⟨0, by omega⟩ M.s1
      unfold vStarInit trueValInit
      linarith only [hv.2, htv.1]
    calc _ ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin K => findEpoch epochs k.val = m.val), (H : ℝ) :=
          Finset.sum_le_sum fun k _ => hpt k
      _ = ((epochLen epochs m.val : ℕ) : ℝ) * (H : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hfib_card m]
      _ = (H : ℝ) * ((epochs.getD 0 0 : ℕ) : ℝ) := by rw [hm0]; unfold epochLen; ring
      _ ≤ R0 K H S A := hNT.1
  have hEpPos : ∀ m : Fin epochs.length, 1 ≤ m.val →
      (∑ k ∈ Finset.univ.filter (fun k : Fin K => findEpoch epochs k.val = m.val),
        (vStarInit M (by omega) (by omega) - trueValInit M (by omega) (L.policyAt τ k))) ≤
      (30000 * Real.sqrt (iota : ℝ) + 60000000 * (iota : ℝ)) * R0 K H S A := by
    intro m hm1
    have hpt : ∀ k ∈ Finset.univ.filter (fun k : Fin K => findEpoch epochs k.val = m.val),
        vStarInit M (by omega) (by omega) - trueValInit M (by omega) (L.policyAt τ k) ≤
        3 * (H : ℝ) * Bm H S A iota (epochLen epochs (m.val - 1)) := by
      intro k hk
      have hfeq : findEpoch epochs k.val = m.val := (Finset.mem_filter.mp hk).2
      have hmem := bLaeGOptLearner_policy_mem_surv hK hH hS hA M.s1 M.r M.r_nonneg M.r_le_one
        hdelta0 hdelta1 hnt τ k
      dsimp only at hmem
      have hmem' : InSurvSet (runEpochEntries hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ m.val).As
          (L.policyAt τ k) := by
        have hfeq' : findEpoch (buildEpochs K H S A) k.val = m.val := hfeq
        rw [hfeq'] at hmem
        exact hmem
      exact (hind m.val m.isLt).2 hm1 _ hmem'
    have hsum_ep : (∑ k ∈ Finset.univ.filter (fun k : Fin K => findEpoch epochs k.val = m.val),
        (vStarInit M (by omega) (by omega) - trueValInit M (by omega) (L.policyAt τ k))) ≤
        ((epochLen epochs m.val : ℕ) : ℝ) *
          (3 * (H : ℝ) * Bm H S A iota (epochLen epochs (m.val - 1))) := by
      calc _ ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin K => findEpoch epochs k.val = m.val),
            (3 * (H : ℝ) * Bm H S A iota (epochLen epochs (m.val - 1))) :=
          Finset.sum_le_sum hpt
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hfib_card m]
    have hm_prev : (m.val - 1) + 1 < epochs.length := by have := m.isLt; omega
    have hrat := hNT.2.1 (m.val - 1) hm_prev
    have hm_eq : (m.val - 1) + 1 = m.val := by omega
    rw [hm_eq] at hrat
    set Km := epochLen epochs m.val
    set Kprev := epochLen epochs (m.val - 1)
    have hKprev_pos : (0 : ℝ) < (Kprev : ℝ) := by
      have hK1 := (lemma1_2a hK hH hS hA hnt).2.2.2.2.1
      have hkm := (hNT.2.2.1 (m.val - 1) hm_prev).1
      exact_mod_cast (by dsimp only [Kprev, epochLen, epochs] at hkm ⊢; omega : 0 < Kprev)
    have hrat1 : (Km : ℝ) / Real.sqrt (Kprev : ℝ) ≤ R0 K H S A / D1 H S A := hrat.1
    have hrat2 : (Km : ℝ) / (Kprev : ℝ) ≤ R0 K H S A / D2 H S A := hrat.2
    have hH_rpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hS_rpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
    have hA_rpos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have hD1_pos : 0 < D1 H S A := by unfold D1; positivity
    have hD2_pos : 0 < D2 H S A := by unfold D2 D2Nat; push_cast; positivity
    have hterm1 : (Km : ℝ) * (3 * (H : ℝ) * (10000 * Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (iota : ℝ) / (Kprev : ℝ)))) ≤
        30000 * Real.sqrt (iota : ℝ) * R0 K H S A := by
      have hsq_split : (H : ℝ) * Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (iota : ℝ) / (Kprev : ℝ)) =
          D1 H S A * Real.sqrt (iota : ℝ) / Real.sqrt (Kprev : ℝ) := by
        unfold D1
        rw [Real.sqrt_div (by positivity), mul_div_assoc']
        congr 1
        have hH_eq : (H : ℝ) = Real.sqrt ((H : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg H)).symm
        conv_lhs => arg 1; rw [hH_eq]
        rw [← Real.sqrt_mul (by positivity),
            show (H : ℝ) ^ 2 * ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (iota : ℝ)) =
              ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ)) * (iota : ℝ) by ring,
            Real.sqrt_mul (by positivity)]
      have hlhs : (Km : ℝ) * (3 * (H : ℝ) * (10000 * Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (iota : ℝ) / (Kprev : ℝ)))) =
          30000 * Real.sqrt (iota : ℝ) * D1 H S A * ((Km : ℝ) / Real.sqrt (Kprev : ℝ)) := by
        have h1 : (Km : ℝ) * (3 * (H : ℝ) * (10000 * Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (iota : ℝ) / (Kprev : ℝ)))) =
            30000 * (Km : ℝ) * ((H : ℝ) * Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (iota : ℝ) / (Kprev : ℝ))) := by ring
        rw [h1, hsq_split]; ring
      rw [hlhs]
      have hmul := mul_le_mul_of_nonneg_left hrat1 (show 0 ≤ 30000 * Real.sqrt (iota : ℝ) * D1 H S A by positivity)
      have hcancel : 30000 * Real.sqrt (iota : ℝ) * D1 H S A * (R0 K H S A / D1 H S A) =
          30000 * Real.sqrt (iota : ℝ) * R0 K H S A := by field_simp [ne_of_gt hD1_pos]
      linarith only [hmul, hcancel]
    have hterm2 : (Km : ℝ) * (3 * (H : ℝ) * (20000000 * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (iota : ℝ) / (Kprev : ℝ))) ≤
        60000000 * (iota : ℝ) * R0 K H S A := by
      have hlhs : (Km : ℝ) * (3 * (H : ℝ) * (20000000 * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (iota : ℝ) / (Kprev : ℝ))) =
          60000000 * (iota : ℝ) * D2 H S A * ((Km : ℝ) / (Kprev : ℝ)) := by
        unfold D2 D2Nat; push_cast; ring
      rw [hlhs]
      have hmul := mul_le_mul_of_nonneg_left hrat2 (show 0 ≤ 60000000 * (iota : ℝ) * D2 H S A by positivity)
      have hcancel : 60000000 * (iota : ℝ) * D2 H S A * (R0 K H S A / D2 H S A) =
          60000000 * (iota : ℝ) * R0 K H S A := by field_simp [ne_of_gt hD2_pos]
      linarith only [hmul, hcancel]
    have hBm_expand : (Km : ℝ) * (3 * (H : ℝ) * Bm H S A iota Kprev) =
        (Km : ℝ) * (3 * (H : ℝ) * (10000 * Real.sqrt ((H : ℝ) ^ 3 * (S : ℝ) ^ 2 * (A : ℝ) * (iota : ℝ) / (Kprev : ℝ)))) +
        (Km : ℝ) * (3 * (H : ℝ) * (20000000 * (H : ℝ) ^ 5 * (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (iota : ℝ) / (Kprev : ℝ))) := by
      unfold Bm; ring
    linarith only [hsum_ep, hBm_expand, hterm1, hterm2]
  have hM1 : 1 ≤ epochs.length := hL1.2.1
  let m0 : Fin epochs.length := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m0)]
  have h0 := hEp0 m0 rfl
  have hrest : (∑ m ∈ Finset.univ.erase m0,
        ∑ k ∈ Finset.univ.filter (fun k : Fin K => findEpoch epochs k.val = m.val),
          (vStarInit M (by omega) (by omega) - trueValInit M (by omega) (L.policyAt τ k))) ≤
      ((epochs.length - 1 : ℕ) : ℝ) *
        ((30000 * Real.sqrt (iota : ℝ) + 60000000 * (iota : ℝ)) * R0 K H S A) := by
    calc _ ≤ ∑ _m ∈ Finset.univ.erase m0,
          ((30000 * Real.sqrt (iota : ℝ) + 60000000 * (iota : ℝ)) * R0 K H S A) := by
          refine Finset.sum_le_sum fun m hm => hEpPos m ?_
          have hne := (Finset.mem_erase.mp hm).1
          by_contra hz
          exact hne (Fin.ext (by dsimp only [m0]; omega))
      _ = ((Finset.univ.erase m0).card : ℝ) *
            ((30000 * Real.sqrt (iota : ℝ) + 60000000 * (iota : ℝ)) * R0 K H S A) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ m0), Finset.card_univ, Fintype.card_fin]
  have hM_le : ((epochs.length - 1 : ℕ) : ℝ) ≤
      ((ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9 : ℕ) : ℝ) := by
    have hM := hNT.2.2.2
    exact_mod_cast (by dsimp only [epochs]; omega : epochs.length - 1 ≤ ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9)
  have hfac_nn : 0 ≤ (30000 * Real.sqrt (iota : ℝ) + 60000000 * (iota : ℝ)) * R0 K H S A := by positivity
  have hrest2 := le_trans hrest (mul_le_mul_of_nonneg_right hM_le hfac_nn)
  have hR0_def : R0 K H S A =
      Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ)) +
        (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (K : ℝ) ^ ((1 : ℝ) / 4) := rfl
  rw [← hR0_def]
  linarith only [h0, hrest2]

-- ============================================================================
-- Section 3: Theorem 1 Part 2 (Both Regimes on trajProb) & Bundled Theorem 1
-- ============================================================================

-- Theorem 1 Part 2: Exact high-probability regret bound on trajProb for ALL K, H, S, A >= 2!
theorem bLaeGOpt_regret_bound {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (M : MDP H S A) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
    let iota := bLaeIota K H S A delta
    let regGood : TrajSpace K H S → Prop := fun τ =>
      regret (by omega) (by omega) M L τ ≤
        (1 + ((ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9 : ℕ) : ℝ) *
          (30000 * Real.sqrt (iota : ℝ) + 60000000 * (iota : ℝ))) *
        (Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ)) +
          (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (K : ℝ) ^ ((1 : ℝ) / 4))
    ∀ [DecidablePred regGood],
      1 - delta ≤ ∑ τ ∈ Finset.univ.filter regGood, trajProb M L τ := by
  classical
  intro L iota regGood _
  have hL1 := lemma1_schedule_guarantees hK hH hS hA
  have hiota1 : 1 ≤ iota := (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).2.1
  by_cases htriv : H * K ≤ R0Low K H S A + 2
  · have htriv_all : ∀ τ : TrajSpace K H S, regGood τ := by
      intro τ
      have hreg_HK : regret (by omega) (by omega) M L τ ≤ (H : ℝ) * (K : ℝ) := by
        unfold regret
        calc ∑ k : Fin K, (vStarInit M (by omega) (by omega) - trueValInit M (by omega) (L.policyAt τ k))
            ≤ ∑ _k : Fin K, (H : ℝ) := Finset.sum_le_sum fun k _ => by
              have hv := trueVal_bounds M (piStar M (by omega)) ⟨0, by omega⟩ M.s1
              have htv := trueVal_bounds M (L.policyAt τ k) ⟨0, by omega⟩ M.s1
              unfold vStarInit trueValInit; linarith only [hv.2, htv.1]
          _ = (K : ℝ) * (H : ℝ) := by simp [nsmul_eq_mul]
          _ = (H : ℝ) * (K : ℝ) := by ring
      have h2R0 : (H : ℝ) * (K : ℝ) ≤ 2 * R0 K H S A := (hL1.2.2.2.1 htriv).2.1
      have hR0_nn : 0 ≤ R0 K H S A := by have := R0_ge_1217 hK hH hS hA; linarith
      have hpref_ge2 : (2 : ℝ) ≤ 1 + ((ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9 : ℕ) : ℝ) *
          (30000 * Real.sqrt (iota : ℝ) + 60000000 * (iota : ℝ)) := by
        have h9 : (9 : ℝ) ≤ ((ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.le_add_left 9 _)
        have hi1 : (1 : ℝ) ≤ (iota : ℝ) := by exact_mod_cast hiota1
        have hsq : 0 ≤ Real.sqrt (iota : ℝ) := Real.sqrt_nonneg _
        nlinarith only [h9, hi1, hsq]
      have hmul := mul_le_mul_of_nonneg_right hpref_ge2 hR0_nn
      change regret (by omega) (by omega) M L τ ≤ _ * R0 K H S A
      linarith only [hreg_HK, h2R0, hmul]
    have hfilt : Finset.univ.filter regGood = Finset.univ := by
      ext τ; simp [htriv_all τ]
    rw [hfilt, trajProb_sum_one (by omega) M L]
    linarith only [hdelta0]
  · push_neg at htriv
    have hL5 := lemma5_good_event_prob hK hH hS hA M hdelta0 hdelta1 htriv
    let grp := bLaeGroupOf K H S A hH
    have hsub : Finset.univ.filter (goodEventTape (K := K) hH hA M delta) ⊆
        Finset.univ.filter (fun ω => regGood (rolloutTape M.s1 L grp ω)) := by
      intro ω hω
      rw [Finset.mem_filter] at hω ⊢
      exact ⟨Finset.mem_univ _, goodEvent_regret_bound hK hH hS hA M hdelta0 hdelta1 htriv ω hω.2⟩
    calc 1 - delta
        ≤ ∑ ω ∈ Finset.univ.filter (goodEventTape (K := K) hH hA M delta), tapeProb M ω := hL5
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => regGood (rolloutTape M.s1 L grp ω)), tapeProb M ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => tapeProb_nonneg M ω)
      _ = ∑ τ ∈ Finset.univ.filter regGood, trajProb M L τ :=
          tapeProb_event_eq_trajProb M L grp regGood

-- Complete Theorem 1 (Main Result of FRL-574): Parts 1, 2, and 3 bundled together!
theorem theorem1_main {K H S A : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (M : MDP H S A) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    let U := preScheduledBoundaries K H S A
    let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
    let iota := bLaeIota K H S A delta
    let regGood : TrajSpace K H S → Prop := fun τ =>
      regret (by omega) (by omega) M L τ ≤
        (1 + ((ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9 : ℕ) : ℝ) *
          (30000 * Real.sqrt (iota : ℝ) + 60000000 * (iota : ℝ))) *
        (Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ)) +
          (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (K : ℝ) ^ ((1 : ℝ) / 4))
    -- (1) Pre-scheduled deterministic switching grid U depending only on (K, H, S, A):
    (U ⊆ Finset.Icc 2 K ∧
      (∀ τ : TrajSpace K H S, switchCount L τ ≤ U.card) ∧
      (U.card : ℝ) ≤ 66 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
        (1 + Real.log (Real.log ((K * H : ℕ) : ℝ)))) ∧
    -- (2) High-probability regret bound >= 1 - delta on exact trajectory distribution:
    (iota = ceilLog2Real (12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta) ∧
      ∀ [DecidablePred regGood],
        1 - delta ≤ ∑ τ ∈ Finset.univ.filter regGood, trajProb M L τ) ∧
    -- (3) Deterministic polynomial-time unit-cost field-operation & comparison work bound:
    (∀ τ : TrajSpace K H S,
      bLaeGOptTotalWork hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ ≤
      120000 * (K * H +
        (ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 10) *
          (H ^ 4 * S ^ 4 * A ^ 4 * (Nat.log 2 (K + 2) + 2) +
           H * S ^ 2 * A * (Nat.log 2 (3 * H * S * K * iota + 2) + 12)) +
        iota + 100)) := by
  intro U L iota regGood
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact (lemma1_schedule_guarantees hK hH hS hA).2.2.1
  · intro τ; exact (bLaeGOpt_switchCount_bound hK hH hS hA M.s1 M.r M.r_nonneg M.r_le_one delta τ).2.1
  · exact (lemma1_schedule_guarantees hK hH hS hA).2.2.2.2.2.2
  · exact (bLaeIota_spec hK hH hS hA hdelta0 hdelta1).1
  · intro _; exact bLaeGOpt_regret_bound hK hH hS hA M hdelta0 hdelta1
  · intro τ; exact bLaeGOpt_totalWork_bound hK hH hS hA M.s1 M.r M.r_nonneg M.r_le_one hdelta0 hdelta1 τ

-- ============================================================================
-- Section 4: Public Certification Targets (FrontierRL.LowSwitch574.Certificate)
-- ============================================================================

namespace Certificate

def scheduleSpec : Prop :=
  ∀ {K H S A : ℕ}, 2 ≤ K → 2 ≤ H → 2 ≤ S → 2 ≤ A →
    let epochs := buildEpochs K H S A
    let U := preScheduledBoundaries K H S A
    epochs.sum = K ∧
    1 ≤ epochs.length ∧
    U ⊆ Finset.Icc 2 K ∧
    (U.card : ℝ) ≤ 66 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
      (1 + Real.log (Real.log ((K * H : ℕ) : ℝ))) ∧
    (buildEpochsWork K H S A).1 = epochs ∧
    (buildEpochsWork K H S A).2 ≤
      (epochs.length + 2) * (1000 * (Nat.log 2 (H * S * A * K + 2) + 2))

theorem checkedSchedule : scheduleSpec := by
  intro K H S A hK hH hS hA epochs U
  have h1 := lemma1_schedule_guarantees hK hH hS hA
  have h2 := buildEpochsWork_spec hK hH hS hA
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2.2.2, h2.1, h2.2⟩

def fwDesignSpec : Prop :=
  ∀ {H S A D : ℕ}, 1 ≤ D →
    ∀ {As : SurvSet H S A} {xOf : Policy H S A → Fin D → ℝ},
    (∀ π i, 0 ≤ xOf π i ∧ xOf π i ≤ 1) →
    ∀ (oracle : DesignOracle H S A D As xOf) {eta : ℝ}, 0 < eta →
    ∀ (π0 : Policy H S A), InSurvSet As π0 → ∀ (ops0 : ℕ),
    let res := fwDesignWork oracle eta π0 (xOf π0) ops0
    res.1.length ≤ Nat.floor (40 * (D : ℝ) * Real.log (1 + 1 / eta)) + 1 ∧
    (∀ e ∈ res.1, InSurvSet As e.1 ∧ e.2.1 = xOf e.1 ∧ 0 < e.2.2) ∧
    (res.1.map (fun e => e.2.2)).sum = 1 ∧
    (∀ i : Fin D, (res.1.map (fun e => e.2.2 * e.2.1 i)).sum = res.2.1 i) ∧
    (∀ π, InSurvSet As π → ∑ i : Fin D, xOf π i / (res.2.1 i + eta) ≤ 2 * (D : ℝ)) ∧
    res.2.2 ≤ ops0 + (Nat.floor (40 * (D : ℝ) * Real.log (1 + 1 / eta)) + 1) *
      (oracle.workBound + 8 * D + 8) + 1

theorem checkedFWDesign : fwDesignSpec := by
  intro H S A D hD As xOf hx oracle eta heta π0 hπ0 ops0
  exact lemma2_fwDesign hD hx oracle heta π0 hπ0 ops0

def caratheodoryAndForkSpec : Prop :=
  (∀ {H S A D : ℕ} (entries : List (Policy H S A × (Fin D → ℝ) × ℝ)),
    (∀ e ∈ entries, 0 < e.2.2) →
    let res := caratheodoryReduceWork entries
    res.1.length ≤ D + 1 ∧
    (res.1.map (fun e => e.2.2)).sum = (entries.map (fun e => e.2.2)).sum ∧
    (∀ i : Fin D, (res.1.map (fun e => e.2.2 * e.2.1 i)).sum =
      (entries.map (fun e => e.2.2 * e.2.1 i)).sum) ∧
    res.2 ≤ entries.length * (20 * (D + 2) ^ 3 + 1)) ∧
  (∀ {H S A : ℕ}, 0 < A → ∀ (s1 : Fin S) {P : Fin H → Fin S → Fin A → Fin S → ℝ}
    {Kset : KnownSet H S A}, ValidKernel P (fullKnownSet H S A) →
    ∀ (As : SurvSet H S A) (hAs : ValidSurvSet As) (h : Fin H)
      (policies : List (Policy H S A × ℕ)) (weights : List ℝ) (L : ℕ),
      2 * B_A_stage S A ≤ L →
      (hlen : policies.length = weights.length) →
      (∀ i (hi : i < policies.length),
        (1 : ℝ) / 2 * (weights[i]'(by omega)) ≤
          ((policies[i]'hi).2 : ℝ) / ((2 * (S + 1) : ℕ) : ℝ)) →
      ∀ (s : Fin S) (a : Fin A), a ∈ As h s →
        let ell := L / B_A_stage S A
        (1 : ℝ) / (4 * (A : ℝ)) *
          (∑ i : Fin policies.length, (weights[i.val]'(by have := i.isLt; omega)) *
            occState s1 P Kset (policies[i.val].1) h s) ≤
        ∑ i : Fin policies.length, ∑ r : Fin A,
          (((policies[i.val].2 * ell : ℕ) : ℝ) / (L : ℝ)) *
            occSA s1 P (fullKnownSet H S A) (forkPolicy As hAs h (policies[i.val].1) r) h s a)

theorem checkedCaratheodoryAndFork : caratheodoryAndForkSpec := by
  constructor
  · intro H S A D entries hpos
    have h := lemma3_1_caratheodory entries hpos
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro H S A hA s1 P Kset hP As hAs h pols wts L hL hlen hrat s a ha
    have h := corollary4_forked_coverage (Kset := Kset) hA s1 hP As hAs h pols wts L hL hlen hrat s a ha
    exact le_trans h.1 h.2

def concentrationSpec : Prop :=
  ∀ {K H S A : ℕ}, 2 ≤ K → (hH : 2 ≤ H) → 2 ≤ S → (hA : 2 ≤ A) →
    ∀ (M : MDP H S A) {delta : ℝ}, 0 < delta → delta < 1 →
    R0Low K H S A + 2 < H * K →
    ∀ [DecidablePred (goodEventTape (K := K) hH hA M delta)],
      1 - delta ≤ ∑ ω ∈ Finset.univ.filter (goodEventTape (K := K) hH hA M delta), tapeProb M ω

theorem checkedConcentration : concentrationSpec := by
  intro K H S A hK hH hS hA M delta hdelta0 hdelta1 hnt _
  exact lemma5_good_event_prob hK hH hS hA M hdelta0 hdelta1 hnt

def phaseASpec : Prop :=
  ∀ {H S A : ℕ} (D : PhaseAData H S A),
    (∀ π, InSurvSet D.As π →
      invCountPot D.s1 D.PhatA D.KA D.NA π (H - 1) ≤
        260 * Real.exp 1 ^ 2 * (H : ℝ) ^ 2 * (S : ℝ) * (A : ℝ) / (D.Km : ℝ)) ∧
    (∀ π, InSurvSet D.As π →
      (∑ t ∈ Finset.range (H - 1),
        if ht : t < H then
          ∑ s : Fin S, ∑ a : Fin A,
            if (s, a) ∉ D.KA ⟨t, ht⟩ then occSA D.s1 D.P D.KA π ⟨t, ht⟩ s a else 0
        else 0) ≤
      620000 * (H : ℝ) ^ 4 * (S : ℝ) ^ 3 * (A : ℝ) * (D.iota : ℝ) / (D.Km : ℝ))

theorem checkedPhaseA : phaseASpec :=
  fun D => ⟨(lemma8_1_phaseA_potential D).2, lemma8_2_phaseA_escape D⟩

def newtonAndElimSpec : Prop :=
  (∀ {H S K iota N TN : ℕ}, 2 ≤ H → 2 ≤ S → 1 ≤ K → 1 ≤ iota → 1 ≤ N → N ≤ K →
    ∀ {X : ℝ}, 0 ≤ X → X ≤ 4 * (H : ℝ) ^ 2 * (S : ℝ) * (iota : ℝ) →
    (1024 : ℝ) * (3 * (H : ℝ) * (S : ℝ) * (K : ℝ) * (iota : ℝ)) ≤ (2 : ℝ) ^ TN →
    let eps : ℝ := (H : ℝ) * (S : ℝ) * (iota : ℝ) / (N : ℝ)
    let res := sqrtUpperWork X eps TN
    Real.sqrt X ≤ res.1 ∧
    res.1 ≤ newtonGam * Real.sqrt X + newtonGam * eps ∧
    (∀ t ≤ TN, eps ≤ (sqrtUpperLoop (X + eps * eps) (max 1 (X + eps * eps)) t).1) ∧
    res.2 = 3 * TN + 4) ∧
  (∀ {H S A K : ℕ} (D : PhaseBData H S A K) (π : Policy H S A),
    InSurvSet (ebElimNext D.M D.As D.hAs D.KB D.PhatB D.NB D.iota D.TN) π →
    vStarInit D.M (by have := D.hH; omega) (by have := D.hA; omega) -
      trueValInit D.M (by have := D.hH; omega) π ≤
    3 * (H : ℝ) * Bm H S A D.iota D.Km)

theorem checkedNewtonAndElim : newtonAndElimSpec := by
  constructor
  · intro H S K iota N TN hH hS hK hiota hN1 hNK X hX0 hXle hTN
    exact lemma9a_sqrtUpper hH hS hK hiota hN1 hNK hX0 hXle hTN
  · intro H S A K D π hπ
    exact lemma13_epoch_regret D π hπ

def mainTheoremSpec : Prop :=
  ∀ {K H S A : ℕ}, 2 ≤ K → (hH : 2 ≤ H) → 2 ≤ S → (hA : 2 ≤ A) →
    ∀ (M : MDP H S A) {delta : ℝ}, 0 < delta → delta < 1 →
    let U := preScheduledBoundaries K H S A
    let L := bLaeGOptLearner (K := K) hH hA M.s1 M.r M.r_nonneg M.r_le_one delta
    let iota := bLaeIota K H S A delta
    let regGood : TrajSpace K H S → Prop := fun τ =>
      regret (by omega) (by omega) M L τ ≤
        (1 + ((ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 9 : ℕ) : ℝ) *
          (30000 * Real.sqrt (iota : ℝ) + 60000000 * (iota : ℝ))) *
        (Real.sqrt ((H : ℝ) ^ 5 * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ)) +
          (S : ℝ) ^ 3 * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * (K : ℝ) ^ ((1 : ℝ) / 4))
    (U ⊆ Finset.Icc 2 K ∧
      (∀ τ : TrajSpace K H S, switchCount L τ ≤ U.card) ∧
      (U.card : ℝ) ≤ 66 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
        (1 + Real.log (Real.log ((K * H : ℕ) : ℝ)))) ∧
    (iota = ceilLog2Real (12 * (H : ℝ) * (S : ℝ) ^ 2 * (A : ℝ) * (K : ℝ) ^ 2 / delta) ∧
      ∀ [DecidablePred regGood],
        1 - delta ≤ ∑ τ ∈ Finset.univ.filter regGood, trajProb M L τ) ∧
    (∀ τ : TrajSpace K H S,
      bLaeGOptTotalWork hH hA M.s1 M.r M.r_nonneg M.r_le_one delta τ ≤
      120000 * (K * H +
        (ceilLog2Real (Real.log (K : ℝ) / Real.log 2) + 10) *
          (H ^ 4 * S ^ 4 * A ^ 4 * (Nat.log 2 (K + 2) + 2) +
           H * S ^ 2 * A * (Nat.log 2 (3 * H * S * K * iota + 2) + 12)) +
        iota + 100))

theorem checkedMainTheorem : mainTheoremSpec := by
  intro K H S A hK hH hS hA M delta hdelta0 hdelta1
  exact theorem1_main hK hH hS hA M hdelta0 hdelta1

end Certificate

end LowSwitch574
end FrontierRL

-- Public target comparisons and axiom reports.
example : FrontierRL.LowSwitch574.Certificate.scheduleSpec := FrontierRL.LowSwitch574.Certificate.checkedSchedule
#print axioms FrontierRL.LowSwitch574.Certificate.checkedSchedule
example : FrontierRL.LowSwitch574.Certificate.fwDesignSpec := FrontierRL.LowSwitch574.Certificate.checkedFWDesign
#print axioms FrontierRL.LowSwitch574.Certificate.checkedFWDesign
example : FrontierRL.LowSwitch574.Certificate.caratheodoryAndForkSpec := FrontierRL.LowSwitch574.Certificate.checkedCaratheodoryAndFork
#print axioms FrontierRL.LowSwitch574.Certificate.checkedCaratheodoryAndFork
example : FrontierRL.LowSwitch574.Certificate.concentrationSpec := FrontierRL.LowSwitch574.Certificate.checkedConcentration
#print axioms FrontierRL.LowSwitch574.Certificate.checkedConcentration
example : FrontierRL.LowSwitch574.Certificate.phaseASpec := FrontierRL.LowSwitch574.Certificate.checkedPhaseA
#print axioms FrontierRL.LowSwitch574.Certificate.checkedPhaseA
example : FrontierRL.LowSwitch574.Certificate.newtonAndElimSpec := FrontierRL.LowSwitch574.Certificate.checkedNewtonAndElim
#print axioms FrontierRL.LowSwitch574.Certificate.checkedNewtonAndElim
example : FrontierRL.LowSwitch574.Certificate.mainTheoremSpec := FrontierRL.LowSwitch574.Certificate.checkedMainTheorem
#print axioms FrontierRL.LowSwitch574.Certificate.checkedMainTheorem
